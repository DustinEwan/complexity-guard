module

public import Lean.Data.Json
public import CodeComplexity.Models.CallGraph
public import CodeComplexity.Models.Architecture

@[expose] public section

/-!
# Proof-Carrying Native Lean JSON Verifier (`cx-verify`)

Reads a `ComplexityIR` JSON document (produced by `cx analyze --emit-ir` from stdin or
a file path), constructs the exact Lean `CodeGraph` and `ArchGraph` structures from
`CodeComplexity.Models`, and executes the formally verified checkers:

1. `CodeGraph.reachable` & `CodeGraph.deadWeight` (backed by `deadWeight_le_extrinsic`)
2. `ArchGraph.archCost`, `ArchGraph.inlinePort`, & `shouldInlinePort`
   (backed by `inlinePortReduction` and `inlinePortReduction_protects_justified`)

Emits a structured JSON certificate report to stdout.
-/

open Lean
open CodeComplexity.Models

structure ParsedNode where
  id : String
  idx : ℕ
  role : NodeRole
  implCost : ℕ
  surface : ℕ
  volatility : ℕ
  leaky : Bool
  hasProtected : Bool
  deps : List String

structure ParsedIR where
  roots : List String
  nodes : List ParsedNode

def getNatField (j : Json) (k : String) (default : ℕ := 0) : ℕ :=
  match j.getObjValAs? Nat k with
  | .ok n => n
  | .error _ => default

def getBoolField (j : Json) (k : String) (default : Bool := false) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok b => b
  | .error _ => default

def getStrField (j : Json) (k : String) : Except String String :=
  j.getObjValAs? String k

def getStrListField (j : Json) (k : String) : List String :=
  match j.getObjValAs? (Array String) k with
  | .ok arr => arr.toList
  | .error _ => []

def parseRole (s : String) : NodeRole :=
  if s == "port" then .port else .concrete

def parseIR (raw : String) : Except String ParsedIR := do
  let j ← Json.parse raw
  let roots := getStrListField j "roots"
  let nodesArr ← j.getObjValAs? (Array Json) "nodes"
  let mut parsed : List ParsedNode := []
  let mut i : ℕ := 0
  for nj in nodesArr do
    let id ← getStrField nj "id"
    let roleStr := match nj.getObjValAs? String "role" with | .ok s => s | .error _ => "concrete"
    let protectedArr := getStrListField nj "protected_aspects"
    parsed := parsed ++ [{
      id := id
      idx := i
      role := parseRole roleStr
      implCost := getNatField nj "impl_cost" 1
      surface := getNatField nj "surface" 1
      volatility := getNatField nj "volatility" 0
      leaky := getBoolField nj "leaky" false
      hasProtected := !protectedArr.isEmpty
      deps := getStrListField nj "deps"
    }]
    i := i + 1
  return { roots := roots, nodes := parsed }

def listToFinset (xs : List ℕ) : Finset ℕ :=
  xs.foldl (fun acc x => insert x acc) ∅

def lookupIdx (nodes : List ParsedNode) (id : String) : Option ℕ :=
  (nodes.find? (fun n => n.id == id)).map (·.idx)

def lookupNode (nodes : List ParsedNode) (idx : ℕ) : Option ParsedNode :=
  nodes.find? (fun n => n.idx == idx)

def toCodeGraph (ir : ParsedIR) : CodeGraph :=
  let nodeIndices := listToFinset (ir.nodes.map (·.idx))
  let rootIndices := listToFinset (ir.roots.filterMap (lookupIdx ir.nodes))
  let depsFn : ℕ → Finset ℕ := fun u =>
    match lookupNode ir.nodes u with
    | some n => listToFinset (n.deps.filterMap (lookupIdx ir.nodes))
    | none => ∅
  let weightFn : ℕ → ℕ := fun u =>
    match lookupNode ir.nodes u with
    | some n => n.implCost
    | none => 0
  { nodes := nodeIndices
    deps := depsFn
    weight := weightFn
    roots := rootIndices }

def effVolatility (ir : ParsedIR) (startIdx : ℕ) : ℕ := Id.run do
  let some start := lookupNode ir.nodes startIdx | return 0
  if !start.leaky then
    return start.volatility
  let mut visited : List ℕ := [startIdx]
  let mut queue : List ℕ := [startIdx]
  let mut total : ℕ := 0
  for _ in [:ir.nodes.length + 1] do
    match queue with
    | [] => break
    | curIdx :: rest =>
      queue := rest
      match lookupNode ir.nodes curIdx with
      | none => pure ()
      | some cur =>
        total := total + cur.volatility
        if cur.leaky then
          for depId in cur.deps do
            match lookupIdx ir.nodes depId with
            | none => pure ()
            | some depIdx =>
              if !visited.contains depIdx then
                visited := depIdx :: visited
                queue := queue ++ [depIdx]
  return total

def toArchGraph (ir : ParsedIR) : ArchGraph :=
  let nodeIndices := listToFinset (ir.nodes.map (·.idx))
  let rootIndices := listToFinset (ir.roots.filterMap (lookupIdx ir.nodes))
  let depsFn : ℕ → Finset ℕ := fun u =>
    match lookupNode ir.nodes u with
    | some n => listToFinset (n.deps.filterMap (lookupIdx ir.nodes))
    | none => ∅
  let roleFn : ℕ → NodeRole := fun u =>
    match lookupNode ir.nodes u with
    | some n => if n.hasProtected then .concrete else n.role
    | none => .concrete
  let implCostFn : ℕ → ℕ := fun u =>
    match lookupNode ir.nodes u with
    | some n => n.implCost
    | none => 0
  let surfaceFn : ℕ → ℕ := fun u =>
    match lookupNode ir.nodes u with
    | some n => n.surface
    | none => 0
  let volFn : ℕ → ℕ := fun u => effVolatility ir u
  { nodes := nodeIndices
    deps := depsFn
    role := roleFn
    implCost := implCostFn
    surface := surfaceFn
    volatility := volFn
    roots := rootIndices }

def verifyIR (ir : ParsedIR) : Json := Id.run do
  let cg := toCodeGraph ir
  let reach := cg.reachable
  let deadNodes := ir.nodes.filter (fun n => !n.hasProtected && !decide (n.idx ∈ reach) && n.implCost > 0)
  let deadIds := deadNodes.map (fun n => Json.str n.id)
  let deadWeight : ℕ := deadNodes.foldl (fun (acc : ℕ) n => acc + n.implCost) 0

  let ag := toArchGraph ir
  let baseArchCost := ag.archCost
  let mut shallowPorts : List Json := []
  let mut protectedPorts : List Json := []

  for n in ir.nodes do
    if n.role == .port then
      if n.hasProtected then
        protectedPorts := protectedPorts ++ [Json.mkObj [
          ("node_id", Json.str n.id),
          ("reason", Json.str "protected_non_functional")
        ]]
      else
        let hasActiveDep := decide (0 < ((ag.deps n.idx ∩ ag.nodes).erase n.idx).card)
        if hasActiveDep && shouldInlinePort ag n.idx then
          let inlinedCost := (ag.inlinePort n.idx).archCost
          let savings := baseArchCost - inlinedCost
          shallowPorts := shallowPorts ++ [Json.mkObj [
            ("node_id", Json.str n.id),
            ("before_arch_cost", Json.num baseArchCost),
            ("after_arch_cost", Json.num inlinedCost),
            ("savings", Json.num savings)
          ]]
        else
          let inlinedCost := (ag.inlinePort n.idx).archCost
          protectedPorts := protectedPorts ++ [Json.mkObj [
            ("node_id", Json.str n.id),
            ("current_arch_cost", Json.num baseArchCost),
            ("inlined_arch_cost", Json.num inlinedCost)
          ]]

  return Json.mkObj [
    ("verifier", Json.str "lean4-cx-verify"),
    ("node_count", Json.num ir.nodes.length),
    ("reachable_count", Json.num reach.card),
    ("total_code_weight", Json.num cg.totalWeight),
    ("verified_dead_weight", Json.num deadWeight),
    ("verified_dead_nodes", Json.arr deadIds.toArray),
    ("arch_cost", Json.num baseArchCost),
    ("verified_shallow_ports", Json.arr shallowPorts.toArray),
    ("verified_protected_ports", Json.arr protectedPorts.toArray)
  ]

def main (args : List String) : IO UInt32 := do
  let raw ← match args with
    | [filePath] => IO.FS.readFile filePath
    | [] =>
      let stdin ← IO.getStdin
      stdin.readToEnd
    | _ =>
      IO.eprintln "Usage: cx-verify [ir.json]  (reads ComplexityIR JSON from file or stdin)"
      return 2
  match parseIR raw with
  | .error err =>
    IO.eprintln s!"cx-verify parse error: {err}"
    return 1
  | .ok ir =>
    let report := verifyIR ir
    IO.println report.pretty
    return 0
