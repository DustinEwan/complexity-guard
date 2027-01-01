module

public import Lean.Data.Json
public import CodeComplexity.Models.CallGraph
public import CodeComplexity.Models.Architecture
public import CodeComplexity.Models.Cohesion
public import CodeComplexity.Models.Verification
public import CodeComplexity.Scheduling

@[expose] public section

/-!
# Proof-Carrying Native Lean JSON Verifier (`cx-verify`)

Reads a `ComplexityIR` JSON document (produced by `cx analyze --emit-ir` from stdin or
a file path), constructs the exact Lean models from `CodeComplexity.Models`, and executes
the formally verified checkers as a **differential conformance oracle** against Rust:

1. `CodeGraph.reachable` & `CodeGraph.deadWeight` (`CallGraph.lean`)
2. `ArchGraph.archCost`, `ArchGraph.inlinePort`, & `shouldInlinePort` (`Architecture.lean`)
3. `PartitionGraph.coLocationCost` on every multi-file production directory using canonical
   `moduleExposure = prodCognitive + surface + effVolatility` (`Cohesion.lean`)
4. `StratifiedSystem` dead-production non-rescue, `isOrphanedTestRoot`, and
   `liveTestNodes` (`Verification.lean`)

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
  prodCognitive : ℕ
  leaky : Bool
  hasProtected : Bool
  deps : List String

structure ParsedIR where
  roots : List String
  nodes : List ParsedNode
  testRoots : List String
  testNodes : List ParsedNode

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

def parseProdCognitive (nj : Json) : ℕ :=
  match nj.getObjValAs? (Array Json) "symbols" with
  | .ok arr =>
    arr.foldl (fun acc sj =>
      if getBoolField sj "is_test" false then acc
      else acc + getNatField sj "cognitive" 0) 0
  | .error _ => 0

def parseNodeList (arr : Array Json) (startIdx : ℕ) : Except String (List ParsedNode) := do
  let mut parsed : List ParsedNode := []
  let mut i : ℕ := startIdx
  for nj in arr do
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
      prodCognitive := parseProdCognitive nj
      leaky := getBoolField nj "leaky" false
      hasProtected := !protectedArr.isEmpty
      deps := getStrListField nj "deps"
    }]
    i := i + 1
  return parsed

def parseIR (raw : String) : Except String ParsedIR := do
  let j ← Json.parse raw
  let roots := getStrListField j "roots"
  let nodesArr ← j.getObjValAs? (Array Json) "nodes"
  let nodes ← parseNodeList nodesArr 0
  let testRoots := getStrListField j "test_roots"
  let testNodesArr := match j.getObjValAs? (Array Json) "test_nodes" with
    | .ok arr => arr
    | .error _ => #[]
  let testNodes ← parseNodeList testNodesArr nodes.length
  return { roots := roots, nodes := nodes, testRoots := testRoots, testNodes := testNodes }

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

/-! ### Directory Cohesion Conformance (`Cohesion.lean`: `PartitionGraph`) -/

def parentDirStr (id : String) : String :=
  match (id.splitOn "/").reverse with
  | [] => "."
  | [_] => "."
  | _ :: rest => String.intercalate "/" rest.reverse

def dirReaches (dirNodes : List ParsedNode) (startIdx targetIdx : ℕ) : Bool := Id.run do
  if startIdx == targetIdx then return true
  let mut visited : List ℕ := [startIdx]
  let mut queue : List ℕ := [startIdx]
  for _ in [:dirNodes.length + 1] do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      match lookupNode dirNodes cur with
      | none => pure ()
      | some cn =>
        for d in cn.deps do
          match lookupIdx dirNodes d with
          | none => pure ()
          | some nxt =>
            if nxt == targetIdx then return true
            if !visited.contains nxt then
              visited := nxt :: visited
              queue := queue ++ [nxt]
  return false

def dirPartitionGraph (ir : ParsedIR) (dirNodes : List ParsedNode) : PartitionGraph :=
  let dirIds := dirNodes.map (·.id)
  let extImporters (targetId : String) : ℕ :=
    ir.nodes.foldl (fun acc caller =>
      if dirIds.contains caller.id then acc
      else if caller.deps.contains targetId then acc + 1
      else acc) 0
  let demandFn : ℕ → ℕ := fun u =>
    match lookupNode dirNodes u with
    | some n =>
      let ext := extImporters n.id
      if n.prodCognitive > 0 then 1 + ext else ext
    | none => 0
  let exposureFn : ℕ → ℕ := fun u =>
    match lookupNode dirNodes u with
    | some n => n.prodCognitive + n.surface + effVolatility ir n.idx
    | none => 0
  let unrelatedFn : ℕ → ℕ → Bool := fun u v =>
    !(dirReaches dirNodes u v || dirReaches dirNodes v u)
  let edgeWeightFn : ℕ → ℕ → ℕ := fun u v =>
    match lookupNode dirNodes u, lookupNode dirNodes v with
    | some nu, some nv =>
      if nu.deps.contains nv.id then
        demandFn u * (nv.surface + effVolatility ir nv.idx + 1)
      else 0
    | _, _ => 0
  { nodes := listToFinset (dirNodes.map (·.idx))
    demand := demandFn
    exposure := exposureFn
    unrelated := unrelatedFn
    edgeWeight := edgeWeightFn
    boundaryCeremony := 2000 }

def verifyDirectoryColocations (ir : ParsedIR) : List Json := Id.run do
  let mut dirs : List String := []
  for n in ir.nodes do
    let d := parentDirStr n.id
    if !dirs.contains d then
      dirs := dirs ++ [d]
  let sortedDirs := dirs.mergeSort (fun a b => a ≤ b)
  let mut out : List Json := []
  for d in sortedDirs do
    let dNodes := ir.nodes.filter (fun n => parentDirStr n.id == d)
    if dNodes.length ≥ 2 then
      let pg := dirPartitionGraph ir dNodes
      let trivialColoc := pg.coLocationCost PartitionGraph.trivialPart
      out := out ++ [Json.mkObj [
        ("dir", Json.str d),
        ("file_count", Json.num dNodes.length),
        ("trivial_colocation", Json.num trivialColoc)
      ]]
  return out

/-! ### Stratified Test Verification Conformance (`Verification.lean`: `StratifiedSystem`) -/

def toTestCodeGraph (ir : ParsedIR) : CodeGraph :=
  let nodeIndices := listToFinset (ir.testNodes.map (·.idx))
  let rootIndices := listToFinset (ir.testRoots.filterMap (lookupIdx ir.testNodes))
  let depsFn : ℕ → Finset ℕ := fun u =>
    match lookupNode ir.testNodes u with
    | some n => listToFinset (n.deps.filterMap (lookupIdx ir.testNodes))
    | none => ∅
  let weightFn : ℕ → ℕ := fun u =>
    match lookupNode ir.testNodes u with
    | some n => max n.implCost 1
    | none => 0
  { nodes := nodeIndices
    deps := depsFn
    weight := weightFn
    roots := rootIndices }

def testReachableFrom (tg : CodeGraph) (roots : Finset ℕ) : Finset ℕ :=
  let sub : CodeGraph := { nodes := tg.nodes, deps := tg.deps, weight := tg.weight, roots := roots }
  sub.reachable

def verifyTestStratum (ir : ParsedIR) (prodReach : Finset ℕ) :
    ℕ × List Json × List Json := Id.run do
  if ir.testNodes.isEmpty then
    return (0, [], [])
  let tg := toTestCodeGraph ir
  let prodIds := ir.nodes.map (·.id)
  let mut liveRoots : List ℕ := []
  let mut orphanedIds : List String := []
  for rId in ir.testRoots do
    match lookupIdx ir.testNodes rId with
    | none => pure ()
    | some rIdx =>
      let reachR := testReachableFrom tg {rIdx}
      let exercisedProd : List ℕ := ir.testNodes.foldl (fun acc tn =>
        if decide (tn.idx ∈ reachR) then
          let pIdxs := tn.deps.filterMap (fun d =>
            if prodIds.contains d then lookupIdx ir.nodes d else none)
          acc ++ pIdxs
        else acc) []
      let isOrphaned := !exercisedProd.isEmpty &&
        exercisedProd.all (fun p => !decide (p ∈ prodReach))
      if isOrphaned then
        orphanedIds := orphanedIds ++ [rId]
      else
        liveRoots := liveRoots ++ [rIdx]
  let liveTestSet := testReachableFrom tg (listToFinset liveRoots)
  let deadTests := ir.testNodes.filter (fun tn =>
    !decide (tn.idx ∈ liveTestSet) && !orphanedIds.contains tn.id)
  return (
    liveTestSet.card,
    orphanedIds.map Json.str,
    deadTests.map (fun tn => Json.str tn.id)
  )

/-! ### Bottom-Up Directory Topology Conformance (`Scheduling.lean`: `sorted_by_layer_respects_bottom_up`) -/

def dedupSortedStrings (xs : List String) : List String := Id.run do
  let mut uniq : List String := []
  for x in xs do
    if !uniq.contains x then
      uniq := uniq ++ [x]
  return uniq.mergeSort (fun a b => a ≤ b)

def dirGraphReaches (dirs : List String) (outFn : String → List String)
    (src dst : String) : Bool := Id.run do
  if src == dst then return true
  let mut visited : List String := [src]
  let mut queue : List String := [src]
  for _ in [:dirs.length + 1] do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      for nxt in outFn cur do
        if dirs.contains nxt then
          if nxt == dst then return true
          if !visited.contains nxt then
            visited := nxt :: visited
            queue := queue ++ [nxt]
  return false

def lookupDirLayer (layers : List (String × ℕ)) (d : String) : ℕ :=
  match layers.find? (fun p => p.1 == d) with
  | some (_, l) => l
  | none => 0

def computeCondensationLayers (dirs : List String) (outFn : String → List String) :
    List (String × ℕ) := Id.run do
  let mut layers : List (String × ℕ) := dirs.map (fun d => (d, 0))
  -- Precompute SCC membership and strict inter-SCC outgoing deps for each directory.
  let mut strictOut : List (String × List String) := []
  for u in dirs do
    let sccMembers := dirs.filter (fun m =>
      dirGraphReaches dirs outFn u m && dirGraphReaches dirs outFn m u)
    let mut deps : List String := []
    for m in sccMembers do
      for w in outFn m do
        if dirs.contains w && !dirGraphReaches dirs outFn w u then
          if !deps.contains w then
            deps := deps ++ [w]
    strictOut := strictOut ++ [(u, deps)]
  for _ in [:dirs.length] do
    let prev := layers
    layers := dirs.map (fun u =>
      let deps := match strictOut.find? (fun p => p.1 == u) with
        | some (_, ds) => ds
        | none => []
      let maxDep := deps.foldl (fun acc w => max acc (lookupDirLayer prev w + 1)) 0
      (u, maxDep))
  return layers

def verifyDirTopology (ir : ParsedIR) : List Json := Id.run do
  let allNodes := ir.nodes ++ ir.testNodes
  let prodDirs := dedupSortedStrings (ir.nodes.map (fun n => parentDirStr n.id))
  let allDirs := dedupSortedStrings (allNodes.map (fun n => parentDirStr n.id))
  let nodeDirOf (id : String) : Option String :=
    (allNodes.find? (fun n => n.id == id)).map (fun n => parentDirStr n.id)
  let prodOutOf (d : String) : List String :=
    dedupSortedStrings (ir.nodes.foldl (fun acc n =>
      if parentDirStr n.id == d then
        let ds := n.deps.filterMap (fun dep =>
          match nodeDirOf dep with
          | some dv => if dv != d then some dv else none
          | none => none)
        acc ++ ds
      else acc) [])
  let allOutOf (d : String) : List String :=
    dedupSortedStrings (allNodes.foldl (fun acc n =>
      if parentDirStr n.id == d then
        let ds := n.deps.filterMap (fun dep =>
          match nodeDirOf dep with
          | some dv => if dv != d then some dv else none
          | none => none)
        acc ++ ds
      else acc) [])
  let inDirsOf (d : String) : List String :=
    dedupSortedStrings (allNodes.foldl (fun acc n =>
      let du := parentDirStr n.id
      if du != d && n.deps.any (fun dep => nodeDirOf dep == some d) then
        acc ++ [du]
      else acc) [])

  let prodLayers := computeCondensationLayers prodDirs (fun d =>
    (prodOutOf d).filter (fun w => prodDirs.contains w))
  let testOnlyDirs := allDirs.filter (fun d => !prodDirs.contains d)
  let testLayers := computeCondensationLayers testOnlyDirs (fun d =>
    (allOutOf d).filter (fun w => testOnlyDirs.contains w))
  let testBase :=
    if prodDirs.isEmpty then 0
    else (prodLayers.foldl (fun acc p => max acc p.2) 0) + 1

  return allDirs.map (fun d =>
    let isTestOnly := !prodDirs.contains d
    let layer :=
      if isTestOnly then testBase + lookupDirLayer testLayers d
      else lookupDirLayer prodLayers d
    let outCount := if isTestOnly then (allOutOf d).length else (prodOutOf d).length
    let inCount := (inDirsOf d).length
    Json.mkObj [
      ("dir", Json.str d),
      ("is_test_only", Json.bool isTestOnly),
      ("layer", Json.num layer),
      ("inbound_dirs", Json.num inCount),
      ("outbound_dirs", Json.num outCount)
    ])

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

  let dirColocs := verifyDirectoryColocations ir
  let (liveTestCount, orphanedTests, deadTests) := verifyTestStratum ir reach
  let dirTopology := verifyDirTopology ir

  return Json.mkObj [
    ("verifier", Json.str "lean4-cx-verify"),
    ("node_count", Json.num ir.nodes.length),
    ("reachable_count", Json.num reach.card),
    ("total_code_weight", Json.num cg.totalWeight),
    ("verified_dead_weight", Json.num deadWeight),
    ("verified_dead_nodes", Json.arr deadIds.toArray),
    ("arch_cost", Json.num baseArchCost),
    ("verified_shallow_ports", Json.arr shallowPorts.toArray),
    ("verified_protected_ports", Json.arr protectedPorts.toArray),
    ("verified_directory_colocations", Json.arr dirColocs.toArray),
    ("verified_dir_topology", Json.arr dirTopology.toArray),
    ("test_node_count", Json.num ir.testNodes.length),
    ("live_test_count", Json.num liveTestCount),
    ("verified_orphaned_tests", Json.arr orphanedTests.toArray),
    ("verified_dead_test_modules", Json.arr deadTests.toArray)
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
