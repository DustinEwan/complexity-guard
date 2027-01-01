# ComplexityGuard (cx) installer for Windows (PowerShell).
# Downloads the prebuilt release zip from GitHub Releases, verifies its
# SHA-256 checksum against SHA256SUMS.txt, and installs `cx.exe`.
#
# Environment overrides:
#   $env:CX_VERSION      Tag to install (e.g. v1.0.0 or v1.0.0-rc.1). Default: latest
#   $env:CX_INSTALL_DIR  Target directory. Default: $env:LOCALAPPDATA\cx\bin

$ErrorActionPreference = 'Stop'

$Repo = 'DustinEwan/complexity-guard'
$InstallDir = if ($env:CX_INSTALL_DIR) { $env:CX_INSTALL_DIR } else { Join-Path $env:LOCALAPPDATA 'cx\bin' }
$Version = if ($env:CX_VERSION) { $env:CX_VERSION } else { 'latest' }

$Arch = $env:PROCESSOR_ARCHITECTURE
if ($Arch -notin @('AMD64', 'x86_64')) {
    throw "Unsupported Windows architecture '$Arch' (prebuilt releases currently target x86_64)."
}

$Archive = 'cx-windows-x86_64.zip'
if ($Version -eq 'latest') {
    $BaseUrl = "https://github.com/$Repo/releases/latest/download"
} else {
    $Tag = if ($Version.StartsWith('v')) { $Version } else { "v$Version" }
    $BaseUrl = "https://github.com/$Repo/releases/download/$Tag"
}

$TempDir = Join-Path ([System.IO.Path]::GetTempPath()) ("cx-install-" + [System.Guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Force -Path $TempDir | Out-Null

try {
    $ArchivePath = Join-Path $TempDir $Archive
    $SumsPath = Join-Path $TempDir 'SHA256SUMS.txt'

    Write-Host "Downloading $Archive ($Version)..."
    Invoke-WebRequest -Uri "$BaseUrl/$Archive" -OutFile $ArchivePath -UseBasicParsing
    Invoke-WebRequest -Uri "$BaseUrl/SHA256SUMS.txt" -OutFile $SumsPath -UseBasicParsing

    $ExpectedHash = $null
    foreach ($Line in Get-Content -Path $SumsPath) {
        if ($Line -match '^\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*$') {
            if ($Matches[2] -eq $Archive) {
                $ExpectedHash = $Matches[1].ToLowerInvariant()
                break
            }
        }
    }
    if (-not $ExpectedHash) {
        throw "Checksum entry for $Archive not found in SHA256SUMS.txt."
    }

    Write-Host 'Verifying SHA-256 checksum...'
    $ActualHash = (Get-FileHash -Path $ArchivePath -Algorithm SHA256).Hash.ToLowerInvariant()
    if ($ActualHash -ne $ExpectedHash) {
        throw "SHA-256 mismatch for $Archive (expected $ExpectedHash, got $ActualHash)."
    }

    $ExtractDir = Join-Path $TempDir 'extract'
    Expand-Archive -Path $ArchivePath -DestinationPath $ExtractDir -Force
    $ExtractedBin = Join-Path $ExtractDir 'cx.exe'
    if (-not (Test-Path $ExtractedBin)) {
        throw "Archive did not contain expected 'cx.exe' binary."
    }

    New-Item -ItemType Directory -Force -Path $InstallDir | Out-Null
    $TargetBin = Join-Path $InstallDir 'cx.exe'
    Copy-Item -Path $ExtractedBin -Destination $TargetBin -Force

    $InstalledVersion = & $TargetBin --version
    Write-Host "Installed $InstalledVersion -> $TargetBin"

    $PathParts = ($env:Path -split ';') | ForEach-Object { $_.TrimEnd('\') }
    if ($PathParts -notcontains $InstallDir.TrimEnd('\')) {
        Write-Host ""
        Write-Host "Note: $InstallDir is not currently on your PATH. Add it via:"
        Write-Host "  [Environment]::SetEnvironmentVariable('Path', `$env:Path + ';$InstallDir', 'User')"
    }
} finally {
    Remove-Item -Recurse -Force -ErrorAction SilentlyContinue $TempDir
}
