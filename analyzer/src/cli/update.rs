use anyhow::{Context, Result, bail};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

pub const DEFAULT_RELEASE_REPO: &str = "DustinEwan/complexity-guard";
pub const CURRENT_VERSION: &str = env!("CARGO_PKG_VERSION");

#[derive(Debug, Clone)]
pub struct UpdateOptions {
    pub check_only: bool,
    pub version: Option<String>,
    pub force: bool,
    pub no_skills: bool,
    pub from_source: bool,
    pub repo: String,
}

impl Default for UpdateOptions {
    fn default() -> Self {
        Self {
            check_only: false,
            version: None,
            force: false,
            no_skills: false,
            from_source: false,
            repo: DEFAULT_RELEASE_REPO.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UpdateOutcome {
    CheckOnly {
        current: String,
        latest: String,
        update_available: bool,
    },
    AlreadyUpToDate {
        current: String,
        latest: String,
    },
    Updated {
        previous: String,
        installed: String,
        exe_path: PathBuf,
        refreshed_skills: Vec<PathBuf>,
    },
}

pub fn parse_semver(version: &str) -> Option<(u64, u64, u64)> {
    let trimmed = version.trim().trim_start_matches('v');
    let core = trimmed.split(['-', '+']).next()?;
    let mut parts = core.split('.');
    let major = parts.next()?.parse::<u64>().ok()?;
    let minor = parts.next()?.parse::<u64>().ok()?;
    let patch = parts.next()?.parse::<u64>().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((major, minor, patch))
}

fn prerelease_str(version: &str) -> Option<&str> {
    let without_build = version.trim().trim_start_matches('v').split('+').next()?;
    without_build.split_once('-').map(|(_, pre)| pre)
}

fn compare_prerelease(a: &str, b: &str) -> std::cmp::Ordering {
    for (pa, pb) in a.split('.').zip(b.split('.')) {
        let ord = match (pa.parse::<u64>(), pb.parse::<u64>()) {
            (Ok(na), Ok(nb)) => na.cmp(&nb),
            _ => pa.cmp(pb),
        };
        if ord != std::cmp::Ordering::Equal {
            return ord;
        }
    }
    a.split('.').count().cmp(&b.split('.').count())
}

pub fn is_newer_version(current: &str, candidate: &str) -> bool {
    match (parse_semver(current), parse_semver(candidate)) {
        (Some(c), Some(t)) if c != t => t > c,
        (Some(_), Some(_)) => match (prerelease_str(current), prerelease_str(candidate)) {
            (Some(_), None) => true,
            (None, _) => false,
            (Some(cp), Some(tp)) => compare_prerelease(tp, cp) == std::cmp::Ordering::Greater,
        },
        _ => normalize_tag(current) != normalize_tag(candidate),
    }
}

pub fn normalize_tag(version: &str) -> String {
    let trimmed = version.trim();
    if trimmed.starts_with('v') {
        trimmed.to_string()
    } else {
        format!("v{trimmed}")
    }
}

pub fn target_asset_name(os: &str, arch: &str) -> Result<&'static str> {
    match (os, arch) {
        ("linux", "x86_64") => Ok("cx-linux-x86_64.tar.gz"),
        ("linux", "aarch64") => Ok("cx-linux-aarch64.tar.gz"),
        ("macos", "aarch64") => Ok("cx-darwin-aarch64.tar.gz"),
        ("macos", "x86_64") => Ok("cx-darwin-x86_64.tar.gz"),
        ("windows", "x86_64") => Ok("cx-windows-x86_64.zip"),
        _ => bail!(
            "no prebuilt release archive for {os}/{arch}; build from source with:\n  cargo install --git https://github.com/{DEFAULT_RELEASE_REPO}.git code-complexity-analyzer"
        ),
    }
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

pub fn extract_checksum_for_asset(sums_txt: &str, asset: &str) -> Option<String> {
    for line in sums_txt.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let hash = parts.next()?;
        let name = parts.next()?.trim_start_matches('*');
        if name == asset && hash.len() == 64 && hash.chars().all(|c| c.is_ascii_hexdigit()) {
            return Some(hash.to_ascii_lowercase());
        }
    }
    None
}

pub fn verify_archive_checksum(archive_bytes: &[u8], sums_txt: &str, asset: &str) -> Result<()> {
    let Some(expected) = extract_checksum_for_asset(sums_txt, asset) else {
        bail!("SHA256SUMS.txt does not contain an entry for '{asset}'");
    };
    let actual = sha256_hex(archive_bytes);
    if actual != expected {
        bail!(
            "SHA-256 checksum mismatch for '{asset}':\n  expected: {expected}\n  actual:   {actual}"
        );
    }
    Ok(())
}

/// Atomically replace `target_exe` with `new_bin` by staging into the same directory first
/// (avoids cross-device rename failures and `ETXTBSY` on running Linux binaries).
pub fn install_binary_atomically(new_bin: &Path, target_exe: &Path) -> Result<()> {
    let Some(parent) = target_exe.parent() else {
        bail!("cannot determine parent directory of {}", target_exe.display());
    };
    let staged = parent.join(format!(".cx.update.{}.tmp", std::process::id()));
    fs::copy(new_bin, &staged).with_context(|| {
        format!(
            "failed to stage updated binary into {} (check write permissions or move cx to ~/.local/bin/cx)",
            parent.display()
        )
    })?;

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&staged, fs::Permissions::from_mode(0o755))
            .context("failed to set executable permissions on staged binary")?;
        if let Err(err) = fs::rename(&staged, target_exe) {
            let _ = fs::remove_file(&staged);
            return Err(err).with_context(|| {
                format!("failed to replace {} atomically", target_exe.display())
            });
        }
    }

    #[cfg(windows)]
    {
        let backup = target_exe.with_extension("exe.old");
        let _ = fs::remove_file(&backup);
        fs::rename(target_exe, &backup)
            .with_context(|| format!("failed to back up {}", target_exe.display()))?;
        if let Err(err) = fs::rename(&staged, target_exe) {
            let _ = fs::rename(&backup, target_exe);
            let _ = fs::remove_file(&staged);
            return Err(err).with_context(|| {
                format!("failed to move updated binary to {}", target_exe.display())
            });
        }
    }

    Ok(())
}

pub fn run_update(opts: &UpdateOptions) -> Result<UpdateOutcome> {
    let current_tag = normalize_tag(CURRENT_VERSION);
    if opts.from_source {
        return run_source_update(opts, &current_tag);
    }
    let target_tag = match opts.version.as_deref() {
        Some(v) => normalize_tag(v),
        None => resolve_latest_release_tag(&opts.repo)?,
    };

    let update_available = is_newer_version(&current_tag, &target_tag);
    if opts.check_only {
        return Ok(UpdateOutcome::CheckOnly {
            current: current_tag,
            latest: target_tag,
            update_available,
        });
    }
    if opts.version.is_none() && !opts.force && !update_available {
        return Ok(UpdateOutcome::AlreadyUpToDate {
            current: current_tag,
            latest: target_tag,
        });
    }

    let asset = target_asset_name(std::env::consts::OS, std::env::consts::ARCH)?;
    let base_url = format!(
        "https://github.com/{}/releases/download/{target_tag}",
        opts.repo
    );

    let tmp = TempDir::new().context("failed to create temporary update directory")?;
    let archive_path = tmp.path().join(asset);
    let sums_path = tmp.path().join("SHA256SUMS.txt");

    download_url_to_file(&format!("{base_url}/{asset}"), &archive_path)?;
    download_url_to_file(&format!("{base_url}/SHA256SUMS.txt"), &sums_path)?;

    let archive_bytes = fs::read(&archive_path).context("failed to read downloaded archive")?;
    let sums_txt = fs::read_to_string(&sums_path).context("failed to read SHA256SUMS.txt")?;
    verify_archive_checksum(&archive_bytes, &sums_txt, asset)?;

    let extract_dir = tmp.path().join("extracted");
    fs::create_dir_all(&extract_dir)?;
    let bin_name = if cfg!(windows) { "cx.exe" } else { "cx" };
    extract_archive(&archive_path, &extract_dir, asset)?;
    let extracted_bin = extract_dir.join(bin_name);
    if !extracted_bin.exists() {
        bail!(
            "downloaded archive '{asset}' did not contain expected binary '{bin_name}'"
        );
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&extracted_bin, fs::Permissions::from_mode(0o755))?;
    }
    smoke_check_binary(&extracted_bin)?;

    let raw_exe = std::env::current_exe().context("failed to locate current cx binary path")?;
    let target_exe = fs::canonicalize(&raw_exe).unwrap_or(raw_exe);
    install_binary_atomically(&extracted_bin, &target_exe)?;

    let refreshed_skills = if opts.no_skills {
        Vec::new()
    } else {
        refresh_existing_skills(&target_exe)
    };

    Ok(UpdateOutcome::Updated {
        previous: current_tag,
        installed: target_tag,
        exe_path: target_exe,
        refreshed_skills,
    })
}

fn run_source_update(opts: &UpdateOptions, current_tag: &str) -> Result<UpdateOutcome> {
    let git_url = format!("https://github.com/{}.git", opts.repo);
    let mut cmd = Command::new("cargo");
    cmd.args(["install", "--git", &git_url, "--force"]);
    if let Some(v) = opts.version.as_deref() {
        cmd.args(["--tag", &normalize_tag(v)]);
    }
    cmd.arg("code-complexity-analyzer");
    let status = cmd
        .status()
        .context("failed to run `cargo install` (is Rust/Cargo installed?)")?;
    if !status.success() {
        bail!("`cargo install` from {git_url} failed");
    }
    let raw_exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("cx"));
    let installed_tag = opts
        .version
        .as_deref()
        .map(normalize_tag)
        .unwrap_or_else(|| "source(main)".to_string());
    let refreshed_skills = if opts.no_skills {
        Vec::new()
    } else {
        refresh_existing_skills(&raw_exe)
    };
    Ok(UpdateOutcome::Updated {
        previous: current_tag.to_string(),
        installed: installed_tag,
        exe_path: raw_exe,
        refreshed_skills,
    })
}

fn resolve_latest_release_tag(repo: &str) -> Result<String> {
    let latest_url = format!("https://github.com/{repo}/releases/latest");
    if let Ok(out) = Command::new("curl")
        .args([
            "-fsSI",
            "--connect-timeout",
            "10",
            "--max-time",
            "15",
            "-o",
            "/dev/null",
            "-w",
            "%{redirect_url}",
            &latest_url,
        ])
        .output()
    {
        if out.status.success() {
            let redirected = String::from_utf8_lossy(&out.stdout);
            if let Some(tag) = parse_tag_from_release_url(redirected.trim()) {
                return Ok(tag);
            }
        }
    }

    let api_url = format!("https://api.github.com/repos/{repo}/releases/latest");
    let out = Command::new("curl")
        .args([
            "-fsSL",
            "--connect-timeout",
            "10",
            "--max-time",
            "15",
            "-H",
            "Accept: application/vnd.github+json",
            "-H",
            "User-Agent: complexity-guard-cx",
            &api_url,
        ])
        .output()
        .context("failed to run `curl` to check latest GitHub release")?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        if stderr.contains("404") {
            bail!(
                "no published GitHub Release found for '{repo}' yet (release builds may still be in progress); run `cx update --source` to build from source via Cargo"
            );
        }
        bail!("failed to query latest release from {api_url}: {}", stderr.trim());
    }
    let val: serde_json::Value = serde_json::from_slice(&out.stdout)
        .context("failed to parse GitHub releases API response")?;
    let Some(tag) = val.get("tag_name").and_then(|v| v.as_str()) else {
        bail!("GitHub releases response did not include `tag_name`");
    };
    Ok(normalize_tag(tag))
}

pub fn parse_tag_from_release_url(url: &str) -> Option<String> {
    let (_, tail) = url.rsplit_once("/releases/tag/")?;
    let tag = tail.trim_matches('/').trim();
    if tag.is_empty() {
        None
    } else {
        Some(normalize_tag(tag))
    }
}

fn download_url_to_file(url: &str, dest: &Path) -> Result<()> {
    let status = Command::new("curl")
        .args([
            "-fsSL",
            "--connect-timeout",
            "15",
            "--max-time",
            "120",
            "-o",
        ])
        .arg(dest)
        .arg(url)
        .status()
        .with_context(|| format!("failed to invoke `curl` for {url}"))?;
    if !status.success() {
        bail!(
            "download failed for {url} (the release assets may still be building in GitHub Actions)"
        );
    }
    Ok(())
}

fn extract_archive(archive: &Path, dest_dir: &Path, asset: &str) -> Result<()> {
    if asset.ends_with(".tar.gz") {
        let status = Command::new("tar")
            .args(["-xzf"])
            .arg(archive)
            .arg("-C")
            .arg(dest_dir)
            .status()
            .context("failed to invoke `tar` to extract release archive")?;
        if !status.success() {
            bail!("`tar -xzf` failed while extracting {asset}");
        }
        return Ok(());
    }
    if asset.ends_with(".zip") {
        let status = if cfg!(windows) {
            Command::new("powershell")
                .args([
                    "-NoProfile",
                    "-Command",
                    &format!(
                        "Expand-Archive -Path '{}' -DestinationPath '{}' -Force",
                        archive.display(),
                        dest_dir.display()
                    ),
                ])
                .status()
                .context("failed to invoke PowerShell Expand-Archive")?
        } else {
            Command::new("unzip")
                .args(["-q", "-o"])
                .arg(archive)
                .arg("-d")
                .arg(dest_dir)
                .status()
                .context("failed to invoke `unzip`")?
        };
        if !status.success() {
            bail!("failed to extract zip archive {asset}");
        }
        return Ok(());
    }
    bail!("unsupported archive format: {asset}")
}

fn smoke_check_binary(bin: &Path) -> Result<()> {
    let out = Command::new(bin)
        .arg("--version")
        .output()
        .with_context(|| format!("failed to execute downloaded binary {}", bin.display()))?;
    if !out.status.success() {
        bail!("downloaded binary failed `--version` smoke check");
    }
    Ok(())
}

fn refresh_existing_skills(cx_bin: &Path) -> Vec<PathBuf> {
    let mut refreshed = Vec::new();
    if let Some(home) = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .map(PathBuf::from)
    {
        let global_skill = home.join(".agents").join("skills").join("cx").join("SKILL.md");
        if global_skill.exists()
            && Command::new(cx_bin)
                .args(["skills", "--install", "--global"])
                .output()
                .is_ok_and(|o| o.status.success())
        {
            refreshed.push(global_skill);
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        let local_skill = cwd.join(".agents").join("skills").join("cx").join("SKILL.md");
        if local_skill.exists()
            && Command::new(cx_bin)
                .args(["skills", "--install"])
                .output()
                .is_ok_and(|o| o.status.success())
        {
            refreshed.push(local_skill);
        }
    }
    refreshed
}
