use code_complexity_analyzer::cli::update::{
    extract_checksum_for_asset, install_binary_atomically, is_newer_version, normalize_tag,
    parse_semver, parse_tag_from_release_url, sha256_hex, target_asset_name,
    verify_archive_checksum,
};
use std::fs;
use tempfile::TempDir;

#[test]
fn update_semver_tag_and_target_asset_resolution() {
    assert_eq!(parse_semver("0.1.8"), Some((0, 1, 8)));
    assert_eq!(parse_semver("v1.2.10"), Some((1, 2, 10)));
    assert_eq!(parse_semver("v0.2.0-rc1"), Some((0, 2, 0)));
    assert_eq!(parse_semver("not-a-version"), None);

    assert!(is_newer_version("0.1.8", "v0.1.9"));
    assert!(is_newer_version("v0.1.9", "v0.1.10"));
    assert!(is_newer_version("v1.0.0-rc.1", "v1.0.0"));
    assert!(is_newer_version("v1.0.0-rc.1", "v1.0.0-rc.2"));
    assert!(!is_newer_version("v1.0.0", "v1.0.0-rc.1"));
    assert!(!is_newer_version("v0.1.8", "0.1.8"));
    assert!(!is_newer_version("v0.2.0", "v0.1.9"));

    assert_eq!(normalize_tag("0.1.8"), "v0.1.8");
    assert_eq!(normalize_tag("v0.1.8"), "v0.1.8");

    assert_eq!(
        parse_tag_from_release_url("https://github.com/DustinEwan/complexity-guard/releases/tag/v0.1.8"),
        Some("v0.1.8".to_string())
    );
    assert_eq!(parse_tag_from_release_url("https://github.com/DustinEwan/complexity-guard/releases"), None);

    assert_eq!(target_asset_name("linux", "x86_64").unwrap(), "cx-linux-x86_64.tar.gz");
    assert_eq!(target_asset_name("linux", "aarch64").unwrap(), "cx-linux-aarch64.tar.gz");
    assert_eq!(target_asset_name("macos", "aarch64").unwrap(), "cx-darwin-aarch64.tar.gz");
    assert_eq!(target_asset_name("macos", "x86_64").unwrap(), "cx-darwin-x86_64.tar.gz");
    assert_eq!(target_asset_name("windows", "x86_64").unwrap(), "cx-windows-x86_64.zip");
    assert!(target_asset_name("freebsd", "riscv64").is_err());
}

#[test]
fn update_sha256_verification_and_atomic_binary_replacement() {
    let payload = b"fake-cx-release-archive-bytes";
    let digest = sha256_hex(payload);
    assert_eq!(digest.len(), 64);

    let sums = format!(
        "0000000000000000000000000000000000000000000000000000000000000000  cx-darwin-aarch64.tar.gz\n\
         {digest}  cx-linux-x86_64.tar.gz\n"
    );
    assert_eq!(
        extract_checksum_for_asset(&sums, "cx-linux-x86_64.tar.gz"),
        Some(digest.clone())
    );
    verify_archive_checksum(payload, &sums, "cx-linux-x86_64.tar.gz").unwrap();
    assert!(verify_archive_checksum(b"tampered", &sums, "cx-linux-x86_64.tar.gz").is_err());
    assert!(verify_archive_checksum(payload, &sums, "cx-windows-x86_64.zip").is_err());

    let dir = TempDir::new().unwrap();
    let old_bin = dir.path().join("cx");
    let new_bin = dir.path().join("cx-new");
    fs::write(&old_bin, b"old-binary").unwrap();
    fs::write(&new_bin, b"new-binary").unwrap();

    install_binary_atomically(&new_bin, &old_bin).unwrap();
    assert_eq!(fs::read(&old_bin).unwrap(), b"new-binary");

    // Ensure no leftover temporary staging files remain in the target directory
    let entries: Vec<String> = fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert!(
        !entries.iter().any(|n| n.starts_with(".cx.update.")),
        "leftover staging file found: {entries:?}"
    );
}
