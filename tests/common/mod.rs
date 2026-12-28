//! Run one independent package with the pinned offline prover.
use serde_json::Value;
use std::{fs, process::Command};

pub const RATTLE: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

pub fn probe(source: &str, feature: Option<&str>) -> (bool, String) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::create_dir(root.join("proofs")).unwrap();
    fs::write(
        root.join("rat.toml"),
        "[package]\nname = \"rats_probe\"\nversion = \"0.1.0\"\n[dependencies]\n",
    )
    .unwrap();
    fs::write(
        root.join("proofs/Lib.antt"),
        include_str!("../../crates/layout/proofs/Lib.antt"),
    )
    .unwrap();
    fs::write(root.join("src/lib.rt"), source).unwrap();
    if let Some(feature) = feature {
        fs::write(root.join("src/feature.rs"), feature).unwrap();
        let status = Command::new("rustc")
            .current_dir(root)
            .args(["--edition=2024", "--crate-type=lib", "src/feature.rs"])
            .status()
            .unwrap();
        assert!(status.success(), "invalid native Rust probe: {feature}");
    }
    let result = Command::new("rat")
        .args(["--offline", "prove", "--json"])
        .current_dir(root)
        .output()
        .expect("install rat and prepare its offline prover");
    let report: Value = serde_json::from_slice(&result.stdout).unwrap_or_else(|e| {
        panic!(
            "{e}\n{}\n{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        )
    });
    assert_eq!(report["rattle"], RATTLE, "unexpected Rattle revision");
    let packages = report["packages"].as_array().unwrap();
    assert_eq!(packages.len(), 1, "{report}");
    let package = &packages[0];
    assert_eq!(package["name"], "rats_probe");
    let log = package["log"].as_str().unwrap();
    let proved = package["proved"].as_bool().unwrap();
    assert_eq!(result.status.success(), proved, "{log}");
    (proved, log.to_owned())
}
