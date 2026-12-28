//! A script is one file. Only this client needs the Cargo test harness.
//! With RAT_DEN set we read the configured Den. Otherwise we make a new
//! temporary Den, sign it with a disposable test key and read it back.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, env, fs, path::Path, process::Command};

#[allow(dead_code)]
#[path = "../proof_set.rs"]
mod proof_set;

const SCRIPT: &[u8] = include_bytes!("../proof_set.rs");
const VERSION: &str = "0.1.0";
const RATTLE: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

#[test]
fn exactly_the_requested_proofs() {
    let check = |s: &str| proof_set::complete(s.split_whitespace().map(str::to_owned));
    assert!(check("a b -- b a"));
    for bad in [
        "",
        "--",
        "a",
        "a --",
        "a a -- a",
        "a -- a a",
        "a -- b",
        "a -- a --",
        "a b -- a",
    ] {
        assert!(!check(bad), "{bad}");
    }
}

// Box and Lux parse different theorem namespaces. After that, the shared
// count check plus name matching must agree with the signed script. The
// script checks names only, so independently require every row to be trusted.
#[test]
fn replay_counts_and_names_agree_with_the_den_script() {
    let names = ["first", "second", "extra"];
    for requested in [
        &names[..0],
        &names[..1],
        &names[..2],
        &names[..3],
        &["first", "first"],
        &["first", "second", "first"],
    ] {
        let expected: BTreeSet<_> = requested.iter().copied().collect();
        // Each digit selects one of three names and its trust bit.
        for length in 0..=4 {
            for mut code in 0..6usize.pow(length) {
                let mut trusted = BTreeSet::new();
                let mut reported = Vec::new();
                let mut all_trusted = true;
                for _ in 0..length {
                    let name = names[code % 3];
                    reported.push(name);
                    if code % 6 < 3 {
                        trusted.insert(name);
                    } else {
                        all_trusted = false;
                    }
                    code /= 6;
                }
                let counts = rats_script::complete(
                    requested.len() as u64,
                    reported.len() as u64,
                    trusted.len() as u64,
                );
                let args = requested
                    .iter()
                    .copied()
                    .chain(["--"])
                    .chain(reported.iter().copied());
                let exact = proof_set::complete(args.map(str::to_owned));
                assert_eq!(
                    counts && expected == trusted,
                    exact && all_trusted,
                    "requested {requested:?}, reported {reported:?}, trusted {trusted:?}"
                );
            }
        }
    }
}

fn rat(dir: &Path) -> Command {
    let mut cmd = Command::new("rat");
    cmd.current_dir(dir);
    cmd
}

fn output(cmd: &mut Command) -> Result<Vec<u8>> {
    let done = cmd.output().context("starting rat")?;
    ensure!(
        done.status.success(),
        "rat {}\n{}\n{}",
        done.status,
        String::from_utf8_lossy(&done.stdout),
        String::from_utf8_lossy(&done.stderr)
    );
    Ok(done.stdout)
}

fn fetch(root: &Path) -> Result<Vec<u8>> {
    let local = if env::var_os("RAT_DEN").is_none() {
        let den = root.join("den");
        fs::create_dir_all(den.join("index"))?;
        fs::write(root.join("proof_set.rs"), SCRIPT)?;
        let key = String::from_utf8(output(rat(root).args(["den", "keygen", "test.key"]))?)?;
        let mut add = rat(root);
        add.args([
            "den",
            "script",
            "den",
            "proof_set.rs",
            "--name",
            "proof_set",
        ]);
        add.args([
            "--version",
            VERSION,
            "--dialect",
            "rats",
            "--license",
            "Apache-2.0",
        ]);
        output(add.args(["--about", "Match the requested proof names exactly"]))?;
        output(rat(root).args(["den", "sign", "den", "--key", "test.key"]))?;
        output(rat(root).args(["den", "check", "den"]))?;
        Some((den, key.lines().next().context("no public key")?.to_owned()))
    } else {
        None
    };
    let client = || {
        let mut cmd = rat(root);
        if let Some((den, key)) = &local {
            cmd.env("RAT_DEN", den).env("RAT_DEN_KEY", key);
        }
        cmd.env("RAT_CACHE", root.join("cache"));
        cmd
    };
    // Discovery is dialect-specific. Fetch the pinned version even when the
    // configured Den advertises a newer release of the same script.
    let results: Value = serde_json::from_slice(&output(client().args([
        "search",
        "proof_set",
        "--dialect",
        "rats",
        "--json",
    ]))?)?;
    ensure!(
        results["format"] == "rat-search-1"
            && results["packages"] == serde_json::json!([])
            && results["scripts"].as_array().is_some_and(|rows| rows
                .iter()
                .any(|row| row["name"] == "proof_set" && row["dialect"] == "rats")),
        "missing Rats script in Den search: {results}"
    );
    let name = format!("proof_set@{VERSION}");
    let mut fetch = client();
    fetch.args(["script", &name, "--dialect", "rats"]);
    let raw = output(&mut fetch)?;
    let info: Value = serde_json::from_slice(&output(fetch.arg("--json"))?)?;
    ensure!(
        raw == SCRIPT
            && info["format"] == "rat-script-1"
            && info["name"] == "proof_set"
            && info["version"] == VERSION
            && info["dialect"] == "rats"
            && info["bytes"] == raw.len()
            && info["source"].as_str().map(str::as_bytes) == Some(&raw[..])
            && info["sha256"] == format!("{:x}", Sha256::digest(&raw))
            && info["yanked"].is_null(),
        "Den script does not match this checkout"
    );
    let wrong = client()
        .args(["script", &name, "--dialect", "other"])
        .output()?;
    ensure!(
        wrong.status.code() == Some(1)
            && wrong.stdout.is_empty()
            && String::from_utf8_lossy(&wrong.stderr).contains("dialect `other`"),
        "expected a dialect refusal, got {wrong:?}"
    );
    println!("{name}  rats  {}", info["sha256"]);
    Ok(raw)
}

#[test]
#[ignore = "requires Rat with Den script support and a prepared offline Rattle worker"]
fn serve_and_run() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let script = fetch(temp.path())?;
    let dir = temp.path().join("consumer");
    fs::create_dir_all(dir.join("src"))?;
    fs::create_dir(dir.join("proofs"))?;
    fs::write(dir.join("src/main.rs"), &script)?;
    fs::write(
        dir.join("rat.toml"),
        format!(
            "[package]\nname = \"proof_set\"\nversion = \"{VERSION}\"\nroot = \"src/main.rs\"\n[dependencies]\n"
        ),
    )?;
    fs::write(
        dir.join("proofs/Lib.antt"),
        include_bytes!("../../crates/script/proofs/Lib.antt"),
    )?;
    output(rat(&dir).args(["--offline", "lock"]))?;
    let report: Value = serde_json::from_slice(&output(rat(&dir).args([
        "--offline",
        "prove",
        "--locked",
        "--json",
    ]))?)?;
    ensure!(
        report["rattle"] == RATTLE
            && report["packages"].as_array().is_some_and(|p| p.len() == 1
                && p[0]["name"] == "proof_set"
                && p[0]["proved"] == true),
        "missing script proof: {report}"
    );
    let run = |wanted: &str, proved: &str, verdict: &str| -> Result<()> {
        ensure!(
            fs::read(dir.join("src/main.rs"))? == script,
            "changed script"
        );
        let mut cmd = rat(&dir);
        cmd.args(["--offline", "run", "--locked", "--"]);
        cmd.args(wanted.lines()).arg("--").args(proved.lines());
        let actual = String::from_utf8(output(&mut cmd)?)?;
        ensure!(
            actual.trim() == verdict,
            "expected {verdict}, got {actual:?}"
        );
        println!(
            "{} requested, {} proved: {verdict}",
            wanted.lines().count(),
            proved.lines().count()
        );
        Ok(())
    };
    let (wanted, proved) = match (env::var("RATS_EXPECTED"), env::var("RATS_PROVED")) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(env::VarError::NotPresent), Err(env::VarError::NotPresent)) => (
            "rats_layout\nrats_flow".into(),
            "rats_flow\nrats_layout".into(),
        ),
        _ => anyhow::bail!("set both RATS_EXPECTED and RATS_PROVED"),
    };
    run(&wanted, &proved, "complete")?;
    run(
        &wanted,
        &proved.lines().skip(1).collect::<Vec<_>>().join("\n"),
        "incomplete",
    )
}
