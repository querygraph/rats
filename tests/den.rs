//! Rehearse a complete round trip in a temporary Den, without registry credentials.
//! Run with `make den`. Neither the checkout nor an external registry is a destination.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const RATTLE: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";

fn run(cmd: &mut Command) -> Result<String> {
    let output = cmd.output().with_context(|| format!("running {cmd:?}"))?;
    ensure!(
        output.status.success(),
        "{cmd:?}\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(String::from_utf8(output.stdout)?)
}

fn files(root: &Path) -> Result<BTreeMap<PathBuf, Vec<u8>>> {
    fn read(path: &Path, base: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) -> Result<()> {
        for file in fs::read_dir(path)? {
            let file = file?;
            let kind = file.file_type()?;
            let path = file.path();
            if kind.is_dir() {
                read(&path, base, out)?;
            } else {
                ensure!(kind.is_file(), "unexpected input {}", path.display());
                out.insert(path.strip_prefix(base)?.to_owned(), fs::read(&path)?);
            }
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    read(root, root, &mut out)?;
    Ok(out)
}

#[test]
#[ignore = "requires Rat, Docker and Rox"]
fn signed_den_to_rust_client_and_rox_checker() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let home = tmp.path().canonicalize()?;
    let den = home.join("den");
    let client = home.join("client");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    fs::create_dir_all(den.join("index"))?;
    fs::create_dir_all(client.join("src"))?;
    let key = run(Command::new("rat").current_dir(&home).args([
        "--offline",
        "den",
        "keygen",
        "test.key",
    ]))?;
    let rat = |dir: &Path, args: &[&str]| {
        run(Command::new("rat")
            .current_dir(dir)
            .args(args)
            .env("RAT_DEN", &den)
            .env("RAT_DEN_KEY", key.trim())
            .env("RAT_CACHE", home.join("cache"))
            .env_remove("RAT_TOKEN"))
    };
    // --to always names the new local directory. A normal publish is not used here.
    rat(
        root,
        &[
            "--offline",
            "publish",
            "--to",
            den.to_str().context("temporary path")?,
        ],
    )?;
    rat(&home, &["--offline", "den", "check", "den"])?;
    let lock: toml::Value = toml::from_str(include_str!("../rat.lock"))?;
    let mut packages = BTreeMap::new();
    let mut deps = String::new();
    let mut grants = String::new();
    for package in lock["package"].as_array().context("empty workspace")? {
        let name = package["name"].as_str().context("package name")?;
        let version = package["version"].as_str().context("package version")?;
        let path = package["source"]
            .as_str()
            .and_then(|p| p.strip_prefix("path:crates/"))
            .context("expected an in-tree library")?;
        ensure!(
            name == format!("rats_{}", path.replace('-', "_")),
            "unexpected package path"
        );
        rat(&home, &["--offline", "den", "prove", "den", name, version])?;
        packages.insert(name, (version, path));
        deps.push_str(&format!("{name} = \"={version}\"\n"));
        // Rat 0.3.0 tags all .rs roots with io. Never grant unproved.
        grants.push_str(&format!("{name} = [\"io\"]\n"));
    }
    rat(&home, &["--offline", "den", "check", "den"])?;
    rat(
        &home,
        &["--offline", "den", "sign", "den", "--key", "test.key"],
    )?;
    let manifest = format!(
        "[package]\nname = \"rats_client\"\nversion = \"0.1.0\"\nroot = \"src/main.rs\"\n\
        [dependencies]\n{deps}[grants]\n{grants}[policy]\ncooldown-hours = 0\n"
    );
    fs::write(client.join("rat.toml"), manifest)?;
    fs::write(client.join("src/main.rs"), include_str!("den/client.rs"))?;
    fs::create_dir(client.join("proofs"))?;
    fs::write(
        client.join("proofs/Lib.antt"),
        include_str!("../crates/layout/proofs/Lib.antt"),
    )?;
    // The fresh client must first read the signed index from the local folder.
    rat(&client, &["lock"])?;
    rat(&client, &["vendor"])?;
    let used: toml::Value = toml::from_str(&fs::read_to_string(client.join("rat.lock"))?)?;
    let locked = used["package"].as_array().context("no packages")?;
    ensure!(locked.len() == packages.len(), "incomplete client lock");

    // Den packages carry Rust sources, not Cargo manifests. Bring the verified
    // files into a new host build and supply only the manifests and host code.
    let host = home.join("host");
    fs::create_dir_all(host.join("tools"))?;
    for file in ["Cargo.toml", "Cargo.lock", "rat.toml", "tools/check-rox.rs"] {
        fs::copy(root.join(file), host.join(file))?;
    }
    for (&name, &(version, path)) in &packages {
        let info: Value = serde_json::from_str(&rat(&client, &["info", name, "--json"])?)?;
        let release = &info["versions"][0];
        ensure!(
            info["name"] == name
                && release["version"] == version
                && release["proof"]["by"] == "den"
                && release["proof"]["rattle"] == RATTLE,
            "missing Den proof for {name}"
        );
        let entry = locked
            .iter()
            .find(|p| p["name"].as_str() == Some(name))
            .context("missing lock entry")?;
        ensure!(
            entry["source"].as_str() == Some("den")
                && entry["version"].as_str() == Some(version)
                && entry["sha256"].as_str() == release["sha256"].as_str(),
            "wrong archive for {name}"
        );
        let src = root.join("crates").join(path);
        let vendor = client.join("vendor").join(name);
        let mut expected = BTreeMap::new();
        for file in [
            "src/lib.rs",
            "rat.toml",
            "proofs/Lib.antt",
            "LICENSE",
            "NOTICE",
        ] {
            expected.insert(PathBuf::from(file), fs::read(src.join(file))?);
        }
        ensure!(
            files(&vendor)? == expected,
            "{name} differs from the source used by Cargo"
        );
        let dest = host.join("crates").join(path);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::rename(vendor, dest.as_path())?;
        fs::copy(src.join("Cargo.toml"), dest.join("Cargo.toml"))?;
        println!("{name} {version} · Den proof and all archive bytes checked");
    }
    let result: Value = serde_json::from_str(&rat(
        &client,
        &["--offline", "prove", "--locked", "--json"],
    )?)?;
    let rows = result["packages"].as_array().context("proof results")?;
    ensure!(
        result["rattle"] == RATTLE && rows.len() == packages.len() + 1,
        "incomplete client proof"
    );
    for name in packages.keys().copied().chain(["rats_client"]) {
        ensure!(
            rows.iter()
                .any(|p| p["name"] == name && p["proved"] == true),
            "client missed {name}"
        );
    }
    let printed = rat(&client, &["--offline", "run", "--locked"])?;
    ensure!(
        printed.trim() == "read bit 2 return true complete true partial false",
        "unexpected result {printed}"
    );
    print!("{printed}");
    let checked = run(Command::new(env!("CARGO"))
        .current_dir(&host)
        .env("CARGO_TARGET_DIR", home.join("target"))
        .args([
            "run",
            "--offline",
            "--quiet",
            "--locked",
            "--bin",
            "check-rox",
        ]))?;
    print!("{checked}");
    Ok(())
}
