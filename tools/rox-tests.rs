//! The synthetic report is a unit-test fixture. Live controls use the actual prover.
use super::*;

fn fixture() -> (Input, Value) {
    let source = "//@ ensures result == bit\npub fn keep(bit: bool) -> bool { bit }\n";
    let manifest = "[package]\nname = \"rats-sample\"\nversion = \"0.1.0\"\n";
    let input = Input {
        path: PathBuf::from("sample"),
        source: source.into(),
        manifest: Some(manifest.into()),
    };
    let rule = "ensures result == bit";
    let asked =
        ["safe", "never panics", "ends", rule].map(|text| json!({"text":text, "verdict":"proved"}));
    let report = json!({
        "format":"rox-check-1", "sources":{"lib.rs":sha(source),"../Cargo.toml":sha(manifest)},
        "target":"x86_64-unknown-linux-gnu", "features":[], "uses":[], "refused":[], "aside":[],
        "verification":{"rattle":RATTLE, "prover_sha256":PROVER, "ends":true,
                        "fresh":true, "cache_hits":0, "build_scripts":false, "examples":false},
        "functions":[{"name":"keep", "file":"lib.rs", "line":2, "assumes_type_parameters":false,
                      "safe":"yes", "panics":"never", "ends":"yes",
                      "rules":[{"text":rule, "proved":"yes", "line":1}]}],
        "verdicts":{"format":"verdicts-1", "tool":"rox", "unit":"rats-sample 0.1.0",
                    "functions":[{"file":"src/lib.rs", "function":"keep", "line":2,
                                  "verdict":"proved", "given":[], "why":[], "asked":asked}]}
    });
    (input, report)
}

#[test]
fn stale_source_or_manifest() {
    let (mut input, report) = fixture();
    input.verify(&report).unwrap();
    input.source.push('\n');
    assert!(input.verify(&report).is_err());
    input.source.pop();
    input.manifest.as_mut().unwrap().push('\n');
    assert!(input.verify(&report).is_err());
}

#[test]
fn partial_success_cannot_stand_for_the_whole_crate() {
    let (input, valid) = fixture();
    for (pointer, value) in [
        ("/functions", json!([])),
        ("/functions/0/safe", json!("yes, if")),
        ("/functions/0/panics", json!("sometimes")),
        ("/functions/0/ends", json!("unknown")),
        ("/functions/0/assumes_type_parameters", json!(true)),
        ("/functions/0/rules", json!([])),
        ("/functions/0/rules/0/proved", json!("no")),
        ("/functions/0/rules/0/line", json!(2)),
        ("/functions/0/rules/0/text", json!("ensures true")),
        ("/refused", json!([{"line":1}])),
        ("/aside", json!(["keep"])),
        ("/target", json!("other")),
        ("/uses", json!(["other"])),
        ("/verification/rattle", json!("other")),
        ("/verification/prover_sha256", json!("other")),
        ("/verification/fresh", json!(false)),
        ("/verification/cache_hits", json!(1)),
        ("/verification/ends", json!(false)),
        ("/verdicts/unit", json!("other 0.1.0")),
        ("/verdicts/functions/0/asked", json!([])),
        ("/verdicts/functions/0/verdict", json!("unknown")),
    ] {
        let mut changed = valid.clone();
        *changed.pointer_mut(pointer).unwrap() = value;
        assert!(
            input.verify(&changed).is_err(),
            "accepted change to {pointer}"
        );
    }
    let mut selected = valid;
    selected["verification"]["selected_file"] = json!("lib.rs");
    assert!(input.verify(&selected).is_err());
}

#[test]
fn repeating_a_proved_rule_cannot_cover_a_missing_one() {
    let (mut input, mut report) = fixture();
    input.source.insert_str(0, "//@ ensures bit ==> result\n");
    report["sources"]["lib.rs"] = json!(sha(&input.source));
    let row = &mut report["functions"][0];
    row["line"] = json!(3);
    row["rules"] = json!([
        {"text":"ensures bit ==> result","line":1,"proved":"yes"},
        {"text":"ensures result == bit","line":2,"proved":"yes"}
    ]);
    let portable = &mut report["verdicts"]["functions"][0];
    portable["line"] = json!(3);
    portable["asked"].as_array_mut().unwrap().insert(
        3,
        json!({"text":"ensures bit ==> result", "verdict":"proved"}),
    );
    input.verify(&report).unwrap();
    report["functions"][0]["rules"][1] = report["functions"][0]["rules"][0].clone();
    assert!(input.verify(&report).is_err());
}

#[test]
fn single_file_and_crate_reports_are_distinct() {
    let (mut input, mut report) = fixture();
    input.path = PathBuf::from("lib.rs");
    input.manifest = None;
    assert!(input.verify(&report).is_err());
    report["sources"]
        .as_object_mut()
        .unwrap()
        .remove("../Cargo.toml");
    report["verification"]["selected_file"] = json!("lib.rs");
    report["verdicts"].as_object_mut().unwrap().remove("unit");
    report["verdicts"]["functions"][0]["file"] = json!("lib.rs");
    input.verify(&report).unwrap();
}

#[test]
fn reject_unattached_rules_and_unchecked_functions() {
    let src = fixture().0.source;
    for data in [
        format!("{src}//@ ensures true\n"),
        format!("{src}pub fn missing() {{}}\n"),
        src.replace("ensures", "requires"),
        src.replace("pub fn", "fn"),
        format!("{src}{src}"),
        "/*\n//@ ensures true\npub fn ghost() {}\n*/".into(),
    ] {
        assert!(contracts(&data).is_err(), "accepted {data}");
    }
}

fn manifest(path: &Path) -> toml::Value {
    toml::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

#[test]
fn same_libraries_and_names_in_cargo_and_rat() {
    use std::collections::BTreeSet;
    let root = Path::new(ROOT);
    let cargo = manifest(&root.join("Cargo.toml"));
    assert_eq!(cargo["package"]["publish"].as_bool(), Some(false));
    assert!(
        cargo["package"]["name"]
            .as_str()
            .unwrap()
            .starts_with("rats-")
    );
    let dirs = BTreeSet::from_iter(members().unwrap());
    let rust: BTreeSet<_> = cargo["workspace"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| root.join(m.as_str().unwrap()))
        .collect();
    let disk: BTreeSet<_> = fs::read_dir(root.join("crates"))
        .unwrap()
        .map(|d| d.unwrap().path())
        .filter(|p| p.join("Cargo.toml").exists())
        .collect();
    assert_eq!(dirs, rust);
    assert_eq!(dirs, disk);
    let lock = manifest(&root.join("rat.lock"));
    assert_eq!(lock["rattle"].as_str(), Some(RATTLE));
    for folder in dirs {
        let cargo = manifest(&folder.join("Cargo.toml"));
        let rat = manifest(&folder.join("rat.toml"));
        let name = cargo["package"]["name"].as_str().unwrap();
        assert_eq!(
            name,
            format!("rats-{}", folder.file_name().unwrap().to_str().unwrap())
        );
        assert!(name.split('-').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        }));
        assert_eq!(cargo["package"]["publish"].as_bool(), Some(false));
        assert_eq!(
            cargo["lints"]["rust"]["unsafe_code"].as_str(),
            Some("forbid")
        );
        assert_eq!(
            rat["package"]["name"].as_str().unwrap(),
            name.replace('-', "_")
        );
        assert_eq!(rat["package"]["version"], cargo["package"]["version"]);
        assert_eq!(rat["package"]["root"].as_str(), Some("src/lib.rs"));
        assert!(
            lock["members"]
                .as_array()
                .unwrap()
                .contains(&rat["package"]["name"])
        );
        assert_eq!(
            fs::read(folder.join("proofs/Lib.antt")).unwrap(),
            include_bytes!("../crates/layout/proofs/Lib.antt")
        );
    }
}

#[test]
fn rule_inventory_changes_need_review() {
    for path in members().unwrap() {
        let input = Input::load(&path, true).unwrap();
        let rules = contracts(&input.source).unwrap();
        let counts = rules
            .iter()
            .map(|c| (c.name.as_str(), c.rules.len()))
            .collect::<Vec<_>>();
        let expected = match path.file_name().unwrap().to_str().unwrap() {
            "script" => (vec![("complete", 2), ("accept", 2), ("advance", 2)], 0, 3),
            "flow" => (
                vec![
                    ("sequence", 2),
                    ("choice", 1),
                    ("switch_exit", 2),
                    ("loop_exit", 2),
                ],
                0,
                15,
            ),
            "layout" => (
                vec![
                    ("word", 2),
                    ("shift_ok", 2),
                    ("source_bit", 8),
                    ("shift_block", 2),
                    ("order", 2),
                ],
                5,
                17,
            ),
            name => panic!("missing rule inventory for {name}"),
        };
        assert_eq!(
            (
                counts,
                input.source.matches("//% requires ").count(),
                input.source.matches("//% ensures ").count()
            ),
            expected
        );
    }
}

#[test]
#[ignore = "requires Rox and the pinned prover"]
fn refused_rule_and_broken_shift() -> Result<()> {
    let rox = std::env::var_os("ROX").unwrap_or_else(|| "rox".into());
    let source = include_str!("../crates/layout/src/lib.rs");
    for (good, bad, refused) in [
        (
            "!left && out + count < width ==>",
            "!left && count < width - out ==>",
            true,
        ),
        ("if out < count {", "if out <= count {", false),
    ] {
        assert_eq!(source.matches(good).count(), 1);
        let tmp = tempfile::tempdir()?;
        let path = tmp.path().join("lib.rs");
        fs::write(&path, source.replacen(good, bad, 1))?;
        let input = Input::load(&path, false)?;
        let (status, raw) = input.run(&rox)?;
        assert_eq!(status.code(), Some(1), "{bad}");
        let proof: Value = serde_json::from_slice(&raw)?;
        assert_eq!(proof["sources"], json!({"lib.rs":sha(&input.source)}));
        if refused {
            assert_eq!(proof["refused"].as_array().unwrap().len(), 1);
            assert!(
                proof["refused"][0]["message"]
                    .as_str()
                    .unwrap()
                    .contains("unsigned subtraction")
            );
        } else {
            assert_eq!(proof["refused"], json!([]));
            let row = proof["functions"]
                .as_array()
                .unwrap()
                .iter()
                .find(|r| r["name"] == "source_bit")
                .unwrap();
            assert!(row["rules"].as_array().unwrap().iter().any(
                |r| r["proved"] == "no" && r["text"].as_str().unwrap().contains("count <= out")
            ));
        }
        assert!(input.verify(&proof).is_err());
    }
    Ok(())
}
