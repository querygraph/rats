//! Probe the boundary between confined Rust and native host code. No
//! production module depends on these experiments or gets an IO grant.
mod common;

use serde_json::json;
use std::{fs, path::PathBuf};

#[test]
#[ignore = "requires rat with the pinned Rattle toolchain"]
fn compatibility() {
    let mut rows = Vec::new();
    for (name, src, expected_error) in [
        (
            "maps and sets",
            "use std::collections::{BTreeSet,BTreeMap}; pub fn keys(m:BTreeMap<String,u8>)->BTreeSet<String>{m.into_keys().collect()}",
            None,
        ),
        (
            "filesystem",
            "pub fn source(path:&str)->bool{std::fs::read_to_string(path).is_ok()}",
            Some("std::fs::read_to_string"),
        ),
        (
            "process launch",
            "pub fn child()->bool{std::process::Command::new(\"example\").status().is_ok()}",
            Some("nothing named `Command`"),
        ),
        (
            "timeout clock",
            "pub fn clock()->u128{std::time::Instant::now().elapsed().as_millis()}",
            Some("Instant::now"),
        ),
    ] {
        let (proved, log) = common::probe("pub mod feature;\n", Some(src));
        assert_eq!(proved, expected_error.is_none(), "{name}: {log}");
        if let Some(error) = expected_error {
            assert!(
                log.contains(error) && log.contains("src/feature.rs"),
                "{name}: {log}"
            );
        }
        let result = if proved { "accepted" } else { "rejected" };
        println!("{name}: {result}");
        rows.push(json!({"name":name,"result":result,"log":log,"feature":src}));
    }

    let explicit = "#![dialect(Rust)]\n#[unconfined]\npub fn host(path:&str)->bool { let _start=std::time::Instant::now(); std::fs::read_to_string(path).is_ok() }\n";
    let (proved, log) = common::probe(explicit, None);
    assert!(proved, "{log}");
    rows.push(
        json!({"name":"I/O explicitly allowed","result":"accepted","log":log,"feature":explicit}),
    );
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| "target".into());
    fs::create_dir_all(&target).unwrap();
    let report = json!({"rattle":common::RATTLE,"probes":rows});
    fs::write(
        target.join("rattle.json"),
        serde_json::to_vec_pretty(&report).unwrap(),
    )
    .unwrap();
}
