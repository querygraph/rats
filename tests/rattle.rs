//! Prove contracts on the same function bodies Cargo uses. Only lines with
//! the //% marker become Rattle declarations. The //@ lines belong to Rox.
//! Run with cargo test --locked --test rattle -- --ignored --nocapture.
mod common;

const LAYOUT: &str = include_str!("../crates/layout/src/lib.rs");
const FLOW: &str = include_str!("../crates/flow/src/lib.rs");
const SCRIPT: &str = include_str!("../crates/script/src/lib.rs");

fn contracts(rust: &str) -> String {
    let mut out = String::from("#![dialect(Rust)]\n");
    for line in rust.lines() {
        if let Some(rule) = line.strip_prefix("//% ") {
            assert!(
                rule == "#[total]" || rule.starts_with("ensures ") || rule.starts_with("requires "),
                "unexpected Rattle annotation: {line}"
            );
            out.push_str(rule);
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

#[test]
fn contracts_keep_the_native_bodies() {
    for source in [LAYOUT, FLOW, SCRIPT] {
        let annotated = contracts(source);
        let mut total = false;
        let mut postcondition = false;
        let mut signatures = 0;
        for (native, checked) in source.lines().zip(annotated.lines().skip(1)) {
            if checked == "#[total]" {
                total = true;
            } else if native.starts_with("pub fn ") {
                assert!(total, "missing #[total] for {native}");
                total = false;
                signatures += 1;
                postcondition = false;
            } else if checked.starts_with("ensures ") {
                postcondition = true;
            } else if native == "{" {
                assert!(postcondition, "missing postcondition");
            }
            assert_eq!(checked, native.strip_prefix("//% ").unwrap_or(native));
        }
        assert!(signatures > 0);
        assert_eq!(annotated.lines().count(), source.lines().count() + 1);
    }
}

/// Rat limits the log length. For long counterexamples the goal name and
/// tactic diagnosis survive even when the initial error line is missing.
fn prove(source: &str, failed_goal: Option<&str>) {
    let (proved, log) = common::probe(source, None);
    assert_eq!(proved, failed_goal.is_none(), "{log}");
    if let Some(goal) = failed_goal {
        assert!(
            (log.contains("the goal does not follow.")
                || log.contains("has goals that its tactic doesn't prove"))
                && log.contains(&format!(
                    "from Rattle.rats_probe.crate.needs use {goal}-goal"
                )),
            "expected failure of {goal}\n{log}"
        );
    }
}

fn check_mutation(rust: &str, good: &str, bad: &str, goal: &str) {
    let original = contracts(rust);
    assert_eq!(original.matches(good).count(), 1, "mutation site changed");
    prove(&original, None);
    prove(&original.replacen(good, bad, 1), Some(goal));
}

#[test]
#[ignore = "requires rat with the pinned Rattle toolchain"]
fn layout_contracts() {
    check_mutation(
        LAYOUT,
        "if out < count",
        "if out <= count",
        "source_bit-returns-clause-low",
    );
}

#[test]
#[ignore = "requires rat with the pinned Rattle toolchain"]
fn flow_contracts() {
    check_mutation(
        FLOW,
        "next: a.next && b.next",
        "next: a.next || b.next",
        "sequence-returns-clause-next_path",
    );
}

#[test]
#[ignore = "requires rat with the pinned Rattle toolchain"]
fn script_contracts() {
    check_mutation(
        SCRIPT,
        "&& proved == reported\n}",
        "&& proved <= reported\n}",
        "complete-returns-clause-exact",
    );
}
