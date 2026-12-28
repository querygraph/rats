#!/usr/bin/env python3
"""Check the Rats crates or a single self-contained Rust source with Rox.

Each public function needs one or more one-line //@ ensures rules.
--read checks a saved report for consistency. It cannot authenticate a proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parents[1]
RATTLE = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
PROVER = "61271a2f4dd96f98f664ed7c5f99656b859fc3d1ad75fe636ee6a3796291854f"
TARGET = "x86_64-unknown-linux-gnu"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def crates():
    """Every Rat member should be a complete, independent Cargo library."""
    members = tomllib.loads((ROOT / "rat.toml").read_text())["workspace"]["members"]
    require(members and len(members) == len(set(members)), "missing or repeated member")
    return [ROOT / path for path in members]


def contracts(data):
    # Deliberately a small convention, not a Rust parser. Rox parses the source.
    rows = {}
    pending = []
    for line, text in enumerate(data.decode("utf-8").splitlines(), 1):
        if text.startswith("//@ ensures "):
            pending.append({"line": line, "text": text[4:], "proved": "yes"})
        elif text.lstrip().startswith("//@"):
            raise ValueError(f"unsupported rule at line {line}")
        elif match := re.match(r"^pub fn (\w+)\(", text):
            name = match[1]
            require(name not in rows, f"duplicate function {name}")
            require(pending, f"missing rules for {name}")
            rows[name] = (line, pending)
            pending = []
        elif re.match(r"^\s*(?:pub\S*\s+)?(?:(?:unsafe|async|const)\s+)*fn\b", text):
            raise ValueError(f"unsupported signature at line {line}")
    require(rows and not pending, "no functions or unattached rules")
    return rows


def verify(source, data, report, manifest=None):
    digest = hashlib.sha256(data).hexdigest()
    hashes = {source.name: digest}
    unit = None
    if manifest is not None:
        hashes["../Cargo.toml"] = hashlib.sha256(manifest).hexdigest()
        package = tomllib.loads(manifest.decode())["package"]
        unit = f"{package['name']} {package['version']}"
    require(report["format"] == "rox-check-1", "expected a full Rox report")
    require(report["refused"] == [], f"Rox refused code or rules: {report['refused']}")
    require(report["aside"] == [], "Rox set code aside")
    require(report["sources"] == hashes, "wrong source or stale report")
    require(report["target"] == TARGET and report["features"] == [], "wrong target or features")
    require(report["uses"] == [] and not report.get("workspace"), "unexpected dependencies")
    proof = report["verification"]
    require(proof["rattle"] == RATTLE and proof["prover_sha256"] == PROVER, "wrong prover")
    require(proof["fresh"] is True and proof["cache_hits"] == 0, "expected a fresh run")
    require(proof["ends"] is True and proof.get("selected_file") == (None if unit else source.name), "wrong scope")
    require(proof["build_scripts"] is False and proof["examples"] is False, "extra inputs")

    expected = contracts(data)
    rows = report["functions"]
    require([r["name"] for r in rows] == list(expected), "wrong list of functions")
    portable = []
    for row in rows:
        name = row["name"]
        line, rules = expected[name]
        require(row["file"] == source.name and row["line"] == line, f"wrong location for {name}")
        require(row["assumes_type_parameters"] is False, f"assumptions for {name}")
        require((row["safe"], row["panics"], row["ends"]) == ("yes", "never", "yes"),
                f"partial result for {name}")
        require(row["rules"] == rules, f"missing, changed or unproved rule for {name}")

        # A compact green verdict on its own can silently omit a refused rule.
        obligations = ["safe", "never panics", "ends"] + [rule["text"] for rule in rules]
        portable.append({
            "function": name, "file": "src/lib.rs" if unit else source.name,
            "line": line, "verdict": "proved",
            "given": [], "why": [],
            "asked": [{"text": text, "verdict": "proved"} for text in obligations],
        })
    verdicts = {"format": "verdicts-1", "tool": "rox", "functions": portable}
    if unit:
        verdicts["unit"] = unit
    require(report["verdicts"] == verdicts,
            "portable verdicts disagree with the full report")
    count = sum(len(rules) for _, rules in expected.values())
    return f"{unit or source.name} {digest} · {len(rows)} safe, nonpanicking, terminating functions · {count} rules"


def run(rox, source, data, crate=None):
    with tempfile.TemporaryDirectory() as tmp:
        # Only a single-file experiment needs isolation from Cargo.
        copy = source if crate else Path(tmp) / source.name
        if not crate:
            copy.write_bytes(data)
        cmd = [rox, "check", "--ends", "--fresh", str(crate or copy), "--minutes", "3", "--json"]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, timeout=600)
        require(data == source.read_bytes() == copy.read_bytes(), "source changed during verification")
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group()
    target.add_argument("source", type=Path, nargs="?", help="one isolated Rust source")
    target.add_argument("--crate", type=Path, help="a crate folder including Cargo.toml")
    parser.add_argument("--rox", default=os.getenv("ROX", "rox"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--read", type=Path, help="check one saved report without running Rox")
    mode.add_argument("--out", type=Path, help="save a fresh report to a new file")
    opts = parser.parse_args()
    if (opts.read or opts.out) and not (opts.source or opts.crate):
        parser.error("--read and --out require a single target")
    if opts.out and opts.out.exists():
        parser.error(f"{opts.out} already exists")
    for crate in [opts.crate] if opts.source or opts.crate else crates():
        source = crate / "src/lib.rs" if crate else opts.source
        manifest = (crate / "Cargo.toml").read_bytes() if crate else None
        data = source.read_bytes()
        if opts.read:
            raw = opts.read.read_bytes()
        else:
            result = run(opts.rox, source, data, crate)
            raw = result.stdout
            require(result.returncode == 0,
                    f"Rox exited {result.returncode}: {raw[:2000].decode(errors='replace')}")
        if crate:
            require(manifest == (crate / "Cargo.toml").read_bytes(), "manifest changed during verification")
        summary = verify(source, data, json.loads(raw), manifest)
        if opts.out:
            with opts.out.open("xb") as stream:
                stream.write(raw)
        print("saved report" if opts.read else "fresh proof", summary, flush=True)


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError, subprocess.TimeoutExpired) as error:
        raise SystemExit(f"check-rox: {error}")
