"""No prover needed. The tiny report below is a test fixture, never evidence."""
import copy
import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile
import tomllib
import unittest


ROOT = Path(__file__).resolve().parents[1]
rox = runpy.run_path(str(ROOT / "tools/check-rox.py"))
LIB = Path("lib.rs")
SOURCE = b"//@ ensures result == bit\npub fn keep(bit: bool) -> bool { bit }\n"
MANIFEST = b'[package]\nname = "rats-sample"\nversion = "0.1.0"\n'
RULE = "ensures result == bit"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def report():
    return {
        "format": "rox-check-1", "sources": {"lib.rs": sha(SOURCE), "../Cargo.toml": sha(MANIFEST)},
        "target": "x86_64-unknown-linux-gnu", "features": [], "uses": [], "refused": [], "aside": [],
        "verification": {
            "rattle": rox["RATTLE"], "prover_sha256": rox["PROVER"], "ends": True,
            "fresh": True, "cache_hits": 0, "build_scripts": False, "examples": False,
        },
        "functions": [{
            "name": "keep", "file": "lib.rs", "line": 2, "assumes_type_parameters": False,
            "safe": "yes", "panics": "never", "ends": "yes",
            "rules": [{"text": RULE, "proved": "yes", "line": 1}],
        }],
        "verdicts": {
            "format": "verdicts-1", "tool": "rox", "unit": "rats-sample 0.1.0",
            "functions": [{
                "file": "src/lib.rs", "function": "keep", "line": 2, "verdict": "proved",
                "given": [], "why": [],
                "asked": [{"text": text, "verdict": "proved"}
                          for text in ["safe", "never panics", "ends", RULE]],
            }],
        },
    }


class ReportTests(unittest.TestCase):
    def test_stale_source_or_manifest(self):
        verify = rox["verify"]
        verify(LIB, SOURCE, report(), MANIFEST)
        for data, manifest in [(SOURCE + b"\n", MANIFEST), (SOURCE, MANIFEST + b"\n")]:
            with self.assertRaisesRegex(ValueError, "stale"):
                verify(LIB, data, report(), manifest)

    def test_partial_success_cannot_stand_for_the_whole_crate(self):
        valid = report()
        for path, value in [
            (("functions",), []),
            (("functions", 0, "safe"), "yes, if"),
            (("functions", 0, "panics"), "sometimes"),
            (("functions", 0, "ends"), "unknown"),
            (("functions", 0, "assumes_type_parameters"), True),
            (("functions", 0, "rules"), []),
            (("functions", 0, "rules", 0, "proved"), "no"),
            (("functions", 0, "rules", 0, "line"), 2),
            (("functions", 0, "rules", 0, "text"), "ensures true"),
            (("refused",), [{"line": 1}]),
            (("aside",), ["keep"]),
            (("target",), "other"),
            (("verification", "rattle"), "other"),
            (("verification", "prover_sha256"), "other"),
            (("verification", "fresh"), False),
            (("verification", "cache_hits"), 1),
            (("verification", "selected_file"), "lib.rs"),
            (("verification", "ends"), False),
            (("verdicts", "unit"), "other 0.1.0"),
            (("verdicts", "functions", 0, "asked"), []),
            (("verdicts", "functions", 0, "verdict"), "unknown"),
        ]:
            with self.subTest(path=path):
                changed = copy.deepcopy(valid)
                row = changed
                for key in path[:-1]:
                    row = row[key]
                row[path[-1]] = value
                with self.assertRaises(ValueError):
                    rox["verify"](LIB, SOURCE, changed, MANIFEST)

    def test_reject_unattached_rules_and_unchecked_functions(self):
        for data in [
            SOURCE + b"//@ ensures true\n",
            SOURCE + b"pub fn missing() {}\n",
            SOURCE.replace(b"ensures", b"requires"),
            SOURCE + SOURCE,
        ]:
            with self.assertRaises(ValueError):
                rox["contracts"](data)


class WorkspaceTests(unittest.TestCase):
    def test_same_libraries_and_names_in_cargo_and_rat(self):
        cargo = tomllib.loads((ROOT / "Cargo.toml").read_text())
        self.assertIs(cargo["package"]["publish"], False)
        self.assertTrue(cargo["package"]["name"].startswith("rats-"))
        dirs = set(rox["crates"]())
        self.assertEqual({ROOT / p for p in cargo["workspace"]["members"]}, dirs)
        self.assertEqual({p.parent for p in ROOT.glob("crates/*/Cargo.toml")}, dirs)
        lock = tomllib.loads((ROOT / "rat.lock").read_text())
        self.assertEqual(lock["rattle"], rox["RATTLE"])
        for folder in dirs:
            rust = tomllib.loads((folder / "Cargo.toml").read_text())
            rat = tomllib.loads((folder / "rat.toml").read_text())
            name = rust["package"]["name"]
            self.assertRegex(name, r"^rats-[a-z][a-z0-9]*(?:-[a-z0-9]+)*$")
            self.assertEqual(name, "rats-" + folder.name)
            self.assertIs(rust["package"]["publish"], False)
            self.assertEqual(rust["lints"]["rust"]["unsafe_code"], "forbid")
            self.assertEqual(rat["package"]["name"], name.replace("-", "_"))
            self.assertEqual(rat["package"]["version"], rust["package"]["version"])
            self.assertEqual(rat["package"]["root"], "src/lib.rs")
            self.assertIn(rat["package"]["name"], lock["members"])
            self.assertEqual((folder / "proofs/Lib.antt").read_bytes(),
                             (ROOT / "crates/layout/proofs/Lib.antt").read_bytes())

    def test_rule_inventory_changes_need_review(self):
        # Rox reads //@. Direct Rattle tests expand //%. Check both inventories.
        scope = {
            "flow": ({"sequence": 2, "choice": 1, "switch_exit": 2, "loop_exit": 2}, 0, 15),
            "layout": ({"word": 2, "shift_ok": 2, "source_bit": 8, "shift_block": 2, "order": 2}, 5, 17),
        }
        self.assertEqual({d.name for d in rox["crates"]()}, set(scope))
        for folder in rox["crates"]():
            data = (folder / "src/lib.rs").read_bytes()
            rules = rox["contracts"](data)
            counts = {name: len(rule) for name, (_, rule) in rules.items()}
            self.assertEqual((counts, data.count(b"//% requires "), data.count(b"//% ensures ")),
                             scope[folder.name])


@unittest.skipUnless(os.environ.get("RATS_LIVE_ROX") == "1", "requires Rox and its prover")
class LiveControls(unittest.TestCase):
    def test_refused_rule_and_broken_shift(self):
        source = ROOT / "crates/layout/src/lib.rs"
        data = source.read_bytes()
        for good, bad, refused in [
            (b"!left && out + count < width ==>", b"!left && count < width - out ==>", True),
            (b"if out < count {", b"if out <= count {", False),
        ]:
            with self.subTest(change=bad):
                self.assertEqual(data.count(good), 1)
                mutant = data.replace(good, bad)
                with tempfile.TemporaryDirectory() as tmp:
                    path = Path(tmp) / "lib.rs"
                    path.write_bytes(mutant)
                    result = rox["run"](os.getenv("ROX", "rox"), path, mutant)
                self.assertEqual(result.returncode, 1)
                proof = json.loads(result.stdout)
                self.assertEqual(proof["sources"], {"lib.rs": sha(mutant)})
                if refused:
                    self.assertEqual(len(proof["refused"]), 1)
                    self.assertIn("unsigned subtraction", proof["refused"][0]["message"])
                else:
                    self.assertEqual(proof["refused"], [])
                    row = next(f for f in proof["functions"] if f["name"] == "source_bit")
                    self.assertTrue(any(r["proved"] == "no" and "count <= out" in r["text"]
                                        for r in row["rules"]))
                with self.assertRaises(ValueError):
                    rox["verify"](LIB, mutant, proof)
