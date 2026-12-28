//! Run Rox on a complete Rats crate or a single isolated Rust file.
//! A stored report can be checked for consistency, never authenticated by rereading it.
use anyhow::{Context, Result, bail, ensure};
use clap::Parser;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    ffi::OsString,
    fs::{self, File},
    io::{Read, Seek, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

#[cfg(test)]
#[path = "rox-tests.rs"]
mod tests;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const RATTLE: &str = "3237c1496bb7566637d2bacf51c67d8c984d4e56";
const PROVER: &str = "61271a2f4dd96f98f664ed7c5f99656b859fc3d1ad75fe636ee6a3796291854f";
const TARGET: &str = "x86_64-unknown-linux-gnu";

#[derive(Parser)]
#[command(about = "Prove all Rats crates, one crate, or one isolated source with Rox")]
struct Options {
    /// Isolate this source from its Cargo workspace.
    #[arg(conflicts_with = "crate_dir")]
    source: Option<PathBuf>,
    /// Check the entire library, including its Cargo manifest.
    #[arg(long = "crate")]
    crate_dir: Option<PathBuf>,
    #[arg(long, env = "ROX", default_value = "rox")]
    rox: OsString,
    /// Validate a single saved report without invoking Rox.
    #[arg(long, conflicts_with = "out")]
    read: Option<PathBuf>,
    /// Write a successful fresh report to a new file.
    #[arg(long)]
    out: Option<PathBuf>,
}

fn sha(data: &str) -> String {
    format!("{:x}", Sha256::digest(data.as_bytes()))
}

fn members() -> Result<Vec<PathBuf>> {
    let rat: toml::Value = toml::from_str(&fs::read_to_string(Path::new(ROOT).join("rat.toml"))?)?;
    let mut paths = Vec::new();
    for member in rat
        .get("workspace")
        .and_then(|w| w.get("members"))
        .and_then(toml::Value::as_array)
        .context("no workspace members")?
    {
        let path = Path::new(ROOT).join(member.as_str().context("invalid workspace member")?);
        ensure!(!paths.contains(&path), "duplicate workspace member");
        paths.push(path);
    }
    ensure!(!paths.is_empty(), "empty workspace");
    Ok(paths)
}

struct Contract {
    name: String,
    line: usize,
    rules: Vec<Value>,
}

/// Match contiguous one-line clauses to actual Rust function definitions.
/// A forgotten or unsupported annotation must never vanish from the check.
fn contracts(source: &str) -> Result<Vec<Contract>> {
    let lines: Vec<_> = source.lines().collect();
    let mut result = Vec::new();
    let mut attached = 0;
    for item in syn::parse_file(source)?.items {
        let func = match item {
            syn::Item::Fn(f) => f,
            syn::Item::Const(_) | syn::Item::Struct(_) | syn::Item::Use(_) | syn::Item::Type(_) => {
                continue;
            }
            _ => bail!("expected self-contained free functions, types and constants"),
        };
        let name = func.sig.ident.to_string();
        let span: proc_macro2::Span = func.sig.fn_token.span;
        let line = span.start().line;
        ensure!(
            matches!(func.vis, syn::Visibility::Public(_)),
            "expected pub fn {name}"
        );
        ensure!(
            !result.iter().any(|c: &Contract| c.name == name),
            "duplicate function {name}"
        );
        let mut rules = Vec::new();
        for (i, raw) in lines[..line - 1].iter().enumerate().rev() {
            let Some(text) = raw.strip_prefix("//@ ") else {
                break;
            };
            ensure!(
                text.starts_with("ensures "),
                "unsupported rule on line {}",
                i + 1
            );
            rules.push(json!({"line":i+1,"text":text,"proved":"yes"}));
        }
        ensure!(!rules.is_empty(), "missing rules for {name}");
        rules.reverse();
        attached += rules.len();
        result.push(Contract { name, line, rules });
    }
    ensure!(!result.is_empty(), "no functions");
    ensure!(
        attached
            == lines
                .iter()
                .filter(|s| s.trim_start().starts_with("//@"))
                .count(),
        "unattached or unsupported rule"
    );
    Ok(result)
}

#[derive(PartialEq)]
struct Input {
    path: PathBuf,
    source: String,
    manifest: Option<String>,
}

impl Input {
    fn load(path: &Path, whole: bool) -> Result<Self> {
        let root = if whole {
            path.join("src/lib.rs")
        } else {
            path.to_owned()
        };
        let source =
            fs::read_to_string(&root).with_context(|| format!("read {}", root.display()))?;
        let manifest = whole
            .then(|| fs::read_to_string(path.join("Cargo.toml")))
            .transpose()?;
        Ok(Self {
            path: path.to_owned(),
            source,
            manifest,
        })
    }

    fn verify(&self, report: &Value) -> Result<String> {
        let whole = self.manifest.is_some();
        let file = if whole {
            "lib.rs"
        } else {
            self.path
                .file_name()
                .and_then(|n| n.to_str())
                .context("expected a Rust filename")?
        };
        let mut hashes = json!({(file):sha(&self.source)});
        let mut portable = json!({"format":"verdicts-1","tool":"rox"});
        if let Some(text) = &self.manifest {
            hashes["../Cargo.toml"] = json!(sha(text));
            let cargo: toml::Value = toml::from_str(text)?;
            let package = cargo.get("package").context("missing package")?;
            let name = package
                .get("name")
                .and_then(toml::Value::as_str)
                .context("missing package name")?;
            let version = package
                .get("version")
                .and_then(toml::Value::as_str)
                .context("missing package version")?;
            portable["unit"] = json!(format!("{name} {version}"));
        }
        ensure!(
            report["format"] == "rox-check-1",
            "expected a full Rox report"
        );
        ensure!(
            report["refused"] == json!([]),
            "refused code or rules: {}",
            report["refused"]
        );
        ensure!(report["aside"] == json!([]), "Rox set code aside");
        ensure!(
            report["sources"] == hashes,
            "wrong source, changed manifest or stale report"
        );
        ensure!(
            report["target"] == TARGET && report["features"] == json!([]),
            "wrong target or features"
        );
        ensure!(
            report["uses"] == json!([]) && report.get("workspace").is_none_or(|v| v == &json!({})),
            "unexpected dependencies"
        );
        let proof = &report["verification"];
        ensure!(
            proof["rattle"] == RATTLE && proof["prover_sha256"] == PROVER,
            "wrong prover"
        );
        ensure!(
            proof["fresh"] == true && proof["cache_hits"] == 0,
            "expected a fresh run"
        );
        ensure!(
            proof["ends"] == true && proof["selected_file"] == json!((!whole).then_some(file)),
            "wrong scope"
        );
        ensure!(
            proof["examples"] == false && proof["build_scripts"] == false,
            "extra inputs"
        );

        let rows = report["functions"]
            .as_array()
            .context("missing function table")?;
        let expected = contracts(&self.source)?;
        ensure!(rows.len() == expected.len(), "missing or extra function");
        let mut functions = Vec::new();
        let mut count = 0;
        let mut ready = true;
        let mut rejected = Vec::new();
        for (row, Contract { name, line, rules }) in rows.iter().zip(expected) {
            ensure!(
                row["name"] == name && row["line"] == line && row["file"] == file,
                "wrong identity or location for {name}"
            );
            ensure!(
                row["assumes_type_parameters"] == false,
                "assumptions for {name}"
            );
            // Only exact matches count. Repeating one green row cannot replace
            // a different rule, even when the totals in the report are equal.
            let reported = row["rules"].as_array().context("missing rule table")?;
            let proved = reported.iter().zip(&rules).filter(|(a, b)| a == b).count();
            let complete =
                rats_script::complete(rules.len() as u64, reported.len() as u64, proved as u64);
            let ok = rats_script::accept(
                row["safe"] == "yes",
                row["panics"] == "never",
                row["ends"] == "yes",
                complete,
            );
            ready = rats_script::advance(ready, ok);
            if !ok {
                rejected.push(name.clone());
            }
            count += rules.len();
            let asked: Vec<_> = ["safe", "never panics", "ends"]
                .into_iter()
                .chain(rules.iter().map(|rule| rule["text"].as_str().unwrap()))
                .map(|text| json!({"text":text,"verdict":"proved"}))
                .collect();
            functions.push(json!({
                "file":if whole {"src/lib.rs"} else {file}, "function":name, "line":line,
                "verdict":"proved", "given":[], "asked":asked, "why":[]
            }));
        }
        ensure!(ready, "incomplete proof for {}", rejected.join(", "));
        portable["functions"] = Value::Array(functions);
        ensure!(
            report["verdicts"] == portable,
            "portable verdicts disagree with the full report"
        );
        let label = portable["unit"].as_str().unwrap_or(file);
        Ok(format!(
            "{label} {} · {} safe, nonpanicking, terminating functions · {count} rules",
            sha(&self.source),
            rows.len()
        ))
    }

    fn run(&self, rox: &OsString) -> Result<(ExitStatus, Vec<u8>)> {
        let tmp = tempfile::tempdir()?;
        let whole = self.manifest.is_some();
        let target = if whole {
            self.path.clone()
        } else {
            let copy = tmp
                .path()
                .join(self.path.file_name().context("missing filename")?);
            fs::write(&copy, &self.source)?;
            copy
        };
        // A long report must not block on the capacity of a pipe while we wait.
        let mut capture = tempfile::tempfile()?;
        let mut child = Command::new(rox)
            .args(["check", "--ends", "--fresh"])
            .arg(&target)
            .args(["--minutes", "3", "--json"])
            .stdout(Stdio::from(capture.try_clone()?))
            .spawn()
            .context("start Rox")?;
        let Some(status) = child.wait_timeout(Duration::from_secs(600))? else {
            let _ = child.kill();
            child.wait()?;
            bail!("Rox timed out");
        };
        ensure!(
            self == &Self::load(&self.path, whole)?,
            "inputs changed during verification"
        );
        if !whole {
            ensure!(
                self.source == fs::read_to_string(target)?,
                "isolated file changed"
            );
        }
        capture.rewind()?;
        let mut raw = Vec::new();
        capture.read_to_end(&mut raw)?;
        Ok((status, raw))
    }
}

fn main() -> Result<()> {
    let opts = Options::parse();
    let whole = opts.source.is_none();
    let paths = match opts.source.or(opts.crate_dir) {
        Some(path) => vec![path],
        None => {
            ensure!(
                opts.read.is_none() && opts.out.is_none(),
                "--read or --out needs a single target"
            );
            members()?
        }
    };
    if let Some(out) = &opts.out {
        ensure!(!out.try_exists()?, "{} already exists", out.display());
    }
    for path in paths {
        let input = Input::load(&path, whole)?;
        let (kind, raw) = if let Some(saved) = &opts.read {
            ("saved report", fs::read(saved)?)
        } else {
            let (status, raw) = input.run(&opts.rox)?;
            ensure!(
                status.success(),
                "Rox {status}: {}",
                String::from_utf8_lossy(&raw[..raw.len().min(1500)])
            );
            ("fresh proof", raw)
        };
        let summary = input.verify(&serde_json::from_slice(&raw)?)?;
        if let Some(out) = &opts.out {
            File::create_new(out)?.write_all(&raw)?;
        }
        println!("{kind} {summary}");
    }
    Ok(())
}
