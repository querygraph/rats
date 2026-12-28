//! Give a checker of Lean exports files that it must accept or refuse.
//! Nothing in this script is proved. It was tested with BLean and with two fake checkers that must fail.
//!
//!   lean_checks suite DIR            -- CHECKER ARGS {}   every DIR/good/**.ndjson and DIR/bad/**.ndjson
//!   lean_checks names EXPORT...      -- CHECKER ARGS {}   names that a kernel knows, declared otherwise
//!   lean_checks terms EXPORT...      -- CHECKER ARGS {}   wrong arguments, domains and local bindings
//!   lean_checks blocks EXPORT...     -- CHECKER ARGS {}   inductive types with something wrong in one place
//!   lean_checks nested               -- CHECKER ARGS {}   long function types within each other
//!   lean_checks numerals EXPORT      -- CHECKER ARGS {}   built-in operations, each operand written in every way
//!
//! {} stands for the file. The checker must exit with 0 to accept, 1 to reject and 2 to decline. Before `--`:
//!   --also VAR=VALUE   run each file a second time with this in the environment
//!   --jobs N           files at once (4)
//!   --seconds N        time for one file (60)
//!   --declines         a decline is no failure; it is counted either way
//!   --keep DIR         keep the files with a wrong verdict there
//!   --says TEXT        what the checker says when it rejects a declaration, with {} for its name, as in "error: {}: ";
//!                      it must then name the right one, where the case has one (`terms` and `nested`)
//!
//! `names` and `terms` need small exports with Nat, Eq, Prod, PLift and their recursors, and `blocks` one of BLean's
//! tests/data/Blocks.lean. `numerals` takes what it needs from an export of Init.
//! It ends with 0 only if each case was judged exactly once in each run, as it should be.
#![forbid(unsafe_code)]
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, io, thread};

// ---- JSON. Numbers stay as they are written, since they can have any size.

#[derive(Clone, Debug, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    List(Vec<Json>),
    Map(BTreeMap<String, Json>),
}
use Json::{List, Map, Str};

fn num(n: u64) -> Json {
    Json::Num(n.to_string())
}
fn nums(ns: &[u64]) -> Json {
    List(ns.iter().map(|n| num(*n)).collect())
}
fn map<const N: usize>(items: [(&str, Json); N]) -> Json {
    Map(items.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

struct Reader<'a> {
    text: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn peek(&mut self) -> Option<u8> {
        while self
            .text
            .get(self.at)
            .is_some_and(|b| b.is_ascii_whitespace())
        {
            self.at += 1;
        }
        self.text.get(self.at).copied()
    }
    fn take(&mut self, b: u8) -> Option<()> {
        (self.peek()? == b).then(|| self.at += 1)
    }
    fn word(&mut self, w: &str, v: Json) -> Option<Json> {
        self.text[self.at..].starts_with(w.as_bytes()).then(|| {
            self.at += w.len();
            v
        })
    }
    fn hex(&mut self) -> Option<u32> {
        let s = std::str::from_utf8(self.text.get(self.at..self.at + 4)?).ok()?;
        self.at += 4;
        u32::from_str_radix(s, 16).ok()
    }
    fn string(&mut self) -> Option<String> {
        self.take(b'"')?;
        let mut out = Vec::new();
        loop {
            let b = *self.text.get(self.at)?;
            self.at += 1;
            match b {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let c = *self.text.get(self.at)?;
                    self.at += 1;
                    let c = match c {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'u' => {
                            let mut c = self.hex()?;
                            if (0xd800..0xdc00).contains(&c) {
                                if self.text.get(self.at..self.at + 2)? != b"\\u" {
                                    return None;
                                }
                                self.at += 2;
                                c = 0x10000
                                    + ((c - 0xd800) << 10)
                                    + self.hex()?.checked_sub(0xdc00)?;
                            }
                            char::from_u32(c)?
                        }
                        b'"' | b'\\' | b'/' => c as char,
                        _ => return None,
                    };
                    out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes());
                }
                _ => out.push(b),
            }
        }
    }
    fn value(&mut self) -> Option<Json> {
        match self.peek()? {
            b'"' => Some(Str(self.string()?)),
            b'{' => {
                self.at += 1;
                let mut out = BTreeMap::new();
                if self.peek()? == b'}' {
                    self.at += 1;
                    return Some(Map(out));
                }
                loop {
                    self.peek()?;
                    let k = self.string()?;
                    self.take(b':')?;
                    let v = self.value()?;
                    out.insert(k, v);
                    if self.take(b',').is_none() {
                        self.take(b'}')?;
                        return Some(Map(out));
                    }
                }
            }
            b'[' => {
                self.at += 1;
                let mut out = Vec::new();
                if self.peek()? == b']' {
                    self.at += 1;
                    return Some(List(out));
                }
                loop {
                    out.push(self.value()?);
                    if self.take(b',').is_none() {
                        self.take(b']')?;
                        return Some(List(out));
                    }
                }
            }
            b't' => self.word("true", Json::Bool(true)),
            b'f' => self.word("false", Json::Bool(false)),
            b'n' => self.word("null", Json::Null),
            _ => {
                let start = self.at;
                while self
                    .text
                    .get(self.at)
                    .is_some_and(|b| b.is_ascii_digit() || b"+-.eE".contains(b))
                {
                    self.at += 1;
                }
                let s = std::str::from_utf8(&self.text[start..self.at]).ok()?;
                (!s.is_empty()).then(|| Json::Num(s.to_string()))
            }
        }
    }
}

fn parse(line: &str) -> Result<Json, String> {
    let mut r = Reader {
        text: line.as_bytes(),
        at: 0,
    };
    match r.value() {
        Some(v) if r.peek().is_none() => Ok(v),
        _ => Err(format!(
            "not JSON: {}",
            line.chars().take(80).collect::<String>()
        )),
    }
}

impl Json {
    fn get(&self, k: &str) -> Option<&Json> {
        if let Map(m) = self { m.get(k) } else { None }
    }
    fn int(&self) -> Option<u64> {
        if let Json::Num(n) = self {
            n.parse().ok()
        } else {
            None
        }
    }
    fn id(&self, k: &str) -> Option<u64> {
        self.get(k)?.int()
    }
    fn list(&self) -> &[Json] {
        if let List(v) = self { v } else { &[] }
    }
    fn text(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }
    fn write(&self, out: &mut String) {
        let quote = |s: &str, out: &mut String| {
            out.push('"');
            for c in s.chars() {
                match c {
                    '"' => out.push_str("\\\""),
                    '\\' => out.push_str("\\\\"),
                    c if c < ' ' => write!(out, "\\u{:04x}", c as u32).expect("a String takes all"),
                    c => out.push(c),
                }
            }
            out.push('"');
        };
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Num(n) => out.push_str(n),
            Str(s) => quote(s, out),
            List(v) => {
                out.push('[');
                for (i, x) in v.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    x.write(out);
                }
                out.push(']');
            }
            Map(m) => {
                out.push('{');
                for (i, (k, x)) in m.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    quote(k, out);
                    out.push(':');
                    x.write(out);
                }
                out.push('}');
            }
        }
    }
}

// ---- Lean's export format, 3.1 and 3.2

/// The name that a row adds, below its parent.
fn name_part(row: &Json) -> Option<(u64, u64, String)> {
    let id = row.id("in")?;
    let part = row.get("str").or_else(|| row.get("num"))?;
    let last = match part.get("str") {
        Some(Str(s)) => s.clone(),
        _ => part.id("i")?.to_string(),
    };
    Some((id, part.id("pre")?, last))
}

fn below(names: &HashMap<u64, String>, parent: u64, last: &str) -> String {
    match names.get(&parent) {
        Some(p) if !p.is_empty() => format!("{p}.{last}"),
        _ => last.to_string(),
    }
}

/// The ids of the names that a row declares.
fn declared(row: &Json) -> Vec<u64> {
    if let Some(block) = row.get("inductive") {
        let parts = ["types", "ctors", "recs"]
            .iter()
            .filter_map(|k| block.get(k));
        return parts
            .flat_map(|p| p.list())
            .filter_map(|x| x.id("name"))
            .collect();
    }
    ["def", "thm", "opaque", "axiom", "quot"]
        .iter()
        .filter_map(|k| row.get(k)?.id("name"))
        .collect()
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Term,
    Name,
    Level,
}

/// What a number under this key refers to.
fn refers(key: &str) -> Option<Kind> {
    Some(match key {
        "fn" | "arg" | "type" | "value" | "body" | "struct" | "rhs" | "ie" => Kind::Term,
        "name" | "typeName" | "levelParams" | "all" | "ctors" | "ctor" | "induct" | "param"
        | "pre" | "in" => Kind::Name,
        "us" | "succ" | "max" | "imax" | "sort" | "il" => Kind::Level,
        _ => return None,
    })
}

fn references(v: &Json, key: &str, f: &mut impl FnMut(Kind, u64)) {
    match v {
        Map(m) => m.iter().for_each(|(k, x)| references(x, k, f)),
        List(xs) => xs.iter().for_each(|x| references(x, key, f)),
        Json::Num(_) => {
            if let (Some(kind), Some(n)) = (refers(key), v.int()) {
                f(kind, n);
            }
        }
        _ => {}
    }
}

fn renumber(v: &mut Json, key: &str, ids: &[HashMap<u64, u64>; 3]) {
    match v {
        Map(m) => m.iter_mut().for_each(|(k, x)| renumber(x, k, ids)),
        List(xs) => xs.iter_mut().for_each(|x| renumber(x, key, ids)),
        Json::Num(_) => {
            if let (Some(kind), Some(n)) = (refers(key), v.int()) {
                *v = num(ids[kind as usize][&n]);
            }
        }
        _ => {}
    }
}

/// The rows that these declarations need, with ids that count up again.
fn cut(text: &str, wanted: &[String]) -> Result<Vec<Json>, String> {
    let lines: Vec<&str> = text.lines().collect();
    let mut at: [HashMap<u64, usize>; 3] = Default::default();
    let (mut names, mut by_name, mut decls) = (HashMap::new(), HashMap::new(), HashMap::new());
    for (i, line) in lines.iter().enumerate() {
        let row = parse(line)?;
        if let Some((id, parent, last)) = name_part(&row) {
            let full = below(&names, parent, &last);
            by_name.insert(full.clone(), id);
            names.insert(id, full);
            at[Kind::Name as usize].insert(id, i);
        } else if let Some(id) = row.id("ie") {
            at[Kind::Term as usize].insert(id, i);
        } else if let Some(id) = row.id("il") {
            at[Kind::Level as usize].insert(id, i);
        } else {
            decls.extend(declared(&row).into_iter().map(|n| (n, i)));
        }
    }
    let (mut keep, mut todo) = (BTreeSet::from([0]), Vec::new());
    for w in wanted {
        let row = by_name
            .get(w)
            .and_then(|n| decls.get(n))
            .ok_or(format!("the export has no {w}"))?;
        todo.push(*row);
    }
    while let Some(i) = todo.pop() {
        if !keep.insert(i) {
            continue;
        }
        let row = parse(lines[i])?;
        references(&row, "", &mut |kind, n| {
            todo.extend(at[kind as usize].get(&n))
        });
        // A constant needs its declaration, and a projection that of its structure.
        let used = [
            row.get("const").and_then(|c| c.id("name")),
            row.get("proj").and_then(|p| p.id("typeName")),
        ];
        todo.extend(used.iter().flatten().filter_map(|n| decls.get(n)));
    }
    let zero = || HashMap::from([(0, 0)]);
    let mut ids = [HashMap::new(), zero(), zero()];
    let mut out = Vec::new();
    for i in keep {
        let mut row = parse(lines[i])?;
        for (key, kind) in [("ie", Kind::Term), ("in", Kind::Name), ("il", Kind::Level)] {
            if let Some(n) = row.id(key) {
                let next = ids[kind as usize].len() as u64;
                ids[kind as usize].insert(n, next);
            }
        }
        if i > 0 {
            renumber(&mut row, "", &ids);
        }
        out.push(row);
    }
    Ok(out)
}

/// An export to which terms and declarations can be added.
#[derive(Clone)]
struct Export {
    head: String,
    added: String,
    legacy: bool,
    terms: HashMap<String, u64>,
    ids: HashMap<String, u64>,
    next_name: u64,
    next_term: u64,
    next_level: u64,
    params: HashMap<u64, u64>,
    one: u64,
    two: u64,
}

impl Export {
    fn new(rows: &[Json]) -> Result<Export, String> {
        let version = rows
            .first()
            .and_then(|r| r.get("meta")?.get("format")?.get("version"));
        let Some(Str(version)) = version else {
            return Err("the first line has no format version".into());
        };
        let mut e = Export {
            head: String::new(),
            added: String::new(),
            legacy: version.starts_with("3.1"),
            terms: HashMap::new(),
            ids: HashMap::from([(String::new(), 0)]),
            next_name: 1,
            next_term: 0,
            next_level: 1,
            params: HashMap::new(),
            one: 0,
            two: 0,
        };
        let mut names = HashMap::new();
        for row in rows {
            e.head.push_str(&row.text());
            e.head.push('\n');
            if let Some((id, parent, last)) = name_part(row) {
                let full = below(&names, parent, &last);
                e.ids.insert(full.clone(), id);
                names.insert(id, full);
                e.next_name = e.next_name.max(id + 1);
            } else if let Some(id) = row.id("ie") {
                let Map(mut m) = row.clone() else { continue };
                m.remove("ie");
                e.terms.insert(Map(m).text(), id);
                e.next_term = e.next_term.max(id + 1);
            } else if let Some(id) = row.id("il") {
                e.next_level = e.next_level.max(id + 1);
                if row.id("succ") == Some(0) {
                    e.one = id;
                }
                if e.one > 0 && row.id("succ") == Some(e.one) {
                    e.two = id;
                }
                if let Some(p) = row.id("param") {
                    e.params.insert(p, id);
                }
            }
        }
        if e.one == 0 {
            return Err("the export has no universe level 1".into());
        }
        Ok(e)
    }
    fn text(&self) -> String {
        format!("{}{}", self.head, self.added)
    }
    fn row(&mut self, row: &Json) {
        row.write(&mut self.added);
        self.added.push('\n');
    }
    fn term(&mut self, kind: &str, data: Json) -> u64 {
        let key = map([(kind, data.clone())]).text();
        if let Some(id) = self.terms.get(&key) {
            return *id;
        }
        let id = self.next_term;
        self.next_term += 1;
        self.terms.insert(key, id);
        self.row(&map([(kind, data), ("ie", num(id))]));
        id
    }
    fn name(&mut self, parent: &str, last: &str) -> u64 {
        let full = if parent.is_empty() {
            last.to_string()
        } else {
            format!("{parent}.{last}")
        };
        let id = self.next_name;
        self.next_name += 1;
        self.ids.insert(full, id);
        self.row(&map([
            ("in", num(id)),
            (
                "str",
                map([("pre", num(self.ids[parent])), ("str", Str(last.into()))]),
            ),
        ]));
        id
    }
    fn constant(&mut self, name: &str, us: &[u64]) -> u64 {
        let id = *self
            .ids
            .get(name)
            .unwrap_or_else(|| panic!("the export has no {name}"));
        self.term("const", map([("name", num(id)), ("us", nums(us))]))
    }
    fn app(&mut self, f: u64, args: &[u64]) -> u64 {
        args.iter().fold(f, |f, a| {
            self.term("app", map([("fn", num(f)), ("arg", num(*a))]))
        })
    }
    fn binder(&mut self, kind: &str, ty: u64, body: u64) -> u64 {
        let info = Str("default".into());
        self.term(
            kind,
            map([
                ("type", num(ty)),
                ("body", num(body)),
                ("binderInfo", info),
                ("name", num(0)),
            ]),
        )
    }
    fn pi(&mut self, ty: u64, body: u64) -> u64 {
        self.binder("forallE", ty, body)
    }
    fn lam(&mut self, ty: u64, body: u64) -> u64 {
        self.binder("lam", ty, body)
    }
    fn var(&mut self, i: u64) -> u64 {
        self.term("bvar", num(i))
    }
    fn numeral(&mut self, n: u128) -> u64 {
        self.term("natVal", Str(n.to_string()))
    }
    fn declare(&mut self, kind: &str, name: &str, ty: u64, value: u64) {
        let id = self.name("", name);
        let mut d = vec![
            ("name", num(id)),
            ("type", num(ty)),
            ("value", num(value)),
            ("levelParams", nums(&[])),
            ("all", nums(&[id])),
        ];
        if kind == "def" {
            d.extend([
                ("hints", map([("regular", num(1))])),
                ("safety", Str("safe".into())),
            ]);
        }
        let d = Map(d.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
        self.row(&map([(kind, d)]));
    }
    fn axiom(&mut self, name: &str, ty: u64) -> u64 {
        let id = self.name("", name);
        let unsafe_ = Json::Bool(false);
        self.row(&map([(
            "axiom",
            map([
                ("name", num(id)),
                ("type", num(ty)),
                ("levelParams", nums(&[])),
                ("isUnsafe", unsafe_),
            ]),
        )]));
        self.constant(name, &[])
    }
    fn local(&mut self, ty: u64, value: u64, body: u64, have: bool) -> u64 {
        let have = Json::Bool(have);
        self.term(
            "letE",
            map([
                ("type", num(ty)),
                ("value", num(value)),
                ("body", num(body)),
                ("name", num(0)),
                ("nondep", have),
            ]),
        )
    }
    fn proj(&mut self, family: &str, field: u64, of: u64) -> u64 {
        self.term(
            "proj",
            map([
                ("typeName", num(self.ids[family])),
                ("idx", num(field)),
                ("struct", num(of)),
            ]),
        )
    }
    fn level(&mut self, kind: &str, data: u64) -> u64 {
        let id = self.next_level;
        self.next_level += 1;
        self.row(&map([("il", num(id)), (kind, num(data))]));
        id
    }
    /// The universe level 2.
    fn two(&mut self) -> u64 {
        if self.two == 0 {
            self.two = self.level("succ", self.one);
        }
        self.two
    }
    /// The name `u` and the universe level with this name.
    fn universe(&mut self) -> (u64, u64) {
        let u = if let Some(u) = self.ids.get("u") {
            *u
        } else {
            self.name("", "u")
        };
        let level = self
            .params
            .get(&u)
            .copied()
            .unwrap_or_else(|| self.level("param", u));
        self.params.insert(u, level);
        (u, level)
    }
    /// The theorem `left = right`, by reflexivity.
    fn claim(&mut self, name: &str, ty: u64, left: u64, right: u64) {
        let (eq, refl) = (
            self.constant("Eq", &[self.one]),
            self.constant("Eq.refl", &[self.one]),
        );
        let (statement, proof) = (
            self.app(eq, &[ty, left, right]),
            self.app(refl, &[ty, right]),
        );
        self.declare("thm", name, statement, proof);
    }
}

// ---- Cases

struct Case {
    label: String,
    good: bool,
    /// The declaration that a checker should name when it rejects the file.
    blame: Option<String>,
    text: Source,
}

enum Source {
    File(PathBuf),
    Text(String),
    /// Claims for `numerals`, which writes its files only when they are needed.
    Claims(Vec<Claim>),
    Chain(Chain),
}

fn find(dir: &Path, good: bool, out: &mut Vec<Case>) -> io::Result<()> {
    let mut entries = fs::read_dir(dir)?.collect::<io::Result<Vec<_>>>()?;
    entries.sort_by_key(|e| e.file_name());
    for e in entries {
        let path = e.path();
        if path.is_dir() {
            find(&path, good, out)?;
        } else if path.extension().is_some_and(|x| x == "ndjson") {
            out.push(Case {
                label: path.display().to_string(),
                good,
                blame: None,
                text: Source::File(path),
            });
        }
    }
    Ok(())
}

/// Lean drops these from the binder types of a recursor that it makes, by name.
const MARKERS: [&str; 4] = ["outParam", "semiOutParam", "optParam", "autoParam"];

/// An inductive type with one constructor that has one field.
fn add_family(
    e: &mut Export,
    [x, mk, rec, u]: [u64; 4],
    [ty, mk_ty, rec_ty, rhs]: [u64; 4],
    structure: bool,
) {
    let flag = Json::Bool;
    let mut kind = vec![
        ("all", nums(&[x])),
        ("ctors", nums(&[mk])),
        ("isRec", flag(false)),
        ("isUnsafe", flag(false)),
        ("levelParams", nums(&[])),
        ("name", num(x)),
        ("numIndices", num(0)),
        ("numNested", num(0)),
        ("numParams", num(0)),
        ("type", num(ty)),
    ];
    if e.legacy {
        kind.push(("isReflexive", flag(false)));
    } else {
        kind.extend([
            ("isImpredicative", flag(false)),
            ("isK", flag(false)),
            ("hasLargeElim", flag(true)),
        ]);
        kind.extend([
            ("hasProjections", flag(structure)),
            ("hasEta", flag(structure)),
        ]);
    }
    let kind = Map(kind.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
    let ctor = map([
        ("cidx", num(0)),
        ("induct", num(x)),
        ("isUnsafe", flag(false)),
        ("levelParams", nums(&[])),
        ("name", num(mk)),
        ("numFields", num(1)),
        ("numParams", num(0)),
        ("type", num(mk_ty)),
    ]);
    let rule = map([("ctor", num(mk)), ("nfields", num(1)), ("rhs", num(rhs))]);
    let recursor = map([
        ("all", nums(&[x])),
        ("isUnsafe", flag(false)),
        ("k", flag(false)),
        ("levelParams", nums(&[u])),
        ("name", num(rec)),
        ("numIndices", num(0)),
        ("numMinors", num(1)),
        ("numMotives", num(1)),
        ("numParams", num(0)),
        ("rules", List(vec![rule])),
        ("type", num(rec_ty)),
    ]);
    e.row(&map([(
        "inductive",
        map([
            ("types", List(vec![kind])),
            ("ctors", List(vec![ctor])),
            ("recs", List(vec![recursor])),
        ]),
    )]));
}

/// A structure with one field, `marker False`, where the marker makes each proposition true. If the recursor hands the
/// field out as a proof of False, and the last theorem uses that, the file proves False.
fn marked(base: &Export, marker: &str, strip: bool) -> String {
    let mut e = base.clone();
    let prop = e.term("sort", num(0));
    let (v0, v1) = (e.var(0), e.var(1));
    let falsity = e.pi(prop, v0);
    let step = e.pi(v0, v1);
    let truth = e.pi(prop, step);
    let id = e.lam(v0, v0);
    let proof = e.lam(prop, id);
    let (mut ty, mut value, mut args) = (e.pi(prop, prop), e.lam(prop, truth), vec![falsity]);
    if ["optParam", "autoParam"].contains(&marker) {
        (ty, value, args) = (e.pi(prop, ty), e.lam(prop, value), vec![falsity, truth]);
    }
    e.declare("def", marker, ty, value);
    let head = e.constant(marker, &[]);
    let field = e.app(head, &args);
    let seen = if strip { falsity } else { field };
    let (u, level) = e.universe();
    let (x, mk, rec) = (e.name("", "Box"), e.name("Box", "mk"), e.name("Box", "rec"));
    let (boxed, make) = (e.constant("Box", &[]), e.constant("Box.mk", &[]));
    let sort = e.term("sort", num(level));
    let motive = e.pi(boxed, sort);
    let made = e.app(make, &[v0]);
    let result = e.app(v1, &[made]);
    let minor = e.pi(seen, result);
    let v2 = e.var(2);
    let result = e.app(v2, &[v0]);
    let rest = e.pi(boxed, result);
    let rest = e.pi(minor, rest);
    let rec_ty = e.pi(motive, rest);
    let body = e.app(v1, &[v0]);
    let rhs = e.lam(seen, body);
    let rhs = e.lam(minor, rhs);
    let rhs = e.lam(motive, rhs);
    let (type0, mk_ty) = (e.term("sort", num(e.one)), e.pi(field, boxed));
    add_family(&mut e, [x, mk, rec, u], [type0, mk_ty, rec_ty, rhs], true);
    let rec = e.constant("Box.rec", &[0]);
    let (motive, minor, value) = (
        e.lam(boxed, falsity),
        e.lam(seen, v0),
        e.app(make, &[proof]),
    );
    let bad = e.app(rec, &[motive, minor, value]);
    e.declare("thm", "bad", falsity, bad);
    e.text()
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

const OPERATIONS: [&str; 14] = [
    "add",
    "sub",
    "mul",
    "pow",
    "beq",
    "ble",
    "div",
    "mod",
    "gcd",
    "land",
    "lor",
    "xor",
    "shiftLeft",
    "shiftRight",
];

fn compute(op: &str, a: u128, b: u128) -> Value {
    Value::Nat(match op {
        "add" => a + b,
        "sub" => a.saturating_sub(b),
        "mul" => a * b,
        "pow" => a.pow(b as u32),
        "beq" => return Value::Truth(a == b),
        "ble" => return Value::Truth(a <= b),
        "div" => a.checked_div(b).unwrap_or(0),
        "mod" => a.checked_rem(b).unwrap_or(a),
        "gcd" => gcd(a, b),
        "land" => a & b,
        "lor" => a | b,
        "xor" => a ^ b,
        "shiftLeft" => a << b,
        "shiftRight" => a >> b,
        _ => unreachable!("no operation {op}"),
    })
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Value {
    Nat(u128),
    Truth(bool),
}

/// How a number is written: a numeral, `Nat.zero`, `Nat.succ` of a numeral, or `Nat.succ` down to `Nat.zero`.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Way {
    Numeral,
    Zero,
    Succ,
    Unary,
}

fn ways(n: u128) -> Vec<Way> {
    match n {
        0 => vec![Way::Numeral, Way::Zero],
        1..9 => vec![Way::Numeral, Way::Succ, Way::Unary],
        _ => vec![Way::Numeral, Way::Succ],
    }
}

fn write_number(e: &mut Export, n: u128, way: Way) -> u64 {
    let zero = e.constant("Nat.zero", &[]);
    let succ = e.constant("Nat.succ", &[]);
    match way {
        Way::Numeral => e.numeral(n),
        Way::Zero => zero,
        Way::Succ => {
            let below = e.numeral(n - 1);
            e.app(succ, &[below])
        }
        Way::Unary => (0..n).fold(zero, |t, _| e.app(succ, &[t])),
    }
}

#[derive(Clone, Debug)]
struct Claim {
    op: &'static str,
    operands: Vec<(u128, Way)>,
    value: Value,
    way: Way,
}

const BYTES: [u8; 3] = *b"ABC";

fn state(e: &mut Export, name: &str, c: &Claim) {
    let mut args: Vec<u64> = c
        .operands
        .iter()
        .map(|(n, w)| write_number(e, *n, *w))
        .collect();
    let f = if c.op == "size" || c.op == "getAsNat!" {
        // The bytes are the first field of a text literal, in format 3.2.
        let text = e.term("strVal", Str(String::from_utf8_lossy(&BYTES).into_owned()));
        let bytes = e.term(
            "proj",
            map([
                ("typeName", num(e.ids["String"])),
                ("idx", num(0)),
                ("struct", num(text)),
            ]),
        );
        args.insert(0, bytes);
        e.constant(&format!("ByteArray.{}", c.op), &[])
    } else {
        e.constant(&format!("Nat.{}", c.op), &[])
    };
    let left = e.app(f, &args);
    let (ty, right) = match c.value {
        Value::Nat(n) => (e.constant("Nat", &[]), write_number(e, n, c.way)),
        Value::Truth(b) => (
            e.constant("Bool", &[]),
            e.constant(if b { "Bool.true" } else { "Bool.false" }, &[]),
        ),
    };
    e.claim(name, ty, left, right);
}

fn claims() -> (Vec<Claim>, Vec<Claim>) {
    let mut facts: Vec<(&'static str, Vec<u128>, Value)> = Vec::new();
    for op in OPERATIONS {
        for a in [0, 1, 3] {
            facts.extend([0, 1, 3].map(|b| (op, vec![a, b], compute(op, a, b))));
        }
    }
    // Around 2^31 and 2^32 a kernel may keep numbers in another way.
    for (a, b) in [
        ((1 << 31) - 1, 1),
        (1 << 31, 0),
        ((1 << 31) - 1, 1 << 31),
        (1 << 32, 1),
    ] {
        facts.extend(
            ["add", "sub", "beq", "ble", "land", "div"]
                .map(|op| (op, vec![a, b], compute(op, a, b))),
        );
    }
    for i in [
        0,
        1,
        2,
        3,
        7,
        (1 << 31) - 1,
        1 << 31,
        1 << 32,
        (1 << 32) + 1,
        1 << 64,
    ] {
        let byte = usize::try_from(i)
            .ok()
            .and_then(|i| BYTES.get(i))
            .copied()
            .unwrap_or(0);
        facts.push(("getAsNat!", vec![i], Value::Nat(byte.into())));
    }
    facts.push(("size", vec![], Value::Nat(BYTES.len() as u128)));
    let (mut right, mut wrong) = (Vec::new(), Vec::new());
    for (op, numbers, value) in facts {
        let mut written = vec![Vec::new()];
        for n in &numbers {
            written = written
                .iter()
                .flat_map(|w| {
                    ways(*n)
                        .into_iter()
                        .map(move |x| [w.clone(), vec![(*n, x)]].concat())
                })
                .collect();
        }
        for operands in written {
            let claim = |value, way| Claim {
                op,
                operands: operands.clone(),
                value,
                way,
            };
            match value {
                Value::Truth(b) => {
                    right.push(claim(value, Way::Numeral));
                    wrong.push(claim(Value::Truth(!b), Way::Numeral));
                }
                Value::Nat(n) => {
                    right.extend(ways(n).into_iter().map(|w| claim(value, w)));
                    let others = BTreeSet::from([
                        n + 1,
                        if n == 0 { 65 } else { 0 },
                        if n == 0 { 2 } else { n - 1 },
                    ]);
                    wrong.extend(
                        others
                            .into_iter()
                            .map(|x| claim(Value::Nat(x), Way::Numeral)),
                    );
                }
            }
        }
    }
    (right, wrong)
}

// ---- terms: arguments, domains and local bindings

fn prod(e: &mut Export, a: u64, b: u64) -> u64 {
    let f = e.constant("Prod", &[0, 0]);
    e.app(f, &[a, b])
}
fn make(e: &mut Export, a: u64, b: u64, x: u64, y: u64) -> u64 {
    let f = e.constant("Prod.mk", &[0, 0]);
    e.app(f, &[a, b, x, y])
}
/// ((((x, 0).1, 0).1, 0).1 ...
fn nested_pairs(e: &mut Export, levels: u32, x: u64) -> u64 {
    let (nat, zero) = (e.constant("Nat", &[]), e.constant("Nat.zero", &[]));
    (0..levels).fold(x, |x, _| {
        let pair = make(e, nat, nat, x, zero);
        e.proj("Prod", 0, pair)
    })
}

type Named = (&'static str, u64);

/// Arguments of type Nat, right ones and wrong ones. The wrong ones have the wanted type at first sight, or drop their
/// wrong part when they reduce.
fn arguments(e: &mut Export) -> (Vec<Named>, Vec<Named>) {
    let (nat, zero, succ) = (
        e.constant("Nat", &[]),
        e.constant("Nat.zero", &[]),
        e.constant("Nat.succ", &[]),
    );
    let (arrow, x, sort) = (e.pi(nat, nat), e.var(0), e.term("sort", num(e.one)));
    let (nats, applied) = (prod(e, nat, nat), prod(e, arrow, nat));
    let twice = prod(e, nats, nat);
    let (point, both) = (e.axiom("point", nats), e.axiom("both", applied));
    let first = e.lam(nat, zero);
    // use p : P p.1 -> Nat, whatever p is.
    let family = e.pi(nat, sort);
    let family = e.axiom("P", family);
    let field = e.proj("Prod", 0, x);
    let ty = e.app(family, &[field]);
    let ty = e.pi(ty, nat);
    let ty = e.pi(nats, ty);
    let used = e.axiom("use", ty);
    let other = e.axiom("other", nats);
    let [same, second, foreign] = [
        ("same", 0, point),
        ("second", 1, point),
        ("foreign", 0, other),
    ]
    .map(|(name, i, of)| {
        let t = e.proj("Prod", i, of);
        let ty = e.app(family, &[t]);
        e.axiom(name, ty)
    });
    let (mut right, mut wrong) = (Vec::new(), Vec::new());

    right.push(("field of a constant", e.proj("Prod", 1, point)));
    let t = make(e, nat, nat, zero, zero);
    right.push(("field of a pair", e.proj("Prod", 0, t)));
    let deep = make(e, nats, nat, point, zero);
    let t = e.proj("Prod", 0, deep);
    right.push(("field of a field", e.proj("Prod", 1, t)));
    let t = e.app(succ, &[field]);
    let t = e.lam(nats, t);
    right.push(("field of a variable", e.app(t, &[point])));
    let t = e.proj("Prod", 0, field);
    let t = e.app(succ, &[t]);
    let t = e.lam(twice, t);
    right.push(("field of a field of a variable", e.app(t, &[deep])));
    let function = e.proj("Prod", 0, both);
    right.push(("field that is applied", e.app(function, &[zero])));
    let t = make(e, nat, nat, x, x);
    let t = e.local(nat, zero, t, false);
    right.push(("field of a let", e.proj("Prod", 0, t)));
    right.push(("type that reads the field", e.app(used, &[point, same])));
    right.push(("let", e.local(nat, zero, x, false)));
    let outer = e.var(1);
    let t = e.lam(nat, outer);
    let t = e.local(nat, zero, t, false);
    right.push(("let that is applied", e.app(t, &[zero])));
    let t = e.lam(nat, x);
    right.push(("function that is applied", e.app(t, &[zero])));
    right.push(("small", nested_pairs(e, 300, zero)));
    right.push(("large", nested_pairs(e, 1500, zero)));

    let bad = make(e, nat, nat, zero, nat);
    wrong.push(("wrong part of a pair", e.proj("Prod", 0, bad)));
    let t = e.app(succ, &[nat]);
    let t = make(e, nat, nat, zero, t);
    wrong.push(("wrong part further in", e.proj("Prod", 0, t)));
    let t = make(e, nats, nat, bad, zero);
    let t = e.proj("Prod", 0, t);
    wrong.push(("wrong part of a pair in a pair", e.proj("Prod", 0, t)));
    let t = make(e, nat, nat, x, nat);
    let t = e.proj("Prod", 0, t);
    let t = e.app(succ, &[t]);
    let t = e.lam(nat, t);
    wrong.push(("wrong part beside a variable", e.app(t, &[zero])));
    wrong.push(("field of no pair", e.proj("Prod", 0, zero)));
    wrong.push(("field of another structure", e.proj("PLift", 0, point)));
    wrong.push(("field that is missing", e.proj("Prod", 2, point)));
    wrong.push(("field of another type", function));
    wrong.push(("field applied to a wrong argument", e.app(function, &[nat])));
    let t = e.proj("Prod", 1, both);
    wrong.push(("field that is no function", e.app(t, &[zero])));
    wrong.push((
        "type that reads another field",
        e.app(used, &[point, second]),
    ));
    wrong.push((
        "type that reads the field of another pair",
        e.app(used, &[point, foreign]),
    ));
    wrong.push(("wrong value of a let", e.local(nat, nat, zero, false)));
    wrong.push(("wrong type of a let", e.local(zero, zero, zero, false)));
    let t = e.local(nat, nat, first, false);
    wrong.push(("wrong let that is applied", e.app(t, &[zero])));
    wrong.push(("wrong argument that is dropped", e.app(first, &[nat])));
    wrong.push(("small", nested_pairs(e, 300, nat)));
    wrong.push(("large", nested_pairs(e, 1500, nat)));
    (right, wrong)
}

/// Functions whose domains are applications: name, whether it is right, type and value. Each wrong domain has a type that
/// looks right, or a value that is the wanted type.
fn domains(e: &mut Export) -> Vec<(&'static str, bool, u64, u64)> {
    let (nat, zero, succ) = (
        e.constant("Nat", &[]),
        e.constant("Nat.zero", &[]),
        e.constant("Nat.succ", &[]),
    );
    let (one, two, eq) = (e.one, e.two(), e.constant("Eq", &[e.one]));
    let (small, large, x) = (e.term("sort", num(one)), e.term("sort", num(two)), e.var(0));
    // pick n = Nat and types n = Type, whatever n is.
    let (ty, value) = (e.pi(nat, small), e.lam(nat, nat));
    e.declare("def", "pick", ty, value);
    let (ty, value) = (e.pi(nat, large), e.lam(nat, small));
    e.declare("def", "types", ty, value);
    let (pick, types) = (e.constant("pick", &[]), e.constant("types", &[]));
    let (arrow, same) = (e.pi(nat, nat), e.lam(nat, x));
    let mut out = Vec::new();
    // Functions that take these and return 0.
    let (bad_succ, no_type, no_type_x) =
        (e.app(succ, &[nat]), e.app(succ, &[zero]), e.app(succ, &[x]));
    let equations = [
        [zero, zero],
        [x, zero],
        [zero, nat],
        [x, nat],
        [bad_succ, zero],
    ]
    .map(|[a, b]| e.app(eq, &[nat, a, b]));
    for (name, good, domains) in [
        ("equation", true, vec![equations[0]]),
        ("open equation", true, vec![nat, equations[1]]),
        ("wrong argument", false, vec![equations[2]]),
        (
            "wrong argument beside a variable",
            false,
            vec![nat, equations[3]],
        ),
        ("wrong argument further in", false, vec![equations[4]]),
        ("no type", false, vec![no_type]),
        ("no type beside a variable", false, vec![nat, no_type_x]),
    ] {
        let (ty, value) = domains
            .iter()
            .rev()
            .fold((nat, zero), |(t, v), d| (e.pi(*d, t), e.lam(*d, v)));
        out.push((name, good, ty, value));
    }
    let (picked, dropped, typed) = (
        e.app(pick, &[zero]),
        e.app(pick, &[nat]),
        e.app(types, &[zero]),
    );
    out.push(("value is the type", true, arrow, e.lam(picked, x)));
    let function = e.pi(typed, nat);
    out.push(("universe", true, large, function));
    out.push(("universe too small", false, small, function));
    out.push((
        "wrong argument that is dropped",
        false,
        arrow,
        e.lam(dropped, x),
    ));
    out.push((
        "wrong argument that is dropped, in the type",
        false,
        e.pi(dropped, nat),
        same,
    ));
    out
}

/// `Parcel.mk : FamilyOf (let x := 0; x) -> Parcel`. The constructor, the premise of the recursor and its rule must agree
/// on whether the let is a `have`. By Astra (OpenAI Codex), after a test of lojok.
fn parcel(base: &Export, [field, minor, rule]: [bool; 3]) -> String {
    let mut e = base.clone();
    let (t, mk, rec) = (
        e.name("", "Parcel"),
        e.name("Parcel", "mk"),
        e.name("Parcel", "rec"),
    );
    let (u, level) = e.universe();
    let (nat, zero, sort) = (
        e.constant("Nat", &[]),
        e.constant("Nat.zero", &[]),
        e.term("sort", num(e.one)),
    );
    let ty = e.pi(nat, sort);
    let predicate = e.axiom("FamilyOf", ty);
    let (family, ctor) = (e.constant("Parcel", &[]), e.constant("Parcel.mk", &[]));
    let (x, f, motive) = (e.var(0), e.var(1), e.var(2));
    let local = |e: &mut Export, have| {
        let term = e.local(nat, zero, x, have);
        e.app(predicate, &[term])
    };
    let [in_field, in_minor, in_rule] = [field, minor, rule].map(|have| local(&mut e, have));
    let made = e.app(ctor, &[x]);
    let made = e.app(f, &[made]);
    let large = e.term("sort", num(level));
    let target = e.pi(family, large);
    let result = e.app(motive, &[x]);
    let rest = e.pi(family, result);
    let branch = e.pi(in_minor, made);
    let rest = e.pi(branch, rest);
    let rec_ty = e.pi(target, rest);
    let body = e.app(f, &[x]);
    let rhs = e.lam(in_rule, body);
    let branch = e.pi(in_rule, made);
    let rhs = e.lam(branch, rhs);
    let rhs = e.lam(target, rhs);
    let mk_ty = e.pi(in_field, family);
    add_family(&mut e, [t, mk, rec, u], [sort, mk_ty, rec_ty, rhs], false);
    e.text()
}

fn terms(path: &str, base: &Export, cases: &mut Vec<Case>) {
    let probe = |good: bool, name: String, text: String| Case {
        label: format!("{path}: {name}"),
        good,
        blame: (!good).then(|| "probe".to_string()),
        text: Source::Text(text),
    };
    let deeper = |e: &mut Export, t: u64, depth: u32| {
        let succ = e.constant("Nat.succ", &[]);
        (0..depth).fold(t, |t, _| e.app(succ, &[t]))
    };
    let mut all = base.clone();
    let nat = all.constant("Nat", &[]);
    let (right, wrong) = arguments(&mut all);
    let built = all.clone();
    for (i, (_, t)) in right.iter().enumerate() {
        for depth in [1, 2] {
            let t = deeper(&mut all, *t, depth);
            all.declare("def", &format!("probe{i}-{depth}"), nat, t);
        }
    }
    cases.push(probe(true, "right arguments".into(), all.text()));
    for (name, t) in wrong {
        for depth in [1, 2] {
            let mut e = built.clone();
            let t = deeper(&mut e, t, depth);
            e.declare("def", "probe", nat, t);
            cases.push(probe(
                false,
                format!("argument, {name}, depth {depth}"),
                e.text(),
            ));
        }
    }
    let mut built = base.clone();
    for (name, good, ty, value) in domains(&mut built) {
        let mut e = built.clone();
        e.declare("def", "probe", ty, value);
        cases.push(probe(good, format!("domain, {name}"), e.text()));
    }
    for bits in 0..8 {
        let have = [bits & 4 > 0, bits & 2 > 0, bits & 1 > 0];
        cases.push(Case {
            label: format!("{path}: local binding, {have:?}"),
            good: bits == 0 || bits == 7,
            blame: None,
            text: Source::Text(parcel(base, have)),
        });
    }
}

// ---- blocks: inductive types with something wrong in one place

/// An export up to the block of one family, which can still be changed.
struct Block {
    e: Export,
    block: Json,
    bodies: HashMap<u64, Json>,
}

const PARTS: [&str; 3] = ["types", "ctors", "recs"];

fn field_mut<'a>(v: &'a mut Json, key: &str) -> &'a mut Json {
    let Map(m) = v else {
        panic!("no object with {key}")
    };
    m.get_mut(key).unwrap_or_else(|| panic!("no {key}"))
}
fn list_mut<'a>(v: &'a mut Json, key: &str) -> &'a mut Vec<Json> {
    let List(l) = field_mut(v, key) else {
        panic!("{key} is no list")
    };
    l
}

impl Block {
    /// `renamed` gives names of the file another last part.
    fn new(rows: &[Json], family: &str, renamed: &[(&str, &str)]) -> Result<Block, String> {
        let (mut names, mut head, mut bodies) = (HashMap::new(), Vec::new(), HashMap::new());
        for row in rows {
            let mut row = row.clone();
            if let Some((id, parent, last)) = name_part(&row) {
                let full = below(&names, parent, &last);
                if let Some((_, new)) = renamed.iter().find(|(old, _)| *old == full) {
                    *field_mut(field_mut(&mut row, "str"), "str") = Str(new.to_string());
                }
                names.insert(id, full);
            }
            if let (Some(id), Map(m)) = (row.id("ie"), &row) {
                let mut m = m.clone();
                m.remove("ie");
                bodies.insert(id, Map(m));
            }
            if let Some(block) = row.get("inductive") {
                let types = block.get("types").map(Json::list).unwrap_or_default();
                if types
                    .iter()
                    .filter_map(|t| names.get(&t.id("name")?))
                    .any(|n| n == family)
                {
                    return Ok(Block {
                        e: Export::new(&head)?,
                        block: block.clone(),
                        bodies,
                    });
                }
            }
            head.push(row);
        }
        Err(format!("the export has no inductive type {family}"))
    }

    /// `root` with the closed term `old` replaced by `new`, whose variables are those in scope where `old` stands.
    fn swap(&mut self, root: u64, done: &mut HashMap<u64, u64>) -> u64 {
        if let Some(t) = done.get(&root) {
            return *t;
        }
        let mut out = root;
        if let Some(Map(body)) = self.bodies.get(&root).cloned() {
            let (kind, mut data) = body.into_iter().next().expect("a term has a kind");
            let mut changed = false;
            let children: &[&str] = match kind.as_str() {
                "app" => &["fn", "arg"],
                "lam" | "forallE" => &["type", "body"],
                "letE" => &["type", "value", "body"],
                "proj" => &["struct"],
                _ => &[],
            };
            for key in children {
                let old = data.id(key).expect("a term has its parts");
                let new = self.swap(old, done);
                if new != old {
                    *field_mut(&mut data, key) = num(new);
                    changed = true;
                }
            }
            if changed {
                out = self.e.term(&kind, data.clone());
                self.bodies.insert(out, map([(kind.as_str(), data)]));
            }
        }
        done.insert(root, out);
        out
    }

    fn put(&mut self, old: u64, new: u64, parts: &[&str], only: Option<u64>) {
        let mut block = self.block.clone();
        let mut done = HashMap::from([(old, new)]);
        for part in parts {
            for d in list_mut(&mut block, part) {
                if only.is_some_and(|id| d.id("name") != Some(id)) {
                    continue;
                }
                let ty = d.id("type").expect("a declaration has a type");
                *field_mut(d, "type") = num(self.swap(ty, &mut done));
                if *part == "recs" {
                    for rule in list_mut(d, "rules") {
                        let rhs = rule.id("rhs").expect("a rule has a right side");
                        *field_mut(rule, "rhs") = num(self.swap(rhs, &mut done));
                    }
                }
            }
        }
        self.block = block;
    }

    /// Zero, for anyone who does not look at `value`.
    fn ignore(&mut self, ty: u64, value: u64) -> u64 {
        let zero = self.e.constant("Nat.zero", &[]);
        let f = self.e.lam(ty, zero);
        self.e.app(f, &[value])
    }

    /// A value of the family that its constructor makes from 0.
    fn made(&mut self, family: &str, maker: &str) -> u64 {
        let (family, maker) = (self.e.constant(family, &[]), self.e.constant(maker, &[]));
        let zero = self.e.constant("Nat.zero", &[]);
        let value = self.e.app(maker, &[zero]);
        self.ignore(family, value)
    }

    /// What this case puts in the place of the marker.
    fn term(&mut self, case: &str, family: &str) -> u64 {
        let one = self.e.one;
        let (nat, zero, x) = (
            self.e.constant("Nat", &[]),
            self.e.constant("Nat.zero", &[]),
            self.e.var(0),
        );
        match case {
            "earlier-field" => x,
            "field-before" => self.e.var(1),
            "ill-typed-field" => {
                let succ = self.e.constant("Nat.succ", &[]);
                self.e.app(succ, &[nat])
            }
            "hidden-in-field" | "ill-typed-key" | "ill-typed-default" | "ill-typed-parameter" => {
                self.ignore(nat, nat)
            }
            "undeclared-level" => {
                // The parameter `u` belongs to the recursors only.
                let level = self.e.universe().1;
                let s = self.e.term("sort", num(level));
                let (ty, value) = (self.e.pi(s, s), self.e.lam(s, x));
                self.ignore(ty, value)
            }
            "own-value" => {
                let t = self.e.constant("Chain", &[]);
                self.ignore(t, x)
            }
            "other-value" => {
                let t = self.e.constant("Lower", &[]);
                self.ignore(t, x)
            }
            "own-projection" => self.e.proj("Chain", 0, x),
            "other-projection" => self.e.proj("Lower", 0, x),
            "nested-value" => {
                let (list, nest) = (self.e.constant("List", &[0]), self.e.constant("Nest", &[]));
                let t = self.e.app(list, &[nest]);
                self.ignore(t, x)
            }
            "nested-length" => {
                let (size, nest) = (self.e.constant("size", &[]), self.e.constant("Nest", &[]));
                self.e.app(size, &[nest, x])
            }
            "own-constructor" => self.made("Pair", "Pair.one"),
            "constructor-in-key" => self.made("Keyed", "Keyed.leaf"),
            "other-constructor" => self.made("Lower", "Lower.mk"),
            "one-value" => {
                // Well typed only if the last two fields t and u are equal:
                // fun (F : Right -> Type) (y : F u) => (fun (_ : F t) => 0) y
                let (t, sort) = (self.e.constant("Right", &[]), self.e.term("sort", num(one)));
                let dom = self.e.pi(t, sort);
                let (v1, v3) = (self.e.var(1), self.e.var(3));
                let inner = self.e.app(v1, &[v3]);
                let inner = self.e.lam(inner, zero);
                let inner = self.e.app(inner, &[x]);
                let y = self.e.app(x, &[v1]);
                let (ty, value) = (self.e.pi(y, nat), self.e.lam(y, inner));
                let (ty, value) = (self.e.pi(dom, ty), self.e.lam(dom, value));
                self.ignore(ty, value)
            }
            "ill-typed-recursor" => {
                // Lean leaves out `optParam` by its name, whatever that is here. The file calls this one `changed`.
                let (wrapper, marker) = (
                    self.e.constant("optParam", &[one]),
                    self.e.constant("marker", &[]),
                );
                let wrapped = self.e.app(wrapper, &[nat, marker]);
                self.put(wrapped, nat, &["recs"], None);
                zero
            }
            "wrong-result" => {
                let right = self.e.constant("Right", &[]);
                let two = self.e.ids["Left.two"];
                let ctors = list_mut(&mut self.block, "ctors");
                let ctor = ctors
                    .iter_mut()
                    .find(|c| c.id("name") == Some(two))
                    .expect("Left.two is there");
                *field_mut(ctor, "type") = num(right);
                zero
            }
            "wrong-number-of-fields" => {
                let fields = field_mut(&mut list_mut(&mut self.block, "ctors")[0], "numFields");
                *fields = num(fields.int().expect("a number of fields") + 1);
                zero
            }
            "family" | "nothing-negative" | "nothing-held" | "index" => nat,
            "family-in-itself" => self.e.constant("Fam", &[]),
            "family-after" => self.e.constant("Right", &[]),
            "family-before" => self.e.constant("Left", &[]),
            "negative" | "negative-twice" | "held" => {
                // The type is a recursive one then, whatever else is wrong.
                for ty in list_mut(&mut self.block, "types") {
                    *field_mut(ty, "isRec") = Json::Bool(true);
                }
                self.e.constant(family, &[])
            }
            "family-in-index" => {
                let at = self.e.constant("At", &[]);
                self.e.app(at, &[nat])
            }
            "small-field" => self.e.term("sort", num(0)),
            "large-field" => self.e.term("sort", num(one)),
            _ => zero,
        }
    }
}

/// Case, family, marker, where to put another term, and whether Lean accepts. (Lean 4.37 accepts `constructor-in-key`
/// too, since it checks the parameters of a nested occurrence only when the constructors are there.)
const BLOCKS: [(&str, &str, &str, &[&str], bool); 42] = [
    ("earlier-field", "Plain", "marker", &PARTS, true),
    ("closed", "Plain", "marker", &PARTS, true),
    ("ill-typed-field", "Plain", "marker", &PARTS, false),
    ("hidden-in-field", "Plain", "marker", &PARTS, false),
    ("undeclared-level", "Plain", "marker", &PARTS, false),
    ("other-recursor", "Plain", "marker", &["recs"], false),
    ("field-before", "Chain", "marker", &PARTS, true),
    ("own-value", "Chain", "marker", &PARTS, true),
    ("own-projection", "Chain", "marker", &PARTS, false),
    ("nested-value", "Nest", "marker", &PARTS, true),
    ("nested-length", "Nest", "marker", &PARTS, false),
    ("own-constructor", "Pair", "marker", &PARTS, false),
    ("ill-typed-key", "Keyed", "marker", &PARTS, false),
    ("constructor-in-key", "Keyed", "marker", &PARTS, false),
    ("key", "Keyed", "marker", &PARTS, true),
    ("other-constructor", "Upper", "marker", &PARTS, false),
    ("other-projection", "Upper", "marker", &PARTS, false),
    ("other-value", "Upper", "marker", &PARTS, true),
    ("one-value", "Left", "marker", &PARTS, false),
    ("default", "Given", "marker", &PARTS, true),
    ("ill-typed-default", "Given", "marker", &PARTS, false),
    ("wrapper", "Wrapped", "marker", &PARTS, true),
    ("ill-typed-recursor", "Wrapped", "marker", &PARTS, false),
    ("family", "Fam", "Marker", &["types"], true),
    ("ill-typed-family", "Fam", "Marker", &["types"], false),
    ("family-in-itself", "Fam", "Marker", &["types"], false),
    ("family-after", "Left", "Marker", &["types"], false),
    ("family-before", "Right", "Marker", &["types"], false),
    ("parameter", "Index", "marker", &PARTS, true),
    ("ill-typed-parameter", "Index", "marker", &PARTS, false),
    ("nothing-negative", "Under", "Marker", &PARTS, true),
    ("negative", "Under", "Marker", &PARTS, false),
    ("negative-twice", "Deep", "Marker", &PARTS, false),
    ("nothing-held", "Held", "Marker", &PARTS, true),
    ("held", "Held", "Marker", &PARTS, false),
    ("index", "At", "Marker", &PARTS, true),
    ("family-in-index", "At", "Marker", &PARTS, false),
    ("small-field", "Small", "Marker", &PARTS, true),
    ("large-field", "Small", "Marker", &PARTS, false),
    ("right-result", "Left", "marker", &PARTS, true),
    ("wrong-result", "Left", "marker", &PARTS, false),
    ("wrong-number-of-fields", "Plain", "marker", &PARTS, false),
];

fn blocks(path: &str, rows: &[Json], cases: &mut Vec<Case>) -> Result<(), String> {
    for (case, family, marker, parts, good) in BLOCKS {
        let renamed: &[_] = if case == "ill-typed-recursor" {
            &[("optParam", "replaced"), ("changed", "optParam")]
        } else {
            &[]
        };
        let mut b = Block::new(rows, family, renamed)?;
        let new = b.term(case, family);
        let old = b.e.constant(marker, &[]);
        let only = (parts == ["types"]).then(|| b.e.ids[family]);
        b.put(old, new, parts, only);
        let block = map([("inductive", b.block.clone())]);
        b.e.row(&block);
        cases.push(Case {
            label: format!("{path}: {case}"),
            good,
            blame: None,
            text: Source::Text(b.e.text()),
        });
    }
    Ok(())
}

// ---- nested: long function types whose universe a kernel may work out in the middle of something else

#[derive(Clone, Copy, Debug)]
struct Chain {
    length: u32,
    inside: u64,
    outside: u64,
    place: &'static str,
    good: bool,
}

/// By Astra (OpenAI Codex). A comparison of two arguments of ignoreArg may be given up inside the chain. The sorts seen
/// there must not change the sort of the function type around it. In every place the result lives in Sort (outside + 1).
fn chain(c: Chain) -> String {
    let mut out = String::from("{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n");
    let mut next = 0;
    let mut row = |body: String| {
        writeln!(out, "{{{body}}}").expect("a String takes all");
    };
    for (i, name) in ["ignoreArg", "witness", "outer"].iter().enumerate() {
        row(format!(
            "\"in\":{},\"str\":{{\"pre\":0,\"str\":\"{name}\"}}",
            i + 1
        ));
    }
    (1..5).for_each(|i| row(format!("\"il\":{i},\"succ\":{}", i - 1)));
    let mut term = |kind: &str, body: String| {
        row(format!("\"ie\":{next},\"{kind}\":{body}"));
        next += 1;
        next - 1
    };
    let binder = |ty: u64, body: u64| {
        format!("{{\"binderInfo\":\"default\",\"body\":{body},\"name\":0,\"type\":{ty}}}")
    };
    let local = |ty: u64, value: u64, body: u64| {
        format!("{{\"body\":{body},\"name\":0,\"nondep\":true,\"type\":{ty},\"value\":{value}}}")
    };
    let sorts = [0, 1, 2, 3, 4].map(|i| term("sort", i.to_string()));
    let (prop, one) = (sorts[0], sorts[1]);
    let (arg, ty) = (sorts[c.inside as usize], sorts[c.inside as usize + 1]);
    // ignoreArg takes a type and always returns Prop. The let delays the chain.
    let ignore_ty = term("forallE", binder(ty, one));
    let ignore_value = term("lam", binder(ty, prop));
    let ignore = term("const", "{\"name\":1,\"us\":[]}".into());
    let mut body = arg;
    for _ in 0..c.length {
        let step = term("forallE", binder(arg, arg));
        body = term("forallE", binder(step, body));
    }
    let delayed = term("letE", local(one, prop, body));
    let witness_ty = term("app", format!("{{\"arg\":{delayed},\"fn\":{ignore}}}"));
    let witness = term("const", "{\"name\":2,\"us\":[]}".into());
    // Checking witness against ignoreArg arg starts the comparison.
    let wanted = term("app", format!("{{\"arg\":{arg},\"fn\":{ignore}}}"));
    let mut tail = term("letE", local(wanted, witness, prop));
    if c.place == "nested" {
        tail = term("forallE", binder(prop, tail));
    }
    if c.place != "tail" {
        tail = term("forallE", binder(tail, prop));
    }
    let outer = term("forallE", binder(sorts[c.outside as usize], tail));
    let outer_ty = sorts[1 + if c.good { c.outside } else { c.inside } as usize];
    let def = |name: u64, ty: u64, value: u64| {
        format!(
            "\"def\":{{\"all\":[{name}],\"hints\":\"opaque\",\"levelParams\":[],\"name\":{name},\"safety\":\"safe\",\"type\":{ty},\"value\":{value}}}"
        )
    };
    row(def(1, ignore_ty, ignore_value));
    row(format!(
        "\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":{witness_ty}}}"
    ));
    row(def(3, outer_ty, outer));
    out
}

fn chains() -> Vec<Case> {
    let mut out = Vec::new();
    for length in [
        16, 4086, 4089, 4090, 4091, 4092, 4093, 4094, 4095, 4096, 4097, 4900,
    ] {
        for (inside, outside) in [(0, 1), (1, 0), (0, 3), (3, 1)] {
            for place in ["tail", "domain", "nested"] {
                for good in [true, false] {
                    let c = Chain {
                        length,
                        inside,
                        outside,
                        place,
                        good,
                    };
                    let blame = (!good).then(|| "outer".to_string());
                    out.push(Case {
                        label: format!("{c:?}"),
                        good,
                        blame,
                        text: Source::Chain(c),
                    });
                }
            }
        }
    }
    out
}

// ---- Running a checker

/// From rats-script: nothing is complete unless each thing asked for was reported and is as it should be.
fn complete(expected: u64, reported: u64, proved: u64) -> bool {
    expected > 0 && reported == expected && proved == reported
}

struct Options {
    also: Option<(String, String)>,
    jobs: usize,
    limit: Duration,
    declines: bool,
    keep: Option<PathBuf>,
    /// What the checker says when it rejects a declaration, with {} for its name.
    says: Option<String>,
    checker: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Accept,
    Reject,
    /// It rejected the file, but did not name the declaration that is wrong.
    Elsewhere,
    Decline,
    /// It crashed, or ended with another code.
    Crash,
    Timeout,
}

fn judge(
    o: &Options,
    file: &Path,
    out: &Path,
    blame: Option<&str>,
    extra: Option<&(String, String)>,
) -> io::Result<Verdict> {
    let args = o.checker[1..]
        .iter()
        .map(|a| a.replace("{}", &file.to_string_lossy()));
    let blame = blame.and_then(|b| Some(o.says.as_ref()?.replace("{}", b)));
    let output = fs::File::create(out)?;
    let mut cmd = Command::new(&o.checker[0]);
    cmd.args(args)
        .stdin(Stdio::null())
        .stdout(output.try_clone()?)
        .stderr(output);
    if let Some((k, v)) = extra {
        cmd.env(k, v);
    }
    let (mut child, start) = (cmd.spawn()?, Instant::now());
    let mut nap = Duration::from_micros(500);
    loop {
        if let Some(status) = child.try_wait()? {
            return Ok(match status.code() {
                Some(0) => Verdict::Accept,
                Some(1) => match &blame {
                    Some(b) if !String::from_utf8_lossy(&fs::read(out)?).contains(b) => {
                        Verdict::Elsewhere
                    }
                    _ => Verdict::Reject,
                },
                Some(2) => Verdict::Decline,
                _ => Verdict::Crash,
            });
        }
        if start.elapsed() > o.limit {
            child.kill()?;
            child.wait()?;
            return Ok(Verdict::Timeout);
        }
        thread::sleep(nap);
        nap = (nap * 2).min(Duration::from_millis(20));
    }
}

/// A folder of our own that goes away at the end.
struct Folder(PathBuf);

impl Folder {
    fn new() -> io::Result<Folder> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let path = env::temp_dir().join(format!("lean_checks-{}-{nanos}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Folder(path))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check(o: &Options, cases: &[Case], base: Option<&Export>) -> io::Result<bool> {
    let (folder, next) = (Folder::new()?, AtomicUsize::new(0));
    let runs: Vec<Option<&(String, String)>> = if o.also.is_some() {
        vec![None, o.also.as_ref()]
    } else {
        vec![None]
    };
    let results = Mutex::new(Vec::new());
    let work = |worker: usize| -> io::Result<()> {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(case) = cases.get(i) else {
                return Ok(());
            };
            let own = folder.0.join(format!("{worker}.ndjson"));
            let text = match &case.text {
                Source::File(_) => None,
                Source::Text(t) => Some(t.clone()),
                Source::Chain(c) => Some(chain(*c)),
                Source::Claims(claims) => {
                    let mut e = base.expect("claims come with a base").clone();
                    claims
                        .iter()
                        .enumerate()
                        .for_each(|(k, c)| state(&mut e, &format!("claim{k}"), c));
                    Some(e.text())
                }
            };
            let file = if let Source::File(f) = &case.text {
                f
            } else {
                &own
            };
            if let Some(t) = &text {
                fs::write(file, t)?;
            }
            for (r, extra) in runs.iter().enumerate() {
                let v = judge(
                    o,
                    file,
                    &folder.0.join(format!("{worker}.out")),
                    case.blame.as_deref(),
                    *extra,
                )?;
                let want = if case.good {
                    Verdict::Accept
                } else {
                    Verdict::Reject
                };
                let fine = v == want || (o.declines && v == Verdict::Decline);
                if let (false, Some(dir)) = (fine, &o.keep) {
                    fs::create_dir_all(dir)?;
                    fs::copy(file, dir.join(format!("case-{i}.ndjson")))?;
                }
                results
                    .lock()
                    .expect("no worker panicked")
                    .push((r, i, v, fine));
            }
        }
    };
    thread::scope(|s| {
        let workers: Vec<_> = (0..o.jobs)
            .map(|w| s.spawn(move || work(w)))
            .collect::<Vec<_>>();
        workers.into_iter().try_for_each(|w| {
            w.join()
                .unwrap_or_else(|_| Err(io::Error::other("a worker panicked")))
        })
    })?;
    let mut results = results.into_inner().expect("no worker panicked");
    results.sort_unstable();
    let mut all = true;
    for (r, extra) in runs.iter().enumerate() {
        let run = if r == 0 {
            "normally".to_string()
        } else {
            extra
                .map(|(k, v)| format!("with {k}={v}"))
                .unwrap_or_default()
        };
        let (mut counts, mut judged, mut fine) = (BTreeMap::new(), BTreeSet::new(), 0);
        for (_, i, v, ok) in results.iter().filter(|x| x.0 == r) {
            *counts.entry((cases[*i].good, *v)).or_insert(0u64) += 1;
            judged.insert(*i);
            fine += u64::from(*ok);
            if !ok {
                println!(
                    "WRONG {run}: {:?}, but should {}: case {i}, {}",
                    v,
                    if cases[*i].good { "accept" } else { "reject" },
                    cases[*i].label
                );
            }
        }
        let counts: Vec<String> = counts
            .iter()
            .map(|((g, v), n)| format!("{n} {} {v:?}", if *g { "good" } else { "bad" }))
            .collect();
        let done = complete(cases.len() as u64, judged.len() as u64, fine);
        println!(
            "{run}: {} cases, {}: {}",
            cases.len(),
            counts.join(", "),
            if done { "ok" } else { "FAILED" }
        );
        all &= done;
    }
    Ok(all)
}

fn rows(path: &str) -> Result<Vec<Json>, String> {
    fs::read_to_string(path)
        .map_err(|e| format!("{path}: {e}"))?
        .lines()
        .map(parse)
        .collect()
}

fn run() -> Result<bool, String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage = || {
        "usage: lean_checks suite|names|terms|blocks|nested|numerals [OPTIONS] [PATH...] -- CHECKER ARGS {}".to_string()
    };
    let split = args.iter().position(|a| a == "--").ok_or_else(usage)?;
    let checker = args[split + 1..].to_vec();
    if checker.len() < 2 || !checker.iter().any(|a| a.contains("{}")) {
        return Err(usage());
    }
    let mut o = Options {
        also: None,
        jobs: 4,
        limit: Duration::from_secs(60),
        declines: false,
        keep: None,
        says: None,
        checker,
    };
    let (mut paths, mut rest) = (Vec::new(), args[..split].iter());
    while let Some(a) = rest.next() {
        let mut value = || rest.next().cloned().ok_or(format!("{a} needs a value"));
        match a.as_str() {
            "--also" => {
                let v = value()?;
                let (k, v) = v.split_once('=').ok_or("--also takes VAR=VALUE")?;
                o.also = Some((k.into(), v.into()));
            }
            "--jobs" => {
                o.jobs = value()?
                    .parse()
                    .ok()
                    .filter(|n| *n > 0)
                    .ok_or("--jobs takes a number from 1")?
            }
            "--seconds" => {
                o.limit =
                    Duration::from_secs(value()?.parse().map_err(|_| "--seconds takes a number")?)
            }
            "--declines" => o.declines = true,
            "--keep" => o.keep = Some(value()?.into()),
            "--says" => o.says = Some(value()?),
            _ if a.starts_with("--") => return Err(format!("unknown option {a}")),
            _ => paths.push(a.clone()),
        }
    }
    if paths.is_empty() || (paths.len() == 1) != (paths[0] == "nested") {
        return Err(usage());
    }
    let (mut cases, mut base) = (Vec::new(), None);
    match paths[0].as_str() {
        "suite" => {
            for dir in &paths[1..] {
                for (sub, good) in [("good", true), ("bad", false)] {
                    let dir = Path::new(dir).join(sub);
                    find(&dir, good, &mut cases).map_err(|e| format!("{}: {e}", dir.display()))?;
                }
            }
        }
        "names" => {
            for path in &paths[1..] {
                let e = Export::new(&rows(path)?)?;
                // The file itself is the control.
                cases.push(Case {
                    label: format!("{path} unchanged"),
                    good: true,
                    blame: None,
                    text: Source::Text(e.text()),
                });
                for marker in MARKERS.iter().chain(&["someParam"]) {
                    for strip in [false, true] {
                        let label = format!(
                            "{path}: {marker}, {}",
                            if strip {
                                "dropped in the recursor"
                            } else {
                                "kept"
                            }
                        );
                        cases.push(Case {
                            label,
                            good: false,
                            blame: None,
                            text: Source::Text(marked(&e, marker, strip)),
                        });
                    }
                }
            }
        }
        "terms" => {
            for path in &paths[1..] {
                terms(path, &Export::new(&rows(path)?)?, &mut cases);
            }
        }
        "blocks" => {
            for path in &paths[1..] {
                blocks(path, &rows(path)?, &mut cases)?;
            }
        }
        "nested" => cases = chains(),
        "numerals" => {
            let text = fs::read_to_string(&paths[1]).map_err(|e| format!("{}: {e}", paths[1]))?;
            let mut wanted: Vec<String> = OPERATIONS.iter().map(|o| format!("Nat.{o}")).collect();
            wanted.extend(
                [
                    "ByteArray.size",
                    "ByteArray.getAsNat!",
                    "Eq",
                    "String",
                    "Bool",
                    "Nat",
                ]
                .map(String::from),
            );
            let e = Export::new(&cut(&text, &wanted)?)?;
            if e.legacy {
                return Err("numerals needs an export of format 3.2".into());
            }
            base = Some(e);
            let (right, wrong) = claims();
            cases.push(Case {
                label: "all right claims".into(),
                good: true,
                blame: None,
                text: Source::Claims(right.clone()),
            });
            for (good, claims) in [(true, right), (false, wrong)] {
                cases.extend(claims.into_iter().map(|c| Case {
                    label: format!("{c:?}"),
                    good,
                    blame: None,
                    text: Source::Claims(vec![c]),
                }));
            }
        }
        _ => return Err(usage()),
    }
    check(&o, &cases, base.as_ref()).map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("lean_checks: {e}");
            ExitCode::from(2)
        }
    }
}
