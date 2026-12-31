//! Give a checker of Lean exports files with few rows, one of which is a very long line.
//! Passing means that these runs went well. It does not prove that the checker is free of races, and nothing in this
//! script is proved.
//!
//!   long_record GOOD.ndjson BAD.ndjson [OPTIONS] -- CHECKER ARGS
//!
//! In ARGS, {} stands for the file and {j} for the number of threads. GOOD and BAD are small exports of at most 1 MB.
//! The checker must accept GOOD with exit code 0 and refuse BAD with 1. Every file made from one of them must get the
//! same answer, since only what does not matter gets long: an early name, the last name, a field of the first line and
//! the list of a declaration's companions. If GOOD has a number literal 0, one of up to a million digits comes too.
//! Each change is first tried with a length of 1. If that already changes the answer, the long ones say nothing.
//!
//!   --threads A,B,C    numbers of threads (2,4,8)
//!   --sizes A,B,C      bytes of the long part (5000,1000000,3000000)
//!   --runs N           runs of each case (3); files over 50 MB run once
//!   --also VAR=VALUE   run each case once more with this in the environment; may be given several times
//!   --seconds N        time for one run (60)
//!   --declines         exit code 2 is no failure; it is counted either way
//!   --dir DIR          where to make the files (the system's folder for temporary files)
//!   --disk MB          the largest file that may be made (100)
//!
//! There is one file at a time. It is written piece by piece, so this script needs little memory, and removed after its
//! runs, also when the script fails. The checker's own memory is not limited here, and it may need many times the
//! length of the line. It ends with 0 only if every run gave the right answer, with 1 if one did not, and with 2 if it
//! could not do its work.
#![forbid(unsafe_code)]
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Duration, Instant};
use std::{collections::BTreeMap, env, fs, io, process, thread};

/// The last parts of names that a kernel may look for, or must, so they stay what they are.
const KNOWN: [&str; 40] = [
    "Nat", "zero", "succ", "add", "sub", "mul", "div", "mod", "gcd", "beq", "ble", "land", "lor", "xor", "shiftLeft",
    "shiftRight", "pow", "log2", "Bool", "true", "false", "Eq", "refl", "rec", "Quot", "mk", "lift", "ind", "String",
    "ofList", "ofNat", "List", "nil", "cons", "Char", "UInt8", "ByteArray", "Array", "eagerReduce", "size",
];

/// What fills the long part.
enum Fill {
    /// This byte again and again.
    Byte(u8),
    /// This number again and again, with commas between.
    List(String),
}

/// A place in a file whose content does not matter: bytes `from` to `to`.
struct Place {
    what: &'static str,
    from: usize,
    to: usize,
    fill: Fill,
    /// A longer one is left out.
    most: usize,
}

/// The places in an export that can get long.
fn places(text: &str) -> Vec<Place> {
    let mut out = Vec::new();
    let mut names = Vec::new();
    let (mut number, mut list) = (None, None);
    let mut at = 0;
    for (i, line) in text.split_inclusive('\n').enumerate() {
        // The string after the last `key` in the line.
        let string = |key: &str| {
            let from = line.rfind(key)? + key.len();
            Some((at + from, at + from + line[from..].find('"')?))
        };
        if i == 0 {
            if let Some((from, to)) = string("\"githash\":\"") {
                out.push(Place { what: "a field of the first line", from, to, fill: Fill::Byte(b'x'), most: usize::MAX });
            }
        } else if line.starts_with("{\"in\":") && line.contains(",\"str\":{\"pre\":") {
            if let Some((from, to)) = string("\"str\":\"") {
                if !line.contains('\\') && !KNOWN.contains(&&text[from..to]) {
                    names.push((from, to));
                }
            }
        } else if line.contains("\"natVal\":\"0\"") && number.is_none() {
            number = string("\"natVal\":\"");
        } else if line.starts_with("{\"def\":{\"all\":[") || line.starts_with("{\"thm\":{\"all\":[") {
            let from = line.find('[').unwrap_or(0) + 1;
            if let Some(n) = line[from..].find(']') {
                let one = line[from..from + n].split(',').next().unwrap_or("").to_string();
                list = Some((at + from, at + from + n, one));
            }
        }
        at += line.len();
    }
    if let Some(&(from, to)) = names.first() {
        out.push(Place { what: "an early name", from, to, fill: Fill::Byte(b'x'), most: usize::MAX });
    }
    if let (Some(&(from, to)), true) = (names.last(), names.len() > 1) {
        out.push(Place { what: "the last name", from, to, fill: Fill::Byte(b'x'), most: usize::MAX });
    }
    if let Some((from, to, one)) = list {
        out.push(Place { what: "the companions of a declaration", from, to, fill: Fill::List(one), most: usize::MAX });
    }
    if let Some((from, to)) = number {
        out.push(Place { what: "a number", from, to, fill: Fill::Byte(b'7'), most: 1_000_000 });
    }
    out
}

/// A file that is gone when this goes, however that comes about.
struct Made(PathBuf);

impl Drop for Made {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Write `text` with about `size` bytes at a place, and say how long the file is.
fn make(path: &Path, text: &str, p: &Place, size: usize) -> io::Result<u64> {
    let mut w = BufWriter::new(fs::File::create(path)?);
    w.write_all(text[..p.from].as_bytes())?;
    match &p.fill {
        Fill::Byte(b) => {
            let piece = vec![*b; size.min(65_536)];
            let mut left = size;
            while left > 0 {
                let n = left.min(piece.len());
                w.write_all(&piece[..n])?;
                left -= n;
            }
        }
        Fill::List(one) => {
            w.write_all(one.as_bytes())?;
            for _ in 1..size / (one.len() + 1) {
                write!(w, ",{one}")?;
            }
        }
    }
    w.write_all(text[p.to..].as_bytes())?;
    w.flush()?;
    Ok(fs::metadata(path)?.len())
}

struct Options {
    threads: Vec<String>,
    sizes: Vec<usize>,
    runs: u64,
    settings: Vec<Option<(String, String)>>,
    limit: Duration,
    declines: bool,
    dir: PathBuf,
    disk: usize,
}

/// One run of the checker: its exit code as text, or what happened instead.
fn run(command: &[String], file: &Path, threads: &str, set: &Option<(String, String)>, limit: Duration) -> io::Result<String> {
    let file = file.to_string_lossy();
    let mut c = Command::new(&command[0]);
    c.args(command[1..].iter().map(|a| a.replace("{}", &file).replace("{j}", threads)));
    if let Some((k, v)) = set {
        c.env(k, v);
    }
    let start = Instant::now();
    let mut child = c.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn()?;
    loop {
        if let Some(s) = child.try_wait()? {
            return Ok(s.code().map_or("a signal".into(), |c| c.to_string()));
        }
        if start.elapsed() > limit {
            child.kill()?;
            child.wait()?;
            return Ok("too slow".into());
        }
        thread::sleep(Duration::from_millis(2));
    }
}

fn check(o: &Options, inputs: &[String], command: &[String]) -> io::Result<(u64, u64)> {
    let path = o.dir.join(format!("long_record.{}.ndjson", process::id()));
    let (mut total, mut wrong) = (0, 0);
    for (input, want) in inputs.iter().zip(["0", "1"]) {
        let text = fs::read_to_string(input)?;
        if text.len() > 1_000_000 {
            return Err(io::Error::other(format!("{input} is larger than 1 MB")));
        }
        let name = Path::new(input).file_name().unwrap_or_default().to_string_lossy();
        for p in places(&text) {
            for size in [1].iter().chain(&o.sizes) {
                if *size > p.most {
                    continue;
                }
                let made = Made(path.clone());
                let bytes = make(&made.0, &text, &p, *size)?;
                let (mut seen, mut bad) = (BTreeMap::<String, u64>::new(), 0);
                for set in &o.settings {
                    for j in &o.threads {
                        for _ in 0..if bytes > 50_000_000 { 1 } else { o.runs } {
                            let end = run(command, &made.0, j, set, o.limit)?;
                            if end != want && !(o.declines && end == "2") {
                                bad += 1;
                                let with = set.as_ref().map_or(String::new(), |(k, v)| format!(", {k}={v}"));
                                println!("WRONG: {end} and not {want}: {name}, {size} bytes in {}, {j} threads{with}", p.what);
                            }
                            *seen.entry(end).or_default() += 1;
                            total += 1;
                        }
                    }
                }
                wrong += bad;
                let ends: Vec<String> = seen.iter().map(|(end, n)| format!("{n} times {end}")).collect();
                println!("{name}: {size} bytes in {}, a file of {bytes}: {}", p.what, ends.join(", "));
                if *size == 1 && bad > 0 {
                    println!("The change itself matters to this checker, so the long ones are left out.");
                    break;
                }
            }
        }
    }
    Ok((total, wrong))
}

fn options() -> Option<(Options, Vec<String>, Vec<String>)> {
    let mut o = Options {
        threads: ["2", "4", "8"].map(String::from).to_vec(),
        sizes: vec![5_000, 1_000_000, 3_000_000],
        runs: 3,
        settings: vec![None],
        limit: Duration::from_secs(60),
        declines: false,
        dir: env::temp_dir(),
        disk: 100,
    };
    let mut inputs = Vec::new();
    let mut args = env::args().skip(1);
    loop {
        let a = args.next()?;
        match a.as_str() {
            "--" => break,
            "--threads" => o.threads = args.next()?.split(',').map(String::from).collect(),
            "--sizes" => o.sizes = args.next()?.split(',').map(|s| s.parse().ok()).collect::<Option<_>>()?,
            "--runs" => o.runs = args.next()?.parse().ok()?,
            "--also" => o.settings.push(Some(args.next()?.split_once('=').map(|(k, v)| (k.into(), v.into()))?)),
            "--seconds" => o.limit = Duration::from_secs(args.next()?.parse().ok()?),
            "--declines" => o.declines = true,
            "--dir" => o.dir = args.next()?.into(),
            "--disk" => o.disk = args.next()?.parse().ok()?,
            _ if a.starts_with("--") => return None,
            _ => inputs.push(a),
        }
    }
    let command: Vec<String> = args.collect();
    let fits = o.sizes.iter().all(|s| s.saturating_add(1_000_000) <= o.disk.saturating_mul(1_000_000));
    if !fits {
        eprintln!("a file would be larger than --disk allows ({} MB)", o.disk);
        return None;
    }
    let named = command.iter().skip(1).any(|a| a.contains("{}"));
    (inputs.len() == 2 && named && o.runs > 0 && !o.threads.is_empty()).then_some((o, inputs, command))
}

fn main() -> ExitCode {
    let Some((o, inputs, command)) = options() else {
        eprintln!("usage: long_record GOOD.ndjson BAD.ndjson [OPTIONS] -- CHECKER ARGS, with {{}} for the file");
        return ExitCode::from(2);
    };
    match check(&o, &inputs, &command) {
        Ok((total, wrong)) => {
            println!("{total} runs, {wrong} wrong");
            if total > 0 && wrong == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
        }
        Err(e) => {
            eprintln!("long_record: {e}");
            ExitCode::from(2)
        }
    }
}
