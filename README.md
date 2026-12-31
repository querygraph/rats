# Rats

Rats is a proving ground for the subset of Rust that Box and Lox use
with Rattle. Each library is ordinary, dependency-free Rust. Cargo, Rat
and Rox all read the same `src/lib.rs` in that library.

| Cargo package | Rust import and Rat name | Used by | Functions | Rox rules | Direct Rattle postconditions |
| --- | --- | --- | ---: | ---: | ---: |
| [rats-layout](crates/layout/src/lib.rs) | `rats_layout` | Box and Lox | 5 | 16 | 17 |
| [rats-flow](crates/flow/src/lib.rs) | `rats_flow` | Lox | 4 | 7 | 15 |
| [rats-script](crates/script/src/lib.rs) | `rats_script` | Box, Lox and the shared Rox checker | 3 | 6 | 3 |

Use `rats-` for every Cargo package in this dialect. Rat uses underscores
in package names. The root `rats-checks` package hosts the checker and tests. All
packages have `publish = false`. Box and Lox pin the same Git revision.
The Den serves the checked libraries and standalone scripts.

## Read one output bit

`source_bit(width, count, out, left)` maps an output position back to its
input bit. Returning the width denotes zero padding. Position zero is a
real input bit.

```rust
use rats_layout::source_bit;

assert_eq!(source_bit(32, 3, 5, true), 2);  // x << 3 reads bit 2 at output 5
assert_eq!(source_bit(32, 3, 5, false), 8); // x >> 3 reads bit 8 there
assert_eq!(source_bit(32, 3, 2, true), 32); // zero padding
```

Box uses this function to wire shifts and `order` to choose a decision
diagram traversal. Both compilers use `shift_block` to classify a span as
all padding, entirely live, or mixed. The [native tests](tests/layout.rs)
compare all 33,554,432 combinations of the four `source_bit` arguments
against signed, widened indexing. They also reconstruct shifted one-hot
words for 8, 16, 32 and 64 bits.

## Follow a statement

```rust
use rats_flow::{BREAK, CONTINUE, PASS, RET, choice, sequence, switch_exit};

assert_eq!(sequence(RET, PASS), RET);
assert_eq!(switch_exit(choice(BREAK, CONTINUE)), choice(PASS, CONTINUE));
```

The first statement returns, so the second cannot restore fallthrough.
A switch consumes a break and passes a continue to the enclosing loop.
The [tests](tests/flow.rs) enumerate all 16 sets of transfer flags.

## Decide whether evidence is complete

```rust
use rats_script::{accept, advance, complete};

let missing = complete(2, 1, 1); // requested, reported, matched and proved
let partial = accept(true, true, true, missing);
assert!(!partial);
assert!(!advance(partial, true)); // a later success cannot erase a failure
```

The [Rust host](tools/check-rox.rs) parses the source with `syn`. It matches
each clause by position, line, wording and proof status before counting it.
The small `rats-script` library uses those counts and the three safety
results to decide whether to accept a function. The host and that library
are tested separately, including a mutation that accepts too few proofs.

Box and Lox also use `complete` on AnTT replays. Count every theorem row,
including an untrusted one. Compare the requested names with the distinct
trusted names, and pass their counts and the row count to `complete`.
The [replay tests](scripts/tests/den.rs) compare this decision with the
standalone Den script across missing, duplicate, extra and untrusted rows.
The compiler adapters check the kernel summaries and parse the proof logs.

## Run the checks

`make test` needs Rust with edition 2024 support. All checkers and tests
in this workspace run through Cargo. The Makefile groups the commands.
The proof targets also need Docker, [Rat](https://github.com/querygraph/rat)
and [Rox](https://github.com/querygraph/rox). Put both commands on `PATH`,
or set `ROX` to the binary. Run `rat setup` and `rox setup` for the first
use. The pinned library and containers may need an initial download.

```sh
make test           # native cases and report validation
make prove          # test, locked workspace, direct contracts and mutations
make rox            # fresh whole-crate checks with termination
make controls       # Rox must catch a refused rule and a wrong shift
make compatibility  # isolated Rust feature probes, recorded in target/rattle.json
make check          # all of the above plus rustfmt and Clippy
make den            # independent round trip in a temporary, signed local Den
make den-script     # fetch and check a single script with a script-aware Rat
```

For a single library, use a new output file. The saved-report check reads
the manifest and source again. Only the first command invokes the prover.

```sh
cargo run --locked --bin check-rox -- --crate crates/layout --out layout.json
cargo run --locked --bin check-rox -- --crate crates/layout --read layout.json
```

## What the results cover

1. [Rat](rat.toml) checks the locked packages using the revision in
   [rat.lock](rat.lock). Rat 0.3.0 marks Rust roots with the `io` capability
   even when the library performs no I/O. The workspace grants no
   `unproved` capability.
2. [Rox](tools/check-rox.rs) reads `//@ ensures` rules. The checker requires
   safety, absence of panics, termination and all rules for every function
   on x86-64 Linux. It verifies source and manifest hashes, prover identity,
   locations and agreement with the portable verdicts. Any refused clause
   or omitted function fails the check.
3. The [direct probes](tests/rattle.rs) expose only `//%` annotations in
   temporary Rust-dialect packages. They preserve the function bodies.
   These totality and result proofs use the stated preconditions. For
   example, the direct span proof assumes a valid nonempty span and a
   count below the width. Rox separately checks the invalid-span guard.
   Mutating the shift boundary, letting a skipped statement run, or
   accepting a partial rule set must fail the named goal. A build failure
   cannot satisfy those controls.

The proofs cover the functions in the table. The host compilers, proof
generators, command runners and the correspondence between Rust and its
translation have separate trust boundaries.

## Use a local Den

[The Den test](tests/den.rs) creates an empty directory and a temporary
identity. Rat proves the three libraries, the local Den rechecks them,
and a fresh client resolves exact versions against the signed index.
It compares the installed files with the workspace and proves and runs
[a Rust client](tests/den/client.rs) using all three libraries. Finally
it rebuilds `check-rox` with the installed `rats-script` source and
rechecks the installed libraries. No public registry credentials are
needed.

This route uses Rat library packages with Rust roots. The Den supplies
the checked Rust, proof inputs and notices. The checkout supplies Cargo
manifests and the native host that reads files and runs processes.
Rat's `io` grant for these Rust roots is confined to the temporary client.

## Use a script from the Den

[proof_set.rs](scripts/proof_set.rs) is one Rust file. It checks whether
each requested proof name occurs exactly once in the results. Order can
change. A duplicate, a missing name, an extra name or an empty request
fails the check.

```sh
mkdir -p target
rustc --edition=2024 scripts/proof_set.rs -o target/proof-set
target/proof-set rats_layout rats_flow -- rats_flow rats_layout  # complete
target/proof-set rats_layout rats_flow -- rats_flow rats_flow    # incomplete
```

`make den-script` uses Rat with dialect search and script support
(tested with development build `fa7545a`). With no `RAT_DEN` set,
the [Rust test](scripts/tests/den.rs)
stages `proof_set@0.1.0` in a temporary Den. Set `RAT_DEN` and `RAT_DEN_KEY`
to read from a configured Den that already has the script. The test only
writes to its own temporary directory.

For a configured Den, use `rat search --dialect rats` to list scripts and
`rat script proof_set@0.1.0 --dialect rats` to print the pinned source.
The test checks discovery and requires a request for an unknown dialect
to fail without returning any source. The client checks the signed release, dialect,
digest, and exact bytes against this checkout before it runs anything.
It then checks the script with Rattle and exercises a complete and an
incomplete input. Set both `RATS_EXPECTED` and `RATS_PROVED` to newline-
separated names to check a real run. The signature binds the source.
The tests exercise the matching behavior. The six Rox rules on
`rats-script` cover the separate library used by the evidence checker.

## Test a checker of Lean exports

[lean_checks.rs](scripts/lean_checks.rs) gives a checker files that it must
accept or refuse, and ends with 0 only if each was judged as it should be.
Its parts are a folder of `good` and `bad` exports, names that a kernel knows
but the file declares otherwise, wrong arguments, domains and local bindings,
inductive types with something wrong in one place, long function types, and
built-in operations with their operands written in every way. With `--says` the
checker must also name the declaration that is wrong.

```sh
rustc --edition=2024 -O scripts/lean_checks.rs -o target/lean-checks
target/lean-checks names init37.ndjson init38.ndjson -- ./checker {}
target/lean-checks terms init37.ndjson init38.ndjson -- ./checker {}
target/lean-checks blocks blocks37.ndjson blocks38.ndjson -- ./checker {}
target/lean-checks nested -- ./checker {}
target/lean-checks numerals Init.ndjson -- ./checker {}
target/lean-checks suite tests -- ./checker {}
```

The checker must exit with 0 to accept, 1 to reject and 2 to decline. The
exports come from lean4export and are not in this repository. The
small ones are in `tests/data` of [BLean](https://github.com/querygraph/blean),
whose Python tests this script replaces. As a control, try `true {}`
and `false {}` as the checker: both must fail. Nothing in the script is
proved.

[long_record.rs](scripts/long_record.rs) makes one line of a small export very
long and runs the checker on it with several numbers of threads. A checker that
starts its threads while it reads can start them twice on such a file, and then
refuse a correct file or crash. Only what does not matter gets long, so the
answer must stay the same.

```sh
rustc --edition=2024 -O scripts/long_record.rs -o target/long-record
target/long-record good.ndjson bad.ndjson -- ./checker -j {j} {}
```

`good.ndjson` and `bad.ndjson` are any two small exports that the checker accepts
and refuses. There is one file on disk at a time, of at most 100 MB unless
`--disk` says otherwise, and it is removed after its runs. A race may stay hidden
in every run, so passing does not prove that a checker has none.

## Use the source

Pin each dependency to the same full commit in
`https://github.com/querygraph/rats`. Box and Lox use `rats-layout` and
`rats-script`. Lox also uses `rats-flow`. A Rat consumer can use the
corresponding directories under `crates/` from that exact checkout. Keep
the reusable implementations, contracts, probes and counterexamples here.

For a new member add `crates/<name>` to both workspaces. Use matching
versions and a shared Rust source for Cargo and Rat. Add its native tests,
direct goals, a failing control and an inventory in
[tools/rox-tests.rs](tools/rox-tests.rs). Run `make check` before advancing
a consumer pin.

[Apache-2.0](LICENSE) · [Origins](NOTICE)
