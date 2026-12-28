# Rats

Rats is a proving ground for the subset of Rust that Box and Lux use
with Rattle. Each library is ordinary, dependency-free Rust. Cargo, Rat
and Rox all read the same `src/lib.rs` in that library.

| Cargo package | Rust import and Rat name | Used by | Functions | Rox rules | Direct Rattle postconditions |
| --- | --- | --- | ---: | ---: | ---: |
| [rats-layout](crates/layout/src/lib.rs) | `rats_layout` | Box and Lux | 5 | 16 | 17 |
| [rats-flow](crates/flow/src/lib.rs) | `rats_flow` | Lux | 4 | 7 | 15 |

Use `rats-` for every Cargo package in this dialect. Rat uses underscores
in package names. The root `rats-checks` package only runs tests. All
packages have `publish = false`. Use the Git repository while the design
settles. The Cargo names above are also the planned crates.io names.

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
diagram traversal. Lux also uses `shift_block` to classify a span as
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
   Mutating the shift boundary or letting a skipped statement run must
   fail the named goal. A build failure cannot satisfy those controls.

The proofs cover the functions in the table. The host compilers, proof
generators, command runners and the correspondence between Rust and its
translation have separate trust boundaries.

## Use the source

Pin each dependency to the same full commit in
`https://github.com/querygraph/rats`. Box needs only `rats-layout`.
Lux also uses `rats-flow`. A Rat consumer can use the corresponding
`crates/layout` and `crates/flow` paths from that exact checkout. Keep
the reusable implementations, contracts, probes and counterexamples here.

For a new member add `crates/<name>` to both workspaces. Use matching
versions and a shared Rust source for Cargo and Rat. Add its native tests,
direct goals, a failing control and an inventory in
[tools/rox-tests.rs](tools/rox-tests.rs). Run `make check` before advancing
a consumer pin.

[Apache-2.0](LICENSE) · [Origins](NOTICE)
