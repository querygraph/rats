# Rats

Rats is the shared proving ground for the Rust that Box and Lux can check
with Rattle. Both tools compile these functions as ordinary Rust. The
library has no runtime dependencies. Cargo and Rat start at the same
[crate root](src/lib.rs).

## One shift, two directions

`layout::source_bit(width, count, out, left)` tells a bit-level translator
where to read. It returns the width when the output bit is padding.

```rust
use rats::layout::source_bit;

assert_eq!(source_bit(32, 3, 5, true), 2);  // x << 3 reads bit 2 at output 5
assert_eq!(source_bit(32, 3, 5, false), 8); // x >> 3 reads bit 8 there
assert_eq!(source_bit(32, 3, 2, true), 32); // zero padding
```

[Layout](src/layout.rs) also checks shift counts, classifies whole spans
of bits, and ranks bits for decision diagrams. [Flow](src/flow.rs) tracks
whether a statement can fall through, break, continue or return. Its
sequence operator ignores the second statement on a path where the
first has already returned.

## Checking the crate

```sh
cargo test --locked
rat --offline prove --locked --json
```

The locked Rat run checks the Rust package with the Rattle revision in
[rat.lock](rat.lock). The `//@` lines are Rox contracts. The `//%` lines
encode additional direct Rattle obligations, including the preconditions
shown in the source. Neither set of comments becomes a proof just by
running Cargo or checking that the unmodified package loads.

Keep reusable Rust functions, contracts and counterexamples here. Pin
consumer builds to a full Git commit. The host compilers, their parsers
and their command runners are outside this crate's proof scope.
