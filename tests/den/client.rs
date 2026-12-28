//! This plain Rust program is built by Rat against three signed dependencies.
fn main() {
    let bit = rats_layout::source_bit(32, 3, 5, true);
    let flow = rats_flow::sequence(rats_flow::RET, rats_flow::PASS);
    let full = rats_script::complete(2, 2, 2);
    let missing = rats_script::complete(2, 1, 1);
    let good = rats_script::accept(true, true, true, full);
    let incomplete = rats_script::accept(true, true, true, missing);
    assert!(bit == 2 && !flow.next && flow.ret);
    assert!(good && !incomplete);
    assert!(!rats_script::advance(incomplete, good));
    println!(
        "read bit {} return {} complete {} partial {}",
        bit, flow.ret, good, incomplete
    );
}
