//! Enumerate all 16 sets of possible transfers, including the empty set.
use rats_flow::{BREAK, CONTINUE, Flow, PASS, RET, STOP, choice, loop_exit, sequence, switch_exit};

const NEXT: u8 = 1;
const BRK: u8 = 2;
const CONT: u8 = 4;
const RETURN: u8 = 8;

fn paths(bits: u8) -> Flow {
    Flow {
        next: bits & NEXT != 0,
        brk: bits & BRK != 0,
        cont: bits & CONT != 0,
        ret: bits & RETURN != 0,
    }
}

#[test]
fn sequence_only_runs_the_second_statement_after_fallthrough() {
    for a in 0..16u8 {
        for b in 0..16u8 {
            let successors = if a & NEXT == 0 { 0 } else { b };
            assert_eq!(
                sequence(paths(a), paths(b)),
                paths((a & !NEXT) | successors)
            );
            assert_eq!(choice(paths(a), paths(b)), paths(a | b));
        }
    }
}

#[test]
fn switch_and_loop_consume_exactly_their_own_transfers() {
    for bits in 0..16u8 {
        let switched = if bits & BRK == 0 {
            bits
        } else {
            (bits ^ BRK) | NEXT
        };
        assert_eq!(switch_exit(paths(bits)), paths(switched));
        for may_skip in [false, true] {
            for may_finish in [false, true] {
                let mut exits = if may_skip { NEXT } else { 0 };
                for event in [NEXT, BRK, CONT, RETURN] {
                    if bits & event != 0 {
                        exits |= match event {
                            RETURN => RETURN,
                            BRK => NEXT,
                            NEXT | CONT if may_finish => NEXT,
                            _ => 0,
                        };
                    }
                }
                assert_eq!(loop_exit(paths(bits), may_skip, may_finish), paths(exits));
            }
        }
    }
}

#[test]
fn a_switch_can_pass_continue_to_its_enclosing_loop() {
    assert_eq!(sequence(RET, PASS), RET);
    assert_eq!(sequence(STOP, RET), STOP);
    let branch = choice(BREAK, CONTINUE);
    assert_eq!(switch_exit(branch), choice(PASS, CONTINUE));
    assert_eq!(loop_exit(branch, false, false), PASS);
    assert_eq!(loop_exit(CONTINUE, false, false), STOP);
    assert_eq!(loop_exit(CONTINUE, false, true), PASS);
    assert_eq!(loop_exit(RET, true, false), choice(PASS, RET));
}
