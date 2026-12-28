//! Independent Rust oracles for the layout consumed by Box and Lux.
use rats_layout::{order, shift_block, shift_ok, source_bit, word};

#[test]
fn width_count_output_is_the_shared_call_order() {
    assert_eq!(source_bit(32, 3, 5, true), 2);
    assert_eq!(source_bit(32, 3, 5, false), 8);
    assert_eq!(source_bit(32, 3, 2, true), 32);
    assert_eq!(source_bit(32, 5, 3, true), 32);
    assert_eq!(source_bit(32, 31, 31, true), 0);
    assert_eq!(source_bit(32, 31, 1, false), 32);
}

#[test]
fn source_bit_matches_signed_offsets_for_every_byte_triple() {
    // Signed, widened indexing is independent of both production guard trees.
    for width in 0..=u8::MAX {
        for count in 0..=u8::MAX {
            for out in 0..=u8::MAX {
                for left in [false, true] {
                    let delta = if left {
                        -i16::from(count)
                    } else {
                        i16::from(count)
                    };
                    let index = i16::from(out) + delta;
                    let expected = if out < width && (0..i16::from(width)).contains(&index) {
                        index as u8
                    } else {
                        width
                    };
                    assert_eq!(
                        source_bit(width, count, out, left),
                        expected,
                        "width={width} count={count} out={out} left={left}"
                    );
                }
            }
        }
    }
}

#[test]
fn ranks_and_guards_cover_extreme_inputs() {
    for byte in 0..=u8::MAX {
        assert_eq!(order(byte, false), byte);
        assert_eq!(order(byte, true), !byte);
        assert_eq!(order(order(byte, true), true), byte);
        // word is Lux's paired-word predicate. Box also uses 8- and 16-bit shifts.
        assert_eq!(word(byte), matches!(byte, 32 | 64));
        for count in 0..=256u64 {
            assert_eq!(shift_ok(byte, count), count < u64::from(byte));
        }
        assert!(!shift_ok(byte, 1 << 32));
        assert!(!shift_ok(byte, u64::MAX));
    }
}

fn mask(width: u8) -> u64 {
    u64::MAX >> (64 - width)
}

fn native(value: u64, width: u8, count: u8, left: bool) -> u64 {
    if count >= width {
        0
    } else if left {
        (value << count) & mask(width)
    } else {
        value >> count
    }
}

#[test]
fn wiring_matches_native_shifts_on_every_one_hot_input() {
    for width in [8u8, 16, 32, 64] {
        for count in 0..=width {
            for left in [false, true] {
                for bit in 0..width {
                    let expected = native(1 << bit, width, count, left);
                    let mut got = 0u64;
                    for out in 0..width {
                        if source_bit(width, count, out, left) == bit {
                            got |= 1 << out;
                        }
                    }
                    assert_eq!(
                        got, expected,
                        "width={width} count={count} bit={bit} left={left}"
                    );
                }
            }
        }
    }
}

#[test]
fn every_valid_span_matches_a_shifted_word_of_ones() {
    for width in [1u8, 3, 8, 16, 32, 64] {
        for count in (0..=width).chain([u8::MAX]) {
            for left in [false, true] {
                let ones = native(mask(width), width, count, left);
                for start in 0..width {
                    for size in 1..=width - start {
                        let block = shift_block(width, count, left, start, size);
                        let bits = (ones >> start) & mask(size);
                        assert_eq!(block.zero, bits == 0);
                        assert_eq!(block.full, bits == mask(size));
                        if block.full {
                            let first = if left { start - count } else { start + count };
                            assert_eq!(block.first, first);
                            assert!(block.first + size <= width);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn invalid_spans_never_take_a_shortcut_even_at_the_byte_boundary() {
    for width in [0, 1, 8, 16, 32, 64, 254, 255] {
        for (start, size) in [(0, 0), (width, 1), (1, 255), (254, 2), (255, 255)] {
            for left in [false, true] {
                let block = shift_block(width, 0, left, start, size);
                assert!(!block.zero && !block.full);
                assert_eq!(block.first, width);
            }
        }
    }
    let full = shift_block(255, 0, true, 0, 255);
    assert!(full.full && !full.zero);
    assert_eq!(full.first, 0);
}
