use rats_script::{accept, advance, complete};

#[test]
fn compare_counts_at_both_ends_without_arithmetic() {
    let counts = [0, 1, 2, 3, u64::MAX - 1, u64::MAX];
    for expected in counts {
        for reported in counts {
            for proved in counts {
                let all_equal = [reported, proved].iter().all(|&n| n == expected);
                assert_eq!(
                    complete(expected, reported, proved),
                    expected != 0 && all_equal
                );
            }
        }
    }
}

#[test]
fn each_safety_condition_is_necessary() {
    for flags in 0..16 {
        let has = |n| flags & n != 0;
        assert_eq!(accept(has(1), has(2), has(4), has(8)), flags == 15);
    }
}

#[test]
fn a_later_success_cannot_clear_a_failure() {
    for failures in 0..256 {
        let steps = (0..8).map(|n| failures & (1 << n) == 0);
        assert_eq!(steps.fold(true, advance), failures == 0);
    }
}
