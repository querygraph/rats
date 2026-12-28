//! Pure checks for scripts that collect evidence. The caller compares rule
//! identities, supplies counts and runs each step. A failed step stays failed.

/// Every requested rule must appear exactly once and be proved. The caller
/// has already matched the returned rows to the requested rules.
//% #[total]
//@ ensures result ==> expected > 0 && reported == expected && proved == reported
//@ ensures expected > 0 && reported == expected && proved == reported ==> result
pub fn complete(expected: u64, reported: u64, proved: u64) -> bool
//% ensures exact { result ≡ true ↔ (0 < expected) × (reported ≡ expected) × (proved ≡ reported) }
{
    expected > 0 && reported == expected && proved == reported
}

/// An accepted function needs every safety check as well as all its rules.
//% #[total]
//@ ensures result ==> safe && nonpanicking && ends && complete
//@ ensures safe && nonpanicking && ends && complete ==> result
pub fn accept(safe: bool, nonpanicking: bool, ends: bool, complete: bool) -> bool
//% ensures checked { result ≡ true ↔ (safe ≡ true) × (nonpanicking ≡ true) × (ends ≡ true) × (complete ≡ true) }
{
    safe && nonpanicking && ends && complete
}

/// Start with true and fold over the results in order.
//% #[total]
//@ ensures result ==> ready && ok
//@ ensures ready && ok ==> result
pub fn advance(ready: bool, ok: bool) -> bool
//% ensures step { result ≡ true ↔ (ready ≡ true) × (ok ≡ true) }
{
    ready && ok
}
