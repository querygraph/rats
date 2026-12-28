//! Width checks and little-endian wiring used by the compiler.
//! The Rattle check removes only the //% prefix from contract lines.

//% #[total]
//@ ensures result ==> n == 32 || n == 64
//@ ensures n == 32 || n == 64 ==> result
pub fn word(n: u8) -> bool
//% ensures { result ≡ true ↔ (n ≡ 32 ⊎ n ≡ 64) }
{
    n == 32 || n == 64
}

//% #[total]
//@ ensures result ==> count < width
//@ ensures count < width ==> result
pub fn shift_ok(width: u8, count: u64) -> bool
//% ensures { result ≡ true ↔ count < width }
{
    count < u64::from(width)
}

/// Input bit for one output position. The width denotes padding, including
/// an out-of-range output position or a shift by the entire word.
//% #[total]
//@ ensures result <= width
//@ ensures out >= width || count >= width ==> result == width
//@ ensures left && result < width ==> result + count == out
//@ ensures !left && result < width ==> result == out + count
//@ ensures left && count <= out && out < width ==> result < width
//@ ensures !left && out + count < width ==> result < width
//@ ensures left && count > out ==> result == width
//@ ensures !left && out + count >= width ==> result == width
pub fn source_bit(width: u8, count: u8, out: u8, left: bool) -> u8
//% requires { count < width }
//% requires { out < width }
//% ensures bound { result ≤ width }
//% ensures low { left ≡ true → (result < width ↔ count ≤ out) }
//% ensures high { left ≡ false → (result < width ↔ out + count < width) }
//% ensures l { left ≡ true → result < width → result + count ≡ out }
//% ensures r { left ≡ false → result < width → result ≡ out + count }
{
    if out >= width || count >= width {
        width
    } else if left {
        if out < count { width } else { out - count }
    } else if out >= width - count {
        width
    } else {
        out + count
    }
}

/// Classify a nonempty output span before the AnTT generator splits it.
/// A full span comes from consecutive input bits starting at `first`.
pub struct ShiftBlock {
    pub zero: bool,
    pub full: bool,
    pub first: u8,
}

/// An empty or out-of-bounds block can use neither shortcut.
//% #[total]
//@ ensures size == 0 || start + size > width ==> !result.zero && !result.full
//@ ensures result.full ==> !result.zero && result.first + size <= width
pub fn shift_block(width: u8, count: u8, left: bool, start: u8, size: u8) -> ShiftBlock
//% requires { count < width }
//% requires { 0 < size }
//% requires { start + size ≤ width }
//% ensures zero_left { left ≡ true → (result.zero ≡ true ↔ start + size ≤ count) }
//% ensures zero_right { left ≡ false → (result.zero ≡ true ↔ width ≤ start + count) }
//% ensures full_left { left ≡ true → (result.full ≡ true ↔ count ≤ start) }
//% ensures full_right { left ≡ false → (result.full ≡ true ↔ start + size + count ≤ width) }
//% ensures fits { result.full ≡ true → result.first + size ≤ width }
//% ensures l { left ≡ true → result.full ≡ true → result.first + count ≡ start }
//% ensures r { left ≡ false → result.full ≡ true → result.first ≡ start + count }
//% ensures leaf { size ≡ 1 → (result.zero ≡ true ⊎ result.full ≡ true) }
{
    if size == 0 || start >= width || size > width - start {
        return ShiftBlock {
            zero: false,
            full: false,
            first: width,
        };
    }
    let first = source_bit(width, count, start, left);
    let last = source_bit(width, count, start + size - 1, left);
    ShiftBlock {
        zero: first == width && last == width,
        full: first < width && last < width,
        first,
    }
}

/// Rank a bit for low-first or high-first traversal of a decision diagram.
/// Reversing a second time restores the original rank.
//% #[total]
//@ ensures high ==> result + bit == 255
//@ ensures !high ==> result == bit
pub fn order(bit: u8, high: bool) -> u8
//% ensures descending { high ≡ true → result + bit ≡ 255 }
//% ensures ascending { high ≡ false → result ≡ bit }
{
    if high { 255 - bit } else { bit }
}
