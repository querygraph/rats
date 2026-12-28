//! Finite effects of executing a statement once. Each flag describes
//! a possible transfer. Stop, throw and jumps have no local successor.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Flow {
    pub next: bool,
    pub brk: bool,
    pub cont: bool,
    pub ret: bool,
}

pub const STOP: Flow = Flow {
    next: false,
    brk: false,
    cont: false,
    ret: false,
};
pub const PASS: Flow = Flow { next: true, ..STOP };
pub const BREAK: Flow = Flow { brk: true, ..STOP };
pub const CONTINUE: Flow = Flow { cont: true, ..STOP };
pub const RET: Flow = Flow { ret: true, ..STOP };

//% #[total]
//@ ensures !a.next ==> !result.next
//@ ensures a.ret ==> result.ret
pub fn sequence(a: Flow, b: Flow) -> Flow
//% ensures next_path { result.next ≡ true ↔ (a.next ≡ true) × (b.next ≡ true) }
//% ensures returns { result.ret ≡ true ↔ (a.ret ≡ true) ⊎ ((a.next ≡ true) × (b.ret ≡ true)) }
//% ensures breaks { result.brk ≡ true ↔ (a.brk ≡ true) ⊎ ((a.next ≡ true) × (b.brk ≡ true)) }
//% ensures continues { result.cont ≡ true ↔ (a.cont ≡ true) ⊎ ((a.next ≡ true) × (b.cont ≡ true)) }
{
    Flow {
        next: a.next && b.next,
        brk: a.brk || (a.next && b.brk),
        cont: a.cont || (a.next && b.cont),
        ret: a.ret || (a.next && b.ret),
    }
}

//% #[total]
//@ ensures a.ret || b.ret ==> result.ret
pub fn choice(a: Flow, b: Flow) -> Flow
//% ensures next_path { result.next ≡ true ↔ (a.next ≡ true) ⊎ (b.next ≡ true) }
//% ensures returns { result.ret ≡ true ↔ (a.ret ≡ true) ⊎ (b.ret ≡ true) }
//% ensures breaks { result.brk ≡ true ↔ (a.brk ≡ true) ⊎ (b.brk ≡ true) }
//% ensures continues { result.cont ≡ true ↔ (a.cont ≡ true) ⊎ (b.cont ≡ true) }
{
    Flow {
        next: a.next || b.next,
        brk: a.brk || b.brk,
        cont: a.cont || b.cont,
        ret: a.ret || b.ret,
    }
}

//% #[total]
//@ ensures !result.brk
//@ ensures a.brk ==> result.next
pub fn switch_exit(a: Flow) -> Flow
//% ensures outside { result.brk ≡ false }
//% ensures paths { result.next ≡ true ↔ (a.next ≡ true) ⊎ (a.brk ≡ true) }
//% ensures continues { result.cont ≡ a.cont }
//% ensures returns { result.ret ≡ a.ret }
{
    Flow {
        next: a.next || a.brk,
        brk: false,
        cont: a.cont,
        ret: a.ret,
    }
}

//% #[total]
//@ ensures !result.brk && !result.cont
//@ ensures a.brk || may_skip ==> result.next
pub fn loop_exit(a: Flow, may_skip: bool, may_finish: bool) -> Flow
//% ensures outside { (result.brk ≡ false) × (result.cont ≡ false) }
//% ensures returns { result.ret ≡ a.ret }
//% ensures exits { result.next ≡ true ↔ ((a.brk ≡ true) ⊎ (may_skip ≡ true)) ⊎ ((may_finish ≡ true) × ((a.next ≡ true) ⊎ (a.cont ≡ true))) }
{
    Flow {
        next: a.brk || may_skip || (may_finish && (a.next || a.cont)),
        brk: false,
        cont: false,
        ret: a.ret,
    }
}
