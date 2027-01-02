#![no_std]
#![allow(deprecated)]
//! A value the contract sets in an `if` beside a store, and reads after it:
//! the block may be skipped, and the value is the one from before it.
use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Address, Env, Symbol,
};

const X: Symbol = symbol_short!("x");
const Y: Symbol = symbol_short!("y");
const Z: Symbol = symbol_short!("z");

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum SkipError {
    A = 1,
    B = 2,
}

#[inline(never)]
fn set_and_return(env: &Env, n: u32, k: u32) -> u32 {
    let mut t = 3u32;
    if n > k {
        env.storage().persistent().set(&X, &n);
        t = 9;
    }
    t
}

#[inline(never)]
fn set_and_return_u64(env: &Env, n: u32, k: u32) -> u64 {
    let mut t = 3u64;
    if n > k {
        env.storage().persistent().set(&X, &n);
        t = 9;
    }
    t
}

#[inline(never)]
fn set_and_tell(env: &Env, n: u32, k: u32) -> bool {
    let mut t = false;
    if n > k {
        env.storage().persistent().set(&X, &n);
        t = true;
    }
    env.storage().persistent().set(&Y, &k);
    t
}

#[inline(never)]
fn set_twice(env: &Env, n: u32, k: u32) -> u32 {
    let mut t = 3u32;
    if n > k {
        env.storage().persistent().set(&X, &n);
        t = 9;
    }
    env.storage().persistent().set(&Y, &t);
    t
}

#[inline(never)]
fn set_and_test(env: &Env, n: u32, k: u32) {
    let mut t = 2u32;
    if n > k {
        env.storage().persistent().set(&X, &n);
        t = 7;
    }
    env.storage().persistent().set(&Y, &n);
    if k > t {
        env.storage().persistent().set(&Z, &k);
    }
}

#[inline(never)]
fn store_the_sum(e: &Env, m: i128, t: i128) {
    e.storage().persistent().set(&Z, &(m + t));
}

#[inline(never)]
fn count_down(e: &Env, mut t: u32) {
    while t > 0 {
        e.storage().persistent().set(&Z, &(t));
        t -= 1;
    }
}

/// Two numbers, passed by reference.
pub struct Pair {
    a: u32,
    b: u32,
}

#[inline(never)]
fn both(t: u32, m: u32) -> (u32, u32) {
    (t, m)
}

#[inline(never)]
fn count_down_first(e: &Env, p: &mut Pair) {
    while p.a > 0 {
        e.storage().persistent().set(&Z, &(p.a));
        p.a -= 1;
    }
    e.storage().persistent().set(&Y, &(p.b));
}

#[inline(never)]
fn store_both(e: &Env, p: &Pair) {
    e.storage().persistent().set(&Z, &(p.a));
    e.storage().persistent().set(&Y, &(p.b));
}

#[inline(never)]
fn raise_first(p: &mut Pair) {
    p.a += 1;
}

#[contract]
pub struct Skipped;

#[contractimpl]
impl Skipped {
    pub fn from_zero(env: Env, n: u32) {
        let mut t: u32 = 0;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn from_three(env: Env, n: u32) {
        let mut t: u32 = 3;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn from_zero_u64(env: Env, n: u32) {
        let mut t: u64 = 0;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn from_zero_i128(env: Env, n: u32) {
        let mut t: i128 = 0;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn below_zero(env: Env, n: u32) {
        let mut t: i32 = 0;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = -9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn symbol(env: Env, n: u32) {
        let mut t: Symbol = symbol_short!("a");
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = symbol_short!("b");
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn flag(env: Env, n: u32) {
        let mut t: bool = false;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = true;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn key(env: Env, n: u32) {
        let mut k = X;
        if n > 5 {
            env.storage().persistent().set(&Y, &(n));
            k = Z;
        }
        env.storage().persistent().set(&k, &n);
    }

    pub fn returned(env: Env, n: u32) -> u32 {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        t
    }

    pub fn returned_u64(env: Env, n: u32) -> u64 {
        let mut t = 0u64;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        t
    }

    pub fn two_values(env: Env, n: u32) {
        let mut t = 0u32;
        let mut u = 1u64;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
            u = 8;
        }
        env.storage().persistent().set(&Z, &(t));
        env.storage().persistent().set(&X, &(u));
    }

    pub fn twice(env: Env, n: u32, m: u32) {
        let mut t = 0u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        if m > 5 {
            env.storage().persistent().set(&Y, &(m));
            t = 8;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn nested(env: Env, n: u32, m: u32) {
        let mut t = 0u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
            if m > 9 {
                env.storage().persistent().set(&Y, &(m));
                t = 8;
            }
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn tested(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        if m > t {
            env.storage().persistent().set(&Z, &(m));
        }
    }

    pub fn left_early(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            if m > 3 {
                return;
            }
            t = 7;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn picked(env: Env, n: u32) {
        let mut t = 0u32;
        if n > 5 {
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn added(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        env.storage().persistent().set(&Z, &(m + t));
    }

    pub fn computed(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn over_a_checked_sum(env: Env, n: u32, m: u32) {
        let mut t = 3u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(m + n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn over_a_panic(env: Env, n: u32, m: u32) {
        let mut t = 3u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            if m > 9 {
                panic!()
            }
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn flag_tested(env: Env, n: u32, m: u32) {
        let mut f = false;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            f = true;
        }
        env.storage().persistent().set(&Y, &(m));
        if f {
            env.storage().persistent().set(&Z, &(m));
        }
    }

    pub fn over_require_auth(env: Env, n: u32, a: Address) {
        let mut t = 2u32;
        if n > 5 {
            a.require_auth();
            t = 7;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn published(env: Env, n: u32) {
        let mut t = 2u64;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        env.events().publish((symbol_short!("e"),), t);
    }

    pub fn counted(env: Env, n: u32, m: u32) -> u32 {
        let mut t = 0u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t += 1;
        }
        if m > 5 {
            env.storage().persistent().set(&Y, &(m));
            t += 1;
        }
        t
    }

    pub fn argument_reused(env: Env, mut n: u32, m: u32) {
        env.storage().persistent().set(&X, &(n));
        n = 5;
        if m > 3 {
            env.storage().persistent().set(&Y, &(m));
            n = 6;
        }
        env.storage().persistent().set(&Z, &(n));
    }

    pub fn helper_returns(env: Env, n: u32) -> u32 {
        set_and_return(&env, n, 4)
    }

    pub fn helper_twice(env: Env, n: u32, m: u32) -> u32 {
        set_and_return(&env, n, 4) + set_and_return(&env, m, 5)
    }

    pub fn helper_flag(env: Env, n: u32, m: u32) {
        if set_and_tell(&env, n, 4) {
            env.storage().persistent().set(&Z, &(m));
        }
        if set_and_tell(&env, m, 6) {
            env.storage().persistent().set(&Z, &(n));
        }
    }

    pub fn helper_stores(env: Env, n: u32, m: u32) {
        let a = set_twice(&env, n, 4);
        let b = set_twice(&env, m, 6);
        env.storage().persistent().set(&Z, &(a + b));
    }

    pub fn helper_tests(env: Env, n: u32, m: u32) {
        set_and_test(&env, n, m);
        set_and_test(&env, m, 3);
    }

    pub fn over_an_error(env: Env, n: u32, m: u32) {
        let mut t = 3u32;
        if n > 5 {
            if m > 9 {
                panic_with_error!(&env, SkipError::A)
            }
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn helper_in_an_if(env: Env, n: u32, m: u32) {
        let mut r = 1u32;
        if m > 3 {
            r = set_and_return(&env, n, 4);
        }
        env.storage().persistent().set(&Z, &(r));
        set_and_return(&env, m, 8);
    }

    pub fn helper_u64s(env: Env, n: u32, m: u32) {
        let a = set_and_return_u64(&env, n, 4);
        let b = set_and_return_u64(&env, m, 6);
        env.storage().persistent().set(&Z, &(a + b));
    }

    pub fn left_with_an_error(env: Env, n: u32, m: u32) -> Result<u32, SkipError> {
        let mut t = 3u32;
        if n > 5 {
            if m > 9 {
                return Err(SkipError::B);
            }
            env.storage().persistent().set(&X, &(n));
            t = 9;
        }
        env.storage().persistent().set(&Z, &(t));
        Ok(t)
    }

    pub fn divided(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m / 2;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn remainder(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m % 4;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn cut_to_32_bits(env: Env, n: u32, m: u64) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m as u32;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn signed(env: Env, n: u32, m: i32) {
        let mut t = 2i32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn maybe_seven(env: Env, n: u32) -> Option<u32> {
        let mut t = None;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = Some(7u32);
        }
        env.storage().persistent().set(&Y, &(n));
        t
    }

    pub fn maybe_stored(env: Env, n: u32) {
        let mut t: Option<u32> = None;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = Some(7);
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn some_either_way(env: Env, n: u32) -> Option<u32> {
        let mut t: Option<u32> = Some(3);
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = Some(7);
        }
        env.storage().persistent().set(&Y, &(n));
        t
    }

    pub fn product_as_u64(env: Env, n: u32, m: u32) {
        let mut t = 1u64;
        if n >= 6 {
            env.storage().persistent().set(&X, &(n));
            t = m as u64 * 3;
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn changed_in_a_loop(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        let mut i = 0u32;
        while i < m % 4 {
            env.storage().persistent().set(&Z, &(t));
            t += 1;
            i += 1;
        }
    }

    pub fn sum_of_i128s(env: Env, n: u32, m: i128) {
        let mut t = 2i128;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        env.storage().persistent().set(&Z, &(m + t));
    }

    pub fn shifted_after(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        env.storage().persistent().set(&Z, &(t));
        env.storage().persistent().set(&Y, &(t << 2));
        env.storage().persistent().set(&X, &(m & t));
    }

    pub fn nested_two(env: Env, n: u32, m: u32) {
        let mut u = 1u32;
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&Y, &(n));
            t = 3;
            u = 9;
            if m > 8 {
                env.storage().persistent().set(&X, &(n));
                u = 11;
            }
        }
        env.storage().persistent().set(&Z, &(t));
        env.storage().persistent().set(&X, &(u));
    }

    pub fn two_in_a_row(env: Env, n: u32, m: u32) {
        let mut u = 1u32;
        let mut t = 2u32;
        if m > 3 {
            env.storage().persistent().set(&X, &(m));
            u = 5;
        }
        if n > 5 {
            env.storage().persistent().set(&Y, &(n));
            t = u;
            u = 9;
            if m > 8 {
                env.storage().persistent().set(&X, &(n));
                u = 11;
            }
        }
        env.storage().persistent().set(&Z, &(t));
        env.storage().persistent().set(&X, &(u));
    }

    pub fn tested_inside(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            if m > 8 {
                env.storage().persistent().set(&Y, &(m));
                t = 11u32;
            }
            env.storage().persistent().set(&X, &(n));
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn bits_counted(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m.count_ones();
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn sum_that_wraps(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m.wrapping_add(9);
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn helper_adds_i128s(env: Env, n: u32, m: i128) {
        let mut t = 2i128;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        store_the_sum(&env, m, t);
    }

    pub fn copy_changed_in_a_loop(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        let mut k = t;
        while k < m {
            env.storage().persistent().set(&Z, &(k));
            k += 1;
            if k > 12 {
                break;
            }
        }
        env.storage().persistent().set(&Y, &(t));
    }

    pub fn helper_counts_down(env: Env, n: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        count_down(&env, t);
    }

    pub fn back_in_a_tuple(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        let (a, b) = both(t, m);
        env.storage().persistent().set(&Y, &(a));
        let (a, b) = both(m, t);
        env.storage().persistent().set(&X, &(a));
        env.storage().persistent().set(&Z, &(b));
    }

    pub fn changed_from_a_tuple(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        let (mut a, b) = both(t, m);
        while a < b {
            env.storage().persistent().set(&Y, &(a));
            a += 1;
            if a > 12 {
                break;
            }
        }
        let (a, b) = both(m, t);
        env.storage().persistent().set(&X, &(a));
        env.storage().persistent().set(&Z, &(b));
    }

    pub fn read_by_reference(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        store_both(&env, &Pair { a: t, b: m });
        store_both(&env, &Pair { a: m, b: t });
    }

    pub fn changed_by_reference(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        count_down_first(&env, &mut Pair { a: t, b: m });
        count_down_first(&env, &mut Pair { a: m % 5, b: t });
    }

    pub fn raised_by_reference(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = 7;
        }
        let mut p = Pair { a: t, b: m };
        raise_first(&mut p);
        raise_first(&mut p);
        env.storage().persistent().set(&Z, &(p.a));
        env.storage().persistent().set(&Y, &(p.b));
    }

    pub fn rotated(env: Env, n: u32, m: u32) {
        let mut t = 2u32;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = m.rotate_left(3);
        }
        env.storage().persistent().set(&Z, &(t));
    }

    pub fn low_bits(env: Env, n: u32, m: u64) {
        let mut t = 2u64;
        if n > 5 {
            env.storage().persistent().set(&X, &(n));
            t = (m as u16) as u64;
        }
        env.storage().persistent().set(&Z, &(t));
    }
}
