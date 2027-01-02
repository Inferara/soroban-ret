#![no_std]
#![allow(deprecated)]
//! Each integer type made every other before it is stored, returned,
//! published or put in a struct, and constants of each: the number in a
//! `Val` has the type of its tag.
use soroban_sdk::{contract, contractimpl, contracttype, symbol_short, Env, Symbol, Vec};

const Z: Symbol = symbol_short!("z");

#[contracttype]
pub struct Signed {
    pub a: i128,
    pub b: u32,
    pub c: u64,
}

#[contracttype]
pub struct Unsigned {
    pub d: u128,
    pub e: u32,
    pub f: i64,
}

#[contracttype]
pub struct Mixed {
    pub g: i32,
    pub h: Symbol,
    pub k: u32,
    pub o: bool,
}

#[contract]
pub struct Numbers;

#[contractimpl]
impl Numbers {
    pub fn u32_i32(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as i32));
    }

    pub fn u32_u64(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as u64));
    }

    pub fn u32_i64(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as i64));
    }

    pub fn u32_u128(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as u128));
    }

    pub fn u32_i128(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as i128));
    }

    pub fn i32_u32(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as u32));
    }

    pub fn i32_u64(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as u64));
    }

    pub fn i32_i64(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as i64));
    }

    pub fn i32_u128(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as u128));
    }

    pub fn i32_i128(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as i128));
    }

    pub fn u64_u32(env: Env, n: u64) {
        env.storage().persistent().set(&Z, &(n as u32));
    }

    pub fn u64_i32(env: Env, n: u64) {
        env.storage().persistent().set(&Z, &(n as i32));
    }

    pub fn u64_i64(env: Env, n: u64) {
        env.storage().persistent().set(&Z, &(n as i64));
    }

    pub fn u64_u128(env: Env, n: u64) {
        env.storage().persistent().set(&Z, &(n as u128));
    }

    pub fn u64_i128(env: Env, n: u64) {
        env.storage().persistent().set(&Z, &(n as i128));
    }

    pub fn i64_u32(env: Env, n: i64) {
        env.storage().persistent().set(&Z, &(n as u32));
    }

    pub fn i64_i32(env: Env, n: i64) {
        env.storage().persistent().set(&Z, &(n as i32));
    }

    pub fn i64_u64(env: Env, n: i64) {
        env.storage().persistent().set(&Z, &(n as u64));
    }

    pub fn i64_u128(env: Env, n: i64) {
        env.storage().persistent().set(&Z, &(n as u128));
    }

    pub fn i64_i128(env: Env, n: i64) {
        env.storage().persistent().set(&Z, &(n as i128));
    }

    pub fn u128_u32(env: Env, n: u128) {
        env.storage().persistent().set(&Z, &(n as u32));
    }

    pub fn u128_i32(env: Env, n: u128) {
        env.storage().persistent().set(&Z, &(n as i32));
    }

    pub fn u128_u64(env: Env, n: u128) {
        env.storage().persistent().set(&Z, &(n as u64));
    }

    pub fn u128_i64(env: Env, n: u128) {
        env.storage().persistent().set(&Z, &(n as i64));
    }

    pub fn u128_i128(env: Env, n: u128) {
        env.storage().persistent().set(&Z, &(n as i128));
    }

    pub fn i128_u32(env: Env, n: i128) {
        env.storage().persistent().set(&Z, &(n as u32));
    }

    pub fn i128_i32(env: Env, n: i128) {
        env.storage().persistent().set(&Z, &(n as i32));
    }

    pub fn i128_u64(env: Env, n: i128) {
        env.storage().persistent().set(&Z, &(n as u64));
    }

    pub fn i128_i64(env: Env, n: i128) {
        env.storage().persistent().set(&Z, &(n as i64));
    }

    pub fn i128_u128(env: Env, n: i128) {
        env.storage().persistent().set(&Z, &(n as u128));
    }

    pub fn plain_u64(n: u32) -> u64 {
        n as u64
    }

    pub fn plain_i64(n: i32) -> i64 {
        n as i64
    }

    pub fn return_i128(env: Env, n: u32) -> i128 {
        env.storage().persistent().set(&Z, &1u32);
        n as i128
    }

    pub fn return_u64(env: Env, n: u32) -> u64 {
        env.storage().persistent().set(&Z, &1u32);
        n as u64
    }

    pub fn sum(env: Env, n: u32, m: u64) {
        env.storage().persistent().set(&Z, &(n as u64 + m));
    }

    pub fn plus_seven(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as u64 + 7));
    }

    pub fn times_thousand(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as u64 * 1000));
    }

    pub fn event(env: Env, n: u32) {
        env.events().publish((symbol_short!("e"),), n as u64);
    }

    pub fn bits_then_u64(env: Env, n: i32) {
        env.storage().persistent().set(&Z, &(n as u32 as u64));
    }

    pub fn sign_then_i64(env: Env, n: u32) {
        env.storage().persistent().set(&Z, &(n as i32 as i64));
    }

    pub fn sequence(env: Env) {
        env.storage()
            .persistent()
            .set(&Z, &(env.ledger().sequence() as u64));
    }

    pub fn five_sequences(env: Env) -> u64 {
        env.ledger().sequence() as u64 * 5
    }

    pub fn fields(env: Env, n: u32) -> Signed {
        Signed {
            a: n as i128,
            b: 3,
            c: n as u64,
        }
    }

    pub fn constant_fields(env: Env, n: u32) -> Signed {
        Signed { a: 1, b: n, c: 7 }
    }

    pub fn stored_fields(env: Env, n: u32) {
        env.storage()
            .persistent()
            .set(&Z, &Signed { a: -5, b: n, c: 7 });
    }

    pub fn large_fields(env: Env, n: u32) {
        env.storage().persistent().set(
            &Z,
            &Signed {
                a: 1 << 90,
                b: n,
                c: u64::MAX,
            },
        );
    }

    pub fn unsigned_fields(env: Env, n: u32) {
        env.storage()
            .persistent()
            .set(&Z, &Unsigned { d: 1, e: n, f: 7 });
    }

    pub fn first_field(env: Env, u: Unsigned) {
        env.storage().persistent().set(&Z, &u.d);
    }

    pub fn last_field(env: Env, t: Mixed) {
        env.storage().persistent().set(&Z, &t.k);
    }

    pub fn tested_field(env: Env, t: Mixed) {
        if t.k == 4 {
            env.storage().persistent().set(&Z, &t.g);
        }
    }

    pub fn seven_u64(env: Env) {
        env.storage().persistent().set(&Z, &7u64);
    }

    pub fn seven_i64(env: Env) {
        env.storage().persistent().set(&Z, &-7i64);
    }

    pub fn seven_u128(env: Env) {
        env.storage().persistent().set(&Z, &7u128);
    }

    pub fn zeros(env: Env, n: u32) {
        let mut v: Vec<u128> = Vec::new(&env);
        let mut i = 0;
        while i < n % 5 {
            v.push_back(0);
            i += 1;
        }
        env.storage().persistent().set(&Z, &v);
    }
}
