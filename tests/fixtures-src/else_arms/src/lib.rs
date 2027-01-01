#![no_std]
use core::cmp::Ordering;
use soroban_sdk::{
    contract, contracterror, contractimpl, symbol_short, Address, Env, Symbol, Vec,
};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum ArmError {
    Paused = 1,
    TooBig = 2,
    Same = 3,
}

const W: Symbol = symbol_short!("w");
const X: Symbol = symbol_short!("x");
const Z: Symbol = symbol_short!("z");

fn put(env: &Env, key: &Symbol, v: u32) {
    env.storage().persistent().set(key, &v);
}

/// On its own, so the order is a helper's result.
#[inline(never)]
fn order(a: Address, b: Address) -> Ordering {
    a.cmp(&b)
}

#[inline(never)]
fn differ(a: Address, b: Address) -> Result<u64, ArmError> {
    if order(a.clone(), b.clone()) == Ordering::Equal {
        return Err(ArmError::Same);
    }
    Ok(if order(a, b) == Ordering::Less { 7 } else { 1 })
}

/// The same `if` in a helper of its own.
#[inline(never)]
fn choose(env: &Env, key: &Symbol) {
    if env.storage().persistent().has(key) {
        put(env, &X, 1);
    } else {
        put(env, key, 2);
    }
}

#[contract]
pub struct ElseArms;

#[contractimpl]
impl ElseArms {
    pub fn on_addr(env: Env, a: Address, b: Address) {
        if a == b {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_has(env: Env) {
        if env.storage().persistent().has(&W) {
            put(&env, &X, 1);
        } else {
            put(&env, &W, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_get(env: Env) {
        let n: u32 = env.storage().persistent().get(&Z).unwrap_or(0);
        if n > 2 {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_i128(env: Env, n: i128) {
        if n > 7 {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_u32(env: Env, n: u32) {
        if n > 7 {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_bool(env: Env, f: bool) {
        if f {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn on_len(env: Env, v: Vec<u32>) {
        if v.len() > 3 {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn in_helper(env: Env) {
        choose(&env, &W);
        choose(&env, &Z);
    }

    /// `n` of 0 is the last arm's.
    pub fn three(env: Env, n: u32) {
        match n {
            1 => put(&env, &W, 1),
            2 => put(&env, &X, 2),
            _ => put(&env, &Z, 3),
        }
    }

    pub fn checks(env: Env, n: u32, paused: bool) -> Result<(), ArmError> {
        if paused {
            return Err(ArmError::Paused);
        }
        put(&env, &W, 1);
        if n > 7 {
            return Err(ArmError::TooBig);
        }
        put(&env, &X, 2);
        Ok(())
    }

    /// Errors returned ahead of everything else, each setting the result
    /// and jumping to the end.
    pub fn guarded(env: Env, a: i128, b: i128) -> Result<(), ArmError> {
        if a <= 0 {
            return Err(ArmError::Paused);
        }
        if b > a {
            return Err(ArmError::TooBig);
        }
        if env.storage().persistent().has(&W) {
            put(&env, &X, 1);
        } else {
            put(&env, &W, 2);
        }
        put(&env, &Z, 3);
        Ok(())
    }

    /// Each arm returns a value of its own.
    pub fn value(env: Env, n: u32) -> u32 {
        if env.storage().persistent().has(&W) {
            put(&env, &X, 1);
            n
        } else {
            put(&env, &W, 2);
            7
        }
    }

    pub fn twice(env: Env, a: Address, b: Address, c: Address) -> Result<(), ArmError> {
        differ(a, b.clone())?;
        put(&env, &W, 1);
        differ(b, c)?;
        put(&env, &X, 2);
        Ok(())
    }
}
