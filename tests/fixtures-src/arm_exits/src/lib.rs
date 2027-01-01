#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Address, Env, Symbol, Vec,
};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum ArmError {
    Low = 1,
    High = 2,
    Flag = 3,
}

const W: Symbol = symbol_short!("w");
const X: Symbol = symbol_short!("x");
const Z: Symbol = symbol_short!("z");

fn put(env: &Env, key: &Symbol, v: u32) {
    env.storage().persistent().set(key, &v);
}

fn has(env: &Env, key: &Symbol) -> bool {
    env.storage().persistent().has(key)
}

#[contract]
pub struct Arms;

#[contractimpl]
impl Arms {
    pub fn nested(env: Env, n: u32, f: bool) {
        if has(&env, &W) {
            if n > 3 {
                put(&env, &X, 1);
            } else {
                put(&env, &Z, 2);
            }
        } else if f {
            put(&env, &W, 3);
        } else {
            put(&env, &X, 4);
        }
    }

    pub fn value(env: Env, n: u32) -> u32 {
        if has(&env, &W) {
            put(&env, &X, 1);
            n
        } else {
            put(&env, &W, 2);
            7
        }
    }

    pub fn early(env: Env, n: u32) {
        if has(&env, &W) {
            return;
        }
        put(&env, &W, n);
        if n == 4 {
            put(&env, &X, 1);
            return;
        }
        put(&env, &Z, 5);
    }

    pub fn and_or(env: Env, n: u32, m: u32) {
        if n > 3 && m > 4 || has(&env, &W) {
            put(&env, &W, 1);
        } else {
            put(&env, &X, 2);
        }
    }

    pub fn panics(env: Env, n: u32) {
        if has(&env, &W) {
            put(&env, &X, 1);
        } else if n > 3 {
            panic_with_error!(&env, ArmError::High);
        } else {
            put(&env, &W, 2);
        }
        put(&env, &Z, 3);
    }

    pub fn guarded(env: Env, a: i128, b: i128) -> Result<(), ArmError> {
        if a <= 0 {
            return Err(ArmError::Low);
        }
        if b > a {
            return Err(ArmError::High);
        }
        if has(&env, &W) {
            put(&env, &X, 1);
        } else {
            put(&env, &W, 2);
        }
        put(&env, &Z, 3);
        Ok(())
    }

    pub fn flags(env: Env, f: bool, g: bool) -> Result<u32, ArmError> {
        if f {
            return Err(ArmError::Flag);
        }
        if g {
            put(&env, &W, 1);
            return Ok(1);
        }
        put(&env, &X, 2);
        Ok(2)
    }

    pub fn same(env: Env, a: Address, b: Address, n: u32) {
        if a == b {
            env.storage().persistent().set(&a, &n);
        } else {
            env.storage().persistent().set(&b, &7u32);
        }
    }

    pub fn each(env: Env, v: Vec<u32>) {
        for n in v.iter() {
            if n > 2 {
                put(&env, &W, n);
            } else {
                put(&env, &X, n);
            }
        }
    }

    pub fn four(env: Env, n: u32) -> u32 {
        match n {
            0 => {
                put(&env, &W, 1);
                10
            }
            1 => {
                put(&env, &X, 2);
                20
            }
            2 => {
                put(&env, &Z, 3);
                30
            }
            _ => 40,
        }
    }
}
