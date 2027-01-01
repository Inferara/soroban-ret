#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Env, Symbol,
};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum ArmError {
    Low = 1,
    High = 2,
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
    /// The value in one arm, a value or an error in the other.
    pub fn result(env: Env, n: u32) -> Result<u32, ArmError> {
        if has(&env, &W) {
            put(&env, &X, 1);
            Ok(n)
        } else {
            put(&env, &W, 2);
            if n > 5 {
                Err(ArmError::Low)
            } else {
                Ok(9)
            }
        }
    }

    /// Two more users of the encoding, which is then a function of its own.
    pub fn second(env: Env, n: u32, m: u32) -> Result<u32, ArmError> {
        if has(&env, &Z) {
            put(&env, &W, n);
            if m > 8 {
                return Err(ArmError::High);
            }
            Ok(m)
        } else {
            put(&env, &X, m);
            Ok(n)
        }
    }

    pub fn third(env: Env, n: u32) -> Result<u32, ArmError> {
        if n > 3 {
            put(&env, &W, n);
            Ok(1)
        } else {
            put(&env, &X, n);
            Err(ArmError::Low)
        }
    }

    /// The error is raised on its own path only, not after the store.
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
}
