#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Address, Env,
};

#[contract]
pub struct Contract;

#[contracterror]
#[derive(Debug, PartialEq)]
pub enum Error {
    NotLarger = 1,
    TooBig = 2,
    NotPositive = 3,
}

#[contractimpl]
impl Contract {
    pub fn add_u64(a: u64, b: u64) -> u64 {
        a + b
    }

    pub fn add_i64(a: i64, b: i64) -> i64 {
        a + b
    }

    pub fn add_i128(a: i128, b: i128) -> i128 {
        a + b
    }

    pub fn div_u64(a: u64, b: u64) -> u64 {
        a / b
    }

    /// A check on one operand, then the sum.
    pub fn add_checked(a: u64, b: u64) -> u64 {
        if b < 5 {
            panic!()
        }
        a + b
    }

    /// The second operand is widened first.
    pub fn add_widened(a: u64, b: u32) -> u64 {
        a + (b as u64)
    }

    /// One arm returns a constant.
    pub fn sat_sub(a: u64, b: u64) -> u64 {
        a.saturating_sub(b)
    }

    pub fn sat_add(a: u64, b: u64) -> u64 {
        a.saturating_add(b)
    }

    /// A guard, then a `u128` stored: its small and object forms leave the
    /// encode by two exits.
    pub fn store_larger(env: Env, a: u128, b: u128) {
        if a <= b {
            panic_with_error!(&env, Error::NotLarger);
        }
        env.storage().instance().set(&symbol_short!("k"), &a);
    }

    /// Four parameters' type checks, two calls, a guard and a sum.
    pub fn sum_authed(env: Env, a: Address, b: Address, c: u32, d: u32) -> u32 {
        a.require_auth();
        b.require_auth();
        if c > d {
            panic_with_error!(&env, Error::TooBig);
        }
        c + d
    }

    /// An `i128` checked and handed back.
    pub fn positive(env: Env, a: Address, x: i128) -> i128 {
        a.require_auth();
        if x <= 0 {
            panic_with_error!(&env, Error::NotPositive);
        }
        x
    }
}
