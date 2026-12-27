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
}

#[contractimpl]
impl Contract {
    pub fn add_u64(a: u64, b: u64) -> u64 {
        a + b
    }

    /// A guard, then a `u128` stored.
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
}
