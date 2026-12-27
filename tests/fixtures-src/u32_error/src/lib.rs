#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, panic_with_error, symbol_short, Env, Symbol, Vec,
};

#[contracterror]
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum Error {
    Short = 1,
}

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// At three, a contract error unless there are five items. Then the
    /// name is stored.
    pub fn store_or_fail(env: Env, n: u32, items: Vec<u32>, name: Symbol) {
        if n == 3 {
            if items.len() != 5 {
                panic_with_error!(&env, Error::Short)
            }
        }
        env.storage().persistent().set(&symbol_short!("k"), &name);
    }
}
