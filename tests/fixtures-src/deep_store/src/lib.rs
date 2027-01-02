#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A stored flag is read, then the argument is stored.
    pub fn h1(env: Env, f: Address, a: i128) {
        f.require_auth();
        let frozen: bool = env
            .storage()
            .persistent()
            .get(&symbol_short!("fz"))
            .unwrap_or(false);
        if frozen {
            panic!()
        }
        env.storage().persistent().set(&f, &a);
    }

    /// A stored balance is read, then the argument is stored.
    pub fn h2(env: Env, f: Address, a: i128) {
        f.require_auth();
        let bal: i128 = env
            .storage()
            .persistent()
            .get(&symbol_short!("bal"))
            .unwrap_or(0);
        if bal < a {
            panic!()
        }
        env.storage().persistent().set(&f, &a);
    }

    /// The ledger sequence is read, then the argument is stored.
    pub fn h3(env: Env, f: Address, a: i128) {
        f.require_auth();
        if env.ledger().sequence() > 500 {
            panic!()
        }
        env.storage().persistent().set(&f, &a);
    }
}
