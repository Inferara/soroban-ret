#![no_std]
use soroban_sdk::{contract, contractimpl, symbol_short, Address, Env};

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// `panic!("..")` when the key is present: the guarded body returns, and
    /// the message panic after it is the failing path.
    pub fn init(env: Env, admin: Address) {
        if env.storage().instance().has(&symbol_short!("admin")) {
            panic!("already initialized");
        }
        env.storage().instance().set(&symbol_short!("admin"), &admin);
    }

    /// The same check with more work after it: the success path ends in its
    /// own `return` inside the guarded block, and the message panic follows
    /// the block.
    pub fn setup(env: Env, admin: Address, limit: u32) {
        if env.storage().instance().has(&symbol_short!("admin")) {
            panic!("already set up");
        }
        env.storage().instance().set(&symbol_short!("admin"), &admin);
        env.storage().instance().set(&symbol_short!("limit"), &limit);
        env.storage().instance().extend_ttl(100, 200);
    }

    /// `panic!("..")` when the key is missing: a `br_if` past two blocks to
    /// the message panic, which the flat lift used to drop.
    pub fn require_count(env: Env) {
        if !env.storage().instance().has(&symbol_short!("count")) {
            panic!("no count");
        }
        env.storage().instance().set(&symbol_short!("count"), &1u32);
    }
}
