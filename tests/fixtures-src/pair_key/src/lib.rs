#![no_std]
use core::cmp::Ordering;
use soroban_sdk::{contract, contracterror, contractimpl, contracttype, Address, Env};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum PairError {
    Same = 1,
    Taken = 2,
}

/// Two addresses in order.
#[contracttype]
#[derive(Clone)]
pub struct Pair(pub Address, pub Address);

#[contracttype]
#[derive(Clone)]
pub enum PairKey {
    Total,
    ByPair(Pair),
}

/// On its own, so the order is a helper's result.
#[inline(never)]
fn order(a: Address, b: Address) -> Ordering {
    a.cmp(&b)
}

#[inline(never)]
fn pair(a: Address, b: Address) -> Result<Pair, PairError> {
    match order(a.clone(), b.clone()) {
        Ordering::Equal => Err(PairError::Same),
        Ordering::Less => Ok(Pair(a, b)),
        Ordering::Greater => Ok(Pair(b, a)),
    }
}

#[contract]
pub struct PairKeyContract;

#[contractimpl]
impl PairKeyContract {
    pub fn key_of(key: PairKey) -> PairKey {
        key
    }

    /// Stores nothing for two equal addresses.
    pub fn mark(env: Env, a: Address, b: Address, v: u32) {
        if let Ok(p) = pair(a, b) {
            env.storage().persistent().set(&PairKey::ByPair(p), &v);
        }
    }

    /// Fails for two equal addresses, and for a pair already stored.
    pub fn mark_once(env: Env, a: Address, b: Address, v: u32) -> Result<(), PairError> {
        let key = PairKey::ByPair(pair(a, b)?);
        if env.storage().persistent().has(&key) {
            return Err(PairError::Taken);
        }
        env.storage().persistent().set(&key, &v);
        Ok(())
    }

    pub fn marked(env: Env, a: Address, b: Address) -> bool {
        match pair(a, b) {
            Ok(p) => env.storage().persistent().has(&PairKey::ByPair(p)),
            Err(_) => false,
        }
    }

    pub fn set_total(env: Env, v: u32) {
        env.storage().persistent().set(&PairKey::Total, &v);
    }
}
