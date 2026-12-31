#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Vec};

#[contracttype]
#[derive(Clone)]
pub struct AllowKey {
    pub from: Address,
    pub spender: Address,
}

#[contracttype]
#[derive(Clone)]
pub struct AmtKey {
    pub amt: i128,
    pub user: Address,
}

#[contracttype]
#[derive(Clone)]
pub enum K {
    Allow(AllowKey),
    Amt(AmtKey),
    Bal(Address),
}

#[contract]
pub struct Contract;

#[contractimpl]
impl Contract {
    /// A struct key with a constant `i128` field: the SDK stores the small
    /// `Val` `7 << 8 | 11` in the key's record.
    pub fn has_seven(env: Env, user: Address) -> bool {
        env.storage().temporary().has(&K::Amt(AmtKey { amt: 7, user }))
    }

    /// A struct key built for each element of a list.
    pub fn sweep(env: Env, all: Vec<Address>, other: Address) {
        for s in all.iter() {
            env.storage().temporary().remove(&K::Allow(AllowKey {
                from: s.clone(),
                spender: other.clone(),
            }));
            env.storage().temporary().remove(&K::Bal(s));
        }
    }

    /// A read with a default where the key is missing.
    pub fn allowance(env: Env, from: Address, spender: Address) -> i128 {
        let key = K::Allow(AllowKey { from, spender });
        if let Some(v) = env.storage().temporary().get::<_, i128>(&key) {
            v
        } else {
            0
        }
    }

    /// Names the key types in a signature: stellar-cli 30 drops from the
    /// spec every type no exported function mentions.
    pub fn bal_key(user: Address) -> K {
        K::Bal(user)
    }

    /// The write the reads above are typed by.
    pub fn approve(env: Env, from: Address, spender: Address, amount: i128) {
        from.require_auth();
        env.storage()
            .temporary()
            .set(&K::Allow(AllowKey { from, spender }), &amount);
    }
}
