//! Recursive aggregation of signature claims and LeanDA blobs, proved by [`dispatch::TieredProver`].
//!
//! Choose one guest for every leaf and merge in a tree. [`aggregate`] uses the stock
//! [`unified_guest`] (`guests/lean_ethereum.py`). [`aggregate_mldsa`] uses [`mldsa_guest`],
//! which also verifies an ML-DSA-44 inner proof when a batch is supplied. Use this
//! guest even for stock-only leaves if any part of the tree needs ML-DSA-44.
//!
//! Both guests verify raw leanXMSS and leanSPHINCS signatures and child proofs
//! of the same bytecode. By default each node publishes the sorted, deduplicated
//! union of the claims. A stock signature claim is a `(pubkey, message)` pair.
//! The leanXMSS leaf index stays in the signature. An ML-DSA-44 claim pairs
//! the Keccak-256 hash of the public key with the 32-byte message.
//!
//! Coverage uses a write-once slot for each declared claim and a final count.
//! Raw signatures, verified inner records and child claims write to disjoint
//! regions by scheme. A range check keeps each write in its scheme's region.
//!
//! A duplicate slot sits outside the prefix the digest hashes, so a claim in one is
//! covered and not published. [`OutputClaims::Only`] relies on this. Each slot has
//! five 16-byte cells. Stock claims store the key's root, `P` and the message.
//! ML-DSA-44 stores two cells each for the key hash and message, then a zero cell.
//!
//! The bytecode is compiled to a fixed point on its own size
//! because the recursion placeholders depend on the inner bytecode
//! size, and here the inner bytecode is this one. Its digest does not need a
//! fixed point, riding the statement instead of the code.
//!
//! One fixed polynomial, the stacked bytecode, is too
//! big to evaluate in-circuit, so each node exports one deferred claim on it
//! and batches its children's carried claims with the fresh ones its
//! verifications raise (`doc/leanvm/main.tex` §Deferred evaluation claims). Only
//! the root's is discharged natively, by [`AggregateProof::verify`].
//!
//! `gen_verify` derives the guest's whole witness for a child from the layout
//! of the inner program (the prover's `cpu::layout`) and the summary the `verifier`
//! crate reads out of the child's proof.

mod cells;
mod child;
mod claim_pool;
mod coverage;
mod deferred;
mod error;
mod guest;
mod hints;
#[cfg(not(leanvm_guest_export))]
#[cfg(embedded_mldsa)]
mod image;
mod leaf_profile;
#[cfg(not(leanvm_guest_export))]
mod mldsa;
mod node;
mod placeholders;
mod proof;
mod scheme_claims;
#[cfg(any(test, feature = "signers-cache"))]
pub mod signers_cache;
mod statement;
#[cfg(test)]
mod tests;

pub use claims::{AggregateClaims, LeanSphincsClaim, LeanXmssClaim, MldsaClaim, OutputClaims};
pub use error::AggregateError;
pub use guest::{mldsa_guest, unified_guest};
#[allow(deprecated)]
pub use leaf_profile::MLDSA_LEAF_RECORDS;
#[cfg(not(leanvm_guest_export))]
pub use mldsa::{MldsaBatch, aggregate_mldsa, mldsa_key_hash};
pub use node::aggregate;
pub use proof::AggregateProof;
pub use scheme_claims::{EipDependency, MLDSA_EIP_SCHEME_ID, claims_from_eip_dependencies, claims_to_eip_dependencies};

/// The maximum number of child proofs one [`aggregate`] call can take.
pub const MAX_RECURSIONS: usize = 16;

/// Bumped when old proofs or signatures stop verifying.
pub const PROTOCOL_VERSION: u32 = 11;

pub use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE};
