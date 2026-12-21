//! Native ML-DSA-65 (1..=8,388,608) and ML-DSA-87 (1..=4,194,304).
//! Messages are 32 bytes with empty context. Profile 1 only.
mod gkr;
mod linear;
mod product;
mod profiles;
mod proof;
mod row;
pub use proof::{Signed, prove};

use crate::{
    Error, Record,
    schedule::{Level, Preflight},
    sets::Set,
};
use keccak256::hash;
use verifier::Digest;

/// Intersect the stack limit with the checked Keccak instance limit.
pub fn max_count(set: Set) -> usize {
    let slot_bits = set.params().slots.ilog2() as usize;
    1 << (40 - profile(set).base).min(31 - slot_bits)
}

/// Includes both transcript cursors and the Merkle paths.
pub const MAX_PROOF_BYTES: usize = 16 << 20;

struct Profile {
    layout_sha256: &'static str,
    base: usize,
    lanes: usize,
    dims: [usize; 19],
    items: usize,
    iv: Digest,
    rows: [(&'static [Level], &'static [usize]); 20],
}
fn profile(set: Set) -> &'static Profile {
    match set {
        Set::Dsa65 => &profiles::DSA65,
        Set::Dsa87 => &profiles::DSA87,
    }
}

#[derive(Clone, Copy)]
pub struct Shape {
    set: Set,
    inner: Preflight,
}
impl Shape {
    pub fn set(self) -> Set {
        self.set
    }
    pub fn depth(self) -> usize {
        self.inner.depth
    }
    pub fn padded(self) -> usize {
        self.inner.padded
    }
    pub fn levels(self) -> &'static [Level] {
        self.inner.levels
    }
    pub fn layout_sha256(self) -> &'static str {
        profile(self.set).layout_sha256
    }
    pub fn iv(self) -> Digest {
        profile(self.set).iv
    }
    fn memory(self, available: usize, prover: bool) -> Result<(), Error> {
        let (fixed, per_position) = if prover {
            (1536usize, 32usize)
        } else {
            (1024, 2)
        };
        let bytes = self
            .padded()
            .checked_mul(per_position)
            .and_then(|v| v.checked_add(fixed))
            .and_then(|v| v.checked_mul(1 << 20))
            .filter(|&v| v <= isize::MAX as usize)
            .ok_or(Error::Resource("working set size overflow"))?;
        if bytes > available {
            return Err(Error::Resource("insufficient working memory"));
        }
        Ok(())
    }
}
/// Validate count and layout without allocating a witness or assuming available RAM.
pub fn preflight(set: Set, count: usize) -> Result<Shape, Error> {
    if !(1..=max_count(set)).contains(&count) {
        return Err(Error::BatchSize(count));
    }
    let (padded, words) = crate::sets::shape(count).map_err(Error::Resource)?;
    let depth = padded.ilog2() as usize;
    let pf = profile(set);
    let stack_log = pf.base + depth;
    if stack_log > 40 {
        return Err(Error::BatchSize(count));
    }
    let slots = set
        .params()
        .slots
        .checked_mul(padded)
        .ok_or(Error::Resource("slot count"))?;
    let allocation = |n: usize, stride| {
        n.checked_mul(stride)
            .filter(|&size| size <= isize::MAX as usize)
            .ok_or(Error::Resource("allocation size"))
    };
    let steps = slots.ilog2() as usize;
    if !slots.is_power_of_two() || !(11..=31).contains(&steps) || steps + 6 > stack_log {
        return Err(Error::BatchSize(count));
    }
    allocation(padded, 64)?;
    allocation(slots, 64 * 24)?;
    allocation(words, 24)?;
    let (levels, queries) = pf.rows[depth - 4];
    let mut log = stack_log;
    let mut rate = 1;
    for (i, l) in levels.iter().enumerate() {
        let folds = if i == 0 { 6 } else { 4 };
        if l.folds != folds
            || l.rate != rate
            || l.columns + folds != log
            || !(1..256).contains(&l.queries)
            || !(1..=63).contains(&l.tree_height())
            || queries.get(i) != Some(&l.queries)
            || l.slack == 0
            || l.sqrt_lower == 0
            || (l.columns <= 5) != (i + 1 == levels.len())
        {
            return Err(Error::Resource("schedule geometry"));
        }
        allocation(
            1usize
                .checked_shl(l.tree_height() as u32)
                .ok_or(Error::Resource("tree height"))?,
            if i == 0 { 512 } else { 384 },
        )?;
        log = l.columns;
        rate += folds - if i == 0 { 3 } else { 1 };
    }
    if !(33..=64).contains(&pf.lanes)
        || levels.is_empty()
        || queries.len() != levels.len()
        || (stack_log <= verifier::MAX_STACKED_LOG
            && verifier::whir_queries(stack_log, 1) != Some(queries))
        || set.params().bits.div_ceil(64 * 2048) != pf.lanes
    {
        return Err(Error::Resource("opening profile"));
    }
    Ok(Shape {
        set,
        inner: Preflight {
            count,
            padded,
            depth,
            stack_log,
            levels,
        },
    })
}

pub(crate) fn config(shape: Preflight) -> verifier::WhirConfig {
    // The shared PCS takes Preflight. Recover the query slice by its registered levels.
    let (_, queries) = [&profiles::DSA65, &profiles::DSA87]
        .into_iter()
        .map(|pf| pf.rows[shape.depth - 4])
        .find(|(levels, _)| *levels == shape.levels)
        .expect("registered levels");
    verifier::WhirConfig {
        folds: shape.levels.iter().map(|l| l.folds).collect(),
        log_inv_rates: shape.levels.iter().map(|l| l.rate).collect(),
        queries,
    }
}

fn select(pk: &[u8]) -> Result<Set, Error> {
    match pk.len() {
        1952 => Ok(Set::Dsa65),
        2592 => Ok(Set::Dsa87),
        _ => Err(Error::Record("unsupported set")),
    }
}

/// Decode pk || message || challenge prefix for an empty context.
pub fn record(set: Set, bytes: &[u8]) -> Result<Record<'_>, Error> {
    let k = 32 + 320 * set.params().k;
    if bytes.len() != k + 32 + set.params().prefix {
        return Err(Error::Record("record length"));
    }
    Ok(Record {
        pk: &bytes[..k],
        message: &bytes[k..k + 32],
        context: &[],
        prefix: &bytes[k + 32..],
    })
}

fn checked(records: &[Record]) -> Result<Shape, Error> {
    let first = records.first().ok_or(Error::BatchSize(0))?;
    let set = select(first.pk)?;
    let shape = preflight(set, records.len())?;
    validate_records(shape, records)?;
    Ok(shape)
}

fn validate_records(shape: Shape, records: &[Record]) -> Result<(), Error> {
    let set = shape.set;
    for r in records {
        if r.pk.len() != 32 + 320 * set.params().k {
            return Err(Error::Record("mixed sets"));
        }
        if r.prefix.len() != set.params().prefix || !r.context.is_empty() || r.message.len() != 32 {
            return Err(Error::Record("statement domain"));
        }
    }
    Ok(())
}

pub fn statement(records: &[Record]) -> Result<Digest, Error> {
    digest(checked(records)?, records)
}
fn digest(shape: Shape, records: &[Record]) -> Result<Digest, Error> {
    let n = records.len();
    let p = shape.padded();
    let set = shape.set;
    let stem = set.params().stem.as_slice();
    let bytes = set.padding();
    let pad = record(
        set,
        &bytes[..32 + 320 * set.params().k + 32 + set.params().prefix],
    )?;
    let mut heap = Vec::new();
    heap.try_reserve_exact(2 * p)
        .map_err(|_| Error::Resource("statement tree allocation"))?;
    heap.resize(p, [0; 32]);
    for i in 0..p {
        let (label, r) = if i < n {
            (b"leaf/r", records[i])
        } else {
            (b"leaf/p", pad)
        };
        heap.push(hash(
            &[
                stem,
                label,
                &(i as u32).to_le_bytes(),
                r.pk,
                r.message,
                r.prefix,
            ]
            .concat(),
        ));
    }
    for i in (1..p).rev() {
        heap[i] = hash(&[stem, b"node/v1\0\0\0", &heap[2 * i], &heap[2 * i + 1]].concat());
    }
    Ok(Digest(hash(
        &[
            stem,
            b"stmt/v1\0\0\0",
            &(n as u32).to_le_bytes(),
            &p.ilog2().to_le_bytes(),
            &1u32.to_le_bytes(),
            &[0; 4],
            &heap[1],
        ]
        .concat(),
    )))
}

fn read_inner(
    shape: Shape,
    records: &[Record],
    proof: &[u8],
    available: usize,
    wiring: bool,
) -> Result<verifier::Read, Error> {
    if proof.len() > MAX_PROOF_BYTES {
        return Err(Error::Resource("proof length"));
    }
    shape.memory(available, false)?;
    proof::read_proof(shape, digest(shape, records)?, proof, wiring).map_err(Error::Proof)
}
/// Verify including native wiring and return the checked transcript.
pub fn read(records: &[Record], proof: &[u8], available: usize) -> Result<verifier::Read, Error> {
    read_inner(checked(records)?, records, proof, available, true)
}
/// Only for a matching leaf guest that independently checks linear wiring.
pub fn read_for_leaf(
    records: &[Record],
    proof: &[u8],
    available: usize,
) -> Result<verifier::Read, Error> {
    read_inner(checked(records)?, records, proof, available, false)
}
/// Check an ordered batch with a caller-supplied memory budget in bytes.
pub fn verify(records: &[Record], proof: &[u8], available: usize) -> Result<(), Error> {
    read(records, proof, available).map(drop)
}
/// Reject unsupported headers and mismatched records before requesting proof bytes.
pub fn verify_reader(
    set: Set,
    count: usize,
    records: &[Record],
    reader: impl std::io::Read,
    available: usize,
) -> Result<(), Error> {
    use std::io::Read;
    let shape = preflight(set, count)?;
    if count != records.len() {
        return Err(Error::Record("record count"));
    }
    validate_records(shape, records)?;
    shape.memory(available, false)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(MAX_PROOF_BYTES + 1)
        .map_err(|_| Error::Resource("proof allocation"))?;
    reader
        .take((MAX_PROOF_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|_| Error::Proof("proof read".into()))?;
    read_inner(shape, records, &bytes, available, true).map(drop)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registered_counts_and_resources() {
        for (set, last) in [(Set::Dsa65, 23), (Set::Dsa87, 22)] {
            assert_eq!(max_count(set), 1 << last);
            for n in [0, (1 << last) + 1, usize::MAX] {
                assert!(matches!(preflight(set, n), Err(Error::BatchSize(v)) if v == n));
            }
            for depth in 4..=last {
                let p = 1 << depth;
                for n in [if depth == 4 { 1 } else { p / 2 + 1 }, p] {
                    let s = preflight(set, n).unwrap();
                    assert_eq!((s.set(), s.depth(), s.padded()), (set, depth, p));
                    assert_eq!(
                        s.inner.whir_config().queries,
                        profile(set).rows[depth - 4].1
                    );
                    for prover in [false, true] {
                        assert!(s.memory(0, prover).is_err());
                        assert!(s.memory(usize::MAX, prover).is_ok());
                    }
                }
            }
        }
    }
}
