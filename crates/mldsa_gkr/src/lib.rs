//! ML-DSA-44 batch verification for a 32-byte message and empty context.
//! The inner proof establishes verification of the ordered records. The aggregation
//! guest verifies that proof and binds its records to the published claims.

mod boundary;
mod common;
mod gkr;
mod lattice;
mod linear;
mod pack;
mod pcs;
mod product;
mod proof;
mod row;
mod rows;
pub mod schedule;
mod sponge;
mod stack;
mod wiring;
mod witness;

use experimental_parallel as parallel;

pub use proof::{IV, prove, read, read_for_leaf, verify};

pub const PUBLIC_KEY_BYTES: usize = 1312;
pub const MESSAGE_BYTES: usize = 32;
pub const SIGNATURE_BYTES: usize = 2420;
pub const SIGNATURE_OFFSET: usize = PUBLIC_KEY_BYTES + MESSAGE_BYTES;
const CHALLENGE_PREFIX_BYTES: usize = 32;
pub const RECORD_BYTES: usize = SIGNATURE_OFFSET + CHALLENGE_PREFIX_BYTES;
pub const SIGNED_RECORD_BYTES: usize = SIGNATURE_OFFSET + SIGNATURE_BYTES;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    BatchSize(usize),
    Resource(&'static str),
    Record(&'static str),
    Proof(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BatchSize(n) => write!(f, "batch count {n} outside the position tag domain"),
            Self::Resource(reason) => write!(f, "resource limit: {reason}"),
            Self::Record(reason) => write!(f, "invalid record: {reason}"),
            Self::Proof(reason) => write!(f, "invalid proof: {reason}"),
        }
    }
}

impl std::error::Error for Error {}

const REAL_LEAF_LABEL: &[u8; 12] = b"mldsa/leaf/r";
const PADDING_LEAF_LABEL: &[u8; 12] = b"mldsa/leaf/p";
const fn padded_tag(label: &[u8; 13]) -> [u8; 16] {
    let mut word = [0; 16];
    let mut i = 0;
    while i < label.len() {
        word[i] = label[i];
        i += 1;
    }
    word
}

const NODE_LABEL: [u8; 16] = padded_tag(b"mldsa/node/v1");
const STATEMENT_LABEL: [u8; 16] = padded_tag(b"mldsa/stmt/v1");

use keccak256::hash;
use verifier::Digest;

#[derive(Clone, Copy)]
pub struct Record<'a> {
    pub pk: &'a [u8],
    pub message: &'a [u8],
    pub context: &'a [u8],
    pub prefix: &'a [u8],
}

impl<'a> From<&'a [u8; RECORD_BYTES]> for Record<'a> {
    fn from(row: &'a [u8; RECORD_BYTES]) -> Self {
        Self {
            pk: &row[..PUBLIC_KEY_BYTES],
            message: &row[PUBLIC_KEY_BYTES..SIGNATURE_OFFSET],
            context: &[],
            prefix: &row[SIGNATURE_OFFSET..],
        }
    }
}

impl<'a> From<&'a [u8; SIGNED_RECORD_BYTES]> for Record<'a> {
    fn from(row: &'a [u8; SIGNED_RECORD_BYTES]) -> Self {
        Self::from(row.first_chunk::<RECORD_BYTES>().unwrap())
    }
}

fn valid(record: &Record<'_>) -> bool {
    record.pk.len() == PUBLIC_KEY_BYTES
        && record.message.len() == MESSAGE_BYTES
        && record.context.is_empty()
        && record.prefix.len() == CHALLENGE_PREFIX_BYTES
}

/// The encoded key, 32-byte message and FIPS 204 signature of the fixed padding record.
pub const PADDING_RECORD: &[u8; SIGNED_RECORD_BYTES] = &PADDING_BYTES;

const PADDING_BYTES: [u8; SIGNED_RECORD_BYTES] = decode_record(include_str!("../tables/padding.hex"));

/// Decodes a record from hex at compile time. The text is two hex digits per byte, optionally
/// followed by one newline; any other length or character fails compilation.
const fn decode_record(text: &str) -> [u8; SIGNED_RECORD_BYTES] {
    const fn digit(c: u8) -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("padding record: non-hex character"),
        }
    }
    let text = text.as_bytes();
    let digits = match text {
        [.., b'\n'] => text.len() - 1,
        _ => text.len(),
    };
    assert!(digits == 2 * SIGNED_RECORD_BYTES, "padding record: wrong length");
    let mut record = [0; SIGNED_RECORD_BYTES];
    let mut i = 0;
    while i < SIGNED_RECORD_BYTES {
        record[i] = (digit(text[2 * i]) << 4) | digit(text[2 * i + 1]);
        i += 1;
    }
    record
}

/// The ordered transpose payload for the guest's authenticated wiring.
pub const TRANSPOSE_PAYLOAD: &[u8; 1_004_912] = include_bytes!("../generated/transposes.bin");

pub fn padding() -> Record<'static> {
    Record::from(PADDING_RECORD)
}

pub fn statement(records: &[Record<'_>]) -> Result<Digest, Error> {
    let n = records.len();
    let size = schedule::preflight(n)?.padded;
    if !records.iter().all(valid) {
        return Err(Error::Record("statement domain"));
    }
    let mut heap = Vec::new();
    heap.try_reserve_exact(2 * size)
        .map_err(|_| Error::Resource("statement tree allocation"))?;
    heap.resize(2 * size, [0; 32]);
    for i in 0..size {
        let (tag, record) = match records.get(i) {
            Some(&r) => (REAL_LEAF_LABEL, r),
            None => (PADDING_LEAF_LABEL, padding()),
        };
        heap[size + i] = hash(
            &[
                tag.as_slice(),
                &(i as u32).to_le_bytes(),
                record.pk,
                record.message,
                record.prefix,
            ]
            .concat(),
        );
    }
    for h in (1..size).rev() {
        heap[h] = hash(&[NODE_LABEL.as_slice(), &heap[2 * h], &heap[2 * h + 1]].concat());
    }
    Ok(Digest(hash(
        &[
            STATEMENT_LABEL.as_slice(),
            &(n as u32).to_le_bytes(),
            &size.ilog2().to_le_bytes(),
            &1u32.to_le_bytes(),
            &[0; 4],
            &heap[1],
        ]
        .concat(),
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unhex(text: &str) -> Vec<u8> {
        assert_eq!(text.len() % 2, 0);
        (0..text.len() / 2)
            .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
            .collect()
    }

    #[test]
    fn padding_record_matches_its_hex_table() {
        let table = include_str!("../tables/padding.hex");
        assert_eq!(
            PADDING_RECORD.as_slice(),
            unhex(table.strip_suffix('\n').unwrap_or(table))
        );
        assert_eq!(
            hash(PADDING_RECORD).as_slice(),
            unhex("b4f294fa58b5808f710cd09bd546c8d6bc0eeace9330a74a8224e65f649f0724"),
            "the padding record changed",
        );
    }
}
