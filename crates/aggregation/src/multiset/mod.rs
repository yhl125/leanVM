//! Opt-in local claim codecs. See SPEC.md for the internal preimages.
use claims::{AggregateClaims, MldsaClaim};
use keccak256::hash;

pub type Word = [u8; 32];
pub type Triple = (Word, Word, Word);

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    UnknownTag,
    SchemePrefix,
    Stock,
    Da,
    MixedDirect,
    Length,
    KeyLength,
    Unsorted,
    Duplicate,
    ZeroCount,
    AboveCap,
    TrailingBytes,
    Padding,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Set {
    Dsa44 = 0x12,
    Dsa65 = 0x13,
    Dsa87 = 0x14,
}

pub const SETS: [Set; 3] = [Set::Dsa44, Set::Dsa65, Set::Dsa87];

impl Set {
    pub fn word(self) -> Word {
        let mut word = [0; 32];
        word[31] = self as u8;
        word
    }

    pub fn parse(word: Word) -> Result<Self, Error> {
        if word[..31] != [0; 31] {
            return Err(Error::SchemePrefix);
        }
        SETS.into_iter()
            .find(|s| s.word() == word)
            .ok_or(Error::UnknownTag)
    }

    pub fn sizes(self) -> (usize, usize, usize) {
        match self {
            Self::Dsa44 => (1312, 2420, 32),
            Self::Dsa65 => (1952, 3309, 48),
            Self::Dsa87 => (2592, 4627, 64),
        }
    }

    pub fn dependency(self, pk: &[u8], message: Word) -> Result<Triple, Error> {
        if pk.len() != self.sizes().0 {
            return Err(Error::KeyLength);
        }
        Ok((self.word(), message, hash(pk)))
    }

    pub fn record(self, signed: &[u8]) -> Result<&[u8], Error> {
        let (pk, sig, prefix) = self.sizes();
        exact(signed, pk + 32 + sig)?;
        Ok(&signed[..pk + 32 + prefix])
    }

    fn stem(self) -> &'static str {
        match self {
            Self::Dsa44 => "mldsa/",
            Self::Dsa65 => "dsa65/",
            Self::Dsa87 => "dsa87/",
        }
    }

    fn domain<const N: usize>(self, suffix: &str) -> [u8; N] {
        let mut bytes = [0; N];
        let stem = self.stem().as_bytes();
        bytes[..stem.len()].copy_from_slice(stem);
        bytes[stem.len()..stem.len() + suffix.len()].copy_from_slice(suffix.as_bytes());
        bytes
    }

    pub fn label(self, padding: bool, position: u32) -> [u8; 16] {
        let mut tag = self.domain::<16>(if padding { "leaf/p" } else { "leaf/r" });
        tag[12..].copy_from_slice(&position.to_le_bytes());
        tag
    }

    pub fn node(self, left: Word, right: Word) -> [u8; 80] {
        let mut bytes = [0; 80];
        bytes[..16].copy_from_slice(&self.domain::<16>("node/v1"));
        bytes[16..48].copy_from_slice(&left);
        bytes[48..].copy_from_slice(&right);
        bytes
    }

    pub fn inner_iv(self) -> Word {
        self.domain("inner/e192/plain-whir/v1")
    }

    pub fn lane_preimage(self, pairs: &[MldsaClaim]) -> Result<[u8; 88], Error> {
        let slots = encode_slots(pairs)?;
        let mut bytes = [0; 88];
        bytes[..16].copy_from_slice(&self.domain::<16>("lane/v1"));
        bytes[16..48].copy_from_slice(&self.word());
        bytes[48..56].copy_from_slice(&(pairs.len() as u64).to_le_bytes());
        bytes[56..].copy_from_slice(&hash(&slots));
        Ok(bytes)
    }
}

pub fn count_cap(base_log: u32) -> u64 {
    if base_log > 36 {
        0
    } else {
        1u64 << (40 - base_log)
    }
}

pub fn depth(base_log: u32, n: u64) -> Result<u32, Error> {
    if n == 0 {
        return Err(Error::ZeroCount);
    }
    if n > count_cap(base_log) {
        return Err(Error::AboveCap);
    }
    Ok((64 - (n - 1).leading_zeros()).max(4))
}

/// Base logs come from the generated layouts for 65 and 87.
pub struct Layouts {
    pub log65: u32,
    pub log87: u32,
}

#[derive(Debug)]
pub struct Direct {
    set: Set,
    count: u32,
    depth: u32,
}

impl Layouts {
    /// None selects the merge path. A selected batch must contain records.
    pub fn select(&self, positions: Option<&[Set]>) -> Result<Option<Direct>, Error> {
        let Some(tags) = positions else {
            return Ok(None);
        };
        let &set = tags.first().ok_or(Error::ZeroCount)?;
        if tags.iter().any(|&s| s != set) {
            return Err(Error::MixedDirect);
        }
        let base = match set {
            Set::Dsa44 => 16,
            Set::Dsa65 => self.log65,
            Set::Dsa87 => self.log87,
        };
        let depth = depth(base, tags.len() as u64)?;
        let count = tags.len().try_into().map_err(|_| Error::Length)?;
        Ok(Some(Direct { set, count, depth }))
    }
}

impl Direct {
    pub fn header(&self, root: Word) -> [u8; 64] {
        let mut bytes = [0; 64];
        bytes[..16].copy_from_slice(&self.set.domain::<16>("stmt/v1"));
        bytes[16..20].copy_from_slice(&self.count.to_le_bytes());
        bytes[20..24].copy_from_slice(&self.depth.to_le_bytes());
        bytes[24..28].copy_from_slice(&1u32.to_le_bytes());
        bytes[32..].copy_from_slice(&root);
        bytes
    }

    pub fn shape(&self) -> [u8; 96] {
        let mut bytes = [0; 96];
        for (chunk, x) in bytes
            .chunks_exact_mut(24)
            .zip([self.count, self.depth, 1, 1])
        {
            chunk[..4].copy_from_slice(&x.to_le_bytes());
        }
        bytes
    }
}

fn exact(bytes: &[u8], expected: usize) -> Result<(), Error> {
    match bytes.len().cmp(&expected) {
        std::cmp::Ordering::Less => Err(Error::Length),
        std::cmp::Ordering::Greater => Err(Error::TrailingBytes),
        std::cmp::Ordering::Equal => Ok(()),
    }
}

fn strict<T: Ord>(items: &[T]) -> Result<(), Error> {
    for pair in items.windows(2) {
        if pair[0] == pair[1] {
            return Err(Error::Duplicate);
        }
        if pair[0] > pair[1] {
            return Err(Error::Unsorted);
        }
    }
    Ok(())
}

fn split(bytes: &[u8], count: u64, width: usize) -> Result<std::slice::ChunksExact<'_, u8>, Error> {
    let size = usize::try_from(count)
        .ok()
        .and_then(|n| n.checked_mul(width))
        .ok_or(Error::Length)?;
    exact(bytes, size)?;
    Ok(bytes.chunks_exact(width))
}

pub fn encode_slots(pairs: &[MldsaClaim]) -> Result<Vec<u8>, Error> {
    strict(pairs)?;
    let mut bytes = Vec::new();
    for (key, message) in pairs {
        bytes.extend(key);
        bytes.extend(message);
        bytes.extend([0; 16]);
    }
    Ok(bytes)
}

pub fn decode_slots(bytes: &[u8], count: u64) -> Result<Vec<MldsaClaim>, Error> {
    let mut pairs = Vec::new();
    for slot in split(bytes, count, 80)? {
        if slot[64..] != [0; 16] {
            return Err(Error::Padding);
        }
        pairs.push((
            slot[..32].try_into().unwrap(),
            slot[32..64].try_into().unwrap(),
        ));
    }
    strict(&pairs)?;
    Ok(pairs)
}

#[derive(Default, Debug, PartialEq, Eq)]
pub struct LocalClaims {
    pub legacy: AggregateClaims,
    pub dsa65: Vec<MldsaClaim>,
    pub dsa87: Vec<MldsaClaim>,
}

pub fn local_from_dependencies(input: &[Triple]) -> Result<LocalClaims, Error> {
    let mut claims = LocalClaims::default();
    for &(word, m, h) in input {
        let lane = match Set::parse(word)? {
            Set::Dsa44 => &mut claims.legacy.mldsa,
            Set::Dsa65 => &mut claims.dsa65,
            Set::Dsa87 => &mut claims.dsa87,
        };
        lane.push((h, m));
    }
    for lane in [
        &mut claims.legacy.mldsa,
        &mut claims.dsa65,
        &mut claims.dsa87,
    ] {
        lane.sort_unstable();
        lane.dedup();
    }
    Ok(claims)
}

impl LocalClaims {
    pub fn lanes(&self) -> [&[MldsaClaim]; 3] {
        [&self.legacy.mldsa, &self.dsa65, &self.dsa87]
    }

    pub fn commitments(&self) -> Result<[Word; 3], Error> {
        let mut result = [[0; 32]; 3];
        for ((out, set), pairs) in result.iter_mut().zip(SETS).zip(self.lanes()) {
            *out = hash(&set.lane_preimage(pairs)?);
        }
        Ok(result)
    }

    pub fn local_dependencies(&self) -> Result<Vec<Triple>, Error> {
        if !self.legacy.lean_xmss.is_empty() || !self.legacy.lean_sphincs.is_empty() {
            return Err(Error::Stock);
        }
        if self.legacy.da_commitment.is_some() {
            return Err(Error::Da);
        }
        let mut triples = Vec::new();
        for (set, pairs) in SETS.into_iter().zip(self.lanes()) {
            strict(pairs)?;
            triples.extend(pairs.iter().map(|&(h, m)| (set.word(), m, h)));
        }
        triples.sort_unstable();
        Ok(triples)
    }

    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        let triples = self.local_dependencies()?;
        let mut bytes = (triples.len() as u64).to_le_bytes().to_vec();
        for (word, m, h) in triples {
            bytes.extend(word);
            bytes.extend(m);
            bytes.extend(h);
        }
        Ok(bytes)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let (n, body) = bytes.split_first_chunk().ok_or(Error::Length)?;
        let mut triples = Vec::new();
        for row in split(body, u64::from_le_bytes(*n), 96)? {
            let word = row[..32].try_into().unwrap();
            Set::parse(word)?;
            triples.push((
                word,
                row[32..64].try_into().unwrap(),
                row[64..].try_into().unwrap(),
            ));
        }
        strict(&triples)?;
        local_from_dependencies(&triples)
    }
}

/// Inputs are the image-derived IV, ordered stock digests, lane commitments,
/// LeanDA digest and the exact deferred prefix for that image.
pub fn statement_preimage(
    iv: Word,
    stock: [Word; 2],
    lanes: [Word; 3],
    da: Word,
    vars: usize,
    deferred: &[u8],
) -> Result<Vec<u8>, Error> {
    let len = vars
        .checked_add(1)
        .and_then(|n| n.checked_mul(24))
        .ok_or(Error::Length)?;
    exact(deferred, len)?;
    let mut bytes = iv.to_vec();
    bytes.extend(stock.as_flattened());
    bytes.extend(lanes.as_flattened());
    bytes.extend(da);
    bytes.extend(deferred);
    if len % 16 != 0 {
        bytes.extend([0; 8]);
    }
    Ok(bytes)
}
