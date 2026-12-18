//! The claims an aggregate proof attests, and their byte form.

use lean_sphincs::LeanSphincsPublicKey;
use lean_xmss::LeanXmssPublicKey;

/// One leanXMSS claim: a pubkey, and the message it signed at whatever leaf index its
/// signature carries.
pub type LeanXmssClaim = (LeanXmssPublicKey, lean_xmss::Message);

/// One leanSPHINCS claim: a pubkey, and the message it signed.
pub type LeanSphincsClaim = (LeanSphincsPublicKey, lean_sphincs::Message);

/// Ethereum Keccak-256 of the encoded ML-DSA-44 public key, and the message.
pub type MldsaClaim = ([u8; 32], [u8; 32]);

/// What an aggregate proof proves: every claim of the leanXMSS, leanSPHINCS and ML-DSA-44
/// lists had a valid signature, and, optionally, a commitment is the root of a well-formed matrix of blobs
/// (`lean_da::BlobMatrix`).
///
/// Each list is strictly sorted (so without duplicates), and may be empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AggregateClaims {
    pub lean_xmss: Vec<LeanXmssClaim>,
    pub lean_sphincs: Vec<LeanSphincsClaim>,
    pub mldsa: Vec<MldsaClaim>,
    /// `None` for no blobs.
    pub da_commitment: Option<[u8; 32]>,
}

/// Which covered claims an aggregation proves.
#[derive(Clone, Copy, Debug)]
pub enum OutputClaims<'a> {
    /// Every covered signature claim. The DA root is `blobs`' if any, otherwise the first
    /// child's that has one, otherwise none.
    All,
    /// Exactly these, each covered by the inputs, each list strictly sorted.
    Only(&'a AggregateClaims),
}

// Decoding is canonical: it rejects any other flag and trailing bytes. Order is kept, sorted or not.

fn encode_claims<K, const P: usize, const M: usize>(
    out: &mut Vec<u8>,
    claims: &[(K, [u8; M])],
    pk_bytes: impl Fn(&K) -> [u8; P],
) {
    out.extend((claims.len() as u64).to_le_bytes());
    for (pk, message) in claims {
        out.extend(pk_bytes(pk));
        out.extend(message);
    }
}

/// Reads a count and that many `(pubkey, message)` pairs off the front of `bytes`. A forged count allocates nothing.
fn decode_claims<K, const P: usize, const M: usize>(
    bytes: &mut &[u8],
    pk: impl Fn(&[u8; P]) -> K,
) -> Option<Vec<(K, [u8; M])>> {
    let (count, rest) = bytes.split_first_chunk::<8>()?;
    let count = usize::try_from(u64::from_le_bytes(*count)).ok()?;
    let (pairs, rest) = rest.split_at_checked(count.checked_mul(P + M)?)?;
    *bytes = rest;
    let pair = |pair: &[u8]| {
        let (key, message) = pair.split_first_chunk::<P>().unwrap();
        (pk(key), message.try_into().unwrap())
    };
    Some(pairs.chunks_exact(P + M).map(pair).collect())
}

impl AggregateClaims {
    /// The number of `(pubkey, message)` claims, not of distinct signers: a pubkey may sign
    /// several messages.
    pub fn num_signature_claims(&self) -> usize {
        self.lean_xmss.len() + self.lean_sphincs.len() + self.mldsa.len()
    }

    /// Encode claims, which [`Self::from_bytes`] reads back: for leanXMSS, then leanSPHINCS, a little-endian `u64`
    /// count and that many pubkey ([`lean_xmss::PUB_KEY_SIZE`] or [`lean_sphincs::PUB_KEY_SIZE`] bytes) and message
    /// ([`lean_xmss::MESSAGE_LEN`] or [`lean_sphincs::MESSAGE_LEN`] bytes) pairs.
    /// A nonempty ML-DSA list follows with a count and 32-byte key hash and 32-byte message pairs.
    /// End with `0`, or `1` and the 32-byte DA root.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        encode_claims(&mut out, &self.lean_xmss, LeanXmssPublicKey::to_bytes);
        encode_claims(&mut out, &self.lean_sphincs, LeanSphincsPublicKey::to_bytes);
        if !self.mldsa.is_empty() {
            encode_claims(&mut out, &self.mldsa, |hash| *hash);
        }
        match self.da_commitment {
            None => out.push(0),
            Some(root) => {
                out.push(1);
                out.extend(root);
            }
        }
        out
    }

    /// Decode claims, `None` if the bytes are not exactly one encoding.
    pub fn from_bytes(mut bytes: &[u8]) -> Option<Self> {
        let lean_xmss = decode_claims(&mut bytes, LeanXmssPublicKey::from_bytes)?;
        let lean_sphincs = decode_claims(&mut bytes, LeanSphincsPublicKey::from_bytes)?;
        let mldsa = match bytes.len() {
            1 | 33 => Vec::new(),
            _ => {
                let claims = decode_claims(&mut bytes, |hash| *hash)?;
                if claims.is_empty() {
                    return None;
                }
                claims
            }
        };
        let da_commitment = match bytes {
            [0] => None,
            [1, root @ ..] => Some(<[u8; 32]>::try_from(root).ok()?),
            _ => return None,
        };
        Some(Self {
            lean_xmss,
            lean_sphincs,
            mldsa,
            da_commitment,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mldsa_extends_the_claim_encoding() {
        let claims = AggregateClaims {
            mldsa: vec![([6; 32], [7; 32])],
            ..Default::default()
        };
        let mut expected = vec![0; 16];
        expected.extend(1_u64.to_le_bytes());
        expected.extend([6; 32]);
        expected.extend([7; 32]);
        expected.push(0);
        assert_eq!(claims.to_bytes(), expected);
        assert_eq!(AggregateClaims::from_bytes(&expected), Some(claims));
        assert_eq!(AggregateClaims::from_bytes(&[0; 25]), None);
    }

    #[test]
    fn bytes_round_trip_and_decode_canonically() {
        let claims = AggregateClaims {
            lean_xmss: vec![(
                LeanXmssPublicKey::from_bytes(&[1; lean_xmss::PUB_KEY_SIZE]),
                [2; lean_xmss::MESSAGE_LEN],
            )],
            lean_sphincs: vec![(
                LeanSphincsPublicKey::from_bytes(&[3; lean_sphincs::PUB_KEY_SIZE]),
                [4; lean_sphincs::MESSAGE_LEN],
            )],
            mldsa: Vec::new(),
            da_commitment: Some([5; 32]),
        };
        let bytes = claims.to_bytes();
        let lists = 2 * 8
            + lean_xmss::PUB_KEY_SIZE
            + lean_xmss::MESSAGE_LEN
            + lean_sphincs::PUB_KEY_SIZE
            + lean_sphincs::MESSAGE_LEN;
        assert_eq!(bytes.len(), lists + 1 + 32);
        let decoded = AggregateClaims::from_bytes(&bytes).unwrap();
        assert_eq!(decoded.to_bytes(), bytes);
        assert!(AggregateClaims::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        assert!(AggregateClaims::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none());
        let mut flag = bytes;
        flag[lists] = 2;
        assert!(AggregateClaims::from_bytes(&flag).is_none());
    }
}
