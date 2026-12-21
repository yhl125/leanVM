# Local mixed statements

[F] The reference interfaces are the aggregation statement, cells, guest and proof modules,
verifier layout, bytecode, transcript and LeanDA modules, and the inner statement and proof
in mldsa_gkr. Protocol version 11 and the proof envelope stay fixed. Local tags have no
draft allocation. [D] This is an opt-in internal contract. It adds no registration,
public field, proof prefix or required transport. It makes no acceptance or security claim.

## Bytes and sets

[D] Concatenation runs left to right. K is Ethereum Keccak-256 (suffix 01 hex),
32 bytes. Strings are ASCII without a terminator. Z(n) is n zero bytes. T(n,s)
right-pads s with zeros to n bytes. U and L are unsigned LE32 and LE64.
Other byte arrays are opaque. There are no implicit tags, lengths or alignment bytes.
Reject wrong widths, arithmetic overflow, truncation, leftover bytes and nonzero padding.
Compare byte tuples lexicographically, unsigned, first component first.

[F] Registry sizes in bytes follow. The prefix column counts initial signature bytes.

| set | local byte (hex) | pk | signature | prefix | stem |
| --- | --- | ---: | ---: | ---: | --- |
| 44 | 12 | 1312 | 2420 | 32 | mldsa/ |
| 65 | 13 | 1952 | 3309 | 48 | dsa65/ |
| 87 | 14 | 2592 | 4627 | 64 | dsa87/ |

[D] W = Z(31) || local byte. Reject any other prefix or tag. M is the original
32-byte data hash, including a supplied zero word, with empty context. H = K(pk)
over exactly the encoded key for this tag. A signed row is pk || M || signature.
A direct record is pk || M || prefix. Neither row type has a length or scheme field.
Select its set explicitly. No signature verification is implied by conversion.

## Claims

[D] A dependency is W || M || H (96). Normalize a collection by sorting and
deduplicating whole triples. For strict local byte interchange only, use L(count)
and exactly that many triples, strictly increasing. The count is not part of any
triple. Never normalize a noncanonical frame on read. Export fails as a whole on
either stock list or a LeanDA root.

[D] Split by W. Each declared list is strictly increasing in (H,M). Each pair is
H || M (64), each hashed slot is H || M || Z(16) (80). Require both zero limbs
also in duplicate and inherited slots. The local slot codec takes the count separately.
Keep equal pairs in different lanes. In fixed order 12, 13, 14 compute even for
an empty list (empty concatenation)

    slots_hash = K(concatenated declared slots)
    lane = K(T(16, stem || "lane/v1") || W || L(declared count) || slots_hash)

[D] Counts here describe declared sets. Direct positions retain multiplicity and
input order before projection. Each declared or extra duplicate slot must have
exactly one writer in its own lane. Verify child lists in order with range and gap
checks. Reject missed, repeated, cross-lane and trailing writes. Extra slots follow
the declared prefix and never extend its hash. Keep total address, recursion,
execution and resource checks separate from the inner count rule.

## Direct dispatch and inner transcript

[D] A node selects no direct ML-DSA input or exactly one typed set. No direct
input means a separate merge path with no direct transcript or proof, even with
inherited claims. A selected empty batch fails. Before proof reads require
n >= 1 and b + d <= 40, d = max(4, ceil(log2 n)). Use the generated committed
base stack log b for that set, never advice. For 44 b = 16. For 65 and 87
the maximum is 2^(40-b) for b <= 36, otherwise no count. Use the same generated
layout and profile at each (set,d) in host and guest. Profile 1 denotes the
fixed F192 plain WHIR schedule with initial rate one half, folds 6 then 4.
No alternate profile is accepted.

[F] For 44 keep the following existing tree and transcript. [D] Use the registry
stems for the other sets. Append each literal suffix to the selected stem.
For positions i from zero to 2^d - 1 use R = direct record i for i < n,
otherwise R = the fixed signed padding row of that set truncated to a record.
No padding claim is emitted. Hash the complete balanced tree, left child first.

    label = stem || "leaf/r" for real, stem || "leaf/p" for padding (12)
    leaf = K(label || U(i) || R)
    parent = K(T(16, stem || "node/v1") || left || right)
    statement = K(T(16, stem || "stmt/v1") || U(n) || U(d) || U(1) || U(0) || root)
    inner_iv = T(32, stem || "inner/e192/plain-whir/v1")

[D] The ordered initial sponge state before Keccak-f is inner_iv || statement ||
Z(136). The header and IV select the set and sole profile, with depth in the
header. Check the first four transcript scalars against (n,d,1,1), each encoded
as L(integer) || Z(16). No independent profile or dispatch bytes ride the proof.
The common guest must constrain this selection and exact proof consumption.

## Common outer statement

[F] Use one common padded program. Its stacked bytecode has 2^v words in
Program::stacked_bytecode order, including padding. The verifier derives
IV = K("leanvm-v1" || concatenated L(word)). The tag is nine bytes, independent
of the protocol number. Require the complete compiled image and version externally
for every node. The IV alone does not authenticate hints or source metadata.
The private image serialization is not the IV preimage.

[F] X and S are respectively leanXMSS and leanSPHINCS list digests in existing
claim order. Each is K of concatenated root[20] || public parameter[20] ||
message[40] entries, with no prefix. Absent LeanDA gives D = Z(32). For a present
root B[32] use verifier::da::digest. With F the Keccak-f[1600] permutation
on 25 LE64 lanes, let a = F(K("leanDA/rs-membership/v1") || B || Z(136)),
w = F(Z(128) || a[128..200]). For zero-based lanes of w,

    z = L(w0 xor w3) || L(w1 xor w3) || L(w2)
    D = K(B || z || Z(8))

[F] A scalar is low, middle and high limbs in that order, each L. Q is the v
point coordinates in evaluation order then the value, 24(v+1) bytes. The proof
envelope is Q || upstream VM proof, with no alignment bytes. For hashing only,
append eight zeros to Q if v+1 is odd. [D] The common statement is

    K(IV || X || S || lane12 || lane13 || lane14 || D || aligned Q)

[D] No additional domain or count. The IV separates the image and fixes v.
Hash cells use two LE64 limbs with a zero top limb. Pack Q continuously across
cell boundaries, retaining all three limbs per scalar. The VM public input is the
digest in two consecutive 16-byte cells. Rebuild this exact preimage for each
child. Verify proof, claims, shape, image, version, fresh and carried values
and all deferred coordinates on every edge. Check the final evaluation.
A prefix split may succeed in the wrong mode. Require typed verification and
edge rejection with no fallback.
Build each 44 contribution from its ordered records and unchanged inner proof.
