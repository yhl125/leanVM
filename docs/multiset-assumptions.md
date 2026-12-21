# When can the honest prover aggregate ML-DSA-65 or ML-DSA-87?

Consider an ordered batch $b$ of $n$ FIPS 204-valid signatures from one set,
each on a 32-byte message with empty context. The [native entry](../crates/mldsa_gkr/src/sets/entry/mod.rs)
uses $P=2^d$ positions with $d=\max(4,\lceil\log_2 n\rceil)$.
ML-DSA-65 admits $1\le n\le 2^{23}$ and ML-DSA-87 admits $1\le n\le 2^{22}$.
With 256 or 512 permutation slots per position, respectively, the Keccak
instance needs $d+8$ or $d+9$ coordinates and allows at most 31.

**Stack premise (tested, unproved).** For an in-cap batch, $H_{\rm stack}(b)$
says that the honest generator produces a physical stack satisfying the selected
relation for the count and statement digest of $b$. This includes the table
constraints, wiring and padded positions. In native round trips for each set at
$n=1,2,16,17,256$, proving, verification, both proof readers and stream
verification succeeded. These tests used two real records per set in rotation
and fixed signed padding. They do not prove the premise for every batch.
A failure to fill a satisfying stack lies outside the partial-operation count.

Given this premise and sufficient execution resources, the following exceptions
qualify honest inner proving. **Do not sum the rows.** Their probability models
differ, and the last row conservatively counts search exhaustion again.
The bounds concern completeness only.

| Exception | Failure condition | Model | ML-DSA-65 | ML-DSA-87 | Consequence | Evidence |
|---|---|---|---:|---:|---|---|
| Sampler caps | Any matrix stream needs more than 336 candidates or any signing challenge needs more than 264 index bytes | Honest keys and signatures, SHAKE random oracle, at most $2^{30}$ expected iterations per signature | $<2^{-410}$ | $<2^{-312}$ | An over-cap input cannot be stacked | [Witness](../crates/mldsa_gkr/src/sets/witness.rs), two exact counts and a written signing-loop argument |
| Proof-of-work fuel | A WHIR query group has no pass among nonces $0$ through $2^{24}-1$ | Random permutation, at most $2^{160}$ permutation calls for the reference prover followed by the verifier | $<2^{-181}$ | $<2^{-181}$ | The reference prover stops | Written fuel and search agreement arguments using the [65](../crates/mldsa_gkr/profiles/65/schedule.json) and [87](../crates/mldsa_gkr/profiles/87/schedule.json) schedules |
| Partial operations | A zero coordinate invalidates coefficient recovery or a search runs out of fuel | Uniform 192-bit field challenges and fresh uniform trial outputs in the ideal calculation | $<2^{-178}$ | $<2^{-178}$ | A consistency check can fail or the proof can be rejected | Written source audit and arithmetic replay, not machine-checked |

## How the bounds are obtained

**Samplers.** Six 168-byte blocks give 336 triples per ExpandA stream.
Rows 336 through 511 contribute no candidates. Overflow requires at least
81 rejections with individual probability $8191/2^{23}$. Write $a$ for
this binomial tail. Two 136-byte blocks leave 264 bytes after the eight
sign bytes. For $\tau=49,60$, let $b_\tau$ be the probability of failing
to finish steps $i=256-\tau,\ldots,255$ in those bytes, accepting each
byte with probability $(i+1)/256$ at step $i$.

Count a stream when first drawn. Reaching signing iteration $j$ is decided
before its fresh stream is drawn. A repeated stream adds no new overflow.
Summing the reach probabilities gives the expected iteration count.
Thus the batch bounds are $n(30a+2^{30}b_{49})$ and $n(56a+2^{30}b_{60})$,
largest at $2^{23}$ and $2^{22}$ records. Fixed in-cap padding adds no draw.
The approximate means 5.1 and 3.85 in [FIPS 204, Table 1](https://doi.org/10.6028/NIST.FIPS.204)
do not establish the expectation premise. For deployed SHAKE each input has
a fixed outcome. The prover must exclude over-cap inputs.

**Fuel.** Each of $M=3+\lfloor(d+1)/4\rfloor$ levels has one 17-bit
search. The largest counts are nine at depth 23 and eight at depths 19–22,
respectively. Write $f=(1-2^{-17})^{2^{24}}<162/2^{192}$. Until a repeated
or zero capacity, distinct nonce inputs give fresh trials in the independent
random-function calculation. The per-proof bound including the capacity
and permutation-transfer terms is $Mf+q^2(2^{-576}+2^{-508})$ for the
combined call budget $q$. The [deployed search](../crates/prover/fiat_shamir_prover/src/lib.rs)
visits windows in order, takes the first successful 64-nonce batch and
selects its least passing nonce. Whenever the reference search succeeds,
both bind the same nonce and draw the same challenge for any fixed permutation.
Induction over levels gives the same proof.

**Partial operations.** Four initial pack rounds form coefficients directly.
The remaining [gadget rounds](../crates/mldsa_gkr/src/gkr/layer_support.rs)
use the inverse of an unfiltered coordinate. Count $B=8((d+6)+(d+5)+(d+2))$
butterfly inversions, then $13(d+3)$ or $14(d+3)$ pointwise inversions.
Including $12(d+1)$ or $12(d+2)$ [Keccak inversions](../crates/prover/keccak_gkr/src/prover.rs)
even though Keccak handles zero gives $I=49d+155$ or $50d+170$ calls.
Charging the butterfly split and final linear check again, plus six search
operations exposed to the same exhaustion event, gives the per-proof upper
bound $(2I+B)/2^{192}+6Mf$. A retry with the same batch and permutation
provides no fresh randomness.

## Execution limits

The 64-bit host must pass the working-memory checks and actually allocate
the witness, proof and work buffers. A refused worker thread can stop the
process. The native prover and reader enforce a 16 MiB proof limit.
Memory refusal, thread failure and exceeding this byte limit are execution
failures outside the probability models. Count admission alone guarantees
none of these resources.
