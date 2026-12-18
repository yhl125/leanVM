# ML-DSA-44 aggregation in leanVM

This branch builds on leanVM protocol 11. It adds FIPS 204 ML-DSA-44 signatures to leanVM's aggregation. Each signer uses pure ML-DSA-44 on a 32-byte data hash with an empty context.

A batch is proved in two layers:
- The `mldsa_gkr` crate proves the whole batch with a GKR-based inner proof.
- A zkDSL leaf program verifies that inner proof inside leanVM.

The leaf is an ordinary leanVM aggregation proof. It merges with other leaves. Export as [EIP-8288 dependencies](#proof-format-and-eip-8288) is limited to ML-DSA claims without a data availability commitment.

The figures below were measured on protocol 5. The protocol 11 proof encoding and program differ.

| Benchmark | Result |
|---|---:|
| [ML-DSA-44 aggregation](#ml-dsa-44-aggregation), 1,024 signatures | 486 signatures/s |
| [2-to-1 recursion](#recursion) over two ML-DSA-44 leaves | 180 ms |

## Status

This is research code. Like upstream leanVM it is not production ready, and it has not been audited.
- The inner bounds below concern the Lean model in `formal/Proofs/mldsa_gkr`. Nothing proves that the Rust verifier or the leaf program matches that model. The Rust verifier is compared with the executable Lean verifier by differential tests only.
- Recursion beyond the inner proof is not machine-checked.
- The Lean specification of FIPS 204 is our own transcription of the standard.

## Benchmarks

The historical results in this section are from an M4 Max with 10 performance cores, 4 efficiency cores and 36 GiB of RAM, on the CPU only, with 13 prover threads. Each value is the median of five runs of the corresponding protocol 5 command. Each run is a warmup and three timed passes over one batch.

### ML-DSA-44 aggregation

```sh
cargo leanvm-bench aggregate --mldsa 1024 --log-inv-rate 1 --repeat 3
```

One of the five runs:

```
aggregation, 1,024 ML-DSA-44 signatures
  cycles (VM steps)           : 2,101,750 = 2^21.003
    details                   : DEREF 2^19.539 (36.2%)  MUL 2^18.982 (24.6%)  XOR 2^18.945 (24.0%)  SET 2^17.778 (10.7%)  JUMP 2^15.652 (2.5%)  KECCAK 2^15.335 (2.0%)  MEMORY 2^21.334  BYTECODE 2^18.899  TOTAL_COMMITTED 2^25.581
  proof size                  : 288.5 KiB
  proving time                : 2.105 s ± 0.2%      peak memory 5.339 GiB
    inner proof               : 1.681 s ± 0.4%
    leaf                      : 0.424 s ± 0.6%
  per signature               : 486.483 signatures/s
  verifying                   : 7.046 ms
```

Before proving, the command generates distinct deterministic keys and 32-byte messages with empty contexts. It signs them with RustCrypto ML-DSA in the benchmark crate. The proving time covers the inner proof and the leaf. The CLI defaults to zero direct ML-DSA signatures. The examples use 1,024. Historical measurements used a guest compiled for one count.

### Recursion

```sh
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
```

One of the five runs:

```
recursion 2→1, over leaves of 1,024 ML-DSA-44 signatures, leaf rate = 1/2, recursion rate = 1/2
  cycles (VM steps)           : 491,612 = 2^18.907
    details                   : MUL 2^17.22 (31.0%)  XOR 2^17.013 (26.9%)  DEREF 2^16.923 (25.3%)  SET 2^15.472 (9.2%)  JUMP 2^14.202 (3.8%)  KECCAK 2^14.149 (3.7%)  MEMORY 2^19.284  BYTECODE 2^18.899  TOTAL_COMMITTED 2^23.954
  proof size                  : 291.2 KiB
  proving time                : 0.18 s ± 0.6%      peak memory 1.017 GiB
  verifying                   : 10.611 ms
```

The time is for one merge of two leaves that were proved beforehand.

### All schemes and leaf rates

These are the same commands on the same machine, for the three schemes at both leaf rates. `--log-inv-rate` sets the leaf rate for `aggregate`, and `--leaf-log-inv-rate` sets it for `recursion`. A value of `1` gives code rate 1/2 and `2` gives 1/4. Every merge proof uses rate 1/2.

| Scheme | Signatures per leaf | Leaf rate | Aggregation | Leaf proof | Leaf verification | Merge | Merge proof | Merge verification |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ML-DSA-44 | 1,024 | 1/2 | 2.056 ms/sig | 288.5 KiB | 7.0 ms | 180 ms | 291.2 KiB | 10.7 ms |
| ML-DSA-44 | 1,024 | 1/4 | 2.196 ms/sig | 207.0 KiB | 6.4 ms | 150 ms | 248.2 KiB | 10.8 ms |
| leanXMSS | 1,300 | 1/2 | 0.298 ms/sig | 289.8 KiB | 5.5 ms | 172 ms | 281.3 KiB | 7.7 ms |
| leanXMSS | 1,300 | 1/4 | 0.353 ms/sig | 204.4 KiB | 4.9 ms | 151 ms | 247.0 KiB | 7.6 ms |
| leanSPHINCS | 500 | 1/2 | 1.716 ms/sig | 282.9 KiB | 5.6 ms | 173 ms | 279.5 KiB | 7.6 ms |
| leanSPHINCS | 500 | 1/4 | 2.358 ms/sig | 205.3 KiB | 5.0 ms | 143 ms | 247.7 KiB | 7.7 ms |

Aggregation, one command per scheme and leaf rate:

```sh
cargo leanvm-bench aggregate --mldsa 1024 --log-inv-rate 1 --repeat 3
cargo leanvm-bench aggregate --mldsa 1024 --log-inv-rate 2 --repeat 3
cargo leanvm-bench aggregate --xmss 1300 --log-inv-rate 1 --repeat 3
cargo leanvm-bench aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 2 --repeat 3
```

Recursion, two leaves merged at rate 1/2 (`--log-inv-rate 1`):

```sh
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 1 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
cargo leanvm-bench recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 2 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
```

The leanSPHINCS recursion sets `--xmss-per-leaf 0`. Without it, each leaf also holds 900 leanXMSS signatures.

## Build and test

Build from the workspace root with the Rust toolchain and the workspace lockfile. The circuit and schedule tables ship with the crate.

```sh
cargo build --release --locked
cargo test --release --locked -p mldsa_gkr -- --test-threads=1
cargo test --release --locked -p aggregation --test regression -- --nocapture --test-threads=1
cargo doc --locked -p mldsa_gkr -p aggregation -p lean_vm --no-deps
```

The [regression records](../crates/mldsa_gkr/tests/fixtures/README.md) describe the test data.

One compiled ML-DSA guest covers every supported count. Its IV binds all 21 schedules. The deprecated constant `MLDSA_LEAF_RECORDS` is an example size only. Build the checked-in guest once. Regeneration takes no batch size.

### Resident benchmarks

Build both local benchmark executables with `cargo build --release --locked -p mldsa-resident`. Use a separate process for each server. Only give them trusted local requests. They read and overwrite the files named in requests.

```sh
LEANVM_THREADS=13 target/release/mldsa-inner server inner
LEANVM_THREADS=13 target/release/mldsa-resident server mldsa
```

Both resident servers use jemalloc. After the ready line, send one JSON object per line with a memory budget in bytes and an array of strings. For example, send the first line to the inner server and the others to the node after generating the corresponding inputs. The node writes both `.proof` and `.claims`. Use `LEANVM_THREADS=1` in independent verification processes.

```json
{"available_bytes":12000000000,"args":["prove","signed.bin","inner.bin"]}
{"available_bytes":12000000000,"args":["leaf","left","1","records.bin","inner.bin"]}
{"available_bytes":12000000000,"args":["merge","parent","1","left","right"]}
{"available_bytes":12000000000,"args":["verify","parent","parent"]}
```

For inner verification use `["verify","records.bin","inner.bin"]`. The node also accepts the stock role for stock trees. Request time includes file reads, writes and synchronization. The verification clock covers the checked verifier after decoding.

## Using the library

`mldsa_gkr::prove` takes one 3,764-byte array per signature, laid out as follows:
- the 1,312-byte public key;
- the 32-byte message;
- the 2,420-byte signature, whose first 32 bytes are its challenge prefix.

`mldsa_gkr::verify` takes the proof bytes and the ordered `Record` values. Each record holds the key, the message, the empty context and the challenge prefix.

Both functions take a memory budget in bytes. Set it to the memory the process can actually use. `mldsa_gkr::schedule::preflight` reports the padded shape and its resource checks.

Inside leanVM, an ML-DSA leaf takes the same proof together with the 1,376-byte key, message and challenge-prefix records in `lean_vm::MldsaBatch`. To prove it:
1. Call `lean_vm::setup(threads)`, where `0` selects the prover default.
2. Call `lean_vm::aggregate_mldsa` with `Some(batch)`.

The same call also takes raw leanXMSS and leanSPHINCS inputs. Use `OutputClaims::All` for the full claim set. The outer `log_inv_rate` can be 1, 2, 3 or 4.

A tree that contains only leanXMSS or leanSPHINCS signatures can use `lean_vm::aggregate` for every leaf and merge, and decode with `AggregateProof::from_bytes`. That selects the stock guest throughout. If any branch of a tree needs ML-DSA, select the ML-DSA guest for the whole tree, including the stock-only leaves that feed it.

The outer `dispatch::TieredProver` accepts a CPU tier override, which must name a tier that the build and the hardware support. The [upstream dispatcher](../crates/dispatch/src/lib.rs) documents it. The inner prover uses the upstream parallel pool. The [`lean_vm` API](../crates/lean_vm/src/lib.rs) lists the other outer prover settings.

## Batch sizes and recursion

The inner proof pads a batch to a power of two, with at least 16 positions. The native schedule covers depths 4 to 24. The 24-bit position tag allows 1 to 2²⁴ real records per inner proof, and counts outside that range fail the size check. A count inside the range can still hit a memory limit or the host's address width.

For more signatures than one leaf holds, prove several leaves and merge them. Call `aggregate_mldsa` with the verified child proofs and their claim sets, and pass `None` as the raw ML-DSA input. A merge takes up to 16 children, and merges can be repeated. Each leaf may use a different count. Use `None` for no direct records. An empty batch is invalid. The guest checks the count in the ordered statement against the proof header and uses it to derive the padding and schedule. The sorted public list removes duplicates and cannot certify the original count. Memory and step limits apply separately to each execution.

## Proof format and EIP-8288

The inner proof is a transcript stream of scalars and authenticated openings. Its statement and schedule are derived from the ordered records. Keep the proof bytes with those records, and read them with the checked reader, which requires the whole stream to be consumed.

The statement tree uses these domain prefixes:

| Prefix | Used for |
|---|---|
| `mldsa/leaf/r` | a real leaf |
| `mldsa/leaf/p` | a padding leaf |
| `mldsa/node/v1` | an internal node |
| `mldsa/stmt/v1` | the batch header |

The node and header prefixes are zero-padded to two 64-bit words.

The outer proof uses leanVM protocol version 11. Record the expected program IV outside the envelope. Invalidate old outer caches and rebuild all nodes together with the new IV. Regenerate inner proofs for the cubic extension and plain WHIR. The verifier accepts one transcript format. `AggregateProof::to_bytes` writes three things in order:
1. the deferred bytecode evaluation point;
2. its value;
3. the VM proof.

Each field element is written as three little-endian 64-bit limbs. The guest fixes the length of the point. The envelope carries no version byte, and the proof and the claims travel separately. Decode with `AggregateProof::from_mldsa_bytes` and call `verify` with the expected claims. The stock decoder selects the stock guest.

### Three claim encodings

- **Transport.** `AggregateClaims::to_bytes` writes the leanXMSS list and then the leanSPHINCS list. Each begins with a little-endian 64-bit count followed by 40-byte key and 40-byte message pairs. A nonempty ML-DSA list follows with the same count format and 32-byte key hash and 32-byte message pairs. Omit its count when empty. The suffix is a zero byte or a one byte followed by the 32-byte data availability root.
- **Guest.** Let `H = Keccak-256(pk)` over exactly the 1,312 encoded key bytes without a prefix. The ML-DSA list digest hashes the concatenation of `H || M || zero[16]` in strictly increasing `(H, M)` order. Every slot occupies five 16-byte cells. Both limbs of the last cell must be zero, including in duplicate and inherited slots. The digest excludes the count, duplicate slots and data availability suffix. The alternate header has ten cells for the IV followed by the leanXMSS, leanSPHINCS, ML-DSA and data availability digests. An empty ML-DSA list still contributes the hash of the empty string. The stock header has eight cells. The inner statement continues to bind ordered records with repetitions.
- **Proposed dependency.** Each 96-byte triple is `zero[31] || 0x12 || M || H`. The caller resolves a zero transaction data-hash field by computing `compute_sig_hash(tx)` with the field still zero. Pass the resulting 32-byte data hash as `M`. Pure ML-DSA-44 signs those bytes directly with empty context. The adapter has no transaction input and uses the supplied word unchanged. It sorts and deduplicates triples and accepts only the canonical proposed scheme word.

The adapter rejects `0x10` imports and rejects the whole export if any leanXMSS, leanSPHINCS or data availability claim is present. A general 40-byte leanSPHINCS key or message cannot fit its former 32-byte field. Mixed and stock aggregation remain available.

## Formal model

`formal/Proofs/mldsa_gkr` is a Lake project built on leanVM's `formal/Proofs/lean_vm`. It uses Lean 4.36.0. From the workspace root, run the project gate and check the specification tests with the following commands.

```sh
(cd formal && bash check-all.sh mldsa_gkr)
(cd formal/Proofs/mldsa_gkr && lake build MLDSA.Spec.Tests)
```

The project contains:
- an executable Lean specification of ML-DSA-44 verification, exercised by the `MLDSA.Spec.Tests` target;
- a Lean model of the inner verifier;
- proofs about that model.

The gate checks the axiom dependencies of 30 declarations, including five in `MldsaGkr.LeafFamily`. The inner verifier binds 25 Keccak output words, samples five lane coordinates and calls leanVM's Keccak verifier. Its combined opening checks the intermediate state along with the first input. The linear check binds all 25 outputs. The 64 returned slices use the new opening point. The generic results below cover every count the format admits (1 ≤ n ≤ 2²⁴). The generic `_every_n` theorems quantify over positive counts. Scheduled public extraction covers all natural counts, including rejection outside the admitted range.

| Theorem | Statement |
|---|---|
| `MldsaGkr.relation_fips_every_n` | For any nonempty ordered batch, a witness satisfying the relation for its digest gives, at every position, a signature that FIPS 204 accepts for that position's key and 32-byte message with an empty context, or a Keccak-256 collision on a path to that digest. |
| `MldsaGkr.group_discount_every_n`, `MldsaGkr.sharp_margin_every_n` | Each group of verifier challenges lets a cheating prover escape a losing position with probability at most 2^(w-128), where w is the number of proof-of-work bits before the group, capped at 64. |
| `MldsaGkr.interactive_sound_every_n` | A soundness bound for an idealized interactive version of the protocol. |
| `MldsaGkr.rom_full_log_every_n` | For a fixed positive count, a classical prover queries Keccak-256 and Keccak-f[1600] as two independent random functions and outputs a digest and a proof. The probability of acceptance with a bad full log is at most T(e + 5T/2^256). Log failures include repeated or predicted fresh hash answers and fresh Keccak-f outputs whose capacity is zero or matches that of a current or earlier input or an earlier output. For the candidate goal, the bad event also includes a replay that fails to accept or has no selected satisfying witness near the first commitment. This event differs from a public statement-tree collision. On acceptance outside the bad event, the signature or collision alternative above applies to each ordered list of n records hashing to the supplied digest D, if any. T is the sum of the prover's and verifier's query allowances, and e <= 2^-128. |
| `MldsaGkr.Extraction.Scheduled.innerExtractRpm_public_all` | For a fixed count in leanVM's random-permutation model, a classical prover has only coins and forward and inverse access to Keccak-f[1600], a uniform random permutation, and outputs the records and proof. The verifier uses the sponge over that permutation, while the statement digest and path collision use fixed Keccak-256. With an `ExactDecoder`, a classical extractor reads only the statement digest, the proof and the prover's permutation queries and answers. The probability that the verifier accepts while the extractor finds neither such signatures nor such a collision is at most (Q+B)2^-128 + 5(Q+B)^2 2^-256. Q bounds the prover's queries on every run, counting each forward or inverse call once. Here B = 2^max(15,p+2) and 2^p is the padded batch size. No theorem bounds the extractor's running time. |
| `MldsaGkr.deployed_*` | The fixed-table versions of the generic `_every_n` results quantify over every positive count and supplied depth. The fixed verifier rejects counts above 4,096 and incorrect depths. The comparison uses the depth derived from the count (4 to 12 for the fixed-table version). From 1 to 4,096 signatures, that version is the same program as the one above. |
| `MldsaGkr.Extraction.innerExtractRpm_public_all` | The fixed-table public extraction bound also requires an `ExactDecoder` and takes a `Count` from 1 to 4,096. For each such count, `_all` covers every query budget. |

These bounds apply to the inner protocol against classical adversaries. It uses a three-limb field and plain WHIR, with the stock query counts through depth 14. Proof of work applies only before the WHIR queries. The table gives no combined security claim for aggregation.

The generic verifier rejects zero signatures and counts above 2²⁴ before reading the proof.

## Regenerating the tables

The canonical inputs in `crates/mldsa_gkr/tables` are the butterfly and pointwise netlists, `forward.json` and `schedule.json`. After changing any of them, regenerate the tables from the workspace root. This needs Python 3.12 or newer and the workspace's rustfmt.

```sh
python3 -EB crates/mldsa_gkr/tables/generate_rows.py crates/mldsa_gkr/generated
python3 -EB crates/mldsa_gkr/tables/generate_tables.py crates/mldsa_gkr/generated
```

To check the guest wiring and reproduce the default leaf in separate directories, run the following commands from the workspace root.

```sh
out=$(mktemp -d)
mkdir "$out/wiring"
MLDSA_WIRING_DIR="$out/wiring" cargo test --release --locked -p mldsa_gkr export_guest_wiring -- --ignored
for f in word-incidence.txt bit-circuits.txt; do cmp "$out/wiring/$f" "guests/mldsa_gkr/generator/$f"; done
python3.14 -EB guests/mldsa_gkr/generator/generate.py --output "$out/leaf"
for f in leaf.py leaf_constants.py leaf_prelude.py; do cmp "$out/leaf/$f" "guests/mldsa_gkr/$f"; done
cmp "$out/leaf/leaf_profile.rs" crates/aggregation/src/leaf_profile.rs
```

The guest generator walks the same ordered wiring. When the guest is compiled, the shared leaf prelude and suffix are joined with the record, row-constraint and selection templates.
