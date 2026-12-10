# ML-DSA-44 aggregation in leanVM

This branch adds FIPS 204 ML-DSA-44 signatures to leanVM's aggregation. The signers are not modified. Each signature is an ordinary pure ML-DSA-44 signature on a 32-byte message with an empty context.

A batch is proved in two layers:
- The `mldsa_gkr` crate proves the whole batch with a GKR-based inner proof.
- A zkDSL leaf program verifies that inner proof inside leanVM.

The leaf is an ordinary leanVM aggregation proof. It merges with other leaves. Export as [EIP-8288 dependencies](#proof-format-and-eip-8288) requires a claim set with no leanXMSS claims or data availability commitment.

| Benchmark | Result |
|---|---:|
| [ML-DSA-44 aggregation](#ml-dsa-44-aggregation), 1,024 signatures | 486 signatures/s |
| [2-to-1 recursion](#recursion) over two ML-DSA-44 leaves | 180 ms |

## Status

This is research code. Like upstream leanVM it is not production ready, and it has not been audited.
- The Lean proofs in `formal/mldsa_gkr` are about a Lean model of the inner verifier. Nothing proves that the Rust verifier or the leaf program matches that model. The Rust verifier is compared with the executable Lean verifier by differential tests only.
- Recursion beyond the inner proof is not machine-checked.
- The Lean specification of FIPS 204 is our own transcription of the standard.

## Benchmarks

All numbers are from an M4 Max with 10 performance cores, 4 efficiency cores and 36 GiB of RAM, on the CPU only, with 13 prover threads. Each value is the median of five runs of the command shown. Each run is a warmup and three timed passes over one batch.

### ML-DSA-44 aggregation

```sh
cargo leanvm-bench --prover experimental aggregate --mldsa 1024 --log-inv-rate 1 --repeat 3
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

Before proving, the command generates distinct deterministic keys and 32-byte messages with empty contexts. It signs them with RustCrypto ML-DSA in the benchmark crate. The proving time covers the inner proof and the leaf. The requested count must equal the leaf count of the generated guest, which is 1,024 by default.

### Recursion

```sh
cargo leanvm-bench --prover experimental recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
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
cargo leanvm-bench --prover experimental aggregate --mldsa 1024 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental aggregate --mldsa 1024 --log-inv-rate 2 --repeat 3
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 2 --repeat 3
```

Recursion, two leaves merged at rate 1/2 (`--log-inv-rate 1`):

```sh
cargo leanvm-bench --prover experimental recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench --prover experimental recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 1 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
cargo leanvm-bench --prover experimental recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 2 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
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

The default guest verifies 1,024 signatures per leaf. To build a leaf for a different count, run the generator in a source copy and rebuild that workspace. Every node and verifier in a tree must use the same generated guest.

```sh
python3.14 -EB guests/mldsa_gkr/generator/generate.py 256
cargo build --release --locked
```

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

The experimental outer prover accepts a CPU tier override, which must name a tier that the build and the hardware support. The [upstream dispatcher](../crates/experimental_dispatch/src/lib.rs) documents it. The inner prover uses its own instance of upstream's experimental worker pool. The [`lean_vm` API](../crates/lean_vm/src/lib.rs) lists the other outer prover settings.

## Batch sizes and recursion

The inner proof pads a batch to a power of two, with at least 16 positions. The native schedule covers depths 4 to 24. The 24-bit position tag allows 1 to 2²⁴ real records per inner proof, and counts outside that range fail the size check. A count inside the range can still hit a memory limit or the host's address width.

For more signatures than one leaf holds, prove several leaves and merge them. Call `aggregate_mldsa` with the verified child proofs and their claim sets, and pass `None` as the raw ML-DSA input. A merge takes up to 16 children, and merges can be repeated. Choose the guest's leaf count and the partition of the batch together, because every raw leaf must hold exactly that many signatures.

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

The outer proof uses leanVM protocol version 5. `AggregateProof::to_bytes` writes three things in order:
1. the deferred bytecode evaluation point;
2. its value;
3. the VM proof.

Each field element is written as two little-endian 64-bit limbs. The guest fixes the length of the point. The envelope carries no version byte, and the proof and the claims travel separately. Decode with `AggregateProof::from_mldsa_bytes` and call `verify` with the expected claims. The stock decoder selects the stock guest.

The guest can aggregate leanXMSS, but the dependency adapter rejects the entire claim set if it contains a leanXMSS claim or a data availability (DA) commitment. It exports only leanSPHINCS and ML-DSA claims, using the supported scheme byte `0x10` and the proposed `0x12`, respectively, each zero-extended to a 32-byte word. For ML-DSA the triple is `(0x12, M, keccak256(pk))`, where the 32-byte message `M` is the data hash. The exported claim lists are sorted and contain no duplicates. The interface needs no registration and no extra published data.

## Formal model

`formal/mldsa_gkr` is a Lake project built on leanVM's `formal/lean_vm`. Run `lake build` in that directory with the toolchain it specifies. It contains:
- an executable Lean specification of ML-DSA-44 verification, exercised by the `MLDSA.Spec.Tests` target;
- a Lean model of the inner verifier;
- proofs about that model.

`formal/check-all.sh` builds the project and checks that the theorems it lists use only Lean's standard axioms. The generic results below cover every count the format admits (1 ≤ n ≤ 2²⁴). The generic `_every_n` theorems quantify over positive counts. Scheduled public extraction covers all natural counts, including rejection outside the admitted range.

| Theorem | Statement |
|---|---|
| `MldsaGkr.relation_fips_every_n` | A witness that satisfies the batch relation gives, at every position, a signature that FIPS 204 accepts for that position's key and message with an empty context, or a Keccak-256 collision in the statement tree. |
| `MldsaGkr.group_discount_every_n`, `MldsaGkr.sharp_margin_every_n` | Each group of verifier challenges lets a cheating prover escape a losing position with probability at most 2^(w-125), where w is the number of proof-of-work bits before the group, capped at 64. |
| `MldsaGkr.interactive_sound_every_n` | A soundness bound for an idealized interactive version of the protocol. |
| `MldsaGkr.rom_full_log_every_n` | Keccak-256 and Keccak-f[1600] are modelled as two independent random functions. The probability of acceptance with a bad full log is at most T(e + 5T/2^256). Log failures include repeated or predicted fresh hash answers and fresh Keccak-f outputs whose capacity is zero or matches that of a current or earlier input or an earlier output. For the candidate goal, the bad event also includes replay that fails to accept or to select a satisfying witness near the first commitment. This event differs from a public statement-tree collision. On acceptance outside the bad event, the signature or collision alternative above applies to each ordered list of n records hashing to the supplied digest D, if any. T is the sum of the prover's and verifier's query allowances, and e <= 2^-125. |
| `MldsaGkr.Extraction.Scheduled.innerExtractRpm_public_all` | In leanVM's random-permutation model, Keccak-f[1600] is a random permutation that the prover can query in both directions. An extractor reads only the statement digest, the proof and the prover's queries with their answers. The probability that the verifier accepts while the extractor finds neither such signatures nor such a collision is at most (Q+B)2^-125 + 5(Q+B)^2 2^-256. Q counts the prover's queries, B = 2^max(15,p+2), and 2^p is the padded batch size. No theorem bounds the extractor's running time. |
| `MldsaGkr.deployed_*` | The fixed-table versions of the generic `_every_n` results quantify over every positive count and supplied depth. The fixed verifier rejects counts above 4,096 and incorrect depths. The comparison uses the depth derived from the count (4 to 12 for the fixed-table version). From 1 to 4,096 signatures, that version is the same program as the one above. |
| `MldsaGkr.Extraction.innerExtractRpm_public_all` | The older public extraction bound uses leanVM's fixed tables and takes a `Count` from 1 to 4,096. For each such count, `_all` covers every query budget. |

The generic verifier rejects zero signatures and counts above 2²⁴ before reading the proof.

## Regenerating the tables

The canonical inputs in `crates/mldsa_gkr/tables` are the butterfly and pointwise netlists, `forward.json` and `schedule.json`. After changing any of them, regenerate the tables from the workspace root. This needs Python 3.12 or newer and the workspace's rustfmt.

```sh
python3 -EB crates/mldsa_gkr/tables/generate_rows.py crates/mldsa_gkr/generated
python3 -EB crates/mldsa_gkr/tables/generate_tables.py crates/mldsa_gkr/generated
```

The guest generator walks the same ordered wiring. When the guest is compiled, the specialized leaf prelude and suffix are joined with the record, row-constraint and selection templates.
