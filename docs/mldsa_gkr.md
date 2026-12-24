# ML-DSA-44 aggregation in leanVM

This branch builds on leanVM protocol 11. It adds FIPS 204 ML-DSA-44 signatures to leanVM's aggregation. Each signer uses pure ML-DSA-44 on a 32-byte data hash with an empty context.

A batch is proved in two layers:
- The `mldsa_gkr` crate proves the whole batch with a GKR-based inner proof.
- A zkDSL leaf program verifies that inner proof inside leanVM.

The leaf is an ordinary leanVM aggregation proof. It merges with other leaves. Export as [EIP-8288 dependencies](#proof-format-and-eip-8288) is limited to ML-DSA claims without a data availability commitment.

## Status

This is research code. Like upstream leanVM it is not production ready, and it has not been audited.
- The inner bounds below concern the Lean model in `formal/Proofs/mldsa_gkr`. Nothing proves that the Rust verifier or the leaf program matches that model. The Rust verifier is compared with the executable Lean verifier by differential tests only.
- Recursion beyond the inner proof is not machine-checked.
- The Lean specification of FIPS 204 is our own transcription of the standard.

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

## Benchmarks

Run these protocol 11 commands from the workspace root. The CLI uses deterministic test inputs. See [Resident benchmarks](#resident-benchmarks) and [Inputs and driver](#inputs-and-driver) for separate processes and [Results](#results) for the paper's measurements.

### ML-DSA-44 aggregation

```sh
cargo leanvm-bench aggregate --mldsa 1024 --log-inv-rate 1 --repeat 3
```

Before proving, the command generates distinct deterministic keys and 32-byte messages with empty contexts. It signs them with RustCrypto ML-DSA in the benchmark crate. The proving time covers the inner proof and the leaf. The CLI defaults to zero direct ML-DSA signatures. The examples use 1,024.

### Recursion

```sh
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
```

The time is for one merge of two leaves that were proved beforehand.

### All schemes and leaf rates

`--log-inv-rate` sets the leaf rate for `aggregate`, and `--leaf-log-inv-rate` sets it for `recursion`. A value of `1` gives code rate 1/2 and `2` gives 1/4. Every merge example uses rate 1/2.

For ML-DSA-44 at rate 1/2, use the [aggregation](#ml-dsa-44-aggregation) and [recursion](#recursion) examples above. The remaining aggregation commands cover ML-DSA-44 at rate 1/4 and both rates for the stock schemes.

```sh
cargo leanvm-bench aggregate --mldsa 1024 --log-inv-rate 2 --repeat 3
cargo leanvm-bench aggregate --xmss 1300 --log-inv-rate 1 --repeat 3
cargo leanvm-bench aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 2 --repeat 3
```

Recursion, two leaves merged at rate 1/2 (`--log-inv-rate 1`):

```sh
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
cargo leanvm-bench recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 1 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
cargo leanvm-bench recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 2 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 3
```

The leanSPHINCS recursion sets `--xmss-per-leaf 0`. Without it, each leaf also holds 900 leanXMSS signatures.

### Resident benchmarks

From the workspace root, build both local benchmark executables with `cargo build --release --locked -p mldsa-resident`. Use a separate process for each server. Only give them trusted local requests. They read and overwrite the files named in requests.

```sh
LEANVM_THREADS=13 target/release/mldsa-inner server inner
LEANVM_THREADS=13 target/release/mldsa-resident server mldsa
```

Both resident servers use jemalloc. After the ready line, send one JSON object per line with a memory budget in bytes and an array of strings. For example, send the first line to the inner server and the others to the node after generating the corresponding inputs. Prepare the sibling as `right.proof` and `right.claims` before the merge. The filenames and budgets here illustrate the request format. The node writes both `.proof` and `.claims`. Use `LEANVM_THREADS=1` in independent verification processes.

```json
{"available_bytes":12000000000,"args":["prove","batch.bin","inner.bin"]}
{"available_bytes":12000000000,"args":["leaf","left","1","records.bin","inner.bin"]}
{"available_bytes":12000000000,"args":["merge","parent","1","left","right"]}
{"available_bytes":12000000000,"args":["verify","parent","parent"]}
```

For inner verification use `["verify","records.bin","inner.bin"]`. The node also accepts the stock role for stock trees. Request time includes file reads, writes and synchronization. The verification clock covers the checked verifier after decoding.

### Inputs and driver

Use only test keys. Choose a distinct hex seed (`shake_prefix`) for each batch. Start the row index at zero.

```python
from hashlib import shake_256
def material(shake_prefix, i):
    return shake_256(bytes.fromhex(shake_prefix) + i.to_bytes(4, "little")).digest(96)
```

Split the result into three equal parts. Use the first as the ML-DSA-44 key generation seed, the second as the message and the third as the signing randomness. Sign in pure mode with empty context, so the internal message starts with two zero bytes. Verify each signature before timing. Concatenate key, message and signature into `batch.bin`. Concatenate the first 1,376 bytes of each such record into `records.bin`. For XMSS and SPHINCS inputs to this driver, expand the batch seed alone with SHAKE256 to 512 rows of 72 bytes. Use `driver inputs xmss coins.bin batch.bin` or substitute `sphincs`. Each row holds a 32-byte seed and a 40-byte message. XMSS cycles through 32 keys from the first 32 seeds across all 512 messages. SPHINCS uses each row’s seed. The driver verifies the signatures.

Build the [driver](../bench/paper-data/driver.rs.txt) for cold requests from the same workspace root.

```sh
paper_data="$PWD/bench/paper-data"
cargo build --release --locked -p mldsa-resident -p leanvm-bench
work=$(mktemp -d)
cp "$paper_data/driver.rs.txt" "$work/driver.rs"
cp Cargo.lock "$work/"
python3 - "$work" <<'PY'
from pathlib import Path
import re, sys
crates = Path("crates").resolve()
deps = (crates/"aggregation/resident/Cargo.toml").read_text().split("[dependencies]")[1]
deps = re.sub(r'^(\w+)\.workspace = true', lambda m: f'{m[1]} = {{ path = "{crates/m[1]}" }}', deps, flags=re.M)
deps = deps.replace("workspace = true", f'path = "{crates}/dispatch"')
profile = Path("Cargo.toml").read_text().split("[profile.release]")[1]
(Path(sys.argv[1])/"Cargo.toml").write_text(f"""[package]
name = "driver"
version = "0.0.0"
edition = "2024"
[[bin]]
name = "driver"
path = "driver.rs"
[profile.release]{profile}
[dependencies]{deps}""")
PY
cargo build --release --manifest-path "$work/Cargo.toml"
export PATH="$work/target/release:$PWD/target/release:$PATH"
```

In a fresh working directory, supply `batch.bin` and `records.bin` as above. For the merge, first prove a separate batch with the same inner and leaf commands and name its outputs `sibling.proof` and `sibling.claims`. Only process trusted local requests. The 12 GiB budget is an example.

```sh
export LEANVM_THREADS=13
PAPER_AVAILABLE_BYTES=12884901888 driver inner prove batch.bin batch.inner
driver mldsa leaf left 1 records.bin batch.inner
driver mldsa merge parent 1 left sibling
LEANVM_THREADS=1 driver inner verify records.bin batch.inner
LEANVM_THREADS=1 driver mldsa verify left left
LEANVM_THREADS=1 driver mldsa verify parent parent
```

### Prepared merges

Run each example from the workspace root. Each invocation loads two cached leaves or prepares them in a child process. It warms up once, times one merge and verifies the proof on the host. The merge clock excludes input preparation, compilation and file I/O.

```sh
cargo leanvm-bench recursion --n 2 --mldsa-per-leaf 1024 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 1 --threads 13 --cooldown 0
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 1 --log-inv-rate 1 --repeat 1 --threads 13 --cooldown 0
cargo leanvm-bench recursion --n 2 --sphincs-per-leaf 500 --leaf-log-inv-rate 1 --log-inv-rate 1 --xmss-per-leaf 0 --repeat 1 --threads 13 --cooldown 0
```

For signer index `i`, `bench/src/mldsa.rs` seeds StdRng with `i`, draws the key seed and message, then signs deterministically. Indices continue across the two leaves. The stock signer cache uses a seed filled with byte 10 and the first eight bytes replaced by the little-endian index for XMSS. SPHINCS uses StdRng seeded with `0x5F1A_C500 ^ i`. See `crates/aggregation/src/signers_cache.rs` for the message and leaf index schedules.

## Results

The paper reports ten rounds on a shared Apple M4 Max (36 GiB, 14 logical CPUs, macOS 27.3.1, Rust 1.97.1). We used the CPU with 13 prover threads and one verifier thread, leanVM protocol 11, the 128-bit ROM configuration per proof and rate 1/2 for leaves and merges. Each round used fresh, independent ML-DSA-44 batches with distinct keys, random 32-byte messages and empty context. We checked the signatures before proving and verified the proofs separately.

Before each launch we required at least 16 GiB available (free, inactive and speculative pages), no monitored builds and at most 100% CPU outside the harness process tree on average over five seconds. We averaged 11 readings half a second apart. One logical CPU accounts for 100%. Across 1,790 launches including preparation, one-minute load ranged from 0.723 to 12.465. The minimum available memory was 16.024 GiB.

Resident times cover a request through file reads and synchronized writes (`fsync`). They exclude setup and one warm-up per server. Cold proving and fresh-process verification include startup and I/O from launch to exit. The verifier call starts after guest startup and after loading and decoding the proof and claims. Proving times exclude launch waits, input validation and proof verification. We formed totals and ratios within rounds, then rounded medians and ranges to nearest. Stage medians need not sum to the median total.

### Four-leaf tree (Table 2)

Each of four disjoint leaves covers 1,024 signatures. We merged the leaves in pairs and then merged the two parents. The total covers all eleven stages. The last column divides the total by 4,096.

| Regime | Four inner proofs (ms) | Four leaves (ms) | Two parents (ms) | Root (ms) | Total (s) | ms/sig [range] |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Resident | 6,043.177 | 1,492.822 | 438.724 | 223.591 | 8.20 | 2.001 [1.992, 2.092] |
| Cold | 6,785.643 | 2,940.121 | 1,111.384 | 564.961 | 11.40 | 2.784 [2.774, 2.809] |

We verified each cold root in a fresh process on one thread.

| Root proof (KiB) | Verifier call (ms) [range] | Fresh process (ms) |
| ---: | ---: | ---: |
| 305.1 | 12.52 [12.219, 12.778] | 305.2 |

### Batch cost (Table 3(a))

`C(n)` charges one inner proof, one leaf and one full merge with a prepared sibling to the new batch of `n` signatures. It excludes sibling preparation and higher levels. The cost and its three stages are in ms per signature. We sampled peak resident set size (RSS) for each single process in a 4 ms loop. The three peaks follow the stage order. Resident processes can retain memory between requests.

| n | Regime | C(n) [range] | Inner | Leaf | Merge | s/batch | sig/s | Peak RSS (GiB) |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 | Resident | 3.290 [3.270, 3.325] | 1.799 | 0.858 | 0.633 | 0.84 | 304 | 2.388/4.776/4.778 |
| 512 | Resident | 2.540 [2.526, 2.556] | 1.636 | 0.514 | 0.389 | 1.30 | 394 | 2.360/4.787/4.792 |
| 1,024 | Resident | 2.139 [2.123, 2.185] | 1.564 | 0.363 | 0.213 | 2.19 | 467 | 4.659/4.785/4.794 |
| 256 | Cold | 6.019 [5.926, 6.120] | 2.013 | 2.135 | 1.871 | - | - | 1.180/1.430/1.168 |
| 512 | Cold | 3.978 [3.927, 4.025] | 1.758 | 1.189 | 1.026 | - | - | 2.374/1.933/1.210 |
| 1,024 | Cold | 2.907 [2.898, 2.969] | 1.650 | 0.714 | 0.546 | - | - | 4.529/2.254/1.467 |

### Merges and mixed leaves (Section 8.5)

For the [prepared merge](#prepared-merges) we supplied two fresh, verified 1,024-signature ML-DSA-44 leaves to the recursion command. Each round included one warm-up, one timed merge and a host check. The median merge proof occupied 303.0 KiB.

We timed three leaf requests on one warmed node and cycled through all six orders. Both ratios use the same pure 1,024-signature leaf as the denominator. The mixed request adds one leanXMSS and one leanSPHINCS claim to that leaf. The control uses an independent pure batch of the same size. The mixed request took longer in all ten pairs, but the ranges overlap.

| Leaf relative to pure | Median ratio | Range |
| --- | ---: | ---: |
| Mixed | 1.015 | [1.005, 1.034] |
| Pure control | 1.000 | [0.983, 1.014] |

### Experiments with code outside this branch

* Table 3(b) compares the release with a polynomial-domain port on fixed inputs.
* Section 8.4 uses a separate direct-execution guest.
* Section 8.2 uses a native-library client harness on a fixed batch and root.
* Section 8.4 reports standalone [Dovetail](https://github.com/a16z/dovetail) runs.

## Source revisions

The first four commits are in this branch's history. The last two of those add formal checks after the release measurements. The [multi-parameter guide](https://github.com/yhl125/leanVM/blob/feat/mldsa-gkr/docs/mldsa_gkr.md) gives Table 4. The measured multi-parameter commit is not on a public branch. The published sources have the same guest image and formal sources. The measurement harness is outside the published branch.

| Source | Commit | Tree |
| --- | --- | --- |
| Stock leanVM | `1dc254984ed1ec6e8256bced8fe210871df777e2` | `a3eb3fe2625f28b002c5b13b2fd9b6a59bef2d7d` |
| Release, protocol 11, ML-DSA-44 | `346c1d9b95d29aa259d1903c20bcfd36ee436b45` | `60159c0f1dc74877c029b63c564f0657cda47734` |
| Expanded audit | `5d48b3a5eb58691e2dafd641595be0615ce5c928` | `1c7a1ca2e682bc0bf20316c550847b08f06cfee6` |
| Lean inner prover, Theorem E | `d54b9b88ced23d0d08cb8200af4e600e61e64da2` | `2df7cc90dfe8cb2ddd185df5d53d889bc4923822` |
| Multi-parameter measurement | `5a0839e730da2bf5a4dde53326445dfb6480f29f` | `b2420512ec02435f0eb8b2313c8f599c1546cc5c` |
| Common Lean sources | `86e71d74d5cb73d38b2f7b32928029cf24d0000e` | `b25b0cbc6e960b32dd684d9347fa6eed25842a75` |
| Published multi-parameter sources | `2da69b4ba2199176b1c1d4579ca0e018eae8692d` | `4b1a6382a68145d7eaf5bcccd46bb34c0fffebfa` |
| a16z/dovetail | `2beef3690e0798bc84f8ffe6cf9a466db5a9bc8b` | `dbe303380ff8eb35cb7b57f4445f0d628d41173b` |

## Using the library

`mldsa_gkr::prove` takes one 3,764-byte array per signature, laid out as follows:
- the 1,312-byte public key;
- the 32-byte message;
- the 2,420-byte signature, whose first 32 bytes are its challenge prefix.

`mldsa_gkr::verify` takes the proof bytes and the ordered `Record` values. Each record holds the key, the message, the empty context and the challenge prefix.

Both functions take a memory budget in bytes. Set it to the memory the process can actually use. `mldsa_gkr::schedule::preflight(count)` checks the schedule and returns the padded shape. Call `check_prover_memory(available)` or `check_verifier_memory(available)` on that shape to check the corresponding budget. The benchmark CLI passes `usize::MAX` to the inner prover.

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

Run the comparison from the workspace root. The native tables need Python 3.12 or later and the workspace's rustfmt. The commands below use `python3.14` for both the tables and the guest.

The inputs in `crates/mldsa_gkr/tables` include the butterfly and pointwise netlists, `forward.json`, `schedule.json`, `row_templates.py`, `padding.hex`, `shapes.rs` and the export order in `wiring-order.txt`. The guest generator reads the checked-in wiring after the two Rust exports compare equal. It also reads the stock `guests/lean_ethereum.py` and the templates `reductions.py`, `gadgets.py`, `record.py` and `row_constraints.py` in `guests/mldsa_gkr`.

```sh
(
set -eu
mkdir -p target
out=$(mktemp -d "$PWD/target/mldsa.XXXXXX")
mkdir "$out/native" "$out/wiring"
python3.14 -EB crates/mldsa_gkr/tables/generate_rows.py "$out/native"
python3.14 -EB crates/mldsa_gkr/tables/generate_tables.py "$out/native"
for f in gates.rs schedule.rs templates.bin; do cmp "$out/native/$f" "crates/mldsa_gkr/generated/$f"; done
MLDSA_WIRING_DIR="$out/wiring" cargo test --release --locked -p mldsa_gkr export_guest_wiring -- --ignored
for f in word-incidence.txt bit-circuits.txt; do cmp "$out/wiring/$f" "guests/mldsa_gkr/generator/$f"; done
python3.14 -EB guests/mldsa_gkr/generator/generate.py --output "$out/leaf"
for f in leaf.py leaf_constants.py leaf_prelude.py selection.py; do cmp "$out/leaf/$f" "guests/mldsa_gkr/$f"; done
cmp "$out/leaf/leaf_profile.rs" crates/aggregation/src/leaf_profile.rs
)
```

Lake uses the checked-in tables and witnesses in `formal/Proofs/mldsa_gkr` and `formal/Proofs/inner_prover` as source inputs. The comparison above does not regenerate them. In the decoded `padding.hex`, the first 1,376 bytes give the public record in `MldsaGkr/Bridge/StatementTree/Dummy.lean`. The remaining 2,388 bytes give the signature tail in `InnerProver/Inputs/Types.lean`. The reference to `vectors/accepted.json[0]` in the dummy definition records external history. Lake needs no such file.

## Validation and estimates

### Validation counts

For the paper's release tests, count [release-verdicts.csv](../bench/paper-data/release-verdicts.csv) from the workspace root.

```sh
awk -F, 'NR>1 {a[$1,$4,$5]++; if($3!=$5 || ($6!="" && $6!=$5)) bad++} END {for(k in a) print k,a[k]; print "differences",bad+0}' SUBSEP="/" bench/paper-data/release-verdicts.csv
```

* `boundary-records` uses the 2,074 in-domain acceptances shuffled with seed 763, in batches of 1,024, 1,024 and 26 with release padding. Rows identify batch membership and position. The two verdicts come from `mldsa_gkr::verify` and aggregate verification of the leaf after `aggregate_mldsa`.
* `boundary-rejects` takes the first sample of each rejection class at position 512 of an otherwise valid 1,024-record batch. Two length errors stopped at input conversion and five cases at `mldsa_gkr::prove`. None reached a verifier.
* `differential` pairs `mldsa_gkr::verify` and `mldsa-replay` on one honest proof and 2,500 one-bit changes per size (16, 26, 256 and 1,024). Both accepted four and rejected 10,000. Reasons come from the native reader.

The [conformance results](../bench/paper-data/conformance.csv) give the expected verdict and the verdicts of the compiled Lean FIPS verifier, Python reference, dilithium-py, libcrux and RustCrypto. They agree on all 16,561 records, including 14,488 in the domain. [Coverage](../bench/paper-data/coverage.json) identifies the builds and test inputs. The [earlier verdicts](../bench/paper-data/verdicts.csv) come from separate builds. Exclude them from the release counts. The branch's `cargo test --release --locked -p mldsa_gkr --test inner checked_inner_regression` runs a fixture subset.

### Checking the Security128 axiom dependencies

The `mldsa_gkr` formal check lists 30 declarations. The paper's separate `Security128` run covers 260 declarations in all. [`security128-axioms.lean`](../bench/paper-data/security128-axioms.lean) lists the same 30 first, then 230 more in the `MldsaGkr.Security128` namespace. In [`audits.json`](../bench/paper-data/audits.json), `gate` identifies the first 30 and `additional` identifies all 260.

Start at the workspace root with Lean 4.36.0. On a fresh checkout, generate the guest data and populate the Mathlib cache. If you already ran the [formal check](#formal-model), skip the first block.

```bash
cargo run --release --locked --manifest-path formal/Proofs/lean_vm/scripts/guest-export/Cargo.toml -- formal/Proofs/lean_vm
(cd formal/Proofs/mldsa_gkr && lake exe cache get)
```

Build the two imports, print the axioms and compare the output with [`security128-axioms.txt`](../bench/paper-data/security128-axioms.txt). A match produces no diff.

```bash
cd formal/Proofs/mldsa_gkr
lake build MldsaGkr.Security128 MldsaGkr.Contraction
data=../../../bench/paper-data
lake env lean -DwarningAsError=true "$data/security128-axioms.lean" > .lake/security128.out
diff -u "$data/security128-axioms.txt" .lake/security128.out
```

### Lean inner prover

[Theorem E](../formal/Proofs/inner_prover/InnerProver/Stack/All.lean) concerns the Lean inner prover and verifier. Fix an ordered batch of 1 to 2^24 FIPS 204-valid ML-DSA-44 signatures on 32-byte messages with empty context. In each record, each of the 16 matrix streams must yield 256 accepted coefficients within 336 three-byte candidates. All 39 challenge placements must finish within 264 index bytes after the eight sign bytes. The matrix and challenge sampler caps are separate conditions.

* `stack_complete` shows that `buildStack` returns a stack satisfying `Good` for the digest of the ordered records. The generator supplies its own checked padding.
* `complete_B` gives the [joint bound](../formal/Proofs/inner_prover/InnerProver/Rpm/All.lean) for the fixed batch. The prover and verifier share one random permutation sampled after fixing the input, for the transcript and commitments. FIPS SHAKE, stack generation and the statement digest stay concrete. The verifier recomputes the seed and reads the proof. A missing proof counts as failure.

Write p = max(4, ⌈log₂ n⌉), L for the number of generated levels, f = 2^24 and Q = 2^160. Every path uses at most Q permutation calls. With Δ = Q²/2^576 + Q²/2^508, T₂ = L(1 − 2^−17)^f and T₃ = (37p + 114)/2^192, search exhaustion has probability at most T₂ + Δ < 2^−179. Finishing the searches with a zero monitored coordinate has probability at most T₃ + Δ < 2^−115. Either event withholds the proof, with exhaustion first. All other failures together have probability zero. Acceptance has probability at least 1 − (T₂ + T₃ + Δ).

The Rust prover at the release revision identified [above](#source-revisions) produced byte-identical proofs in tests on just four batches of sizes 1, 15, 16 and 17. Both readers accepted both streams. The theorem gives no general Rust equivalence, host resource guarantee or recursion result.

From the repository root, generate the guest data once as in the [preceding instructions](#checking-the-security128-axiom-dependencies). Use Lean 4.36.0. Run `(cd formal && bash check-all.sh inner_prover)` for the package’s formal check, also included in the default and `lean` runs. To compare its 17 axiom reports separately, run the following commands. The final comparison should print nothing.

```bash
cd formal/Proofs/inner_prover
lake exe cache get
lake build InnerProver.Stack.All
data=../../../bench/paper-data
lake env lean -DwarningAsError=true "$data/inner-prover-axioms.lean" > .lake/inner-prover.out
diff -u "$data/inner-prover-axioms.txt" .lake/inner-prover.out
```

### Estimates

Run `python3 -IB bench/paper-data/estimates.py` from the repository root for the base-revision verifier estimates in Section 8.4. The [two schedules](../bench/paper-data/estimates.json) give counts, selected kernel maxima, subtotals and exclusions for Zhang and Zhang at 1,024 signatures and Dovetail at 1,024 distinct keys. The script divides each unrounded sum by the execution cap before rounding. These models give neither proving times nor lower bounds.

Run `python3 -IB bench/paper-data/unforgeability-costs.py` for the [conditional single-leaf cost schedule](../bench/paper-data/unforgeability-costs.json) in Appendix B. It checks the arithmetic and leaves the Leaf hypotheses as assumptions.
