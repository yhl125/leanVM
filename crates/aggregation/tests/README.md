# Checked aggregation regressions

Run `cargo test --release --locked -p aggregation --test regression -- --test-threads=1` for the compact suite. It uses the independently labelled records in `crates/mldsa_gkr/tests/fixtures`, deterministic leanSPHINCS signatures and a one-leaf pruned leanXMSS test key. The latter exercises the aggregation API's test setup, with a pruned authentication path.

The suite checks ML-DSA and mixed leaves, an honest two-child merge, inherited claim projection, stock-only aggregation, strict sorting, unique claims, canonical encodings, the proof envelope and malformed children. The envelope has no transmitted version field. A version prefix is malformed input, and `PROTOCOL_VERSION` pins version 5. All malformed input construction is in test code.
