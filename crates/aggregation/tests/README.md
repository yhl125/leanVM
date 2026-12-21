# Checked aggregation regressions

Run `cargo test --release --locked -p aggregation --test common -- --test-threads=1`
for the common image, including mixed children, direct batches, projections,
claim encodings and invalid inputs. See the [records](../../mldsa_gkr/tests/fixtures/README.md)
for the test data.

Run `cargo test --release --locked -p aggregation --test regression -- --test-threads=1`
for stock aggregation and canonical claim encoding.
