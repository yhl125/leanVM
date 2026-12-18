# FIPS 204 regression records

`records.tsv` stores a name, expected verdict, witness refusal, public key, 32-byte message and signature. Byte strings use hexadecimal. The FIPS context is empty. The positive records exercise both response bounds (absolute value 130,993), zero low part, both high-bit wrap points, the modulus-minus-one decomposition corner, the hint weight limit and extreme public-key digits. The negative records exercise response bounds, hint encoding, the challenge and input lengths.

The records were selected from this project's deterministic FIPS 204 conformance corpus. Each expected verdict was recorded independently by a Python FIPS reference, its dilithium-py oracle, the executable Lean specification, libcrux and RustCrypto. These fixtures are project-authored test data.

The fixed padding record comes from the crate's table data and has the same independent acceptance record. Tests form padded batches by repeating these records. They do not change the signer or the acceptance predicate.
