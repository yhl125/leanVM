# Local codec fixtures

[D] Read golden.json as a map. Byte strings are lowercase hex with a 0x marker.
Keys starting with reject give the expected error name. See SPEC.md one level up.
These are internal examples, with no proof or signature verification implied.

* The numeric prefix selects the set. record and other are the two direct records
  in use. pad supplies the fixed padding record. key is the first key digest.
  single uses record, repeat uses record, other, record and reorder uses other,
  record, record. tree concatenates level digests left to right, leaves first and
  root last. node is the final parent preimage. init precedes the first permutation.
* Set, illustrative base log, position and r or p select a 16-byte label.
  cap uses LE64 and depth uses LE32. Logs 16, 17 and 18 are boundary probes.
  Use the generated base log per set for actual counts, positive with log plus
  depth at most 40. The 44 base stays 16.
* empty, one (44), all (87,44,65,44), equal (44 pair also under 65)
  and sort (opposing message and key orders) give canonical frames, slots,
  commitment preimages and lane hashes. All three lanes are always present.
* outer uses all. The suffix number v is the synthetic program log. Use ascending
  LE64 words from zero, one 80-byte stock slot filled with 01 then one with 02,
  and ascending deferred bytes from zero. For v = 2 use root 03 repeated 32 times
  and da as the final LeanDA preimage. For v = 3 LeanDA is absent. These short arrays
  exercise byte packing only and are not executable images.
* Negative cases use the first row for wrong key and signed lengths (one byte
  short), mixed direct tags 12 and 13, zero and maximum plus one, each stock list
  and a present zero LeanDA root. Frame cases use an all-zero triple, a first prefix
  byte of one, one byte missing or extra, a maximum LE64 count without a body,
  reversed 65 and 44, or repeated 44. pad.0 and pad.1 set the low bit of the
  respective zero limb in an otherwise zero slot.
