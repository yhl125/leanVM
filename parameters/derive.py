"""Closed FIPS 204 registry for 32-byte messages with empty context."""

from hashlib import sha256
import json
from pathlib import Path
from types import MappingProxyType
from typing import NamedTuple


class Tags(NamedTuple):
    """ASCII names before position suffix or zero padding."""

    real: str
    padding: str
    node: str
    header: str
    inner_iv: str
    lane: str


class Descriptor(NamedTuple):
    set_id: int
    q: int
    n: int
    d: int
    zeta: int
    k: int
    l: int
    eta: int
    tau: int
    lambda_bits: int
    gamma1: int
    gamma2: int
    hint_limit: int
    beta: int
    m: int
    z_bits: int
    w_bits: int
    pk_bytes: int
    sk_bytes: int
    sig_bytes: int
    challenge_bytes: int
    w1_bytes: int
    hint_offset: int
    endpoint_offset: int
    signed_bytes: int
    record_bytes: int
    record_cells: int
    tagged_leaf_cells: int
    scheme_byte: int
    tags: Tags


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate registry key")
    return obj


def _build(set_id, row):
    k, l, n = row["k"], row["l"], row["n"]
    unit = n // 8
    d, q = row["d"], row["q"]
    beta = row["eta"] * row["tau"]
    m = (q - 1) // (2 * row["gamma2"])
    z = (2 * row["gamma1"] - 1).bit_length()
    w = (m - 1).bit_length()
    pk = 32 + k * unit * ((q - 1).bit_length() - d)
    sk = 128 + unit * ((k + l) * (2 * row["eta"]).bit_length() + k * d)
    challenge = row["lambda_bits"] // 4
    hint = challenge + l * unit * z
    endpoint = hint + row["hint_limit"]
    sig = endpoint + k
    record = pk + 32 + challenge
    cells = record // 16

    # Local scheme bytes and proposed names. The legacy tree keeps its labels.
    scheme = {44: 0x12, 65: 0x13, 87: 0x14}[set_id]
    prefix = "mldsa/" if set_id == 44 else f"dsa{set_id}/"
    tags = Tags(f"{prefix}leaf/r", f"{prefix}leaf/p", f"{prefix}node/v1",
                f"{prefix}stmt/v1", f"{prefix}inner/e192/plain-whir/v1",
                f"{prefix}lane/v1")
    return Descriptor(set_id, **row, beta=beta, m=m, z_bits=z, w_bits=w,
                      pk_bytes=pk, sk_bytes=sk, sig_bytes=sig, challenge_bytes=challenge,
                      w1_bytes=k * unit * w, hint_offset=hint, endpoint_offset=endpoint,
                      signed_bytes=pk + 32 + sig, record_bytes=record, record_cells=cells,
                      tagged_leaf_cells=cells + 1, scheme_byte=scheme, tags=tags)


def load() -> MappingProxyType[int, Descriptor]:
    registry = json.loads(Path(__file__).with_name("sets.json").read_bytes(),
                          object_pairs_hook=_unique)
    # Bind the version, exact fields, integer types and values without a second table.
    canonical = json.dumps(registry, sort_keys=True, separators=(",", ":")).encode()
    if sha256(canonical).hexdigest() != "4677286716ebc7d60c5ec236dcf28463b3a95df7811338c415049530deec5460":
        raise ValueError("unexpected registry schema or FIPS parameters")
    return MappingProxyType({s: _build(s, registry["sets"][str(s)]) for s in (44, 65, 87)})


def derive(set_id: int) -> Descriptor:
    if type(set_id) is not int or set_id not in (44, 65, 87):
        raise ValueError("unknown ML-DSA parameter set")
    return load()[set_id]
