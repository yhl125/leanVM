def domains(layout):
    stem = f'dsa{layout["set_id"]}/'
    tags = [stem+s for s in ("leaf/r","leaf/p","node/v1","stmt/v1","inner/e192/plain-whir/v1","lane/v1")]
    assert tags[:2] == layout["tags"]
    return tuple(s.encode().ljust(n, b"\0") for s,n in zip(tags,(12,12,16,16,32,16)))
