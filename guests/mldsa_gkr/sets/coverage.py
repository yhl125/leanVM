def declared_lane(tag: Const, domain: Const, table, declared, extra):
    lo, hi = claim_list_digest(table, declared)
    for i in mul_range(1, extra):
        dup = table * ((declared * i) ** CLAIM_CELLS)
        hint_witness(dup[0:CLAIM_CELLS], "dup_claims")
    for i in mul_range(1, declared * extra):
        entry = table * (i ** CLAIM_CELLS)
        assert entry[GEN ** 4] == 0
    a, b = lane_digest(tag, domain, declared, lo, hi)
    return a, b

def inherited_lane(tag: Const, domain: Const, table, region, base, limit, size):
    assert_gpow(size)
    lo, hi = child_claim_list_digest(table, region, base, limit, size)
    a, b = lane_digest(tag, domain, size, lo, hi)
    return a, b
