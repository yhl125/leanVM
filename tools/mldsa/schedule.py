"""Recompute the two base-17 schedules from the shared ladder and fixed budgets."""
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path
import re

CRATE = Path("crates/mldsa_gkr")


def read(path):
    return json.loads(path.read_bytes())


SEC = read(Path(__file__).with_name("budget.json"))
TABLE = read(CRATE / "tables/schedule.json")
STOCK = dict(enumerate(TABLE["profiles"], 20))
OUTER = 12770
PERMS = OUTER << 30
FIXED = SEC["outer_units"] + 2**19 + 99 + 2 + 3
E = 1 << 192
TARGET = 1 << 64  # Prices in units of 2^-192.
S, T = 1 << 40, 1 << 22
BF = [128, 167, 227, 234, 236, 236, 194, 146, 74]
pointwise = [340, 2865, 1112, 759, 522, 364, 261, 190, 146, 116, 94, 87, 51]
BASE_FAMILIES = [('butterfly8', 13, BF), ('butterfly4', 12, BF), ('butterfly1', 10, BF), ('pointwise', 10, pointwise)]


def cd(a, b):
    return (a + b - 1) // b


def ladder(mu, r):
    f = 6
    while mu > 5:
        mu -= f
        yield mu, r, f
        f = 4
        r += 3


def level_price(k, r, f, t, e, s, next_list):
    # Whir/Params/Cert.lean and Deployed.lean, with ceilings on the query numerator.
    assert k >= 1 and r >= 1 and k+r <= 64 and e > 0 and 1 <= t <= 256
    n, d = 1 << (k+r), (1 << k) - 1
    assert s == isqrt(d*S*S // n) > 0
    a = cd(((s+1)*T + e*S)*n, S*T)
    lo = cd((s*T + e*S)*n, S*T)
    assert d < lo <= a <= n and n*d < a*a
    m = max(3, cd((s+1)*T, 2*e*S))
    u = cd((2*m+1)*S, 2*s) - 1
    h = cd((2*m+1)**2*n, 12*d) - 1
    exc = (2*u-1)*h + (n-d-1)*u + (n-d)*(h+u+4*d*u*h)//(lo-d)
    size = n*(a-d)//(a*a-n*d)
    fold = 2*size + (1 << (f-1))*exc
    query = cd(E*(a-1)**t, n**t) + (t+1)*next_list
    return [a, size, fold, query, k*comb(next_list, 2)]


def base_front(p):
    depths = [p+i for i in (13, 9, 7, 12, 6, 10)]
    rows = {
        'product_beta': [5720 << p, 1],
        'product_normalized': [3, sum(comb(d, 2) for d in depths)],
        'product_y': [1, sum(depths)],
        'row_mix': [p+470, 1], 'row_round': [4, p+14],
        'keccak_instance': [p+7, 1], 'keccak_lanes_segment': [6, 1],
        'keccak_rmfe': [92, 12], 'keccak_pack_segment': [3, 12*(p+4)],
        'keccak_position': [3, 132], 'keccak_beta_gamma': [4, 12],
        'keccak_step': [2, p+7], 'keccak_slot': [2, 6],
        'linear_mix': [p+704, 1], 'linear_round': [2, p+22],
    }
    for key, offset, widths in BASE_FAMILIES:
        fixed = widths if key == 'pointwise' else widths[:3]+widths[4:]
        k = p + offset
        rows[key+'_start'] = [k+(widths[-1]-1).bit_length(), 1]
        rows[key+'_rmfe'] = [92, len(fixed)]
        rows[key+'_pack'] = [3, len(fixed)*(k-4)]
        rows[key+'_position'] = [3, sum((w-1).bit_length() for w in fixed)]
        rows[key+'_beta'] = [2, len(fixed)]
        if key != 'pointwise':
            rows[key+'_selector'] = [3, 10]
    return rows


def base_transcript(p, rows, levels):
    # Ordinary scalars exclude digests and nonces. Every challenge, even a cached one, counts once.
    pairs = rows['product_normalized'][1] + rows['product_y'][1]
    reads = 4+1+6+2*pairs + 4*(p+14)+615 + 25+1+2*(p+13)+64 + 4+24 + 2*(p+22)+64
    draws = p+16+1+pairs + p+15+p+14 + p+7+6+1+p+13 + p+21+p+22+33
    for key in ['butterfly8', 'butterfly4', 'butterfly1', 'pointwise', 'keccak']:
        layers = rows[key+'_rmfe'][1]
        norm = rows[key+('_pack_segment' if key == 'keccak' else '_pack')][1]
        norm += rows.get(key+'_selector', [0, 0])[1]
        local = rows[key+'_position'][1]
        reads += 50*layers + 2*norm + 3*local
        draws += 2*layers + norm + local + rows.get(key+'_start', [0])[0]
    paths = 0
    for k, r, f, t, *_ in levels:
        reads += 2*f
        draws += f + cd(t, 192//(k+r))
        paths += (k+r+1)*t
        if k > 5:
            reads += 1
            draws += k+1
        else:
            reads += (1 << k) + 2*k
            draws += k
    roots = len(levels)
    v = (2 << p) + 1 + draws + cd(reads+3*roots, 4) + paths
    return dict(scalars=reads, draws=draws, hashes=paths, front_bytes=24*reads+56*roots, V=v)


def level_charges(p, rows, levels):
    root = levels[0][7]
    return dict(root_off_domain=comb(root, 2)*(p+16), ring_maps_lambda=6*root,
                tail=2*levels[-1][0], front=sum(d*m for d, m in rows.values()),
                folds=sum(v[2]*v[8] for v in levels), queries=sum(cd(v[9], 1 << 17) for v in levels),
                next_off_domain=sum(v[10] for v in levels), lift=sum(v[2]*v[7] for v in levels))


def private_levels(mu):
    """WHIR bisection. Retain a failed last price explicitly if no count fits."""
    result = []
    following = 0
    for k, r, f in reversed(list(ladder(mu, 1))):
        s = isqrt((((1 << k)-1) << 80) // (1 << (k+r)))
        cap = 1 << (56 if f == 6 else 55)
        lo, hi = 1, 1 << 20
        while lo < hi:
            mid = (lo+hi)//2
            try:
                _, size, fold, _, _ = level_price(k,r,f,1,mid,s,following)
                fits = size <= 4096 and fold <= cap
            except AssertionError:
                fits = False
            if fits:
                hi = mid
            else:
                lo = mid + 1
        for t in range(1,256):
            A, size, fold, raw, _ = level_price(k,r,f,t,lo,s,following)
            if raw <= cap << 17:
                break
        assert 1 <= size <= 4096 and fold <= cap
        result.insert(0, [k,r,f,A,t,[lo,s]])
        following = size
    return result


def scale_front(x, p, assumed):
    # Frozen charge classes. Replace only their profile inputs.
    rows = base_front(p)
    depths = [p+d for d in x["rho_product"]]
    kh = p + x["keccak_log"]
    rows["product_beta"][0] = x["product_degree"] << p
    rows["product_normalized"][1] = sum(comb(d,2) for d in depths)
    rows["product_y"][1] = sum(depths)
    rows["row_mix"][0] = p + x["row_dim"] + assumed["row_constraints"] + len(depths)-1
    rows["row_round"][1] = p + x["row_dim"]
    rows["keccak_instance"][0] = rows["keccak_step"][1] = kh
    rows["keccak_pack_segment"][1] = 12*(kh-3)
    rows["linear_mix"][0] = p + x["linear_draw_dim"] + x["linear_items_minus1"]
    rows["linear_round"][1] = p + 6 + x["stack_base"]
    for (family, _, widths), h in zip(BASE_FAMILIES, x["family_logs"], strict=True):
        layers = len(widths) - (family != "pointwise")
        rows[family+"_start"][0] = p+h+(widths[-1]-1).bit_length()
        rows[family+"_pack"][1] = layers*(p+h-4)
    return rows


def make_levels(shape):
    out = []
    for k, r, f, agreement, t, (e, s) in reversed(shape):
        price = level_price(k, r, f, t, e, s, out[0][7] if out else 0)
        assert price[0] == agreement
        out.insert(0, [k, r, f, t, e, s, *price])
    return out


def costs(mu, front, ladder):
    charges = level_charges(mu-16, front, ladder)
    subtotal = sum(charges.values()) - charges["lift"]
    return dict(charges=charges, subtotal=subtotal, lift=charges["lift"],
                raw=subtotal-charges["queries"]+sum(v[9] for v in ladder),
                coefficient=subtotal+charges["lift"]+FIXED)


def peak_row(rows):
    best = max(rows, key=lambda r: r["coefficient"])
    c = best["coefficient"]
    return dict(maximum=c, peak_depth=best["p"], peak_n=best["n"], floor=192-(c-1).bit_length())


def guest(h, t):
    near = min(h, max(2, (t-1).bit_length()-5))
    cap = h - (h-near)//6*6
    path = h-cap
    return cap, 2 <= cap <= 8 and 6 <= path <= 30 and path % 6 == 0 and 192 % h <= 28 and t < 256


def bracket(k, r):
    n, d = 1 << (k+r), (1 << k)-1
    s = isqrt(d*S*S//n)
    # Cert.OK has two inclusive inequalities. All the brackets here are strict.
    assert s*s*n < d*S*S < (s+1)**2*n
    return s, (S-s-1)*T//S


def whir(mu, steps):
    """All local checks on each projected schedule, including failed witnesses."""
    assert [tuple(v[:3]) for v in steps] == list(ladder(mu, 1))
    rows = []
    failures = []
    for i, (k,r,f,t,e,s,a,size,fold,raw,off_domain) in enumerate(steps):
        n = 1 << (k+r)
        nxt = steps[i+1][7] if i+1 < len(steps) else 0
        assert [a,size,fold,raw,off_domain] == level_price(k,r,f,t,e,s,nxt)
        assert (k <= 5) == (i+1 == len(steps))
        assert 1 <= k and 1 <= k+r <= 63 and 1 <= t <= min(n,255)
        assert s == bracket(k,r)[0] and 0 < e <= bracket(k,r)[1] and a < 2**64
        assert 1 <= size <= 4096 and comb(size,2)*(k+f) <= 2**64
        leaf = (1 if i == 0 else 3) << f
        cap, window = guest(k+r, t)
        q = cd(raw, 2**17)
        b = 2**(55 if i else 56)
        qb = 2**64 if mu <= 30 else b
        checks = dict(fold=b-fold, query=qb-q, off_domain=2**29-off_domain, width=64-leaf,
                      height=steps[0][0]+steps[0][1]-k-r, list=4096-size,
                      chain=2**64-max(q, fold, off_domain))
        if not window:
            failures.append(f"L{i}.guest")
        failures.extend(f"L{i}.{j}" for j, v in checks.items() if v < 0)
        rows.append(dict(k=k,r=r,f=f,t=t,e=e,s=s,A=a,L=size,next=nxt,fold=fold,raw_query=raw,
                         query=q,off_domain=off_domain,tail=2*k if not nxt else 0,lift=f*size,
                         fold_cap=b,query_cap=qb,height=k+r,cap_depth=cap,window_ok=window,
                         draws=cd(t,192//(k+r)),leaf_words=leaf,margin=checks))
    if steps[0][2] != 6:
        failures.append("upstream.commit")
    if len(rows) > 9 or sum(v["f"] for v in rows[1:]) > 32:
        failures.append("rounds")
    return dict(mu=mu, levels=rows, failures=failures)


def batching(dim):
    # LeanVM.Guest.Batch.Bounded, strict child bound 17, four scalars per rate.
    return 2 + (4 + 17*4*cd(4+2*dim,4) + 4 + 6*dim + 1)//4


def fixed_fees():
    assert OUTER == 12770 and PERMS == OUTER*2**30
    assert OUTER*2**16 <= 2**64 and 2**128+PERMS <= 2**129
    assert 512*2**32 <= PERMS and SEC["outer_units"] <= 7*2**61
    images = [dict(dim=d, queries=batching(d), price=31+2*d) for d in range(35)]
    assert max(i["queries"] for i in images) == 361 <= 512
    assert max(i["price"] for i in images) == 99
    return dict(images=images, max_children=16, strict_bound=17, batch_cap=512, outer_queries=OUTER,
                per_log_perm_cap=PERMS, outer_hit_margin=2**64-OUTER*2**16,
                splice_perm_margin=PERMS-512*2**32, rpm_margin=2**129-2**128-PERMS,
                outer=SEC["outer_units"], outer_lift=2**19, splice=99, hits=2, transfers=3)


def transcript(x, p, front, ladder):
    """Scalar census with set-specific dimensions and both Soundness.Queries.QV arms."""
    q = base_transcript(p, front, ladder)
    # The base census takes the product and layer counts (including Keccak packs)
    # from the input front. Replace its remaining literal 44 dimensions.
    db, dr, dh = x["stack_base"]-16, x["row_dim"]-14, x["keccak_log"]-7
    columns = x["row_openings"]
    a = q["scalars"] + columns-615 + 4*dr+2*dh+2*db
    b = q["draws"] + 2*(db+dr+dh)+x["linear_draw_dim"]-20
    paths, roots = q["hashes"], len(ladder)
    v = (2 << p)+1+paths+b+cd(a+3*roots, 4)
    # Pending blocks before each squeeze. A grind caches the first query draw.
    extra = 1+1+(columns-1)//4+6+(12+3*8+13)*11+15+3+15
    seed = 1+b+extra+(1 << ladder[-1][0])//4
    form = (2 << p)+paths+seed
    opening = work = 0
    height = ladder[0][0]+ladder[0][1]
    for k,r,f,t,*_ in ladder:
        draws = cd(t,192//(k+r))
        opening += f+draws+k+(k > 5)
        work += 6*f+5+4*draws+4*t*(height+1)
        work += 7+4*k if k > 5 else (1 << k)+6*k
    pre = b-opening-1+extra
    proof = 1+pre+(4+work+4)//4
    qv = max(form, proof)
    # Ledger.record.1 may be any verified upper bound. Use the definition itself
    # for both new sets. Keep the older, looser census visible even when it fails.
    record = v if x["scheme_set"] == 44 else qv
    B = 1 << max(15,p+2)
    return dict(scalars=a, draws=b, stream=a+3*roots, paths=paths, seed=seed,
                prefix=pre, whir_cost=work, form=form, proof=proof, QV=qv,
                V_census=v, census_margin=B-1-v, record=record, B=B,
                prefix_bytes=24*a+56*roots, total_queries=sum(v[3] for v in ladder))


def make_budget(fronts):
    return {key:[192-(max(row[key][0] for row in fronts)-1).bit_length(),
                 max(row[key][1] for row in fronts)] for key in fronts[0]}


def budget_units(caps):
    return sum(n << (192-b) for b,n in caps.values())


def front_check(front, caps):
    assert front.keys() == caps.keys() == SEC["front_budget_44"].keys()
    delta, old = {}, []
    for key,(d,m) in front.items():
        b,limit = caps[key]
        delta[key] = [(1 << (192-b))-d,limit-m]
        b0,n0 = SEC["front_budget_44"][key]
        if d > 1 << (192-b0) or m > n0:
            old.append(key)
    # Front.uses splits two groups for key accounting only. Their price and
    # 128-bit margin apply to both parts together.
    assert front["product_y"][0] == 1 and front["pointwise_beta"][0] == 2
    joined = [1+front["row_mix"][0], 2+front["linear_mix"][0]]
    top = max(*joined, max(d for d,m in front.values()))
    assert all(min(pair) >= 0 for pair in delta.values()) and top <= 2**64
    return dict(uses=front, margin=delta, misses_44=old, joined=joined,
                group_margin=2**64-top, groups=sum(m for d,m in front.values())-2,
                charge=sum(d*m for d,m in front.values()))


LIMIT = 1 << 64
DEPTHS = range(4, 24)
FAMILIES = [name for name, _, _ in BASE_FAMILIES]


def front(x, widths, constraints, p):
    uses = scale_front(x,p,dict(row_constraints=constraints))
    for name, offset in zip(FAMILIES,x["family_logs"],strict=True):
        layers = widths["pointwise" if name=="pointwise" else "butterfly"]
        fixed = layers if name=="pointwise" else layers[:3]+layers[4:]
        uses[name+"_start"][0] = p+offset+(layers[-1]-1).bit_length()
        uses[name+"_position"][1] = sum((w-1).bit_length() for w in fixed)
        uses[name+"_rmfe"][1] = uses[name+"_beta"][1] = len(fixed)
        uses[name+"_pack"][1] = len(fixed)*(p+offset-4)
    return uses


def ordered_prices(x, widths, p, checked):
    # Front.groups consumes a single price for each of the two shared messages.
    u = checked["uses"]
    first,last = checked["joined"]
    prices = [u["product_beta"],u["product_normalized"],[1,u["product_y"][1]-1],[first,1],
              u["row_round"],*[v for k,v in u.items() if k.startswith("keccak_")],u["linear_round"]]
    for name,h in zip(FAMILIES,x["family_logs"],strict=True):
        prices.append(u[name+"_start"])
        for j,w in enumerate(widths["pointwise" if name=="pointwise" else "butterfly"]):
            if name!="pointwise" and j==3:
                prices.append(u[name+"_selector"])
            else:
                beta = last if name=="pointwise" and j==0 else 2
                prices.extend([[92,1],[3,p+h-4],[3,(w-1).bit_length()],[beta,1]])
    assert sum(m for d,m in prices)==checked["groups"]
    assert sum(d*m for d,m in prices)==checked["charge"]
    assert LIMIT-max(d for d,m in prices)==checked["group_margin"]
    return prices


def level(row, p, start, opening, subtotal):
    k,r,f,t,e,s,a,size,nxt = (row[key] for key in ("k","r","f","t","e","s","A","L","next"))
    h,cap = row["height"],row["cap_depth"]
    n,d = 1 << h, (1 << k)-1
    U = T
    low = cd((s*U+e*S)*n,S*U)
    m = max(3,cd((s+1)*U,2*e*S))
    u = cd((2*m+1)*S,2*s)-1
    b = cd((2*m+1)**2*n,12*d)-1
    exc_num = ((2*u-1)*b+(n-d-1)*u)*(low-d)+(n-d)*(b+u+4*d*u*b)
    exc = exc_num//(low-d)
    fold,q,raw,off = (row[key] for key in ("fold","query","raw_query","off_domain"))
    assert fold == 2*size+(1 << (f-1))*exc
    assert h-cap in range(6,31,6) and row["window_ok"]
    path,per = h-cap,192//h
    end = start+row["draws"]*per
    # For the rational chain comparisons, take the floor of unused numerator units.
    margin = dict(columns=k-1, column_limit=opening["max_columns"]-k, rate=r-1, folds=f-1,
        stop=(k-6 if nxt else 5-k), height_low=h-1, height_high=63-h, field_height=64-h,
        queries_low=t-1, queries_high=255-t, domain_queries=n-t, slack=e-1,
        slack_high=(S-s-1)*U//S-e, sqrt=s-1, witness=LIMIT-1-max(a,e,s),
        sqrt_low=d*S*S-s*s*n, sqrt_high=(s+1)**2*n-d*S*S,
        threshold_high=a*S*U-((s+1)*U+e*S)*n,
        threshold_low=(s*U+e*S)*n-(low-1)*S*U-1, threshold_positive=low-1,
        degree=low-d-1, threshold_order=a-low, threshold_domain=n-a, list_denominator=a*a-n*d-1,
        multiplicity=2*m*e*S-(s+1)*U, multiplicity_min=m-3,
        mu_high=2*(u+1)*s-(2*m+1)*S, h_high=12*d*(b+1)-(2*m+1)**2*n,
        exceptions=(exc+1)*(low-d)-exc_num-1, list_low=size-1,
        list_pairs=LIMIT-comb(size,2)*(k+f), chain_fold=LIMIT-fold,
        chain_simple=(LIMIT << 17)-raw+(t+1)*nxt, chain_mixed=(LIMIT << 17)-raw,
        chain_off_domain=LIMIT-off, rounded=(q << 17)-raw,
        levels_query=(LIMIT if p<=14 else row["fold_cap"])-q,
        subtotal=subtotal-max(fold,q,off,2), cap_low=cap-2, cap_high=8-cap,
        path_low=path-6, path_high=30-path, unused_bits=28-192%h,
        path_capacity=opening["path_capacity"]-2*path,
        query_windows=opening["query_windows"]-per*(1+path//6),
        positions=opening["position_capacity"]-end, packed=end-start-t)
    margin.update(row["margin"])
    return dict(columns=k, rate=r, folds=f, agreement=a, queries=t, slack=e, sqrt_lower=s,
                threshold_low=low, exceptions=exc, list_size=size, next_list=nxt,
                fold_price=fold, raw_query=raw, query_price=q, off_domain=off,
                fold_cap=row["fold_cap"], query_cap=row["query_cap"], height=h, cap_depth=cap,
                leaf_words=row["leaf_words"], draws=row["draws"], position=start, end=end, margin=margin)


def price(x, layout, rec, p, uses, budget):
    mu = x["stack_base"]+p
    shape = STOCK[mu] if mu<=30 else private_levels(mu)
    assert shape==STOCK[mu]
    ladder = make_levels(shape)
    schedule = whir(mu,ladder)
    assert not schedule["failures"], (x["scheme_set"],p,schedule)
    checked = front_check(uses,budget)
    ordered = ordered_prices(x,rec["layer_widths"],p,checked)
    cost = costs(mu,uses,ladder)
    tr = transcript(x,p,uses,ladder)
    # The base pending-block term fixes the count of ordinary pointwise layers at 13.
    extra = 11*(uses["pointwise_rmfe"][1]-13)
    for key in ("prefix","seed","form","proof","QV","record"):
        tr[key] += extra
    o = layout["opening"]
    levels = []
    cursors = [0]
    for r in schedule["levels"]:
        lv = level(r,p,cursors[-1],o,cost["subtotal"])
        levels.append(lv)
        cursors.append(lv["end"])
    roots = len(levels)
    folds = sum(v["folds"] for v in levels)
    last = levels[-1]["columns"]
    inst = x["keccak_log"]+p
    keccak_draws = 6+12*(2+inst-3+11)+1+inst+6
    opening_draws = folds+sum(v["draws"]+v["columns"] for v in levels)+roots-1
    guest = dict(depth=p,total_log=mu,folds=folds,residual=last,vanish=(mu-5)*(mu-4)//2,
        draws=[v["draws"] for v in levels],caps=[v["cap_depth"] for v in levels],cursors=cursors,
        whir_start=tr["stream"]-2*folds-4*(roots-1)-1-(1<<last)-2*last,
        stream_end=tr["stream"],guest_draw_end=tr["draws"]-keccak_draws-opening_draws)
    assert cursors[-1]==o["position_ends"][p-4]
    assert [l["folds"] for l in levels]==[b-a for a,b in zip(o["fold_offsets"],o["fold_offsets"][1:])][:roots]
    assert roots==1+cd(mu-11,4) and levels[0]["height"]==p+12
    assert cd(layout["words"]<<p,1<<levels[0]["columns"])==o["live_lanes"]
    B,v = tr["B"],tr["record"]
    c = cost["charges"]
    top = max(c["root_off_domain"],c["ring_maps_lambda"],LIMIT-checked["group_margin"],
              max(max(l["fold_price"],l["query_price"],l["off_domain"]) for l in levels))
    margin = dict(depth_min=p-4, stack=40-mu, tag=64-40-p, roots=9-roots, later_folds=32-(folds-6),
        residual_min=last-2, residual_max=5-last, vanish=630-guest["vanish"],
        root_off_domain=2**29-c["root_off_domain"], ring=2**15-c["ring_maps_lambda"],
        lift=62998-c["lift"], lift_bound=2**16-c["lift"], candidates=LIMIT-513*levels[0]["list_size"],
        front=checked["group_margin"], per_group=LIMIT-top, row_ok=cost["subtotal"]-top,
        record=v-tr["QV"], queries=B-max(OUTER,v,512)-1,
        inner_queries=B-1-v, outer_queries=B-1-OUTER, splice_queries=B-1-512,
        form=B-tr["form"]-90, proof=B-tr["proof"]-90, extraction=B-tr["QV"]-90,
        allowance=2**26-B, root_hits=LIMIT-v*roots, permutation=PERMS-4*v,
        census=tr["census_margin"], linear=2**66-cost["coefficient"])
    return dict(p=p, n=[1 if p==4 else 2**(p-1)+1,2**p], mu=mu, stock=mu<=30,
        lane_words=o["lane_words"]<<p, levels=levels, guest=guest,
        front=dict(uses=uses,margin=checked["margin"],joined=checked["joined"],
                   ordered=ordered,groups=checked["groups"]), verifier=tr, **cost, margin=margin)


def profile(name):
    path = CRATE/"generated"/name/"layout.json"
    m = read(path)
    o = m["opening"]
    rec = SEC["layouts"][name]
    assert m["set_id"]==int(name) and m["words"] > 0
    assert m["base"]==(m["words"]-1).bit_length()==17
    assert o["live_lanes"]+o["zero_lanes"]==64 and o["rate_selector"]==1
    counts = [f["take"]*f["count"] for f in m["factor_masks"]]
    x = dict(scheme_set=int(name),stack_base=m["base"],stack_words=m["words"],
        product_degree=max(sum(counts[:3]),sum(counts[3:])),rho_product=m["product_logs"],
        row_dim=m["row_log_max"],row_openings=m["row_openings"],family_logs=m["family_logs"],
        keccak_log=m["keccak"]["slots"].bit_length()-1,linear_draw_dim=m["draw_dimension"],
        linear_items_minus1=m["linear_items"]-1)
    uses = [front(x,rec["layer_widths"],rec["constraints"],p) for p in DEPTHS]
    budget = make_budget(uses)
    assert len(budget)==38
    rows = [price(x,m,rec,p,u,budget) for p,u in zip(DEPTHS,uses,strict=True)]
    peak = peak_row(rows)
    for r in rows:
        r["margin"]["worst"] = peak["maximum"]-r["coefficient"]
        assert (r["margin"]["worst"]==0)==(r["p"]==peak["peak_depth"])
    units = budget_units(budget)
    design = SEC["allocated_units"]-budget_units(SEC["front_budget_44"])+units
    fees = fixed_fees()
    images = fees.pop("images")
    margin = dict(zero_low=o["zero_lanes"],zero_high=31-o["zero_lanes"], design=LIMIT-design,
        batch=512-max(i["queries"] for i in images),splice=99-max(i["price"] for i in images),
        outer=7*2**61-fees["outer"],outer_hits=fees.pop("outer_hit_margin"),
        splice_calls=fees.pop("splice_perm_margin"),transfer=fees.pop("rpm_margin"),
        large_log=3*(2**128)**2-2**255, floor_low=peak["maximum"]-2**65-1,
        floor_high=2**66-peak["maximum"])
    params = {k:v for k,v in TABLE.items() if k.endswith(("_grind","_reduction"))}
    data = dict(set_id=int(name),layout_sha256=sha256(path.read_bytes()).hexdigest(),stack_base=m["base"],
        words=m["words"],field_bits=192,stock_max_log=30,**params,opening=o,
        constraints=rec["constraints"],layer_widths=rec["layer_widths"],product_degree=x["product_degree"],
        front_budget=budget,front_units=units,private_design_units=design,fees=fees,
        **peak,margin=margin,rows=rows)
    for row in rows:
        for check in [row["margin"],*(l["margin"] for l in row["levels"])]:
            assert min(check.values())>=0,(name,row["p"],check)
    assert min(margin.values())>=0,(name,margin)
    return data


def encode(data):
    text = json.dumps(data,indent=1)
    # Keep small integer vectors legible without a line per coordinate.
    return (re.sub(r"\[[\s\d,]+\]",lambda m: json.dumps(json.loads(m[0])),text)+"\n").encode()
