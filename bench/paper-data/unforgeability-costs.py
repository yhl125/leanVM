"""Reproduce the integer costs for one fixed, directly backed leaf.

Run with Python 3 and the companion JSON beside this file. The printed
work functions omit symbolic inputs as indicated by their names. Add
q+n to I_minus_q_n and g+lambda to D_read_minus_g_lambda. The quadratic
coefficient rounds (I(0,P) / P**2) up. The outer price at the maximum
stack log is max_fixed + per_query * Q. All counts are arithmetic bounds.
No timing or verification of the Leaf hypotheses is implied.
"""
import json
import math
from pathlib import Path

# MldsaGkr/Profile.lean, hints indexed by p - 4.
# Each tuple is (kappa, r, folds, agreement, queries, e, s).
HINTS = [
  [(14,1,6,23175,223,601,777448401065),
   (10,4,4,4096,56,257,274743656431),
   (6,7,4,720,32,309,96421776654),
   (2,10,4,112,22,153,29756406294)],
  [(15,1,6,46353,223,757,777460264620),
   (11,4,4,8194,56,385,274810789885),
   (7,7,4,1445,32,388,96803646571),
   (3,10,4,241,22,274,32140592218)],
  [(16,1,6,92711,224,953,777466196329),
   (12,4,4,16389,56,385,274844350463),
   (8,7,4,2895,32,430,96994017741),
   (4,10,4,498,23,323,33268673619)],
  [(17,1,6,185439,224,1201,777469162167),
   (13,4,4,32782,56,483,274861129215),
   (9,7,4,5795,32,451,97089063347),
   (5,10,4,1012,23,401,33818606307)],
  [(18,1,6,370917,224,1514,777470645082),
   (14,4,4,65572,56,608,274869518207),
   (10,7,4,11595,32,462,97136551275),
   (6,10,4,2040,23,453,34090246063),
   (2,13,4,318,17,444,10520478337)],
  [(19,1,6,741932,224,1907,777471386538),
   (15,4,4,131166,56,766,274873712607),
   (11,7,4,23195,32,467,97160286535),
   (7,10,4,4096,23,482,34225257466),
   (3,13,4,686,17,493,11363415354)],
  [(20,1,6,1484110,224,2400,777471757266),
   (16,4,4,262384,56,966,274875809783),
   (12,7,4,46401,32,518,97172151991),
   (8,10,4,8208,23,497,34292563839),
   (4,13,4,1419,18,507,11762252358)],
  [(21,1,6,2968848,225,3027,777471942630),
   (17,4,4,524895,56,1217,274876858365),
   (13,7,4,92840,32,653,97178084176),
   (9,10,4,16431,23,497,34326167535),
   (5,13,4,2883,18,501,11956682925)],
  [(22,1,6,5939267,225,3813,777472035311),
   (18,4,4,1050108,56,1534,274877382655),
   (14,7,4,185771,32,824,97181050133),
   (10,10,4,32877,23,497,34342957053),
   (6,13,4,5811,18,503,12052722081),
   (2,16,4,920,14,516,3719550786)],
  [(23,1,6,11882483,225,4800,777472081652),
   (19,4,4,2101020,56,1935,274877644799),
   (15,7,4,371758,32,1036,97182533077),
   (11,10,4,65808,23,575,34351348735),
   (7,13,4,11668,18,509,12100455821),
   (3,16,4,1981,14,515,4017574027)],
  [(24,1,6,23774990,226,6053,777472104823),
   (20,4,4,4204058,56,2439,274877775871),
   (16,7,4,744062,32,1306,97183274541),
   (12,10,4,131777,23,721,34355543807),
   (8,13,4,23380,18,508,12124252217),
   (4,16,4,4096,14,517,4158584202)],
  [(25,1,6,47575437,240,7644,777472116408),
   (21,4,4,8413142,61,3067,274877841407),
   (17,7,4,1489529,35,1656,97183645270),
   (13,10,4,263950,25,911,34357641151),
   (9,13,4,46811,19,515,12136132918),
   (5,16,4,8322,16,517,4227325788)],
  [(26,1,6,95214425,241,9630,777472122201),
   (22,4,4,16839358,61,3884,274877874175),
   (18,7,4,2982480,35,2083,97183830635),
   (14,10,4,528872,25,1150,34358689775),
   (10,13,4,93925,19,644,12142068909),
   (6,16,4,16774,16,518,4261280757),
   (2,19,4,2777,13,536,1315059792)],
  [(27,1,6,190590515,241,12156,777472125097),
   (23,4,4,33711230,61,4900,274877890559),
   (19,7,4,5974020,35,2649,97183923317),
   (15,10,4,1060216,25,1457,34359214075),
   (11,13,4,188631,19,828,12145035816),
   (7,16,4,33676,16,518,4278157183),
   (3,19,4,5954,13,535,1420426919)],
  [(28,1,6,381581926,242,15288,777472126545),
   (24,4,4,67503678,61,6169,274877898751),
   (20,7,4,11969230,35,3311,97183969658),
   (16,10,4,2127104,25,1873,34359476222),
   (12,13,4,379115,19,1054,12146518998),
   (8,16,4,67744,16,584,4286570479),
   (4,19,4,12288,13,535,1470281544)],
  [(29,1,6,764180429,243,19259,777472127269),
   (25,4,4,135219454,61,7826,274877902847),
   (21,7,4,23996193,35,4213,97183992828),
   (17,10,4,4269200,25,2341,34359607295),
   (13,13,4,763218,19,1363,12147260522),
   (9,16,4,136896,16,744,4290770941),
   (5,19,4,24946,13,535,1494585365)],
  [(30,1,6,1530947482,244,24311,777472127631),
   (26,4,4,270968062,61,9893,274877904895),
   (22,7,4,48131144,35,5297,97184004413),
   (18,10,4,8579248,25,2979,34359672831),
   (14,13,4,1535826,19,1655,12147631266),
   (10,16,4,278400,16,1024,4292869631),
   (6,19,4,50578,13,575,1506590260),
   (2,22,4,9431,12,584,464943848)],
  [(31,1,6,3068635956,246,30894,777472127812),
   (27,4,4,543262718,61,12484,274877905919),
   (23,7,4,96663956,35,6866,97184010206),
   (19,10,4,17270768,25,3856,34359705599),
   (15,13,4,3100624,19,2107,12147816634),
   (11,16,4,567840,16,1365,4293918591),
   (7,19,4,103872,13,722,1512556977),
   (3,22,4,31302,12,1997,502196753)],
  [(32,1,6,6153922152,248,39024,777472127903),
   (28,4,4,1090011134,61,15888,274877906431),
   (24,7,4,194126638,35,8426,97184013102),
   (20,10,4,34753008,25,4682,34359721983),
   (16,13,4,6302413,19,2897,12147909317),
   (12,16,4,1153344,16,1639,4294442975),
   (8,19,4,215850,13,964,1515531527),
   (4,22,4,120960,14,5577,519823025)],
  [(33,1,6,12350471376,250,49431,777472127948),
   (29,4,4,2188781566,61,20165,274877906687),
   (25,7,4,390790753,35,10904,97184014551),
   (21,10,4,70159344,25,5958,34359730175),
   (17,13,4,12851910,19,3862,12147955658),
   (13,16,4,2359168,16,2048,4294705143),
   (9,19,4,663358,14,4578,1517016614),
   (5,22,4,475928,15,12857,528415723)],
  [(34,1,6,24802171296,254,61788,777472127971),
   (30,4,4,4397232126,62,24967,274877906815),
   (26,7,4,788452552,35,14259,97184015275),
   (22,10,4,142606320,25,8192,34359734271),
   (18,13,4,26099642,19,4635,12147978829),
   (14,16,4,4893312,16,2731,4294836221),
   (10,19,4,2651750,16,14927,1517758613),
   (6,22,4,1888892,17,27482,532660094),
   (2,25,4,1533475,19,47294,164382474)]]


# MldsaGkr/Verifier/Data.lean, layer lengths in forward order.
BUTTERFLY = [128, 167, 227, 234, 236, 236, 194, 146, 74]
POINTWISE = [340, 2865, 1112, 759, 522, 364, 261, 190, 146, 116, 94, 87, 51]
RHOS = [13, 9, 7, 12, 6, 10]
ROW_READS = 604  # sum of columns minus views


def prefix(p):
    # r reads a scalar, d draws a challenge, c commits, w grinds, q queries.
    # Verifier/Schedule and ShapeFront, ShapeGkr, ShapeGadget. A commit
    # absorbs two values. FrontWork sets all prefix grinding bits to zero.
    ops = ["r"*4 + "c", "d"*(16+p) + "r", "d" + "r"*6]
    for rho in RHOS:
        ops.extend("rrd"*(j+1) for j in range(p+rho))
    ops += ["d"*(15+p), "rrrrd"*(14+p), "r"*(ROW_READS+11)]
    layer = "r"*47 + "d" + "rrd"*(p+4) + "rrrd"*11 + "rrrd"
    ops += ["d"*(p+7), "r"*25, "d"*6, "r", layer*12, "d", "rrd"*(p+13), "r"*64]
    for extra, gates in [(3, BUTTERFLY), (2, BUTTERFLY), (0, BUTTERFLY), (0, POINTWISE)]:
        k = p+10+extra
        ops += ["d"*(k+(gates[-1]-1).bit_length()), "r"]
        for i in reversed(range(len(gates))):
            if gates is BUTTERFLY and i == 3:
                ops.append("rrd"*10)
            else:
                ops += ["r"*47, "d", "rrd"*(k-4), "rrrd"*(gates[i]-1).bit_length(), "rrrd"]
        if gates is BUTTERFLY:
            ops.append("r"*8)
    ops += ["d"*(21+p), "rrd"*(22+p), "r"*64, "d"*32]
    return "".join(ops)


def duplex(ops):
    # Proof/Rom/PrefixCost.duplexCost. Query events leave the state intact.
    cost = pending = 0
    cached = False
    for op in ops.replace("c", "rr"):
        if op in "rw":
            if pending == 4:
                cost += 1
                pending = 0
            pending += 1
        if op == "d" and cached:
            cached = False
        elif op in "dw":
            cost += 1
            pending = 0
            cached = op == "w"
    return cost


def queries(p, levels):
    # Soundness/Queries.QV compares the full duplex and path count with
    # a second charge in quarters, using the root height for every opening.
    pre = prefix(p)
    ops = pre + "d"
    paths = quarters = 0
    for c, r, f, _, t, _, _ in levels:
        h = c+r
        draws = -(-t // (192//h))
        paths += t*(h+1)
        quarters += 6*f + 5 + 4*draws + 4*t*(p+12)
        ops += "rrd"*f
        if c <= 5:
            ops += "r"*(2**c) + "w" + "d"*draws + "q" + "rrd"*c
            quarters += 2**c + 6*c
        else:
            ops += "c" + "d"*c + "rw" + "d"*draws + "dq"
            quarters += 2 + 4*c + 1 + 4
    form = 2*2**p + paths + 1 + duplex(ops)
    proof = 1 + duplex(pre) + (4+quarters+4)//4
    return dict(form=form, proof=proof, v=max(form, proof), operations=len(ops),
                absorbs=ops.count("r")+2*ops.count("c")+ops.count("w"),
                draws=ops.count("d"), path_visits=paths)


def schedule(p, levels):
    P, psi, R, B = 2**p, 16+p, len(levels), 2**max(15, p+2)
    costs = queries(p, levels)
    L = 6*B+4+R
    J = 32*L
    Z = Y = lift = calls = lanes = newton = images = descent = naive = 0
    rows = []
    for i, (c, r, f, agreement, t, e, s) in enumerate(levels):
        h, k, a = c+r, 2**c, 2**f
        N, d = 2**h, k-1
        w, b = (a, 43) if i == 0 else (3*a, 3*a)
        A = -(-(N*(s+1+e*2**18)) // 2**40)
        if A != agreement:
            raise ValueError(f"p={p}, level {i}: threshold {A} differs from {agreement}")
        delta = A*A-N*d
        ell = N*(A-d)//delta
        rows.append(dict(kappa=c, r=r, f=f, A=A, t=t, e=e, s=s, h=h, k=k, a=a,
                         N=N, d=d, w=w, b=b, Delta=delta, johnson=ell))
        J += t*(8*b+32*h)
        Z += 2*N-1
        Y += (h+1)*(t+1)**2
        lift += f*ell
        calls += f
        lanes += 2*a-2
        newton += (2*a-2)*(4*math.comb(k, 2)+3*k*N+N)
        images += w*N
        descent += (f+1)*a*N*k
        # Separate comparison in extension-field multiplications only.
        naive += sum(4*2**j*N*k for j in range(f))

    # The optional full list is separate from agreement-set interpolation.
    root = rows[0]
    k, d, N, ell = (root[key] for key in ("k", "d", "N", "johnson"))
    m = 1+N*d//root["Delta"]
    M = m*root["A"]
    degree = (M-1)//d
    U = (degree+1)*M-d*degree*(degree+1)//2
    Dx = M+k*degree
    width = degree+1
    extra = root["a"] * (U**3 + (1+k*degree)*((Dx+1)*width**2+64**2*width**3)
                         + degree*N*k + ell**2*N + ell*k*root["kappa"]) + ell*2**psi
    shared = 1+P+J+L**2+Y+Z
    inner = shared+2**psi+images+descent
    return dict(p=p, P=P, psi=psi, B=B, R=R, **costs, L=L, J=J, Z=Z, Y=Y,
                S_lift=lift, decoder_calls=calls, lane_interpolations=lanes,
                newton_operations=newton, image_words=images, descent_term=descent,
                I_minus_q_n=inner, I_at_n_P_minus_q=inner+P,
                quadratic_coefficient=(inner+P+P**2-1)//P**2,
                D_read_minus_g_lambda=shared+2**30,
                replay_reads=1+2*L, statement_permutations=12*P,
                root_list=ell, multiplicity=m, M0=M, y_degree=degree, D_x=Dx,
                unknowns=U, equations=N*m*(m+1)//2, list_work=extra,
                naive_round_sum=naive, naive_algebra=2**(2*p+30),
                naive_index_minus_q=costs["v"]+2**(p+13), naive_output=P*(p+2),
                levels=rows)


def report():
    rows = [schedule(p, levels) for p, levels in enumerate(HINTS, 4)]
    maxima = {key: max(row[key] for row in rows) for key in rows[0] if key != "levels"}
    mu = 30
    outer = dict(stack_log_max=mu, base=2**35, shift=21, per_query=2**18,
                 max_fixed=2**35+mu*2**(mu+21), program_limbs=2**20)
    return dict(outer=outer, maxima=maxima, schedules=rows)


if __name__ == "__main__":
    output = json.dumps(report(), indent=2) + "\n"
    print(output, end="")
    if output.encode() != Path(__file__).with_suffix(".json").read_bytes():
        raise SystemExit("Computed costs differ from the companion table.")
