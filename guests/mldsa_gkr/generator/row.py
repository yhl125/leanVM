"""Lower the product trees and row-constraint sumcheck."""
from schedule import RHO
from family import at
from wiring import eq_points, prod

LEAF_NAMES = ("MATRIX_SAMPLING", "CHALLENGE_SAMPLING", "HINT_DECODING", "SAMPLER_OUTPUT", "SAMPLE_INDICES", "ROUNDING")
ROW_LOGS = (10, 10, 13, 9, 14, 7, 0)

def verifier(p, s):
    names = ["alpha", "beta", *(f"tau{i}" for i in range(14 + p))]
    for name, rho in zip(LEAF_NAMES, RHO):
        names.extend(f"pt_{name}_{i}" for i in range(rho + p))
    names.extend([*(f"v_{name}" for name in LEAF_NAMES), "retained"])
    meta = {name: i for i, name in enumerate(names)}
    lines = ["def gkr_product(stream, draws, meta):", f"    roots = stream * GEN ** {s.roots}",
             "    assert roots[1] * roots[GEN] * roots[GEN ** 2] == roots[GEN ** 3] * roots[GEN ** 4] * roots[GEN ** 5]",
             f"    {at('meta',meta['beta'])} = {at('draws',s.beta)}"]
    for j,(name,rho,(msg,ch)) in enumerate(zip(LEAF_NAMES,RHO,s.trees)):
        lines += [f"    point = meta * GEN ** {meta['pt_'+name+'_0']}",
                  f"    {at('meta',meta['v_'+name])} = gkr_product_tree(stream * GEN ** {msg}, draws * GEN ** {ch}, {at('roots',j)}, point, {rho+p})"]
    lines += ["    return", "", "def gkr_row(stream, draws, meta):", f"    point = draws * GEN ** {s.row_r}",
              f"    tau = draws * GEN ** {s.row_tau}", f"    alpha = {at('tau',14+p)}",
              f"    columns = stream * GEN ** {s.columns}", "    sums = HeapBuf(9)", "    leaves = HeapBuf(6)",
              "    other_eval(alpha, point, columns, sums)", "    leaf_eval(meta, point, columns, leaves)",
              f"    rowpos = point * GEN ** 14", "    taupos = tau * GEN ** 14", "    weighted = 0"]
    for i,rho in enumerate(ROW_LOGS):
        pad = prod(at("point",j) for j in range(rho,14))
        lines.append(f"    weighted += ({pad}) * ({eq_points('point','tau',rho)}) * {at('sums',2+i)}")
    lines += [f"    weighted *= {eq_points('taupos','rowpos',p)}", "    value = 0", "    power = alpha ** 451"]
    for i,(name,rho) in enumerate(zip(LEAF_NAMES,RHO)):
        lines += [f"    pt = meta * GEN ** {meta['pt_'+name+'_0']}", f"    y = pt * GEN ** {rho}",
                  f"    value += power * {at('meta',meta['v_'+name])}",
                  f"    weighted += power * ({prod(at('point',j) for j in range(rho,14))}) * "
                  f"({eq_points('pt','point',rho)}) * ({eq_points('y','rowpos',p)}) * {at('leaves',i)}",
                  "    power *= alpha"]
    lines += [f"    msg = stream * GEN ** {s.row_round}", f"    for i in unroll(0, {14+p}):",
              "        q = msg * GEN ** (4 * i)", "        x = point[GEN ** i]",
              "        gkr = value + q[GEN] + q[GEN ** 2] + q[GEN ** 3]",
              "        value = q[1] + x * (gkr + x * (q[GEN] + x * (q[GEN ** 2] + x * q[GEN ** 3])))",
              "    assert value == weighted", "    return", ""]
    return "\n".join(lines), len(meta)
