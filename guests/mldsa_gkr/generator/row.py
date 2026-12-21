"""Lower the product trees and row-constraint sumcheck."""
from schedule import RHO
from family import at
from wiring import eq_points, prod

ROW_LOGS = (10, 10, 13, 9, 14, 7, 0)


def verifier(g, logs=ROW_LOGS, factors=RHO, constraints=451):
    height = max(logs)
    lines = ["def gkr_product(stream, draws, meta, pg, cfg):", f"    roots = stream * {g('roots')}",
             "    assert roots[1] * roots[GEN] * roots[GEN ** 2] == roots[GEN ** 3] * roots[GEN ** 4] * roots[GEN ** 5]",
             f"    meta[GEN] = draws[{g('beta')}]",
             "    point = meta * GEN ** 16 * pg", f"    vals = point * GEN ** {sum(factors)} * pg ** 6"]
    for j, rho in enumerate(factors):
        msg = g(lambda s: s.trees[j][0])
        ch = g(lambda s: s.trees[j][1])
        size = g(lambda s: (s.p+rho)*(s.p+rho+1)//2)
        lines += [f"    v = gkr_product_tree(stream * {msg}, draws * {ch}, {at('roots',j)}, point, pg * GEN ** {rho}, {size})",
                  f"    {at('vals',j)} = v", f"    point *= pg * GEN ** {rho}"]
    lines += ["    return", "", "def gkr_row(stream, draws, meta, pg, cfg):", f"    end = pg * GEN ** {height}",
              "    chain = HeapBuf(end * GEN)", f"    point = draws * {g('row_r')}",
              f"    tau = draws * {g('row_tau')}", f"    alpha = tau[pg * GEN ** {height}]",
              f"    columns = stream * {g('columns')}", "    sums = HeapBuf(9)", "    leaves = HeapBuf(6)",
              "    other_eval(alpha, point, columns, sums)", "    leaf_eval(meta, point, columns, leaves, pg)",
              f"    rowpos = point * GEN ** {height}", f"    taupos = tau * GEN ** {height}", "    weighted = 0"]
    for i,rho in enumerate(logs):
        pad = prod(at("point",j) for j in range(rho,height))
        lines.append(f"    weighted += ({pad}) * ({eq_points('point','tau',rho)}) * {at('sums',2+i)}")
    lines += ["    weighted *= mldsa_eq(taupos, rowpos, pg)", "    value = 0", f"    power = alpha ** {constraints}",
              "    pt = meta * GEN ** 16 * pg", f"    vals = pt * GEN ** {sum(factors)} * pg ** 6"]
    for i,rho in enumerate(factors):
        lines += [f"    y = pt * GEN ** {rho}", f"    value += power * {at('vals',i)}",
                  f"    weighted += power * ({prod(at('point',j) for j in range(rho,height))}) * "
                  f"({eq_points('pt','point',rho)}) * mldsa_eq(y, rowpos, pg) * {at('leaves',i)}",
                  "    power *= alpha", "    pt = y * pg"]
    lines += [f"    msg = stream * {g('row_round')}", "    chain[1] = value", "    for i in mul_range(1, end):",
              "        q = msg * i ** 4", "        x = point[i]",
              "        gkr = chain[i] + q[GEN] + q[GEN ** 2] + q[GEN ** 3]",
              "        chain[i * GEN] = q[1] + x * (gkr + x * (q[GEN] + x * (q[GEN ** 2] + x * q[GEN ** 3])))",
              "    assert chain[end] == weighted", "    return", ""]
    return "\n".join(lines)
