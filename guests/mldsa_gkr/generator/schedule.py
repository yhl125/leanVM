"""Scalar and challenge positions in the ML-DSA inner transcript."""
from dataclasses import dataclass
from itertools import groupby

from tables import circuits

RHO = (13, 9, 7, 12, 6, 10)


@dataclass
class Layer:
    depth: int
    width: int
    product: int
    embed: int
    pack: int
    local: int
    triple: int
    beta: int


class ScalarSchedule:
    def __init__(self, p, profile, layout=None, widths_by_family=None):
        layout = layout or {}
        base = layout.get("base", 16)
        row_log = layout.get("row_log_max", 14)
        steps = p + layout.get("keccak", {}).get("slots", 128).bit_length() - 1
        self.p = p
        self.cursor = self.count = self.pending = 0
        self.pre = self.events = []
        self.send(6)
        self.out_of_domain = self.draw(base+p)
        self.out_of_domain_value = self.send(1)
        self.beta = self.draw(1)
        self.roots = self.send(6)
        self.trees = []
        for rho in layout.get("product_logs", RHO):
            self.trees.append((self.cursor, self.count))
            for j in range(rho+p):
                self.rounds(j+1, 2)
        self.row_tau = self.draw(row_log+1+p)
        self.row_round, self.row_r = self.rounds(row_log+p, 4)
        self.columns = self.send(layout.get("row_openings", 615))
        self.inst = self.draw(steps)
        self.out = self.cursor
        self.cursor += 25 + 1 + 12*(47+2*(steps-3)+33+3) + 2*(steps+6) + 64
        self.keccak_end = self.cursor
        self.pending = 4  # the last four slices feed the first lattice challenge
        self.families = []
        for family, log_n in enumerate(p+k for k in layout.get("family_logs", (13,12,10,10))):
            self.events = []
            if widths_by_family:
                widths = widths_by_family["pointwise" if family == 3 else "butterfly"]
            else:
                widths = [len(layer) for layer in circuits()[int(family == 3)]["layers"]]
            bits = log_n + (widths[-1]-1).bit_length()
            start = self.draw(bits)
            terminal = self.send(1)
            layers = []
            for depth, width in reversed(list(enumerate(widths, 1))):
                if family < 3 and depth == 4:
                    slot = self.rounds(10, 2)
                    layers.append(slot)
                else:
                    product = self.send(47)
                    embed = self.draw()
                    _, pack = self.rounds(log_n-4, 2)
                    _, local = self.rounds((width-1).bit_length(), 3)
                    triple = self.send(3)
                    beta = self.draw()
                    layers.append(Layer(depth,width,product,embed,pack,local,triple,beta))
            split = self.send(8) if family < 3 else None
            self.families.append((log_n, start, terminal, layers, split, self.events))
        self.post = self.events = []
        self.lin_tau = self.draw(21+p)
        self.lin_round, self.lin_r = self.rounds(base+6+p, 2)
        self.slices_a = self.send(64)
        self.map_a = self.draw(16)
        self.map_b = self.draw(16)
        self.lam = self.draw()
        self.whir = self.cursor
        self.prefix = self.events
        self.length = self.whir + sum(
            2 * folds + 1 + ((1 << cols) + 2 * cols if level == len(profile) - 1 else 3)
            for level, (cols, _, folds, _, *_) in enumerate(profile)
        )

    def rounds(self, count, words):
        first = self.cursor, self.count
        for _ in range(count):
            self.send(words)
            self.draw()
        return first

    def send(self, n):
        start = self.cursor
        self.pending += n
        self.cursor += n
        return start

    def draw(self, n=1):
        first = self.count
        for _ in range(n):
            self.events.append((self.pending, self.cursor - self.pending, self.count))
            self.count += 1
            self.pending = 0
        return first

    def phases(self):
        ring = self.map_a - self.lin_tau
        return [self.pre[:self.row_tau], self.pre[self.row_tau:self.inst], self.pre[self.inst:],
                *(f[-1] for f in self.families), self.post[:ring], self.post[ring:]]


def runs(events):
    for words, group in groupby(events, key=lambda e: e[0]):
        group = list(group)
        _, start, at = group[0]
        for j, (_, offset, draw) in enumerate(group):
            assert (offset, draw) == (start + j * words, at + j)
        yield words, start, at, len(group)


class Descriptors:
    """Intern columns of g-power literals. Only the selected row is written."""
    def __init__(self, profiles):
        self.rows = [ScalarSchedule(i+4, profile) for i, profile in enumerate(profiles)]
        self.columns = {}

    def __call__(self, key):
        return self.column(tuple(getattr(s, key) if isinstance(key, str) else key(s) for s in self.rows))

    def column(self, values):
        assert len(values) == len(self.rows)
        if len(set(values)) == 1:
            return f"GEN ** {values[0]}"
        for col, i in self.columns.items():
            delta = values[0] - col[0]
            if delta > 0 and all(x-y == delta for x,y in zip(values,col)):
                return f"(cfg[GEN ** {i}] * GEN ** {delta})"
        index = self.columns.setdefault(values, len(self.columns))
        return f"cfg[GEN ** {index}]"

    def load(self):
        width = len(self.columns)
        values = [v for row in zip(*self.columns) for v in row]
        return f"""mldsa_DESCRIPTOR = {values}
mldsa_STREAM = {[s.length for s in self.rows]}
mldsa_DRAWS = {[s.count for s in self.rows]}
""", f"""
def mldsa_load(i: Const, pg, padded):
    assert pg == GEN ** (i + 4)
    assert padded == GEN ** (2 ** (i + 4))
    stream = HeapBuf(GEN ** mldsa_STREAM[i])
    draws = HeapBuf(GEN ** mldsa_DRAWS[i])
    cfg = HeapBuf({width})
    hint_witness(stream[0:mldsa_STREAM[i]], "inner_stream")
    for j in unroll(0, {width}):
        cfg[GEN ** j] = GEN ** mldsa_DESCRIPTOR[i * {width} + j]
    return stream, draws, cfg, const(i + 4)
"""

    def function(self, name, phase):
        body = [f"def {name}(sp, stream, draws, cfg):"]
        rows = [runs(s.phases()[phase]) for s in self.rows]
        for events in zip(*rows, strict=True):
            widths, starts, offsets, lengths = zip(*events)
            assert len(set(widths)) == 1
            words = widths[0]
            blocks = max(0, (words - 1) // 4)
            body.append(f"    sp = inner_draws(sp, stream * {self.column(starts)}, draws * {self.column(offsets)}, "
                        f"{self.column(lengths)}, {blocks}, {words-4*blocks}, {words})")
        return "\n".join(body + ["    return sp\n"])
