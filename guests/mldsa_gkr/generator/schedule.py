"""Scalar and challenge positions in the ML-DSA inner transcript."""
from dataclasses import dataclass
from itertools import groupby

from tables import circuits

RHO = (13, 9, 7, 12, 6, 10)


def grind(degree):
    return max(0, (degree - 1).bit_length() - 3)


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
    def __init__(self, p, profile):
        self.cursor = self.count = self.pending = 0
        self.pre = self.events = []
        self.send(6)
        self.out_of_domain = self.draw(16+p, 15)
        self.out_of_domain_value = self.send(1)
        self.beta = self.draw(1, grind((1 << p)*5720))
        self.roots = self.send(6)
        self.trees = []
        for rho in RHO:
            self.trees.append((self.cursor, self.count))
            for j in range(rho+p):
                self.rounds(j+1, 2)
        self.row_tau = self.draw(15+p, grind(14+p+451+5))
        self.row_round, self.row_r = self.rounds(14+p, 4)
        self.columns = self.send(615)
        self.inst = self.draw(p+7, grind(p+7))
        self.out = self.cursor
        self.cursor += 25 + 1 + 12*(47+1+2*(p+4)+33+3) + 2*(6+4+6) + 1+64
        self.keccak_end = self.cursor
        self.families = []
        for family, log_n in enumerate(p+k for k in (13,12,10,10)):
            self.events = []
            net = circuits()[int(family == 3)]
            widths = [len(layer) for layer in net["layers"]]
            bits = log_n + (widths[-1]-1).bit_length()
            start = self.draw(bits, grind(bits))
            terminal = self.send(1)
            layers = []
            for depth, width in reversed(list(enumerate(widths, 1))):
                if family < 3 and depth == 4:
                    slot = self.rounds(10, 2)
                    layers.append(slot)
                else:
                    product = self.send(47)
                    embed = self.draw(1, 3)
                    _, pack = self.rounds(log_n-4, 2)
                    _, local = self.rounds((width-1).bit_length(), 3)
                    triple = self.send(3)
                    beta = self.draw()
                    layers.append(Layer(depth,width,product,embed,pack,local,triple,beta))
            split = self.send(8) if family < 3 else None
            self.families.append((log_n, start, terminal, layers, split, self.events))
        self.post = self.events = []
        self.lin_tau = self.draw(21+p, grind(20+p+684))
        self.lin_round, self.lin_r = self.rounds(22+p, 2)
        self.slices_a = self.send(64)
        self.map_a = self.draw(16, 13)
        self.map_b = self.draw(16, 13)
        self.lam = self.draw()
        self.whir = self.cursor
        self.prefix = self.events
        self.length = self.whir + sum(
            6 * folds + 1 + ((1 << cols) + 2 * cols if level == len(profile) - 1 else 4)
            for level, (cols, _, folds, _, _, _) in enumerate(profile)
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

    def draw(self, n=1, bits=0):
        first = self.count
        for i in range(n):
            b = bits if i == 0 else 0
            self.events.append((self.pending, b, self.cursor - self.pending, self.count))
            self.cursor += int(b != 0)
            self.count += 1
            self.pending = 0
        return first

    def function(self, name, events):
        caps = "f0, capacity_b, f2, f3, f4"
        body = [f"def {name}({caps}, stream, draws, tabs):"]
        for (words, bits), group in groupby(events, key=lambda e: e[:2]):
            group = list(group)
            _, _, start, at = group[0]
            blocks = max(0, (words - 1) // 4)
            body.append(f"    {caps} = inner_draws({caps}, stream * GEN ** {start}, "
                        f"draws * GEN ** {at}, tabs, GEN ** {len(group)}, {words}, {bits}, "
                        f"{blocks}, {words-4*blocks}, {words+int(bits != 0)})")
        return "\n".join(body + [f"    return {caps}\n"])
