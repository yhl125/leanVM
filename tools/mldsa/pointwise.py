"""Rebuild the pointwise graph and emit its packed layers and arithmetic certificates."""
from collections import defaultdict
import json
from pathlib import Path

TABLES = Path("crates/mldsa_gkr/tables")
Q = 8380417
ONE = (0,)


def xor(*forms):
    bits = set()
    for form in forms:
        bits.symmetric_difference_update(form)
    return tuple(sorted(bits))


class Graph:
    def __init__(self, words):
        self.words = {}
        self.inputs = [['public_one', 1]] + [list(w) for w in words]
        count = 1
        for name, width in words:
            self.words[name] = [(i,) for i in range(count, count + width)]
            count += width
        self.input_width = count
        self.nodes = {}
        self.window = None

    def gate(self, depth, z=(), x=(), y=(), select=None):
        index = self.input_width + len(self.nodes)
        self.nodes[index] = [depth, z, x, y, select]
        return (index,)

    def product(self, depth, x, y, z=()):
        if not x or not y:
            return z
        if x == ONE or x == y:
            return xor(z, y)
        if y == ONE:
            return xor(z, x)
        return self.gate(depth, z, x, y)


class Columns:
    def __init__(self, n):
        self.cols = [[] for _ in range(n)]
        self.fixed = -1  # ZERO offset modulo 2^n

    def row(self, bits, lo=0, negative=False):
        for col, bit in enumerate(bits, lo):
            if col >= len(self.cols):
                break
            if negative:
                bit = xor(bit, ONE)
                self.fixed -= 1 << col
            if bit:
                self.cols[col].append(bit)

    def minus_kq(self, bits):
        self.row(bits, negative=True)
        self.row(bits, 23, negative=True)
        self.row(bits, 13)

def booth_product(g, cols, digits, a, negative):
    for r in range(12):
        lo = 2 * r
        prev = digits[lo-1] if lo else ()
        low = digits[lo]
        high = digits[lo+1] if lo+1 < 23 else ()
        one = xor(low, prev)
        two = g.product(1, xor(high, low), xor(ONE, one))
        neg = xor(high, ONE) if negative else high
        row = []
        for i in range(24):
            u = g.product(2, one, a[i]) if i < 23 else ()
            v = g.product(2, two, a[i-1]) if i else ()
            row.append(xor(u, v, neg))
        cols.row(row, lo)
        cols.row([neg], lo)
        cols.row([xor(ONE, neg)], lo + 24)
        cols.fixed -= 1 << (lo + 24)


def record_compression(graph, columns, depth, schedule):
    """Replay the column schedule, retaining the bit names on both sides of every adder."""
    cols = [col.copy() for col in columns.cols]
    for i, col in enumerate(cols):
        if columns.fixed >> i & 1:
            col.append(ONE)
    cells = []
    heights = [2]
    while heights[-1] * 3 // 2 < max(map(len, cols)):
        heights.append(heights[-1] * 3 // 2)
    for height in reversed(heights):
        if max(map(len, cols)) <= height:
            continue
        depth += 1
        nxt = [[] for _ in cols]
        for i, bits in enumerate(cols):
            bits = sorted(bits, key=lambda b: 2 if b == ONE else
                          int(all(j < graph.input_width for j in b)))
            pos = 0
            while len(bits) - pos >= 2:
                left = len(bits) - pos
                excess = left + len(nxt[i]) - height
                if excess <= 0 and (schedule == "dadda" or left == 2):
                    break
                full = left >= 3 and (schedule != "dadda" or excess >= 2)
                x, y = bits[pos:pos+2]
                z = bits[pos+2] if full else ()
                pos += 3 if full else 2
                s = xor(x, y, z)
                if len(s) > 1:
                    s = graph.gate(depth, s)
                if s:
                    nxt[i].append(s)
                c = ()
                if i+1 < len(cols):
                    c = graph.product(depth, xor(x,z), xor(y,z), z)
                    if c:
                        nxt[i+1].append(c)
                cells.append((i, (x,y,z,s,c)))
            nxt[i].extend(bits[pos:])
        cols = nxt
    assert all(len(col) <= 2 for col in cols)
    columns.cert = (cells, [(col + [(), ()])[:2] for col in cols])
    return [xor(*col) for col in cols], depth


def pack_forms(forms, tail=0):
    for form in reversed(forms):
        assert len(form) < 64
        for i in reversed(form):
            assert 0 <= i < 16384
            tail = tail * 16384 + i
        tail = tail * 64 + len(form)
    return tail


def pack_gate(x, y, z, sel):
    tag = 0 if sel is None else 1 + 32*sel[0] + sel[1]
    assert sel is None or 0 <= sel[1] < 32
    return pack_forms((x,y,z), tag)


def listing(vals):
    return "[" + ", ".join(map(str, vals)) + "]"


def numbers(vals, per_line=12):
    return "[\n  " + ",\n  ".join(", ".join(map(str, vals[i:i+per_line]))
                                 for i in range(0,len(vals),per_line)) + "]"


def code_tree(xs):
    if len(xs) <= 16:
        return "(.leaf " + listing(xs) + ")"
    n = len(xs)//2
    return f"(.fork {n} {code_tree(xs[:n])}\n {code_tree(xs[n:])})"


def pairs(xs):
    return listing(f'({json.dumps(s)}, {n})' for s,n in xs)


def named_layers(net, graph, outputs):
    live = set(outputs)
    by_kind = defaultdict(list)
    for i, (depth,z,x,y,sel) in reversed(graph.nodes.items()):
        if i in live:
            live.update(x+y+z)
            by_kind[depth, "prod" if x and y else "lin"].append(i)
    prev = list(range(graph.input_width))
    layers = []
    for depth, layer in enumerate(net["layers"], 1):
        names = []
        words = []
        for gate in layer:
            x,y,z = (gate[k] for k in ("x","y","z"))
            assert all(0 <= j < len(prev) for j in x+y+z)
            sel = gate.get("select")
            if gate["kind"].startswith("relay_"):
                assert not x and not y and len(z) == 1 and sel is None
                i = prev[z[0]]
            else:
                i = by_kind[depth,gate["kind"]].pop()
                ren = lambda a: tuple(sorted(prev[j] for j in a))
                assert graph.nodes[i] == [depth,ren(z),ren(x),ren(y),sel]
            names.append(i)
            words.append(16384*pack_gate(x,y,z,sel)+i)
        layers.append(words)
        prev = names
    assert [prev[i] for i in net["terminals"]] == outputs
    return layers


def archive(net, graph, outputs, certificate):
    layers = named_layers(net, graph, outputs)
    lines = [""]
    nodes = [pack_gate(x,y,z,sel) for _,z,x,y,sel in graph.nodes.values()]
    lines.append(f'def codes : CodeTree := {code_tree(nodes)}\n')
    lines.append(f'def graph : Graph := ⟨{graph.input_width}, fun i => (codes.get i).map unpackGate⟩\n')
    for i, layer in enumerate(layers):
        ports = [j % 16384 for j in layer]
        raw = [j // 16384 for j in layer]
        name = f"layer{i+1}"
        prev = f"(initialNames {graph.input_width})" if i==0 else f"(names layer{i})"
        blocks = []
        for start in range(0,len(raw),48):
            block = f"{name}b{start}"
            blocks.append(block)
            lines.append(f"def {block} : List Gate := {numbers(raw[start:start+48])}.map unpackGate\n")
        parts = " ++ (".join(blocks + ["[]"]) + ")"*len(blocks)
        lines.append(f'def {name} : Layer := ⟨{parts}, {len(layer)},\n' + code_tree(ports) + '⟩\n')
    lines.append(f'def circuit : Circuit := ⟨{pairs(net["inputs"])}, '
                 + listing("layer"+str(i+1) for i in range(len(layers))) + ",\n  "
                 + listing(net["terminals"]) + ", " + pairs(net["zero_columns"]) + "⟩\n")
    cells, rows = certificate
    assert len(rows) == len(outputs) == 51
    adders = [64*pack_forms(forms)+col for col,forms in cells]
    chunks = []
    for j in range(0,len(adders),32):
        name = f"pwAdd{j}"
        lines.append(f"def {name} : List Adder := {numbers(adders[j:j+32])}.map unpackAdder\n")
        chunks.append(name)
    lines.append("def addBlocks : List (List Adder) := "+listing(chunks)+"\n")
    lines.append('def pwCert : ZeroCert := ⟨\n  '
                 + listing(listing(a) for a,_ in rows) + ",\n  "
                 + listing(listing(b) for _,b in rows) + ",\n  "
                 + listing(outputs) + ",\n  addBlocks.flatten⟩\n")
    return "\n".join(lines)


def booth_data(graph, l):
    # Name each physical Booth product in the independent digit specification.
    products = defaultdict(list)
    for i, (depth,z,x,y,_) in reversed(graph.nodes.items()):
        if depth <= 2:
            assert not z
            products[depth,x,y].append(i)

    def mul(depth, x, y):
        if not x or not y:
            return ()
        if x == ONE or x == y:
            return y
        if y == ONE:
            return x
        return (products[depth,x,y].pop(),)

    groups, contributions = [], []
    operands = [(f"A{i}", f"Z{i}") for i in range(l)] + [("T","C")]
    for j, (mcand, mult) in enumerate(operands):
        a, z = graph.words[mcand], graph.words[mult]
        ds, terms = [], []
        for lo in range(0,23,2):
            prev = z[lo-1] if lo else ()
            high = z[lo+1] if lo+1 < 23 else ()
            one = xor(z[lo],prev)
            two = mul(1,xor(high,z[lo]),xor(ONE,one))
            parts = [(mul(2,one,x),mul(2,two,y)) for x,y in zip(a+[()], [()]+a)]
            sign = xor(ONE,high) if j == l else high
            terms.extend((xor(u,v,sign), 1 << (lo+i)) for i,(u,v) in enumerate(parts))
            terms.extend([(sign,1 << lo),(xor(ONE,sign),1 << (lo+24)),
                          (ONE,-(1 << (lo+24)))])
            ds.append("⟨" + listing(two) + ", " +
                      listing(f"({listing(u)}, {listing(v)})" for u,v in parts) + "⟩")
        contributions.append(terms)
        groups.append(f"def digits{j} : List BoothDigit := " + listing(ds) + "\n")
    assert all(not v for v in products.values())
    return "\n".join(groups), contributions


def write_ledger(products, certificate, positions, y, k, l):
    cells, rows = certificate
    pieces = []
    def word(forms, weight):
        return [(f,weight << i) for i,f in enumerate(forms)]
    for j,field in enumerate(("sums","carries")):
        pieces.append((f"wordTerms 1 pwCert.{field}", word([r[j] for r in rows],1)))
    for j,(z,terms) in enumerate(zip(positions,products)):
        negative = "true" if j == l else "false"
        expr = f"scale (-1) (productTerms {negative} {z} digits{j})"
        pieces.append((expr, [(f,-w) for f,w in terms]))
    for start,n,w in ((y,23,1),(k,26,Q)):
        expr = f"scale (-1) (wordTerms ({-w}) (inputForms {start} {n}))"
        pieces.append((expr, word([(i,) for i in range(start,start+n)], w)))
    pieces.append(("scale (-1) [([0], (q : ℤ)^2-1)]", [(ONE,1-Q**2)]))
    lines = []
    for j in range(0,len(cells),32):
        terms = [(f, k << c) for c,fs in cells[j:j+32] for f,k in zip(fs,(1,1,1,-1,-2))]
        pieces.append((f"pwAdd{j}.flatMap Adder.terms", terms))
        lines.append(f"private theorem add{j}OK : pwAdd{j}.all (fun a => a.check graph (2^51)) = true := by decide +kernel\n")
    count = 64
    for i,(expr,terms) in enumerate(pieces):
        weights = defaultdict(int)
        for f,w in terms:
            if not f:
                continue
            if f[0] == 0:
                weights[ONE] += w
                if len(f) > 1:
                    weights[f[1:]] -= w
            else:
                weights[f] += w
        bins = [[] for _ in range(count)]
        for f,w in sorted(weights.items()):
            if w:
                h = 0
                for v in f:
                    h = (h*65599 + v+1) % count
                bins[h].append((f,w))
        encoded = []
        for b in bins:
            tail = 0
            for f,w in reversed(b):
                weight = 2*abs(w) + int(w < 0)
                assert weight < 1 << 64
                tail = pack_forms([f], (tail << 64) + weight)
            assert len(b) < 256
            encoded.append(hex(256*tail + len(b)))
        bins_expr = "#" + numbers(encoded,4)
        lines.append(f"def piece{i} : Piece := ⟨{expr}, {bins_expr}⟩\n")
        lines.append(f"private theorem piece{i}OK : piece{i}.check (2^51) {count} = true := by decide +kernel\n")
    names = [f"piece{i}" for i in range(len(pieces))]
    lines.append("private def checkedRows : List {p : Piece // p.check (2^51) 64 = true} := "
                 + listing(f"⟨{p}, {p}OK⟩" for p in names) + "\n")
    lines.append("private def pieces : List Piece := checkedRows.map Subtype.val\n")
    for j in range(count):
        lines.append(f"private theorem col{j}OK : columnCheck pieces (2^51) {j} = true := by decide +kernel\n")
    lines.append("private def checkedCols : List {i : Nat // columnCheck pieces (2^51) i = true} := "
                 + listing(f"⟨{i}, col{i}OK⟩" for i in range(count)) + "\n")
    lines.append("private theorem columnsOK : (List.range 64).all (columnCheck pieces (2^51)) = true :=\n"
                 + "  subtype_all checkedCols\n")
    lines.append("theorem pw_shape : pwCert.shape graph 51 = true := by decide +kernel\n")
    starts = range(0,len(cells),32)
    lines.append("private def checkedAdders : List {xs : List Adder // xs.all (fun a => a.check graph (2^51)) = true} := "
                 + listing(f"⟨pwAdd{j}, add{j}OK⟩" for j in starts) + "\n")
    lines.append("theorem pw_adders : pwCert.adders.all (fun a => a.check graph (2^51)) = true :=\n"
                 + "  constraintRows_all (xs := addBlocks) (subtype_all checkedAdders)\n")
    lines.append("private theorem links : pieces.map Piece.terms = [wordTerms 1 pwCert.sums, wordTerms 1 pwCert.carries] ++\n"
                 + "    factors.map (scale (-1)) ++ addBlocks.map (List.flatMap Adder.terms) := rfl\n")
    lines.append("theorem pw_balance (v : Bits) (one : v 0 = true) :\n"
                 + "    total v (pwCert.equations pwSpec) ≡ 0 [ZMOD 2^51] := by\n"
                 + "  have he := source_ledger v pwCert.sums pwCert.carries factors addBlocks pieces links\n"
                 + "  exact he.symm ▸ matrix_zero (m := 2^51) (n := 64) pieces (subtype_all checkedRows) columnsOK v one\n\nend Gadget.Netlist.Pointwise\n")
    return "\n".join(lines).removesuffix("end Gadget.Netlist.Pointwise\n")


def pointwise(s, l):
    net = json.loads((TABLES / str(s) / 'pointwise.json').read_bytes())
    inputs = [[f'{t}{j}', 23] for t in 'AZ' for j in range(l)]
    inputs += [['C', 23], ['T', 23], ['Y', 23], ['K', 26]]
    assert net['inputs'] == [['public_one', 1], *inputs]
    assert net['zero_columns'] == [['POINTWISE', 51]]
    assert net['terminals'] == list(range(51))
    c, t, y, k = (1 + 46*l + 23*i for i in range(4))
    z = [1 + 23*(l+i) for i in range(l)] + [c]
    a = [1 + 23*i for i in range(l)] + [t]
    g = Graph(inputs)
    w = g.words
    cols = Columns(51)
    cols.fixed += Q * Q
    for i in range(l):
        booth_product(g, cols, w[f'Z{i}'], w[f'A{i}'], False)
    booth_product(g, cols, w['C'], w['T'], True)
    cols.row(w['Y'], negative=True)
    cols.minus_kq(w['K'])
    out, depth = record_compression(g, cols, 2, "greedy")
    outputs = [g.gate(depth+1, term)[0] for term in out]
    data = archive(net, g, outputs, cols.cert)
    digits, products = booth_data(g, l)
    ledger = write_ledger(products, cols.cert, z, y, k, l)
    ns = f'Gadget.Netlist.Pointwise{s}'
    negative = ['false']*l + ['true']
    factors = [f'productTerms {n} {z[i]} digits{i}' for i, n in enumerate(negative)]
    terms = ',\n   '.join(factors)
    booth = '\n'.join(f'theorem booth{i} : productCheck graph {a[i]} {b} digits{i} = true := by decide +kernel'
                      for i, b in enumerate(z))
    totals = ',\n    '.join(f'product_total publicBits u one {n} booth{i} (by decide) (by decide)'
                            for i, n in enumerate(negative))
    layers = []
    proof = 'Products.doneLayers'
    for i in reversed(range(1, 1 + len(net['layers']))):
        prev = f'(names layer{i-1})' if i > 1 else '(initialNames graph.inputs)'
        layers.append(f'theorem checked{i} : layerChecks graph {prev} ' +
                      f'(Products.checkedLayer {prev} layer{i}) = true := by decide +kernel')
        proof = f'(Products.join checked{i}\n    {proof})'
    wiring = '\n'.join(reversed(layers))
    return f'''module

public import Gadget.Products
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace {ns}

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option Elab.async false

{data.strip()}

{digits.strip()}

def publicBits : Public := fun _ => []
def eval (u : Bits) := circuit.eval publicBits u

def factors : List Linear :=
  [{terms},
   wordTerms (-1) (inputForms {y} 23), wordTerms (-(q : ℤ)) (inputForms {k} 26),
   [([0], (q : ℤ)^2-1)]]

def pwSpec : Linear := factors.flatten

{ledger.strip()}

{wiring}

theorem wiring_checked : (Products.canonical circuit graph.inputs).check graph pwCert.outputs = true :=
  Products.wiringCheck {proof} (by decide +kernel)

{booth}

theorem pw_total (u : Bits) (one : graph.value publicBits u 0 = true) :
    total (graph.value publicBits u) pwSpec = Products.fromInputs {l} u - 1 := by
  simp only [pwSpec, factors, List.flatten_cons, List.flatten_nil, List.append_nil, total_append, word_total,
    {totals},
    input_value (g := graph) publicBits u (s := {y}) (n := 23) (by decide),
    input_value (g := graph) publicBits u (s := {k}) (n := 26) (by decide)]
  simp [total, value, parity, one, Products.fromInputs, Products.residual, Products.dot,
    Fin.sum_univ_succ, Nat.cast_add, Nat.cast_mul]
  ring

theorem accepts_iff (u : Bits) (hu : u 0 = true) :
    (eval u).all id = true ↔ Products.fromInputs {l} u = 0 := by
  have one : graph.value publicBits u 0 = true := by rw [Graph.value, ite_eq_left (by decide), hu]
  have h := ZeroCert.exact_zero_of (X := Products.fromInputs {l} u) pw_shape pw_adders publicBits u one
    (pw_balance _ one) (by rw [pw_total u one]; apply offset_mod) (Products.no_wrap (by decide) u)
  rw [eval, Products.eval_eq wiring_checked, List.all_map, Function.id_comp]
  exact h

end {ns}
'''.encode()
