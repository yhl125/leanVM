"""Render the integer inputs. No search, cost model or Lean proof generation."""
import hashlib
import json
from pathlib import Path

CRATE = Path("crates/mldsa_gkr")
PINS = {
    65: '7242782a933d935d61912188243cf42e273f529fdd5c83539608874202359c7a',
    87: 'd39214948f9bcf86ba7993b3845d8b2f0cd74dccce8de2931c0370412153fc5b',
}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pairs(xs, indent='      '):
    items = ['(' + ','.join(map(str, t)) + ')' for t in xs]
    return '[' + (',\n' + indent).join(','.join(items[i:i+10]) for i in range(0,len(items),10)) + ']'


def entry(r, budget):
    ls, f, v = r['levels'], r['front'], r['verifier']
    assert list(f['uses']) == list(budget)
    assert v['record'] == v['QV']
    def fields(*keys):
        return pairs([[lv[k] for k in keys] for lv in ls])
    return f"""  ⟨{fields('columns','rate','folds','agreement','queries','slack','sqrt_lower')},
   {fields('list_size','next_list')},
   {fields('height','leaf_words')}, {r['guest']['caps']},
   {pairs(f['ordered'])},
   {f['joined']}, {pairs(f['uses'].values())},
   {f['groups']}, {v['form']}, {v['proof']},
   ({v['record']},{r['raw']},{r['coefficient']}), {r['subtotal']}, {r['lift']}⟩"""


def render():
    text = """-- Generated integer tables for the two base-17 profiles.
import MldsaGkr.Profiles.Types

namespace MldsaGkr.Profiles

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
"""
    for variant, digest in PINS.items():
        def read(name, expected):
            path = CRATE / name
            data = path.read_bytes()
            assert sha(data) == expected, name
            return json.loads(data)
        d = read(f'profiles/{variant}/schedule.json', digest)
        m = read(f'generated/{variant}/layout.json', d['layout_sha256'])
        assert d['set_id'] == m['set_id'] == variant
        assert d['stack_base'] == m['base'] == 17 and d['words'] == m['words']
        o = d['opening']
        assert o == m['opening'] and (o['min_depth'],o['max_depth'],o['max_count']) == (4,23,2**23)
        assert (o['stack_log_max'],o['rate_selector'],o['depth_count']) == (40,1,20)
        assert [d[k] for k in ('field_bits','initial_reduction','subsequent_reduction')] == [192,3,1]
        assert [d[k] for k in ('query_grind','fold_grind','out_of_domain_grind','ring_grind')] == [17,0,0,0]
        assert d['peak_n'] == [129,256] and d['peak_depth'] == 8 and d['stock_max_log'] == 30
        assert len(d['rows']) == 20 and len(d['front_budget']) == 38
        for p,r in enumerate(d['rows'],4):
            assert r['p'] == p and r['mu'] == 17+p and r['stock'] == (p<=13)
            assert r['n'] == [1 if p==4 else 2**(p-1)+1,2**p]
            assert r['guest']['caps'] == [lv['cap_depth'] for lv in r['levels']]
            assert r['lane_words'] == o['lane_words'] * 2**p
            assert r['verifier']['B'] == 2**max(15,p+2)
        slots = m['keccak']['slots']
        assert slots == 1 << (slots.bit_length()-1)
        budget = ',\n  '.join(f'("{k}",{b},{n})' for k,(b,n) in d['front_budget'].items())
        rows = []
        for r in d['rows']:
            name = f"row{variant}_{r['p']}"
            text += f"\ndef {name} : Row :=\n{entry(r,d['front_budget'])}\n"
            rows.append(name)
        text += f"""
def data{variant} : Data where
  layout := ⟨{m['bits']}, {m['words']}, {m['base']}, {o['live_lanes']}, {o['zero_lanes']},
    {m['product_logs']}, {d['product_degree']}, {m['row_log_max']}, {d['constraints']},
    {m['row_openings']}, {m['linear_items']}, {m['draw_dimension']}, {slots.bit_length()-1}, {m['family_logs']},
    {d['layer_widths']['butterfly']},
    {d['layer_widths']['pointwise']}⟩
  budget := [
  {budget}]
  units := {d['front_units']}
  worst := {d['maximum']}
  rows := [{', '.join(rows)}]
"""
    text += """
def data : Variant → Data
  | .dsa65 => data65
  | .dsa87 => data87

end MldsaGkr.Profiles
"""
    return text.encode()
