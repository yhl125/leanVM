from wiring import bdd, word_forms
from .statement_tags import domains


def emit(layout, routes):
    sid = layout["set_id"]
    k = layout["keccak"]
    assert k["output_start"] == 2048 and layout["dimensions"][17:] == [11,2]
    return [bdd(routes / f"bits{sid}.txt"),
            word_forms(routes / f"words{sid}.txt", k["slots"], k["heads"]-2, domains(layout)[:4])]
