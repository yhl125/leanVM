from proof import assemble, digest
from . import linear, row
from .statement_tags import domains


def program(g, routes):
    tags = domains(g.layout)
    names = ("FORWARD_SIXTEEN","FORWARD_EIGHT","FORWARD_ONE","POINTWISE")
    return assemble(g, digest(tags[:4], g.last), row.emit(g), lambda s: linear.verifier(s, routes),
                    names, tags[4], g.layout["product_logs"], g.last, g.slots, g.layout["base"])
