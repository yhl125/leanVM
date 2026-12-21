from linear import boundary, finish, opening_routes, raw_pk
from . import incidence, wiring


def verifier(g, routes):
    layout = g.layout
    args = incidence.boundary_args(layout)
    bits = layout["base"]+6
    paths = [(n, start, base) for _,_,base,start,n in incidence.openings(layout)]
    assert len(paths) == layout["row_openings"] == layout["linear_items"]-70
    parts = wiring.emit(layout, routes)
    parts.extend([opening_routes(paths, bits), raw_pk()])
    parts.extend(boundary(i,*args) for i in range(4))
    return finish(g, parts, len(paths), layout["row_log_max"], bits, 6 if len(paths)==645 else 8)
