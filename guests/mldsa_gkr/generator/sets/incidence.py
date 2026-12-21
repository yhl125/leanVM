"""Local stack order, including the final sparse views on axes eight through thirteen."""
from generate_rows import programs


def columns(layout, name):
    region = layout["regions"][name]
    return [region["first"] + (i << region["rho"]) for i in range(region["columns"])]


def openings(layout):
    regs = layout["regions"]
    for i,name in enumerate(list(regs)[4:13]):
        r = regs[name]
        for col,base in enumerate(columns(layout,name),r["views"]):
            yield i,col,base,0,r["rho"]
    for col,base in enumerate(columns(layout,"SAMPLE_INDICES")):
        yield 5,col,base,8,6


def boundary_args(layout):
    regs = layout["regions"]
    out = columns(layout,"NTT_OUTPUT")
    aux = columns(layout,"NTT_AUX")
    stages = [[(out[23*j:23*j+23],aux[26*j:26*j+26]) for j in range(i,i+8)]
              for i in range(0,len(out)//23,8)]
    tables = {name:columns(layout,name) for name in list(regs)[4:13]}
    raw = [r["first"] for r in list(regs.values())[13:]]
    planes = stages, columns(layout,"QUOTIENT"), tables, raw
    ports = {name:(regs[name]["views"], named)
             for name,_,_,named in programs(layout["set_id"]) if name in tables}
    return planes, layout["members"], ports, 45+layout["row_openings"], regs["SAMPLE_INDICES"]["live"]
