import json,sys,pygraphviz as pg
import os
HERE=os.path.dirname(os.path.abspath(__file__))
G=json.load(open(f"{HERE}/mid_graph.json"))
g=pg.AGraph(directed=True, rankdir="TB", nodesep="0.25", ranksep="0.45", bgcolor="white", fontname="Helvetica")
g.node_attr.update(shape="box", style="rounded", fontname="Menlo", fontsize="10", margin="0.12,0.05", penwidth="1.2")
g.edge_attr.update(arrowsize="0.6", color="#555555")
for k in G["nodes"]: g.add_node(k)
folders={}
for k,v in G["nodes"].items(): folders.setdefault(v["folder"],[]).append(k)
for k,v in G["nodes"].items():
    name=v["rep"].replace("KalaiD5.","",1)
    if k=="thm:main": name="kalai_d5_bound\nkalai_d5_equality"
    g.get_node(k).attr.update(label=name)
    if v["folder"] not in ("Short","Targets.lean"): g.get_node(k).attr.update(style="rounded,filled", fillcolor="#e8e8e8")
    if v["folder"]=="Targets.lean": g.get_node(k).attr.update(penwidth="2.2")
for u,w in G["edges"]: g.add_edge(u,w)
g.layout("dot")
g.draw(sys.argv[1]); g.draw(sys.argv[2])
