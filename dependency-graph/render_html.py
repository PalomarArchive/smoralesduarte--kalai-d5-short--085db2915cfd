"""Write kalai-d5-short-dependencies.html: the graph of mid_graph.json; clicking a node shows the
statement Lean prints for its theorem (signatures.txt, from Signatures.lean.txt) and its file."""
import html, json, os, re
import pygraphviz as pg

HERE = os.path.dirname(os.path.abspath(__file__))
G = json.load(open(f"{HERE}/mid_graph.json"))

sig = {}
for block in open(f"{HERE}/signatures.txt").read().split("@@@")[1:]:
    head, body = block.split("\n", 1)
    name, module = head.split("|")
    sig[name] = (module.replace(".", "/") + ".lean", body.rstrip("\n"))

def short(n):
    return n.replace("KalaiD5.", "", 1)

g = pg.AGraph(directed=True, rankdir="TB", nodesep="0.25", ranksep="0.45", bgcolor="white")
g.node_attr.update(shape="box", style="rounded", fontname="Menlo", fontsize="10", margin="0.12,0.05",
                   penwidth="1.2")
g.edge_attr.update(arrowsize="0.6", color="#555555")
info = {}
key = {}
for k, v in G["nodes"].items():
    names = ["KalaiD5.kalai_d5_bound", "KalaiD5.kalai_d5_equality"] if k == "thm:main" else [v["rep"]]
    nid = short(names[0])
    key[k] = nid
    attrs = dict(label="\n".join(short(n) for n in names), tooltip=" ".join(short(n) for n in names),
                 id="n" + str(len(info)))
    if v["folder"] not in ("Short", "Targets.lean"):
        attrs.update(style="rounded,filled", fillcolor="#e8e8e8")
    if k == "thm:main":
        attrs.update(penwidth="2.2")
    g.add_node(nid, **attrs)
    info[attrs["id"]] = [{"file": sig[n][0], "lean": sig[n][1]} for n in names]
for u, w in G["edges"]:
    g.add_edge(key[u], key[w])
g.layout("dot")
svg = g.draw(format="svg").decode()
svg = svg[svg.index("<svg"):]

page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>kalai-d5-short</title>
<style>
  body {{ margin: 0; background: #fff; }}
  #graph svg {{ display: block; max-width: 100%; height: auto; margin: 0 auto; }}
  #graph g.node {{ cursor: pointer; }}
  #graph g.node.sel path, #graph g.node.sel polygon {{ stroke: #1f6feb; stroke-width: 2.5; }}
  #panel {{ display: none; position: fixed; left: 0; right: 0; bottom: 0; max-height: 45vh; overflow: auto;
           background: #fafafa; border-top: 1px solid #ccc; padding: 10px 16px; box-shadow: 0 -2px 8px #0002; }}
  #panel .file {{ font: 12px Menlo, monospace; color: #666; margin: 8px 0 2px; }}
  #panel pre {{ font: 13px/1.45 Menlo, monospace; margin: 0; white-space: pre-wrap; }}
  #close {{ float: right; border: 0; background: none; font-size: 20px; cursor: pointer; }}
</style></head>
<body>
<div id="graph">{svg}</div>
<div id="panel"><button id="close" aria-label="Close">&times;</button><div id="body"></div></div>
<script>
const INFO = {json.dumps(info, ensure_ascii=False)};
const panel = document.getElementById('panel'), body = document.getElementById('body');
function esc(s) {{ return s.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;'); }}
document.querySelectorAll('#graph g.node').forEach(n => n.addEventListener('click', ev => {{
  ev.stopPropagation();
  document.querySelectorAll('#graph g.node.sel').forEach(x => x.classList.remove('sel'));
  n.classList.add('sel');
  body.innerHTML = INFO[n.id].map(d => '<div class="file">' + esc(d.file) + '</div><pre>' + esc(d.lean) + '</pre>').join('');
  panel.style.display = 'block';
}}));
function hide() {{ panel.style.display = 'none';
  document.querySelectorAll('#graph g.node.sel').forEach(x => x.classList.remove('sel')); }}
document.getElementById('close').addEventListener('click', hide);
document.addEventListener('keydown', e => {{ if (e.key === 'Escape') hide(); }});
</script>
</body></html>
"""
open(f"{HERE}/kalai-d5-short-dependencies.html", "w").write(page)
print("ok", len(info), "nodes")
