import json,re,subprocess,collections,sys
import os
HERE=os.path.dirname(os.path.abspath(__file__))
J=json.load(open(f"{HERE}/reader_nodes.json"))
reach={}
for line in open(f"{HERE}/reach.tsv"):
    a,b=line.rstrip("\n").split("\t"); reach[a]=set(b.split()) if b else set()
steps=[k for k in J["order"] if J["nodes"][k]["kind"]!="definition" and k!="thm:main"]+["thm:main"]  # the main theorem comes last in the proof order
owner={}
for k in steps:
    for d in J["nodes"][k]["decls"]: owner.setdefault(d,k)
main=reach["KalaiD5.kalai_d5_bound"]|reach["KalaiD5.kalai_d5_equality"]|{"KalaiD5.kalai_d5_bound","KalaiD5.kalai_d5_equality"}
# keep only what the Lean proof of the main theorems uses
members={k:[d for d in J["nodes"][k]["decls"] if owner[d]==k and d in main] for k in steps}
dropped=[k for k in steps if not members[k]]
print("steps the main theorems do not use:",dropped)
steps=[k for k in steps if members[k]]
tops={k:[d for d in members[k] if not any(d in reach[e] for e in members[k] if e!=d)] for k in steps}
pos={k:i for i,k in enumerate(steps)}
# a step uses an earlier step when one of its theorems uses one of the earlier step's theorems
edges={(b,a) for a in steps for b in steps if pos[b]<pos[a] and any(reach[x]&set(members[b]) for x in members[a])}
# label: the theorem of the step that later steps use most; for the last steps, the one using most of the step
use=collections.Counter(d for a in steps for x in members[a] for d in reach[x] if d in owner and owner[d]!=a)
rep={k:max(tops[k],key=lambda d:(use[d],len(reach[d]&set(members[k])),len(reach[d]),-members[k].index(d))) for k in steps}
adj=collections.defaultdict(set)
for u,v in edges: adj[u].add(v)
def R(u):
    seen=set(); st=[u]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return seen
RR={u:R(u) for u in steps}
cyc=[u for u in steps if u in RR[u]]
print("steps in cycles:",cyc)
if cyc: sys.exit(1)
red=sorted((u,v) for (u,v) in edges if not any(v in RR[w] for w in adj[u] if w!=v))
def folder(d):
    last=d.split(".")[-1]
    out=subprocess.run(["grep","-rlE",r"^(private )?(protected )?(theorem|lemma) ([A-Za-z0-9_]+\.)*"+re.escape(last)+r"( |$)","KalaiD5"],capture_output=True,text=True).stdout.split()
    return out[0].split("/")[1] if len(out)>=1 else "?"
G={"nodes":{k:{"rep":rep[k],"folder":folder(rep[k]),"tops":tops[k]} for k in steps},"edges":red}
json.dump(G,open(f"{HERE}/mid_graph.json","w"),indent=1)
print(len(steps),"nodes,",len(edges),"edges ->",len(red),"after reduction;",collections.Counter(v["folder"] for v in G["nodes"].values()))
