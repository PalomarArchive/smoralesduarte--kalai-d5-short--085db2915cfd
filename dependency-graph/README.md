# Dependency graph

`kalai-d5-short-dependencies.html` shows the proof of `kalai_d5_bound` and `kalai_d5_equality` as a
graph of 33 Lean theorems. Click a node to see the theorem's statement as Lean prints it, and its file.
The same graph is in `kalai-d5-short-dependencies.svg` and `.pdf`.

Each node is one step of the outline in `reader_nodes.json` that the main theorems use, labeled by the
theorem of that step that later steps use most. An edge means that a proof in the lower step uses a
theorem of the upper step. Gray nodes come from the library, white nodes from `KalaiD5/Short/`.

To regenerate, from the repository root:

    lake env lean --stdin < dependency-graph/Reach.lean.txt        # writes reach.tsv
    lake env lean --stdin < dependency-graph/Signatures.lean.txt   # writes signatures.txt
    mv reach.tsv signatures.txt dependency-graph/
    python3 dependency-graph/mid.py                  # writes mid_graph.json
    python3 dependency-graph/render.py dependency-graph/kalai-d5-short-dependencies.svg dependency-graph/kalai-d5-short-dependencies.pdf
    python3 dependency-graph/render_html.py

`render.py` and `render_html.py` need `pygraphviz`. The two Lean scripts end in `.txt` because they are not
modules: a module that imports `KalaiD5` does not see the proofs, so it cannot compute the edges.
