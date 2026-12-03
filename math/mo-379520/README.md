# Four-cycles and common neighbors

**Qi Wang** ([@augustuswindsor](https://github.com/augustuswindsor)), with assistance from OpenAI Codex.

This proves the Lean statement contributed by Genbox. A finite simple graph contains a cycle through four distinct vertices exactly when two distinct vertices share at least two neighbors. Edges between opposite vertices are allowed. The running-time question in the original MathOverflow post is outside the scope of the formal statement. [Official Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/d4de669d58aca3345d4dedc89fcf175b11939cc1/statements/mo-379520.lean) · [Original question](https://mathoverflow.net/questions/379520/a-fast-algorithm-for-deciding-if-a-given-undirected-graph-contains-a-c4-subgraph)

In the forward direction, the two vertices opposite each other on a four-cycle share the other two vertices as neighbors. In the reverse direction, take the two distinct vertices and any two of their distinct common neighbors. The absence of self-loops makes all four vertices distinct. Alternating between the pair and its common neighbors yields the four edges of the cycle.

`mo-379520.lean` is the exact submission file. `Verify.lean` imports Mathlib and can be checked with `lake env lean Verify.lean` in a Mathlib project using Lean 4.33.1. The included AXLE receipt records a successful check of this exact independent file and reports only `propext`, `Classical.choice`, and `Quot.sound` for `OMA.solution`.
