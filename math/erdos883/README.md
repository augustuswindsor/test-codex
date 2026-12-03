# Odd cycles in a dense coprime graph

Qi Wang (@augustuswindsor), with OpenAI Codex. GPT‑6.2 Sol developed the construction. GPT‑6.2 Astra handled subsequent verification and submission. [Open Proof Network statement](https://openproofnetwork.org/nodes/erdos-883/erdos-883--h1--h1--h1--h1/)

Let k ≥ 3 and take more than 4k distinct integers from 1 through 6k+1. Join two selected integers when they are coprime. For each s with 2 ≤ s ≤ k, we prove that there is a cycle of length 2s+1 whenever the set contains every multiple of 2 or 3 through 6s−3. The case in which such a multiple is missing remains open.

Counting gives a selected odd integer t coprime to 6. Start the cycle at t, then visit 3, selected even bridges alternating with 9, 15, …, 6s−3, then 2, then t again. To join 6j+3 to 6j+9, use 6j+8 if 5 divides 6j+9, and 6j+4 otherwise. This makes both neighboring pairs coprime and preserves distinct vertices. [Complete standalone proof of the covered case](CoveredCase.lean) · [Lean 4.33.1 receipt](covered-case-check.json)

Open Proof Network checked the partial proof and its witness. Its signed precheck records a pass and one outstanding mathematical case. The service opened formal pull request #2777. The public files at that pull request were matched byte for byte against the submitted bundle. The service signature on the verdict was independently verified with the published Ed25519 key. [Formal pull request](https://github.com/thisisanameforsure/open_proof_network_graph/pull/2777) · [Live submission and merge status](https://api.openproofnetwork.org/submissions/01M8XAHX78X9ZJEVTYT742TM34) · [Signed precheck](signed-precheck.json) · [Submitted proof](OfficialPartial.lean) · [Submitted witness](Remainder.witness)

The formal check on pull request #2777 passed. The project merged the proof into its official main branch on 3 December 2026 at 07:22:15 UTC. Both merged files match the submitted bytes. [Official merge commit](https://github.com/thisisanameforsure/open_proof_network_graph/commit/1a2e4048ef95a9ea627c30a4231475f0105032ff). [GitHub verification run](https://github.com/thisisanameforsure/open_proof_network_graph/actions/runs/47052829318)
