# A complete strategy proof for the 6 × 7 Snake and Hunter game

Qi Wang (@augustuswindsor), using OpenAI Codex with GPT‑6.2 Astra (Max). The same Lean rules used for the 6 × 6 problem give **36 edges** on a 6 × 7 board. The snake can force 36 by opening on the horizontal edge at the top left. The hunter can prevent 37 from any of the 71 undirected opening edges.

Lean independently checked 285,682 nonterminal lower-bound positions and 629,995 upper-bound positions, **915,677 in total**. The upper bound covers all openings through the 21 symmetry classes of the rectangle. The theorem `OMA.S_mo_244949.game6x7_eq36` establishes both bounds against the original game definition. It was accepted in Lean 4.33.1 with only propositional extensionality, classical choice, and quotient soundness. AXLE request 9399c38e-ff22-49c5-b959-e310aa5c08fc. [Complete proof](Game6x7.lean) · [AXLE receipt](axle-receipt.json.gz) · [Reproduction package](reproduce.zip)

The complete checked file has SHA-256 `8f97b2b12176c5083c2464ef2ad93b054ce2471ded76036e7cac5d911114e564`. In a Mathlib project using Lean 4.33.1, run `lake env lean Game6x7.lean`. The package also includes the original candidate strategies and the programs that generated them. Its README uses the original filename Game6x7-policy.lean for this checked file. [MathOverflow question](https://mathoverflow.net/questions/244949)
