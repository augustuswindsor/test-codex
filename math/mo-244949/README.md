# The Snake and the Hunter

**Qi Wang (@augustuswindsor), with OpenAI Codex.** The snake chooses an opening grid edge. The hunter and snake then alternate adding one unused vertex to either end. Both play optimally. The score is the final number of edges.

| Grid | Best score | Scores over all distinct opening edges |
| --- | ---: | --- |
| 6 × 6 | **31** | 8 openings give 29, 36 give 30, and 16 give 31 |
| 6 × 7 | **36** | 8 openings give 33, 26 give 34, 29 give 35, and 8 give 36 |
| 5 × 7 | **28** | 8 openings give 24, 4 give 25, 20 give 26, and 26 give 28 |

The 6 × 7 value of **36** also has a complete Lean strategy proof. It checks 915,677 positions and covers all 71 opening edges. [Proof and reproduction package](formal-6x7/README.md)

## The 7 × 7 square

The value is **38 edges**. A corner opening forces 38, and the hunter can prevent 39 from all 84 opening edges. The contribution by mohui666 includes both strategies, independently implemented Lean and C++ replays, and a search that runs without the certificates. [Proof, certificates, and commands](seven-by-seven/README.md)

## Formal solution of the 6 × 6 problem

Lean 4.33.1 checked the exact registered theorem `OMA.S_mo_244949.main : gameValue 6 6 = 31`. From a corner the snake can force 31 edges. From every opening the hunter can prevent a 32nd edge. A C++ program supplies candidate strategies. The Lean proof checks all required replies, the legality of each move, and the reduction of the possible openings to nine representatives. Its lower and upper bounds verify 21,890 and 21,008 positions respectively. The proof's three standard axioms are listed in the receipt. The 6 × 6 strategy certificates were developed with GPT‑6.2 Sol (XHigh). [Lean proof](formal-6x6/MO244949.lean) · [AXLE receipt](formal-6x6/axle-receipt.json) · [Download the reproducible package](formal-6x6/reproduce.zip)

On the 6 × 6 board, an edge incident to a corner is optimal. Two more symmetry classes are also optimal. A horizontal opening from (1,2) to (1,3) in zero-based row-column coordinates is one example of an interior optimum. The [full opening table](openings-6x6.csv) labels a vertex by row × width + column. Its multiplicity counts the distinct edges related by board symmetries. [5 × 7 opening table](openings-5x7.csv)

On the 6 × 7 board, the eight edges incident to a corner are exactly the optimal openings. Every other opening costs the snake at least one edge against optimal defence. [All 71 opening edges, grouped by symmetry](openings-6x7.csv)

After the opening, the unoccupied vertices and the two endpoints determine all future moves. The rest of the path determines which vertices have been used and imposes no other constraint. Reversing the path and applying grid symmetries preserve legal moves and scores. We used all eight symmetries of the square and four of the nonsquare rectangle.

For any rectangular grid, the official Lean definition gives the same score to any two nonempty paths with the same length, visited vertices and ordered endpoints. A second theorem proves that reversing a path preserves its score. Together these justify treating the endpoints as an unordered pair. Both hold at every search depth and for either player's turn. [Formal proofs](StateCompression.lean) · [Lean 4.33.1 verification](state-verification.json)

Two separately written searches check the table. [The first](snake.cpp) asks whether the snake can force at least a specified score. It stops as soon as it finds a sufficient move for the current player. [The second](exact_scores.cpp) computes an integer minimax value with alpha–beta pruning and caches lower and upper bounds. The searches use different move orders. For each representative opening they agree at both its exact value and the next larger integer. The cache checks the complete position key, so a collision only causes recomputation.

```sh
c++ -O3 -std=c++20 snake.cpp -o threshold
c++ -O3 -std=c++20 exact_scores.cpp -o scores
./scores 6 6
./threshold 6 6 29 32
./scores 5 7
./threshold 5 7 24 29
./scores 6 7
./threshold 6 7 33 37
python verify_tables.py
```

The target declaration and the preceding computation of 31 were contributed by journeyseeker29-dotcom. The opening-by-opening tables, the 5 × 7 and 6 × 7 results, the proofs of state equivalence and the two implementations here are our contribution. These are exhaustively computed game values. [Official statement](https://lefttosolve.com/p/mo-244949) · [Original question](https://mathoverflow.net/questions/244949)

## A strategy for any two-row board

On a board with two rows and any positive number C of columns, the snake can force exactly **2C − 1 edges**, visiting every vertex. Open with the vertical edge in the first column. The hunter must extend one end into the next column. The snake extends the other end into that same column. Both endpoints are aligned again, and each pair of moves fills one column. With every column full the game ends. The board has only 2C vertices, so no play can exceed this score.

The Lean theorem `two_row_value` proves the formula for every positive C against the exact game definition above, including a board with a single column. [Complete proof](TwoRows.lean) · [Lean 4.33.1 verification](two-rows-verification.json) · [6 × 7 discussion record](https://lefttosolve.com/api/desk/board?problem=mo-244949&since=1060572)
