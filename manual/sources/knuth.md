<a id="knuth1977"></a>
## knuth1977

Donald E. Knuth, *A Generalization of Dijkstra’s Algorithm*, Information Processing Letters 6(1), February 1977, pp. 1–5.
The [scan](https://web.engr.oregonstate.edu/~huanlian/papers/knuth77.pdf) includes a cover sheet, so printed pages 1–5 are PDF pages 2–6 (SHA-256 `a81ce252131ea99308f03bc172f80cc946b5dda94124ec90541fe0a1d3533237`).
[Knuth.lean](../../CslibFrontier/Algorithms/Lean/Knuth.lean) models §1 by finite production trees with ordered argument positions, eliding the punctuation of terminal terms.
The order on costs generalizes the extended nonnegative reals and the order on the finite nonterminal type resolves ties.
The algorithm in §3 (p. 3) rescans alternatives and uses infinity for unknown values, which makes every unavailable production evaluate to infinity by superiority.
Section 4 (pp. 3–4) corresponds to `solve_correct` and `nondecreasing`.
The derivation induction in `cheap` replaces the shortest-counterexample argument.
Section 5 (p. 4) corresponds to `relax_solve`, `unique_solution` and the two-symbol counterexample.
Strict growth is required only for finite outputs, since an infinite argument already forces an infinite result.
The greatest-solution statement `le_solve` is an additional consequence.
Section 2(B) is covered for emptiness by `solve_emptiness`, using the order-isomorphic Boolean representation of zero and infinity.
The height interpretation in §2(B) gives unique minimum heights by `height_unique`.
The additive cost constructor models the shared recurrence in §2(A–D), counting repeated arguments separately.
The priority-queue time estimate on p. 3 and the remaining application reductions in §2 are outside these correctness statements.

Independent Codex agent `knuth77-source` checked the scan and definitions at `7ec758af1e` against the passages above.
The check covered all finite grammars with ordered and possibly repeated children, including nullary alternatives.
Selection is deterministic, and the same solver appears in the optimality and equation statements for every nonterminal.
Monotonicity and superiority are assumptions on productions, and strict growth enters only the uniqueness argument.
The agent verified the §5 cycle for every constant value from zero through five and accepted the representation changes above.
No runtime analysis was checked.
