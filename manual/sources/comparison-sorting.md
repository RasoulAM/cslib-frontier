<a id="morin2019ods"></a>
## morin2019ods

Pat Morin, *Open Data Structures*, Java edition 0.1G, Chapter 11, [Theorem 11.6 and its preceding argument](https://github.com/patmorin/ods/blob/9d22c44906dda2017b2ef0c762025bee644b58aa/latex/sorting.tex#L480-L517), printed p. 238 (PDF p. 250), bibliography key `Morin2019ODS`.
Checked against the pinned 2019-12-08 LaTeX source on 2027-01-01.
The theorem lower-bounds the mean comparison count of an exact deterministic or randomized comparison sort on a uniform permutation of the distinct values from one through the input length.
The input is independent of the algorithm's random tape, whose choices are fixed before examining the comparison tree.

[ExpectedComparisons.lean](../../CslibFrontier/Algorithms/Lean/Query/Sort/ExpectedComparisons.lean) names each input item by its original position.
Its permutation takes ranks to names; the inverse gives the ranks tested by the comparison oracle.
Thus the source array's entry at a position is the inverse permutation at that position, plus one for one-based ranks.
This is a bijection of input orders, so it preserves their uniform probabilities.
The source comparison tree already labels each node with two original positions and each leaf with a permutation of those positions (LaTeX lines 410–419).
Represent a strict comparison by asking the reversed weak comparison and swapping the two branches.
Label each leaf with the same permuted list of names.
This preserves the chosen branches, output order and reached comparison count.
The finite set of orders reaches only finitely many nodes for each fixed tape; unreachable branches may end arbitrarily.

The Lean statement allows an arbitrary independent tape law and correctness on all orders outside a single null set of tapes; in the source argument every tape gives a correct sorter.
Comparison counts must be almost everywhere measurable for their product-law expectation, which need not be finite.
The bound and its linear-error estimate are in base two.
Lean also admits the empty input, for which the lower bound is zero.
Neither the source theorem nor the formalization counts local computation or treats ties.
