<a id="stockmeyerchandra1979"></a>
## stockmeyerchandra1979

Larry J. Stockmeyer and Ashok K. Chandra.
"Provably Difficult Combinatorial Games."
*SIAM Journal on Computing* 8(2), 151–174, May 1979 (BibTeX key `StockmeyerChandra1979`).
DOI: https://doi.org/10.1137/0208013 ; checked firsthand against the journal edition in the [archived author scan](https://web.archive.org/web/20050217224042id_/http://www.geocities.com/stockmeyer@sbcglobal.net/games.pdf).
Section 2 (p. 155) gives loss by having no move, and defines player I's winning positions as the union of the finite winning stages.
Section 3 (p. 157) builds formulas from variables using unary and binary connectives, so a DNF has at least one term and each term has at least one literal.
In $G_3$ (p. 158), each term has at most twelve literal occurrences, the starting assignment and turn are supplied, and a move flips exactly one variable owned by the mover and must leave the mover's formula false.
There is no pass and no separate check of either formula at the initial assignment.
The formulas may omit some owned variables, but those variables must remain in the assignment blocks because flipping one may be legal.

On p. 159 the paper assumes binary variable subscripts and gives encoding-size conventions (3.1)–(3.2) without specifying the serialization.
Lemma 3.1 states a deterministic time bound $d^{n/\log n}$ for all six games, for a suitable constant $d$ and encoded input length $n$.
The proof is written out for $G_1$; it does not spell out how to count $G_3$ positions when some owned variables occur in neither formula.
Theorem 3.1 states completeness for deterministic time $2^{O(n)}$ under log-space many-one reductions.
Lemma 3.2 gives reductions of length order $n\log n$, and pp. 164–166 construct the game, with $G_3$ on p. 166.

The Lean model uses a framed record with binary variable indices.
With the formulas and block lengths fixed, the checker marks winning assignments and turns, and a unary budget bounds the number of positions it enumerates.
The theorem `G3_mem_E` proves a deterministic time bound $2^{O(n)}$ for this framed record, where $n$ is its encoded length.
The theorem `G3.logSpaceComplete` proves completeness for `E` under native logspace many-one reductions to `encG3Binary`.
For each source language in `E`, `G3.reduces_with_length` gives the same kind of reduction with framed output length at most $C(n+1)\log_2(n+2)$ for encoded input length $n$ and a language-dependent constant $C$.
These results do not identify the framed encoding with (3.1)–(3.2), specify behavior on malformed input words, or prove the sharper bound of Lemma 3.1.
Cited in [G3.lean](../../CslibFrontier/Computability/Complexity/Problems/G3.lean) and [G3/Completeness.lean](../../CslibFrontier/Computability/Complexity/Problems/G3/Completeness.lean).
