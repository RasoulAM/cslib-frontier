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
Under those conventions Lemma 3.1 gives a deterministic time bound $d^{n/\log n}$ for a suitable constant $d$, where $n$ is the encoded input length.
Theorem 3.1 states completeness for deterministic time $2^{O(n)}$ under log-space many-one reductions.

The Lean model uses a framed record with binary variable indices.
With the formulas and block lengths fixed, the checker marks winning assignments and turns, and a unary budget bounds the number of positions it enumerates.
The theorem `G3_mem_E` proves a deterministic time bound $2^{O(n)}$ for this framed record, where $n$ is its encoded length.
The proof does not identify this length with the paper's size conventions, prove its sharper bound, or establish log-space hardness.
Cited in [G3.lean](../../CslibFrontier/Computability/Complexity/Problems/G3.lean).
