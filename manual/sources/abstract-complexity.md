<a id="odifreddi1999"></a>
## odifreddi1999

Piergiorgio Odifreddi.
*Classical Recursion Theory, Volume II*, Studies in Logic and the Foundations of Mathematics 143, North-Holland, 1999 (bibliography key `Odifreddi1999`).
Checked firsthand on 2026-12-31 against the [author PDF `CRT2.pdf`](https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47) (SHA-256 `e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588`).
Definition VII.2.9 (printed p. 33 / PDF p. 44) requires a uniformly decidable graph for an effectively presented family of partial functions.
Proposition VII.2.11 (printed pp. 34–35 / PDF pp. 45–46) bounds outputs by a single computable function of input and cost, eventually for each program.
Definition VII.2.13 (printed p. 35 / PDF p. 46) makes honesty a bound on the cost of one program in terms of its output; Exercise VII.2.14(a) (printed p. 36 / PDF p. 47) shares an honesty bound across a measured family.
Proposition VII.2.15 (printed pp. 36–37 / PDF pp. 47–48) combines these with a running maximum of the honesty bound, giving one computable modulus for the family and one best program per member before any competitor is chosen.
[BestPrograms.lean](../../CslibFrontier/Computability/BlumComplexity/BestPrograms.lean) fixes the numbering to `Nat.Partrec.Code` and uses a `Primcodable` index type; the graph predicate supplies the source's effective presentation by search and uniform compilation on encoded indices.
The finite output maximum uses runs of cost at most the budget rather than exactly the budget; this still includes the competitor's output at its actual cost once its code number is at most the input.
Exact partial-function equality preserves domains, so both costs are undefined on divergence by the first Blum axiom and the membership-based comparison implements the source's convention there.
