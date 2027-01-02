<a id="odifreddi1999"></a>
## odifreddi1999

Piergiorgio Odifreddi.
*Classical Recursion Theory, Volume II*, Studies in Logic and the Foundations of Mathematics 143, North-Holland, 1999 (ISBN 978-0-444-50205-6; bibliography key `Odifreddi1999`).
Checked firsthand on 2026-12-31 against the [author PDF `CRT2.pdf`](https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=47) (SHA-256 `e4d2fb16cd8b016633e716837702f1ec171dbb4c06a601e9a7b316c5a9520588`).
Definition VII.2.9 (printed p. 33 / PDF p. 44, with examples on printed p. 34 / PDF p. 45) requires a uniformly decidable graph for an effectively presented family of partial functions.
Proposition VII.2.11 (printed pp. 34–35 / PDF pp. 45–46) bounds outputs by a single computable function of input and cost, eventually for each program.
Definition VII.2.13 (printed p. 35 / PDF p. 46) makes honesty a bound on the cost of one program in terms of its output; Exercise VII.2.14(a) (printed p. 36 / PDF p. 47, attributed to Blum 1967) shares an honesty bound across a measured family.
Proposition VII.2.15 (printed pp. 36–37 / PDF pp. 47–48) combines these with a running maximum of the honesty bound, giving one computable modulus for the family and one best program per member before any competitor is chosen.

The 2026-11-08 reading of the author's open PDF checked the following Section VII.3 locators, given here by printed page.
Definition VII.3.1 (printed p. 47) defines the almost-everywhere class `C_t`.
Theorem VII.3.6 (statement and proof on printed pp. 51–54) is the naming theorem, attributed to Meyer and McCreight 1969.
Theorem VII.3.7 (printed p. 55) is the union theorem, also attributed to Meyer and McCreight 1969.
The manual cites the book for the statements of these results; the library's union proof was written independently, and its naming proof follows the book's priority construction with the differences recorded in the Lean module docstring.

[BestPrograms.lean](../../CslibFrontier/Computability/BlumComplexity/BestPrograms.lean) fixes the numbering to `Nat.Partrec.Code` and uses a `Primcodable` index type; the graph predicate supplies the source's effective presentation by search and uniform compilation on encoded indices.
The finite output maximum uses runs of cost at most the budget rather than exactly the budget; this still includes the competitor's output at its actual cost once its code number is at most the input.
Exact partial-function equality preserves domains, so both costs are undefined on divergence by the first Blum axiom and the membership-based comparison implements the source's convention there.
Exercise VII.2.17(d) (printed pp. 45–46 / [author PDF pp. 56–57](https://www.piergiorgioodifreddi.it/wp-content/uploads/2010/10/CRT2.pdf#page=56)) changes the acceptable numbering and chooses a Blum measure for the given computable comparison bound so that no total computable function has a best program modulo that bound.
[AllFunctionsSpeedup.lean](../../CslibFrontier/Computability/BlumComplexity/AllFunctionsSpeedup.lean) keeps `Nat.Partrec.Code` fixed and constructs a measure and a single computable transformation that preserves exact partial evaluation, with strict speedup above a cutoff for each code whenever the costs are defined.
The no-best-program consequence uses totality, which makes both costs defined on every input; this is not a speedup theorem for a measure fixed in advance.
