<a id="hirschsluch2026"></a>
## hirschsluch2026

Edward A. Hirsch and Dmitrii Sluch.
"Eliminating rounding and tropical resolution: Min-plus PCR, Res(LP), and Res(CP) are polynomially equivalent." arXiv:2612.38111v1, December 2026 (bibliography key `HirschSluch2026`), https://arxiv.org/abs/2612.38111v1.
Checked [§2.1, p. 8 and §2.3, pp. 11–12](https://arxiv.org/pdf/2612.38111v1#page=12) for the DAG convention, size measure, Boolean bounds and splits, disjunctive contexts and nonnegative rational combinations.
[ResLP.lean](../../CslibFrontier/Logics/Propositional/ResLP.lean) clears a common denominator and allows several weakenings at once.
The source defaults to binary rationals on page 11 and calls the unary integer-line system Res(LP*) on page 12.
The source ends at the singleton false constant on page 11, and deleting it gives the empty disjunction used here at a cost of one additional line.
Its support count omits variable indices, signs, coefficient magnitudes, constants and premise references.
[The Tseitin application](../../CslibFrontier/Logics/Propositional/ResLP/Tseitin.lean) is an original lower bound in this model.

[The quadratic lower bound](../../CslibFrontier/Logics/Propositional/ResLP/Quadratic.lean) is a separate original result for the same integer-line rules.
It counts nonzero coefficients per occurrence, without charging for the binary length of variable names.
It uses sixteen parallel edges to implement the Index restriction in [Sam McGuire's real-protocol lifting theorem](../../CslibFrontier/Computability/Communication/Lifting/SpacedRealDegree.lean).
The proof uses the binary search over a conic combination from [Beame et al., ECCC TR17-151, revision 3, Lemma 17, pp. 20–21](https://eccc.weizmann.ac.il/report/2017/151/revision/3/download/#page=21) after scanning the expensive premises in reverse order.
Neither paper is cited as proving this quadratic DAG bound.
