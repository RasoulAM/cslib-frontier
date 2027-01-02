<a id="ganardihuckekoeniglohrey2016"></a>
## ganardihuckekoeniglohrey2016

Moses Ganardi, Danny Hucke, Daniel König and Markus Lohrey, *Circuit Evaluation for Finite Semirings*, arXiv:1602.04560v2 [cs.CC], 26 September 2016 (bibliography key `GanardiHuckeKoenigLohrey2016`).
Locators refer to the [26-page preprint](https://arxiv.org/pdf/1602.04560v2) (SHA-256 `613d7ef91d3154aaeeb6ca3003bf397be485e8d170f7c767322d0ef8429fc904`).
Section 2 (p. 3) uses deterministic logarithmic workspace for reductions, with read-only input and write-only output.
Section 3.2 (pp. 4–5) assumes associative commutative addition, associative multiplication and both distributive laws on a nonempty set.
Being non-`{0,1}`-free means that **some** subset closed under both operations has distinct additive and multiplicative identities; neither global identities nor absorption by zero are required.
Lemma 3.1 (p. 5) gives equivalent conditions, including the presence of a Boolean or modular subsemiring.
Section 4 (pp. 6–7) asks whether a circuit with constant leaves and one designated output evaluates to a supplied element; the circuit can share gates and include unused ones.
Lemma 4.5 (pp. 7–8) proves P-completeness for a fixed finite semiring that is not `{0,1}`-free.
[FiniteSemiringCircuitValue.lean](../../CslibFrontier/Computability/Complexity/Problems/FiniteSemiringCircuitValue.lean) lists gates in dependency order, with binary wire references and a fixed injective bit encoding for constants and the requested value.
This specifies an encoding of well-formed instances, not a logspace sorting algorithm for arbitrarily numbered graphs.
The reduction directly implements Boolean gates using repeated sums of the local multiplicative identity; it does not need commutativity of addition or associativity of multiplication.
