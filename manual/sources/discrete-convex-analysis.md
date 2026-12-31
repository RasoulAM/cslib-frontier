<a id="murota2003"></a>
## murota2003

Kazuo Murota.
*Discrete Convex Analysis*, SIAM, 2003.
[Valuation.lean](../../CslibFrontier/Algorithms/Lean/Matroid/Valuation.lean) uses §2.4.2, printed p. 72, (VM), (2.75) and (2.76).
The given matroid specifies which bases have finite scores.
The formalization proves price stability and symmetric exchange for maximizing bases.

For the single-exchange optimality criterion, the same file specializes Proposition 6.23, (6.50), §6.6, pp. 146–147, and Theorem 6.26(1), (6.56), §6.7, p. 148.
On basis indicators, minimizing the negative score corresponds to maximizing the valuation.
The positive and negative supports of the indicator difference select the outgoing and incoming elements of an improving exchange.

[Ascent.lean](../../CslibFrontier/Algorithms/Lean/Matroid/Ascent.lean) implements the basis case of the steepest descent algorithm in §10.1.1, printed p. 281, starting with a supplied basis and negating the objective.
The distance bound in Proposition 10.1 on p. 282 is half the ℓ¹ distance between basis indicators.
For bases the proof also works with multiple optima, allowing the comparison optimum to change after each improving swap.
The implementation breaks ties by scan order and makes no claim about the time bound in Proposition 10.2.
