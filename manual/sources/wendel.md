<a id="wendel1962"></a>
## wendel1962

J. G. Wendel.
"A problem in geometric probability."
*Mathematica Scandinavica* 11(1), 109–111, 1962 (bibliography key `Wendel1962`). https://doi.org/10.7146/math.scand.a-10655 ; journal scan https://journals.msp.org/mscand/article/download/2688/2687/2719 . Equation (1) on printed p. 109 states that the probability that `N` random points in `ℝ^n` drawn from a reflection-invariant, almost-surely general-position distribution lie in some open half-space through the origin (pp. 109–110) equals `2^{-(N - 1)} ∑_{k = 0}^{n - 1} C(N - 1, k)`.
Cited in [Wendel.lean](../../CslibFrontier/Foundations/Probability/Wendel.lean) (`wendel_theorem`, with Lean `n` for Wendel's `N` and Lean `d` for Wendel's `n`), which formalizes the i.i.d. uniform-sphere (`sphereMeasure d`) case.
