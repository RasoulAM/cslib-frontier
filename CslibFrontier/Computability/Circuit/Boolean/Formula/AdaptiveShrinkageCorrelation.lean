/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.Asymptotic
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.FiniteBound
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting
public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Init

/-!
# Non-explicit adaptive-shrinkage agreement and correlation bounds for De Morgan formulas

This umbrella module re-exports the five submodules formalizing a non-explicit average-case
hardness step toward [KomargodskiRaz2013] for De Morgan formulas on the Kane-Williams
parity-block function `kaneWilliamsB` [KaneWilliams2016], using purely finite combinatorics and
two elementary finite-tree supermartingales (without `MeasureTheory` or Azuma-Hoeffding
filtrations). Neither the small-bias row map `r_rows` nor `kaneWilliamsB` is certified uniform or
polynomial-time computable here, and the asymptotic bounds hold only at the sparse input lengths
`N = n + k * ℓ` (`r = ⌊n ^ β⌋₊`, `k = 16 * r`, `ℓ = n / k`):

* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean`:
  single-variable restriction (`DMFormula.restrictSimplify`), inductive sibling-cleanliness
  (`DMFormula.IsSiblingClean`), computable sibling cleaning (`DMFormula.siblingClean`), and the
  pointwise truncated Subbotovskaya drop lemma (`DMFormula.min_drop_false_add_true_ge`)
  [Subbotovskaya1961].
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.PolishCounting`:
  prefix-free Polish bitstring encoding and counting bound (`card_dmFormula_eval_le`) for
  `k`-variable `DMFormula` formulas of leaf size at most `L`.
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.AdaptiveTree`:
  finite adaptive heavy-variable restriction expectation (`AdaptiveShrinkage.adaptiveExpect`),
  path state invariant (`AdaptiveShrinkage.AdaptiveStateInv`), exact uniformity under uniform
  completion (`AdaptiveShrinkage.adaptiveExpect_finishUniform`), the shrinkage supermartingale
  (`AdaptiveShrinkage.adaptiveExpect_shrinkPot_le`), and the block-survival convexity
  supermartingale (`AdaptiveShrinkage.adaptiveExpect_blockPot_le`).
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.FiniteBound`:
  formula block projection, cylinder decomposition, small-bias Johnson list-decoding, and the
  explicit-parameter one-sided agreement upper bound
  (`card_agree_kaneWilliamsB_lt_of_adaptiveShrinkage`).
* `CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.Asymptotic`:
  asymptotic parameter verification at sparse input lengths `N = n + k * ℓ`, the canonical
  `Formula signature` one-sided agreement upper bounds
  (`card_agree_kaneWilliamsB_lt_of_leafSize_lt_exp_corr` and
  `exists_kaneWilliamsRows_card_agree_lt_of_formula_leafSize_lt_exp_corr`), and the two-sided
  correlation corollary (`abs_agree_kaneWilliamsB_sub_half_lt_of_leafSize_lt_exp_corr`)
  [AlonGoldreichHastadPeralta1992], [KomargodskiRaz2013].

## Implementation notes

* Keeping each mathematical layer in its own submodule isolates pure Boolean-formula combinatorics
  (`SiblingClean`, `PolishCounting`) from real-analysis supermartingale bounds (`AdaptiveTree`),
  Kane–Williams/small-bias correlation plumbing (`FiniteBound`), and asymptotic threshold
  verification (`Asymptotic`), while this umbrella preserves a single import path for downstream
  clients.

## References

* [AlonGoldreichHastadPeralta1992]
* [KaneWilliams2016]
* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/
