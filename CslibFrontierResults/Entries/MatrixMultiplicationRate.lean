/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ConversionRate
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Laser.Symmetrize
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserLevelTwo
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaserRate

/-! # The rate of conversion of a tensor into matrix multiplication -/

register_result "matrix-multiplication-conversion-rate-bounds" where
  title := "The matrix multiplication rate lies between log Q̃ / ω and log R̃ / ω"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Proposition 3.1",
      locator := "Tag w-rate-v1 (7c02a2f5), §3, label prop:general in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.logb_asymptoticSubrank_div_le_mmRate]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le_logb_of_isDegen_unit,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.four_ninths_mul_logb_asymptoticSubrank_le_mmRate,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_mm]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-source-tensor-rate-20721 at 9165633951e78c9202b7adedd99e72d4a6e8267f \
    (https://github.com/cslib-community/cslib-frontier/pull/20721#issuecomment-7947621178). \
    Compared Definition 2.1, Proposition 3.1 and Remark 3.2 of tag w-rate-v1 (7c02a2f5) \
    with `mmRate`, `mmRate_le`, `logb_asymptoticSubrank_div_le_mmRate` and `mmRate_mm`, \
    including the Q̃(T) > 1 guard and the zero-tensor conventions."
  scope := "The source defines the rate with asymptotic degenerations; Lean takes the same \
    supremum over single degenerations of tensor powers, which the module docstring shows is \
    equal. The source's exponent is the asymptotic-rank exponent; Lean uses the circuit \
    exponent `omega K`, which equals it by `asymptoticRank_mm`. The source assumes Q̃(T) > 1 \
    for both inequalities; Lean proves both over every field without that hypothesis. The \
    source does not specify the boundary cases, which Lean settles by sSup ∅ = 0 and \
    logb 2 0 = 0: the zero tensor has an empty witness set and rate 0, and both bounds read \
    0 ≤ 0 there."

register_result "matrix-multiplication-conversion-rate-w-state" where
  title := "The W-tensor converts into matrix multiplication at rate at most 1 / ω"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Corollary 4.1 (upper bound)",
      locator := "Tag w-rate-v1 (7c02a2f5), §4, label cor:W in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le_four_ninths]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-source-tensor-rate-20721 at 9165633951e78c9202b7adedd99e72d4a6e8267f \
    (https://github.com/cslib-community/cslib-frontier/pull/20721#issuecomment-7947621178). \
    Compared the upper half of Corollary 4.1 of tag w-rate-v1 (7c02a2f5) and its \
    omega = 9/4 premise with `mmRate_wState_le` and `mmRate_wState_le_four_ninths`."
  scope := "The source assumes omega = 9/4 and states both bounds; Lean proves the upper bound \
    r(W) ≤ 1 / omega K unconditionally over every field, and r(W) ≤ 4/9 under the hypothesis \
    9/4 ≤ omega K. The lower half (4/9) h(1/3) ≤ r(W) is \
    `four_ninths_mul_binEntropy_le_mmRate_wState`, over every field and without the omega = 9/4 \
    premise; the source derives it from the asymptotic subrank of W, which is not formalized, \
    and Lean derives it from the stronger laser bound 0.427104 ≤ r(W) \
    (entry matrix-multiplication-conversion-rate-w-state-laser-sixteen)."

register_result "laser-method-zero-penalty" where
  title := "The laser method without penalty"
  topic := "algebraic complexity"
  sources := [
    { paper := LeGall2014, theorem := "Theorem 4.1, case Γ_S(P) = 0",
      locator := "arXiv:1401.7714v1, §4.1, label th:main in the source; proof in Appendix A.3" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.laserMethodZeroPenalty]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_zeroPenalty,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_productWeights]
  review := .recorded
  reviewNote := "Recorded by the authoring agent; no outside source pass yet."
  scope := "Lean proves the case Γ_S(P) = 0 only, over every commutative ring, stated as: \
    every distribution on nonzero blocks with the marginals of P has entropy at most H(P). \
    Decompositions are along the bases (label functions on the basis vectors), not arbitrary \
    direct sums. Tightness is the existence of injective integer weights with \
    a(i) + b(j) + c(k) = 0 on the support, which is the source's constant-sum condition after \
    relabelling. Values enter through \
    `LeLogValue`, the supremum of log₂ V_{ρ,N} over N, in place of the limit V_ρ; the two \
    agree by Fekete's lemma; that identification is not formalized. The source takes \
    ρ ∈ [2, 3]; Lean proves the statement for every real ρ. The source takes P on the \
    support; Lean does not ask that P be supported on nonzero blocks, since over a \
    nontrivial ring this follows from the block value bounds. Entropies are in bits."

register_result "matrix-multiplication-conversion-rate-w-state-laser-level-two" where
  title := "The W-tensor converts into matrix multiplication at rate at least 0.426125"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Theorem 5.2",
      locator := "Tag w-rate-v1 (7c02a2f5), §5, label thm:laser in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.le_mmRate_wState_levelTwo]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.div_le_mmRate_wState]
  review := .recorded
  reviewNote := "Recorded by the authoring agent; no outside source pass yet."
  scope := "The source states r(W) ≥ λ(ω') / (4 ω') for ω' ≥ ω, maximizing over weights \
    a, b, c, d ≥ 0, and r(W) ≥ 0.42612 at ω' = 9/4. Lean proves λ / (4 ρ) ≤ r(W) for ω ≤ ρ and the \
    same weights (`div_le_mmRate_wState`), for the exponent λ of the given weights rather than \
    the maximum, and 0.426125 ≤ r(W) over every field at one explicit point. The \
    zero-penalty laser method comes from product-form weights rather than the source's \
    symmetrization-and-concavity argument."

register_result "matrix-multiplication-conversion-rate-w-state-laser-sixteen" where
  title := "The W-tensor converts into matrix multiplication at rate at least 0.427104"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Theorem 5.4",
      locator := "Tag w-rate-v1 (7c02a2f5), §5, label thm:legall in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.le_mmRate_wState_sixteen]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_tpow_sixteen_wState,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.four_ninths_mul_binEntropy_le_mmRate_wState]
  review := .recorded
  reviewNote := "Recorded by the authoring agent; no outside source pass yet."
  scope := "The source proves log₂ V(CW_2^{⊗ 8}) ≥ 15.375773 and r(W) ≥ 0.427104 if ω ≤ 9/4. \
    Lean proves 15.375744 ≤ log₂ V_{9/4}(W^{⊗ 16}) with product-form distributions only (each \
    with zero penalty) and rounded rational tables, which still gives 0.427104 ≤ r(W) over \
    every field, using the proved ω ≤ 9/4. The source's second bound, r(W) ≥ 0.414293 from \
    ω < 2.371339 alone, is not formalized."
