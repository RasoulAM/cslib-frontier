/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will Oursler
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.Hopfield.Modern.Attention
import CslibFrontier.MachineLearning.Hopfield.Modern.Basic
import CslibFrontier.MachineLearning.Hopfield.Modern.Jacobian

/-! # Modern continuous Hopfield networks (Ramsauer et al., ICLR 2021) -/

register_result "modern-hopfield-energy-bounds" where
  title := "Modern continuous Hopfield energy bounds"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Lemma A1",
      locator := "Appendix A.1.2 (arXiv:2008.02217v3 LaTeX source, lines 1644–1655)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.energy_nonneg,
    Cslib.MachineLearning.Hopfield.Modern.energy_le_log_add_half_sq,
    Cslib.MachineLearning.Hopfield.Modern.energy_le_two_mul_sq
  ]
  scope := "Generalized from ℝ^d with N patterns to any real inner product space E and finite \
    index type ι, with M = ‖X‖ (the Pi sup norm). Proves 0 ≤ E(ξ) for all ξ (nonempty ι, β ≠ 0), \
    E(ξ) ≤ β⁻¹ log |ι| + (1/2) ‖X‖² on convexHull ℝ (Set.range X) (0 < β; nonemptiness of ι \
    follows from membership in the convex hull), and E(ξ) ≤ 2 ‖X‖² for all ‖ξ‖ ≤ ‖X‖ (nonempty ι, \
    β ≠ 0; includes the convex hull via convexHull_min and convex_closedBall). The main-text \
    prose in Section 2 omits the domain hypothesis on E ≤ 2 M²; an inline witness in \
    Modern.Basic shows it is needed. PDF page numbers were \
    not checked; locators reference the arXiv LaTeX source."


register_result "modern-hopfield-global-convergence" where
  title := "Global convergence of the modern continuous Hopfield update rule"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Theorem 1 and Theorem 2 (Theorem A1 and Theorem A2)",
      locator := "Section 2, lines 680–687 and 706–721, and Appendix A.1.4, lines 1821–1828 and \
        2022–2037 (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.exists_fixedPoint_tendsto_energy,
    Cslib.MachineLearning.Hopfield.Modern.global_convergence,
    Cslib.MachineLearning.Hopfield.Modern.tendsto_norm_iterate_succ_sub
  ]
  corollaries := [
    Cslib.MachineLearning.Hopfield.Modern.antitone_energy_iterate,
    Cslib.MachineLearning.Hopfield.Modern.mem_fixedPoints_update_iff_gradient_eq_zero
  ]
  scope := "For any real inner product space E (no completeness required), nonempty finite index \
    type ι, 0 < β, and initial state ξ₀ : E, the energy along ξ^t = (update β X)^[t] ξ₀ is \
    antitone (from the Appendix A.1.4 CCCP proof) and converges to E* = E(ξ*) for some fixed \
    point ξ*, ‖ξ^{t+1} - ξ^t‖ → 0 (proved for all finite ι and 0 ≤ β in \
    tendsto_norm_iterate_succ_sub), the cluster-point set {y | MapClusterPt y atTop ξ} is compact \
    and connected (hence nonempty) inside stationaryLevelSet β X E* (strengthening the source's \
    disjunction between convergence and a connected compact limit-point set), and if \
    stationaryLevelSet β X E* is finite then ξ^t converges to a point in it. Fixed points \
    coincide with gradient-zero critical points when E is complete and β ≠ 0 \
    (mem_fixedPoints_update_iff_gradient_eq_zero). PDF page numbers were not checked."


register_result "modern-hopfield-jacobian-bounds" where
  title := "Jacobian spectral-norm bounds and unique global fixed point for modern Hopfield \
    networks (corrected domain guards)"
  topic := "statistical learning"
  original := true
  sources := [
    { paper := Ramsauer2021,
      theorem := "Lemma A2 and Lemma A3 (background; corrected variant)",
      locator := "Appendix A.1.5, lines 2170–2191 and 2359–2368 (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.hasFDerivAt_update,
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_two_mul,
    Cslib.MachineLearning.Hopfield.Modern.opNorm_patternMapAdj_sq_le,
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_softmax_ge_of_le_half,
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_softmax_ge,
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_lt_of_softmax_ge,
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_maxDistToMean,
    Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_of_maxDistToMean
  ]
  corollaries := [
    Cslib.MachineLearning.Hopfield.Modern.norm_jacobian_le_of_center,
    Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_of_center
  ]
  scope := "Independent/corrected formulation of Ramsauer et al. Lemmas A2 and A3 on any real \
    inner product space E (no completeness required), with M = ‖X‖ the Pi sup norm (distinct from \
    the spectral norm ‖X‖₂ = ‖patternMapAdj X‖). Restores conditions omitted or overstated in the \
    source, with inline counterexample witnesses in Modern.Jacobian for the \
    two main defects: (1) Lemma A2's quadratic bound \
    ‖J‖ ≤ 2 β |ι| ‖X‖² (ε - ε²) requires ε ≤ 1/2 (fails at ε = 3/4), while the linear bound \
    ≤ 2 β |ι| ‖X‖² ε holds for all ε with 1 - ε ≤ p_i, and the strict bound < 2 β |ι| ‖X‖² ε \
    additionally restores the degenerate strictness guards 0 < ‖X‖ and 0 < ε alongside 0 < β; \
    (2) Lemma A3 states a unique fixed point 'in each compact set' when β m_max² < 1, which fails \
    for non-invariant compact sets (e.g. {2}), so uniqueness and global orbit convergence are \
    proved on all of E (and generalized to arbitrary centers in the corollaries). PDF page \
    numbers were not checked."


register_result "modern-hopfield-transformer-attention" where
  title := "Batched modern continuous Hopfield update as scaled dot-product attention"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Eq. (10) (Transformer attention identity)",
      locator := "Section 2, lines 847–867, and Appendix A.4, lines 6962–6984 \
        (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.batchedUpdate_eq_attention
  ]
  scope := "Exact matrix identity over arbitrary finite index types (for summed dimensions) and \
    arbitrary inverse temperature β : ℝ (specializing to β = 1 / √|ιK| for nonempty ιK), with \
    factored values V = Y * W_K * W_V as in Eq. (10). Does not cover unfactored value matrices \
    or multi-head concatenation. PDF page numbers were not checked."
