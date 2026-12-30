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
import CslibFrontier.MachineLearning.Hopfield.Modern.Retrieval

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

register_result "modern-hopfield-local-storage" where
  title := "Local invariance, contraction, and fixed-point storage for well-separated patterns"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Lemmas A5, A6, and A7, and unnumbered storage criterion (Definition 5, master \
        inequality)",
      locator := "Appendix A.1.5, lines 2900–2914, 2984–2995, 3165–3176, and Appendix A.1.6, \
        lines 4444–4504 (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.update_mapsTo_patternBall,
    Cslib.MachineLearning.Hopfield.Modern.exists_lipschitzOnWith_lt_one_patternBall,
    Cslib.MachineLearning.Hopfield.Modern.existsUnique_fixedPoint_in_patternBall,
    Cslib.MachineLearning.Hopfield.Modern.isPatternStored_of_sep,
    Cslib.MachineLearning.Hopfield.Modern.isPatternStored_of_master
  ]
  scope := "For any real inner product space E (no completeness required), nontrivial finite \
    index type ι (|ι| ≥ 2), 0 < β, and 0 < ‖X‖ with M = ‖X‖ the Pi sup norm (both positivity \
    bounds derived from the strict lower bound in the two storage criteria), proves invariance, \
    strict contraction (covering both r ≤ 1/2 and r > 1/2 for r = 1 / (2 |ι| β ‖X‖²)), and a \
    unique attracting fixed point in patternBall β X i of radius 1 / (β |ι| ‖X‖) (strengthening \
    Lemma A7's existence statement), plus IsPatternStored β X (patternBall β X) i (including \
    disjointness of patternBall β X i from patternBall β X j for all j ≠ i) under \
    1 < 2 (|ι| - 1) |ι| β ‖X‖² (or the relaxed bound 1 < 2 |ι|² β ‖X‖² for the master \
    inequality). IsPatternStored allows arbitrary set families S with ∀ j, X j ∈ S j; both \
    storage theorems instantiate S with the positive-radius closed balls patternBall β X. \
    Theorem 3 / A5 (random-pattern exponential storage capacity) is not included in this entry. \
    PDF page numbers were not checked."

register_result "modern-hopfield-one-update-retrieval" where
  title := "One-update retrieval for modern continuous Hopfield networks"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Theorem 4 (Theorem A8)",
      locator := "Section 2, Eqs. (6)–(7), lines 790–806, and Appendix A.1.6, lines 5407–5424 \
        (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.one_update_retrieval,
    Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_fixedPoint_lt
  ]
  scope := "For nontrivial finite index type ι (|ι| ≥ 2), M = ‖X‖ (the Pi sup norm), any fixed \
    point x_star of update β X, and any query ξ: one_update_retrieval assumes [CompleteSpace E] \
    (for the Bochner-integral mean-value Jacobian meanJacobian) and 0 ≤ β, proving both Eqs. (6) \
    and (7); norm_update_sub_fixedPoint_lt drops [CompleteSpace E] and inverts Eqs. (6)–(7) into \
    an explicit logarithmic separation threshold (formalizing the source's 'sufficient large Δ_i' \
    clause) guaranteeing ‖update β X ξ - x_star‖ < ε for 0 < β, 0 < ε, and 0 < ‖X‖ (with 0 < ‖X‖ \
    and ξ ≠ x_star guarding Real.log from 0; X = 0 is trivial). For |ι| = 1 the separation Δ_i is \
    undefined and update β X is constant. PDF page numbers were not checked."

register_result "modern-hopfield-retrieval-error" where
  title := "Exponentially small retrieval error for modern continuous Hopfield networks"
  topic := "statistical learning"
  sources := [
    { paper := Ramsauer2021,
      theorem := "Theorem 5 (Theorem A9)",
      locator := "Section 2, Eqs. (8)–(9), lines 812–827, and Appendix A.1.6, lines 5494–5510 \
        (arXiv:2008.02217v3 LaTeX source)" }
  ]
  theorems := [
    Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_pattern_le_max,
    Cslib.MachineLearning.Hopfield.Modern.norm_update_sub_pattern_le_exp,
    Cslib.MachineLearning.Hopfield.Modern.norm_sub_fixedPoint_le_exp
  ]
  scope := "For any real inner product space E, nontrivial finite index type ι (|ι| ≥ 2), and \
    M = ‖X‖ (the Pi sup norm), proves Eq. (8) for 0 ≤ β and arbitrary x_star (no fixed-point \
    assumption needed; derived from the sharper norm_update_sub_pattern_le, which omits x_star) \
    and Eq. (9) for 0 < β and 0 < ‖X‖. Because both Eq. (9) and Theorem A9 print ‖x_i - x_i*‖ on \
    the left-hand side while introducing the bound for the retrieval error ‖f(ξ) - x_i‖, both \
    ‖update β X ξ - X i‖ (for ‖X i - ξ‖ ≤ 1 / (2 β ‖X‖)) and ‖X i - x_star‖ (for a fixed point \
    x_star with ‖X i - x_star‖ ≤ 1 / (2 β ‖X‖)) are proved. PDF page numbers were not checked."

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
