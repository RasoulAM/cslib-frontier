/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.MeanErgodicL1

/-!
# Collected results: the mean ergodic theorem in `L¹`
-/

register_result "mean-ergodic-theorem-l1" where
  title := "Birkhoff averages of an integrable function converge in L¹ to an invariant function"
  topic := "probability"
  sources := [
    { paper := EinsiedlerWard2011, theorem := "Corollary 2.22",
      locator := "§2.5, p. 35; Theorem 2.21 on pp. 32–33" }
  ]
  theorems := [
    Cslib.ForMathlib.MeasureTheory.MeasurePreserving.exists_tendsto_birkhoffAverage_L1
  ]
  corollaries := [
    Cslib.ForMathlib.MeasureTheory.MeasurePreserving.eLpNorm_birkhoffAverage_le
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Lean statements in MeanErgodicL1.lean:134 and :62 are internally clean and non-vacuous, but \
    EinsiedlerWard2011 (Springer GTM 259, doi:10.1007/978-0-85729-021-2) is paywalled and could \
    not be inspected directly. Not yet verified."
  scope := "A measure-preserving map T, defined everywhere, of a finite measure space; the source \
    works with probability spaces (Definition 2.1), and finiteness cannot be dropped. f is \
    real-valued, as in the source's L¹_μ convention (p. 15); the complex-valued case \
    is not stated. The conclusion is stated for functions: an integrable f' with f' ∘ T = f' \
    almost everywhere and ‖Aₙ f - f'‖₁ → 0. The proof follows the source: von Neumann's \
    Theorem 2.21 (Mathlib's ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection) for \
    bounded functions, here simple functions, then density in L¹; invariance from \
    ‖Aₙ f ∘ T - Aₙ f‖₁ ≤ 2‖f‖₁/n (p. 36). The source's side claim that the L² limit of a bounded \
    function is bounded is not needed and not proved."
