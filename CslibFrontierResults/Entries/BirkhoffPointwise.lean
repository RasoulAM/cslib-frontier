/-
Copyright (c) 2026 Maya Kaczorowski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maya Kaczorowski
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Dynamics.BirkhoffSum.Pointwise

/-!
# Collected results: Birkhoff's pointwise ergodic theorem
-/

register_result "birkhoff-pointwise-ergodic-theorem" where
  title := "Birkhoff averages of an integrable function converge almost everywhere and in L¹"
  topic := "probability"
  sources := [
    { paper := EinsiedlerWard2011, theorem := "Theorem 2.30",
      locator := "§2.6.4, p. 44; first proof, §2.6.5, pp. 45–46; Theorem 2.24 on p. 38" }
  ]
  theorems := [
    Cslib.ForMathlib.MeasureTheory.MeasurePreserving.ae_tendsto_birkhoffAverage,
    Cslib.ForMathlib.Ergodic.ae_tendsto_birkhoffAverage_integral
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    Lean statements in Pointwise.lean:265 and :314 are internally clean and non-vacuous, but \
    EinsiedlerWard2011 (Springer GTM 259, doi:10.1007/978-0-85729-021-2) is paywalled and could \
    not be inspected directly. Not yet verified."
  scope := "A measure-preserving map T, defined everywhere, of a finite measure space; the source \
    works with probability spaces (Definition 2.1). The ergodic clause is stated for probability \
    spaces, as in the source; Mathlib's Ergodic is equivalent to Definition 2.13 by \
    Proposition 2.14. f is real-valued, as in the source's L¹_μ convention (p. 15); the \
    complex-valued case is not stated. The statement is function-level: an integrable f' with \
    f' ∘ T = f' almost everywhere (the source's f^* may be infinite on a null set), \
    almost-everywhere and L¹ convergence, and ∫ f' = ∫ f. The main clause follows the source's \
    first proof, with two changes of presentation: in place of the lim sup and lim inf f^* and \
    f_*, it uses the sets of points whose averages are frequently above, or frequently below, a \
    rational, which are exactly T-invariant by (2.21); and Theorem 2.24's clause for invariant \
    sets is obtained from Mathlib's maximal ergodic theorem (setIntegral_birkhoffSumSup_nonneg) \
    applied to the measure restricted to the invariant set. The L¹ limit comes from Corollary \
    2.22 (mean-ergodic-theorem-l1), and Corollary A.12 is Mathlib's \
    TendstoInMeasure.exists_seq_tendsto_ae. The first proof does not argue the ergodic clause; \
    it follows from Mathlib's Ergodic.ae_eq_const_of_ae_eq_comp₀ (Proposition 2.14(5)). The \
    open mathlib4#42078 proves a stronger form (normed-space values, limit the conditional \
    expectation onto the invariant σ-algebra) by a different route; this entry does not compete \
    with it."
