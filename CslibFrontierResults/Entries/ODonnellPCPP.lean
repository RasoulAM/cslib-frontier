/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PCP.LocalTest.Property
import CslibFrontier.Computability.PropertyTesting.PCPP

/-!
# Collected results: Chapter 7 PCPP systems and affine-subspace testers (O'Donnell §7.2, §7.5)
-/

register_result "odonnell-pcpp-system" where
  title := "Probabilistically checkable proofs of proximity (PCPP) system interface"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Definition 7.13 (PCPP system)",
      locator := "arXiv:2105.10386v1, §7.2, printed pp. 179–180" }
  ]
  theorems := [
    Cslib.PCP.LocalTest.IsPCPP.mono,
    Cslib.PCP.LocalTest.IsPCPP.acceptProb_lt_of_far,
    Cslib.PCP.LocalTest.IsPCPP.acceptProb_le_of_far
  ]
  scope := "General finite index types ι, proof index types π, and finite alphabets Γ with \
    DecidableEq in Cslib.PCP.LocalTest.IsPCPP, matching O'Donnell Definition 7.13 together with \
    rate monotonicity and strict/weak contrapositive soundness."

register_result "odonnell-pcpp-long-code" where
  title := "3-query length-2^(2^n) PCPP for any string property"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Theorem 7.16 (3-query length-2^(2^n) PCPP)",
      locator := "arXiv:2105.10386v1, §7.2, printed pp. 180–182" }
  ]
  theorems := [
    Cslib.BitString.one_sub_two_mul_mul_hammingDist_le_one_sub_acceptProb_localCorrect,
    Cslib.BitString.isPCPP_longCodePcppTest,
    Cslib.BitString.exists_isPCPP_of_set
  ]
  scope := "All finite nonempty coordinate types ι and arbitrary string properties \
    C : Set (ι → Bool). Formalizes the 3-query, length-2^(2^|ι|) Long-Code PCPP system combining \
    dictatorSubclassTest with local-correction consistency, achieving O'Donnell's exact rejection \
    rate 1/1000."

register_result "odonnell-affine-subspace-blr-tester" where
  title := "3-query local tester for linear and affine subspace character classes"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.15 (3-query local tester for linear and affine subspace characters)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 197" }
  ]
  theorems := [
    Cslib.BitString.acceptProb_affineSubspaceBlrTest,
    Cslib.BitString.exists_hammingDist_affineSubspaceCharacters_le_of_nonneg_max,
    Cslib.BitString.isLocalTester_affineSubspaceBlrTest,
    Cslib.BitString.not_isLocalTester_affineSubspaceBlrTest_of_gt_three_fourths
  ]
  scope := "All finite coordinate types ι with DecidableEq, subspaces H : Submodule Bool \
    (ι → Bool), and shifts a : ι → Bool. Proves the exact Fourier formula \
    1/2 + 1/2 ∑_{γ ∈ a + Hᗮ} f̂(γ)^3, unconditional local testability at the sharp rejection rate \
    3/4, conditional rate 1 when some character in a + Hᗮ has nonnegative Fourier coefficient, \
    and the explicit counterexample (H = ⊤ on 𝔽₂^2, f = OR₂, rejection 9/16 = (3/4) * dist) \
    ruling out every rate lam > 3/4 (in particular Exercise 7.15(a)'s claimed rate 1 for the \
    hinted test ⟨φ_H * f, f * f⟩)."

register_result "odonnell-affine-subspace-pcpp" where
  title := "3-query length-2^n PCPP for any affine subspace of F_2^n"
  topic := "property testing"
  sources := [
    { paper := ODonnell2014,
      theorem := "Exercise 7.16 (3-query length-2^n PCPP for any affine subspace)",
      locator := "arXiv:2105.10386v1, §7.5, printed p. 197" }
  ]
  theorems := [
    Cslib.BitString.isPCPP_affineSubspacePcppTest
  ]
  scope := "All finite nonempty coordinate types ι with DecidableEq, subspaces V : Submodule Bool \
    (ι → Bool), and shifts a : ι → Bool. Formalizes the 3-query, length-2^|ι| Hadamard PCPP \
    system for affineCoset V a = {w | w + a ∈ V} combining affineSubspaceBlrTest (orthogonal V) a \
    with standard-basis local correction, achieving universal rejection rate 1/16."
