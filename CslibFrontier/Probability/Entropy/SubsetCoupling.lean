/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Foundations.Data.Finset.Submodular
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.Shearer

/-!
# Mutual information across a coordinate partition

For finite alphabets, the information shared by a subtuple and its complement is a
submodular function. Averaging over all subsets of a fixed size therefore gives a decreasing
sequence after division by the subset size.

## Main results

* `Cslib.Probability.PMF.isSubmodular_subsetCoupling` proves submodularity.
* `Cslib.Probability.PMF.mul_expect_subsetCoupling_succ_le` gives the normalized comparison.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 19, Example 1.5.
  This is the finite-alphabet case.
-/

public section

namespace Cslib.Probability.PMF

open _root_.Finset Cslib.Algorithms.Lean.Submodular

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Finite (α i)]

/-- Mutual information in bits between the coordinates in a set and those outside it. -/
noncomputable def subsetCoupling (P : PMF (∀ i, α i)) (s : Finset ι) : ℝ :=
  mutualInfo (P.map fun x => (s.restrict x, sᶜ.restrict x))

/-- The two restricted tuples together recover the original tuple. -/
theorem subsetCoupling_eq (P : PMF (∀ i, α i)) (s : Finset ι) :
    subsetCoupling P s = entropy (P.map s.restrict) + entropy (P.map sᶜ.restrict) - entropy P := by
  have hi : Function.Injective (fun x : ∀ i, α i => (s.restrict x, sᶜ.restrict x)) := by
    intro x y h
    funext i
    by_cases hs : i ∈ s
    · exact congrFun (congrArg Prod.fst h) ⟨i, hs⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_compl.mpr hs⟩
  simp only [subsetCoupling, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    conditionalEntropy, PMF.map_comp, Function.comp_def, entropy_map_of_injective P hi]
  ring

/-- For a finite-alphabet vector, the information shared across a partition is submodular. -/
theorem isSubmodular_subsetCoupling (P : PMF (∀ i, α i)) : IsSubmodular (subsetCoupling P) := by
  intro s t
  let H (u : Finset ι) := entropy (P.map u.restrict)
  have he (u) : subsetCoupling P u = H u + H uᶜ - entropy P := subsetCoupling_eq P u
  have hf : IsSubmodular H := isSubmodular_entropy_map_restrict P
  simp only [he, Finset.compl_union, Finset.compl_inter]
  linarith [hf s t, hf sᶜ tᶜ]

/-- The coupling vanishes at the top level because the other side has no coordinates. -/
@[simp] theorem subsetCoupling_univ (P : PMF (∀ i, α i)) : subsetCoupling P univ = 0 := by
  rw [subsetCoupling_eq, Finset.compl_univ, entropy_map_restrict_univ,
    add_sub_cancel_left]
  exact (entropy_eq_zero_iff _).mpr fun _ _ _ _ => Subsingleton.elim _ _

/-- Han's per-coordinate comparison for average subset coupling with finite alphabets.
For positive sizes the denominators are cleared in the adjacent inequalities. -/
theorem mul_expect_subsetCoupling_succ_le (P : PMF (∀ i, α i)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    (k : ℝ) * (univ.powersetCard (k + 1)).expect (subsetCoupling P) ≤
      (k + 1 : ℝ) * (univ.powersetCard k).expect (subsetCoupling P) :=
  mul_expect_powersetCard_succ_le (isSubmodular_subsetCoupling P) (mutualInfo_nonneg _) hk

end Cslib.Probability.PMF
