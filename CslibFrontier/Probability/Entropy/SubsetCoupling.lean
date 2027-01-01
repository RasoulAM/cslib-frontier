/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.Extended
public import CslibFrontier.Foundations.Data.Finset.Submodular
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.Shearer

/-!
# Mutual information across a coordinate partition

For countable alphabets, the information shared by a subtuple and its complement is a
submodular function. Averaging over all subsets of a fixed size therefore gives a decreasing
sequence after division by the subset size.

## Main results

* `Cslib.Probability.PMF.isSubmodular_subsetCoupling` proves submodularity.
* `Cslib.Probability.PMF.mul_expect_subsetCoupling_succ_le` gives the normalized comparison.

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 19, Example 1.5.
  All coordinates may have countably infinite alphabets.
-/

public section

namespace Cslib.Probability.PMF

open _root_.Finset Cslib.Algorithms.Lean.Submodular

open Filter Topology
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- Information in bits shared by a set of coordinates and its complement. -/
noncomputable def subsetCoupling (P : PMF (∀ i, α i)) (s : Finset ι) : ℝ≥0∞ :=
  extendedMutualInfo (P.map fun x => (s.restrict x, sᶜ.restrict x))

section Finite

variable [∀ i, Finite (α i)]

private noncomputable def finiteCoupling (P : PMF (∀ i, α i)) (s : Finset ι) : ℝ :=
  mutualInfo (P.map fun x => (s.restrict x, sᶜ.restrict x))

/-- The two restricted tuples together recover the original tuple. -/
private theorem finiteCoupling_eq (P : PMF (∀ i, α i)) (s : Finset ι) :
    finiteCoupling P s = entropy (P.map s.restrict) + entropy (P.map sᶜ.restrict) - entropy P := by
  have hi : Function.Injective (fun x : ∀ i, α i => (s.restrict x, sᶜ.restrict x)) := by
    intro x y h
    funext i
    by_cases hs : i ∈ s
    · exact congrFun (congrArg Prod.fst h) ⟨i, hs⟩
    · exact congrFun (congrArg Prod.snd h) ⟨i, mem_compl.mpr hs⟩
  simp only [finiteCoupling, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    conditionalEntropy, PMF.map_comp, Function.comp_def, entropy_map_of_injective P hi]
  ring

/-- For a finite-alphabet vector, the information shared across a partition is submodular. -/
private theorem isSubmodular_finiteCoupling (P : PMF (∀ i, α i)) :
    IsSubmodular (finiteCoupling P) := by
  intro s t
  let H (u : Finset ι) := entropy (P.map u.restrict)
  have he (u) : finiteCoupling P u = H u + H uᶜ - entropy P := finiteCoupling_eq P u
  have hf : IsSubmodular H := isSubmodular_entropy_map_restrict P
  simp only [he, Finset.compl_union, Finset.compl_inter]
  linarith [hf s t, hf sᶜ tᶜ]

end Finite

section Approximation

variable [∀ i, Encodable (α i)]

private noncomputable def truncate (n : ℕ) (i : ι) (x : α i) : Fin (n + 1) :=
  ⟨min (Encodable.encode (α := α i) x) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private noncomputable def cut (s : Finset ι) (n : ℕ) (x : ∀ i : s, α i) : s → Fin (n + 1) :=
  fun i => truncate (α := α) n i (x i)

omit [DecidableEq ι] [Fintype ι] in
private lemma separates (s : Finset ι) (x : ∀ i : s, α i) :
    ∀ᶠ n in atTop, ∀ y, cut s n y = cut s n x → y = x := by
  have hh (i : s) := eventually_gt_atTop (Encodable.encode (x i))
  filter_upwards [eventually_all.mpr hh] with n hn y hy
  funext i
  have he := congrArg Fin.val (congrFun hy i)
  simp only [cut, truncate, min_eq_left (hn i).le] at he
  have := hn i
  exact Encodable.encode_injective (by omega)

private lemma approx (P : PMF (∀ i, α i)) (s : Finset ι) :
    Tendsto (fun n => ENNReal.ofReal (finiteCoupling
      (P.map fun x i => truncate (α := α) n i (x i)) s)) atTop (𝓝 (subsetCoupling P s)) := by
  have h := tendsto_extendedMutualInfo_map
    (P.map fun x => (s.restrict x, sᶜ.restrict x)) (cut s) (cut sᶜ) (separates s) (separates sᶜ)
  simp only [finiteCoupling, ← extendedMutualInfo_eq_ofReal, PMF.map_comp]
  simp only [PMF.map_comp] at h
  exact h

end Approximation

/-- Information across a partition is submodular even with infinite marginal entropies. -/
theorem isSubmodular_subsetCoupling [∀ i, Countable (α i)] (P : PMF (∀ i, α i)) :
    IsSubmodular (subsetCoupling P) := by
  let : ∀ i, Encodable (α i) := fun _ => Encodable.ofCountable _
  intro s t
  refine le_of_tendsto_of_tendsto ((approx P (s ∪ t)).add (approx P (s ∩ t)))
    ((approx P s).add (approx P t)) (.of_forall fun n => ?_)
  have hn (u) : 0 ≤ finiteCoupling (P.map fun x i => truncate (α := α) n i (x i)) u :=
    mutualInfo_nonneg _
  dsimp only
  rw [← ENNReal.ofReal_add (hn _) (hn _), ← ENNReal.ofReal_add (hn _) (hn _)]
  exact ENNReal.ofReal_le_ofReal (isSubmodular_finiteCoupling _ s t)

/-- The coupling vanishes when the complement has no coordinates. -/
@[simp] theorem subsetCoupling_univ (P : PMF (∀ i, α i)) :
    subsetCoupling P univ = 0 := by
  unfold subsetCoupling extendedMutualInfo
  rw [Finset.compl_univ, MutualInformation.klDivBits_eq_zero_iff]
  apply map_injective Prod.fst_injective
  exact (isCoupling_indepCoupling _ _).1.symm

/-- Han's per-coordinate comparison for average subset coupling on discrete alphabets.
For positive sizes the denominators are cleared in the adjacent inequalities. -/
theorem mul_expect_subsetCoupling_succ_le [∀ i, Countable (α i)] (P : PMF (∀ i, α i)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    (k : ℝ≥0∞) * ((∑ s ∈ univ.powersetCard (k + 1), subsetCoupling P s) /
      (Fintype.card ι).choose (k + 1)) ≤
    (k + 1 : ℝ≥0∞) * ((∑ s ∈ univ.powersetCard k, subsetCoupling P s) /
      (Fintype.card ι).choose k) :=
  mul_sum_div_choose_succ_le _ (isSubmodular_subsetCoupling P) hk

end Cslib.Probability.PMF
