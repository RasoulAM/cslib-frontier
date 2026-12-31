/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Communication.KarchmerWigderson.Entropy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Quotient
import CslibFrontier.Probability.Entropy.Submodularity
import CslibFrontier.Probability.Entropy.Sumset
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.Shearer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Probability.Entropy.Submodularity`

Concrete small-`n` non-vacuity and failing-control witnesses:
1. Strict and tight coordinate-subset entropy submodularity and Han's chain on `BitString 3` (`𝔽₂³`)
   using the 4-element even-weight code verified by `decide`.
2. Separating CMI witnesses: strict submodularity under conditional independence given the target
   (`I(X₁; X₂ | Y) = 0`), contrasted with strict supermodularity for XOR parity `Y = X₁ ^^ X₂` of
   independent coins (`S ↦ I(X_S; Y)`).
3. `𝔽₂ⁿ` linear subspace rank cap and uniform attainment (`dualProj` and `boolDualProj`),
   rank-1 matrix cap (`entropy_map_mulVecLin_le_rank`), and Madiman sumset submodularity.
4. Concrete 2-bit `KWProtocol (Fin 2)` verified by `decide` exercising
   `conditionalEntropy_kwLeaf_add_restrict_le`,
   `prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo`, and
   `isSubmodular_conditionalEntropy_map_restrict` at protocol leaves.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.EntropySubmodularity

open Finset Cslib Cslib.Algorithms.Lean.Submodular Cslib.BitString Cslib.Communication
open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Even-weight code on `BitString 3` (`𝔽₂³`) submodularity and Han's chain -/

/-- The 4-element even-weight subspace of `BitString 3`. -/
def evenCode3 : Finset (BitString 3) :=
  Finset.univ.filter fun x => parity 3 x = false

theorem evenCode3_nonempty : evenCode3.Nonempty := by decide

theorem evenCode3_card : evenCode3.card = 4 := by decide

example : evenCode3.card = 4 ∧ (Finset.univ : Finset (Fin 3)).card = 3 := by decide

/-- Uniform distribution on `evenCode3`. -/
noncomputable def evenCode3PMF : PMF (BitString 3) :=
  uniformOfFinset evenCode3 evenCode3_nonempty

/-- `evenCode3PMF` has exact Shannon entropy `2` bits. -/
theorem entropy_evenCode3PMF : entropy evenCode3PMF = 2 := by
  rw [evenCode3PMF, entropy_uniformOfFinset evenCode3 evenCode3_nonempty, evenCode3_card]
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_two_pow]
  norm_num

/-- Submodularity holds on `evenCode3PMF` (verified instance of `isSubmodular_entropy_map_restrict`)
and satisfies Han's chain between sizes `2` and `3`. -/
theorem evenCode3_submodular_and_han :
    entropy (evenCode3PMF.map ({0, 1} ∪ {0, 2} : Finset (Fin 3)).restrict) +
        entropy (evenCode3PMF.map ({0, 1} ∩ {0, 2} : Finset (Fin 3)).restrict) ≤
      entropy (evenCode3PMF.map ({0, 1} : Finset (Fin 3)).restrict) +
        entropy (evenCode3PMF.map ({0, 2} : Finset (Fin 3)).restrict) ∧
    (∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3,
          entropy (evenCode3PMF.map T.restrict)) /
        ((3 : ℝ) * (Nat.choose 3 3 : ℝ)) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
          entropy (evenCode3PMF.map S.restrict)) /
        ((2 : ℝ) * (Nat.choose 3 2 : ℝ)) := by
  refine ⟨isSubmodular_entropy_map_restrict evenCode3PMF {0, 1} {0, 2}, ?_⟩
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
    han_chain_powersetCard evenCode3PMF (k := 2) (by decide) (by decide)

/-! ### 2. Separating CMI submodularity vs supermodularity witnesses -/

/-- Conditional-independence CMI submodularity witness: for `Y ~ Unif(Bool)` and copied bits
`X = (Y, Y)`, `I(X_S; Y)` is strictly submodular:
`I(X_{0,1}; Y) + I(X_∅; Y) = 1 < 2 = I(X_0; Y) + I(X_1; Y)`. -/
theorem cmi_copied_bits_strict_submodular :
    let ν := uniformOfFintype Bool
    let X : Bool → BitString 2 := fun y _ => y
    let Y : Bool → Bool := id
    condMutualInfo (ν.map fun y => ((), ({0, 1} : Finset (Fin 2)).restrict (X y), Y y)) +
        condMutualInfo (ν.map fun y => ((), (∅ : Finset (Fin 2)).restrict (X y), Y y)) <
      condMutualInfo (ν.map fun y => ((), ({0} : Finset (Fin 2)).restrict (X y), Y y)) +
        condMutualInfo (ν.map fun y => ((), ({1} : Finset (Fin 2)).restrict (X y), Y y)) := by
  intro ν X Y
  have hSub (S : Finset (Fin 2)) (hne : S.Nonempty) :
      condMutualInfo (ν.map fun y => ((), S.restrict (X y), Y y)) = 1 := by
    obtain ⟨i0, hi0⟩ := hne
    have hX : entropy (ν.map fun y => ((), S.restrict (X y))) = 1 := by
      have hinj : Function.Injective (fun y : Bool => ((), S.restrict (X y))) :=
        fun _ _ hab => congrFun (congrArg Prod.snd hab) ⟨i0, hi0⟩
      rw [entropy_map_of_injective ν hinj, entropy_uniform, Fintype.card_bool]
      norm_num [Real.logb_self_eq_one one_lt_two]
    have hXY : entropy (ν.map fun y => ((), S.restrict (X y), Y y)) = 1 := by
      have hinj : Function.Injective (fun y : Bool => ((), S.restrict (X y), Y y)) :=
        fun _ _ hab => congrArg (fun ⟨_, _, y⟩ => y) hab
      rw [entropy_map_of_injective ν hinj, entropy_uniform, Fintype.card_bool]
      norm_num [Real.logb_self_eq_one one_lt_two]
    have hY : entropy (ν.map fun y => ((), Y y)) = 1 := by
      dsimp only [Y, id]
      rw [entropy_map_of_injective ν (Prod.mk_right_injective ()), entropy_uniform,
        Fintype.card_bool]
      norm_num [Real.logb_self_eq_one one_lt_two]
    have hC : entropy (ν.map fun _ => ()) = 0 :=
      (entropy_eq_zero_iff _).2 fun _ _ _ _ => Subsingleton.elim _ _
    rw [condMutualInfo_map, hX, hY, hXY, hC]
    ring
  have hEmpty :
      condMutualInfo (ν.map fun y => ((), (∅ : Finset (Fin 2)).restrict (X y), Y y)) = 0 := by
    rw [condMutualInfo_map_swap]
    exact condMutualInfo_map_eq_zero_of_determined ν (fun _ => ()) Y
      (fun y => (∅ : Finset (Fin 2)).restrict (X y))
      (fun _ i => absurd i.property (Finset.notMem_empty i.val))
      (fun _ _ => funext fun i => absurd i.property (Finset.notMem_empty i.val))
  rw [hSub {0, 1} (by decide), hEmpty, hSub {0} (by decide), hSub {1} (by decide)]
  norm_num

/-- Copied-bits CMI also directly satisfies `isSubmodular_condMutualInfo_restrict`. -/
theorem cmi_copied_bits_isSubmodular :
    let ν := uniformOfFintype Bool
    let X : Bool → BitString 2 := fun y _ => y
    let Y : Bool → Bool := id
    IsSubmodular (fun S : Finset (Fin 2) =>
      condMutualInfo (ν.map fun y => ((), S.restrict (X y), Y y))) := by
  intro ν X Y
  refine isSubmodular_condMutualInfo_restrict ν X Y (fun _ => ()) fun S T => ?_
  refine condMutualInfo_map_eq_zero_of_determined ν
    (fun y => (((), Y y), (S ∩ T).restrict (X y)))
    (fun y => (S \ T).restrict (X y)) (fun y => (T \ S).restrict (X y))
    (fun ⟨⟨_, y⟩, _⟩ _ => y) fun y _ => funext fun _ => rfl

/-- Supermodular control for CMI without conditional independence: for independent bits
`(X₀, X₁) ~ U_{𝔽₂²}` and `Y = X₀ ^^ X₁`, `S ↦ I(X_S; Y)` satisfies supermodularity. -/
theorem cmi_xor_parity_supermodular_control :
    let ν := uniformOfFintype (BitString 2)
    let Y : BitString 2 → Bool := fun x => parity 2 x
    mutualInfo (ν.map fun x => (({0} : Finset (Fin 2)).restrict x, Y x)) +
        mutualInfo (ν.map fun x => (({1} : Finset (Fin 2)).restrict x, Y x)) ≤
      mutualInfo (ν.map fun x => (({0, 1} : Finset (Fin 2)).restrict x, Y x)) +
        mutualInfo (ν.map fun x => (({0} ∩ {1} : Finset (Fin 2)).restrict x, Y x)) := by
  intro ν Y
  have hpi : ν.map id = Cslib.Probability.PMF.pi (fun _ : Fin 2 => uniformOfFintype Bool) := by
    rw [PMF.map_id]
    exact (pi_uniformOfFintype (ι := Fin 2) (α := fun _ => Bool)).symm
  rw [show ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} by decide]
  exact mutualInfo_pi_restrict_supermodular ν id Y _ hpi {0} {1}

/-- Failing control for unconditional CMI submodularity: for `(X₀, X₁) ~ U_{𝔽₂²}` and
`Y = X₀ ^^ X₁`, `I(X₀; Y) + I(X₁; Y) = 0 < 1 = I(X_{0,1}; Y) + I(X_∅; Y)` strictly violates
submodularity. -/
theorem cmi_xor_parity_strict_supermodular_control :
    let ν := uniformOfFintype (BitString 2)
    let Y : BitString 2 → Bool := fun x => parity 2 x
    mutualInfo (ν.map fun x => (({0} : Finset (Fin 2)).restrict x, Y x)) +
        mutualInfo (ν.map fun x => (({1} : Finset (Fin 2)).restrict x, Y x)) <
      mutualInfo (ν.map fun x => (({0, 1} : Finset (Fin 2)).restrict x, Y x)) +
        mutualInfo (ν.map fun x => (({0} ∩ {1} : Finset (Fin 2)).restrict x, Y x)) := by
  intro ν Y
  have hν : entropy ν = 2 := by
    have hc : Fintype.card (BitString 2) = 4 := by decide
    rw [entropy_uniform, hc, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_two_pow]
    norm_num
  have hY_le : entropy (ν.map Y) ≤ 1 := by
    have h := entropy_le_log_card (ν.map Y)
    rw [Fintype.card_bool] at h
    simpa only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using h
  have hS_le (i : Fin 2) : entropy (ν.map ({i} : Finset (Fin 2)).restrict) ≤ 1 := by
    have h := entropy_le_log_card (ν.map ({i} : Finset (Fin 2)).restrict)
    have hc : Fintype.card (∀ j : ↥({i} : Finset (Fin 2)), Bool) = 2 := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hc] at h
    simpa only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] using h
  have hpar : ∀ x₁ x₂ : BitString 2,
      (x₁ 0 = x₂ 0 ∧ parity 2 x₁ = parity 2 x₂ → x₁ = x₂) ∧
      (x₁ 1 = x₂ 1 ∧ parity 2 x₁ = parity 2 x₂ → x₁ = x₂) := by decide
  have hpair (i : Fin 2) :
      entropy (ν.map fun x => (({i} : Finset (Fin 2)).restrict x, Y x)) = 2 := by
    have hinj : Function.Injective
        (fun x : BitString 2 => (({i} : Finset (Fin 2)).restrict x, Y x)) := by
      intro x₁ x₂ h
      have hi : x₁ i = x₂ i := congrFun (congrArg Prod.fst h) ⟨i, Finset.mem_singleton_self i⟩
      have hp : parity 2 x₁ = parity 2 x₂ := congrArg Prod.snd h
      match i with
      | ⟨0, _⟩ => exact (hpar x₁ x₂).1 ⟨hi, hp⟩
      | ⟨1, _⟩ => exact (hpar x₁ x₂).2 ⟨hi, hp⟩
    rw [entropy_map_of_injective ν hinj, hν]
  have hmi_le (i : Fin 2) :
      mutualInfo (ν.map fun x => (({i} : Finset (Fin 2)).restrict x, Y x)) ≤ 0 := by
    rw [mutualInfo_map, hpair i]
    linarith [hS_le i, hY_le]
  have hY_ge : 1 ≤ entropy (ν.map Y) := by
    have hnn := mutualInfo_nonneg (ν.map fun x => (({0} : Finset (Fin 2)).restrict x, Y x))
    rw [mutualInfo_map, hpair 0] at hnn
    linarith [hS_le 0]
  have hmem01 : ∀ i : Fin 2, i ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have h01 : entropy (ν.map ({0, 1} : Finset (Fin 2)).restrict) = 2 := by
    rw [entropy_map_of_injective ν (fun _ _ h => funext fun i => congrFun h ⟨i, hmem01 i⟩), hν]
  have hpair01 : entropy (ν.map fun x => (({0, 1} : Finset (Fin 2)).restrict x, Y x)) = 2 := by
    rw [entropy_map_of_injective ν
      (fun _ _ h => funext fun i => congrFun (congrArg Prod.fst h) ⟨i, hmem01 i⟩), hν]
  have hmi01 : 1 ≤ mutualInfo (ν.map fun x => (({0, 1} : Finset (Fin 2)).restrict x, Y x)) := by
    rw [mutualInfo_map, h01, hpair01]
    linarith
  have hmiE : 0 ≤ mutualInfo (ν.map fun x => (({0} ∩ {1} : Finset (Fin 2)).restrict x, Y x)) :=
    mutualInfo_nonneg _
  linarith [hmi_le 0, hmi_le 1]

/-! ### 3. `𝔽₂ⁿ` dual-projection, matrix rank, and Madiman sumset submodularity -/

/-- Uniform law on `Fin 2 → ZMod 2` attains exact subspace dimension `2` on `⊤` and obeys
subspace submodularity. -/
theorem zmod2_dualProj_witness :
    entropy ((uniformOfFintype (Fin 2 → ZMod 2)).map (dualProj ⊤)) = 2 ∧
    ∀ V W : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      entropy ((uniformOfFintype (Fin 2 → ZMod 2)).map (dualProj (V ⊔ W))) +
          entropy ((uniformOfFintype (Fin 2 → ZMod 2)).map (dualProj (V ⊓ W))) ≤
        entropy ((uniformOfFintype (Fin 2 → ZMod 2)).map (dualProj V)) +
          entropy ((uniformOfFintype (Fin 2 → ZMod 2)).map (dualProj W)) := by
  refine ⟨?_, fun V W => entropy_map_dualProj_submodular _ V W⟩
  rw [entropy_map_dualProj_uniform, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  norm_num

/-- Concrete `BitString 2` (`Bool`-submodule) rank-cap (`≤ 1`) and subspace-lattice submodularity
witness on 1-dimensional coordinate spans `V₀, V₁`. -/
theorem bitString2_boolDualProj_witness :
    let e₀ : Fin 2 → ZMod 2 := fun i => if i = 0 then 1 else 0
    let e₁ : Fin 2 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let V₀ : Submodule Bool (BitString 2) :=
      (submoduleZModIso (Fin 2)).symm (Submodule.span (ZMod 2) {e₀})
    let V₁ : Submodule Bool (BitString 2) :=
      (submoduleZModIso (Fin 2)).symm (Submodule.span (ZMod 2) {e₁})
    entropy ((uniformOfFintype (BitString 2)).map (boolDualProj V₀)) ≤ 1 ∧
    entropy ((uniformOfFintype (BitString 2)).map (boolDualProj (V₀ ⊔ V₁))) +
        entropy ((uniformOfFintype (BitString 2)).map (boolDualProj (V₀ ⊓ V₁))) ≤
      entropy ((uniformOfFintype (BitString 2)).map (boolDualProj V₀)) +
        entropy ((uniformOfFintype (BitString 2)).map (boolDualProj V₁)) := by
  intro e₀ e₁ V₀ V₁
  refine ⟨?_, entropy_map_boolDualProj_submodular _ V₀ V₁⟩
  have hne : e₀ ≠ 0 := by decide
  have hfin : Module.finrank Bool V₀ = 1 := by
    rw [← finrank_submoduleZModIso V₀,
      show submoduleZModIso (Fin 2) V₀ = Submodule.span (ZMod 2) {e₀}
        from (submoduleZModIso (Fin 2)).apply_symm_apply _]
    exact finrank_span_singleton (K := ZMod 2) hne
  simpa only [hfin, Nat.cast_one] using
    entropy_map_boolDualProj_le_finrank (uniformOfFintype (BitString 2)) V₀

/-- Concrete rank-1 `2 × 3` matrix over `𝔽₂` satisfies `H(A *ᵥ U) ≤ 1` (strictly below the
2-bit codomain cap) via `entropy_map_mulVecLin_le_rank`. -/
theorem zmod2_matrix_rank_witness :
    let A : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![1, 1, 0]]
    A.rank ≤ 1 ∧
    entropy ((uniformOfFintype (Fin 3 → ZMod 2)).map A.mulVecLin) ≤ 1 := by
  intro A
  let ones : Fin 2 → ZMod 2 := fun _ => 1
  have hrange : LinearMap.range A.mulVecLin ≤ Submodule.span (ZMod 2) {ones} := by
    rintro y ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0 + x 1, ?_⟩
    funext i
    fin_cases i <;>
      simp [A, ones, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hones : ones ≠ 0 := by decide
  have hrank : A.rank ≤ 1 := by
    rw [← Matrix.finrank_range_mulVecLin, ← finrank_span_singleton (K := ZMod 2) hones]
    exact Submodule.finrank_mono hrange
  refine ⟨hrank, (entropy_map_mulVecLin_le_rank _ A).trans ?_⟩
  exact_mod_cast hrank

/-- Madiman sumset submodularity instance on `BitString 2` (`𝔽₂²`). -/
theorem bitString2_madiman_sumset_witness :
    let p : Fin 3 → PMF (BitString 2) := fun _ => uniformOfFintype (BitString 2)
    entropy ((Cslib.Probability.PMF.pi p).map fun x => ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), x i) +
        entropy ((Cslib.Probability.PMF.pi p).map fun x => ∑ i ∈ ({0} : Finset (Fin 3)), x i) ≤
      entropy ((Cslib.Probability.PMF.pi p).map fun x => ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i) +
        entropy ((Cslib.Probability.PMF.pi p).map fun x =>
          ∑ i ∈ ({0, 2} : Finset (Fin 3)), x i) := by
  intro p
  have h := isSubmodular_entropy_sum_pi p {0, 1} {0, 2}
  simpa [show ({0, 1} : Finset (Fin 3)) ∪ {0, 2} = {0, 1, 2} by decide,
    show ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} by decide] using h

/-! ### 4. Karchmer–Wigderson protocol-leaf restriction witness on `BitString 2` -/

/-- Odd-parity set of `BitString 2`. -/
def oddFinset2 : Finset (BitString 2) := Finset.univ.filter fun x => parity 2 x = true

/-- Even-parity set of `BitString 2`. -/
def evenFinset2 : Finset (BitString 2) := Finset.univ.filter fun x => parity 2 x = false

theorem oddFinset2_nonempty : oddFinset2.Nonempty := by decide

theorem evenFinset2_nonempty : evenFinset2.Nonempty := by decide

/-- Concrete depth-2 `KWProtocol (Fin 2)` separating `oddFinset2` from `evenFinset2`. -/
def parity2KW : KWProtocol (Fin 2) :=
  Protocol.alice (fun x => x 0)
    (Protocol.bob (fun y => y 0) (Protocol.output 1) (Protocol.output 0))
    (Protocol.bob (fun y => y 0) (Protocol.output 0) (Protocol.output 1))

example : parity2KW.depth = 2 ∧ parity2KW.leafCount = 4 := by decide

theorem parity2KW_solves_decide :
    ∀ x ∈ oddFinset2, ∀ y ∈ evenFinset2, x (parity2KW.run x y) ≠ y (parity2KW.run x y) := by
  decide

private lemma parity2KW_prod_support :
    let μ := (uniformOfFinset oddFinset2 oddFinset2_nonempty).bind fun x =>
      (uniformOfFinset evenFinset2 evenFinset2_nonempty).map (x, ·)
    ∀ xy ∈ μ.support, xy.1 ∈ (oddFinset2 : Set (BitString 2)) ∧
      xy.2 ∈ (evenFinset2 : Set (BitString 2)) := by
  intro μ ⟨x, y⟩ hxy
  rw [PMF.mem_support_iff, bind_map_prodMk_apply] at hxy
  constructor
  · by_contra hx
    have h0 : uniformOfFinset oddFinset2 oddFinset2_nonempty x = 0 := by
      rw [uniformOfFinset_apply]
      split_ifs with h
      · exact absurd (Finset.mem_coe.mpr h) hx
      · rfl
    exact hxy (by simp only [h0, zero_mul])
  · by_contra hy
    have h0 : uniformOfFinset evenFinset2 evenFinset2_nonempty y = 0 := by
      rw [uniformOfFinset_apply]
      split_ifs with h
      · exact absurd (Finset.mem_coe.mpr h) hy
      · rfl
    exact hxy (by simp only [h0, mul_zero])

private lemma parity2KW_leaf_prob_eq_one (μ : PMF (BitString 2 × BitString 2)) :
    ∑ l : Fin parity2KW.leafCount,
      ((μ.map fun xy => parity2KW.leaf xy.1 xy.2) l).toReal *
        (if parity2KW.leafOutput l ∈ ({0, 1} : Finset (Fin 2)) then (1 : ℝ) else 0) = 1 := by
  have hmem : ∀ l : Fin parity2KW.leafCount, parity2KW.leafOutput l ∈ ({0, 1} : Finset (Fin 2)) :=
    by decide
  simp only [hmem, ↓reduceIte, mul_one]
  exact sum_toReal _

theorem parity2KW_leaf_entropy_witness :
    let μ := (uniformOfFinset oddFinset2 oddFinset2_nonempty).bind fun x =>
      (uniformOfFinset evenFinset2 evenFinset2_nonempty).map (x, ·)
    conditionalEntropy (μ.map fun xy =>
        (parity2KW.leaf xy.1 xy.2, ({0, 1} : Finset (Fin 2)).restrict (xy.1 + xy.2))) ≤ 1 := by
  intro μ
  have hsol : parity2KW.Solves DiffersAt (oddFinset2 : Set (BitString 2))
      (evenFinset2 : Set (BitString 2)) :=
    fun x hx y hy => parity2KW_solves_decide x hx y hy
  have h := conditionalEntropy_kwLeaf_add_restrict_le parity2KW hsol μ parity2KW_prod_support {0, 1}
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hcard, parity2KW_leaf_prob_eq_one μ] at h
  norm_num at h
  exact h

theorem parity2KW_leaf_submodular_and_prob_witness :
    let μ := (uniformOfFinset oddFinset2 oddFinset2_nonempty).bind fun x =>
      (uniformOfFinset evenFinset2 evenFinset2_nonempty).map (x, ·)
    IsSubmodular (fun S : Finset (Fin 2) =>
        conditionalEntropy (μ.map fun xy => (parity2KW.leaf xy.1 xy.2, S.restrict xy.1))) ∧
    1 ≤ 2 - entropy (μ.map fun xy => ({0, 1} : Finset (Fin 2)).restrict (xy.1 + xy.2)) +
        mutualInfo (μ.map fun xy =>
          (parity2KW.leaf xy.1 xy.2, ({0, 1} : Finset (Fin 2)).restrict (xy.1 + xy.2))) := by
  intro μ
  have hsol : parity2KW.Solves DiffersAt (oddFinset2 : Set (BitString 2))
      (evenFinset2 : Set (BitString 2)) :=
    fun x hx y hy => parity2KW_solves_decide x hx y hy
  refine ⟨isSubmodular_conditionalEntropy_map_restrict μ Prod.fst
      (fun xy => parity2KW.leaf xy.1 xy.2), ?_⟩
  have h := prob_kwLeaf_mem_le_card_sub_entropy_add_mutualInfo
    parity2KW hsol μ parity2KW_prod_support {0, 1}
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hcard, parity2KW_leaf_prob_eq_one μ] at h
  norm_num at h
  exact h

end CslibFrontierTests.Probability.EntropySubmodularity
