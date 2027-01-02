/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.MultiPartition
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.Communication.MultiPartition`

Boundary and witness checks for `MultiPartition.coverNumber` and `MultiPartition.coverNumberFun`
over `ℕ∞`:

* Infeasible single-variable inputs (`Fintype.card ι = 1`, nonempty `S`) evaluate to `⊤`, not `0`.
* Infeasible infinite-alphabet inputs (the diagonal on `Fin 2 → ℕ`) evaluate to `⊤`, not `0`.
* The empty set has cover number `0` (distinguishing genuine zero cost from infeasibility `⊤`),
  even on one variable, exercising `coverNumber_le_iff`.
* On `Fin 2 → Bool`, the equality function has exact multi-partition `true`-cover number `2`.
-/

set_option linter.privateModule false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Computability.Communication.MultiPartition

open Set Cslib.Communication.MultiPartition

/-- Any balanced rectangle contained in the diagonal `{x : Fin 2 → U | x 0 = x 1}` contains at
most one point. -/
private theorem subsingleton_of_isBalancedRectangle_diag {U : Type*} {R : Set (Fin 2 → U)}
    (hbal : IsBalancedRectangle R) (hsub : R ⊆ {x : Fin 2 → U | x 0 = x 1}) : R.Subsingleton := by
  obtain ⟨X, ⟨hX1, hX2⟩, A, B, rfl⟩ := hbal
  have hcard : X.card = 1 := by
    have hsum := X.card_add_card_compl
    simp only [Fintype.card_fin] at hX1 hX2 hsum
    omega
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
  intro x hx y hy
  have hx01 : x 0 = x 1 := hsub hx
  have hy01 : y 0 = y 1 := hsub hy
  have hmix : ({j} : Finset (Fin 2)).piecewise x y ∈
      Cslib.Circuits.Frontier.rectangle (↑({j} : Finset (Fin 2))) A B := by
    refine ⟨?_, ?_⟩
    · convert hx.1 using 1
      ext ⟨k, hk⟩
      exact Finset.piecewise_eq_of_mem _ _ _ hk
    · convert hy.2 using 1
      ext ⟨k, hk⟩
      exact Finset.piecewise_eq_of_notMem _ _ _ hk
  have hmix01 : ({j} : Finset (Fin 2)).piecewise x y 0 =
      ({j} : Finset (Fin 2)).piecewise x y 1 := hsub hmix
  fin_cases j
  · rw [Finset.piecewise_eq_of_mem _ _ _ (by simp),
      Finset.piecewise_eq_of_notMem _ _ _ (by decide)] at hmix01
    funext i
    fin_cases i
    · exact hmix01.trans hy01.symm
    · exact hx01.symm.trans hmix01
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (by decide),
      Finset.piecewise_eq_of_mem _ _ _ (by simp)] at hmix01
    funext i
    fin_cases i
    · exact hx01.trans hmix01.symm
    · exact hmix01.symm.trans hy01

/-! ### Infeasible boundaries (`⊤`, not `0`) -/

/-- No balanced variable subset exists on `Fin 1`, so any nonempty set has cover number `⊤`. -/
theorem coverNumber_univ_fin_one : coverNumber (Set.univ : Set (Fin 1 → Bool)) = ⊤ := by
  refine top_le_iff.mp (le_coverNumber_iff.mpr fun k R hR => ?_)
  have hmem : (fun _ : Fin 1 => true) ∈ ⋃ i, R i := hR.2.symm ▸ Set.mem_univ _
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨X, ⟨hX1, hX2⟩, -, -, -⟩ := hR.1 i
  have hsum := X.card_add_card_compl
  simp only [Fintype.card_fin] at hX1 hX2 hsum
  omega

/-- On one variable, the constant-`true` function has multi-partition `true`-cover number `⊤`. -/
example : coverNumberFun true (fun _ : Fin 1 → Bool => true) = ⊤ := by
  simpa only [coverNumberFun, preimage_const_of_mem (mem_singleton_self true)] using
    coverNumber_univ_fin_one

/-- On two variables over `ℕ`, the infinite diagonal has no finite balanced-rectangle cover, so its
cover number is `⊤` rather than `0`. -/
theorem coverNumber_diag_nat : coverNumber {x : Fin 2 → ℕ | x 0 = x 1} = ⊤ := by
  refine top_le_iff.mp (le_coverNumber_iff.mpr fun k R hR => ?_)
  have hfin : ({x : Fin 2 → ℕ | x 0 = x 1}).Finite := by
    rw [← hR.2]
    exact Set.finite_iUnion fun i =>
      (subsingleton_of_isBalancedRectangle_diag (hR.1 i) (hR.2 ▸ Set.subset_iUnion R i)).finite
  have hinf : ({x : Fin 2 → ℕ | x 0 = x 1}).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => fun (_ : Fin 2) => n)
      (fun a b hab => congrFun hab 0)
      (fun _ => rfl)
  exact (hinf hfin).elim

/-! ### Empty-set boundary (`0`) and `coverNumber_le_iff` -/

example : coverNumber (∅ : Set (Fin 1 → Bool)) = 0 := by
  refine le_antisymm ?_ zero_le
  have hcov : IsCover (∅ : Set (Fin 1 → Bool)) (Fin.elim0 : Fin 0 → Set (Fin 1 → Bool)) :=
    ⟨fun i => i.elim0, by simp⟩
  exact hcov.coverNumber_le

example : coverNumber (∅ : Set (Fin 2 → ℕ)) = 0 := by
  refine le_antisymm ?_ zero_le
  have hcov : IsCover (∅ : Set (Fin 2 → ℕ)) (Fin.elim0 : Fin 0 → Set (Fin 2 → ℕ)) :=
    ⟨fun i => i.elim0, by simp⟩
  exact hcov.coverNumber_le

example : ∃ m ≤ 1, ∃ R : Fin m → Set (Fin 1 → Bool), IsCover (∅ : Set (Fin 1 → Bool)) R := by
  rw [← coverNumber_le_iff]
  have hcov : IsCover (∅ : Set (Fin 1 → Bool)) (Fin.elim0 : Fin 0 → Set (Fin 1 → Bool)) :=
    ⟨fun i => i.elim0, by simp⟩
  exact hcov.coverNumber_le.trans (by simp)

/-! ### Non-degenerate finite witness (`coverNumberFun = 2`) -/

/-- Two-bit equality on `Fin 2 → Bool` has exact multi-partition `true`-cover number `2`. -/
theorem coverNumberFun_eq_fin_two :
    coverNumberFun true (fun x : Fin 2 → Bool => decide (x 0 = x 1)) = 2 := by
  have hpre : (fun x : Fin 2 → Bool => decide (x 0 = x 1)) ⁻¹' {true} =
      {x : Fin 2 → Bool | x 0 = x 1} := by
    ext x
    simp
  rw [coverNumberFun, hpre]
  refine le_antisymm ?_ ?_
  · have hbal0 : IsBalanced ({0} : Finset (Fin 2)) := by
      unfold IsBalanced
      decide
    let R : Fin 2 → Set (Fin 2 → Bool) := fun i => {fun _ => decide (i = 1)}
    have hcov : IsCover {x : Fin 2 → Bool | x 0 = x 1} R := by
      refine ⟨fun i => isBalancedRectangle_of_piecewise_mem hbal0 fun x hx y hy => ?_, ?_⟩
      · rw [Set.mem_singleton_iff] at hx hy ⊢
        rw [hx, hy, Finset.piecewise_same]
      · ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Fin.exists_fin_two, R,
          Set.mem_singleton_iff, Fin.isValue, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
          decide_false, decide_true]
        constructor
        · rintro (rfl | rfl) <;> rfl
        · intro h
          cases h0 : x 0 with
          | false =>
            left
            funext i
            fin_cases i
            · exact h0
            · exact h.symm.trans h0
          | true =>
            right
            funext i
            fin_cases i
            · exact h0
            · exact h.symm.trans h0
    exact hcov.coverNumber_le
  · refine le_coverNumber_iff.mpr fun k R hR => ?_
    have hf : (fun _ : Fin 2 => false) ∈ ⋃ i, R i := hR.2.symm ▸ rfl
    have ht : (fun _ : Fin 2 => true) ∈ ⋃ i, R i := hR.2.symm ▸ rfl
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    have hij : i ≠ j := by
      rintro rfl
      have hsub := subsingleton_of_isBalancedRectangle_diag (hR.1 i)
        (hR.2 ▸ Set.subset_iUnion R i)
      have heq := congrFun (hsub hi hj) 0
      simp at heq
    have hk : 2 ≤ k := by
      have hle := Fintype.card_le_of_injective (f := fun b : Bool => if b then j else i) (by
        intro a b hab
        cases a <;> cases b <;> simp_all [hij.symm])
      simpa using hle
    exact_mod_cast hk

end CslibFrontierTests.Computability.Communication.MultiPartition
