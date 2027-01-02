/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.AlternantCode
import CslibFrontier.Foundations.Data.Code.BinaryAlternantCode
import CslibFrontier.Foundations.Data.Code.LinearProjection
import CslibFrontier.Foundations.Data.Code.CyclicReedSolomon
import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.Data.Code.HammingBound

/-!
# Binary BCH checks and independent coordinates

Taking the dual of a shortened BCH code gives exact uniformity on sampled coordinates.
The parity row costs one additional random bit at odd independence orders.
-/

public section

namespace Cslib.Code

open BitString Module

/-- On all nonzero field elements, the narrow-sense alternant code is the subfield
subcode of the evaluation code [GuruswamiRudraSudan2025, Exercise 5.11]. -/
theorem alternantCode_eq_subfieldSubcode_reedSolomon (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] {n : ℕ} {α : Fin n → E}
    (hi : Function.Injective α) (hp : ∀ i, α i ^ n = 1) (d : ℕ) :
    alternantCode F α α d = subfieldSubcode F (reedSolomon α (n - (d - 1))) := by
  ext c
  rw [alternantCode, mem_subfieldSubcode, mem_subfieldSubcode,
    mem_parityCheckCode_grsParityCheck, mem_reedSolomon_iff_syndromes_of_pow_eq_one hi hp]
  simp only [Pi.mul_apply, pow_add, pow_one, mul_assoc]

/-- At designed distance three only the linear syndrome remains. When the locators
enumerate all nonzero extension-field elements, representing them in a binary basis gives
the Hamming parity-check matrix [GuruswamiRudraSudan2025, Exercise 5.11(3)]. -/
theorem mem_binary_bch_three_iff {E ι : Type*} [Field E] [Algebra (ZMod 2) E] [Fintype ι]
    (α : ι → E) (x : ι → ZMod 2) :
    x ∈ alternantCode (ZMod 2) α α 3 ↔ ∑ i, x i • α i = 0 := by
  rw [mem_alternantCode_binary_narrow_iff]
  simp [Algebra.smul_def]

/-- The Hamming bound forces redundancy at least `t log₂(n+1-t) - log₂(t!)` for fixed
correction radius `t`, in exponentiated form [GuruswamiRudraSudan2025, Exercise 5.11(6)].
Thus the leading coefficient `t` cannot decrease for unbounded lengths at fixed radius. -/
theorem pow_le_factorial_mul_pow_redundancy {n t : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hd : 2 * (t : ℕ∞) < minDist (C : Set (Fin n → ZMod 2))) :
    (n + 1 - t) ^ t ≤ t.factorial * 2 ^ (n - finrank (ZMod 2) C) := by
  classical
  have h := card_mul_sum_choose_le_of_two_mul_lt_minDist (C := (C : Set _).toFinset)
    (fun _ => ZMod.card 2) (r := t) (by simpa using hd)
  rw [Set.toFinset_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Fintype.card_fin] at h
  have hr := C.finrank_le
  rw [finrank_pi, Fintype.card_fin] at hr
  have ht : n.choose t ≤ ∑ j ∈ Finset.range (t + 1), n.choose j * (2 - 1) ^ j := by
    simpa using Finset.single_le_sum (s := Finset.range (t + 1))
      (f := fun j => n.choose j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr t.lt_succ_self)
  refine (Nat.pow_sub_le_descFactorial n t).trans ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  refine Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left ?_
    (Nat.two_pow_pos (finrank (ZMod 2) C)))
  rw [← pow_add, Nat.add_sub_of_le hr]
  exact (Nat.mul_le_mul_left _ ht).trans h

/-- Shortened binary BCH parameters, with a parity check exactly when the designed
distance `k + 1` is even [GuruswamiRudraSudan2025, Exercise 5.11(4–5)]. -/
theorem exists_binary_code_bch {n m : ℕ} (hn : n < 2 ^ m) (k : ℕ) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      ((k + 1 : ℕ) : ℕ∞) ≤ minDist (C : Set (Fin n → ZMod 2)) ∧
      n - (k / 2 * m + k % 2) ≤ finrank (ZMod 2) C := by
  classical
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero] at hn
    refine ⟨⊥, ?_, by omega⟩
    exact le_top.trans_eq (minDist_eq_top_iff.mpr (by simp)).symm
  let E := GaloisField 2 m
  let := Fintype.ofFinite E
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Eˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card 2 m hm]
    omega)
  let α : Fin n → E := fun i => e i
  have hi : Function.Injective α := Units.val_injective.comp e.injective
  have hr : finrank (ZMod 2) E = m := GaloisField.finrank 2 hm
  by_cases he : k % 2 = 0
  · refine ⟨alternantCode (ZMod 2) α α (k + 1),
      le_minDist_alternantCode hi (fun i => (e i).ne_zero), ?_⟩
    have h := sub_le_finrank_alternantCode_binary_narrow α (k + 1)
    rw [he, add_zero]
    rwa [Fintype.card_fin, hr, show (k + 1) / 2 = k / 2 by omega] at h
  · refine ⟨alternantCode (ZMod 2) α 1 (k + 1),
      le_minDist_alternantCode hi (fun _ => one_ne_zero), ?_⟩
    have h := sub_le_finrank_alternantCode_binary_normalized α (k + 1)
    rw [Fintype.card_fin, hr, Nat.add_sub_cancel] at h
    rwa [show k % 2 = 1 by omega, add_comm (_ * _) 1]

/-- Exact binary projection counts with a seed of at most `⌊k/2⌋ ⌈log₂(n+1)⌉ + (k mod 2)`
bits. Exercise 5.15 of [GuruswamiRudraSudan2025] omits the parity bit, which is necessary
already at `k = 1`. A basis identifies uniform seeds with uniform words in the subspace. -/
theorem exists_binary_uniform_projections (n k : ℕ) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      finrank (ZMod 2) C ≤ k / 2 * Nat.clog 2 (n + 1) + k % 2 ∧
      ∀ (e : Fin k ↪ Fin n) (v : Fin k → ZMod 2),
        Nat.card {x : C // x.val ∘ e = v} = 2 ^ (finrank (ZMod 2) C - k) := by
  obtain ⟨D, hd, hr⟩ := exists_binary_code_bch
    (Nat.le_pow_clog (by decide : 1 < 2) (n + 1) : n < _) k
  refine ⟨orthogonal D, ?_, fun e v => ?_⟩
  · have h := finrank_orthogonal_add_finrank D
    rw [Fintype.card_fin] at h
    omega
  · rw [natCard_projection_fiber_of_lt_dual_distance, Nat.card_zmod, Fintype.card_fin]
    rw [orthogonal_orthogonal, Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hd

end Cslib.Code
