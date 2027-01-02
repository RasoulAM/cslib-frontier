/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import CslibFrontier.Foundations.Data.Code.RandomLinear
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductOrthogonal
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.RealLog

/-!
# Random kernels and Toeplitz generators

For [GuruswamiRudraSudan2025, Exercises 4.2, 4.6 and 4.7], count seeds for which
a nonzero vector is sent to a forbidden output. Only uniformity for each fixed
input is needed. The same count applies to full and Toeplitz parity checks.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k r t : ℕ}

/-- Entropy budget for a ball of radius r (including any slack in the exponent). -/
theorem pow_mul_ball_le_pow {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ : δ ∈ Set.Icc 0 (1 - 1 / (q : ℝ))) (hr : (r : ℝ) ≤ δ * n)
    (hk : (k : ℝ) ≤ n * (1 - qaryEntropy q δ / log q)) :
    q ^ k * (∑ i ∈ range (r + 1), n.choose i * (q - 1) ^ i) ≤ q ^ n := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hv := sum_choose_mul_pow_le_exp_mul_qaryEntropy hq hδ.1 hδ.2 hr
  have he : (q : ℝ) ^ k * exp (n * qaryEntropy q δ) ≤ q ^ n := by
    have hl := log_pos hq'
    real_log [hk]
  exact_mod_cast (mul_le_mul_of_nonneg_left hv (pow_nonneg (Nat.cast_nonneg q) k)).trans he

/-- A uniform Toeplitz matrix sends any fixed nonzero input to a uniform output.
Here the generator acts on column vectors, i.e. it is the transpose of the book's
generator [GuruswamiRudraSudan2025, Exercise 4.6(ii)]. -/
theorem card_filter_toeplitz_mulVec {x : Fin k → F} (hx : x ≠ 0) (y : Fin n → F) :
    #{a : Fin (n + k - 1) → F | toeplitz a *ᵥ x = y} * Fintype.card F ^ n =
      Fintype.card F ^ (n + k - 1) := by
  let f : (Fin (n + k - 1) → F) →+ (Fin n → F) :=
    { toFun := fun a => toeplitz a *ᵥ x
      map_zero' := by rw [toeplitz_zero, zero_mulVec]
      map_add' := fun a b => by rw [toeplitz_add, add_mulVec] }
  have h := AddMonoidHom.card_filter_eq_mul_card_of_surjective f
    (toeplitz_mulVec_surjective hx) y
  simpa only [Fintype.card_fun, Fintype.card_fin] using! h

private theorem badSeeds {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype Y] [DecidableEq Y]
    (f : S → X → Y) (A : Finset X) (B : Finset Y)
    (hu : ∀ x ∈ A, ∀ y, #{s | f s x = y} * Fintype.card Y = Fintype.card S)
    {b : ℕ} (hb : #A * #B * b < Fintype.card Y) :
    #{s | ∃ x ∈ A, f s x ∈ B} * b < Fintype.card S := by
  classical
  let bad : Finset S := {s | ∃ x ∈ A, f s x ∈ B}
  have hsub : bad ⊆ (A ×ˢ B).biUnion fun p => {s | f s p.1 = p.2} := by
    intro s hs
    obtain ⟨x, hx, h⟩ := (mem_filter.mp hs).2
    exact mem_biUnion.mpr ⟨(x, f s x), mem_product.mpr ⟨hx, h⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hle := Nat.mul_le_mul_right (Fintype.card Y) ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul, sum_congr rfl (fun p hp => hu p.1 (mem_product.mp hp).1 p.2),
    sum_const, smul_eq_mul, card_product] at hle
  apply Nat.lt_of_mul_lt_mul_right (a := Fintype.card Y)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right b hle).trans_lt (by
      rw [mul_right_comm, mul_comm _ (Fintype.card Y)]
      exact Nat.mul_lt_mul_of_pos_right hb Fintype.card_pos)

/-- Probability of a light image is strictly below q⁻ᵗ for the Toeplitz ensemble.
Enumerating all seeds takes q^(n + k - 1) trials [GuruswamiRudraSudan2025, Exercise 4.6]. -/
theorem card_bad_toeplitz_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F ^ (k + t) *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n) :
    #{a : Fin (n + k - 1) → F | ∃ x : Fin k → F, x ≠ 0 ∧ hammingNorm
      (toeplitz a *ᵥ x : Fin n → F) ≤ r} * Fintype.card F ^ t <
        Fintype.card F ^ (n + k - 1) := by
  let A := (univ : Finset (Fin k → F)).erase 0
  let B : Finset (Fin n → F) := {y | hammingNorm y ≤ r}
  have hA : #A < Fintype.card F ^ k := by
    simpa [A, Fintype.card_fun] using card_erase_lt_of_mem (mem_univ (0 : Fin k → F))
  have hB : 0 < #B := card_pos.mpr ⟨0, by simp [B]⟩
  have hb : #A * #B * Fintype.card F ^ t < Fintype.card (Fin n → F) := by
    rw [Fintype.card_fun, Fintype.card_fin, mul_right_comm]
    refine lt_of_lt_of_le ?_ h
    have hv := card_filter_hammingDist_le_eq_sum_choose_mul_pow (fun _ => rfl)
      (0 : Fin n → F) r
    simp only [Fintype.card_fin, hammingDist_zero_left] at hv
    rw [pow_add, ← hv]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hA (by positivity)) hB
  have hs := badSeeds (fun (a : Fin (n + k - 1) → F) x => (toeplitz a *ᵥ x : Fin n → F))
    A B (fun x hx y => by
      simpa only [Fintype.card_fun, Fintype.card_fin] using!
        card_filter_toeplitz_mulVec (mem_erase.mp hx).1 y) hb
  simpa [A, B, Fintype.card_fun] using hs

private theorem badParity {S : Type*} [Fintype S] [Nonempty S]
    (H : S → Matrix (Fin k) (Fin n) F)
    (hu : ∀ x : Fin n → F, x ≠ 0 → ∀ y,
      #{s | H s *ᵥ x = y} * Fintype.card (Fin k → F) = Fintype.card S)
    (h : (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) *
      Fintype.card F ^ t ≤ Fintype.card F ^ k) :
    #{s | minDist (parityCheckCode (H s) : Set (Fin n → F)) ≤ r} *
      Fintype.card F ^ t < Fintype.card S := by
  let A : Finset (Fin n → F) := {x | hammingNorm x ≤ r}
  have hb : #(A.erase 0) * #({0} : Finset (Fin k → F)) * Fintype.card F ^ t <
      Fintype.card (Fin k → F) := by
    rw [card_singleton, mul_one, Fintype.card_fun, Fintype.card_fin]
    refine lt_of_lt_of_le ?_ h
    have hv := card_filter_hammingDist_le_eq_sum_choose_mul_pow (fun _ => rfl)
      (0 : Fin n → F) r
    simp only [Fintype.card_fin, hammingDist_zero_left] at hv
    rw [← hv]
    exact Nat.mul_lt_mul_of_pos_right (card_erase_lt_of_mem (show 0 ∈ A by simp [A]))
      (by positivity)
  have hs := badSeeds (fun s x => H s *ᵥ x) (A.erase 0) {0}
    (fun x hx => hu x (mem_erase.mp hx).1) hb
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card ?_)) hs
  intro s hs'
  have he := not_lt.mpr (mem_filter.mp hs').2
  rw [lt_minDist_parityCheckCode_iff] at he
  push Not at he
  obtain ⟨x, hx, hz, hw⟩ := he
  exact mem_filter.mpr ⟨mem_univ _, x, by simp [A, hx, hw], by simp [hz]⟩

/-- A uniform check matrix with k rows has kernel distance above r except with
probability below q⁻ᵗ [GuruswamiRudraSudan2025, Exercise 4.2]. Kernel dimension
is always at least n − k by `card_le_finrank_parityCheckCode_add`. -/
theorem card_bad_parityCheck_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) *
      Fintype.card F ^ t ≤ Fintype.card F ^ k) :
    #{H : Matrix (Fin k) (Fin n) F | minDist (parityCheckCode H : Set (Fin n → F)) ≤ r} *
      Fintype.card F ^ t < Fintype.card (Matrix (Fin k) (Fin n) F) := by
  refine badParity id ?_ h
  intro x hx y
  rw [Fintype.card_congr (Matrix.of (m := Fin k) (n := Fin n) (α := F)).symm]
  simpa [Fintype.card_fun, ← pow_mul, mul_comm] using
    card_filter_mulVec_eq_mul_card_pow hx y

/-- A systematic check [T | I] needs only n + k − 1 diagonal symbols.
The excluded pairs (x, Tx) have nonzero first component, making the union
bound strict even when the volume budget is tight. -/
theorem exists_toeplitz_weight_add (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : (∑ i ∈ range (r + 1), (k + n).choose i * (Fintype.card F - 1) ^ i)
      ≤ Fintype.card F ^ n) :
    ∃ a : Fin (n+k-1) → F, ∀ x : Fin k → F, x ≠ 0 →
      r < hammingNorm x + hammingNorm (toeplitz a *ᵥ x : Fin n → F) := by
  let A : Finset (Fin k ⊕ Fin n → F) := {y | y ∘ Sum.inl ≠ 0 ∧ hammingNorm y ≤ r}
  let f := fun (a : Fin (n+k-1) → F) (y : Fin k ⊕ Fin n → F) =>
    (toeplitz a *ᵥ (y ∘ Sum.inl) : Fin n → F) - y ∘ Sum.inr
  have hb : #A * #({0} : Finset (Fin n → F)) * 1 < Fintype.card (Fin n → F) := by
    unfold A
    rw [card_filter_comp_inl_ne_zero_hammingNorm_le, card_singleton, mul_one, mul_one,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    refine lt_of_lt_of_le (Nat.sub_lt ?_ ?_) h <;>
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  have hs := badSeeds f A {0} (fun y hy z => by
    have hu := card_filter_toeplitz_mulVec (mem_filter.mp hy).2.1 (z + y ∘ Sum.inr)
    simpa only [f, sub_eq_iff_eq_add, Fintype.card_fun, Fintype.card_fin] using! hu) hb
  rw [mul_one] at hs
  by_contra! he
  apply hs.not_ge
  rw [← card_univ]
  apply card_le_card
  intro a _
  obtain ⟨x, hx, hw⟩ := he a
  let y := Sum.elim x (toeplitz a *ᵥ x : Fin n → F)
  refine mem_filter.mpr ⟨mem_univ _, y, mem_filter.mpr ⟨mem_univ _, hx, ?_⟩, ?_⟩
  · rw [hammingNorm_sum_type]
    exact hw
  · exact mem_singleton.mpr (sub_self _)

open Cslib.BitString

private theorem badLinear (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F ^ (k + t) *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n) :
    #((linearCodes F n k).filter fun C : Submodule F (Fin n → F) =>
      minDist (C : Set (Fin n → F)) < ↑(r + 1 : ℕ)) *
      Fintype.card F ^ t ≤ #(linearCodes F n k) := by
  let q := Fintype.card F
  let B := ∑ i ∈ range (r + 1), n.choose i * (q - 1) ^ i
  let b := #((linearCodes F n k).filter fun C : Submodule F (Fin n → F) =>
    minDist (C : Set (Fin n → F)) < ↑(r + 1 : ℕ))
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk : 1 ≤ q ^ k := Nat.one_le_pow _ _ (by omega)
  have hc : b * ((q - 1) * q ^ n) ≤ (q ^ k - 1) * B * #(linearCodes F n k) := by
    have hh := card_filter_linearCodes_minDist_lt_le (F := F) (n := n) (k := k) (d := r+1)
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [b, B, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ q by omega),
      Nat.cast_one, Nat.cast_pow, Nat.cast_sum]
    exact hh
  change b * q ^ t ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < q ^ n by positivity)
  calc
    _ = b * q ^ n * q ^ t := by ring
    _ ≤ b * ((q - 1) * q ^ n) * q ^ t := by
      gcongr
      exact Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (q ^ k - 1) * B * #(linearCodes F n k) * q ^ t := Nat.mul_le_mul_right _ hc
    _ ≤ q ^ k * B * #(linearCodes F n k) * q ^ t := by gcongr; omega
    _ = #(linearCodes F n k) * (q ^ (k + t) * B) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- A uniformly sampled k-dimensional subspace and its dual simultaneously
satisfy their respective GV bounds, with failure probability at most 2/q^t
[GuruswamiRudraSudan2025, Exercise 4.4]. -/
theorem card_bad_linearCode_or_dual_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s : ℕ}
    (h : Fintype.card F ^ (k + t) *
      (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n)
    (hd : Fintype.card F ^ (n - k + t) *
      (∑ i ∈ range (s + 1), n.choose i * (Fintype.card F - 1) ^ i) ≤ Fintype.card F ^ n) :
    #((linearCodes F n k).filter fun C : Submodule F (Fin n → F) =>
      minDist (C : Set (Fin n → F)) < ↑(r + 1 : ℕ) ∨
      minDist (orthogonal C : Set (Fin n → F)) < ↑(s + 1 : ℕ)) *
        Fintype.card F ^ t ≤ 2 * #(linearCodes F n k) := by
  classical
  have hk : k ≤ n := by
    have hb : 1 ≤ ∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i := by
      simpa using single_le_sum (f := fun i => n.choose i * (Fintype.card F - 1) ^ i)
        (fun _ _ => Nat.zero_le _) (show 0 ∈ range (r + 1) by simp)
    exact (Nat.le_add_right k t).trans ((Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp
      ((Nat.le_mul_of_pos_right _ hb).trans h))
  have he : (linearCodes F n k).image orthogonal = linearCodes F n (n - k) := by
    ext C
    simp only [mem_image, mem_linearCodes]
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hm := finrank_orthogonal_add_finrank D
      rw [Fintype.card_fin] at hm
      omega
    · intro hC
      refine ⟨orthogonal C, ?_, orthogonal_orthogonal C⟩
      have hm := finrank_orthogonal_add_finrank C
      rw [Fintype.card_fin] at hm
      omega
  have hi : Function.Injective (orthogonal (R := F) (ι := Fin n)) :=
    Function.LeftInverse.injective orthogonal_orthogonal
  have hdual := badLinear F hd
  rw [← he, filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi] at hdual
  rw [filter_or, two_mul]
  exact (Nat.mul_le_mul_right _ (card_union_le _ _)).trans (by
    rw [add_mul]
    exact Nat.add_le_add (badLinear F h) hdual)

end Cslib.Code
