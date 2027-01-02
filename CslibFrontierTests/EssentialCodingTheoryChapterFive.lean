/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (chapter examples)

import CslibFrontier.Foundations.Data.Code.MDSProjection
import CslibFrontier.Foundations.Data.Code.BCHIndependence
import CslibFrontier.Foundations.Data.Code.ReedSolomonExpansion
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import CslibFrontier.Foundations.Data.Code.ChineseRemainder
import CslibFrontier.Foundations.Data.Code.LinearHadamard
import CslibFrontier.Foundations.Data.Code.ReedSolomonFingerprint

/-!
# Interpolation and projections from Essential Coding Theory, Chapter 5
-/

open Cslib.Code Polynomial Finset

-- Exercise 5.1. Interpolate on the entire field, including the zero function.
example {F : Type*} [Field F] [Fintype F] (f : F → F) :
    ∃! p : F[X], p.degree < Fintype.card F ∧ ∀ x, p.eval x = f x := by
  classical
  have h (p : F[X]) : (p.degree < Fintype.card F ∧ ∀ x, p.eval x = f x) ↔
      p = Lagrange.interpolate univ id f := by
    simpa using Lagrange.eq_interpolate_iff (s := univ) (v := id) (f := p) f
      Function.injective_id.injOn
  exact ⟨_, (h _).2 rfl, fun p hp => (h p).1 hp⟩

-- At dimension one over the binary field both single positions are uniform, but
-- at least one pair is absent.
example : ∃ C : Set (Fin 2 → ZMod 2),
    (∀ S : Finset (Fin 2), #S = 1 → Function.Bijective (fun x : C => S.restrict x.val)) ∧
    ¬ Function.Surjective (fun x : C => (univ : Finset (Fin 2)).restrict x.val) := by
  obtain ⟨C, hc, h⟩ := exists_code_bijective_restrict (ι := Fin 2) (k := 1) (ZMod 2)
    (by decide) (by simp)
  exact ⟨C, h, not_surjective_restrict_of_card_le hc.le (by simp)⟩

-- The empty assignment determines the sole word of a zero-dimensional code.
example : ∃ C : Set (Fin 2 → ZMod 2), Nat.card C = 1 ∧
    Function.Bijective (fun x : C => (∅ : Finset (Fin 2)).restrict x.val) := by
  obtain ⟨C, hc, h⟩ := exists_code_bijective_restrict (ι := Fin 2) (k := 0) (ZMod 2)
    (Nat.zero_le _) (by simp)
  exact ⟨C, by simpa using hc, h ∅ rfl⟩

-- Exercise 5.3. Every selected information set has a nonsingular evaluation matrix.
example {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F} (h : Function.Injective α)
    (e : Fin k ↪ Fin n) : (Matrix.vandermonde (α ∘ e)).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (h.comp e.injective)

-- Exercise 5.8. Full length at half dimension gives an actual self-dual code.
example : Cslib.BitString.orthogonal (reedSolomon (fun i : Fin 2 => (i.val : ZMod 2)) 1) =
    reedSolomon (fun i : Fin 2 => (i.val : ZMod 2)) 1 := by
  exact orthogonal_reedSolomon_fullField (by decide) (by simp) (by decide)

-- Exercise 5.13. The polynomial evaluation is precisely the dot product of the
-- assignment and message, so the library's linear Hadamard distance applies.
example {r : ℕ} (m x : Fin r → ZMod 2) :
    MvPolynomial.eval x (∑ i, MvPolynomial.C (m i) * MvPolynomial.X i) = x ⬝ᵥ m := by
  simp [dotProduct, mul_comm]

example (r : ℕ) : minDist (linearHadamard (ZMod 2) (Fin (r + 1)) :
    Set ((Fin (r + 1) → ZMod 2) → ZMod 2)) = ((2 ^ r : ℕ) : ℕ∞) := by
  rw [minDist_linearHadamard, ZMod.card, Fintype.card_fin, Nat.add_sub_cancel, pow_succ]
  congr 1
  omega

-- Exercise 5.15. Zero unbiased bits cannot produce even one uniform bit.
example : ¬ ∃ f : Unit → Bool, Nat.card {u // f u = true} * 2 = Nat.card Unit := by
  rintro ⟨f, h⟩
  rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at h
  omega

-- Exercise 5.17. The messages 0 and 2 agree modulo 2 and differ modulo 3 and 5.
example : 3 - 2 + 1 ≤ hammingDist (fun i : Fin 3 => 0 % ![2, 3, 5] i)
    (fun i : Fin 3 => 2 % ![2, 3, 5] i) := by
  exact le_hammingDist_mod (p := ![2, 3, 5]) (k := 2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

-- Exercise 5.24. The geometric formula must also work at ratio one.
example : syndromeFactor 3 (1 : ZMod 2) = 1 := by
  rw [syndromeFactor_eq]
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one]
  decide

-- Full-length binary BCH at designed distance three uses each nonzero column once.
example {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ} (e : Fin n ≃ Eˣ)
    (x : Fin n → ZMod 2) :
    x ∈ alternantCode (ZMod 2) (fun i => (e i : E)) (fun i => (e i : E)) 3 ↔
      ∑ i, x i • (e i : E) = 0 :=
  mem_binary_bch_three_iff _ _

-- Zero block width forces length zero. The unique empty pattern occurs once.
example : ∃ C : Submodule (ZMod 2) (Fin 0 → ZMod 2),
    Nat.card {x : C // x.val ∘ Function.Embedding.refl (Fin 0) = 0} = 1 := by
  obtain ⟨C, h, hC⟩ := exists_binary_expansion (r := 0) (n := 0) (by decide) 0
  have hr : Module.finrank (ZMod 2) C = 0 := by omega
  exact ⟨C, by simpa only [hr, Nat.sub_zero, pow_zero] using hC (.refl _) 0⟩
