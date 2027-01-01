/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Code.MDSProjection
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Dyadically biased independent coordinates

For bias `1 / 2 ^ b`, a true bit has numerator one and a false bit has numerator
`2 ^ b - 1`. We give the joint probabilities as exact counts, clearing the common
denominator `(2 ^ b) ^ t` for `t` coordinates, so multiplicities of outputs are retained.

## Main results

* `natCard_allTrue_blocks`: independent uniform blocks of `b` bits give independent
  bits of bias `1 / 2 ^ b`.
* `exists_dyadic_biased_projections`: use `t * max b ⌈log₂ n⌉` unbiased bits by
  testing membership in a subset of an extension field at each code position.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, Exercise 5.14(4),
  p. 107][GuruswamiRudraSudan2025].
-/

public section

namespace Cslib.Code

open Finset

variable {Ω ι α : Type*} [Finite Ω] [Fintype ι] {b : ℕ}

private theorem natCard_membership_pattern [Fintype α] [DecidableEq α] [Nonempty α]
    (u : Ω → ι → α) (A : Finset α) (ha : #A * 2 ^ b = Fintype.card α)
    (hu : ∀ v, Nat.card {x // u x = v} * Fintype.card α ^ Fintype.card ι = Nat.card Ω)
    (y : ι → Bool) :
    Nat.card {x // ∀ i, decide (u x i ∈ A) = y i} * (2 ^ b) ^ Fintype.card ι =
      Nat.card Ω * ∏ i, if y i then 1 else 2 ^ b - 1 := by
  classical
  have hpos : 0 < #A := Nat.pos_of_ne_zero fun h => by
    have := Fintype.card_pos (α := α)
    rw [h, zero_mul] at ha
    omega
  let P (i : ι) (a : α) := decide (a ∈ A) = y i
  have hc (i : ι) : Nat.card {a // P i a} = #A * (if y i then 1 else 2 ^ b - 1) := by
    dsimp only [P]
    cases y i
    · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
        ← ha, Nat.mul_sub, mul_one]
    · simp
  let V := {v : ι → α // ∀ i, P i (v i)}
  have hv : Nat.card V = #A ^ Fintype.card ι * ∏ i, if y i then 1 else 2 ^ b - 1 := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_pi]
    simp only [hc, prod_mul_distrib, prod_const, card_univ]
  have hcount : Nat.card {x // ∀ i, P i (u x i)} * Fintype.card α ^ Fintype.card ι =
      Nat.card V * Nat.card Ω := by
    rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype u
      (q := fun v => ∀ i, P i (v i)) (fun _ => Iff.rfl)), Nat.card_sigma, sum_mul]
    simp only [hu, sum_const, card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hpos (Fintype.card ι))
  rw [hv, ← ha, mul_pow] at hcount
  rw [Nat.mul_left_comm, hcount]
  ac_rfl

/-- For any selected `t` disjoint blocks, joint uniformity on their `t * b` bits
suffices. Testing for the all-true word gives the full product law on the selected outputs. -/
theorem natCard_allTrue_blocks (u : Ω → ι → BitString b)
    (hu : ∀ v, Nat.card {x // u x = v} * (2 ^ b) ^ Fintype.card ι = Nat.card Ω)
    (y : ι → Bool) :
    Nat.card {x // ∀ i, decide (u x i = fun _ => true) = y i} * (2 ^ b) ^ Fintype.card ι =
      Nat.card Ω * ∏ i, if y i then 1 else 2 ^ b - 1 := by
  simpa only [mem_singleton] using natCard_membership_pattern (b := b) u {fun _ => true}
    (by rw [card_singleton, one_mul, BitString.card]) (by rwa [BitString.card]) y

/-- For `t ≤ n`, sample `n` bits whose joint law on any `t` positions is a product
of Bernoulli laws with parameter `2⁻ᵇ`. All seeds are equiprobable. -/
theorem exists_dyadic_biased_projections {n t : ℕ} (ht : t ≤ n) (hb : 0 < b) :
    let r := t * max b (Nat.clog 2 n)
    r ≤ t * b * (1 + Nat.log 2 (n * b)) ∧
    r ≤ t * (1 + max b (Nat.log 2 n)) ∧
    ∃ sample : BitString r → BitString n,
      ∀ (S : Finset (Fin n)), #S = t → ∀ y : S → Bool,
        Nat.card {x // ∀ i : S, sample x i = y i} * (2 ^ b) ^ t =
          2 ^ r * ∏ i, if y i then 1 else 2 ^ b - 1 := by
  classical
  let m := max b (Nat.clog 2 n)
  have hcl : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  refine ⟨?_, Nat.mul_le_mul_left t (by omega), ?_⟩
  · rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have hlog := Nat.log_mono_right (b := 2) (Nat.le_mul_of_pos_right n hb)
    have hmul := Nat.le_mul_of_pos_left (1 + Nat.log 2 (n * b)) hb
    have hmul' := Nat.le_mul_of_pos_right b (Nat.succ_pos (Nat.log 2 (n * b)))
    rw [Nat.add_comm 1] at hmul ⊢
    exact max_le hmul' (by omega)
  let F := GaloisField 2 m
  let := Fintype.ofFinite F
  have hf : Fintype.card F = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by unfold m; omega)]
  have hn : n ≤ Fintype.card F := by
    rw [hf]
    exact (Nat.le_pow_clog Nat.one_lt_two n).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right _ _))
  obtain ⟨C, hc, hproj⟩ := exists_code_bijective_restrict (ι := Fin n) (k := t) F
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  let := Fintype.ofFinite C
  let e : BitString (t * m) ≃ C := Fintype.equivOfCardEq (by
    rw [BitString.card, ← Nat.card_eq_fintype_card, hc, Nat.card_eq_fintype_card, hf,
      mul_comm t, pow_mul])
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset F)) (n := 2 ^ (m - b))
    (by rw [card_univ, hf]; exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le _ _))
  have hA : #A * 2 ^ b = Fintype.card F := by
    rw [ha, ← pow_add, Nat.sub_add_cancel (show b ≤ m from le_max_left _ _), hf]
  refine ⟨fun x i => decide ((e x).val i ∈ A), fun S hS y => ?_⟩
  let u : BitString (t * m) → S → F := fun x => S.restrict (e x).val
  have hu : Function.Bijective u := (hproj S hS).comp e.bijective
  have hcount (v : S → F) : Nat.card {x // u x = v} * Fintype.card F ^ Fintype.card S =
      Nat.card (BitString (t * m)) := by
    obtain ⟨x, hx⟩ := hu.surjective v
    have h1 : Nat.card {x // u x = v} = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a c => Subtype.ext (hu.injective (a.property.trans c.property.symm))⟩, ⟨⟨x, hx⟩⟩⟩
    rw [h1, one_mul, Fintype.card_coe, hS, Nat.card_congr e, hc, Nat.card_eq_fintype_card]
  have h := natCard_membership_pattern u A hA hcount y
  rw [Fintype.card_coe, hS, Nat.card_eq_fintype_card (α := BitString (t * m)), BitString.card] at h
  exact h

-- With bias 1/4, the pattern (true, false) occurs on three out of sixteen seeds.
private example : ∃ sample : BitString 4 → BitString 3,
    Nat.card {x // sample x 0 = true ∧ sample x 1 = false} = 3 := by
  obtain ⟨_, _, sample, h⟩ := exists_dyadic_biased_projections (n := 3) (t := 2) (b := 2)
    (by decide) (by decide)
  refine ⟨sample, ?_⟩
  let S : Finset (Fin 3) := {0, 1}
  let y : S → Bool := fun i => decide (i.val = 0)
  have hc := h S (by decide) y
  have hprod : (∏ i, if y i then 1 else 2 ^ 2 - 1) = 3 := by decide
  rw [hprod] at hc
  have he (x : BitString 4) : (sample x 0 = true ∧ sample x 1 = false) ↔
      ∀ i : S, sample x i = y i := by
    constructor
    · rintro ⟨h0, h1⟩ ⟨i, hi⟩
      simp only [S, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h0
      · exact h1
    · exact fun hxy => ⟨hxy ⟨0, by decide⟩, hxy ⟨1, by decide⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  change _ * 16 = 16 * 3 at hc
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 16) (hc.trans (Nat.mul_comm _ _))

end Cslib.Code
