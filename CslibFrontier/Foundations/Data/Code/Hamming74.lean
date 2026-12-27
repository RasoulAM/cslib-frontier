/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.SpherePacking
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The systematic seven-bit Hamming code

The encoder of [GuruswamiRudraSudan2025, §1.5, p. 16] sends the four message bits
first, followed by the three parity checks in the order printed in the encoder.

## Main definitions

* `Cslib.Code.hamming74ParityMatrix`: the three parity checks on four message bits.
* `Cslib.Code.hamming74Encode`: the systematic encoder.

## Main results

* `Cslib.Code.minDist_range_hamming74Encode`: Proposition 1.5.2.
* `Cslib.Code.exists_alternative_hamming74`: Exercise 1.9.
-/

public section

namespace Cslib.Code

open BitString Finset Function Matrix

/-- Parity rows of the systematic encoder in [GuruswamiRudraSudan2025, §1.5]. -/
@[expose] def hamming74ParityMatrix : Matrix (Fin 3) (Fin 4) Bool :=
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1]

/-- The systematic seven-bit Hamming encoder of §1.5. -/
def hamming74Encode : BitString 4 →ₗ[Bool] BitString 7 where
  toFun x := Fin.append x (hamming74ParityMatrix *ᵥ x)
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Pi.add_apply, Fin.append_left]
    · simp only [Pi.add_apply, Fin.append_right, Matrix.mulVec_add]
  map_smul' b x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [RingHom.id_apply, Pi.smul_apply, Fin.append_left]
    · simp only [RingHom.id_apply, Pi.smul_apply, Fin.append_right, Matrix.mulVec_smul]

/-- The encoder appends the three parity-check values to the message. -/
theorem hamming74Encode_apply (x : BitString 4) :
    hamming74Encode x = Fin.append x (hamming74ParityMatrix *ᵥ x) := by
  simp only [hamming74Encode, LinearMap.coe_mk, AddHom.coe_mk]

/-- The first four bits recover the original message. -/
theorem hamming74Encode_injective : Injective hamming74Encode := by
  intro x y h
  funext i
  simpa [hamming74Encode] using congrFun h (Fin.castAdd 3 i)

/-- The systematic code has sixteen codewords. -/
theorem card_range_hamming74Encode : Nat.card (Set.range hamming74Encode) = 16 := by
  rw [Nat.card_range_of_injective hamming74Encode_injective, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  decide

/-- The systematic code has binary dimension four. -/
theorem dimension_range_hamming74Encode : dimension (Set.range hamming74Encode) = 4 := by
  rw [dimension, card_range_hamming74Encode, Fintype.card_bool]
  have he : ((16 : ℕ) : ℝ) = 2 ^ (4 : ℕ) := by norm_num
  change Real.logb 2 ((16 : ℕ) : ℝ) = 4
  rw [he]
  exact Real.logb_two_pow 4

/-- The systematic code has rate four sevenths. -/
theorem rate_range_hamming74Encode : rate (Set.range hamming74Encode) = 4 / 7 := by
  change dimension (Set.range hamming74Encode) / Fintype.card (Fin 7) = _
  rw [dimension_range_hamming74Encode, Fintype.card_fin, Nat.cast_ofNat]

/-- A weight-one message activates at least two checks [GuruswamiRudraSudan2025, Exercise 1.10].
Permuting check order, as in the exercise, preserves the number that activate. -/
theorem two_le_hammingNorm_hamming74Parity :
    ∀ x : BitString 4, hammingNorm x = 1 → 2 ≤ hammingNorm (hamming74ParityMatrix *ᵥ x) := by
  decide

/-- A weight-two message activates at least one check [GuruswamiRudraSudan2025, Exercise 1.11]. -/
theorem one_le_hammingNorm_hamming74Parity :
    ∀ x : BitString 4, hammingNorm x = 2 → 1 ≤ hammingNorm (hamming74ParityMatrix *ᵥ x) := by
  decide

/-- The systematic seven-bit encoder has minimum distance exactly three
[GuruswamiRudraSudan2025, Proposition 1.5.2]. -/
theorem minDist_range_hamming74Encode : minDist (Set.range hamming74Encode) = 3 := by
  have h : Set.range hamming74Encode = (LinearMap.range hamming74Encode : Set (BitString 7)) :=
    rfl
  rw [h]
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).mpr ?_)
  · let x : BitString 4 := ![true, false, false, false]
    have hx : hammingNorm (hamming74Encode x) = 3 := by decide
    exact ((le_minDist_iff_hammingNorm hamming74Encode.range).mp le_rfl _ ⟨x, rfl⟩
      (hammingNorm_pos_iff.mp (by omega))).trans_eq (congrArg Nat.cast hx)
  · rintro _ ⟨x, rfl⟩ hne
    have hx : x ≠ 0 := fun hz => hne (hz ▸ hamming74Encode.map_zero)
    have hpos := hammingNorm_pos_iff.mpr hx
    have hadd : hammingNorm (hamming74Encode x) =
        hammingNorm x + hammingNorm (hamming74ParityMatrix *ᵥ x) := by
      change hammingNorm (Fin.append x (hamming74ParityMatrix *ᵥ x)) = _
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
    rw [hadd]
    have h₁ := two_le_hammingNorm_hamming74Parity x
    have h₂ := one_le_hammingNorm_hamming74Parity x
    exact_mod_cast (by omega : 3 ≤ hammingNorm x + hammingNorm (hamming74ParityMatrix *ᵥ x))

/-- The seven-bit Hamming code has the largest dimension among binary codes of length seven
and minimum distance at least three [GuruswamiRudraSudan2025, §1.6]. -/
theorem dimension_le_hamming74 {C : Finset (BitString 7)} (hC : C.Nonempty)
    (hd : 3 ≤ minDist (C : Set (BitString 7))) :
    dimension (C : Set (BitString 7)) ≤ dimension (Set.range hamming74Encode) := by
  rw [dimension_range_hamming74Encode]
  have he : (7 : ℝ) + 1 = 2 ^ (3 : ℕ) := by norm_num
  have h := dimension_le_sub_logb_of_three_le_minDist hC hd
  simpa only [Nat.cast_ofNat, he, Real.logb_two_pow, show (7 : ℝ) - 3 = 4 by norm_num] using h

/-- Every seven-bit word lies within distance one of exactly one codeword of the systematic
Hamming code [GuruswamiRudraSudan2025, §1.7]. -/
theorem existsUnique_hamming74_hammingDist_le_one (y : BitString 7) :
    ∃! x ∈ Set.range hamming74Encode, hammingDist x y ≤ 1 := by
  classical
  let C : Finset (BitString 7) := Finset.univ.image hamming74Encode
  have hC : (C : Set (BitString 7)) = Set.range hamming74Encode := by simp [C]
  have hc : C.card = 16 := by
    rw [← Set.ncard_coe_finset, hC, ← Nat.card_coe_set_eq, card_range_hamming74Encode]
  have hsep : 2 * ((1 : ℕ) : ℕ∞) < minDist (C : Set (BitString 7)) := by
    rw [hC, minDist_range_hamming74Encode]
    decide
  have hpack :
      C.card * #{x : BitString 7 | hammingDist y x ≤ 1} = ∏ i : Fin 7, Fintype.card Bool := by
    rw [card_filter_hammingDist_le_one (q := 2) (fun _ => rfl), hc]
    decide
  obtain ⟨x, hx, hxy⟩ := (card_mul_card_filter_hammingDist_le_eq_prod_iff hsep y).mp hpack y
  rw [← hC]
  exact ⟨x, ⟨hx, hxy⟩, fun z hz =>
    eq_of_hammingDist_le_of_two_mul_lt_minDist hsep hz.1 hx hz.2 hxy⟩

/-- Translating by a word outside the code yields another length-seven, sixteen-word
code of distance three [GuruswamiRudraSudan2025, Exercise 1.9]. -/
theorem exists_alternative_hamming74 :
    ∃ C : Set (BitString 7), C ≠ Set.range hamming74Encode ∧
      Nat.card C = 16 ∧ minDist C = 3 := by
  let v : BitString 7 := ![false, false, false, false, false, false, true]
  have hev (x : BitString 4) : hamming74Encode x ≠ v := by
    intro h
    have hz : x = 0 := by
      funext i
      have hv' : ∀ j : Fin 4, v (Fin.castAdd 3 j) = 0 := by decide
      simpa [hamming74Encode, hv'] using congrFun h (Fin.castAdd 3 i)
    have hv : (0 : BitString 7) ≠ v := by decide
    exact hv (hamming74Encode.map_zero.symm.trans (hz ▸ h))
  let f (i : Fin 7) (b : Bool) := b + v i
  have hf : ∀ i, Injective (f i) := fun _ _ _ h => add_right_cancel h
  refine ⟨Pi.map f '' Set.range hamming74Encode, ?_, ?_, ?_⟩
  · intro h
    have hv : v ∈ Pi.map f '' Set.range hamming74Encode := by
      refine ⟨0, ⟨0, hamming74Encode.map_zero⟩, funext fun i => ?_⟩
      exact zero_add (v i)
    obtain ⟨x, hx⟩ := h ▸ hv
    exact hev x hx
  · rw [Nat.card_image_of_injective (Function.Injective.piMap hf), card_range_hamming74Encode]
  · rw [minDist_image_piMap hf, minDist_range_hamming74Encode]

end Cslib.Code
