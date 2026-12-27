/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.HammingCode
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Rate and distance of code families

A sequence of codes with strictly increasing block lengths has asymptotic rate and
relative distance when the respective normalized parameters converge
[GuruswamiRudraSudan2025, Definition 1.8.1, p. 22]. The alphabet may depend on the index.

## Main definitions

* `Cslib.Code.relativeMinDist`: normalized minimum distance.
* `Cslib.Code.HasAsymptoticParameters`: block-length growth and the two limits.

## Main result

* `Cslib.Code.hammingCode_hasAsymptoticParameters`: the full binary Hamming family has rate
  tending to one and relative minimum distance tending to zero.
-/

public section

namespace Cslib.Code

open Filter
open scoped Topology

/-- Minimum distance divided by block length. For a code with at most one word the
minimum distance is infinite, outside the finite-distance convention of the source;
this definition assigns relative distance zero in that case. -/
@[expose] noncomputable def relativeMinDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) : ℝ :=
  ((minDist C).toNat : ℝ) / Fintype.card ι

/-- A code family has increasing block lengths and the indicated limits of its individual
rates and relative distances [GuruswamiRudraSudan2025, Definition 1.8.1]. -/
structure HasAsymptoticParameters {n : ℕ → ℕ} {α : ℕ → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (C : (i : ℕ) → Set (Fin (n i) → α i)) (R δ : ℝ) : Prop where
  /-- The block lengths strictly increase with the index. -/
  length_strictMono : StrictMono n
  /-- Every code has at least two words, so its minimum distance is finite. -/
  nontrivial : ∀ i, (C i).Nontrivial
  /-- The normalized logarithmic cardinalities converge to `R`. -/
  rate_tendsto : Tendsto (fun i => rate (C i)) atTop (𝓝 R)
  /-- The normalized minimum distances converge to `δ`. -/
  relativeMinDist_tendsto : Tendsto (fun i => relativeMinDist (C i)) atTop (𝓝 δ)

/-- The binary Hamming family, starting at length three, has limiting rate one
and limiting relative distance zero [GuruswamiRudraSudan2025, §1.8, pp. 22–23]. -/
theorem hammingCode_hasAsymptoticParameters :
    HasAsymptoticParameters (n := fun i => 2 ^ (i + 2) - 1) (α := fun _ => Bool)
      (fun i => (parityCheckCode (hammingCheckMatrix (2 ^ (i + 2) - 1)) :
        Set (Fin (2 ^ (i + 2) - 1) → Bool))) 1 0 := by
  let n (i : ℕ) := 2 ^ (i + 2) - 1
  let C (i : ℕ) := parityCheckCode (hammingCheckMatrix (n i))
  have hn (i : ℕ) : n i + 1 = 2 ^ (i + 2) := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hlen (i : ℕ) : 3 ≤ n i := by
    have : 2 ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold n
    omega
  have hd (i : ℕ) : minDist (C i : Set (Fin (n i) → Bool)) = 3 :=
    minDist_hammingParityCheckCode (hlen i)
  have hcast (i : ℕ) : (n i : ℝ) = (2 : ℝ) ^ (i + 2) - 1 := by
    unfold n
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : Tendsto (fun i : ℕ => (2 : ℝ) ^ (i + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
      (tendsto_add_atTop_nat 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h := Nat.pow_lt_pow_right (a := 2) (by decide : 1 < 2) (Nat.add_lt_add_right hij 2)
    change n i < n j
    have hi := hn i
    have hj := hn j
    omega
  · intro i
    have hne : minDist (C i : Set (Fin (n i) → Bool)) ≠ ⊤ := by rw [hd]; exact ENat.natCast_ne_top 3
    exact Set.not_subsingleton_iff.mp (fun h => hne (minDist_eq_top_iff.mpr h))
  · have hzero : Tendsto (fun i : ℕ => (i : ℝ) / 2 ^ i) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : 1 < (2 : ℝ))
    have hinv : Tendsto (fun i : ℕ => ((2 : ℝ) ^ (i + 2))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    have hden : Tendsto (fun i : ℕ => 1 - ((2 : ℝ) ^ (i + 2))⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using hinv.const_sub 1
    have hlim := ((hzero.comp (tendsto_add_atTop_nat 2)).div hden one_ne_zero).const_sub 1
    rw [zero_div, sub_zero] at hlim
    apply hlim.congr
    intro i
    have hsub : i + 2 ≤ n i := by
      have := Nat.lt_two_pow_self (n := i + 2)
      have hi := hn i
      omega
    change 1 - (((i + 2 : ℕ) : ℝ) / 2 ^ (i + 2)) / (1 - (2 ^ (i + 2) : ℝ)⁻¹) =
      rate (C i : Set (Fin (n i) → Bool))
    have hpos : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
    unfold rate
    rw [Fintype.card_fin, Fintype.card_bool,
      show Nat.card (C i : Set (Fin (n i) → Bool)) = Nat.card (C i) from rfl,
      show Nat.card (C i) = 2 ^ (n i - (i + 2)) from card_hammingParityCheckCode (hn i),
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ)), mul_one, Nat.cast_sub hsub]
    have hp : (0 : ℝ) < 2 ^ (i + 2) := by positivity
    have hd' : (2 : ℝ) ^ (i + 2) - 1 ≠ 0 := (hcast i) ▸ hpos.ne'
    rw [hcast]
    field_simp
  · have hden : Tendsto (fun i : ℕ => (2 : ℝ) ^ (i + 2) - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hpow
    apply (hden.const_div_atTop (3 : ℝ)).congr
    intro i
    change _ = relativeMinDist (C i : Set (Fin (n i) → Bool))
    simp only [relativeMinDist, hd, ENat.toNat_ofNat, Nat.cast_ofNat, Fintype.card_fin, hcast]

end Cslib.Code
