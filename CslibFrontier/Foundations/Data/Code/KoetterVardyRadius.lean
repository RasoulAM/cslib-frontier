/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.GuruswamiSudanRadius
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.Plotkin
import CslibFrontier.Foundations.Data.Code.RefinedJohnson
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Koetter–Vardy decoding radius

For a list size `l` and multiplicities `s < r ≤ l`, the Koetter–Vardy decoder of a code of
relative minimum distance `1 - R` over an alphabet of size `q` corrects every fraction of errors
below `kvRadius l r s q R`. The same radius bounds the lists of an arbitrary code.

## Main definitions

* `Cslib.Code.kvRadius`: the radius for a list size and two multiplicities.
* `Cslib.Code.kvRadiusMax`: the largest radius for a list size.

## Main results

* `Cslib.Code.card_mul_kvRadiusMax_le`: `l + 1` words far from each other cannot all be close to
  one word.
* `Cslib.Code.isListDecodable_of_lt_kvRadiusMax`: every code is list decodable up to that radius.

## References

* [Roth2006], §§9.4–9.6 and 9.8.
-/

public section

namespace Cslib.Code

open Finset

/-- The decoding radius `Θ_{l,r,s}(R, q)` of the Koetter–Vardy decoder [Roth2006], §9.6, p. 282,
for lists of size `l`, multiplicity `r` at the received symbols and `s` at the others. Sudan's
decoder is the case `r = 1`, `s = 0`, and the Guruswami–Sudan decoder the case `s = 0`. -/
@[expose] noncomputable def kvRadius (l r s : ℕ) (q R : ℝ) : ℝ :=
  ((l + 1).choose 2 * (1 - R) - (l + 1 - r).choose 2 - (s + 1).choose 2 * (q - 1)) /
    ((l + 1) * (r - s))

/-- The Guruswami–Sudan radius `Θ_{l,r}(R)` [Roth2006], §9.5. It does not depend on `q`. -/
theorem kvRadius_zero_right {l r : ℕ} (hr : 0 < r) (hrl : r ≤ l + 1) (q R : ℝ) :
    kvRadius l r 0 q R = gsRadius l r R := by
  have h : (0 : ℝ) < r := by exact_mod_cast hr
  rw [kvRadius, gsRadius, Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast [Nat.cast_sub hrl]
  norm_num
  field_simp
  ring

/-- Sudan's radius `Θ_{l,1}(R) = l / (l + 1) - l / 2 * R` [Roth2006], §9.4, p. 271. -/
theorem kvRadius_one_zero (l : ℕ) (q R : ℝ) :
    kvRadius l 1 0 q R = l / (l + 1) - l / 2 * R := by
  rw [kvRadius_zero_right one_pos (by omega), gsRadius]
  push_cast
  field_simp
  ring

/-- The radius decreases with the rate. -/
theorem kvRadius_anti {l r s : ℕ} (hsr : s ≤ r) (q : ℝ) : Antitone (kvRadius l r s q) := by
  intro R R' h
  have : (0 : ℝ) ≤ r - s := sub_nonneg.mpr (by exact_mod_cast hsr)
  unfold kvRadius
  gcongr

/-- The decoding radius `Θ_l(R, q)` of [Roth2006], (9.19): the largest `kvRadius l r s q R` over the
multiplicities `s < r ≤ l`. It is zero for `l = 0`, where there are none. -/
@[expose] noncomputable def kvRadiusMax (l : ℕ) (q R : ℝ) : ℝ :=
  ⨆ p : {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ l}, kvRadius l p.val.1 p.val.2 q R

/-- There are no multiplicities for `l = 0`. -/
@[simp] theorem kvRadiusMax_zero_left (q R : ℝ) : kvRadiusMax 0 q R = 0 := by
  have : IsEmpty {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ 0} := ⟨fun p => by have := p.property; omega⟩
  exact Real.iSup_of_isEmpty _

private theorem finite_params (l : ℕ) : Finite {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ l} :=
  Set.Finite.to_subtype (s := {p : ℕ × ℕ | p.2 < p.1 ∧ p.1 ≤ l})
    (((Set.finite_Iic l).prod (Set.finite_Iic l)).subset fun _ hp =>
      ⟨hp.2, hp.1.le.trans hp.2⟩)

/-- Each `kvRadius l r s q R` is at most the maximum. -/
theorem kvRadius_le_kvRadiusMax {l r s : ℕ} (hsr : s < r) (hr : r ≤ l) (q R : ℝ) :
    kvRadius l r s q R ≤ kvRadiusMax l q R := by
  have := finite_params l
  exact le_ciSup (f := fun p : {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ l} =>
    kvRadius l p.val.1 p.val.2 q R) (Set.finite_range _).bddAbove ⟨(r, s), hsr, hr⟩

/-- Some multiplicities attain the largest radius. -/
theorem exists_kvRadius_eq_kvRadiusMax {l : ℕ} (hl : 1 ≤ l) (q R : ℝ) :
    ∃ r s : ℕ, s < r ∧ r ≤ l ∧ kvRadius l r s q R = kvRadiusMax l q R := by
  have : Nonempty {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ l} := ⟨⟨(1, 0), one_pos, hl⟩⟩
  have := finite_params l
  obtain ⟨⟨⟨r, s⟩, h1, h2⟩, h⟩ := exists_eq_ciSup_of_finite
    (f := fun p : {p : ℕ × ℕ // p.2 < p.1 ∧ p.1 ≤ l} => kvRadius l p.val.1 p.val.2 q R)
  exact ⟨r, s, h1, h2, h⟩

/-- The largest Koetter–Vardy radius is at least the largest Guruswami–Sudan radius, [Roth2006],
p. 283. -/
theorem gsRadiusMax_le_kvRadiusMax (l : ℕ) (q R : ℝ) : gsRadiusMax l R ≤ kvRadiusMax l q R := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have : Nonempty (Set.Icc 1 l) := ⟨⟨1, le_rfl, hl⟩⟩
  exact ciSup_le fun ⟨_, h1, h2⟩ => (kvRadius_zero_right h1 (by omega) q R).symm.trans_le
    (kvRadius_le_kvRadiusMax h1 h2 q R)

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq A]

/-- If `l + 1` words at pairwise distance at least `n * δ` all lie within `t` of one word, then
`n * Θ_{l,r,s}(1 - δ, q) ≤ t`. -/
private theorem card_mul_kvRadius_le {C : Finset (ι → A)} {l r s d : ℕ} (hC : #C = l + 1)
    (hsr : s < r) (hr : r ≤ l) (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → A))) (w : ι → A) {t : ℝ}
    (hw : ∀ x ∈ C, (hammingDist x w : ℝ) ≤ t) {δ : ℝ} (hδ : Fintype.card ι * δ ≤ d) :
    Fintype.card ι * kvRadius l r s (Fintype.card A) (1 - δ) ≤ t := by
  have h1 := card_mul_card_sub_one_mul_le_sum_sum_hammingDist hd
  have h2 := sum_pair_hammingDist_le_affine C w (l + 1 - r : ℕ) (s + 1 : ℕ)
  have h3 := sum_le_sum hw
  rw [sum_const, hC, nsmul_eq_mul] at h3
  have h1' : ((l + 1 : ℕ) : ℝ) * l * d ≤ ∑ a ∈ C, ∑ b ∈ C, (hammingDist a b : ℝ) := by
    rw [hC, Nat.add_sub_cancel] at h1; exact_mod_cast h1
  have hrs : (0 : ℝ) < r - s := sub_pos.mpr (by exact_mod_cast hsr)
  have h4 := h1'.trans h2
  rw [hC] at h4
  rw [kvRadius, mul_div_assoc', div_le_iff₀ (by positivity), Nat.cast_choose_two,
    Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast [Nat.cast_sub (by omega : r ≤ l + 1)] at h3 h4 ⊢
  have h5 := mul_le_mul_of_nonneg_left h3 hrs.le
  have h6 := mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ (l + 1) * l)
  nlinarith only [h4, h5, h6]

/-- A code of minimum distance at least `d` is list decodable with lists of size `l` at every
relative radius below `Θ_{l,r,s}(1 - d / n, q)`. -/
theorem isListDecodable_of_lt_kvRadius {C : Set (ι → A)} {l r s d : ℕ}
    (hsr : s < r) (hr : r ≤ l) (hd : (d : ℕ∞) ≤ minDist C) {ρ : ℝ}
    (hρ : ρ < kvRadius l r s (Fintype.card A) (1 - d / Fintype.card ι)) :
    IsListDecodable C ρ l := by
  rw [isListDecodable_iff_forall_finset]
  intro w B hB
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (card_le_one_of_subsingleton B).trans (by omega)
  by_contra h
  obtain ⟨D, hDB, hD⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp h))
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := card_mul_kvRadius_le hD hsr hr
    (hd.trans (minDist_anti fun x hx => (hB (hDB hx)).1)) w
    (t := ρ * Fintype.card ι) (fun x hx => (hB (hDB hx)).2) (δ := d / Fintype.card ι)
    (by rw [mul_div_cancel₀ _ hn.ne'])
  rw [mul_comm] at this
  exact absurd (le_of_mul_le_mul_right this hn) (not_le.mpr hρ)

/-- **List decoding up to the refined Johnson radius** [Roth2006], Theorem 9.16, p. 290. A code of
minimum distance at least `d` is list decodable with lists of size `l` at every relative radius
below `Θ_l(1 - d / n, q)`. -/
theorem isListDecodable_of_lt_kvRadiusMax [Nonempty ι] {C : Set (ι → A)} {l d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist C) {ρ : ℝ}
    (hρ : ρ < kvRadiusMax l (Fintype.card A) (1 - d / Fintype.card ι)) :
    IsListDecodable C ρ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [kvRadiusMax_zero_left] at hρ
    refine isListDecodable_iff_forall_finset.mpr fun w B hB => ?_
    refine (card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx => ?_)).le
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    exact ((hB hx).2.trans_lt (mul_neg_of_neg_of_pos hρ hn)).not_ge (Nat.cast_nonneg _)
  obtain ⟨r, s, h1, h2, h⟩ := exists_kvRadius_eq_kvRadiusMax hl (Fintype.card A)
    (1 - d / Fintype.card ι)
  exact isListDecodable_of_lt_kvRadius h1 h2 hd (h ▸ hρ)

/-- [Roth2006], Proposition 9.15, p. 290, around any word `w` instead of zero: if `l + 1` words at
pairwise distance at least `n * δ` all lie within `t` of `w`, then `n * Θ_l(1 - δ, q) ≤ t`. -/
theorem card_mul_kvRadiusMax_le {C : Finset (ι → A)} {l d : ℕ} (hC : #C = l + 1)
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → A))) (w : ι → A) {t : ℝ}
    (hw : ∀ x ∈ C, (hammingDist x w : ℝ) ≤ t) {δ : ℝ} (hδ : Fintype.card ι * δ ≤ d) :
    Fintype.card ι * kvRadiusMax l (Fintype.card A) (1 - δ) ≤ t := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #C)
    simpa using (Nat.cast_nonneg _).trans (hw x hx)
  obtain ⟨r, s, h1, h2, h⟩ := exists_kvRadius_eq_kvRadiusMax hl (Fintype.card A) (1 - δ)
  exact h ▸ card_mul_kvRadius_le hC h1 h2 hd w hw hδ

end Cslib.Code
