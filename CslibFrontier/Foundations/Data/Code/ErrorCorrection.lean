/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
import CslibFrontier.Foundations.Data.Code.ErasureDistance
import CslibFrontier.Foundations.Data.Hamming

/-!
# Worst-case errors and erasures

[GuruswamiRudraSudan2025], Definitions 1.3.4–1.3.8 and Proposition 1.4.2 (pp. 8–9, 13–15).
Messages are identified with the subtype of codewords. An erasure is represented by `none`.
The distance characterizations use lower bounds on the minimum distance. For an exact
distance, the correction radius is the largest radius for which the guarantee holds.

## Main definitions

* `Cslib.Code.IsErrorChannel`, `Cslib.Code.IsErasureChannel`: deterministic channels with a budget.
* `Cslib.Code.CorrectsErrors`, `Cslib.Code.DetectsErrors`, `Cslib.Code.CorrectsErasures`:
  existence of decoders or detectors with the corresponding guarantees.

## Main results

* `Cslib.Code.correctsErrors_iff`, `Cslib.Code.detectsErrors_iff`,
  `Cslib.Code.correctsErasures_iff`: exact minimum-distance thresholds.
* `Cslib.Code.correctsErrors_exactly_iff`: characterization at the last correctable radius.
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] {α : Type*} [DecidableEq α]

/-- A channel with budget `t` changes at most `t` symbols of each input word. -/
@[expose] def IsErrorChannel (t : ℕ) (Ch : (ι → α) → (ι → α)) : Prop :=
  ∀ x, hammingDist x (Ch x) ≤ t

/-- A channel with erasure budget `t` replaces at most `t` symbols by `none` and leaves all
other symbols intact. -/
@[expose] def IsErasureChannel [DecidableEq ι] (t : ℕ) (Ch : (ι → α) → (ι → Option α)) : Prop :=
  ∀ x, ∃ E : Finset ι, #E ≤ t ∧ ∀ i,
    Ch x i = if i ∈ E then none else some (x i)

/-- One decoder recovers the transmitted message through every channel of the given budget. -/
def CorrectsErrors (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∃ D : (ι → α) → C, ∀ x : C, ∀ Ch, IsErrorChannel t Ch → D (Ch x) = x

/-- One detector accepts an unchanged codeword and rejects every nonzero corruption of at
most `t` symbols. -/
def DetectsErrors (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∃ D : (ι → α) → Bool, ∀ (x : C) y, hammingDist x.val y ≤ t → (D y = true ↔ y = x.val)

/-- One decoder recovers the transmitted message through every erasure channel of the given
budget. -/
def CorrectsErasures [DecidableEq ι] (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∃ D : (ι → Option α) → C, ∀ x : C, ∀ Ch, IsErasureChannel t Ch → D (Ch x) = x

variable {C : Set (ι → α)} {t : ℕ}

/-- Quantifying over bounded channels is equivalent to quantifying over received words at
bounded Hamming distance. A single allowed corruption extends to a channel by fixing every
other input. -/
theorem correctsErrors_iff_exists_decoder :
    CorrectsErrors C t ↔
      ∃ D : (ι → α) → C, ∀ (x : C) y, hammingDist x.val y ≤ t → D y = x := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨D, fun x y hy => ?_⟩
    let Ch (z : ι → α) := if z = x.val then y else z
    have hCh : IsErrorChannel t Ch := by
      intro z
      by_cases hz : z = x.val
      · subst z
        simpa [Ch] using hy
      · simp [Ch, hz]
    simpa [Ch] using hD x Ch hCh
  · rintro ⟨D, hD⟩
    exact ⟨D, fun x Ch hCh => hD x _ (hCh x)⟩

/-- A detector exists exactly when no codeword can be corrupted to a distinct codeword
within the error budget [GuruswamiRudraSudan2025, Proposition 1.4.2]. -/
theorem detectsErrors_iff : DetectsErrors C t ↔ (t : ℕ∞) < minDist C := by
  classical
  rw [natCast_lt_minDist_iff]
  constructor
  · rintro ⟨D, hD⟩ x hx y hy hxy
    apply lt_of_not_ge
    intro h
    have hacc := (hD ⟨y, hy⟩ y (by simp)).2 rfl
    exact hxy ((hD ⟨x, hx⟩ y h).1 hacc).symm
  · intro h
    refine ⟨fun y => decide (y ∈ C), fun x y hxy => ?_⟩
    simp only [decide_eq_true_eq]
    exact ⟨fun hy => by
      by_contra hne
      exact (h x x.property y hy (Ne.symm hne)).not_ge hxy, fun hy => hy.symm ▸ x.property⟩

/-- A nonempty code corrects `t` errors exactly when its minimum distance exceeds `2 * t`
[GuruswamiRudraSudan2025, Proposition 1.4.2]. -/
theorem correctsErrors_iff (hC : C.Nonempty) :
    CorrectsErrors C t ↔ ((2 * t : ℕ) : ℕ∞) < minDist C := by
  rw [correctsErrors_iff_exists_decoder, natCast_lt_minDist_iff]
  constructor
  · rintro ⟨D, hD⟩ x hx y hy hxy
    apply lt_of_not_ge
    intro h
    obtain ⟨w, hwx, hwy⟩ := exists_hammingDist_le_and_hammingDist_le
      (x := x) (y := y) (r := t) (s := t) (by rwa [← two_mul])
    exact hxy (congrArg Subtype.val ((hD ⟨x, hx⟩ w hwx).symm.trans
      (hD ⟨y, hy⟩ w ((hammingDist_comm y w).trans_le hwy))))
  · intro h
    classical
    refine ⟨fun y => if hy : ∃ x : C, hammingDist x.val y ≤ t then hy.choose
      else ⟨hC.choose, hC.choose_spec⟩, fun x y hy => ?_⟩
    dsimp only
    split
    next hfit =>
      apply Subtype.ext
      have hdist : ((2 * t : ℕ) : ℕ∞) < minDist C := natCast_lt_minDist_iff.mpr h
      exact eq_of_hammingDist_le_of_two_mul_lt_minDist
        (by exact_mod_cast hdist) hfit.choose.property x.property hfit.choose_spec hy
    next hfit => exact (hfit ⟨x, hy⟩).elim

omit [Fintype ι] [DecidableEq α] in
/-- An erasure decoder can equivalently be specified on the erased coordinates and the
original word. -/
theorem correctsErasures_iff_exists_decoder [DecidableEq ι] :
    CorrectsErasures C t ↔ ∃ D : (ι → Option α) → C, ∀ (x : C) (E : Finset ι),
      #E ≤ t → D (fun i => if i ∈ E then none else some (x.val i)) = x := by
  constructor
  · rintro ⟨D, hD⟩
    exact ⟨D, fun x E hE => hD x _ (fun _ => ⟨E, hE, fun _ => rfl⟩)⟩
  · rintro ⟨D, hD⟩
    refine ⟨D, fun x Ch hCh => ?_⟩
    obtain ⟨E, hE, h⟩ := hCh x
    rw [funext h]
    exact hD x E hE

/-- A nonempty code corrects `t` erasures exactly when its minimum distance exceeds `t`
[GuruswamiRudraSudan2025, Proposition 1.4.2]. -/
theorem correctsErasures_iff [DecidableEq ι] (hC : C.Nonempty) :
    CorrectsErasures C t ↔ (t : ℕ∞) < minDist C := by
  classical
  rw [correctsErasures_iff_exists_decoder]
  constructor
  · rintro ⟨D, hD⟩
    rw [natCast_lt_minDist_iff]
    intro x hx y hy hxy
    apply lt_of_not_ge
    intro h
    let E := univ.filter fun i => x i ≠ y i
    have heq : (fun i => if i ∈ E then none else some (x i)) =
        fun i => if i ∈ E then none else some (y i) := by
      funext i
      by_cases hi : x i = y i <;> simp [E, hi]
    exact hxy (congrArg Subtype.val ((hD ⟨x, hx⟩ E h).symm.trans
      (heq ▸ hD ⟨y, hy⟩ E h)))
  · intro h
    obtain ⟨D, hD⟩ := exists_errorsAndErasuresDecoder C (fun _ => 0) (fun _ => 0)
    refine ⟨fun w => (D w).getD ⟨hC.choose, hC.choose_spec⟩, fun x E hE => ?_⟩
    have hlt : ((#E : ℕ) : ℕ∞) < minDist C := (Nat.cast_le.mpr hE).trans_lt h
    have hzero : #(disagreementsOutside E x.val x.val) = 0 := by
      simp [disagreementsOutside]
    have he := hD E x.val x (by simpa using hlt) (by simp [hzero])
    have hDx : D (fun i => if i ∈ E then none else some (x.val i)) = some x := by
      simpa [hzero] using he
    simp [hDx]

/-- Correcting `t` errors implies detecting `t` errors [GuruswamiRudraSudan2025, Exercise 1.1]. -/
theorem CorrectsErrors.detectsErrors (h : CorrectsErrors C t) (hC : C.Nonempty) :
    DetectsErrors C t :=
  detectsErrors_iff.mpr ((Nat.cast_le.mpr (by omega : t ≤ 2 * t)).trans_lt
    ((correctsErrors_iff hC).mp h))

/-- The last correctable radius `t` occurs at minimum distances `2t+1` and `2t+2`
[GuruswamiRudraSudan2025, Remark 1.4.3 and Exercise 1.6]. -/
theorem correctsErrors_exactly_iff (hC : C.Nonempty) :
    CorrectsErrors C t ∧ ¬CorrectsErrors C (t + 1) ↔
      minDist C = ((2 * t + 1 : ℕ) : ℕ∞) ∨ minDist C = ((2 * t + 2 : ℕ) : ℕ∞) := by
  rw [correctsErrors_iff hC, correctsErrors_iff hC, not_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hhi
    lift minDist C to ℕ using hfin with d hd
    simp only [Nat.cast_inj] at ⊢
    norm_cast at hlo hhi
    omega
  · rintro (h | h) <;> rw [h] <;> norm_cast <;> omega

/-- A finite block cannot correct arbitrarily many errors once there are two codewords
[GuruswamiRudraSudan2025, Exercise 1.3]. -/
theorem not_correctsErrors_card (hC : C.Nontrivial) :
    ¬CorrectsErrors C (Fintype.card ι) := by
  obtain ⟨x, hx⟩ := hC.nonempty
  rw [correctsErrors_iff ⟨x, hx⟩]
  exact not_lt_of_ge ((minDist_le_card hC).trans (Nat.cast_le.mpr (by omega)))

end Cslib.Code
