/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsAnySchema
public import CslibFrontier.Computability.Languages.Code.WordSchemaFlatten

/-!
# Instances of concatenations of one-sided factorizations

The concatenation `[φ]` of an ω-sequence `φ` of words [JurgensenKonstantinidis1997, p. 519],
some of which may be empty, is `WordSchema.flatten (.inf φ)`: a right-infinite word schema, or
a finite one when `φ` is empty from some index on. This file describes its instance at time `0`
as a partial map on `ℤ` through the concatenations `(φ.take N).flatten` of the prefixes of `φ`:
position `p` carries the `p`-th letter of every prefix concatenation long enough to have one,
and the positions are those reached by some prefix concatenation. Reading backwards
(`AnySchema.reverse`) gives the same description for left-infinite concatenations
`⋯ φ(1) φ(0)`, with position `-p` carrying the `p`-th letter from the end.

These descriptions do not refer to the filtering of empty words in `WordSchema.flatten`, so they
can be used to identify concatenations of factorizations with empty factors with given partial
maps.

## Main results

* `AnySchema.toInst_flatten_inf`, `AnySchema.inDom_flatten_inf_iff`: the instance of a
  right-infinite concatenation, position by position; `AnySchema.toInst_flatten_inf_factor`:
  where each factor sits.
* `AnySchema.eq_toInst_flatten_inf`: a partial map with these values, defined only at such
  positions, is that instance.
* `AnySchema.toInst_reverse_flatten_inf`, `AnySchema.toInst_reverse_flatten_inf_factor`,
  `AnySchema.inDom_reverse_flatten_inf_iff`,
  `AnySchema.eq_toInst_reverse_flatten_inf`: the same for left-infinite concatenations, read
  backwards from position `0`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §2.
-/

@[expose] public section

namespace Cslib.Language.AnySchema

open Cslib.ωSequence

variable {α : Type*} [Inhabited α]

/-- The instance at time `0` of the concatenation of `f`: position `p` carries the `p`-th
letter of every long enough prefix concatenation. -/
theorem toInst_flatten_inf (f : ωSequence (List α)) {N p : ℕ}
    (hp : p < (f.take N).flatten.length) :
    (ofSchema (WordSchema.flatten (.inf f))).toInst 0 p = (f.take N).flatten[p]? := by
  by_cases hf : ∃ M, ∀ k, M ≤ k → f k = []
  · obtain ⟨M, hM⟩ := hf
    rw [WordSchema.flatten_inf_of_forall_nil hM]
    simp only [toInst, show (0 : ℤ) ≤ p by omega, ite_true, sub_zero, Int.toNat_natCast]
    rcases le_total N M with h | h
    · obtain ⟨u, hu⟩ := WordSchema.flatten_take_prefix f h
      rw [← hu, List.getElem?_append_left hp]
    · rw [WordSchema.flatten_take_eq_of_forall_nil hM h]
  · obtain ⟨t, ht, hpre⟩ := WordSchema.exists_flatten_inf_eq_inf hf
    rw [ht, ← hpre N, List.getElem?_eq_getElem (by rw [length_take]; exact hp)]
    simp only [toInst, show (0 : ℤ) ≤ p by omega, ite_true, sub_zero, Int.toNat_natCast, take_get]

/-- The word `f k` occupies the positions `|f(0) ⋯ f(k - 1)| + t`, `t < |f k|`, of the instance
at time `0` of the concatenation of `f`. -/
theorem toInst_flatten_inf_factor (f : ωSequence (List α)) (k : ℕ) {t : ℕ}
    (ht : t < (f k).length) :
    (ofSchema (WordSchema.flatten (.inf f))).toInst 0 (((f.take k).flatten.length + t : ℕ) : ℤ) =
      (f k)[t]? := by
  have hP : (f.take (k + 1)).flatten = (f.take k).flatten ++ f k := by
    rw [take_succ', List.flatten_append, List.flatten_singleton]
  rw [toInst_flatten_inf f (N := k + 1) (by rw [hP, List.length_append]; omega), hP,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The positions of the instance at time `0` of the concatenation of `f` are those reached by
some prefix concatenation. -/
theorem inDom_flatten_inf_iff (f : ωSequence (List α)) (i : ℤ) :
    (ofSchema (WordSchema.flatten (.inf f))).InDom 0 i ↔
      0 ≤ i ∧ ∃ N, i < (f.take N).flatten.length := by
  by_cases hf : ∃ M, ∀ k, M ≤ k → f k = []
  · obtain ⟨M, hM⟩ := hf
    rw [WordSchema.flatten_inf_of_forall_nil hM]
    simp only [InDom, zero_add]
    refine and_congr_right fun _ => ⟨fun h => ⟨M, h⟩, fun ⟨N, hN⟩ => ?_⟩
    rcases le_total N M with h | h
    · have := (WordSchema.flatten_take_prefix f h).length_le
      omega
    · rwa [WordSchema.flatten_take_eq_of_forall_nil hM h] at hN
  · obtain ⟨t, ht, -⟩ := WordSchema.exists_flatten_inf_eq_inf hf
    rw [ht]
    simp only [InDom, iff_self_and]
    intro hi
    obtain ⟨N, hN⟩ := WordSchema.exists_le_length_flatten_take hf (i.toNat + 1)
    exact ⟨N, by omega⟩

/-- A partial map with the values of `toInst_flatten_inf` and with positions among those of
`inDom_flatten_inf_iff` is the instance at time `0` of the concatenation of `f`. -/
theorem eq_toInst_flatten_inf {f : ωSequence (List α)} {F : ℤ → Option α}
    (hv : ∀ N p : ℕ, p < (f.take N).flatten.length → F p = (f.take N).flatten[p]?)
    (hd : ∀ i, (F i).isSome → 0 ≤ i ∧ ∃ N, i < (f.take N).flatten.length) :
    F = (ofSchema (WordSchema.flatten (.inf f))).toInst 0 := by
  funext i
  by_cases hi : 0 ≤ i ∧ ∃ N, i < (f.take N).flatten.length
  · obtain ⟨h₀, N, hN⟩ := hi
    have hp : i.toNat < (f.take N).flatten.length := by omega
    rw [show i = (i.toNat : ℤ) by omega, hv N _ hp, toInst_flatten_inf f hp]
  · rw [Option.not_isSome_iff_eq_none.mp (fun h => hi (hd i h)),
      Option.not_isSome_iff_eq_none.mp fun h =>
        hi ((inDom_flatten_inf_iff f i).mp ((isSome_toInst _ _ _).mp h))]

/-! ### Left-infinite concatenations -/

/-- The left-infinite concatenation `⋯ f(1) f(0)`: the reversal of the right-infinite
concatenation of the reversed words. -/
noncomputable abbrev negFlatten (f : ωSequence (List α)) : AnySchema α :=
  (ofSchema (WordSchema.flatten (.inf ⟨fun k => (f k).reverse⟩))).reverse

/-- The time at which the last letter of `f(0)` (or of the last nonempty word) of the
left-infinite concatenation is at position `0`. -/
noncomputable abbrev negFlattenTime (f : ωSequence (List α)) : ℤ :=
  (ofSchema (WordSchema.flatten (.inf ⟨fun k => (f k).reverse⟩))).mirrorTime 0

omit [Inhabited α] in
private theorem flatten_take_reverse (f : ωSequence (List α)) (N : ℕ) :
    ((⟨fun k => (f k).reverse⟩ : ωSequence (List α)).take N).flatten =
      ((f.take N).map List.reverse).flatten := by
  rw [map_take]
  rfl

/-- The instance of the left-infinite concatenation of `f` read backwards: position `-p` carries
the `p`-th letter from the end of every long enough concatenation `f(N - 1) ⋯ f(0)`. -/
theorem toInst_reverse_flatten_inf (f : ωSequence (List α)) {N p : ℕ}
    (hp : p < ((f.take N).map List.reverse).flatten.length) :
    (negFlatten f).toInst (negFlattenTime f) (-p) = ((f.take N).map List.reverse).flatten[p]? := by
  rw [toInst_reverse]
  simp only [neg_neg]
  rw [← flatten_take_reverse]
  exact toInst_flatten_inf _ (by rwa [flatten_take_reverse])

/-- In the left-infinite concatenation of `f`, the word `f k` occupies the positions
`-(|f(k - 1) ⋯ f(0)| + t)`, carrying its letters from the end. -/
theorem toInst_reverse_flatten_inf_factor (f : ωSequence (List α)) (k : ℕ) {t : ℕ}
    (ht : t < (f k).length) :
    (negFlatten f).toInst (negFlattenTime f)
      (-(((f.take k).map List.reverse).flatten.length + t : ℕ)) = (f k).reverse[t]? := by
  rw [toInst_reverse]
  simp only [neg_neg]
  have := toInst_flatten_inf_factor (⟨fun k => (f k).reverse⟩ : ωSequence (List α)) k
    (t := t) (by simpa using ht)
  rwa [flatten_take_reverse] at this

theorem inDom_reverse_flatten_inf_iff (f : ωSequence (List α)) (i : ℤ) :
    (negFlatten f).InDom (negFlattenTime f) i ↔
      i ≤ 0 ∧ ∃ N, -i < ((f.take N).map List.reverse).flatten.length := by
  rw [← isSome_toInst, toInst_reverse, isSome_toInst, inDom_flatten_inf_iff]
  simp only [flatten_take_reverse, Left.nonneg_neg_iff]

/-- A partial map with the values of `toInst_reverse_flatten_inf` and with positions among those
of `inDom_reverse_flatten_inf_iff` is the instance of the left-infinite concatenation of `f` at the
time `negFlattenTime f`. -/
theorem eq_toInst_reverse_flatten_inf {f : ωSequence (List α)} {F : ℤ → Option α}
    (hv : ∀ N p : ℕ, p < ((f.take N).map List.reverse).flatten.length →
      F (-p) = ((f.take N).map List.reverse).flatten[p]?)
    (hd : ∀ i, (F i).isSome → i ≤ 0 ∧ ∃ N, -i < ((f.take N).map List.reverse).flatten.length) :
    F = (negFlatten f).toInst (negFlattenTime f) := by
  have key := eq_toInst_flatten_inf (f := ⟨fun k => (f k).reverse⟩) (F := fun i => F (-i))
    (fun N p hp => by
      rw [flatten_take_reverse] at hp ⊢
      exact hv N p hp)
    (fun i h => by
      simpa only [flatten_take_reverse, neg_nonpos, neg_neg] using hd (-i) h)
  funext i
  rw [toInst_reverse, ← key]
  simp only [neg_neg]

end Cslib.Language.AnySchema
