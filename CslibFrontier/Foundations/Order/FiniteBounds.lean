/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/DenselyOrdered.lean`)

public import CslibFrontier.Init

import Mathlib.Data.Finset.DenselyOrdered

/-!
# A common point between finite mixed bounds

A finite family of lower and upper bounds has a common point when every lower bound is
compatible with every upper bound. Each endpoint can be open or closed. A strict endpoint on
either side makes the corresponding pairwise compatibility strict; when two endpoints coincide,
pairwise compatibility therefore forces both endpoints to be closed.

The empty-family cases use the absence of endpoints in an inhabited dense linear order. This
statement is the common order-theoretic step behind matrix Fourier–Motzkin elimination and the
executable rational Fourier–Motzkin procedure.
-/

public section

namespace Cslib.ForMathlib.Finset

open scoped Classical in
/-- Choose a point satisfying finite lower and upper bounds, each individually strict or weak.

Pairwise compatibility must be strict exactly when at least one of the two endpoints is strict.
The statement includes empty lower or upper families. -/
theorem exists_between_of_pairwise_mixed {α β K : Type*} [LinearOrder K] [DenselyOrdered K]
    [NoMaxOrder K] [NoMinOrder K] [Nonempty K] (L : Finset α) (U : Finset β)
    (lo : α → K) (hi : β → K) (lowerStrict : α → Bool) (upperStrict : β → Bool)
    (hpair : ∀ l ∈ L, ∀ u ∈ U,
      if lowerStrict l || upperStrict u then lo l < hi u else lo l ≤ hi u) :
    ∃ x, (∀ l ∈ L, if lowerStrict l then lo l < x else lo l ≤ x) ∧
      ∀ u ∈ U, if upperStrict u then x < hi u else x ≤ hi u := by
  have pair_le {l : α} (hl : l ∈ L) {u : β} (hu : u ∈ U) : lo l ≤ hi u := by
    have h := hpair l hl u hu
    split at h
    · exact h.le
    · exact h
  have of_lt {s : Bool} {a b : K} (h : a < b) : if s then a < b else a ≤ b := by
    cases s <;> simp [h, h.le]
  by_cases heq : ∃ l ∈ L, ∃ u ∈ U, lo l = hi u
  · obtain ⟨l₀, hl₀, u₀, hu₀, hlu⟩ := heq
    refine ⟨lo l₀, fun l hl => ?_, fun u hu => ?_⟩
    · cases hls : lowerStrict l
      · simpa [hls, hlu] using pair_le hl hu₀
      · have h := hpair l hl u₀ hu₀
        simpa [hls, hlu] using h
    · cases hus : upperStrict u
      · simpa [hus, hlu] using pair_le hl₀ hu
      · have h := hpair l₀ hl₀ u hu
        simpa [hus, hlu] using h
  · have hstrict : ∀ l ∈ L, ∀ u ∈ U, lo l < hi u := by
      intro l hl u hu
      exact lt_of_le_of_ne (pair_le hl hu) fun h => heq ⟨l, hl, u, hu, h⟩
    obtain ⟨x, hlo, hhi⟩ := (L.image lo).exists_between' (U.image hi) (by
      intro a ha b hb
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      exact hstrict l hl u hu)
    exact ⟨x, fun l hl => of_lt (hlo (lo l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)),
      fun u hu => of_lt (hhi (hi u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩))⟩

end Cslib.ForMathlib.Finset
