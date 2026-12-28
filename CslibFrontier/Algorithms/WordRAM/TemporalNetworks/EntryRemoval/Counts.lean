/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Values
import Mathlib.Tactic.SplitIfs

/-!
# The number of entries that the entry-removal program works on

The running time depends on the number of finite entries of the input. The program works on other
rows: those of the network after flattening, and its negative and nonnegative parts. Flattening does
not add entries (`numEntries_flatten_le`), and each part has at most two more for each link
(`sum_count_nonnegPart_le`, `sum_count_negPart_le`).
-/

@[expose] public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.Algorithms.TemporalNetworks
variable {n m : ℕ}

/-- The number of finite requirements and waits. -/
def numEntries (N : ExtendedSTNU (Fin n) (Fin m) ℤ) : ℕ :=
  ∑ x, count (N.req x) + ∑ x, count (N.wait x)

/-- The finite entries of a matrix. -/
private def support {p q : ℕ} (f : Fin p → Fin q → WithTop ℤ) : Finset (Fin p × Fin q) :=
  Finset.univ.filter fun e => f e.1 e.2 ≠ ⊤

private theorem mem_support {p q : ℕ} {f : Fin p → Fin q → WithTop ℤ} {e : Fin p × Fin q} :
    e ∈ support f ↔ f e.1 e.2 ≠ ⊤ := by simp [support]

private theorem sum_count_eq {p q : ℕ} (f : Fin p → Fin q → WithTop ℤ) :
    ∑ x, count (f x) = (support f).card := by
  unfold count countOn support
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

variable (N : ExtendedSTNU (Fin n) (Fin m) ℤ)

/-- A finite entry for given durations is a requirement, one of the two of a link, or comes from a
wait. -/
private theorem card_support_projection_le (ω : Fin m → ℤ) :
    (support (N.projection ω)).card ≤ numEntries N + 2 * m := by
  classical
  have hsub : support (N.projection ω) ⊆ (support N.req ∪ (support N.wait).image
      fun e => (e.1, N.act e.2)) ∪ (Finset.univ.image (fun k => (N.act k, N.tgt k)) ∪
        Finset.univ.image fun k => (N.tgt k, N.act k)) := by
    rintro ⟨x, z⟩ h
    rw [mem_support, projection_eq, pre_all] at h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, mem_support,
      Prod.mk.injEq, Prod.exists]
    by_contra hcon
    simp only [not_or, not_exists, not_and, not_not] at hcon
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hcon
    refine h ?_
    dsimp only at h₁ ⊢
    rw [h₁, top_inf_eq, Finset.inf_eq_top_iff]
    intro k _
    unfold linkEntry
    rw [ite_eq_right fun h => h₃ k h.1 h.2, top_inf_eq]
    split_ifs with ha ht
    · exact absurd ha (h₄ k ht)
    · have : N.wait x k = ⊤ := by_contra fun hw => h₂ x k hw rfl ha
      rw [this]; simp
    · rfl
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (support N.req ∪ (support N.wait).image
    fun e => (e.1, N.act e.2)) (Finset.univ.image (fun k => (N.act k, N.tgt k)) ∪
      Finset.univ.image fun k => (N.tgt k, N.act k))
  have h₃ := Finset.card_union_le (support N.req) ((support N.wait).image
    fun e => (e.1, N.act e.2))
  have h₄ := Finset.card_union_le (Finset.univ.image fun k => (N.act k, N.tgt k))
    (Finset.univ.image fun k => (N.tgt k, N.act k))
  have h₅ := Finset.card_image_le (s := support N.wait) (f := fun e => (e.1, N.act e.2))
  have h₆ := Finset.card_image_le (s := Finset.univ) (f := fun k => (N.act k, N.tgt k))
  have h₇ := Finset.card_image_le (s := Finset.univ) (f := fun k => (N.tgt k, N.act k))
  rw [Finset.card_univ, Fintype.card_fin] at h₆ h₇
  unfold numEntries
  rw [sum_count_eq, sum_count_eq]
  omega

theorem sum_count_nonnegPart_le : ∑ x, count (N.nonnegPart x) ≤ numEntries N + 2 * m := by
  rw [sum_count_eq]
  refine (Finset.card_le_card fun e h => ?_).trans (card_support_projection_le N N.upper)
  rw [mem_support] at h ⊢
  unfold ExtendedSTNU.nonnegPart at h
  split_ifs at h with h₀
  exacts [h, absurd rfl h]

theorem sum_count_negPart_le : ∑ x, count (N.negPart x) ≤ numEntries N + 2 * m := by
  rw [sum_count_eq]
  refine (Finset.card_le_card fun e h => ?_).trans (card_support_projection_le N N.lower)
  rw [mem_support] at h ⊢
  unfold ExtendedSTNU.negPart at h
  split_ifs at h with h₀
  exacts [h, absurd rfl h]

/-- Flattening moves or removes entries, but does not add any. -/
theorem numEntries_flatten_le (r : Fin n → Fin n) (o : Fin n → ℤ) :
    numEntries (N.flatten r o) ≤ numEntries N := by
  classical
  unfold numEntries
  simp only [sum_count_eq]
  refine add_le_add ?_ (Finset.card_le_card fun e h => ?_)
  · refine (Finset.card_le_card (t := (support N.req).image fun e =>
      if N.req e.1 e.2 < 0 then e else (r e.1, e.2)) ?_).trans Finset.card_image_le
    rintro ⟨i, j⟩ h
    rw [mem_support] at h
    simp only [Finset.mem_image, mem_support, Prod.exists]
    by_contra hcon
    push Not at hcon
    refine h ?_
    dsimp only [ExtendedSTNU.flatten]
    split_ifs with h₁ h₂
    · rfl
    · exact absurd (ite_eq_left h₂) (hcon i j h₂.ne_top)
    · rw [top_inf_eq, Finset.inf_eq_top_iff]
      intro y _
      split_ifs with h₃
      · by_cases hy : N.req y j = ⊤
        · rw [hy, add_top]
        · exact absurd (by rw [ite_eq_right h₃.2.not_gt, h₃.1]) (hcon y j hy)
      · rfl
  · rw [mem_support] at h ⊢
    dsimp only [ExtendedSTNU.flatten] at h
    split_ifs at h with h₀
    exacts [absurd rfl h, h]
end Cslib.Algorithms.WordRAM.EntryRemoval
