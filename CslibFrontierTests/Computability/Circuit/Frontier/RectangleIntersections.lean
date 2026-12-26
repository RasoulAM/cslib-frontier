/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (weighted rectangle boundary and integration tests)

import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialBasis
import CslibFrontier.Computability.Circuit.Frontier.Correlation.StateThinning
import Mathlib.Tactic.NormNum

/-! Boundary cases for weighted rectangle sums and a nested family on an actual Boolean cut. -/

-- These examples intentionally export no API.
set_option linter.privateModule false

open Finset Cslib.ForMathlib.Matrix Cslib.Circuits.Frontier

-- With no labels, distinguish no terms from the nonzero constant term on infinite sides.
example (C : Fin 0 → Set ℕ × Set ℕ) :
    weightedRectangleSupport ∅ (rectInter C) (fun _ => (3 : ℚ)) = ∅ ∧
    weightedRectangleSupport {∅} (rectInter C) (fun _ => (3 : ℚ)) =
      {(Set.univ, Set.univ)} := by
  classical
  constructor
  · ext P
    simp
  · ext P
    by_cases h : P = (Set.univ, Set.univ)
    · subst P
      norm_num [sum_filter]
    · simp [h, Ne.symm h]

-- The grouped binomial theorem also allows infinite coordinate sets. There is only the
-- degree-zero term, and only the empty subset can contribute to it.
open Classical in
example (X : Set ℕ) :
    (Matrix.of fun (_ : X → Bool) (_ : ↥Xᶜ → Bool) => (3 : ℝ)).rank ≤ 1 := by
  let C : Fin 0 → Set (X → Bool) × Set (↥Xᶜ → Bool) := Fin.elim0
  have h := rank_binomialBasis_le_weightedRectangleSupport X (fun _ => ∅) C
    (fun i => Fin.elim0 i) (fun _ => 3) 0
  have hcard := h.trans (card_weightedRectangleSupport_le ..)
  simpa using hcard.trans (Finset.card_filter_le ..)

-- Each rectangle is nonempty but their intersection has an empty first side.
example :
    let C : Fin 2 → Set (Fin 2) × Set ℕ := fun i => ({i}, {0})
    weightedRectangleSupport {{0, 1}} (rectInter C) (fun _ => (5 : ℚ)) = ∅ := by
  classical
  intro C
  ext P
  have he : ¬(rectInter C {0, 1}).1.Nonempty := by
    simp [rectInter, C, Set.Nonempty]
  by_cases h : rectInter C {0, 1} = P
  · subst P
    simp [he]
  · simp [h]

private def duplicate : Fin 2 → Set ℕ × Set ℕ := fun _ => ({0}, {1})

open Classical in
private theorem mem_duplicate {R : Type*} [Ring R] (w : Finset (Fin 2) → R)
    (P : Set ℕ × Set ℕ) :
    P ∈ weightedRectangleSupport {{0}, {1}} (rectInter duplicate) w ↔
      P = ({0}, {1}) ∧ w {0} + w {1} ≠ 0 := by
  have hs (i : Fin 2) : rectInter duplicate {i} = ({0}, {1}) := by
    ext <;> simp [rectInter, duplicate]
  rw [mem_weightedRectangleSupport, sum_filter, sum_insert (by decide), sum_singleton, hs, hs]
  by_cases h : P = ({0}, {1})
  · subst P
    simp
  · simp [h, Ne.symm h]

-- Duplicate labels give one term over the rationals, but opposite weights cancel;
-- in characteristic two even equal unit weights cancel.
example :
    weightedRectangleSupport {{0}, {1}} (rectInter duplicate) (fun _ => (1 : ℚ)) =
      {({0}, {1})} ∧
    weightedRectangleSupport {{0}, {1}} (rectInter duplicate)
      (fun t => if 0 ∈ t then (1 : ℚ) else -1) = ∅ ∧
    weightedRectangleSupport {{0}, {1}} (rectInter duplicate) (fun _ => (1 : ZMod 2)) = ∅ := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> ext P <;> rw [mem_duplicate]
  · norm_num
  · norm_num
  · simp [h2]

-- Every nonempty monotone family on a linear order has a greatest retained rectangle.
open Classical in
example {ι κ : Type*} [LinearOrder κ] (X : Set ι) (A : (ι → Bool) → Finset κ)
    (C : κ → Set (X → Bool) × Set (↥Xᶜ → Bool)) (hc : Monotone C)
    (hr : ∀ s, {x | s ∈ A x} = rectangle X (C s).1 (C s).2)
    (J : Finset κ) (hJ : J.Nonempty) :
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      if Disjoint (A ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (p, q))) J
      then (-1 : ℝ) else 1).rank ≤ 2 := by
  exact (rank_retainedSign_le_weightedRectangleSupport X A C hr J).trans
    (card_retainedSignSupport_le_two_of_greatest C (J.max'_mem hJ)
      (fun i hi => hc (J.le_max' i hi)))

private def cut : Set (Fin 3) := {0, 1}

private def rowCode (p : cut → Bool) : ℕ :=
  (if p ⟨0, by simp [cut]⟩ then 2 else 0) + (if p ⟨1, by simp [cut]⟩ then 1 else 0)

private def nested (i : Fin 3) : Set (cut → Bool) × Set (↥cutᶜ → Bool) :=
  ({p | rowCode p ≤ i.val}, {q | q ⟨2, by simp [cut]⟩ = false})

private def accepts (x : Fin 3 → Bool) : Finset (Fin 3) :=
  univ.filter fun i => rowCode (cut.domRestrict x) ≤ i.val ∧ x 2 = false

private theorem nested_mono : Monotone nested := fun _ _ hij =>
  ⟨fun _ hp => Nat.le_trans hp hij, le_rfl⟩

-- All three rectangles are nonempty, strictly nested, and the largest is proper.
example : (nested 0).1.Nonempty ∧ (nested 0).2.Nonempty ∧ nested 0 < nested 1 ∧
    nested 1 < nested 2 ∧ nested 2 < (Set.univ, Set.univ) := by
  refine ⟨⟨fun _ => false, show rowCode (fun _ => false) ≤ 0 by decide⟩,
    ⟨fun _ => false, rfl⟩,
    ⟨nested_mono (by decide), fun h => ?_⟩, ⟨nested_mono (by decide), fun h => ?_⟩,
    ⟨⟨Set.subset_univ _, Set.subset_univ _⟩, fun h => ?_⟩⟩
  · let p : cut → Bool := fun j => decide (j.val = 1)
    exact (show ¬rowCode p ≤ 0 by decide) (h.1 (show rowCode p ≤ 1 by decide))
  · let p : cut → Bool := fun j => decide (j.val = 0)
    exact (show ¬rowCode p ≤ 1 by decide) (h.1 (show rowCode p ≤ 2 by decide))
  · exact Bool.noConfusion (h.2 (Set.mem_univ (fun _ => true)))

private theorem nested_rect (s : Fin 3) :
    {x | s ∈ accepts x} = rectangle cut (nested s).1 (nested s).2 := by
  ext x
  simp [accepts, nested, Set.domRestrict]

open Classical in
example :
    let J := (univ : Finset (Fin 3))
    let S := (weightedRectangleSupport J.powerset (rectInter nested)
      (fun t => binomialSignWeight t.card)).card
    (Matrix.of fun (p : cut → Bool) (q : ↥cutᶜ → Bool) =>
      if Disjoint (accepts ((Equiv.piEquivPiSubtypeProd (· ∈ cut) fun _ => Bool).symm (p, q))) J
      then (-1 : ℝ) else 1).rank ≤ S ∧ S ≤ 2 ∧ 2 < 2 ^ J.card := by
  intro J S
  exact ⟨rank_retainedSign_le_weightedRectangleSupport cut accepts nested nested_rect J,
    card_retainedSignSupport_le_two_of_greatest nested (mem_univ 2)
      (fun i _ => nested_mono (Fin.le_last i)), by decide⟩

-- Keeping the same three labels misses no accepted input, so the only cost is the rank term.
open Matrix Classical in
example (Q : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    let N : ℝ := Fintype.card (Fin 3 → Bool)
    |correlation {x | Cslib.BitString.quadForm Q x} {x | (accepts x).Nonempty}| * N ≤
      √(2 / 2 ^ (Q + Qᵀ).cutRank cut) * N := by
  intro N
  let T := {x | (accepts x).Nonempty}
  have h := abs_correlation_quadForm_le_of_retainedStates Q cut T accepts nested
    (fun _ hx => hx) nested_rect univ
  have hmiss : (∑ x, if x ∈ T ∧ Disjoint (accepts x) univ then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun x _ => ite_eq_right ?_
    rintro ⟨⟨s, hs⟩, hd⟩
    exact disjoint_left.mp hd hs (mem_univ s)
  dsimp only at h
  rw [hmiss, mul_zero, zero_add] at h
  have hcard := card_retainedSignSupport_le_two_of_greatest nested (mem_univ 2)
    (fun i _ => nested_mono (Fin.le_last i))
  refine h.trans ?_
  gcongr
  exact_mod_cast hcard
