/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Iterate
import Mathlib.Tactic.Ring

/-!
# In-place Bellman–Ford from all vertices

Each arc reads the labels left by the preceding arc. Unlike `ArcGraph.dpRelax`, this scan
does not store walks or a second array. Every label is still the weight of a walk, and after
`k` passes it bounds the weight of every walk ending there with at most `k` arcs.

If a potential exists, deleting nonnegative cycles gives a short enough walk to prove
feasibility. The integer bounds at the end also apply to infeasible inputs, where a machine
must still represent every intermediate value.
-/

public section

namespace Cslib.Algorithms.ShortestPaths.InPlace

variable {V W : Type*}

/-- Interpret the triples in the scan as source, destination and weight. -/
@[expose] def tripleGraph : ArcGraph V (V × V × W) W :=
  ⟨fun (p, _, _) => p, fun (_, q, _) => q, fun (_, _, c) => c⟩

variable {A : List (V × V × W)} {h s : V → W}

/-- Every listed arc `(p, q, c)` imposes the inequality `h q ≤ h p + c`. -/
@[expose] def IsPotential [AddMonoid W] [LE W] (A : List (V × V × W)) (h : V → W) : Prop :=
  tripleGraph.IsFeasiblePotential (· ∈ A) h

theorem isPotential_append [AddMonoid W] [LE W] {B : List (V × V × W)} :
    IsPotential (A ++ B) h ↔ IsPotential A h ∧ IsPotential B h := by
  simp only [IsPotential, ArcGraph.IsFeasiblePotential, List.mem_append, or_imp, forall_and]

theorem isPotential_singleton [AddMonoid W] [LE W] {p q : V} {c : W} :
    IsPotential [(p, q, c)] h ↔ h q ≤ h p + c := by
  simp [IsPotential, ArcGraph.IsFeasiblePotential, tripleGraph]

variable [DecidableEq V] [AddCommMonoid W] [LinearOrder W]

/-- Lower the value at the end of an arc to what the arc allows. -/
@[expose] def relaxArc (h : V → W) : V × V × W → V → W
  | (p, q, c) => Function.update h q (min (h q) (h p + c))

/-- Scan the list once, reading each update immediately. -/
@[expose] def relaxPass (A : List (V × V × W)) (h : V → W) : V → W :=
  A.foldl relaxArc h

private theorem relaxArc_le (h : V → W) (a : V × V × W) (v : V) :
    relaxArc h a v ≤ h v := by
  obtain ⟨p, q, c⟩ := a
  by_cases hv : v = q
  · subst v; simp [relaxArc]
  · rw [relaxArc, Function.update_of_ne hv]

theorem relaxPass_le (A : List (V × V × W)) (h : V → W) (v : V) :
    relaxPass A h v ≤ h v := by
  induction A generalizing h with
  | nil => exact le_rfl
  | cons a A ih => exact (ih _).trans (relaxArc_le h a v)

theorem relaxPass_iterate_nonpos (A : List (V × V × W)) (k : ℕ) (v : V) :
    (relaxPass A)^[k] 0 v ≤ 0 :=
  Function.iterate_le_id_of_le_id (relaxPass_le A) k 0 v

private theorem exists_walk (A : List (V × V × W)) (k : ℕ) (v : V) :
    ∃ u l, tripleGraph.IsWalk (· ∈ A) u v l ∧ tripleGraph.walkWeight l = (relaxPass A)^[k] 0 v := by
  induction k generalizing v with
  | zero => exact ⟨v, [], rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', relaxPass]
    revert v
    refine List.foldlRecOn (motive := fun h : V → W =>
      ∀ v, ∃ u l, tripleGraph.IsWalk (· ∈ A) u v l ∧ tripleGraph.walkWeight l = h v) A _ ih ?_
    rintro h hw ⟨p, q, c⟩ ha v
    by_cases hv : v = q
    · subst v
      rw [relaxArc, Function.update_self]
      rcases min_choice (h q) (h p + c) with e | e
      · rw [e]; exact hw q
      · obtain ⟨u, l, hl, he⟩ := hw p
        refine ⟨u, l ++ [(p, q, c)], hl.append ⟨rfl, ha, rfl⟩, ?_⟩
        rw [ArcGraph.walkWeight_append, he, ArcGraph.walkWeight_cons, ArcGraph.walkWeight_nil,
          add_zero, e]
        rfl
    · rw [relaxArc, Function.update_of_ne hv]; exact hw v

private theorem relaxPass_le_of_mem [IsOrderedAddMonoid W] {p q : V} {c : W}
    (ha : (p, q, c) ∈ A) (h : V → W) : relaxPass A h q ≤ h p + c := by
  induction A generalizing h with
  | nil => simp at ha
  | cons b A ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (relaxPass_le A _ _).trans (by simp [relaxArc])
    · exact (ih ha _).trans (add_le_add (relaxArc_le h b p) le_rfl)

/-- The values are at least every nonpositive potential. -/
theorem le_relaxPass_iterate [IsOrderedAddMonoid W] (hs : IsPotential A s)
    (hs₀ : ∀ p, s p ≤ 0) (k : ℕ) (v : V) : s v ≤ (relaxPass A)^[k] 0 v := by
  obtain ⟨u, l, hl, he⟩ := exists_walk A k v
  rw [← he]
  exact (ArcGraph.IsFeasiblePotential.le_add_walkWeight hs hl).trans
    (add_le_of_nonpos_left (hs₀ u))

/-- If a potential exists, one pass per vertex finds the greatest nonpositive potential
(together with `le_relaxPass_iterate` and `relaxPass_iterate_nonpos`). -/
theorem relaxPass_iterate_isPotential [Fintype V] [IsOrderedCancelAddMonoid W]
    (hs : IsPotential A s) : IsPotential A ((relaxPass A)^[Fintype.card V] 0) := by
  rintro ⟨p, q, c⟩ ha
  obtain ⟨u, l, hl, he⟩ := exists_walk A (Fintype.card V) p
  have hw : tripleGraph.IsWalk (· ∈ A) u q (l ++ [(p, q, c)]) := hl.append ⟨rfl, ha, rfl⟩
  obtain ⟨l', -, hl', hle, hlen⟩ := hw.exists_sublist_length_lt_card
    (fun _ _ h => ArcGraph.IsFeasiblePotential.walkWeight_nonneg hs h)
  have hb := hl'.labels_le_walkWeight (fun k => (relaxPass A)^[k] 0)
    (relaxPass_iterate_nonpos A) (by
      rintro k ⟨x, y, w⟩ hx
      rw [Function.iterate_succ_apply']
      exact relaxPass_le_of_mem hx _) hlen.le
  refine hb.trans (hle.trans ?_)
  rw [ArcGraph.walkWeight_append, he, ArcGraph.walkWeight_cons, ArcGraph.walkWeight_nil, add_zero]
  exact le_rfl

section IntegerBounds

variable {A : List (V × V × ℤ)} {h : V → ℤ}

/-- A pass decreases a common lower bound on all labels by at most `W` per arc. -/
theorem sub_le_relaxPass {W : ℕ} (hW : ∀ {p q c}, (p, q, c) ∈ A → -(W : ℤ) ≤ c) {b : ℤ}
    (hb : ∀ p, b ≤ h p) (p : V) : b - A.length * W ≤ relaxPass A h p := by
  induction A generalizing h b with
  | nil => simpa [relaxPass] using hb p
  | cons a A ih =>
    have := ih (h := relaxArc h a) (b := b - W) (fun hc => hW (List.mem_cons_of_mem a hc))
      fun q => by
        obtain ⟨x, y, c⟩ := a
        rw [relaxArc]
        have h₁ := hb q
        by_cases hq : q = y
        · subst q
          rw [Function.update_self]
          have : -(W : ℤ) ≤ c := hW (List.mem_cons_self (a := (x, y, c)))
          have := hb x
          exact le_min (by omega) (by omega)
        · rw [Function.update_of_ne hq]
          omega
    rw [List.length_cons]
    push_cast
    calc b - (A.length + 1) * W = b - W - A.length * W := by ring
      _ ≤ _ := this

/-- The values do not get too small, even if there is no potential. -/
theorem neg_le_relaxPass_iterate {W : ℕ} (hW : ∀ {p q c}, (p, q, c) ∈ A → -(W : ℤ) ≤ c) (k : ℕ)
    (p : V) :
    -((k * A.length * W : ℕ) : ℤ) ≤ (relaxPass A)^[k] 0 p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans (le_of_eq ?_) (sub_le_relaxPass hW ih p)
    push_cast
    ring

-- The second parallel arc improves the label read by the next arc in the same pass.
private example : relaxPass [(0, 1, -1), (0, 1, -3), (1, 2, -2)] (0 : ℕ → ℤ) 2 = -5 := by
  decide

-- A negative loop in a separate component still rules out a potential.
private example (h : Bool → ℤ) : ¬ IsPotential [(true, true, -1)] h := by
  rw [isPotential_singleton]
  omega

end IntegerBounds

end Cslib.Algorithms.ShortestPaths.InPlace
