/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.MinimumScatter
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Marking the reachable descriptors

A wave sends the mark at each row to that row and to its two children, if
any. Use zero for marked and one for unmarked so minimum combines concurrent
proposals. An unchanged wave certifies closure. Given any type assignment,
the depth of its root bounds the number of waves before closure.

With several roots, the same wave computes the union of their layers.

## Main results

* `Signature.layer_iff` proves convergence by the depth of any admitted type.
* `Marking.scatter_spec` characterizes the next layer by the same minima
  that the minimum and exclusive write backends implement.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.ComponentLabeling.MinimumScatter

namespace Signature

variable (s : Signature)

/-- Slot zero is the self edge. A leaf repeats its self edge three times. -/
@[expose] def target (i : Fin s.size) (slot : Fin 3) : Fin s.size :=
  match s.edges i with
  | none => i
  | some (l, r) => if slot.val = 0 then i else if slot.val = 1 then l else r

theorem target_self (i : Fin s.size) : s.target i 0 = i := by
  cases eq : s.edges i <;> simp [target, eq]

/-- Marked after at most `k` edges from the root. -/
@[expose] def Layer : ℕ → Fin s.size → Prop
  | 0, i => s.root = i
  | k + 1, i => ∃ j, Layer k j ∧ ∃ slot, s.target j slot = i

variable {s} {i : Fin s.size} {k d : ℕ}

theorem Layer.next (h : s.Layer k i) : s.Layer (k + 1) i :=
  ⟨i, h, 0, s.target_self i⟩

theorem Layer.mono (h : s.Layer k i) (le : k ≤ d) : s.Layer d i := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.next

theorem Layer.reachable (h : s.Layer k i) : s.Reachable i := by
  induction k generalizing i with
  | zero => rw [Layer] at h; exact h ▸ .root
  | succ k ih =>
    obtain ⟨j, hj, slot, rfl⟩ := h
    have source := ih hj
    rw [target]
    split
    · exact source
    · rename_i l r edge
      split
      · exact source
      · exact .child source edge (by split <;> simp)

theorem layer_iff {Base X : Type*} {a : Mono Base X}
    (ok : s.Admits a) (bound : a.arrowDepth ≤ d) : s.Layer d i ↔ s.Reachable i := by
  refine ⟨Layer.reachable, fun h => ?_⟩
  obtain ⟨τ, typed, rfl⟩ := ok
  suffices ∃ k, s.Layer k i ∧ k + (τ i).arrowDepth ≤ (τ s.root).arrowDepth by
    obtain ⟨_, reach, le⟩ := this
    exact reach.mono (by omega)
  induction h with
  | root => exact ⟨0, rfl, by simp⟩
  | @child j l r c hj edge choice ih =>
    obtain ⟨k, atJ, depth⟩ := ih
    rw [typed _ hj _ _ edge, Ty.arrowDepth] at depth
    rcases choice with rfl | rfl
    · exact ⟨k + 1, ⟨j, atJ, 1, by simp [target, edge]⟩, by omega⟩
    · exact ⟨k + 1, ⟨j, atJ, 2, by simp [target, edge]⟩, by omega⟩

end Signature

namespace Marking

/-- A wave with any set of starting vertices. -/
@[expose] def Wave (s : Signature) (starts : Fin s.size → Prop)
    (k : ℕ) (i : Fin s.size) :=
  ∃ r, starts r ∧ Signature.Layer {s with root := r} k i

/-- All descriptors reachable from at least one starting vertex. -/
@[expose] def Marked (s : Signature) (starts : Fin s.size → Prop) (i : Fin s.size) :=
  ∃ r, starts r ∧ Signature.Reachable {s with root := r} i

variable {s : Signature} {starts : Fin s.size → Prop} {k : ℕ} {i : Fin s.size}

theorem wave_zero : Wave s starts 0 i ↔ starts i := by
  simp [Wave, Signature.Layer]

private theorem target_eq (r i : Fin s.size) (slot : Fin 3) :
    Signature.target {s with root := r} i slot = s.target i slot := by
  cases h : s.edges i <;> simp [Signature.target, h]

theorem wave_succ :
    Wave s starts (k + 1) i ↔ ∃ j, Wave s starts k j ∧ ∃ slot, s.target j slot = i := by
  constructor
  · rintro ⟨r, hr, j, hj, slot, eq⟩
    exact ⟨j, ⟨r, hr, hj⟩, slot, (target_eq r _ _).symm.trans eq⟩
  · rintro ⟨j, ⟨r, hr, hj⟩, slot, eq⟩
    exact ⟨r, hr, j, hj, slot, (target_eq r _ _).trans eq⟩

theorem Wave.marked (h : Wave s starts k i) : Marked s starts i := by
  obtain ⟨r, hr, hj⟩ := h
  exact ⟨r, hr, hj.reachable⟩

theorem Wave.next (h : Wave s starts k i) : Wave s starts (k + 1) i := by
  obtain ⟨r, hr, hj⟩ := h
  exact ⟨r, hr, hj.next⟩

theorem wave_stable (closed : ∀ j, Wave s starts (k + 1) j → Wave s starts k j) :
    Wave s starts k i ↔ Marked s starts i := by
  refine ⟨Wave.marked, ?_⟩
  rintro ⟨r, hr, reach⟩
  refine Signature.Reachable.rec (s := {s with root := r})
    (motive := fun j _ => Wave s starts k j) ?_ ?_ reach
  · exact ⟨r, hr, Signature.Layer.mono (k := 0) rfl (Nat.zero_le _)⟩
  · intro j l r c _ edge choice ih
    apply closed
    apply wave_succ.mpr
    change s.edges j = _ at edge
    rcases choice with rfl | rfl
    · exact ⟨j, ih, 1, by simp [Signature.target, edge]⟩
    · exact ⟨j, ih, 2, by simp [Signature.target, edge]⟩

/-- Every nonstationary wave adds a vertex. Even on cyclic graphs the
number of vertices therefore suffices as a bound on the search. -/
theorem Marked.wave_size (hit : Marked s starts i) : Wave s starts s.size i := by
  classical
  let seen (k) := Finset.univ.filter (Wave s starts k)
  have grows (k) : seen k ⊆ seen (k + 1) :=
    Finset.monotone_filter_right _ (fun _ _ h => h.next)
  have closed (k) (eq : (seen k).card = (seen (k + 1)).card) :
      ∀ j, Wave s starts (k + 1) j → Wave s starts k j := by
    have same := Finset.eq_of_subset_of_card_le (grows k) eq.ge
    intro j
    have iff : Wave s starts k j ↔ Wave s starts (k + 1) j := by
      simpa [seen] using Finset.ext_iff.mp same j
    exact iff.mpr
  have bound (k) : (seen k).card ≤ s.size := by
    simpa using Finset.card_le_univ (seen k)
  have stable (k) (eq : (seen k).card = (seen (k + 1)).card) :
      (seen (k + 1)).card = (seen (k + 2)).card := by
    apply congrArg Finset.card
    refine Finset.Subset.antisymm (grows _) ?_
    exact Finset.monotone_filter_right _ fun _ _ h =>
      ((wave_stable (closed k eq)).mpr h.marked).next
  have eq := Nat.stabilises_of_monotone
    (monotone_nat_of_le_succ fun k => Finset.card_le_card (grows k)) bound stable
    (Nat.le_succ s.size)
  exact (wave_stable (closed s.size eq.symm)).mpr hit

variable {marks : Fin s.size → Fin s.size}

/-- The negative encoding lets each wave use minimum arbitration. -/
@[expose] def Marks (s : Signature) (starts : Fin s.size → Prop) (k : ℕ)
    (marks : Fin s.size → Fin s.size) :=
  ∀ i, (marks i).val ≤ 1 ∧ ((marks i).val = 0 ↔ Wave s starts k i)

/-- Three consecutive proposals per vertex. -/
@[expose] def proposals (s : Signature) (marks : Fin s.size → Fin s.size)
    (i : Fin (s.size * 3)) : Option (Proposal s.size) :=
  let slot := (finProdFinEquiv (m := s.size) (n := 3)).symm i
  some ⟨s.target slot.1 slot.2, marks slot.1⟩

theorem covers (s : Signature) (marks : Fin s.size → Fin s.size) (i : Fin s.size) :
    marks i ∈ values (proposals s marks) i :=
  ⟨finProdFinEquiv (i, (0 : Fin 3)), by simp [proposals, s.target_self]⟩

theorem scatter_spec (h : Marks s starts k marks) {next : Fin s.size → Fin s.size}
    (least : ∀ i, IsLeast (values (proposals s marks) i) (next i)) :
    Marks s starts (k + 1) next := by
  intro i
  refine ⟨(Fin.le_def.mp ((least i).2 (covers ..))).trans (h i).1, ?_⟩
  rw [wave_succ]
  constructor
  · intro zero
    obtain ⟨j, hj⟩ := (least i).1
    obtain ⟨⟨v, slot⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [proposals, Equiv.symm_apply_apply, Option.some.injEq, Proposal.mk.injEq] at hj
    exact ⟨v, (h v).2.mp (hj.2.symm ▸ zero), slot, hj.1⟩
  · rintro ⟨v, live, slot, rfl⟩
    have candidate : marks v ∈ values (proposals s marks) (s.target v slot) :=
      ⟨finProdFinEquiv (v, slot), by simp [proposals]⟩
    exact Nat.eq_zero_of_le_zero ((Fin.le_def.mp ((least _).2 candidate)).trans_eq
      ((h v).2.mpr live))

end Marking

end Cslib.LambdaCalculus.HindleyMilner
