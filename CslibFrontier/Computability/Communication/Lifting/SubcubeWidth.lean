/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

/-!
# Subcube search over a finite alphabet

`Narrow` is the inductive form of bounded-width subcube-DAG protocols
[DeRezendeVinyals2025, Section 2]. The children may be arbitrary covering
subcubes. Sharing is immaterial for width, since a finite DAG can be
unfolded into a tree with the same node labels.
-/

namespace Cslib.Communication.Lifting
open Finset

variable {n c w : ℕ} {O : Type} {S : (Fin n → Fin c) → O → Prop}

/-- A search protocol starting with a fixed set of coordinates, of
width at most w, with at most c children per node. Duplicate children
may be used when the fan-out is smaller. -/
public inductive Narrow (S : (Fin n → Fin c) → O → Prop) (w : ℕ) :
    Finset (Fin n) → (Fin n → Fin c) → Prop
  | answer {I p} (size : #I ≤ w) (o : O)
      (sound : ∀ z : Fin n → Fin c, (∀ i ∈ I, z i = p i) → S z o) : Narrow S w I p
  | branch {I p} (size : #I ≤ w) (T : Fin c → Finset (Fin n)) (q : Fin c → Fin n → Fin c)
      (cover : ∀ z : Fin n → Fin c, (∀ i ∈ I, z i = p i) →
        ∃ a, ∀ i ∈ T a, z i = q a i)
      (next : ∀ a, Narrow S w (T a) (q a)) : Narrow S w I p

/-- Fixing more coordinates keeps a protocol valid while the width allows it. -/
private theorem Narrow.mono {I J : Finset (Fin n)} {p : Fin n → Fin c} (h : Narrow S w J p)
    (sub : J ⊆ I) (size : #I ≤ w) : Narrow S w I p := by
  cases h with
  | answer _ o sound => exact .answer size o fun z hz => sound z fun i hi => hz i (sub hi)
  | branch _ T q cover next =>
    exact .branch size T q (fun z hz => cover z fun i hi => hz i (sub hi)) next

/-- A new set of fixed coordinates can always be answered consistently
with the old values when the current subcube is hard. -/
public theorem exists_hard_extension {I J : Finset (Fin n)} {p : Fin n → Fin c}
    (size : #I ≤ w) (hard : ¬ Narrow S w I p) :
    ∃ z : Fin n → Fin c, (∀ i ∈ I, z i = p i) ∧ ¬ Narrow S w J z := by
  classical
  by_cases small : #J ≤ w
  swap
  · exact ⟨p, fun _ _ => rfl, fun h => small (by cases h <;> assumption)⟩
  by_contra! h
  have build (T : Finset (Fin n)) (sub : T ⊆ J) (u : Fin n → Fin c)
      (fixed : ∀ i ∈ I, u i = p i) (dis : Disjoint T I) :
      Narrow S w (J \ T) u := by
    induction T using Finset.induction_on generalizing u with
    | empty =>
      simpa using h u fixed
    | @insert i T hi ih =>
      have ni : i ∉ I := fun mem => disjoint_left.mp dis (mem_insert_self _ _) mem
      have ds := Disjoint.mono_left (subset_insert i T) dis
      have le := (card_le_card (sdiff_subset (s := J) (t := insert i T))).trans small
      refine .branch le (fun _ => J \ T) (fun a => Function.update u i a) ?_ ?_
      · intro z hz
        refine ⟨z i, fun j hj => ?_⟩
        by_cases eq : j = i
        · simp [eq]
        rw [Function.update_of_ne eq]
        exact hz j (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun h =>
          (mem_sdiff.mp hj).2 ((mem_insert.mp h).resolve_left eq)⟩)
      · intro a
        refine ih ((subset_insert i T).trans sub) _ ?_ ds
        intro j hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction), fixed j hj]
  have sub : J \ I ⊆ J := sdiff_subset
  have first := build _ sub p (fun _ _ => rfl) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  refine hard (first.mono (fun i hi => ?_) size)
  exact by_contra fun h => (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, h⟩)

end Cslib.Communication.Lifting
