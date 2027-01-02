/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Routes
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Exclusive exchange of cuts at all heights

A new key with a real pivot receives exactly one starting cut. All
other slots keep the zero placed there at the end of the previous merge.
-/

public section

namespace Cslib.PRAM.Segmented.Route

open Algorithms.Cole Algorithms.Cole.Segmented Algorithms.Cole.Links

variable {D R h s w : ℕ} {A : Layout D R} {S : Image}

/-- Eight senders for each slot, four offsets on each side. -/
def sender (D : ℕ) : Fin (D * 8) ≃ Sender D :=
  let side : Fin 8 ≃ Bool × Fin 4 :=
    finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (Equiv.refl (Fin 4)))
  let split : Fin (D * 8) ≃ Fin D × Bool × Fin 4 :=
    finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr side)
  split.trans ⟨fun (i, b, k) => ⟨i, b, k⟩, fun j => (j.slot, j.side, j.offset),
    fun _ => rfl, fun _ => rfl⟩

/-- The level at height `h` gives its samples to the parents at height `h + 1`. -/
@[expose] def batch (D R h : ℕ) : Batch (Column R) :=
  ⟨col .cross (h + 1), D * 8, fun i => job h (sender D i)⟩

/-- One simultaneous scatter across all nonleaf levels. -/
@[expose] def exchange (D R : ℕ) : List (Batch (Column R)) :=
  (List.finRange R).map fun h : Fin R => batch D R h

/-- The first interval uses the zero in the cleared cross column. -/
@[expose] def received (A : Layout D R) (s : ℕ) : Matrix
  | 0, _ => 0
  | h + 1, i =>
    if A.key i ∈ A.sent h s (A.node h i) ∧ A.key i ∉ A.work (h + 1) s (A.node (h + 1) i)
    then Sender.seed A h s i else 0

variable (W : Width D w) (H : Ready S A s) (hh : h < R)

include W H hh

private theorem active (k : Fin (D * 8)) :
    (batch D R h).Active (view S) k ↔ (sender D k).Selected A h s := by
  obtain ⟨x, hx, he⟩ := guard_eval W H hh (sender D k)
  change (job h (sender D k) : TableStore (Column R)).test.den (view S) ≠ 0 ↔ _
  rwa [hx.2]

private theorem effect (clear : S .cross = 0) :
    Batch.Effect (rows D) w mergeSteps mergeRegs (view S) (batch D R h) (received A s (h + 1)) := by
  constructor
  · intro k _
    obtain ⟨_, e, _⟩ := guard_eval W H hh (sender D k)
    exact e.1
  · intro k hk
    have sel := (active W H hh k).1 hk
    have ind := index_eval W H hh sel
    have payload := payload_eval W H hh sel
    exact ⟨ind.1, ind.2.symm ▸ (Sender.destination sel hh).1, payload.1⟩
  · exact fun k => job_bound h (sender D k)
  · intro i j hi hj he
    have si := (active W H hh i).1 hi
    have sj := (active W H hh j).1 hj
    have eq := (index_eval W H hh si).2.symm.trans (he.trans (index_eval W H hh sj).2)
    exact (sender D).injective (Sender.exclusive si sj hh eq)
  · intro k hk
    have sel := (active W H hh k).1 hk
    rw [show ((batch D R h).job k).index.den (view S) = _ from (index_eval W H hh sel).2,
      received, ite_eq_left (Sender.fresh sel hh)]
    exact (payload_eval W H hh sel).2.symm
  · intro i hi none
    refine Eq.trans ?_ (congrFun (lookup S .cross hh) i).symm
    rw [received, clear]
    split
    · rename_i fresh
      by_cases pos : cut (A.work (h + 1) s (A.node (h + 1) i)) (A.key i) = 0
      · simp [Sender.seed, pos, cut_zero]
      obtain ⟨j, sel, eq⟩ := Sender.covers hi hh fresh.1 fresh.2 pos
      obtain ⟨k, rfl⟩ := (sender D).surjective j
      exact (none k ((active W H hh k).2 sel) ((index_eval W H hh sel).2.trans eq)).elim
    · rfl

omit W H hh in
theorem exchange_spec (W : Width D w) (A : Layout D R) (s : ℕ) :
    Stage D R w (image A (working A s) (samples A s) (cuts A s) 0)
      (exchange D R) (image A (working A s) (samples A s) (cuts A s) (received A s))
      ((R + 1) * (D * 8)) := by
  let S := image A (working A s) (samples A s) (cuts A s) 0
  have H : Ready S A s := ⟨fixed_image .., fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine scatter_levels (width := 8) (a := .cross) (make := batch D R) ?_ (fun _ => le_rfl)
    (fun k => effect W H k.isLt rfl) ?_ rfl
  · intro k
    simp [batch, col, Fin.ext_iff]
  · intro a ha
    cases a <;> first | rfl | contradiction

end Cslib.PRAM.Segmented.Route
