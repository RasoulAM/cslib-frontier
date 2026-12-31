/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Storage
public import CslibFrontier.Computability.PRAM.BlockTransfer
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.SortSpace

/-!
# Layout for the weighted forest computation

The caller supplies three input columns. Forest marks use the same
record numbers as the inputs. An ID array is the only extra working
column besides the ranked graph workspace.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Weighted

open Algorithms.ChongHanLam.Dyadic (height)

/-- All columns of the weighted program. -/
inductive Column
  /-- First endpoint. -/
  | left
  /-- Second endpoint. -/
  | right
  /-- Complete, unsigned weight words. -/
  | weight
  /-- Binary output marks. -/
  | mark
  /-- Output representatives. -/
  | label
  /-- Original slot at each rank. -/
  | perm
  /-- All tables of the ranked graph machine. -/
  | work
  deriving DecidableEq

/-- Length of each column, including the nested workspace. -/
@[expose] def lengths (n m : ℕ) : Column → ℕ
  | .label => n
  | .work => Ranked.words n m
  | _ => m

/-- Arbitrary nonoverlapping placement, for use in a larger program. -/
abbrev Layout (n m M : ℕ) := Tables (lengths n m) M

variable {n m M w : ℕ} (T : Layout n m M)

/-- The ranked machine uses the large work block. -/
def core : Tables (Ranked.size n m (height n m)) M := Ranked.packed (T.block .work)

/-- The digit sorts use the same scratch as the ranked graph program. -/
def scratch := Ranked.edgeScratch (core T)

/-- Working columns that can be overwritten. -/
@[expose] def temporary : Set (Fin M) :=
  Set.range (T.block .work).cell ∪ Set.range (T.block .perm).cell

/-- The frame allows changes to scratch and output only. In particular,
the final endpoint and weight columns agree with the input. -/
@[expose] def written : Set (Fin M) :=
  temporary T ∪ (Set.range (T.block .mark).cell ∪ Set.range (T.block .label).cell)

theorem core_subset (a : Ranked.Name m (height n m)) :
    Set.range ((core T).block a).cell ⊆ Set.range (T.block .work).cell :=
  Ranked.packed_subset (n := n) (m := m) (T.block .work) a

theorem scratch_subset :
    Set.range (scratch T).cell ⊆ Set.range (T.block .work).cell :=
  (Ranked.edgeScratch_subset (core T)).trans (core_subset T _)

theorem untouched {c : Column} (hw : c ≠ .work) (hp : c ≠ .perm) :
    Disjoint (temporary T) (Set.range (T.block c).cell) :=
  Disjoint.union_left (T.disjoint (Ne.symm hw)) (T.disjoint (Ne.symm hp))

/-- Input records can be placed in any order, with arbitrary unused memory. -/
structure Input (memory : Memory M w) (lv rv : Fin m → Fin n) (wt : Fin m → ℕ) : Prop where
  /-- First endpoint array. -/
  left : (T.block .left).Has memory (fun e : Fin m => (lv e).val)
  /-- Second endpoint array. -/
  right : (T.block .right).Has memory (fun e : Fin m => (rv e).val)
  /-- Unsigned weights, with no sentinel reserved. -/
  weight : (T.block .weight).Has memory wt
  /-- Weight words distinguish all records. -/
  distinct : Function.Injective wt

/-- Original record IDs after the digit sorts. -/
@[expose] def IDs (memory : Memory M w) (p : Equiv.Perm (Fin m)) : Prop :=
  (T.block .perm).Has memory (fun i : Fin m => (p i).val)

end Cslib.PRAM.ComponentLabeling.Weighted
