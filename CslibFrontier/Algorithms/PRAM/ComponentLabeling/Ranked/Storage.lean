/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Capacity
import Mathlib.Tactic.Ring

/-!
# Packing and running the ranked graph machine

The shared block contains the adjacency and forest tables followed by
a single workspace for every width. The register bound uses the maximum
of the three passes, since the passes execute sequentially.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open Algorithms.ChongHanLam.Dyadic

variable {n m M H P : ℕ}

/-- The two families in storage order. -/
def names (m H : ℕ) : List (Name m H) :=
  ForestLabels.names.map Sum.inl ++ (Overlap.names m H).map Sum.inr

theorem mem_names (a : Name m H) : a ∈ names m H := by
  cases a with
  | inl b => exact List.mem_append_left _ (List.mem_map_of_mem (ForestLabels.mem_names b))
  | inr b => exact List.mem_append_right _ (List.mem_map_of_mem (Overlap.mem_names b))

/-- Storage including the graph arrays and all scratch. -/
@[expose] def words (n m : ℕ) : ℕ :=
  let H := height n m
  ((names m H).map (size n m H)).sum

theorem words_eq (n m : ℕ) : words n m =
    2 * n + 13 * m + 16 * Cole.padded (n + 2 * m) +
      (Overlap.names m (height n m)).length * (2 * m) := by
  rw [words]
  dsimp only
  rw [names, List.map_append, List.sum_append, List.map_map, List.map_map]
  change (ForestLabels.names.map (ForestLabels.size n m)).sum +
    ((Overlap.names m _).map (fun _ => 2 * m)).sum = _
  rw [ForestLabels.sum_size, List.map_const', List.sum_replicate_nat]

theorem words_le (n m : ℕ) : words n m ≤ 181 * (n + m + 2) * logSize n m := by
  have rooms := (Overlap.length_names m (height n m)).trans
    (Nat.mul_le_mul_left _ (volume_le n m))
  have count : (Overlap.names m (height n m)).length * (2 * m) ≤
      160 * (n + m + 2) * logSize n m := by
    calc
      _ ≤ 16 * (5 * logSize n m) * (2 * (n + m + 2)) := Nat.mul_le_mul rooms (by omega)
      _ = _ := by ring
  have := padded_le n m
  rw [words_eq]
  simp only [Nat.mul_assoc] at count ⊢
  omega

/-- Hash the fixed field names and the two level indices. The root
tables and journal share a bucket. Equality checks the whole name. -/
local instance {H : ℕ} : Hashable (Name m H) where
  hash
    | .inl a => hash (ForestLabels.names.idxOf a)
    | .inr (.pool j (.inl c)) => hash (j.val, c.ctorIdx)
    | .inr (.pool j (.inr (f, i))) => hash (j.val, Segmented.fields.idxOf f, i.val)
    | .inr _ => hash H

/-- Pack all arrays into one supplied block. Tabulate the addresses before
compiling the phase expressions. -/
def packed (space : Block (words n m) M) : Tables (size n m (height n m)) M :=
  (Tables.packed _ mem_names space).indexed _ mem_names

theorem packed_subset (space : Block (words n m) M) (a : Name m (height n m)) :
    Set.range ((packed space).block a).cell ⊆ Set.range space.cell := by
  rw [packed, Tables.indexed_block]
  exact Tables.packed_subset _ mem_names space a

theorem limit_time (n m M : ℕ) :
    (limit n m (height n m) M).time ≤ 615000 * logSize n m := by
  have hp := log_pos n m
  have reports := reports_le n m
  have hd := depth_le n m
  have lab := ForestLabels.limit_time n m M (Nat.clog 2 (2 * m))
  have rounds := Nat.clog_mono_right 2 (Nat.le_add_left (2 * m) n)
  simp only [ForestLabels.limit, Usage.thenDo] at lab
  simp only [limit, Usage.thenDo, sweepLimit, Segmented.traceLimit, Overlap.duration, Overlap.tick,
    Segmented.mergeSteps]
  unfold depth at *
  omega

/-- The peak register use is bounded by the larger of the ordinary
adjacency sort and the four local words per lane in the schedule. -/
@[expose] def registers (n m : ℕ) : ℕ :=
  max (112 * Cole.padded (n + 2 * m)) (Overlap.lanes m (height n m) * (Segmented.mergeRegs + 1))

theorem registers_le (n m : ℕ) : registers n m ≤ 120 * (n + m + 2) * logSize n m := by
  have lanes : Overlap.lanes m (height n m) ≤ workers n m := le_max_right ..
  have := workers_le n m
  have := (padded_le n m).2
  simp only [registers, Segmented.mergeRegs, Nat.mul_assoc] at *
  omega

theorem linear_le (n m : ℕ) : 112 * (n + 2 * m) ≤ registers n m :=
  (Nat.mul_le_mul_left _ (show n + 2 * m ≤ Cole.padded _ from
    Nat.le_pow_clog Nat.one_lt_two _)).trans (le_max_left ..)

theorem limit_space (n m M : ℕ) :
    (limit n m (height n m) M).liveWords ≤ M + registers n m := by
  have lab := ForestLabels.limit_space n m M (Nat.clog 2 (2 * m))
  simp only [ForestLabels.limit, Usage.thenDo, max_le_iff] at lab
  simp only [limit, Usage.thenDo, sweepLimit, Segmented.traceLimit, max_le_iff, registers]
  omega

end Cslib.PRAM.ComponentLabeling.Ranked
