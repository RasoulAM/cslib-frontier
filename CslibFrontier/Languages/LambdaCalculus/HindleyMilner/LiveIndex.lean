/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim
public import CslibFrontier.Computability.PRAM.StableIndex
import CslibFrontier.Computability.PRAM.Compact

/-!
# Indexing a shared answer in its original table

An accepted job keeps the original table for source views. For each compact
vertex store its original address. Conversely, the number of earlier marks
gives the address in the compact table. These two directions suffice to
relocate the root and both children of any live descriptor without copying
the original table again.

## Main results

* `Signature.count_origin` and `Signature.count_size` identify compact addresses.
* `LiveIndex.build_maps` constructs both directions from the reachability mask
  in logarithmic time and linear work with either write rule.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.StableIndex

namespace Signature

variable (s : Signature)

theorem count_origin (j : Fin s.trim.size) :
    count s.mask.get (s.origin j).val = j.val := by
  rw [origin_get]
  exact count_of_get s.mask.get (j.cast s.trim_size_eq)

theorem count_size : count s.mask.get s.size = s.trim.size := by
  rw [count_end, trim_size_eq]
  rfl

end Signature

variable {n M P w : ℕ}

/-- Two maps for the compact view of a table. Both columns have capacity `n`,
even if few descriptors are reachable. No later call reads the unused suffix. -/
structure LiveIndex (n M : ℕ) where
  /-- Number of live entries up to and including each old position. -/
  ranks : Block n M
  /-- Original address of each compacted row, starting at zero. -/
  origin : Block n M
  /-- The two directions are retained simultaneously. -/
  disjoint : Disjoint (Set.range ranks.cell) (Set.range origin.cell)

namespace LiveIndex

variable (idx : LiveIndex n M) {mem : Memory M w}

/-- Addresses reserved for the two maps. -/
@[expose] def cells := Set.range idx.ranks.cell ∪ Set.range idx.origin.cell

/-- Scan a copy of the marks, then scatter the original addresses to the
beginning of the inverse map. The final stage may overwrite the mask
because all lanes read the same snapshot. -/
def build (mask work : Block n M) : Program P :=
  (Program.stage (idx.ranks.write fun i => .readAt (mask.cell i))).seq
    ((idx.ranks.prefixSum work).seq
      (compact mask idx.ranks idx.origin (fun i => .literal i.val)))

/-- Code-independent bounds on the two writes and the scan between them. -/
@[expose] def limit (n M : ℕ) : Usage :=
  ⟨16 * Nat.clog 2 n + 15, 37 * n + 2, M + 3 * n⟩

/-- Address maps for an arbitrary selection mask. Only selected rows
have a specified inverse image. -/
structure Maps (idx : LiveIndex n M) (keep : Fin n → Bool) (mem : Memory M w) : Prop where
  /-- Inclusive global ranks. -/
  ranks : idx.ranks.Ranks keep mem
  /-- Inverse on the selected prefix. -/
  origin : ∀ i, keep i → (mem (idx.origin.cell ⟨count keep i.val, count_lt keep i⟩)).val = i.val

theorem build_maps {keep : Fin n → Bool} (mask work : Block n M)
    (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (separate : Disjoint (Set.range idx.ranks.cell) (Set.range work.cell))
    (safe : Disjoint (Set.range idx.ranks.cell ∪ Set.range work.cell) (Set.range mask.cell))
    (bits : ∀ i, (mem (mask.cell i)).val = (keep i).toNat) (rule : WriteRule) :
    (idx.build mask work : Program P).FramedSpec rule mem
      (idx.cells ∪ Set.range work.cell) (limit n M) (idx.Maps keep) := by
  obtain ⟨first, copied, frame, copyCost, bitWord⟩ := idx.ranks.write_spec lanes
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.readAt mem (mask.cell i) (Fin.val_lt_of_le _ width)) rule
  obtain ⟨scan, ran, changed, scanCost, rank⟩ := idx.ranks.prefixSum_bits work lanes width
    separate (fun i => (bitWord i).trans (bits i)) rule
  have soFar := (frame.mono Set.subset_union_left).trans changed
  have maskEq (i) : (scan.memory (mask.cell i)).val = (keep i).toNat := by
    rw [soFar.eqOn safe (Set.mem_range_self _), bits]
  obtain ⟨out, scatter, written, scatterCost, saved⟩ :=
    compact_spec mask idx.ranks idx.origin lanes width maskEq rank
      (fun i _ => Evaluates.literal _ (Fin.val_lt_of_le i (idx.origin.length_le.trans width))) rule
  have sub : Set.range (idx.origin.packed keep).cell ⊆ Set.range idx.origin.cell :=
    Block.cells_subset_of_bounds le_rfl (Nat.add_le_add_left
      (show ((List.finRange n).filter keep).length ≤ n by
        simpa using List.length_filter_le keep (List.finRange n)) _)
  refine ⟨_, Program.run_seq copied (Program.run_seq ran scatter),
    (soFar.mono (Set.union_subset_union_left _ Set.subset_union_left)).trans
      (written.mono (sub.trans (Set.Subset.trans Set.subset_union_right
        Set.subset_union_left))),
    (Usage.thenDo_mono copyCost (Usage.thenDo_mono scanCost scatterCost)).trans ?_,
    fun i => ?_, fun i hi => ?_⟩
  · simp only [limit, Usage.le_iff, Usage.thenDo, show max 1 (max 2 (1 + 1)) = 2 from rfl]
    omega
  · rw [(written.mono sub).eqOn idx.disjoint.symm (Set.mem_range_self _), rank]
  · obtain ⟨bound, eq⟩ := List.getElem?_eq_some_iff.mp (count_get keep _ hi)
    have inv := saved ⟨_, bound⟩
    rwa [List.get_eq_getElem, eq] at inv

end LiveIndex

end Cslib.LambdaCalculus.HindleyMilner
