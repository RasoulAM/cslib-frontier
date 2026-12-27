/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.StableIndex
import CslibFrontier.Computability.PRAM.GuardedScatter

/-!
# Relocating selected words to consecutive addresses

The snapshot supplies both the mask and its inclusive prefix sums. The
output may overlap either input. One processor per input word evaluates a
payload only if that index is selected. It can use any of the prefix counts
to redirect references within a compressed graph. This scatter follows
`Block.prefixSum_bits` and leaves the unused suffix in place.

## Main results

* `compact_spec` identifies the entire written prefix in input order and
  preserves all cells outside it, including the unused output suffix.
-/

public section

namespace Cslib.PRAM

open StableIndex
open WordRAM (Fits)

variable {n M P w : ℕ} {mem : Memory M w} {keep : Fin n → Bool}
  {mask ranks out : Block n M}

/-- Consecutive addresses occupied by selected entries. -/
@[expose] def Block.packed (out : Block n M) (keep : Fin n → Bool) :
    Block ((List.finRange n).filter keep).length M :=
  ⟨out.base, (Nat.add_le_add_left (List.length_filter_le _ _) _).trans
    (by simpa using out.bounds)⟩

/-- Write the retained payloads to the beginning of a block using just
the mask and inclusive counts. -/
def compact (mask ranks out : Block n M) (value : Fin n → Expr) : Program P :=
  .stage (scatterIf (fun i => .readAt (mask.cell i))
    (fun i => .bin .add (.literal out.base) (ranks.countBefore i.val)) value)

theorem compact_spec (mask ranks out : Block n M) (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (bits : ∀ i, (mem (mask.cell i)).val = (keep i).toNat) (rank : ranks.Ranks keep mem)
    {code : Fin n → Expr} {value : Fin n → ℕ} {steps regs : ℕ}
    (values : ∀ i, keep i → Evaluates mem (code i) (value i) steps regs) (rule : WriteRule) :
    (compact mask ranks out code : Program P).FramedSpec rule mem
      (Set.range (out.packed keep).cell)
      ⟨1 + (3 + (4 + steps + 1)), 1 + n * (3 + (4 + steps + 1)),
        M + n * max 1 (max 2 (regs + 1))⟩
      (fun m => ∀ j, (m ((out.packed keep).cell j)).val =
        value (((List.finRange n).filter keep).get j)) := by
  let addr (i : Fin n) (hi : keep i) : Fin ((List.finRange n).filter keep).length :=
    ⟨count keep i.val, (List.getElem?_eq_some_iff.mp (count_get keep i hi)).choose⟩
  let dest (i : Fin n) (hi : keep i) := (out.packed keep).cell (addr i hi)
  unfold compact
  refine (scatterIf_spec (dest := dest) (selected := fun i => keep i) (t := 2) (r := 1)
    (s := 4) (u := 2) (written := Set.range (out.packed keep).cell)
    lanes ?_ ?_ values (fun _ _ => Set.mem_range_self _) ?_ rule).map ?_
  · intro i
    refine ⟨_, Evaluates.readAt mem _ (Fin.val_lt_of_le _ width), ?_⟩
    rw [bits]
    cases keep i <;> decide
  · intro i hi
    have fit : Fits w (out.base + count keep i.val) := (dest i hi).isLt.trans_le width
    exact Evaluates.bin (op := .add) (.literal mem (fit.of_le (Nat.le_add_right _ _)))
      (rank.countBefore width i.isLt.le) fit
  · intro i j hi hj eq
    exact count_inj keep hi hj (congrArg Fin.val ((out.packed keep).cell_injective eq))
  · intro m stored j
    have keepJ := (List.mem_filter.mp (List.get_mem ((List.finRange n).filter keep) j)).2
    have eq : addr _ keepJ = j := Fin.ext (count_of_get keep j)
    simpa only [dest, eq] using! stored _ keepJ

end Cslib.PRAM
