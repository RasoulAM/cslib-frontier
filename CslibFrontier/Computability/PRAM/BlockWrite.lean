/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Block
public import CslibFrontier.Computability.PRAM.StageSpec
import CslibFrontier.Computability.PRAM.JobStage

/-!
# Exclusive writes to contiguous blocks

## Main results

`Block.write_spec` bounds a simultaneous assignment from a shared snapshot.
Suppose at least `n` processors are available and each expression takes at most `t` steps
and `r` registers. The stage takes at most `t + 3` steps and `1 + n * (t + 2)` work
with `M + n * (r + 1)` live words.
Only the block changes. Its cells can also occur in the expressions.
`Block.scatter_spec` allows lanes to compute a permutation of the destinations.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)

variable {n M w P : ℕ}

private theorem prefix_eq_stageOf (lane : Fin n → Lane) :
    Stage.prefix P lane = stageOf ((List.finRange n).map lane) := by
  unfold stageOf Stage.prefix
  apply congrArg Stage.mk
  funext p
  simp

/-- Assign one lane to each destination, with excess processors idle.
A smaller pool writes only the first `P` entries. -/
def Block.write (block : Block n M) (value : Fin n → Expr) : Stage P :=
  Stage.prefix P fun i => .store (.literal (block.cell i).val) (value i)

/-- Each lane writes the value of its expression to its own entry. The store
requires a fitting destination address and leaves other cells unchanged.
Computing the address and issuing the store cost two instructions.
The barrier takes one additional step. -/
theorem Block.write_spec (block : Block n M) (lanes : n ≤ P)
    {code : Fin n → Expr} {memory : Memory M w}
    (addresses : ∀ i, Fits w (block.cell i).val)
    {value : Fin n → ℕ} {steps registers : ℕ}
    (eval : ∀ i, Evaluates memory (code i) (value i) steps registers) (rule : WriteRule) :
    (Program.stage (block.write code) : Program P).FramedSpec rule memory (Set.range block.cell)
      ⟨steps + 3, 1 + n * (steps + 2), M + n * (registers + 1)⟩
      (fun m => ∀ i, (m (block.cell i)).val = value i) := by
  let lane (i : Fin n) : Lane := .store (.literal (block.cell i).val) (code i)
  rw [Block.write, prefix_eq_stageOf, Nat.add_comm (steps + 2) 1]
  refine (storeStage_spec (memory := memory) (t := steps + 2) (r := registers + 1)
    (written := Set.range block.cell) (List.finRange n) lane List.length_finRange.le
    lanes (List.nodup_finRange n) (fun i _ => block.cell i) (fun i _ => value i) ?_
    (fun _ _ _ _ eq => block.cell_injective eq) (fun i _ => ⟨i, rfl⟩)).map ?_
  · intro i _
    simpa only [lane, Fin.ext_iff, Nat.add_comm 1 steps, max_eq_right (Nat.le_add_left 1 registers)]
      using (Evaluates.literal memory (addresses i)).store (eval i) (block.cell i).isLt
  · exact fun _ written i => written i (List.mem_finRange i)

/-- Scatter values to a permutation of the entries of a block. Each lane computes its
index within the block and its value from the same snapshot. -/
def Block.scatter (block : Block n M) (index value : Fin n → Expr) : Stage P :=
  Stage.prefix P fun i => .store (.bin .add (index i) (.literal block.base)) (value i)

/-- The destinations are exclusive if the computed indices are injective. -/
theorem Block.scatter_spec (block : Block n M) (lanes : n ≤ P)
    {index value : Fin n → Expr} {memory : Memory M w} {dest : Fin n → Fin n}
    {data : Fin n → ℕ} {t r s u : ℕ} (addresses : ∀ i, Fits w (block.cell i).val)
    (unique : Function.Injective dest)
    (loc : ∀ i, Evaluates memory (index i) (dest i).val t r)
    (eval : ∀ i, Evaluates memory (value i) (data i) s u) (rule : WriteRule) :
    (Program.stage (block.scatter index value) : Program P).FramedSpec rule memory
      (Set.range block.cell)
      ⟨1 + (t + 2 + s + 1), 1 + n * (t + 2 + s + 1), M + n * max (max r 2) (u + 1)⟩
      (fun m => ∀ i, (m (block.cell (dest i))).val = data i) := by
  rw [Block.scatter, prefix_eq_stageOf]
  refine (storeStage_spec (memory := memory) (t := t + 2 + s + 1) (r := max (max r 2) (u + 1))
    (written := Set.range block.cell) (List.finRange n) _ List.length_finRange.le
    lanes (List.nodup_finRange n) (fun i _ => block.cell (dest i)) (fun i _ => data i) ?_
    (fun _ _ _ _ eq => unique (block.cell_injective eq)) (fun i _ => ⟨_, rfl⟩)).map ?_
  · intro i _
    have fit : Fits w (block.base + (dest i).val) := addresses (dest i)
    have addr := (loc i).bin (op := .add)
      (.literal memory (fit.of_le (Nat.le_add_right _ _)))
      (show Fits w ((dest i).val + block.base) by rwa [Nat.add_comm])
    rw [WordRAM.BinOp.eval, Nat.add_comm (dest i).val] at addr
    simpa only [Fin.ext_iff, Block.cell] using addr.store (eval i) (block.cell (dest i)).isLt
  · exact fun _ written i => written i (List.mem_finRange i)

end Cslib.PRAM
