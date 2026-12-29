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
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)

variable {n M w P : ℕ}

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
  have schedule : block.write code = (stageOf ((List.finRange n).map lane) : Stage P) := by
    unfold Block.write stageOf Stage.prefix
    apply congrArg Stage.mk
    funext p
    simp [lane]
  rw [schedule, Nat.add_comm (steps + 2) 1]
  refine (storeStage_spec (memory := memory) (t := steps + 2) (r := registers + 1)
    (written := Set.range block.cell) (List.finRange n) lane List.length_finRange.le
    lanes (List.nodup_finRange n) (fun i _ => block.cell i) (fun i _ => value i) ?_
    (fun _ _ _ _ eq => block.cell_injective eq) (fun i _ => ⟨i, rfl⟩)).map ?_
  · intro i _
    simpa only [lane, Fin.ext_iff, Nat.add_comm 1 steps, max_eq_right (Nat.le_add_left 1 registers)]
      using (Evaluates.literal memory (addresses i)).store (eval i) (block.cell i).isLt
  · exact fun _ written i => written i (List.mem_finRange i)

end Cslib.PRAM
