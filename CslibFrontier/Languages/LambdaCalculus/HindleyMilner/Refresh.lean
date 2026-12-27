/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.BatchIndex
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Wiring
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.SlotCopy

/-!
# Publishing all the next inputs in one PRAM stage

Every lane reads the previous memory. A syntax word passes through intact,
and a wire copies one field of a fresh instance of its source's signature.
The new rows replace the old ones in place. All jobs use the same snapshot.

## Main results

* `Kernel.refresh_spec` relates the write stage to simultaneous substitution
  of the padded signatures.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Kernel

universe u

variable {rule : WriteRule} {m n b : ℕ} (k : Kernel rule n) (net : Wiring m n b)

/-- Three physical words for every row, in row-major order. -/
@[expose] def fields : Block (n * 3) k.memory :=
  ⟨0, by rw [Nat.mul_comm n]; exact k.solver.layout.compiler.sourceFits⟩

theorem field_cell (i : Fin n) (j : Fin 3) :
    k.fields.cell (finProdFinEquiv (i, j)) = k.solver.layout.compiler.sourceCell i j := by
  apply Fin.ext
  change 0 + (j.val + 3 * i.val) = 0 + 3 * i.val + j.val
  omega

private def fieldCode (i : Fin n) (j : Fin 3) : PRAM.Expr :=
  match net.route i with
  | none => .readAt (k.solver.layout.compiler.sourceCell i j)
  | some wire => Slot.copy (net.segment wire.source) k.marking.index
      (k.sourceAt net.toDirectory wire.source) wire.base wire.index.val j

/-- Simultaneously copy one field per processor. -/
def refresh : Program k.workers :=
  .stage (k.fields.write fun p => Function.uncurry (k.fieldCode net) (finProdFinEquiv.symm p))

/-- The update uses three lanes per input row. -/
@[expose] def refreshLimit (n M : ℕ) : Usage :=
  ⟨1121, 1 + n * 3 * 1120, M + n * 3 * 8⟩

variable {k} {rs : List Region} {net : Wiring rs.length n b} {Base : Type u}
  {mem : Memory k.memory k.width}
  {roots : Fin rs.length → Fin (3 * n)} {edges : Arrows (3 * n)} {keep : Fin (3 * n) → Bool}
  {input : Fin n → ScopedRow n} {table : ℕ → Slot b}

variable (wiring : Wiring.Realizes rs net input)

include wiring in
private theorem field_eval
    (code : k.solver.layout.compiler.Encodes mem (net.rows input table))
    (idx : k.Indexed net.toDirectory Base mem roots edges keep)
    (fits : Fits rs b (view roots edges)) (i : Fin n) (j : Fin 3) :
    Evaluates mem (k.fieldCode net i j)
      ((net.rows input (slotAt (savedTable b (view roots edges))) i).field j) 1118 7 := by
  have width := k.solver.width
  unfold fieldCode Wiring.rows
  cases route : net.route i with
  | none =>
    have val := code i j
    simp only [Wiring.rows, route] at val
    have read := Evaluates.readAt mem (k.solver.layout.compiler.sourceCell i j)
      (Fin.val_lt_of_le _ width)
    rw [val] at read
    exact read.mono (by decide) (by decide)
  | some wire =>
    have pos := net.positive
    have space : 3 * n < 2 ^ k.width := Block.fits_length_of_disjoint width k.marking.index.disjoint
    have used : Demanded rs wire.source :=
      ⟨net.owner i, (wiring.uses _ _).mpr ⟨i, wire, rfl, route, rfl⟩⟩
    simp only [savedTable_get fits wire.source used]
    exact Slot.copy_eval (s := view roots edges wire.source) (q := net.segment wire.source)
      width (show 3 < 2 ^ k.width by omega) (fun x => (wire.addr x).isLt.trans_le
        (show n ≤ 2 ^ k.width by omega)) idx.maps
      (idx.localMask _) (idx.reads _) (atRow := wire.addr) (base := wire.base)
      (fun _ => rfl) (fits _ used) wire.index j

include wiring in
theorem refresh_spec
    (code : k.solver.layout.compiler.Encodes mem (net.rows input table))
    (idx : k.Indexed net.toDirectory Base mem roots edges keep)
    (fits : Fits rs b (view roots edges)) :
    (k.refresh net).FramedSpec rule mem (Set.range k.fields.cell) (refreshLimit n k.memory)
      (fun out => k.solver.layout.compiler.Encodes out
        (net.rows input (slotAt (savedTable b (view roots edges))))) := by
  have lanes := k.capacity_solver
  have eval (p : Fin (n * 3)) := field_eval wiring code idx fits
    (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  refine (k.fields.write_spec (show n * 3 ≤ k.workers by omega)
    (fun _ => Fin.val_lt_of_le _ k.solver.width) eval rule).map ?_
  intro out written i j
  rw [← k.field_cell]
  simpa only [Equiv.symm_apply_apply] using! written (finProdFinEquiv (i, j))

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
