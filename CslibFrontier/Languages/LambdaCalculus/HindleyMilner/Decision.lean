/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.LoopState

/-!
# Certifying a pass after the joint solve

The only continuation path is a successful solve with unresolved dependencies
and sufficient capacity. The other paths leave a final certificate in memory.

## Main results

* `Kernel.decideNext_spec` handles all three stopping reasons.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow RoundTable

namespace Kernel

universe u v

variable {rule : WriteRule} {n b t left waves d : ℕ} {rs : List Region} {k : Kernel rule n}
  {net : Wiring rs.length n b} {input : Fin n → ScopedRow n} {table : ℕ → Slot b}
  {Base : Type u} {X : Type v} {mem : Memory k.memory k.width}
  (wiring : Wiring.Realizes rs net input)
  (snap : Snapshot rs Base t table)
  (count : t + (left + 1) = Schedule.time rs net.last)
  (onBit : (mem (k.control net)).val = 1)
  (bits : Wiring.Pending rs (t + 1) (k.flags net) mem)
  (code : k.solver.layout.compiler.Encodes mem (net.rows input table))
  (res : InferenceResult k.solver.layout Base (net.rows input table) mem waves)
  (depth : waves ≤ d + 1)

include wiring snap count onBit bits code res depth in
private theorem publish_spec (accept : k.solver.layout.Accepts mem)
    (early : t + 1 < Schedule.time rs net.last) :
    (k.publish net).FramedSpec rule mem Set.univ (k.publishLimit d)
      (k.LoopState net input Base X left) := by
  have index := indexAll_spec res accept (wiring.partition table)
  have first := index.mono Set.Subset.rfl (k.index_le (by omega : waves - 1 ≤ d)) (fun _ => id)
  refine first.withFrame.seqWithin (Set.subset_univ _) ?_
  rintro mid ⟨indexed, roots, edges, keep, h⟩
  refine (check_spec wiring h).withFrame.seqWithin (Set.subset_univ _) ?_
  rintro checked ⟨tested, idx, fits⟩
  have writes := indexed.trans tested
  have eq := k.index_frame writes
  have same := keeps_output writes
  have old := encodes_of_eqOn (eq.mono k.reserved_fields) code
  have pending := pending_of_eqOn eq bits
  refine Program.FramedSpec.branch
    (PRAM.Expr.eval_readAt checked k.marking.flag (Fin.val_lt_of_le _ k.solver.width)) le_rfl ?_
  dsimp only
  obtain ⟨v, ports⟩ := wiring.valid table
  have read (j) : output k.solver.layout mem (v.result j) = some (view roots edges j) := by
    rw [ports, ← same, idx.result]
  by_cases enough : Fits rs b (view roots edges)
  · rw [ite_eq_left (fits.mpr enough)]
    have updated := snap.update v res read enough
    refine (refresh_spec wiring old idx enough).withFrame.mono (Set.subset_univ _) le_rfl ?_
    rintro out ⟨frame, rows⟩
    refine .inr ⟨?_, t + 1, _, by omega, early, updated, ?_, rows⟩
    · rw [frame (k.fields_control net), eq (k.reserved_control net), onBit]
    · intro j
      rw [frame.eqOn (k.fields_flags net) (Set.mem_range_self _)]
      exact pending j
  · rw [ite_eq_right (mt fits.mp enough)]
    refine halt_spec le_rfl ?_
    have bit := pending net.last
    simp only [early, decide_true, Bool.toNat_true] at bit
    simp only [Finished, verdict, idx.result, bit, Nat.one_ne_zero, ite_false]
    refine ⟨?_, fun _ h => nomatch h⟩
    obtain ⟨j, fail⟩ := not_forall.mp enough
    obtain ⟨used, large⟩ := not_imp.mp fail
    exact .exhausted snap early j used (v.represents res (read j) X)
      (Nat.lt_of_not_le large)

private theorem right_le (a b : Usage) : b ≤ a.thenDo b :=
  ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, le_max_right _ _⟩

private theorem copy_le (k : Kernel rule n) (d : ℕ) : refreshLimit n k.memory ≤ k.publishLimit d :=
  (right_le _ _).trans ((right_le _ _).trans (right_le _ _))

include wiring snap count onBit bits code res depth in
theorem decideNext_spec (call : k.Submitted net input (net.rows input table) mem) :
    (k.decideNext net).FramedSpec rule mem Set.univ (k.decisionLimit d)
      (k.LoopState net input Base X left) := by
  refine Program.FramedSpec.branch (PRAM.Expr.eval_readAt mem k.solver.layout.finish.peel.flagRoot
    (Fin.val_lt_of_le _ k.solver.width)) le_rfl ?_
  dsimp only
  by_cases accept : (mem k.solver.layout.finish.peel.flagRoot).val = 0
  · rw [ite_eq_left accept]
    refine Program.FramedSpec.branch (PRAM.Expr.eval_readAt mem ((k.flags net).cell net.last)
      (Fin.val_lt_of_le _ k.solver.width)) le_rfl ?_
    dsimp only
    rw [bits net.last]
    by_cases ready : Schedule.time rs net.last ≤ t + 1
    · simp only [Nat.not_lt.mpr ready, decide_false, Bool.toNat_false, ite_true]
      refine halt_spec (copy_le k d) ?_
      have ok : k.solver.layout.Accepts mem := accept
      obtain ⟨s, read⟩ := Option.isSome_iff_exists.mp
        ((output_isSome_iff (net.entry net.last)).mpr ok)
      simp only [Finished, verdict, read, bits net.last, Nat.not_lt.mpr ready, decide_false,
        Bool.toNat_false, ite_true]
      obtain ⟨v, ports⟩ := wiring.valid table
      rw [← ports] at read
      exact ⟨.complete snap ready (v.represents res read X),
        fun _ _ => ⟨⟨_, _, _, _, snap, ready, res, accept, call, .refl _ _⟩⟩⟩
    · have early := Nat.lt_of_not_le ready
      simp only [early, decide_true, Bool.toNat_true, Nat.one_ne_zero, ite_false]
      exact publish_spec wiring snap count onBit bits code res depth accept early
  · rw [ite_eq_right accept]
    refine halt_spec ((copy_le k d).trans (right_le _ _)) ?_
    simp only [Finished, verdict, output, InferenceLayout.Accepts, accept, ite_false]
    obtain ⟨v, _⟩ := wiring.valid table
    exact ⟨.rejected snap (fun all => accept (v.accepts res all)), fun _ h => nomatch h⟩

end Kernel

end Cslib.LambdaCalculus.HindleyMilner
