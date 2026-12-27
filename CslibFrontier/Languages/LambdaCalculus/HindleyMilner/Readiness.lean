/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Wiring

/-!
# Scheduling a synchronous batch in shared memory

Keep one negative bit per job. Each use site reads its supplier's bit.
A single scan over the table tells every job whether any of its reads
are still pending. Repeated uses contribute the same bit at all the rows
of a copy, which has no effect on the emptiness test.

## Main results

* `Wiring.tick_spec` advances the ready set by one level in logarithmic
  time, using linear work and space. It needs no list of finishing times.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM PRAM.StableIndex

namespace Wiring

variable {m n b M w P k : ℕ} (net : Wiring m n b)
  (flags : Block m M) (scan work : Block n M)

private def request (i : Fin n) : PRAM.Expr :=
  match net.route i with
  | none => .literal 0
  | some wire => .readAt (flags.cell wire.source)

private def update (j : Fin m) : PRAM.Expr :=
  .less (scan.countBefore (net.start j)) (scan.countBefore (net.stop j))

/-- Move the readiness bits forward using one global snapshot. -/
def tick : Program P :=
  (Program.stage (scan.write (net.request flags))).seq <|
    (scan.prefixSum work).seq (.stage (flags.write (net.update scan)))

/-- Cost of a scan bracketed by one write per row and one per job. -/
@[expose] def tickLimit (m n M : ℕ) : Usage :=
  ⟨16 * Nat.clog 2 n + 13, 28 * n + 7 * m + 2, M + 3 * n⟩

variable {rs : List Region} {net : Wiring rs.length n b} {flags : Block rs.length M}
  {input : Fin n → ScopedRow n} {mem : Memory M w}

/-- A job's bit is zero at or beyond its scheduled dependency level. -/
@[expose] def Pending (rs : List Region) (k : ℕ) (flags : Block rs.length M)
    (mem : Memory M w) :=
  ∀ j, (mem (flags.cell j)).val = (decide (k < Schedule.time rs j)).toNat

private theorem request_eval (width : M ≤ 2 ^ w) (old : Pending rs k flags mem)
    (i : Fin n) :
    Evaluates mem (net.request flags i) (net.pending rs k i).toNat 2 1 := by
  unfold request pending
  cases net.route i with
  | none => exact (Evaluates.literal _ (WordRAM.fits_zero w)).mono (by decide) le_rfl
  | some wire =>
    rw [← old]
    exact Evaluates.readAt _ _ (Fin.val_lt_of_le _ width)

variable {scan work : Block n M}

private theorem update_eval (ord : Plan.Each (Region.Scoped 0) 0 rs)
    (wiring : Realizes rs net input) (width : M ≤ 2 ^ w)
    (ranks : scan.Ranks (net.pending rs k) mem) (j : Fin rs.length) :
    Evaluates mem (net.update scan j) (decide (k + 1 < Schedule.time rs j)).toNat 5 2 := by
  have val := (net.interval _ _).mp (net.result_inside j)
  have le := val.1.trans val.2.le
  have fit := net.fits j
  have read := (ranks.countBefore width (le.trans fit)).less (ranks.countBefore width fit)
  have exactAt := (ready_iff wiring ord j k).trans
    (count_eq_iff (net.pending rs k) le).symm
  have mono := count_mono (net.pending rs k) le
  by_cases done : Schedule.time rs j ≤ k + 1
  · simpa [exactAt.mp done, Nat.not_lt.mpr done, update] using! read
  · have inc := lt_of_le_of_ne mono (mt exactAt.mpr done)
    simpa [inc, Nat.lt_of_not_le done, update] using! read

theorem tick_spec (ord : Plan.Each (Region.Scoped 0) 0 rs) (wiring : Realizes rs net input)
    (lanes : n ≤ P) (width : M ≤ 2 ^ w)
    (apart : Disjoint (Set.range scan.cell) (Set.range work.cell))
    (old : Pending rs k flags mem) (rule : WriteRule) :
    (net.tick flags scan work : Program P).FramedSpec rule mem
      (Set.range scan.cell ∪ Set.range work.cell ∪ Set.range flags.cell)
      (tickLimit rs.length n M) (Pending rs (k + 1) flags) := by
  obtain ⟨first, write, frame, cost, values⟩ :=
    scan.write_spec lanes (fun _ => Fin.val_lt_of_le _ width)
      (request_eval (net := net) width old) rule
  obtain ⟨second, run, frame', cost', ranks⟩ :=
    scan.prefixSum_bits work lanes width apart values rule
  obtain ⟨out, finish, frame'', cost'', next⟩ :=
    flags.write_spec (net.jobs_le.trans lanes) (fun _ => Fin.val_lt_of_le _ width)
      (update_eval ord wiring width ranks) rule
  refine ⟨_, Program.run_seq write (Program.run_seq run finish),
    ((frame.mono Set.subset_union_left).trans frame').union frame'',
    (Usage.thenDo_mono cost (Usage.thenDo_mono cost' cost'')).trans ?_, next⟩
  have := net.jobs_le
  simp only [tickLimit, Usage.thenDo, Usage.le_iff]
  omega

end Wiring

end Cslib.LambdaCalculus.HindleyMilner
