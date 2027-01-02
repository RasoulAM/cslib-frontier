/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.RoundMachine
public import CslibFrontier.Computability.PRAM.Loop

/-!
# Parallel Huet saturation

The controller starts with the equivalence closure of the input requests.
Each running step is a strict decomposition round. It exits with either a
constructor clash or the least child-closed partition.

## Main results

`RoundLayout.saturate_spec` establishes the outcome and preserves the static graph.
The terminal round also leaves the anchor column valid for the final labels.
If the mathematical rounds reach closure by index `d`, `RoundLayout.saturationLimit`
charges for at most `d` labelings in `d + 1` iterations, including every guard.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM FirstOrder

variable {n s M P w : ℕ}

/-- Sufficient loop fuel is one more than the number of decomposition
rounds needed to reach closure. The extra iteration performs the exit test. -/
def RoundLayout.saturate (layout : RoundLayout n s M)
    {rule : WriteRule} (kernels : layout.Kernels rule P w)
    (budget : ℕ) : Program P :=
  .whileWithin budget (Expr.readAt layout.running) (layout.program kernels)

/-- The terminal partitions of successful saturation and clash rejection. -/
inductive SaturationExit {L : Language} (G : RankedTermGraph L (Fin n))
    (requests : List (Fin n × Fin n)) (partition : Setoid (Fin n)) : ℕ → Prop where
  /-- The saturated partition is the least closed partition and is clash-free. -/
  | closed (least : partition = G.closure requests) (free : G.ClashFree partition) :
      SaturationExit G requests partition 0
  /-- A clash in an intermediate partition rules out a model. -/
  | clash (bad : ¬ G.ClashFree (G.closure requests)) : SaturationExit G requests partition 1

/-- At most `d` strict rounds and one last iteration with no labeling.
The guard after the last iteration is still charged. -/
@[expose] def RoundLayout.saturationLimit (layout : RoundLayout n s M)
    (publish label : Usage) (d : ℕ) : Usage :=
  let guard : Usage := ⟨3, 3, M + 1⟩
  (guard.loopLimit (layout.limit publish label) d).thenDo
    ((layout.limit publish ⟨0, 0, 0⟩).thenDo guard)

/-- Saturation recognizes constructor clashes and otherwise returns the least
closed partition. For fixed fuel a smaller sufficient stabilization index tightens
the time and work bounds. -/
theorem RoundLayout.saturate_spec {L : Language} (layout : RoundLayout n s M)
    (G : RankedTermGraph L (Fin n)) (requests : List (Fin n × Fin n)) (rule : WriteRule)
    (kernels : layout.Kernels rule P w)
    (hP : 2 ^ layout.exponent ≤ P) (mem : Memory M w) (width : M ≤ 2 ^ w)
    (input : ChildRequests.Inputs n s) (packed : Packed G input) {tag : Fin n → ℕ}
    (encoding : TagEncoding G tag) (static : layout.StaticReads input tag mem)
    (labels : layout.graph.components.ReadsFlatLabels mem input.label)
    (initial : Setoid.ker input.label = G.rounds requests 0)
    (running : (mem layout.running).val = 1) (noClash : (mem layout.clash).val = 0)
    {limit budget : ℕ} (large : limit + 1 ≤ budget)
    (stabilizes : G.rounds requests limit = G.closure requests) :
    (layout.saturate kernels budget).FramedSpec rule mem kernels.writes
      (layout.saturationLimit kernels.publisher.limit kernels.labeling.limit limit)
      (fun m => ∃ next, layout.graph.components.ReadsFlatLabels m next ∧
        SaturationExit G requests (Setoid.ker next) (m layout.clash).val ∧
        (m layout.running).val = 0 ∧ layout.StaticReads input tag m ∧
        layout.Published next tag m) := by
  let invariant (k : ℕ) (m : Memory M w) :=
    layout.StaticReads input tag m ∧ ∃ current,
      layout.graph.components.ReadsFlatLabels m current ∧
      (((m layout.running).val = 1 ∧ (m layout.clash).val = 0 ∧ 0 < k ∧
        ∃ steps, steps + k = limit + 1 ∧ Setoid.ker current = G.rounds requests steps) ∨
       ((m layout.running).val = 0 ∧
        SaturationExit G requests (Setoid.ker current) (m layout.clash).val ∧
        layout.Published current tag m))
  have stop ⦃m : Memory M w⦄ (hinv : invariant 0 m) : (m layout.running).val = 0 := by
    obtain ⟨_, _, _, (⟨_, _, pos, _⟩ | ⟨exit, _⟩)⟩ := hinv
    · exact (Nat.lt_irrefl _ pos).elim
    · exact exit
  let labelCost (k : ℕ) := if k = 0 then (⟨0, 0, 0⟩ : Usage) else kernels.labeling.limit
  let cost : ℕ → Usage
    | 0 => ⟨3, 3, M + 1⟩
    | k + 1 => layout.saturationLimit kernels.publisher.limit kernels.labeling.limit k
  have step ⦃k : ℕ⦄ ⦃m : Memory M w⦄ (hinv : invariant (k + 1) m)
      (continues : (m layout.running).val ≠ 0) :
      (layout.program kernels).FramedSpec rule m kernels.writes
        (layout.limit kernels.publisher.limit (labelCost k)) (invariant k) := by
    obtain ⟨data, current, haveLabels, state⟩ := hinv
    obtain ⟨mr, mc, _, steps, count, hpartition⟩ :=
      state.resolve_right (fun stopped => continues stopped.1)
    let inp := { input with label := current }
    have pck : Packed G inp := ⟨packed.slot, packed.argument⟩
    have remaining (strict : G.round (Setoid.ker current) ≠ Setoid.ker current) : 0 < k := by
      by_contra hk
      have hsteps : steps = limit := by omega
      apply strict
      rw [hpartition, hsteps, stabilizes]
      exact round_eq_self_iff.mpr (G.closure_childClosed requests)
    have step := layout.program_spec kernels hP m width pck haveLabels encoding data mr mc
      (cost := labelCost k) (fun _ strict => by simp [labelCost, (remaining strict).ne'])
    refine step.withFrame.map ?_
    rintro after ⟨frame, next, outLabels, result, anchors⟩
    have kept := data.preserved (frame.eqOn kernels.static_safe)
    refine ⟨kept, next, outLabels, ?_⟩
    change RoundOutcome G (Setoid.ker current) (Setoid.ker next) _ _ at result
    generalize hr : (after layout.running).val = r at result anchors ⊢
    generalize hc : (after layout.clash).val = c at result ⊢
    cases result with
    | clash bad _ =>
      refine .inr ⟨rfl, .clash ?_, anchors rfl⟩
      intro good
      apply bad
      rw [hpartition]
      intro a b arity arity' f g xs ys ha hb he
      exact good ha hb (Setoid.le_def.mp (rounds_le_closure G requests steps) he)
    | fixed free same hfixed =>
      have closed : Setoid.ker current = G.closure requests := by
        rw [hpartition] at hfixed ⊢
        exact rounds_eq_closure_of_fixed hfixed
      exact .inr ⟨rfl, .closed (same.trans closed) (same.symm ▸ free), anchors rfl⟩
    | progress _ eq strict =>
      have hk := remaining (fun same => strict (eq.trans same).symm)
      exact .inl ⟨rfl, rfl, hk, steps + 1, by omega, eq.trans (congrArg G.round hpartition)⟩
  have start : invariant (limit + 1) mem :=
    ⟨static, input.label, labels, .inl ⟨running, noClash, Nat.succ_pos _, 0,
      Nat.zero_add _, initial⟩⟩
  refine (Program.FramedSpec.whileRead_of_le (Invariant := invariant)
    (body := fun k => layout.limit kernels.publisher.limit (labelCost k)) (cost := cost)
    le_rfl ?_ layout.running (Fin.val_lt_of_le _ width) stop step large start).map ?_
  · intro k
    cases k <;> simp only [cost, labelCost, saturationLimit, Usage.le_iff,
      Usage.thenDo, Usage.loopLimit, Nat.succ_mul, Nat.succ_ne_zero, ↓reduceIte] <;> omega
  rintro m ⟨k, ⟨data, next, outLabels, state⟩, exitVal⟩
  have stopped := state.resolve_left fun running => Nat.zero_ne_one (exitVal.symm.trans running.1)
  exact ⟨next, outLabels, stopped.2.1, exitVal, data, stopped.2.2⟩

end Cslib.TermRewriting.RankedTermGraph.Parallel
