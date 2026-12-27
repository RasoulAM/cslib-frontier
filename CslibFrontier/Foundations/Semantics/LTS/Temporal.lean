/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Temporal
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import CslibFrontier.Foundations.Data.OmegaSequence.Cycle

import CslibFrontier.Foundations.Data.OmegaSequence.Temporal

/-!
# Weak-fairness progress and periodic infinite executions for LTSs

Library infrastructure over `Cslib.LTS.OmegaExecution`, `Cslib.ωSequence.LeadsTo`, and
`Cslib.ωSequence.cycle` (independent formulation following the `WF1` single-step weak-fairness
rule of Lamport, 1994; no registered source endpoint is claimed). It complements the deeply
embedded propositional logic in `CslibFrontier/Logics/Temporal/LTLToBuchiAndSatisfiability.lean`
with shallow, unbounded-state liveness and periodic-execution helpers.

Unlike `Cslib.LTS.OmegaExecution.flatten_execution'`, `OmegaExecution.cycle` targets
`Cslib.ωSequence.cycle` directly without `Inhabited` assumptions on states or labels.

## Main results

* `Cslib.LTS.OmegaExecution.leadsTo_wf1`: labelled `WF1` rule deriving `ss.LeadsTo p q` from
  non-`A` persistence, `A`-step progress into `q`, and weak fairness of `A` on `p \ q`.
* `Cslib.LTS.OmegaExecution.cycle`: repeats a nonempty closed `Cslib.LTS.Execution` into a periodic
  `OmegaExecution` over `Cslib.ωSequence.cycle`.
-/

public section

namespace Cslib.LTS

/-- Labelled `WF1` rule for `OmegaExecution`: if every non-`A` transition from `p \ q` stays in
`p ∪ q`, every `A`-transition from `p \ q` enters `q`, and continuously remaining in `p \ q` from
any index `k` forces an `A`-labelled step at some `j ≥ k`, then `ss.LeadsTo p q`. -/
theorem OmegaExecution.leadsTo_wf1 {State Label : Type*} {lts : LTS State Label}
    {ss : ωSequence State} {μs : ωSequence Label}
    (hexec : lts.OmegaExecution ss μs) {p q : Set State} (A : Label → Prop)
    (hstay : ∀ ⦃s μ s'⦄, s ∈ p → s ∉ q → ¬ A μ → lts.Tr s μ s' → s' ∈ p ∪ q)
    (hhelp : ∀ ⦃s μ s'⦄, s ∈ p → s ∉ q → A μ → lts.Tr s μ s' → s' ∈ q)
    (hfair : ∀ k, (∀ j, k ≤ j → ss j ∈ p \ q) → ∃ j, k ≤ j ∧ A (μs j)) :
    ss.LeadsTo p q :=
  ωSequence.leadsTo_of_step_of_exit
    (fun k ⟨hp, hnq⟩ =>
      (Classical.em (A (μs k))).elim
        (fun hA => Or.inr (hhelp hp hnq hA (hexec k)))
        (fun hA => hstay hp hnq hA (hexec k)))
    (fun k hall =>
      let ⟨j, hkj, hA⟩ := hfair k hall
      ⟨j, hkj, hhelp (hall j hkj).1 (hall j hkj).2 hA (hexec j)⟩)

/-- Repeating a nonempty closed finite execution `lts.Execution s μs s ss` yields a periodic
`OmegaExecution` over `ωSequence.cycle ss.dropLast` and `ωSequence.cycle μs`. -/
theorem OmegaExecution.cycle {State Label : Type*} {lts : LTS State Label}
    {s : State} {μs : List Label} {ss : List State}
    (hμs : μs ≠ []) (hex : lts.Execution s μs s ss) :
    lts.OmegaExecution
      (ωSequence.cycle ss.dropLast
        (List.length_pos_iff.mp (by simpa [hex.length] using List.length_pos_iff.mpr hμs)))
      (ωSequence.cycle μs hμs) := by
  intro k
  have hpos : 0 < μs.length := List.length_pos_iff.mpr hμs
  have hlen : ss.dropLast.length = μs.length := by simp [hex.length]
  have htr := hex.trans (k % μs.length) (Nat.mod_lt k hpos)
  simp only [ωSequence.get_cycle, List.getElem_dropLast, hlen]
  by_cases h1 : k % μs.length + 1 < μs.length
  · have hmod : (k + 1) % μs.length = k % μs.length + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h1]
    simpa only [hmod] using htr
  · have heq : k % μs.length + 1 = μs.length := by
      have := Nat.mod_lt k hpos
      omega
    have hmod : (k + 1) % μs.length = 0 := by
      rw [← Nat.mod_add_mod, heq, Nat.mod_self]
    simpa only [hmod, heq, hex.start, hex.last'] using htr

-- Fairness is necessary in `OmegaExecution.leadsTo_wf1`: `hstay` and `hhelp` hold for
-- `A := (· = true)`, yet looping on `false` never reaches `true`.
open scoped Cslib.ωSequence in
private example :
    let lts : LTS Bool Bool := ⟨fun s a s' => s' = (s || a)⟩
    let ss := ωSequence.cycle [false] (by simp)
    let μs := ωSequence.cycle [false] (by simp)
    let p : Set Bool := {false}
    let q : Set Bool := {true}
    let A : Bool → Prop := (· = true)
    lts.OmegaExecution ss μs ∧
      (∀ ⦃s μ s'⦄, s ∈ p → s ∉ q → ¬ A μ → lts.Tr s μ s' → s' ∈ p ∪ q) ∧
      (∀ ⦃s μ s'⦄, s ∈ p → s ∉ q → A μ → lts.Tr s μ s' → s' ∈ q) ∧
      ¬ ss.LeadsTo p q := by
  refine ⟨OmegaExecution.cycle (by simp) (Execution.of_tr rfl),
    fun _ _ _ _ _ _ _ => by grind, fun _ _ _ _ _ _ _ => by grind, fun h => ?_⟩
  obtain ⟨j, _, hj⟩ := h 0 rfl
  grind

end Cslib.LTS
