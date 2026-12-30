/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Overlap.Load
import CslibFrontier.Computability.PRAM.BatchEmbedding
import CslibFrontier.Computability.PRAM.BatchParallel

/-!
# One phase barrier per level

A level either starts a node by loading its inputs or resumes its trace.
The suffix operation returns an empty batch once a phase finishes, so
waiting for a second child uses no extra workspace.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Overlap

open ListPhase Algorithms.ChongHanLam.Dyadic

variable {H m w t q : ℕ} {j : Fin H} {A : History m H} {ρ : View m H}

/-- One saved phase step in the common name space. -/
private def resume (m : ℕ) (j : Fin H) (q t : ℕ) : List (Batch (Bank m H)) :=
  ((task m j q).getD (elapsed H j q t) []).map (Batch.rename (Bank.pool j))

/-- The two schedules at one level, with their local barriers materialized
before visiting the nodes. -/
structure Traces (m H : ℕ) where
  /-- Width exponent. -/
  level : Fin H
  /-- Short initial history. -/
  first : Array (List (Batch (Bank m H)))
  /-- Common list capacity for every later node. -/
  rest : Array (List (Batch (Bank m H)))

/-- Select a saved trace by node number. -/
private def Traces.atNode (c : Traces m H) (q : ℕ) :=
  if q = 0 then c.first else c.rest

/-- Allocate each of the two arrays once per level. -/
def traces (m : ℕ) (j : Fin H) : Traces m H :=
  let code := fun q => ((task m j q).map (List.map (Batch.rename (Bank.pool j)))).toArray
  ⟨j, code 0, code 1⟩

private theorem traces_eq (m : ℕ) (j : Fin H) (q : ℕ) :
    (traces m j).atNode q =
      ((task m j q).map (List.map (Batch.rename (Bank.pool j)))).toArray := by
  cases q with
  | zero => rfl
  | succ q =>
    have same (b : ℕ) : cap b (q + 1) = cap b 1 := by
      simp only [cap, target, received, Nat.succ_mul, one_mul]
      rw [show q * b + b + b - (q * b + b + 1 - b) = b + b - (b + 1 - b) by omega]
    simp only [Traces.atNode, traces, Nat.succ_ne_zero, ↓reduceIte, task, same]

/-- After its trace ends the worker contributes no batches. -/
def worker (m : ℕ) (c : Traces m H) (t : ℕ) : List (Batch (Bank m H)) :=
  let j := c.level
  match active H j t with
  | none => []
  | some q =>
    if t = launch H j q then load m j q else
      (c.atNode q)[elapsed H j q t]?.getD []

private theorem resume_spec (h : Snapshot A w t ρ) (eq : active H j t = some q)
    (ne : t ≠ launch H j q) :
    Advances A w t ρ (some j) (resume m j q t) := by
  obtain ⟨hq, open', close⟩ := pending_of_active eq
  have lt : launch H j q < t := by omega
  have p : Progress A w t j (ρ ∘ Bank.pool j) := h (some j)
  obtain ⟨σ, run, done⟩ := p q ⟨hq, lt, Nat.le_of_succ_le close⟩
  obtain ⟨τ, step, rest⟩ := run.resume
  refine ⟨Function.extend (Bank.pool j) τ ρ, ?_, ?_, ?_⟩
  · apply Batch.Step.embed (pool_inj j) _ (fun _ he => Function.extend_apply' _ _ _ he)
    rw [Function.extend_comp (pool_inj j)]
    exact step
  · intro b hb
    rw [resume] at hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    rfl
  · intro u hu
    have eq' : u = q := Option.some.inj ((hu.active_eq j.isLt.le).symm.trans eq)
    subst u
    rw [Function.extend_comp (pool_inj j),
      show elapsed H j q (t + 1) = elapsed H j q t + 1 by unfold elapsed; omega]
    exact ⟨σ, rest, done⟩

theorem worker_spec (W : Width m H w) (V : A.Valid) (h : Snapshot A w t ρ) (j : Fin H) :
    Advances A w t ρ (some j) (worker m (traces m j) t) := by
  simp only [worker, show (traces m j).level = j from rfl]
  cases eq : active H j t with
  | none =>
    refine ⟨ρ, Batch.Step.idle _, by simp, fun q hq => ?_⟩
    cases eq.symm.trans (hq.active_eq j.isLt.le)
  | some q =>
    by_cases he : t = launch H j q <;> simp only [he, ↓reduceIte]
    · subst t
      exact load_spec W V h eq
    · have hr := resume_spec h eq he
      simp only [traces_eq, List.getElem?_toArray, List.getElem?_map]
      rw [resume, List.getD_eq_getElem?_getD] at hr
      cases e : (task m j q)[elapsed H j q t]? <;> rw [e] at hr <;> exact hr

end Cslib.PRAM.ComponentLabeling.Overlap
