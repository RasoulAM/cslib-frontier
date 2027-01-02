/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam.Prepare
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ChongHanLam

/-!
# A packed instance of the CREW labeling backend

For `n` vertices and `e` edge slots, use `S = n + e + 2`, including
disabled slots. Place the four caller columns before the entire workspace.
The machine for this placement needs no additional assumptions on space.

## Main results

* `shared_le` bounds the entire layout, including the input.
* `machine_spec` gives the partition and resource bounds for one execution.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ChongHanLam

open Ranked (logSize bits words workers)
open Relation

variable {n e : ℕ}

/-- Total memory including the initial partition, endpoint and flag arrays. -/
@[expose] def shared (n e : ℕ) := n + 3 * e + words n e

/-- Caller layout. -/
@[expose] def packed (n e : ℕ) : Layout n e (shared n e) where
  labels := ⟨0, by unfold shared; omega⟩
  left := ⟨n, by unfold shared; omega⟩
  right := ⟨n + e, by unfold shared; omega⟩
  flags := ⟨n + 2 * e, by unfold shared; omega⟩

/-- Workspace immediately following the caller columns. -/
@[expose] def workspace (n e : ℕ) : Block (words n e) (shared n e) :=
  ⟨n + 3 * e, le_rfl⟩

theorem separate (n e : ℕ) : Separate (packed n e) (workspace n e) := by
  apply Separate.after <;> simp only [packed, workspace] <;> omega

/-- A concrete backend for every pair of dimensions. -/
def machine (n e : ℕ) :
    Backend (packed n e) (Set.range (workspace n e).cell) .crew (workers n e) (bits n e) :=
  backend (separate n e) Set.Subset.rfl le_rfl le_rfl

/-- Count the label column, both endpoints, all flags and the workspace. -/
theorem shared_le (n e : ℕ) : shared n e ≤ 184 * (n + e + 2) * logSize n e := by
  have := Ranked.words_le n e
  have lo := Nat.le_mul_of_pos_right (3 * (n + e + 2)) (Ranked.log_pos n e)
  simp only [shared, Nat.mul_assoc] at lo this ⊢
  omega

theorem addressable (n e : ℕ) : shared n e ≤ 2 ^ bits n e := by
  apply Ranked.address_le (n := n) (m := e) le_rfl
  exact (shared_le n e).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- **One backend call** with simultaneous bounds on processors, word width,
time, work and live words. The initial partition may be nontrivial. -/
theorem machine_spec {memory : Memory (shared n e) (bits n e)} {label : Fin n → Fin n}
    (flat : (packed n e).ReadsFlatLabels memory label) (ok : (packed n e).ValidEdges memory) :
    ∃ out, (machine n e).code.run .crew memory = some out ∧
      workers n e ≤ 30 * (n + e + 2) * logSize n e ∧ bits n e ≤ 9 * logSize n e ∧
      out.usage.time ≤ 629027 * logSize n e ∧
      out.usage.work ≤ workers n e * out.usage.time ∧
      out.usage.liveWords ≤ 304 * (n + e + 2) * logSize n e ∧
      Modifies (Set.range (packed n e).labels.cell ∪ Set.range (workspace n e).cell)
        memory out.memory ∧
      ∃ next, (packed n e).ReadsFlatLabels out.memory next ∧
        Setoid.ker next = EqvGen.setoid
          (fun a b => label a = b ∨ (packed n e).EnabledEdge memory a b) := by
  obtain ⟨out, run, frame, cost, done⟩ := (machine n e).correct (addressable n e) flat ok
  change out.usage ≤ limit n e (shared n e) at cost
  have work := (Program.work_bounds run).2
  have hp := le_refl (workers n e)
  rw [max_eq_right (Ranked.enough hp).1] at work
  refine ⟨out, run, Ranked.workers_le n e, Ranked.bits_le n e, cost.1.trans (limit_time ..),
    work, ?_, frame, done⟩
  have h := cost.2.2.trans (limit_space n e _)
  have reg := Ranked.registers_le n e
  have mem := shared_le n e
  simp only [Nat.mul_assoc] at reg mem ⊢
  omega

end Cslib.PRAM.ComponentLabeling.ChongHanLam
