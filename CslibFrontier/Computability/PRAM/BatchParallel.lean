/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableScatter
import CslibFrontier.Computability.PRAM.TableBatch
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Interleaving table programs

A list of groups can each execute one barrier from a different program.
They may read each other's tables in the common input snapshot. Only the
tables written must belong to the group performing the write.

A group can store a proof of the remaining trace at each barrier. Resuming
such a trace costs no extra barrier, even when a program has already ended.
-/

public section

namespace Cslib.PRAM.Batch

variable {ι κ : Type*} {w L t r i n : ℕ} {len : ι → ℕ}
  {ρ σ : ι → ℕ → ℕ} {l : List (List (Batch ι))}

theorem Step.idle (ρ : ι → ℕ → ℕ) : Step len w L t r ρ [] ρ :=
  ⟨.nil, Nat.zero_le _, by simp, fun _ _ => rfl⟩

/-- Different groups can share a barrier and add their lane counts. -/
theorem Step.parallel {ids : List κ} {owner : ι → κ} {next : κ → ι → ℕ → ℕ}
    {code : κ → List (Batch ι)} {lanes : κ → ℕ}
    (nd : ids.Nodup) (complete : ∀ j, j ∈ ids) (room : (ids.map lanes).sum ≤ L)
    (run : ∀ j, Step len w (lanes j) t r ρ (code j) (next j))
    (own : ∀ j, ∀ b ∈ code j, owner b.table = j) :
    Step len w L t r ρ (ids.flatMap code) (fun a => next (owner a) a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j _ => (run j).apart, nd.pairwise_of_forall_ne ?_⟩
    intro j _ k _ ne a hj hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hj
    obtain ⟨c, hc, eq⟩ := List.mem_map.1 hk
    exact ne ((own j b hb).symm.trans ((congrArg owner eq.symm).trans (own k c hc)))
  · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    exact (List.sum_le_sum (fun j _ => (run j).count)).trans room
  · intro b hb
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hb
    rw [own j b hj]
    exact (run j).writes b hj
  · intro a ha
    apply (run (owner a)).frame
    intro he
    obtain ⟨b, hb, eq⟩ := List.mem_map.1 he
    exact ha (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨_, complete _, hb⟩, eq⟩)

/-- Take one step of a saved trace, with an idle step outside the program. -/
theorem Run.resume (h : Run len w L t r ρ (l.drop i) σ) :
    ∃ τ, Step len w L t r ρ (l.getD i []) τ ∧ Run len w L t r τ (l.drop (i + 1)) σ := by
  by_cases hi : i < l.length
  · rw [List.drop_eq_getElem_cons hi] at h
    rw [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    cases h with
    | cons step run => exact ⟨_, step, run⟩
  · have le := Nat.le_of_not_lt hi
    rw [List.getD, List.getElem?_eq_none le, Option.getD_none, List.drop_eq_nil_of_le
      (le.trans (Nat.le_succ _))]
    rw [List.drop_eq_nil_of_le le] at h
    exact ⟨ρ, Step.idle _, h⟩

theorem Run.finish (h : Run len w L t r ρ (l.drop i) σ) (hi : l.length ≤ i) : ρ = σ := by
  rw [List.drop_eq_nil_of_le hi] at h
  cases h
  rfl

/-- Empty barriers do not change any table. Remove them after interleaving. -/
theorem Run.compact (h : Run len w L t r ρ l σ) :
    Run len w L t r ρ (l.filter (!·.isEmpty)) σ := by
  induction h with
  | nil => exact .nil _
  | @cons ρ σ τ bs l step run ih =>
    cases bs with
    | nil =>
      have eq : σ = ρ := funext fun a => step.frame a (by simp)
      subst σ
      exact ih
    | cons => exact .cons step ih

/-- Advance an invariant through a statically indexed sequence of barriers. -/
theorem Run.invariant {code : ℕ → List (Batch ι)} {inv : ℕ → (ι → ℕ → ℕ) → Prop}
    (init : inv 0 ρ)
    (advance : ∀ j < n, ∀ α, inv j α → ∃ β, Step len w L t r α (code j) β ∧ inv (j + 1) β) :
    ∃ β, Run len w L t r ρ ((List.range n).map code) β ∧ inv n β := by
  induction n with
  | zero => exact ⟨ρ, .nil _, init⟩
  | succ n ih =>
    obtain ⟨σ, run, post⟩ := ih fun j hj => advance j (Nat.lt_succ_of_lt hj)
    obtain ⟨τ, step, done⟩ := advance n n.lt_succ_self σ post
    rw [List.range_succ, List.map_append]
    exact ⟨τ, run.append step.run, done⟩

end Cslib.PRAM.Batch
