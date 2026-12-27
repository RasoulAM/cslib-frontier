/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanDepth
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Snapshot
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.JobTemplate

/-!
# Instance slots preserve depth

Given an assignment of a final job, all earlier snapshots admit the input
instances in that assignment. Inside each supplied graph the type at every
live vertex is a subtree of that use's type. Unconstrained padding can
always be given a shallow type. The numerical assignment therefore fits
the very same bound, independently of slot capacity.

## Main results

* `RoundTable.Snapshot.job_depth` bounds a job in any snapshot.
* `RoundTable.depth_of_job` recovers the syntax and input depth bounds
  from the solved rows when each input signature is sound.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open ScopedRow LocallyNameless.Untyped

namespace RoundTable

variable {rs : List Region} {b d i k t : ℕ} {r : Region} {db : Results Empty}
  {table : ℕ → Slot b} {ts : List (Mono Empty Unit)}

private theorem extend_inputs (inst : Region.Instances db r.reads ts)
    (args : ∀ a ∈ ts, a.arrowDepth ≤ d)
    (live : ∀ i ∈ r.reads, (table i).signature.Live)
    (allow : ∀ i ∈ r.reads, ∀ a : Mono Empty Unit, Region.Instance (db i) a →
      (table i).signature.Admits a) :
    ∃ σ : Fin (inputs table r).size → Mono Empty Unit,
      (inputs table r).edges.Holds σ ∧ (inputs table r).roots.map σ = ts ∧
      ∀ i, (σ i).arrowDepth ≤ d := by
  rw [inputs_eq]
  have len := List.Forall₂.length_eq inst
  let ty (j : Fin r.reads.length) := ts.get (j.cast len)
  have each (j : Fin r.reads.length) :
      ∃ τ : Fin (b + 1) → Mono Empty Unit, (table (r.reads.get j)).edges.Holds τ ∧
        τ 0 = ty j ∧ ∀ i, (τ i).arrowDepth ≤ d := by
    have use := List.get_mem r.reads j
    have ok := List.Forall₂.get inst j.isLt (j.cast len).isLt
    obtain ⟨τ, h, root, bound⟩ := (live _ use).bounded (allow _ use (ty j) ok)
    exact ⟨τ, h, root, fun i => (bound i).trans (args _ (List.get_mem _ _))⟩
  choose τ valid root bound using each
  obtain ⟨σ, holds, addr⟩ := Pool.uniform_extend
    (edges := fun j => (table (r.reads.get j)).edges) valid (fun _ => 0)
  refine ⟨σ, holds, ?_, ?_⟩
  · change (List.ofFn fun j : Fin r.reads.length =>
      finProdFinEquiv (j, (0 : Fin (b + 1)))).map σ = ts
    rw [List.map_ofFn]
    simp only [Function.comp_def, addr, root, ty]
    apply List.ext_getElem
    · simpa
    · intro j hj hts
      rw [List.getElem_ofFn]
      rfl
  · intro i
    change Fin (r.reads.length * (b + 1)) at i
    obtain ⟨⟨j, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [addr]
    exact bound _ _

theorem Snapshot.job_depth (snap : Snapshot rs Empty t table)
    (inv : Invariant rs db Unit t table) (get : rs[i]? = some r)
    (scopeOK : r.Scoped 0 i) (ok : Region.HasDepth db r d) :
    ∃ τ : Fin (2 * size b r) → Mono Empty Unit,
      (∀ i, (((refresh table r).rows i).constraint i).Holds τ) ∧
      ∀ p, (τ p).arrowDepth ≤ d := by
  obtain ⟨ts, inst, args, ann, typed, bound⟩ := Region.hasDepth_iff.mp ok
  have hi := (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨σ, edge, rfl, small⟩ := extend_inputs inst args
    (fun j _ => snap.live j)
    (fun j hj => inv.keeps (List.getElem?_eq_getElem ((scopeOK.read_lt j hj).trans hi))
      (Demanded.of_read get hj))
  obtain ⟨lay⟩ := refresh_spec table scopeOK
  obtain ⟨τ, sol, _, values⟩ := lay.extend edge typed
  refine ⟨τ, sol, fun p => ?_⟩
  rcases values p with ⟨s, eq⟩ | ⟨i, eq⟩
  · rw [eq]
    exact bound s
  · rw [eq]
    exact small i

theorem depth_of_job (ok : r.Scoped 0 k)
    (inputsSound : ∀ i ∈ r.reads, ∀ a : Mono Empty Unit,
      (table i).signature.Admits a → Region.Instance (db i) a)
    {τ : Fin (2 * size b r) → Mono Empty Unit}
    (sol : ∀ i, (((refresh table r).rows i).constraint i).Holds τ)
    (bound : ∀ p, (τ p).arrowDepth ≤ d) :
    Region.HasDepth db r d := by
  obtain ⟨lay⟩ := refresh_spec table ok
  obtain ⟨edge, src⟩ := lay.restrict sol
  let σ : Fin (inputs table r).size → Mono Empty Unit :=
    τ ∘ binderPort ∘ Fin.castAdd (Region.term 0 0 r).nodeCount
  have args := instances_of_inputs inputsSound ⟨σ, edge, rfl⟩
  refine Region.hasDepth_iff.mpr ⟨_, args, ?_, _, src, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact bound _
  · intro s
    rw [TypeAssignment.atSlot_ofSlots]
    exact bound _

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
