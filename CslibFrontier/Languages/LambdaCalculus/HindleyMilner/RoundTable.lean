/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.GraphInput
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RegionInputs
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Slot
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RowAssembly

/-!
# Inference from a snapshot of fixed-capacity signatures

A job reads one independent block per occurrence. A batch uses one solver
with the disjoint union of these problems. The slot for a declaration
starts out unconstrained. Once all its predecessors have their principal
types, the result for this declaration is exact as well.

## Main results

* `RoundTable.possible_iff` characterizes a job given exact input signatures.
* `RoundTable.Valid.at_job` recovers the full type family of one job from a
  successful batch.
* `RoundTable.Valid.accepts` rules out a spurious rejection when every
  job has a type in this snapshot.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow LocallyNameless.Untyped

universe u v

namespace RoundTable

variable {Base : Type u} {X : Type v} {a : Mono Base X} {db : Results Base}
  {n k i b : ℕ} {r : Region}

/-- Closed argument types available to this invocation of the batch. The
job indexes its list of callees once for all descriptor lookups. -/
@[expose] def inputs (table : ℕ → Slot b) (r : Region) : Pool :=
  let ids := r.reads.toArray
  Pool.uniform (fun _ : Fin r.reads.length => (0 : Fin (b + 1)))
    (fun j => (table (ids[j.val]'(by simp [ids]))).edges)

/-- Each use gets its own copy of the specified slot, in traversal order. -/
theorem inputs_eq (table : ℕ → Slot b) (r : Region) :
    inputs table r = Pool.uniform (fun _ : Fin r.reads.length => (0 : Fin (b + 1)))
      (fun j => (table (r.reads.get j)).edges) := by
  simp only [inputs, List.getElem_toArray, List.get_eq_getElem]

theorem inputs_iff {ts : List (Mono Base X)} (table : ℕ → Slot b) (r : Region) :
    (inputs table r).Admits ts ↔
      List.Forall₂ (fun i t => (table i).signature.Admits t) r.reads ts := by
  rw [inputs_eq, Pool.uniform_admits_iff (fun j => (table (r.reads.get j)).live)]
  change List.Forall₂ Signature.Admits (List.ofFn ((Slot.signature ∘ table) ∘ r.reads.get)) ts ↔ _
  rw [← List.map_ofFn, List.ofFn_get, List.forall₂_map_left_iff]
  rfl

/-- The typing constraint for a job, instantiated against a snapshot.
The right-hand side is a declarative open STLC judgment. -/
@[expose] def Possible (table : ℕ → Slot b) (r : Region) (a : Mono Base X) :=
  ∃ ts, (inputs table r).Admits ts ∧ HasAssignment [] ts (Region.term 0 0 r) a

variable {table : ℕ → Slot b}

private theorem map_instances {ts : List (Mono Base X)} {ids : List ℕ}
    {p q : ℕ → Mono Base X → Prop} (h : ∀ i ∈ ids, ∀ a, p i a → q i a)
    (inst : List.Forall₂ p ids ts) : List.Forall₂ q ids ts :=
  List.forall₂_of_length_eq_of_get inst.length_eq fun _ hi hj =>
    h _ (List.get_mem _ _) _ (inst.get hi hj)

/-- Soundness of each input signature suffices to recover a list of
instances of the declaration types, one for each occurrence. -/
theorem instances_of_inputs {ts : List (Mono Base X)}
    (sound : ∀ i ∈ r.reads, ∀ a : Mono Base X, (table i).signature.Admits a →
      Region.Instance (db i) a)
    (ok : (inputs table r).Admits ts) : Region.Instances db r.reads ts :=
  map_instances sound ((inputs_iff _ _).mp ok)

/-- If every read admits all instances of its declaration, the entire
list of arguments can be supplied, including repeated uses. -/
theorem inputs_of_instances {ts : List (Mono Base X)}
    (allow : ∀ i ∈ r.reads, ∀ a : Mono Base X, Region.Instance (db i) a →
      (table i).signature.Admits a)
    (inst : Region.Instances db r.reads ts) : (inputs table r).Admits ts :=
  (inputs_iff _ _).mpr (map_instances allow inst)

theorem possible_iff (scopeOK : r.Scoped 0 k)
    (h : ∀ i ∈ r.reads, ∀ a : Mono Base X, (table i).signature.Admits a ↔
      Region.Instance (db i) a) : Possible table r a ↔ Region.Types db [] r a := by
  rw [Region.types_iff (Δ := []) scopeOK]
  constructor
  · rintro ⟨ts, inst, sol⟩
    exact ⟨ts, instances_of_inputs (fun i hi t => (h i hi t).mp) inst, sol⟩
  · rintro ⟨ts, inst, sol⟩
    exact ⟨ts, inputs_of_instances (fun i hi t => (h i hi t).mpr) inst, sol⟩

/-- Invocation size, independent of the shapes supplied in the slots. -/
@[expose] def size (b : ℕ) (r : Region) :=
  r.reads.length * (b + 1) + (Region.term 0 0 r).nodeCount

/-- The equation table used in a batch has one slot per occurrence. -/
structure Local (table : ℕ → Slot b) (r : Region) where
  /-- Numerical rows and the result row. -/
  data : ResolvedLayout.Input (size b r)
  /-- The rows resolve the syntax and contain the incoming graphs. -/
  layout : (inputs table r).Layout (Region.term 0 0 r) data

private theorem job_iff (job : Local table r) :
    (∃ τ, (∀ i, ((job.data.rows i).constraint i).Holds τ) ∧ τ (resultPort job.data.root) = a) ↔
      Possible table r a := Pool.solution_iff job.layout

/-- One local problem per listed job, with no coupling of the jobs other
than the common placement in shared memory. -/
structure Valid (rs : List Region) (table : ℕ → Slot b)
    (rows : Fin n → ScopedRow n) where
  /-- The individual job data. -/
  job : ∀ j : Fin rs.length, Local table (rs.get j)
  /-- Disjoint allocation in the shared problem, allowing arbitrary padding. -/
  placed : Assembly (fun j => (job j).data.rows) rows

namespace Valid

variable {rs : List Region} {rows : Fin n → ScopedRow n} (v : Valid rs table rows)
  {M w waves : ℕ} {mem : Memory M w} {layout : InferenceLayout n M}
  (res : InferenceResult layout Base rows mem waves)

/-- Where to read the solved type of job `j`. -/
@[expose] def result (j : Fin rs.length) : Fin (2 * n) :=
  v.placed.view j (resultPort (v.job j).data.root)

include res in
theorem at_job (accept : layout.Accepts mem) (j : Fin rs.length) :
    (∃ s, output layout mem (v.result j) = some s ∧ s.Admits a) ↔
      Possible table (rs.get j) a :=
  (v.placed.at_port res accept _ _ a).trans (job_iff _)

include v res in
theorem accepts (all : ∀ j : Fin rs.length, ∃ a : Mono Base X, Possible table (rs.get j) a) :
    layout.Accepts mem := by
  have each (j : Fin rs.length) :
      ∃ τ : _ → Mono Base Unit, ∀ i, (((v.job j).data.rows i).constraint i).Holds τ := by
    obtain ⟨t, ok⟩ := all j
    obtain ⟨τ, sol, _⟩ := (job_iff (v.job j)).mpr ok
    -- One common unknown suffices for padding even when X is empty.
    exact ⟨_, solution_subst sol (fun _ => unknown ())⟩
  choose σ localSol using each
  obtain ⟨τ, joint, _⟩ := v.placed.extend (unknown ()) localSol
  obtain ⟨_, model, _⟩ := (numeric_iff_model rows τ).mp joint
  exact res.accepts.mpr model.closure_clashFree_acyclic.2

end Valid

end RoundTable

end Cslib.LambdaCalculus.HindleyMilner
