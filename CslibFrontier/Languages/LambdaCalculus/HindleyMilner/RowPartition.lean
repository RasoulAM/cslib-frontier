/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RowAssembly
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Trim

/-!
# Independence of disjoint blocks of equations

Color each numerical row by its job. Both type ports and the helper of a
row have the same color. If all references stay in one color, the least
unification equivalence and every returned descriptor respect these colors,
even when the solver encounters a cycle. Thus distinct jobs can inhabit one
table without sharing their residual variables.

## Main results

* `RowPartition.separate` rules out equal labels in different jobs.
* `RowPartition.visible` keeps every reachable descriptor in its job.
* `RowPartition.children` locates both children of a returned descriptor
  in the same job as their parent.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow TermRewriting.RankedTermGraph
open TermRewriting.RankedTermGraph.Parallel

universe u v

section

variable {n M w waves : ℕ} {Base : Type u} {Job : Type v} {rows : Fin n → ScopedRow n}
  {layout : InferenceLayout n M} {mem : Memory M w} {owner : Fin n → Job}

/-- The two ports of a row inherit its owner. -/
@[expose] def portOwner (owner : Fin n → Job) (p : Fin (2 * n)) : Job :=
  owner ((requestEquiv n).symm p).1

/-- The job of a vertex in the numerical graph, including helper vertices. -/
@[expose] def vertexOwner (owner : Fin n → Job) (v : Fin (3 * n)) : Job :=
  Sum.elim (portOwner owner) owner ((vertexEquiv n).symm v)

theorem vertexOwner_port (p : Fin (2 * n)) :
    vertexOwner owner (port p) = portOwner owner p := by simp [vertexOwner, port]

theorem vertexOwner_helper (i : Fin n) :
    vertexOwner owner (helper i) = owner i := by simp [vertexOwner, helper]

theorem portOwner_result (i : Fin n) :
    portOwner owner (resultPort i) = owner i := by
  rw [portOwner, Assembly.result_eq, Equiv.symm_apply_apply]

theorem portOwner_binder (i : Fin n) :
    portOwner owner (binderPort i) = owner i := by
  rw [portOwner, Assembly.binder_eq, Equiv.symm_apply_apply]

/-- Every edge of a row stays inside its job. -/
@[expose] def RowPartition (rows : Fin n → ScopedRow n) (owner : Fin n → Job) : Prop :=
  ∀ i, match rows i with
  | .bound a | .abs a => owner a = owner i
  | .app a b | .arrow a b => owner a = owner i ∧ owner b = owner i

namespace RowPartition

variable (ok : RowPartition rows owner)

include ok in
private theorem ports (i : Fin n) :
    match (rows i).constraint i with
    | .same a b => portOwner owner a = owner i ∧ portOwner owner b = owner i
    | .arrow a b c =>
        portOwner owner a = owner i ∧ portOwner owner b = owner i ∧
        portOwner owner c = owner i := by
  have r := ok i
  cases h : rows i <;> rw [h] at r <;>
    simpa only [constraint, portOwner_result, portOwner_binder, true_and, and_true] using! r

include ok in
private theorem requests_same {x y : Fin (3 * n)} (req : (x, y) ∈ requests rows) :
    vertexOwner owner x = vertexOwner owner y := by
  obtain ⟨i, slot, eq⟩ := (mem_requests_iff _ _).mp req
  have h := ok.ports i
  rw [request] at eq
  cases c : (rows i).constraint i with
  | same a b =>
    rw [c] at eq h
    obtain ⟨ha, hb⟩ := h
    revert eq
    refine Fin.cases ?_ (fun _ => ?_) slot <;>
      rintro ⟨⟩ <;> simp [vertexOwner_port, vertexOwner_helper, ha, hb]
  | arrow a b c' =>
    rw [c] at eq h
    obtain ⟨ha, _, _⟩ := h
    revert eq
    refine Fin.cases ?_ (fun _ => ?_) slot <;>
      rintro ⟨⟩ <;> simp [vertexOwner_port, vertexOwner_helper, ha]

include ok in
private theorem child {v : Fin (3 * n)} {k : ℕ} {f : (typeLanguage Base).Functions k}
    {xs : Fin k → Fin (3 * n)} (node : (graph Base rows).node v = .app f xs)
    (j : Fin k) : vertexOwner owner (xs j) = vertexOwner owner v := by
  obtain ⟨p | i, rfl⟩ := (vertexEquiv n).surjective v
  · change (graph Base rows).node (port p) = _ at node
    rw [node_port] at node
    cases node
  · change (graph Base rows).node (helper i) = _ at node
    have localRow := ok.ports i
    rw [node_helper] at node
    cases c : (rows i).constraint i with
    | same a b =>
      rw [c] at node
      cases node
    | arrow a b d =>
      rw [c] at node localRow
      obtain ⟨_, hb, hd⟩ := localRow
      cases node
      rw [show vertexEquiv n (.inr i) = helper i from rfl, vertexOwner_helper]
      exact Fin.cases ((vertexOwner_port b).trans hb)
        (fun _ => (vertexOwner_port d).trans hd) j

include ok in
theorem separate {x y : Fin (3 * n)} (eq : (graph Base rows).closure (requests rows) x y) :
    vertexOwner owner x = vertexOwner owner y := by
  apply closure_le (s := Setoid.ker (vertexOwner owner)) (fun _ _ => ok.requests_same) _ eq
  intro a b k f xs ys left right same i
  exact (ok.child left i).trans (same.trans (ok.child right i).symm)

include ok in
theorem labels {label : Fin (3 * n) → Fin (3 * n)}
    (least : Setoid.ker label = (graph Base rows).closure (requests rows))
    (flat : ∀ v, label (label v) = label v) (x : Fin (3 * n)) :
    vertexOwner owner (label x) = vertexOwner owner x :=
  ok.separate (least ▸ (show Setoid.ker label (label x) x from flat x))

include ok in
private theorem padded_child {label : Fin (3 * n) → Fin (3 * n)}
    (least : Setoid.ker label = (graph Base rows).closure (requests rows))
    (flat : ∀ v, label (label v) = label v) {i : Fin (3 * n)}
    {args : Fin 2 → Fin (3 * n)}
    (node : (paddedQuotient (graph Base rows) label).node i = .app TypeSymbol.arrow args)
    (slot : Fin 2) : vertexOwner owner (args slot) = vertexOwner owner i := by
  obtain ⟨q, r, eq₁, eq₂, arity, f, xs, ctor, j, rfl⟩ :=
    (padded_child_iff flat).mp
      (show (paddedQuotient (graph Base rows) label).Child (args slot) i from
        ⟨_, _, _, node, slot, rfl⟩)
  obtain ⟨x, ys, app, rfl, rfl⟩ := app_of_quotientGraph_app ctor
  rw [← eq₁, ← eq₂]
  simp only [Function.comp_apply, Setoid.kerLift_mk, ok.labels least flat]
  exact ok.child app j

include ok in
theorem children (res : InferenceResult layout Base rows mem waves)
    {i a b : Fin (3 * n)}
    (edge : layout.finish.peel.binary.children mem i = some (a, b)) :
    vertexOwner owner a = vertexOwner owner i ∧ vertexOwner owner b = vertexOwner owner i := by
  obtain ⟨labels, flat, least, desc, _⟩ := res.shared
  have node := decodeBinaryGraph_node (L := typeLanguage Base)
    layout.finish.peel.binary mem TypeSymbol.arrow i
  rw [edge, desc.decode_eq] at node
  exact ⟨ok.padded_child least flat.2 node 0, ok.padded_child least flat.2 node 1⟩

include ok in
theorem visible (res : InferenceResult layout Base rows mem waves) (p : Fin (2 * n))
    {label : Fin (3 * n) → Fin (3 * n)}
    (flat : layout.finish.round.graph.components.ReadsFlatLabels mem label)
    {i : Fin (3 * n)} (hit : Signature.Reachable
      ⟨3 * n, label (port p), layout.finish.peel.binary.children mem⟩ i) :
    vertexOwner owner i = portOwner owner p := by
  refine Signature.Reachable.rec
    (s := ⟨3 * n, label (port p), layout.finish.peel.binary.children mem⟩)
    (motive := fun v _ => vertexOwner owner v = portOwner owner p) ?_ ?_ hit
  · obtain ⟨other, same, least, _, _⟩ := res.shared
    have eq : other = label := funext fun v => Fin.ext ((same.1 v).symm.trans (flat.1 v))
    subst other
    change vertexOwner owner (label (port p)) = portOwner owner p
    rw [ok.labels least flat.2, vertexOwner_port]
  · intro v a b c _ edge choice ih
    have both := ok.children res edge
    rcases choice with rfl | rfl
    · exact both.1.trans ih
    · exact both.2.trans ih

end RowPartition

end

namespace Assembly

variable {n : ℕ} {Job : Type u} {size : Job → ℕ} {rows : Fin n → ScopedRow n}
  {blocks : ∀ j, Fin (size j) → ScopedRow (size j)}
  (arr : Assembly blocks rows)

/-- One block name per row, with `none` for unused addresses. -/
noncomputable def owner : Fin n → Option Job :=
  Function.extend arr.addr (fun p => some p.1) (fun _ => none)

theorem owner_addr (j : Job) (i : Fin (size j)) : arr.owner (arr.addr ⟨j, i⟩) = some j :=
  arr.addr.injective.extend_apply _ _ _

theorem partition : RowPartition rows arr.owner := by
  intro i
  by_cases inside : i ∈ Set.range arr.addr
  · obtain ⟨⟨j, k⟩, rfl⟩ := inside
    rw [arr.entry]
    cases blocks j k <;> simp [relocate, owner_addr]
  · rw [arr.padding i inside]

end Assembly

end Cslib.LambdaCalculus.HindleyMilner
