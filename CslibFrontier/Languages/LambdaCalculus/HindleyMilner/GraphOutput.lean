/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelInference

/-!
# Reusing a binary solve as a type signature

A region does not need rigid atoms. Its output keeps the two child columns
and the tag column of the STLC solver, together with the address of the root.
The root is read from the computed labels. No tree is built to obtain this
signature. Unreachable rows, including padding, are allowed.

## Main results

* `output_joint_iff` characterizes every joint assignment at all source ports.
* `output_iff` describes the exact types admitted by a numerical result port,
  including the case where the solver rejects.
* `output_generic` certifies that successful descriptors have a generic valuation.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph TermRewriting.RankedTermGraph
open TermRewriting.RankedTermGraph.Parallel

universe u v

variable {n M w waves : ℕ} {Base : Type u} {X : Type v}
  {layout : InferenceLayout n M} {rows : Fin n → ScopedRow n}
  {mem : Memory M w}

/-- Interpret the solver's status word, result label and descriptor columns.
The default address is immaterial on a well-formed output. -/
@[expose] def output (layout : InferenceLayout n M) (mem : Memory M w)
    (p : Fin (2 * n)) : Option Signature :=
  if layout.Accepts mem then
    let i := (mem (layout.finish.round.graph.components.labels.cell (port p))).val
    some ⟨3 * n, if h : i < 3 * n then ⟨i, h⟩ else port p,
      layout.finish.peel.binary.children mem⟩
  else none

theorem output_isSome_iff (p : Fin (2 * n)) :
    (output layout mem p).isSome ↔ layout.Accepts mem := by
  simp [output]

private theorem generic {table : BinaryPeelingLayout n M}
    (dag : WellFounded (decodeBinaryGraph (L := typeLanguage Base)
      table mem TypeSymbol.arrow).Child) :
    let g := decodeBinaryGraph (L := typeLanguage Base) table mem TypeSymbol.arrow
    Arrows.Generic (table.children mem) (fun i => typeTermEquiv.symm (g.readback dag i)) := by
  constructor
  · intro i j k eq
    have node := decodeBinaryGraph_node (L := typeLanguage Base) table mem TypeSymbol.arrow i
    rw [eq] at node
    apply typeTermEquiv.injective
    simp only [Equiv.apply_symm_apply, readback_app node, typeTermEquiv_arrow]
    congr 1
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  · intro i eq
    have node := decodeBinaryGraph_node (L := typeLanguage Base) table mem TypeSymbol.arrow i
    rw [eq] at node
    apply typeTermEquiv.injective
    rw [Equiv.apply_symm_apply, readback_var node, unknown, typeTermEquiv_meta]

theorem output_eq {labels : Fin (3 * n) → Fin (3 * n)}
    (accept : layout.Accepts mem)
    (reads : layout.finish.round.graph.components.ReadsFlatLabels mem labels)
    (p : Fin (2 * n)) :
    output layout mem p =
      some ⟨3 * n, labels (port p), layout.finish.peel.binary.children mem⟩ := by
  simp only [output, ite_eq_left accept, reads.1, dite_eq_left (labels _).isLt]

theorem output_generic (result : InferenceResult layout Base rows mem waves)
    {p : Fin (2 * n)} {s : Signature} (eq : output layout mem p = some s) :
    ∃ τ : Fin s.size → Mono Base (Fin s.size), s.edges.Generic τ := by
  have ok := (output_isSome_iff p).mp (Option.isSome_of_eq_some eq)
  obtain ⟨_, _, dag, reads, _⟩ := result.readback_matches_principalTypes
    (wellFounded_child (result.accepts.mp ok))
  rw [output_eq ok reads] at eq
  obtain rfl := Option.some.inj eq
  exact ⟨_, generic dag⟩

/-- A single table and a single valuation of its unknowns must realize all
requested types at once. In particular, two equal labels have equal types. -/
@[expose] def Readback (view : Fin (2 * n) → Option Signature)
    (τ : Fin (2 * n) → Mono Base X) : Prop :=
  ∃ (edges : Arrows (3 * n)) (label : Fin (2 * n) → Fin (3 * n))
    (σ : Fin (3 * n) → Mono Base X), edges.Holds σ ∧
    (∀ p, view p = some ⟨3 * n, label p, edges⟩) ∧ ∀ p, σ (label p) = τ p

private theorem readback_iff {view : Fin (2 * n) → Option Signature}
    {labels : Fin (2 * n) → Fin (3 * n)} {edges : Arrows (3 * n)}
    (eq : ∀ p, view p = some ⟨3 * n, labels p, edges⟩) (τ : Fin (2 * n) → Mono Base X) :
    Readback view τ ↔ ∃ σ, edges.Holds σ ∧ ∀ p, σ (labels p) = τ p := by
  constructor
  · rintro ⟨e, l, σ, val, all, types⟩
    have same (p) : labels p = l p ∧ edges = e := by
      simpa only [Signature.mk.injEq, heq_eq_eq, true_and] using!
        Option.some.inj ((eq p).symm.trans (all p))
    refine ⟨σ, ?_, fun p => (congrArg σ (same p).1).trans (types p)⟩
    intro i j k h
    have := i.isLt
    rw [(same ⟨0, by omega⟩).2] at h
    exact val _ _ _ h
  · rintro ⟨σ, val, types⟩
    exact ⟨_, _, _, val, eq, types⟩

/-- The descriptors solve all numerical constraints simultaneously. Conversely
every solution factors through the very same descriptor table. -/
theorem output_joint_iff (result : InferenceResult layout Base rows mem waves)
    (τ : Fin (2 * n) → Mono Base X) :
    Readback (output layout mem) τ ↔ ∀ i, ((rows i).constraint i).Holds τ := by
  by_cases ok : layout.Accepts mem
  · have h := wellFounded_child (result.accepts.mp ok)
    obtain ⟨labels, addr, dag, reads, _, atPort⟩ := result.readback_matches_principalTypes h
    have gen := generic dag
    rw [readback_iff (labels := fun p => labels (port p)) (output_eq ok reads)]
    constructor
    · rintro ⟨σ, val, coll⟩
      let δ (c : Classes Base rows) := σ (addr c)
      have eq : τ = fun p => (principalTypes Base rows h p).subst δ := by
        funext p
        rw [← coll p, ← gen.factor val (labels (port p)), atPort p, Ty.subst_subst]
        rfl
      rw [eq]
      exact solution_subst (principalTypes_solves rows h) δ
    · intro sol
      obtain ⟨δ, fac⟩ := principalTypes_factor rows h sol
      let fallback (i : Fin (3 * n)) := τ ⟨0, by have := i.isLt; omega⟩
      refine ⟨_, gen.1.subst (Function.extend addr δ fallback), fun p => ?_⟩
      rw [atPort p, Ty.subst_subst, ← fac p]
      congr 1
      exact funext (fun c => addr.injective.extend_apply δ fallback c)
  · constructor
    · rintro ⟨_, _, _, _, all, _⟩ i
      have := i.isLt
      simpa [output, ok] using! all ⟨0, by omega⟩
    · intro sol
      obtain ⟨_, model, _⟩ := (numeric_iff_model rows τ).mp sol
      exact (ok (result.accepts.mpr model.closure_clashFree_acyclic.2)).elim

/-- Projection to a selected port, valid even when the solver rejects. -/
theorem output_iff (result : InferenceResult layout Base rows mem waves)
    (p : Fin (2 * n)) (a : Mono Base X) :
    (∃ s, output layout mem p = some s ∧ s.Admits a) ↔
      ∃ τ : Fin (2 * n) → Mono Base X,
        (∀ i, ((rows i).constraint i).Holds τ) ∧ τ p = a := by
  constructor
  · rintro ⟨s, saved, adm⟩
    have ok := (output_isSome_iff p).mp (Option.isSome_of_eq_some saved)
    obtain ⟨τ, gen⟩ := output_generic result saved
    obtain ⟨δ, rfl⟩ := (Signature.admits_iff gen).mp adm
    obtain ⟨labels, reads, _⟩ := result.shared
    rw [output_eq ok reads] at saved
    obtain rfl := Option.some.inj saved
    exact ⟨fun q => (τ (labels (port q))).subst δ, (output_joint_iff result _).mp
      ⟨_, _, _, gen.1.subst δ, output_eq ok reads, fun _ => rfl⟩, rfl⟩
  · rintro ⟨τ, sol, rfl⟩
    obtain ⟨_, _, _, valid, desc, types⟩ := (output_joint_iff result τ).mpr sol
    exact ⟨_, desc p, _, Signature.holds_of_edges valid, types p⟩

/-- On acceptance there is one valuation for all ports with depth strictly
below the last completed peeling wave. This also bounds how far a walk
from any one chosen root can go. -/
theorem output_small (result : InferenceResult layout Base rows mem waves)
    (accept : layout.Accepts mem) :
    ∃ τ : Fin (2 * n) → Mono Base Unit,
      (∀ i, ((rows i).constraint i).Holds τ) ∧ ∀ p, (τ p).arrowDepth < waves := by
  have acyclic := result.accepts.mp accept
  let h := wellFounded_child acyclic
  refine ⟨_, solution_subst (principalTypes_solves rows h) (fun _ => unknown ()), fun p => ?_⟩
  have height : (quotient Base rows).height h (Quotient.mk _ (port p)) =
      (principalTypes Base rows h p).arrowDepth := height_eq_arrowDepth_portTypes port h p
  rw [unknown, Ty.arrowDepth_subst_base _ (fun _ => .inr ()), ← height]
  exact (peeled_iff_height_lt h _ _).mp ((result.isLeast_complete acyclic).1 _)

end Cslib.LambdaCalculus.HindleyMilner
