/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ArrowCount
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.RowPartition

/-!
# Where solved arrows come from

Each reachable arrow on a result graph comes from an arrow equation
of the same job. Quotienting may merge constructors, and trimming may
remove them, but neither operation creates one. In particular the bound
is independent of the number of leaf rows allocated as padding.

## Main results

* `Assembly.arrow_bound` charges a job's compact result to its input
  constructors in the jointly solved array.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open PRAM IndexedTypeGraph ScopedRow TermRewriting.RankedTermGraph
open TermRewriting.RankedTermGraph.Parallel

variable {n M w waves : ℕ} {Base : Type*}
  {rows : Fin n → ScopedRow n} {layout : InferenceLayout n M} {mem : Memory M w}
  {label : Fin (3 * n) → Fin (3 * n)}

/-- The equations from applications, abstractions and copied arrow descriptors. -/
@[expose] def constructorRow : ScopedRow n → Bool
  | .bound _ => false
  | _ => true

/-- Source rows that introduce arrow constructors. -/
@[expose] def constructorRows (rows : Fin n → ScopedRow n) : Finset (Fin n) :=
  Finset.univ.filter fun i => constructorRow (rows i)

private theorem mem_constructorRows (rows : Fin n → ScopedRow n) (i : Fin n) :
    i ∈ constructorRows rows ↔ constructorRow (rows i) := by simp [constructorRows]

private theorem helper_of_app {i : Fin (3 * n)} {a : ℕ} {f : (typeLanguage Base).Functions a}
    {xs : Fin a → Fin (3 * n)} (app : (graph Base rows).node i = .app f xs) :
    ∃ j ∈ constructorRows rows, helper j = i := by
  obtain ⟨p | j, rfl⟩ := (vertexEquiv n).surjective i
  · change (graph Base rows).node (port p) = _ at app
    rw [node_port] at app
    cases app
  · refine ⟨j, (mem_constructorRows _ _).mpr ?_, rfl⟩
    change (graph Base rows).node (helper j) = _ at app
    rw [node_helper] at app
    cases h : rows j <;> first | rfl | simp [h, constraint] at app

private theorem source_of_arrow
    (flat : layout.finish.round.graph.components.ReadsFlatLabels mem label)
    (desc : BinaryGraphReads layout.finish.peel.binary mem
      (paddedQuotient (graph Base rows) label) TypeSymbol.arrow)
    (i : Fin (3 * n)) (edge : (layout.finish.peel.binary.children mem i).isSome) :
    ∃ j ∈ constructorRows rows, label (helper j) = i := by
  rcases desc i with ⟨_, zero⟩ | ⟨args, node, _⟩
  · simp [BinaryPeelingLayout.children, zero] at edge
  obtain ⟨_, _, _, right, _, _, _, ctor, _⟩ :=
    (padded_child_iff flat.2).mp
      (show (paddedQuotient (graph Base rows) label).Child (args 0) i from
        ⟨_, _, _, node, 0, rfl⟩)
  obtain ⟨v, _, app, rfl, _⟩ := app_of_quotientGraph_app ctor
  obtain ⟨j, yes, rfl⟩ := helper_of_app app
  exact ⟨j, yes, right⟩

namespace Assembly

variable {Job : Type*} {size : Job → ℕ}
  {blocks : ∀ j, Fin (size j) → ScopedRow (size j)}
  (arr : Assembly blocks rows) (res : InferenceResult layout Base rows mem waves)

private theorem local_row (j : Job) (i : Fin n) (live : i ∈ constructorRows rows)
    (job : arr.owner i = some j) :
    ∃ x ∈ constructorRows (blocks j), arr.addr ⟨j, x⟩ = i := by
  rw [mem_constructorRows] at live
  by_cases inside : i ∈ Set.range arr.addr
  · obtain ⟨⟨k, x⟩, rfl⟩ := inside
    rw [arr.owner_addr] at job
    obtain rfl := Option.some.inj job
    refine ⟨x, (mem_constructorRows _ _).mpr ?_, rfl⟩
    rw [arr.entry] at live
    cases h : blocks k x <;> first | rfl | simp [h, relocate, constructorRow] at live
  · simp [arr.padding i inside, leaf, constructorRow] at live

include res in
theorem arrow_bound (j : Job) (root : Fin (size j))
    {s : Signature} (read : output layout mem (arr.view j (resultPort root)) = some s) :
    s.trim.edges.count ≤ (constructorRows (blocks j)).card := by
  obtain ⟨lab, flat, least, desc, _⟩ := res.shared
  have accept := (output_isSome_iff _).mp (Option.isSome_of_eq_some read)
  rw [output_eq accept flat] at read
  obtain rfl := Option.some.inj read
  let g : Signature := ⟨3 * n, lab (port (arr.view j (resultPort root))),
    layout.finish.peel.binary.children mem⟩
  change g.trim.edges.count ≤ _
  rw [Arrows.count, ← Finset.card_image_of_injective _ g.origin.injective]
  apply Finset.card_le_card_of_surjOn (fun i => lab (helper (arr.addr ⟨j, i⟩)))
  intro v hv
  obtain ⟨i, active, rfl⟩ := Finset.mem_image.mp hv
  have hit := (g.reachable_iff _).mpr ⟨i, rfl⟩
  have job := arr.partition.visible res _ flat hit
  rw [view, ports_result, portOwner_result, arr.owner_addr] at job
  have edge : (g.edges (g.origin i)).isSome := by
    rw [← g.origin_edges, Option.isSome_map]
    exact (Arrows.mem_vertices _ _).mp active
  obtain ⟨a, ha, eq⟩ := source_of_arrow flat desc _ edge
  have own : arr.owner a = some j := by
    rw [← eq, arr.partition.labels least flat.2, vertexOwner_helper] at job
    exact job
  obtain ⟨x, good, rfl⟩ := arr.local_row j a ha own
  exact ⟨x, good, eq⟩

end Assembly

end Cslib.LambdaCalculus.HindleyMilner
