/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Layout
public import CslibFrontier.Computability.PRAM.JobStage
public import Mathlib.Data.List.Nodup
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Lane assignment for the merge tree

A processor executes at most one job at each barrier
(`Cslib.PRAM.mappedStage_spec`). The filtered lists are part of the supplied code.
Their lengths account for idle processors and the node blocks needed at the
current stage.

## Main results

* `sampleTable_length` bounds each list of sample jobs by a single bank.
  Both the cross-rank stage and the two rank updates use this bound.
-/

public section

namespace Cslib.PRAM.Cole

open Cslib.Algorithms.Cole

variable {H : ℕ}

/-- Each outer index is paired with every inner index scheduled under it. -/
@[expose] def jobsWith {α β : Type*} (outer : List α) (inner : α → List β) : List (α × β) :=
  outer.flatMap fun a => (inner a).map (a, ·)

theorem mem_jobsWith {α β : Type*} {outer : List α} {inner : α → List β}
    {job : α × β} : job ∈ jobsWith outer inner ↔ job.1 ∈ outer ∧ job.2 ∈ inner job.1 := by
  rcases job with ⟨a, b⟩
  simp [jobsWith]

theorem nodup_jobsWith {α β : Type*} {outer : List α} {inner : α → List β}
    (nodup : outer.Nodup) (locally : ∀ a, (inner a).Nodup) :
    (jobsWith outer inner).Nodup :=
  List.nodup_flatMap_map nodup locally (f := Prod.mk) fun _ _ _ _ => Prod.mk.inj

/-- Nodes whose slices fit and whose final sample has yet to be consumed. -/
@[expose] def activeNodes (H : ℕ) (stage : ℕ) : List ℕ :=
  (List.range (bankSize H / 2 ^ (stage / 3))).filter (fun node =>
    decide (0 < node ∧ stage ≤ 3 * heightOf H node + 2))

/-- Completed nodes that still have to send a sample in the next stage. -/
@[expose] def copyingNodes (H stage : ℕ) : List ℕ :=
  (activeNodes H (stage + 1)).filter (fun node => decide (3 * heightOf H node ≤ stage))

/-- Nodes whose next keys come from merging their children. -/
@[expose] def mergingNodes (H stage : ℕ) : List ℕ :=
  (activeNodes H stage).filter (fun node => decide (stage < 3 * heightOf H node))

/-- Merging nodes that also need rank columns for the next merge. -/
@[expose] def continuingNodes (H stage : ℕ) : List ℕ :=
  (mergingNodes H stage).filter (fun node => decide (stage + 1 < 3 * heightOf H node))

theorem mem_activeNodes {H stage node : ℕ} :
    node ∈ activeNodes H stage ↔
      0 < node ∧ node < bankSize H ∧ stage ≤ 3 * heightOf H node + 2 := by
  simp only [activeNodes, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨lt, pos, active⟩
    exact ⟨pos, lt.trans_le (Nat.div_le_self _ _), active⟩
  · rintro ⟨pos, bound, active⟩
    have included := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (active_bound pos active bound)
    exact ⟨included, pos, active⟩

theorem Active.mem_nodes {stage : ℕ} (loc : Active H stage) :
    loc.node ∈ activeNodes H stage :=
  mem_activeNodes.mpr ⟨loc.positive, loc.heap, loc.active⟩

/-- Membership in the active list supplies the lifetime and heap bounds. -/
@[expose] def Active.ofMem {stage node : ℕ} (mem : node ∈ activeNodes H stage) :
    Active H stage := ⟨node, (mem_activeNodes.mp mem).1, (mem_activeNodes.mp mem).2.1,
      (mem_activeNodes.mp mem).2.2⟩

theorem mem_mergingNodes {H stage node : ℕ} :
    node ∈ mergingNodes H stage ↔
      node ∈ activeNodes H stage ∧ stage < 3 * heightOf H node := by
  simp only [mergingNodes, List.mem_filter, decide_eq_true_eq]

theorem mem_copyingNodes {H stage node : ℕ} :
    node ∈ copyingNodes H stage ↔
      node ∈ activeNodes H (stage + 1) ∧ 3 * heightOf H node ≤ stage := by
  simp only [copyingNodes, List.mem_filter, decide_eq_true_eq]

theorem mem_continuingNodes {H stage node : ℕ} :
    node ∈ continuingNodes H stage ↔
      node ∈ activeNodes H stage ∧ stage + 1 < 3 * heightOf H node := by
  simp only [continuingNodes, List.mem_filter, decide_eq_true_eq, mem_mergingNodes]
  exact ⟨fun ⟨⟨mem, _⟩, lt⟩ => ⟨mem, lt⟩, fun ⟨mem, lt⟩ => ⟨⟨mem, by omega⟩, lt⟩⟩

theorem merging_nodup (H stage : ℕ) : (mergingNodes H stage).Nodup :=
  ((List.nodup_range).filter _).filter _

theorem copying_nodup (H stage : ℕ) : (copyingNodes H stage).Nodup :=
  ((List.nodup_range).filter _).filter _

theorem continuing_nodup (H stage : ℕ) : (continuingNodes H stage).Nodup :=
  (merging_nodup H stage).filter _

theorem jobsWith_length_le {α β : Type*} {outer : List α} {inner : α → List β}
    {k : ℕ} (limit : ∀ a ∈ outer, (inner a).length ≤ k) :
    (jobsWith outer inner).length ≤ outer.length * k :=
  List.length_flatMap_le fun a ha => by simpa only [List.length_map] using limit a ha

theorem activeNodes_length (H stage : ℕ) :
    (activeNodes H stage).length ≤ bankSize H / 2 ^ (stage / 3) := by
  simpa only [activeNodes, List.length_range] using
    (List.length_filter_le (l := List.range (bankSize H / 2 ^ (stage / 3)))
      (p := fun node => decide (0 < node ∧ stage ≤ 3 * heightOf H node + 2)))

/-- The two children of each merging node are active. Thus the number of
merging nodes times two full slices is at most one bank. -/
theorem merging_length (H stage : ℕ) :
    (mergingNodes H stage).length * (2 * 2 ^ (stage / 3)) ≤ bankSize H := by
  rw [← Nat.mul_assoc]
  have half : (mergingNodes H stage).length ≤ (bankSize H / 2 ^ (stage / 3)) / 2 := by
    refine ((merging_nodup H stage).length_le_of_subset ?_).trans_eq List.length_range
    intro node mem
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp mem
    have right := ((Active.ofMem active).childView merge true).mem_nodes
    have inside := List.mem_range.mp (List.mem_filter.mp right).1
    change 2 * node + 1 < bankSize H / 2 ^ (stage / 3) at inside
    exact List.mem_range.mpr (by omega)
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp half

/-- A sample job processes one entry sent to a node by one of its two children. -/
structure SampleJob where
  /-- Heap index of the parent merging the two samples. -/
  node : ℕ
  /-- The right child sends the entry when this is true, the left child otherwise. -/
  side : Bool
  /-- Zero-based position within the sending child's sample. -/
  index : ℕ

private def sampleJobOfIndex : ℕ × Bool × ℕ → SampleJob
  | (node, side, index) => ⟨node, side, index⟩

private theorem sampleJobOfIndex_injective : Function.Injective sampleJobOfIndex := by
  rintro ⟨n, r, i⟩ ⟨m, l, j⟩ h
  simpa [sampleJobOfIndex] using h

/-- There is one entry for every child sample, in node and then side order. -/
def sampleTable (H stage : ℕ) (nodes : List ℕ) : List SampleJob :=
  (jobsWith nodes fun node => jobsWith [false, true] fun right =>
    List.range (sampleCount (heightOf H (Nat.bit right node)) stage)).map sampleJobOfIndex

theorem sampleTable_nodup {stage : ℕ} {nodes : List ℕ} (nodup : nodes.Nodup) :
    (sampleTable H stage nodes).Nodup :=
  (nodup_jobsWith nodup (fun _ =>
    nodup_jobsWith (by decide) (fun _ => List.nodup_range))).map sampleJobOfIndex_injective

theorem sampleTable_mem {stage : ℕ} {nodes : List ℕ} {node : ℕ} {side : Bool} {i : ℕ} :
    SampleJob.mk node side i ∈ sampleTable H stage nodes ↔
      node ∈ nodes ∧ i < sampleCount (heightOf H (Nat.bit side node)) stage := by
  change sampleJobOfIndex (node, side, i) ∈ _ ↔ _
  rw [sampleTable, List.mem_map_of_injective sampleJobOfIndex_injective, mem_jobsWith]
  cases side <;> simp [mem_jobsWith]

/-- One bank suffices for all samples sent to any sublist of merging nodes. -/
theorem sampleTable_length {nodes : List ℕ} {stage : ℕ}
    (merges : nodes.Sublist (mergingNodes H stage)) :
    (sampleTable H stage nodes).length ≤ bankSize H := by
  rw [sampleTable, List.length_map]
  refine (jobsWith_length_le (k := 2 * 2 ^ (stage / 3)) ?_).trans
    ((Nat.mul_le_mul_right _ merges.length_le).trans (merging_length H stage))
  intro a mem
  obtain ⟨h, merging⟩ := mem_mergingNodes.mp (merges.subset mem)
  apply jobsWith_length_le
  intro b _
  let child := (Active.ofMem h).childView merging b
  rw [List.length_range]
  exact child.sampleCapacity

end Cslib.PRAM.Cole
