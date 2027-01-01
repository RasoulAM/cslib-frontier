/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.Table
public import CslibFrontier.Computability.PolyTime.CSP.Occurrence
public import CslibFrontier.Logics.Propositional.CSP.Edge.Defects
public import CslibFrontier.Logics.Propositional.CSP.Occurrence.Enumeration
import CslibFrontier.Foundations.Data.List.ZipIdxFind
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Finite occurrence-label buffers

Shared positional buffer operations for native edge-CSP augmentation and forest search.
The namespace is retained from the augmentation API so existing imports and public names remain
available. Constraint and port positions are unary; original variable names are binary.
Every scan uses actual lists, including global validity on arbitrary explicit tables.
-/

public section

namespace Cslib.Complexity.CSP.EdgeAugmenting

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM

/-- Positional occurrence records use unary constraint and scope positions and a binary name.
Both positions are framed; the name is the last field. -/
abbrev encRecord := encOccurrenceRecord encNat

/-- A framed explicit-table CSP followed by its framed occurrence-bit buffer. -/
abbrev encBuffer := encProd (encCSP encTable encNat) (encList encBool)

/-- Global position in the actual incidence list, with no dependence on the variable's value. -/
@[expose] def occurrenceIndex {F : CSP Table ℕ} (o : Occurrence F) : ℕ :=
  (incidenceList F).idxOf o

/-- Read a finite buffer at an actual typed occurrence's global incidence-list position.
The default makes this total even for a short buffer. -/
@[expose] def labeling (F : CSP Table ℕ) (bits : List Bool) : OccurrenceLabeling F Bool :=
  fun o => bits.getD (occurrenceIndex o) false

/-- Read a positional record, defaulting to false outside the finite buffer. -/
@[expose] def readRecord (F : CSP Table ℕ) (bits : List Bool) (o : OccurrenceRecord ℕ) : Bool :=
  bits.getD ((CSP.occurrences F).idxOf o) false

/-- Test every constraint against the complete finite labeling buffer. -/
@[expose] def valid (F : CSP Table ℕ) (bits : List Bool) : Bool :=
  F.zipIdx.all fun ⟨⟨table, scope⟩, constraint⟩ => table.sem
    (scope.zipIdx.map fun (vertex, port) => readRecord F bits ⟨constraint, port, vertex⟩)

/-- Test for unequal buffer bits at two actual occurrences of the requested variable. -/
@[expose] def inconsistent (F : CSP Table ℕ) (bits : List Bool) (v : ℕ) : Bool :=
  ((CSP.occurrences F).product (CSP.occurrences F)).any fun (left, right) =>
    decide (left.var = v) && decide (right.var = v) &&
      (readRecord F bits left != readRecord F bits right)

/-- Flip precisely the selected global positions, preserving the buffer width. -/
@[expose] def flip (bits : List Bool) (indices : List ℕ) : List Bool :=
  bits.zipIdx.map fun a => if indices.contains a.2 then !a.1 else a.1

@[scoped fun_prop]
theorem poly_zipIdx {α β : Type} {e : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f e (encList eb)) :
    ComputableInPolyTime (fun x => (f x).zipIdx) e (encList (encProd eb encUnary)) :=
  ((ComputableInPolyTime.zipIdx eb).comp hf)

@[scoped fun_prop]
theorem poly_product {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List β => p.1.product p.2)
      (encProd (encList ea) (encList eb)) (encList (encProd ea eb)) := by
  unfold List.product
  fun_prop

@[scoped fun_prop]
theorem poly_idxOf {α β : Type} [DecidableEq β]
    {e : α ↪ List Bool} {eb : β ↪ List Bool} {list : α → List β} {value : α → β}
    (hl : ComputableInPolyTime list e (encList eb))
    (hv : ComputableInPolyTime value e eb) :
    ComputableInPolyTime (fun x => (list x).idxOf (value x)) e encUnary :=
  (ComputableInPolyTime.idxOfWithInput hl hv)

@[scoped fun_prop]
theorem poly_records : ComputableInPolyTime (CSP.occurrences (Rel := Table) (V := ℕ))
    (encCSP encTable encNat) (encList encRecord) :=
  computableInPolyTime_occurrences encTable encNat

@[scoped fun_prop]
theorem poly_readRecord :
    ComputableInPolyTime (fun p : (CSP Table ℕ × List Bool) × OccurrenceRecord ℕ =>
      readRecord p.1.1 p.1.2 p.2)
      (encProd encBuffer encRecord) encBool := by
  polytime [readRecord]

@[scoped fun_prop]
theorem poly_readWith {α : Type} {e : α ↪ List Bool}
    {F : α → CSP Table ℕ} {bits : α → List Bool} {o : α → OccurrenceRecord ℕ}
    (hF : ComputableInPolyTime F e (encCSP encTable encNat))
    (hb : ComputableInPolyTime bits e (encList encBool))
    (ho : ComputableInPolyTime o e encRecord) :
    ComputableInPolyTime (fun x => readRecord (F x) (bits x) (o x)) e encBool := by
  polytime [readRecord]

@[scoped fun_prop]
theorem poly_semWith {α : Type} {e : α ↪ List Bool}
    {table : α → Table} {bits : α → List Bool}
    (ht : ComputableInPolyTime table e encTable)
    (hb : ComputableInPolyTime bits e (encList encBool)) :
    ComputableInPolyTime (fun x => (table x).sem (bits x)) e encBool :=
  computableInPolyTime_tableSem.comp (ht.prod hb)

@[scoped fun_prop]
theorem poly_valid :
    ComputableInPolyTime (fun p : CSP Table ℕ × List Bool => valid p.1 p.2)
      encBuffer encBool := by
  polytime [valid]

@[scoped fun_prop]
theorem poly_inconsistent :
    ComputableInPolyTime (fun p : (CSP Table ℕ × List Bool) × ℕ =>
      inconsistent p.1.1 p.1.2 p.2)
      (encProd encBuffer encNat) encBool := by
  polytime [inconsistent]

/-- Work on bounded unary indices, with binary names unchanged. -/
abbrev encFlip := encProd (encList encBool) (encList encUnary)

@[scoped fun_prop]
theorem poly_flip :
    ComputableInPolyTime (fun p : List Bool × List ℕ => flip p.1 p.2)
      encFlip (encList encBool) := by
  simp only [flip, List.contains_eq_mem]
  polytime

@[scoped fun_prop]
theorem poly_validWith {α : Type} {e : α ↪ List Bool}
    {F : α → CSP Table ℕ} {bits : α → List Bool}
    (hF : ComputableInPolyTime F e (encCSP encTable encNat))
    (hb : ComputableInPolyTime bits e (encList encBool)) :
    ComputableInPolyTime (fun x => valid (F x) (bits x)) e encBool :=
  poly_valid.comp (hF.prod hb)

@[scoped fun_prop]
theorem poly_inconsistentWith {α : Type} {e : α ↪ List Bool}
    {F : α → CSP Table ℕ} {bits : α → List Bool} {v : α → ℕ}
    (hF : ComputableInPolyTime F e (encCSP encTable encNat))
    (hb : ComputableInPolyTime bits e (encList encBool))
    (hv : ComputableInPolyTime v e encNat) :
    ComputableInPolyTime (fun x => inconsistent (F x) (bits x) (v x)) e encBool := by
  polytime [inconsistent]

theorem length_flip (bits : List Bool) (indices : List ℕ) :
    (flip bits indices).length = bits.length := by simp [flip]

theorem record_index {F : CSP Table ℕ} (o : Occurrence F) :
    (CSP.occurrences F).idxOf o.record = occurrenceIndex o := by
  rw [occurrences_eq_map_incidenceList]
  simp only [List.idxOf, List.findIdx_map, occurrenceIndex]
  exact congrArg (List.findIdx · (incidenceList F))
    (funext fun _ => by simp [Occurrence.record_injective.eq_iff])

theorem read_record {F : CSP Table ℕ} (bits : List Bool) (o : Occurrence F) :
    readRecord F bits o.record = labeling F bits o := by
  simp only [readRecord, record_index, labeling]

/-- Encoding a labeling as a positional buffer and reading it returns that labeling. -/
theorem labeling_map (F : CSP Table ℕ) (f : OccurrenceLabeling F Bool) :
    labeling F ((incidenceList F).map f) = f := by
  funext o
  simp [labeling, occurrenceIndex, mem_incidenceList o]

/-- An exact-width occurrence buffer is recovered by materializing its positional labeling
in incidence-list order. Width is the actual number of occurrences, not a declared arity. -/
theorem buffer_eq {F : CSP Table ℕ} (bits : List Bool)
    (hlen : bits.length = (incidenceList F).length) :
    bits = (incidenceList F).map (labeling F bits) := by
  refine List.ext_getElem (by simpa using hlen) fun i hi _ => ?_
  simp only [List.getElem_map, labeling, occurrenceIndex,
    (incidenceList_nodup F).idxOf_getElem i (hlen ▸ hi), List.getD_eq_getElem _ _ hi]

/-- Projection of an existing walk followed by positional decoding recovers its occurrences. -/
theorem getElem?_occurrenceIndex {F : CSP Table ℕ} (o : Occurrence F) :
    (incidenceList F)[occurrenceIndex o]? = some o := by
  simp [occurrenceIndex, mem_incidenceList o]

theorem valid_eq (F : CSP Table ℕ) (bits : List Bool) :
    valid F bits = decide (ValidLabeling Table.sem (labeling F bits)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change valid F bits = true ↔ ∀ i : Fin F.length,
    F[i.val].rel.sem (localTuple (labeling F bits) i) = true
  have htuple (i : Fin F.length) : (List.ofFn fun j : Fin F[i.val].scope.length =>
      readRecord F bits ⟨i.val, j.val, F[i.val].scope[j.val]⟩) = localTuple (labeling F bits) i :=
    congrArg List.ofFn (funext fun j => read_record bits ⟨i, j⟩)
  simp only [valid, List.all_eq_true, Cslib.ForMathlib.List.zipIdx_eq_ofFn, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, List.map_ofFn, Function.comp_def, htuple]

theorem inconsistent_eq (F : CSP Table ℕ) (bits : List Bool) (v : ℕ) :
    inconsistent F bits v = decide (Inconsistent (labeling F bits) v) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  change inconsistent F bits v = true ↔ ∃ o p : Occurrence F,
    o.var = v ∧ p.var = v ∧ labeling F bits o ≠ labeling F bits p
  rw [inconsistent, List.any_eq_true]
  refine ⟨fun ⟨⟨_, _⟩, hab, ht⟩ => ?_, fun ⟨o, p, ho, hp, hd⟩ => ?_⟩
  · obtain ⟨ha, hb⟩ := List.mem_product.mp hab
    obtain ⟨o, rfl⟩ := CSP.mem_occurrences.mp ha
    obtain ⟨p, rfl⟩ := CSP.mem_occurrences.mp hb
    change (decide (o.var = v) && decide (p.var = v) &&
      (readRecord F bits o.record != readRecord F bits p.record) = true) at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, read_record] at ht
    exact ⟨o, p, ht.1.1, ht.1.2, ht.2⟩
  · refine ⟨(o.record, p.record),
      List.mem_product.mpr ⟨CSP.mem_occurrences.mpr ⟨o, rfl⟩, CSP.mem_occurrences.mpr ⟨p, rfl⟩⟩,
      ?_⟩
    change (decide (o.var = v) && decide (p.var = v) &&
      (readRecord F bits o.record != readRecord F bits p.record) = true)
    simpa only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, read_record] using ⟨⟨ho, hp⟩, hd⟩


theorem occurrenceIndex_lt {F : CSP Table ℕ} (o : Occurrence F) :
    occurrenceIndex o < (incidenceList F).length :=
  List.idxOf_lt_length_iff.mpr (mem_incidenceList o)

theorem occurrenceIndex_injective (F : CSP Table ℕ) :
    Function.Injective (occurrenceIndex (F := F)) := fun o _ he => by
  simpa [he, getElem?_occurrenceIndex] using (getElem?_occurrenceIndex o).symm

theorem labeling_flip {F : CSP Table ℕ} (bits : List Bool) (s : List (Occurrence F))
    (hlen : bits.length = (incidenceList F).length) :
    labeling F (flip bits (s.map occurrenceIndex)) =
      BitString.flipOn s.toFinset (labeling F bits) := by
  funext o
  have hi : occurrenceIndex o < bits.length := hlen ▸ occurrenceIndex_lt o
  rw [labeling, List.getD_eq_getElem _ _ ((length_flip _ _).symm ▸ hi)]
  simp only [flip, List.getElem_map, List.getElem_zipIdx, BitString.flipOn_apply,
    List.mem_toFinset, labeling, List.getD_eq_getElem _ _ hi, List.contains_eq_mem,
    List.mem_map, (occurrenceIndex_injective F).eq_iff, exists_eq_right,
    decide_eq_true_eq, Nat.zero_add]

/-- Flipping two positional indices agrees with flipping that pair in the induced labeling. -/
theorem labeling_flip_pair {F : CSP Table ℕ} (bits : List Bool) (o p : Occurrence F)
    (hlen : bits.length = (incidenceList F).length) :
    labeling F (flip bits [occurrenceIndex o, occurrenceIndex p]) =
      BitString.flipOn ({o, p} : Finset (Occurrence F)) (labeling F bits) := by
  simpa only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty] using labeling_flip bits [o, p] hlen


end Cslib.Complexity.CSP.EdgeAugmenting
