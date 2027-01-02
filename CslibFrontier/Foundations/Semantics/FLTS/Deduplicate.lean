/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Finset.Insert

/-!
# Suppress duplicate deliveries in a functional labelled transition system

Use immutable event identifiers as labels. Processing an event and remembering its identifier
are one transition. The remembered set must survive any restart. Identical payloads may have
different identifiers, and a single identifier must always denote the same event.

## Main results

* `deduplicate_mtr` relates the online machine to replay in order of first delivery.
* `deduplicate_retry` permits deleting an arbitrarily delayed retry even with a later suffix.
-/

public section

namespace Cslib.FLTS

/-- State of the online receiver. -/
structure Receiver (S K : Type*) where
  /-- Application state after processing first deliveries. -/
  value : S
  /-- All identifiers already processed. -/
  seen : Finset K

variable {S K : Type*} [DecidableEq K] (m : FLTS S K)

/-- Execute a transition at most once per identifier. -/
@[expose] def deduplicate : FLTS (Receiver S K) K where
  tr s k := if k ∈ s.seen then s else ⟨m.tr s.value k, insert k s.seen⟩

/-- From an empty remembered set, replay retains the first occurrence of every key in order.
Mathlib's `List.dedup` keeps last occurrences, hence the two reversals. -/
theorem deduplicate_mtr (s : S) (ks : List K) :
    m.deduplicate.mtr ⟨s, ∅⟩ ks =
      ⟨m.mtr s ks.reverse.dedup.reverse, ks.toFinset⟩ := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    rw [mtr_concat_eq, ih, List.reverse_append, List.reverse_singleton, List.singleton_append]
    have hset : (ks ++ [k]).toFinset = insert k ks.toFinset := by
      ext x
      simp
    rw [hset]
    by_cases h : k ∈ ks
    · have h' : k ∈ ks.reverse := List.mem_reverse.mpr h
      rw [List.dedup_cons_of_mem h', Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)]
      simp [deduplicate, h]
    · have h' : k ∉ ks.reverse := by simpa using h
      rw [List.dedup_cons_of_notMem h', List.reverse_cons, mtr_concat_eq]
      simp [deduplicate, h]

/-- A repeated delivery anywhere after the first one cannot affect any subsequent replay. -/
theorem deduplicate_retry (s : S) (before after : List K) {k : K} (hk : k ∈ before) :
    m.deduplicate.mtr ⟨s, ∅⟩ (before ++ k :: after) =
      m.deduplicate.mtr ⟨s, ∅⟩ (before ++ after) := by
  rw [mtr_append_eq, mtr_append_eq, deduplicate_mtr]
  have h : m.deduplicate.tr ⟨m.mtr s before.reverse.dedup.reverse, before.toFinset⟩ k =
      ⟨m.mtr s before.reverse.dedup.reverse, before.toFinset⟩ := by
    simp [deduplicate, hk]
  simp only [mtr, List.foldl_cons] at h ⊢
  rw [h]

end Cslib.FLTS
