/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Workspace
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.SortCall
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ShortLists.Tests

/-!
# Duplicate detection and ranking in the phase program

The first sort leaves a predecessor for the duplicate test. The second
sort gives the new order. Both ranks in the subtraction count from the
right, so their difference is the zero-based rank from the left.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.ListPhase.Machine

open Algorithms.Cole.Segmented
open Cslib.ForMathlib.Nat (pairSwap pairSwap_lt_two_mul)
open PRAM.Segmented (col part)

variable {m R w i : ℕ} {a : Input} {P : Equiv.Perm (Fin (2 * m))}

/-- Recover a slot number from a packed key. -/
@[expose] def slot (m : ℕ) (x : Term (R + 1)) : Term (R + 1) := .bin .mod x (.lit (2 * m))

/-- Compare adjacent opposite leaders. -/
private def repeated (m i : ℕ) : Term (R + 1) :=
  let p := output .back i
  both p (.eq (.get (.inl .bucket) (slot m p)) (read .bucket i))

/-- Discard internal edges and heavy duplicates on kept cycles. -/
private def drop (m i : ℕ) : Term (R + 1) :=
  let j := pairSwap i
  flag (both (read .pres j) (both (read .kept j)
    (either (.eq (read .lead i) (read .lead j)) (repeated m i))))

/-- Extract a head, an upper neighbor and a rank in a single barrier. -/
private def extract (m R : ℕ) (d : Cell) (i : ℕ) : Term (R + 1) :=
  let top := slot m (output .head i)
  match d with
  | .first => top
  | .after => output .link i
  | _ => .bin .sub (.get (.inr (col (.work .rank) R)) top) (output .rank i)

/-- Only the final rank and two links are copied out of the sorter. -/
private def results : List Cell := [.first, .after, .index]

/-- Clean and rank using a single sorter workspace. -/
def clean (m R : ℕ) : Code (R + 1) :=
  order m R .bucket ++ assign m .drop (drop m) ++ reorder m R .drop ++
    [Batch.many (2 * m) (results.map Sum.inl) (Sum.elim (extract m R) (fun _ _ => .lit 0))]

theorem clean_length (m R : ℕ) : (clean m R).length = 14 + 31 * R := by
  simp only [clean, List.length_append, length_assign, order_length, reorder_length,
    List.length_singleton]
  omega

variable (W : Width m a.R w) (H : Ordered a P)

theorem slot_eval {x : ℕ} {e : Term (R + 1)} {ρ : View (R + 1)} (size : WordRAM.Fits w (2 * m))
    (h : Eval m w ρ e x)
    (lt : x % (2 * m) < 2 * m) : Eval m w ρ (slot m e) (x % (2 * m)) :=
  h.bin (.lit size) (size.of_le lt.le)

include W in
private theorem repeat_eval {ρ : View (a.R + 1)} (G : Good m a 8 ρ)
    (S : Result m a .bucket ρ) (hi : i < 2 * m) :
    Test m w ρ (repeated m i) (a.repeated m i) := by
  have prev := S.direct .back hi (W.localSize.index hi)
  rw [part, ite_eq_left (Segments.mem_code hi)] at prev
  have lt := Nat.mod_lt (Segments.before (2 * m) a.R a.group a.bucket i)
    (Nat.zero_lt_of_lt hi)
  exact Test.and (.nz prev)
    (Test.eq W.localSize.one (G.get .bucket (slot_eval W.localSize.size prev lt) lt (by decide))
      (G.read_eval W.localSize .bucket hi (by decide)))

include W in
private theorem drop_eval {ρ : View (a.R + 1)} (G : Good m a 8 ρ)
    (S : Result m a .bucket ρ) (hi : i < 2 * m) :
    Row m w ρ (drop m i) (value m a .drop i) := by
  have hj := pairSwap_lt_two_mul hi
  have rep := repeat_eval W G S hi
  have same := Test.eq W.localSize.one (G.read_eval W.localSize .lead hi (by decide))
    (G.read_eval W.localSize .lead hj (by decide))
  have test : Test m w ρ _ (a.pres (pairSwap i) ≠ 0 ∧ a.kept (pairSwap i) ≠ 0 ∧
      (a.lead i = a.lead (pairSwap i) ∨ a.repeated m i)) :=
    Test.and (.nz (G.read_eval W.localSize .pres hj (by decide)))
      (Test.and (.nz (G.read_eval W.localSize .kept hj (by decide)))
        (Test.or W.localSize.one same rep))
  refine ⟨Test.word W.localSize.one test, ?_⟩
  simp only [drop, repeated, slot, flag, both, either, read, output,
    TableTerm.steps, TableTerm.registers]
  decide

include W in
private theorem extract_spec {ρ : View (a.R + 1)} (S : Result m a .drop ρ) (hi : i < 2 * m)
    (d : Cell) (hd : d ∈ [Cell.first, .after, .index]) :
    Row m w ρ (extract m a.R d i) (value m a d i) := by
  have lt : a.first m i < 2 * m := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  have head : Eval m w ρ (slot m (output .head i)) (a.first m i) :=
    slot_eval W.localSize.size (S.direct .head hi (W.localSize.index hi)) lt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨head, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · have link := S.direct .link hi (W.localSize.index hi)
    rw [part, ite_eq_left (Segments.mem_code hi)] at link
    exact ⟨link, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · have eq := Segments.ordinal_eq (R := a.R) (g := a.group) (v := a.drop m) hi
    have fit := W.localSize.index (show a.index m i < 2 * m from Segments.ordinal_lt hi)
    rw [Input.index, eq] at fit
    have sub := (S.read (p := .rank) head lt).bin (op := .sub)
      (S.direct .rank hi (W.localSize.index hi)) fit
    exact ⟨sub.congr eq.symm, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

include W in
private theorem finish {ρ : View (a.R + 1)} (G : Good m a 9 ρ) (S : Result m a .drop ρ) :
    ∃ σ, Runs m w ρ [Batch.many (2 * m) (results.map Sum.inl)
      (Sum.elim (extract m a.R) (fun _ _ => .lit 0))] σ ∧ Good m a 10 σ := by
  let σ : View (a.R + 1) := Sum.elim (fun d => if d ∈ results then value m a d else ρ (.inl d))
    (ρ ∘ Sum.inr)
  refine ⟨σ, Batch.Step.run ?_, fun b hb i hi => ?_⟩
  · have nd : results.Nodup := by decide
    refine Batch.many_spec (nd.map (fun _ _ h => Sum.inl.inj h)) (fun _ _ => rfl)
      W.localSize.size.le ?_ ?_ ?_
    · simpa [results, Nat.succ_mul] using capacity (2 * m) a.R
    · rintro (d | b) hd
      · exact ite_eq_right (fun h => hd (List.mem_map_of_mem h))
      · rfl
    · intro b hb i hi
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
      simpa only [σ, Sum.elim_inl, ite_eq_left hd, Row, Eval] using extract_spec W S hi d hd
  · simp only [σ, Sum.elim_inl]
    split
    · rfl
    · rename_i h
      have eq : b.level = 10 → b ∈ results := by cases b <;> decide
      exact G b (Nat.le_of_lt_succ (hb.lt_of_ne (mt eq h))) i hi

include W H in
theorem clean_spec : Advances m w a 8 10 (clean m a.R) := by
  intro ρ G
  have first (i) (hi : i < 2 * m) : value m a .bucket i ≤ 2 * m := by
    change a.bucket i ≤ _
    rw [Input.bucket]
    split
    · exact H.lead_lt (pairSwap_lt_two_mul hi)
    · exact Nat.zero_le _
  have second (i) (hi : i < 2 * m) : value m a .drop i ≤ 2 * m := by
    change a.drop m i ≤ _
    rw [Input.drop]
    split <;> omega
  obtain ⟨σ, run, post, sorted⟩ := order_spec W G H (by decide) (by decide) rfl first
  obtain ⟨τ, discard, good, same⟩ :=
    assign_at W.localSize (c := .drop) (by intro d; cases d <;> decide) post
      (fun _ hi => drop_eval W post sorted.result hi)
  have pre : SortedBy H .bucket τ := same.trans sorted
  obtain ⟨υ, next, g, result⟩ := reorder_spec W good H (by decide) rfl second pre
  obtain ⟨out, copy, done⟩ := finish W g result
  exact ⟨out, ((run.append discard).append next).append copy, done⟩

end Cslib.PRAM.ComponentLabeling.ListPhase.Machine
