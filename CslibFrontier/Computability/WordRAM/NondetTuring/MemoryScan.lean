/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NondetTuring.Defs
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Exact memory-sort factorization and per-address consistency scan

Proves that `sortMemEvents` partitions memory events into `(addr, time)` buckets
(`sortMemEvents_eq`), that `checkMemSorted` reduces bucket-by-bucket to per-address chronological
folds (`checkMemSorted_range_buckets`), and that checking the sorted union of `initMemEvents`,
`traceMemEvents`, and optional output-block reads is equivalent to load consistency at every step
plus read consistency at the final memory state (`mem_check_with_extra_iff`).

## Main definitions

* `Cslib.WordRAM.addrFoldNext`: per-address read/write consistency fold.
* `Cslib.WordRAM.snapMem`: memory evolution induced by stores along a snapshot trace.
* `Cslib.WordRAM.LoadMatchesAt`: single-step load consistency predicate.

## Main results

* `Cslib.WordRAM.sortMemEvents_eq`: exact bucketed specification of `sortMemEvents`.
* `Cslib.WordRAM.mem_check_with_extra_iff`: equivalence between `checkMemSorted (sortMemEvents ...)`
  and per-address load/final-read consistency.
-/

namespace Cslib.WordRAM

open Turing.MultiTapeTM (evalBits radixSortLSB_eq)

/-- Bucketed specification of `sortMemEvents` when all timestamps and addresses fit in `bt` and `w`
bits respectively. -/
public theorem sortMemEvents_eq {bt w : ℕ} {events : List MemEvent}
    (ht : ∀ e ∈ events, e.time < 2 ^ bt) (ha : ∀ e ∈ events, e.addr < 2 ^ w) :
    sortMemEvents bt w events =
      (List.range (2 ^ w)).flatMap fun a =>
        (List.range (2 ^ bt)).flatMap fun t =>
          events.filter fun e => decide (e.addr = a) && decide (e.time = t) := by
  unfold sortMemEvents
  rw [radixSortLSB_eq, Nat.pow_add, Nat.mul_comm (2 ^ bt), ← List.flatMap_range_mul,
    List.flatMap_assoc, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun t ht_mem => ?_
  have ht_lt : t < 2 ^ bt := List.mem_range.mp ht_mem
  have hflt : events.filter
      ((fun p : List Bool × MemEvent => evalBits (bt + w) p.1 == a * 2 ^ bt + t) ∘
        fun e => (memEventKey bt e, e)) =
      events.filter fun e => decide (e.addr = a) && decide (e.time = t) :=
    List.filter_congr fun e he => by
      dsimp only [Function.comp_apply]
      rw [evalBits_memEventKey (ht e he) (ha e he), Bool.eq_iff_iff]
      have het := ht e he
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ by ring⟩
      have hdiv := congrArg (· / 2 ^ bt) heq
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos bt), Nat.div_eq_of_lt het, Nat.zero_add,
        Nat.add_comm (a * 2 ^ bt) t, Nat.mul_comm a (2 ^ bt),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos bt), Nat.div_eq_of_lt ht_lt, Nat.zero_add] at hdiv
      exact ⟨hdiv, by nlinarith⟩
  rw [List.filter_map, List.map_map, hflt]
  exact List.map_id' _

/-- Per-address memory simulation fold tracking only the current cell value `val` and validity `ok`.
-/
@[expose] public def addrFoldNext (st : Bool × ℕ) (e : MemEvent) : Bool × ℕ :=
  if e.isWrite then (st.1, e.val) else (st.1 && decide (e.val = st.2), st.2)

private theorem foldl_memScanNext_bucket (a : ℕ) (es : List MemEvent)
    (hes : ∀ e ∈ es, e.addr = a) (st : MemScanState)
    (hinit : st.hasPrev = false ∨ st.prevAddr < a) :
    let fin := es.foldl memScanNext st
    let af := es.foldl addrFoldNext (st.ok, 0)
    fin.ok = af.1 ∧ (fin.hasPrev = false ∨ fin.prevAddr ≤ a) ∧
      (es ≠ [] → fin.hasPrev = true ∧ fin.prevAddr = a ∧ fin.prevVal = af.2) := by
  have hstep : ∀ (xs : List MemEvent) (s : MemScanState),
      (∀ e ∈ xs, e.addr = a) → s.hasPrev = true → s.prevAddr = a →
      let fin := xs.foldl memScanNext s
      let af := xs.foldl addrFoldNext (s.ok, s.prevVal)
      fin.ok = af.1 ∧ fin.hasPrev = true ∧ fin.prevAddr = a ∧ fin.prevVal = af.2 := by
    intro xs
    induction xs with
    | nil => exact fun _ _ hp ha => ⟨rfl, hp, ha, rfl⟩
    | cons e _ ih =>
      intro s hxs hp ha
      rw [List.foldl_cons, List.foldl_cons]
      simp only [memScanNext, addrFoldNext, hp, ha, hxs e (List.mem_cons_self ..), decide_true,
        Bool.and_self]
      cases e.isWrite <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) rfl rfl
  cases es with
  | nil => exact ⟨rfl, hinit.imp id Nat.le_of_lt, fun h => absurd rfl h⟩
  | cons e t =>
    have hea := hes e (List.mem_cons_self ..)
    have hneq : (st.hasPrev && decide (st.prevAddr = e.addr)) = false :=
      hinit.elim (fun h => by simp [h]) (fun h => by simp [show st.prevAddr ≠ e.addr by omega])
    rw [List.foldl_cons, List.foldl_cons]
    unfold memScanNext
    rw [hneq]
    simp only [Bool.false_eq_true, ↓reduceIte, hea, addrFoldNext]
    cases e.isWrite <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨h1, h2, h3, h4⟩ := hstep t ⟨st.ok && decide (e.val = 0), true, a, 0⟩
        (fun x hx => hes x (List.mem_cons_of_mem _ hx)) rfl rfl
      exact ⟨h1, Or.inr (le_of_eq h3), fun _ => ⟨h2, h3, h4⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hstep t ⟨st.ok, true, a, e.val⟩
        (fun x hx => hes x (List.mem_cons_of_mem _ hx)) rfl rfl
      exact ⟨h1, Or.inr (le_of_eq h3), fun _ => ⟨h2, h3, h4⟩⟩

private theorem addrFoldNext_ok_false (xs : List MemEvent) (v : ℕ) :
    (xs.foldl addrFoldNext (false, v)).1 = false := by
  induction xs generalizing v with
  | nil => rfl
  | cons e t ih =>
    rw [List.foldl_cons]
    simp only [addrFoldNext]
    split_ifs
    · exact ih e.val
    · simp only [Bool.false_and]
      exact ih v

private theorem addrFoldNext_ok_iff (xs : List MemEvent) (ok : Bool) (v : ℕ) :
    (xs.foldl addrFoldNext (ok, v)).1 = true ↔
      ok = true ∧ (xs.foldl addrFoldNext (true, v)).1 = true := by
  cases ok <;> simp [addrFoldNext_ok_false]

private theorem checkMemSorted_range_buckets (A : ℕ) (bucket : ℕ → List MemEvent)
    (hb : ∀ a < A, ∀ e ∈ bucket a, e.addr = a) :
    checkMemSorted ((List.range A).flatMap bucket) = true ↔
      ∀ a < A, ((bucket a).foldl addrFoldNext (true, 0)).1 = true := by
  have haux : ∀ k ≤ A,
      let fin := ((List.range k).flatMap bucket).foldl memScanNext ⟨true, false, 0, 0⟩
      (fin.hasPrev = false ∨ fin.prevAddr < k) ∧
      (fin.ok = true ↔ ∀ a < k, ((bucket a).foldl addrFoldNext (true, 0)).1 = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Or.inl rfl, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hprev, hok_iff⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
      obtain ⟨hok_b, hprev_b, _⟩ := foldl_memScanNext_bucket k (bucket k) (hb k hk) _ hprev
      refine ⟨hprev_b.imp id fun h => by omega, ?_⟩
      rw [hok_b, addrFoldNext_ok_iff, hok_iff]
      exact ⟨fun ⟨h1, h2⟩ a ha => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        exacts [h1 a hlt, h2],
        fun hall => ⟨fun a ha => hall a (by omega), hall k (Nat.lt_succ_self k)⟩⟩
  exact (haux A le_rfl).2

/-- Filter `memBlockEvents` to a single `(addr, time)` bucket. -/
public theorem memBlockEvents_filter_eq (base time : ℕ) (isWrite : Bool) (xs : List ℕ) (a t : ℕ) :
    (memBlockEvents base time isWrite xs).filter
        (fun e => decide (e.addr = a) && decide (e.time = t)) =
      if t = time then
        if a = base then [⟨base, time, isWrite, xs.length⟩]
        else if h : base + 1 ≤ a ∧ a - (base + 1) < xs.length then
          [⟨a, time, isWrite, xs[a - (base + 1)]'h.2⟩]
        else []
      else [] := by
  by_cases htt : t = time
  · subst htt
    unfold memBlockEvents
    rw [List.filter_append, List.filter_map]
    have hzip : ∀ (l : List ℕ) (k : ℕ),
        ((l.zipIdx k).filter fun p => decide (base + 1 + p.2 = a)).map
          (fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) =
        if h : base + 1 + k ≤ a ∧ a - (base + 1 + k) < l.length then
          [(⟨a, t, isWrite, l[a - (base + 1 + k)]'h.2⟩ : MemEvent)]
        else [] := by
      intro l
      induction l with
      | nil => exact fun _ => by simp
      | cons x rest ih =>
        intro k
        rw [List.zipIdx_cons, List.filter_cons]
        by_cases hka : base + 1 + k = a
        · subst hka
          have htail := ih (k + 1)
          rw [dite_eq_right (by omega)] at htail
          simp only [decide_true, ↓reduceIte, List.map_cons, htail, le_refl, Nat.sub_self,
            List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceDIte, List.getElem_cons_zero]
        · simp only [hka, decide_false, Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
          by_cases h1 : base + 1 + k ≤ a ∧ a - (base + 1 + k) < (x :: rest).length
          · have h2 : base + 1 + (k + 1) ≤ a ∧ a - (base + 1 + (k + 1)) < rest.length := by
              simp only [List.length_cons] at h1
              omega
            have hsub : a - (base + 1 + k) = a - (base + 1 + (k + 1)) + 1 := by omega
            rw [dite_eq_left h1, dite_eq_left h2]
            simp only [hsub, List.getElem_cons_succ]
          · rw [dite_eq_right h1, dite_eq_right (by simp only [List.length_cons] at h1; omega)]
    have hcongr : (xs.zipIdx 0).filter
        ((fun e : MemEvent => decide (e.addr = a) && decide (e.time = t)) ∘
          fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) =
        (xs.zipIdx 0).filter (fun p => decide (base + 1 + p.2 = a)) :=
      List.filter_congr fun _ _ => by simp
    rw [hcongr, show ((xs.zipIdx 0).filter fun p => decide (base + 1 + p.2 = a)).map
        (fun p => (⟨base + 1 + p.2, t, isWrite, p.1⟩ : MemEvent)) = _ from by
      simpa only [Nat.add_zero] using hzip xs 0]
    by_cases hab : a = base
    · subst hab
      simp
    · simp [hab, Ne.symm hab]
  · simp only [htt, ↓reduceIte]
    refine List.filter_eq_nil_iff.mpr fun e he => ?_
    unfold memBlockEvents at he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [show time ≠ t by omega]

/-- Timestamp and address bounds for every event emitted by `memBlockEvents`. -/
public theorem memBlockEvents_bounds {base time w : ℕ} {isWrite : Bool} {xs : List ℕ}
    (hfit : Fits w (base + xs.length)) {e : MemEvent}
    (he : e ∈ memBlockEvents base time isWrite xs) : e.time = time ∧ e.addr < 2 ^ w := by
  unfold memBlockEvents at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨⟨_, idx⟩, hzip, rfl⟩ | rfl
  · have hlt : idx < xs.length := by
      have := List.snd_lt_of_mem_zipIdx hzip
      omega
    exact ⟨rfl, lt_of_le_of_lt (by omega : base + 1 + idx ≤ base + xs.length) hfit⟩
  · exact ⟨rfl, lt_of_le_of_lt (Nat.le_add_right base xs.length) hfit⟩

private theorem initMemEvents_filter_time_zero (input : List ℕ) (a : ℕ) :
    (initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = 0)) =
      if a = 0 then [⟨0, 0, true, input.length⟩]
      else if h : a - 1 < input.length then [⟨a, 0, true, input[a - 1]'h⟩]
      else [] := by
  rw [initMemEvents, memBlockEvents_filter_eq]
  simp only [↓reduceIte, Nat.zero_add]
  by_cases ha0 : a = 0
  · subst ha0
    rfl
  · simp only [ha0, ↓reduceIte, show 1 ≤ a by omega, true_and]

private theorem initMemEvents_filter_time_pos (input : List ℕ) (a t : ℕ) (ht : 0 < t) :
    (initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = t)) = [] := by
  rw [initMemEvents, memBlockEvents_filter_eq]
  simp [show t ≠ 0 by omega]

private theorem stepMemEvents_time_eq {r : ℕ} (t : ℕ) (ins : Instr .additive r)
    (prev cur : TraceSnap r) (e : MemEvent) (he : e ∈ stepMemEvents t ins prev cur) :
    e.time = t := by
  dsimp only [stepMemEvents, rawStepMemEvents] at he
  split_ifs at he
  · rw [List.mem_singleton.mp he]
  · rw [List.mem_singleton.mp he]
  · simp at he

private theorem stepMemEventsAt_time_eq {r : ℕ} (t : ℕ) (prev cur : TraceSnap r)
    (p : Program .additive r) (e : MemEvent) (he : e ∈ stepMemEventsAt t prev cur 0 p) :
    e.time = t := by
  rw [stepMemEventsAt_eq] at he
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at he
  cases h : p[prev.pc]? with
  | none => simp [h] at he
  | some ins =>
    rw [h] at he
    exact stepMemEvents_time_eq t ins prev cur e he

private theorem stepMemEventsAt_addr_lt {r : ℕ} {w t : ℕ} {prev cur : TraceSnap r}
    {p : Program .additive r} (hchk : checkInstrAt w prev cur 0 p = true)
    (e : MemEvent) (he : e ∈ stepMemEventsAt t prev cur 0 p) : e.addr < 2 ^ w := by
  rw [checkInstrAt_eq] at hchk
  rw [stepMemEventsAt_eq] at he
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hchk he
  cases h : p[prev.pc]? with
  | none => simp [h] at he
  | some ins =>
    rw [h] at hchk he
    cases ins with
    | op o =>
      cases o with
      | load _ _ =>
        simp only [stepMemEvents_load, List.mem_singleton] at he
        subst he
        simp only [checkInstr_load, Bool.and_eq_true, decide_eq_true_eq, fits_iff] at hchk
        exact hchk.1.1
      | store _ _ =>
        simp only [stepMemEvents_store, List.mem_singleton] at he
        subst he
        simp only [checkInstr_store, Bool.and_eq_true, decide_eq_true_eq, fits_iff] at hchk
        exact hchk.1.1
      | _ => simp at he
    | _ => simp at he

private theorem traceMemEventsAux_filter_eq {r : ℕ} (p : Program .additive r) :
    ∀ (rest : List (TraceSnap r)) (idx : ℕ) (prev : TraceSnap r) (a t : ℕ),
      (traceMemEventsAux p true idx prev rest).filter
          (fun e => decide (e.addr = a) && decide (e.time = t)) =
        if h : idx < t ∧ t - (idx + 1) < rest.length then
          (stepMemEventsAt t ((prev :: rest)[t - (idx + 1)]'(by simp; omega))
            (rest[t - (idx + 1)]'h.2) 0 p).filter fun e => decide (e.addr = a)
        else []
  | [], _, _, _, _ => by simp [traceMemEventsAux]
  | cur :: tail, idx, prev, a, t => by
    rw [traceMemEventsAux, List.filter_append, traceMemEventsAux_filter_eq p tail (idx + 1) cur a t]
    by_cases ht : t = idx + 1
    · subst ht
      have hleft : (stepMemEventsAt (idx + 1) prev cur 0 p).filter
          (fun e => decide (e.addr = a) && decide (e.time = idx + 1)) =
          (stepMemEventsAt (idx + 1) prev cur 0 p).filter fun e => decide (e.addr = a) :=
        List.filter_congr fun e he => by simp [stepMemEventsAt_time_eq _ _ _ _ e he]
      simp [hleft]
    · have hleft : (stepMemEventsAt (idx + 1) prev cur 0 p).filter
          (fun e => decide (e.addr = a) && decide (e.time = t)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by
          have := stepMemEventsAt_time_eq _ _ _ _ e he
          simp [show e.time ≠ t by omega]
      rw [hleft, List.nil_append]
      by_cases hgt : idx + 1 < t ∧ t - (idx + 2) < tail.length
      · have hsub : t - (idx + 1) = (t - (idx + 1 + 1)) + 1 := by omega
        rw [dite_eq_left (by simp; omega : idx < t ∧ t - (idx + 1) < (cur :: tail).length),
          dite_eq_left (by omega : idx + 1 < t ∧ t - (idx + 1 + 1) < tail.length)]
        congr 2 <;> simp only [hsub, List.getElem_cons_succ]
      · rw [dite_eq_right (by simp; omega : ¬ (idx < t ∧ t - (idx + 1) < (cur :: tail).length)),
          dite_eq_right (by omega : ¬ (idx + 1 < t ∧ t - (idx + 1 + 1) < tail.length))]

private theorem traceMemEvents_filter_eq {r : ℕ} (p : Program .additive r)
    (snaps : List (TraceSnap r)) (a t : ℕ) :
    (traceMemEvents p snaps).filter (fun e => decide (e.addr = a) && decide (e.time = t)) =
      if h : 0 < t ∧ t < snaps.length then
        (stepMemEventsAt t (snaps[t - 1]'(by omega)) (snaps[t]'h.2) 0 p).filter
          fun e => decide (e.addr = a)
      else [] := by
  cases snaps with
  | nil => simp [traceMemEvents, traceMemEventsAux]
  | cons s0 rest =>
    unfold traceMemEvents
    rw [traceMemEventsAux, traceMemEventsAux_filter_eq]
    rcases t with _ | t
    · simp
    · by_cases hlt : t < rest.length
      · rw [dite_eq_left (by simp; omega : 0 < t + 1 ∧ t + 1 < (s0 :: rest).length),
          dite_eq_left (by omega : 0 < t + 1 ∧ t + 1 - 1 < rest.length)]
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ]
      · rw [dite_eq_right (by simp; omega : ¬ (0 < t + 1 ∧ t + 1 < (s0 :: rest).length)),
          dite_eq_right (by omega : ¬ (0 < t + 1 ∧ t + 1 - 1 < rest.length))]

private theorem traceMemEvents_mem_bounds {r : ℕ} {w : ℕ} {p : Program .additive r}
    {snaps : List (TraceSnap r)} (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (e : MemEvent) (he : e ∈ traceMemEvents p snaps) :
    e.addr < 2 ^ w ∧ 0 < e.time ∧ e.time < snaps.length := by
  have hflt : e ∈ (traceMemEvents p snaps).filter
      (fun x => decide (x.addr = e.addr) && decide (x.time = e.time)) :=
    List.mem_filter.mpr ⟨he, by simp⟩
  rw [traceMemEvents_filter_eq] at hflt
  split_ifs at hflt with h
  · have hmem := (List.mem_filter.mp hflt).1
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.1) with ⟨k, hk⟩
    have hlt : k + 1 < snaps.length := by omega
    have hchk := hsteps k hlt
    have hmem' : e ∈ stepMemEventsAt (k + 1) (snaps[k]'(by omega)) (snaps[k + 1]'hlt) 0 p := by
      have h1 : snaps[e.time - 1]'(by omega) = snaps[k]'(by omega) := by
        congr 1
        omega
      have h2 : snaps[e.time]'h.2 = snaps[k + 1]'hlt := by congr 1
      rw [h1, h2, hk] at hmem
      exact hmem
    exact ⟨stepMemEventsAt_addr_lt hchk e hmem', h.1, h.2⟩
  · simp at hflt

/-- Memory evolution induced by executing store instructions along `snaps`. -/
@[expose] public def snapMem {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) : ℕ → ℕ → ℕ
  | 0 => (Data.init input : Data r).mem
  | k + 1 =>
    match snaps[k]? with
    | none => snapMem p input snaps k
    | some prev =>
      match p[prev.pc]? with
      | some (.op (.store a s)) =>
        Function.update (snapMem p input snaps k) (prev.regs a) (prev.regs s)
      | _ => snapMem p input snaps k

/-- Single-step memory consistency predicate at step `k` and address `a`. -/
@[expose] public def LoadMatchesAt {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) (a k : ℕ) : Prop :=
  match snaps[k]?, snaps[k + 1]? with
  | some prev, some cur =>
    match p[prev.pc]? with
    | some (.op (.load d addrReg)) =>
      prev.regs addrReg = a → cur.regs d = snapMem p input snaps k a
    | _ => True
  | _, _ => True

private theorem addrFold_init_eq (input : List ℕ) (a : ℕ) :
    ((initMemEvents input).filter (fun e => decide (e.addr = a) && decide (e.time = 0))).foldl
        addrFoldNext (true, 0) =
      (true, (Data.init input : Data 0).mem a) := by
  rw [initMemEvents_filter_time_zero]
  by_cases ha0 : a = 0
  · subst ha0
    simp [addrFoldNext]
  · by_cases hlt : a - 1 < input.length
    · simp [ha0, hlt, addrFoldNext, Data.init, List.getD_eq_getElem?_getD]
    · simp [ha0, hlt, Data.init, List.getD_eq_getElem?_getD]

private theorem addrFold_trace_prefix {r : ℕ} (p : Program .additive r) (input : List ℕ)
    (snaps : List (TraceSnap r)) (a : ℕ) : ∀ t ≤ snaps.length - 1,
      let es := (List.range (t + 1)).flatMap fun j =>
        (initMemEvents input ++ traceMemEvents p snaps).filter
          (fun e => decide (e.addr = a) && decide (e.time = j))
      let res := es.foldl addrFoldNext (true, 0)
      res.2 = snapMem p input snaps t a ∧ (res.1 = true ↔ ∀ k < t, LoadMatchesAt p input snaps a k)
  | 0, _ => by
    simp only [Nat.zero_add, List.range_one, List.flatMap_singleton, List.filter_append,
      traceMemEvents_filter_eq, lt_self_iff_false, false_and, ↓reduceDIte, List.append_nil]
    rw [addrFold_init_eq]
    exact ⟨rfl, by simp⟩
  | t + 1, ht => by
    obtain ⟨hval, hok_iff⟩ := addrFold_trace_prefix p input snaps a t (by omega)
    dsimp only
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append]
    have hlt_t : t < snaps.length := by omega
    have hlt_t1 : t + 1 < snaps.length := by omega
    have hflt : (initMemEvents input ++ traceMemEvents p snaps).filter
        (fun e => decide (e.addr = a) && decide (e.time = t + 1)) =
        (stepMemEventsAt (t + 1) (snaps[t]'hlt_t) (snaps[t + 1]'hlt_t1) 0 p).filter
          fun e => decide (e.addr = a) := by
      rw [List.filter_append, initMemEvents_filter_time_pos input a (t + 1) (Nat.succ_pos t),
        List.nil_append, traceMemEvents_filter_eq]
      simp [show 0 < t + 1 ∧ t + 1 < snaps.length by omega]
    rw [hflt, stepMemEventsAt_eq]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have hprev_eq : snaps[t]? = some (snaps[t]'hlt_t) := List.getElem?_eq_getElem hlt_t
    have hcur_eq : snaps[t + 1]? = some (snaps[t + 1]'hlt_t1) := List.getElem?_eq_getElem hlt_t1
    have htriv : ∀ {P : Prop}, (P ↔ ∀ k < t, LoadMatchesAt p input snaps a k) →
        LoadMatchesAt p input snaps a t → (P ↔ ∀ k < t + 1, LoadMatchesAt p input snaps a k) :=
      fun h hm => h.trans ⟨fun hall k hk =>
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hall k) (fun heq => heq ▸ hm),
        fun hall k hk => hall k (by omega)⟩
    cases hp : p[(snaps[t]'hlt_t).pc]? with
    | none =>
      simp only [List.filter_nil, List.foldl_nil, snapMem, hprev_eq, hp]
      exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
    | some ins =>
      cases ins with
      | op o =>
        cases o with
        | load d addrReg =>
          simp only [stepMemEvents_load, snapMem, hprev_eq, hp]
          by_cases ha_eq : (snaps[t]'hlt_t).regs addrReg = a
          · simp only [List.filter_cons, ha_eq, decide_true, ↓reduceIte, List.filter_nil,
              List.foldl_cons, List.foldl_nil, addrFoldNext, Bool.false_eq_true, hval]
            refine ⟨trivial, ?_⟩
            rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
            exact ⟨fun ⟨h1, h2⟩ k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h1 k)
              (fun heq => heq ▸ by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp, h2]),
              fun h => ⟨fun k hk => h k (by omega), by
                have ht' := h t (Nat.lt_succ_self t)
                simp only [LoadMatchesAt, hprev_eq, hcur_eq, hp] at ht'
                exact ht' ha_eq⟩⟩
          · simp only [List.filter_cons, ha_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, List.foldl_nil]
            exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp, ha_eq])⟩
        | store addrReg srcReg =>
          simp only [stepMemEvents_store, snapMem, hprev_eq, hp]
          by_cases ha_eq : (snaps[t]'hlt_t).regs addrReg = a
          · simp only [List.filter_cons, ha_eq, decide_true, ↓reduceIte, List.filter_nil,
              List.foldl_cons, List.foldl_nil, addrFoldNext, Function.update_self]
            exact ⟨trivial, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
          · simp only [List.filter_cons, ha_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
              List.filter_nil, List.foldl_nil, Function.update_of_ne (Ne.symm ha_eq)]
            exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
        | _ =>
          simp only [stepMemEvents_const, stepMemEvents_copy, stepMemEvents_alu, List.filter_nil,
            List.foldl_nil, snapMem, hprev_eq, hp]
          exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩
      | _ =>
        simp only [stepMemEvents_jump, stepMemEvents_branch, stepMemEvents_halt,
          stepMemEvents_rand, List.filter_nil, List.foldl_nil, snapMem, hprev_eq, hp]
        exact ⟨hval, htriv hok_iff (by simp [LoadMatchesAt, hprev_eq, hcur_eq, hp])⟩

private theorem filter_bucket_addr_eq (events : List MemEvent) (bt a : ℕ) :
    ∀ e ∈ (List.range (2 ^ bt)).flatMap
      (fun t => events.filter fun e => decide (e.addr = a) && decide (e.time = t)), e.addr = a := by
  intro e he
  obtain ⟨_, _, he'⟩ := List.mem_flatMap.mp he
  have hm := (List.mem_filter.mp he').2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1

private theorem base_events_bounds {r : ℕ} {w stepBound : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)}
    (hfit : Fits w input.length) (hlen : snaps.length ≤ stepBound)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true) :
    (∀ e ∈ initMemEvents input ++ traceMemEvents p snaps, e.time < 2 ^ Nat.size (stepBound + 1)) ∧
    (∀ e ∈ initMemEvents input ++ traceMemEvents p snaps, e.addr < 2 ^ w) := by
  have hfit0 : Fits w (0 + input.length) := by simpa using hfit
  constructor
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [(memBlockEvents_bounds hfit0 he).1]
      exact Nat.two_pow_pos _
    · obtain ⟨_, _, hlt⟩ := traceMemEvents_mem_bounds hsteps e he
      exact (by omega : e.time < stepBound + 1).trans (Nat.lt_size_self _)
  · intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · exact (memBlockEvents_bounds hfit0 he).2
    · exact (traceMemEvents_mem_bounds hsteps e he).1

/-- Equivalence between `checkMemSorted (sortMemEvents ...)` with optional final-timestamp reads
`extra` and per-address load consistency along `snaps` plus read consistency of `extra`. -/
public theorem mem_check_with_extra_iff {r : ℕ} {w stepBound : ℕ} {p : Program .additive r}
    {input : List ℕ} {snaps : List (TraceSnap r)} {extra : List MemEvent} (hne : snaps ≠ [])
    (hfit_in : Fits w input.length) (hlen : snaps.length ≤ stepBound)
    (hsteps : ∀ k (hk : k + 1 < snaps.length),
      checkInstrAt w (snaps[k]'(by omega)) (snaps[k + 1]'hk) 0 p = true)
    (hextra : ∀ e ∈ extra, e.time = snaps.length ∧ e.addr < 2 ^ w) :
    checkMemSorted (sortMemEvents (Nat.size (stepBound + 1)) w
      (initMemEvents input ++ traceMemEvents p snaps ++ extra)) = true ↔
      ∀ a < 2 ^ w, (∀ k < snaps.length - 1, LoadMatchesAt p input snaps a k) ∧
        ((extra.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length))).foldl
          addrFoldNext (true, snapMem p input snaps (snaps.length - 1) a)).1 = true := by
  set bt := Nat.size (stepBound + 1)
  set events := initMemEvents input ++ traceMemEvents p snaps ++ extra
  obtain ⟨ht_base, ha_base⟩ := base_events_bounds hfit_in hlen hsteps
  have ht_bd : ∀ e ∈ events, e.time < 2 ^ bt := fun e he => by
    rcases List.mem_append.mp he with he | he
    · exact ht_base e he
    · rw [(hextra e he).1]
      exact (by omega : snaps.length < stepBound + 1).trans (Nat.lt_size_self _)
  have ha_bd : ∀ e ∈ events, e.addr < 2 ^ w := fun e he =>
    (List.mem_append.mp he).elim (ha_base e) fun he => (hextra e he).2
  rw [sortMemEvents_eq ht_bd ha_bd,
    checkMemSorted_range_buckets _ _ fun a _ => filter_bucket_addr_eq _ bt a]
  have hpos := List.length_pos_of_ne_nil hne
  have hle_bt : snaps.length + 1 ≤ 2 ^ bt :=
    (by omega : snaps.length + 1 ≤ stepBound + 1).trans (Nat.lt_size_self _).le
  have hex_ne : ∀ a j, j ≠ snaps.length →
      extra.filter (fun e => decide (e.addr = a) && decide (e.time = j)) = [] := fun a j hj =>
    List.filter_eq_nil_iff.mpr fun e he => by simp [(hextra e he).1, Ne.symm hj]
  refine forall₂_congr fun a _ => ?_
  have hsplit : List.range (2 ^ bt) = (List.range (snaps.length - 1 + 1) ++ [snaps.length]) ++
      (List.range (2 ^ bt - (snaps.length + 1))).map (· + (snaps.length + 1)) := by
    conv_lhs =>
      rw [show 2 ^ bt = (snaps.length + 1) + (2 ^ bt - (snaps.length + 1)) by omega,
        List.range_add, List.range_succ]
    exact congrArg₂ (· ++ ·) (congrArg (· ++ [snaps.length]) (congrArg List.range (by omega)))
      (List.map_congr_left fun _ _ => by omega)
  have htail : ((List.range (2 ^ bt - (snaps.length + 1))).map (· + (snaps.length + 1))).flatMap
      (fun j => events.filter (fun e => decide (e.addr = a) && decide (e.time = j))) = [] :=
    List.flatMap_eq_nil_iff.mpr fun j hj => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      rw [List.filter_append, List.filter_append,
        initMemEvents_filter_time_pos input a _ (by omega),
        traceMemEvents_filter_eq, hex_ne a _ (by omega)]
      simp [show ¬ (k + (snaps.length + 1) < snaps.length) by omega]
  have hpref : (List.range (snaps.length - 1 + 1)).flatMap
      (fun j => events.filter (fun e => decide (e.addr = a) && decide (e.time = j))) =
      (List.range (snaps.length - 1 + 1)).flatMap (fun j =>
        (initMemEvents input ++ traceMemEvents p snaps).filter
          (fun e => decide (e.addr = a) && decide (e.time = j))) :=
    List.flatMap_congr fun j hj => by
      have := List.mem_range.mp hj
      rw [List.filter_append, hex_ne a j (by omega), List.append_nil]
  have hout : events.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length)) =
      extra.filter (fun e => decide (e.addr = a) && decide (e.time = snaps.length)) := by
    rw [List.filter_append, List.filter_append, initMemEvents_filter_time_pos input a _ hpos,
      traceMemEvents_filter_eq]
    simp
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
    List.foldl_append, htail, List.foldl_nil, hpref, hout]
  obtain ⟨hval_m, hok_m⟩ := addrFold_trace_prefix p input snaps a (snaps.length - 1) le_rfl
  generalize hpRes : ((List.range (snaps.length - 1 + 1)).flatMap fun j =>
    (initMemEvents input ++ traceMemEvents p snaps).filter
      (fun e => decide (e.addr = a) && decide (e.time = j))).foldl addrFoldNext (true, 0) = pRes
  rcases pRes with ⟨pok, pval⟩
  rw [hpRes] at hval_m hok_m
  dsimp only at hval_m hok_m
  rw [addrFoldNext_ok_iff, hval_m, hok_m]

end Cslib.WordRAM
