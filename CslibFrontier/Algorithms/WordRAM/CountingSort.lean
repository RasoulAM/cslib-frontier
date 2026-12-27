/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RecordOps
public import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Foundations.Data.List.Perm
import Mathlib.Data.List.Pairwise

/-!
# Stable Linear-Time Counting Sort over Fixed-Stride Records

This module implements and verifies a general stable linear-time counting sort over fixed-stride
record arrays in `Memory.Prog` (`countingSortProg`), together with the pure list model
`countingSortPure`.

Given `count` contiguous records of width `stride` starting at `inBase` whose keys at word offset
`keyOff < stride` lie in `[0, numKeys)`, `countingSortProg`:

1. Allocates a zero-initialized count array `cnt` of length `numKeys` via `Memory.allocBlock`.
2. Allocates a dirty output record array `out` of length `stride * count` via
   `Memory.allocBlockDirty`.
3. Counts bucket sizes in `cnt`, computes exclusive prefix offsets via `ArrayOps.prefixSumProg`,
   and scatters each input record to its bucket offset using `Memory.copy`.

## Main definitions

* `countingSortPure`: pure stable bucket-filter model over keys `0 .. numKeys - 1`.
* `CountingSortArgs`, `countingSortArgsWords`: explicit 5-word arguments and encoding.
* `countingSortProg`: 3-pass `Memory.Prog Block` returning the freshly allocated sorted block.

## Main results

* `countingSortPure_perm`, `countingSortPure_pairwise_key`, `countingSortPure_stable`:
  permutation, key monotonicity, and equal-key stability of `countingSortPure`.
* `countingSortProg_spec`: `Memory.FramedTriple` with `S = ∅` (all pre-existing memory preserved),
  exact linear memory cost `2 * (stride * rows.length) + 6 * rows.length + 3 * numKeys + 2`,
  `Memory.WellFormed`, and `HoldsRecords stride out.base (countingSortPure ...)`.
* `realizes_countingSortProg`: `Realizes .exact` certificate with `work = 0`.
* `csortCount_spec`, `realizes_csortCountLoop`: the counting pass by itself.
* `holdsRecords_flatMap_range_iff`: records stored bucket by bucket at prefix offsets.
-/

public section

namespace Cslib.Algorithms.WordRAM

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## Pure model and stability properties -/

/-- Pure reference model of stable counting sort by `keyOf : α → ℕ` over keys `0 .. numKeys - 1`. -/
@[expose] def countingSortPure {α : Type*} (numKeys : ℕ) (keyOf : α → ℕ) (xs : List α) :
    List α :=
  (List.range numKeys).flatMap fun k => xs.filter (fun x => decide (keyOf x = k))

/-- When all keys lie below `numKeys`, `countingSortPure` permutes `xs`. -/
theorem countingSortPure_perm {α : Type*} (numKeys : ℕ) (keyOf : α → ℕ) (xs : List α)
    (hbound : ∀ x ∈ xs, keyOf x < numKeys) :
    (countingSortPure numKeys keyOf xs).Perm xs := by
  exact List.flatMap_filter_key_perm keyOf List.nodup_range
    (fun x hx => List.mem_range.mpr (hbound x hx))

/-- Stability: `countingSortPure` preserves any pairwise relation `R` within equal-key buckets. -/
theorem countingSortPure_stable {α : Type*} (numKeys : ℕ) (keyOf : α → ℕ)
    {R : α → α → Prop} {xs : List α} (hR : xs.Pairwise R) :
    (countingSortPure numKeys keyOf xs).Pairwise
      (fun x y => keyOf x < keyOf y ∨ (keyOf x = keyOf y ∧ R x y)) := by
  rw [countingSortPure, List.pairwise_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem (fun {x y} hx hy hr => ?_) (hR.filter _)
    rw [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Or.inr ⟨hx.2.trans hy.2.symm, hr⟩
  · refine List.Pairwise.imp (fun {k₁ k₂} hk x hx y hy => ?_) List.pairwise_lt_range
    rw [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Or.inl (by omega)

/-- `countingSortPure` produces elements ordered monotonically by `keyOf`. -/
theorem countingSortPure_pairwise_key {α : Type*} (numKeys : ℕ) (keyOf : α → ℕ)
    (xs : List α) :
    (countingSortPure numKeys keyOf xs).Pairwise (fun x y => keyOf x ≤ keyOf y) := by
  refine List.Pairwise.imp ?_ (countingSortPure_stable numKeys keyOf (R := fun _ _ => True)
    (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial))
  rintro x y (h | ⟨h, _⟩) <;> omega

/-! ## Arguments and `Memory.Prog` implementation -/

/-- Input parameters for stable linear-time counting sort over fixed-stride records. -/
structure CountingSortArgs where
  /-- Exclusive upper bound on record keys (`0 ≤ key < numKeys`). -/
  numKeys : ℕ
  /-- Number of records in the input array. -/
  count : ℕ
  /-- Number of machine words per record (`keyOff < stride`). -/
  stride : ℕ
  /-- Zero-based word offset of the sort key inside each record. -/
  keyOff : ℕ
  /-- Base address of the contiguous input record array. -/
  inBase : ℕ

/-- Explicit 5-word encoding of `CountingSortArgs`. -/
word_enc_structure countingSortArgsWords : CountingSortArgs where
  numKeys : wordWords,
  count : wordWords,
  stride : wordWords,
  keyOff : wordWords,
  inBase : wordWords

/-- Count record `i` in the cell of its key. -/
def csortCountBody (p : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((inBase, stride, keyOff, cntBase), i) := p
  let k ← Memory.read (inBase + stride * i + keyOff)
  let c ← Memory.read (cntBase + k)
  Memory.write (cntBase + k) (c + 1)

/-- Uniform `Realizes .exact` certificate for the counting pass. -/
theorem realizes_csortCountLoop :
    Realizes .exact (fun (env, n) => forRangeProg csortCountBody env n)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun _ _ _ => True)
    (by
      unfold csortCountBody
      realize with hv
      all_goals
        rcases d with ⟨⟨_, _, _, _⟩, _⟩
        rcases hv with ⟨h1, h2, ⟨h3, h4⟩, _⟩
        dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.valid] at h1 h2 h3
        fits [hmem.frontier_fits])
    (fun ⟨⟨_, _, _, _⟩, _⟩ _ => by
      rw [csortCountBody, memoryCost_bind']; exact Nat.le_add_right 1 _)
    fun _ _ _ _ _ _ _ _ _ => trivial

private def csortScatterBody (p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((inBase, stride, keyOff, cntBase, outBase), i) := p
  let k ← Memory.read (inBase + stride * i + keyOff)
  let pos ← Memory.read (cntBase + k)
  Memory.write (cntBase + k) (pos + 1)
  Memory.copy (inBase + stride * i) (outBase + stride * pos) stride

private def csortScatterBodySafe (w : ℕ) (p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)
    (s : Memory.State) : Prop :=
  let ((inBase, stride, keyOff, cntBase, outBase), i) := p
  let k := s.mem (inBase + stride * i + keyOff)
  let pos := s.mem (cntBase + k)
  inBase + stride * i + stride ≤ s.frontier ∧
  keyOff < stride ∧
  cntBase + k < s.frontier ∧
  Fits w (pos + 1) ∧
  outBase + stride * pos + stride ≤ s.frontier

private theorem realizes_csortScatterLoop :
    Realizes .exact (fun (env, n) => forRangeProg csortScatterBody env n)
      WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe csortScatterBody csortScatterBodySafe w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg
    (by
      unfold csortScatterBody
      realize [realizes_copy]
      all_goals
        rcases d with ⟨⟨_, _, _, _, _⟩, _⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        first | fits [hmem.frontier_fits] | omega)
    fun ⟨⟨_, _, _, _, _⟩, _⟩ _ => by
      rw [csortScatterBody, memoryCost_bind']; exact Nat.le_add_right 1 _

/-- Sort `a.count` contiguous fixed-stride records at `a.inBase` (each of width `a.stride`, with
sort key `< a.numKeys` at word offset `a.keyOff`) stably into a freshly allocated block using
three linear passes: histogram count, `ArrayOps.prefixSumProg`, and `Memory.copy` scatter. -/
def countingSortProg (a : CountingSortArgs) : Memory.Prog Block := do
  let cnt ← Memory.allocBlock a.numKeys
  let out ← Memory.allocBlockDirty (a.stride * a.count)
  forRangeProg csortCountBody (a.inBase, a.stride, a.keyOff, cnt.base) a.count
  let _ ← prefixSumProg cnt.base a.numKeys
  forRangeProg csortScatterBody (a.inBase, a.stride, a.keyOff, cnt.base, out.base) a.count
  pure out

/-! ## Multi-pass verification -/

/-- Scanning one more record appends it to the bucket of its own key and to no other. -/
private theorem filter_take_succ {α : Type*} (keyOf : α → ℕ) {rows : List α} {k : ℕ}
    (hk : k < rows.length) (v : ℕ) :
    (rows.take (k + 1)).filter (fun r => decide (keyOf r = v)) =
      (rows.take k).filter (fun r => decide (keyOf r = v)) ++
        if keyOf rows[k] = v then [rows[k]] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
  by_cases h : keyOf rows[k] = v <;> simp [h]

/-- The counting pass: from zeros, the cell of each key ends as the number of records with it. -/
theorem csortCount_spec {w numKeys stride keyOff inBase cntBase : ℕ}
    {rows : List (Fin stride → ℕ)} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hin₀ : inBase + stride * rows.length ≤ s₀.frontier)
    (hcnt₀ : cntBase + numKeys ≤ s₀.frontier)
    (hdisj : inBase + stride * rows.length ≤ cntBase)
    (hxs₀ : HoldsRecords stride inBase rows s₀.mem)
    (hzero₀ : ∀ v < numKeys, s₀.mem (cntBase + v) = 0)
    (hkey : keyOff < stride)
    (hbound : ∀ r ∈ rows, r ⟨keyOff, hkey⟩ < numKeys)
    (hfit_cnt : Fits w rows.length) :
    let keyOf : (Fin stride → ℕ) → ℕ := fun r => r ⟨keyOff, hkey⟩
    let prog := forRangeProg csortCountBody (inBase, stride, keyOff, cntBase) rows.length
    Memory.FramedTriple w s₀ prog (3 * rows.length) (Set.Ico cntBase (cntBase + numKeys))
      fun _ s₁ =>
        s₁.frontier = s₀.frontier ∧
        Memory.WellFormed w s₁ ∧
        ∀ v < numKeys, s₁.mem (cntBase + v) =
          (rows.filter fun r => decide (keyOf r = v)).length := by
  intro keyOf
  let bucket (k v : ℕ) := (rows.take k).filter fun r => decide (keyOf r = v)
  refine forRangeProg_framed_triple (fun k t => t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ ∀ v < numKeys, t.mem (cntBase + v) = (bucket k v).length)
    ⟨rfl, hwf₀, fun v hv => by simpa [bucket] using hzero₀ v hv⟩
    (fun k hk t ⟨htfr, hwt, hcnt⟩ hmod => ?_)
    fun t ⟨htfr, hwt, hcnt⟩ _ => ⟨htfr, hwt, fun v hv => by
      simpa only [bucket, List.take_of_length_le le_rfl] using hcnt v hv⟩
  have hrow : stride * k + stride ≤ stride * rows.length := by stride_omega
  have hkey_read : t.mem (inBase + stride * k + keyOff) = keyOf rows[k] :=
    (hmod.mem_eq_of_not_mem (by omega) (by region_omega)).trans (hxs₀ k hk ⟨keyOff, hkey⟩)
  have hkv : keyOf rows[k] < numKeys := hbound _ (List.getElem_mem hk)
  have hfit_next : Fits w (t.mem (cntBase + t.mem (inBase + stride * k + keyOff)) + 1) := by
    have hle : (bucket (k + 1) (keyOf rows[k])).length ≤ rows.length :=
      (List.length_filter_le _ _).trans (List.length_take_le' _ _)
    simp only [bucket, filter_take_succ keyOf hk, ↓reduceIte, List.length_append,
      List.length_singleton] at hle
    rw [hkey_read, hcnt _ hkv]
    dsimp only [bucket]
    fits
  dsimp only [csortCountBody]
  framed_triple
  refine ⟨htfr, hwt.step (o := .write _ _) ⟨by omega, hfit_next⟩, fun v hv => ?_⟩
  rw [hkey_read]
  simp only [bucket, filter_take_succ keyOf hk, List.length_append]
  by_cases h : keyOf rows[k] = v <;> simp [bucket, h, Ne.symm, hcnt v hv]

/-- The concatenation of the record lists `f v` for `v < n` is stored at `base` exactly when each
`f v` is stored at its prefix offset `base + stride * ∑ u < v, (f u).length`. -/
theorem holdsRecords_flatMap_range_iff {stride base : ℕ} {mem : ℕ → ℕ}
    (f : ℕ → List (Fin stride → ℕ)) : ∀ n, HoldsRecords stride base ((List.range n).flatMap f) mem ↔
      ∀ v < n, HoldsRecords stride (base + stride * ∑ u ∈ Finset.range v, (f u).length) (f v) mem
  | 0 => iff_of_true (HoldsRecords.nil _ _ _) fun _ hv => absurd hv (Nat.not_lt_zero _)
  | n + 1 => by
    have hlen : ((List.range n).flatMap f).length = ∑ u ∈ Finset.range n, (f u).length := by
      induction n <;> simp [List.range_succ, Finset.sum_range_succ, *]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, HoldsRecords.append_iff,
      hlen, holdsRecords_flatMap_range_iff f n, Nat.forall_lt_succ_right]

private theorem countingSort_pass3 {w numKeys stride keyOff inBase cntBase outBase : ℕ}
    {rows : List (Fin stride → ℕ)} {s₂ : Memory.State}
    (hwf₂ : Memory.WellFormed w s₂)
    (hxs₂ : HoldsRecords stride inBase rows s₂.mem)
    (hin_lt : inBase + stride * rows.length ≤ cntBase)
    (hcnt_lt : cntBase + numKeys ≤ outBase)
    (hout_lt : outBase + stride * rows.length ≤ s₂.frontier)
    (hkey : keyOff < stride)
    (hbound : ∀ r ∈ rows, r ⟨keyOff, hkey⟩ < numKeys)
    (hcnt₂ : ∀ v < numKeys, s₂.mem (cntBase + v) =
      ∑ u ∈ Finset.range v, (rows.filter fun r => decide (r ⟨keyOff, hkey⟩ = u)).length)
    (hfit_cnt : Fits w rows.length) :
    let keyOf : (Fin stride → ℕ) → ℕ := fun r => r ⟨keyOff, hkey⟩
    let prog := forRangeProg csortScatterBody (inBase, stride, keyOff, cntBase, outBase) rows.length
    forRangeSafe csortScatterBody csortScatterBodySafe w
      (inBase, stride, keyOff, cntBase, outBase) rows.length s₂ ∧
    Memory.FramedTriple w s₂ prog ((2 * stride + 3) * rows.length)
      (Set.Ico cntBase (outBase + stride * rows.length))
      fun _ s₃ =>
        s₃.frontier = s₂.frontier ∧
        Memory.WellFormed w s₃ ∧
        HoldsRecords stride outBase (countingSortPure numKeys keyOf rows) s₃.mem := by
  intro keyOf
  let S₃ : Set ℕ := Set.Ico cntBase (outBase + stride * rows.length)
  -- `bucket i v`: the records of key `v` among the first `i`, placed at `bucketOff v` onwards.
  let bucket (i v : ℕ) := (rows.take i).filter fun r => decide (keyOf r = v)
  let bucketOff (v : ℕ) : ℕ :=
    ∑ u ∈ Finset.range v, (rows.filter fun r => decide (keyOf r = u)).length
  have hlen_le (i v : ℕ) : (bucket i v).length ≤ (bucket rows.length v).length := by
    simpa only [bucket, List.take_of_length_le le_rfl] using
      ((List.take_sublist i rows).filter _).length_le
  have hgap {u v : ℕ} (huv : u < v) :
      bucketOff u + (bucket rows.length u).length ≤ bucketOff v := by
    simpa only [bucket, List.take_of_length_le le_rfl, Finset.sum_range_succ] using
      Finset.sum_le_sum_of_subset (f := fun u => (rows.filter fun r => decide (keyOf r = u)).length)
        (Finset.range_mono (show u + 1 ≤ v from huv))
  have hbo_full : bucketOff numKeys = rows.length :=
    ForMathlib.List.sum_filter_eq_length keyOf (.range numKeys) rows fun r hr =>
        Finset.mem_range.mpr (hbound r hr)
  refine forRangeProg_framed (fun i t => t.frontier = s₂.frontier ∧
      Memory.WellFormed w t ∧ ∀ v < numKeys,
        t.mem (cntBase + v) = bucketOff v + (bucket i v).length ∧
        HoldsRecords stride (outBase + stride * bucketOff v) (bucket i v) t.mem)
    ⟨rfl, hwf₂, fun v hv => ⟨by simpa [bucket] using hcnt₂ v hv, by
      simpa only [bucket, List.take_zero, List.filter_nil] using HoldsRecords.nil _ _ _⟩⟩
    (fun i hi t ⟨htfr, hwt, hinv⟩ hmod => ?_)
    fun t ⟨htfr, hwt, hinv⟩ _ => ⟨htfr, hwt, (holdsRecords_flatMap_range_iff _ _).mpr fun v hv => by
      simpa only [bucket, List.take_of_length_le le_rfl] using (hinv v hv).2⟩
  have htri : HoldsRecords stride inBase rows t.mem :=
    hxs₂.congr fun x _ hx => hmod.mem_eq_of_not_mem (by omega) (by region_omega)
  have hkey_read : t.mem (inBase + stride * i + keyOff) = keyOf rows[i] := htri i hi ⟨keyOff, hkey⟩
  set kv := keyOf rows[i]
  have hkv : kv < numKeys := hbound _ (List.getElem_mem hi)
  have hbucket (v : ℕ) : bucket (i + 1) v = bucket i v ++ if kv = v then [rows[i]] else [] :=
    filter_take_succ keyOf hi v
  obtain ⟨hpos, hplaced⟩ := hinv kv hkv
  set pos := t.mem (cntBase + kv) with hpos_def
  have hlen_lt : (bucket i kv).length < (bucket rows.length kv).length := by
    have := hlen_le (i + 1) kv
    simp only [hbucket, ↓reduceIte, List.length_append, List.length_singleton] at this
    omega
  have hpos_lt : pos < rows.length := by have := hgap hkv; omega
  have hin_slot : stride * i + stride ≤ stride * rows.length := by stride_omega
  have hout_slot : stride * pos + stride ≤ stride * rows.length := by stride_omega
  let mid : ℕ → ℕ := Function.update t.mem (cntBase + kv) (pos + 1)
  have hmid_wf : Memory.WellFormed w ⟨mid, t.frontier⟩ :=
    hwt.step (o := .write (cntBase + kv) (pos + 1)) ⟨by omega, by fits⟩
  have hcp := Memory.FramedTriple.copy (w := w) (s := ⟨mid, t.frontier⟩)
    (src := inBase + stride * i) (dst := outBase + stride * pos) (n := stride)
    (Or.inl (by omega)) (by dsimp only; omega) (by dsimp only; omega)
    (fun _ _ => hmid_wf.mem_fits _)
    (Q := fun r t' => r = () ∧ t' =
      ⟨ArrayCopy.copyPrefix mid (inBase + stride * i) (outBase + stride * pos) stride,
        t.frontier⟩) ⟨rfl, rfl⟩
  have hstep : Memory.FramedTriple w t
      (csortScatterBody ((inBase, stride, keyOff, cntBase, outBase), i))
      (2 * stride + 3) S₃ fun () t' =>
        t' = ⟨ArrayCopy.copyPrefix mid (inBase + stride * i) (outBase + stride * pos) stride,
          t.frontier⟩ := by
    dsimp only [csortScatterBody]
    framed_triple [hkey_read, ← hpos_def]
  refine ⟨?_, (hstep.wellFormed hwt).mono le_rfl fun () t' ⟨ht', hwt'⟩ => ?_⟩
  · dsimp only [csortScatterBodySafe]
    rw [hkey_read, ← hpos_def]
    exact ⟨by omega, hkey, by omega, by fits, by omega⟩
  subst ht'
  -- The step changes the count of `kv` and the output slot `pos`, and nothing else.
  have hfar (x : ℕ) (hx : x < outBase + stride * pos ∨ outBase + stride * pos + stride ≤ x)
      (hne : x ≠ cntBase + kv) :
      ArrayCopy.copyPrefix mid (inBase + stride * i) (outBase + stride * pos) stride x =
        t.mem x := by
    rw [ArrayCopy.copyPrefix_outside (by omega)]
    exact Function.update_of_ne hne _ _
  refine ⟨htfr, hwt', fun v hv => ?_⟩
  obtain ⟨hcv, hrecv⟩ := hinv v hv
  rw [hbucket v]
  rcases eq_or_ne v kv with rfl | hvk
  · simp only [↓reduceIte, List.length_append, List.length_singleton]
    have hmul : stride * pos = stride * bucketOff kv + stride * (bucket i kv).length := by
      rw [hpos, Nat.mul_add]
    refine ⟨?_, HoldsRecords.append_iff.2 ⟨hplaced.congr fun x _ _ => hfar x (by omega) (by omega),
      HoldsRecords.singleton fun j => ?_⟩⟩
    · rw [ArrayCopy.copyPrefix_outside (by omega)]
      exact (Function.update_self ..).trans (by omega)
    · rw [show outBase + stride * bucketOff kv + stride * (bucket i kv).length + j.val =
        outBase + stride * pos + j.val by omega, ArrayCopy.copyPrefix_read j.isLt]
      exact (Function.update_of_ne (by omega) _ _).trans (htri i hi j)
  · simp only [hvk.symm, ↓reduceIte, List.append_nil]
    refine ⟨by rw [hfar _ (by omega) (by omega), hcv], hrecv.congr fun x _ _ => ?_⟩
    refine hfar x ?_ (by omega)
    rcases Nat.lt_or_gt_of_ne hvk with hlt | hlt
    · have := Nat.mul_le_mul_left stride (show bucketOff v + (bucket i v).length ≤ pos by
        have := hlen_le i v; have := hgap hlt; omega)
      rw [Nat.mul_add] at this; omega
    · have := Nat.mul_le_mul_left stride (show pos + 1 ≤ bucketOff v by
        have := hgap hlt; omega)
      rw [Nat.mul_succ] at this; omega

private theorem countingSort_pipeline {w numKeys stride keyOff inBase : ℕ}
    {rows : List (Fin stride → ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hxs : HoldsRecords stride inBase rows s.mem)
    (hin : inBase + stride * rows.length ≤ s.frontier)
    (hkey : keyOff < stride)
    (hbound : ∀ r ∈ rows, r ⟨keyOff, hkey⟩ < numKeys)
    (hfit : Fits w (s.frontier + numKeys + stride * rows.length)) :
    let keyOf : (Fin stride → ℕ) → ℕ := fun r => r ⟨keyOff, hkey⟩
    let cntBase := s.frontier
    let outBase := cntBase + numKeys
    let fEnd := outBase + stride * rows.length
    let s₀ : Memory.State := ⟨clear s.mem cntBase numKeys, fEnd⟩
    let s₁ := (Memory.spec 0).clientState s₀
      (forRangeProg csortCountBody (inBase, stride, keyOff, cntBase) rows.length)
    let s₂ := (Memory.spec 0).clientState s₁ (prefixSumProg cntBase numKeys)
    cntBase + numKeys ≤ s₁.frontier ∧
    Fits w (∑ i ∈ Finset.range numKeys, s₁.mem (cntBase + i)) ∧
    forRangeSafe csortScatterBody csortScatterBodySafe w
      (inBase, stride, keyOff, cntBase, outBase) rows.length s₂ ∧
    Memory.FramedTriple w s (countingSortProg ⟨numKeys, rows.length, stride, keyOff, inBase⟩)
      (2 * (stride * rows.length) + 6 * rows.length + 3 * numKeys + 2)
      ∅
      fun out s' =>
        out = ⟨s.frontier + numKeys, stride * rows.length⟩ ∧
        out.Allocated s' ∧
        s'.frontier = s.frontier + numKeys + stride * rows.length ∧
        Memory.WellFormed w s' ∧
        HoldsRecords stride out.base (countingSortPure numKeys keyOf rows) s'.mem := by
  intro keyOf cntBase outBase fEnd s₀ s₁ s₂
  have hfit_cnt : Fits w rows.length := by fits
  have hwf₀ : Memory.WellFormed w s₀ :=
    (hwf.step (o := .alloc numKeys) (show Fits w _ by fits)).step
      (o := .allocDirty (stride * rows.length)) hfit
  have hxs₀ : HoldsRecords stride inBase rows s₀.mem :=
    hxs.congr fun x _ hhi =>
      clear_of_not_owns (fun howns => by simp only [Block.Owns, cntBase] at howns; omega)
  have hzero₀ : ∀ v < numKeys, s₀.mem (cntBase + v) = 0 :=
    fun v hv => clear_of_owns (Block.owns_add (b := ⟨cntBase, numKeys⟩) hv)
  have hft₁ := csortCount_spec hwf₀ (by region_omega) (by region_omega) hin hxs₀
    hzero₀ hkey hbound hfit_cnt
  obtain ⟨-, -, hmod₁, hs₁_fr, hwf₁, hcnt₁⟩ := framedTriple_iff_realization.mp hft₁
  have hfit_sum : Fits w (∑ v ∈ Finset.range numKeys, s₁.mem (cntBase + v)) := by
    rwa [Finset.sum_congr rfl fun v hv => hcnt₁ v (Finset.mem_range.mp hv),
      ForMathlib.List.sum_filter_eq_length keyOf (.range numKeys) rows fun r hr =>
        Finset.mem_range.mpr (hbound r hr)]
  have hft₂ := prefixSumProg_spec hwf₁ (by fits) (by region_omega) hfit_sum
  obtain ⟨-, -, hmod₂, -, hs₂_fr, hwf₂, hcnt₂⟩ := framedTriple_iff_realization.mp hft₂
  have hxs₂ : HoldsRecords stride inBase rows s₂.mem :=
    hxs₀.congr fun x _ hhi => (hmod₂.mem_eq_of_not_mem (by region_omega) (by region_omega)).trans
      (hmod₁.mem_eq_of_not_mem (by region_omega) (by region_omega))
  obtain ⟨hsafe₃, hft₃⟩ := countingSort_pass3 hwf₂ hxs₂ hin le_rfl
    (by rw [hs₂_fr, hs₁_fr]) hkey hbound
    (fun v hv => (hcnt₂ v hv).trans
      (Finset.sum_congr rfl fun u hu => hcnt₁ u (lt_trans (Finset.mem_range.mp hu) hv)))
    hfit_cnt
  refine ⟨by region_omega, hfit_sum, hsafe₃,
    Memory.FramedTriple.frame_empty_of_ge_frontier (S := Set.Ico cntBase fEnd) ?_ fun _ ha => ha.1⟩
  obtain ⟨-, -, -, hs₃_fr, hwf₃, hrows₃⟩ := framedTriple_iff_realization.mp hft₃
  rw [hs₂_fr, hs₁_fr] at hs₃_fr
  have hft₃' := hft₃.mono (c' := 2 * (stride * rows.length) + 3 * rows.length)
    (by rw [Nat.add_mul, Nat.mul_assoc]) fun _ _ h => h
  dsimp only [countingSortProg]
  framed_triple
  exact ⟨rfl, hs₃_fr.ge, hs₃_fr, hwf₃, hrows₃⟩

/-- Framed specification for `countingSortProg`: stably sorts `rows` by key field `keyOff`
into a freshly allocated block `out = ⟨s.frontier + numKeys, stride * rows.length⟩`, preserves all
cells below `s.frontier` (`S = ∅`), preserves `WellFormed`, and costs at most
`2 * (stride * rows.length) + 6 * rows.length + 3 * numKeys + 2`. -/
theorem countingSortProg_spec {w numKeys stride keyOff inBase : ℕ}
    {rows : List (Fin stride → ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hxs : HoldsRecords stride inBase rows s.mem)
    (hin : inBase + stride * rows.length ≤ s.frontier)
    (hkey : keyOff < stride)
    (hbound : ∀ r ∈ rows, r ⟨keyOff, hkey⟩ < numKeys)
    (hfit : Fits w (s.frontier + numKeys + stride * rows.length)) :
    Memory.FramedTriple w s
      (countingSortProg ⟨numKeys, rows.length, stride, keyOff, inBase⟩)
      (2 * (stride * rows.length) + 6 * rows.length + 3 * numKeys + 2)
      ∅
      fun out s' =>
        out = ⟨s.frontier + numKeys, stride * rows.length⟩ ∧
        out.Allocated s' ∧
        s'.frontier = s.frontier + numKeys + stride * rows.length ∧
        Memory.WellFormed w s' ∧
        HoldsRecords stride out.base
          (countingSortPure numKeys (fun r => r ⟨keyOff, hkey⟩) rows) s'.mem :=
  (countingSort_pipeline hwf hxs hin hkey hbound hfit).2.2.2

/-- Uniform `Realizes .exact` certificate for `countingSortProg` with `work = 0`. -/
theorem realizes_countingSortProg :
    Realizes .exact countingSortProg countingSortArgsWords WordEncoding.encode
      (fun w a s =>
        a.keyOff < a.stride ∧
        a.inBase + a.stride * a.count ≤ s.frontier ∧
        Fits w (s.frontier + a.numKeys + a.stride * a.count) ∧
        ∀ i < a.count, s.mem (a.inBase + a.stride * i + a.keyOff) < a.numKeys)
      (fun _ _ => 0) := by
  unfold countingSortProg
  realize [realizes_allocBlock, realizes_allocBlockDirty, realizes_csortCountLoop,
    realizes_prefixSumProg, realizes_csortScatterLoop]
  all_goals
    obtain ⟨hkey, hin, hfit, hbound_idx⟩ := h
    let rows : List (Fin d.stride → ℕ) :=
      List.ofFn fun i : Fin d.count => fun j : Fin d.stride =>
        s.mem (d.inBase + d.stride * i.val + j.val)
    have hlen : rows.length = d.count := List.length_ofFn
    have hxs : HoldsRecords d.stride d.inBase rows s.mem := by
      intro i hi j
      simp [rows]
    have hbound : ∀ r ∈ rows, r ⟨d.keyOff, hkey⟩ < d.numKeys := by
      intro r hr
      rw [List.mem_ofFn] at hr
      obtain ⟨i, rfl⟩ := hr
      exact hbound_idx i.val i.isLt
    obtain ⟨hcnt_fr, hfit_sum, hsafe₃, _⟩ :=
      countingSort_pipeline hmem hxs (by simpa [hlen] using hin) hkey hbound
        (by simpa [hlen] using hfit)
    have hres_cnt : ((Memory.spec 0).clientResult s (Memory.allocBlock d.numKeys)).base =
        s.frontier := rfl
    have hst_cnt : (Memory.spec 0).clientState s (Memory.allocBlock d.numKeys) =
        ⟨clear s.mem s.frontier d.numKeys, s.frontier + d.numKeys⟩ := rfl
    simp only [hres_cnt, hst_cnt, ← hlen] at *
    first | trivial | fits

end Cslib.Algorithms.WordRAM
