/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Succinct.RelocOp
public import Mathlib.Data.Finset.Card

/-!
# Pure Two-Phase Relocation Bytecode Compiler

This module defines a pure, Word-RAM-independent 2-phase compiler (`emitRelocPure`) mapping
arbitrary partial functions `target : ℕ → ℕ` on `[0, n')` (encoding `none ↦ 0`,
`some src ↦ src + 1` with `target dst ≤ n'`) into at most `2 * n'` micro-instructions decoded by
`Cslib.DataStructure.Succinct.evalRelocOps` (`op = 0`: copy `src → dst`; `op = 1`: load
`reg := slots[src]`; `op = 2`: store `slots[dst] := reg`), with zero dependencies on Word-RAM,
`Bitstream`, `DynamicMatching`, or leaf minimap structures beyond
`CslibFrontier.DataStructure.Succinct.RelocOp`. It is original formalization infrastructure toward
`#5349` ([LiLiangYuZhou2024]).

The compiler executes two bounded phases of `n'` steps each:

1. **Phase 1 (DAG path peeling):** Repeatedly locates an active `dst < n'` with in-degree `0` in
   `target`, emits `op = 0` (`src → dst`), and clears `target[dst] := 0`.
2. **Phase 2 (Cycle decomposition via temporary register):** Traces each remaining active cycle
   starting at `start`, emitting `op = 1` (`load start`), `op = 0` along the cycle, and `op = 2`
   (`store cur`) upon returning to `start`.

## Main definitions

* `Cslib.DataStructure.Succinct.emitRelocPure`: pure 2-phase relocation compiler.

## Main results

* `Cslib.DataStructure.Succinct.emitRelocPure_len_le_card`,
  `Cslib.DataStructure.Succinct.emitRelocPure_len_le`: instruction-count bounds (`≤ 2 * #active`
  and `≤ 2 * n'`).
* `Cslib.DataStructure.Succinct.emitRelocPure_spec`,
  `Cslib.DataStructure.Succinct.emitRelocPure_spec_zero`,
  `Cslib.DataStructure.Succinct.emitRelocPure_frame`: functional correctness on active, inactive,
  and out-of-range coordinates.
* `Cslib.DataStructure.Succinct.emitRelocPure_code_lt`: uniform instruction bound `< 4 * n' * n'`.

## Implementation notes

Pure step functions and invariant/specification helpers exposed for downstream Word-RAM realization
(`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocCompile`):
`hasRefStepPure`, `hasRefStepPure_inv`, `hasRefPure`, `findLeafDstStepPure`,
`findLeafDstStepPure_inv`, `findLeafDstPure_spec`, `relocPhase1StepPure`, `findFirstNzStepPure`,
`findFirstNzStepPure_inv`, `findFirstNzPure_spec`, `traceCycleStepPure`, `relocPhase2StepPure`,
`activeRelocSet`, `activeRelocSet_card_le`, `activeRelocSet_card_pos`, `RelocInv`,
`relocInv_init`, `relocPhase1StepPure_inv`, `relocPhase1_all_ref`, `CycleInv`, `cycleInv_init`,
`traceCycleStepPure_inv`, `relocPhase2StepPure_inv`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct

open Finset

/-- Pure single-step scan testing whether `arr st.1 = 1 + dst` while preserving `st.2`. -/
@[expose] def hasRefStepPure (arr : ℕ → ℕ) (dst : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  (st.1 + 1, if arr st.1 = 1 + dst then 1 else st.2)

/-- Step invariant for `k` iterations of `hasRefStepPure arr dst` from `(0, 0)`. -/
theorem hasRefStepPure_inv (arr : ℕ → ℕ) (dst : ℕ) :
    ∀ k : ℕ,
      let out := (hasRefStepPure arr dst)^[k] (0, 0)
      out.1 = k ∧ (out.2 = 0 ∨ out.2 = 1) ∧ (out.2 = 0 ↔ ∀ j < k, arr j ≠ 1 + dst)
  | 0 => ⟨rfl, Or.inl rfl,
      ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hk01, hkiff⟩ := hasRefStepPure_inv arr dst k
    dsimp only [hasRefStepPure]
    rw [hk1, Nat.forall_lt_succ_right]
    by_cases hk : arr k = 1 + dst
    · rw [ite_eq_left hk]
      exact ⟨rfl, Or.inr rfl, ⟨fun h => absurd h Nat.one_ne_zero, fun h => False.elim (h.2 hk)⟩⟩
    · rw [ite_eq_right hk]
      exact ⟨rfl, hk01, hkiff.trans
        ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩⟩

/-- Pure bounded scan returning `0` iff no `j < n'` satisfies `arr j = 1 + dst`. -/
@[expose] def hasRefPure (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) : ℕ :=
  ((hasRefStepPure arr dst)^[n'] (0, 0)).2

private theorem hasRefPure_spec (n' : ℕ) (arr : ℕ → ℕ) (dst : ℕ) :
    hasRefPure n' arr dst = 0 ↔ ∀ j < n', arr j ≠ 1 + dst :=
  (hasRefStepPure_inv arr dst n').2.2

/-- Pure scan step locating an active coordinate `dst` with no incoming edge `1 + dst`. -/
@[expose] def findLeafDstStepPure (n' : ℕ) (arr : ℕ → ℕ)
    (st : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (dst, found, bestDst, bestSrc) := st
  if found = 1 then (dst + 1, 1, bestDst, bestSrc)
  else if arr dst = 0 then (dst + 1, 0, bestDst, bestSrc)
  else if hasRefPure n' arr dst = 0 then (dst + 1, 1, dst, arr dst - 1)
  else (dst + 1, 0, bestDst, bestSrc)

/-- Step invariant for `k` iterations of `findLeafDstStepPure n' arr` from `(0, 0, 0, 0)`. -/
theorem findLeafDstStepPure_inv (n' : ℕ) (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let (dst, found, bestDst, bestSrc) := (findLeafDstStepPure n' arr)^[k] (0, 0, 0, 0)
      dst = k ∧
      ((found = 0 ∧ ∀ j < k, arr j ≠ 0 → ∃ d < n', arr d = 1 + j) ∨
       (found = 1 ∧ bestDst < k ∧ arr bestDst = 1 + bestSrc ∧
         ∀ d < n', arr d ≠ 1 + bestDst))
  | 0 => ⟨rfl, Or.inl ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findLeafDstStepPure_inv n' arr k
    dsimp only [findLeafDstStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, hprev⟩ | ⟨hf1, hbd, harr_bd, hno_bd⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hz : arr k = 0
      · rw [ite_eq_left hz]
        exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨hprev, fun hnz => absurd hz hnz⟩⟩⟩
      · rw [ite_eq_right hz]
        by_cases href : hasRefPure n' arr k = 0
        · rw [ite_eq_left href]
          dsimp only
          exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, by omega,
            (hasRefPure_spec n' arr k).mp href⟩⟩
        · rw [ite_eq_right href]
          have hex : ∃ d < n', arr d = 1 + k := by_contra fun hall =>
            href ((hasRefPure_spec n' arr k).mpr fun d hd h => hall ⟨d, hd, h⟩)
          exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨hprev, fun _ => hex⟩⟩⟩
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hbd, harr_bd, hno_bd⟩⟩

/-- Postcondition of `n'` iterations of `findLeafDstStepPure n' arr`. -/
theorem findLeafDstPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let (found, bestDst, bestSrc) := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2
    (found = 0 ∧ ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) ∨
    (found = 1 ∧ bestDst < n' ∧ arr bestDst = 1 + bestSrc ∧ ∀ d < n', arr d ≠ 1 + bestDst) :=
  (findLeafDstStepPure_inv n' arr n').2

/-- One Phase 1 leaf-peeling step emitting a direct move `encodeRelocOp n' 0 src dst`. -/
@[expose] def relocPhase1StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, dst, src) := (findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)
  if found = 1 then
    (Function.update arr dst 0, numOps + 1,
      Function.update code numOps (encodeRelocOp n' 0 src dst))
  else
    st

/-- Pure scan step locating the first active slot `b` with `arr b ≠ 0`. -/
@[expose] def findFirstNzStepPure (arr : ℕ → ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (b, found, bestB) := st
  if found = 1 then (b + 1, 1, bestB)
  else if arr b = 0 then (b + 1, 0, bestB)
  else (b + 1, 1, b)

/-- Step invariant for `k` iterations of `findFirstNzStepPure arr` from `(0, 0, 0)`. -/
theorem findFirstNzStepPure_inv (arr : ℕ → ℕ) :
    ∀ k : ℕ,
      let (b, found, bestB) := (findFirstNzStepPure arr)^[k] (0, 0, 0)
      b = k ∧
      ((found = 0 ∧ ∀ j < k, arr j = 0) ∨ (found = 1 ∧ bestB < k ∧ arr bestB ≠ 0))
  | 0 => ⟨rfl, Or.inl ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hk1, hinv⟩ := findFirstNzStepPure_inv arr k
    dsimp only [findFirstNzStepPure]
    rw [hk1]
    rcases hinv with ⟨hf0, h0⟩ | ⟨hf1, hb_lt, hnz⟩
    · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
      by_cases hzb : arr k = 0
      · rw [ite_eq_left hzb]
        exact ⟨rfl, Or.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨h0, hzb⟩⟩⟩
      · rw [ite_eq_right hzb]
        exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_self k, hzb⟩⟩
    · rw [hf1, ite_eq_left rfl]
      exact ⟨rfl, Or.inr ⟨rfl, Nat.lt_succ_of_lt hb_lt, hnz⟩⟩

/-- Postcondition of `n'` iterations of `findFirstNzStepPure arr`. -/
theorem findFirstNzPure_spec (n' : ℕ) (arr : ℕ → ℕ) :
    let (found, bestB) := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2
    (found = 0 ∧ ∀ b < n', arr b = 0) ∨ (found = 1 ∧ bestB < n' ∧ arr bestB ≠ 0) :=
  (findFirstNzStepPure_inv arr n').2

/-- One cycle-tracing step emitting moves along the cycle starting at `start`. -/
@[expose] def traceCycleStepPure (n' start : ℕ)
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ) :=
  let (((done, cur), arr), curOps, code) := st
  if done = 1 then
    st
  else
    let sv := arr cur
    let arr' := Function.update arr cur 0
    let s := sv - 1
    if s = start then
      (((1, cur), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 2 0 cur))
    else
      (((0, s), arr'), curOps + 1, Function.update code curOps (encodeRelocOp n' 0 s cur))

/-- One Phase 2 cycle-decomposition step emitting save-to-register and cycle moves. -/
@[expose] def relocPhase2StepPure (n' : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    (ℕ → ℕ) × ℕ × (ℕ → ℕ) :=
  let (arr, numOps, code) := st
  let (_, found, start) := (findFirstNzStepPure arr)^[n'] (0, 0, 0)
  if found = 1 then
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    let ((_, arrOut), opsCodeOut) :=
      (traceCycleStepPure n' start)^[n'] (((0, start), arr), numOps + 1, code₁)
    (arrOut, opsCodeOut)
  else
    st

/-- Pure 2-phase compiler mapping a partial function `target : ℕ → ℕ` (encoding `none ↦ 0`,
`some src ↦ src + 1` on `dst < n'`) into `(numOps, code)` with `numOps ≤ 2 * n'` such that whenever
`∀ dst < n', target dst ≤ n'`, `evalRelocOps n' code numOps 0 (slots, initReg)` writes
`slots src` to every `dst` with `target dst = src + 1`. -/
@[expose] def emitRelocPure (n' : ℕ) (target : ℕ → ℕ) : ℕ × (ℕ → ℕ) :=
  let res := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
  res.2

/-- Finite set of active coordinates `b < n'` where `arr b ≠ 0`. -/
def activeRelocSet (n' : ℕ) (arr : ℕ → ℕ) : Finset ℕ :=
  (Finset.range n').filter fun b => arr b ≠ 0

/-- The active coordinate count `(activeRelocSet n' arr).card` is at most `n'`. -/
theorem activeRelocSet_card_le (n' : ℕ) (arr : ℕ → ℕ) :
    (activeRelocSet n' arr).card ≤ n' :=
  (card_filter_le _ _).trans (by rw [card_range])

/-- Any nonzero coordinate `dst < n'` witnesses `1 ≤ (activeRelocSet n' arr).card`. -/
theorem activeRelocSet_card_pos {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    1 ≤ (activeRelocSet n' arr).card :=
  card_pos.mpr ⟨dst, mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩⟩

private theorem activeRelocSet_erase {n' dst : ℕ} {arr : ℕ → ℕ}
    (hdst : dst < n') (hnz : arr dst ≠ 0) :
    (activeRelocSet n' (Function.update arr dst 0)).card + 1 = (activeRelocSet n' arr).card := by
  have hmem : dst ∈ activeRelocSet n' arr := mem_filter.mpr ⟨mem_range.mpr hdst, hnz⟩
  have hset : activeRelocSet n' (Function.update arr dst 0) =
      (activeRelocSet n' arr).erase dst := by
    ext x
    by_cases hx : x = dst
    · subst hx
      simp only [activeRelocSet, mem_filter, mem_range, Function.update_self, ne_eq,
        not_true_eq_false, and_false, mem_erase, false_and]
    · simp only [activeRelocSet, mem_filter, mem_range, Function.update_of_ne hx, ne_eq,
        mem_erase, hx, not_false_eq_true, true_and]
  have hpos := activeRelocSet_card_pos hdst hnz
  rw [hset, card_erase_of_mem hmem]
  omega

private theorem iterate_inv_or_fixed {σ : Type*} {f : σ → σ} {I Q : σ → Prop} {μ : σ → ℕ}
    (hstep : ∀ s, I s → I (f s) ∧ (μ (f s) + 1 ≤ μ s ∨ (f s = s ∧ Q s))) :
    ∀ k s, I s → I (f^[k] s) ∧ (μ (f^[k] s) + k ≤ μ s ∨ Q (f^[k] s))
  | 0, s, hs => ⟨hs, Or.inl (Nat.le_refl _)⟩
  | k + 1, s, hs => by
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, hprog⟩ := hstep s hs
    rcases hprog with hdec | ⟨hfix, hq⟩
    · obtain ⟨h2, hprog2⟩ := iterate_inv_or_fixed hstep k (f s) h1
      exact ⟨h2, hprog2.imp (fun h => by omega) id⟩
    · rw [hfix, Function.iterate_fixed hfix k]
      exact ⟨hs, Or.inr hq⟩

/-- Semantic and code-range invariant maintained across Phase 1 and Phase 2 of `emitRelocPure`. -/
structure RelocInv (α : Type*) (n' : ℕ) (B : ℕ → Prop) (target : ℕ → ℕ)
    (arr : ℕ → ℕ) (numOps : ℕ) (code : ℕ → ℕ) : Prop where
  /-- Every still-active coordinate in `arr` matches `target`. -/
  sub : ∀ b < n', arr b ≠ 0 → arr b = target b
  /-- Coordinates inactive in `target` remain inactive in `arr`. -/
  zero : ∀ b < n', target b = 0 → arr b = 0
  /-- Every emitted instruction satisfies predicate `B`. -/
  code_ok : ∀ t < numOps, B (code t)
  /-- Evaluating the emitted prefix satisfies relocated, still-pending, and inactive slots. -/
  eval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
    let slots := (evalRelocOps n' code numOps 0 (slots₀, reg₀)).1
    (∀ b < n', target b ≠ 0 → arr b = 0 → slots b = slots₀ (target b - 1)) ∧
    (∀ b < n', (∃ d < n', arr d = 1 + b) → slots b = slots₀ b) ∧
    (∀ b < n', target b = 0 → slots b = slots₀ b)

/-- Initial `RelocInv` before any relocation instructions are emitted. -/
theorem relocInv_init (α : Type*) (n' : ℕ) (B : ℕ → Prop) (target : ℕ → ℕ) :
    RelocInv α n' B target target 0 (fun _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ => ⟨fun _ _ hnz h0 => absurd h0 hnz, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

private theorem update_sub {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hsub : ∀ b < n', arr b ≠ 0 → arr b = target b) {b : ℕ} (hb : b < n')
    (hnz : Function.update arr dst 0 b ≠ 0) : Function.update arr dst 0 b = target b := by
  have hbc : b ≠ dst := fun h => hnz (h ▸ Function.update_self ..)
  rw [Function.update_of_ne hbc] at hnz ⊢
  exact hsub b hb hnz

private theorem update_zero {n' dst : ℕ} {target arr : ℕ → ℕ}
    (hzero : ∀ b < n', target b = 0 → arr b = 0) {b : ℕ} (hb : b < n')
    (ht0 : target b = 0) : Function.update arr dst 0 b = 0 := by
  by_cases hbc : b = dst
  · exact hbc ▸ Function.update_self ..
  · rw [Function.update_of_ne hbc]
    exact hzero b hb ht0

private theorem update_code_ok {B : ℕ → Prop} {cap v : ℕ} {code : ℕ → ℕ}
    (hbds : ∀ t < cap, B (code t)) (hv : B v) {t : ℕ} (ht : t < cap + 1) :
    B (Function.update code cap v t) := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | ht_lt
  · rw [Function.update_self]
    exact hv
  · rw [Function.update_of_ne (ne_of_lt ht_lt)]
    exact hbds t ht_lt

private theorem eval_update_slots {α : Type*} {n' cur : ℕ} {target arr : ℕ → ℕ}
    {slots slots₀ : ℕ → α} {val : α}
    (hzero : ∀ b < n', target b = 0 → arr b = 0) (hcur : cur < n') (hcur_nz : arr cur ≠ 0)
    (hval : val = slots₀ (target cur - 1))
    (he1 : ∀ b < n', target b ≠ 0 → arr b = 0 → slots b = slots₀ (target b - 1))
    (he3 : ∀ b < n', target b = 0 → slots b = slots₀ b) :
    let arr' := Function.update arr cur 0
    let slots' := Function.update slots cur val
    (∀ b < n', target b ≠ 0 → arr' b = 0 → slots' b = slots₀ (target b - 1)) ∧
    (∀ b < n', target b = 0 → slots' b = slots₀ b) := by
  refine ⟨fun b hb htnz ha0 => ?_, fun b hb ht0 => ?_⟩
  · by_cases hbc : b = cur
    · subst hbc
      rw [Function.update_self]
      exact hval
    · rw [Function.update_of_ne hbc]
      exact he1 b hb htnz (by rwa [Function.update_of_ne hbc] at ha0)
  · have hbc : b ≠ cur := fun h => hcur_nz (hzero cur hcur (h ▸ ht0))
    rw [Function.update_of_ne hbc]
    exact he3 b hb ht0

private theorem relocPhase1StepPure_card (n' cap : ℕ) (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ))
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let st' := relocPhase1StepPure n' st
    st'.2.1 + 2 * (activeRelocSet n' st'.1).card ≤ cap ∧
    ((activeRelocSet n' st'.1).card + 1 ≤ (activeRelocSet n' st.1).card ∨
     (st' = st ∧ ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  unfold relocPhase1StepPure
  dsimp only at hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, _⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    dsimp only
    have hcard := activeRelocSet_erase (arr := arr) hdst_lt (by omega)
    refine ⟨?_, Or.inl hcard.le⟩
    have hle : ∀ {x y : ℕ}, x + 1 ≤ y → 1 + 2 * x ≤ 2 * y := fun _ => by omega
    exact (Nat.add_assoc numOps 1 _ ▸ Nat.add_le_add_left (hle hcard.le) numOps).trans hpot

private theorem relocPhase1_card_all_ref {n' : ℕ} {target : ℕ → ℕ} :
    let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    st₁.2.1 + 2 * (activeRelocSet n' st₁.1).card ≤ 2 * (activeRelocSet n' target).card ∧
    ∀ dst < n', st₁.1 dst ≠ 0 → ∃ d < n', st₁.1 d = 1 + dst := by
  obtain ⟨hpot1, hprog1⟩ := iterate_inv_or_fixed (f := relocPhase1StepPure n')
    (I := fun st =>
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ 2 * (activeRelocSet n' target).card)
    (Q := fun st => ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (μ := fun st => (activeRelocSet n' st.1).card)
    (fun st hpot => relocPhase1StepPure_card n' _ st hpot)
    n' (target, 0, fun _ => 0) (Nat.zero_add _ ▸ le_rfl)
  refine ⟨hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ := activeRelocSet_card_le n' target
  have hpos := activeRelocSet_card_pos hdst hnz
  dsimp only at hle
  omega

/-- Single-step preservation of `RelocInv` and active-set potential for `relocPhase1StepPure`. -/
theorem relocPhase1StepPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    let (arr, numOps, code) := st
    RelocInv α n' (· < 4 * n' * n') target arr numOps code →
    numOps + 2 * (activeRelocSet n' arr).card ≤ cap →
    let (arr', numOps', code') := relocPhase1StepPure n' st
    RelocInv α n' (· < 4 * n' * n') target arr' numOps' code' ∧
    numOps' + 2 * (activeRelocSet n' arr').card ≤ cap ∧
    ((activeRelocSet n' arr').card + 1 ≤ (activeRelocSet n' arr).card ∨
     (relocPhase1StepPure n' st = st ∧ ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst)) := by
  rcases st with ⟨arr, numOps, code⟩
  intro hinv hpot
  unfold relocPhase1StepPure
  dsimp only at hinv hpot ⊢
  rcases findLeafDstPure_spec n' arr with ⟨hf0, hall_ref⟩ | ⟨hf1, hdst_lt, harr_dst, hno_dst⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hinv, hpot, Or.inr ⟨rfl, hall_ref⟩⟩
  · rw [hf1, ite_eq_left rfl]
    let dst := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.1
    let src := ((findLeafDstStepPure n' arr)^[n'] (0, 0, 0, 0)).2.2.2
    have hdst_lt' : dst < n' := hdst_lt
    have harr_dst' : arr dst = 1 + src := harr_dst
    have hno_dst' : ∀ d < n', arr d ≠ 1 + dst := hno_dst
    have hnz_dst : arr dst ≠ 0 := by omega
    have hsub_dst := hinv.sub dst hdst_lt' hnz_dst
    have hdom_dst := hdom dst hdst_lt'
    have hsrc_lt : src < n' := by omega
    have hcard := activeRelocSet_erase hdst_lt' hnz_dst
    dsimp only
    refine ⟨⟨fun _ hb => update_sub hinv.sub hb, fun _ hb => update_zero hinv.zero hb,
      fun _ ht => update_code_ok (B := (· < 4 * n' * n')) hinv.code_ok
        (encodeRelocOp_lt (op := 0) (by omega) hsrc_lt hdst_lt') ht,
      fun s₀ r₀ => ?_⟩, ?_, Or.inl hcard.le⟩
    · dsimp only
      rw [evalRelocOps_snoc (by omega : 0 < 4) hsrc_lt code (s₀, r₀)]
      simp only [evalRelocStep, ↓reduceIte]
      obtain ⟨he1, he2, he3⟩ := hinv.eval s₀ r₀
      have hval : (evalRelocOps n' code numOps 0 (s₀, r₀)).1 src = s₀ (target dst - 1) := by
        rw [he2 src hsrc_lt ⟨dst, hdst_lt', harr_dst'⟩, show target dst - 1 = src by omega]
      obtain ⟨he1', he3'⟩ := eval_update_slots hinv.zero hdst_lt' hnz_dst hval he1 he3
      refine ⟨he1', fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, he3'⟩
      have hdd : d ≠ dst := fun h => by
        rw [h, Function.update_self] at hd_eq
        omega
      rw [Function.update_of_ne hdd] at hd_eq
      rw [Function.update_of_ne (show b ≠ dst from fun h => hno_dst' d hd_lt (h ▸ hd_eq))]
      exact he2 b hb ⟨d, hd_lt, hd_eq⟩
    · have hle : 1 + 2 * (activeRelocSet n' (Function.update arr dst 0)).card ≤
          2 * (activeRelocSet n' arr).card := by omega
      exact (Nat.add_assoc numOps 1 _ ▸ Nat.add_le_add_left hle numOps).trans hpot

/-- Phase 1 postcondition: after `n'` steps, `RelocInv` and the potential bound hold and every
remaining active slot has an incoming edge. -/
theorem relocPhase1_all_ref (α : Type*) {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') (cap : ℕ)
    (hpot₀ : 0 + 2 * (activeRelocSet n' target).card ≤ cap) :
    let (arr₁, numOps₁, code₁) := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
    RelocInv α n' (· < 4 * n' * n') target arr₁ numOps₁ code₁ ∧
    numOps₁ + 2 * (activeRelocSet n' arr₁).card ≤ cap ∧
    ∀ dst < n', arr₁ dst ≠ 0 → ∃ d < n', arr₁ d = 1 + dst := by
  obtain ⟨⟨hinv1, hpot1⟩, hprog1⟩ := iterate_inv_or_fixed (f := relocPhase1StepPure n')
    (I := fun st => RelocInv α n' (· < 4 * n' * n') target st.1 st.2.1 st.2.2 ∧
      st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap)
    (Q := fun st => ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (μ := fun st => (activeRelocSet n' st.1).card)
    (fun st ⟨hi, hp⟩ => let ⟨hi', hp', hpr⟩ := relocPhase1StepPure_inv hdom cap st hi hp
      ⟨⟨hi', hp'⟩, hpr⟩)
    n' (target, 0, fun _ => 0) ⟨relocInv_init α n' _ target, hpot₀⟩
  refine ⟨hinv1, hpot1, hprog1.elim (fun hle dst hdst hnz => ?_) id⟩
  have hcard₀ := activeRelocSet_card_le n' target
  have hpos := activeRelocSet_card_pos hdst hnz
  dsimp only at hle
  omega

private theorem active_closed_of_all_ref {n' : ℕ} {arr : ℕ → ℕ}
    (hall_ref : ∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) :
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∧ arr d ≤ n') ∧
    (∀ d₁ < n', ∀ d₂ < n', arr d₁ ≠ 0 → arr d₁ = arr d₂ → d₁ = d₂) := by
  let A := activeRelocSet n' arr
  have hmemA (x : ℕ) : x ∈ A ↔ x < n' ∧ arr x ≠ 0 := by
    dsimp only [A, activeRelocSet]
    rw [mem_filter, mem_range]
  let f : ℕ → ℕ := fun d => arr d - 1
  have hA_sub : A ⊆ A.image f := fun b hb => by
    obtain ⟨hb_lt, hb_nz⟩ := (hmemA b).mp hb
    obtain ⟨d, hd_lt, hd_eq⟩ := hall_ref b hb_lt hb_nz
    exact mem_image.mpr ⟨d, (hmemA d).mpr ⟨hd_lt, by omega⟩, by
      dsimp only [f]
      omega⟩
  have himg_eq : A.image f = A := (eq_of_subset_of_card_le hA_sub card_image_le).symm
  have hinj_on : Set.InjOn f A := card_image_iff.mp (congrArg Finset.card himg_eq)
  refine ⟨fun d hd_lt hnz_d => ?_, fun d₁ hd1 d₂ hd2 hnz1 heq =>
    hinj_on ((hmemA d₁).mpr ⟨hd1, hnz1⟩) ((hmemA d₂).mpr ⟨hd2, heq ▸ hnz1⟩) (by
      dsimp only [f]
      rw [heq])⟩
  have hmem := himg_eq ▸ mem_image_of_mem f ((hmemA d).mpr ⟨hd_lt, hnz_d⟩)
  obtain ⟨hf_lt, hf_nz⟩ := (hmemA (f d)).mp hmem
  exact ⟨hf_nz, by
    dsimp only [f] at hf_lt
    omega⟩

/-- Inner loop invariant while tracing and breaking one cycle starting at `start`. -/
structure CycleInv (α : Type*) (n' start cap : ℕ) (B : ℕ → Prop)
    (arr₀ target : ℕ → ℕ) (done cur : ℕ) (arr : ℕ → ℕ) (curOps : ℕ) (code : ℕ → ℕ) : Prop where
  /-- Cycle completion flag is boolean (`0` active, `1` finished). -/
  done_cases : done = 0 ∨ done = 1
  /-- Current cursor `cur` lies within `[0, n')`. -/
  cur_lt : cur < n'
  /-- Emitted instruction count stays within `cap`. -/
  ops_le : curOps ≤ cap
  /-- Active coordinate count does not exceed the initial array `arr₀`. -/
  card_le : (activeRelocSet n' arr).card ≤ (activeRelocSet n' arr₀).card
  /-- Active coordinates in `arr₀` agree with `target`. -/
  sub₀ : ∀ b < n', arr₀ b ≠ 0 → arr₀ b = target b
  /-- Coordinates zero in `target` are zero in `arr₀`. -/
  zero₀ : ∀ b < n', target b = 0 → arr₀ b = 0
  /-- Active values in `arr₀` lie in `[1, n']`. -/
  dom₀ : ∀ d < n', arr₀ d ≠ 0 → arr₀ d ≤ n'
  /-- Active entries in `arr₀` are injective. -/
  inj₀ : ∀ d₁ < n', ∀ d₂ < n', arr₀ d₁ ≠ 0 → arr₀ d₁ = arr₀ d₂ → d₁ = d₂
  /-- Active coordinates in `arr` agree with `arr₀`. -/
  sub : ∀ b < n', arr b ≠ 0 → arr b = arr₀ b
  /-- Coordinates zero in `arr₀` remain zero in `arr`. -/
  zero : ∀ b < n', arr₀ b = 0 → arr b = 0
  /-- Every emitted instruction satisfies predicate `B`. -/
  code_ok : ∀ t < curOps, B (code t)
  /-- Properties holding while tracing (`done = 0`). -/
  when_active : done = 0 →
    arr cur ≠ 0 ∧ (cur ≠ start → arr start = 0) ∧
    (cur ≠ start → ∃ p < n', arr₀ p = 1 + cur ∧ arr p = 0) ∧
    (∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b) ∧
    (∀ d < n', arr d ≠ 0 → arr (arr d - 1) ≠ 0 ∨ arr d - 1 = start) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap + 1
  /-- Properties holding once the cycle finishes (`done = 1`). -/
  when_done : done = 1 →
    (∀ b < n', arr b ≠ 0 → ∃ d < n', arr d = 1 + b) ∧
    curOps + 2 * (activeRelocSet n' arr).card ≤ cap ∧
    (activeRelocSet n' arr).card + 1 ≤ (activeRelocSet n' arr₀).card
  /-- Register and slot evaluation invariant for the emitted instructions. -/
  eval : ∀ (slots₀ : ℕ → α) (reg₀ : α),
    let res := evalRelocOps n' code curOps 0 (slots₀, reg₀)
    (done = 0 → res.2 = slots₀ start) ∧
    (∀ b < n', target b ≠ 0 → arr b = 0 → res.1 b = slots₀ (target b - 1)) ∧
    (∀ b < n', arr b ≠ 0 → res.1 b = slots₀ b) ∧
    (∀ b < n', target b = 0 → res.1 b = slots₀ b)

private theorem CycleInv.sub_target {α : Type*} {n' start cap done cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hc : CycleInv α n' start cap B arr₀ target done cur arr curOps code) :
    ∀ b < n', arr b ≠ 0 → arr b = target b := fun b hb hnz =>
  (hc.sub b hb hnz).trans (hc.sub₀ b hb (hc.sub b hb hnz ▸ hnz))

private theorem CycleInv.zero_target {α : Type*} {n' start cap done cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hc : CycleInv α n' start cap B arr₀ target done cur arr curOps code) :
    ∀ b < n', target b = 0 → arr b = 0 := fun b hb ht0 =>
  hc.zero b hb (hc.zero₀ b hb ht0)

/-- Establishes `CycleInv` after emitting the initial `load start` instruction for a cycle. -/
theorem cycleInv_init {α : Type*} {n' start numOps cap : ℕ} {B : ℕ → Prop}
    {target arr₀ code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hinv : RelocInv α n' B target arr₀ numOps code)
    (hall_ref : ∀ dst < n', arr₀ dst ≠ 0 → ∃ d < n', arr₀ d = 1 + dst)
    (hpot : numOps + 2 * (activeRelocSet n' arr₀).card ≤ cap)
    (hstart_lt : start < n') (hstart_nz : arr₀ start ≠ 0) :
    let code₁ := Function.update code numOps (encodeRelocOp n' 1 start 0)
    CycleInv α n' start cap B arr₀ target 0 start arr₀ (numOps + 1) code₁ := by
  obtain ⟨hclosed, hinj₀⟩ := active_closed_of_all_ref hall_ref
  have hcard_pos := activeRelocSet_card_pos hstart_lt hstart_nz
  refine ⟨Or.inl rfl, hstart_lt, by omega, le_rfl, hinv.sub, hinv.zero,
    fun d hd hnz => (hclosed d hd hnz).2, hinj₀, fun _ _ _ => rfl, fun _ _ h => h,
    fun _ ht => update_code_ok hinv.code_ok (hB 1 start 0 (by omega) hstart_lt (by omega)) ht,
    fun _ => ⟨hstart_nz, fun h => absurd rfl h, fun h => absurd rfl h,
      fun b hb hnz _ => hall_ref b hb hnz, fun d hd hnz => Or.inl (hclosed d hd hnz).1, by omega⟩,
    fun h => absurd h (by omega), fun s₀ r₀ => ?_⟩
  dsimp only
  rw [evalRelocOps_snoc (dst := 0) (by omega : 1 < 4) hstart_lt code (s₀, r₀)]
  simp only [evalRelocStep, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  obtain ⟨he1, he2, he3⟩ := hinv.eval s₀ r₀
  exact ⟨fun _ => he2 start hstart_lt (hall_ref start hstart_lt hstart_nz),
    he1, fun b hb hnz => he2 b hb (hall_ref b hb hnz), he3⟩

private theorem cycleInv_href_step {n' cur target_s : ℕ} {arr : ℕ → ℕ}
    (href_ex : ∀ b < n', arr b ≠ 0 → b ≠ cur → ∃ d < n', arr d = 1 + b)
    {b : ℕ} (hb : b < n') (hnz : Function.update arr cur 0 b ≠ 0)
    (hne_s : b ≠ target_s) (hcur_eq : arr cur - 1 = target_s) :
    ∃ d < n', Function.update arr cur 0 d = 1 + b := by
  have hbc : b ≠ cur := fun h => hnz (h ▸ Function.update_self ..)
  rw [Function.update_of_ne hbc] at hnz
  obtain ⟨d, hd_lt, hd_eq⟩ := href_ex b hb hnz hbc
  have hdc : d ≠ cur := fun h => hne_s (by rw [← hcur_eq, ← h, hd_eq, Nat.add_sub_cancel_left])
  exact ⟨d, hd_lt, by rwa [Function.update_of_ne hdc]⟩

private theorem cycleInv_eval_step {α : Type*} {n' cur curOps op src : ℕ}
    {target arr code : ℕ → ℕ} {s₀ : ℕ → α} {r₀ : α}
    (hzero : ∀ b < n', target b = 0 → arr b = 0)
    (hcur_lt : cur < n') (hcur_nz : arr cur ≠ 0) (hop : op < 4) (hsrc : src < n')
    (he1 : ∀ b < n', target b ≠ 0 → arr b = 0 →
      (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ (target b - 1))
    (he2 : ∀ b < n', arr b ≠ 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b)
    (he3 : ∀ b < n', target b = 0 → (evalRelocOps n' code curOps 0 (s₀, r₀)).1 b = s₀ b)
    (hval : (evalRelocStep op src cur (evalRelocOps n' code curOps 0 (s₀, r₀))).1 =
      Function.update (evalRelocOps n' code curOps 0 (s₀, r₀)).1 cur (s₀ (target cur - 1))) :
    let res := evalRelocOps n' (Function.update code curOps (encodeRelocOp n' op src cur))
      (curOps + 1) 0 (s₀, r₀)
    (∀ b < n', target b ≠ 0 → Function.update arr cur 0 b = 0 → res.1 b = s₀ (target b - 1)) ∧
    (∀ b < n', Function.update arr cur 0 b ≠ 0 → res.1 b = s₀ b) ∧
    (∀ b < n', target b = 0 → res.1 b = s₀ b) := by
  dsimp only
  rw [evalRelocOps_snoc hop hsrc code (s₀, r₀), hval]
  obtain ⟨he1', he3'⟩ := eval_update_slots hzero hcur_lt hcur_nz rfl he1 he3
  exact ⟨he1', fun b hb hnz => by
    have hbc : b ≠ cur := fun h => hnz (h ▸ Function.update_self ..)
    rw [Function.update_of_ne hbc] at hnz ⊢
    exact he2 b hb hnz, he3'⟩

private theorem cycleInv_step_done1 {α : Type*} {n' start cap cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hc : CycleInv α n' start cap B arr₀ target 0 cur arr curOps code)
    (hs_eq : arr cur - 1 = start) :
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 2 0 cur)
    CycleInv α n' start cap B arr₀ target 1 cur arr' (curOps + 1) code' := by
  obtain ⟨hcur_nz, hstart0, _, href_ex, _, hpot⟩ := hc.when_active rfl
  have hcard := activeRelocSet_erase hc.cur_lt hcur_nz
  have h0_lt : 0 < n' := Nat.zero_lt_of_lt hc.cur_lt
  have hcard_le := hc.card_le
  refine ⟨Or.inr rfl, hc.cur_lt, by omega, by omega, hc.sub₀, hc.zero₀, hc.dom₀, hc.inj₀,
    fun _ hb => update_sub hc.sub hb, fun _ hb => update_zero hc.zero hb,
    fun _ ht => update_code_ok hc.code_ok (hB 2 0 cur (by omega) h0_lt hc.cur_lt) ht,
    fun h => absurd h (by omega), fun _ => ⟨fun b hb hnz =>
      cycleInv_href_step href_ex hb hnz (fun hbs => by
        have hbc : b ≠ cur := fun h => hnz (h ▸ Function.update_self ..)
        rw [Function.update_of_ne hbc, hbs] at hnz
        exact hnz (hstart0 (hbs ▸ hbc).symm)) hs_eq,
      by omega, by omega⟩,
    fun s₀ r₀ => ?_⟩
  obtain ⟨hreg, he1, he2, he3⟩ := hc.eval s₀ r₀
  refine ⟨fun h => absurd h (by omega), cycleInv_eval_step hc.zero_target hc.cur_lt hcur_nz
    (by omega) h0_lt he1 he2 he3 (by
      simp only [evalRelocStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rw [hreg rfl, ← hc.sub_target cur hc.cur_lt hcur_nz, hs_eq])⟩

private theorem cycleInv_step_done0 {α : Type*} {n' start cap cur curOps : ℕ} {B : ℕ → Prop}
    {arr₀ target arr code : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (hc : CycleInv α n' start cap B arr₀ target 0 cur arr curOps code)
    (hs_ne : arr cur - 1 ≠ start) :
    let s := arr cur - 1
    let arr' := Function.update arr cur 0
    let code' := Function.update code curOps (encodeRelocOp n' 0 s cur)
    CycleInv α n' start cap B arr₀ target 0 s arr' (curOps + 1) code' := by
  obtain ⟨hcur_nz, hstart0, hprev_cur, href_ex, hclosed, hpot⟩ := hc.when_active rfl
  let s := arr cur - 1
  have hcur_eq := hc.sub cur hc.cur_lt hcur_nz
  have hs_lt : s < n' := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hcur_nz) Nat.one_pos)
    (hcur_eq.symm ▸ hc.dom₀ cur hc.cur_lt (hcur_eq ▸ hcur_nz))
  have hno_to_cur (d : ℕ) (hd : d < n') (hnz : arr d ≠ 0) (hcs : cur ≠ start)
      (harr : arr d - 1 = cur) : False := by
    obtain ⟨p, hp_lt, htp, hap⟩ := hprev_cur hcs
    exact absurd (hc.inj₀ d hd p hp_lt (hc.sub d hd hnz ▸ hnz) (by
      rw [← hc.sub d hd hnz, htp]
      omega) ▸ hap) hnz
  have hs_ne_cur : s ≠ cur := fun h =>
    hno_to_cur cur hc.cur_lt hcur_nz (fun hcs => hs_ne (hcs ▸ h)) h
  have hs_nz_arr : arr s ≠ 0 := (hclosed cur hc.cur_lt hcur_nz).resolve_right hs_ne
  have hcard := activeRelocSet_erase hc.cur_lt hcur_nz
  have hcard_le := hc.card_le
  refine ⟨Or.inl rfl, hs_lt, by omega, by omega, hc.sub₀, hc.zero₀, hc.dom₀, hc.inj₀,
    fun _ hb => update_sub hc.sub hb, fun _ hb => update_zero hc.zero hb,
    fun _ ht => update_code_ok hc.code_ok (hB 0 s cur (by omega) hs_lt hc.cur_lt) ht,
    fun _ => ⟨by rwa [Function.update_of_ne hs_ne_cur],
      fun _ => by
        by_cases hcs : cur = start
        · exact hcs ▸ Function.update_self ..
        · exact (Function.update_of_ne (Ne.symm hcs) ..).trans (hstart0 hcs),
      fun _ => ⟨cur, hc.cur_lt, by omega, Function.update_self ..⟩,
      fun b hb hnz hne_s => cycleInv_href_step href_ex hb hnz hne_s rfl,
      fun d hd_lt hnz => ?_, by omega⟩,
    fun h => absurd h (by omega), fun s₀ r₀ => ?_⟩
  · have hdc : d ≠ cur := fun h => hnz (h ▸ Function.update_self ..)
    rw [Function.update_of_ne hdc] at hnz ⊢
    rcases hclosed d hd_lt hnz with hnz_t | hst_t
    · by_cases heq_cur : arr d - 1 = cur
      · by_cases hcs : cur = start
        · exact Or.inr (heq_cur.trans hcs)
        · exact absurd (hno_to_cur d hd_lt hnz hcs heq_cur) False.elim
      · rw [Function.update_of_ne heq_cur]
        exact Or.inl hnz_t
    · exact Or.inr hst_t
  · obtain ⟨hreg, he1, he2, he3⟩ := hc.eval s₀ r₀
    refine ⟨fun _ => by
        rw [evalRelocOps_snoc (by omega : 0 < 4) hs_lt code (s₀, r₀)]
        exact hreg rfl,
      cycleInv_eval_step hc.zero_target hc.cur_lt hcur_nz (by omega) hs_lt he1 he2 he3 (by
        simp only [evalRelocStep, ↓reduceIte]
        rw [he2 s hs_lt hs_nz_arr, ← hc.sub_target cur hc.cur_lt hcur_nz])⟩

/-- Single-step preservation of `CycleInv` and active-set decrease for `traceCycleStepPure`. -/
theorem traceCycleStepPure_inv {α : Type*} {n' start cap : ℕ} {B : ℕ → Prop}
    {arr₀ target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ)) :
    let (((done, cur), arr), curOps, code) := st
    CycleInv α n' start cap B arr₀ target done cur arr curOps code →
    let (((done', cur'), arr'), curOps', code') := traceCycleStepPure n' start st
    CycleInv α n' start cap B arr₀ target done' cur' arr' curOps' code' ∧
    ((activeRelocSet n' arr').card + 1 ≤ (activeRelocSet n' arr).card ∨
     (traceCycleStepPure n' start st = st ∧ done = 1)) := by
  rcases st with ⟨⟨⟨done, cur⟩, arr⟩, curOps, code⟩
  intro hinv
  unfold traceCycleStepPure
  dsimp only at hinv ⊢
  rcases hinv.done_cases with rfl | rfl
  · rw [ite_eq_right (by omega : ¬(0 = 1))]
    have hcard := activeRelocSet_erase hinv.cur_lt (hinv.when_active rfl).1
    by_cases hs : arr cur - 1 = start
    · rw [ite_eq_left hs]
      exact ⟨cycleInv_step_done1 hB hinv hs, Or.inl hcard.le⟩
    · rw [ite_eq_right hs]
      exact ⟨cycleInv_step_done0 hB hinv hs, Or.inl hcard.le⟩
  · rw [ite_eq_left rfl]
    exact ⟨hinv, Or.inr ⟨rfl, rfl⟩⟩

/-- Single-step preservation of `RelocInv` and active-set potential for `relocPhase2StepPure`. -/
theorem relocPhase2StepPure_inv {α : Type*} {n' cap : ℕ} {B : ℕ → Prop} {target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) :
    let (arr, numOps, code) := st
    RelocInv α n' B target arr numOps code →
    (∀ dst < n', arr dst ≠ 0 → ∃ d < n', arr d = 1 + dst) →
    numOps + 2 * (activeRelocSet n' arr).card ≤ cap →
    let (arr', numOps', code') := relocPhase2StepPure n' st
    RelocInv α n' B target arr' numOps' code' ∧
    (∀ dst < n', arr' dst ≠ 0 → ∃ d < n', arr' d = 1 + dst) ∧
    numOps' + 2 * (activeRelocSet n' arr').card ≤ cap ∧
    ((activeRelocSet n' arr').card + 1 ≤ (activeRelocSet n' arr).card ∨
     (relocPhase2StepPure n' st = st ∧ ∀ b < n', arr b = 0)) := by
  rcases st with ⟨arr, numOps, code⟩
  intro hinv hall_ref hpot
  unfold relocPhase2StepPure
  dsimp only at hinv hall_ref hpot ⊢
  rcases findFirstNzPure_spec n' arr with ⟨hf0, hall0⟩ | ⟨hf1, hst_lt, hst_nz⟩
  · rw [hf0, ite_eq_right (by omega : ¬(0 = 1))]
    exact ⟨hinv, hall_ref, hpot, Or.inr ⟨rfl, hall0⟩⟩
  · rw [hf1, ite_eq_left rfl]
    let start := ((findFirstNzStepPure arr)^[n'] (0, 0, 0)).2.2
    obtain ⟨hcf, hprog⟩ := iterate_inv_or_fixed (f := traceCycleStepPure n' start)
      (I := fun s : ((ℕ × ℕ) × (ℕ → ℕ)) × ℕ × (ℕ → ℕ) =>
        CycleInv α n' start cap B arr target s.1.1.1 s.1.1.2 s.1.2 s.2.1 s.2.2)
      (Q := fun s => s.1.1.1 = 1) (μ := fun s => (activeRelocSet n' s.1.2).card)
      (traceCycleStepPure_inv hB) n'
      (((0, start), arr), numOps + 1, Function.update code numOps (encodeRelocOp n' 1 start 0))
      (cycleInv_init hB hinv hall_ref hpot hst_lt hst_nz)
    have hd1 : ((traceCycleStepPure n' start)^[n']
        (((0, start), arr), numOps + 1,
          Function.update code numOps (encodeRelocOp n' 1 start 0))).1.1.1 = 1 :=
      hprog.elim (fun hle => hcf.done_cases.resolve_left fun hd0 => by
        have hcard₀ := activeRelocSet_card_le n' arr
        have hpos := activeRelocSet_card_pos hcf.cur_lt (hcf.when_active hd0).1
        dsimp only at hle
        omega) id
    obtain ⟨hall_ref', hpot', hshrink⟩ := hcf.when_done hd1
    refine ⟨⟨hcf.sub_target, hcf.zero_target, hcf.code_ok, fun s₀ r₀ => ?_⟩,
      hall_ref', hpot', Or.inl hshrink⟩
    obtain ⟨_, he1, he2, he3⟩ := hcf.eval s₀ r₀
    obtain ⟨hcl, _⟩ := active_closed_of_all_ref hall_ref'
    refine ⟨he1, fun b hb ⟨d, hd_lt, hd_eq⟩ => ?_, he3⟩
    dsimp only at hd_eq
    have hne := (hcl d hd_lt (hd_eq ▸ (by omega : 1 + b ≠ 0))).1
    rw [hd_eq, Nat.add_sub_cancel_left] at hne
    exact he2 b hb hne

private theorem relocPhase2Loop_inv {α : Type*} (n' cap : ℕ) {B : ℕ → Prop} {target : ℕ → ℕ}
    (hB : ∀ op src dst, op < 4 → src < n' → dst < n' → B (encodeRelocOp n' op src dst))
    (st : (ℕ → ℕ) × ℕ × (ℕ → ℕ)) (hinv : RelocInv α n' B target st.1 st.2.1 st.2.2)
    (hall_ref : ∀ dst < n', st.1 dst ≠ 0 → ∃ d < n', st.1 d = 1 + dst)
    (hpot : st.2.1 + 2 * (activeRelocSet n' st.1).card ≤ cap) :
    let stf := (relocPhase2StepPure n')^[n'] st
    RelocInv α n' B target stf.1 stf.2.1 stf.2.2 ∧ stf.2.1 ≤ cap ∧ ∀ dst < n', stf.1 dst = 0 := by
  obtain ⟨⟨hinvf, _, hpotf⟩, hprog⟩ := iterate_inv_or_fixed (f := relocPhase2StepPure n')
    (I := fun s => RelocInv α n' B target s.1 s.2.1 s.2.2 ∧
      (∀ dst < n', s.1 dst ≠ 0 → ∃ d < n', s.1 d = 1 + dst) ∧
      s.2.1 + 2 * (activeRelocSet n' s.1).card ≤ cap)
    (Q := fun s => ∀ b < n', s.1 b = 0) (μ := fun s => (activeRelocSet n' s.1).card)
    (fun s ⟨hi, ha, hp⟩ => let ⟨hi', ha', hp', hpr⟩ := relocPhase2StepPure_inv hB s hi ha hp
      ⟨⟨hi', ha', hp'⟩, hpr⟩)
    n' st ⟨hinv, hall_ref, hpot⟩
  refine ⟨hinvf, by omega, hprog.elim (fun hle dst hdst => by_contra fun hnz => ?_) id⟩
  have hcard := activeRelocSet_card_le n' st.1
  have hpos := activeRelocSet_card_pos hdst hnz
  omega

private theorem emitRelocPure_inv {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n') :
    let stf := (relocPhase2StepPure n')^[n'] ((relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0))
    RelocInv α n' (· < 4 * n' * n') target stf.1 stf.2.1 stf.2.2 ∧
    stf.2.1 ≤ 2 * (activeRelocSet n' target).card ∧ ∀ dst < n', stf.1 dst = 0 := by
  obtain ⟨hinv1, hpot1, hall_ref⟩ :=
    relocPhase1_all_ref α hdom (2 * (activeRelocSet n' target).card) (by omega)
  exact relocPhase2Loop_inv n' _ (fun _ _ _ => encodeRelocOp_lt) _ hinv1 hall_ref hpot1

/-- `emitRelocPure` emits at most `2 * #{dst < n' | target dst ≠ 0}` instructions for any
function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le_card {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * ((Finset.range n').filter fun b => target b ≠ 0).card := by
  obtain ⟨hpot1, hall_ref⟩ := relocPhase1_card_all_ref (n' := n') (target := target)
  let st₁ := (relocPhase1StepPure n')^[n'] (target, 0, fun _ => 0)
  have hinv₁ : RelocInv Unit n' (fun _ => True) st₁.1 st₁.1 st₁.2.1 st₁.2.2 :=
    ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ _ => trivial,
      fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  exact (relocPhase2Loop_inv n' _ (fun _ _ _ _ _ _ => trivial) st₁ hinv₁ hall_ref hpot1).2.1

/-- `emitRelocPure` emits at most `2 * n'` instructions for any function `target : ℕ → ℕ`. -/
theorem emitRelocPure_len_le {n' : ℕ} {target : ℕ → ℕ} :
    (emitRelocPure n' target).1 ≤ 2 * n' :=
  emitRelocPure_len_le_card.trans (Nat.mul_le_mul_left 2 (activeRelocSet_card_le n' target))

/-- Every active coordinate `dst < n'` with `0 < target dst` receives `slots (target dst - 1)`
after executing `emitRelocPure n' target`. -/
theorem emitRelocPure_spec {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hdst : dst < n') (hpos : 0 < target dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots (target dst - 1) := by
  obtain ⟨hinv, _, hz⟩ := emitRelocPure_inv (α := α) hdom
  exact (hinv.eval slots initReg).1 dst hdst (Nat.ne_of_gt hpos) (hz dst hdst)

/-- Every instruction emitted by `emitRelocPure` lies strictly below `4 * n' * n'`. -/
theorem emitRelocPure_code_lt {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    {t : ℕ} (ht : t < (emitRelocPure n' target).1) :
    (emitRelocPure n' target).2 t < 4 * n' * n' :=
  (emitRelocPure_inv (α := ℕ) hdom).1.code_ok t ht

private theorem evalRelocOps_frame {α : Type*} (n' : ℕ) (code : ℕ → ℕ) {dst : ℕ}
    (hdst : n' ≤ dst) :
    ∀ (fuel idx : ℕ) (st : (ℕ → α) × α),
      (∀ t, idx ≤ t → t < idx + fuel → code t < 4 * n' * n') →
      (evalRelocOps n' code fuel idx st).1 dst = st.1 dst
  | 0, _, _, _ => rfl
  | fuel + 1, idx, st, hcode => by
    have hlt : code idx < 4 * n' * n' := hcode idx le_rfl (by omega)
    have hd_lt : (code idx / 4) / n' < n' := (decodeRelocOp_bounds hlt).2
    have hne : dst ≠ (code idx / 4) / n' := by omega
    have hstep : (evalRelocStep (code idx % 4) ((code idx / 4) % n')
        ((code idx / 4) / n') st).1 dst = st.1 dst := by
      dsimp only [evalRelocStep]
      split_ifs
      · dsimp only
        exact Function.update_of_ne hne _ _
      · rfl
      · dsimp only
        exact Function.update_of_ne hne _ _
    simpa only [evalRelocOps, decodeRelocOp] using
      (evalRelocOps_frame n' code hdst fuel (idx + 1) _ fun t ht₁ ht₂ =>
        hcode t (by omega) (by omega)).trans hstep

/-- Every coordinate `dst ≥ n'` is left untouched by `emitRelocPure`, unconditionally on
`target dst`. -/
theorem emitRelocPure_frame {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) {dst : ℕ} (hdst : n' ≤ dst) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst :=
  evalRelocOps_frame n' (emitRelocPure n' target).2 hdst (emitRelocPure n' target).1 0
    (slots, initReg) fun _ _ ht =>
      emitRelocPure_code_lt hdom (by simpa only [Nat.zero_add] using ht)

/-- Inactive coordinates with `target dst = 0` (including `dst ≥ n'`) are left untouched by
`emitRelocPure`. See `emitRelocPure_frame` for `dst ≥ n'` without assuming `target dst = 0`. -/
theorem emitRelocPure_spec_zero {α : Type*} {n' : ℕ} {target : ℕ → ℕ}
    (hdom : ∀ dst < n', target dst ≤ n')
    (slots : ℕ → α) (initReg : α) (dst : ℕ) (hz0 : target dst = 0) :
    (evalRelocOps n' (emitRelocPure n' target).2 (emitRelocPure n' target).1 0
      (slots, initReg)).1 dst = slots dst := by
  by_cases hdst : dst < n'
  · exact ((emitRelocPure_inv (α := α) hdom).1.eval slots initReg).2.2 dst hdst hz0
  · exact emitRelocPure_frame hdom slots initReg (Nat.le_of_not_lt hdst)

end Cslib.DataStructure.Succinct

end
