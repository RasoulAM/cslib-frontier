/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
public import CslibFrontier.Foundations.Data.Code.TreeCode.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Take

/-!
# Generic tree-code pointer-jumping combinators

This module factors out the low-fan-out combinators shared by Braverman and Rao's Section 4
polynomial-alphabet warmup and Section 5 constant-alphabet interactive coding simulations
[BravermanRao2014, Sections 4-5]:

* mismatch tracking (`firstMismatch`, `take_ofFn_eq_of_le_firstMismatch`) over tree-code inputs;
* generic online party-history recursion (`iterHistory`, `iterHistory_apply`,
  `iterHistory_decode_subset`);
* generic tree-code-encoded alternating pointer-jumping protocols (`treeCodePJ`,
  `treeCodePJ_sent_eq_encodeVec`, `treeCodePJ_outputs_eq`);
* protocol lifting from pointer-jumping to arbitrary `Cslib.Communication.Protocol`
  (`liftPJProtocol`, `liftPJProtocol_run_eq`);
* two-way weighted macro-round interval costs (`intervalCost`, `intervalCost_add`,
  `intervalCost_zero_full`, `sum_suffix_parity_le_intervalCost`).

## Main definitions

* `Cslib.Communication.InteractiveCoding.firstMismatch`: first coordinate of disagreement between
  two length-`n` vectors, or `n` if they are equal.
* `Cslib.Communication.InteractiveCoding.iterHistory`: generic online party-history recursion.
* `Cslib.Communication.InteractiveCoding.treeCodePJ`: generic tree-code-encoded alternating
  pointer-jumping protocol.
* `Cslib.Communication.InteractiveCoding.liftPJProtocol`: lift an alternating pointer-jumping
  protocol to simulate a deterministic protocol `p : Protocol X Y Z`.
* `Cslib.Communication.InteractiveCoding.intervalCost`: two-way weighted cost across macro-rounds
  `s ∈ [i, j)`.

## Main results

* `Cslib.Communication.InteractiveCoding.treeCodePJ_sent_eq_encodeVec`: sent transcripts equal
  tree-code encodings of the parties' online histories.
* `Cslib.Communication.InteractiveCoding.treeCodePJ_outputs_eq`: output correctness once progress
  reaches the minimum decoding-mismatch prefix.
* `Cslib.Communication.InteractiveCoding.liftPJProtocol_run_eq`: lifted execution matches the
  underlying pointer-jumping run on `aliceEdgeSet p x` and `bobEdgeSet p y`.
* `Cslib.Communication.InteractiveCoding.sum_suffix_parity_le_intervalCost`: single-party suffix
  cost is bounded by the two-way `intervalCost`.

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Sections 4-5 (pp. 3-8).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (v1.3, pp. 12-16).
* In-repo dependencies: binary protocol trees from
  `CslibFrontier.Computability.Communication.InteractiveCoding.PointerJumping` (Samuel
  Schlesinger), edge encodings and progress tracking from
  `CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding` (Samuel Schlesinger),
  noisy protocol model from `CslibFrontier.Computability.Communication.InteractiveCoding.Model`
  (Samuel Schlesinger), online tree codes from
  `CslibFrontier.Foundations.Data.Code.TreeCode.Basic` (Samuel Schlesinger), and finite-sum
  reindexing lemmas from `CslibFrontier.Foundations.Algebra.BigOperators.Fin` (Samuel Schlesinger,
  Christian Reitwiessner).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset Cslib.Code Cslib.Code.TreeCode

/-! ### Mismatch index and prefix agreement -/

section Mismatch

/-- First index where two length-`n` vectors differ, or `n` when they are equal. -/
def firstMismatch {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) : ℕ :=
  if h : u ≠ v then (firstDiff u v h).val else n

/-- For distinct vectors, `firstMismatch` equals `(firstDiff u v h).val`. -/
theorem firstMismatch_eq_of_ne {α : Type*} [DecidableEq α] {n : ℕ} {u v : Fin n → α}
    (h : u ≠ v) : firstMismatch u v = (firstDiff u v h).val := by simp [firstMismatch, h]

/-- For equal vectors, `firstMismatch` equals the vector length `n`. -/
theorem firstMismatch_eq_of_eq {α : Type*} [DecidableEq α] {n : ℕ} {u v : Fin n → α}
    (h : u = v) : firstMismatch u v = n := by simp [firstMismatch, h]

/-- `firstMismatch u v` never exceeds the vector length `n`. -/
theorem firstMismatch_le {α : Type*} [DecidableEq α] {n : ℕ} (u v : Fin n → α) :
    firstMismatch u v ≤ n := by
  by_cases h : u ≠ v
  · rw [firstMismatch_eq_of_ne h]
    exact (firstDiff u v h).isLt.le
  · rw [firstMismatch_eq_of_eq (not_ne_iff.mp h)]

/-- Prefixes of length `k ≤ firstMismatch u v` of `List.ofFn u` and `List.ofFn v` coincide. -/
theorem take_ofFn_eq_of_le_firstMismatch {α : Type*} [DecidableEq α] {n k : ℕ}
    {u v : Fin n → α} (hk : k ≤ firstMismatch u v) :
    (List.ofFn u).take k = (List.ofFn v).take k := by
  have hkn : k ≤ n := hk.trans (firstMismatch_le u v)
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  have hik : i < k := by
    simp only [List.length_take, List.length_ofFn] at hi₁
    omega
  simp only [List.getElem_take, List.getElem_ofFn]
  have hi := lt_of_lt_of_le hik hk
  by_cases h : u ≠ v
  · rw [firstMismatch_eq_of_ne h] at hi
    exact eq_of_lt_firstDiff h (Fin.lt_def.mpr hi)
  · exact congrFun (not_ne_iff.mp h) ⟨i, lt_of_lt_of_le hik hkn⟩

end Mismatch

/-! ### Generic online history, tree-code pointer-jumping, and protocol lifting -/

section OnlineHistory

/-- Generic online party-history recursion shared by Sections 4 and 5. -/
def iterHistory {α σ : Type*} (step : List α → List α → α)
    (decode : ∀ k, (Fin k → σ) → List α) : ∀ k, (Fin k → σ) → (Fin k → α)
  | 0, _ => Fin.elim0
  | k + 1, recv =>
    let prevRecv : Fin k → σ := recv ∘ Fin.castLE (Nat.le_succ k)
    let prev := iterHistory step decode k prevRecv
    Fin.snoc prev (step (List.ofFn prev) (decode k prevRecv))

/-- Restricting `iterHistory` to a prefix `k₁ ≤ k₂` commutes with `Fin.castLE`. -/
theorem iterHistory_castLE {α σ : Type*} (step : List α → List α → α)
    (decode : ∀ k, (Fin k → σ) → List α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (recv : Fin k₂ → σ) :
    iterHistory step decode k₂ recv ∘ Fin.castLE h =
      iterHistory step decode k₁ (recv ∘ Fin.castLE h) := by
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rfl
    · have hle : k₁ ≤ k := Nat.le_of_lt_succ hlt
      funext i
      rw [Function.comp_apply, show Fin.castLE h i = (Fin.castLE hle i).castSucc from rfl,
        iterHistory, Fin.snoc_castSucc]
      exact congrFun (ih hle (recv ∘ Fin.castLE (Nat.le_succ k))) i

/-- Coordinate `k` of `iterHistory` applies `step` to the length-`k` prefix and decoded input. -/
theorem iterHistory_apply {α σ : Type*} (step : List α → List α → α)
    (decode : ∀ k, (Fin k → σ) → List α) {n : ℕ} (recv : Fin n → σ) (k : Fin n) :
    iterHistory step decode n recv k =
      step ((List.ofFn (iterHistory step decode n recv)).take k.val)
        (decode k.val (recv ∘ Fin.castLE k.isLt.le)) := by
  have h1 := congrFun (iterHistory_castLE step decode (Nat.succ_le_of_lt k.isLt) recv)
    (Fin.last k.val)
  have h2 := iterHistory_castLE step decode k.isLt.le recv
  have hlast : Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val) = k := Fin.ext rfl
  have h3 : (recv ∘ Fin.castLE (Nat.succ_le_of_lt k.isLt)) ∘ Fin.castLE (Nat.le_succ k.val) =
      recv ∘ Fin.castLE k.isLt.le := rfl
  have htake : List.ofFn (iterHistory step decode n recv ∘ Fin.castLE k.isLt.le) =
      (List.ofFn (iterHistory step decode n recv)).take k.val :=
    Fin.ofFn_take_eq_take_ofFn k.isLt.le (iterHistory step decode n recv)
  simpa only [Function.comp_apply, hlast, iterHistory, Fin.snoc_last, h3, ← h2, htake] using h1

/-- If `step` preserves `dec _ ⊆ E_own`, then every prefix of `iterHistory` decodes into `E_own`.
-/
theorem iterHistory_decode_subset {α σ : Type*} {T R : ℕ} (dec : List α → Finset (TreeEdge T))
    (hdec_nil : dec [] = ∅) (step : List α → List α → α) (decode : ∀ k, (Fin k → σ) → List α)
    {E_own : Finset (TreeEdge T)}
    (hstep : ∀ xs ys, xs.length < R → dec xs ⊆ E_own → dec (xs ++ [step xs ys]) ⊆ E_own)
    (recv : Fin R → σ) (r : ℕ) :
    dec ((List.ofFn (iterHistory step decode R recv)).take r) ⊆ E_own := by
  induction r with
  | zero => simp [hdec_nil]
  | succ r ih =>
    rcases lt_or_ge r R with hr | hge
    · have hlen_lt : ((List.ofFn (iterHistory step decode R recv)).take r).length < R := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left hr.le]
        exact hr
      rw [List.take_succ_eq_append_getElem (by simpa using hr), List.getElem_ofFn,
        iterHistory_apply]
      exact hstep _ _ hlen_lt ih
    · have hlen1 : (List.ofFn (iterHistory step decode R recv)).length ≤ r + 1 := by
        rw [List.length_ofFn]
        omega
      have hlen0 : (List.ofFn (iterHistory step decode R recv)).length ≤ r := by
        rw [List.length_ofFn]
        exact hge
      rw [List.take_of_length_le hlen1]
      rwa [List.take_of_length_le hlen0] at ih

/-- Generic tree-code-encoded alternating pointer-jumping protocol shared by Sections 4 and 5. -/
def treeCodePJ {α σ : Type*} (T R : ℕ) (TC : TreeCode α σ)
    (dec : List α → Finset (TreeEdge T))
    (step : Bool → Finset (TreeEdge T) → List α → List α → α)
    (D : ∀ n, (Fin n → σ) → (Fin n → α)) :
    AlternatingNoisyProtocol (Finset (TreeEdge T)) (Finset (TreeEdge T)) σ (TreeNode T) R where
  aliceSend k E_A bobRecv :=
    let prev := iterHistory (step true E_A) (fun n r => List.ofFn (D n r)) k.val bobRecv
    TC.edgeLabel (List.ofFn prev) (step true E_A (List.ofFn prev) (List.ofFn (D k.val bobRecv)))
  bobSend k E_B aliceRecv :=
    let prev := iterHistory (step false E_B) (fun n r => List.ofFn (D n r)) k.val aliceRecv
    TC.edgeLabel (List.ofFn prev) (step false E_B (List.ofFn prev) (List.ofFn (D k.val aliceRecv)))
  aliceOutput E_A bobRecv :=
    maxVertex (dec (List.ofFn (iterHistory (step true E_A)
        (fun n r => List.ofFn (D n r)) R bobRecv)) ∪
      (dec (List.ofFn (D R bobRecv))).filter TreeEdge.IsBobEdge)
  bobOutput E_B aliceRecv :=
    maxVertex ((dec (List.ofFn (D R aliceRecv))).filter TreeEdge.IsAliceEdge ∪
      dec (List.ofFn (iterHistory (step false E_B) (fun n r => List.ofFn (D n r)) R aliceRecv)))

private theorem iterHistory_edgeLabel_eq {α σ : Type*} {R : ℕ} (TC : TreeCode α σ)
    (step : List α → List α → α) (D : ∀ n, (Fin n → σ) → (Fin n → α))
    (recv : Fin R → σ) (s : Fin R) :
    TC.edgeLabel
        (List.ofFn (iterHistory step (fun n r => List.ofFn (D n r)) s.val
          (recv ∘ Fin.castLE s.isLt.le)))
        (step (List.ofFn (iterHistory step (fun n r => List.ofFn (D n r)) s.val
            (recv ∘ Fin.castLE s.isLt.le)))
          (List.ofFn (D s.val (recv ∘ Fin.castLE s.isLt.le)))) =
      TC.encodeVec (iterHistory step (fun n r => List.ofFn (D n r)) R recv) s := by
  rw [encodeVec_apply, iterHistory_apply,
    ← (Fin.ofFn_take_eq_take_ofFn s.isLt.le _ :
      List.ofFn (_ ∘ Fin.castLE s.isLt.le) = _),
    ← iterHistory_castLE _ _ s.isLt.le recv]
  rfl

/-- Both parties' sent transcripts in `treeCodePJ` equal tree-code encodings of their online
histories. -/
theorem treeCodePJ_sent_eq_encodeVec {α σ : Type*} {T R : ℕ} (TC : TreeCode α σ)
    (dec : List α → Finset (TreeEdge T))
    (step : Bool → Finset (TreeEdge T) → List α → List α → α)
    (D : ∀ n, (Fin n → σ) → (Fin n → α)) (ch : CausalChannel σ (2 * R))
    (E_A E_B : Finset (TreeEdge T)) :
    let exec := (treeCodePJ T R TC dec step D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    (fun s : Fin R => exec.sent ⟨2 * s.val, by omega⟩) =
        TC.encodeVec (iterHistory (step true E_A) (fun n r => List.ofFn (D n r)) R bRecv) ∧
      (fun s : Fin R => exec.sent ⟨2 * s.val + 1, by omega⟩) =
        TC.encodeVec (iterHistory (step false E_B) (fun n r => List.ofFn (D n r)) R aRecv) := by
  intro exec aRecv bRecv
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_sent_even]
    exact iterHistory_edgeLabel_eq TC (step true E_A) D bRecv s
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_sent_odd]
    exact iterHistory_edgeLabel_eq TC (step false E_B) D aRecv s

/-- Shared output-correctness finish for `treeCodePJ` once `tT ≤ mR`. -/
theorem treeCodePJ_outputs_eq {α σ : Type*} [DecidableEq α] {T R : ℕ} (TC : TreeCode α σ)
    (dec : List α → Finset (TreeEdge T)) (hcons : ∀ xs, IsConsistent (dec xs))
    (hmono : ∀ (xs : List α) {i j : ℕ}, i ≤ j → dec (xs.take i) ⊆ dec (xs.take j))
    (step : Bool → Finset (TreeEdge T) → List α → List α → α)
    (D : ∀ n, (Fin n → σ) → (Fin n → α)) (ch : CausalChannel σ (2 * R))
    {E_A E_B : Finset (TreeEdge T)} (hAP : ∀ e ∈ E_A, e.IsAliceEdge)
    (hBP : ∀ e ∈ E_B, e.IsBobEdge) (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf) :
    let exec := (treeCodePJ T R TC dec step D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    let aHist := iterHistory (step true E_A) (fun n r => List.ofFn (D n r)) R bRecv
    let bHist := iterHistory (step false E_B) (fun n r => List.ofFn (D n r)) R aRecv
    let tT := progressTime dec (maxVertex (E_A ∪ E_B)) hvLeaf aHist bHist T
    dec (List.ofFn aHist) ⊆ E_A → dec (List.ofFn bHist) ⊆ E_B →
      tT ≤ min (firstMismatch (D R bRecv) bHist) (firstMismatch (D R aRecv) aHist) →
      exec.aliceOut = maxVertex (E_A ∪ E_B) ∧ exec.bobOut = maxVertex (E_A ∪ E_B) := by
  intro exec aRecv bRecv aHist bHist tT hsubA hsubB hmR_ge
  have htT_le : tT ≤ R := hmR_ge.trans ((min_le_left _ _).trans (firstMismatch_le _ _))
  obtain ⟨hA, hB⟩ := pathEdge_party_mem_of_progressTime hmono le_rfl htT_le le_rfl
  refine ⟨?_, ?_⟩
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_aliceOut]
    exact decoded_output_eq_leaf dec hcons hmono (isAlice := true) hAP hsubA
      (take_ofFn_eq_of_le_firstMismatch (hmR_ge.trans (min_le_left _ _))) hA hB
  · rw [AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut]
    dsimp only [treeCodePJ]
    rw [Finset.union_comm]
    exact decoded_output_eq_leaf dec hcons hmono (isAlice := false) hBP hsubB
      (take_ofFn_eq_of_le_firstMismatch (hmR_ge.trans (min_le_right _ _))) hB hA

/-- Lift any alternating pointer-jumping noisy protocol to simulate `p : Protocol X Y Z`. -/
def liftPJProtocol {X Y Z σ : Type*} (p : Protocol X Y Z) {R : ℕ}
    (Q : AlternatingNoisyProtocol (Finset (TreeEdge (2 * p.depth)))
      (Finset (TreeEdge (2 * p.depth))) σ (TreeNode (2 * p.depth)) R) :
    AlternatingNoisyProtocol X Y σ Z R where
  aliceSend k x r := Q.aliceSend k (aliceEdgeSet p x) r
  bobSend k y r := Q.bobSend k (bobEdgeSet p y) r
  aliceOutput x r := leafOutput p (Q.aliceOutput (aliceEdgeSet p x) r)
  bobOutput y r := leafOutput p (Q.bobOutput (bobEdgeSet p y) r)

/-- Running `liftPJProtocol p Q` matches running `Q` on `aliceEdgeSet p x` and `bobEdgeSet p y`. -/
theorem liftPJProtocol_run_eq {X Y Z σ : Type*} (p : Protocol X Y Z) {R : ℕ}
    (Q : AlternatingNoisyProtocol (Finset (TreeEdge (2 * p.depth)))
      (Finset (TreeEdge (2 * p.depth))) σ (TreeNode (2 * p.depth)) R)
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y) :
    let exS := (liftPJProtocol p Q).toNoisyProtocol.run ch x y
    let exP := Q.toNoisyProtocol.run ch (aliceEdgeSet p x) (bobEdgeSet p y)
    exS.sent = exP.sent ∧ exS.received = exP.received ∧
      exS.aliceOut = leafOutput p exP.aliceOut ∧ exS.bobOut = leafOutput p exP.bobOut := by
  intro exS exP
  let P := (liftPJProtocol p Q).toNoisyProtocol
  let chC : CausalChannel σ (2 * R) := ⟨fun t _ => exP.received t⟩
  have hrecC : ∀ t, (P.run chC x y).received t = exP.received t :=
    fun t => NoisyProtocol.run_received_apply P chC x y t
  have hsent : ∀ t : Fin (2 * R), exP.sent t =
      if P.speaker t then P.aliceSend t x fun j => exP.received j.val
      else P.bobSend t y fun j => exP.received j.val := by
    intro t
    have h1 := NoisyProtocol.run_sent_apply P chC x y t
    simp only [hrecC] at h1
    rw [← h1]
    let s : Fin R := ⟨t.val / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one t.val with hev | hodd
    · have ht : t = ⟨2 * s.val, by omega⟩ := Fin.ext (by
        dsimp only [s]
        omega)
      rw [ht]
      dsimp only [exP, P]
      rw [AlternatingNoisyProtocol.toNoisyProtocol_run_sent_even,
        AlternatingNoisyProtocol.toNoisyProtocol_run_sent_even]
      exact congrArg (Q.aliceSend s (aliceEdgeSet p x)) (funext fun m => (hrecC _).symm)
    · have ht : t = ⟨2 * s.val + 1, by omega⟩ := Fin.ext (by
        dsimp only [s]
        omega)
      rw [ht]
      dsimp only [exP, P]
      rw [AlternatingNoisyProtocol.toNoisyProtocol_run_sent_odd,
        AlternatingNoisyProtocol.toNoisyProtocol_run_sent_odd]
      exact congrArg (Q.bobSend s (bobEdgeSet p y)) (funext fun m => (hrecC _).symm)
  obtain ⟨hs, hr⟩ := NoisyProtocol.run_eq_of_eq P ch x y hsent
    (fun t => NoisyProtocol.run_received_apply Q.toNoisyProtocol ch _ _ t)
  refine ⟨hs, hr, ?_, ?_⟩
  · dsimp only [exS, exP]
    rw [AlternatingNoisyProtocol.toNoisyProtocol_run_aliceOut,
      AlternatingNoisyProtocol.toNoisyProtocol_run_aliceOut]
    exact congrArg (fun f => leafOutput p (Q.aliceOutput (aliceEdgeSet p x) f))
      (funext fun _ => congrFun hr _)
  · dsimp only [exS, exP]
    rw [AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut,
      AlternatingNoisyProtocol.toNoisyProtocol_run_bobOut]
    exact congrArg (fun f => leafOutput p (Q.bobOutput (bobEdgeSet p y) f))
      (funext fun _ => congrFun hr _)

end OnlineHistory

/-! ### Two-way weighted macro-round interval cost -/

section IntervalCost

/-- Two-way weighted cost across macro-rounds `s ∈ [i, j)` (unifying symbol and block corruptions).
-/
def intervalCost {R : ℕ} (cost : Fin (2 * R) → ℕ) (i j : ℕ) : ℕ :=
  ∑ s : Fin R, if i ≤ s.val ∧ s.val < j then
    cost ⟨2 * s.val, by omega⟩ + cost ⟨2 * s.val + 1, by omega⟩
  else 0

/-- Explicit sum formula for `intervalCost`. -/
@[scoped grind =]
theorem intervalCost_eq {R : ℕ} (cost : Fin (2 * R) → ℕ) (i j : ℕ) :
    intervalCost cost i j =
      ∑ s : Fin R, if i ≤ s.val ∧ s.val < j then
        cost ⟨2 * s.val, by omega⟩ + cost ⟨2 * s.val + 1, by omega⟩
      else 0 := by rfl

/-- An empty macro-round interval (`j ≤ i`) has zero `intervalCost`. -/
@[simp, scoped grind =]
theorem intervalCost_of_ge {R : ℕ} (cost : Fin (2 * R) → ℕ) {i j : ℕ} (h : j ≤ i) :
    intervalCost cost i j = 0 :=
  Finset.sum_eq_zero fun s _ => by simp [show ¬(i ≤ s.val ∧ s.val < j) by omega]

/-- `intervalCost` is additive over adjacent intervals `[i, k)` and `[k, j)`. -/
theorem intervalCost_add {R : ℕ} (cost : Fin (2 * R) → ℕ) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    intervalCost cost i k + intervalCost cost k j = intervalCost cost i j := by
  unfold intervalCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : i ≤ s.val ∧ s.val < k
  · simp [h1, show i ≤ s.val ∧ s.val < j by omega]
  · by_cases h2 : k ≤ s.val ∧ s.val < j
    · simp [h2, show i ≤ s.val ∧ s.val < j by omega]
    · simp [h1, h2, show ¬(i ≤ s.val ∧ s.val < j) by omega]

/-- `intervalCost` is monotone in its right endpoint. -/
theorem intervalCost_mono_right {R : ℕ} (cost : Fin (2 * R) → ℕ) {i j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    intervalCost cost i j₁ ≤ intervalCost cost i j₂ := by
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> omega

/-- The full-range `[0, R)` interval cost equals the total cost over all `2 * R` rounds. -/
@[simp, scoped grind =]
theorem intervalCost_zero_full {R : ℕ} (cost : Fin (2 * R) → ℕ) :
    intervalCost cost 0 R = ∑ t : Fin (2 * R), cost t := by
  unfold intervalCost
  have hall : ∀ s : Fin R, 0 ≤ s.val ∧ s.val < R := fun s => ⟨Nat.zero_le _, s.isLt⟩
  simp only [hall, and_self, ↓reduceIte, Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun t : Fin (2 * R) => t.val % 2 = 0)]
  congr 1
  · exact (Cslib.ForMathlib.Fin.sum_filter_mod_two_eq_sum_fin 0 (by decide) cost).symm
  · rw [← Cslib.ForMathlib.Fin.sum_filter_mod_two_eq_sum_fin 1 (by decide) cost]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, mem_univ, true_and]
    omega

/-- Any single-party (`b = 0` even or `b = 1` odd) suffix cost over `[j, r)` is bounded by the
two-way `intervalCost cost j r`. -/
theorem sum_suffix_parity_le_intervalCost {R r : ℕ} (hr : r ≤ R) (cost : Fin (2 * R) → ℕ)
    (b : ℕ) (hb : b < 2) (j : ℕ) :
    (∑ s ∈ univ.filter (fun s : Fin r => j ≤ s.val), cost ⟨2 * s.val + b, by omega⟩) ≤
      intervalCost cost j r := by
  have hreidx :
      (∑ s : Fin r, if j ≤ s.val then cost ⟨2 * s.val + b, by omega⟩ else 0) =
        ∑ s : Fin R, if s.val < r then
          (if j ≤ s.val then cost ⟨2 * s.val + b, by omega⟩ else 0) else 0 :=
    (Fin.sum_ite_lt_eq_sum_fin hr
      (fun s : Fin R => if j ≤ s.val then cost ⟨2 * s.val + b, by omega⟩ else 0)).symm
  rw [Finset.sum_filter, hreidx]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h1 : s.val < r <;> by_cases h2 : j ≤ s.val
  · match b, hb with
    | 0, _ | 1, _ => simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end IntervalCost

/-! ### Inline boundary witnesses -/

-- Witness (boundary): `firstMismatch` returns `n` on equal vectors and `1` on a second-entry
-- mismatch; `intervalCost` vanishes on empty ranges and sums all rounds on `[0, R)`.
private example :
    let u : Fin 2 → Bool := fun _ => false
    let v : Fin 2 → Bool := fun i => decide (i.val = 1)
    let cost : Fin (2 * 2) → ℕ := fun t => t.val + 1
    firstMismatch u u = 2 ∧ firstMismatch u v = 1 ∧
      intervalCost cost 2 1 = 0 ∧ intervalCost cost 0 2 = 10 := by
  intro u v cost
  have hne : u ≠ v := fun h => by
    have h1 := congrFun h 1
    simp [u, v] at h1
  have hfd : firstDiff u v hne = 1 := by
    rw [firstDiff_eq_iff]
    refine ⟨by simp [u, v], fun j hj => ?_⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp [u, v]
  refine ⟨firstMismatch_eq_of_eq rfl, ?_, intervalCost_of_ge cost (by decide), ?_⟩
  · rw [firstMismatch_eq_of_ne hne, hfd]
    rfl
  · rw [intervalCost_zero_full]
    decide

end Cslib.Communication.InteractiveCoding
