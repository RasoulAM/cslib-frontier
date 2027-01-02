/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding
public import CslibFrontier.Computability.Communication.InteractiveCoding.Model
public import CslibFrontier.Computability.Communication.InteractiveCoding.TreeCodePJ
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Foundations.Data.Code.TreeCode.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Code.TreeCode.Decoding
import CslibFrontier.Foundations.Data.Code.TreeCode.Existence
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Tactic.Positivity

/-!
# Braverman-Rao Section 4 polynomial-alphabet `(1/4 - ε)`-resilient simulation

This module formalizes the polynomial-alphabet warmup interactive coding protocol of Braverman and
Rao [BravermanRao2014, Section 4] over `EdgeOp R` (`|(EdgeOp R)| = (R + 1) * 7`), building on the
generic tree-code pointer-jumping combinators in
`CslibFrontier.Computability.Communication.InteractiveCoding.TreeCodePJ`.

## Main definitions

* `Cslib.Communication.InteractiveCoding.polyNextOp`, `polyPJProtocol`, `polySimProtocol`:
  Section 4 single-step selector and simulation protocols.

## Main results

* `Cslib.Communication.InteractiveCoding.polyPJProtocol_correct`: Section 4 pointer-jumping
  resilience under `corruptions < (δ / 2) * (R - T)` [BravermanRao2014, Section 4, Lemmas 4-6].
* `Cslib.Communication.InteractiveCoding.polySimProtocol_correct`: Section 4 simulation correctness
  for arbitrary `Cslib.Communication.Protocol`.
* `Cslib.Communication.InteractiveCoding.exists_polyAlphabet_interactiveCoding`: polynomial-alphabet
  `(1/4 - ε)`-resilient simulation of any deterministic protocol [BravermanRao2014, Section 4].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 4, Lemmas 4-6 (pp. 3-6).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (v1.3, pp. 12-16).
* In-repo tree-code definitions, decoding, and existence from
  `CslibFrontier.Foundations.Data.Code.TreeCode.Basic`,
  `CslibFrontier.Foundations.Data.Code.NearestDecoding`,
  `CslibFrontier.Foundations.Data.Code.TreeCode.Decoding`, and
  `CslibFrontier.Foundations.Data.Code.TreeCode.Existence` (Samuel Schlesinger), noisy protocol
  model from `CslibFrontier.Computability.Communication.InteractiveCoding.Model` (Samuel
  Schlesinger), sequential edge encoding from
  `CslibFrontier.Computability.Communication.InteractiveCoding.EdgeEncoding` (Samuel Schlesinger),
  and tree-code pointer-jumping combinators from
  `CslibFrontier.Computability.Communication.InteractiveCoding.TreeCodePJ` (Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset Cslib.Code Cslib.Code.TreeCode

/-! ### Section 4 macro-round corruption accounting -/

section MacroCorruptions

variable {σ Z : Type*}

private def macroCorruptions [DecidableEq σ] {R : ℕ} (exec : Execution σ Z (2 * R)) (i j : ℕ) :
    ℕ :=
  intervalCost (fun t => if exec.sent t ≠ exec.received t then 1 else 0) i j

private theorem macroCorruptions_zero_full [DecidableEq σ] {R : ℕ} (exec : Execution σ Z (2 * R)) :
    macroCorruptions exec 0 R = exec.corruptions := by
  rw [macroCorruptions, intervalCost_zero_full, Execution.corruptions_eq, hammingDist,
    Finset.card_filter]

private theorem suffixHammingDist_even_le_macroCorruptions [DecidableEq σ] {R r : ℕ} (hr : r ≤ R)
    (exec : Execution σ Z (2 * R)) (j : ℕ) :
    suffixHammingDist (fun s : Fin r => exec.sent ⟨2 * s.val, by omega⟩)
      (fun s : Fin r => exec.received ⟨2 * s.val, by omega⟩) j ≤ macroCorruptions exec j r := by
  rw [suffixHammingDist_eq_sum_filter]
  exact sum_suffix_parity_le_intervalCost hr
    (fun t => if exec.sent t ≠ exec.received t then 1 else 0) 0 (by decide) j

private theorem suffixHammingDist_odd_le_macroCorruptions [DecidableEq σ] {R r : ℕ} (hr : r ≤ R)
    (exec : Execution σ Z (2 * R)) (j : ℕ) :
    suffixHammingDist (fun s : Fin r => exec.sent ⟨2 * s.val + 1, by omega⟩)
      (fun s : Fin r => exec.received ⟨2 * s.val + 1, by omega⟩) j ≤ macroCorruptions exec j r := by
  rw [suffixHammingDist_eq_sum_filter]
  exact sum_suffix_parity_le_intervalCost hr
    (fun t => if exec.sent t ≠ exec.received t then 1 else 0) 1 (by decide) j

end MacroCorruptions

/-! ### Section 4 polynomial-alphabet simulation protocol -/

section PolyProtocol

variable {σ : Type*}

/-- Select the next Section 4 `EdgeOp R` for Alice (`true`) or Bob (`false`)
[BravermanRao2014, Section 4]. -/
def polyNextOp {T R : ℕ} (isAlice : Bool) (E_own : Finset (TreeEdge T))
    (ownOps otherOps : List (EdgeOp R)) : EdgeOp R :=
  let ownEdges := decodeEdges (T := T) ownOps
  let otherEdges := (decodeEdges (T := T) otherOps).filter (partyPred (!isAlice))
  match findOutgoing E_own (maxVertex (ownEdges ∪ otherEdges)) with
  | none => EdgeOp.idle
  | some e =>
    if h : 2 ≤ e.src.depth then
      let idx := (decodeEdgeRecords (T := T) ownOps).idxOf (some (grandparentEdge e h))
      if hi : idx < R then ⟨some ⟨idx, hi⟩, edgeStepBits e⟩ else EdgeOp.idle
    else ⟨none, edgeStepBits e⟩

/-- Single-step invariant and progress lemma for `polyNextOp`. -/
theorem decodeEdges_append_polyNextOp {T R : ℕ} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    {ownOps otherOps : List (EdgeOp R)} (hlen : ownOps.length < R)
    (hE_par : ∀ e ∈ E_own, partyPred isAlice e)
    (hsub : decodeEdges (T := T) ownOps ⊆ E_own) :
    let op := polyNextOp isAlice E_own ownOps otherOps
    let ownEdges := decodeEdges (T := T) ownOps
    let otherEdges := (decodeEdges (T := T) otherOps).filter (partyPred (!isAlice))
    decodeEdges (T := T) (ownOps ++ [op]) ⊆ E_own ∧
      ∀ e, findOutgoing E_own (maxVertex (ownEdges ∪ otherEdges)) = some e →
        decodeEdges (T := T) (ownOps ++ [op]) = insert e ownEdges := by
  intro op ownEdges otherEdges
  have hcons : IsConsistent (ownEdges ∪ otherEdges) :=
    isConsistent_party_union (isConsistent_decodeEdges ownOps)
      ((isConsistent_decodeEdges otherOps).subset (filter_subset _ _))
      (fun e he => hE_par e (hsub he)) (fun _ he => (mem_filter.mp he).2)
  cases hfind : findOutgoing E_own (maxVertex (ownEdges ∪ otherEdges)) with
  | none =>
    have hop : op = EdgeOp.idle := by
      dsimp only [op, polyNextOp]
      rw [hfind]
    rw [hop, decodeEdges_append_idle]
    exact ⟨hsub, fun _ h => by cases h⟩
  | some e =>
    obtain ⟨heE, hesrc⟩ := mem_and_src_of_findOutgoing hfind
    have hfresh : ∀ e' ∈ ownEdges, e'.src ≠ e.src := fun e' he' =>
      hesrc.symm ▸ maxVertex_no_outgoing hcons (mem_union_left otherEdges he')
    have hins : decodeEdges (T := T) (ownOps ++ [op]) = insert e ownEdges := by
      by_cases h2 : 2 ≤ e.src.depth
      · set g := grandparentEdge e h2
        have hg_own : g ∈ ownEdges := grandparentEdge_mem_own_of_reachable
          (hesrc ▸ reachable_maxVertex _) h2 (hE_par e heE) (fun _ h => (mem_filter.mp h).2)
        set idx := (decodeEdgeRecords (T := T) ownOps).idxOf (some g)
        have hidx_recs : idx < (decodeEdgeRecords (T := T) ownOps).length :=
          List.idxOf_lt_length_of_mem (mem_decodeEdges_iff.mp hg_own)
        have hidx_lt : idx < R := lt_trans (by simpa using hidx_recs) hlen
        have hop : op = ⟨some ⟨idx, hidx_lt⟩, edgeStepBits e⟩ := by
          dsimp only [op, polyNextOp]
          rw [hfind]
          dsimp only
          rw [dite_eq_left h2, dite_eq_left hidx_lt]
        have hget : (decodeEdgeRecords (T := T) ownOps)[idx]? = some (some g) := by
          rw [List.getElem?_eq_getElem hidx_recs, List.getElem_idxOf]
        rw [hop]
        exact (decodeEdges_append_singleton_fresh (T := T) (R := R) (ops := ownOps)
          (op := ⟨some ⟨idx, hidx_lt⟩, edgeStepBits e⟩) (base := g.dst) (e := e)
          (fun h => by cases h) (fun _ hi => ⟨g, Option.some.inj hi ▸ hget, rfl⟩)
          (candidateEdge_grandparent_edgeStepBits e h2) hfresh).2
      · have hop : op = ⟨none, edgeStepBits e⟩ := by
          dsimp only [op, polyNextOp]
          rw [hfind]
          dsimp only
          rw [dite_eq_right h2]
        rw [hop]
        exact (decodeEdges_append_singleton_fresh (T := T) (R := R) (ops := ownOps)
          (op := ⟨none, edgeStepBits e⟩) (base := TreeNode.root T) (e := e) (fun _ => rfl)
          (fun _ hi => by cases hi) (candidateEdge_root_edgeStepBits e (by omega)) hfresh).2
    refine ⟨?_, fun e' he' => ?_⟩
    · rw [hins]
      exact insert_subset heE hsub
    · cases Option.some.inj he'
      exact hins

private def polyPartyHistory {T R : ℕ} (D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)) (isAlice : Bool)
    (E_own : Finset (TreeEdge T)) : ∀ k, (Fin k → σ) → (Fin k → EdgeOp R) :=
  iterHistory (polyNextOp isAlice E_own) (fun n r => List.ofFn (D n r))

/-- Braverman-Rao Section 4 simultaneous-round pointer-jumping protocol [BravermanRao2014,
Section 4]. -/
def polyPJProtocol (T R : ℕ) (TC : TreeCode (EdgeOp R) σ)
    (D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)) :
    AlternatingNoisyProtocol (Finset (TreeEdge T)) (Finset (TreeEdge T)) σ (TreeNode T) R :=
  treeCodePJ T R TC decodeEdges polyNextOp D

/-- Braverman-Rao Section 4 simulation of an arbitrary `Protocol X Y Z`. -/
def polySimProtocol {X Y Z : Type*} (p : Protocol X Y Z) (R : ℕ) (TC : TreeCode (EdgeOp R) σ)
    (D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)) :
    AlternatingNoisyProtocol X Y σ Z R :=
  liftPJProtocol p (polyPJProtocol (2 * p.depth) R TC D)

end PolyProtocol

/-! ### Section 4 analysis: Lemmas 4, 5, 6 and pointer-jumping correctness -/

section PolyAnalysis

variable {σ : Type*} [DecidableEq σ]

private theorem poly_lemma4 {T R : ℕ} {TC : TreeCode (EdgeOp R) σ} {δ : ℝ}
    (hT : TC.HasDistanceUpTo δ R) {D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)}
    (hD : ∀ n ≤ R, Cslib.BitString.IsNearestDecoder (TC.encodeVec (n := n)) (D n))
    (ch : CausalChannel σ (2 * R)) (E_A E_B : Finset (TreeEdge T)) {r : ℕ} (hr : r ≤ R) :
    let exec := (polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    let aOps := polyPartyHistory D true E_A R bRecv
    let bOps := polyPartyHistory D false E_B R aRecv
    let m := min (firstMismatch (D r (bRecv ∘ Fin.castLE hr)) (bOps ∘ Fin.castLE hr))
      (firstMismatch (D r (aRecv ∘ Fin.castLE hr)) (aOps ∘ Fin.castLE hr))
    (δ / 2) * ((r - m : ℕ) : ℝ) ≤ (macroCorruptions exec m r : ℝ) := by
  intro exec aRecv bRecv aOps bOps m
  obtain ⟨hEncA, hEncB⟩ := treeCodePJ_sent_eq_encodeVec TC decodeEdges polyNextOp D ch E_A E_B
  change (fun s => exec.sent ⟨2 * s.val, by omega⟩) = TC.encodeVec aOps at hEncA
  change (fun s => exec.sent ⟨2 * s.val + 1, by omega⟩) = TC.encodeVec bOps at hEncB
  have hbound : ∀ (u : Fin r → EdgeOp R) (recv : Fin r → σ),
      (∀ j, suffixHammingDist (TC.encodeVec u) recv j ≤ macroCorruptions exec j r) →
      (δ / 2) * ((r - firstMismatch (D r recv) u : ℕ) : ℝ) ≤
        (macroCorruptions exec (firstMismatch (D r recv) u) r : ℝ) := by
    intro u recv hle
    by_cases hne : D r recv ≠ u
    · rw [firstMismatch_eq_of_ne hne]
      have h1 := mul_divergenceLen_div_two_le_suffixHammingDist (hT.mono_depth hr) (hD r hr) hne
      have h2 := hle (firstDiff (D r recv) u hne).val
      cast_linarith [h1, h2]
    · rw [firstMismatch_eq_of_eq (not_ne_iff.mp hne)]
      simp
  rcases le_total (firstMismatch (D r (bRecv ∘ Fin.castLE hr)) (bOps ∘ Fin.castLE hr))
      (firstMismatch (D r (aRecv ∘ Fin.castLE hr)) (aOps ∘ Fin.castLE hr)) with hle | hle
  · rw [show m = firstMismatch (D r (bRecv ∘ Fin.castLE hr)) (bOps ∘ Fin.castLE hr) from
      min_eq_left hle]
    refine hbound _ _ fun j => ?_
    rw [encodeVec_comp_castLE, ← hEncB]
    exact suffixHammingDist_odd_le_macroCorruptions hr exec j
  · rw [show m = firstMismatch (D r (aRecv ∘ Fin.castLE hr)) (aOps ∘ Fin.castLE hr) from
      min_eq_right hle]
    refine hbound _ _ fun j => ?_
    rw [encodeVec_comp_castLE, ← hEncA]
    exact suffixHammingDist_even_le_macroCorruptions hr exec j

private theorem poly_step_emits_edge {T R : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {isAlice : Bool} {E_own : Finset (TreeEdge T)} (hC : IsConsistent E_own)
    (hP : ∀ e ∈ E_own, partyPred isAlice e) {ownOps otherOps otherDec : List (EdgeOp R)}
    {k r tPrev : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) (hr : r < R)
    (hownLen : ownOps.length = r) (hsub : decodeEdges (T := T) ownOps ⊆ E_own)
    (heK_E : pathEdge vStar hvLeaf (k - 1) (by omega) ∈ E_own)
    (hagree : otherDec.take tPrev = otherOps.take tPrev)
    (hownPrev : ∀ (j : ℕ) (hj : j < k - 1),
      partyPred isAlice (pathEdge vStar hvLeaf j (by omega)) →
      pathEdge vStar hvLeaf j (by omega) ∈ decodeEdges (T := T) (ownOps.take tPrev))
    (hothPrev : ∀ (j : ℕ) (hj : j < k - 1),
      partyPred (!isAlice) (pathEdge vStar hvLeaf j (by omega)) →
      pathEdge vStar hvLeaf j (by omega) ∈ decodeEdges (T := T) (otherOps.take tPrev)) :
    pathEdge vStar hvLeaf (k - 1) (by omega) ∈
      decodeEdges (T := T) (ownOps ++ [polyNextOp isAlice E_own ownOps otherDec]) := by
  by_cases halready : pathEdge vStar hvLeaf (k - 1) (by omega) ∈ decodeEdges (T := T) ownOps
  · exact decodeEdges_subset_append ownOps _ halready
  · rw [(decodeEdges_append_polyNextOp (hownLen.symm ▸ hr) hP hsub).2 _
      (findOutgoing_maxVertex_eq_pathEdge decodeEdges isConsistent_decodeEdges
        decodeEdges_take_subset hC hP (by omega) hsub heK_E halready hagree hownPrev hothPrev)]
    exact mem_insert_self _ _

private theorem poly_lemma5_core {T R : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {E_A E_B : Finset (TreeEdge T)} (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, partyPred true e) (hBP : ∀ e ∈ E_B, partyPred false e)
    (hR : Reachable (E_A ∪ E_B) vStar) {aOps bOps : Fin R → EdgeOp R} {k r : ℕ}
    {aDec bDec : Fin r → EdgeOp R} (hk1 : 1 ≤ k) (hkT : k ≤ T) (hr : r < R)
    (hsubA : decodeEdges (T := T) ((List.ofFn aOps).take r) ⊆ E_A)
    (hsubB : decodeEdges (T := T) ((List.ofFn bOps).take r) ⊆ E_B)
    (hstepA : aOps ⟨r, hr⟩ = polyNextOp true E_A ((List.ofFn aOps).take r) (List.ofFn bDec))
    (hstepB : bOps ⟨r, hr⟩ = polyNextOp false E_B ((List.ofFn bOps).take r) (List.ofFn aDec))
    (hlt : r + 1 < progressTime decodeEdges vStar hvLeaf aOps bOps k) :
    min (firstMismatch bDec (bOps ∘ Fin.castLE hr.le))
        (firstMismatch aDec (aOps ∘ Fin.castLE hr.le)) <
      progressTime decodeEdges vStar hvLeaf aOps bOps (k - 1) := by
  by_contra hge
  push Not at hge
  set tPrev := progressTime decodeEdges vStar hvLeaf aOps bOps (k - 1)
  have htPrev_le : tPrev ≤ r := hge.trans (le_trans (min_le_left _ _) (firstMismatch_le _ _))
  have hallPrev := (progressTime_le_iff decodeEdges_take_subset (vStar := vStar) (hvLeaf := hvLeaf)
    (aStream := aOps) (bStream := bOps) (by omega : k - 1 ≤ T) (htPrev_le.trans hr.le)).mp le_rfl
  obtain ⟨hA0, hB0⟩ := pathEdge_party_mem_of_progressTime decodeEdges_take_subset
    (vStar := vStar) (hvLeaf := hvLeaf) (aStream := aOps) (bStream := bOps)
    (by omega : k - 1 ≤ T) (htPrev_le.trans hr.le) le_rfl
  have htake : ∀ f : Fin R → EdgeOp R,
      ((List.ofFn f).take r).take tPrev = (List.ofFn f).take tPrev :=
    fun f => by rw [List.take_take, Nat.min_eq_left htPrev_le]
  have hmemP := pathEdge_mem_party_of_reachable hvLeaf hR hAP hBP (j := k - 1) (by omega)
  refine hlt.not_ge ((progressTime_le_iff decodeEdges_take_subset (vStar := vStar)
    (hvLeaf := hvLeaf) (aStream := aOps) (bStream := bOps) hkT hr).mpr fun j hj => ?_)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < (k - 1) + 1)) with hjlt | rfl
  · have hp := hallPrev j hjlt
    split_ifs at hp ⊢ <;> exact decodeEdges_take_subset _ (by omega : tPrev ≤ r + 1) hp
  · rcases Nat.mod_two_eq_zero_or_one (k - 1) with heven | hodd
    · rw [ite_eq_left heven, List.take_succ_eq_append_getElem (by simpa using hr),
        List.getElem_ofFn, hstepA]
      exact poly_step_emits_edge (isAlice := true) hAC hAP hk1 hkT hr
        (by rw [List.length_take, List.length_ofFn, Nat.min_eq_left hr.le]) hsubA (hmemP.1 heven)
        ((Fin.ofFn_take_eq_take_ofFn hr.le bOps) ▸
          take_ofFn_eq_of_le_firstMismatch (hge.trans (min_le_left _ _)))
        (fun i hi hp => htake aOps ▸ hA0 i hi hp) (fun i hi hp => htake bOps ▸ hB0 i hi hp)
    · rw [ite_eq_right (by omega : (k - 1) % 2 ≠ 0),
        List.take_succ_eq_append_getElem (by simpa using hr), List.getElem_ofFn, hstepB]
      exact poly_step_emits_edge (isAlice := false) hBC hBP hk1 hkT hr
        (by rw [List.length_take, List.length_ofFn, Nat.min_eq_left hr.le]) hsubB
        (hmemP.2 (by omega))
        ((Fin.ofFn_take_eq_take_ofFn hr.le aOps) ▸
          take_ofFn_eq_of_le_firstMismatch (hge.trans (min_le_right _ _)))
        (fun i hi hp => htake bOps ▸ hB0 i hi hp) (fun i hi hp => htake aOps ▸ hA0 i hi hp)

private theorem poly_lemma6 {T R : ℕ} {TC : TreeCode (EdgeOp R) σ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : TC.HasDistanceUpTo δ R) {D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)}
    (hD : ∀ n ≤ R, Cslib.BitString.IsNearestDecoder (TC.encodeVec (n := n)) (D n))
    (ch : CausalChannel σ (2 * R)) {E_A E_B : Finset (TreeEdge T)}
    (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge)
    (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf) :
    let exec := (polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B
    let aRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val, by omega⟩
    let bRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
    let aOps := polyPartyHistory D true E_A R bRecv
    let bOps := polyPartyHistory D false E_B R aRecv
    ∀ r ≤ R, ∀ k ≤ T, r < progressTime decodeEdges (maxVertex (E_A ∪ E_B)) hvLeaf aOps bOps k →
      (δ / 2) * ((r : ℝ) - (k : ℝ)) ≤ (macroCorruptions exec 0 r : ℝ) := by
  intro exec aRecv bRecv aOps bOps r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr k hkT hlt
    rcases r with _ | s
    · have h0 : (δ / 2) * ((0 : ℝ) - (k : ℝ)) ≤ 0 := by nlinarith
      simpa using h0.trans (Nat.cast_nonneg (macroCorruptions exec 0 0))
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at hlt
      have hs : s < R := hr
      set m := min (firstMismatch (D s (bRecv ∘ Fin.castLE hs.le)) (bOps ∘ Fin.castLE hs.le))
        (firstMismatch (D s (aRecv ∘ Fin.castLE hs.le)) (aOps ∘ Fin.castLE hs.le))
      have hm_le : m ≤ s := le_trans (min_le_left _ _) (firstMismatch_le _ _)
      have hm_lt := poly_lemma5_core hAC hBC hAP hBP (reachable_maxVertex (E_A ∪ E_B)) hk1 hkT hs
        (iterHistory_decode_subset decodeEdges decodeEdges_nil (polyNextOp true E_A)
          (fun n r => List.ofFn (D n r))
          (fun _ _ hl hs => (decodeEdges_append_polyNextOp hl hAP hs).1) bRecv s)
        (iterHistory_decode_subset decodeEdges decodeEdges_nil (polyNextOp false E_B)
          (fun n r => List.ofFn (D n r))
          (fun _ _ hl hs => (decodeEdges_append_polyNextOp hl hBP hs).1) aRecv s)
        (iterHistory_apply (polyNextOp true E_A) (fun n r => List.ofFn (D n r)) bRecv ⟨s, hs⟩)
        (iterHistory_apply (polyNextOp false E_B) (fun n r => List.ofFn (D n r)) aRecv ⟨s, hs⟩)
        hlt
      have hih := ih m (Nat.lt_succ_of_le hm_le) (hm_le.trans hs.le) (k - 1) (by omega) hm_lt
      have hl4 : (δ / 2) * ((s - m : ℕ) : ℝ) ≤ (macroCorruptions exec m s : ℝ) :=
        poly_lemma4 hT hD ch E_A E_B hs.le
      have hnat : macroCorruptions exec 0 m + macroCorruptions exec m s ≤
          macroCorruptions exec 0 (s + 1) :=
        intervalCost_add _ (Nat.zero_le m) hm_le ▸
          intervalCost_mono_right _ (i := 0) (Nat.le_succ s)
      rw [Nat.cast_sub hk1] at hih
      rw [Nat.cast_sub hm_le] at hl4
      cast_linarith [hih, hl4, hnat]

/-- **Braverman-Rao Section 4 pointer-jumping resilience** [BravermanRao2014, Section 4,
Lemmas 4-6]. -/
theorem polyPJProtocol_correct {T R : ℕ} {TC : TreeCode (EdgeOp R) σ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : TC.HasDistanceUpTo δ R) {D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)}
    (hD : ∀ n ≤ R, Cslib.BitString.IsNearestDecoder (TC.encodeVec (n := n)) (D n))
    (ch : CausalChannel σ (2 * R)) {E_A E_B : Finset (TreeEdge T)}
    (hAC : IsConsistent E_A) (hBC : IsConsistent E_B)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge)
    (hvLeaf : (maxVertex (E_A ∪ E_B)).IsLeaf)
    (hcor : (((polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B).corruptions : ℝ) <
      (δ / 2) * ((R : ℝ) - (T : ℝ))) :
    ((polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B).aliceOut = maxVertex (E_A ∪ E_B) ∧
      ((polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B).bobOut =
        maxVertex (E_A ∪ E_B) := by
  set exec := (polyPJProtocol T R TC D).toNoisyProtocol.run ch E_A E_B
  set aRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val, by omega⟩
  set bRecv : Fin R → σ := fun s => exec.received ⟨2 * s.val + 1, by omega⟩
  set aOps := polyPartyHistory D true E_A R bRecv
  set bOps := polyPartyHistory D false E_B R aRecv
  set tT := progressTime decodeEdges (maxVertex (E_A ∪ E_B)) hvLeaf aOps bOps T
  set mR := min (firstMismatch (D R bRecv) bOps) (firstMismatch (D R aRecv) aOps)
  have hmR_ge : tT ≤ mR := by
    by_contra hlt
    have hmR_le : mR ≤ R := le_trans (min_le_left _ _) (firstMismatch_le _ _)
    have hl6 := poly_lemma6 hδ hT hD ch hAC hBC hAP hBP hvLeaf mR hmR_le T le_rfl (not_le.mp hlt)
    have hl4 : (δ / 2) * ((R - mR : ℕ) : ℝ) ≤ (macroCorruptions exec mR R : ℝ) :=
      poly_lemma4 hT hD ch E_A E_B le_rfl
    have hadd : macroCorruptions exec 0 mR + macroCorruptions exec mR R = exec.corruptions :=
      macroCorruptions_zero_full exec ▸ intervalCost_add _ (Nat.zero_le mR) hmR_le
    rw [Nat.cast_sub hmR_le] at hl4
    cast_linarith [hl6, hl4, hadd, hcor]
  have hsubA := iterHistory_decode_subset decodeEdges decodeEdges_nil (polyNextOp true E_A)
    (fun n r => List.ofFn (D n r))
    (fun _ _ hl hs => (decodeEdges_append_polyNextOp hl hAP hs).1) bRecv R
  have hsubB := iterHistory_decode_subset decodeEdges decodeEdges_nil (polyNextOp false E_B)
    (fun n r => List.ofFn (D n r))
    (fun _ _ hl hs => (decodeEdges_append_polyNextOp hl hBP hs).1) aRecv R
  rw [List.take_of_length_le (by simp)] at hsubA hsubB
  exact treeCodePJ_outputs_eq TC decodeEdges isConsistent_decodeEdges decodeEdges_take_subset
    polyNextOp D ch hAP hBP hvLeaf hsubA hsubB hmR_ge

/-- **Section 4 deterministic protocol simulation correctness**. -/
theorem polySimProtocol_correct {X Y Z : Type*} (p : Protocol X Y Z) {R : ℕ}
    {TC : TreeCode (EdgeOp R) σ} {δ : ℝ} (hδ : 0 ≤ δ) (hT : TC.HasDistanceUpTo δ R)
    {D : ∀ n, (Fin n → σ) → (Fin n → EdgeOp R)}
    (hD : ∀ n ≤ R, Cslib.BitString.IsNearestDecoder (TC.encodeVec (n := n)) (D n))
    (ch : CausalChannel σ (2 * R)) (x : X) (y : Y)
    (hcor : (((polySimProtocol p R TC D).toNoisyProtocol.run ch x y).corruptions : ℝ) <
      (δ / 2) * ((R : ℝ) - ((2 * p.depth : ℕ) : ℝ))) :
    ((polySimProtocol p R TC D).toNoisyProtocol.run ch x y).aliceOut = p.run x y ∧
      ((polySimProtocol p R TC D).toNoisyProtocol.run ch x y).bobOut = p.run x y := by
  dsimp only [polySimProtocol] at hcor ⊢
  have heq := liftPJProtocol_run_eq p (polyPJProtocol (2 * p.depth) R TC D) ch x y
  have hcorP :
      (((polyPJProtocol (2 * p.depth) R TC D).toNoisyProtocol.run ch
        (aliceEdgeSet p x) (bobEdgeSet p y)).corruptions : ℝ) <
      (δ / 2) * ((R : ℝ) - ((2 * p.depth : ℕ) : ℝ)) := by
    simpa only [Execution.corruptions_eq, heq.1, heq.2.1] using hcor
  have hpj := polyPJProtocol_correct hδ hT hD ch (isConsistent_aliceEdgeSet p x)
    (isConsistent_bobEdgeSet p y) (fun _ => isAliceEdge_of_mem_aliceEdgeSet)
    (fun _ => isBobEdge_of_mem_bobEdgeSet) (isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet p x y)
    hcorP
  rw [heq.2.2.1, heq.2.2.2, hpj.1, hpj.2, leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet]
  exact ⟨rfl, rfl⟩

/-- **Braverman-Rao Section 4 polynomial-alphabet `(1/4 - ε)`-resilient simulation theorem**
[BravermanRao2014, Section 4]. -/
theorem exists_polyAlphabet_interactiveCoding {X Y Z : Type*} (p : Protocol X Y Z) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    let R := Nat.ceil (((2 * p.depth : ℕ) : ℝ) / ε)
    ∃ (q : ℕ) (P : NoisyProtocol X Y (Fin q) Z (2 * R)),
      0 < q ∧
      (q : ℝ) ≤ 2 * ((4 * (2 * ((R + 1) * 7) - 1) : ℕ) : ℝ) ^ (1 / (2 * ε)) + 2 ∧
      P.ResilientTo p.run (Nat.floor ((1 / 4 - ε) * ((2 * R : ℕ) : ℝ))) := by
  intro R
  let δ : ℝ := 1 - 2 * ε
  obtain ⟨q, TC, hq0, hqub, hTC⟩ :=
    exists_treeCode_constant_alphabet (α := EdgeOp R) (δ := δ) (by linarith) (by linarith)
  choose D hD using fun n => Cslib.BitString.exists_isNearestDecoder (TC.encodeVec (n := n))
  refine ⟨q, (polySimProtocol p R TC D).toNoisyProtocol, hq0, ?_, ?_⟩
  · simpa only [EdgeOp.card_edgeOp, δ, sub_sub_cancel] using hqub
  · intro x y ch hcor
    rcases Nat.eq_zero_or_pos p.depth with hd0 | hdpos
    · dsimp only [polySimProtocol]
      have heq := liftPJProtocol_run_eq p (polyPJProtocol (2 * p.depth) R TC D) ch x y
      rw [heq.2.2.1, heq.2.2.2, leafOutput_eq_run_of_depth_zero p hd0 x y,
        leafOutput_eq_run_of_depth_zero p hd0 x y]
      exact ⟨rfl, rfl⟩
    · have hTpos : (0 : ℝ) < ((2 * p.depth : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by decide) hdpos
      have hRge : ((2 * p.depth : ℕ) : ℝ) / ε ≤ (R : ℝ) := Nat.le_ceil _
      have hεR : ((2 * p.depth : ℕ) : ℝ) ≤ ε * (R : ℝ) := by
        simpa [mul_comm] using (div_le_iff₀ hε0).mp hRge
      have hcorR : (((polySimProtocol p R TC D).toNoisyProtocol.run ch x y).corruptions : ℝ) ≤
          (1 / 4 - ε) * ((2 * R : ℕ) : ℝ) :=
        (Nat.cast_le.mpr hcor).trans (Nat.floor_le (by positivity))
      have hstrict : (1 / 4 - ε) * ((2 * R : ℕ) : ℝ) <
          (δ / 2) * ((R : ℝ) - ((2 * p.depth : ℕ) : ℝ)) := by
        dsimp only [δ]
        cast_nlinarith [hεR, hTpos, hε0]
      exact polySimProtocol_correct p (by linarith) (hTC.hasDistanceUpTo R) (fun n _ => hD n) ch x y
        (lt_of_le_of_lt hcorR hstrict)

end PolyAnalysis

/-! ### Inline boundary witnesses -/

-- Witness 1 (boundary `d = 0`): depth-0 constant protocol compiles to `0` rounds.
private example :
    let p : Protocol Bool Bool Bool := .output true
    ∃ (q : ℕ) (P : NoisyProtocol Bool Bool (Fin q) Bool 0),
      0 < q ∧ P.ResilientTo p.run 0 := by
  intro p
  obtain ⟨q, P, hq0, -, hres⟩ :=
    exists_polyAlphabet_interactiveCoding p (ε := 1 / 8) (by norm_num) (by norm_num)
  have hR : Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)) = 0 := by simp [p]
  have h : ∃ (q : ℕ) (P : NoisyProtocol Bool Bool (Fin q) Bool
      (2 * Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)))),
      0 < q ∧ P.ResilientTo p.run
        (Nat.floor ((1 / 4 - (1 / 8 : ℝ)) *
          ((2 * Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)) : ℕ) : ℝ))) := ⟨q, P, hq0, hres⟩
  rw [hR] at h
  simpa using h

-- Witness 2 (concrete non-vacuity at `ε = 1 / 8`, `d = 1`): 32 rounds tolerating 4 corruptions.
private example :
    let p : Protocol Bool Bool Bool := .alice id (.output false) (.output true)
    ∃ (q : ℕ) (P : NoisyProtocol Bool Bool (Fin q) Bool 32),
      0 < q ∧ P.ResilientTo p.run 4 := by
  intro p
  obtain ⟨q, P, hq0, -, hres⟩ :=
    exists_polyAlphabet_interactiveCoding p (ε := 1 / 8) (by norm_num) (by norm_num)
  have hR : Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)) = 16 := by
    rw [show p.depth = 1 from rfl]
    norm_num
  have hfl : Nat.floor ((1 / 4 - (1 / 8 : ℝ)) * ((2 * 16 : ℕ) : ℝ)) = 4 := by norm_num
  have h : ∃ (q : ℕ) (P : NoisyProtocol Bool Bool (Fin q) Bool
      (2 * Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)))),
      0 < q ∧ P.ResilientTo p.run
        (Nat.floor ((1 / 4 - (1 / 8 : ℝ)) *
          ((2 * Nat.ceil (((2 * p.depth : ℕ) : ℝ) / (1 / 8 : ℝ)) : ℕ) : ℝ))) := ⟨q, P, hq0, hres⟩
  rw [hR, hfl] at h
  exact h

end Cslib.Communication.InteractiveCoding
