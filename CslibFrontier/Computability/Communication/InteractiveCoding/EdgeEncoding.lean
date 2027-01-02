/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.InteractiveCoding.PointerJumping
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Data.Nat.Size

/-!
# Sequential and delimited edge encodings for interactive coding

Braverman and Rao's interactive coding protocols communicate edges of a depth-`T` binary protocol
tree (`TreeEdge T`) by referencing an earlier transmitted ancestor edge and appending at most two
branch bits [BravermanRao2014, Sections 4-5].

## Main definitions

* `Cslib.Communication.InteractiveCoding.StepBits`, `EdgeOp`, `EdgeOp.idle`: `≤ 2`-bit steps and
  Section 4 edge operations (`card_edgeOp`).
* `Cslib.Communication.InteractiveCoding.candidateEdge`, `findOutgoing`, `grandparentEdge`,
  `edgeStepBits`, `partyPred`, `pathEdge`, `progressTime`: tree navigation and progress tracking.
* `Cslib.Communication.InteractiveCoding.decodeEdgeStep`, `decodeEdgeRecords`, `decodeEdges`:
  Section 4 sequential edge decoder `E(a)` [BravermanRao2014, Section 4].
* `Cslib.Communication.InteractiveCoding.DelimSym`, `encodePayload`, `encodeRelativeEdge`:
  5-symbol inner alphabet (`card_delimSym`) and prefix-delimited relative-offset packet encoder.
* `Cslib.Communication.InteractiveCoding.DelimParseState`, `stepDelimState`, `decodeDelimState`,
  `decodeDelimRecords`, `decodeDelimEdges`: Section 5 delimited stream edge decoder.

## Main results

* `Cslib.Communication.InteractiveCoding.isConsistent_decodeEdges`, `decodeEdges_take_subset`,
  `existsUnique_index_of_mem_decodeEdges`: consistency, monotonicity, and unique indices.
* `Cslib.Communication.InteractiveCoding.length_encodeRelativeEdge_le`: packet length
  `≤ 2 * Nat.log 2 (l + 2) + 6`.
* `Cslib.Communication.InteractiveCoding.isConsistent_decodeDelimEdges`,
  `decodeDelimEdges_take_subset`, `existsUnique_index_of_mem_decodeDelimEdges`,
  `decodeDelimEdges_append_encodeRelativeEdge`: consistency, monotonicity, unique indices, and
  exact round-trip decoding for `decodeDelimEdges`.

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Sections 4-5 (pp. 3-8).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (v1.3, pp. 12-16).
* In-repo binary protocol trees and maximal reachable vertices from
  `CslibFrontier.Computability.Communication.InteractiveCoding.PointerJumping`
  (Samuel Schlesinger), least-significant-bit word decoding `Cslib.BitString.lsbValue` from
  `CslibFrontier.Foundations.Data.BitString.Counter` (Samuel Schlesinger), and prefix-commuting
  list-map lemmas from `CslibFrontier.Foundations.Data.List.Fold` (Christian Reitwiessner,
  Samuel Schlesinger).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset

/-! ### Descending bit steps (`≤ 2` bits) and Section 4 edge operations -/

/-- At most two descending branch bits appended to a base vertex [BravermanRao2014, Section 4]. -/
inductive StepBits where
  /-- Zero bits (idle / no-op). -/
  | empty
  /-- One descending bit (depth-`0` root edges). -/
  | one (b : Bool)
  /-- Two descending bits (depth-`1` root edges and depth `≥ 2` grandparent steps). -/
  | two (b₁ b₂ : Bool)
  deriving DecidableEq, Repr

namespace StepBits

instance instFintype : Fintype StepBits :=
  Fintype.ofEquiv (Fin 7)
    { toFun := fun i => match i.val with
        | 0 => .empty | 1 => .one false | 2 => .one true
        | 3 => .two false false | 4 => .two false true | 5 => .two true false
        | _ => .two true true
      invFun := fun
        | .empty => 0 | .one false => 1 | .one true => 2
        | .two false false => 3 | .two false true => 4 | .two true false => 5
        | .two true true => 6
      left_inv := fun ⟨v, hv⟩ => by
        match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
      right_inv := fun
        | .empty => rfl | .one false => rfl | .one true => rfl
        | .two false false => rfl | .two false true => rfl
        | .two true false => rfl | .two true true => rfl }

instance instNonempty : Nonempty StepBits := ⟨.empty⟩

/-- There are exactly `7` bit steps of length at most `2`. -/
@[simp, scoped grind =]
theorem card_stepBits : Fintype.card StepBits = 7 := by
  change #(univ.map _) = 7
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

end StepBits

/-- A Section 4 edge-announcement symbol over `R` rounds [BravermanRao2014, Section 4]. -/
@[ext]
structure EdgeOp (R : ℕ) where
  /-- Pointer to a strictly earlier round (`none` starts from the root). -/
  ptr : Option (Fin R)
  /-- At most two descending branch bits. -/
  bits : StepBits
  deriving DecidableEq

namespace EdgeOp

/-- The canonical idle operation emitting no edge. -/
def idle {R : ℕ} : EdgeOp R := ⟨none, .empty⟩

@[simp, scoped grind =]
theorem idle_ptr {R : ℕ} : (idle : EdgeOp R).ptr = none := by rfl

@[simp, scoped grind =]
theorem idle_bits {R : ℕ} : (idle : EdgeOp R).bits = .empty := by rfl

instance instFintype (R : ℕ) : Fintype (EdgeOp R) :=
  Fintype.ofEquiv (Fin (R + 1) × StepBits)
    { toFun := fun p => ⟨if h : p.1.val = 0 then none else some ⟨p.1.val - 1, by omega⟩, p.2⟩
      invFun := fun op => (match op.ptr with | none => 0 | some j => j.succ, op.bits)
      left_inv := fun ⟨i, _⟩ => by
        refine Prod.ext (Fin.ext ?_) rfl
        by_cases h : i.val = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, Fin.val_succ]
          omega
      right_inv := fun ⟨p, _⟩ => by cases p <;> simp [Fin.succ] }

instance instNonempty (R : ℕ) : Nonempty (EdgeOp R) := ⟨idle⟩

/-- The Section 4 edge-operation alphabet has size `(R + 1) * 7`. -/
@[simp, scoped grind =]
theorem card_edgeOp (R : ℕ) : Fintype.card (EdgeOp R) = (R + 1) * 7 := by
  change #(univ.map _) = (R + 1) * 7
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    StepBits.card_stepBits]

end EdgeOp

/-! ### Candidate edges, grandparent navigation, path helpers, and progress time -/

/-- Directed edge obtained by descending from `base` along `bits`. -/
def candidateEdge {T : ℕ} (base : TreeNode T) : StepBits → Option (TreeEdge T)
  | .empty => none
  | .one b => if h : base.depth < T then some ⟨base, h, b⟩ else none
  | .two b₁ b₂ =>
    if h : base.depth + 1 < T then
      some ⟨base.child (Nat.lt_of_succ_lt h) b₁, by simpa using h, b₂⟩
    else none

@[simp, scoped grind =]
theorem candidateEdge_empty {T : ℕ} (base : TreeNode T) :
    candidateEdge base .empty = none := by rfl

@[scoped grind =]
theorem candidateEdge_one {T : ℕ} (base : TreeNode T) (b : Bool) (h : base.depth < T) :
    candidateEdge base (.one b) = some ⟨base, h, b⟩ := by simp [candidateEdge, h]

@[scoped grind =]
theorem candidateEdge_two {T : ℕ} (base : TreeNode T) (b₁ b₂ : Bool) (h : base.depth + 1 < T) :
    candidateEdge base (.two b₁ b₂) =
      some ⟨base.child (Nat.lt_of_succ_lt h) b₁, by simpa using h, b₂⟩ := by
  simp [candidateEdge, h]

/-- Stepping one bit from a vertex at depth `≥ T` produces no candidate edge. -/
@[scoped grind =]
theorem candidateEdge_one_of_ge {T : ℕ} (base : TreeNode T) (b : Bool) (h : T ≤ base.depth) :
    candidateEdge base (.one b) = none := by
  simp [candidateEdge, Nat.not_lt.mpr h]

/-- Stepping two bits from a vertex at depth `≥ T - 1` produces no candidate edge. -/
@[scoped grind =]
theorem candidateEdge_two_of_ge {T : ℕ} (base : TreeNode T) (b₁ b₂ : Bool)
    (h : T ≤ base.depth + 1) : candidateEdge base (.two b₁ b₂) = none := by
  simp [candidateEdge, Nat.not_lt.mpr h]

/-- Look up an outgoing edge from vertex `v` in edge set `E`. -/
def findOutgoing {T : ℕ} (E : Finset (TreeEdge T)) (v : TreeNode T) : Option (TreeEdge T) :=
  if hv : v.depth < T then
    if (⟨v, hv, false⟩ : TreeEdge T) ∈ E then some ⟨v, hv, false⟩
    else if (⟨v, hv, true⟩ : TreeEdge T) ∈ E then some ⟨v, hv, true⟩
    else none
  else none

/-- Any edge returned by `findOutgoing E v` belongs to `E` and has source `v`. -/
theorem mem_and_src_of_findOutgoing {T : ℕ} {E : Finset (TreeEdge T)} {v : TreeNode T}
    {e : TreeEdge T} (h : findOutgoing E v = some e) : e ∈ E ∧ e.src = v := by
  unfold findOutgoing at h
  split_ifs at h with hv h0 h1
  · cases Option.some.inj h
    exact ⟨h0, rfl⟩
  · cases Option.some.inj h
    exact ⟨h1, rfl⟩

/-- In a consistent edge set `E`, `findOutgoing E e.src` recovers `e` for every `e ∈ E`. -/
theorem findOutgoing_eq_some_of_mem {T : ℕ} {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    {e : TreeEdge T} (he : e ∈ E) : findOutgoing E e.src = some e := by
  unfold findOutgoing
  rw [dite_eq_left e.src_depth_lt]
  cases hb : e.bit
  · have hEq : (⟨e.src, e.src_depth_lt, false⟩ : TreeEdge T) = e := TreeEdge.ext rfl hb.symm
    rw [ite_eq_left (hEq.symm ▸ he), hEq]
  · have hEq : (⟨e.src, e.src_depth_lt, true⟩ : TreeEdge T) = e := TreeEdge.ext rfl hb.symm
    have hf : (⟨e.src, e.src_depth_lt, false⟩ : TreeEdge T) ∉ E := fun h =>
      Bool.false_ne_true (hb ▸ congrArg TreeEdge.bit (hE h he rfl))
    rw [ite_eq_right hf, ite_eq_left (hEq.symm ▸ he), hEq]

/-- Same-party grandparent edge of `e` (source depth `e.src.depth - 2`) when `2 ≤ e.src.depth`. -/
def grandparentEdge {T : ℕ} (e : TreeEdge T) (h : 2 ≤ e.src.depth) : TreeEdge T :=
  ⟨e.src.take (e.src.depth - 2), e.src.depth_take_lt (by omega),
    e.src.path[e.src.depth - 2]'(Nat.lt_of_lt_of_eq (Nat.sub_lt (by omega) (by decide))
      (TreeNode.depth_eq e.src))⟩

@[simp, scoped grind =]
theorem dst_grandparentEdge {T : ℕ} (e : TreeEdge T) (h : 2 ≤ e.src.depth) :
    (grandparentEdge e h).dst = e.src.take (e.src.depth - 1) := by
  refine TreeNode.ext ?_
  have hlt : e.src.depth - 2 < e.src.path.length :=
    Nat.lt_of_lt_of_eq (Nat.sub_lt (by omega) (by decide)) (TreeNode.depth_eq e.src)
  rw [TreeEdge.path_dst, TreeNode.path_take, show e.src.depth - 1 = e.src.depth - 2 + 1 by omega,
    List.take_succ_eq_append_getElem hlt]
  simp [grandparentEdge]

@[simp, scoped grind =]
theorem depth_src_grandparentEdge {T : ℕ} (e : TreeEdge T) (h : 2 ≤ e.src.depth) :
    (grandparentEdge e h).src.depth = e.src.depth - 2 := by simp [grandparentEdge]

theorem grandparentEdge_isAliceEdge_iff {T : ℕ} (e : TreeEdge T) (h : 2 ≤ e.src.depth) :
    (grandparentEdge e h).IsAliceEdge ↔ e.IsAliceEdge := by
  simp only [TreeEdge.IsAliceEdge, depth_src_grandparentEdge]
  omega

theorem grandparentEdge_mem_of_reachable {T : ℕ} {E : Finset (TreeEdge T)} {e : TreeEdge T}
    (hreach : Reachable E e.src) (h : 2 ≤ e.src.depth) : grandparentEdge e h ∈ E :=
  hreach (e.src.depth - 2) (by omega)

/-- The `1`- or `2`-bit step reconstructing `e` from the root (`depth ≤ 1`) or grandparent dst. -/
def edgeStepBits {T : ℕ} (e : TreeEdge T) : StepBits :=
  if h : e.src.depth = 0 then .one e.bit
  else .two (e.src.path[e.src.depth - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt (by omega) Nat.one_pos)
    (TreeNode.depth_eq e.src))) e.bit

/-- For a root edge (`e.src.depth = 0`), `edgeStepBits e` is the single bit `e.bit`. -/
@[scoped grind =]
theorem edgeStepBits_of_depth_zero {T : ℕ} (e : TreeEdge T) (h : e.src.depth = 0) :
    edgeStepBits e = .one e.bit := by
  simp [edgeStepBits, h]

/-- For an edge at positive source depth, `edgeStepBits e` stores the parent bit and `e.bit`. -/
@[scoped grind =]
theorem edgeStepBits_of_depth_pos {T : ℕ} (e : TreeEdge T) (h : 0 < e.src.depth) :
    edgeStepBits e =
      .two (e.src.path[e.src.depth - 1]'(Nat.lt_of_lt_of_eq (Nat.sub_lt h Nat.one_pos)
        (TreeNode.depth_eq e.src))) e.bit := by
  simp [edgeStepBits, Nat.ne_of_gt h]

/-- For `e.src.depth ≤ 1`, descending `edgeStepBits e` from the root recovers `e`. -/
theorem candidateEdge_root_edgeStepBits {T : ℕ} (e : TreeEdge T) (h : e.src.depth ≤ 1) :
    candidateEdge (TreeNode.root T) (edgeStepBits e) = some e := by
  rcases Nat.eq_zero_or_pos e.src.depth with h0 | hpos
  · have hroot : e.src = TreeNode.root T :=
      TreeNode.ext (by simp [List.eq_nil_of_length_eq_zero (TreeNode.depth_eq e.src ▸ h0)])
    rw [edgeStepBits_of_depth_zero e h0, candidateEdge_one _ _ (hroot ▸ e.src_depth_lt)]
    exact congrArg some (TreeEdge.ext hroot.symm rfl)
  · have h1 : e.src.depth = 1 := by omega
    have hlt : (TreeNode.root T).depth + 1 < T := by
      have := e.src_depth_lt
      simp only [TreeNode.depth_root]
      omega
    rw [edgeStepBits_of_depth_pos e hpos, candidateEdge_two _ _ _ hlt]
    refine congrArg some (TreeEdge.ext (TreeNode.ext ?_) rfl)
    refine List.ext_getElem (by simp [TreeNode.depth_eq e.src ▸ h1]) fun i hi _ => ?_
    obtain rfl : i = 0 := by
      simp at hi
      omega
    simp [h1]

/-- For `2 ≤ e.src.depth`, descending `edgeStepBits e` from `(grandparentEdge e h).dst` recovers
`e`. -/
theorem candidateEdge_grandparent_edgeStepBits {T : ℕ} (e : TreeEdge T) (h : 2 ≤ e.src.depth) :
    candidateEdge (grandparentEdge e h).dst (edgeStepBits e) = some e := by
  rw [edgeStepBits_of_depth_pos e (by omega), dst_grandparentEdge]
  have hlt : (e.src.take (e.src.depth - 1)).depth + 1 < T := by
    have := e.src_depth_lt
    simp only [TreeNode.depth_take]
    omega
  rw [candidateEdge_two _ _ _ hlt]
  refine congrArg some (TreeEdge.ext (TreeNode.ext ?_) rfl)
  have hlt' : e.src.depth - 1 < e.src.path.length :=
    Nat.lt_of_lt_of_eq (Nat.sub_lt (by omega) Nat.one_pos) (TreeNode.depth_eq e.src)
  have htake := List.take_succ_eq_append_getElem hlt'
  have hlen : e.src.depth - 1 + 1 = e.src.path.length :=
    (show e.src.depth - 1 + 1 = e.src.depth by omega).trans (TreeNode.depth_eq e.src)
  rw [hlen, List.take_length] at htake
  simpa using htake.symm

/-- Party parity predicate (`IsAliceEdge` for `true`, `IsBobEdge` for `false`). -/
@[expose] def partyPred {T : ℕ} (isAlice : Bool) (e : TreeEdge T) : Prop :=
  if isAlice then e.IsAliceEdge else e.IsBobEdge

instance instDecidablePartyPred {T : ℕ} (isAlice : Bool) :
    DecidablePred (partyPred (T := T) isAlice) :=
  fun _ => by cases isAlice <;> dsimp only [partyPred] <;> infer_instance

theorem partyPred_not_iff {T : ℕ} (isAlice : Bool) (e : TreeEdge T) :
    partyPred (!isAlice) e ↔ ¬partyPred isAlice e := by cases isAlice <;> simp [partyPred]

theorem isConsistent_party_union {T : ℕ} {isAlice : Bool}
    {ownEdges otherEdges : Finset (TreeEdge T)} (hownC : IsConsistent ownEdges)
    (hotherC : IsConsistent otherEdges)
    (hownP : ∀ e ∈ ownEdges, partyPred isAlice e)
    (hotherP : ∀ e ∈ otherEdges, partyPred (!isAlice) e) :
    IsConsistent (ownEdges ∪ otherEdges) := by
  cases isAlice
  · rw [Finset.union_comm]
    exact IsConsistent.union_of_alice_bob hotherC hownC hotherP hownP
  · exact IsConsistent.union_of_alice_bob hownC hotherC hownP hotherP

theorem grandparentEdge_mem_own_of_reachable {T : ℕ} {isAlice : Bool}
    {ownEdges otherEdges : Finset (TreeEdge T)} {e : TreeEdge T}
    (hreach : Reachable (ownEdges ∪ otherEdges) e.src) (h2 : 2 ≤ e.src.depth)
    (heP : partyPred isAlice e) (hothP : ∀ e' ∈ otherEdges, partyPred (!isAlice) e') :
    grandparentEdge e h2 ∈ ownEdges := by
  refine (mem_union.mp (grandparentEdge_mem_of_reachable hreach h2)).resolve_right fun hmem => ?_
  have hnot := (partyPred_not_iff isAlice (grandparentEdge e h2)).mp (hothP _ hmem)
  have hgp := grandparentEdge_isAliceEdge_iff e h2
  cases isAlice
  · exact hnot ((TreeEdge.not_isAliceEdge_iff_isBobEdge _).mp fun ha =>
      (TreeEdge.not_isAliceEdge_iff_isBobEdge e).mpr heP (hgp.mp ha))
  · exact hnot (hgp.mpr heP)

/-- The `j`-th edge along the root-to-leaf path of a leaf `v : TreeNode T`. -/
def pathEdge {T : ℕ} (v : TreeNode T) (hv : v.IsLeaf) (j : ℕ) (hj : j < T) : TreeEdge T :=
  ⟨v.take j, v.depth_take_lt (hv.symm ▸ hj), v.path.getD j false⟩

@[simp, scoped grind =]
theorem src_pathEdge {T : ℕ} (v : TreeNode T) (hv : v.IsLeaf) (j : ℕ) (hj : j < T) :
    (pathEdge v hv j hj).src = v.take j := by rfl

/-- The branch bit of `pathEdge v hv j hj` is the `j`-th bit of `v.path`. -/
@[simp, scoped grind =]
theorem bit_pathEdge {T : ℕ} (v : TreeNode T) (hv : v.IsLeaf) (j : ℕ) (hj : j < T) :
    (pathEdge v hv j hj).bit = v.path.getD j false := by rfl

/-- The target vertex of `pathEdge v hv j hj` is the `(j + 1)`-prefix `v.take (j + 1)`. -/
@[simp, scoped grind =]
theorem dst_pathEdge {T : ℕ} (v : TreeNode T) (hv : v.IsLeaf) (j : ℕ) (hj : j < T) :
    (pathEdge v hv j hj).dst = v.take (j + 1) := by
  refine TreeNode.ext ?_
  have hjl : j < v.path.length := TreeNode.depth_eq v ▸ (hv.symm ▸ hj)
  rw [TreeEdge.path_dst, TreeNode.path_take, src_pathEdge, bit_pathEdge, TreeNode.path_take,
    List.take_succ_eq_append_getElem hjl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjl, Option.getD_some]

@[scoped grind =]
theorem depth_src_pathEdge {T : ℕ} (v : TreeNode T) (hv : v.IsLeaf) (j : ℕ) (hj : j < T) :
    (pathEdge v hv j hj).src.depth = j := by
  have hd : v.depth = T := hv
  simp [pathEdge, hd, Nat.min_eq_left hj.le]

theorem isAliceEdge_pathEdge_iff {T : ℕ} {v : TreeNode T} (hv : v.IsLeaf) (j : ℕ) (hj : j < T) :
    (pathEdge v hv j hj).IsAliceEdge ↔ j % 2 = 0 := by
  rw [TreeEdge.IsAliceEdge, depth_src_pathEdge]

private theorem take_succ_eq_child_getD {T : ℕ} (v : TreeNode T) {j : ℕ} (hj : j < v.depth) :
    v.take (j + 1) = (v.take j).child (v.depth_take_lt hj) (v.path.getD j false) := by
  refine TreeNode.ext ?_
  have hjl : j < v.path.length := TreeNode.depth_eq v ▸ hj
  rw [TreeNode.path_take, TreeNode.path_child, TreeNode.path_take,
    List.take_succ_eq_append_getElem hjl, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjl, Option.getD_some]

theorem pathEdge_mem_of_reachable {T : ℕ} {E : Finset (TreeEdge T)} {vStar : TreeNode T}
    (hvLeaf : vStar.IsLeaf) (hR : Reachable E vStar) (j : ℕ) (hj : j < T) :
    pathEdge vStar hvLeaf j hj ∈ E := by
  have htake := hR.take (j + 1)
  rw [take_succ_eq_child_getD vStar (hvLeaf.symm ▸ hj), reachable_child_iff] at htake
  exact htake.2

theorem pathEdge_mem_party_of_reachable {T : ℕ} {E_A E_B : Finset (TreeEdge T)}
    {vStar : TreeNode T} (hvLeaf : vStar.IsLeaf) (hR : Reachable (E_A ∪ E_B) vStar)
    (hAP : ∀ e ∈ E_A, e.IsAliceEdge) (hBP : ∀ e ∈ E_B, e.IsBobEdge) {j : ℕ} (hj : j < T) :
    (j % 2 = 0 → pathEdge vStar hvLeaf j hj ∈ E_A) ∧
      (j % 2 ≠ 0 → pathEdge vStar hvLeaf j hj ∈ E_B) := by
  have hmem := pathEdge_mem_of_reachable hvLeaf hR j hj
  refine ⟨fun hev => (mem_union.mp hmem).resolve_right fun hB =>
      (TreeEdge.not_isAliceEdge_iff_isBobEdge _).mpr (hBP _ hB)
        ((isAliceEdge_pathEdge_iff hvLeaf j hj).mpr hev),
    fun hodd => (mem_union.mp hmem).resolve_left fun hA =>
      hodd ((isAliceEdge_pathEdge_iff hvLeaf j hj).mp (hAP _ hA))⟩

theorem reachable_take_of_all_sent {T : ℕ} {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf}
    {isAlice : Bool} {ownEdges otherEdges : Finset (TreeEdge T)} {m : ℕ} (hm : m ≤ T)
    (hown : ∀ (j : ℕ) (hj : j < m),
      partyPred isAlice (pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hm)) →
      pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hm) ∈ ownEdges)
    (hoth : ∀ (j : ℕ) (hj : j < m),
      partyPred (!isAlice) (pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hm)) →
      pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hm) ∈ otherEdges) :
    Reachable (ownEdges ∪ otherEdges) (vStar.take m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [take_succ_eq_child_getD vStar (hvLeaf.symm ▸ hm)]
    refine (reachable_child_iff _ _).mpr
      ⟨ih (Nat.le_of_lt hm) (fun j hj => hown j (Nat.lt_succ_of_lt hj))
        (fun j hj => hoth j (Nat.lt_succ_of_lt hj)), ?_⟩
    by_cases hp : partyPred isAlice (pathEdge vStar hvLeaf m hm)
    · exact mem_union_left otherEdges (hown m (Nat.lt_succ_self m) hp)
    · exact mem_union_right ownEdges
        (hoth m (Nat.lt_succ_self m) ((partyPred_not_iff isAlice _).mpr hp))

/-- If a consistent prefix-monotone stream decoder recovers all edges of `vStar` by prefix `tT`
and `otherDec` agrees with `otherSyms` on `tT`, then `maxVertex` equals `vStar`. -/
theorem decoded_output_eq_leaf {α : Type*} {T : ℕ} (dec : List α → Finset (TreeEdge T))
    (hcons_dec : ∀ xs, IsConsistent (dec xs))
    (hmono_dec : ∀ (xs : List α) {i j : ℕ}, i ≤ j → dec (xs.take i) ⊆ dec (xs.take j))
    {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    (hP : ∀ e ∈ E_own, partyPred isAlice e) {ownSyms otherSyms otherDec : List α} {tT : ℕ}
    (hsub : dec ownSyms ⊆ E_own) (hagree : otherDec.take tT = otherSyms.take tT)
    (hownAll : ∀ (j : ℕ) (hj : j < T), partyPred isAlice (pathEdge vStar hvLeaf j hj) →
      pathEdge vStar hvLeaf j hj ∈ dec (ownSyms.take tT))
    (hothAll : ∀ (j : ℕ) (hj : j < T), partyPred (!isAlice) (pathEdge vStar hvLeaf j hj) →
      pathEdge vStar hvLeaf j hj ∈ dec (otherSyms.take tT)) :
    maxVertex (dec ownSyms ∪ (dec otherDec).filter (partyPred (!isAlice))) = vStar := by
  have hcons := isConsistent_party_union (hcons_dec ownSyms)
    ((hcons_dec otherDec).subset (filter_subset _ _))
    (fun e he => hP e (hsub he)) (fun _ he => (mem_filter.mp he).2)
  have hreach : Reachable (dec ownSyms ∪ (dec otherDec).filter (partyPred (!isAlice))) vStar := by
    have h := reachable_take_of_all_sent (isAlice := isAlice) (m := T) le_rfl
      (fun j hj hp => by
        have h1 := hmono_dec ownSyms (le_max_left tT ownSyms.length) (hownAll j hj hp)
        rwa [List.take_of_length_le (le_max_right _ _)] at h1)
      (fun j hj hp => mem_filter.mpr ⟨by
        have h1 := hmono_dec otherDec (le_max_left tT otherDec.length)
          (hagree.symm ▸ hothAll j hj hp)
        rwa [List.take_of_length_le (le_max_right _ _)] at h1, hp⟩)
    rwa [TreeNode.take_of_le vStar (by rw [hvLeaf])] at h
  exact (maxVertex_eq_iff hcons).mpr ⟨hreach, fun e _ hsrc => by
    have := e.src_depth_lt
    rw [hsrc, hvLeaf] at this
    omega⟩

/-- If all edges before depth `k'` along `vStar` are decoded in prefix `tPrev`, `otherDec` agrees
with `otherSyms` on `tPrev`, and `pathEdge vStar hvLeaf k'` is not yet in `dec ownSyms`, then
`findOutgoing E_own (maxVertex ...)` selects `pathEdge vStar hvLeaf k'`. -/
theorem findOutgoing_maxVertex_eq_pathEdge {α : Type*} {T : ℕ}
    (dec : List α → Finset (TreeEdge T)) (hcons_dec : ∀ xs, IsConsistent (dec xs))
    (hmono_dec : ∀ (xs : List α) {i j : ℕ}, i ≤ j → dec (xs.take i) ⊆ dec (xs.take j))
    {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf} {isAlice : Bool} {E_own : Finset (TreeEdge T)}
    (hC : IsConsistent E_own) (hP : ∀ e ∈ E_own, partyPred isAlice e)
    {ownSyms otherSyms otherDec : List α} {k' tPrev : ℕ} (hkT : k' < T)
    (hsub : dec ownSyms ⊆ E_own) (heK_E : pathEdge vStar hvLeaf k' hkT ∈ E_own)
    (hnot : pathEdge vStar hvLeaf k' hkT ∉ dec ownSyms)
    (hagree : otherDec.take tPrev = otherSyms.take tPrev)
    (hownP : ∀ (i : ℕ) (hi : i < k'), partyPred isAlice (pathEdge vStar hvLeaf i (by omega)) →
      pathEdge vStar hvLeaf i (by omega) ∈ dec (ownSyms.take tPrev))
    (hothP : ∀ (i : ℕ) (hi : i < k'), partyPred (!isAlice) (pathEdge vStar hvLeaf i (by omega)) →
      pathEdge vStar hvLeaf i (by omega) ∈ dec (otherSyms.take tPrev)) :
    findOutgoing E_own (maxVertex (dec ownSyms ∪ (dec otherDec).filter (partyPred (!isAlice)))) =
      some (pathEdge vStar hvLeaf k' hkT) := by
  have hcons := isConsistent_party_union (hcons_dec ownSyms)
    ((hcons_dec otherDec).subset (filter_subset _ _))
    (fun e he => hP e (hsub he)) (fun _ he => (mem_filter.mp he).2)
  have hreach : Reachable (dec ownSyms ∪ (dec otherDec).filter (partyPred (!isAlice)))
      (pathEdge vStar hvLeaf k' hkT).src := by
    rw [src_pathEdge]
    exact reachable_take_of_all_sent hkT.le
      (fun i hi hp => by
        have h1 := hmono_dec ownSyms (le_max_left tPrev ownSyms.length) (hownP i hi hp)
        rwa [List.take_of_length_le (le_max_right _ _)] at h1)
      (fun i hi hp => mem_filter.mpr ⟨by
        have h1 := hmono_dec otherDec (le_max_left tPrev otherDec.length)
          (hagree.symm ▸ hothP i hi hp)
        rwa [List.take_of_length_le (le_max_right _ _)] at h1, hp⟩)
  have hnoOut : ∀ e' ∈ dec ownSyms ∪ (dec otherDec).filter (partyPred (!isAlice)),
      e'.src ≠ (pathEdge vStar hvLeaf k' hkT).src := by
    intro e' he' hsrc
    rcases mem_union.mp he' with h1 | h2
    · exact hnot (hC (hsub h1) heK_E hsrc ▸ h1)
    · have h2' := (partyPred_not_iff isAlice e').mp (mem_filter.mp h2).2
      have heP := hP _ heK_E
      exact h2' (by
        cases isAlice <;> simp_all [partyPred, TreeEdge.IsAliceEdge, TreeEdge.IsBobEdge])
  rw [(maxVertex_eq_iff hcons).mpr ⟨hreach, hnoOut⟩]
  exact findOutgoing_eq_some_of_mem hC heK_E

/-- Earliest prefix length `r ≤ R` at which all first `k` edges of `vStar` have been decoded by
`dec`, or `R + 1` if never reached (shared by Sections 4 and 5). -/
def progressTime {α : Type*} {T R : ℕ} (dec : List α → Finset (TreeEdge T))
    (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf) (aStream bStream : Fin R → α) (k : ℕ) : ℕ :=
  let P (r : ℕ) : Prop := ∀ (j : ℕ) (hj : j < min k T),
    let e := pathEdge vStar hvLeaf j (Nat.lt_min.mp hj).2
    if j % 2 = 0 then e ∈ dec ((List.ofFn aStream).take r)
    else e ∈ dec ((List.ofFn bStream).take r)
  let S := (range (R + 1)).filter fun r => P r
  if h : S.Nonempty then S.min' h else R + 1

/-- Characterization of `progressTime ≤ r` for any prefix-monotone decoder `dec`. -/
theorem progressTime_le_iff {α : Type*} {T R : ℕ} {dec : List α → Finset (TreeEdge T)}
    (hmono : ∀ (xs : List α) {i j : ℕ}, i ≤ j → dec (xs.take i) ⊆ dec (xs.take j))
    {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf} {aStream bStream : Fin R → α} {k r : ℕ}
    (hk : k ≤ T) (hr : r ≤ R) :
    progressTime dec vStar hvLeaf aStream bStream k ≤ r ↔
      ∀ (j : ℕ) (hj : j < k),
        if j % 2 = 0 then pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hk) ∈
            dec ((List.ofFn aStream).take r)
        else pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hk) ∈
            dec ((List.ofFn bStream).take r) := by
  unfold progressTime
  dsimp only
  have hall_iff (r' : ℕ) :
      (∀ (j : ℕ) (hj : j < min k T),
        if j % 2 = 0 then pathEdge vStar hvLeaf j (Nat.lt_min.mp hj).2 ∈
            dec ((List.ofFn aStream).take r')
        else pathEdge vStar hvLeaf j (Nat.lt_min.mp hj).2 ∈
            dec ((List.ofFn bStream).take r')) ↔
      ∀ (j : ℕ) (hj : j < k),
        if j % 2 = 0 then pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hk) ∈
            dec ((List.ofFn aStream).take r')
        else pathEdge vStar hvLeaf j (lt_of_lt_of_le hj hk) ∈
            dec ((List.ofFn bStream).take r') := by
    simp [Nat.min_eq_left hk]
  split_ifs with hne
  · refine ⟨fun hle j hj => ?_, fun hPr => min'_le _ r
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr), (hall_iff r).mpr hPr⟩)⟩
    have h1 := (hall_iff _).mp (mem_filter.mp (min'_mem _ hne)).2 j hj
    split_ifs at h1 ⊢ <;> exact hmono _ hle h1
  · exact ⟨fun hle => by omega, fun hPr =>
      (hne ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),
        (hall_iff r).mpr hPr⟩⟩).elim⟩

/-- Zero progress is achieved at prefix length `0`. -/
@[simp, scoped grind =]
theorem progressTime_zero {α : Type*} {T R : ℕ} (dec : List α → Finset (TreeEdge T))
    (vStar : TreeNode T) (hvLeaf : vStar.IsLeaf) (aStream bStream : Fin R → α) :
    progressTime dec vStar hvLeaf aStream bStream 0 = 0 := by
  unfold progressTime
  dsimp only
  have h0 : 0 ∈ (range (R + 1)).filter fun r =>
      ∀ (j : ℕ) (hj : j < min 0 T),
        if j % 2 = 0 then pathEdge vStar hvLeaf j (Nat.lt_min.mp hj).2 ∈
            dec ((List.ofFn aStream).take r)
        else pathEdge vStar hvLeaf j (Nat.lt_min.mp hj).2 ∈
            dec ((List.ofFn bStream).take r) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos R), fun _ hj => by simp at hj⟩
  rw [dite_eq_left ⟨0, h0⟩]
  exact Nat.eq_zero_of_le_zero (min'_le _ 0 h0)

/-- Extract Alice and Bob party-membership hypotheses from `progressTime ≤ t`. -/
theorem pathEdge_party_mem_of_progressTime {α : Type*} {T R : ℕ}
    {dec : List α → Finset (TreeEdge T)}
    (hmono : ∀ (xs : List α) {i j : ℕ}, i ≤ j → dec (xs.take i) ⊆ dec (xs.take j))
    {vStar : TreeNode T} {hvLeaf : vStar.IsLeaf} {aStream bStream : Fin R → α} {k t : ℕ}
    (hk : k ≤ T) (ht : t ≤ R) (hle : progressTime dec vStar hvLeaf aStream bStream k ≤ t) :
    (∀ (i : ℕ) (hi : i < k), partyPred true (pathEdge vStar hvLeaf i (lt_of_lt_of_le hi hk)) →
      pathEdge vStar hvLeaf i (lt_of_lt_of_le hi hk) ∈ dec ((List.ofFn aStream).take t)) ∧
    (∀ (i : ℕ) (hi : i < k), partyPred false (pathEdge vStar hvLeaf i (lt_of_lt_of_le hi hk)) →
      pathEdge vStar hvLeaf i (lt_of_lt_of_le hi hk) ∈ dec ((List.ofFn bStream).take t)) := by
  have hall := (progressTime_le_iff hmono hk ht).mp hle
  refine ⟨fun i hi hp => ?_, fun i hi hp => ?_⟩
  · have h := hall i hi
    rwa [ite_eq_left ((isAliceEdge_pathEdge_iff hvLeaf i (lt_of_lt_of_le hi hk)).mp hp)] at h
  · have h := hall i hi
    have hne : i % 2 ≠ 0 := fun h0 => ((TreeEdge.not_isAliceEdge_iff_isBobEdge _).mpr hp)
      ((isAliceEdge_pathEdge_iff hvLeaf i (lt_of_lt_of_le hi hk)).mpr h0)
    rwa [ite_eq_right hne] at h

/-! ### Source-uniqueness helper for sequential record streams -/

private def acceptIfFresh {T : ℕ} (recs : List (Option (TreeEdge T))) :
    Option (TreeEdge T) → Option (TreeEdge T)
  | none => none
  | some e => if ∃ e' ∈ recs.filterMap id, e'.src = e.src then none else some e

private theorem acceptIfFresh_eq_some_iff {T : ℕ} (recs : List (Option (TreeEdge T)))
    (cand : Option (TreeEdge T)) (e : TreeEdge T) :
    acceptIfFresh recs cand = some e ↔
      cand = some e ∧ ∀ e', some e' ∈ recs → e'.src ≠ e.src := by
  cases cand with
  | none => simp [acceptIfFresh]
  | some c =>
    dsimp only [acceptIfFresh]
    split_ifs with h
    · simp only [Option.some.injEq, false_iff, not_and, not_forall, not_not]
      rintro rfl
      simpa using h
    · simp only [Option.some.injEq]
      exact ⟨fun heq => ⟨heq, fun e' he' hsrc => h ⟨e', by simpa using he', heq ▸ hsrc⟩⟩, And.left⟩

private def RecordsSrcUnique {T : ℕ} (recs : List (Option (TreeEdge T))) : Prop :=
  ∀ (i j : ℕ) (hi : i < recs.length) (hj : j < recs.length) (e₁ e₂ : TreeEdge T),
    recs[i] = some e₁ → recs[j] = some e₂ → e₁.src = e₂.src → i = j ∧ e₁ = e₂

private theorem recordsSrcUnique_append_accept {T : ℕ} {recs : List (Option (TreeEdge T))}
    (huniq : RecordsSrcUnique recs) (cand : Option (TreeEdge T)) :
    RecordsSrcUnique (recs ++ [acceptIfFresh recs cand]) := by
  intro i j hi hj e₁ e₂ h₁ h₂ hsrc
  have hlen : (recs ++ [acceptIfFresh recs cand]).length = recs.length + 1 := by simp
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hi)) with hi' | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hlen ▸ hj)) with hj' | rfl
  · rw [List.getElem_append_left hi'] at h₁
    rw [List.getElem_append_left hj'] at h₂
    exact huniq i j hi' hj' e₁ e₂ h₁ h₂ hsrc
  · rw [List.getElem_append_left hi'] at h₁
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h₂
    exact ((acceptIfFresh_eq_some_iff recs cand e₂).mp h₂ |>.2 e₁
      (h₁ ▸ List.getElem_mem hi') hsrc).elim
  · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h₁
    rw [List.getElem_append_left hj'] at h₂
    exact ((acceptIfFresh_eq_some_iff recs cand e₁).mp h₁ |>.2 e₂
      (h₂ ▸ List.getElem_mem hj') hsrc.symm).elim
  · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at h₁ h₂
    exact ⟨rfl, Option.some.inj (h₁.symm.trans h₂)⟩

private def recordsToFinset {T : ℕ} (recs : List (Option (TreeEdge T))) : Finset (TreeEdge T) :=
  (recs.filterMap id).toFinset

private theorem mem_recordsToFinset_iff {T : ℕ} {recs : List (Option (TreeEdge T))}
    {e : TreeEdge T} : e ∈ recordsToFinset recs ↔ some e ∈ recs := by simp [recordsToFinset]

private theorem isConsistent_of_recordsSrcUnique {T : ℕ} {recs : List (Option (TreeEdge T))}
    (huniq : RecordsSrcUnique recs) : IsConsistent (recordsToFinset recs) := by
  intro e₁ e₂ h₁ h₂ hsrc
  obtain ⟨i, hi, he₁⟩ := List.getElem_of_mem (mem_recordsToFinset_iff.mp h₁)
  obtain ⟨j, hj, he₂⟩ := List.getElem_of_mem (mem_recordsToFinset_iff.mp h₂)
  exact (huniq i j hi hj e₁ e₂ he₁ he₂ hsrc).2

private theorem existsUnique_of_recordsSrcUnique {T : ℕ} {recs : List (Option (TreeEdge T))}
    (huniq : RecordsSrcUnique recs) {e : TreeEdge T} (he : e ∈ recordsToFinset recs) :
    ∃! i : Fin recs.length, recs[i.val] = some e := by
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (mem_recordsToFinset_iff.mp he)
  exact ⟨⟨i, hi⟩, hei, fun j hj => Fin.ext (huniq j.val i j.isLt hi e e hj hei rfl).1⟩

private theorem recordsToFinset_take_subset {T : ℕ} {recs : List (Option (TreeEdge T))}
    {i j : ℕ} (hij : i ≤ j) :
    recordsToFinset (recs.take i) ⊆ recordsToFinset (recs.take j) := by
  intro e he
  have hmem : some e ∈ (recs.take j).take i := by
    rw [List.take_take, Nat.min_eq_left hij]
    exact mem_recordsToFinset_iff.mp he
  exact mem_recordsToFinset_iff.mpr (List.mem_of_mem_take hmem)

/-! ### Section 4 deterministic sequential edge decoder `decodeEdges` -/

/-- Decode one Section 4 edge operation `op` against previously accepted edge records `recs`. -/
def decodeEdgeStep {T R : ℕ} (recs : List (Option (TreeEdge T))) (op : EdgeOp R) :
    Option (TreeEdge T) :=
  let base : Option (TreeNode T) :=
    match op.ptr with
    | none => some (TreeNode.root T)
    | some i => (recs[i.val]?).join.map TreeEdge.dst
  acceptIfFresh recs (base.bind fun v => candidateEdge v op.bits)

/-- Explicit evaluation equation for `decodeEdgeStep`. -/
@[scoped grind =]
theorem decodeEdgeStep_eq {T R : ℕ} (recs : List (Option (TreeEdge T))) (op : EdgeOp R) :
    decodeEdgeStep recs op =
      let base : Option (TreeNode T) :=
        match op.ptr with
        | none => some (TreeNode.root T)
        | some i => (recs[i.val]?).join.map TreeEdge.dst
      match base.bind fun v => candidateEdge v op.bits with
      | none => none
      | some e => if ∃ e' ∈ recs.filterMap id, e'.src = e.src then none else some e := by rfl

/-- Decoding an idle edge operation always produces `none`. -/
@[simp, scoped grind =]
theorem decodeEdgeStep_idle {T R : ℕ} (recs : List (Option (TreeEdge T))) :
    decodeEdgeStep recs (EdgeOp.idle : EdgeOp R) = none := by
  simp [decodeEdgeStep, acceptIfFresh]

/-- Per-step decoded edge records for a list of Section 4 edge operations. -/
def decodeEdgeRecords {T R : ℕ} (ops : List (EdgeOp R)) : List (Option (TreeEdge T)) :=
  ops.foldl (fun acc op => acc ++ [decodeEdgeStep acc op]) []

/-- Deterministic Section 4 sequential edge decoder `E(a)` [BravermanRao2014, Section 4]. -/
def decodeEdges {T R : ℕ} (ops : List (EdgeOp R)) : Finset (TreeEdge T) :=
  recordsToFinset (decodeEdgeRecords ops)

@[simp, scoped grind =]
theorem decodeEdgeRecords_nil {T R : ℕ} :
    (decodeEdgeRecords ([] : List (EdgeOp R)) : List (Option (TreeEdge T))) = [] := by rfl

@[scoped grind =]
theorem decodeEdgeRecords_append_singleton {T R : ℕ} (ops : List (EdgeOp R)) (op : EdgeOp R) :
    (decodeEdgeRecords (ops ++ [op]) : List (Option (TreeEdge T))) =
      decodeEdgeRecords ops ++ [decodeEdgeStep (decodeEdgeRecords ops) op] := by
  simp [decodeEdgeRecords]

@[simp, scoped grind =]
theorem decodeEdgeRecords_length {T R : ℕ} (ops : List (EdgeOp R)) :
    (decodeEdgeRecords (T := T) ops).length = ops.length := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton _ _ ih => simp [decodeEdgeRecords_append_singleton, ih]

@[simp, scoped grind =]
theorem decodeEdgeRecords_take {T R : ℕ} (ops : List (EdgeOp R)) (n : ℕ) :
    decodeEdgeRecords (T := T) (ops.take n) = (decodeEdgeRecords (T := T) ops).take n := by
  simpa using Cslib.ForMathlib.List.apply_take_of_append_singleton decodeEdgeRecords
    (fun xs x => ⟨_, decodeEdgeRecords_append_singleton xs x⟩) ops n

@[simp, scoped grind =]
theorem decodeEdges_nil {T R : ℕ} :
    (decodeEdges ([] : List (EdgeOp R)) : Finset (TreeEdge T)) = ∅ := by
  simp [decodeEdges, recordsToFinset]

@[scoped grind =]
theorem mem_decodeEdges_iff {T R : ℕ} {ops : List (EdgeOp R)} {e : TreeEdge T} :
    e ∈ decodeEdges ops ↔ some e ∈ decodeEdgeRecords (T := T) ops :=
  mem_recordsToFinset_iff

private theorem recordsSrcUnique_decodeEdgeRecords {T R : ℕ} (ops : List (EdgeOp R)) :
    RecordsSrcUnique (decodeEdgeRecords (T := T) ops) := by
  induction ops using List.reverseRecOn with
  | nil =>
    intro i _ hi
    simp at hi
  | append_singleton _ _ ih =>
    rw [decodeEdgeRecords_append_singleton]
    exact recordsSrcUnique_append_accept ih _

/-- `decodeEdges ops` is always consistent [BravermanRao2014, Section 4]. -/
theorem isConsistent_decodeEdges {T R : ℕ} (ops : List (EdgeOp R)) :
    IsConsistent (decodeEdges (T := T) ops) :=
  isConsistent_of_recordsSrcUnique (recordsSrcUnique_decodeEdgeRecords ops)

/-- Unique-index assignment for `decodeEdges`. -/
theorem existsUnique_index_of_mem_decodeEdges {T R : ℕ} {ops : List (EdgeOp R)} {e : TreeEdge T}
    (he : e ∈ decodeEdges ops) :
    ∃! i : Fin ops.length, (decodeEdgeRecords (T := T) ops)[i.val]'(by simp) = some e := by
  obtain ⟨⟨i, hi⟩, hei, huniq⟩ :=
    existsUnique_of_recordsSrcUnique (recordsSrcUnique_decodeEdgeRecords ops) he
  exact ⟨⟨i, by simpa using hi⟩, hei, fun j hj =>
    Fin.ext (Fin.mk.inj (huniq ⟨j.val, (decodeEdgeRecords_length ops).symm ▸ j.isLt⟩ hj))⟩

/-- Prefix monotonicity of `decodeEdges` [BravermanRao2014, Section 4]. -/
theorem decodeEdges_take_subset {T R : ℕ} (ops : List (EdgeOp R)) {i j : ℕ} (hij : i ≤ j) :
    decodeEdges (T := T) (ops.take i) ⊆ decodeEdges (T := T) (ops.take j) := by
  simp only [decodeEdges, decodeEdgeRecords_take]
  exact recordsToFinset_take_subset hij

theorem decodeEdges_subset_append {T R : ℕ} (ops₁ ops₂ : List (EdgeOp R)) :
    decodeEdges (T := T) ops₁ ⊆ decodeEdges (T := T) (ops₁ ++ ops₂) := by
  have h := decodeEdges_take_subset (T := T) (ops₁ ++ ops₂) (i := ops₁.length)
    (j := (ops₁ ++ ops₂).length) (by simp)
  rwa [List.take_left, List.take_length] at h

@[simp, scoped grind =]
theorem decodeEdges_append_idle {T R : ℕ} (ops : List (EdgeOp R)) :
    decodeEdges (T := T) (ops ++ [EdgeOp.idle]) = decodeEdges (T := T) ops := by
  ext e
  simp [mem_decodeEdges_iff, decodeEdgeRecords_append_singleton]

/-- Single-step exact decoding for `decodeEdges`. -/
theorem decodeEdges_append_singleton_fresh {T R : ℕ} {ops : List (EdgeOp R)} {op : EdgeOp R}
    {base : TreeNode T} {e : TreeEdge T}
    (hnone : op.ptr = none → base = TreeNode.root T)
    (hsome : ∀ i, op.ptr = some i → ∃ g : TreeEdge T,
      (decodeEdgeRecords (T := T) ops)[i.val]? = some (some g) ∧ base = g.dst)
    (hcand : candidateEdge base op.bits = some e)
    (hfresh : ∀ e' ∈ decodeEdges ops, e'.src ≠ e.src) :
    decodeEdgeRecords (T := T) (ops ++ [op]) = decodeEdgeRecords (T := T) ops ++ [some e] ∧
      decodeEdges (T := T) (ops ++ [op]) = insert e (decodeEdges ops) := by
  have hstep : decodeEdgeStep (decodeEdgeRecords (T := T) ops) op = some e := by
    dsimp only [decodeEdgeStep]
    have hbase : (match op.ptr with
        | none => some (TreeNode.root T)
        | some i => ((decodeEdgeRecords (T := T) ops)[i.val]?).join.map TreeEdge.dst) =
        some base := by
      cases hp : op.ptr with
      | none => exact congrArg some (hnone hp).symm
      | some i =>
        obtain ⟨g, hg, rfl⟩ := hsome i hp
        simp [hg]
    rw [hbase, Option.bind_some]
    exact (acceptIfFresh_eq_some_iff _ _ e).mpr
      ⟨hcand, fun e' he' => hfresh e' (mem_decodeEdges_iff.mpr he')⟩
  refine ⟨by rw [decodeEdgeRecords_append_singleton, hstep], ?_⟩
  ext e'
  simp only [mem_decodeEdges_iff, decodeEdgeRecords_append_singleton, hstep, List.mem_append,
    List.mem_singleton, Option.some.injEq, mem_insert]
  tauto

/-! ### Five-symbol alphabet `DelimSym` and relative-offset packet encoder -/

/-- Five-symbol constant inner alphabet `{<, 0, 1, >, _}` [BravermanRao2014, Section 5]. -/
inductive DelimSym where
  /-- Opening delimiter `<`. -/
  | langle
  /-- Binary payload bit `0`. -/
  | bit0
  /-- Binary payload bit `1`. -/
  | bit1
  /-- Closing delimiter `>`. -/
  | rangle
  /-- Idle padding symbol (replaces the preprint p. 7 typo `(R, 00)`). -/
  | pad
  deriving DecidableEq, Repr

namespace DelimSym

/-- Encode a Boolean bit into `DelimSym` (`false ↦ bit0`, `true ↦ bit1`). -/
def ofBool : Bool → DelimSym
  | false => .bit0
  | true => .bit1

@[simp, scoped grind =]
theorem ofBool_false : ofBool false = .bit0 := by rfl

@[simp, scoped grind =]
theorem ofBool_true : ofBool true = .bit1 := by rfl

instance instFintype : Fintype DelimSym :=
  Fintype.ofEquiv (Fin 5)
    { toFun := fun i => match i.val with
        | 0 => .langle | 1 => .bit0 | 2 => .bit1 | 3 => .rangle | _ => .pad
      invFun := fun | .langle => 0 | .bit0 => 1 | .bit1 => 2 | .rangle => 3 | .pad => 4
      left_inv := fun ⟨v, hv⟩ => by match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

instance instNonempty : Nonempty DelimSym := ⟨.pad⟩

/-- The constant inner alphabet `DelimSym` has exact cardinality `5`. -/
@[simp, scoped grind =]
theorem card_delimSym : Fintype.card DelimSym = 5 := by
  change #(univ.map _) = 5
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

end DelimSym

/-- Binary payload encoding an optional relative grandparent offset `relPtr` and `≤ 2` branch bits
[BravermanRao2014, Section 5]. -/
def encodePayload : Option ℕ → StepBits → List Bool
  | _, .empty => []
  | none, .one b => [false, b]
  | none, .two b₁ b₂ => [true, false, b₁, b₂]
  | some l, .one b => [true, true, false, b] ++ Nat.bits l
  | some l, .two b₁ b₂ => [true, true, true, b₁, b₂] ++ Nat.bits l

/-- An empty step encodes to the empty payload. -/
@[simp, scoped grind =]
theorem encodePayload_empty (relPtr : Option ℕ) : encodePayload relPtr .empty = [] := by
  cases relPtr <;> rfl

/-- Payload encoding for a root one-bit step. -/
@[simp, scoped grind =]
theorem encodePayload_none_one (b : Bool) : encodePayload none (.one b) = [false, b] := by rfl

/-- Payload encoding for a root two-bit step. -/
@[simp, scoped grind =]
theorem encodePayload_none_two (b₁ b₂ : Bool) :
    encodePayload none (.two b₁ b₂) = [true, false, b₁, b₂] := by rfl

/-- Payload encoding for a relative-offset one-bit step. -/
@[simp, scoped grind =]
theorem encodePayload_some_one (l : ℕ) (b : Bool) :
    encodePayload (some l) (.one b) = [true, true, false, b] ++ Nat.bits l := by rfl

/-- Payload encoding for a relative-offset two-bit step. -/
@[simp, scoped grind =]
theorem encodePayload_some_two (l : ℕ) (b₁ b₂ : Bool) :
    encodePayload (some l) (.two b₁ b₂) = [true, true, true, b₁, b₂] ++ Nat.bits l := by rfl

private def decodePayload : List Bool → Option (Option ℕ × StepBits)
  | [false, b] => some (none, .one b)
  | [true, false, b₁, b₂] => some (none, .two b₁ b₂)
  | true :: true :: false :: b :: rest => some (some (Cslib.BitString.lsbValue rest), .one b)
  | true :: true :: true :: b₁ :: b₂ :: rest =>
      some (some (Cslib.BitString.lsbValue rest), .two b₁ b₂)
  | _ => none

private theorem decodePayload_encodePayload (relPtr : Option ℕ) {bits : StepBits}
    (hbits : bits ≠ .empty) : decodePayload (encodePayload relPtr bits) = some (relPtr, bits) := by
  cases relPtr <;> cases bits with
  | empty => exact (hbits rfl).elim
  | one _ | two _ _ => simp [encodePayload, decodePayload]

/-- Prefix-delimited relative-offset packet encoder over `DelimSym` [BravermanRao2014, Section 5].
-/
def encodeRelativeEdge (relPtr : Option ℕ) : StepBits → List DelimSym
  | .empty => [.pad]
  | bits => .langle :: (encodePayload relPtr bits).map DelimSym.ofBool ++ [.rangle]

@[simp, scoped grind =]
theorem encodeRelativeEdge_empty (relPtr : Option ℕ) :
    encodeRelativeEdge relPtr .empty = [.pad] := by rfl

@[scoped grind =]
theorem encodeRelativeEdge_of_ne_empty (relPtr : Option ℕ) {bits : StepBits}
    (hbits : bits ≠ .empty) :
    encodeRelativeEdge relPtr bits =
      .langle :: (encodePayload relPtr bits).map DelimSym.ofBool ++ [.rangle] := by
  cases bits with
  | empty => exact (hbits rfl).elim
  | one _ | two _ _ => rfl

theorem length_encodeRelativeEdge_none_le (bits : StepBits) :
    (encodeRelativeEdge none bits).length ≤ 6 := by
  cases bits <;> simp [encodeRelativeEdge, encodePayload]

scoped grind_pattern length_encodeRelativeEdge_none_le => encodeRelativeEdge none bits

/-- Relative-offset packet length bound `≤ 2 * Nat.log 2 (l + 2) + 6` [BravermanRao2014, Section 5].
-/
theorem length_encodeRelativeEdge_le (l : ℕ) (bits : StepBits) :
    (encodeRelativeEdge (some l) bits).length ≤ 2 * Nat.log 2 (l + 2) + 6 := by
  have hbits_le : (Nat.bits l).length ≤ Nat.log 2 (l + 2) + 1 := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact lt_trans (by omega : l < l + 2) (Nat.lt_pow_succ_log_self (by decide) (l + 2))
  have hbits_two : (Nat.bits l).length + 1 ≤ 2 * Nat.log 2 (l + 2) := by
    match l with
    | 0 | 1 | 2 | 3 => decide
    | m + 4 =>
      have : 2 ≤ Nat.log 2 (m + 4 + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
  cases bits with
  | empty => simp
  | one _ | two _ _ =>
    simp only [encodeRelativeEdge, encodePayload, List.length_append, List.length_cons,
      List.length_nil, List.length_map]
    omega

scoped grind_pattern length_encodeRelativeEdge_le => encodeRelativeEdge (some l) bits

/-! ### Section 5 delimited stream edge decoder `decodeDelimEdges` -/

/-- Online parser state after scanning a `DelimSym` stream. -/
@[ext]
structure DelimParseState (T : ℕ) where
  /-- Per-index accepted edges (`some e` at the closing `.rangle` index of a fresh edge `e`). -/
  records : List (Option (TreeEdge T))
  /-- Currently open `< ...` packet: `(openingIndex, accumulatedPayloadBits)`. -/
  openBuf : Option (ℕ × List Bool)
  deriving DecidableEq

/-- Advance the delimited parser state by one `DelimSym` symbol. -/
def stepDelimState {T : ℕ} (st : DelimParseState T) : DelimSym → DelimParseState T
  | .langle => ⟨st.records ++ [none], some (st.records.length, [])⟩
  | .bit0 => ⟨st.records ++ [none], st.openBuf.map fun p => (p.1, p.2 ++ [false])⟩
  | .bit1 => ⟨st.records ++ [none], st.openBuf.map fun p => (p.1, p.2 ++ [true])⟩
  | .pad => ⟨st.records ++ [none], none⟩
  | .rangle =>
    let cand : Option (TreeEdge T) :=
      st.openBuf.bind fun p =>
        (decodePayload p.2).bind fun q =>
          let base : Option (TreeNode T) :=
            match q.1 with
            | none => some (TreeNode.root T)
            | some l =>
              if l < p.1 then (st.records[p.1 - 1 - l]?).join.map TreeEdge.dst else none
          base.bind fun v => candidateEdge v q.2
    ⟨st.records ++ [acceptIfFresh st.records cand], none⟩

/-- Scanning `.langle` appends `none` to `records` and opens a fresh buffer at `st.records.length`.
-/
@[simp, scoped grind =]
theorem stepDelimState_langle {T : ℕ} (st : DelimParseState T) :
    stepDelimState st .langle = ⟨st.records ++ [none], some (st.records.length, [])⟩ := by rfl

/-- Scanning `.bit0` appends `none` to `records` and pushes `false` onto any open buffer. -/
@[simp, scoped grind =]
theorem stepDelimState_bit0 {T : ℕ} (st : DelimParseState T) :
    stepDelimState st .bit0 =
      ⟨st.records ++ [none], st.openBuf.map fun p => (p.1, p.2 ++ [false])⟩ := by rfl

/-- Scanning `.bit1` appends `none` to `records` and pushes `true` onto any open buffer. -/
@[simp, scoped grind =]
theorem stepDelimState_bit1 {T : ℕ} (st : DelimParseState T) :
    stepDelimState st .bit1 =
      ⟨st.records ++ [none], st.openBuf.map fun p => (p.1, p.2 ++ [true])⟩ := by rfl

/-- Scanning `.pad` appends `none` to `records` and closes any open buffer. -/
@[simp, scoped grind =]
theorem stepDelimState_pad {T : ℕ} (st : DelimParseState T) :
    stepDelimState st .pad = ⟨st.records ++ [none], none⟩ := by rfl

/-- Scanning `.rangle` always closes the open buffer. -/
@[simp, scoped grind =]
theorem stepDelimState_rangle_openBuf {T : ℕ} (st : DelimParseState T) :
    (stepDelimState st .rangle).openBuf = none := by rfl

/-- Scanning `.rangle` when no buffer is open appends `none` and keeps `openBuf = none`. -/
@[simp, scoped grind =]
theorem stepDelimState_rangle_of_openBuf_none {T : ℕ} {st : DelimParseState T}
    (h : st.openBuf = none) :
    stepDelimState st .rangle = ⟨st.records ++ [none], none⟩ := by
  simp [stepDelimState, h, acceptIfFresh]

/-- Scanning `.rangle` on a valid encoded payload resolves the candidate edge if fresh and closes
the open buffer. -/
theorem stepDelimState_rangle_encodePayload {T : ℕ} (st : DelimParseState T)
    {start : ℕ} {relPtr : Option ℕ} {bits : StepBits} (hbits : bits ≠ .empty)
    (hopen : st.openBuf = some (start, encodePayload relPtr bits)) :
    stepDelimState st .rangle =
      let base : Option (TreeNode T) :=
        relPtr.elim (some (TreeNode.root T)) fun l =>
          if l < start then (st.records[start - 1 - l]?).join.map TreeEdge.dst else none
      let res :=
        (base.bind fun v => candidateEdge v bits).bind fun e =>
          if ∃ e' ∈ st.records.filterMap id, e'.src = e.src then none else some e
      ⟨st.records ++ [res], none⟩ := by
  dsimp only [stepDelimState]
  rw [hopen, Option.bind_some, decodePayload_encodePayload relPtr hbits, Option.bind_some]
  have hacc : ∀ o : Option (TreeEdge T), acceptIfFresh st.records o =
      o.bind fun e => if ∃ e' ∈ st.records.filterMap id, e'.src = e.src then none else some e :=
    fun o => by cases o <;> rfl
  cases relPtr <;> exact congrArg (fun r => DelimParseState.mk (st.records ++ [r]) none) (hacc _)

/-- Scan a `DelimSym` stream left-to-right into a `DelimParseState`. -/
def decodeDelimState {T : ℕ} (s : List DelimSym) : DelimParseState T :=
  s.foldl stepDelimState ⟨[], none⟩

/-- Per-index decoded edge records for a `DelimSym` stream. -/
def decodeDelimRecords {T : ℕ} (s : List DelimSym) : List (Option (TreeEdge T)) :=
  (decodeDelimState (T := T) s).records

@[scoped grind =]
theorem decodeDelimRecords_eq {T : ℕ} (s : List DelimSym) :
    decodeDelimRecords (T := T) s = (decodeDelimState (T := T) s).records := by rfl

/-- Deterministic Section 5 delimited stream edge decoder `E(a)` [BravermanRao2014, Section 5]. -/
def decodeDelimEdges {T : ℕ} (s : List DelimSym) : Finset (TreeEdge T) :=
  recordsToFinset (decodeDelimRecords s)

@[simp, scoped grind =]
theorem decodeDelimState_nil {T : ℕ} : decodeDelimState (T := T) [] = ⟨[], none⟩ := by rfl

@[scoped grind =]
theorem decodeDelimState_append_singleton {T : ℕ} (s : List DelimSym) (sym : DelimSym) :
    decodeDelimState (T := T) (s ++ [sym]) = stepDelimState (decodeDelimState (T := T) s) sym := by
  simp [decodeDelimState]

private theorem decodeDelimRecords_append_exists {T : ℕ} (s : List DelimSym) (sym : DelimSym) :
    ∃ r, decodeDelimRecords (T := T) (s ++ [sym]) = decodeDelimRecords (T := T) s ++ [r] := by
  rw [decodeDelimRecords_eq, decodeDelimState_append_singleton]
  cases sym <;> exact ⟨_, rfl⟩

@[simp, scoped grind =]
theorem decodeDelimRecords_length {T : ℕ} (s : List DelimSym) :
    (decodeDelimRecords (T := T) s).length = s.length := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s sym ih =>
    obtain ⟨_, hr⟩ := decodeDelimRecords_append_exists (T := T) s sym
    simp [hr, ih]

@[simp, scoped grind =]
theorem decodeDelimState_append_langle_openBuf {T : ℕ} (s : List DelimSym) :
    (decodeDelimState (T := T) (s ++ [.langle])).openBuf = some (s.length, []) := by
  rw [decodeDelimState_append_singleton]
  simp [stepDelimState, ← decodeDelimRecords_eq]

private theorem decodeDelimState_openBuf_start_lt {T : ℕ} (s : List DelimSym) {start : ℕ}
    {acc : List Bool} (hopen : (decodeDelimState (T := T) s).openBuf = some (start, acc)) :
    start + acc.length < s.length := by
  induction s using List.reverseRecOn generalizing start acc with
  | nil => simp [decodeDelimState] at hopen
  | append_singleton s sym ih =>
    rw [decodeDelimState_append_singleton] at hopen
    cases sym with
    | langle =>
      simp only [stepDelimState, Option.some.injEq, Prod.mk.injEq] at hopen
      obtain ⟨rfl, rfl⟩ := hopen
      simp [← decodeDelimRecords_eq]
    | bit0 | bit1 =>
      simp only [stepDelimState, Option.map_eq_some_iff] at hopen
      obtain ⟨⟨st, bs⟩, hst, hp⟩ := hopen
      have := ih hst
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp
      omega
    | rangle | pad => simp [stepDelimState] at hopen

@[simp, scoped grind =]
theorem decodeDelimRecords_take {T : ℕ} (s : List DelimSym) (n : ℕ) :
    decodeDelimRecords (T := T) (s.take n) = (decodeDelimRecords (T := T) s).take n := by
  simpa using Cslib.ForMathlib.List.apply_take_of_append_singleton decodeDelimRecords
    decodeDelimRecords_append_exists s n

@[simp, scoped grind =]
theorem decodeDelimEdges_nil {T : ℕ} :
    (decodeDelimEdges ([] : List DelimSym) : Finset (TreeEdge T)) = ∅ := by
  simp [decodeDelimEdges, recordsToFinset, decodeDelimRecords]

@[scoped grind =]
theorem mem_decodeDelimEdges_iff {T : ℕ} {s : List DelimSym} {e : TreeEdge T} :
    e ∈ decodeDelimEdges s ↔ some e ∈ decodeDelimRecords (T := T) s :=
  mem_recordsToFinset_iff

private theorem recordsSrcUnique_decodeDelimRecords {T : ℕ} (s : List DelimSym) :
    RecordsSrcUnique (decodeDelimRecords (T := T) s) := by
  induction s using List.reverseRecOn with
  | nil =>
    intro i _ hi
    simp [decodeDelimRecords] at hi
  | append_singleton _ sym ih =>
    rw [decodeDelimRecords_eq, decodeDelimState_append_singleton]
    cases sym with
    | langle | bit0 | bit1 | pad => exact recordsSrcUnique_append_accept ih none
    | rangle => exact recordsSrcUnique_append_accept ih _

/-- `decodeDelimEdges s` is always consistent [BravermanRao2014, Section 5]. -/
theorem isConsistent_decodeDelimEdges {T : ℕ} (s : List DelimSym) :
    IsConsistent (decodeDelimEdges (T := T) s) :=
  isConsistent_of_recordsSrcUnique (recordsSrcUnique_decodeDelimRecords s)

/-- Unique-index assignment for `decodeDelimEdges`. -/
theorem existsUnique_index_of_mem_decodeDelimEdges {T : ℕ} {s : List DelimSym} {e : TreeEdge T}
    (he : e ∈ decodeDelimEdges s) :
    ∃! i : Fin s.length, (decodeDelimRecords (T := T) s)[i.val]'(by simp) = some e := by
  obtain ⟨⟨i, hi⟩, hei, huniq⟩ :=
    existsUnique_of_recordsSrcUnique (recordsSrcUnique_decodeDelimRecords s) he
  exact ⟨⟨i, by simpa using hi⟩, hei, fun j hj =>
    Fin.ext (Fin.mk.inj (huniq ⟨j.val, (decodeDelimRecords_length s).symm ▸ j.isLt⟩ hj))⟩

/-- Prefix monotonicity of `decodeDelimEdges` [BravermanRao2014, Section 5]. -/
theorem decodeDelimEdges_take_subset {T : ℕ} (s : List DelimSym) {i j : ℕ} (hij : i ≤ j) :
    decodeDelimEdges (T := T) (s.take i) ⊆ decodeDelimEdges (T := T) (s.take j) := by
  simp only [decodeDelimEdges, decodeDelimRecords_take]
  exact recordsToFinset_take_subset hij

theorem decodeDelimEdges_append_ne_rangle {T : ℕ} (s : List DelimSym) {sym : DelimSym}
    (hsym : sym ≠ .rangle) :
    decodeDelimEdges (T := T) (s ++ [sym]) = decodeDelimEdges (T := T) s := by
  cases sym with
  | rangle => exact (hsym rfl).elim
  | langle | bit0 | bit1 | pad =>
    ext e
    simp [mem_decodeDelimEdges_iff, decodeDelimRecords_eq, decodeDelimState_append_singleton,
      stepDelimState]

@[simp, scoped grind =]
theorem decodeDelimEdges_append_pad {T : ℕ} (s : List DelimSym) :
    decodeDelimEdges (T := T) (s ++ [.pad]) = decodeDelimEdges (T := T) s :=
  decodeDelimEdges_append_ne_rangle s (by simp)

private theorem decodeDelimState_append_map_ofBool {T : ℕ} (s : List DelimSym) (start : ℕ)
    (acc bs : List Bool) (hopen : (decodeDelimState (T := T) s).openBuf = some (start, acc)) :
    decodeDelimState (T := T) (s ++ bs.map DelimSym.ofBool) =
      ⟨decodeDelimRecords (T := T) s ++ List.replicate bs.length none,
        some (start, acc ++ bs)⟩ := by
  induction bs using List.reverseRecOn with
  | nil => exact DelimParseState.ext (by simp [decodeDelimRecords_eq]) (by simpa using hopen)
  | append_singleton bs b ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc,
      decodeDelimState_append_singleton, ih]
    cases b <;> simp [stepDelimState, List.replicate_succ', List.append_assoc]

/-- Completing a partially opened packet buffer decodes and inserts the exact target edge `e`. -/
theorem decodeDelimEdges_append_finish_packet {T : ℕ} {s : List DelimSym} {start : ℕ}
    {acc rest : List Bool} {relPtr : Option ℕ} {bits : StepBits} {base : TreeNode T}
    {e : TreeEdge T} (hopen : (decodeDelimState (T := T) s).openBuf = some (start, acc))
    (hpay : acc ++ rest = encodePayload relPtr bits)
    (hnone : relPtr = none → base = TreeNode.root T)
    (hsome : ∀ l, relPtr = some l → l < start ∧ ∃ g : TreeEdge T,
      (decodeDelimRecords (T := T) s)[start - 1 - l]? = some (some g) ∧ base = g.dst)
    (hcand : candidateEdge base bits = some e)
    (hfresh : ∀ e' ∈ decodeDelimEdges s, e'.src ≠ e.src) :
    decodeDelimRecords (T := T) (s ++ rest.map DelimSym.ofBool ++ [.rangle]) =
        decodeDelimRecords (T := T) s ++ List.replicate rest.length none ++ [some e] ∧
      decodeDelimEdges (T := T) (s ++ rest.map DelimSym.ofBool ++ [.rangle]) =
        insert e (decodeDelimEdges s) := by
  have hbits : bits ≠ .empty := by
    rintro rfl
    simp at hcand
  have hstart : start ≤ s.length := by
    have := decodeDelimState_openBuf_start_lt s hopen
    omega
  have hstep :
      decodeDelimRecords (T := T) (s ++ rest.map DelimSym.ofBool ++ [.rangle]) =
        decodeDelimRecords (T := T) s ++ List.replicate rest.length none ++ [some e] := by
    rw [decodeDelimRecords_eq, decodeDelimState_append_singleton,
      decodeDelimState_append_map_ofBool s start acc rest hopen]
    dsimp only [stepDelimState]
    congr 2
    rw [Option.bind_some, hpay, decodePayload_encodePayload relPtr hbits, Option.bind_some]
    dsimp only
    have hcand' :
        ((match relPtr with
          | none => some (TreeNode.root T)
          | some l =>
            if l < start then
              ((decodeDelimRecords (T := T) s ++
                List.replicate rest.length none)[start - 1 - l]?).join.map TreeEdge.dst
            else none).bind fun v => candidateEdge v bits) = some e := by
      cases relPtr with
      | none => rw [← hnone rfl, Option.bind_some, hcand]
      | some l =>
        dsimp only
        obtain ⟨hl, g, hg, rfl⟩ := hsome l rfl
        have hlt : start - 1 - l < (decodeDelimRecords (T := T) s).length := by
          rw [decodeDelimRecords_length]
          omega
        rw [ite_eq_left hl, List.getElem?_append_left hlt, hg]
        exact hcand
    rw [hcand']
    refine (acceptIfFresh_eq_some_iff _ _ e).mpr ⟨rfl, fun e' he' => ?_⟩
    rcases List.mem_append.mp he' with h1 | h2
    · exact hfresh e' (mem_decodeDelimEdges_iff.mpr h1)
    · exact absurd (List.eq_of_mem_replicate h2) (by simp)
  refine ⟨hstep, ?_⟩
  ext e'
  simp only [mem_decodeDelimEdges_iff, hstep, List.mem_append, List.mem_singleton,
    List.mem_replicate, ne_eq, reduceCtorEq, and_false, or_false, mem_insert, Option.some.injEq]
  tauto

/-- **Exact round-trip decoding for `encodeRelativeEdge` and `decodeDelimEdges`**
[BravermanRao2014, Section 5]. -/
theorem decodeDelimEdges_append_encodeRelativeEdge {T : ℕ} {s : List DelimSym}
    {relPtr : Option ℕ} {bits : StepBits} {base : TreeNode T} {e : TreeEdge T}
    (hnone : relPtr = none → base = TreeNode.root T)
    (hsome : ∀ l, relPtr = some l → l < s.length ∧ ∃ g : TreeEdge T,
      (decodeDelimRecords (T := T) s)[s.length - 1 - l]? = some (some g) ∧ base = g.dst)
    (hcand : candidateEdge base bits = some e)
    (hfresh : ∀ e' ∈ decodeDelimEdges s, e'.src ≠ e.src) :
    decodeDelimEdges (T := T) (s ++ encodeRelativeEdge relPtr bits) =
      insert e (decodeDelimEdges s) := by
  have hbits : bits ≠ .empty := by
    rintro rfl
    simp at hcand
  have hEeq := decodeDelimEdges_append_ne_rangle (T := T) s (sym := .langle) (by simp)
  have hfin := decodeDelimEdges_append_finish_packet (T := T) (s := s ++ [.langle])
    (start := s.length) (acc := []) (rest := encodePayload relPtr bits)
    (decodeDelimState_append_langle_openBuf s) (List.nil_append _) hnone
    (fun l hl => by
      obtain ⟨hlt0, g, hg, rfl⟩ := hsome l hl
      have hlt : s.length - 1 - l < (decodeDelimRecords (T := T) s).length := by
        rw [decodeDelimRecords_length]
        omega
      refine ⟨hlt0, g, ?_, rfl⟩
      rw [decodeDelimRecords_eq, decodeDelimState_append_singleton]
      simpa [stepDelimState_langle, ← decodeDelimRecords_eq,
        List.getElem?_append_left hlt] using hg)
    hcand (fun e' he' => hfresh e' (by rwa [hEeq] at he'))
  rw [show s ++ encodeRelativeEdge relPtr bits =
      s ++ [.langle] ++ (encodePayload relPtr bits).map DelimSym.ofBool ++ [.rangle] by
    rw [encodeRelativeEdge_of_ne_empty relPtr hbits]
    simp [List.append_assoc], hfin.2, hEeq]

/-! ### Inline positive and negative boundary witnesses -/

-- Witness 1 (positive): exact round-trip decoding of a root edge in both decoders.
private example :
    let e₀ : TreeEdge 2 := ⟨TreeNode.root 2, by simp, true⟩
    decodeEdges (T := 2) ([⟨none, .one true⟩] : List (EdgeOp 2)) = {e₀} ∧
      decodeDelimEdges (T := 2) (encodeRelativeEdge none (.one true)) = {e₀} := by
  intro e₀
  have h1 := (decodeEdges_append_singleton_fresh (T := 2) (R := 2) (ops := [])
    (op := ⟨none, .one true⟩) (base := TreeNode.root 2) (e := e₀) (fun _ => rfl)
    (fun _ h => by cases h) (candidateEdge_one _ _ (by simp)) (by simp)).2
  have h2 := decodeDelimEdges_append_encodeRelativeEdge (T := 2) (s := []) (relPtr := none)
    (bits := .one true) (base := TreeNode.root 2) (e := e₀) (fun _ => rfl)
    (fun _ h => by cases h) (candidateEdge_one _ _ (by simp)) (by simp)
  simpa using And.intro h1 h2

-- Witness 2 (negative): conflicting root edge is rejected, and truncated packet decodes to `∅`.
private example :
    let e₀ : TreeEdge 2 := ⟨TreeNode.root 2, by simp, false⟩
    decodeEdges (T := 2) ([⟨none, .one false⟩, ⟨none, .one true⟩] : List (EdgeOp 2)) = {e₀} ∧
      decodeDelimEdges (T := 2) [.langle, .bit0, .bit1] = ∅ := by
  intro e₀
  have h1 := decodeEdges_append_singleton_fresh (T := 2) (R := 2) (ops := [])
    (op := ⟨none, .one false⟩) (base := TreeNode.root 2) (e := e₀) (fun _ => rfl)
    (fun _ h => by cases h) (candidateEdge_one _ _ (by simp)) (by simp)
  rw [List.nil_append, decodeEdgeRecords_nil, List.nil_append] at h1
  refine ⟨?_, ?_⟩
  · have hrej : decodeEdgeStep [some e₀] (⟨none, .one true⟩ : EdgeOp 2) = none := by
      rw [decodeEdgeStep_eq]
      dsimp only
      rw [Option.bind_some, candidateEdge_one _ _ (by simp)]
      simp [e₀]
    ext e
    rw [show ([⟨none, .one false⟩, ⟨none, .one true⟩] : List (EdgeOp 2)) =
        [⟨none, .one false⟩] ++ [⟨none, .one true⟩] from rfl,
      mem_decodeEdges_iff, decodeEdgeRecords_append_singleton, h1.1, hrej]
    simp
  · rw [show ([.langle, .bit0, .bit1] : List DelimSym) =
        (([] ++ [.langle]) ++ [.bit0]) ++ [.bit1] from rfl,
      decodeDelimEdges_append_ne_rangle _ (by simp),
      decodeDelimEdges_append_ne_rangle _ (by simp),
      decodeDelimEdges_append_ne_rangle _ (by simp),
      decodeDelimEdges_nil]

end Cslib.Communication.InteractiveCoding
