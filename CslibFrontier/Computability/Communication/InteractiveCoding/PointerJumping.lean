/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import CslibFrontier.Computability.Communication.Protocol.Alternating

/-!
# Binary protocol trees and the pointer-jumping reduction

Braverman and Rao reduce simulating any deterministic two-party communication protocol over a
noisy channel to a two-party *pointer-jumping* problem on a complete binary tree of depth `T`
[BravermanRao2014, Section 2].

A vertex `v : TreeNode T` is a root-to-node bit path of length at most `T`, and a directed edge
`e : TreeEdge T` descends from an internal vertex `e.src` along `e.bit` to `e.dst`. Internal edges
split by source-depth parity into Alice's even-depth edges (`TreeEdge.IsAliceEdge`) and Bob's
odd-depth edges (`TreeEdge.IsBobEdge`). A consistent edge set (`IsConsistent E`) has at most one
outgoing edge per vertex; `maxVertex E` is the maximal vertex reachable from the root along unique
outgoing edges in `E`.

Normalizing any `p : Cslib.Communication.Protocol X Y Z` via `Protocol.alternate p true` (depth
`≤ 2 * p.depth`) produces consistent edge sets `aliceEdgeSet p x` and `bobEdgeSet p y` and a leaf
evaluator `leafOutput p` such that `maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)` is a
depth-`2 * p.depth` leaf whose `leafOutput` equals `p.run x y`.

## Main definitions

* `Cslib.Communication.InteractiveCoding.TreeNode`, `.depth`, `.root`, `.IsLeaf`, `.child`,
  `.take`: vertices of the depth-`T` binary tree.
* `Cslib.Communication.InteractiveCoding.TreeEdge`, `.dst`, `.IsAliceEdge`, `.IsBobEdge`:
  directed edges and even/odd party ownership.
* `Cslib.Communication.InteractiveCoding.IsConsistent`, `Reachable`, `maxVertex`: consistent edge
  subsets, root reachability, and the maximal reachable vertex `v(E)`.
* `Cslib.Communication.InteractiveCoding.subprotocol`, `aliceBranch`, `bobBranch`,
  `aliceEdgeSet`, `bobEdgeSet`, `leafOutput`: Protocol-to-Pointer-Jumping reduction on depth
  `2 * p.depth`.

## Main results

* `Cslib.Communication.InteractiveCoding.IsConsistent.union_of_alice_bob`: disjoint-parity union
  preserves consistency.
* `Cslib.Communication.InteractiveCoding.reachable_maxVertex`, `maxVertex_eq_iff`,
  `isPrefix_maxVertex_mono`, `isLeaf_maxVertex_of_total`, `depth_maxVertex_lt_insert`:
  characterization, monotonicity, leaf-reaching, and one-edge progress for `maxVertex`.
* `Cslib.Communication.InteractiveCoding.isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet`,
  `leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet`, `leafOutput_eq_run_of_depth_zero`:
  complete Protocol-to-Pointer-Jumping reduction recovering `p.run x y`
  [BravermanRao2014, Section 2].

## References

* [M. Braverman, A. Rao, *Toward Coding for Maximum Errors in Interactive Communication*]
  [BravermanRao2014], Section 2 (pp. 2-3).
* [R. Gelles, *Coding for Interactive Communication: A Survey*][Gelles2017], Section 2.1
  (*The tree codes paradigm*, v1.3, pp. 12-13).
* In-repo alternating bit-protocol normalization from
  `CslibFrontier.Computability.Communication.Protocol.Alternating` (Sam).
-/

public section

namespace Cslib.Communication.InteractiveCoding

open Finset

/-! ### Depth-`T` binary protocol trees and directed edges -/

private theorem sigma_ofFn_eq {N : ℕ} {α : ℕ → Type*} (d : Fin N) (f : Fin d.val → Bool)
    (g : ∀ k, (Fin k → Bool) → α k) :
    (⟨⟨(List.ofFn f).length, List.length_ofFn ▸ d.isLt⟩,
        g (List.ofFn f).length (fun i => (List.ofFn f)[i.val])⟩ : Σ k : Fin N, α k.val) =
      ⟨d, g d.val f⟩ := by
  rcases d with ⟨d, hd⟩
  have haux : ∀ (l : List Bool) (hl : l.length = d),
      (∀ i : Fin l.length, l[i.val] = f ⟨i.val, hl ▸ i.isLt⟩) →
      (⟨⟨l.length, hl ▸ hd⟩, g l.length fun i => l[i.val]⟩ : Σ k : Fin N, α k.val) =
        ⟨⟨d, hd⟩, g d f⟩ := by
    rintro l rfl hf
    congr 1
    exact congrArg (g l.length) (funext hf)
  exact haux (List.ofFn f) List.length_ofFn fun _ => by simp

/-- A vertex in the depth-`T` complete binary tree (root-to-vertex bit path)
[BravermanRao2014, Section 2]. -/
@[ext]
structure TreeNode (T : ℕ) where
  /-- Path of branch bits from the root to this vertex. -/
  path : List Bool
  /-- Depth bound: the path has length at most `T`. -/
  length_le : path.length ≤ T
  deriving DecidableEq

namespace TreeNode

variable {T : ℕ}

/-- The depth of a vertex in the depth-`T` binary tree. -/
def depth (v : TreeNode T) : ℕ := v.path.length

/-- Explicit formula for `TreeNode.depth`. -/
@[scoped grind =]
theorem depth_eq (v : TreeNode T) : v.depth = v.path.length := by rfl

/-- Every vertex in a depth-`T` tree has depth at most `T`. -/
theorem depth_le (v : TreeNode T) : v.depth ≤ T := v.length_le

scoped grind_pattern depth_le => TreeNode.depth v

/-- The root vertex (empty path, depth `0`). -/
def root (T : ℕ) : TreeNode T := ⟨[], Nat.zero_le T⟩

/-- The root vertex has empty path. -/
@[simp, scoped grind =]
theorem path_root (T : ℕ) : (root T).path = [] := by rfl

/-- The root vertex has depth `0`. -/
@[simp, scoped grind =]
theorem depth_root (T : ℕ) : (root T).depth = 0 := by rfl

/-- A vertex is a leaf of the depth-`T` binary tree when its depth equals `T`. -/
@[expose] def IsLeaf (v : TreeNode T) : Prop := v.depth = T

/-- The `b`-child of an internal vertex `v` (`v.depth < T`). -/
def child (v : TreeNode T) (hv : v.depth < T) (b : Bool) : TreeNode T :=
  ⟨v.path ++ [b], by simpa [depth] using Nat.succ_le_of_lt hv⟩

/-- The path of `v.child hv b` appends `[b]` to `v.path`. -/
@[simp, scoped grind =]
theorem path_child (v : TreeNode T) (hv : v.depth < T) (b : Bool) :
    (v.child hv b).path = v.path ++ [b] := by rfl

/-- Stepping to a child increases depth by `1`. -/
@[simp, scoped grind =]
theorem depth_child (v : TreeNode T) (hv : v.depth < T) (b : Bool) :
    (v.child hv b).depth = v.depth + 1 := by
  simp [depth, child]

/-- Truncate a vertex `v` to its ancestor at depth `min k v.depth`. -/
def take (v : TreeNode T) (k : ℕ) : TreeNode T :=
  ⟨v.path.take k, (List.length_take_le' k v.path).trans v.length_le⟩

/-- The path of `v.take k` is `v.path.take k`. -/
@[simp, scoped grind =]
theorem path_take (v : TreeNode T) (k : ℕ) : (v.take k).path = v.path.take k := by rfl

/-- The depth of `v.take k` is `min k v.depth`. -/
@[simp, scoped grind =]
theorem depth_take (v : TreeNode T) (k : ℕ) : (v.take k).depth = min k v.depth := by
  simp [depth, take]

/-- Taking depth `0` recovers the root. -/
@[simp, scoped grind =]
theorem take_zero (v : TreeNode T) : v.take 0 = root T :=
  TreeNode.ext (by simp)

/-- Taking at least `v.depth` leaves `v` unchanged. -/
@[simp, scoped grind =]
theorem take_of_le (v : TreeNode T) {k : ℕ} (hk : v.depth ≤ k) : v.take k = v :=
  TreeNode.ext (List.take_of_length_le hk)

/-- Truncating `v` at `k < v.depth` yields an internal vertex of depth strictly less than `T`. -/
theorem depth_take_lt (v : TreeNode T) {k : ℕ} (hk : k < v.depth) : (v.take k).depth < T := by
  have hle := v.depth_le
  rw [depth_take]
  omega

/-- Taking `k + 1` steps along `v` appends the `k`-th bit of `v.path` to `v.take k`. -/
theorem take_succ (v : TreeNode T) {k : ℕ} (hk : k < v.depth) :
    v.take (k + 1) = (v.take k).child (v.depth_take_lt hk) v.path[k] :=
  TreeNode.ext (by simp [List.take_succ_eq_append_getElem hk])

instance instFintype (T : ℕ) : Fintype (TreeNode T) :=
  Fintype.ofEquiv (Σ d : Fin (T + 1), Fin d.val → Bool)
    { toFun := fun ⟨d, f⟩ => ⟨List.ofFn f, by simpa using Nat.le_of_lt_succ d.isLt⟩
      invFun := fun v => ⟨⟨v.path.length, Nat.lt_succ_of_le v.length_le⟩, fun i => v.path[i.val]⟩
      left_inv := fun ⟨d, f⟩ => by exact sigma_ofFn_eq d f fun _ h => h
      right_inv := fun v =>
        TreeNode.ext (List.ext_getElem (by simp) fun _ _ _ => by simp) }

end TreeNode

/-- A directed downward edge in the depth-`T` binary tree [BravermanRao2014, Section 2]. -/
@[ext]
structure TreeEdge (T : ℕ) where
  /-- Source (parent) vertex of the edge. -/
  src : TreeNode T
  /-- Source vertex is internal (depth strictly less than `T`). -/
  src_depth_lt : src.depth < T
  /-- Branch bit (`false` for left child, `true` for right child). -/
  bit : Bool
  deriving DecidableEq

namespace TreeEdge

variable {T : ℕ}

/-- The destination (child) vertex of edge `e`. -/
def dst (e : TreeEdge T) : TreeNode T := e.src.child e.src_depth_lt e.bit

/-- The path of `e.dst` appends `[e.bit]` to `e.src.path`. -/
@[simp, scoped grind =]
theorem path_dst (e : TreeEdge T) : e.dst.path = e.src.path ++ [e.bit] := by rfl

/-- The destination vertex has depth `e.src.depth + 1`. -/
@[simp, scoped grind =]
theorem depth_dst (e : TreeEdge T) : e.dst.depth = e.src.depth + 1 :=
  e.src.depth_child e.src_depth_lt e.bit

/-- Distinct edges in a binary tree have distinct destination vertices. -/
theorem dst_injective : Function.Injective (dst (T := T)) := by
  intro e₁ e₂ h
  have hp : e₁.src.path ++ [e₁.bit] = e₂.src.path ++ [e₂.bit] := congrArg TreeNode.path h
  have hpair := List.append_inj_left' hp rfl
  have hbit : [e₁.bit] = [e₂.bit] := List.append_cancel_left (hpair ▸ hp)
  exact TreeEdge.ext (TreeNode.ext hpair) (List.cons.inj hbit).1

/-- An edge belongs to Alice when its source vertex has even depth [BravermanRao2014, Section 2]. -/
@[expose] def IsAliceEdge (e : TreeEdge T) : Prop := e.src.depth % 2 = 0

/-- An edge belongs to Bob when its source vertex has odd depth [BravermanRao2014, Section 2]. -/
@[expose] def IsBobEdge (e : TreeEdge T) : Prop := e.src.depth % 2 = 1

instance instDecidablePredIsAliceEdge : DecidablePred (IsAliceEdge (T := T)) :=
  fun e => inferInstanceAs (Decidable (e.src.depth % 2 = 0))

instance instDecidablePredIsBobEdge : DecidablePred (IsBobEdge (T := T)) :=
  fun e => inferInstanceAs (Decidable (e.src.depth % 2 = 1))

/-- Every edge belongs to Bob if and only if it does not belong to Alice. -/
@[simp, scoped grind =]
theorem not_isAliceEdge_iff_isBobEdge (e : TreeEdge T) : ¬e.IsAliceEdge ↔ e.IsBobEdge := by
  simp only [IsAliceEdge, IsBobEdge]
  omega

/-- Every edge belongs to Alice if and only if it does not belong to Bob. -/
@[simp, scoped grind =]
theorem not_isBobEdge_iff_isAliceEdge (e : TreeEdge T) : ¬e.IsBobEdge ↔ e.IsAliceEdge := by
  simp only [IsAliceEdge, IsBobEdge]
  omega

/-- Every edge in the protocol tree belongs to either Alice or Bob. -/
theorem isAliceEdge_or_isBobEdge (e : TreeEdge T) : e.IsAliceEdge ∨ e.IsBobEdge := by
  simp only [IsAliceEdge, IsBobEdge]
  omega

instance instFintype (T : ℕ) : Fintype (TreeEdge T) :=
  Fintype.ofEquiv (Σ d : Fin T, (Fin d.val → Bool) × Bool)
    { toFun := fun ⟨d, (f, b)⟩ =>
        ⟨⟨List.ofFn f, by simp [d.isLt.le]⟩, by simp [TreeNode.depth_eq], b⟩
      invFun := fun e =>
        ⟨⟨e.src.path.length, TreeNode.depth_eq e.src ▸ e.src_depth_lt⟩,
          (fun i => e.src.path[i.val], e.bit)⟩
      left_inv := fun ⟨d, (f, b)⟩ => by exact sigma_ofFn_eq d f fun _ h => (h, b)
      right_inv := fun e =>
        TreeEdge.ext (TreeNode.ext (List.ext_getElem (by simp) fun _ _ _ => by simp)) rfl }

end TreeEdge

/-! ### Consistent edge sets, reachability, and maximal reachable vertex -/

section MaxVertex

variable {T : ℕ}

/-- An edge set `E` is *consistent* if each internal vertex has at most one outgoing edge in `E`. -/
@[expose] def IsConsistent (E : Finset (TreeEdge T)) : Prop :=
  ∀ ⦃e₁ e₂ : TreeEdge T⦄, e₁ ∈ E → e₂ ∈ E → e₁.src = e₂.src → e₁ = e₂

/-- The empty edge set is consistent. -/
@[simp]
theorem isConsistent_empty : IsConsistent (∅ : Finset (TreeEdge T)) :=
  fun _ _ h => (notMem_empty _ h).elim

/-- Consistency is preserved by taking subsets. -/
theorem IsConsistent.subset {E₁ E₂ : Finset (TreeEdge T)} (h₂ : IsConsistent E₂)
    (hsub : E₁ ⊆ E₂) : IsConsistent E₁ :=
  fun _ _ he₁ he₂ hsrc => h₂ (hsub he₁) (hsub he₂) hsrc

/-- Inserting an edge whose source has no conflicting outgoing edge preserves consistency. -/
theorem IsConsistent.insert {E : Finset (TreeEdge T)} (hE : IsConsistent E) {e : TreeEdge T}
    (hfresh : ∀ e' ∈ E, e'.src = e.src → e' = e) : IsConsistent (insert e E) := by
  intro e₁ e₂ he₁ he₂ hsrc
  rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
  · rfl
  · exact (hfresh e₂ he₂' hsrc.symm).symm
  · exact hfresh e₁ he₁' hsrc
  · exact hE he₁' he₂' hsrc

/-- The union of consistent Alice and Bob edge sets is consistent (even/odd depths are disjoint). -/
theorem IsConsistent.union_of_alice_bob {E_A E_B : Finset (TreeEdge T)}
    (hA : IsConsistent E_A) (hB : IsConsistent E_B)
    (hAlice : ∀ e ∈ E_A, e.IsAliceEdge) (hBob : ∀ e ∈ E_B, e.IsBobEdge) :
    IsConsistent (E_A ∪ E_B) := by
  intro e₁ e₂ he₁ he₂ hsrc
  rcases mem_union.mp he₁ with h₁ | h₁ <;> rcases mem_union.mp he₂ with h₂ | h₂
  · exact hA h₁ h₂ hsrc
  · have ha : e₂.src.depth % 2 = 0 := hsrc ▸ hAlice e₁ h₁
    have hb : e₂.src.depth % 2 = 1 := hBob e₂ h₂
    omega
  · have hb : e₂.src.depth % 2 = 1 := hsrc ▸ hBob e₁ h₁
    have ha : e₂.src.depth % 2 = 0 := hAlice e₂ h₂
    omega
  · exact hB h₁ h₂ hsrc

/-- A vertex `v` is reachable from root in `E` if every edge on its root-to-`v` path lies in `E`. -/
@[expose] def Reachable (E : Finset (TreeEdge T)) (v : TreeNode T) : Prop :=
  ∀ (k : ℕ) (hk : k < v.depth),
    (⟨v.take k, v.depth_take_lt hk, v.path[k]⟩ : TreeEdge T) ∈ E

/-- The root vertex is reachable in every edge set. -/
@[simp]
theorem reachable_root (E : Finset (TreeEdge T)) : Reachable E (TreeNode.root T) :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- Reachability is monotone in the edge set `E`. -/
theorem Reachable.mono {E₁ E₂ : Finset (TreeEdge T)} (hsub : E₁ ⊆ E₂) {v : TreeNode T}
    (hv : Reachable E₁ v) : Reachable E₂ v :=
  fun k hk => hsub (hv k hk)

/-- Every ancestor prefix of a reachable vertex is reachable. -/
theorem Reachable.take {E : Finset (TreeEdge T)} {v : TreeNode T} (hv : Reachable E v) (m : ℕ) :
    Reachable E (v.take m) := by
  intro k hk
  obtain ⟨hkm, hkv⟩ := Nat.lt_min.mp (by simpa using hk)
  have he : (⟨(v.take m).take k, (v.take m).depth_take_lt hk, (v.take m).path[k]⟩ : TreeEdge T) =
      ⟨v.take k, v.depth_take_lt hkv, v.path[k]⟩ :=
    TreeEdge.ext (TreeNode.ext (by simp [List.take_take, Nat.min_eq_left hkm.le])) List.getElem_take
  rw [he]
  exact hv k hkv

/-- A child `v.child hv b` is reachable in `E` iff `v` is reachable and `⟨v, hv, b⟩ ∈ E`. -/
theorem reachable_child_iff {E : Finset (TreeEdge T)} {v : TreeNode T} (hv : v.depth < T)
    (b : Bool) :
    Reachable E (v.child hv b) ↔ Reachable E v ∧ (⟨v, hv, b⟩ : TreeEdge T) ∈ E := by
  have hpref : ∀ {k : ℕ} (hk : k < v.depth) (hk' : k < (v.child hv b).depth),
      (⟨(v.child hv b).take k, (v.child hv b).depth_take_lt hk',
        (v.child hv b).path[k]⟩ : TreeEdge T) = ⟨v.take k, v.depth_take_lt hk, v.path[k]⟩ :=
    fun hk _ => TreeEdge.ext (TreeNode.ext (by simp [List.take_append_of_le_length hk.le]))
      (by simp [List.getElem_append_left hk])
  have hlast : ∀ (hk' : v.depth < (v.child hv b).depth),
      (⟨(v.child hv b).take v.depth, (v.child hv b).depth_take_lt hk',
        (v.child hv b).path[v.depth]⟩ : TreeEdge T) = ⟨v, hv, b⟩ :=
    fun _ => TreeEdge.ext (TreeNode.ext (by simp [TreeNode.depth])) (by simp [TreeNode.depth])
  constructor
  · intro h
    refine ⟨fun k hk => ?_, hlast (by simp) ▸ h v.depth (by simp)⟩
    have hk' : k < (v.child hv b).depth := by simpa using Nat.lt_succ_of_lt hk
    exact hpref hk hk' ▸ h k hk'
  · rintro ⟨hvr, hedge⟩ k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa [TreeNode.depth_child] using hk)) with
      hlt | rfl
    · exact (hpref hlt hk).symm ▸ hvr k hlt
    · exact (hlast hk).symm ▸ hedge

private def followFrom (E : Finset (TreeEdge T)) : ℕ → TreeNode T → TreeNode T
  | 0, v => v
  | fuel + 1, v =>
    if hv : v.depth < T then
      match decide ((⟨v, hv, false⟩ : TreeEdge T) ∈ E),
          decide ((⟨v, hv, true⟩ : TreeEdge T) ∈ E) with
      | true, false => followFrom E fuel (v.child hv false)
      | false, true => followFrom E fuel (v.child hv true)
      | _, _ => v
    else v

/-- Maximal vertex reachable from the root via unique edges in `E` (`v(E)` in
[BravermanRao2014, Section 2]). -/
def maxVertex (E : Finset (TreeEdge T)) : TreeNode T := followFrom E T (TreeNode.root T)

private theorem followFrom_empty (fuel : ℕ) (v : TreeNode T) :
    followFrom (∅ : Finset (TreeEdge T)) fuel v = v := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [followFrom]
    split_ifs <;> rfl

/-- The maximal reachable vertex of the empty edge set is the root. -/
@[simp, scoped grind =]
theorem maxVertex_empty : maxVertex (∅ : Finset (TreeEdge T)) = TreeNode.root T :=
  followFrom_empty T (TreeNode.root T)

private theorem reachable_followFrom {E : Finset (TreeEdge T)} (fuel : ℕ) {v : TreeNode T}
    (hv : Reachable E v) : Reachable E (followFrom E fuel v) := by
  induction fuel generalizing v with
  | zero => exact hv
  | succ fuel ih =>
    simp only [followFrom]
    split_ifs with hlt
    · cases h0 : decide ((⟨v, hlt, false⟩ : TreeEdge T) ∈ E) <;>
        cases h1 : decide ((⟨v, hlt, true⟩ : TreeEdge T) ∈ E)
      · exact hv
      · exact ih ((reachable_child_iff hlt true).mpr ⟨hv, of_decide_eq_true h1⟩)
      · exact ih ((reachable_child_iff hlt false).mpr ⟨hv, of_decide_eq_true h0⟩)
      · exact hv
    · exact hv

/-- `maxVertex E` is always reachable from the root in `E`. -/
theorem reachable_maxVertex (E : Finset (TreeEdge T)) : Reachable E (maxVertex E) :=
  reachable_followFrom T (reachable_root E)

private theorem followFrom_no_outgoing {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    (fuel : ℕ) {v : TreeNode T} (hfuel : T - v.depth ≤ fuel) :
    ∀ e ∈ E, e.src ≠ followFrom E fuel v := by
  induction fuel generalizing v with
  | zero =>
    intro e _ hsrc
    have := e.src_depth_lt
    rw [hsrc, followFrom] at this
    omega
  | succ fuel ih =>
    simp only [followFrom]
    split_ifs with hlt
    · cases h0 : decide ((⟨v, hlt, false⟩ : TreeEdge T) ∈ E) <;>
        cases h1 : decide ((⟨v, hlt, true⟩ : TreeEdge T) ∈ E)
      · intro e he hsrc
        have hmem : (⟨v, hlt, e.bit⟩ : TreeEdge T) ∈ E := by
          rwa [show (⟨v, hlt, e.bit⟩ : TreeEdge T) = e from TreeEdge.ext hsrc.symm rfl]
        cases hb : e.bit <;> rw [hb] at hmem
        · exact absurd hmem (of_decide_eq_false h0)
        · exact absurd hmem (of_decide_eq_false h1)
      · exact ih (by grind [TreeNode.depth_child])
      · exact ih (by grind [TreeNode.depth_child])
      · exfalso
        have heq := hE (of_decide_eq_true h0) (of_decide_eq_true h1) rfl
        exact Bool.false_ne_true (congrArg TreeEdge.bit heq)
    · intro e _ hsrc
      have := e.src_depth_lt
      rw [hsrc] at this
      exact hlt this

/-- For a consistent edge set `E`, `maxVertex E` has no outgoing edges in `E`. -/
theorem maxVertex_no_outgoing {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    {e : TreeEdge T} (he : e ∈ E) : e.src ≠ maxVertex E :=
  followFrom_no_outgoing hE T (by simp) e he

/-- In a consistent edge set `E`, any two reachable vertices are comparable by path prefix. -/
theorem isPrefix_of_reachable_of_depth_le {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    {u v : TreeNode T} (hu : Reachable E u) (hv : Reachable E v) (hle : u.depth ≤ v.depth) :
    u.path <+: v.path := by
  have htake : v.path.take u.depth = u.path := by
    refine List.ext_getElem
      (by rw [List.length_take, ← TreeNode.depth_eq, Nat.min_eq_left hle, TreeNode.depth_eq])
      fun k hk₁ hk₂ => ?_
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hku : k < u.depth := hk₂
      have hkv : k < v.depth := lt_of_lt_of_le hku hle
      have hpref : (v.take k).path = (u.take k).path :=
        List.ext_getElem
          (by simp [← TreeNode.depth_eq, Nat.min_eq_left hkv.le, Nat.min_eq_left hku.le])
          fun j hj₁ _ => by
            have hjk : j < k := (Nat.lt_min.mp (by simpa using hj₁)).1
            have hj' := ih j hjk
              (by simpa [← TreeNode.depth_eq, Nat.min_eq_left hle] using lt_trans hjk hku)
              (lt_trans hjk hku)
            simpa [List.getElem_take] using hj'
      rw [List.getElem_take]
      exact congrArg TreeEdge.bit (hE (hv k hkv) (hu k hku) (TreeNode.ext hpref))
  exact ⟨v.path.drop u.depth, by rw [← htake, List.take_append_drop]⟩

/-- For a consistent edge set `E`, every reachable vertex is an ancestor of `maxVertex E`. -/
theorem isPrefix_maxVertex_of_reachable {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    {v : TreeNode T} (hv : Reachable E v) : v.path <+: (maxVertex E).path := by
  have hmv := reachable_maxVertex E
  rcases le_or_gt v.depth (maxVertex E).depth with hle | hlt
  · exact isPrefix_of_reachable_of_depth_le hE hv hmv hle
  · obtain ⟨t, ht⟩ := isPrefix_of_reachable_of_depth_le hE hmv hv hlt.le
    exact (maxVertex_no_outgoing hE (hv (maxVertex E).depth hlt) (TreeNode.ext (by
      rw [TreeNode.path_take, ← ht, TreeNode.depth_eq, List.take_left' rfl]))).elim

/-- For consistent `E`, `maxVertex E` is the unique reachable vertex without an outgoing edge. -/
theorem maxVertex_eq_iff {E : Finset (TreeEdge T)} (hE : IsConsistent E) {v : TreeNode T} :
    maxVertex E = v ↔ Reachable E v ∧ ∀ e ∈ E, e.src ≠ v := by
  constructor
  · rintro rfl
    exact ⟨reachable_maxVertex E, fun e he => maxVertex_no_outgoing hE he⟩
  · rintro ⟨hv, hno⟩
    have hpref := isPrefix_maxVertex_of_reachable hE hv
    rcases Nat.eq_or_lt_of_le (List.IsPrefix.length_le hpref) with heq | hlt
    · exact TreeNode.ext (hpref.eq_of_length heq).symm
    · exfalso
      obtain ⟨t, ht⟩ := hpref
      have htake : (maxVertex E).take v.depth = v :=
        TreeNode.ext (by rw [TreeNode.path_take, ← ht, TreeNode.depth_eq, List.take_left' rfl])
      exact hno _ (reachable_maxVertex E v.depth hlt) htake

/-- Enlarging a consistent edge set only extends `maxVertex` along the tree. -/
theorem isPrefix_maxVertex_mono {E₁ E₂ : Finset (TreeEdge T)} (hE₂ : IsConsistent E₂)
    (hsub : E₁ ⊆ E₂) : (maxVertex E₁).path <+: (maxVertex E₂).path :=
  isPrefix_maxVertex_of_reachable hE₂ ((reachable_maxVertex E₁).mono hsub)

/-- If every internal vertex has an outgoing edge in consistent `E`, `maxVertex E` is a leaf. -/
theorem isLeaf_maxVertex_of_total {E : Finset (TreeEdge T)} (hE : IsConsistent E)
    (htot : ∀ v : TreeNode T, (hv : v.depth < T) → ∃ b, (⟨v, hv, b⟩ : TreeEdge T) ∈ E) :
    (maxVertex E).IsLeaf := by
  by_contra hne
  obtain ⟨b, hb⟩ := htot (maxVertex E) (lt_of_le_of_ne (maxVertex E).depth_le hne)
  exact maxVertex_no_outgoing hE hb rfl

/-- Adding a consistent outgoing edge from `maxVertex E` strictly increases its depth. -/
theorem depth_maxVertex_lt_insert {E : Finset (TreeEdge T)} {e : TreeEdge T}
    (hcons : IsConsistent (insert e E)) (hsrc : e.src = maxVertex E) :
    (maxVertex E).depth < (maxVertex (insert e E)).depth := by
  have hreach : Reachable (insert e E) e.dst :=
    (reachable_child_iff e.src_depth_lt e.bit).mpr
      ⟨hsrc ▸ (reachable_maxVertex E).mono (subset_insert e E), mem_insert_self e E⟩
  have hlen : e.dst.depth ≤ (maxVertex (insert e E)).depth :=
    List.IsPrefix.length_le (isPrefix_maxVertex_of_reachable hcons hreach)
  rw [TreeEdge.depth_dst, hsrc] at hlen
  omega

end MaxVertex

/-! ### Protocol-to-Pointer-Jumping reduction -/

section ProtocolReduction

variable {X Y Z : Type*}

/-- Descend a protocol tree `q` along a bit path `bs`, remaining at any `.output z` leaf. -/
def subprotocol : Protocol X Y Z → List Bool → Protocol X Y Z
  | .output z, _ => .output z
  | q, [] => q
  | .alice _ p₀ p₁, b :: bs => subprotocol (cond b p₁ p₀) bs
  | .bob _ p₀ p₁, b :: bs => subprotocol (cond b p₁ p₀) bs

/-- Descending along the empty path leaves `q` unchanged. -/
@[simp, scoped grind =]
theorem subprotocol_nil (q : Protocol X Y Z) : subprotocol q [] = q := by
  cases q <;> rfl

/-- Descending from an output leaf always stays at that output leaf. -/
@[simp, scoped grind =]
theorem subprotocol_output (z : Z) (bs : List Bool) :
    subprotocol (.output z : Protocol X Y Z) bs = .output z := by
  cases bs <;> rfl

/-- Descending from an Alice node along `b :: bs` takes the `b`-branch. -/
@[simp, scoped grind =]
theorem subprotocol_alice_cons (send : X → Bool) (p₀ p₁ : Protocol X Y Z)
    (b : Bool) (bs : List Bool) :
    subprotocol (.alice send p₀ p₁) (b :: bs) = subprotocol (cond b p₁ p₀) bs := by rfl

/-- Descending from a Bob node along `b :: bs` takes the `b`-branch. -/
@[simp, scoped grind =]
theorem subprotocol_bob_cons (send : Y → Bool) (p₀ p₁ : Protocol X Y Z)
    (b : Bool) (bs : List Bool) :
    subprotocol (.bob send p₀ p₁) (b :: bs) = subprotocol (cond b p₁ p₀) bs := by rfl

/-- Appending paths composes `subprotocol`. -/
theorem subprotocol_append (q : Protocol X Y Z) (bs₁ bs₂ : List Bool) :
    subprotocol q (bs₁ ++ bs₂) = subprotocol (subprotocol q bs₁) bs₂ := by
  induction bs₁ generalizing q with
  | nil => simp
  | cons b bs ih =>
    cases q with
    | output z => simp
    | alice _ p₀ p₁ | bob _ p₀ p₁ => exact ih _

private theorem depth_subprotocol_le (q : Protocol X Y Z) (bs : List Bool) :
    (subprotocol q bs).depth ≤ q.depth - bs.length := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    cases q with
    | output z => simp
    | alice _ p₀ p₁ | bob _ p₀ p₁ =>
      have h₀ := ih p₀
      have h₁ := ih p₁
      cases b <;> simp only [subprotocol, Bool.cond_false, Bool.cond_true, Protocol.depth_alice,
        Protocol.depth_bob, List.length_cons] at * <;> omega

private theorem alternates_subprotocol (q : Protocol X Y Z) {turn : Bool}
    (hq : q.Alternates turn) (bs : List Bool) :
    (subprotocol q bs).Alternates (xor turn (decide (bs.length % 2 = 1))) := by
  induction bs generalizing q turn with
  | nil => simpa using hq
  | cons b bs ih =>
    have hxor (t : Bool) :
        xor (!t) (decide (bs.length % 2 = 1)) = xor t (decide ((bs.length + 1) % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one bs.length with h | h <;> cases t <;> simp [Nat.add_mod, h]
    cases q with
    | output _ => exact trivial
    | alice _ p₀ p₁ =>
      obtain ⟨rfl, h₀, h₁⟩ := hq
      cases b
      · simpa [List.length_cons, subprotocol, ← hxor true] using ih p₀ h₀
      · simpa [List.length_cons, subprotocol, ← hxor true] using ih p₁ h₁
    | bob _ p₀ p₁ =>
      obtain ⟨rfl, h₀, h₁⟩ := hq
      cases b
      · simpa [List.length_cons, subprotocol, ← hxor false] using ih p₀ h₀
      · simpa [List.length_cons, subprotocol, ← hxor false] using ih p₁ h₁

private def defaultOutput : Protocol X Y Z → Z
  | .output z => z
  | .alice _ p₀ _ => defaultOutput p₀
  | .bob _ p₀ _ => defaultOutput p₀

/-- Alice's branch bit at `v` in the alternating tree of `p` (`false` at leaves). -/
def aliceBranch (p : Protocol X Y Z) (x : X) (v : TreeNode (2 * p.depth)) : Bool :=
  match subprotocol (p.alternate true) v.path with
  | .alice send _ _ => send x
  | _ => false

/-- Explicit formula for `aliceBranch` in terms of `subprotocol`. -/
@[scoped grind =]
theorem aliceBranch_eq (p : Protocol X Y Z) (x : X) (v : TreeNode (2 * p.depth)) :
    aliceBranch p x v =
      match subprotocol (p.alternate true) v.path with
      | .alice send _ _ => send x
      | _ => false := by rfl

/-- Bob's branch bit at `v` in the alternating tree of `p` (`false` at leaves). -/
def bobBranch (p : Protocol X Y Z) (y : Y) (v : TreeNode (2 * p.depth)) : Bool :=
  match subprotocol (p.alternate true) v.path with
  | .bob send _ _ => send y
  | _ => false

/-- Explicit formula for `bobBranch` in terms of `subprotocol`. -/
@[scoped grind =]
theorem bobBranch_eq (p : Protocol X Y Z) (y : Y) (v : TreeNode (2 * p.depth)) :
    bobBranch p y v =
      match subprotocol (p.alternate true) v.path with
      | .bob send _ _ => send y
      | _ => false := by rfl

/-- Alice's even-depth pointer-jumping edge set for `p` on `x` [BravermanRao2014, Section 2]. -/
def aliceEdgeSet (p : Protocol X Y Z) (x : X) : Finset (TreeEdge (2 * p.depth)) :=
  univ.filter fun e => e.IsAliceEdge ∧ e.bit = aliceBranch p x e.src

/-- Bob's odd-depth pointer-jumping edge set for `p` on `y` [BravermanRao2014, Section 2]. -/
def bobEdgeSet (p : Protocol X Y Z) (y : Y) : Finset (TreeEdge (2 * p.depth)) :=
  univ.filter fun e => e.IsBobEdge ∧ e.bit = bobBranch p y e.src

/-- Leaf output evaluator for the pointer-jumping tree of `p`. -/
def leafOutput (p : Protocol X Y Z) (v : TreeNode (2 * p.depth)) : Z :=
  defaultOutput (subprotocol (p.alternate true) v.path)

/-- Whenever `subprotocol (p.alternate true) v.path` reaches `.output z`, `leafOutput p v = z`. -/
theorem leafOutput_of_subprotocol_output {p : Protocol X Y Z} {v : TreeNode (2 * p.depth)} {z : Z}
    (h : subprotocol (p.alternate true) v.path = .output z) :
    leafOutput p v = z := by
  simp [leafOutput, h, defaultOutput]

/-- At any internal vertex `v`, `leafOutput p v` agrees with its `false`-child. -/
theorem leafOutput_eq_child_false (p : Protocol X Y Z) (v : TreeNode (2 * p.depth))
    (hv : v.depth < 2 * p.depth) :
    leafOutput p v = leafOutput p (v.child hv false) := by
  simp only [leafOutput, TreeNode.path_child, subprotocol_append]
  cases subprotocol (p.alternate true) v.path <;> simp [subprotocol, defaultOutput]

/-- On a constant `.output z` protocol, `leafOutput` always returns `z`. -/
@[simp, scoped grind =]
theorem leafOutput_output (z : Z)
    (v : TreeNode (2 * (Protocol.output z : Protocol X Y Z).depth)) :
    leafOutput (.output z) v = z :=
  leafOutput_of_subprotocol_output (subprotocol_output z v.path)

/-- Membership characterization for `aliceEdgeSet`. -/
@[simp, scoped grind =]
theorem mem_aliceEdgeSet {p : Protocol X Y Z} {x : X} {e : TreeEdge (2 * p.depth)} :
    e ∈ aliceEdgeSet p x ↔ e.IsAliceEdge ∧ e.bit = aliceBranch p x e.src := by simp [aliceEdgeSet]

/-- Membership characterization for `bobEdgeSet`. -/
@[simp, scoped grind =]
theorem mem_bobEdgeSet {p : Protocol X Y Z} {y : Y} {e : TreeEdge (2 * p.depth)} :
    e ∈ bobEdgeSet p y ↔ e.IsBobEdge ∧ e.bit = bobBranch p y e.src := by simp [bobEdgeSet]

/-- Every edge in `aliceEdgeSet p x` is an even-depth Alice edge. -/
theorem isAliceEdge_of_mem_aliceEdgeSet {p : Protocol X Y Z} {x : X}
    {e : TreeEdge (2 * p.depth)} (he : e ∈ aliceEdgeSet p x) : e.IsAliceEdge :=
  (mem_aliceEdgeSet.mp he).1

/-- Every edge in `bobEdgeSet p y` is an odd-depth Bob edge. -/
theorem isBobEdge_of_mem_bobEdgeSet {p : Protocol X Y Z} {y : Y}
    {e : TreeEdge (2 * p.depth)} (he : e ∈ bobEdgeSet p y) : e.IsBobEdge :=
  (mem_bobEdgeSet.mp he).1

/-- Alice's pointer-jumping edge set is consistent. -/
theorem isConsistent_aliceEdgeSet (p : Protocol X Y Z) (x : X) :
    IsConsistent (aliceEdgeSet p x) :=
  fun _ _ h₁ h₂ hsrc =>
    TreeEdge.ext hsrc ((mem_aliceEdgeSet.mp h₁).2.trans (hsrc ▸ (mem_aliceEdgeSet.mp h₂).2.symm))

/-- Bob's pointer-jumping edge set is consistent. -/
theorem isConsistent_bobEdgeSet (p : Protocol X Y Z) (y : Y) :
    IsConsistent (bobEdgeSet p y) :=
  fun _ _ h₁ h₂ hsrc =>
    TreeEdge.ext hsrc ((mem_bobEdgeSet.mp h₁).2.trans (hsrc ▸ (mem_bobEdgeSet.mp h₂).2.symm))

/-- The combined edge set `aliceEdgeSet p x ∪ bobEdgeSet p y` is consistent. -/
theorem isConsistent_aliceEdgeSet_union_bobEdgeSet (p : Protocol X Y Z) (x : X) (y : Y) :
    IsConsistent (aliceEdgeSet p x ∪ bobEdgeSet p y) :=
  IsConsistent.union_of_alice_bob (isConsistent_aliceEdgeSet p x) (isConsistent_bobEdgeSet p y)
    (fun _ => isAliceEdge_of_mem_aliceEdgeSet) (fun _ => isBobEdge_of_mem_bobEdgeSet)

/-- Every internal vertex has an outgoing edge in `aliceEdgeSet p x ∪ bobEdgeSet p y`. -/
theorem exists_outgoing_aliceEdgeSet_union_bobEdgeSet (p : Protocol X Y Z) (x : X) (y : Y)
    (v : TreeNode (2 * p.depth)) (hv : v.depth < 2 * p.depth) :
    ∃ b, (⟨v, hv, b⟩ : TreeEdge (2 * p.depth)) ∈ aliceEdgeSet p x ∪ bobEdgeSet p y := by
  rcases Nat.mod_two_eq_zero_or_one v.depth with heven | hodd
  · exact ⟨aliceBranch p x v, mem_union_left _ (mem_aliceEdgeSet.mpr ⟨heven, rfl⟩)⟩
  · exact ⟨bobBranch p y v, mem_union_right _ (mem_bobEdgeSet.mpr ⟨hodd, rfl⟩)⟩

/-- `maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)` is a depth-`2 * p.depth` leaf
[BravermanRao2014, Section 2]. -/
theorem isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet (p : Protocol X Y Z) (x : X) (y : Y) :
    (maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)).IsLeaf :=
  isLeaf_maxVertex_of_total (isConsistent_aliceEdgeSet_union_bobEdgeSet p x y)
    (exists_outgoing_aliceEdgeSet_union_bobEdgeSet p x y)

private theorem run_subprotocol_of_reachable (p : Protocol X Y Z) (x : X) (y : Y)
    {v : TreeNode (2 * p.depth)}
    (hv : Reachable (aliceEdgeSet p x ∪ bobEdgeSet p y) v) :
    (subprotocol (p.alternate true) v.path).run x y = p.run x y := by
  suffices h : ∀ k ≤ v.depth,
      (subprotocol (p.alternate true) (v.take k).path).run x y = p.run x y by
    simpa [TreeNode.take_of_le v le_rfl] using h v.depth le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (v.take (k + 1)).path = (v.take k).path ++ [v.path[k]] := by
      simp [List.take_succ_eq_append_getElem hk]
    rw [hstep, subprotocol_append]
    have hih := ih (Nat.le_of_lt hk)
    have hedge := hv k hk
    have halt := alternates_subprotocol (p.alternate true) (Protocol.alternates_alternate p true)
      (v.take k).path
    cases hsub : subprotocol (p.alternate true) (v.take k).path with
    | output _ =>
      rw [hsub] at hih
      simpa using hih
    | alice send p₀ p₁ =>
      rw [hsub] at halt hih
      have hev : (v.take k).depth % 2 = 0 := by
        have h1 := halt.1
        rcases Nat.mod_two_eq_zero_or_one (v.take k).depth with h0 | h1' <;>
          simp_all [TreeNode.depth_eq]
      have hbit : v.path[k] = send x := by
        rcases mem_union.mp hedge with hA | hB
        · have hb := (mem_aliceEdgeSet.mp hA).2
          dsimp only at hb
          rwa [aliceBranch_eq, hsub] at hb
        · have hb : (v.take k).depth % 2 = 1 := isBobEdge_of_mem_bobEdgeSet hB
          omega
      rw [hbit, subprotocol_alice_cons, subprotocol_nil]
      cases hsx : send x <;> simpa [hsx] using hih
    | bob send p₀ p₁ =>
      rw [hsub] at halt hih
      have hodd : (v.take k).depth % 2 = 1 := by
        have h1 := halt.1
        rcases Nat.mod_two_eq_zero_or_one (v.take k).depth with h0 | h1' <;>
          simp_all [TreeNode.depth_eq]
      have hbit : v.path[k] = send y := by
        rcases mem_union.mp hedge with hA | hB
        · have ha : (v.take k).depth % 2 = 0 := isAliceEdge_of_mem_aliceEdgeSet hA
          omega
        · have hb := (mem_bobEdgeSet.mp hB).2
          dsimp only at hb
          rwa [bobBranch_eq, hsub] at hb
      rw [hbit, subprotocol_bob_cons, subprotocol_nil]
      cases hsy : send y <;> simpa [hsy] using hih

/-- **Protocol-to-Pointer-Jumping reduction** [BravermanRao2014, Section 2]: for every
deterministic protocol `p : Protocol X Y Z`, evaluating `leafOutput p` at the maximal reachable
vertex `maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)` recovers `p.run x y`. -/
theorem leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet (p : Protocol X Y Z) (x : X) (y : Y) :
    leafOutput p (maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)) = p.run x y := by
  set v := maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)
  have hdepth : (subprotocol (p.alternate true) v.path).depth = 0 := by
    have hle := depth_subprotocol_le (p.alternate true) v.path
    have halt := Protocol.depth_alternate_le p true
    have hleaf : v.depth = 2 * p.depth := isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet p x y
    rw [← TreeNode.depth_eq, hleaf] at hle
    omega
  have hrun := run_subprotocol_of_reachable p x y (reachable_maxVertex _)
  cases hsub : subprotocol (p.alternate true) v.path with
  | output _ =>
    rw [leafOutput_of_subprotocol_output hsub]
    rw [hsub] at hrun
    simpa using hrun
  | alice _ _ _ | bob _ _ _ =>
    rw [hsub] at hdepth
    simp at hdepth

/-- When `p.depth = 0`, every `v : TreeNode (2 * p.depth)` satisfies `leafOutput p v = p.run x y`.
-/
theorem leafOutput_eq_run_of_depth_zero (p : Protocol X Y Z) (hd0 : p.depth = 0)
    (x : X) (y : Y) (v : TreeNode (2 * p.depth)) : leafOutput p v = p.run x y := by
  have heq : v = maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y) := TreeNode.ext (by
    have h1 : v.path.length ≤ 0 := by simpa [hd0] using v.length_le
    have h2 : (maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)).path.length ≤ 0 := by
      simpa [hd0] using (maxVertex (aliceEdgeSet p x ∪ bobEdgeSet p y)).length_le
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1),
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)])
  rw [heq, leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet]

end ProtocolReduction

/-! ### Inline positive and negative boundary witnesses -/

-- Witness 1 (boundary `T = 0`): a depth-0 constant protocol reduces to a depth-0 leaf at root.
private example :
    let p : Protocol Bool Bool Bool := .output true
    maxVertex (aliceEdgeSet p false ∪ bobEdgeSet p true) = TreeNode.root 0 ∧
      leafOutput p (maxVertex (aliceEdgeSet p false ∪ bobEdgeSet p true)) = true :=
  ⟨TreeNode.ext (List.eq_nil_of_length_eq_zero
      (isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet (.output true) false true)),
    leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet (.output true) false true⟩

-- Witness 2 (negative consistency boundary): two outgoing edges from root fail `IsConsistent`,
-- and `maxVertex` stops cleanly at root.
private example :
    let e₀ : TreeEdge 1 := ⟨TreeNode.root 1, Nat.zero_lt_one, false⟩
    let e₁ : TreeEdge 1 := ⟨TreeNode.root 1, Nat.zero_lt_one, true⟩
    ¬IsConsistent ({e₀, e₁} : Finset (TreeEdge 1)) ∧
      maxVertex ({e₀, e₁} : Finset (TreeEdge 1)) = TreeNode.root 1 :=
  ⟨fun h => Bool.false_ne_true (congrArg TreeEdge.bit
      (h (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) rfl)),
    by decide⟩

-- Witness 3 (non-alternating protocol): Alice speaks twice before Bob speaks; the reduction to
-- depth `2 * 3 = 6` produces a depth-6 leaf evaluating to `p.run`.
private example :
    let p : Protocol (Bool × Bool) Bool Bool :=
      .alice Prod.fst
        (.alice Prod.snd (.bob id (.output false) (.output true)) (.output true))
        (.output false)
    (maxVertex (aliceEdgeSet p (false, false) ∪ bobEdgeSet p true)).depth = 6 ∧
      leafOutput p (maxVertex (aliceEdgeSet p (false, false) ∪ bobEdgeSet p true)) = true :=
  ⟨isLeaf_maxVertex_aliceEdgeSet_union_bobEdgeSet _ (false, false) true,
    leafOutput_maxVertex_aliceEdgeSet_union_bobEdgeSet _ (false, false) true⟩

end Cslib.Communication.InteractiveCoding
