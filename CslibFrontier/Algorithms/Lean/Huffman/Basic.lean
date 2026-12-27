/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.List.Count
public import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Data.List.Pairwise

/-!
# Binary Code Trees and Prefix-Free Bit-Stream Coding

This module defines full binary code trees (`CodeTree α`), their weighted external path length
(`CodeTree.weightedPathLength`), their prefix-free binary codebook (`CodeTree.codewords`), and
total bit-stream encoding and decoding (`CodeTree.encode`, `CodeTree.decode`), connecting the tree
model to Mathlib's `InformationTheory.IsPrefixFree` and `InformationTheory.IsUniquelyDecodable`
([Huffman1952]; [CLRS2009], Section 16.3; [CoverThomas2006], Chapter 5).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.CodeTree`: full binary tree with symbol-labeled leaves.
* `CodeTree.leaves`, `CodeTree.leafDepths`, `CodeTree.maxDepth`: leaf sequence, `(symbol, depth)`
  pairs, and maximum leaf depth.
* `CodeTree.weight`, `CodeTree.weightedPathLength`: total leaf weight and weighted external path
  length (defined recursively via subtree weight sums).
* `CodeTree.codewords`, `CodeTree.codewordSet`: canonical `false`/`true` prefix-free codebook.
* `CodeTree.encodeSym`, `CodeTree.encode`, `CodeTree.encodeImpl`, `CodeTree.decodeOne`,
  `CodeTree.decode`, `CodeTree.decodeImpl`: bit-stream encoder and tree-walk decoder, with
  precomputed-codebook and tail-recursive `@[csimp]` compiler implementations.

## Main results

* `CodeTree.weightedPathLength_eq_sum_leafDepths`,
  `CodeTree.weightedPathLength_eq_sum_codewords`: external-path-length identity ([CLRS2009],
  Equation (16.4) and Exercise 16.3-4) equating the recursive internal-weight sum with
  `∑ (a, d), d • w a`.
* `CodeTree.weightedPathLength_join`: compositional path-length identity for grafting a forest of
  code trees onto a skeleton `CodeTree (CodeTree α)`.
* `CodeTree.isPrefixFree_codewordSet`, `CodeTree.isUniquelyDecodable_codewordSet`,
  `CodeTree.isUniquelyDecodable_codewordSet_iff`: every `CodeTree` codebook is
  `InformationTheory.IsPrefixFree`, and a `CodeTree` codebook is
  `InformationTheory.IsUniquelyDecodable` if and only if the tree has at least two leaves (a single
  leaf `leaf a` assigns the empty codeword `[]`).
* `CodeTree.decode_encode`, `CodeTree.length_encode_eq_weightedPathLength_count`: lossless
  bit-stream round-trip and exact equality between compressed bit length and weighted external path
  length under empirical symbol counts.

## References

* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms* (3rd ed.), Section 16.3, Equation (16.4) and Exercise 16.3-4, 2009.
* [CoverThomas2006] Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2nd ed.),
  Chapter 5, 2006.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-- A full binary code tree with symbols of type `α` at the leaves. -/
inductive CodeTree (α : Type*) : Type _
  | leaf (sym : α) : CodeTree α
  | branch (left right : CodeTree α) : CodeTree α
  deriving DecidableEq, Repr

namespace CodeTree

section Structure

variable {α β : Type*}

/-- Whether a `CodeTree` consists of a single leaf. -/
@[expose] def isLeaf : CodeTree α → Bool
  | .leaf _ => true
  | .branch _ _ => false

/-- Left-to-right list of leaf symbols in `T`. -/
@[expose] def leaves : CodeTree α → List α
  | .leaf a => [a]
  | .branch l r => l.leaves ++ r.leaves

/-- Pairs `(a, d)` of each leaf symbol `a` together with its root-to-leaf depth `d`. -/
@[expose] def leafDepths : CodeTree α → List (α × ℕ)
  | .leaf a => [(a, 0)]
  | .branch l r =>
    (l.leafDepths.map fun p => (p.1, p.2 + 1)) ++
      (r.leafDepths.map fun p => (p.1, p.2 + 1))

/-- Maximum root-to-leaf depth of `T`. -/
@[expose] def maxDepth : CodeTree α → ℕ
  | .leaf _ => 0
  | .branch l r => max l.maxDepth r.maxDepth + 1

/-- Functorial map on leaf labels. -/
@[expose] def map (f : α → β) : CodeTree α → CodeTree β
  | .leaf a => .leaf (f a)
  | .branch l r => .branch (l.map f) (r.map f)

/-- Graft a `CodeTree` of subtrees into a single `CodeTree`. -/
@[expose] def join : CodeTree (CodeTree α) → CodeTree α
  | .leaf t => t
  | .branch l r => .branch l.join r.join

@[simp] theorem leaves_leaf (a : α) : (leaf a).leaves = [a] := rfl

@[simp] theorem leaves_branch (l r : CodeTree α) :
    (branch l r).leaves = l.leaves ++ r.leaves := rfl

theorem one_le_length_leaves (T : CodeTree α) : 1 ≤ T.leaves.length := by
  induction T with
  | leaf _ => simp
  | branch l r ihl ihr => simp; omega

theorem leaves_ne_nil (T : CodeTree α) : T.leaves ≠ [] :=
  List.ne_nil_of_length_pos T.one_le_length_leaves

theorem two_le_length_leaves_of_branch (l r : CodeTree α) :
    2 ≤ (branch l r).leaves.length := by
  simpa only [leaves_branch, List.length_append] using
    Nat.add_le_add l.one_le_length_leaves r.one_le_length_leaves

theorem eq_leaf_of_leaves_perm_singleton {T : CodeTree α} {a : α}
    (h : T.leaves.Perm [a]) : T = leaf a := by
  cases T with
  | leaf b => exact congrArg leaf (List.singleton_inj.mp h.eq_singleton)
  | branch l r => nomatch (h.length_eq ▸ two_le_length_leaves_of_branch l r)

@[simp] theorem leaves_map (f : α → β) (T : CodeTree α) :
    (T.map f).leaves = T.leaves.map f := by
  induction T with
  | leaf a => rfl
  | branch l r ihl ihr => simp [map, ihl, ihr]

@[simp] theorem join_map_leaf (T : CodeTree α) : (T.map leaf).join = T := by
  induction T with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [map, join, ihl, ihr]

theorem leaves_join (S : CodeTree (CodeTree α)) :
    S.join.leaves = (S.leaves.map leaves).flatten := by
  induction S with
  | leaf t => simp [join]
  | branch l r ihl ihr => simp [join, ihl, ihr, List.flatten_append]

@[simp] theorem map_fst_leafDepths (T : CodeTree α) :
    T.leafDepths.map Prod.fst = T.leaves := by
  induction T with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp [leafDepths, List.map_append, List.map_map, Function.comp_def, ihl, ihr]

theorem snd_le_maxDepth_of_mem_leafDepths {T : CodeTree α} {p : α × ℕ}
    (hp : p ∈ T.leafDepths) : p.2 ≤ T.maxDepth := by
  induction T generalizing p with
  | leaf a => simp_all [leafDepths, maxDepth]
  | branch l r ihl ihr =>
    simp only [leafDepths, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> simp only [maxDepth]
    · exact Nat.succ_le_succ ((ihl hq).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ihr hq).trans (le_max_right _ _))

end Structure

/-! ## Subtree weight and weighted external path length -/

section Weights

variable {α β : Type*}

/-- Total weight of all leaves in `T` with respect to symbol weight `w`. -/
@[expose] def weight [Add β] (w : α → β) : CodeTree α → β
  | .leaf a => w a
  | .branch l r => l.weight w + r.weight w

/-- Weighted external path length of `T`, defined recursively via internal child-weight sums
([CLRS2009], Exercise 16.3-4): `0` at a leaf, and
`l.weightedPathLength w + r.weightedPathLength w + (l.weight w + r.weight w)` at an internal
branch. -/
@[expose] def weightedPathLength [Add β] [Zero β] (w : α → β) : CodeTree α → β
  | .leaf _ => 0
  | .branch l r =>
    l.weightedPathLength w + r.weightedPathLength w + (l.weight w + r.weight w)

@[simp] theorem weight_leaf [Add β] (w : α → β) (a : α) :
    (leaf a).weight w = w a := rfl

@[simp] theorem weight_branch [Add β] (w : α → β) (l r : CodeTree α) :
    (branch l r).weight w = l.weight w + r.weight w := rfl

theorem weight_map {γ : Type*} [Add β] {w₁ : α → β} {w₂ : γ → β}
    {f : α → γ} (T : CodeTree α) (hw : ∀ a, w₂ (f a) = w₁ a) :
    (T.map f).weight w₂ = T.weight w₁ := by
  induction T with
  | leaf a => exact hw a
  | branch l r ihl ihr => simp [map, ihl, ihr]

@[simp] theorem weightedPathLength_leaf [Add β] [Zero β] (w : α → β) (a : α) :
    (leaf a).weightedPathLength w = 0 := rfl

@[simp] theorem weightedPathLength_branch [Add β] [Zero β] (w : α → β) (l r : CodeTree α) :
    (branch l r).weightedPathLength w =
      l.weightedPathLength w + r.weightedPathLength w + (l.weight w + r.weight w) := rfl

theorem weight_eq_sum_leaves [AddCommMonoid β] (w : α → β) (T : CodeTree α) :
    T.weight w = (T.leaves.map w).sum := by
  induction T with
  | leaf a => simp
  | branch l r ihl ihr => simp [ihl, ihr, List.map_append, List.sum_append]

theorem weight_eq_of_leaves_perm [AddCommMonoid β] (w : α → β) {T₁ T₂ : CodeTree α}
    (h : T₁.leaves.Perm T₂.leaves) : T₁.weight w = T₂.weight w := by
  rw [weight_eq_sum_leaves, weight_eq_sum_leaves]
  exact (h.map w).sum_eq

theorem weight_nonneg [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {T : CodeTree α} (hw : ∀ a ∈ T.leaves, 0 ≤ w a) :
    0 ≤ T.weight w := by
  induction T with
  | leaf a => exact hw a List.mem_cons_self
  | branch l r ihl ihr =>
    exact add_nonneg (ihl fun a ha => hw a (List.mem_append_left _ ha))
      (ihr fun a ha => hw a (List.mem_append_right _ ha))

/-- **External-Path-Length Identity** ([CLRS2009], Equation (16.4) and Exercise 16.3-4): the
recursive internal-weight sum `weightedPathLength w` equals `∑ (a, d) ∈ T.leafDepths, d • w a`. -/
theorem weightedPathLength_eq_sum_leafDepths [AddCommMonoid β] (w : α → β) (T : CodeTree α) :
    T.weightedPathLength w = (T.leafDepths.map fun p => p.2 • w p.1).sum := by
  induction T with
  | leaf a => simp [leafDepths]
  | branch l r ihl ihr =>
    have hshift (U : CodeTree α) :
        ((U.leafDepths.map fun p => (p.1, p.2 + 1)).map fun p => p.2 • w p.1).sum =
          (U.leafDepths.map fun p => p.2 • w p.1).sum + U.weight w := by
      rw [weight_eq_sum_leaves, ← map_fst_leafDepths U, List.map_map, List.map_map]
      simp only [Function.comp_def, succ_nsmul, List.sum_map_add]
    simp only [weightedPathLength_branch, leafDepths, List.map_append, List.sum_append,
      hshift, ihl, ihr]
    ac_rfl

theorem weight_join [Add β] (w : α → β) (S : CodeTree (CodeTree α)) :
    S.join.weight w = S.weight (fun t => t.weight w) := by
  induction S with
  | leaf _ => rfl
  | branch l r ihl ihr => simp [join, ihl, ihr]

/-- Grafting subtrees onto a skeleton `S : CodeTree (CodeTree α)` decomposes weighted external path
length into the skeleton's weighted path length (under subtree weights) plus the sum of the
subtrees' own weighted path lengths. -/
theorem weightedPathLength_join [AddCommMonoid β] (w : α → β) (S : CodeTree (CodeTree α)) :
    S.join.weightedPathLength w =
      S.weightedPathLength (fun t => t.weight w) +
        (S.leaves.map fun t => t.weightedPathLength w).sum := by
  induction S with
  | leaf t => simp [join]
  | branch l r ihl ihr =>
    simp only [join, weightedPathLength_branch, leaves_branch, List.map_append, List.sum_append,
      weight_join, ihl, ihr]
    ac_rfl

end Weights

/-! ## Prefix-free codebook and bit-stream encoding/decoding -/

section Coding

variable {α : Type*}

/-- Canonical binary codebook assigning `false` to left branches and `true` to right branches. -/
@[expose] def codewords : CodeTree α → List (α × List Bool)
  | .leaf a => [(a, [])]
  | .branch l r =>
    (l.codewords.map fun p => (p.1, false :: p.2)) ++
      (r.codewords.map fun p => (p.1, true :: p.2))

/-- Set of binary codewords produced by `T`. -/
def codewordSet (T : CodeTree α) : Set (List Bool) :=
  {c | ∃ a, (a, c) ∈ T.codewords}

@[simp] theorem mem_codewordSet {T : CodeTree α} {c : List Bool} :
    c ∈ T.codewordSet ↔ ∃ a, (a, c) ∈ T.codewords := Iff.rfl

@[simp] theorem map_fst_codewords (T : CodeTree α) :
    T.codewords.map Prod.fst = T.leaves := by
  induction T with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    simp [codewords, List.map_append, List.map_map, Function.comp_def, ihl, ihr]

@[simp] theorem map_length_codewords (T : CodeTree α) :
    (T.codewords.map fun p => (p.1, p.2.length)) = T.leafDepths := by
  induction T with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    rw [codewords, leafDepths, ← ihl, ← ihr]
    simp [List.map_append, List.map_map, Function.comp_def]

theorem weightedPathLength_eq_sum_codewords {β : Type*} [AddCommMonoid β]
    (w : α → β) (T : CodeTree α) :
    T.weightedPathLength w = (T.codewords.map fun p => p.2.length • w p.1).sum := by
  rw [weightedPathLength_eq_sum_leafDepths, ← map_length_codewords, List.map_map]; rfl

/-- Distinct leaf entries in `T.codewords` have prefix-incomparable codewords. -/
theorem pairwise_incomparable_codewords (T : CodeTree α) :
    (T.codewords.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  induction T with
  | leaf _ => simp [codewords]
  | branch l r ihl ihr =>
    have hcons (b : Bool) {L : List (α × List Bool)}
        (h : (L.map Prod.snd).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁)) :
        (L.map fun p => b :: p.2).Pairwise (fun c₁ c₂ => ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) :=
      List.pairwise_map.mpr <| (List.pairwise_map.mp h).imp fun h' =>
        ⟨fun hp => h'.1 (List.cons_prefix_cons.mp hp).2,
         fun hp => h'.2 (List.cons_prefix_cons.mp hp).2⟩
    rw [codewords, List.map_append, List.map_map, List.map_map, List.pairwise_append]
    exact ⟨hcons false ihl, hcons true ihr,
      List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => by simp⟩

theorem nodup_map_snd_codewords (T : CodeTree α) :
    (T.codewords.map Prod.snd).Nodup :=
  T.pairwise_incomparable_codewords.imp fun {c₁ c₂} h (hEq : c₁ = c₂) =>
    h.1 (hEq ▸ List.prefix_refl c₁)

/-- Every `CodeTree` codebook satisfies Mathlib's `InformationTheory.IsPrefixFree`. -/
theorem isPrefixFree_codewordSet (T : CodeTree α) :
    InformationTheory.IsPrefixFree T.codewordSet := by
  rintro x ⟨a, ha⟩ y ⟨b, hb⟩ hpref
  by_contra hne
  have : Std.Symm (fun (u v : List Bool) => ¬ u <+: v ∧ ¬ v <+: u) :=
    ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  exact (T.pairwise_incomparable_codewords.forall
    (List.mem_map.mpr ⟨_, ha, rfl⟩) (List.mem_map.mpr ⟨_, hb, rfl⟩) hne).1 hpref

theorem nil_notMem_codewordSet_branch (l r : CodeTree α) :
    [] ∉ (branch l r).codewordSet :=
  fun ⟨_, ha⟩ => by simp [codewords] at ha

/-- Every non-leaf `CodeTree` codebook satisfies Mathlib's
`InformationTheory.IsUniquelyDecodable`. -/
theorem isUniquelyDecodable_codewordSet (l r : CodeTree α) :
    InformationTheory.IsUniquelyDecodable (branch l r).codewordSet :=
  (branch l r).isPrefixFree_codewordSet.isUniquelyDecodable (nil_notMem_codewordSet_branch l r)

/-- A `CodeTree` codebook is `InformationTheory.IsUniquelyDecodable` if and only if the tree has
at least two leaves: every `branch l r` assigns nonempty prefix-free codewords, whereas a single
leaf `leaf a` assigns the empty codeword `[]`, violating
`InformationTheory.IsUniquelyDecodable.epsilon_notMem`. -/
theorem isUniquelyDecodable_codewordSet_iff (T : CodeTree α) :
    InformationTheory.IsUniquelyDecodable T.codewordSet ↔ 2 ≤ T.leaves.length := by
  cases T with
  | leaf a =>
    exact iff_of_false (fun h => h.epsilon_notMem ⟨a, List.mem_singleton.mpr rfl⟩) (by simp)
  | branch l r =>
    exact iff_of_true (isUniquelyDecodable_codewordSet l r) (two_le_length_leaves_of_branch l r)

/-- Lookup the binary codeword of symbol `a` in `T` (first match in left-to-right order). -/
@[expose] def encodeSym [DecidableEq α] : CodeTree α → α → Option (List Bool)
  | .leaf b, a => if a = b then some [] else none
  | .branch l r, a =>
    match l.encodeSym a with
    | some c => some (false :: c)
    | none => (r.encodeSym a).map (true :: ·)

/-- Encode a message `msg : List α` by concatenating symbol codewords. -/
@[expose] def encode [DecidableEq α] (T : CodeTree α) : List α → Option (List Bool)
  | [] => some []
  | a :: msg => do
    let c ← T.encodeSym a
    let rest ← T.encode msg
    pure (c ++ rest)

/-- Decode a single symbol by walking from `cur` to a leaf, returning the remaining bit stream. -/
@[expose] def decodeOne : CodeTree α → List Bool → Option (α × List Bool)
  | .leaf a, bits => some (a, bits)
  | .branch l _, false :: bits => decodeOne l bits
  | .branch _ r, true :: bits => decodeOne r bits
  | .branch _ _, [] => none

theorem decodeOne_branch_length_lt {l r : CodeTree α} {bits rem : List Bool} {a : α}
    (h : decodeOne (branch l r) bits = some (a, rem)) :
    rem.length < bits.length := by
  have hle (T : CodeTree α) : ∀ {bs rm x}, decodeOne T bs = some (x, rm) →
      rm.length ≤ bs.length := by
    induction T with
    | leaf _ => simp [decodeOne]
    | branch _ _ ihl ihr =>
      rintro (_ | ⟨false | true, _⟩) _ _ hd
      exacts [(nomatch hd), Nat.le_succ_of_le (ihl hd), Nat.le_succ_of_le (ihr hd)]
  rcases bits with _ | ⟨false | true, _⟩
  exacts [(nomatch h), Nat.lt_succ_of_le (hle l h), Nat.lt_succ_of_le (hle r h)]

/-- Decode a bit stream into a list of symbols using a non-leaf code tree `T`. -/
@[expose] def decode : CodeTree α → List Bool → Option (List α)
  | .leaf _, _ => none
  | .branch _l _r, [] => some []
  | .branch l r, b :: bs =>
    match h : decodeOne (.branch l r) (b :: bs) with
    | none => none
    | some (a, rem) =>
      have : rem.length < (b :: bs).length := decodeOne_branch_length_lt h
      (decode (.branch l r) rem).map (a :: ·)
termination_by _ bits => bits.length

private def treeNodes : CodeTree α → ℕ
  | .leaf _ => 1
  | .branch l r => l.treeNodes + r.treeNodes + 1

private def revToArray (rev : List Bool) : Array Bool :=
  rev.reverse.toArray

private def buildBookWork :
    List (CodeTree α × List Bool) → Array (α × Array Bool) → Array (α × Array Bool)
  | [], acc => acc
  | (.leaf a, rev) :: rest, acc =>
    buildBookWork rest (acc.push (a, revToArray rev))
  | (.branch l r, rev) :: rest, acc =>
    buildBookWork ((l, false :: rev) :: (r, true :: rev) :: rest) acc
termination_by work => (work.map fun p => p.1.treeNodes).sum
decreasing_by
  all_goals simp only [List.map_cons, List.sum_cons, treeNodes]; omega

private theorem toList_buildBookWork (work : List (CodeTree α × List Bool))
    (acc : Array (α × Array Bool)) :
    ((buildBookWork work acc).toList.map fun p => (p.1, p.2.toList)) =
      (acc.toList.map fun p => (p.1, p.2.toList)) ++
        work.flatMap fun q => q.1.codewords.map fun p => (p.1, q.2.reverse ++ p.2) := by
  fun_induction buildBookWork work acc with
  | case1 acc => simp
  | case2 a rev rest acc ih => simpa [revToArray, codewords] using ih
  | case3 l r rev rest acc ih =>
    simp [ih, codewords, List.map_append, List.map_map, Function.comp_def, List.append_assoc]

private theorem find?_codewords_eq_encodeSym [DecidableEq α] (T : CodeTree α) (a : α) :
    ((T.codewords.find? fun p => p.1 == a).map Prod.snd) = T.encodeSym a := by
  induction T with
  | leaf b =>
    rcases eq_or_ne b a with rfl | h
    · simp [codewords, encodeSym]
    · simp [codewords, encodeSym, h, h.symm]
  | branch l r ihl ihr =>
    simp only [codewords, encodeSym, List.find?_append, List.find?_map]
    have hpred (bit : Bool) :
        ((fun p : α × List Bool => p.1 == a) ∘ fun p : α × List Bool => (p.1, bit :: p.2)) =
          fun p => p.1 == a := rfl
    rw [hpred false, hpred true, ← ihl]
    rcases hl : l.codewords.find? (fun p => p.1 == a) with _ | ⟨k, cl⟩ <;>
      simp [hl, ← ihr, Function.comp_def]

private theorem find?_buildBookWork_eq_encodeSym [DecidableEq α] (T : CodeTree α) (a : α) :
    (((buildBookWork [(T, [])] #[]).find? fun p => p.1 == a).map fun p => p.2.toList) =
      T.encodeSym a := by
  have hbook : ((buildBookWork [(T, [])] #[]).toList.map fun p => (p.1, p.2.toList)) =
      T.codewords := by simpa using toList_buildBookWork [(T, [])] #[]
  have hfind := congrArg (Option.map Prod.snd ∘ List.find? fun q : α × List Bool => q.1 == a) hbook
  simpa [List.find?_map, Function.comp_def, find?_codewords_eq_encodeSym] using hfind

private def encodeLoop [DecidableEq α] (book : Array (α × Array Bool))
    (cache : List (α × Array Bool)) : List α → Array Bool → Option (List Bool)
  | [], out => some out.toList
  | a :: msg, out =>
    match cache.find? fun p => p.1 == a with
    | some (_, bits) => encodeLoop book cache msg (out ++ bits)
    | none =>
      match book.find? fun p => p.1 == a with
      | none => none
      | some (_, bits) => encodeLoop book ((a, bits) :: cache.take 255) msg (out ++ bits)

private theorem encodeLoop_eq [DecidableEq α] (T : CodeTree α)
    (book : Array (α × Array Bool))
    (hbook : ∀ x, ((book.find? fun p => p.1 == x).map fun p => p.2.toList) = T.encodeSym x) :
    ∀ (msg : List α) (cache : List (α × Array Bool))
      (_ : ∀ p ∈ cache, T.encodeSym p.1 = some p.2.toList) (out : Array Bool),
      encodeLoop book cache msg out = (T.encode msg).map (out.toList ++ ·)
  | [], _, _, out => by simp [encodeLoop, encode]
  | a :: msg, cache, hcache, out => by
    simp only [encodeLoop, encode]
    rcases hc : cache.find? (fun p => p.1 == a) with _ | ⟨k, bits⟩
    · rcases hb : book.find? (fun p => p.1 == a) with _ | ⟨k, bits⟩
      · have hnone : T.encodeSym a = none := by simpa [hb] using (hbook a).symm
        simp [hc, hb, hnone]
      · have hsym : T.encodeSym a = some bits.toList := by simpa [hb] using (hbook a).symm
        have hcache' : ∀ p ∈ (a, bits) :: cache.take 255, T.encodeSym p.1 = some p.2.toList := by
          rintro p hp
          rcases List.mem_cons.mp hp with rfl | htail
          · exact hsym
          · exact hcache p (List.mem_of_mem_take htail)
        simp only [hc, hb]
        rw [encodeLoop_eq T book hbook msg _ hcache' (out ++ bits), hsym]
        cases T.encode msg <;> simp [List.append_assoc]
    · have hk : k = a := by simpa using List.find?_some hc
      have hsym : T.encodeSym a = some bits.toList :=
        hk ▸ hcache (k, bits) (List.mem_of_find?_eq_some hc)
      simp only [hc]
      rw [encodeLoop_eq T book hbook msg cache hcache (out ++ bits), hsym]
      cases T.encode msg <;> simp [List.append_assoc]

/-- Precomputed-codebook, tail-recursive compiler implementation of `CodeTree.encode`. -/
def encodeImpl [DecidableEq α] (T : CodeTree α) : List α → Option (List Bool)
  | [] => some []
  | a :: msg => encodeLoop (buildBookWork [(T, [])] #[]) [] (a :: msg) #[]

/-- Proved compiler replacement of `CodeTree.encode` by `CodeTree.encodeImpl`. -/
@[csimp] theorem encode_eq_encodeImpl : @encode = @encodeImpl := by
  funext α _ T msg
  cases msg with
  | nil => rfl
  | cons a msg =>
    simpa [encodeImpl] using
      (encodeLoop_eq T _ (find?_buildBookWork_eq_encodeSym T) (a :: msg) [] (by simp) #[]).symm

private def decodeStep (l r : CodeTree α) :
    CodeTree α → List Bool → Array α → Option (List α)
  | .leaf a, [], acc => some (acc.push a).toList
  | .leaf a, false :: bs, acc => decodeStep l r l bs (acc.push a)
  | .leaf a, true :: bs, acc => decodeStep l r r bs (acc.push a)
  | .branch l' _, false :: bs, acc => decodeStep l r l' bs acc
  | .branch _ r', true :: bs, acc => decodeStep l r r' bs acc
  | .branch _ _, [], _ => none

private theorem decodeStep_eq (l r : CodeTree α) :
    ∀ (bs : List Bool) (cur : CodeTree α) (acc : Array α),
      decodeStep l r cur bs acc =
        match decodeOne cur bs with
        | none => none
        | some (a, rem) => ((branch l r).decode rem).map (acc.toList ++ a :: ·)
  | [], .leaf a, acc => by simp [decodeStep, decodeOne, decode]
  | [], .branch _ _, _ => rfl
  | b :: bs, .leaf a, acc => by
    conv_rhs => dsimp only [decodeOne]; rw [decode]
    cases b <;>
      · rw [decodeStep, decodeStep_eq l r bs _ (acc.push a)]
        simp only [decodeOne]
        rcases decodeOne _ bs with _ | ⟨a', rem⟩ <;> simp [List.append_assoc, Function.comp_def]
  | b :: bs, .branch l' r', acc => by
    cases b <;> simpa [decodeStep, decodeOne] using decodeStep_eq l r bs _ acc

/-- Tail-recursive compiler implementation of `CodeTree.decode` accumulating decoded symbols in an
`Array`. -/
def decodeImpl : CodeTree α → List Bool → Option (List α)
  | .leaf _, _ => none
  | .branch _ _, [] => some []
  | .branch l r, false :: bs => decodeStep l r l bs #[]
  | .branch l r, true :: bs => decodeStep l r r bs #[]

/-- Proved compiler replacement of `CodeTree.decode` by `CodeTree.decodeImpl`. -/
@[csimp] theorem decode_eq_decodeImpl : @decode = @decodeImpl := by
  funext α T bits
  rcases T with a | ⟨l, r⟩
  · simp [decode, decodeImpl]
  · rcases bits with _ | ⟨b, bs⟩
    · simp [decode, decodeImpl]
    · rw [decode]
      cases b <;>
        · rw [decodeImpl, decodeStep_eq l r bs _ #[]]
          simp only [decodeOne]
          rcases decodeOne _ bs with _ | ⟨a, rem⟩ <;> simp

theorem encodeSym_eq_none_of_notMem [DecidableEq α] {T : CodeTree α} {a : α}
    (ha : a ∉ T.leaves) : T.encodeSym a = none := by
  induction T with
  | leaf b => simp_all [encodeSym]
  | branch l r ihl ihr =>
    simp only [leaves_branch, List.mem_append, not_or] at ha
    simp [encodeSym, ihl ha.1, ihr ha.2]

theorem encodeSym_map_of_injective {β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (T : CodeTree α) (a : α) :
    (T.map f).encodeSym (f a) = T.encodeSym a := by
  induction T with
  | leaf b => simp only [map, encodeSym, hf.eq_iff]
  | branch l r ihl ihr => simp only [map, encodeSym, ihl, ihr]

theorem mem_codewords_of_encodeSym [DecidableEq α] {T : CodeTree α} {a : α} {c : List Bool}
    (h : T.encodeSym a = some c) : (a, c) ∈ T.codewords := by
  induction T generalizing c with
  | leaf b =>
    by_cases hab : a = b <;> simp_all [encodeSym, codewords]
  | branch l r ihl ihr =>
    simp only [encodeSym, codewords, List.mem_append, List.mem_map] at h ⊢
    rcases hl : l.encodeSym a with _ | cl <;>
      simp only [hl, Option.map_eq_some_iff, Option.some.injEq] at h
    · obtain ⟨cr, hr, rfl⟩ := h
      exact .inr ⟨_, ihr hr, rfl⟩
    · exact .inl ⟨_, ihl hl, h ▸ rfl⟩

theorem exists_encodeSym_of_mem_leaves [DecidableEq α] {T : CodeTree α} {a : α}
    (ha : a ∈ T.leaves) : ∃ c, T.encodeSym a = some c := by
  induction T with
  | leaf b => simp_all [encodeSym]
  | branch l r ihl ihr =>
    by_cases hal : a ∈ l.leaves
    · obtain ⟨cl, hcl⟩ := ihl hal
      exact ⟨false :: cl, by simp [encodeSym, hcl]⟩
    · obtain ⟨cr, hcr⟩ := ihr (by simp_all)
      exact ⟨true :: cr, by simp [encodeSym, encodeSym_eq_none_of_notMem hal, hcr]⟩

theorem encodeSym_eq_some_iff_mem_codewords [DecidableEq α] {T : CodeTree α}
    (hnodup : T.leaves.Nodup) {a : α} {c : List Bool} :
    T.encodeSym a = some c ↔ (a, c) ∈ T.codewords := by
  refine ⟨mem_codewords_of_encodeSym, fun hmem => ?_⟩
  obtain ⟨c', hc'⟩ := exists_encodeSym_of_mem_leaves
    (map_fst_codewords T ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩)
  have hkeys : (T.codewords.map Prod.fst).Nodup := map_fst_codewords T ▸ hnodup
  have hp : (a, c') = (a, c) :=
    List.inj_on_of_nodup_map hkeys (mem_codewords_of_encodeSym hc') hmem rfl
  have heq : c' = c := congrArg Prod.snd hp
  exact heq ▸ hc'

theorem decodeOne_append_of_mem_codewords {T : CodeTree α} {a : α} {c : List Bool}
    (hmem : (a, c) ∈ T.codewords) (rest : List Bool) :
    decodeOne T (c ++ rest) = some (a, rest) := by
  induction T generalizing c with
  | leaf b => simp_all [codewords]; rfl
  | branch l r ihl ihr =>
    simp only [codewords, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨a', cl⟩, hl, rfl, rfl⟩ | ⟨⟨a', cr⟩, hr, rfl, rfl⟩
    exacts [ihl hl, ihr hr]

theorem exists_encode_of_subset_leaves [DecidableEq α] {T : CodeTree α} {msg : List α}
    (hmsg : ∀ a ∈ msg, a ∈ T.leaves) :
    ∃ bits, T.encode msg = some bits := by
  induction msg with
  | nil => exact ⟨[], rfl⟩
  | cons a msg ih =>
    rcases exists_encodeSym_of_mem_leaves (hmsg a List.mem_cons_self) with ⟨c, hc⟩
    rcases ih (fun b hb => hmsg b (List.mem_cons_of_mem a hb)) with ⟨rest, hrest⟩
    exact ⟨c ++ rest, by simp [encode, hc, hrest]⟩

/-- **Lossless Bit-Stream Round-Trip**: for any non-leaf `CodeTree` (`branch l r`) and any message
whose encoded bit stream is `bits`, `decode` recovers `msg` exactly. -/
theorem decode_encode [DecidableEq α] (l r : CodeTree α) {msg : List α} {bits : List Bool}
    (henc : (branch l r).encode msg = some bits) :
    (branch l r).decode bits = some msg := by
  induction msg generalizing bits with
  | nil => simp_all [encode, decode]
  | cons a msg ih =>
    simp only [encode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at henc
    rcases henc with ⟨_ | ⟨b, bs⟩, hc, rest, hrest, rfl⟩
    · exact absurd ⟨a, mem_codewords_of_encodeSym hc⟩ (nil_notMem_codewordSet_branch l r)
    · have hd := decodeOne_append_of_mem_codewords (mem_codewords_of_encodeSym hc) rest
      simp only [List.cons_append, decode] at hd ⊢
      split <;> simp_all

private theorem sum_codewords_count_cons [DecidableEq α] {L : List (α × List Bool)}
    (hnodup : (L.map Prod.fst).Nodup) {a : α} {c : List Bool}
    (hmem : (a, c) ∈ L) (msg : List α) :
    (L.map fun p => p.2.length • (a :: msg).count p.1).sum =
      c.length + (L.map fun p => p.2.length • msg.count p.1).sum := by
  induction L with
  | nil => cases hmem
  | cons p ps ih =>
    rcases List.mem_cons.mp hmem with rfl | hps <;>
      simp only [List.map_cons, List.sum_cons, List.nodup_cons] at hnodup ⊢
    · have htail : (ps.map fun q => q.2.length • (a :: msg).count q.1) =
          ps.map fun q => q.2.length • msg.count q.1 :=
        List.map_congr_left fun q hq => by
          rw [List.count_cons_of_ne fun (h : a = q.1) =>
            hnodup.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)]
      rw [htail]
      simp only [List.count_cons_self, Nat.nsmul_eq_mul, Nat.mul_succ]; omega
    · rw [List.count_cons_of_ne fun (h : a = p.1) =>
          hnodup.1 (h.symm ▸ List.mem_map.mpr ⟨_, hps, rfl⟩),
        ih hnodup.2 hps]
      omega

/-- When `T.leaves.Nodup`, the bit length of `T.encode msg` equals the weighted external path length
of `T` under the empirical symbol frequency function `fun a => msg.count a`. -/
theorem length_encode_eq_weightedPathLength_count [DecidableEq α] {T : CodeTree α}
    (hnodup : T.leaves.Nodup) {msg : List α} {bits : List Bool}
    (henc : T.encode msg = some bits) :
    bits.length = T.weightedPathLength (fun a => msg.count a) := by
  induction msg generalizing bits with
  | nil => simp_all [encode, weightedPathLength_eq_sum_codewords]
  | cons a msg ih =>
    simp only [encode, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at henc
    rcases henc with ⟨c, hc, rest, hrest, rfl⟩
    rw [List.length_append, ih hrest, weightedPathLength_eq_sum_codewords,
      weightedPathLength_eq_sum_codewords,
      sum_codewords_count_cons (by rwa [map_fst_codewords]) (mem_codewords_of_encodeSym hc) msg]

end Coding

end CodeTree

end Cslib.Algorithms.Lean.Huffman
