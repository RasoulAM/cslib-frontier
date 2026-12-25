/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.FranklWilson
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Foundations.Data.List.IsSortedLT
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.Choose

/-!
# The Frankl–Wilson graph is strongly explicit

The Frankl–Wilson graph
`Cslib.ForMathlib.SimpleGraph.franklWilsonGraph (Fin (p ^ 3)) p (p ^ 2 - 1)` has `C(p³, p² - 1)`
vertices and neither a clique nor an independent set of more than `C(p³, p - 1)` vertices
(`Cslib.ForMathlib.SimpleGraph.choose_lt_ramseyNumber_franklWilson`) [FranklWilson1981]. It is
strongly explicit in the sense of `CslibFrontier.Computability.Complexity.ExplicitRamsey`:

* a vertex, a `d`-subset of `Fin n`, is named by the list of its elements in increasing order
  (`Cslib.ExplicitRamsey.subsetLabel`), and the names are exactly the strictly increasing lists of
  length `d` with entries below `n` (`Cslib.ExplicitRamsey.subsetLabel_injective`,
  `Cslib.ExplicitRamsey.range_subsetLabel`);
* the names are recognized by `Cslib.ExplicitRamsey.isSubsetLabel` in polynomial time with binary
  naturals (`Cslib.ExplicitRamsey.computableInPolyTime_isSubsetLabel`);
* two vertices are adjacent exactly when the number of entries of the first name occurring in the
  second is not congruent to `d` mod `p`
  (`Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_subsetAdj`), which is polynomial time
  (`Cslib.ExplicitRamsey.computableInPolyTime_subsetAdj`).

For the Frankl-Wilson parameters, `Cslib.ExplicitRamsey.franklWilsonIsLabel` and
`Cslib.ExplicitRamsey.franklWilsonAdj` take only `p`, and one machine serves every `p`
(`Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonIsLabel`,
`Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonAdj`). Each valid vertex name has `p^2 - 1`
entries below `p^3`, so its binary encoding length is `O(p^2 log p) = O(log N)` for
`N = C(p^3, p^2 - 1)` vertices (`Cslib.ExplicitRamsey.mul_log_le_log_choose_franklWilson`,
`Cslib.ExplicitRamsey.length_encList_subsetLabel_le`, holding for all `p : ℕ`), while for `2 ≤ p`
encoded label-recognition and adjacency queries also have length `O(log N)`
(`Cslib.ExplicitRamsey.length_encFranklWilsonLabelQuery_le`,
`Cslib.ExplicitRamsey.length_encFranklWilsonAdjQuery_le`) and both predicates run in time and
space polylogarithmic in `N`
(`Cslib.ExplicitRamsey.franklWilsonIsLabel_polylog_on_labels`,
`Cslib.ExplicitRamsey.franklWilsonAdj_polylog_on_labels`). The general `isSubsetLabel`/`subsetAdj`
interface accepts arbitrary `(n, d)` (where `d = n - 1` has encoding length `Ω(N log N)`), and
`p < 2` gives `N = 1` (`Nat.log 2 1 = 0`) with positive encoded query lengths.

## Main definitions

* `Cslib.ExplicitRamsey.SubsetLabelQuery`, `Cslib.ExplicitRamsey.SubsetAdjQuery`,
  `Cslib.ExplicitRamsey.FranklWilsonAdjQuery`: query records for vertex-label recognition and
  adjacency, together with their binary-natural encodings
  `Cslib.ExplicitRamsey.encSubsetLabelQuery`, `Cslib.ExplicitRamsey.encSubsetAdjQuery`,
  `Cslib.ExplicitRamsey.encFranklWilsonLabelQuery`, and
  `Cslib.ExplicitRamsey.encFranklWilsonAdjQuery`.
* `Cslib.ExplicitRamsey.subsetLabel`: the name of a `d`-subset of `Fin n`.
* `Cslib.ExplicitRamsey.isSubsetLabel`, `Cslib.ExplicitRamsey.subsetAdj`: recognition and
  Frankl–Wilson adjacency on names, for general `n`, `d` and `p`.
* `Cslib.ExplicitRamsey.franklWilsonIsLabel`, `Cslib.ExplicitRamsey.franklWilsonAdj`: the same for
  `n = p³` and `d = p² - 1`, from `p` alone.

## Main results

* `Cslib.ExplicitRamsey.subsetLabel_injective`, `Cslib.ExplicitRamsey.range_subsetLabel`: names
  are a bijection onto the strictly increasing lists of length `d` below `n`.
* `Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_subsetAdj`,
  `Cslib.ExplicitRamsey.franklWilsonGraph_adj_iff_franklWilsonAdj`: adjacency on names.
* `Cslib.ExplicitRamsey.computableInPolyTime_isSubsetLabel`,
  `Cslib.ExplicitRamsey.computableInPolyTime_subsetAdj`,
  `Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonIsLabel`,
  `Cslib.ExplicitRamsey.computableInPolyTime_franklWilsonAdj`: all four predicates are polynomial
  time.
* `Cslib.ExplicitRamsey.mul_log_le_log_choose_franklWilson`,
  `Cslib.ExplicitRamsey.length_encList_subsetLabel_le`: for every `p`,
  `(p ^ 2 - 1) * Nat.log 2 p ≤ Nat.log 2 N` and encoded vertex labels have length `O(log N)` in
  `N = C(p^3, p^2 - 1)`.
* `Cslib.ExplicitRamsey.length_encFranklWilsonLabelQuery_le`,
  `Cslib.ExplicitRamsey.length_encFranklWilsonAdjQuery_le`: for `2 ≤ p`, encoded recognition and
  adjacency queries on valid vertex labels have length `O(log N)`.
* `Cslib.ExplicitRamsey.franklWilsonIsLabel_polylog_on_labels`,
  `Cslib.ExplicitRamsey.franklWilsonAdj_polylog_on_labels`: uniform machines deciding both
  predicates in polynomial time on all inputs and in polylogarithmic time and space in `N` on
  valid Frankl-Wilson vertex queries (`2 ≤ p`).

## References

* [P. Frankl, R. M. Wilson, *Intersection theorems with geometric consequences*][FranklWilson1981]
-/

public section

open Finset SimpleGraph Cslib.ForMathlib.SimpleGraph Turing.MultiTapeTM
open Cslib.ForMathlib.List (isSortedLT isSortedLT_iff)

namespace Cslib.ExplicitRamsey

/-- A query asking whether `entries` names a `size`-subset of `Fin bound`. -/
@[ext]
structure SubsetLabelQuery : Type where
  /-- Strict upper bound `n` on entries, giving the ground set `Fin n`. -/
  bound : ℕ
  /-- Target subset size `d`. -/
  size : ℕ
  /-- Candidate vertex label `l`. -/
  entries : List ℕ

/-- Binary-natural encoding of `SubsetLabelQuery`: `bound`, `size` and `entries`, in that order,
with `bound` and `size` framed. -/
enc_structure encSubsetLabelQuery : SubsetLabelQuery where
  bound : encNat,
  size : encNat,
  entries : (encList encNat)

/-- Recognizes names of `d`-subsets of `Fin n`: strictly increasing lists of length `d` with
entries below `n`. -/
@[expose] def isSubsetLabel (q : SubsetLabelQuery) : Bool :=
  decide (q.entries.length = q.size) && isSortedLT q.entries &&
    q.entries.all fun x => decide (x < q.bound)

/-- A query asking whether vertex labels `first` and `second` are adjacent in the Frankl–Wilson
graph with modulus `modulus` and excluded intersection residue `residue`. -/
@[ext]
structure SubsetAdjQuery : Type where
  /-- Modulus `p` for the intersection-size congruence. -/
  modulus : ℕ
  /-- Excluded intersection residue `d` modulo `modulus`. -/
  residue : ℕ
  /-- First vertex label `a`. -/
  first : List ℕ
  /-- Second vertex label `b`. -/
  second : List ℕ

/-- Binary-natural encoding of `SubsetAdjQuery`: `modulus`, `residue`, `first` and `second`, in
that order, with the first three fields framed. -/
enc_structure encSubsetAdjQuery : SubsetAdjQuery where
  modulus : encNat,
  residue : encNat,
  first : (encList encNat),
  second : (encList encNat)

/-- Frankl–Wilson adjacency on names: whether the number of entries of the first name occurring in
the second is not congruent to `residue` mod `modulus`. -/
@[expose] def subsetAdj (q : SubsetAdjQuery) : Bool :=
  (q.first.filter fun x => decide (x ∈ q.second)).length % q.modulus != q.residue % q.modulus

/-- A query asking whether vertex labels `first` and `second` are adjacent in the Frankl–Wilson
graph for `prime`. -/
@[ext]
structure FranklWilsonAdjQuery : Type where
  /-- Prime parameter `p` of the Frankl–Wilson graph. -/
  prime : ℕ
  /-- First vertex label `a`. -/
  first : List ℕ
  /-- Second vertex label `b`. -/
  second : List ℕ

@[expose] section

deriving instance DecidableEq for SubsetLabelQuery, SubsetAdjQuery, FranklWilsonAdjQuery

end

/-- Binary-natural encoding of `FranklWilsonAdjQuery`: `prime`, `first` and `second`, in that
order, with `prime` and `first` framed. -/
enc_structure encFranklWilsonAdjQuery : FranklWilsonAdjQuery where
  prime : encNat,
  first : (encList encNat),
  second : (encList encNat)

/-- Binary-natural encoding of a Frankl-Wilson label-recognition query `(p, l)`: `p` framed,
followed by `l` as a framed list of binary naturals. -/
abbrev encFranklWilsonLabelQuery :=
  encProd encNat (encList encNat)

/-- Recognizes names of vertices of the Frankl–Wilson graph for the prime `p`: the
`(p² - 1)`-subsets of `Fin (p ^ 3)`. The input is `(p, l)`. -/
@[expose] def franklWilsonIsLabel (q : ℕ × List ℕ) : Bool :=
  isSubsetLabel { bound := q.1 ^ 3, size := q.1 ^ 2 - 1, entries := q.2 }

/-- Adjacency on names in the Frankl–Wilson graph for the prime `p`. -/
@[expose] def franklWilsonAdj (q : FranklWilsonAdjQuery) : Bool :=
  subsetAdj { modulus := q.prime, residue := q.prime ^ 2 - 1, first := q.first, second := q.second }

/-- The name of a `d`-subset of `Fin n`: its elements in increasing order. -/
def subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) : List ℕ :=
  (s.val.sort).map Fin.val

private theorem sortedLT_subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) :
    (subsetLabel s).SortedLT := by
  rw [subsetLabel, List.sortedLT_iff_isChain, List.isChain_map]
  exact List.sortedLT_iff_isChain.1 (sortedLT_sort s.val)

private theorem mem_subsetLabel {n d : ℕ} (s : {s : Finset (Fin n) // #s = d}) (x : Fin n) :
    (x : ℕ) ∈ subsetLabel s ↔ x ∈ s.val := by
  rw [subsetLabel, List.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => Fin.ext hyx ▸ (mem_sort _).1 hy, fun h => ⟨x, (mem_sort _).2 h, rfl⟩⟩

/-- Distinct vertices have distinct names. -/
theorem subsetLabel_injective {n d : ℕ} : Function.Injective (subsetLabel (n := n) (d := d)) := by
  intro s t h
  apply Subtype.ext
  ext x
  rw [← mem_subsetLabel s x, ← mem_subsetLabel t x, h]

/-- The names of the `d`-subsets of `Fin n` are exactly the lists accepted by `isSubsetLabel`, the
strictly increasing lists of length `d` with entries below `n`. -/
theorem range_subsetLabel (n d : ℕ) :
    Set.range (subsetLabel (n := n) (d := d)) =
      {l | isSubsetLabel { bound := n, size := d, entries := l } = true} := by
  ext l
  simp only [Set.mem_range, Set.mem_ofPred_eq, isSubsetLabel, Bool.and_eq_true, decide_eq_true_eq,
    isSortedLT_iff, List.all_eq_true]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨⟨?_, sortedLT_subsetLabel s⟩, fun x hx => ?_⟩
    · rw [subsetLabel, List.length_map, length_sort, s.property]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.isLt
  · rintro ⟨⟨hlen, hsort⟩, hlt⟩
    let u : Finset (Fin n) := univ.filter fun i => (i : ℕ) ∈ l
    have hmem (a : ℕ) : a ∈ (u.sort).map Fin.val ↔ a ∈ l := by
      rw [List.mem_map]
      exact ⟨fun ⟨y, hy, hya⟩ => hya ▸ (mem_filter.1 ((mem_sort _).1 hy)).2,
        fun ha => ⟨⟨a, hlt a ha⟩, (mem_sort _).2 (mem_filter.2 ⟨mem_univ _, ha⟩), rfl⟩⟩
    have heq : (u.sort).map Fin.val = l :=
      (sortedLT_subsetLabel ⟨u, rfl⟩).eq_of_mem_iff hsort hmem
    exact ⟨⟨u, by rw [← length_sort (· ≤ ·), ← List.length_map (f := Fin.val), heq, hlen]⟩, heq⟩

private theorem card_inter_eq_length {n d : ℕ} (s t : {s : Finset (Fin n) // #s = d}) :
    #(s.val ∩ t.val) = ((subsetLabel s).filter fun x => decide (x ∈ subsetLabel t)).length := by
  have hnd : ((subsetLabel s).filter fun x => decide (x ∈ subsetLabel t)).Nodup :=
    (List.Nodup.map Fin.val_injective (sort_nodup s.val _)).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, Fin.valEmbedding_apply, mem_inter, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨y, ⟨hys, hyt⟩, rfl⟩
    exact ⟨(mem_subsetLabel s y).2 hys, (mem_subsetLabel t y).2 hyt⟩
  · rintro ⟨hxs, hxt⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (show x ∈ (s.val.sort (· ≤ ·)).map Fin.val from hxs)
    exact ⟨y, ⟨(mem_subsetLabel s y).1 hxs, (mem_subsetLabel t y).1 hxt⟩, rfl⟩

/-- Adjacency in the Frankl–Wilson graph on the `d`-subsets of `Fin n` is `subsetAdj` on names. -/
theorem franklWilsonGraph_adj_iff_subsetAdj {n p d : ℕ} (s t : {s : Finset (Fin n) // #s = d}) :
    (franklWilsonGraph (Fin n) p d).Adj s t ↔
      subsetAdj { modulus := p, residue := d, first := subsetLabel s, second := subsetLabel t } =
        true := by
  rw [franklWilsonGraph_adj, card_inter_eq_length, subsetAdj, bne_iff_ne]

/-- Adjacency in the Frankl–Wilson graph for the prime `p` is `franklWilsonAdj` on names. -/
theorem franklWilsonGraph_adj_iff_franklWilsonAdj {p : ℕ}
    (s t : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}) :
    (franklWilsonGraph (Fin (p ^ 3)) p (p ^ 2 - 1)).Adj s t ↔
      franklWilsonAdj { prime := p, first := subsetLabel s, second := subsetLabel t } = true :=
  franklWilsonGraph_adj_iff_subsetAdj s t

/-- Names are recognized in polynomial time in the binary lengths of `n`, `d` and the name. -/
theorem computableInPolyTime_isSubsetLabel :
    ComputableInPolyTime isSubsetLabel encSubsetLabelQuery encBool := by
  unfold isSubsetLabel isSortedLT
  fun_prop

/-- Adjacency on names is polynomial time in the binary lengths of `p`, `d` and the two names. -/
theorem computableInPolyTime_subsetAdj :
    ComputableInPolyTime subsetAdj encSubsetAdjQuery encBool := by
  unfold subsetAdj
  have hleft := ComputableInPolyTime.binary_mod' (input := encSubsetAdjQuery)
    (left := fun q => (q.first.filter fun x => decide (x ∈ q.second)).length)
    (right := SubsetAdjQuery.modulus) (by fun_prop) (by fun_prop)
  have hright := ComputableInPolyTime.binary_mod' (input := encSubsetAdjQuery)
    (left := SubsetAdjQuery.residue) (right := SubsetAdjQuery.modulus) (by fun_prop) (by fun_prop)
  fun_prop

/-- Names of vertices of the Frankl–Wilson graph are recognized in polynomial time, uniformly in
the prime `p`. -/
theorem computableInPolyTime_franklWilsonIsLabel :
    ComputableInPolyTime franklWilsonIsLabel encFranklWilsonLabelQuery encBool := by
  unfold franklWilsonIsLabel
  exact computableInPolyTime_isSubsetLabel.comp (by fun_prop)

/-- Adjacency in the Frankl–Wilson graph is polynomial time on names, uniformly in the prime `p`. -/
theorem computableInPolyTime_franklWilsonAdj :
    ComputableInPolyTime franklWilsonAdj encFranklWilsonAdjQuery encBool := by
  unfold franklWilsonAdj
  exact computableInPolyTime_subsetAdj.comp (by fun_prop)

/-- Lower bound on the binary logarithm of the Frankl-Wilson vertex count `N = C(p^3, p^2 - 1)`:
for every `p`, `(p ^ 2 - 1) * Nat.log 2 p ≤ Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))`. -/
theorem mul_log_le_log_choose_franklWilson (p : ℕ) :
    (p ^ 2 - 1) * Nat.log 2 p ≤ Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · set d := p ^ 2 - 1
    have hchoose : p ^ d ≤ (p ^ 3).choose d := by
      have h1 := Nat.pow_mul_choose_le_choose_mul hp d d
      rw [Nat.choose_self, Nat.mul_one] at h1
      exact h1.trans (Nat.choose_le_choose d <|
        (Nat.mul_le_mul_left p (Nat.sub_le _ _)).trans_eq (by ring))
    have hpow : 2 ^ (d * Nat.log 2 p) ≤ (p ^ 3).choose d := by
      rw [Nat.mul_comm, pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp.ne') d).trans hchoose
    exact Nat.le_log_of_pow_le Nat.one_lt_two hpow

/-- Framed binary encoding length of a Frankl-Wilson vertex name: for every `p`,
`(encList encNat (subsetLabel s)).length ≤ 13 * Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))`. -/
theorem length_encList_subsetLabel_le {p : ℕ}
    (s : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}) :
    (encList encNat (subsetLabel s)).length ≤ 13 * Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  have hlen : (subsetLabel s).length = p ^ 2 - 1 := by
    rw [subsetLabel, List.length_map, length_sort, s.property]
  rcases Nat.lt_or_ge p 2 with hp | hp
  · have hzero : p ^ 2 - 1 = 0 := by
      have : p ^ 2 ≤ 1 := by nlinarith
      omega
    rw [List.eq_nil_of_length_eq_zero (hlen.trans hzero), Cslib.Encoding.encList_nil]
    exact Nat.zero_le _
  · have hlog_pos : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le Nat.one_lt_two (by simpa only [pow_one] using hp)
    have hbits : ∀ x ∈ subsetLabel s, (encNat x).length ≤ 6 * Nat.log 2 p := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      have hlt : (y : ℕ) < 2 ^ (3 * (Nat.log 2 p + 1)) := by
        calc (y : ℕ) < p ^ 3 := y.isLt
          _ < (2 ^ (Nat.log 2 p + 1)) ^ 3 :=
            Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two p) (by decide)
          _ = 2 ^ (3 * (Nat.log 2 p + 1)) := by rw [← pow_mul, Nat.mul_comm]
      have hsize : (encNat (y : ℕ)).length ≤ 3 * (Nat.log 2 p + 1) := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
        exact hlt
      omega
    have hlist := length_encList_le encNat (subsetLabel s) hbits
    rw [hlen] at hlist
    have hchoose := mul_log_le_log_choose_franklWilson p
    nlinarith

private theorem two_mul_length_encNat_add_two_le {p : ℕ} (hp : 2 ≤ p) :
    2 * (encNat p).length + 2 ≤ 2 * Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  have hlog_pos : 1 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by simpa only [pow_one] using hp)
  have hp_len : (encNat p).length ≤ Nat.log 2 p + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two p
  have hd3 : 3 ≤ p ^ 2 - 1 := by
    have : 4 ≤ p ^ 2 := by nlinarith
    omega
  have hchoose := mul_log_le_log_choose_franklWilson p
  nlinarith

private theorem one_le_log_choose_franklWilson {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  have := two_mul_length_encNat_add_two_le hp
  omega

/-- Binary encoding length of a Frankl-Wilson label-recognition query `(p, subsetLabel s)`:
for every `2 ≤ p`, the encoded query has length at most `15 * Nat.log 2 N` for
`N = C(p^3, p^2 - 1)` vertices. -/
theorem length_encFranklWilsonLabelQuery_le {p : ℕ} (hp : 2 ≤ p)
    (s : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}) :
    (encFranklWilsonLabelQuery (p, subsetLabel s)).length ≤
      15 * Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  have hprod : (encFranklWilsonLabelQuery (p, subsetLabel s)).length =
      2 * (encNat p).length + 1 + (encList encNat (subsetLabel s)).length :=
    length_encProd encNat (encList encNat) (p, subsetLabel s)
  have hp_bd := two_mul_length_encNat_add_two_le hp
  have hlist := length_encList_subsetLabel_le s
  omega

/-- Binary encoding length of a Frankl-Wilson adjacency query on valid vertex labels:
for every `2 ≤ p`, the encoded query has length at most `41 * Nat.log 2 N` for
`N = C(p^3, p^2 - 1)` vertices. -/
theorem length_encFranklWilsonAdjQuery_le {p : ℕ} (hp : 2 ≤ p)
    (s t : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}) :
    (encFranklWilsonAdjQuery
        { prime := p, first := subsetLabel s, second := subsetLabel t }).length ≤
      41 * Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1)) := by
  have hlen : (encFranklWilsonAdjQuery
      { prime := p, first := subsetLabel s, second := subsetLabel t }).length =
      2 * (encNat p).length + 1 +
        (2 * (encList encNat (subsetLabel s)).length + 1 +
          (encList encNat (subsetLabel t)).length) := by
    rw [encFranklWilsonAdjQuery_apply, length_encProd, length_encProd]
  have hp_bd := two_mul_length_encNat_add_two_le hp
  have hs := length_encList_subsetLabel_le s
  have ht := length_encList_subsetLabel_le t
  omega

private theorem polyTime_to_polylog {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (hf : ComputableInPolyTime f encIn encOut)
    {C : ℕ} {P : α → ℕ → Prop}
    (hlen : ∀ a N, P a N → 1 ≤ Nat.log 2 N ∧ (encIn a).length ≤ C * Nat.log 2 N) :
    ∃ (c d : ℕ) (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ a, tm.ComputesInTimeAndSpace (encIn a) (encOut (f a))
        (c * ((encIn a).length + 1) ^ d) (c * ((encIn a).length + 1) ^ d)) ∧
      (∀ a N, P a N →
        tm.ComputesInTimeAndSpace (encIn a) (encOut (f a))
          (c * (Nat.log 2 N) ^ d) (c * (Nat.log 2 N) ^ d)) := by
  obtain ⟨c₀, d, k, State, hfin, tm, htm⟩ := computableInPolyTime_exists_timeAndSpace hf
  have hpow1 : 1 ≤ (C + 1) ^ d := Nat.one_le_pow d (C + 1) (Nat.succ_pos C)
  refine ⟨c₀ * (C + 1) ^ d, d, k, State, hfin, tm, fun a => ?_, fun a N hP => ?_⟩
  · have h1 : c₀ * ((encIn a).length + 1) ^ d ≤
        c₀ * (C + 1) ^ d * ((encIn a).length + 1) ^ d :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c₀ hpow1)
    exact (htm a).mono h1 h1
  · obtain ⟨hN1, haLen⟩ := hlen a N hP
    have hstep : (encIn a).length + 1 ≤ (C + 1) * Nat.log 2 N := by nlinarith
    have hbd : c₀ * ((encIn a).length + 1) ^ d ≤ c₀ * (C + 1) ^ d * (Nat.log 2 N) ^ d := by
      calc c₀ * ((encIn a).length + 1) ^ d
          ≤ c₀ * ((C + 1) * Nat.log 2 N) ^ d :=
            Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hstep d)
        _ = c₀ * (C + 1) ^ d * (Nat.log 2 N) ^ d := by rw [mul_pow, Nat.mul_assoc]
    exact (htm a).mono hbd hbd

/-- One uniform binary Turing machine computes `franklWilsonIsLabel` in polynomial time on all
inputs and, for every `2 ≤ p` and valid Frankl-Wilson vertex `s`, runs in time and space
polylogarithmic in `N = (p ^ 3).choose (p ^ 2 - 1)`. -/
theorem franklWilsonIsLabel_polylog_on_labels :
    ∃ (c d : ℕ) (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ q, tm.ComputesInTimeAndSpace
        (encFranklWilsonLabelQuery q) (encBool (franklWilsonIsLabel q))
        (c * ((encFranklWilsonLabelQuery q).length + 1) ^ d)
        (c * ((encFranklWilsonLabelQuery q).length + 1) ^ d)) ∧
      (∀ (p : ℕ), 2 ≤ p → ∀ s : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1},
        tm.ComputesInTimeAndSpace
          (encFranklWilsonLabelQuery (p, subsetLabel s))
          (encBool (franklWilsonIsLabel (p, subsetLabel s)))
          (c * (Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))) ^ d)
          (c * (Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))) ^ d)) := by
  obtain ⟨c, d, k, State, hfin, tm, hall, hvalid⟩ :=
    polyTime_to_polylog computableInPolyTime_franklWilsonIsLabel (C := 15)
      (P := fun q N => ∃ (p : ℕ) (_ : 2 ≤ p) (s : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}),
        q = (p, subsetLabel s) ∧ N = (p ^ 3).choose (p ^ 2 - 1))
      (fun q N ⟨p, hp, s, hq, hN⟩ => by
        subst hq; subst hN
        exact ⟨one_le_log_choose_franklWilson hp, length_encFranklWilsonLabelQuery_le hp s⟩)
  exact ⟨c, d, k, State, hfin, tm, hall, fun p hp s => hvalid _ _ ⟨p, hp, s, rfl, rfl⟩⟩

/-- One uniform binary Turing machine computes `franklWilsonAdj` in polynomial time on all inputs
and, for every `2 ≤ p` and valid Frankl-Wilson vertices `s`, `t`, runs in time and space
polylogarithmic in `N = (p ^ 3).choose (p ^ 2 - 1)`. -/
theorem franklWilsonAdj_polylog_on_labels :
    ∃ (c d : ℕ) (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ q, tm.ComputesInTimeAndSpace
        (encFranklWilsonAdjQuery q) (encBool (franklWilsonAdj q))
        (c * ((encFranklWilsonAdjQuery q).length + 1) ^ d)
        (c * ((encFranklWilsonAdjQuery q).length + 1) ^ d)) ∧
      (∀ (p : ℕ), 2 ≤ p → ∀ s t : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1},
        tm.ComputesInTimeAndSpace
          (encFranklWilsonAdjQuery
            { prime := p, first := subsetLabel s, second := subsetLabel t })
          (encBool (franklWilsonAdj
            { prime := p, first := subsetLabel s, second := subsetLabel t }))
          (c * (Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))) ^ d)
          (c * (Nat.log 2 ((p ^ 3).choose (p ^ 2 - 1))) ^ d)) := by
  obtain ⟨c, d, k, State, hfin, tm, hall, hvalid⟩ :=
    polyTime_to_polylog computableInPolyTime_franklWilsonAdj (C := 41)
      (P := fun q N => ∃ (p : ℕ) (_ : 2 ≤ p)
        (s t : {s : Finset (Fin (p ^ 3)) // #s = p ^ 2 - 1}),
        q = { prime := p, first := subsetLabel s, second := subsetLabel t } ∧
          N = (p ^ 3).choose (p ^ 2 - 1))
      (fun q N ⟨p, hp, s, t, hq, hN⟩ => by
        subst hq; subst hN
        exact ⟨one_le_log_choose_franklWilson hp, length_encFranklWilsonAdjQuery_le hp s t⟩)
  exact ⟨c, d, k, State, hfin, tm, hall, fun p hp s t => hvalid _ _ ⟨p, hp, s, t, rfl, rfl⟩⟩

end Cslib.ExplicitRamsey

end
