/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.PrefixSums.Spec
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.Extract
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.OrderStatistic
import Mathlib.Data.Bool.Count

/-!
# Static balanced wavelet trees for prefix rank and range quantiles

A static balanced wavelet tree over alphabet `Fin σ` (`σ ≥ 1`) recursively partitions the alphabet
interval `[lo, hi)` at midpoint `mid = (lo + hi) / 2` and stably partitions the sequence into
elements below `mid` (`false`, left child) and at least `mid` (`true`, right child). Each internal
node stores a concrete routing bitmap paired with a cumulative prefix-count table (`BitRank`).

Prefix queries clamp lengths beyond the sequence length, matching
`Cslib.DataStructure.PrefixSums.spec`, and half-open range queries `[l, r)` clamp endpoints to
`t.length`, matching `(xs.drop l).take (r - l)` unconditionally.

Space is accounted in two separate measures: raw routing bits (`routingBits`, bounded by
`xs.length * Nat.clog 2 σ`) and concrete `Array ℕ` prefix-count table entries (`tableEntries`,
equal to `routingBits + (σ - 1)`). Query complexity is measured structurally via `Cslib.FreeM`
over `WaveletTree.BitRankQuery` (`≤ Nat.clog 2 σ` bit-rank calls for prefix rank and
`≤ 2 * Nat.clog 2 σ` bit-rank calls for range frequency and range quantile); Word-RAM running time
and succinct `o(n)` rank dictionaries are outside the scope of this module.

## Main definitions

* `Cslib.DataStructure.BitRank`, `Cslib.DataStructure.BitRank.ofList`,
  `Cslib.DataStructure.BitRank.Valid`, `Cslib.DataStructure.BitRank.rank`: concrete routing bitmap
  and cumulative prefix-ones table.
* `Cslib.DataStructure.WaveletNode`, `Cslib.DataStructure.WaveletNode.build`,
  `Cslib.DataStructure.WaveletNode.Represents`: parametric wavelet-tree nodes and structural
  representation invariant.
* `Cslib.DataStructure.WaveletTree`, `Cslib.DataStructure.WaveletTree.build`,
  `Cslib.DataStructure.WaveletTree.Represents`, `Cslib.DataStructure.WaveletTree.rank`,
  `Cslib.DataStructure.WaveletTree.rangeFreq`, `Cslib.DataStructure.WaveletTree.quantile`: static
  balanced wavelet tree and its prefix-rank, range-frequency, and range-quantile operations.
* `Cslib.DataStructure.WaveletTree.BitRankQuery`, `Cslib.DataStructure.WaveletTree.rankQ`,
  `Cslib.DataStructure.WaveletTree.rangeFreqQ`, `Cslib.DataStructure.WaveletTree.quantileQ`:
  structural `FreeM` query programs counting bit-rank calls.

## Main results

* `Cslib.DataStructure.BitRank.Valid.rank_eq_prefixSums_spec`: `BitRank.rank` agrees with
  `Cslib.DataStructure.PrefixSums.spec ℕ` on the indicator sequence, including clamped lengths.
* `Cslib.DataStructure.BitRank.Valid.filter_slice_eq`: single-bitmap routing maps any half-open
  slice `(xs.drop l).take (r - l)` filtered by bit `b` to the corresponding slice
  `[rank b l, rank b r)` of the filtered sequence.
* `Cslib.DataStructure.WaveletTree.height_build`: a balanced wavelet tree over `Fin σ` has exact
  height `Nat.clog 2 σ`.
* `Cslib.DataStructure.WaveletTree.routingBits_build_le`,
  `Cslib.DataStructure.WaveletTree.tableEntries_build`: raw routing bits are at most
  `xs.length * Nat.clog 2 σ`, and concrete prefix-count table entries equal
  `routingBits + (σ - 1)`.
* `Cslib.DataStructure.WaveletTree.rank_build`,
  `Cslib.DataStructure.WaveletTree.rangeFreq_build`: exact prefix rank and half-open range
  frequency for all symbols and bounds.
* `Cslib.DataStructure.WaveletTree.quantile_build`,
  `Cslib.DataStructure.WaveletTree.quantile_build_eq_none_iff`: zero-based half-open `[l, r)`
  range quantiles match `((xs.drop l).take (r - l)).mergeSort[k]?`, returning `none` iff
  `r - l ≤ k` when `r ≤ xs.length`.
* `Cslib.DataStructure.WaveletTree.countQueries_rankQ_build_le`,
  `Cslib.DataStructure.WaveletTree.countQueries_rangeFreqQ_build_le`,
  `Cslib.DataStructure.WaveletTree.countQueries_quantileQ_build_le`,
  `Cslib.DataStructure.WaveletTree.quantileQ_upperBound`: unconditional bit-rank query bounds
  `≤ Nat.clog 2 σ` (prefix rank) and `≤ 2 * Nat.clog 2 σ` (range frequency and range quantile).

## References

* [T. Gagie, S. J. Puglisi and A. Turpin, *Range Quantile Queries: Another Virtue of Wavelet
  Trees*][GagiePuglisiTurpin2009]
* [R. Grossi, A. Gupta and J. S. Vitter, *High-Order Entropy-Compressed Text
  Indexes*][GrossiGuptaVitter2003]
-/

public section

universe w

namespace Cslib.DataStructure

/-! ## Concrete routing bitmap and prefix-count table -/

/-- Accumulate cumulative `true` counts of `bs` starting from `acc`, producing a list of length
`bs.length + 1` whose `i`-th entry is `acc + (bs.take i).count true`. -/
@[expose] def BitRank.prefixOnesList (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | b :: bs => acc :: prefixOnesList (acc + b.toNat) bs

/-- A static routing bitmap paired with a concrete cumulative prefix-count table of `true` entries
(`prefixOnes.size = bits.length + 1`). Prefix lengths beyond `bits.length` clamp to `bits.length`,
matching `Cslib.DataStructure.PrefixSums.spec`. -/
structure BitRank where
  /-- Raw routing bitmap (`false` routes left, `true` routes right). -/
  bits : List Bool
  /-- Concrete cumulative `true`-count table: entry `i` stores `(bits.take i).count true`. -/
  prefixOnes : Array ℕ
  deriving DecidableEq, Repr

namespace BitRank

/-- Length of `prefixOnesList acc bs` is `bs.length + 1`. -/
@[simp, scoped grind =]
theorem length_prefixOnesList (acc : ℕ) (bs : List Bool) :
    (prefixOnesList acc bs).length = bs.length + 1 := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp [prefixOnesList, ih]

private theorem getElem?_prefixOnesList (acc : ℕ) (bs : List Bool) (i : ℕ) (hi : i ≤ bs.length) :
    (prefixOnesList acc bs)[i]? = some (acc + (bs.take i).count true) := by
  induction bs generalizing acc i with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hi
    subst hi
    simp [prefixOnesList]
  | cons b bs ih =>
    cases i with
    | zero => simp [prefixOnesList]
    | succ i =>
      simp only [prefixOnesList, List.getElem?_cons_succ, List.take_succ_cons, List.count_cons,
        beq_iff_eq]
      rw [ih (acc + b.toNat) i (by simpa using hi)]
      cases b
      · simp
      · simp
        omega

/-- Build a `BitRank` table from a routing bitmap `bs`. -/
@[expose] def ofList (bs : List Bool) : BitRank :=
  { bits := bs, prefixOnes := (prefixOnesList 0 bs).toArray }

/-- Number of raw routing bits stored in `r`. -/
@[expose] def routingBits (r : BitRank) : ℕ := r.bits.length

/-- Number of concrete prefix-count table entries stored in `r`. -/
@[expose] def tableEntries (r : BitRank) : ℕ := r.prefixOnes.size

/-- `0`/`1` indicator list for occurrences of `b` in `bs`, used to bridge `BitRank` to
`Cslib.DataStructure.PrefixSums.spec`. -/
@[expose] def indicator (bs : List Bool) (b : Bool) : List ℕ :=
  bs.map fun x => if x == b then 1 else 0

/-- Validity invariant of a concrete `BitRank` table: `prefixOnes` has length `bits.length + 1`
and entry `i` equals `(bits.take i).count true` for every `i ≤ bits.length`. -/
structure Valid (r : BitRank) : Prop where
  /-- The prefix-count table has one entry per prefix length `0 ≤ i ≤ bits.length`. -/
  size_eq : r.prefixOnes.size = r.bits.length + 1
  /-- Entry `i` equals the number of `true` entries in `bits.take i`. -/
  entry_eq : ∀ (i : ℕ) (hi : i ≤ r.bits.length),
    r.prefixOnes[i]'(size_eq ▸ Nat.lt_succ_of_le hi) = (r.bits.take i).count true

/-- Prefix rank of `b` in the first `i` bits of `r`, clamping `i` to `r.bits.length`. -/
@[expose] def rank (r : BitRank) (b : Bool) (i : ℕ) : ℕ :=
  let j := min i r.bits.length
  let ones := r.prefixOnes.getD j 0
  if b then ones else j - ones

/-- The raw bitmap of `ofList bs` is `bs`. -/
@[simp, scoped grind =]
theorem bits_ofList (bs : List Bool) : (ofList bs).bits = bs := rfl

/-- The routing-bit count of `ofList bs` is `bs.length`. -/
@[simp, scoped grind =]
theorem routingBits_ofList (bs : List Bool) : (ofList bs).routingBits = bs.length := rfl

/-- The prefix-table entry count of `ofList bs` is `bs.length + 1`. -/
@[simp, scoped grind =]
theorem tableEntries_ofList (bs : List Bool) : (ofList bs).tableEntries = bs.length + 1 := by
  simp [ofList, tableEntries]

/-- The indicator list of `bs` has the same length as `bs`. -/
@[simp, scoped grind =]
theorem length_indicator (bs : List Bool) (b : Bool) : (indicator bs b).length = bs.length := by
  simp [indicator]

/-- `ofList bs` satisfies `Valid`. -/
theorem valid_ofList (bs : List Bool) : (ofList bs).Valid where
  size_eq := by simp [ofList]
  entry_eq i hi := by
    have hget := getElem?_prefixOnesList 0 bs i hi
    have hlt : i < (prefixOnesList 0 bs).length := by
      simp only [ofList] at hi
      simp only [length_prefixOnesList]
      omega
    rw [List.getElem?_eq_getElem hlt] at hget
    simpa [ofList] using Option.some.inj hget

/-- A valid `BitRank` stores `routingBits + 1` prefix-table entries. -/
@[scoped grind =]
theorem Valid.tableEntries_eq {r : BitRank} (hr : r.Valid) :
    r.tableEntries = r.routingBits + 1 :=
  hr.size_eq

/-- On a valid `BitRank`, `rank b i` equals `(r.bits.take i).count b` for all `i : ℕ`, including
lengths beyond `r.bits.length`. -/
@[scoped grind =]
theorem Valid.rank_eq_count_take {r : BitRank} (hr : r.Valid) (b : Bool) (i : ℕ) :
    r.rank b i = (r.bits.take i).count b := by
  have hjle : min i r.bits.length ≤ r.bits.length := Nat.min_le_right _ _
  have hjlt : min i r.bits.length < r.prefixOnes.size := by
    rw [hr.size_eq]
    omega
  have hget : r.prefixOnes.getD (min i r.bits.length) 0 =
      (r.bits.take (min i r.bits.length)).count true := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjlt, Option.getD_some]
    exact hr.entry_eq _ hjle
  have htake : r.bits.take (min i r.bits.length) = r.bits.take i := by
    rcases le_total i r.bits.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]
  dsimp only [rank]
  rw [hget, htake]
  cases b
  · have hsum := List.count_false_add_count_true (r.bits.take i)
    have hlen : (r.bits.take i).length = min i r.bits.length := List.length_take
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp

/-- Prefix rank at position `0` is `0`. -/
@[scoped grind =]
theorem Valid.rank_zero {r : BitRank} (hr : r.Valid) (b : Bool) : r.rank b 0 = 0 := by
  rw [hr.rank_eq_count_take]
  simp

/-- Prefix rank at the full length counts occurrences across all of `r.bits`. -/
@[scoped grind =]
theorem Valid.rank_length {r : BitRank} (hr : r.Valid) (b : Bool) :
    r.rank b r.bits.length = r.bits.count b := by
  rw [hr.rank_eq_count_take, List.take_length]

/-- The `false`-rank and `true`-rank at position `i` sum to `min i r.bits.length`. -/
theorem Valid.rank_false_add_rank_true {r : BitRank} (hr : r.Valid) (i : ℕ) :
    r.rank false i + r.rank true i = min i r.bits.length := by
  rw [hr.rank_eq_count_take, hr.rank_eq_count_take, List.count_false_add_count_true,
    List.length_take]

scoped grind_pattern Valid.rank_false_add_rank_true => r.rank false i
scoped grind_pattern Valid.rank_false_add_rank_true => r.rank true i

/-- Prefix rank at position `i` is at most `min i r.bits.length`. -/
theorem Valid.rank_le_min {r : BitRank} (hr : r.Valid) (b : Bool) (i : ℕ) :
    r.rank b i ≤ min i r.bits.length := by
  have := hr.rank_false_add_rank_true i
  cases b <;> omega

scoped grind_pattern Valid.rank_le_min => r.rank b i

/-- Prefix rank at any position `i` is at most the total count of `b` in `r.bits`. -/
theorem Valid.rank_le_count {r : BitRank} (hr : r.Valid) (b : Bool) (i : ℕ) :
    r.rank b i ≤ r.bits.count b := by
  rw [hr.rank_eq_count_take]
  exact (List.take_sublist i r.bits).count_le b

scoped grind_pattern Valid.rank_le_count => r.rank b i

/-- Prefix rank is monotone in the prefix length. -/
theorem Valid.rank_mono {r : BitRank} (hr : r.Valid) (b : Bool) {i j : ℕ} (hij : i ≤ j) :
    r.rank b i ≤ r.rank b j := by
  rw [hr.rank_eq_count_take, hr.rank_eq_count_take]
  have hsub : List.Sublist (r.bits.take i) (r.bits.take j) := by
    have htake : r.bits.take i = (r.bits.take j).take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [htake]
    exact List.take_sublist i (r.bits.take j)
  exact hsub.count_le b

scoped grind_pattern Valid.rank_mono => r.rank b i, r.rank b j

/-- `BitRank.rank` agrees with `Cslib.DataStructure.PrefixSums.spec ℕ` on the `0`/`1` indicator
sequence of `b`, matching its clamped prefix-length convention for all `i : ℕ`. -/
theorem Valid.rank_eq_prefixSums_spec {r : BitRank} (hr : r.Valid) (b : Bool) (i : ℕ) :
    r.rank b i = ((PrefixSums.spec ℕ).stepFn (indicator r.bits b) (.sum i)).2 := by
  rw [hr.rank_eq_count_take]
  simp only [PrefixSums.spec, StateTransitionSpec.ofFn, PrefixSums.step, indicator,
    ← List.map_take]
  rw [List.sum_map_eq_countP (p := (· == b)) (fun _ _ => rfl), List.count_eq_countP]

private theorem rank_eq_countP_take {α : Type*} (xs : List α) (p : α → Bool)
    {rt : BitRank} (hrt : rt.Valid) (hbits : rt.bits = xs.map p) (b : Bool) (i : ℕ) :
    rt.rank b i = (xs.take i).countP (fun x => p x == b) := by
  rw [hrt.rank_eq_count_take, hbits, ← List.map_take, List.count_eq_countP, List.countP_map]
  rfl

/-- Filtering a prefix `xs.take i` by routing bit `b` equals taking the first `rt.rank b i`
entries of the globally filtered list `xs.filter (fun x => p x == b)`. -/
theorem Valid.filter_take_eq {α : Type*} (xs : List α) (p : α → Bool)
    {rt : BitRank} (hrt : rt.Valid) (hbits : rt.bits = xs.map p) (b : Bool) (i : ℕ) :
    (xs.take i).filter (fun x => p x == b) =
      (xs.filter (fun x => p x == b)).take (rt.rank b i) := by
  rw [rank_eq_countP_take xs p hrt hbits b i]
  exact Cslib.ForMathlib.List.filter_take_eq_take_countP xs (fun x => p x == b) i

/-- Single-bitmap slice-filtering identity: filtering any half-open slice `(xs.drop l).take (r - l)`
by routing bit `b` yields the slice `[rt.rank b l, rt.rank b r)` of the filtered list. -/
theorem Valid.filter_slice_eq {α : Type*} (xs : List α) (p : α → Bool)
    {rt : BitRank} (hrt : rt.Valid) (hbits : rt.bits = xs.map p) (b : Bool) (l r : ℕ) :
    ((xs.drop l).take (r - l)).filter (fun x => p x == b) =
      ((xs.filter (fun x => p x == b)).drop (rt.rank b l)).take (rt.rank b r - rt.rank b l) := by
  rcases le_or_gt l r with hlr | hrl
  · set q : α → Bool := fun x => p x == b
    have hslice : (xs.drop l).take (r - l) = (xs.take r).drop l := by
      rw [List.take_drop, Nat.add_sub_of_le hlr]
    have hsplit : xs.take r = xs.take l ++ (xs.take r).drop l := by
      conv_lhs => rw [← List.take_append_drop l (xs.take r)]
      rw [List.take_take, Nat.min_eq_left hlr]
    have hlen : ((xs.take l).filter q).length = rt.rank b l := by
      rw [← List.countP_eq_length_filter, rank_eq_countP_take xs p hrt hbits b l]
    have hmono : rt.rank b l ≤ rt.rank b r := hrt.rank_mono b hlr
    have hdrop : ((xs.take r).filter q).drop (rt.rank b l) = ((xs.take r).drop l).filter q := by
      conv_lhs => rw [hsplit, List.filter_append]
      exact List.drop_left' hlen
    rw [hslice, ← hdrop, hrt.filter_take_eq xs p hbits b r, List.take_drop,
      Nat.add_sub_of_le hmono]
  · have hzero : r - l = 0 := Nat.sub_eq_zero_of_le hrl.le
    have hrmono : rt.rank b r - rt.rank b l = 0 :=
      Nat.sub_eq_zero_of_le (hrt.rank_mono b hrl.le)
    simp [hzero, hrmono]

/-- Counting elements routed to bit `b` inside a half-open slice `(xs.drop l).take (r - l)` equals
the rank difference `rt.rank b r - rt.rank b l`. -/
theorem Valid.countP_slice_eq {α : Type*} (xs : List α) (p : α → Bool)
    {rt : BitRank} (hrt : rt.Valid) (hbits : rt.bits = xs.map p) (b : Bool) (l r : ℕ) :
    ((xs.drop l).take (r - l)).countP (fun x => p x == b) = rt.rank b r - rt.rank b l := by
  rw [List.countP_eq_length_filter, hrt.filter_slice_eq xs p hbits b l r, List.length_take,
    List.length_drop, ← List.countP_eq_length_filter]
  have hle : rt.rank b r ≤ xs.countP (fun x => p x == b) := by
    have h := hrt.rank_le_count b r
    rwa [hbits, List.count_eq_countP, List.countP_map] at h
  omega

end BitRank

/-! ## Parametric wavelet-tree nodes, balanced construction, height, and space -/

/-- Recursive node of a static wavelet tree over alphabet `Fin σ`, polymorphic in the per-node
routing payload `ρ` so structural query programs (`FreeM`) cannot inspect routing data except
through the oracle. -/
inductive WaveletNode (σ : ℕ) (ρ : Type) where
  /-- Singleton-alphabet leaf storing symbol `sym : Fin σ` and zero routing bits. -/
  | leaf (sym : Fin σ) : WaveletNode σ ρ
  /-- Internal node splitting `[lo, hi)` at `mid` into `< mid` (`false`, `left`) and
  `≥ mid` (`true`, `right`), storing routing payload `routing`. -/
  | node (mid : ℕ) (routing : ρ) (left right : WaveletNode σ ρ) : WaveletNode σ ρ
  deriving DecidableEq, Repr

namespace WaveletNode

/-- Height of a wavelet-tree node (`0` for a leaf, `1 + max left.height right.height` for an
internal node). -/
@[expose] def height {σ : ℕ} {ρ : Type} : WaveletNode σ ρ → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.height r.height

/-- Number of internal nodes in a wavelet-tree node. -/
@[expose] def internalNodes {σ : ℕ} {ρ : Type} : WaveletNode σ ρ → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + l.internalNodes + r.internalNodes

/-- Total raw routing bits stored across all internal nodes of a wavelet-tree node. -/
@[expose] def routingBits {σ : ℕ} : WaveletNode σ BitRank → ℕ
  | .leaf _ => 0
  | .node _ rt l r => rt.routingBits + l.routingBits + r.routingBits

/-- Total concrete prefix-count table entries stored across all internal nodes of a wavelet-tree
node (`routingBits + internalNodes` for valid trees). -/
@[expose] def tableEntries {σ : ℕ} : WaveletNode σ BitRank → ℕ
  | .leaf _ => 0
  | .node _ rt l r => rt.tableEntries + l.tableEntries + r.tableEntries

/-- Height of a leaf is `0`. -/
@[simp, scoped grind =]
theorem height_leaf {σ : ℕ} {ρ : Type} (sym : Fin σ) :
    (WaveletNode.leaf (ρ := ρ) sym).height = 0 := rfl

/-- Height of an internal node is `1 + max l.height r.height`. -/
@[simp, scoped grind =]
theorem height_node {σ : ℕ} {ρ : Type} (mid : ℕ) (rt : ρ) (l r : WaveletNode σ ρ) :
    (WaveletNode.node mid rt l r).height = 1 + max l.height r.height := rfl

/-- A leaf has `0` internal nodes. -/
@[simp, scoped grind =]
theorem internalNodes_leaf {σ : ℕ} {ρ : Type} (sym : Fin σ) :
    (WaveletNode.leaf (ρ := ρ) sym).internalNodes = 0 := rfl

/-- Internal-node count recurses over children. -/
@[simp, scoped grind =]
theorem internalNodes_node {σ : ℕ} {ρ : Type} (mid : ℕ) (rt : ρ) (l r : WaveletNode σ ρ) :
    (WaveletNode.node mid rt l r).internalNodes = 1 + l.internalNodes + r.internalNodes := rfl

/-- A leaf stores `0` routing bits. -/
@[simp, scoped grind =]
theorem routingBits_leaf {σ : ℕ} (sym : Fin σ) :
    (WaveletNode.leaf (ρ := BitRank) sym).routingBits = 0 := rfl

/-- Routing-bit count sums the root bitmap and both subtrees. -/
@[simp, scoped grind =]
theorem routingBits_node {σ : ℕ} (mid : ℕ) (rt : BitRank) (l r : WaveletNode σ BitRank) :
    (WaveletNode.node mid rt l r).routingBits = rt.routingBits + l.routingBits + r.routingBits :=
  rfl

/-- A leaf stores `0` prefix-table entries. -/
@[simp, scoped grind =]
theorem tableEntries_leaf {σ : ℕ} (sym : Fin σ) :
    (WaveletNode.leaf (ρ := BitRank) sym).tableEntries = 0 := rfl

/-- Prefix-table entry count sums the root table and both subtrees. -/
@[simp, scoped grind =]
theorem tableEntries_node {σ : ℕ} (mid : ℕ) (rt : BitRank) (l r : WaveletNode σ BitRank) :
    (WaveletNode.node mid rt l r).tableEntries =
      rt.tableEntries + l.tableEntries + r.tableEntries :=
  rfl

/-- Build a balanced wavelet-tree node covering the alphabet subinterval `[lo, hi)` for `xs`,
splitting at midpoint `(lo + hi) / 2` whenever `lo + 1 < hi`. -/
@[expose] def build {σ : ℕ} (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ σ)
    (xs : List (Fin σ)) : WaveletNode σ BitRank :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    let routing := BitRank.ofList (xs.map fun a => decide (mid ≤ a.val))
    let leftXs := xs.filter fun a => decide (a.val < mid)
    let rightXs := xs.filter fun a => decide (mid ≤ a.val)
    .node mid routing
      (build lo mid (by omega) (by omega) leftXs)
      (build mid hi (by omega) hhi rightXs)
  else
    .leaf ⟨lo, Nat.lt_of_lt_of_le hlo hhi⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Structural representation invariant: `t` represents sequence `xs` over alphabet interval
`[lo, hi)` (`lo < hi ≤ σ`). -/
inductive Represents {σ : ℕ} : ℕ → ℕ → List (Fin σ) → WaveletNode σ BitRank → Prop where
  /-- A leaf represents a sequence whose elements all equal `sym`. -/
  | leaf {sym : Fin σ} {xs : List (Fin σ)} (hmem : ∀ a ∈ xs, a = sym) :
      Represents sym.val (sym.val + 1) xs (.leaf sym)
  /-- An internal node splits `[lo, hi)` at `mid` via a valid routing bitmap and represents the
  stably partitioned `< mid` and `≥ mid` subsequences in its left and right children. -/
  | node {lo mid hi : ℕ} {xs : List (Fin σ)} {routing : BitRank}
      {left right : WaveletNode σ BitRank}
      (hvalid : routing.Valid)
      (hbits : routing.bits = xs.map fun a => decide (mid ≤ a.val))
      (hleft : Represents lo mid (xs.filter fun a => decide (a.val < mid)) left)
      (hright : Represents mid hi (xs.filter fun a => decide (mid ≤ a.val)) right) :
      Represents lo hi xs (.node mid routing left right)

/-- Every represented interval is nonempty and within `[0, σ)`. -/
theorem Represents.bounds {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)} {t : WaveletNode σ BitRank}
    (ht : t.Represents lo hi xs) : lo < hi ∧ hi ≤ σ := by
  induction ht with
  | leaf => exact ⟨Nat.lt_succ_self _, by omega⟩
  | node _ _ _ _ ihl ihr => exact ⟨Nat.lt_trans ihl.1 ihr.1, ihr.2⟩

/-- Every element of a represented sequence lies in `[lo, hi)`. -/
theorem Represents.mem_range {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)} {t : WaveletNode σ BitRank}
    (ht : t.Represents lo hi xs) : ∀ a ∈ xs, lo ≤ a.val ∧ a.val < hi := by
  induction ht with
  | leaf hmem =>
    intro a ha
    have heq := hmem a ha
    subst heq
    omega
  | @node lo mid hi xs _ _ _ _ _ hleft hright ihl ihr =>
    have hbl := hleft.bounds
    have hbr := hright.bounds
    intro a ha
    by_cases hlt : a.val < mid
    · have := ihl a (List.mem_filter.mpr ⟨ha, decide_eq_true hlt⟩)
      omega
    · have := ihr a (List.mem_filter.mpr ⟨ha, decide_eq_true (Nat.le_of_not_lt hlt)⟩)
      omega

/-- `WaveletNode.build` produces a node representing `xs` on `[lo, hi)` whenever every element of
`xs` lies in `[lo, hi)`. -/
theorem represents_build {σ : ℕ} (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ σ)
    (xs : List (Fin σ)) (hmem : ∀ a ∈ xs, lo ≤ a.val ∧ a.val < hi) :
    (build lo hi hlo hhi xs).Represents lo hi xs := by
  fun_induction build lo hi hlo hhi xs with
  | case1 lo hi hlo hhi xs h mid routing leftXs rightXs ihl ihr =>
    refine .node (BitRank.valid_ofList _) rfl ?_ ?_
    · refine ihl fun a ha => ?_
      have ⟨hax, halt⟩ := List.mem_filter.mp ha
      exact ⟨(hmem a hax).1, of_decide_eq_true halt⟩
    · refine ihr fun a ha => ?_
      have ⟨hax, hage⟩ := List.mem_filter.mp ha
      exact ⟨of_decide_eq_true hage, (hmem a hax).2⟩
  | case2 lo hi hlo hhi xs h =>
    have hhi_eq : hi = lo + 1 := by omega
    subst hhi_eq
    exact Represents.leaf (sym := ⟨lo, Nat.lt_of_lt_of_le hlo hhi⟩) fun a ha => by
      have := hmem a ha
      exact Fin.ext (by dsimp; omega)

/-- The balanced midpoint construction `WaveletNode.build` has exact height
`Nat.clog 2 (hi - lo)`. -/
theorem height_build {σ : ℕ} (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ σ) (xs : List (Fin σ)) :
    (build lo hi hlo hhi xs).height = Nat.clog 2 (hi - lo) := by
  fun_induction build lo hi hlo hhi xs with
  | case1 lo hi hlo hhi xs h mid routing leftXs rightXs ihl ihr =>
    rw [height_node, ihl, ihr]
    have hd : 1 < hi - lo := by omega
    have hle : mid - lo ≤ hi - mid := by omega
    have hright : hi - mid = (hi - lo + 2 - 1) / 2 := by omega
    rw [Nat.max_eq_right (Nat.clog_mono_right 2 hle), hright,
      Nat.clog_of_one_lt Nat.one_lt_two hd, Nat.add_comm]
  | case2 lo hi hlo hhi xs h =>
    have hd : hi - lo = 1 := by omega
    rw [height_leaf, hd, Nat.clog_one_right]

/-- Any wavelet-tree node representing `[lo, hi)` has exactly `hi - lo - 1` internal nodes. -/
theorem Represents.internalNodes_eq {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)}
    {t : WaveletNode σ BitRank} (ht : t.Represents lo hi xs) :
    t.internalNodes = hi - lo - 1 := by
  induction ht with
  | leaf => simp
  | node _ _ hleft hright ihl ihr =>
    have hbl := hleft.bounds
    have hbr := hright.bounds
    rw [internalNodes_node, ihl, ihr]
    omega

scoped grind_pattern Represents.internalNodes_eq => t.internalNodes, t.Represents lo hi xs

private theorem length_filter_lt_add_ge {σ : ℕ} (xs : List (Fin σ)) (mid : ℕ) :
    (xs.filter fun a => decide (a.val < mid)).length +
      (xs.filter fun a => decide (mid ≤ a.val)).length = xs.length := by
  have hnot : (fun a : Fin σ => decide (a.val < mid)) = fun a => !decide (mid ≤ a.val) := by
    funext a
    by_cases h : mid ≤ a.val <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]
  rw [hnot, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, Nat.add_comm]
  exact (List.length_eq_countP_add_countP (fun a : Fin σ => decide (mid ≤ a.val))).symm

/-- Raw routing bits of a represented node are at most `xs.length * t.height`. -/
theorem Represents.routingBits_le_mul_height {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)}
    {t : WaveletNode σ BitRank} (ht : t.Represents lo hi xs) :
    t.routingBits ≤ xs.length * t.height := by
  induction ht with
  | leaf => simp
  | @node lo mid hi xs routing left right _ hbits _ _ ihl ihr =>
    rw [routingBits_node, height_node]
    have hrt : routing.routingBits = xs.length := by
      simp [BitRank.routingBits, hbits]
    have hsum := length_filter_lt_add_ge xs mid
    have hL : left.routingBits ≤ (xs.filter fun a => decide (a.val < mid)).length *
        max left.height right.height :=
      ihl.trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
    have hR : right.routingBits ≤ (xs.filter fun a => decide (mid ≤ a.val)).length *
        max left.height right.height :=
      ihr.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
    calc routing.routingBits + left.routingBits + right.routingBits
        ≤ xs.length + (xs.filter fun a => decide (a.val < mid)).length *
            max left.height right.height +
          (xs.filter fun a => decide (mid ≤ a.val)).length * max left.height right.height := by
            omega
      _ = xs.length + ((xs.filter fun a => decide (a.val < mid)).length +
            (xs.filter fun a => decide (mid ≤ a.val)).length) * max left.height right.height := by
            rw [Nat.add_mul, Nat.add_assoc]
      _ = xs.length * (1 + max left.height right.height) := by
            rw [hsum, Nat.mul_add, Nat.mul_one]

scoped grind_pattern Represents.routingBits_le_mul_height =>
  t.routingBits, t.Represents lo hi xs

/-- Concrete prefix-table entries equal `routingBits + internalNodes`. -/
theorem Represents.tableEntries_eq {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)}
    {t : WaveletNode σ BitRank} (ht : t.Represents lo hi xs) :
    t.tableEntries = t.routingBits + t.internalNodes := by
  induction ht with
  | leaf => simp
  | node hvalid _ _ _ ihl ihr =>
    rw [tableEntries_node, routingBits_node, internalNodes_node, hvalid.tableEntries_eq, ihl, ihr]
    omega

scoped grind_pattern Represents.tableEntries_eq => t.tableEntries, t.Represents lo hi xs

/-! ### Monadic prefix rank and range quantile on `WaveletNode` -/

/-- Monadic prefix rank of symbol `a` in the first `i` positions, issuing one `askRank` call per
internal node along the root-to-leaf path. -/
@[expose] def rankM {σ : ℕ} {ρ : Type} {m : Type → Type w} [Monad m]
    (askRank : ρ → Bool → ℕ → m ℕ) : WaveletNode σ ρ → Fin σ → ℕ → m ℕ
  | .leaf _, _, i => pure i
  | .node mid routing left right, a, i =>
    if a.val < mid then do
      let i₀ ← askRank routing false i
      left.rankM askRank a i₀
    else do
      let i₁ ← askRank routing true i
      right.rankM askRank a i₁

/-- Monadic zero-based `k`-th order statistic on the half-open slice `[l, r)`, issuing at most
two `askRank` calls (`false` at `l` and `r`) per internal node and subtracting the left-child
count when descending right. -/
@[expose] def quantileM {σ : ℕ} {ρ : Type} {m : Type → Type w} [Monad m]
    (askRank : ρ → Bool → ℕ → m ℕ) : WaveletNode σ ρ → ℕ → ℕ → ℕ → m (Option (Fin σ))
  | .leaf sym, l, r, k =>
    pure (if k < r - l then some sym else none)
  | .node _ routing left right, l, r, k =>
    if k < r - l then do
      let l₀ ← askRank routing false l
      let r₀ ← askRank routing false r
      let leftCount := r₀ - l₀
      if k < leftCount then
        left.quantileM askRank l₀ r₀ k
      else
        right.quantileM askRank (l - l₀) (r - r₀) (k - leftCount)
    else
      pure none

/-- Any monad morphism commutes with `WaveletNode.rankM`. -/
theorem map_rankM {σ : ℕ} {ρ : Type} {m n : Type → Type*} [Monad m] [Monad n]
    {f : {γ : Type} → m γ → n γ} (hf : Cslib.IsMonadHom m n f)
    (askRank : ρ → Bool → ℕ → m ℕ) (t : WaveletNode σ ρ) (a : Fin σ) (i : ℕ) :
    f (t.rankM askRank a i) = t.rankM (fun rt b j => f (askRank rt b j)) a i := by
  induction t generalizing i with
  | leaf _ => exact hf.map_pure i
  | node mid routing left right ihl ihr =>
    simp only [rankM]
    split_ifs
    · rw [hf.map_bind]
      congr 1
      funext j
      exact ihl j
    · rw [hf.map_bind]
      congr 1
      funext j
      exact ihr j

/-- Any monad morphism commutes with `WaveletNode.quantileM`. -/
theorem map_quantileM {σ : ℕ} {ρ : Type} {m n : Type → Type*} [Monad m] [Monad n]
    {f : {γ : Type} → m γ → n γ} (hf : Cslib.IsMonadHom m n f)
    (askRank : ρ → Bool → ℕ → m ℕ) (t : WaveletNode σ ρ) (l r k : ℕ) :
    f (t.quantileM askRank l r k) = t.quantileM (fun rt b j => f (askRank rt b j)) l r k := by
  induction t generalizing l r k with
  | leaf _ => exact hf.map_pure _
  | node mid routing left right ihl ihr =>
    simp only [quantileM]
    split_ifs
    · rw [hf.map_bind]
      congr 1
      funext l₀
      rw [hf.map_bind]
      congr 1
      funext r₀
      split_ifs
      · exact ihl l₀ r₀ k
      · exact ihr (l - l₀) (r - r₀) (k - (r₀ - l₀))
    · exact hf.map_pure none

private theorem routing_beq_false_eq {σ : ℕ} (mid : ℕ) :
    (fun a : Fin σ => (decide (mid ≤ a.val) == false)) = fun a => decide (a.val < mid) := by
  funext a
  by_cases h : mid ≤ a.val <;> simp [h, Nat.not_lt_of_ge, Nat.lt_of_not_ge]

private theorem routing_beq_true_eq {σ : ℕ} (mid : ℕ) :
    (fun a : Fin σ => (decide (mid ≤ a.val) == true)) = fun a => decide (mid ≤ a.val) := by
  funext a
  simp

private theorem rank_le_length_filter {α : Type*} (xs : List α) (p : α → Bool)
    {rt : BitRank} (hrt : rt.Valid) (hbits : rt.bits = xs.map p) (b : Bool) (i : ℕ) :
    rt.rank b i ≤ (xs.filter fun x => p x == b).length := by
  have h := hrt.rank_le_count b i
  rwa [hbits, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at h

/-- Pure `rankM` on a represented node equals `(xs.take i).count a` whenever `a ∈ [lo, hi)` and
`i ≤ xs.length`. -/
theorem Represents.rank_eq {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)} {t : WaveletNode σ BitRank}
    (ht : t.Represents lo hi xs) {a : Fin σ} (ha : lo ≤ a.val ∧ a.val < hi)
    {i : ℕ} (hi_le : i ≤ xs.length) :
    Id.run (t.rankM (fun rt b j => pure (rt.rank b j)) a i) = (xs.take i).count a := by
  induction ht generalizing i with
  | @leaf sym xs hmem =>
    have hasym : a = sym := Fin.ext (by omega)
    subst hasym
    have hall : ∀ x ∈ xs.take i, x = a := fun x hx => hmem x (List.mem_of_mem_take hx)
    have hcount : (xs.take i).count a = (xs.take i).length := by
      rw [List.count_eq_length]
      intro x hx
      exact (hall x hx).symm
    simp only [rankM, Id.run_pure, hcount, List.length_take]
    omega
  | @node lo mid hi xs routing left right hvalid hbits hleft hright ihl ihr =>
    simp only [rankM]
    split_ifs with hlt
    · simp only [pure_bind]
      have hle := rank_le_length_filter xs (fun x => decide (mid ≤ x.val)) hvalid hbits false i
      simp only [routing_beq_false_eq] at hle
      rw [ihl ⟨ha.1, hlt⟩ hle]
      have hfilt := hvalid.filter_take_eq xs (fun x => decide (mid ≤ x.val)) hbits false i
      simp only [routing_beq_false_eq] at hfilt
      simp [← hfilt, List.count_filter, hlt]
    · simp only [pure_bind]
      have hge : mid ≤ a.val := Nat.le_of_not_lt hlt
      have hle := rank_le_length_filter xs (fun x => decide (mid ≤ x.val)) hvalid hbits true i
      simp only [routing_beq_true_eq] at hle
      rw [ihr ⟨hge, ha.2⟩ hle]
      have hfilt := hvalid.filter_take_eq xs (fun x => decide (mid ≤ x.val)) hbits true i
      simp only [routing_beq_true_eq] at hfilt
      simp [← hfilt, List.count_filter, hge]

private theorem mergeSort_filter_lt_eq {σ : ℕ} (s : List (Fin σ)) (mid k : ℕ)
    (hk : k < (s.filter fun a => decide (a.val < mid)).length) :
    (s.filter fun a => decide (a.val < mid)).mergeSort[k]? = s.mergeSort[k]? := by
  set sL := s.filter fun a => decide (a.val < mid)
  have hk' : k < sL.mergeSort.length := by simpa [List.length_mergeSort] using hk
  set y := sL.mergeSort[k]'hk'
  have hsome : sL.mergeSort[k]? = some y := List.getElem?_eq_getElem hk'
  have hosL : sL.IsOrderStatistic (· ≤ ·) k y := List.isOrderStatistic_iff_mergeSort.mpr hsome
  have hymid : y.val < mid := of_decide_eq_true (List.mem_filter.mp hosL.mem).2
  have hos : s.IsOrderStatistic (· ≤ ·) k y :=
    hosL.of_filter (q := fun x : Fin σ => x.val < mid) fun x _ hnot =>
      lt_trans (lt_of_not_ge hnot) hymid
  rw [hsome, List.isOrderStatistic_iff_mergeSort.mp hos]

private theorem mergeSort_filter_ge_eq {σ : ℕ} (s : List (Fin σ)) (mid k : ℕ)
    (hge : (s.filter fun a => decide (a.val < mid)).length ≤ k) (hk : k < s.length) :
    (s.filter fun a => decide (mid ≤ a.val)).mergeSort[k -
        (s.filter fun a => decide (a.val < mid)).length]? =
      s.mergeSort[k]? := by
  set sL := s.filter fun a => decide (a.val < mid)
  set sR := s.filter fun a => decide (mid ≤ a.val)
  have hsum : sL.length + sR.length = s.length := length_filter_lt_add_ge s mid
  have hk' : k - sL.length < sR.mergeSort.length :=
    (List.length_mergeSort (l := sR)).symm ▸ Nat.sub_lt_left_of_lt_add hge (hsum.symm ▸ hk)
  have hsome := List.getElem?_eq_getElem hk'
  have hosR := List.isOrderStatistic_iff_mergeSort.mpr hsome
  have hos := hosR.of_filter_add (q := fun x : Fin σ => mid ≤ x.val) fun x _ hnot =>
    Fin.le_def.mpr (le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hnot))
      (of_decide_eq_true (List.mem_filter.mp hosR.mem).2))
  have hcnt : s.countP (fun x => decide ¬ mid ≤ x.val) = sL.length := by
    simpa only [sL, Nat.not_le] using List.countP_eq_length_filter
  rw [hcnt, Nat.sub_add_cancel hge] at hos
  rw [hsome, List.isOrderStatistic_iff_mergeSort.mp hos]

/-- Pure `quantileM` on a represented node agrees with `((xs.drop l).take (r - l)).mergeSort[k]?`
whenever `r ≤ xs.length`. -/
theorem Represents.quantile_eq {σ : ℕ} {lo hi : ℕ} {xs : List (Fin σ)}
    {t : WaveletNode σ BitRank} (ht : t.Represents lo hi xs) {l r : ℕ}
    (hr : r ≤ xs.length) (k : ℕ) :
    Id.run (t.quantileM (fun rt b j => pure (rt.rank b j)) l r k) =
      ((xs.drop l).take (r - l)).mergeSort[k]? := by
  induction ht generalizing l r k with
  | @leaf sym xs hmem =>
    set s := (xs.drop l).take (r - l)
    have hslen : s.mergeSort.length = r - l := by
      simp only [s, List.length_mergeSort, List.length_take, List.length_drop]
      omega
    simp only [quantileM, Id.run_pure]
    split_ifs with hk
    · have hk' : k < s.mergeSort.length := hslen ▸ hk
      rw [List.getElem?_eq_getElem hk']
      have hmem' : s.mergeSort[k]'hk' ∈ s := (List.mergeSort_perm s _).subset (List.getElem_mem hk')
      exact congrArg some (hmem _ (List.mem_of_mem_drop (List.mem_of_mem_take hmem'))).symm
    · exact (List.getElem?_eq_none (by omega)).symm
  | @node lo mid hi xs routing left right hvalid hbits hleft hright ihl ihr =>
    set s := (xs.drop l).take (r - l)
    have hslen : s.length = r - l := by
      simp only [s, List.length_take, List.length_drop]
      omega
    simp only [quantileM]
    split_ifs with hk
    · simp only [Id.run_bind, Id.run_pure]
      have hfiltL := hvalid.filter_slice_eq xs (fun a => decide (mid ≤ a.val)) hbits false l r
      have hcntL := hvalid.countP_slice_eq xs (fun a => decide (mid ≤ a.val)) hbits false l r
      simp only [routing_beq_false_eq] at hfiltL hcntL
      have hleftLen : (s.filter fun a => decide (a.val < mid)).length =
          routing.rank false r - routing.rank false l := by
        rwa [← List.countP_eq_length_filter]
      split_ifs with hkl
      · have hrL := rank_le_length_filter xs (fun a => decide (mid ≤ a.val)) hvalid hbits false r
        simp only [routing_beq_false_eq] at hrL
        rw [ihl hrL k, ← hfiltL, mergeSort_filter_lt_eq s mid k (by omega)]
      · have htrue (j : ℕ) (hj : j ≤ xs.length) :
            j - routing.rank false j = routing.rank true j := by
          have := hvalid.rank_false_add_rank_true j
          rw [hbits, List.length_map, Nat.min_eq_left hj] at this
          omega
        have hrR := rank_le_length_filter xs (fun a => decide (mid ≤ a.val)) hvalid hbits true r
        simp only [routing_beq_true_eq] at hrR
        have hfiltR := hvalid.filter_slice_eq xs (fun a => decide (mid ≤ a.val)) hbits true l r
        simp only [routing_beq_true_eq] at hfiltR
        rw [htrue l (by omega), htrue r hr, ihr hrR, ← hfiltR, ← hleftLen,
          mergeSort_filter_ge_eq s mid k (by omega) (by omega)]
    · simp only [Id.run_pure]
      rw [List.getElem?_eq_none]
      rw [List.length_mergeSort, hslen]
      omega

end WaveletNode

/-! ## Static balanced wavelet tree and top-level queries -/

/-- A static balanced wavelet tree over alphabet `Fin σ` (`σ ≥ 1`), storing the indexed sequence
length and the root `WaveletNode σ BitRank`. -/
structure WaveletTree (σ : ℕ) where
  /-- Length of the indexed sequence. -/
  length : ℕ
  /-- Root node covering the full alphabet `[0, σ)`. -/
  root : WaveletNode σ BitRank
  deriving DecidableEq, Repr

namespace WaveletTree

/-- Build a static balanced wavelet tree over `Fin σ` (`0 < σ`) for sequence `xs`. -/
@[expose] def build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) : WaveletTree σ :=
  { length := xs.length, root := WaveletNode.build 0 σ hσ le_rfl xs }

/-- Height of the wavelet tree. -/
@[expose] def height {σ : ℕ} (t : WaveletTree σ) : ℕ := t.root.height

/-- Number of internal nodes in the wavelet tree. -/
@[expose] def internalNodes {σ : ℕ} (t : WaveletTree σ) : ℕ := t.root.internalNodes

/-- Total raw routing bits stored across all internal nodes of `t`. -/
@[expose] def routingBits {σ : ℕ} (t : WaveletTree σ) : ℕ := t.root.routingBits

/-- Total concrete prefix-count table entries stored across all internal nodes of `t`. -/
@[expose] def tableEntries {σ : ℕ} (t : WaveletTree σ) : ℕ := t.root.tableEntries

/-- Top-level representation invariant: `t` stores `xs.length` and its root represents `xs` over
the full alphabet `[0, σ)`. -/
@[expose] def Represents {σ : ℕ} (xs : List (Fin σ)) (t : WaveletTree σ) : Prop :=
  t.length = xs.length ∧ t.root.Represents 0 σ xs

/-- The stored length of `build hσ xs` is `xs.length`. -/
@[simp, scoped grind =]
theorem length_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).length = xs.length := rfl

/-- `WaveletTree.build hσ xs` represents `xs`. -/
theorem represents_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).Represents xs :=
  ⟨rfl, WaveletNode.represents_build 0 σ hσ le_rfl xs fun a _ => ⟨Nat.zero_le _, a.isLt⟩⟩

/-- A balanced wavelet tree over `Fin σ` has exact height `Nat.clog 2 σ`. -/
theorem height_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).height = Nat.clog 2 σ := by
  simpa [build, height] using WaveletNode.height_build 0 σ hσ le_rfl xs

/-- A balanced wavelet tree over `Fin σ` has `σ - 1` internal nodes. -/
theorem internalNodes_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).internalNodes = σ - 1 := by
  simpa [internalNodes] using (represents_build hσ xs).2.internalNodes_eq

/-- Raw routing bits of `build hσ xs` are at most `xs.length * Nat.clog 2 σ`. -/
theorem routingBits_build_le {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).routingBits ≤ xs.length * Nat.clog 2 σ := by
  rw [← height_build hσ xs]
  exact (represents_build hσ xs).2.routingBits_le_mul_height

/-- Concrete prefix-table entries of `build hσ xs` equal `routingBits + (σ - 1)`. -/
theorem tableEntries_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).tableEntries = (build hσ xs).routingBits + (σ - 1) := by
  rw [tableEntries, (represents_build hσ xs).2.tableEntries_eq,
    (represents_build hσ xs).2.internalNodes_eq]
  simp [routingBits]

/-- Concrete prefix-table entries of `build hσ xs` are at most
`xs.length * Nat.clog 2 σ + (σ - 1)`. -/
theorem tableEntries_build_le {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) :
    (build hσ xs).tableEntries ≤ xs.length * Nat.clog 2 σ + (σ - 1) := by
  rw [tableEntries_build hσ xs]
  exact Nat.add_le_add_right (routingBits_build_le hσ xs) _

/-- Prefix rank of symbol `a` in the first `i` positions of `t`, clamping `i` to `t.length`. -/
@[expose] def rank {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (i : ℕ) : ℕ :=
  Id.run (t.root.rankM (fun rt b j => pure (rt.rank b j)) a (min i t.length))

/-- Frequency of symbol `a` in the half-open slice `[l, r)`, computed as
`t.rank a r - t.rank a l`. -/
@[expose] def rangeFreq {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (l r : ℕ) : ℕ :=
  t.rank a r - t.rank a l

/-- Zero-based `k`-th smallest symbol in the half-open slice `[l, r)`, clamping `l` and `r` to
`t.length`. -/
@[expose] def quantile {σ : ℕ} (t : WaveletTree σ) (l r k : ℕ) : Option (Fin σ) :=
  Id.run (t.root.quantileM (fun rt b j => pure (rt.rank b j))
    (min l t.length) (min r t.length) k)

/-- Prefix rank on a represented wavelet tree equals `(xs.take i).count a` for every `i : ℕ`. -/
theorem Represents.rank_eq {σ : ℕ} {xs : List (Fin σ)} {t : WaveletTree σ}
    (ht : t.Represents xs) (a : Fin σ) (i : ℕ) :
    t.rank a i = (xs.take i).count a := by
  rw [rank, ht.1, ht.2.rank_eq ⟨Nat.zero_le _, a.isLt⟩ (Nat.min_le_right _ _)]
  rcases le_total i xs.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_length]

/-- Exact prefix rank on `WaveletTree.build hσ xs`, holding for all `i : ℕ` including
`i = xs.length` and clamped `i > xs.length`. -/
theorem rank_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) (a : Fin σ) (i : ℕ) :
    (build hσ xs).rank a i = (xs.take i).count a :=
  (represents_build hσ xs).rank_eq a i

/-- Range frequency on a represented wavelet tree equals `((xs.drop l).take (r - l)).count a` for
all `l r : ℕ`. -/
theorem Represents.rangeFreq_eq {σ : ℕ} {xs : List (Fin σ)} {t : WaveletTree σ}
    (ht : t.Represents xs) (a : Fin σ) (l r : ℕ) :
    t.rangeFreq a l r = ((xs.drop l).take (r - l)).count a := by
  rw [rangeFreq, ht.rank_eq a r, ht.rank_eq a l]
  rcases le_or_gt l r with hlr | hrl
  · have hsplit : xs.take r = xs.take l ++ (xs.drop l).take (r - l) := by
      conv_lhs => rw [← List.take_append_drop l (xs.take r)]
      rw [List.take_take, Nat.min_eq_left hlr, List.take_drop, Nat.add_sub_of_le hlr]
    rw [hsplit, List.count_append]
    omega
  · have hsub : List.Sublist (xs.take r) (xs.take l) := by
      rw [show xs.take r = (xs.take l).take r by rw [List.take_take, Nat.min_eq_left hrl.le]]
      exact List.take_sublist r (xs.take l)
    have hle := hsub.count_le a
    rw [Nat.sub_eq_zero_of_le hrl.le, Nat.sub_eq_zero_of_le hle]
    simp

/-- Exact half-open `[l, r)` range frequency on `WaveletTree.build hσ xs`. -/
theorem rangeFreq_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) (a : Fin σ) (l r : ℕ) :
    (build hσ xs).rangeFreq a l r = ((xs.drop l).take (r - l)).count a :=
  (represents_build hσ xs).rangeFreq_eq a l r

/-- Range quantile on a represented wavelet tree matches `((xs.drop l).take (r - l)).mergeSort[k]?`
for all `l r k : ℕ`. -/
theorem Represents.quantile_eq {σ : ℕ} {xs : List (Fin σ)} {t : WaveletTree σ}
    (ht : t.Represents xs) (l r k : ℕ) :
    t.quantile l r k = ((xs.drop l).take (r - l)).mergeSort[k]? := by
  rw [quantile, ht.1, ht.2.quantile_eq (Nat.min_le_right _ _) k,
    Cslib.ForMathlib.List.slice_clamp_eq]

/-- Exact zero-based half-open `[l, r)` range quantile on `WaveletTree.build hσ xs`, matching
`((xs.drop l).take (r - l)).mergeSort[k]?` for all `l r k : ℕ`. -/
theorem quantile_build {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ)) (l r k : ℕ) :
    (build hσ xs).quantile l r k = ((xs.drop l).take (r - l)).mergeSort[k]? :=
  (represents_build hσ xs).quantile_eq l r k

/-- For `r ≤ xs.length`, `quantile l r k` returns `none` iff `r - l ≤ k` (including empty and
inverted ranges `r ≤ l`). -/
theorem quantile_build_eq_none_iff {σ : ℕ} (hσ : 0 < σ) (xs : List (Fin σ))
    {l r : ℕ} (hr : r ≤ xs.length) (k : ℕ) :
    (build hσ xs).quantile l r k = none ↔ r - l ≤ k := by
  rw [quantile_build hσ xs l r k, List.getElem?_eq_none_iff, List.length_mergeSort,
    List.length_take, List.length_drop]
  omega

/-! ## Structural `FreeM` bit-rank query complexity -/

/-- Query signature for single-node bit-rank oracle calls on routing payload `ρ`. -/
inductive BitRankQuery (ρ : Type) : Type → Type where
  /-- Ask the prefix rank of bit `b` at position `i` on node payload `node`. -/
  | rank (node : ρ) (b : Bool) (i : ℕ) : BitRankQuery ρ ℕ

/-- Lift a single bit-rank query into `Cslib.FreeM`. -/
abbrev BitRankQuery.ask {ρ : Type} (node : ρ) (b : Bool) (i : ℕ) :
    Cslib.FreeM (BitRankQuery ρ) ℕ :=
  Cslib.FreeM.lift (.rank node b i)

/-- Concrete oracle answering `BitRankQuery BitRank` via `BitRank.rank`. -/
@[expose] def BitRankQuery.tableOracle : {ι : Type} → BitRankQuery BitRank ι → ι
  | _, .rank rt b i => rt.rank b i

/-- Structural `FreeM` program for prefix rank, issuing one `BitRankQuery` per internal node
visited. -/
@[expose] def rankQ {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (i : ℕ) :
    Cslib.FreeM (BitRankQuery BitRank) ℕ :=
  t.root.rankM BitRankQuery.ask a (min i t.length)

/-- Structural `FreeM` program for half-open range frequency `rank a r - rank a l`. -/
@[expose] def rangeFreqQ {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (l r : ℕ) :
    Cslib.FreeM (BitRankQuery BitRank) ℕ := do
  let cr ← t.rankQ a r
  let cl ← t.rankQ a l
  pure (cr - cl)

/-- Structural `FreeM` program for half-open `[l, r)` range quantile, issuing at most two
`BitRankQuery` calls per internal node visited. -/
@[expose] def quantileQ {σ : ℕ} (t : WaveletTree σ) (l r k : ℕ) :
    Cslib.FreeM (BitRankQuery BitRank) (Option (Fin σ)) :=
  t.root.quantileM BitRankQuery.ask (min l t.length) (min r t.length) k

/-- Input record for `quantileQ_upperBound`, bundling a sequence and range-quantile query
parameters. -/
structure QuantileQuery (σ : ℕ) where
  /-- Sequence indexed by the wavelet tree. -/
  xs : List (Fin σ)
  /-- Inclusive left slice endpoint. -/
  l : ℕ
  /-- Exclusive right slice endpoint. -/
  r : ℕ
  /-- Zero-based order-statistic rank within `[l, r)`. -/
  k : ℕ
  deriving DecidableEq, Repr

/-- Under `BitRankQuery.tableOracle`, `rankQ` evaluates to `WaveletTree.rank`. -/
@[simp, scoped grind =]
theorem eval_rankQ {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (i : ℕ) :
    (t.rankQ a i).eval BitRankQuery.tableOracle = t.rank a i := by
  have h := WaveletNode.map_rankM (Cslib.FreeM.isMonadHom_pure_eval BitRankQuery.tableOracle)
    BitRankQuery.ask t.root a (min i t.length)
  simpa [rankQ, rank, BitRankQuery.ask, BitRankQuery.tableOracle] using Id.ext_iff.mp h

/-- Under `BitRankQuery.tableOracle`, `rangeFreqQ` evaluates to `WaveletTree.rangeFreq`. -/
@[simp, scoped grind =]
theorem eval_rangeFreqQ {σ : ℕ} (t : WaveletTree σ) (a : Fin σ) (l r : ℕ) :
    (t.rangeFreqQ a l r).eval BitRankQuery.tableOracle = t.rangeFreq a l r := by
  simp [rangeFreqQ, rangeFreq]

/-- Under `BitRankQuery.tableOracle`, `quantileQ` evaluates to `WaveletTree.quantile`. -/
@[simp, scoped grind =]
theorem eval_quantileQ {σ : ℕ} (t : WaveletTree σ) (l r k : ℕ) :
    (t.quantileQ l r k).eval BitRankQuery.tableOracle = t.quantile l r k := by
  have h := WaveletNode.map_quantileM (Cslib.FreeM.isMonadHom_pure_eval BitRankQuery.tableOracle)
    BitRankQuery.ask t.root (min l t.length) (min r t.length) k
  simpa [quantileQ, quantile, BitRankQuery.ask, BitRankQuery.tableOracle] using Id.ext_iff.mp h

private theorem countQueries_rankM_le {σ : ℕ} {ρ : Type}
    (oracle : {ι : Type} → BitRankQuery ρ ι → ι) (t : WaveletNode σ ρ) (a : Fin σ) (i : ℕ) :
    (t.rankM BitRankQuery.ask a i).countQueries oracle ≤ t.height := by
  induction t generalizing i with
  | leaf _ => simp [WaveletNode.rankM]
  | node mid routing left right ihl ihr =>
    simp only [WaveletNode.rankM, WaveletNode.height_node]
    split_ifs
    · simp only [BitRankQuery.ask, Cslib.FreeM.countQueries_liftBind]
      have := ihl (oracle (.rank routing false i))
      omega
    · simp only [BitRankQuery.ask, Cslib.FreeM.countQueries_liftBind]
      have := ihr (oracle (.rank routing true i))
      omega

private theorem countQueries_quantileM_le {σ : ℕ} {ρ : Type}
    (oracle : {ι : Type} → BitRankQuery ρ ι → ι) (t : WaveletNode σ ρ) (l r k : ℕ) :
    (t.quantileM BitRankQuery.ask l r k).countQueries oracle ≤ 2 * t.height := by
  induction t generalizing l r k with
  | leaf _ => simp [WaveletNode.quantileM]
  | node mid routing left right ihl ihr =>
    simp only [WaveletNode.quantileM, WaveletNode.height_node]
    split_ifs
    · simp only [BitRankQuery.ask, Cslib.FreeM.countQueries_liftBind]
      split_ifs
      · have := ihl (oracle (.rank routing false l)) (oracle (.rank routing false r)) k
        omega
      · have := ihr (l - oracle (.rank routing false l)) (r - oracle (.rank routing false r))
          (k - (oracle (.rank routing false r) - oracle (.rank routing false l)))
        omega
    · simp

/-- `rankQ` issues at most `t.height` bit-rank queries under any oracle. -/
theorem countQueries_rankQ_le {σ : ℕ} (oracle : {ι : Type} → BitRankQuery BitRank ι → ι)
    (t : WaveletTree σ) (a : Fin σ) (i : ℕ) :
    (t.rankQ a i).countQueries oracle ≤ t.height :=
  countQueries_rankM_le oracle t.root a (min i t.length)

/-- On a balanced wavelet tree over `Fin σ`, `rankQ` issues at most `Nat.clog 2 σ` bit-rank
queries under any oracle. -/
theorem countQueries_rankQ_build_le {σ : ℕ} (oracle : {ι : Type} → BitRankQuery BitRank ι → ι)
    (hσ : 0 < σ) (xs : List (Fin σ)) (a : Fin σ) (i : ℕ) :
    ((build hσ xs).rankQ a i).countQueries oracle ≤ Nat.clog 2 σ := by
  rw [← height_build hσ xs]
  exact countQueries_rankQ_le oracle (build hσ xs) a i

/-- On a balanced wavelet tree over `Fin σ`, `rangeFreqQ` issues at most `2 * Nat.clog 2 σ`
bit-rank queries under any oracle. -/
theorem countQueries_rangeFreqQ_build_le {σ : ℕ}
    (oracle : {ι : Type} → BitRankQuery BitRank ι → ι)
    (hσ : 0 < σ) (xs : List (Fin σ)) (a : Fin σ) (l r : ℕ) :
    ((build hσ xs).rangeFreqQ a l r).countQueries oracle ≤ 2 * Nat.clog 2 σ := by
  simp only [rangeFreqQ, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, Nat.add_zero]
  have hr := countQueries_rankQ_build_le oracle hσ xs a r
  have hl := countQueries_rankQ_build_le oracle hσ xs a l
  omega

/-- `quantileQ` issues at most `2 * t.height` bit-rank queries under any oracle. -/
theorem countQueries_quantileQ_le {σ : ℕ} (oracle : {ι : Type} → BitRankQuery BitRank ι → ι)
    (t : WaveletTree σ) (l r k : ℕ) :
    (t.quantileQ l r k).countQueries oracle ≤ 2 * t.height :=
  countQueries_quantileM_le oracle t.root (min l t.length) (min r t.length) k

/-- On a balanced wavelet tree over `Fin σ`, `quantileQ` issues at most `2 * Nat.clog 2 σ`
bit-rank queries under any oracle. -/
theorem countQueries_quantileQ_build_le {σ : ℕ}
    (oracle : {ι : Type} → BitRankQuery BitRank ι → ι)
    (hσ : 0 < σ) (xs : List (Fin σ)) (l r k : ℕ) :
    ((build hσ xs).quantileQ l r k).countQueries oracle ≤ 2 * Nat.clog 2 σ := by
  rw [← height_build hσ xs]
  exact countQueries_quantileQ_le oracle (build hσ xs) l r k

/-- Query-complexity `UpperBound` for balanced wavelet-tree range quantiles over alphabet `Fin σ`:
every query issues at most `2 * Nat.clog 2 σ` bit-rank oracle calls. -/
theorem quantileQ_upperBound {σ : ℕ} (hσ : 0 < σ) :
    Cslib.Query.UpperBound
      (fun q : QuantileQuery σ => (build hσ q.xs).quantileQ q.l q.r q.k)
      (fun _ => σ) (fun s => 2 * Nat.clog 2 s) :=
  Cslib.Query.UpperBound.of_pointwise
    (fun _ _ h => Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 h))
    (fun oracle q => countQueries_quantileQ_build_le oracle hσ q.xs q.l q.r q.k)

end WaveletTree

end Cslib.DataStructure
