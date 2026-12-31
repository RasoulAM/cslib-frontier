/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.InfluenceBasic
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.ThresholdDerivative
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Hypercube boundary edges and canonical influence examples

This module formalizes the geometric boundary-edge interpretations of coordinate influence and
total influence on the Hamming cube graph, together with the canonical worked influence and
total-influence examples from [O'Donnell, §§2.2–2.3][ODonnell2014]:

* **Hypercube graph & boundary edges** ([O'Donnell, Facts 2.14 and 2.29][ODonnell2014]):
  `BitString.hypercubeGraph ι` is the `SimpleGraph` on `ι → Bool` whose edges connect strings at
  Hamming distance `1`. Partitioning its undirected edges by coordinate direction `i`
  (`BitString.dimEdges i`, cardinality `2 ^ (|ι| - 1)`) gives:
  * `BitString.influence_signVal_eq_card_dimBoundaryEdges_div`: `Inf_i[f]` equals the fraction of
    dimension-`i` edges that are boundary edges (`f(x) ≠ f(y)`).
  * `BitString.card_boundaryEdges_div_eq_totalInfluence_div`: the fraction of all Hamming-cube
    edges that are boundary edges equals `I[f] / |ι|`.
* **Canonical influence and total-influence examples**
  ([O'Donnell, Examples 2.15 and 2.30][ODonnell2014]):
  * Constants and sign negation live in `InfluenceBasic` (`BitString.influence_const`,
    `BitString.totalInfluence_const`, `BitString.influence_neg`, `BitString.totalInfluence_neg`),
    pairing with `influence_chi` / `totalInfluence_chi` for dictators, negated dictators, parities,
    and negated parities.
  * General threshold functions (`BitString.influence_signVal_threshold`,
    `BitString.totalInfluence_signVal_threshold`), specializing to `OR_n = threshold n 1`
    (`BitString.influence_signVal_threshold_one`, `BitString.totalInfluence_signVal_threshold_one`),
    `AND_n = threshold n n` (`BitString.influence_signVal_threshold_self`,
    `BitString.totalInfluence_signVal_threshold_self`), odd majority `Maj_{2m+1}`
    (`BitString.influence_signVal_majority_odd`), and `Maj_3`
    (`BitString.influence_signVal_majority_three`).
  * Range and extremizer characterizations (`BitString.totalInfluence_signVal_le_card`,
    `BitString.totalInfluence_signVal_eq_zero_iff`,
    `BitString.totalInfluence_signVal_eq_card_iff`): `0 ≤ I[f] ≤ |ι|`, attained at `0` iff `f` is
    constant and at `|ι|` iff `signVal ∘ f = ±χ_univ`.

## Main definitions

* `Cslib.BitString.hypercubeGraph`: the Hamming cube `SimpleGraph` on `ι → Bool`.
* `Cslib.BitString.dimEdges`: undirected dimension-`i` edges in `Sym2 (ι → Bool)`.
* `Cslib.BitString.isBoundaryEdge`: Boolean predicate testing whether an edge crosses `f`.
* `Cslib.BitString.dimBoundaryEdges`, `Cslib.BitString.boundaryEdges`: dimension-`i` and total
  boundary edge sets of `f`.

## Main results

* `Cslib.BitString.influence_signVal_eq_card_dimBoundaryEdges_div`: Fact 2.14.
* `Cslib.BitString.card_boundaryEdges_div_eq_totalInfluence_div`: Fact 2.29.
* `Cslib.BitString.influence_signVal_threshold`, `Cslib.BitString.influence_signVal_threshold_one`,
  `Cslib.BitString.influence_signVal_threshold_self`,
  `Cslib.BitString.influence_signVal_majority_odd`,
  `Cslib.BitString.influence_signVal_majority_three`: Example 2.15 (paired with `InfluenceBasic`).
* `Cslib.BitString.totalInfluence_signVal_threshold`,
  `Cslib.BitString.totalInfluence_signVal_threshold_one`,
  `Cslib.BitString.totalInfluence_signVal_threshold_self`,
  `Cslib.BitString.totalInfluence_signVal_le_card`,
  `Cslib.BitString.totalInfluence_signVal_eq_zero_iff`,
  `Cslib.BitString.totalInfluence_signVal_eq_card_iff`: Example 2.30 (paired with `InfluenceBasic`).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.2, Fact 2.14 and Example 2.15,
  pp. 46–47; §2.3, Fact 2.29 and Example 2.30, p. 50.
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section HypercubeBoundary

/-- Boolean test for whether an undirected pair `e = {x, y}` is a boundary edge for `f`
(`f x ≠ f y`). -/
@[expose] def isBoundaryEdge {ι : Type*} (f : (ι → Bool) → Bool) (e : Sym2 (ι → Bool)) : Bool :=
  Sym2.lift ⟨fun x y => f x != f y, fun _ _ => bne_comm⟩ e

/-- An unordered pair `s(x, y)` is a boundary edge for `f` iff `f x ≠ f y`. -/
@[simp] theorem isBoundaryEdge_mk {ι : Type*} (f : (ι → Bool) → Bool) (x y : ι → Bool) :
    isBoundaryEdge f s(x, y) = true ↔ f x ≠ f y := by
  simp [isBoundaryEdge]

/-- **The Hamming cube graph** on `ι → Bool`: two bit strings are adjacent iff they differ in
exactly one coordinate (`hammingDist x y = 1`). -/
@[expose] def hypercubeGraph (ι : Type*) [Fintype ι] : SimpleGraph (ι → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

instance {ι : Type*} [Fintype ι] : DecidableRel (hypercubeGraph ι).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two strings are adjacent in `hypercubeGraph ι` iff one is obtained from the other by flipping a
single coordinate. -/
theorem hypercubeGraph_adj_iff (x y : ι → Bool) :
    (hypercubeGraph ι).Adj x y ↔ ∃ i : ι, y = update x i (!x i) := by
  change hammingDist x y = 1 ↔ ∃ i : ι, y = update x i (!x i)
  rw [hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← flipOn_filter_ne x y, hi, flipOn_singleton]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-- Undirected dimension-`i` edges of the Hamming cube: unordered pairs `{x, x^{⊕i}}`. -/
@[expose] def dimEdges (i : ι) : Finset (Sym2 (ι → Bool)) :=
  univ.image fun x : ι → Bool => s(x, update x i (!x i))

/-- Undirected dimension-`i` boundary edges of `f` in the Hamming cube. -/
@[expose] def dimBoundaryEdges (f : (ι → Bool) → Bool) (i : ι) : Finset (Sym2 (ι → Bool)) :=
  (dimEdges i).filter fun e => isBoundaryEdge f e = true

/-- All undirected boundary edges of `f` in the Hamming cube. -/
@[expose] def boundaryEdges (f : (ι → Bool) → Bool) : Finset (Sym2 (ι → Bool)) :=
  (hypercubeGraph ι).edgeFinset.filter fun e => isBoundaryEdge f e = true

omit [Fintype ι] in
private theorem eq_or_eq_update_of_sym2_eq {i : ι} {x y : ι → Bool}
    (h : s(x, update x i (!x i)) = s(y, update y i (!y i))) :
    x = y ∨ x = update y i (!y i) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem card_fiber_dimEdge (i : ι) (x : ι → Bool) :
    #{y : ι → Bool | s(y, update y i (!y i)) = s(x, update x i (!x i))} = 2 := by
  have hset : (univ.filter fun y : ι → Bool =>
      s(y, update y i (!y i)) = s(x, update x i (!x i))) = {x, update x i (!x i)} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨eq_or_eq_update_of_sym2_eq, ?_⟩
    rintro (rfl | rfl)
    · rfl
    · simp [update_idem, Sym2.eq_swap]
  rw [hset, card_pair]
  intro hEq
  have := congrFun hEq i
  simp at this

/-- Every dimension-`i` edge has two endpoints, so `2 * #(dimEdges i) = 2 ^ |ι|`. -/
theorem two_mul_card_dimEdges (i : ι) :
    2 * #(dimEdges i) = Fintype.card (ι → Bool) := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (ι → Bool))) (t := dimEdges i)
    (f := fun x : ι → Bool => s(x, update x i (!x i)))
    (fun x _ => mem_image_of_mem _ (mem_univ x))
  have hsum : ∑ e ∈ dimEdges i, #{y ∈ univ | s(y, update y i (!y i)) = e} =
      ∑ _e ∈ dimEdges i, 2 := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    exact card_fiber_dimEdge i x
  rw [← card_univ, h, hsum, sum_const, smul_eq_mul, mul_comm]

/-- There are `2 ^ (|ι| - 1)` undirected dimension-`i` edges in the Hamming cube. -/
theorem card_dimEdges (i : ι) : #(dimEdges i) = 2 ^ (Fintype.card ι - 1) := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have h2 := two_mul_card_dimEdges i
  rw [Fintype.card_fun, Fintype.card_bool] at h2
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  omega

/-- Twice the number of dimension-`i` boundary edges equals the number of inputs where `i` is
pivotal. -/
theorem two_mul_card_dimBoundaryEdges (f : (ι → Bool) → Bool) (i : ι) :
    2 * #(dimBoundaryEdges f i) = #{x : ι → Bool | f x ≠ f (update x i (!x i))} := by
  let P : Finset (ι → Bool) := univ.filter fun x => f x ≠ f (update x i (!x i))
  have hmaps : ∀ x ∈ P, s(x, update x i (!x i)) ∈ dimBoundaryEdges f i := fun x hx =>
    mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x),
      (isBoundaryEdge_mk f x (update x i (!x i))).2 (mem_filter.1 hx).2⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := P) (t := dimBoundaryEdges f i)
    (f := fun x : ι → Bool => s(x, update x i (!x i))) hmaps
  have hsum : ∑ e ∈ dimBoundaryEdges f i, #{y ∈ P | s(y, update y i (!y i)) = e} =
      ∑ _e ∈ dimBoundaryEdges f i, 2 := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨heDim, hbd⟩ := mem_filter.1 he
    obtain ⟨x, _, rfl⟩ := mem_image.1 heDim
    have hfx : f x ≠ f (update x i (!x i)) := (isBoundaryEdge_mk f _ _).1 hbd
    have hsub : P.filter (fun y => s(y, update y i (!y i)) = s(x, update x i (!x i))) =
        univ.filter (fun y => s(y, update y i (!y i)) = s(x, update x i (!x i))) := by
      ext y
      simp only [P, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hy
      rcases eq_or_eq_update_of_sym2_eq hy with rfl | rfl
      · exact hfx
      · simpa [update_idem] using hfx.symm
    rw [hsub, card_fiber_dimEdge i x]
  rw [h, hsum, sum_const, smul_eq_mul, mul_comm]

/-- Distinct coordinate dimensions have disjoint edge sets in the Hamming cube. -/
theorem pairwiseDisjoint_dimEdges :
    Set.PairwiseDisjoint (Set.univ : Set ι) (dimEdges (ι := ι)) := by
  intro i _ j _ hij
  change Disjoint (dimEdges i) (dimEdges j)
  rw [Finset.disjoint_left]
  intro e hi hj
  obtain ⟨x, _, rfl⟩ := mem_image.1 hi
  obtain ⟨y, _, hy⟩ := mem_image.1 hj
  rcases Sym2.eq_iff.1 hy with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · have := congrFun h2 i
    simp [update_of_ne hij] at this
  · have h1 := congrFun h2 i
    simp [update_of_ne hij] at h1

/-- The edge set of `hypercubeGraph ι` is the disjoint union of the dimension-`i` edge sets. -/
theorem edgeFinset_hypercubeGraph :
    (hypercubeGraph ι).edgeFinset = univ.biUnion dimEdges := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hypercubeGraph_adj_iff,
      mem_biUnion, mem_univ, true_and, dimEdges, mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, x, rfl⟩
    · rintro ⟨i, z, hz⟩
      rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, rfl⟩
      · exact ⟨i, by simp [update_idem]⟩

/-- The boundary edge set of `f` is the disjoint union of its dimension-`i` boundary edges. -/
theorem boundaryEdges_eq_biUnion (f : (ι → Bool) → Bool) :
    boundaryEdges f = univ.biUnion (dimBoundaryEdges f) := by
  simp only [boundaryEdges, edgeFinset_hypercubeGraph, filter_biUnion]
  rfl

/-- The Hamming cube on `n` coordinates has `n * 2 ^ (n - 1)` undirected edges. -/
theorem card_edgeFinset_hypercubeGraph :
    #((hypercubeGraph ι).edgeFinset) = Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  rw [edgeFinset_hypercubeGraph, card_biUnion (fun i _ j _ hij =>
    pairwiseDisjoint_dimEdges (Set.mem_univ i) (Set.mem_univ j) hij)]
  simp only [card_dimEdges, sum_const, card_univ, smul_eq_mul]

/-- **Fact 2.14 (influence as boundary-edge fraction)** [O'Donnell, Fact 2.14][ODonnell2014]:
for `f : (ι → Bool) → Bool`, `Inf_i[f]` equals the fraction of dimension-`i` edges of the Hamming
cube that are boundary edges for `f`. -/
theorem influence_signVal_eq_card_dimBoundaryEdges_div (f : (ι → Bool) → Bool) (i : ι) :
    influence i (fun x => signVal (f x)) =
      (#(dimBoundaryEdges f i) : ℝ) / #(dimEdges i) := by
  rw [influence_signVal, Fintype.expect_eq_sum_div_card]
  have hnum : (∑ x : ι → Bool, if f (update x i (!x i)) = f x then (0 : ℝ) else 1) =
      (#{x : ι → Bool | f x ≠ f (update x i (!x i))} : ℝ) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = f (update x i (!x i)) <;> simp [h, eq_comm]
  have hbd : (2 : ℝ) * #(dimBoundaryEdges f i) =
      (#{x : ι → Bool | f x ≠ f (update x i (!x i))} : ℝ) := by
    exact_mod_cast two_mul_card_dimBoundaryEdges f i
  have hdim : (2 : ℝ) * #(dimEdges i) = (Fintype.card (ι → Bool) : ℝ) := by
    exact_mod_cast two_mul_card_dimEdges i
  have hdim_pos : (0 : ℝ) < #(dimEdges i) := by
    rw [card_dimEdges]; positivity
  rw [hnum, ← hbd, ← hdim]
  field_simp

/-- **Fact 2.29 (total influence as boundary-edge fraction)** [O'Donnell, Fact 2.29][ODonnell2014]:
the fraction of all edges in the Hamming cube that are boundary edges for `f` equals `I[f] / |ι|`.
-/
theorem card_boundaryEdges_div_eq_totalInfluence_div (f : (ι → Bool) → Bool) :
    (#(boundaryEdges f) : ℝ) / #((hypercubeGraph ι).edgeFinset) =
      totalInfluence (fun x => signVal (f x)) / Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [card_edgeFinset_hypercubeGraph]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) (dimBoundaryEdges f) := fun i hi j hj hij =>
    (pairwiseDisjoint_dimEdges hi hj hij).mono (filter_subset _ _) (filter_subset _ _)
  have hcard : #(boundaryEdges f) = ∑ i : ι, #(dimBoundaryEdges f i) := by
    rw [boundaryEdges_eq_biUnion, card_biUnion (fun i _ j _ hij =>
      hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
  have hcard_cast : (#(boundaryEdges f) : ℝ) = ∑ i : ι, (#(dimBoundaryEdges f i) : ℝ) := by
    exact_mod_cast hcard
  have htot : totalInfluence (fun x => signVal (f x)) =
      (∑ i : ι, (#(dimBoundaryEdges f i) : ℝ)) / (2 ^ (Fintype.card ι - 1) : ℝ) := by
    rw [totalInfluence, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [influence_signVal_eq_card_dimBoundaryEdges_div, card_dimEdges]
    push_cast
    rfl
  rw [hcard_cast, card_edgeFinset_hypercubeGraph, htot]
  push_cast
  have hpos1 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - 1) := by positivity
  field_simp

end HypercubeBoundary

section CanonicalExamples

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coordinate influence of any threshold function `Th^n_j`**: for `1 ≤ j` and `i : Fin n`,
`Inf_i[Th^n_j] = C(n - 1, j - 1) / 2 ^ (n - 1)`. -/
theorem influence_signVal_threshold {n j : ℕ} (hj1 : 1 ≤ j) (i : Fin n) :
    influence i (fun x => signVal (threshold n j x)) =
      ((n - 1).choose (j - 1) : ℝ) / 2 ^ (n - 1) := by
  rw [influence_eq_fourierCoeff_singleton_of_monotone (monotone_threshold j),
    fourierCoeff_singleton_eq_expect_derivative]
  simp only [derivative_signVal_threshold hj1, expect_ite_card_filter_eq,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Total influence of any threshold function `Th^n_j`**: for `1 ≤ j`,
`I[Th^n_j] = n * C(n - 1, j - 1) / 2 ^ (n - 1)`. -/
theorem totalInfluence_signVal_threshold (n j : ℕ) (hj1 : 1 ≤ j) :
    totalInfluence (fun x => signVal (threshold n j x)) =
      (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) / 2 ^ (n - 1) := by
  simp only [totalInfluence, influence_signVal_threshold hj1, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- **Coordinate influence of `OR_n`** (`threshold n 1`) [O'Donnell, Example 2.15][ODonnell2014]:
`Inf_i[OR_n] = 1 / 2 ^ (n - 1)`. -/
theorem influence_signVal_threshold_one {n : ℕ} (i : Fin n) :
    influence i (fun x => signVal (threshold n 1 x)) = 1 / 2 ^ (n - 1) := by
  simpa using influence_signVal_threshold (n := n) (j := 1) le_rfl i

/-- **Coordinate influence of `AND_n`** (`threshold n n`) [O'Donnell, Example 2.15][ODonnell2014]:
`Inf_i[AND_n] = 1 / 2 ^ (n - 1)`. -/
theorem influence_signVal_threshold_self {n : ℕ} (i : Fin n) :
    influence i (fun x => signVal (threshold n n x)) = 1 / 2 ^ (n - 1) := by
  simpa using influence_signVal_threshold (n := n) (j := n) (Nat.succ_le_of_lt i.pos) i

/-- **Total influence of `OR_n`** (`threshold n 1`) [O'Donnell, Example 2.30][ODonnell2014]:
`I[OR_n] = n / 2 ^ (n - 1)`. -/
theorem totalInfluence_signVal_threshold_one (n : ℕ) :
    totalInfluence (fun x => signVal (threshold n 1 x)) = (n : ℝ) / 2 ^ (n - 1) := by
  simpa using totalInfluence_signVal_threshold n 1 le_rfl

/-- **Total influence of `AND_n`** (`threshold n n`) [O'Donnell, Example 2.30][ODonnell2014]:
`I[AND_n] = n / 2 ^ (n - 1)`. -/
theorem totalInfluence_signVal_threshold_self (n : ℕ) :
    totalInfluence (fun x => signVal (threshold n n x)) = (n : ℝ) / 2 ^ (n - 1) := by
  cases n with
  | zero => simp [totalInfluence]
  | succ k => simpa using totalInfluence_signVal_threshold (k + 1) (k + 1) (Nat.succ_pos k)

/-- **Exact coordinate influence of odd majority** [O'Donnell, Example 2.15][ODonnell2014]:
`Inf_i[Maj_{2m+1}] = C(2m, m) / 4 ^ m`. -/
theorem influence_signVal_majority_odd {m : ℕ} (i : Fin (2 * m + 1)) :
    influence i (fun x => signVal (majority (2 * m + 1) x)) =
      ((2 * m).choose m : ℝ) / 4 ^ m := by
  rw [influence_eq_fourierCoeff_singleton_of_monotone monotone_majority,
    fourierCoeff_signVal_majority_singleton]

/-- **Coordinate influence of `Maj_3`** [O'Donnell, Example 2.15][ODonnell2014]:
`Inf_i[Maj_3] = 1 / 2` for every `i : Fin 3`. -/
theorem influence_signVal_majority_three (i : Fin 3) :
    influence i (fun x => signVal (majority 3 x)) = 1 / 2 := by
  rw [influence_signVal_majority_odd (m := 1) i]
  norm_num [Nat.choose]

/-- **Upper bound on total influence of a Boolean function**
[O'Donnell, Example 2.30][ODonnell2014]: `I[f] ≤ |ι|`. -/
theorem totalInfluence_signVal_le_card (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) ≤ Fintype.card ι := by
  simpa [sq, signVal_mul_self] using totalInfluence_le_mul_expect_sq (fun x => signVal (f x))

/-- **Minimizers of total influence** [O'Donnell, Example 2.30][ODonnell2014]: a Boolean function
has `I[f] = 0` iff it is constant. -/
theorem totalInfluence_signVal_eq_zero_iff (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) = 0 ↔ ∃ c : Bool, ∀ x, f x = c := by
  constructor
  · intro h0
    have hinf (i : ι) : influence i (fun x => signVal (f x)) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ => influence_nonneg j _).1 h0 i (mem_univ i)
    have hinv (x : ι → Bool) (i : ι) : f (flipOn {i} x) = f x := by
      rw [flipOn_singleton]
      by_contra hne
      exact (influence_signVal_ne_zero_iff f i).2 ⟨x, hne⟩ (hinf i)
    exact ⟨f (fun _ => false), fun x => eq_of_singleton_invariant f hinv x (fun _ => false)⟩
  · rintro ⟨c, hc⟩
    simp [hc]

/-- **Maximizers of total influence** [O'Donnell, Example 2.30][ODonnell2014]: a Boolean function
has `I[f] = |ι|` iff `signVal ∘ f = χ_univ` or `signVal ∘ f = -χ_univ`. -/
theorem totalInfluence_signVal_eq_card_iff (f : (ι → Bool) → Bool) :
    totalInfluence (fun x => signVal (f x)) = Fintype.card ι ↔
      (∀ x, signVal (f x) = chi ℝ univ x) ∨ (∀ x, signVal (f x) = -chi ℝ univ x) := by
  constructor
  · intro hmax
    have hpars : ∑ S : Finset ι, fourierCoeff (fun x => signVal (f x)) S ^ 2 = 1 :=
      sum_fourierCoeff_sq_signVal f
    have hdiff : ∑ S : Finset ι, ((Fintype.card ι : ℝ) - (#S : ℝ)) *
        fourierCoeff (fun x => signVal (f x)) S ^ 2 = 0 := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hpars, mul_one,
        ← totalInfluence_eq_sum_card_mul_fourierCoeff_sq, hmax, sub_self]
    have hnonneg : ∀ S ∈ (univ : Finset (Finset ι)),
        0 ≤ ((Fintype.card ι : ℝ) - (#S : ℝ)) * fourierCoeff (fun x => signVal (f x)) S ^ 2 :=
      fun S _ => mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (card_le_univ S))) (sq_nonneg _)
    have hcoeff : ∀ S : Finset ι, S ≠ univ → fourierCoeff (fun x => signVal (f x)) S = 0 := by
      have hall := (sum_eq_zero_iff_of_nonneg hnonneg).1 hdiff
      intro S hS
      have hlt : (#S : ℝ) < Fintype.card ι :=
        Nat.cast_lt.2 (lt_of_le_of_ne (card_le_univ S) (fun h => hS (eq_univ_of_card S h)))
      exact sq_eq_zero_iff.1
        ((mul_eq_zero.1 (hall S (mem_univ S))).resolve_left (sub_pos.2 hlt).ne')
    have hsq : fourierCoeff (fun x => signVal (f x)) univ ^ 2 = 1 := by
      rw [← hpars, sum_eq_single univ (fun S _ hS => by simp [hcoeff S hS]) (by simp)]
    have hexp (x : ι → Bool) : signVal (f x) =
        fourierCoeff (fun y => signVal (f y)) univ * chi ℝ univ x := by
      rw [← sum_fourierCoeff_mul_chi (fun y => signVal (f y)) x,
        sum_eq_single univ (fun S _ hS => by simp [hcoeff S hS]) (by simp)]
    rcases sq_eq_one_iff.1 hsq with h1 | hm1
    · exact Or.inl fun x => by rw [hexp x, h1, one_mul]
    · exact Or.inr fun x => by rw [hexp x, hm1, neg_one_mul]
  · rintro (h | h)
    · have hf : (fun x => signVal (f x)) = chi ℝ univ := funext h
      simp [hf, totalInfluence_chi]
    · have hf : (fun x => signVal (f x)) = -chi ℝ univ := funext h
      simp [hf, totalInfluence_chi]

end CanonicalExamples

end Cslib.BitString
