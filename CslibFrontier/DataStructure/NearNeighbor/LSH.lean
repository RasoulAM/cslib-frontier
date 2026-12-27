/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LocalitySensitiveHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.EventCount
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealLog

/-!
# Probabilistic LSH candidate-collision and query-failure step

This module formalizes the probabilistic candidate-collision and query-failure step on unbucketed
point-set filtering toward the static `(c, r)`-approximate near-neighbour data structure of Indyk
and Motwani (after [IndykMotwani1998] and [HarPeledIndykMotwani2012], Theorem 3.4). It is **not** a
bucketed sublinear approximate near-neighbour data structure: `candidates` filters the entire point
list `P` across all `L` tables rather than looking up hash buckets in a dictionary, and Word-RAM
hash tables, seed storage, dynamic updates, and sublinear `O(n ^ ρ)` query running time remain open
in #3361.

**Unbucketed query model.** Each of `L` tables is keyed by a hash `g (s j)` drawn independently
from a seed law `ν` (in the amplified step, the AND of `k` hashes of an `(r, c r, p₁, p₂)`-sensitive
family, `Cslib.Probability.andHash`). `Cslib.DataStructure.NearNeighbor.candidates` lists, table by
table, the points of `P` that collide with `q`. `Cslib.DataStructure.NearNeighbor.query` scans the
first `T` colliding candidates and returns the first one that is not far from `q`. Its answers are
always correct (`query_eq_some`), and if `x₀ ∈ P` is not far from `q`, returning `none` implies
either `x₀` collides with `q` in no table or the first `T` colliding candidates are all far
(`le_countP_candidates`).

**Probabilistic failure step.** Let near pairs collide under `g` with probability at least `P₁` and
far pairs with probability at most `P₂`. The tables are drawn independently, so `x₀` misses all of
them with probability at most `(1 - P₁) ^ L`. The far colliding candidates number at most
`L |P| P₂` on average, and Markov's inequality gives `Pr[fail] ≤ (1 - P₁) ^ L + L |P| P₂ / T`
(`toOuterMeasure_query_eq_none_le`), using only per-table marginals across far points.

**Parameters.** For a `(p₁, p₂)`-sensitive family with `0 < p₂ < p₁ ≤ 1` and `n = |P|`, let
`ρ = log (1 / p₁) / log (1 / p₂)` (`Cslib.DataStructure.NearNeighbor.rho`). Take
`k = ⌈log n / log (1 / p₂)⌉` (`numHashes`), `L = ⌈n ^ ρ / p₁⌉` (`numTables`) and `T = 3 L` (after
the scanning rule of [IndykMotwani1998] and [HarPeledIndykMotwani2012], Section 3.2; see
[AndoniIndyk2008], Section 2.4, "Strategy 1"). For `n = |P| > 0` (obtained from a near-point
witness `x₀ ∈ P` in the query theorems), these satisfy `n p₂ ^ k ≤ 1` and `L p₁ ^ k ≥ 1`, so
`query` returns `none` with probability at most `e⁻¹ + 1 / 3 < 1`
(`toOuterMeasure_query_numTables_eq_none_le`, `exp_neg_one_add_one_third_lt_one`) and reports a
valid near point with probability at least `1 - (e⁻¹ + 1 / 3) > 0`
(`one_sub_le_toOuterMeasure_query_numTables_eq_some`). Repeating independently `R` times drives
failure to at most `(e⁻¹ + 1 / 3) ^ R` (`toOuterMeasure_queryRepeat_numTables_eq_none_le`), and
taking `R = numRepeats δ = ⌈log δ / log (e⁻¹ + 1 / 3)⌉` achieves target failure probability at most
`δ` (`toOuterMeasure_queryRepeat_numRepeats_eq_none_le`) and reporting probability at least `1 - δ`
(`one_sub_le_toOuterMeasure_queryRepeat_numRepeats_eq_some`).

**What is bounded, and what remains open (#3361).** `query` tests `far` on at most
`min T (L |P|)` colliding candidates (`length_take_candidates_le`, `length_candidates_le`), and on
the intended domain `0 < p₂ < p₁ ≤ 1`, `0 < n`, the parameters satisfy
`k < log n / log (1 / p₂) + 1`, `L < n ^ ρ / p₁ + 1`, and `0 ≤ ρ < 1` (`numHashes_lt`,
`numTables_lt`, `rho_nonneg`, `rho_lt_one`). No declaration counts machine operations: `candidates`
evaluates `g (s j)` across all of `P` in every table, and replacing full-list filtering with a
Word-RAM hash dictionary, seed storage, and native `O(n ^ ρ)` query time is tracked in #3361.

## Main definitions

* `Cslib.DataStructure.NearNeighbor.candidates`: unbucketed list of points of `P` colliding with
  `q`, filtered table by table.
* `Cslib.DataStructure.NearNeighbor.query`: the first of the first `T` colliding candidates not far
  from `q`.
* `Cslib.DataStructure.NearNeighbor.queryRepeat`: runs `query` with each supplied seed vector
  `s r` in turn and returns the first answer.
* `Cslib.DataStructure.NearNeighbor.rho`, `numHashes`, `numTables`, `numRepeats`: the exponent `ρ`
  and parameter formulas `k`, `L`, and `R`.

## Main results

* `Cslib.DataStructure.NearNeighbor.query_eq_some`, `query_eq_none_iff`,
  `exists_query_eq_some_iff`: soundness and failure/success characterizations of `query`.
* `Cslib.DataStructure.NearNeighbor.toOuterMeasure_query_eq_none_le`: probabilistic query-failure
  step `(1 - P₁) ^ L + L |P| P₂ / T` on unbucketed `candidates`.
* `Cslib.DataStructure.NearNeighbor.toOuterMeasure_query_andHash_eq_none_le`: AND-table
  query-failure step `(1 - p₁ ^ k) ^ L + L |P| p₂ ^ k / T`.
* `Cslib.DataStructure.NearNeighbor.exp_neg_one_add_one_third_lt_one`,
  `Cslib.DataStructure.NearNeighbor.toOuterMeasure_query_numTables_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.one_sub_le_toOuterMeasure_query_numTables_eq_some`:
  explicit-parameter failure bound `≤ e⁻¹ + 1 / 3 < 1` and positive reporting bound
  `≥ 1 - (e⁻¹ + 1 / 3)`.
* `Cslib.DataStructure.NearNeighbor.toOuterMeasure_queryRepeat_numTables_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.toOuterMeasure_queryRepeat_numRepeats_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.one_sub_le_toOuterMeasure_queryRepeat_numRepeats_eq_some`:
  `R`-fold and `δ`-target repetition amplification.
* `Cslib.DataStructure.NearNeighbor.length_take_candidates_le`, `length_candidates_le`: prefix bound
  `min T (L |P|)` on colliding candidates inspected by `far`.
* `Cslib.DataStructure.NearNeighbor.rho_nonneg`, `rho_lt_one`, `numHashes_lt`, `numTables_lt`,
  `numRepeats_lt`: algebraic bounds `0 ≤ ρ < 1` and parameter bounds.

## References

* [P. Indyk, R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*][IndykMotwani1998]
* [S. Har-Peled, P. Indyk, R. Motwani, *Approximate Nearest Neighbor: Towards Removing the Curse
  of Dimensionality*][HarPeledIndykMotwani2012], Section 3.2, Theorem 3.4.
* [A. Andoni, P. Indyk, *Near-Optimal Hashing Algorithms for Approximate Nearest Neighbor in High
  Dimensions*][AndoniIndyk2008], Section 2.4.
-/

public section

namespace Cslib.DataStructure.NearNeighbor

open Cslib.Probability
open scoped ENNReal

variable {ι X Y : Type*}

/-! ### Unbucketed candidate model -/

section Structure

variable [DecidableEq Y]

/-- Unbucketed candidate list for the probabilistic LSH step (#3361): the points of `P` that
collide with `q` under `g (s 0), …, g (s (L - 1))`, computed by filtering all of `P` table by table
(with repetitions) rather than looking up hash buckets. -/
@[expose] def candidates (g : ι → X → Y) {L : ℕ} (s : Fin L → ι) (P : List X) (q : X) : List X :=
  (List.finRange L).flatMap fun j => P.filter fun x => g (s j) x = g (s j) q

/-- Unbucketed LSH query model (#3361): scan the first `T` entries of `candidates g s P q` and
return the first point that is not far from `q`. -/
@[expose] def query (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {L : ℕ}
    (s : Fin L → ι) (T : ℕ) (P : List X) (q : X) : Option X :=
  ((candidates g s P q).take T).find? fun x => !decide (far x q)

/-- An empty dataset produces no candidates. -/
@[simp, scoped grind =]
theorem candidates_nil (g : ι → X → Y) {L : ℕ} (s : Fin L → ι) (q : X) :
    candidates g s [] q = [] := by
  simp [candidates]

/-- Zero tables produce no candidates. -/
@[simp, scoped grind =]
theorem candidates_zero (g : ι → X → Y) (s : Fin 0 → ι) (P : List X) (q : X) :
    candidates g s P q = [] := by
  simp [candidates]

/-- A point appears in `candidates g s P q` iff it belongs to `P` and collides with `q` in some
table. -/
@[simp, scoped grind =]
theorem mem_candidates {g : ι → X → Y} {L : ℕ} {s : Fin L → ι} {P : List X} {q x : X} :
    x ∈ candidates g s P q ↔ x ∈ P ∧ ∃ j, g (s j) x = g (s j) q := by
  simp only [candidates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨fun ⟨j, hx, hj⟩ => ⟨hx, j, hj⟩, fun ⟨hx, j, hj⟩ => ⟨j, hx, hj⟩⟩

variable {far : X → X → Prop} [DecidableRel far]

/-- Querying an empty dataset returns `none`. -/
@[simp, scoped grind =]
theorem query_nil (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {L : ℕ}
    (s : Fin L → ι) (T : ℕ) (q : X) :
    query g far s T [] q = none := by
  simp [query]

/-- Querying with stop budget `T = 0` returns `none`. -/
@[simp, scoped grind =]
theorem query_zero (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {L : ℕ}
    (s : Fin L → ι) (P : List X) (q : X) :
    query g far s 0 P q = none := by
  simp [query]

/-- `query` returns `none` iff every candidate in the scanned `T`-element prefix is far from `q`. -/
@[simp, scoped grind =]
theorem query_eq_none_iff {g : ι → X → Y} {L : ℕ} {s : Fin L → ι} {T : ℕ} {P : List X} {q : X} :
    query g far s T P q = none ↔ ∀ x ∈ (candidates g s P q).take T, far x q := by
  simp only [query, List.find?_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not]

/-- Soundness of the unbucketed query model: every returned point belongs to `P` and is not far
from `q`. -/
theorem query_eq_some {g : ι → X → Y} {L : ℕ} {s : Fin L → ι} {T : ℕ} {P : List X} {q x : X}
    (h : query g far s T P q = some x) : x ∈ P ∧ ¬ far x q :=
  ⟨(mem_candidates.1 (List.mem_of_mem_take (List.mem_of_find?_eq_some h))).1, by
    simpa only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] using
      List.find?_some h⟩

/-- `query` reports some valid point `x ∈ P` with `¬ far x q` iff it does not return `none`. -/
theorem exists_query_eq_some_iff {g : ι → X → Y} {L : ℕ} {s : Fin L → ι} {T : ℕ} {P : List X}
    {q : X} :
    (∃ x ∈ P, ¬ far x q ∧ query g far s T P q = some x) ↔ query g far s T P q ≠ none := by
  constructor
  · rintro ⟨x, -, -, hx⟩
    simp [hx]
  · intro hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hxP, hnf⟩ := query_eq_some hx
    exact ⟨x, hxP, hnf, hx⟩

/-- The far candidates, counted with multiplicity, are the far points of `P` colliding with `q`,
summed over the tables. -/
theorem countP_candidates (g : ι → X → Y) {L : ℕ} (s : Fin L → ι) (P : List X) (q : X) :
    (candidates g s P q).countP (fun x => decide (far x q)) =
      ∑ j : Fin L, P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) := by
  rw [candidates, List.countP_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [Function.comp_apply, List.countP_filter]
  congr 1 with x : 1
  simp only [Bool.decide_and, Bool.and_comm]

/-- Deterministic failure decomposition on unbucketed `candidates`: if `x ∈ P` is not far from `q`,
collides with `q` in some table, and `query` returns `none`, then at least `T` far colliding
candidates were seen. -/
theorem le_countP_candidates {g : ι → X → Y} {L : ℕ} {s : Fin L → ι} {T : ℕ} {P : List X}
    {q x : X} (hx : x ∈ P) (hnf : ¬ far x q) (hj : ∃ j, g (s j) x = g (s j) q)
    (h : query g far s T P q = none) :
    T ≤ (candidates g s P q).countP fun y => decide (far y q) := by
  set C := candidates g s P q
  have hall : ∀ y ∈ C.take T, far y q := query_eq_none_iff.1 h
  have hT : T ≤ C.length := not_lt.mp fun hlt => hnf <| hall x <| by
    rw [List.take_of_length_le hlt.le]
    exact mem_candidates.2 ⟨hx, hj⟩
  calc T = (C.take T).length := by rw [List.length_take]; omega
    _ = (C.take T).countP fun y => decide (far y q) :=
        (List.countP_eq_length.2 fun y hy => decide_eq_true (hall y hy)).symm
    _ ≤ C.countP fun y => decide (far y q) := (List.take_sublist T C).countP_le

/-- Each of the `L` tables contributes at most `|P|` colliding candidates. -/
theorem length_candidates_le (g : ι → X → Y) {L : ℕ} (s : Fin L → ι) (P : List X) (q : X) :
    (candidates g s P q).length ≤ L * P.length := by
  rw [candidates, List.length_flatMap]
  calc ((List.finRange L).map fun j => (P.filter fun x => g (s j) x = g (s j) q).length).sum
      ≤ ((List.finRange L).map fun _ => P.length).sum :=
        List.sum_le_sum fun j _ => List.length_filter_le _ _
    _ = L * P.length := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]

/-- Candidate-prefix bound: the scanned prefix `(candidates g s P q).take T` has length at most
`min T (L |P|)` (bounding `far` tests on colliding candidates, not total hash evaluations across
`P`; #3361). -/
theorem length_take_candidates_le (g : ι → X → Y) {L : ℕ} (s : Fin L → ι) (T : ℕ) (P : List X)
    (q : X) : ((candidates g s P q).take T).length ≤ min T (L * P.length) := by
  rw [List.length_take]
  exact min_le_min le_rfl (length_candidates_le g s P q)

end Structure

/-! ### Probabilistic failure step -/

/-- Expected far-candidate step on unbucketed `candidates` (#3361): if far pairs collide under `g`
with probability at most `P₂`, the expected number of far colliding candidates over `L` independent
tables is at most `L |P| P₂`. -/
theorem tsum_iid_mul_countP_candidates_le [DecidableEq Y] {far : X → X → Prop} [DecidableRel far]
    (ν : PMF ι) (g : ι → X → Y) (L : ℕ) (P : List X) (q : X) {P₂ : ℝ}
    (hfar : ∀ x ∈ P, far x q → collisionProb ν g x q ≤ P₂) :
    ∑' s, PMF.iid ν L s * (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞) ≤
      L * (P.length * ENNReal.ofReal P₂) := by
  simp only [countP_candidates, Nat.cast_sum, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  calc ∑ j : Fin L, ∑' s, PMF.iid ν L s *
        ((P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) : ℕ) : ℝ≥0∞)
      ≤ ∑ _j : Fin L, (P.length * ENNReal.ofReal P₂) := by
        refine Finset.sum_le_sum fun j _ => PMF.tsum_mul_countP_le (PMF.iid ν L)
          (fun s x => g (s j) x = g (s j) q ∧ far x q) _ P fun x hx => ?_
        by_cases hxf : far x q
        · have hset : {s : Fin L → ι | g (s j) x = g (s j) q ∧ far x q} =
              {s | s j ∈ {i | g i x = g i q}} := by
            ext
            simp only [Set.mem_ofPred_eq, hxf, and_true]
          rw [hset, PMF.toOuterMeasure_iid_eval,
            ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hfar x hx hxf)
        · simp only [hxf, and_false, Set.ofPred_false, MeasureTheory.measure_empty, zero_le]
    _ = L * (P.length * ENNReal.ofReal P₂) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Probabilistic query-failure step on unbucketed point-set filtering (after [IndykMotwani1998];
not a bucketed sublinear near-neighbour data structure, #3361). Let `x₀ ∈ P` be not far from `q`
and collide with `q` under `g` with probability at least `P₁`, and let every far point of `P`
collide with `q` with probability at most `P₂`. Over `L` independent tables with stop limit `T > 0`,
`query` returns `none` with probability at most `(1 - P₁) ^ L + L |P| P₂ / T`. -/
theorem toOuterMeasure_query_eq_none_le [DecidableEq Y] {far : X → X → Prop} [DecidableRel far]
    (ν : PMF ι) (g : ι → X → Y) (L : ℕ) {T : ℕ} (hT : 0 < T) {P : List X} {q x₀ : X}
    (hx₀ : x₀ ∈ P) (hnf : ¬ far x₀ q) {P₁ P₂ : ℝ} (hP₁ : P₁ ≤ collisionProb ν g x₀ q)
    (hP₂ : 0 ≤ P₂) (hfar : ∀ x ∈ P, far x q → collisionProb ν g x q ≤ P₂) :
    ((PMF.iid ν L).toOuterMeasure {s | query g far s T P q = none}).toReal ≤
      (1 - P₁) ^ L + L * P.length * P₂ / T := by
  set μ := PMF.iid ν L
  set A : Set (Fin L → ι) := {s | ∀ j, s j ∈ {i | g i x₀ = g i q}ᶜ}
  set B : Set (Fin L → ι) :=
    {s | (T : ℝ≥0∞) ≤ (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)}
  have hsub : {s | query g far s T P q = none} ⊆ A ∪ B := fun s hs => by
    by_cases hj : ∃ j, g (s j) x₀ = g (s j) q
    · exact Or.inr (show (T : ℝ≥0∞) ≤ _ from Nat.cast_le.2 (le_countP_candidates hx₀ hnf hj hs))
    · exact Or.inl fun j hj' => hj ⟨j, hj'⟩
  have hB : μ.toOuterMeasure B ≤ L * (P.length * ENNReal.ofReal P₂) / T := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hT.ne'))
      (Or.inl (ENNReal.natCast_ne_top T)), mul_comm]
    exact (Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum μ _ _).trans
      (tsum_iid_mul_countP_candidates_le ν g L P q hfar)
  have hcompl : (ν.toOuterMeasure {i | g i x₀ = g i q}ᶜ).toReal = 1 - collisionProb ν g x₀ q :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_compl ν {i | g i x₀ = g i q}
  have hBfin : L * (P.length * ENNReal.ofReal P₂) / (T : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))
      (by exact_mod_cast hT.ne')
  have hle : μ.toOuterMeasure {s | query g far s T P q = none} ≤
      ν.toOuterMeasure {i | g i x₀ = g i q}ᶜ ^ L + L * (P.length * ENNReal.ofReal P₂) / T :=
    (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le A B).trans (by
      rw [PMF.toOuterMeasure_iid_forall]
      exact add_le_add le_rfl hB))
  ennreal_to_real at hle
  refine hle.trans ?_
  rw [hcompl, ← mul_assoc]
  have h1 : 0 ≤ 1 - collisionProb ν g x₀ q := sub_nonneg.2 (collisionProb_le_one _ _ _ _)
  gcongr

/-! ### Amplified sensitive families -/

/-- Probabilistic AND-table query-failure step on unbucketed point-set filtering (after
[IndykMotwani1998]; not a bucketed sublinear near-neighbour data structure, #3361). When each of
`L` tables concatenates `k` hashes of a `(p₁, p₂)`-sensitive family with `p₂ < p₁` and some
`x₀ ∈ P` is near `q`, `query` with stop limit `T > 0` returns `none` with probability at most
`(1 - p₁ ^ k) ^ L + L |P| p₂ ^ k / T`. -/
theorem toOuterMeasure_query_andHash_eq_none_le [DecidableEq Y] {near far : X → X → Prop}
    [DecidableRel far] {seed : PMF ι} {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (hp₂ : 0 ≤ p₂)
    (hp : p₂ < p₁) (k L : ℕ) {T : ℕ} (hT : 0 < T) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hnear : near x₀ q) :
    ((PMF.iid (PMF.iid seed k) L).toOuterMeasure
        {s | query (andHash hash k) far s T P q = none}).toReal ≤
      (1 - p₁ ^ k) ^ L + L * P.length * p₂ ^ k / T := by
  have hk := h.and (hp₂.trans hp.le) k
  exact toOuterMeasure_query_eq_none_le _ _ L hT hx₀ (h.not_far hp hnear)
    (hk.le_of_near x₀ q hnear) (pow_nonneg hp₂ k) fun x _ hx => hk.le_of_far x q hx

/-! ### Parameters -/

/-- The LSH exponent `ρ = log (1 / p₁) / log (1 / p₂)` on its intended domain
`0 < p₂ < p₁ ≤ 1` (outside that domain, `Real.log` and division default to `0`). -/
@[expose] noncomputable def rho (p₁ p₂ : ℝ) : ℝ :=
  Real.log (1 / p₁) / Real.log (1 / p₂)

/-- The number of hashes per table, `k = ⌈log n / log (1 / p₂)⌉`, on its intended domain
`0 < n` and `0 < p₂ < 1` (at `p₂ = 0` or `p₂ = 1`, `Real.log (1 / p₂) = 0` evaluates to `0`). -/
@[expose] noncomputable def numHashes (n : ℕ) (p₂ : ℝ) : ℕ :=
  ⌈Real.log n / Real.log (1 / p₂)⌉₊

/-- The number of tables, `L = ⌈n ^ ρ / p₁⌉`, on its intended domain `0 < n` and
`0 < p₂ < p₁ ≤ 1`. -/
@[expose] noncomputable def numTables (n : ℕ) (p₁ p₂ : ℝ) : ℕ :=
  ⌈(n : ℝ) ^ rho p₁ p₂ / p₁⌉₊

/-- Nonnegativity of the LSH exponent on its intended domain `0 < p₂ < p₁ ≤ 1`. -/
theorem rho_nonneg {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) :
    0 ≤ rho p₁ p₂ :=
  div_nonneg (Real.log_nonneg (one_le_one_div (hp₂.trans hp₂₁) hp₁))
    (Real.log_nonneg (one_le_one_div hp₂ (hp₂₁.le.trans hp₁)))

/-- Parameter-exponent step: for `0 < p₂ < p₁ ≤ 1`, `rho p₁ p₂ < 1` (algebraic bound on `ρ`;
sublinear Word-RAM query time is not formalized here, #3361). -/
theorem rho_lt_one {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) :
    rho p₁ p₂ < 1 := by
  have ha : 0 < Real.log (1 / p₂) :=
    Real.log_pos (one_lt_one_div hp₂ (hp₂₁.trans_le hp₁))
  rw [rho, div_lt_one ha]
  exact Real.log_lt_log (one_div_pos.2 (hp₂.trans hp₂₁)) (one_div_lt_one_div_of_lt hp₂ hp₂₁)

/-- Upper bound on the number of hashes per table on its intended domain `0 < n` and
`0 < p₂ < 1`: `numHashes n p₂ < log n / log (1 / p₂) + 1`. -/
theorem numHashes_lt {n : ℕ} (hn : 0 < n) {p₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < 1) :
    (numHashes n p₂ : ℝ) < Real.log n / Real.log (1 / p₂) + 1 :=
  Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 hn))
    (Real.log_pos (one_lt_one_div hp₂ hp₂₁)).le)

/-- Upper bound on the number of tables on its intended domain `0 < n` and `0 < p₂ < p₁ ≤ 1`:
`numTables n p₁ p₂ < n ^ ρ / p₁ + 1`. -/
theorem numTables_lt {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁)
    (hp₁ : p₁ ≤ 1) :
    (numTables n p₁ p₂ : ℝ) < (n : ℝ) ^ rho p₁ p₂ / p₁ + 1 :=
  have hpow : 1 ≤ (n : ℝ) ^ rho p₁ p₂ :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn) (rho_nonneg hp₂ hp₂₁ hp₁)
  Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hpow) (hp₂.trans hp₂₁).le)

/-- With `k = numHashes n p₂`, far points are rare: `n p₂ ^ k ≤ 1`. -/
theorem mul_pow_numHashes_le {n : ℕ} (hn : 0 < n) {p₂ : ℝ} (hp₂ : 0 < p₂) (hp₂₁ : p₂ < 1) :
    n * p₂ ^ numHashes n p₂ ≤ 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ hp₂₁)
  have hceil : Real.log n ≤ numHashes n p₂ * Real.log (1 / p₂) := (div_le_iff₀ ha).1 (Nat.le_ceil _)
  rw [one_div, Real.log_inv] at hceil
  real_log

/-- With `k = numHashes n p₂` and `L = numTables n p₁ p₂`, near points are found:
`L p₁ ^ k ≥ 1`. -/
theorem one_le_numTables_mul_pow {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℝ} (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) :
    1 ≤ numTables n p₁ p₂ * p₁ ^ numHashes n p₂ := by
  set k := numHashes n p₂
  have hp₁0 : 0 < p₁ := hp₂.trans hp₂₁
  have hp₂1 : p₂ < 1 := hp₂₁.trans_le hp₁
  have ha : 0 < Real.log (1 / p₂) := Real.log_pos (one_lt_one_div hp₂ hp₂1)
  have hb : 0 ≤ Real.log (1 / p₁) := Real.log_nonneg (one_le_one_div hp₁0 hp₁)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hk : (k : ℝ) < Real.log n / Real.log (1 / p₂) + 1 := numHashes_lt hn hp₂ hp₂1
  have hL : (n : ℝ) ^ rho p₁ p₂ / p₁ ≤ numTables n p₁ p₂ := Nat.le_ceil _
  real_log [rho, hp₂1, hp₁, hk, hL]

/-- The single-run failure bound `e⁻¹ + 1 / 3` is strictly below `1` (at most `5 / 6`), making the
constant-probability `(c, r)`-near-neighbour reporting bound strictly positive. -/
theorem exp_neg_one_add_one_third_lt_one : Real.exp (-1) + 1 / 3 < 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos h2
  linarith

/-- For `(p₁, p₂)`-sensitive parameters `0 < p₂ < p₁ ≤ 1` and `n > 0`, the explicit choices
`k = numHashes n p₂` and `L = numTables n p₁ p₂` satisfy `0 < L` and
`(1 - p₁ ^ k) ^ L + L * n * p₂ ^ k / (3 * L) ≤ exp (-1) + 1 / 3`. -/
theorem numTables_failure_bound_le {n : ℕ} (hn : 0 < n) {p₁ p₂ : ℝ} (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) :
    0 < numTables n p₁ p₂ ∧
      (1 - p₁ ^ numHashes n p₂) ^ numTables n p₁ p₂ +
        numTables n p₁ p₂ * n * p₂ ^ numHashes n p₂ / (3 * numTables n p₁ p₂) ≤
          Real.exp (-1) + 1 / 3 := by
  set k := numHashes n p₂
  set L := numTables n p₁ p₂
  have hp₁0 : 0 < p₁ := hp₂.trans hp₂₁
  have hLp : 1 ≤ (L : ℝ) * p₁ ^ k := one_le_numTables_mul_pow hn hp₂ hp₂₁ hp₁
  have hnp : (n : ℝ) * p₂ ^ k ≤ 1 := mul_pow_numHashes_le hn hp₂ (hp₂₁.trans_le hp₁)
  have hpk0 : 0 ≤ p₁ ^ k := pow_nonneg hp₁0.le k
  have hpk1 : p₁ ^ k ≤ 1 := pow_le_one₀ hp₁0.le hp₁
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hLp
    linarith
  refine ⟨hL, add_le_add ?_ ?_⟩
  · have hexp : 1 - p₁ ^ k ≤ Real.exp (-p₁ ^ k) := by linarith [Real.add_one_le_exp (-p₁ ^ k)]
    exact (pow_le_pow_left₀ (sub_nonneg.2 hpk1) hexp L).trans (by real_log [hLp])
  · have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Probabilistic query-failure step with explicit parameters on unbucketed point-set filtering
(after [IndykMotwani1998] and [HarPeledIndykMotwani2012], Theorem 3.4; not a bucketed sublinear
`(c, r)`-near-neighbour data structure, #3361). Let `hash` be `(p₁, p₂)`-sensitive with
`0 < p₂ < p₁ ≤ 1`, `n = |P|`, `k = numHashes n p₂`, `L = numTables n p₁ p₂`, and stop limit `3 L`
(as in [AndoniIndyk2008], Section 2.4). If some `x₀ ∈ P` is near `q`, `query` returns `none` with
probability at most `e⁻¹ + 1 / 3`. -/
theorem toOuterMeasure_query_numTables_eq_none_le [DecidableEq Y] {near far : X → X → Prop}
    [DecidableRel far] {seed : PMF ι} {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hnear : near x₀ q) :
    ((PMF.iid (PMF.iid seed (numHashes P.length p₂)) (numTables P.length p₁ p₂)).toOuterMeasure
        {s | query (andHash hash (numHashes P.length p₂)) far s (3 * numTables P.length p₁ p₂)
          P q = none}).toReal ≤ Real.exp (-1) + 1 / 3 := by
  have hn : 0 < P.length := List.length_pos_of_mem hx₀
  obtain ⟨hL, hnum⟩ := numTables_failure_bound_le hn hp₂ hp₂₁ hp₁
  have hbound := toOuterMeasure_query_andHash_eq_none_le h hp₂.le hp₂₁ (numHashes P.length p₂)
    (numTables P.length p₁ p₂) (by omega : 0 < 3 * numTables P.length p₁ p₂) hx₀ hnear
  exact hbound.trans (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnum)

/-- Positive `(c, r)`-near-neighbour reporting step on unbucketed point-set filtering (#3361):
under the hypotheses of `toOuterMeasure_query_numTables_eq_none_le`, `query` returns some point
`x ∈ P` with `¬ far x q` with probability at least `1 - (e⁻¹ + 1 / 3) > 0` (by
`exp_neg_one_add_one_third_lt_one`). -/
theorem one_sub_le_toOuterMeasure_query_numTables_eq_some [DecidableEq Y]
    {near far : X → X → Prop} [DecidableRel far] {seed : PMF ι} {hash : ι → X → Y}
    {p₁ p₂ : ℝ} (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂)
    (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {P : List X} {q x₀ : X}
    (hx₀ : x₀ ∈ P) (hnear : near x₀ q) :
    1 - (Real.exp (-1) + 1 / 3) ≤
      ((PMF.iid (PMF.iid seed (numHashes P.length p₂)) (numTables P.length p₁ p₂)).toOuterMeasure
        {s | ∃ x ∈ P, ¬ far x q ∧
          query (andHash hash (numHashes P.length p₂)) far s
            (3 * numTables P.length p₁ p₂) P q = some x}).toReal := by
  have hset : {s : Fin (numTables P.length p₁ p₂) → Fin (numHashes P.length p₂) → ι |
      ∃ x ∈ P, ¬ far x q ∧
        query (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = some x} =
      {s | query (andHash hash (numHashes P.length p₂)) far s
        (3 * numTables P.length p₁ p₂) P q = none}ᶜ :=
    Set.ext fun _ => exists_query_eq_some_iff
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_toReal_compl]
  linarith [toOuterMeasure_query_numTables_eq_none_le h hp₂ hp₂₁ hp₁ hx₀ hnear]

/-! ### Repetition -/

section Repetition

variable [DecidableEq Y] {far : X → X → Prop} [DecidableRel far]

/-- Run the unbucketed `query` model with each supplied seed vector `s r` in turn and return the
first answer (#3361); independence comes from the product law in the failure theorems. -/
@[expose] def queryRepeat (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {R L : ℕ}
    (s : Fin R → Fin L → ι) (T : ℕ) (P : List X) (q : X) : Option X :=
  (List.finRange R).findSome? fun r => query g far (s r) T P q

/-- `queryRepeat` returns `none` iff every independent instance of `query` returns `none`. -/
@[simp, scoped grind =]
theorem queryRepeat_eq_none_iff {g : ι → X → Y} {R L : ℕ} {s : Fin R → Fin L → ι} {T : ℕ}
    {P : List X} {q : X} :
    queryRepeat g far s T P q = none ↔ ∀ r, query g far (s r) T P q = none := by
  simp only [queryRepeat, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]

/-- Repeatedly querying an empty dataset returns `none`. -/
@[simp, scoped grind =]
theorem queryRepeat_nil (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {R L : ℕ}
    (s : Fin R → Fin L → ι) (T : ℕ) (q : X) :
    queryRepeat g far s T [] q = none := by
  simp

/-- Repeatedly querying with stop budget `T = 0` returns `none`. -/
@[simp, scoped grind =]
theorem queryRepeat_zero (g : ι → X → Y) (far : X → X → Prop) [DecidableRel far] {R L : ℕ}
    (s : Fin R → Fin L → ι) (P : List X) (q : X) :
    queryRepeat g far s 0 P q = none := by
  simp

/-- Every answer of `queryRepeat` belongs to `P` and is not far from `q`. -/
theorem queryRepeat_eq_some {g : ι → X → Y} {R L : ℕ} {s : Fin R → Fin L → ι} {T : ℕ}
    {P : List X} {q x : X} (h : queryRepeat g far s T P q = some x) : x ∈ P ∧ ¬ far x q := by
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  exact query_eq_some hr

/-- `queryRepeat` reports some valid point `x ∈ P` with `¬ far x q` iff it does not return
`none`. -/
theorem exists_queryRepeat_eq_some_iff {g : ι → X → Y} {R L : ℕ} {s : Fin R → Fin L → ι} {T : ℕ}
    {P : List X} {q : X} :
    (∃ x ∈ P, ¬ far x q ∧ queryRepeat g far s T P q = some x) ↔
      queryRepeat g far s T P q ≠ none := by
  constructor
  · rintro ⟨x, -, -, hx⟩
    simp [hx]
  · intro hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨hxP, hnf⟩ := queryRepeat_eq_some hx
    exact ⟨x, hxP, hnf, hx⟩

/-- Number of independent query repetitions `R = ⌈log δ / log (e⁻¹ + 1 / 3)⌉` needed to reduce
the failure bound `e⁻¹ + 1 / 3` to at most `δ` on its intended domain `0 < δ ≤ 1` (for `δ ≥ 1`,
`numRepeats δ = 0`). -/
@[expose] noncomputable def numRepeats (δ : ℝ) : ℕ :=
  ⌈Real.log δ / Real.log (Real.exp (-1) + 1 / 3)⌉₊

/-- Choosing `R = numRepeats δ` repetitions drives `(e⁻¹ + 1 / 3) ^ R` to at most `δ` for any
`δ > 0`. -/
theorem pow_numRepeats_le {δ : ℝ} (hδ : 0 < δ) :
    (Real.exp (-1) + 1 / 3) ^ numRepeats δ ≤ δ := by
  have hq0 : 0 < Real.exp (-1) + 1 / 3 := by positivity
  have hlogq : Real.log (Real.exp (-1) + 1 / 3) < 0 :=
    Real.log_neg hq0 exp_neg_one_add_one_third_lt_one
  have hceil : Real.log δ / Real.log (Real.exp (-1) + 1 / 3) ≤ numRepeats δ := Nat.le_ceil _
  have hmul : (numRepeats δ : ℝ) * Real.log (Real.exp (-1) + 1 / 3) ≤ Real.log δ :=
    (div_le_iff_of_neg hlogq).1 hceil
  rw [← Real.log_pow] at hmul
  exact (Real.log_le_log_iff (pow_pos hq0 _) hδ).1 hmul

/-- Upper bound on `numRepeats δ` on its intended domain `0 < δ ≤ 1`. -/
theorem numRepeats_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (numRepeats δ : ℝ) < Real.log δ / Real.log (Real.exp (-1) + 1 / 3) + 1 :=
  Nat.ceil_lt_add_one (div_nonneg_of_nonpos (Real.log_nonpos hδ0.le hδ1)
    (Real.log_neg (by positivity) exp_neg_one_add_one_third_lt_one).le)

/-- `R` independent instances of `query` all return `none` with the `R`-th power of the failure
probability of one instance (#3361). -/
theorem toOuterMeasure_queryRepeat_eq_none (ν : PMF ι) (g : ι → X → Y) (R L T : ℕ) (P : List X)
    (q : X) :
    (PMF.iid (PMF.iid ν L) R).toOuterMeasure {s | queryRepeat g far s T P q = none} =
      (PMF.iid ν L).toOuterMeasure {s | query g far s T P q = none} ^ R := by
  have hset : {s : Fin R → Fin L → ι | queryRepeat g far s T P q = none} =
      {s | ∀ r, s r ∈ {t | query g far t T P q = none}} := by
    ext s
    simp only [Set.mem_ofPred_eq, queryRepeat_eq_none_iff]
  rw [hset, PMF.toOuterMeasure_iid_forall]

/-- Probabilistic repetition step on unbucketed point-set filtering (#3361): with the parameters of
`toOuterMeasure_query_numTables_eq_none_le`, `R` independent instances of `query` all return `none`
with probability at most `(e⁻¹ + 1 / 3) ^ R`. -/
theorem toOuterMeasure_queryRepeat_numTables_eq_none_le {near : X → X → Prop} {seed : PMF ι}
    {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) (R : ℕ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hnear : near x₀ q) :
    ((PMF.iid (PMF.iid (PMF.iid seed (numHashes P.length p₂)) (numTables P.length p₁ p₂)) R
        ).toOuterMeasure {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = none}).toReal ≤ (Real.exp (-1) + 1 / 3) ^ R := by
  rw [toOuterMeasure_queryRepeat_eq_none, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (toOuterMeasure_query_numTables_eq_none_le h hp₂ hp₂₁ hp₁ hx₀ hnear) R

/-- `δ`-target repetition amplification on unbucketed point-set filtering (#3361): for any `δ > 0`,
`numRepeats δ` independent query instances all return `none` with probability at most `δ`. -/
theorem toOuterMeasure_queryRepeat_numRepeats_eq_none_le {near : X → X → Prop} {seed : PMF ι}
    {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hnear : near x₀ q) :
    ((PMF.iid (PMF.iid (PMF.iid seed (numHashes P.length p₂)) (numTables P.length p₁ p₂))
          (numRepeats δ)).toOuterMeasure
        {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = none}).toReal ≤ δ :=
  (toOuterMeasure_queryRepeat_numTables_eq_none_le h hp₂ hp₂₁ hp₁ (numRepeats δ) hx₀ hnear).trans
    (pow_numRepeats_le hδ)

/-- Positive `δ`-target reporting bound on unbucketed point-set filtering (#3361): for any `δ > 0`,
`numRepeats δ` independent query instances return some point `x ∈ P` with `¬ far x q` with
probability at least `1 - δ`. -/
theorem one_sub_le_toOuterMeasure_queryRepeat_numRepeats_eq_some {near : X → X → Prop}
    {seed : PMF ι} {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (collisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hnear : near x₀ q) :
    1 - δ ≤
      ((PMF.iid (PMF.iid (PMF.iid seed (numHashes P.length p₂)) (numTables P.length p₁ p₂))
            (numRepeats δ)).toOuterMeasure
          {s | ∃ x ∈ P, ¬ far x q ∧
            queryRepeat (andHash hash (numHashes P.length p₂)) far s
              (3 * numTables P.length p₁ p₂) P q = some x}).toReal := by
  have hset : {s : Fin (numRepeats δ) → Fin (numTables P.length p₁ p₂) →
        Fin (numHashes P.length p₂) → ι |
      ∃ x ∈ P, ¬ far x q ∧
        queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = some x} =
      {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
        (3 * numTables P.length p₁ p₂) P q = none}ᶜ :=
    Set.ext fun _ => exists_queryRepeat_eq_some_iff
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_toReal_compl]
  linarith [toOuterMeasure_queryRepeat_numRepeats_eq_none_le h hp₂ hp₂₁ hp₁ hδ hx₀ hnear]

end Repetition

end Cslib.DataStructure.NearNeighbor
