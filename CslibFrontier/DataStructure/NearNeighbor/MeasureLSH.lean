/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure
import CslibFrontier.Probability.EventCount
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real

/-!
# Probabilistic query-failure step for probability-measure LSH families

This module formalizes the probabilistic candidate-collision and query-failure step on unbucketed
point-set filtering over arbitrary probability-measure seed laws `ν : Measure ι` (after
[IndykMotwani1998] and [HarPeledIndykMotwani2012], Section 3; not a bucketed sublinear approximate
near-neighbour data structure, tracked in #3361).

`CslibFrontier.DataStructure.NearNeighbor.LSH` proves the discrete `PMF ι` query-failure bounds on
the unbucketed `candidates`, `query`, and `queryRepeat` definitions with parameter functions `rho`,
`numHashes`, and `numTables`. Here the failure bounds are extended to independent table seeds drawn
via `Measure.pi` under the measurability assumption `{i | g i x = g i q}`; Word-RAM hash buckets,
seed storage, and sublinear `O(n ^ ρ)` query running time remain open in #3361.

## Main results

* `Cslib.DataStructure.NearNeighbor.measurableSet_preimage_query`,
  `Cslib.DataStructure.NearNeighbor.measurableSet_query_eq_none`,
  `Cslib.DataStructure.NearNeighbor.measurable_query`,
  `Cslib.DataStructure.NearNeighbor.measurableSet_preimage_queryRepeat`,
  `Cslib.DataStructure.NearNeighbor.measurableSet_queryRepeat_eq_none`,
  `Cslib.DataStructure.NearNeighbor.measurable_queryRepeat`: measurability of query outcomes and
  events.
* `Cslib.DataStructure.NearNeighbor.lintegral_pi_countP_candidates_le`: expected far colliding
  candidates over `L` independent tables is at most `L |P| P₂`.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_eq_none_le`: probabilistic query-failure step
  `(1 - P₁) ^ L + L |P| P₂ / T` on unbucketed `candidates` for probability-measure table seeds.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_andHash_eq_none_le`: AND-table query-failure
  step `(1 - p₁ ^ k) ^ L + L |P| p₂ ^ k / T`.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_numTables_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.one_sub_le_measureReal_query_numTables_eq_some`:
  explicit-parameter failure bound `≤ e⁻¹ + 1 / 3` and positive reporting bound
  `≥ 1 - (e⁻¹ + 1 / 3)`.
* `Cslib.DataStructure.NearNeighbor.measureReal_queryRepeat_numTables_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.measureReal_queryRepeat_numRepeats_eq_none_le`,
  `Cslib.DataStructure.NearNeighbor.one_sub_le_measureReal_queryRepeat_numRepeats_eq_some`:
  `R`-fold and `δ`-target repetition amplification.

## References

* [P. Indyk, R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*][IndykMotwani1998]
* [S. Har-Peled, P. Indyk, R. Motwani, *Approximate Nearest Neighbor: Towards Removing the Curse
  of Dimensionality*][HarPeledIndykMotwani2012], Section 3.2, Theorem 3.4.
-/

public section

namespace Cslib.DataStructure.NearNeighbor

open Cslib.Probability MeasureTheory
open scoped ENNReal

variable {ι X Y : Type*} [MeasurableSpace ι] [DecidableEq Y]

/-! ### Measurability of query outcomes -/

/-- Reconstruct `candidates` deterministically from the `L × |P|` Boolean collision matrix. -/
private def candidatesFromBits {L : ℕ} (P : List X) (b : Fin L → Fin P.length → Bool) : List X :=
  (List.finRange L).flatMap fun j =>
    ((List.finRange P.length).filter fun i => b j i).map fun i => P[i]

/-- Reconstruct `query` deterministically from the `L × |P|` Boolean collision matrix. -/
private def queryFromBits (far : X → X → Prop) [DecidableRel far] {L : ℕ} (T : ℕ) (P : List X)
    (q : X) (b : Fin L → Fin P.length → Bool) : Option X :=
  ((candidatesFromBits P b).take T).find? fun x => !decide (far x q)

omit [MeasurableSpace ι] in
private theorem candidates_eq_candidatesFromBits (g : ι → X → Y) {L : ℕ} (s : Fin L → ι)
    (P : List X) (q : X) :
    candidates g s P q =
      candidatesFromBits P (fun j i => decide (g (s j) P[i] = g (s j) q)) := by
  rw [candidates, candidatesFromBits]
  congr 1 with j
  have hP : P = (List.finRange P.length).map fun i => P[i] :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  conv_lhs => rw [hP]
  rw [List.filter_map]
  rfl

omit [MeasurableSpace ι] in
private theorem query_eq_queryFromBits {far : X → X → Prop} [DecidableRel far] (g : ι → X → Y)
    {L : ℕ} (s : Fin L → ι) (T : ℕ) (P : List X) (q : X) :
    query g far s T P q =
      queryFromBits far T P q (fun j i => decide (g (s j) P[i] = g (s j) q)) := by
  rw [query, queryFromBits, candidates_eq_candidatesFromBits]

private theorem measurableSet_collBits_eq (g : ι → X → Y) (L : ℕ) (P : List X) (q : X)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (b : Fin L → Fin P.length → Bool) :
    MeasurableSet {s : Fin L → ι | ∀ j i, decide (g (s j) P[i] = g (s j) q) = b j i} := by
  have hset : {s : Fin L → ι | ∀ j i, decide (g (s j) P[i] = g (s j) q) = b j i} =
      ⋂ j : Fin L, ⋂ i : Fin P.length,
        (fun s : Fin L → ι => s j) ⁻¹'
          (if b j i then {a | g a P[i] = g a q} else {a | g a P[i] = g a q}ᶜ) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    refine forall_congr' fun j => forall_congr' fun i => ?_
    cases b j i <;> simp
  rw [hset]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => measurable_pi_apply j ?_
  cases b j i
  · exact (hmeas P[i] (List.getElem_mem _)).compl
  · exact hmeas P[i] (List.getElem_mem _)

/-- Every preimage of `query g far · T P q` is measurable whenever each per-point collision event
`{i | g i x = g i q}` is measurable (no measurable space on `X` is needed, since `query` depends
on the seed vector only through a finite Boolean collision matrix). -/
theorem measurableSet_preimage_query {far : X → X → Prop} [DecidableRel far] (g : ι → X → Y)
    (L T : ℕ) (P : List X) (q : X) (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (S : Set (Option X)) :
    MeasurableSet {s : Fin L → ι | query g far s T P q ∈ S} := by
  have hset : {s : Fin L → ι | query g far s T P q ∈ S} =
      ⋃ (b : Fin L → Fin P.length → Bool) (_ : queryFromBits far T P q b ∈ S),
        {s | ∀ j i, decide (g (s j) P[i] = g (s j) q) = b j i} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hs
      refine ⟨fun j i => decide (g (s j) P[i] = g (s j) q), ?_, fun _ _ => rfl⟩
      rwa [← query_eq_queryFromBits]
    · rintro ⟨b, hb, hs⟩
      rw [query_eq_queryFromBits]
      have hbeq : (fun j i => decide (g (s j) P[i] = g (s j) q)) = b :=
        funext fun j => funext fun i => hs j i
      rwa [hbeq]
  rw [hset]
  exact MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => measurableSet_collBits_eq g L P q hmeas b

/-- The query-failure event `{s | query g far s T P q = none}` is measurable. -/
theorem measurableSet_query_eq_none {far : X → X → Prop} [DecidableRel far] (g : ι → X → Y)
    (L T : ℕ) (P : List X) (q : X) (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q}) :
    MeasurableSet {s : Fin L → ι | query g far s T P q = none} :=
  measurableSet_preimage_query g L T P q hmeas {none}

/-- `s ↦ query g far s T P q` is measurable for any measurable space on `Option X`. -/
theorem measurable_query [MeasurableSpace (Option X)] {far : X → X → Prop} [DecidableRel far]
    (g : ι → X → Y) (L T : ℕ) (P : List X) (q : X)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q}) :
    Measurable (fun s : Fin L → ι => query g far s T P q) :=
  fun S _ => measurableSet_preimage_query g L T P q hmeas S

/-- Every preimage of `queryRepeat g far · T P q` is measurable whenever each per-point collision
event `{i | g i x = g i q}` is measurable. -/
theorem measurableSet_preimage_queryRepeat {far : X → X → Prop} [DecidableRel far] (g : ι → X → Y)
    (R L T : ℕ) (P : List X) (q : X) (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (S : Set (Option X)) :
    MeasurableSet {s : Fin R → Fin L → ι | queryRepeat g far s T P q ∈ S} := by
  have hset : {s : Fin R → Fin L → ι | queryRepeat g far s T P q ∈ S} =
      ⋃ (B : Fin R → Fin L → Fin P.length → Bool)
        (_ : ((List.finRange R).findSome? fun r => queryFromBits far T P q (B r)) ∈ S),
        Set.pi Set.univ fun r =>
          {t : Fin L → ι | ∀ j i, decide (g (t j) P[i] = g (t j) q) = B r j i} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, true_implies,
      exists_prop]
    constructor
    · intro hs
      refine ⟨fun r j i => decide (g (s r j) P[i] = g (s r j) q), ?_, fun _ _ _ => rfl⟩
      simpa only [queryRepeat, query_eq_queryFromBits] using hs
    · rintro ⟨B, hB, hs⟩
      rw [queryRepeat]
      have hBeq : (fun r => query g far (s r) T P q) = fun r => queryFromBits far T P q (B r) :=
        funext fun r => by
          rw [query_eq_queryFromBits]
          exact congrArg (queryFromBits far T P q) (funext fun j => funext fun i => hs r j i)
      simpa only [hBeq] using hB
  rw [hset]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iUnion fun _ =>
    MeasurableSet.univ_pi fun r => measurableSet_collBits_eq g L P q hmeas (B r)

/-- The repeated-query failure event `{s | queryRepeat g far s T P q = none}` is measurable. -/
theorem measurableSet_queryRepeat_eq_none {far : X → X → Prop} [DecidableRel far] (g : ι → X → Y)
    (R L T : ℕ) (P : List X) (q : X) (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q}) :
    MeasurableSet {s : Fin R → Fin L → ι | queryRepeat g far s T P q = none} :=
  measurableSet_preimage_queryRepeat g R L T P q hmeas {none}

/-- `s ↦ queryRepeat g far s T P q` is measurable for any measurable space on `Option X`. -/
theorem measurable_queryRepeat [MeasurableSpace (Option X)] {far : X → X → Prop} [DecidableRel far]
    (g : ι → X → Y) (R L T : ℕ) (P : List X) (q : X)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q}) :
    Measurable (fun s : Fin R → Fin L → ι => queryRepeat g far s T P q) :=
  fun S _ => measurableSet_preimage_queryRepeat g R L T P q hmeas S

/-! ### Probabilistic failure and reporting steps -/

/-- A list count of far colliding candidates in a single table is measurable and bounded in
expectation by `P.length * ENNReal.ofReal P₂`. -/
private theorem measurable_and_lintegral_table_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) (P : List X) (q : X)
    {P₂ : ℝ} (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) (j : Fin L) :
    Measurable (fun s : Fin L → ι =>
        ((P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ s, ((P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) : ℕ) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin L => ν) ≤ P.length * ENNReal.ofReal P₂ := by
  refine measurable_and_lintegral_countP_le (Measure.pi fun _ : Fin L => ν)
    (fun s x => g (s j) x = g (s j) q ∧ far x q) (ENNReal.ofReal P₂) P (fun x hx => ?_)
    (fun x hx => ?_) <;> by_cases hxf : far x q
  · simpa [hxf, Set.preimage] using
      measurable_pi_apply (X := fun _ : Fin L => ι) j (hmeas x hx)
  · simp [hxf]
  · have hset : {s : Fin L → ι | g (s j) x = g (s j) q ∧ far x q} =
        Set.pi Set.univ fun k : Fin L => if k = j then {i | g i x = g i q} else Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, hxf, and_true]
      exact ⟨fun hs k => by split_ifs with h <;> simp [h, hs], fun h => by simpa using h j⟩
    simp only [hset, Measure.pi_pi, apply_ite (fun s => ν s), measure_univ, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hfar x hx hxf))
  · simp [hxf]

/-- Expected far-candidate step for probability-measure seeds on unbucketed `candidates` (#3361):
over `L` independent table seeds, the expected number of far colliding candidates is at most
`L * |P| * P₂`. -/
theorem lintegral_pi_countP_candidates_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) (P : List X) (q : X)
    {P₂ : ℝ} (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) :
    Measurable (fun s : Fin L → ι =>
        (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ s, (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin L => ν) ≤ L * (P.length * ENNReal.ofReal P₂) := by
  simp only [countP_candidates, Nat.cast_sum]
  have htab := measurable_and_lintegral_table_le (far := far) ν g L P q hmeas hfar
  refine ⟨Finset.measurable_sum _ fun j _ => (htab j).1, ?_⟩
  rw [lintegral_finsetSum _ fun j _ => (htab j).1]
  exact (Finset.sum_le_sum fun j _ => (htab j).2).trans_eq (by simp)

/-- Probabilistic query-failure step for probability-measure seeds on unbucketed point-set filtering
(after [IndykMotwani1998]; not a bucketed sublinear near-neighbour data structure, #3361): with `L`
independent tables drawn from `ν` and stop limit `T > 0`, `query` returns `none` with probability at
most `(1 - P₁) ^ L + L * |P| * P₂ / T`. -/
theorem measureReal_query_eq_none_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) {T : ℕ} (hT : 0 < T)
    {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P) (hnf : ¬ far x₀ q) {P₁ P₂ : ℝ}
    (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hP₁ : P₁ ≤ measureCollisionProb ν g x₀ q) (hP₂ : 0 ≤ P₂)
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) :
    (Measure.pi fun _ : Fin L => ν).real {s | query g far s T P q = none} ≤
      (1 - P₁) ^ L + L * P.length * P₂ / T := by
  set μ := Measure.pi fun _ : Fin L => ν
  set A : Set (Fin L → ι) := Set.pi Set.univ fun _ : Fin L => {i | g i x₀ = g i q}ᶜ
  set f : (Fin L → ι) → ℝ≥0∞ := fun s =>
    (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)
  set B : Set (Fin L → ι) := {s | (T : ℝ≥0∞) ≤ f s}
  have hsub : {s | query g far s T P q = none} ⊆ A ∪ B := by
    intro s hs
    by_cases hj : ∃ j, g (s j) x₀ = g (s j) q
    · exact Or.inr (show (T : ℝ≥0∞) ≤ f s from Nat.cast_le.2 (le_countP_candidates hx₀ hnf hj hs))
    · exact Or.inl fun j _ hj' => hj ⟨j, hj'⟩
  have hA : μ A = ν {i | g i x₀ = g i q}ᶜ ^ L := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hfm, hfl⟩ := lintegral_pi_countP_candidates_le ν g L P q hmeas hfar
  have hB : μ B ≤ L * (P.length * ENNReal.ofReal P₂) / T := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hT.ne'))
      (Or.inl (ENNReal.natCast_ne_top T)), mul_comm]
    exact (mul_meas_ge_le_lintegral hfm (T : ℝ≥0∞)).trans hfl
  have hcompl : (ν {i | g i x₀ = g i q}ᶜ).toReal = 1 - measureCollisionProb ν g x₀ q := by
    rw [← measureReal_def, probReal_compl_eq_one_sub (hmeas x₀ hx₀), measureCollisionProb]
  have hBfin : L * (P.length * ENNReal.ofReal P₂) / (T : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))
      (by exact_mod_cast hT.ne')
  have hle : μ {s | query g far s T P q = none} ≤
      ν {i | g i x₀ = g i q}ᶜ ^ L + L * (P.length * ENNReal.ofReal P₂) / T :=
    (measure_mono hsub).trans ((measure_union_le A B).trans (add_le_add hA.le hB))
  ennreal_to_real at hle
  refine hle.trans ?_
  rw [hcompl, ← mul_assoc]
  have h1 := sub_nonneg.2 (measureCollisionProb_le_one ν g x₀ q)
  gcongr

/-- Probabilistic AND-table query-failure step for probability-measure seeds on unbucketed
point-set filtering (after [IndykMotwani1998]; #3361):
`(1 - p₁ ^ k) ^ L + L * |P| * p₂ ^ k / T`. -/
theorem measureReal_query_andHash_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 ≤ p₂)
    (hp : p₂ < p₁) (k L : ℕ) {T : ℕ} (hT : 0 < T) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin k => seed).real
        {s | query (andHash hash k) far s T P q = none} ≤
      (1 - p₁ ^ k) ^ L + L * P.length * p₂ ^ k / T := by
  have hk := h.measureAnd (hp₂.trans hp.le) k
  exact measureReal_query_eq_none_le _ _ L hT hx₀ (h.not_far hp hnear)
    (fun x hx => measurableSet_andHash_eq hash k (hmeas x hx))
    (hk.le_of_near x₀ q hnear) (pow_nonneg hp₂ k) fun x _ hx => hk.le_of_far x q hx

/-- Probabilistic query-failure step with explicit parameters for probability-measure seeds on
unbucketed point-set filtering (after [HarPeledIndykMotwani2012], Theorem 3.4; not a bucketed
sublinear near-neighbour data structure, #3361): with `k = numHashes |P| p₂`,
`L = numTables |P| p₁ p₂`, and stop limit `T = 3 * L`, `query` returns `none` with probability at
most `exp (-1) + 1 / 3`. -/
theorem measureReal_query_numTables_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
        Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | query (andHash hash (numHashes P.length p₂)) far s (3 * numTables P.length p₁ p₂)
          P q = none} ≤ Real.exp (-1) + 1 / 3 := by
  obtain ⟨hL, hnum⟩ := numTables_failure_bound_le (List.length_pos_of_mem hx₀) hp₂ hp₂₁ hp₁
  refine (measureReal_query_andHash_eq_none_le h hp₂.le hp₂₁ (numHashes P.length p₂)
    (numTables P.length p₁ p₂) (by omega) hx₀ hmeas hnear).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnum

/-- Positive `(c, r)`-near-neighbour reporting step for probability-measure seeds on unbucketed
point-set filtering (#3361): under the hypotheses of `measureReal_query_numTables_eq_none_le`,
`query` returns some point `x ∈ P` with `¬ far x q` with probability at least
`1 - (e⁻¹ + 1 / 3) > 0` (by `exp_neg_one_add_one_third_lt_one`). -/
theorem one_sub_le_measureReal_query_numTables_eq_some {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    1 - (Real.exp (-1) + 1 / 3) ≤
      (Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
          Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | ∃ x ∈ P, ¬ far x q ∧
          query (andHash hash (numHashes P.length p₂)) far s
            (3 * numTables P.length p₁ p₂) P q = some x} := by
  have hset : {s : Fin (numTables P.length p₁ p₂) → Fin (numHashes P.length p₂) → ι |
      ∃ x ∈ P, ¬ far x q ∧
        query (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = some x} =
      {s | query (andHash hash (numHashes P.length p₂)) far s
        (3 * numTables P.length p₁ p₂) P q = none}ᶜ :=
    Set.ext fun _ => exists_query_eq_some_iff
  have hm := measurableSet_query_eq_none (far := far) (andHash hash (numHashes P.length p₂))
    (numTables P.length p₁ p₂) (3 * numTables P.length p₁ p₂) P q
    (fun x hx => measurableSet_andHash_eq hash _ (hmeas x hx))
  rw [hset, probReal_compl_eq_one_sub hm]
  linarith [measureReal_query_numTables_eq_none_le h hp₂ hp₂₁ hp₁ hx₀ hmeas hnear]

/-- Under product probability-measure seeds, `R` independent instances of the unbucketed `query`
model all return `none` with the `R`-th power of a single instance's failure probability
(#3361). -/
theorem measureReal_queryRepeat_eq_none {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (R L T : ℕ) (P : List X) (q : X) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin L => ν).real
        {s | queryRepeat g far s T P q = none} =
      ((Measure.pi fun _ : Fin L => ν).real {s | query g far s T P q = none}) ^ R := by
  have hset : {s : Fin R → Fin L → ι | queryRepeat g far s T P q = none} =
      Set.pi Set.univ fun _ : Fin R => {t | query g far t T P q = none} :=
    Set.ext fun s => by simp [queryRepeat_eq_none_iff]
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def]

/-- Probabilistic repetition step for probability-measure seeds on unbucketed point-set filtering
(#3361): `R` independent instances of `query` all return `none` with probability at most
`(e⁻¹ + 1 / 3) ^ R`. -/
theorem measureReal_queryRepeat_numTables_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) (R : ℕ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
        Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = none} ≤
      (Real.exp (-1) + 1 / 3) ^ R := by
  rw [measureReal_queryRepeat_eq_none]
  exact pow_le_pow_left₀ measureReal_nonneg
    (measureReal_query_numTables_eq_none_le h hp₂ hp₂₁ hp₁ hx₀ hmeas hnear) R

/-- `δ`-target repetition amplification for probability-measure seeds on unbucketed point-set
filtering (#3361): for any `δ > 0`, `numRepeats δ` independent query instances all return `none`
with probability at most `δ`. -/
theorem measureReal_queryRepeat_numRepeats_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin (numRepeats δ) => Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
        Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = none} ≤ δ :=
  (measureReal_queryRepeat_numTables_eq_none_le h hp₂ hp₂₁ hp₁ (numRepeats δ) hx₀ hmeas
    hnear).trans (pow_numRepeats_le hδ)

/-- Positive `δ`-target reporting bound for probability-measure seeds on unbucketed point-set
filtering (#3361): for any `δ > 0`, `numRepeats δ` independent query instances return some point
`x ∈ P` with `¬ far x q` with probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_queryRepeat_numRepeats_eq_some {near far : X → X → Prop}
    [DecidableRel far] {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y}
    {p₁ p₂ : ℝ} (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂)
    (hp₂ : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {δ : ℝ} (hδ : 0 < δ) {P : List X} {q x₀ : X}
    (hx₀ : x₀ ∈ P) (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    1 - δ ≤
      (Measure.pi fun _ : Fin (numRepeats δ) =>
          Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
            Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | ∃ x ∈ P, ¬ far x q ∧
          queryRepeat (andHash hash (numHashes P.length p₂)) far s
            (3 * numTables P.length p₁ p₂) P q = some x} := by
  have hset : {s : Fin (numRepeats δ) → Fin (numTables P.length p₁ p₂) →
        Fin (numHashes P.length p₂) → ι |
      ∃ x ∈ P, ¬ far x q ∧
        queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = some x} =
      {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
        (3 * numTables P.length p₁ p₂) P q = none}ᶜ :=
    Set.ext fun _ => exists_queryRepeat_eq_some_iff
  have hm := measurableSet_queryRepeat_eq_none (far := far) (andHash hash (numHashes P.length p₂))
    (numRepeats δ) (numTables P.length p₁ p₂) (3 * numTables P.length p₁ p₂) P q
    (fun x hx => measurableSet_andHash_eq hash _ (hmeas x hx))
  rw [hset, probReal_compl_eq_one_sub hm]
  linarith [measureReal_queryRepeat_numRepeats_eq_none_le h hp₂ hp₂₁ hp₁ hδ hx₀ hmeas hnear]

end Cslib.DataStructure.NearNeighbor
