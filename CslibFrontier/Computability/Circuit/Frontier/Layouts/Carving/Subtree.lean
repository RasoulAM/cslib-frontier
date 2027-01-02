/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.LevelZero
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.OffMedian
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Foundations.Probability.WeightedSecondMoment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Symmetric subset bisections (depths two through five) and leaf peeling

Once a subset `Y ⊆ V` of a finite loopless cubic multigraph `G` has size at most `(11 / 25) |V|`
and edge cut at most `β |V|` (with `β ≥ 134 / 1000`), four rounds of symmetric (`t = 0`) Gaussian
bisections on `G` (`bisect_subset_zero`) halve piece sizes below `(3 / 100) |V|` while keeping
every intermediate cut at most `β |V|`. At that point `BinTree.ofSet` peels individual vertices
one by one, with every subtree edge cut bounded by `3 |S| ≤ 3 |Y| ≤ β |V|`.

## Main definitions

* `Cslib.Circuits.Frontier.Carving.HasBoundedBinTree`: predicate asserting that an optional binary
  partition tree partitions `Y` (or is `none` when `Y = ∅`) with every subtree edge cut bounded
  by `C`.

## Main results

* `Cslib.Circuits.Frontier.Carving.bisect_subset_zero`: single-step symmetric (`t = 0`) Gaussian
  bisection of any subset `Y ⊆ V`.
* `Cslib.Circuits.Frontier.Carving.joinOpt_isPartition_cut`: joining two `HasBoundedBinTree`
  subtrees for disjoint subsets `Y₁` and `Y₂` preserves the cut bound when `|G.edgeCut Y| ≤ C`.
* `Cslib.Circuits.Frontier.Carving.exists_binTree_of_subset`: four rounds of `t = 0` subset
  bisection followed by leaf peeling yield a `HasBoundedBinTree` for every subset `Y` of size at
  most `(11 / 25) |V|` and cut at most `β |V|`.

## Implementation notes

`HasBoundedBinTree` is kept unexposed with `@[simp]` lemmas `hasBoundedBinTree_none_iff` and
`hasBoundedBinTree_some_iff`. The recursive size schedule `stepAlpha` remains private behind the
four-round public endpoint `exists_binTree_of_subset`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

open SimpleGraph (closedBall)

namespace Cslib.Circuits.Frontier.Carving

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-! ### Single-step `t = 0` subset bisection on `G` -/

section SubsetBisection

variable {V E : Type*}

/-- The number of indices in `F` whose event holds at `ω`, as a sum of indicators over `F`. -/
private theorem ncard_mem_and_eq_sum_indicator {κ Ω : Type*} (F : Finset κ) (A : κ → Set Ω)
    (ω : Ω) : ({k | k ∈ F ∧ ω ∈ A k}.ncard : ℝ) = ∑ k ∈ F, (A k).indicator (1 : Ω → ℝ) ω := by
  classical
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [← ncard_coe_finset, Finset.coe_filter]

/-- Simultaneous second-moment concentration on a subset `Y ⊆ V` for vertex membership in
`lowSide`, external boundary endpoints in `lowSide`, and straddling vertices in `Y`. -/
private theorem exists_subset_bisection_sample [Fintype V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (q : ℝ) (R : ℕ)
    {η : ℝ} (hη : 0 < η)
    (large : 5 * (vertexOverlap 3 (R + 1) : ℝ) / η ^ 2 < Nat.card V)
    (Y : Set V) [Fintype Y] [Fintype (G.edgeCut Y)] :
    ∃ ω : V → ℝ,
      ω ∉ weightedDeviation (Measure.pi fun _ : V => gaussianReal 0 1) Y.toFinset 1
        (fun v => {ω | v ∈ lowSide G (edgeScore G q R ω) 0}) (η * Nat.card V) ∧
      ω ∉ weightedDeviation (Measure.pi fun _ : V => gaussianReal 0 1) (G.edgeCut Y).toFinset 1
        (fun e => {ω | endIn G Y e ∈ lowSide G (edgeScore G q R ω) 0}) (η * Nat.card V) ∧
      ω ∉ weightedDeviation (Measure.pi fun _ : V => gaussianReal 0 1) Y.toFinset 1
        (fun v => straddleEvent G q R 0 v) (η * Nat.card V) := by
  classical
  have := Fintype.ofFinite E
  set h : ℝ := (Nat.card V : ℝ)
  have hh_pos : 0 < h := lt_of_le_of_lt (by positivity) large
  have hdeg : G.MaxDegreeLE 3 := fun v => (h3 v).le
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  set c : ℝ := η * h
  set D := vertexOverlap 3 (R + 1)
  have hR_sub (v : V) :
      closedBall G.toSimpleGraph v (R + 1) ⊆ closedBall G.toSimpleGraph v (R + 1 + 1) :=
    fun _ (hz : G.toSimpleGraph.edist v _ ≤ _) => hz.trans (Nat.cast_le.mpr (Nat.le_succ _))
  set Fv := Y.toFinset
  set Fe := (G.edgeCut Y).toFinset
  -- Second-moment deviation bounds for the three local event families.
  have hdev_V (A : V → Set (V → ℝ)) (hAm : ∀ v ∈ Fv, MeasurableSet (A v))
      (hAd : ∀ v ∈ Fv, DependsOn (· ∈ A v) (closedBall G.toSimpleGraph v (R + 1 + 1))) :
      P.real (weightedDeviation P Fv 1 A c) ≤ (Fv.card : ℝ) * 1 ^ 2 * D / c ^ 2 :=
    measureReal_weightedDeviation_le Fv hAm (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
      (fun v => closedBall G.toSimpleGraph v (R + 1 + 1)) hAd
      (fun v _ => (Finset.card_le_card (Finset.filter_subset_filter _ Fv.subset_univ)).trans
        (card_not_disjoint_closedBall_le hdeg (by norm_num) (R + 1) v)) (by positivity)
  have hdevV := hdev_V (fun v => {ω | v ∈ lowSide G (edgeScore G q R ω) 0})
    (fun v _ => measurableSet_lowSide G q R 0 v)
    (fun v _ _ _ hω => dependsOn_lowSide G q R 0 v fun z hz => hω z (hR_sub v hz))
  have hdevE := measureReal_weightedDeviation_le
    (μ := fun _ : V => gaussianReal 0 1) (w := 1) (W := 1) (c := c) (D := D) Fe
    (A := fun e => {ω | endIn G Y e ∈ lowSide G (edgeScore G q R ω) 0})
    (fun e _ => measurableSet_lowSide G q R 0 (endIn G Y e))
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun e => closedBall G.toSimpleGraph (G.src e) (R + 1 + 1))
    (fun e _ _ _ hω => dependsOn_lowSide G q R 0 (endIn G Y e) fun z hz => hω z
      ((endIn_eq_src_or_tgt G Y e).elim (fun h => hR_sub _ (h ▸ hz))
        (fun h => closedBall_tgt_subset e (R + 1) (h ▸ hz))))
    (fun e _ => (Finset.card_le_card (Finset.filter_subset_filter _ Fe.subset_univ)).trans
      (card_not_disjoint_closedBall_src_le hdeg (R + 1) e)) (by positivity)
  have hdevS := hdev_V (fun v => straddleEvent G q R 0 v)
    (fun v _ => measurableSet_straddleEvent q R 0 v)
    (fun v _ _ _ hω => dependsOn_straddleEvent q R 0 v fun z hz => hω z (hR_sub v hz))
  have hFv_le : (Fv.card : ℝ) ≤ h :=
    Set.ncard_eq_toFinset_card' Y ▸ Nat.cast_le.mpr (ncard_le_card Y)
  have hFe_le : (Fe.card : ℝ) ≤ 3 / 2 * h := by
    have h2r := (Nat.mul_le_mul_left 2 (ncard_le_card (G.edgeCut Y))).trans
      (two_mul_card_edges_eq_cubic hloop h3).le
    rw [← Set.ncard_eq_toFinset_card']
    cast_linarith only [h2r, (rfl : h = (Nat.card V : ℝ))]
  have h72 : 7 / 2 * (D : ℝ) / η ^ 2 < h := by
    refine lt_of_le_of_lt ?_ large
    gcongr
    norm_num
  obtain ⟨ω, hω⟩ := exists_notMem_of_measureReal_lt_one (((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hdevV hdevE)) hdevS)).trans_lt
    (by
      calc _ ≤ 7 / 2 * D * h / c ^ 2 := by
            rw [one_pow, mul_one, mul_one, ← add_div, ← add_div]
            gcongr
            nlinarith only [hFv_le, hFe_le, (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
        _ < 1 := mul_div_mul_sq_lt_one hη.ne' hh_pos h72))
  obtain ⟨⟨hωV, hωE⟩, hωS⟩ := by simpa only [mem_union, not_or] using hω
  exact ⟨ω, hωV, hωE, hωS⟩

/-- Expected half-mass for any finite family of `t = 0` `lowSide` vertex events. -/
private theorem sum_measureReal_lowSide_zero {κ : Type*} [Fintype V] [Finite E]
    {G : Multigraph V E} (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) (F : Finset κ) (f : κ → V) :
    ∑ k ∈ F, (Measure.pi fun _ : V => gaussianReal 0 1).real
        {ω | f k ∈ lowSide G (edgeScore G q R ω) 0} =
      1 / 2 * (F.card : ℝ) := by
  have hp (k : κ) : (Measure.pi fun _ : V => gaussianReal 0 1).real
      {ω | f k ∈ lowSide G (edgeScore G q R ω) 0} = 1 / 2 :=
    measureReal_lowSide_zero_eq_half hloop (fun v => (h3 v).le) hq (by linarith only [hρ₀]) hρ
      (h3 (f k))
  simp_rw [hp, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Single-step `t = 0` subset bisection on `G`.** Any subset `Y ⊆ V` of a large loopless cubic
multigraph `G` admits a `BoundedBisection` `Y = Y₁ ⊔ Y₂` with `|Yᵢ| ≤ |Y| / 2 + η |V|` and
`|G.edgeCut Yᵢ| ≤ straddleBound ρ₀ * |Y| + |G.edgeCut Y| / 2 + 2 η |V|`. -/
theorem bisect_subset_zero [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    {η : ℝ} (hη : 0 < η)
    (large : 5 * (vertexOverlap 3 (R + 1) : ℝ) / η ^ 2 < Nat.card V) (Y : Set V) :
    ∃ Y₁ Y₂ : Set V, BoundedBisection G Y
      (1 / 2 * (Y.ncard : ℝ) + η * Nat.card V)
      (straddleBound ρ₀ * (Y.ncard : ℝ) + 1 / 2 * ((G.edgeCut Y).ncard : ℝ) + 2 * η * Nat.card V)
      Y₁ Y₂ := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  set h : ℝ := (Nat.card V : ℝ)
  set P := Measure.pi fun _ : V => gaussianReal 0 1
  set c : ℝ := η * h
  set Fv := Y.toFinset
  set Fe := (G.edgeCut Y).toFinset
  let Av : V → Set (V → ℝ) := fun v => {ω | v ∈ lowSide G (edgeScore G q R ω) 0}
  let Ae : E → Set (V → ℝ) := fun e => {ω | endIn G Y e ∈ lowSide G (edgeScore G q R ω) 0}
  let As : V → Set (V → ℝ) := fun v => straddleEvent G q R 0 v
  obtain ⟨ω, hωV, hωE, hωS⟩ := exists_subset_bisection_sample hloop h3 q R hη large Y
  simp only [weightedDeviation, mem_ofPred_eq, not_le, Pi.one_apply, one_mul] at hωV hωE hωS
  set L0 := lowSide G (edgeScore G q R ω) 0
  set Y₁ := Y ∩ L0
  set Y₂ := Y \ L0
  have hdisjY : Disjoint Y₁ Y₂ := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hunionY : Y₁ ∪ Y₂ = Y := inter_union_sdiff Y L0
  -- Vertex and boundary balance via `t = 0` half-mass concentration.
  have hv_abs : |(Y₁.ncard : ℝ) - 1 / 2 * (Y.ncard : ℝ)| < c := by
    have hY₁ : Y₁ = {v | v ∈ Fv ∧ ω ∈ Av v} := by
      ext v
      simp [Y₁, L0, Fv, Av]
    have hmeanV : ∑ v ∈ Fv, P.real (Av v) = 1 / 2 * (Y.ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card']
      exact sum_measureReal_lowSide_zero hloop h3 hq hρ₀ hρ Fv id
    rwa [hY₁, ncard_mem_and_eq_sum_indicator, ← hmeanV]
  have he_abs : |({e ∈ G.edgeCut Y | endIn G Y e ∈ Y₁}.ncard : ℝ) -
      1 / 2 * ((G.edgeCut Y).ncard : ℝ)| < c := by
    have hE₁ : {e ∈ G.edgeCut Y | endIn G Y e ∈ Y₁} = {e | e ∈ Fe ∧ ω ∈ Ae e} := by
      ext e
      simp only [Fe, Set.mem_toFinset, mem_ofPred_eq, Y₁, mem_inter_iff, Ae, L0]
      exact ⟨fun ⟨he, _, hl⟩ => ⟨he, hl⟩, fun ⟨he, hl⟩ => ⟨he, endIn_mem he, hl⟩⟩
    have hmeanE : ∑ e ∈ Fe, P.real (Ae e) = 1 / 2 * ((G.edgeCut Y).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card']
      exact sum_measureReal_lowSide_zero hloop h3 hq hρ₀ hρ Fe (endIn G Y)
    rwa [hE₁, ncard_mem_and_eq_sum_indicator, ← hmeanE]
  -- Internal cut of `Y` between `Y₁` and `Y₂` injects into `{v ∈ Y | G.EdgeStraddles ... 0 v}`.
  have hint_cut_le : ((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard ≤
      {v : V | v ∈ Y ∧ ω ∈ As v}.ncard := by
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    have hsub : Subtype.val '' (G.induce Y).edgeCut {x : Y | x.val ∈ Y₁} ⊆
        {e ∈ G.edgeCut L0 | G.src e ∈ Y ∧ G.tgt e ∈ Y} := by
      rintro _ ⟨⟨e, hsY, htY⟩, heCut, rfl⟩
      change ¬(G.src e ∈ Y₁ ↔ G.tgt e ∈ Y₁) at heCut
      simp only [Y₁, mem_inter_iff, hsY, htY, true_and] at heCut
      exact ⟨heCut, hsY, htY⟩
    exact ((ncard_le_ncard hsub (toFinite _)).trans
      (ncard_edgeCut_inter_le_straddling (G := G) (D := Y) (S := L0)
        (fun v _ => h3 v) (edgeScore G q R ω) 0 fun _ _ => Iff.rfl))
  have hstrad_Y : ({v : V | v ∈ Y ∧ ω ∈ As v}.ncard : ℝ) ≤
      straddleBound ρ₀ * (Y.ncard : ℝ) + c := by
    have hmeanS : ∑ v ∈ Fv, P.real (As v) ≤ straddleBound ρ₀ * (Y.ncard : ℝ) :=
      (Finset.sum_le_sum fun v _ => measureReal_straddleEvent_le hloop h3 hq hρ₀ hρ 0 v).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', mul_comm])
    have hY : {v : V | v ∈ Y ∧ ω ∈ As v} = {v | v ∈ Fv ∧ ω ∈ As v} := by
      simp only [Fv, Set.mem_toFinset]
    rw [hY, ncard_mem_and_eq_sum_indicator]
    linarith only [(abs_lt.mp hωS).2, hmeanS]
  have hint_cut_compl : ((G.induce Y).edgeCut {x : Y | x.val ∈ Y₂}).ncard =
      ((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard := by
    have hcompl : {x : Y | x.val ∈ Y₂} = {x : Y | x.val ∈ Y₁}ᶜ := by
      ext x
      simp [Y₁, Y₂]
    rw [hcompl, (G.induce Y).edgeCut_compl]
  have hint_real : (((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard : ℝ) ≤
      straddleBound ρ₀ * (Y.ncard : ℝ) + c :=
    (Nat.cast_le.mpr hint_cut_le).trans hstrad_Y
  obtain ⟨hY₁_le, hY₂_le⟩ := le_half_add_of_abs_lt (ncard_eq_sub_of_union hdisjY hunionY) hv_abs
  obtain ⟨hE₁_le, hE₂_le⟩ :=
    le_half_add_of_abs_lt (ncard_edgeCut_endIn_eq_sub hdisjY hunionY) he_abs
  have cut_side {Z : Set V} (hZ : Z ⊆ Y)
      (hint : ((G.induce Y).edgeCut {x : Y | x.val ∈ Z}).ncard =
        ((G.induce Y).edgeCut {x : Y | x.val ∈ Y₁}).ncard)
      (hbd : ({e ∈ G.edgeCut Y | endIn G Y e ∈ Z}.ncard : ℝ) ≤
        1 / 2 * ((G.edgeCut Y).ncard : ℝ) + c) :
      ((G.edgeCut Z).ncard : ℝ) ≤
        straddleBound ρ₀ * (Y.ncard : ℝ) + 1 / 2 * ((G.edgeCut Y).ncard : ℝ) +
          2 * η * Nat.card V := by
    rw [ncard_edgeCut_sub_cast_eq hZ, hint]
    linarith only [hint_real, hbd, (rfl : c = η * (Nat.card V : ℝ))]
  exact ⟨Y₁, Y₂,
    { disjoint := hdisjY
      union_eq := hunionY
      left_card_le := hY₁_le
      right_card_le := hY₂_le
      left_edgeCut_le := cut_side inter_subset_left rfl hE₁_le
      right_edgeCut_le := cut_side sdiff_subset hint_cut_compl hE₂_le }⟩

end SubsetBisection

/-! ### Bounded binary partition trees and leaf peeling -/

section BinTreePeeling

variable {V E : Type*}

/-- An optional binary partition tree `o` partitions `Y` (or is `none` when `Y = ∅`), with every
subtree edge cut in `G` bounded by `C`. The finite edge type ensures that natural cardinalities
count every cut edge. -/
-- Finiteness restricts the public domain; `ncard` itself does not require it.
@[nolint unusedArguments]
def HasBoundedBinTree [Finite E] (G : Multigraph V E) (C : ℝ) (Y : Set V) :
    Option (BinTree V) → Prop
  | none => Y = ∅
  | some t => t.IsPartition Y ∧ ∀ S, t.IsSubtreeSet S → ((G.edgeCut S).ncard : ℝ) ≤ C

/-- `HasBoundedBinTree` at `none` asserts that `Y` is empty. -/
@[simp] theorem hasBoundedBinTree_none_iff [Finite E] {G : Multigraph V E} {C : ℝ} {Y : Set V} :
    HasBoundedBinTree G C Y none ↔ Y = ∅ := by
  rfl

/-- `HasBoundedBinTree` at `some t` asserts `t.IsPartition Y` and the subtree cut bound `C`. -/
@[simp] theorem hasBoundedBinTree_some_iff [Finite E] {G : Multigraph V E} {C : ℝ} {Y : Set V}
    {t : BinTree V} :
    HasBoundedBinTree G C Y (some t) ↔
      t.IsPartition Y ∧ ∀ S, t.IsSubtreeSet S → ((G.edgeCut S).ncard : ℝ) ≤ C := by
  rfl

private theorem HasBoundedBinTree.toIsPartition [Finite E] {G : Multigraph V E} {C : ℝ} {Y : Set V}
    {o : Option (BinTree V)} :
    HasBoundedBinTree G C Y o → match o with | none => Y = ∅ | some t => t.IsPartition Y := by
  cases o with
  | none => exact id
  | some _ => exact And.left

/-- Joins two `HasBoundedBinTree` trees for disjoint subsets `Y₁` and `Y₂` with subtree edge cuts
bounded by `C` into one for `Y = Y₁ ∪ Y₂`, given `|G.edgeCut Y| ≤ C`. -/
theorem joinOpt_isPartition_cut [Finite E] {G : Multigraph V E} {C : ℝ}
    {Y₁ Y₂ Y : Set V} (hdisj : Disjoint Y₁ Y₂) (hunion : Y₁ ∪ Y₂ = Y)
    (hcutY : ((G.edgeCut Y).ncard : ℝ) ≤ C) {o₁ o₂ : Option (BinTree V)}
    (ho₁ : HasBoundedBinTree G C Y₁ o₁) (ho₂ : HasBoundedBinTree G C Y₂ o₂) :
    HasBoundedBinTree G C Y (BinTree.joinOpt o₁ o₂) := by
  have hjoin := BinTree.joinOpt_spec hdisj ho₁.toIsPartition ho₂.toIsPartition
  cases hj : BinTree.joinOpt o₁ o₂ with
  | none =>
    rw [hj] at hjoin
    rwa [hasBoundedBinTree_none_iff, ← hunion]
  | some t =>
    rw [hj, hunion] at hjoin
    refine ⟨hjoin.1, fun S hS => ?_⟩
    rcases hjoin.2 S hS with rfl | ⟨t₁, ht₁, hs₁⟩ | ⟨t₂, ht₂, hs₂⟩
    · exact hcutY
    · rw [ht₁] at ho₁
      exact ho₁.2 S hs₁
    · rw [ht₂] at ho₂
      exact ho₂.2 S hs₂

/-- In a cubic multigraph, the edge cut of any finite subset `S` has at most `3 * |S|` edges. -/
private theorem ncard_edgeCut_le_three_mul [Finite V] [Finite E] {G : Multigraph V E}
    (h3 : ∀ v, (G.incidenceSet v).ncard = 3) (S : Set V) :
    (G.edgeCut S).ncard ≤ 3 * S.ncard := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite V
  have hsubE : G.edgeCut S ⊆ ⋃ v ∈ S, G.incidenceSet v := fun e he => by
    rw [mem_edgeCut] at he
    by_cases hs : G.src e ∈ S
    · exact mem_biUnion hs (Or.inl rfl)
    · have ht : G.tgt e ∈ S := by tauto
      exact mem_biUnion ht (Or.inr rfl)
  let fs := S.toFinset
  have hsubF : G.edgeCut S ⊆ ↑(fs.biUnion fun v => (G.incidenceSet v).toFinset) := by
    intro e he
    obtain ⟨v, hvS, hvinc⟩ := mem_iUnion₂.mp (hsubE he)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, Set.mem_toFinset.mpr hvS,
      Set.mem_toFinset.mpr hvinc⟩)
  refine (ncard_le_ncard hsubF (toFinite _)).trans ?_
  rw [ncard_coe_finset]
  refine Finset.card_biUnion_le.trans ?_
  have hsum3 : (∑ v ∈ fs, (G.incidenceSet v).toFinset.card) = 3 * S.ncard := by
    have hv3 (v : V) : (G.incidenceSet v).toFinset.card = 3 := by
      rw [← Set.ncard_eq_toFinset_card', h3 v]
    simp_rw [hv3]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Set.ncard_eq_toFinset_card']
  exact hsum3.le

/-- Piece-size schedule after `k` rounds of `t = 0` bisections with slack `1 / 10000`. -/
private noncomputable def stepAlpha : ℕ → ℝ → ℝ
  | 0, α => α
  | k + 1, α => stepAlpha k (α / 2 + 1 / 10000)

/-- Iterate `bisect_subset_zero` `k` times and finish with `BinTree.ofSet` leaf peeling. -/
private theorem exists_binTree_iter [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (hstrad : straddleBound ρ₀ ≤ 3 / 20)
    (large : 5 * (vertexOverlap 3 (R + 1) : ℝ) / (1 / 10000) ^ 2 < Nat.card V)
    {β : ℝ} (hβ : 134 / 1000 ≤ β) :
    ∀ (k : ℕ) {α : ℝ}, α ≤ 11 / 25 → 3 * stepAlpha k α ≤ β → ∀ (Y : Set V),
      (Y.ncard : ℝ) ≤ α * Nat.card V → ((G.edgeCut Y).ncard : ℝ) ≤ β * Nat.card V →
      ∃ o : Option (BinTree V), HasBoundedBinTree G (β * Nat.card V) Y o := by
  have hh_pos : (0 : ℝ) < Nat.card V := lt_of_le_of_lt (by positivity) large
  intro k
  induction k with
  | zero =>
    classical
    intro α _ hpeel Y hY _
    dsimp [stepAlpha] at hpeel
    refine ⟨BinTree.ofSet Y, ?_⟩
    have hspec := BinTree.ofSet_spec Y
    cases ho : BinTree.ofSet Y with
    | none =>
      rw [ho] at hspec
      exact hspec
    | some t =>
      rw [ho] at hspec
      refine ⟨hspec, fun S hS => ?_⟩
      have hsub : S ⊆ Y := hS.subset_leafSet.trans hspec.2.le
      have hcut_3S := ncard_edgeCut_le_three_mul h3 S
      have hS_le_Y := ncard_le_ncard hsub (toFinite Y)
      calc ((G.edgeCut S).ncard : ℝ) ≤ 3 * (Y.ncard : ℝ) := by cast_linarith only [hS_le_Y, hcut_3S]
        _ ≤ 3 * (α * Nat.card V) := by gcongr
        _ = (3 * α) * Nat.card V := by ring
        _ ≤ β * Nat.card V := mul_le_mul_of_nonneg_right hpeel hh_pos.le
  | succ k ih =>
    intro α hα hpeel Y hY hcutY
    obtain ⟨Y₁, Y₂, hbis⟩ :=
      bisect_subset_zero hloop h3 hq hρ₀ hρ (η := 1 / 10000) (by norm_num) large Y
    have hα' : α / 2 + 1 / 10000 ≤ 11 / 25 := by linarith
    have hcut_step {Z : Set V}
        (hcZ : ((G.edgeCut Z).ncard : ℝ) ≤
          straddleBound ρ₀ * (Y.ncard : ℝ) + 1 / 2 * ((G.edgeCut Y).ncard : ℝ) +
            2 * (1 / 10000) * Nat.card V) :
        ((G.edgeCut Z).ncard : ℝ) ≤ β * Nat.card V := by
      have h1 : straddleBound ρ₀ * (Y.ncard : ℝ) ≤ 3 / 20 * (α * Nat.card V) := by
        calc straddleBound ρ₀ * (Y.ncard : ℝ)
            ≤ 3 / 20 * (Y.ncard : ℝ) := mul_le_mul_of_nonneg_right hstrad (Nat.cast_nonneg _)
          _ ≤ 3 / 20 * (α * Nat.card V) := mul_le_mul_of_nonneg_left hY (by norm_num)
      have h2 : 3 / 20 * (α * Nat.card V) + 1 / 2 * (β * Nat.card V) +
          2 * (1 / 10000) * Nat.card V ≤ β * Nat.card V := by
        have hcoef : 3 / 20 * α + 1 / 2 * β + 2 * (1 / 10000) ≤ β := by linarith
        calc 3 / 20 * (α * (Nat.card V : ℝ)) + 1 / 2 * (β * Nat.card V) +
              2 * (1 / 10000) * Nat.card V
            = (3 / 20 * α + 1 / 2 * β + 2 * (1 / 10000)) * Nat.card V := by ring
          _ ≤ β * Nat.card V := mul_le_mul_of_nonneg_right hcoef hh_pos.le
      linarith
    obtain ⟨o₁, ho₁⟩ :=
      ih hα' hpeel Y₁ (by linarith [hbis.left_card_le]) (hcut_step hbis.left_edgeCut_le)
    obtain ⟨o₂, ho₂⟩ :=
      ih hα' hpeel Y₂ (by linarith [hbis.right_card_le]) (hcut_step hbis.right_edgeCut_le)
    exact ⟨BinTree.joinOpt o₁ o₂,
      joinOpt_isPartition_cut hbis.disjoint hbis.union_eq hcutY ho₁ ho₂⟩

/-- **Four rounds of `t = 0` subset bisections plus leaf peeling.** Any subset `Y ⊆ V` of size at
most `(11 / 25) |V|` and cut at most `β |V|` (with `134 / 1000 ≤ β`) admits a `HasBoundedBinTree`
with subtree cut bound `β |V|`. -/
theorem exists_binTree_of_subset [Finite V] [Finite E] {G : Multigraph V E}
    (hloop : G.Loopless) (h3 : ∀ v, (G.incidenceSet v).ncard = 3)
    {q : ℝ} (hq : 0 ≤ q) {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R)
    (hstrad : straddleBound ρ₀ ≤ 3 / 20)
    (large : 5 * (vertexOverlap 3 (R + 1) : ℝ) / (1 / 10000) ^ 2 < Nat.card V)
    {β : ℝ} (hβ : 134 / 1000 ≤ β) {Y : Set V}
    (hY : (Y.ncard : ℝ) ≤ 11 / 25 * Nat.card V)
    (hcutY : ((G.edgeCut Y).ncard : ℝ) ≤ β * Nat.card V) :
    ∃ o : Option (BinTree V), HasBoundedBinTree G (β * Nat.card V) Y o := by
  have hpeel : 3 * stepAlpha 4 (11 / 25) ≤ β := by
    have : 3 * stepAlpha 4 (11 / 25) ≤ (134 / 1000 : ℝ) := by norm_num [stepAlpha]
    linarith
  exact exists_binTree_iter hloop h3 hq hρ₀ hρ hstrad large hβ 4 le_rfl hpeel Y hY hcutY

/-- Negative infinite-edge regression guard: `HasBoundedBinTree` rejects multigraphs with an
infinite edge type (where `Set.ncard` returns `0` on infinite edge cuts). -/
private example :
    let G : Multigraph Bool ℕ := ⟨fun _ => false, fun _ => true⟩
    (G.edgeCut {false}).Infinite ∧ (G.edgeCut {false}).ncard = 0 := by
  intro G
  have hcut : G.edgeCut {false} = Set.univ := by
    ext e
    simp [Multigraph.edgeCut, G]
  fail_if_success have : Prop :=
    HasBoundedBinTree G 0 Set.univ (some (.node (.leaf false) (.leaf true)))
  exact ⟨hcut ▸ Set.infinite_univ, hcut ▸ Set.Infinite.ncard Set.infinite_univ⟩

/-- Positive and negative finite-edge witnesses: on three parallel edges between `false` and
`true`, the two-leaf tree satisfies `HasBoundedBinTree` at cap `3` and fails at cap `2`. -/
private example :
    let G : Multigraph Bool (Fin 3) := ⟨fun _ => false, fun _ => true⟩
    let t : BinTree Bool := .node (.leaf false) (.leaf true)
    HasBoundedBinTree G 3 Set.univ (some t) ∧ ¬ HasBoundedBinTree G 2 Set.univ (some t) := by
  intro G t
  have hpart : t.IsPartition Set.univ := by
    have hunion : ({false} : Set Bool) ∪ {true} = Set.univ := by
      ext b
      cases b <;> simp
    simpa [hunion] using BinTree.isPartition_node
      (BinTree.isPartition_leaf false) (BinTree.isPartition_leaf true) (by simp)
  have hcutF : (G.edgeCut {false}).ncard = 3 := by
    have h : G.edgeCut {false} = Set.univ := by
      ext e
      simp [Multigraph.edgeCut, G]
    rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcutT : (G.edgeCut {true}).ncard = 3 := by
    have h : G.edgeCut {true} = Set.univ := by
      ext e
      simp [Multigraph.edgeCut, G]
    rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsubF : t.IsSubtreeSet {false} := by
    simpa [t] using
      BinTree.IsSubtreeSet.left (r := .leaf true) (BinTree.IsSubtreeSet.here (.leaf false))
  refine ⟨⟨hpart, fun S hS => ?_⟩, fun h2 => ?_⟩
  · dsimp only [t] at hS
    cases hS with
    | here =>
      have hu : (BinTree.node (.leaf false) (.leaf true)).leafSet = Set.univ := hpart.2
      rw [hu, Multigraph.edgeCut_univ, ncard_empty, Nat.cast_zero]
      norm_num
    | left hl =>
      cases hl with
      | here => simp [hcutF]
    | right hr =>
      cases hr with
      | here => simp [hcutT]
  · have hle := h2.2 {false} hsubF
    rw [hcutF] at hle
    norm_num at hle

end BinTreePeeling

end Cslib.Circuits.Frontier.Carving
