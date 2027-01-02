/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.Algebra
public import Mathlib.MeasureTheory.SetAlgebra
import CslibFrontier.Probability.Divergence.LowerSemicontinuity
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Approximating divergence on an algebra

Choose approximations to each cell with summable errors. Almost every
point eventually has the right membership pattern. Resolving ties gives
an algebra-measurable quantizer, and lower semicontinuity passes to the limit.
-/

public section

namespace Cslib.Probability

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology symmDiff

variable {X : Type*} {A B : Set (Set X)} {n : ℕ}

private lemma resolve_cells (hA : IsSetAlgebra A) {s : Fin n → Set X}
    (hs : ∀ i, s i ∈ A) (f : X → Fin n) (i₀ : Fin n) (t : Finset (Fin n)) :
    ∃ g : X → Fin n, (∀ i, g ⁻¹' {i} ∈ A) ∧
      ∀ x, f x ∈ t → (∀ i, x ∈ s i ↔ f x = i) → g x = f x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => i₀, fun i => ?_, by simp⟩
    by_cases h : i₀ = i
    · simpa [h] using hA.univ_mem
    simpa [h] using hA.empty_mem
  | @insert j t _ ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨(s j).piecewise (fun _ => j) g, fun i => ?_, ?_⟩
    · rw [Set.piecewise_preimage]
      apply hA.union_mem _ (hA.sdiff_mem (hg i) (hs j))
      by_cases h : j = i
      · simpa [h] using hs j
      simpa [h] using hA.empty_mem
    intro x hx h
    by_cases hj : x ∈ s j
    · rw [piecewise_eq_of_mem _ _ _ hj, (h j).mp hj]
    rw [piecewise_eq_of_notMem _ _ _ hj]
    exact he x ((Finset.mem_insert.mp hx).resolve_left (mt (h j).mpr hj)) h

variable [m : MeasurableSpace X] {P Q : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

private lemma approximate_cells (hA : IsSetAlgebra A) (μ : Measure X)
    (f : X → Fin n) (i₀ : Fin n)
    (hd : ∀ i, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t ∈ A, μ ((f ⁻¹' {i}) ∆ t) ≤ ε) :
    ∃ g : ℕ → X → Fin n, (∀ k i, g k ⁻¹' {i} ∈ A) ∧
      ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = f x := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := ⊤) ENNReal.top_ne_zero ℕ
  choose s hs he using fun k i => hd i (δ k) (hδ k).ne'
  choose g hg hr using fun k => resolve_cells hA (hs k) f i₀ Finset.univ
  refine ⟨g, hg, ?_⟩
  have ha : ∀ᵐ x ∂μ, ∀ i, ∀ᶠ k in atTop, x ∉ (f ⁻¹' {i}) ∆ s k i := by
    refine ae_all_iff.mpr fun i => ae_eventually_notMem ?_
    exact ne_top_of_le_ne_top hsum.ne (tsum_le_tsum fun k => he k i)
  filter_upwards [ha] with x hx
  filter_upwards [eventually_all.mpr hx] with k hk
  apply hr k x (Finset.mem_univ _)
  intro i
  specialize hk i
  simp only [mem_symmDiff, mem_preimage, mem_singleton_iff] at hk
  tauto

private lemma tendsto_cells (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → Fin n} {g : ℕ → X → Fin n} (hf : Measurable f) (hg : ∀ k, Measurable (g k))
    (he : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = f x) (s : Set (Fin n)) (hs : MeasurableSet s) :
    Tendsto (fun k => μ.map (g k) s) atTop (𝓝 (μ.map f s)) := by
  simp only [Measure.map_apply hf hs, Measure.map_apply (hg _) hs]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (hf hs) (fun k => hg k hs)
  filter_upwards [he] with x hx
  exact hx.mono fun k hk => by simp [hk]

/-- Dense subalgebra clause of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.11, p. 80, (4.23). Inclusion is explicit because the approximation
condition in footnote 4 alone only gives the reverse inequality. See
`exists_dense_algebraKL_top_zero` for a counterexample. -/
theorem algebraKL_eq_of_dense (hA : IsSetAlgebra A) (hab : A ⊆ B)
    (hB : ∀ s ∈ B, MeasurableSet s)
    (hd : ∀ s ∈ B, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t ∈ A, (P + Q) (s ∆ t) ≤ ε) :
    algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) A =
      algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) B := by
  refine le_antisymm (algebraKL_mono _ _ hab) ?_
  rw [algebraKL_eq_iSup_map P Q hB]
  refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨g, hg, he⟩ := approximate_cells hA (P + Q) f (f x)
    (fun i => hd _ (hf i))
  have hm : Measurable f := measurable_to_countable fun y => hB _ (hf (f y))
  have hm' (k : ℕ) : Measurable (g k) :=
    measurable_to_countable fun y => hB _ (hab (hg k (g k y)))
  obtain ⟨hp, hq⟩ := ae_add_measure_iff.mp he
  have hl := klDiv_le_liminf_of_setwise
    (P := ⟨P.map f, inferInstance⟩) (Q := ⟨Q.map f, inferInstance⟩)
    (p := fun k => ⟨P.map (g k), inferInstance⟩) (q := fun k => ⟨Q.map (g k), inferInstance⟩)
    (tendsto_cells P hm hm' hp) (tendsto_cells Q hm hm' hq)
  suffices ∀ b : EReal, (∀ k, (↑(klDiv (P.map (g k)) (Q.map (g k))) : EReal) ≤ b) →
      (↑(klDiv (P.map f) (Q.map f)) : EReal) ≤ b by
    rw [algebraKL_eq_iSup_map P Q (fun s hs => hB s (hab hs))]
    exact this _ fun k => le_iSup_of_le n (le_iSup_of_le (g k) (le_iSup_of_le (hg k) le_rfl))
  intro b hb
  have h₀ := (EReal.coe_ennreal_nonneg _).trans (hb 0)
  rw [← EReal.coe_toENNReal h₀, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine hl.trans (liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall
    fun k => ?_)))
  simpa only [EReal.toENNReal_coe] using! EReal.toENNReal_le_toENNReal (hb k)

variable {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

omit m in
private lemma algebra_iUnion {F : ι → Set (Set X)} (hf : ∀ k, IsSetAlgebra (F k))
    (h : Monotone F) : IsSetAlgebra (⋃ k, F k) where
  empty_mem := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact mem_iUnion.mpr ⟨i, (hf i).empty_mem⟩
  compl_mem := by
    intro s hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨k, (hf k).compl_mem hk⟩
  union_mem := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i ⊔ j, (hf _).union_mem (h (le_sup_left) hi)
      (h (le_sup_right) hj)⟩

/-- Monotone convergence in [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.11, p. 80. The increasing algebras generate the
ambient σ-algebra. The limit can be infinite. -/
theorem tendsto_algebraKL_of_generateFrom (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : ι → Set (Set X)}
    (hf : ∀ k, IsSetAlgebra (F k)) (h : Monotone F)
    (hm : m = MeasurableSpace.generateFrom (⋃ k, F k)) :
    Tendsto (fun k => algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) (F k))
      atTop (𝓝 (↑(klDiv P Q) : EReal)) := by
  have hA := algebra_iUnion hf h
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (P + Q) hA hm
  rw [← algebraKL_measurableSet P Q, ← algebraKL_eq_of_dense hA
    (fun s hs => hd.measurable s hs) (fun _ hs => hs) ?_]
  · exact tendsto_algebraKL_iUnion _ _ h
  intro s hs ε hε
  by_cases ht : ε = ⊤
  · exact ⟨∅, hA.empty_mem, ht.symm ▸ le_top⟩
  obtain ⟨t, ht', he⟩ := hd.approx s hs (measure_ne_top _ _) ε.toReal (ENNReal.toReal_pos hε ht)
  exact ⟨t, ht', he.le.trans_eq (ENNReal.ofReal_toReal ht)⟩

/-- Divergence restricted to events observable through a statistic is
exactly the divergence of its two laws. -/
theorem algebraKL_comap (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : Type*} [mY : MeasurableSpace Y] {u : X → Y} (hu : Measurable u) :
    algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal)
      {s | MeasurableSet[mY.comap u] s} = ↑(klDiv (P.map u) (Q.map u)) := by
  rw [algebraKL_eq_iSup_map P Q (fun s hs => hu.comap_le s hs)]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
    have : Nonempty (Fin n) := ⟨f x⟩
    have hm : Measurable[mY.comap u] f := by
      let := mY.comap u
      exact measurable_to_countable fun y => hf (f y)
    obtain ⟨g, hg, rfl⟩ := hm.exists_eq_measurable_comp
    rw [← Measure.map_map hg hu, ← Measure.map_map hg hu]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (klDiv_map_le _ _ hg)
  suffices ∀ b : EReal, (∀ (n : ℕ) (f : X → Fin n) (_ : ∀ i, MeasurableSet[mY.comap u]
      (f ⁻¹' {i})), (↑(klDiv (P.map f) (Q.map f)) : EReal) ≤ b) →
      (↑(klDiv (P.map u) (Q.map u)) : EReal) ≤ b by
    exact this _ fun n f hf =>
      le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
  intro b hb
  have hu' : Measurable[mY.comap u] u := Measurable.of_comap_le le_rfl
  have h₀ := (EReal.coe_ennreal_nonneg _).trans
    (hb 1 (fun _ => 0) (fun i => measurable_const (measurableSet_singleton i)))
  rw [← EReal.coe_toENNReal h₀, EReal.coe_ennreal_le_coe_ennreal_iff, klDiv_eq_iSup_map_fin]
  refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
  rw [Measure.map_map hf hu, Measure.map_map hf hu]
  simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal
    (hb n (f ∘ u) fun i => (hf.comp hu') (measurableSet_singleton i))

private lemma measurableSet_algebra {Y : Type*} (m : MeasurableSpace Y) :
    IsSetAlgebra {s | MeasurableSet[m] s} :=
  ⟨@MeasurableSet.empty _ m, fun s hs => @MeasurableSet.compl _ s m hs,
    fun s t hs ht => @MeasurableSet.union _ m s t hs ht⟩

/-- Counterexample to (4.23) of [PolyanskiyWu2025], CUP prepublication 2024-08-16,
Theorem 4.11, p. 80, if density means only the approximation condition in footnote 4.
Opposite point masses are distinguishable on the full algebra and identical on the
trivial algebra. All events on the Boolean space are measurable. -/
theorem exists_dense_algebraKL_top_zero :
    ∃ (A B : Set (Set Bool)) (P Q : Measure Bool),
      IsSetAlgebra A ∧ IsSetAlgebra B ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ s ∈ B, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t ∈ A, (P + Q) (s ∆ t) ≤ ε) ∧
      algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) A = ⊤ ∧
      algebraKL (fun s => (P s).toNNReal) (fun s => (Q s).toNNReal) B = 0 := by
  let P := Measure.dirac true
  let Q := Measure.dirac false
  let u := fun _ : Bool => ()
  refine ⟨_, _, P, Q, measurableSet_algebra inferInstance,
    measurableSet_algebra ((inferInstance : MeasurableSpace Unit).comap u),
    inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro s hs ε _
    exact ⟨s, (Set.toFinite s).measurableSet, by simp⟩
  · have ha : ¬P ≪ Q := fun he => by
      have hz := he (show Q {true} = 0 by simp [Q])
      simp [P] at hz
    rw [algebraKL_measurableSet, klDiv_of_not_ac ha, EReal.coe_ennreal_top]
  · have hm : Measurable u := measurable_const
    rw [algebraKL_comap P Q hm]
    simp [P, Q, u]

/-- Divergence of increasing observations tends to the full divergence
when the observations jointly generate all measurable events. -/
theorem tendsto_klDiv_map_of_iSup (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {Y : ι → Type*} [mY : ∀ k, MeasurableSpace (Y k)]
    (u : ∀ k, X → Y k) (h : Monotone fun k => (mY k).comap (u k))
    (he : m = ⨆ k, (mY k).comap (u k)) :
    Tendsto (fun k => klDiv (P.map (u k)) (Q.map (u k))) atTop (𝓝 (klDiv P Q)) := by
  let M := fun k => (mY k).comap (u k)
  have hm (k : ι) : Measurable (u k) :=
    Measurable.of_comap_le ((le_iSup M k).trans_eq he.symm)
  let F := fun k => {s | MeasurableSet[M k] s}
  have hf (k : ι) : IsSetAlgebra (F k) := measurableSet_algebra (M k)
  have ht := tendsto_algebraKL_of_generateFrom P Q hf (fun _ _ hij => h hij)
    (he.trans (MeasurableSpace.generateFrom_iUnion_measurableSet M).symm)
  simp only [F, M, algebraKL_comap P Q (hm _)] at ht
  exact EReal.tendsto_coe_ennreal.mp ht

/-- The prefix observations generate increasing σ-algebras whose supremum
is the product σ-algebra, even for varying coordinate spaces. -/
theorem comap_prefix_mono_iSup (Y : ℕ → Type*) [∀ k, MeasurableSpace (Y k)] :
    let M := fun n : ℕ => MeasurableSpace.pi.comap (fun (x : ∀ k, Y k) (i : Fin n) => x i)
    Monotone M ∧ MeasurableSpace.pi = ⨆ n, M n := by
  let u := fun (n : ℕ) (x : ∀ k, Y k) (i : Fin n) => x i
  let M := fun n => MeasurableSpace.pi.comap (u n)
  constructor
  · intro i j hij
    have hm : Measurable[M j] (u j) := Measurable.of_comap_le le_rfl
    have hi : Measurable[M j] (u i) := by
      let := M j
      exact measurable_pi_iff.mpr fun a => (measurable_pi_apply (Fin.castLE hij a)).comp hm
    exact hi.comap_le
  apply le_antisymm
  · refine iSup_le fun k => le_trans ?_ (le_iSup M (k + 1))
    have hm : Measurable[M (k + 1)] (u (k + 1)) := Measurable.of_comap_le le_rfl
    let := M (k + 1)
    exact ((measurable_pi_apply (Fin.last k)).comp hm).comap_le
  exact iSup_le fun k => (show Measurable (u k) from
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val).comap_le

/-- Infinite-sequence clause of [PolyanskiyWu2025], CUP prepublication
2024-08-16, Theorem 4.11, p. 80. Prefix laws converge in divergence to the
divergence of the full process laws, without independence or stationarity. -/
theorem tendsto_klDiv_prefix {Y : ℕ → Type*} [∀ k, MeasurableSpace (Y k)]
    (P Q : Measure (∀ k, Y k)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun n : ℕ => klDiv (P.map fun x (i : Fin n) => x i)
      (Q.map fun x (i : Fin n) => x i)) atTop (𝓝 (klDiv P Q)) := by
  exact tendsto_klDiv_map_of_iSup P Q (Y := fun n => ∀ i : Fin n, Y i)
    (fun n x (i : Fin n) => x i) (comap_prefix_mono_iSup Y).1 (comap_prefix_mono_iSup Y).2

end Cslib.Probability
