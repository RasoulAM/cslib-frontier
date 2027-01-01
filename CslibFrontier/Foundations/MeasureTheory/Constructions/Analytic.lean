/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Analytic sets and completions of Borel measures

A measurable envelope of each cylinder image is covered almost everywhere by
the envelopes of its children. Choosing a branch recovers an actual preimage.
A diagonal argument on codes for closed sets shows why the resulting null
measurability cannot in general be strengthened to Borel measurability.
-/

public section

open PolishSpace Set MeasureTheory PiNat TopologicalSpace Filter

namespace Cslib.ForMathlib.MeasureTheory

private theorem analytic_cases {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : AnalyticSet s) :
    s = ∅ ∨ ∃ f : (ℕ → ℕ) → X, Continuous f ∧ range f = s := by
  obtain ⟨Y, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  cases isEmpty_or_nonempty Y
  · exact Or.inl (range_eq_empty _)
  obtain ⟨k, hk, h⟩ := exists_nat_nat_continuous_surjective Y
  exact Or.inr ⟨g ∘ k, hg.comp hk, h.range_comp g⟩

/-- Every analytic set belongs to the completion of every s-finite Borel measure. -/
theorem AnalyticSet.nullMeasurableSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : AnalyticSet s)
    (μ : Measure X) [SFinite μ] : NullMeasurableSet s μ := by
  classical
  rcases analytic_cases hs with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let A (n : ℕ) (l : List ℕ) := f '' {y | res y n = l}
  let H (n : ℕ) (l : List ℕ) := toMeasurable μ (A n l)
  have step : ∀ᵐ x ∂μ, ∀ n l, x ∈ H n l →
      x ∈ closure (A n l) ∧ ∃ i, x ∈ H (n + 1) (i :: l) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun l => ?_
    let B := closure (A n l) ∩ ⋃ i, H (n + 1) (i :: l)
    have hB : MeasurableSet B := isClosed_closure.measurableSet.inter
      (MeasurableSet.iUnion fun i => measurableSet_toMeasurable _ _)
    have sub : A n l ⊆ B := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨subset_closure ⟨y, hy, rfl⟩, mem_iUnion.mpr
        ⟨y n, subset_toMeasurable μ _ ⟨y, (res_succ y n).trans (congrArg _ hy), rfl⟩⟩⟩
    have h : μ (H n l ∩ Bᶜ) = 0 := by
      unfold H
      rw [Measure.measure_toMeasurable_inter_of_sfinite hB.compl,
        show A n l ∩ Bᶜ = ∅ from Set.eq_empty_of_forall_notMem fun _ he => he.2 (sub he.1),
        measure_empty]
    exact ae_iff.mpr (measure_mono_null (fun x hx => by
      rcases not_imp.mp hx with ⟨ha, hb⟩
      exact ⟨ha, fun h => hb ⟨h.1, mem_iUnion.mp h.2⟩⟩) h)
  refine (measurableSet_toMeasurable μ (range f)).nullMeasurableSet.congr ?_
  filter_upwards [step] with x hx
  refine ⟨fun h => ?_, fun he => subset_toMeasurable μ _ he⟩
  choose! nextDigit hnext using fun n l h => (hx n l h).2
  let p : ℕ → List ℕ := Nat.rec [] fun n l => nextDigit n l :: l
  let y := fun n => nextDigit n (p n)
  have hp (n : ℕ) : x ∈ H n (res y n) ∧ res y n = p n := by
    induction n with
    | zero =>
      exact ⟨by simpa [H, A, res] using h, rfl⟩
    | succ n ih =>
      rw [res_succ, ih.2]
      exact ⟨hnext n (p n) (ih.2 ▸ ih.1), rfl⟩
  refine ⟨y, ?_⟩
  by_contra hne
  obtain ⟨U, V, hu, hv, hyu, hxv, hd⟩ := t2_separation hne
  obtain ⟨_, ⟨z, n, rfl⟩, hy, hz⟩ :=
    (isTopologicalBasis_cylinders fun _ => ℕ).exists_subset_of_mem_open
      (show y ∈ f ⁻¹' U from hyu) (hu.preimage hf)
  rw [← mem_cylinder_iff_eq.mp hy, cylinder_eq_res] at hz
  obtain ⟨_, hw, w, h, rfl⟩ := mem_closure_iff.mp (hx n _ (hp n).1).1 V hv hxv
  exact Set.disjoint_left.mp hd (hz h) hw

/-- There is an analytic subset of Baire space which is not Borel. -/
theorem exists_analyticSet_not_measurableSet :
    ∃ s : Set (ℕ → ℕ), AnalyticSet s ∧ ¬ MeasurableSet s := by
  classical
  let B := ℕ → ℕ
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis (B × B)
  obtain ⟨U, hu⟩ := hb.exists_eq_range (by
    obtain ⟨u, h, _⟩ := hbase.exists_subset_of_mem_open
      (mem_univ (default : B × B)) isOpen_univ
    exact ⟨u, h⟩)
  rw [hu] at hbase
  -- A code marks basic open sets whose union is the complement of a closed set.
  let D := {p : B × B | ∀ n, p.1 n = 0 ∨ p ∉ U n}
  have hD : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter fun n =>
      (isClosed_eq ((continuous_apply n).comp continuous_fst) continuous_const).union
        (hbase.isOpen (mem_range_self n)).isClosed_compl
  let s := Prod.fst '' D
  refine ⟨s, hD.measurableSet.analyticSet_image measurable_fst, fun hs => ?_⟩
  obtain ⟨F, hF, hf⟩ : ∃ F : Set (B × B), IsClosed F ∧ Prod.fst '' F = sᶜ := by
    rcases analytic_cases hs.compl.analyticSet with he | ⟨f, h, e⟩
    · exact ⟨∅, isClosed_empty, by rw [he, image_empty]⟩
    refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (h.comp continuous_snd), ?_⟩
    rw [← e]
    ext x
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      exact ⟨y, Eq.symm h⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(f y, y), rfl, rfl⟩
  let c : B := fun n => if U n ⊆ Fᶜ then 1 else 0
  have diag (y : B) : (c, y) ∈ D ↔ (c, y) ∈ F := by
    constructor
    · intro h
      by_contra hn
      obtain ⟨_, ⟨n, rfl⟩, hm, hi⟩ :=
        hbase.exists_subset_of_mem_open (mem_compl hn) hF.isOpen_compl
      exact (h n).elim (by simp [c, hi]) (fun he => he hm)
    · intro h n
      by_cases hn : U n ⊆ Fᶜ
      · exact Or.inr fun hu' => hn hu' h
      exact Or.inl (by simp [c, hn])
  have h : c ∈ s ↔ c ∈ sᶜ := by
    rw [← hf]
    change c ∈ Prod.fst '' D ↔ _
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, diag]
  exact iff_not_self h

end Cslib.ForMathlib.MeasureTheory
