/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Separation.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Real.Cardinality

/-!
# A normal topology with standard Borel sets under the continuum hypothesis

As in the Kunen line [WarnerTopology, Example “The Kunen Line”], a well-order
with countable initial segments lets us approach each point along a sequence
that visits every earlier coded set accumulating there. We instead use the
topology determined by these sequences away from zero, with the additional
requirement that neighborhoods of zero have countable complement.

This gives an original example. Every closed set differs from its usual closure
by a countable set. In particular the two Borel σ-algebras agree. Countable
closed sets avoiding zero have countable closed neighborhoods, giving regularity
at zero. The cocountable neighborhood condition gives the Lindelöf property.
-/

open Set Filter Cardinal Topology Metric
open scoped Cardinal

namespace Cslib.ForMathlib

/-- A point is approached from below in the well-order. A closed set for the
chosen sequences misses at most countably many points of its usual closure. -/
private structure Approach where
  /-- The order of construction. -/
  r : ℝ → ℝ → Prop
  /-- Induction order. -/
  wf : WellFounded r
  /-- Approximations at each point. -/
  u : ℝ → ℕ → ℝ
  /-- Usual convergence. -/
  lim : ∀ x, Tendsto (u x) atTop (𝓝 x)
  /-- Earlier points, excluding the exceptional point. -/
  step : ∀ x n, u x n = x ∨ (r (u x n) x ∧ u x n ≠ 0)
  /-- Almost all ordinary limit points are detected. -/
  detects : ∀ s : Set ℝ, (∀ x, x ≠ 0 → x ∉ s → ∀ᶠ n in atTop, u x n ∉ s) →
    (closure s \ s).Countable

private theorem exists_approach (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : Nonempty Approach := by
  obtain ⟨r, hr, ho⟩ := exists_ord_eq ℝ
  have hc (x : ℝ) : {y | r y x}.Countable := by
    have h := card_typein_lt x ho
    rw [Ordinal.card_typein, mk_real, ch, lt_aleph_one_iff, mk_le_aleph0_iff] at h
    exact h
  obtain ⟨e⟩ : Nonempty (ℝ ≃ (ℕ → ℝ)) := by
    rw [← Cardinal.eq, mk_arrow]
    simp [mk_real, continuum_power_aleph0]
  let D (x i : ℝ) := {y | y ∈ range (e i) ∧ r y x ∧ y ≠ 0}
  obtain ⟨ε, -, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have aux (x : ℝ) : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) ∧
      (∀ n, u n = x ∨ (r (u n) x ∧ u n ≠ 0)) ∧
      ∀ i, r i x → x ∈ closure (D x i) → ∃ᶠ n in atTop, u n ∈ range (e i) := by
    obtain ⟨f, hf⟩ := ((hc x).insert x).exists_eq_range (insert_nonempty _ _)
    have pick (n : ℕ) : ∃ y : ℝ, dist y x < ε n ∧ (y = x ∨ (r y x ∧ y ≠ 0)) ∧
        (x ∈ closure (D x (f n.unpair.1)) → y ∈ range (e (f n.unpair.1))) := by
      by_cases h : x ∈ closure (D x (f n.unpair.1))
      · obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp h _ (hp n)
        exact ⟨y, by rwa [dist_comm], .inr hy.2, fun _ => hy.1⟩
      exact ⟨x, by simpa using hp n, .inl rfl, fun hx => (h hx).elim⟩
    choose u hu hv hw using pick
    refine ⟨u, tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).le) hε), hv, ?_⟩
    intro i hi hx
    obtain ⟨j, rfl⟩ := show i ∈ range f from hf ▸ mem_insert_of_mem _ hi
    rw [frequently_atTop]
    intro n
    refine ⟨Nat.pair j n, Nat.right_le_pair _ _, ?_⟩
    simpa using (show x ∈ closure (D x (f (Nat.pair j n).unpair.1)) →
      u (Nat.pair j n) ∈ range (e (f (Nat.pair j n).unpair.1)) from hw _) (by simpa using hx)
  choose u hu hv hw using aux
  refine ⟨r, hr.wf, u, hu, hv, ?_⟩
  intro s hs
  obtain ⟨t, ht, hts, hst⟩ := TopologicalSpace.exists_countable_dense_subset s
  obtain ⟨f, hf⟩ := (ht.insert 0).exists_eq_range (insert_nonempty _ _)
  obtain ⟨i, rfl⟩ := e.surjective f
  refine (((hc i).insert i).union
    (ht.biUnion fun y _ => (hc y).insert y)).insert 0 |>.mono ?_
  rintro x ⟨hx, hn⟩
  by_contra h
  have pre (y : ℝ) (hy : x ∉ insert y {z | r z y}) : r y x := by
    rcases trichotomous (r := r) y x with h' | h' | h'
    · exact h'
    · exact (hy (Or.inl h'.symm)).elim
    exact (hy (Or.inr h')).elim
  have h0 : x ≠ 0 := fun he => h (.inl he)
  have hi := pre i fun he => h (.inr (.inl he))
  have hd : x ∈ closure (D x i) := by
    have hx' := (closure_minimal hst isClosed_closure) hx
    have sub : t ⊆ D x i ∪ {0} := by
      intro y hy
      by_cases hy0 : y = 0
      · exact .inr hy0
      exact .inl ⟨hf ▸ mem_insert_of_mem _ hy,
        pre y fun he => h (.inr (.inr (mem_biUnion hy he))), hy0⟩
    have hm := closure_mono sub hx'
    rw [closure_union, isClosed_singleton.closure_eq] at hm
    exact hm.resolve_right h0
  obtain ⟨n, hne, hmem⟩ := ((hw x i hi hd).and_eventually
    ((hs x h0 hn).and (hu x |>.eventually (isOpen_compl_singleton.eventually_mem h0)))).exists
  rw [← hf] at hne
  exact hmem.1 (hts (hne.resolve_left hmem.2))

private abbrev Approach.top (a : Approach) : TopologicalSpace ℝ where
  IsOpen s := (0 ∈ s → sᶜ.Countable) ∧
    ∀ x ∈ s, x ≠ 0 → ∀ᶠ n in atTop, a.u x n ∈ s
  isOpen_univ := ⟨by simp, fun _ _ _ => Eventually.of_forall fun _ => mem_univ _⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun h => ?_, fun x h hx => (hs.2 x h.1 hx).and (ht.2 x h.2 hx)⟩
    rw [compl_inter]
    exact (hs.1 h.1).union (ht.1 h.2)
  isOpen_sUnion S hS := by
    constructor
    · intro h
      obtain ⟨s, hs, hx⟩ := mem_sUnion.mp h
      exact ((hS s hs).1 hx).mono (compl_subset_compl.mpr (subset_sUnion_of_mem hs))
    intro x h h0
    obtain ⟨s, hs, hx⟩ := mem_sUnion.mp h
    exact ((hS s hs).2 x hx h0).mono fun _ h' => subset_sUnion_of_mem hs h'

namespace Approach

variable (a : Approach)

/-- Shrink a countable cover so that new limit points lie in the usual closure
of the centers. -/
private theorem surround {s U W : Set ℝ} (hs : (closure s).Countable)
    (hW : closure s ⊆ W)
    (h : ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → ∃ v, @IsOpen ℝ a.top v ∧
      x ∈ v ∧ v ⊆ U ∩ ball x δ ∧ (closure v).Countable ∧ closure v ⊆ W) :
    ∃ v, @IsOpen ℝ a.top v ∧ s ⊆ v ∧ v ⊆ U ∧ (closure v).Countable ∧ closure v ⊆ W := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅, @isOpen_empty ℝ a.top, Subset.rfl, empty_subset _, by simp⟩
  obtain ⟨f, hf⟩ := (hs.mono subset_closure).exists_eq_range hn
  obtain ⟨ε, -, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v ho hm hv hc hw using fun n => h (f n) (hf.symm ▸ mem_range_self n) (ε n) (hp n)
  refine ⟨⋃ n, v n, (by let := a.top; exact isOpen_iUnion ho), ?_,
    iUnion_subset fun n => (hv n).trans inter_subset_left, ?_⟩
  · rw [hf]
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.mpr ⟨n, hm n⟩
  suffices hsub : closure (⋃ n, v n) ⊆ closure s ∪ ⋃ n, closure (v n) from
    ⟨(hs.union (countable_iUnion hc)).mono hsub, hsub.trans (union_subset hW (iUnion_subset hw))⟩
  intro x hx
  by_cases hxs : x ∈ closure s
  · exact .inl hxs
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds (half_pos hd)))
  have sub : (⋃ n, v n) ⊆ (⋃ n ∈ Iio N, v n) ∪ (ball x (δ / 2))ᶜ := by
    intro y hy
    obtain ⟨n, hy⟩ := mem_iUnion.mp hy
    rcases lt_or_ge n N with hn | hn
    · exact .inl (mem_biUnion hn hy)
    refine .inr fun hb => hδ (show f n ∈ ball x δ from ?_)
      (subset_closure (hf.symm ▸ mem_range_self n))
    have h₁ : dist y (f n) < ε n := (hv n hy).2
    have h₂ : dist y x < δ / 2 := hb
    rw [mem_ball]
    linarith [dist_triangle (f n) y x, dist_comm y (f n), hN n hn]
  have hx' := closure_mono sub hx
  rw [closure_union, isOpen_ball.isClosed_compl.closure_eq, (finite_Iio N).closure_biUnion] at hx'
  exact .inr ((iUnion₂_subset fun n _ => subset_iUnion (fun k => closure (v k)) n)
    (hx'.resolve_right (not_not.mpr (mem_ball_self (half_pos hd)))))

private theorem usual {s : Set ℝ} (hs : IsOpen s) (h : 0 ∉ s) : @IsOpen ℝ a.top s :=
  ⟨fun h0 => (h h0).elim, fun x hx _ => (a.lim x).eventually (hs.eventually_mem hx)⟩

private theorem small (x : ℝ) (hx : x ≠ 0) (U : Set ℝ) (ho : @IsOpen ℝ a.top U) (hu : x ∈ U) :
    ∃ v, @IsOpen ℝ a.top v ∧ x ∈ v ∧ 0 ∉ v ∧ (closure v).Countable ∧ closure v ⊆ U := by
  induction x using a.wf.induction generalizing U with
  | h x ih =>
    let s := (range (a.u x) ∩ U) \ {x}
    have sub : closure s ⊆ insert x s := by
      classical
      let f (n : ℕ) := if a.u x n ∈ U then a.u x n else x
      have hf : Tendsto f atTop (𝓝 x) :=
        (a.lim x).congr' ((ho.2 x hu hx).mono fun n h => (ite_eq_left h).symm)
      have he : insert x s = insert x (range f) := by
        apply Subset.antisymm
        · rintro y (rfl | ⟨⟨⟨n, rfl⟩, hy⟩, -⟩)
          · exact .inl rfl
          exact .inr ⟨n, ite_eq_left hy⟩
        rintro y (rfl | ⟨n, rfl⟩)
        · exact .inl rfl
        unfold f
        split
        next h =>
          by_cases he : a.u x n = x
          · exact .inl he
          exact .inr ⟨⟨mem_range_self _, h⟩, he⟩
        exact .inl rfl
      exact closure_minimal (subset_insert _ _) (he.symm ▸ hf.isCompact_insert_range.isClosed)
    have hs : (closure s).Countable :=
      (((countable_range (a.u x)).mono (show s ⊆ _ from fun _ h => h.1.1)).insert x).mono sub
    have hW := sub.trans (insert_subset hu (show s ⊆ U from fun _ h => h.1.2))
    obtain ⟨v, hv, hsv, hv0, hc, hcU⟩ := a.surround (U := {0}ᶜ) hs hW (by
      rintro y ⟨⟨⟨n, rfl⟩, hy⟩, hne⟩ δ hd
      obtain ⟨hr, h0⟩ := (a.step x n).resolve_left hne
      have hb := a.usual (isOpen_ball.inter (isOpen_compl_singleton (x := (0 : ℝ))))
        (show (0 : ℝ) ∉ ball (a.u x n) δ ∩ {0}ᶜ from fun h => h.2 rfl)
      have hi : @IsOpen ℝ a.top (U ∩ (ball (a.u x n) δ ∩ {0}ᶜ)) := by
        let := a.top
        exact ho.inter hb
      obtain ⟨w, hw, hm, hn, hc, hsub⟩ := ih _ hr h0 _ hi ⟨hy, mem_ball_self hd, h0⟩
      exact ⟨w, hw, hm, fun z hz => ⟨fun he => hn (he ▸ hz), (hsub (subset_closure hz)).2.1⟩,
        hc, hsub.trans inter_subset_left⟩)
    have hn : 0 ∉ insert x v := fun h => h.elim (Ne.symm hx) fun h' => hv0 h' rfl
    refine ⟨insert x v, ⟨fun h => (hn h).elim, ?_⟩, mem_insert_self _ _, hn, ?_, ?_⟩
    · rintro y (rfl | hy) h0
      · filter_upwards [ho.2 y hu h0] with n h
        by_cases he : a.u y n = y
        · exact .inl he
        exact .inr (hsv ⟨⟨mem_range_self _, h⟩, he⟩)
      exact (hv.2 y hy h0).mono fun _ h => .inr h
    · rw [insert_eq, closure_union, isClosed_singleton.closure_eq, ← insert_eq]
      exact hc.insert _
    rw [insert_eq, closure_union, isClosed_singleton.closure_eq, ← insert_eq]
    exact insert_subset hu hcU

private theorem closed {s : Set ℝ} (hc : IsClosed s) (hs : s.Countable) :
    @IsClosed ℝ a.top s := by
  refine @IsClosed.mk ℝ a.top s ?_
  exact ⟨fun _ => by simpa using hs,
    fun x hx _ => (a.lim x).eventually (hc.isOpen_compl.eventually_mem hx)⟩

private theorem regular : @RegularSpace ℝ a.top := by
  suffices h : ∀ x : ℝ, ∀ U : Set ℝ, @IsOpen ℝ a.top U → x ∈ U →
      ∃ V F : Set ℝ, @IsOpen ℝ a.top V ∧ x ∈ V ∧ V ⊆ F ∧ @IsClosed ℝ a.top F ∧ F ⊆ U by
    let := a.top
    refine ((regularSpace_tfae ℝ).out 1 4).mpr ?_
    intro x s hs
    obtain ⟨U, hus, ho, hx⟩ := mem_nhds_iff.mp hs
    obtain ⟨V, F, hv, hm, hsub, hf, hfu⟩ := h x U ho hx
    exact ⟨F, mem_of_superset (hv.mem_nhds hm) hsub, hf, hfu.trans hus⟩
  intro x U ho hx
  by_cases h0 : x = 0
  · subst x
    have hc : (closure Uᶜ).Countable := by
      have hd := a.detects Uᶜ (by
        intro x hx h
        simpa using ho.2 x (not_not.mp h) hx)
      exact (hd.union (ho.1 hx)).mono (by grind)
    obtain ⟨v, hv, hsub, hv0, hvc, -⟩ := a.surround (U := {0}ᶜ) hc (subset_univ _) (by
      intro y hy δ hd
      have h0 : y ≠ 0 := fun he => hy (he.symm ▸ hx)
      have hb := a.usual (isOpen_ball.inter (isOpen_compl_singleton (x := (0 : ℝ))))
        (show (0 : ℝ) ∉ ball y δ ∩ {0}ᶜ from fun h => h.2 rfl)
      obtain ⟨w, hw, hm, hn, hcw, hsub⟩ := a.small y h0 _ hb ⟨mem_ball_self hd, h0⟩
      exact ⟨w, hw, hm, fun z hz => (hsub (subset_closure hz)).symm, hcw, subset_univ _⟩)
    have hop : @IsOpen ℝ a.top (insert 0 (closure v)ᶜ) := by
      refine ⟨fun _ => hvc.mono (by grind), ?_⟩
      rintro y (he | hy) h0
      · exact (h0 he).elim
      exact ((a.lim y).eventually (isClosed_closure.isOpen_compl.eventually_mem hy)).mono
        fun _ h => .inr h
    refine ⟨_, vᶜ, hop, .inl rfl, ?_, ?_, by simpa using compl_subset_compl.mpr hsub⟩
    · rintro y (rfl | hy) hm
      · exact hv0 hm rfl
      exact hy (subset_closure hm)
    let := a.top
    exact hv.isClosed_compl
  obtain ⟨v, hv, hm, -, hc, hsub⟩ := a.small x h0 U ho hx
  exact ⟨v, closure v, hv, hm, subset_closure, a.closed isClosed_closure hc, hsub⟩

private theorem lindelof : @LindelofSpace ℝ a.top := by
  let := a.top
  constructor
  rw [isLindelof_iff_countable_subcover]
  intro ι U ho hu
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hu (mem_univ 0))
  have hc : (U i)ᶜ.Countable := (ho i).1 hi
  obtain ⟨t, ht, hsub⟩ := hc.isLindelof.elim_countable_subcover U ho
    ((subset_univ _).trans hu)
  refine ⟨insert i t, ht.insert _, fun x _ => ?_⟩
  by_cases hx : x ∈ U i
  · exact mem_biUnion (mem_insert_self _ _) hx
  obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp (hsub hx)
  exact mem_biUnion (mem_insert_of_mem _ hj) h

private theorem borelSpace : @BorelSpace ℝ a.top inferInstance := by
  refine @BorelSpace.mk ℝ a.top _ ?_
  apply le_antisymm
  · change borel ℝ ≤ @borel ℝ a.top
    apply MeasurableSpace.generateFrom_le
    intro s hs
    have ho := a.usual ((show IsOpen s from hs).inter (isOpen_compl_singleton (x := (0 : ℝ))))
      (fun h => h.2 rfl)
    have hz := a.closed (isClosed_singleton (x := (0 : ℝ))) (countable_singleton 0)
    let := a.top
    let : MeasurableSpace ℝ := borel ℝ
    have : BorelSpace ℝ := ⟨rfl⟩
    by_cases h0 : 0 ∈ s
    · have he : s = s ∩ {0}ᶜ ∪ {0} := by grind
      rw [he]
      exact ho.measurableSet.union hz.measurableSet
    simpa [inter_eq_self_of_subset_left (show s ⊆ {0}ᶜ by grind)] using ho.measurableSet
  apply MeasurableSpace.generateFrom_le
  intro s hs
  have ho : @IsOpen ℝ a.top s := hs
  have hd := a.detects sᶜ (by
    intro x hx h
    simpa using ho.2 x (not_not.mp h) hx)
  have hm := (isClosed_closure (s := sᶜ)).measurableSet.diff hd.measurableSet
  rw [sdiff_sdiff_cancel_left (subset_closure (s := sᶜ))] at hm
  simpa using hm.compl

end Approach

/-- Under the continuum hypothesis the real line has a T₄ topology with
its usual Borel sets in which every neighborhood of zero is cocountable.
The construction is a modification of the Kunen line. -/
public theorem exists_t4_borel_cocountable (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ t : TopologicalSpace ℝ, @T4Space ℝ t ∧ @BorelSpace ℝ t inferInstance ∧
      ∀ s : Set ℝ, @IsOpen ℝ t s → 0 ∈ s → sᶜ.Countable := by
  obtain ⟨a⟩ := exists_approach ch
  refine ⟨a.top, ?_, a.borelSpace, fun _ hs => hs.1⟩
  have h := fun x : ℝ => a.closed isClosed_singleton (countable_singleton x)
  let := a.top
  have : T1Space ℝ := ⟨h⟩
  have := a.regular
  have := a.lindelof
  exact ⟨⟩

end Cslib.ForMathlib
