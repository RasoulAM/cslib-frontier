/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.VandermondeDuality
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Exact Non-Uniform and Uniform `q`-Ary List-DS Growth Bounds

Original library derivation of the sharp non-uniform and uniform `q`-ary generalized
Sauer-Shelah-DS growth bounds from the Vandermonde-junta spanning theorem (`span_vjGen_eq_top`),
generalizing Sauer-Shelah-Perles (`L = 1, q = 2`) and strictly sharpening Natarajan's lemma
[Natarajan1989] for `L`-list DS dimension ([DanielyShalevShwartz2014];
[BrukhimCarmonDinurMoranYehudayoff2022]; [CharikarPabbaraju2023]).

## Main results

- `card_le_listDS_sauer_nonuniform`:
  `C.card ≤ ∑_{|A| ≤ d} (∏_{i ∈ A} (|V_i| - L)) * (∏_{j ∈ Aᶜ} min(|V_j|, L))`.
- `card_le_listDS_sauer_uniform`:
  `C.card ≤ ∑_{r ≤ d} C(|ι|, r) * (|β| - L) ^ r * L ^ (|ι| - r)`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [M. Charikar, C. Pabbaraju, *A Characterization of List
  Learnability*][CharikarPabbaraju2023]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [B. K. Natarajan, *On Learning Sets and Functions*][Natarajan1989]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem coord_decomp_span {K : Type*} [Field K] {β : Type*} [DecidableEq β]
    {L : ℕ} (V B : Finset β) (hBV : B ⊆ V) (hBcard : B.card = min V.card L)
    (ψ : β → K) (hψ : Set.InjOn ψ (V : Set β)) (y₀ : β) :
    ∃ (α : Fin (min V.card L) → K) (γ : β → K),
      ∀ y ∈ V, (if y = y₀ then (1 : K) else 0) =
        (∑ s : Fin (min V.card L), α s * (ψ y) ^ (s : ℕ)) +
        (∑ z ∈ V \ B, γ z * (if y = z then (1 : K) else 0)) := by
  classical
  let r := min V.card L
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe, hBcard, r])).symm
  let v : Fin r → K := fun k => ψ (eB k).val
  have hv : Function.Injective v := fun k₁ k₂ h =>
    eB.injective (Subtype.ext (hψ (hBV (eB k₁).property) (hBV (eB k₂).property) h))
  let g : Fin r → K := fun k => if (eB k).val = y₀ then 1 else 0
  obtain ⟨α, hα⟩ := vandermonde_span_of_inj v hv g
  let γ : β → K := fun z =>
    (if z = y₀ then (1 : K) else 0) - ∑ s : Fin r, α s * (ψ z) ^ (s : ℕ)
  refine ⟨α, γ, fun y hyV => ?_⟩
  by_cases hyB : y ∈ B
  · have hsum0 : ∑ z ∈ V \ B, γ z * (if y = z then (1 : K) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : y ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyB)
      simp only [hne, ↓reduceIte, mul_zero]
    rw [hsum0, add_zero]
    have hk := hα (eB.symm ⟨y, hyB⟩)
    simpa only [v, g, Equiv.apply_symm_apply] using hk.symm
  · have hyDiff : y ∈ V \ B := Finset.mem_sdiff.mpr ⟨hyV, hyB⟩
    have hsum1 : ∑ z ∈ V \ B, γ z * (if y = z then (1 : K) else 0) = γ y := by
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, mul_one]
      · intro z _ hzy; simp only [Ne.symm hzy, ↓reduceIte, mul_zero]
      · intro hny; exact absurd hyDiff hny
    rw [hsum1]
    dsimp only [γ]
    ring

private theorem pow_in_span_lt_min {K : Type*} [Field K] {β : Type*}
    {L : ℕ} (V : Finset β) (ψ : β → K) (hψ : Set.InjOn ψ (V : Set β)) (s : Fin L) :
    ∃ α : Fin (min V.card L) → K,
      ∀ y ∈ V, (ψ y) ^ (s : ℕ) = ∑ r : Fin (min V.card L), α r * (ψ y) ^ (r : ℕ) := by
  classical
  by_cases hVL : V.card ≤ L
  · have hmin : min V.card L = V.card := Nat.min_eq_left hVL
    let eV : Fin (min V.card L) ≃ V :=
      (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe, hmin])).symm
    let v : Fin (min V.card L) → K := fun k => ψ (eV k).val
    have hv : Function.Injective v := fun k₁ k₂ h =>
      eV.injective (Subtype.ext (hψ (eV k₁).property (eV k₂).property h))
    obtain ⟨α, hα⟩ := vandermonde_span_of_inj v hv (fun k => (ψ (eV k).val) ^ (s : ℕ))
    refine ⟨α, fun y hyV => ?_⟩
    have hk := hα (eV.symm ⟨y, hyV⟩)
    simpa only [v, Equiv.apply_symm_apply] using hk.symm
  · have hmin : min V.card L = L := Nat.min_eq_right (by omega)
    let s' : Fin (min V.card L) := ⟨s.val, by omega⟩
    refine ⟨fun r => if r = s' then 1 else 0, fun y _ => ?_⟩
    rw [Finset.sum_eq_single s']
    · simp only [↓reduceIte, one_mul, s']
    · intro r _ hrs; simp only [hrs, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s') h

private theorem vjGen_eq_prod_coord {K ι β : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {L : ℕ} (C : Finset (ι → β)) (ψ : β → K)
    (A : Finset ι) (σ : A → β) (t : ι → Fin L) (c : C) :
    vjGen C ψ A σ t c =
      ∏ i : ι, (if h : i ∈ A then (if c.val i = σ ⟨i, h⟩ then (1 : K) else 0)
                else (ψ (c.val i)) ^ (t i : ℕ)) := by
  rw [← Finset.prod_mul_prod_compl A]
  have h1 : ∏ i ∈ A, (if h : i ∈ A then (if c.val i = σ ⟨i, h⟩ then (1 : K) else 0)
                      else (ψ (c.val i)) ^ (t i : ℕ)) =
            if ∀ a : A, c.val a.val = σ a then (1 : K) else 0 := by
    by_cases hall : ∀ a : A, c.val a.val = σ a
    · split_ifs
      exact Finset.prod_eq_one fun i hi => by simp only [hi, ↓reduceDIte, hall ⟨i, hi⟩, ↓reduceIte]
    · split_ifs
      have hex : ∃ a : A, c.val a.val ≠ σ a := by
        by_contra hno; exact hall fun a => by_contra fun hne => hno ⟨a, hne⟩
      rcases hex with ⟨⟨i, hiA⟩, hne⟩
      exact Finset.prod_eq_zero hiA (by simp only [hiA, ↓reduceDIte, hne, ↓reduceIte])
  have h2 : ∏ i ∈ Aᶜ, (if h : i ∈ A then (if c.val i = σ ⟨i, h⟩ then (1 : K) else 0)
                       else (ψ (c.val i)) ^ (t i : ℕ)) =
            ∏ j ∈ Aᶜ, (ψ (c.val j)) ^ (t j : ℕ) :=
    Finset.prod_congr rfl fun j hj => by simp only [Finset.mem_compl.mp hj, ↓reduceDIte]
  rw [h1, h2]; dsimp only [vjGen]; split_ifs <;> simp only [one_mul, zero_mul]

private def evalReducedAtom {K β : Type*} [Field K] [DecidableEq β] {r : ℕ} {S : Finset β}
    (ψ : β → K) (y : β) : Sum (Fin r) {z : β // z ∈ S} → K
  | Sum.inl k => (ψ y) ^ (k : ℕ)
  | Sum.inr z => if y = z.val then 1 else 0

private theorem reduced_factor_mem_span {K ι β : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {L d : ℕ} (C : Finset (ι → β)) (ψ : β → K) (B : ι → Finset β)
    (M : Submodule K (C → K))
    (hM : ∀ (A : Finset ι), A.card ≤ d →
      ∀ (σ : (i : A) → {z : β // z ∈ coordLabels C i.val \ B i.val})
        (t : (j : (Aᶜ : Finset ι)) → Fin (min (coordLabels C j.val).card L)),
      (fun c : C =>
        (∏ a : A, if c.val a.val = (σ a).val then (1 : K) else 0) *
        (∏ j : (Aᶜ : Finset ι), (ψ (c.val j.val)) ^ ((t j) : ℕ))) ∈ M)
    {A : Finset ι} (hA : A.card ≤ d)
    (f : (i : ι) → Sum (Fin (min (coordLabels C i).card L))
      {z : β // z ∈ if i ∈ A then coordLabels C i \ B i else ∅}) :
    (fun c : C => ∏ i : ι, evalReducedAtom ψ (c.val i) (f i)) ∈ M := by
  classical
  let A' : Finset ι := Finset.univ.filter fun i => (f i).isRight
  have hA'sub : A' ⊆ A := fun i hi => by
    have hR := (Finset.mem_filter.mp hi).2
    cases hfi : f i with
    | inl _ => simp only [hfi, Sum.isRight_inl, Bool.false_eq_true] at hR
    | inr z =>
      by_contra hni
      have hmem := z.property
      simp only [hni, ↓reduceIte, Finset.notMem_empty] at hmem
  have hσ'_ex : ∀ a : A', ∃ z : {z : β // z ∈ coordLabels C a.val \ B a.val},
      ∀ c : C, evalReducedAtom ψ (c.val a.val) (f a.val) =
        (if c.val a.val = z.val then (1 : K) else 0) := fun a => by
    cases hfi : f a.val with
    | inl _ =>
      have hR := (Finset.mem_filter.mp a.property).2
      simp only [hfi, Sum.isRight_inl, Bool.false_eq_true] at hR
    | inr w =>
      exact ⟨⟨w.val, by simpa only [hA'sub a.property, ↓reduceIte] using w.property⟩,
        fun _ => rfl⟩
  choose σ' hσ' using hσ'_ex
  have ht'_ex : ∀ j : (A'ᶜ : Finset ι), ∃ r : Fin (min (coordLabels C j.val).card L),
      ∀ c : C, evalReducedAtom ψ (c.val j.val) (f j.val) =
        (ψ (c.val j.val)) ^ (r : ℕ) := fun j => by
    cases hfj : f j.val with
    | inl r => exact ⟨r, fun _ => rfl⟩
    | inr _ =>
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [hfj, Sum.isRight_inr]⟩)
        (Finset.mem_compl.mp j.property)
  choose t' ht' using ht'_ex
  have hfun_eq :
      (fun c : C => ∏ i : ι, evalReducedAtom ψ (c.val i) (f i)) =
      (fun c : C =>
        (∏ a : A', if c.val a.val = (σ' a).val then (1 : K) else 0) *
        (∏ j : (A'ᶜ : Finset ι), (ψ (c.val j.val)) ^ ((t' j) : ℕ))) := by
    ext c; rw [← Finset.prod_mul_prod_compl A']; congr 1
    · rw [Finset.prod_coe_sort_eq_attach, ← Finset.prod_attach A']
      exact Finset.prod_congr rfl fun a _ => hσ' a c
    · rw [Finset.prod_coe_sort_eq_attach, ← Finset.prod_attach A'ᶜ]
      exact Finset.prod_congr rfl fun j _ => ht' j c
  rw [hfun_eq]
  exact hM A' ((Finset.card_le_card hA'sub).trans hA) σ' t'

private theorem prod_coord_mem_reduced_span {K : Type*} [Field K] {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq β] {L d : ℕ}
    (C : Finset (ι → β)) (ψ : β → K) (B : ι → Finset β)
    (M : Submodule K (C → K))
    (hM : ∀ (A : Finset ι), A.card ≤ d →
      ∀ (σ : (i : A) → {z : β // z ∈ coordLabels C i.val \ B i.val})
        (t : (j : (Aᶜ : Finset ι)) → Fin (min (coordLabels C j.val).card L)),
      (fun c : C =>
        (∏ a : A, if c.val a.val = (σ a).val then (1 : K) else 0) *
        (∏ j : (Aᶜ : Finset ι), (ψ (c.val j.val)) ^ ((t j) : ℕ))) ∈ M)
    (hψ : Set.InjOn ψ (activeLabels C : Set β))
    (hBV : ∀ i, B i ⊆ coordLabels C i)
    (hBcard : ∀ i, (B i).card = min (coordLabels C i).card L)
    (A : Finset ι) (hA : A.card ≤ d) (σ : A → β) (t : ι → Fin L) :
    vjGen C ψ A σ t ∈ M := by
  let V (i : ι) := coordLabels C i
  have hψV : ∀ i, Set.InjOn ψ (V i : Set β) := fun i =>
    hψ.mono fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨c, hcC, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let extraSet (i : ι) : Finset β := if i ∈ A then V i \ B i else ∅
  let idxType (i : ι) : Type _ :=
    Sum (Fin (min (V i).card L)) {z : β // z ∈ extraSet i}
  have hdecomp : ∀ i : ι, ∃ coef : idxType i → K,
      ∀ c : C,
        (if h : i ∈ A then (if c.val i = σ ⟨i, h⟩ then (1 : K) else 0)
         else (ψ (c.val i)) ^ (t i : ℕ)) =
        ∑ p : idxType i, coef p * evalReducedAtom ψ (c.val i) p := fun i => by
    by_cases hiA : i ∈ A
    · obtain ⟨α, γ, hαγ⟩ :=
        coord_decomp_span (V i) (B i) (hBV i) (hBcard i) ψ (hψV i) (σ ⟨i, hiA⟩)
      refine ⟨fun p => match p with | Sum.inl r => α r | Sum.inr z => γ z.val, fun c => ?_⟩
      simp only [hiA, ↓reduceDIte]
      rw [hαγ (c.val i) (Finset.mem_image.mpr ⟨c.val, c.property, rfl⟩), Fintype.sum_sum_type]
      congr 1; rw [← Finset.sum_attach (V i \ B i)]
      refine Finset.sum_bij
        (fun z _ => ⟨z.val, by simp only [extraSet, hiA, ↓reduceIte, z.property]⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun z _ => ⟨⟨z.val, by simpa only [extraSet, hiA, ↓reduceIte] using z.property⟩,
          Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
    · obtain ⟨α, hα⟩ := pow_in_span_lt_min (V i) ψ (hψV i) (t i)
      refine ⟨fun p => match p with | Sum.inl r => α r | Sum.inr _ => 0, fun c => ?_⟩
      simp only [hiA, ↓reduceDIte]
      rw [hα (c.val i) (Finset.mem_image.mpr ⟨c.val, c.property, rfl⟩), Fintype.sum_sum_type]
      have hzero_r : ∑ z : {z : β // z ∈ extraSet i},
          (0 : K) * evalReducedAtom ψ (c.val i) (Sum.inr z : idxType i) = 0 :=
        Finset.sum_eq_zero fun _ _ => zero_mul _
      rw [hzero_r, add_zero]; rfl
  choose coef hcoef using hdecomp
  have hvj_eq : vjGen C ψ A σ t =
      ∑ f : (i : ι) → idxType i, (∏ i : ι, coef i (f i)) •
        (fun c : C => ∏ i : ι, evalReducedAtom ψ (c.val i) (f i)) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vjGen_eq_prod_coord]
    rw [Finset.prod_congr rfl fun i _ => hcoef i c, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
  rw [hvj_eq]
  exact Submodule.sum_mem M fun f _ =>
    Submodule.smul_mem M _ (reduced_factor_mem_span C ψ B M hM hA f)

/-- **Exact Non-Uniform `L`-List Generalized Sauer-Shelah-DS Bound:** For any finite `ι`,
arbitrary label type `β`, `L ≥ 1`, and finite `C : Finset (ι → β)` with `HasListDSDimLe L d`,
`|C| ≤ ∑_{|A| ≤ d} (∏_{i ∈ A} (|V_i| - L)) * (∏_{j ∈ Aᶜ} min(|V_j|, L))`. -/
theorem card_le_listDS_sauer_nonuniform {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β))
    (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    C.card ≤ ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ d),
      (∏ i ∈ A, ((coordLabels C i).card - L)) *
      (∏ j ∈ Aᶜ, min (coordLabels C j).card L) := by
  classical
  let ψ := activeEmbed C
  have hψ := activeEmbed_injOn C
  have hBex : ∀ i : ι,
      ∃ B : Finset β, B ⊆ coordLabels C i ∧ B.card = min (coordLabels C i).card L :=
    fun i => Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  choose B hBV hBcard using hBex
  let Idx := Σ (A : {A : Finset ι // A.card ≤ d}),
    ((i : A.val) → {z : β // z ∈ coordLabels C i.val \ B i.val}) ×
    ((j : (A.valᶜ : Finset ι)) → Fin (min (coordLabels C j.val).card L))
  let fam : Idx → (C → ℚ) := fun ⟨A, σ, t⟩ c =>
    (∏ a : A.val, if c.val a.val = (σ a).val then (1 : ℚ) else 0) *
    (∏ j : (A.valᶜ : Finset ι), (ψ (c.val j.val)) ^ ((t j) : ℕ))
  have hspan_top : Submodule.span ℚ (Set.range fam) = ⊤ := by
    rw [eq_top_iff, ← span_vjGen_eq_top hL hC ψ hψ, Submodule.span_le]
    rintro f ⟨A, hA, σ, t, rfl⟩
    exact prod_coord_mem_reduced_span C ψ B (Submodule.span ℚ (Set.range fam))
      (fun A' hA' σ' t' => Submodule.subset_span ⟨⟨⟨A', hA'⟩, σ', t'⟩, rfl⟩)
      hψ hBV hBcard A hA σ t
  have hfinrank : Module.finrank ℚ (C → ℚ) ≤ Fintype.card Idx := by
    have h1 := finrank_span_le_card (R := ℚ) (Set.range fam)
    rw [hspan_top, finrank_top] at h1
    have hcard_eq : (Set.range fam).toFinset.card = (Finset.univ.image fam).card := by
      congr 1; ext x; simp only [Set.mem_toFinset, Set.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
    calc Module.finrank ℚ (C → ℚ)
        ≤ (Set.range fam).toFinset.card := h1
      _ = (Finset.univ.image fam).card := hcard_eq
      _ ≤ (Finset.univ : Finset Idx).card := Finset.card_image_le
      _ = Fintype.card Idx := Finset.card_univ
  have hcard_lhs : Module.finrank ℚ (C → ℚ) = C.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [hcard_lhs] at hfinrank
  have hcard_idx : Fintype.card Idx =
      ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ d),
        (∏ i ∈ A, ((coordLabels C i).card - L)) *
        (∏ j ∈ Aᶜ, min (coordLabels C j).card L) := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_coe, Fintype.card_fin]
    trans ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ d),
        (∏ i : A, (coordLabels C i.val \ B i.val).card) *
        (∏ j : (Aᶜ : Finset ι), min (coordLabels C j.val).card L)
    · refine Finset.sum_bij (fun A _ => A.val) ?_ ?_ ?_ ?_
      · intro A _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro A hA
        exact ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · refine Finset.sum_congr rfl fun A _ => ?_
      congr 1
      · rw [Finset.prod_coe_sort A (fun i => (coordLabels C i \ B i).card)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hBV i), hBcard i]
        omega
      · exact Finset.prod_coe_sort Aᶜ (fun j => min (coordLabels C j).card L)
  exact hcard_idx ▸ hfinrank

/-- **Exact Uniform `q`-Ary `L`-List Growth Bound:** Over a finite label type `β`, for `L ≥ 1`
and `HasListDSDimLe L d (↑C)`,
`|C| ≤ ∑_{r ≤ d} C(|ι|, r) * (|β| - L) ^ r * L ^ (|ι| - r)`. -/
theorem card_le_listDS_sauer_uniform {ι β : Type*} [Fintype ι] [Fintype β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : Finset (ι → β)) (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    C.card ≤ ∑ r ∈ Finset.range (d + 1),
      (Fintype.card ι).choose r * (Fintype.card β - L) ^ r * L ^ (Fintype.card ι - r) := by
  classical
  have h1 := card_le_listDS_sauer_nonuniform hL C hC
  have h2 : ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ d),
        (∏ i ∈ A, ((coordLabels C i).card - L)) *
        (∏ j ∈ Aᶜ, min (coordLabels C j).card L) ≤
      ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card ≤ d),
        (Fintype.card β - L) ^ A.card * L ^ (Fintype.card ι - A.card) := by
    refine Finset.sum_le_sum fun A _ => Nat.mul_le_mul ?_ ?_
    · calc ∏ i ∈ A, ((coordLabels C i).card - L)
          ≤ ∏ _i ∈ A, (Fintype.card β - L) :=
            Finset.prod_le_prod (fun i _ => Nat.sub_le_sub_right (Finset.card_le_univ _) L)
        _ = (Fintype.card β - L) ^ A.card := Finset.prod_const _
    · calc ∏ j ∈ Aᶜ, min (coordLabels C j).card L
          ≤ ∏ _j ∈ Aᶜ, L := Finset.prod_le_prod (fun j _ => Nat.min_le_right _ _)
        _ = L ^ Aᶜ.card := Finset.prod_const _
        _ = L ^ (Fintype.card ι - A.card) := by rw [Finset.card_compl]
  have h3 := sum_filter_card_le_eq_sum_range (ι := ι) d
    (fun r => (Fintype.card β - L) ^ r * L ^ (Fintype.card ι - r))
  refine h1.trans (h2.trans_eq (h3.trans ?_))
  exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm

end Cslib.MachineLearning.PACLearning
