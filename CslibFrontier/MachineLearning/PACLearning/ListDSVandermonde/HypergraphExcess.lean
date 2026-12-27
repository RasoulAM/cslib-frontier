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
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Sharp `L`-List One-Inclusion Hypergraph Excess Bound

Original library proof resolving the Daniely-Shalev-Shwartz one-inclusion hypergraph density
conjecture [DanielyShalevShwartz2014] for all list sizes `L ≥ 1` ([CharikarPabbaraju2023]) and
arbitrary label spaces `β` with sharp constant `d`: quotienting `ℚ ^ C` by the constant subspace
`ℚ · 1` and double-counting Vandermonde-junta basis supports yields
`listOneInclusionExcess L C ≤ d * (C.card - 1)`.

## Main results

- `listOneInclusionExcess_le`: for every finite class `C : Finset (ι → β)` with
  `HasListDSDimLe L d (↑C)` (`L ≥ 1`), `listOneInclusionExcess L C ≤ d * (C.card - 1)`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [M. Charikar, C. Pabbaraju, *A Characterization of List
  Learnability*][CharikarPabbaraju2023]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [D. Haussler, *Sphere Packing Numbers for Subsets of the Boolean `n`-Cube with Bounded
  Vapnik-Chervonenkis Dimension*][Haussler1995]
-/

public section

open Finset BigOperators

namespace Cslib.MachineLearning.PACLearning

private theorem finrank_le_card_of_le_span_range {K V α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [Fintype α] {M : Submodule K V} (g : α → V)
    (hM : M ≤ Submodule.span K (Set.range g)) :
    Module.finrank K M ≤ Fintype.card α := by
  classical
  have hcard_eq : (Set.range g).toFinset.card = (Finset.univ.image g).card := by
    congr 1
    ext x
    simp only [Set.mem_toFinset, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  calc Module.finrank K M
      ≤ Module.finrank K (Submodule.span K (Set.range g)) := Submodule.finrank_mono hM
    _ ≤ (Set.range g).toFinset.card := finrank_span_le_card (R := K) (Set.range g)
    _ = (Finset.univ.image g).card := hcard_eq
    _ ≤ (Finset.univ : Finset α).card := Finset.card_image_le
    _ = Fintype.card α := Finset.card_univ

private theorem finrank_le_card_of_span_range_eq_top {K V α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] [Fintype α] (g : α → V)
    (hspan : Submodule.span K (Set.range g) = ⊤) :
    Module.finrank K V ≤ Fintype.card α := by
  have h := finrank_le_card_of_le_span_range (M := ⊤) g (by rw [hspan])
  rwa [finrank_top] at h

private noncomputable def coordSpan {ι β : Type*} (L : ℕ) (C : Finset (ι → β))
    (ψ : β → ℚ) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] : Submodule ℚ (C → ℚ) :=
  Submodule.span ℚ {f : C → ℚ | ∃ (u : {j : ι // j ≠ i} → β) (s : Fin L),
    f = fun c : C => if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0}

private theorem oneVec_mem_coordSpan {ι β : Type*} {L : ℕ} (hL : 1 ≤ L)
    (C : Finset (ι → β)) (ψ : β → ℚ) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    (fun _ : C => (1 : ℚ)) ∈ coordSpan L C ψ i := by
  have hsum : (fun _ : C => (1 : ℚ)) = ∑ u ∈ C.image (dropCoord i),
      (fun c : C => if dropCoord i c.val = u then
        (ψ (c.val i)) ^ ((⟨0, hL⟩ : Fin L) : ℕ) else 0) := by
    ext c
    simp only [Finset.sum_apply, pow_zero]
    rw [Finset.sum_eq_single (dropCoord i c.val)]
    · simp only [↓reduceIte]
    · intro u _ hne; simp only [Ne.symm hne, ↓reduceIte]
    · intro hni; exact absurd (Finset.mem_image_of_mem _ c.property) hni
  rw [hsum]
  exact Submodule.sum_mem _ fun u _ => Submodule.subset_span ⟨u, ⟨0, hL⟩, rfl⟩

private theorem vjGen_mem_coordSpan_of_notMem {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {L : ℕ} (C : Finset (ι → β)) (ψ : β → ℚ)
    {A : Finset ι} (σ : A → β) (t : ι → Fin L) {i : ι} (hiA : i ∉ A)
    [DecidableEq ({j : ι // j ≠ i} → β)] :
    vjGen C ψ A σ t ∈ coordSpan L C ψ i := by
  let coefU (u : {j : ι // j ≠ i} → β) : ℚ :=
    if ∀ a : A, u ⟨a.val, fun h => hiA (h ▸ a.property)⟩ = σ a
    then ∏ j ∈ (Aᶜ.erase i).attach,
      (ψ (u ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)) ^ ((t j.val) : ℕ)
    else 0
  have hdecomp : vjGen C ψ A σ t =
      ∑ u ∈ C.image (dropCoord i),
        coefU u • (fun c : C =>
          if dropCoord i c.val = u then (ψ (c.val i)) ^ ((t i) : ℕ) else 0) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (dropCoord i c.val)]
    · simp only [↓reduceIte, vjGen, coefU]
      have hcond : (∀ a : A, c.val a.val = σ a) ↔
          (∀ a : A, dropCoord i c.val ⟨a.val, fun h => hiA (h ▸ a.property)⟩ = σ a) := Iff.rfl
      by_cases hall : ∀ a : A, c.val a.val = σ a
      · have hall' := hcond.mp hall; split_ifs
        rw [← Finset.mul_prod_erase Aᶜ (fun j => (ψ (c.val j)) ^ ((t j) : ℕ))
          (Finset.mem_compl.mpr hiA), mul_comm]
        congr 1; rw [← Finset.prod_attach (Aᶜ.erase i)]; rfl
      · have hnot' : ¬ ∀ a : A, dropCoord i c.val ⟨a.val, fun h => hiA (h ▸ a.property)⟩ = σ a :=
          fun h => hall (hcond.mpr h)
        split_ifs; simp only [zero_mul]
    · intro u _ hne; simp only [Ne.symm hne, ↓reduceIte, mul_zero]
    · intro hni; exact absurd (Finset.mem_image_of_mem _ c.property) hni
  rw [hdecomp]
  exact Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, t i, rfl⟩)

private theorem finrank_biSup_le_sum {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (s : Finset α) (T : α → Submodule K V) :
    Module.finrank K (⨆ u ∈ s, T u : Submodule K V) ≤ ∑ u ∈ s, Module.finrank K (T u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ u ∈ (∅ : Finset α), T u : Submodule K V) = ⊥ :=
      iSup_eq_bot.mpr fun _ => iSup_eq_bot.mpr fun h => (Finset.notMem_empty _ h).elim
    rw [hbot, finrank_bot, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert a s T]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (T a) (⨆ u ∈ s, T u)
    omega

private theorem finrank_coordSpan_le {ι β : Type*} (L : ℕ) (C : Finset (ι → β))
    (ψ : β → ℚ) (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    Module.finrank ℚ (coordSpan L C ψ i) ≤
      ∑ u ∈ C.image (dropCoord i), min (C.filter fun c => dropCoord i c = u).card L := by
  let Tu (u : {j : ι // j ≠ i} → β) : Submodule ℚ (C → ℚ) :=
    Submodule.span ℚ (Set.range fun s : Fin L =>
      (fun c : C => if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0))
  have hT_le : coordSpan L C ψ i ≤ ⨆ u ∈ C.image (dropCoord i), Tu u := by
    rw [coordSpan, Submodule.span_le]
    rintro f ⟨u, s, rfl⟩
    by_cases hu : u ∈ C.image (dropCoord i)
    · exact (le_iSup₂ (f := fun u' (_ : u' ∈ C.image (dropCoord i)) => Tu u') u hu)
        (Submodule.subset_span ⟨s, rfl⟩)
    · have hf0 : (fun c : C =>
          if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0) = 0 := by
        ext c
        have hne : dropCoord i c.val ≠ u := fun h => hu (h ▸ Finset.mem_image_of_mem _ c.property)
        simp only [hne, ↓reduceIte, Pi.zero_apply]
      rw [hf0]; exact Submodule.zero_mem _
  have hTu_le_L : ∀ u, Module.finrank ℚ (Tu u) ≤ L := fun u => by
    simpa only [Fintype.card_fin] using finrank_le_card_of_le_span_range (M := Tu u)
      (fun s : Fin L => fun c : C =>
        if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0) le_rfl
  have hTu_le_fib : ∀ u, Module.finrank ℚ (Tu u) ≤
      (C.filter fun c => dropCoord i c = u).card := fun u => by
    have : DecidableEq C := Classical.decEq C
    let fibC : Finset C := C.attach.filter fun c => dropCoord i c.val = u
    let g : fibC → (C → ℚ) := fun c => (Pi.single c.val (1 : ℚ) : C → ℚ)
    have hTu_sub : Tu u ≤ Submodule.span ℚ (Set.range g) := by
      rw [Submodule.span_le]
      rintro f ⟨s, rfl⟩
      have hsum : (fun c : C => if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0) =
          ∑ c : fibC, ((ψ (c.val.val i)) ^ (s : ℕ)) • g c := by
        ext c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, Pi.single_apply]
        by_cases hcu : dropCoord i c.val = u
        · simp only [hcu, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcu⟩⟩]
          · simp only [↓reduceIte, mul_one]
          · intro c' _ hne
            simp only [show c ≠ c'.val from fun h => hne (Subtype.ext h.symm), ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hcu, ↓reduceIte]
          refine (Finset.sum_eq_zero fun c' _ => ?_).symm
          simp only [show c ≠ c'.val from fun h => hcu (h ▸ (Finset.mem_filter.mp c'.property).2),
            ↓reduceIte, mul_zero]
      change (fun c : C => if dropCoord i c.val = u then (ψ (c.val i)) ^ (s : ℕ) else 0) ∈
        Submodule.span ℚ (Set.range g)
      rw [hsum]
      exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
    exact (finrank_le_card_of_le_span_range g hTu_sub).trans_eq (by
      rw [Fintype.card_coe]; exact card_attach_filter C (fun c => dropCoord i c = u))
  calc Module.finrank ℚ (coordSpan L C ψ i)
      ≤ Module.finrank ℚ (⨆ u ∈ C.image (dropCoord i), Tu u : Submodule ℚ (C → ℚ)) :=
        Submodule.finrank_mono hT_le
    _ ≤ ∑ u ∈ C.image (dropCoord i), Module.finrank ℚ (Tu u) := finrank_biSup_le_sum _ Tu
    _ ≤ ∑ u ∈ C.image (dropCoord i), min (C.filter fun c => dropCoord i c = u).card L :=
        Finset.sum_le_sum fun u _ => le_min (hTu_le_fib u) (hTu_le_L u)

private theorem finrank_quot_coordSpan_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {L : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β)) (ψ : β → ℚ)
    {M₁ : Submodule ℚ (C → ℚ)} (hM₁ : M₁ = Submodule.span ℚ ({fun _ : C => (1 : ℚ)} : Set (C → ℚ)))
    {Bq : Set ((C → ℚ) ⧸ M₁)} (hBq_span : Submodule.span ℚ Bq = ⊤)
    (hBq_fin : Bq.Finite) (A_of : hBq_fin.toFinset → Finset ι)
    (σ_of : ∀ q, A_of q → β) (t_of : hBq_fin.toFinset → ι → Fin L)
    (hq_eq : ∀ q : hBq_fin.toFinset, M₁.mkQ (vjGen C ψ (A_of q) (σ_of q) (t_of q)) = q.val)
    (i : ι) [DecidableEq ({j : ι // j ≠ i} → β)] :
    Module.finrank ℚ ((C → ℚ) ⧸ coordSpan L C ψ i) ≤
      (hBq_fin.toFinset.attach.filter fun q => i ∈ A_of q).card := by
  classical
  have hM₁_le : M₁ ≤ coordSpan L C ψ i := by
    rw [hM₁, Submodule.span_le]; rintro _ rfl; exact oneVec_mem_coordSpan hL C ψ i
  let π : ((C → ℚ) ⧸ M₁) →ₗ[ℚ] ((C → ℚ) ⧸ coordSpan L C ψ i) :=
    Submodule.liftQ M₁ (coordSpan L C ψ i).mkQ fun x hx =>
      (Submodule.Quotient.mk_eq_zero _).mpr (hM₁_le hx)
  let keep := hBq_fin.toFinset.attach.filter fun q => i ∈ A_of q
  let g : keep → ((C → ℚ) ⧸ coordSpan L C ψ i) := fun q => π q.val.val
  have hspanQ : Submodule.span ℚ (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (coordSpan L C ψ i) y
    have hmem_pi : ∀ v ∈ Submodule.span ℚ Bq, π v ∈ Submodule.span ℚ (Set.range g) := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem z hz =>
        let q : hBq_fin.toFinset := ⟨z, hBq_fin.mem_toFinset.mpr hz⟩
        by_cases hi : i ∈ A_of q
        · exact Submodule.subset_span
            ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hi⟩⟩, rfl⟩
        · have hzero : π z = 0 := by
            have hqeq : z = M₁.mkQ (vjGen C ψ (A_of q) (σ_of q) (t_of q)) := (hq_eq q).symm
            rw [hqeq]
            exact (Submodule.Quotient.mk_eq_zero _).mpr (vjGen_mem_coordSpan_of_notMem C ψ _ _ hi)
          rw [hzero]; exact Submodule.zero_mem _
      | zero => simp only [map_zero, Submodule.zero_mem]
      | add _ _ _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | smul _ _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
    exact hmem_pi (M₁.mkQ x) (by rw [hBq_span]; trivial)
  simpa only [Fintype.card_coe] using finrank_le_card_of_span_range_eq_top g hspanQ

/-- **Exact `L`-List One-Inclusion Hypergraph Excess Bound:** For every finite class
`C : Finset (ι → β)` with `HasListDSDimLe L d (↑C)` (`L ≥ 1`),
`listOneInclusionExcess L C ≤ d * (C.card - 1)`. -/
theorem listOneInclusionExcess_le {ι β : Type*} [Fintype ι]
    {L d : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β))
    (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    listOneInclusionExcess L C ≤ d * (C.card - 1) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp only [listOneInclusionExcess, Finset.image_empty, Finset.sum_empty,
      Finset.sum_const_zero, Nat.zero_le]
  let ψ := activeEmbed C
  let S : Set (C → ℚ) := {f : C → ℚ | ∃ (A : Finset ι) (_ : A.card ≤ d) (σ : A → β)
    (t : ι → Fin L), f = vjGen C ψ A σ t}
  let oneVec : C → ℚ := fun _ => 1
  have hone_ne : oneVec ≠ 0 := by
    rcases hCne with ⟨c₀, hc₀⟩
    intro h; have h0 := congrFun h ⟨c₀, hc₀⟩; simp only [oneVec, Pi.zero_apply, one_ne_zero] at h0
  let M₁ : Submodule ℚ (C → ℚ) := Submodule.span ℚ ({oneVec} : Set (C → ℚ))
  have hW₁_rank : Module.finrank ℚ ((C → ℚ) ⧸ M₁) = C.card - 1 := by
    have h := Submodule.finrank_quotient_add_finrank M₁
    have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr hCne
    rw [Module.finrank_pi, Fintype.card_coe, finrank_span_singleton hone_ne] at h; omega
  have hSq_span : Submodule.span ℚ (M₁.mkQ '' S) = ⊤ := by
    rw [← Submodule.map_span, span_vjGen_eq_top hL hC ψ (activeEmbed_injOn C),
      Submodule.map_top, LinearMap.range_eq_top]
    exact Submodule.Quotient.mk_surjective M₁
  obtain ⟨Bq, hBq_sub, hBq_span, hBq_li⟩ := exists_linearIndependent ℚ (M₁.mkQ '' S)
  rw [hSq_span] at hBq_span
  have hBq_fin : Bq.Finite := hBq_li.finite
  let Bfin : Finset ((C → ℚ) ⧸ M₁) := hBq_fin.toFinset
  have hBcard : Bfin.card = C.card - 1 := by
    let eB : Bfin ≃ Bq :=
      ⟨fun x => ⟨x.val, hBq_fin.mem_toFinset.mp x.property⟩,
       fun x => ⟨x.val, hBq_fin.mem_toFinset.mpr x.property⟩, fun _ => rfl, fun _ => rfl⟩
    let bas : Module.Basis Bfin ℚ ((C → ℚ) ⧸ M₁) :=
      Module.Basis.mk (v := fun x : Bfin => x.val) (hBq_li.comp eB eB.injective) (by
        rw [← hBq_span]
        have hrg : Set.range (fun x : Bfin => x.val) = Bq := by
          ext v
          simp only [Set.mem_range, Subtype.exists, Bfin, Set.Finite.mem_toFinset, exists_prop,
            exists_eq_right]
        rw [hrg])
    have hfr := Module.finrank_eq_card_basis bas
    rw [hW₁_rank, Fintype.card_coe] at hfr; exact hfr.symm
  have hLift : ∀ q : Bfin, ∃ (A : Finset ι) (_ : A.card ≤ d) (σ : A → β) (t : ι → Fin L),
      M₁.mkQ (vjGen C ψ A σ t) = q.val := fun q => by
    rcases hBq_sub (hBq_fin.mem_toFinset.mp q.property) with ⟨_, ⟨A, hA, σ, t, rfl⟩, hfq⟩
    exact ⟨A, hA, σ, t, hfq⟩
  choose A_of hA_card σ_of t_of hq_eq using hLift
  have hex_i : ∀ i : ι,
      ∑ u ∈ C.image (dropCoord i), ((C.filter fun c => dropCoord i c = u).card - L) ≤
        Module.finrank ℚ ((C → ℚ) ⧸ coordSpan L C ψ i) := fun i => by
    have hfib_sum :
        ∑ u ∈ C.image (dropCoord i), (C.filter fun c => dropCoord i c = u).card = C.card :=
      (Finset.card_eq_sum_card_fiberwise (f := dropCoord i) (s := C) (t := C.image (dropCoord i))
        fun c hc => Finset.mem_image_of_mem _ hc).symm
    have hsplit :
        (∑ u ∈ C.image (dropCoord i), ((C.filter fun c => dropCoord i c = u).card - L)) +
        (∑ u ∈ C.image (dropCoord i), min (C.filter fun c => dropCoord i c = u).card L) =
          C.card := by
      rw [← Finset.sum_add_distrib, ← hfib_sum]
      exact Finset.sum_congr rfl fun _ _ => by omega
    have hrank := Submodule.finrank_quotient_add_finrank (coordSpan L C ψ i)
    rw [Module.finrank_pi, Fintype.card_coe] at hrank
    have hTle := finrank_coordSpan_le L C ψ i
    omega
  calc listOneInclusionExcess L C
      = ∑ i : ι, ∑ u ∈ C.image (dropCoord i), ((C.filter fun c => dropCoord i c = u).card - L) :=
        listOneInclusionExcess_eq L C
    _ ≤ ∑ i : ι, Module.finrank ℚ ((C → ℚ) ⧸ coordSpan L C ψ i) :=
        Finset.sum_le_sum fun i _ => hex_i i
    _ ≤ ∑ i : ι, (Bfin.attach.filter fun q => i ∈ A_of q).card :=
        Finset.sum_le_sum fun i _ =>
          finrank_quot_coordSpan_le hL C ψ rfl hBq_span hBq_fin A_of σ_of t_of hq_eq i
    _ = ∑ q ∈ Bfin.attach, (A_of q).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.card_filter]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ ≤ ∑ _q ∈ Bfin.attach, d := Finset.sum_le_sum fun q _ => hA_card q
    _ = d * (C.card - 1) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_attach, hBcard, mul_comm]

end Cslib.MachineLearning.PACLearning
