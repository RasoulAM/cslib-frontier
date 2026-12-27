/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.CapacitatedBipartite
import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.HypergraphExcess
import Mathlib.Tactic.Positivity

/-!
# Deterministic `L`-List One-Inclusion Orientations and Optimal Learners

Original library construction combining the sharp `L`-list one-inclusion hypergraph excess bound
(`listOneInclusionExcess_le`), the capacitated bipartite subgraph theorem
(`Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff`), and Tychonoff compactness on
`V → Finset W` to resolve the multiclass and `L`-list one-inclusion hypergraph orientation
conjecture ([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022];
[CharikarPabbaraju2023]) over arbitrary (possibly uncountable) domains and label spaces.

## Main results

- `exists_finite_listOneInclusionOrientation`: every finite `C : Finset (ι → β)` with
  `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic `L`-list orientation with maximum
  out-degree at most `d`.
- `exists_transfinite_listOneInclusionOrientation`: Tychonoff compactness lifts
  `exists_finite_listOneInclusionOrientation` to arbitrary (possibly uncountable) `α`, `β`, and
  `C : ConceptClass α β`.
- `exists_listOneInclusionLearner_leaveOneOut`: deterministic sample-consistent `L`-list learner
  incurring at most `d` leave-one-out mistakes on every `(m + 1)`-tuple.
- `exists_listOneInclusionLearner_expectedError_le`: deterministic `L`-list learner achieving
  expected `L`-list error at most `d / (m + 1)` on every discrete probability distribution
  `p : PMF α`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [M. Charikar, C. Pabbaraju, *A Characterization of List
  Learnability*][CharikarPabbaraju2023]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
* [D. Haussler, N. Littlestone, M. K. Warmuth, *Predicting `{0, 1}`-Functions on Randomly Drawn
  Points*][HausslerLittlestoneWarmuth1994]
-/

public section

open Finset BigOperators
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

private theorem expectedError_le_of_leaveOneOut_le {α β : Type*} [DecidableEq β] {d m : ℕ}
    (A : LabeledSample α β m → α → Finset β) (c : α → β)
    (hloo : ∀ (x : Fin (m + 1) → α),
      (Finset.univ.filter fun k : Fin (m + 1) =>
        c (x k) ∉ A (fun j : Fin m =>
          (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d)
    (p : PMF α) :
    discreteExpectedListError p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  let errE (y : Fin m → α) (z : α) : ℝ≥0∞ :=
    if c z ∈ A (fun j : Fin m => (y j, c (y j))) z then 0 else 1
  let looE (x : Fin (m + 1) → α) (k : Fin (m + 1)) : ℝ≥0∞ :=
    errE (fun j : Fin m => x (k.succAbove j)) (x k)
  let I : ℝ≥0∞ := ∑' y : Fin m → α, Cslib.Probability.PMF.iid p m y * ∑' z : α, p z * errE y z
  have hexch (k : Fin (m + 1)) :
      (∑' x : Fin (m + 1) → α, Cslib.Probability.PMF.iid p (m + 1) x * looE x k) = I := by
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) := Fin.insertNthEquiv (fun _ => α) k
    rw [← e.tsum_eq, tsum_prod', tsum_comm]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succAbove _ k,
      Cslib.Probability.PMF.iid_apply]
    simp only [e, looE, Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    ring
  have hmul : ((m + 1 : ℕ) : ℝ≥0∞) * I ≤ d := by
    calc ((m + 1 : ℕ) : ℝ≥0∞) * I
        = ∑ k : Fin (m + 1), ∑' x : Fin (m + 1) → α,
            Cslib.Probability.PMF.iid p (m + 1) x * looE x k := by
            simp_rw [hexch]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑' x : Fin (m + 1) → α,
            Cslib.Probability.PMF.iid p (m + 1) x * ∑ k : Fin (m + 1), looE x k := by
            rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            exact tsum_congr fun _ => (Finset.mul_sum ..).symm
      _ ≤ ∑' x : Fin (m + 1) → α, Cslib.Probability.PMF.iid p (m + 1) x * (d : ℝ≥0∞) :=
            tsum_le_tsum fun x => mul_le_mul_right (by
              have hsum : ∑ k : Fin (m + 1), looE x k =
                  ((Finset.univ.filter fun k : Fin (m + 1) =>
                    c (x k) ∉ A (fun j : Fin m =>
                      (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card : ℝ≥0∞) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [looE, errE]
                split_ifs <;> simp
              exact hsum ▸ Nat.cast_le.mpr (hloo x)) _
      _ = (d : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, (Cslib.Probability.PMF.iid p (m + 1)).tsum_coe, one_mul]
  have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top d) hmul
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one] at hreal
  rw [discreteExpectedListError_eq_toReal_tsum, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1),
    mul_comm]
  convert hreal using 3
  exact tsum_congr fun _ => congrArg _ <| tsum_congr fun _ => by
    dsimp only [errE]
    split_ifs <;> rfl

private theorem orientation_hall_condition {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq (ι → β)] {L d : ℕ} (hL : 1 ≤ L) (C : Finset (ι → β))
    (hC : HasListDSDimLe L d (↑C : ConceptClass ι β))
    [∀ i : ι, DecidableEq ({j : ι // j ≠ i} → β)]
    (U : Finset C) :
    let E := Σ i : ι, (C.image (dropCoord i))
    let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
    ∑ _v ∈ U, (Fintype.card ι - d) ≤ ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card := by
  intro E G
  let U' : Finset (ι → β) := U.image Subtype.val
  have hU'sub : U' ⊆ C := fun _ hc => by
    rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
    exact v.property
  have hU'ds : HasListDSDimLe L d (↑U' : ConceptClass ι β) := fun W ⟨P, hPcube, hPmem⟩ =>
    hC W ⟨P, hPcube, fun f hf =>
      let ⟨c, hcU', hcf⟩ := hPmem f hf
      ⟨c, Finset.mem_coe.mpr (hU'sub (Finset.mem_coe.mp hcU')), hcf⟩⟩
  have hfiltG (i : ι) (u : C.image (dropCoord i)) :
      (U.filter fun v => ((⟨i, u⟩ : E), v) ∈ G) = U.filter fun v : C => dropCoord i v.val = u.val :=
    Finset.filter_congr fun _ _ => by simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard (i : ι) (u : {j : ι // j ≠ i} → β) :
      (U.filter fun v : C => dropCoord i v.val = u).card =
        (U'.filter fun c => dropCoord i c = u).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext c
    simp only [U', Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨v, ⟨hvU, hvu⟩, hvc⟩ => ⟨⟨v, hvU, hvc⟩, hvc ▸ hvu⟩,
      fun ⟨⟨v, hvU, hvc⟩, hcu⟩ => ⟨v, ⟨hvU, hvc.symm ▸ hcu⟩, hvc⟩⟩
  have hsum_sigma (f : ℕ → ℕ) :
      ∑ e : E, f (U.filter fun v => (e, v) ∈ G).card =
        ∑ i : ι, ∑ u ∈ C.image (dropCoord i),
          f (U.filter fun v : C => dropCoord i v.val = u).card := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      simp_rw [hfiltG]
      exact Finset.sum_coe_sort (C.image (dropCoord i))
        fun u => f (U.filter fun v : C => dropCoord i v.val = u).card
  have hsum_split :
      (∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)) +
      (∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card) = Fintype.card ι * U.card := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl (g := fun e => (U.filter fun v => (e, v) ∈ G).card) fun _ _ => by omega,
      hsum_sigma fun n => n]
    simp_rw [(Finset.card_eq_sum_card_fiberwise
      fun (v : C) _ => Finset.mem_image_of_mem _ v.property).symm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hex_eq :
      ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L) = listOneInclusionExcess L U' := by
    rw [hsum_sigma (· - L), listOneInclusionExcess_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hcard]
    refine (Finset.sum_subset (Finset.image_subset_image hU'sub) fun u _ hnu => ?_).symm
    rw [show (U'.filter fun c => dropCoord i c = u) = ∅ from
      Finset.filter_eq_empty_iff.mpr fun c hcU' hEq =>
        hnu (hEq ▸ Finset.mem_image_of_mem (dropCoord i) hcU')]
    simp only [Finset.card_empty, Nat.zero_sub]
  have hex_le_dU : listOneInclusionExcess L U' ≤ d * U.card := by
    classical
    exact (listOneInclusionExcess_le hL U' hU'ds).trans
      ((Nat.mul_le_mul_left d (Nat.sub_le _ _)).trans_eq
        (by rw [Finset.card_image_of_injective _ Subtype.val_injective]))
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib,
    mul_comm U.card (Fintype.card ι), mul_comm U.card d, ← hex_eq] at *
  set S_ex := ∑ e : E, ((U.filter fun v => (e, v) ∈ G).card - L)
  set S_min := ∑ e : E, min L (U.filter fun v => (e, v) ∈ G).card
  omega

/-- **Exact Finite Deterministic `L`-List One-Inclusion Orientation:** Every finite class
`C : Finset (ι → β)` with `HasListDSDimLe L d (↑C)` (`L ≥ 1`) admits a deterministic `L`-list
orientation of its one-inclusion hypergraph with maximum out-degree at most `d`. -/
theorem exists_finite_listOneInclusionOrientation {ι β : Type*} [Fintype ι] [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : Finset (ι → β)) (hC : HasListDSDimLe L d (↑C : ConceptClass ι β)) :
    ∃ ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β),
      (∀ i u, (ϕ i u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤ d := by
  classical
  let E := Σ i : ι, (C.image (dropCoord i))
  let G : Finset (E × C) := Finset.univ.filter fun p => dropCoord p.1.1 p.2.val = p.1.2.val
  let r : C → ℕ := fun _ => Fintype.card ι - d
  obtain ⟨M, hMG, hMdegE, hMdegV⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.exists_capacitated_subgraph_iff G (fun _ => L) r).mpr
      fun U => orientation_hall_condition hL C hC U
  let ϕ : (i : ι) → (({j : ι // j ≠ i} → β) → Finset β) := fun i u =>
    if h : u ∈ C.image (dropCoord i) then
      (M.filter fun p => p.1 = ⟨i, ⟨u, h⟩⟩).image fun p => p.2.val i
    else ∅
  refine ⟨ϕ, fun i u => by
    dsimp only [ϕ]
    split_ifs with hu
    · exact Finset.card_image_le.trans (hMdegE ⟨i, ⟨u, hu⟩⟩)
    · simp only [Finset.card_empty, Nat.zero_le], fun c hcC => ?_⟩
  let v : C := ⟨c, hcC⟩
  let saved : Finset ι := Finset.univ.filter fun i : ι =>
    (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v) ∈ M
  have hsaved_card : saved.card = Fintype.card ι - d := (Finset.card_bij
      (fun i _ => (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩, v))
      (fun _ hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
      (fun _ _ _ _ h => congrArg (fun p : E × C => p.1.1) h) fun ⟨⟨i, u⟩, v'⟩ hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpM, rfl⟩
        have hpEq : (⟨i, ⟨dropCoord i c, Finset.mem_image_of_mem _ hcC⟩⟩ : E) = ⟨i, u⟩ :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext (Finset.mem_filter.mp (hMG hpM)).2))
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpEq ▸ hpM⟩, Prod.ext hpEq rfl⟩).trans
      (hMdegV v)
  have hle_univ :
      saved.card + (Finset.univ.filter fun i : ι => c i ∉ ϕ i (dropCoord i c)).card ≤
        Fintype.card ι := by
    refine (Finset.card_union_of_disjoint ?_).symm.trans_le (Finset.card_le_univ _)
    refine Finset.disjoint_left.mpr fun i hiS hiM => (Finset.mem_filter.mp hiM).2 ?_
    have hu : dropCoord i c ∈ C.image (dropCoord i) := Finset.mem_image_of_mem _ hcC
    simp only [ϕ, hu, ↓reduceDIte]
    exact Finset.mem_image.mpr ⟨(⟨i, ⟨dropCoord i c, hu⟩⟩, v),
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiS).2, rfl⟩, rfl⟩
  omega

private theorem compact_orientation_closed_nonempty {α β : Type*} [DecidableEq α]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α)
    [TopologicalSpace (Finset W)] [DiscreteTopology (Finset W)]
    [∀ x : W, DecidableEq ({y : W // y ≠ x} → β)]
    (U : Finset {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}) :
    let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
    let K : Set (V → Finset W) :=
      {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
    IsClosed K ∧ K.Nonempty := by
  intro V K
  refine ⟨?_, ?_⟩
  · let S : Set (U → Finset W) :=
      {J | (∀ v : U, (Finset.univ \ J v).card ≤ d) ∧
        (∀ (x : W) (u : {y : W // y ≠ x} → β),
          (U.attach.filter fun v : U => dropCoord x v.val.val = u ∧ x ∈ J v).card ≤ L)}
    have _discU : DiscreteTopology (U → Finset W) := Pi.discreteTopology
    rw [show K = (fun (I : V → Finset W) (v : U) => I v.val) ⁻¹' S from Set.ext fun I => by
      simp only [K, S, Set.mem_ofPred_eq, Set.mem_preimage]
      have hcard_att (x : W) (u : {y : W // y ≠ x} → β) :
          (U.attach.filter fun v : U => dropCoord x v.val.val = u ∧ x ∈ I v.val).card =
            (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card :=
        card_attach_filter U fun v => dropCoord x v.val = u ∧ x ∈ I v
      simp_rw [hcard_att]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun v => h1 v.val v.property, h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun v hv => h1 ⟨v, hv⟩, h2⟩⟩]
    exact (isClosed_discrete S).preimage (continuous_pi fun v => continuous_apply v.val)
  · classical
    let U' : Finset (W → β) := U.image Subtype.val
    obtain ⟨ϕ, hϕcard, hϕout⟩ := exists_finite_listOneInclusionOrientation hL U' fun S hS => by
      simpa only [Finset.card_map] using hC _ <|
        listDSShatters_map_of_embedding ⟨Subtype.val, Subtype.val_injective⟩ (fun _ hu => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨v, _, rfl⟩
          exact v.property) hS
    let I : V → Finset W := fun v =>
      Finset.univ.filter fun x : W => v.val x ∈ ϕ x (dropCoord x v.val)
    refine ⟨I, fun v hvU => by
      rw [show Finset.univ \ I v =
          Finset.univ.filter fun x : W => v.val x ∉ ϕ x (dropCoord x v.val) from Finset.ext fun _ =>
        by simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and]]
      exact hϕout v.val (Finset.mem_image_of_mem _ hvU), fun x u => ?_⟩
    let F := U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v
    have hinj : Set.InjOn (fun v : V => v.val x) (F : Set V) := fun v₁ hv₁ v₂ hv₂ hEq =>
      Subtype.ext <| eq_of_eval_eq_of_dropCoord_eq hEq <|
        (Finset.mem_filter.mp hv₁).2.1.trans (Finset.mem_filter.mp hv₂).2.1.symm
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card fun _ hy => by
      rcases Finset.mem_image.mp hy with ⟨v, hvF, rfl⟩
      rcases Finset.mem_filter.mp hvF with ⟨_, hdrop, hxI⟩
      simpa only [hdrop] using (Finset.mem_filter.mp hxI).2).trans (hϕcard x u)

/-- **Transfinite `L`-List One-Inclusion Orientation via Tychonoff Compactness:** For arbitrary
(possibly uncountable) domain `α` and label space `β`, `L ≥ 1`, any concept class
`C : ConceptClass α β` with `HasListDSDimLe L d C`, and any finite `W : Finset α`, there exists a
deterministic `L`-list orientation on `W` incurring at most `d` leave-one-out mistakes on every
`c ∈ C`. -/
theorem exists_transfinite_listOneInclusionOrientation {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L)
    (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (W : Finset α) :
    ∃ ϕ : (x : W) → (({y : W // y ≠ x} → β) → Finset β),
      (∀ x u, (ϕ x u).card ≤ L) ∧
      ∀ c ∈ C, (Finset.univ.filter fun x : W =>
        c x.val ∉ ϕ x (fun y => c y.val.val)).card ≤ d := by
  classical
  let V := {f : W → β // ∃ c ∈ C, ∀ x : W, c x.val = f x}
  let _topFinsetW : TopologicalSpace (Finset W) := ⊥
  have _discFinsetW : DiscreteTopology (Finset W) := ⟨rfl⟩
  have _compFinsetW : CompactSpace (Finset W) := Finite.compactSpace
  let K (U : Finset V) : Set (V → Finset W) :=
    {I | (∀ v ∈ U, (Finset.univ \ I v).card ≤ d) ∧
      (∀ (x : W) (u : {y : W // y ≠ x} → β),
        (U.filter fun v => dropCoord x v.val = u ∧ x ∈ I v).card ≤ L)}
  have hK_cl_ne := compact_orientation_closed_nonempty hL C hC W
  have hK_mono {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) : K U₂ ⊆ K U₁ := fun _ hI =>
    ⟨fun v hv => hI.1 v (hsub hv), fun x u =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hI.2 x u)⟩
  obtain ⟨I, hI⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K (fun U₁ U₂ => ⟨U₁ ∪ U₂, hK_mono Finset.subset_union_left, hK_mono Finset.subset_union_right⟩)
    (fun U => (hK_cl_ne U).2) (fun U => (hK_cl_ne U).1.isCompact) (fun U => (hK_cl_ne U).1)
  have hI_mem : ∀ U : Finset V, I ∈ K U := Set.mem_iInter.mp hI
  have hsaved_fin (x : W) (u : {y : W // y ≠ x} → β) :
      ∃ S : Finset β, S.card ≤ L ∧ ∀ v : V, dropCoord x v.val = u → x ∈ I v → v.val x ∈ S := by
    let T : Set V := {v : V | dropCoord x v.val = u ∧ x ∈ I v}
    have hTfin : T.Finite := by_contra fun hinf => by
      obtain ⟨U, hUT, hUcard⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
      have hle := (hI_mem U).2 x u
      rw [Finset.filter_true_of_mem (p := fun v : V => dropCoord x v.val = u ∧ x ∈ I v)
        fun v hv => hUT hv, hUcard] at hle
      omega
    have hUle : hTfin.toFinset.card ≤ L := by
      have hle := (hI_mem hTfin.toFinset).2 x u
      rwa [Finset.filter_true_of_mem (p := fun v : V => dropCoord x v.val = u ∧ x ∈ I v)
        fun v hv => hTfin.mem_toFinset.mp hv] at hle
    exact ⟨hTfin.toFinset.image fun v => v.val x, Finset.card_image_le.trans hUle,
      fun v hdrop hxI => Finset.mem_image_of_mem _ (hTfin.mem_toFinset.mpr ⟨hdrop, hxI⟩)⟩
  choose ϕ hϕcard hϕcov using hsaved_fin
  refine ⟨ϕ, hϕcard, fun c hcC => ?_⟩
  let v : V := ⟨fun x : W => c x.val, ⟨c, hcC, fun _ => rfl⟩⟩
  refine (Finset.card_le_card fun x hx => ?_).trans ((hI_mem {v}).1 v (Finset.mem_singleton_self v))
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxI =>
    (Finset.mem_filter.mp hx).2 (hϕcov x (fun y => c y.val.val) v rfl hxI)⟩

private noncomputable def orientToLearner {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β)) :
    LabeledSample α β m → α → Finset β := fun S z =>
  if h : ∃ j : Fin m, (S j).1 = z then {(S h.choose).2}
  else
    let W : Finset α := insert z (Finset.univ.image fun j : Fin m => (S j).1)
    let zW : W := ⟨z, Finset.mem_insert_self z _⟩
    let u : {y : W // y ≠ zW} → β := fun y =>
      if hy : ∃ j : Fin m, (S j).1 = y.val.val then (S hy.choose).2
      else (by
        exfalso
        rcases Finset.mem_insert.mp y.val.property with hEq | hImg
        · exact y.property (Subtype.ext hEq)
        · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
          exact hy ⟨j, hj⟩)
    ϕ W zW u

private theorem orientToLearner_apply_unseen {α β : Type*} [DecidableEq α] {m : ℕ}
    (ϕ : (W : Finset α) → (x : W) → (({y : W // y ≠ x} → β) → Finset β))
    (c : α → β) (x : Fin (m + 1) → α) (k : Fin (m + 1))
    (hno : ∀ j : Fin m, x (k.succAbove j) ≠ x k) :
    orientToLearner ϕ (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k) =
      ϕ (Finset.univ.image x) ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
        (fun y => c y.val.val) := by
  let W : Finset α := Finset.univ.image x
  have hWeq : insert (x k) (Finset.univ.image fun j : Fin m => x (k.succAbove j)) = W := by
    ext z
    simp only [W, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim (fun hz => ⟨k, hz.symm⟩) fun ⟨j, hj⟩ => ⟨k.succAbove j, hj⟩,
      fun ⟨i, hi⟩ => ?_⟩
    by_cases hik : i = k
    · exact Or.inl (hi ▸ congrArg x hik)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      exact Or.inr ⟨j, hi⟩
  have hu_eq : ∀ (W' : Finset α) (_ : W' = W) (zW' : W') (_ : zW'.val = x k)
      (u' : {y : W' // y ≠ zW'} → β) (_ : ∀ y, u' y = c y.val.val),
      ϕ W' zW' u' =
        ϕ W ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ (fun y => c y.val.val) := by
    rintro W' rfl zW' hz u' hu'
    obtain rfl : zW' = ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩ := Subtype.ext hz
    exact congrArg _ (funext hu')
  simp only [orientToLearner, show ¬ ∃ j : Fin m, (x (k.succAbove j), c (x (k.succAbove j))).1 = x k
    from fun ⟨j, hj⟩ => hno j hj, ↓reduceDIte]
  refine hu_eq _ hWeq _ rfl _ fun y => ?_
  split_ifs with hy
  · exact congrArg c hy.choose_spec
  · rcases Finset.mem_insert.mp y.val.property with hEq | hImg
    · exact (y.property (Subtype.ext hEq)).elim
    · rcases Finset.mem_image.mp hImg with ⟨j, _, hj⟩
      exact (hy ⟨j, hj⟩).elim

/-- **Optimal Deterministic `L`-List One-Inclusion Learner:** For arbitrary `α, β`, `L ≥ 1`,
`C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`, there exists a
deterministic `L`-list learner `A` that is consistent on every realizable `m`-sample and incurs
at most `d` leave-one-out mistakes on every `(m + 1)`-tuple of instances (including repetitions). -/
theorem exists_listOneInclusionLearner_leaveOneOut {α β : Type*} [DecidableEq β]
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      (∀ c ∈ C, ∀ (x : Fin m → α) (i : Fin m),
        c (x i) ∈ A (fun j => (x j, c (x j))) (x i)) ∧
      (∀ c ∈ C, ∀ (x : Fin (m + 1) → α),
        (Finset.univ.filter fun k : Fin (m + 1) =>
          c (x k) ∉ A (fun j : Fin m =>
            (x (k.succAbove j), c (x (k.succAbove j)))) (x k)).card ≤ d) := by
  classical
  choose ϕ hϕcard hϕout using fun W => exists_transfinite_listOneInclusionOrientation hL C hC W
  let A : LabeledSample α β m → α → Finset β := orientToLearner ϕ
  refine ⟨A, fun S z => by
    dsimp only [A, orientToLearner]
    split_ifs
    · simpa only [Finset.card_singleton] using hL
    · exact hϕcard _ _ _, fun c _ x i => by
    have hex : ∃ j : Fin m, (x j, c (x j)).1 = x i := ⟨i, rfl⟩
    simp only [A, orientToLearner, hex, ↓reduceDIte, Finset.mem_singleton]
    exact (congrArg c hex.choose_spec).symm, fun c hcC x => ?_⟩
  let W : Finset α := Finset.univ.image x
  let badIdx : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) =>
    c (x k) ∉ A (fun j : Fin m => (x (k.succAbove j), c (x (k.succAbove j)))) (x k)
  have huniq : ∀ k ∈ badIdx, ∀ j : Fin m, x (k.succAbove j) ≠ x k := fun k hk j hEq =>
    (Finset.mem_filter.mp hk).2 <| by
      have hex : ∃ j' : Fin m, (x (k.succAbove j'), c (x (k.succAbove j'))).1 = x k := ⟨j, hEq⟩
      simp only [A, orientToLearner, hex, ↓reduceDIte, Finset.mem_singleton]
      exact (congrArg c hex.choose_spec).symm
  let toW (k : Fin (m + 1)) : W := ⟨x k, Finset.mem_image_of_mem x (Finset.mem_univ k)⟩
  have hinj : Set.InjOn toW (badIdx : Set (Fin (m + 1))) :=
      fun k₁ hk₁ k₂ _ hEq => by_contra fun hne => by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    exact huniq k₁ hk₁ j (hj ▸ (congrArg Subtype.val hEq).symm)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card fun _ hw => by
    rcases Finset.mem_image.mp hw with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      orientToLearner_apply_unseen ϕ c x k (huniq k hk) ▸ (Finset.mem_filter.mp hk).2⟩).trans
    (hϕout W c hcC)

/-- **Exact Expected `L`-List Error Upper Bound `≤ d / (m + 1)`:** For arbitrary `α, β`, `L ≥ 1`,
`C : ConceptClass α β` with `HasListDSDimLe L d C`, and any sample size `m : ℕ`, there exists a
deterministic `L`-list learner `A` whose expected `L`-list error is at most `d / (m + 1)` for
every target `c ∈ C` and every discrete probability distribution `p : PMF α`. -/
theorem exists_listOneInclusionLearner_expectedError_le {α β : Type*}
    {L d : ℕ} (hL : 1 ≤ L) (C : ConceptClass α β) (hC : HasListDSDimLe L d C) (m : ℕ) :
    ∃ A : LabeledSample α β m → α → Finset β,
      (∀ S x, (A S x).card ≤ L) ∧
      ∀ c ∈ C, ∀ p : PMF α,
        discreteExpectedListError p A c ≤ (d : ℝ) / ((m : ℝ) + 1) := by
  classical
  obtain ⟨A, hAcard, _, hAloo⟩ := exists_listOneInclusionLearner_leaveOneOut hL C hC m
  exact ⟨A, hAcard, fun c hcC p => expectedError_le_of_leaveOneOut_le A c (hAloo c hcC) p⟩

end Cslib.MachineLearning.PACLearning
