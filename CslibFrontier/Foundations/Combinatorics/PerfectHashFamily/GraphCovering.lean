/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.IID.Birthday
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Shearer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multipartite graph-covering entropy and injective-subset bounds for perfect hash families

This module develops the finite Shannon-entropy and combinatorial-counting foundations for the
Fredman–Komlós (1984) lower bound on perfect hash families [FredmanKomlos1984] [Korner1986]
[Radhakrishnan2003] [Jukna2011] [CoverThomas2006]:

1. **Multipartite graph-covering entropy (`logb_card_le_sum_card_div_mul_logb_parts`,
   `card_mul_logb_card_le_sum_card_mul_logb_parts`,
   `card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le`):**
   Suppose the complete graph on a finite vertex set `V` is covered by a finite family of complete
   `r i`-partite graphs (`1 ≤ r i`), where the `i`-th graph lives on a vertex subset `S i ⊆ V` with
   part assignment `c i : V → Fin (r i)` separating every pair of distinct vertices covered by `i`.
   Sampling `X ~ Uniform(V)` and, conditionally on `X`, independently outputting `c i X` when
   `X ∈ S i` and an independent uniform symbol in `Fin (r i)` when `X ∉ S i`, uniquely determines
   `X` from the output tuple `Y`. Combining `Cslib.Probability.PMF.entropy_bind_pair`,
   `entropy_pi`, `entropy_map_eq_iff`, and subadditivity `entropy_le_sum_entropy_map_eval` yields
   `|V| · log₂ |V| ≤ ∑ i, |S i| · log₂ (r i)` [FredmanKomlos1984] [Korner1986] [Radhakrishnan2003].
2. **Hansel / Katona–Szemerédi bipartite covering lemma (`hansel_bipartite_covering`):**
   Specializing to `r i = 2` (complete bipartite graphs on disjoint vertex sets `A i, B i`) yields
   `|V| · log₂ |V| ≤ ∑ i, (|A i| + |B i|)` [Hansel1964] [KatonaSzemeredi1967] [Jukna2011].
3. **Injective-subset maximization (`card_filter_injective_comp_eq_factorial_mul`,
   `card_powersetCard_injOn_le_choose_mul_div_pow`):**
   Applying `Cslib.Probability.PMF.iid_injective_le_descFactorial_div_pow` to the pushforward of
   uniform sampling along any map `f : α → β` proves that the number of `t`-element subsets of `α`
   on which `f` is injective is at most `C(|β|, t) · (|α| / |β|) ^ t`.
4. **Exact `(t - 1)`-prefix extension double-counting (`sum_powersetCard_extension_injOn`,
   `choose_pred_mul_sub_eq_mul_choose`):**
   Relates the sum over `(t - 1)`-subsets `A` of valid injective extensions `x ∉ A` to `t` times
   the number of `t`-subsets on which `f` is injective.

## Main results

* `Cslib.logb_card_le_sum_card_div_mul_logb_parts`,
  `Cslib.card_mul_logb_card_le_sum_card_mul_logb_parts`,
  `Cslib.card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le`: multipartite graph-covering
  entropy lower bounds.
* `Cslib.hansel_bipartite_covering`: Hansel / Katona–Szemerédi bipartite covering bound
  `|V| · log₂ |V| ≤ ∑ i, (|A i| + |B i|)`.
* `Cslib.card_filter_injective_comp_eq_factorial_mul`,
  `Cslib.card_powersetCard_injOn_le_choose_mul_div_pow`: injective `t`-subset maximization bound
  from uniform birthday optimality.
* `Cslib.sum_powersetCard_extension_injOn`, `Cslib.choose_pred_mul_sub_eq_mul_choose`: exact
  prefix-extension double-counting and binomial identity.

## References

* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [M. L. Fredman, J. Komlós, *On the Size of Separating Systems and Families of Perfect Hash
  Functions*][FredmanKomlos1984]
* [G. Hansel, *Nombre minimal de contacts de fermeture nécessaires pour réaliser une fonction
  booléenne symétrique de n variables*][Hansel1964]
* [S. Jukna, *Extremal Combinatorics: With Applications in Computer Science*][Jukna2011]
* [G. Katona, E. Szemerédi, *On a Problem of Graph Theory*][KatonaSzemeredi1967]
* [J. Körner, *Fredman–Komlós Bounds and Information Theory*][Korner1986]
* [J. Radhakrishnan, *Entropy and Counting*][Radhakrishnan2003]
-/

public section

namespace Cslib

open Cslib.Probability.PMF
open scoped BigOperators

/-! ### Section 1: Multipartite graph-covering entropy and Hansel's bipartite covering lemma -/

section GraphCovering

/-- **Multipartite graph-covering entropy bound**: if a finite family of complete `r i`-partite
graphs on vertex subsets `S i ⊆ V` with part assignments `c i : V → Fin (r i)` covers every pair of
distinct vertices in a nonempty finite set `V`, then
`log₂ |V| ≤ ∑ i, (|S i| / |V|) · log₂ (r i)`. -/
theorem logb_card_le_sum_card_div_mul_logb_parts
    {V ι : Type*} [Fintype V] [Nonempty V] [Fintype ι]
    (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i)
    (S : ι → Finset V) (c : (i : ι) → V → Fin (r i))
    (hcov : ∀ u v : V, u ≠ v → ∃ i : ι, u ∈ S i ∧ v ∈ S i ∧ c i u ≠ c i v) :
    Real.logb 2 (Fintype.card V) ≤
      ∑ i : ι, ((S i).card : ℝ) / (Fintype.card V : ℝ) * Real.logb 2 (r i) := by
  classical
  let (i : ι) : Nonempty (Fin (r i)) := ⟨⟨0, hr i⟩⟩
  let K : V → PMF (∀ i : ι, Fin (r i)) := fun x =>
    pi fun i : ι => if x ∈ S i then PMF.pure (c i x) else uniformOfFintype (Fin (r i))
  let J : PMF (V × (∀ i : ι, Fin (r i))) :=
    (uniformOfFintype V).bind fun x => (K x).map (x, ·)
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_ent : ∀ x : V,
      entropy (K x) = ∑ i : ι, if x ∈ S i then (0 : ℝ) else Real.logb 2 (r i) := fun x => by
    dsimp only [K]
    rw [entropy_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hx
    · exact entropy_pure _
    · simpa only [Fintype.card_fin] using entropy_uniform (α := Fin (r i))
  have hJ_ent : entropy J = Real.logb 2 (Fintype.card V) +
      ∑ i : ι, (1 - ((S i).card : ℝ) / (Fintype.card V : ℝ)) * Real.logb 2 (r i) := by
    dsimp only [J]
    rw [entropy_bind_pair, entropy_uniform]
    congr 1
    simp_rw [uniformOfFintype_apply_toReal, hK_ent, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ x : V, (Fintype.card V : ℝ)⁻¹ *
        (if x ∈ S i then (0 : ℝ) else Real.logb 2 (r i)) =
        (Fintype.card V : ℝ)⁻¹ *
          ((Finset.univ \ S i).card : ℝ) * Real.logb 2 (r i) := by
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      have hite : ∀ x : V, (if x ∈ S i then (0 : ℝ) else Real.logb 2 (r i)) =
          if x ∈ Finset.univ \ S i then Real.logb 2 (r i) else 0 := fun x => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        split_ifs <;> tauto
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ (S i))]
    field_simp [hV_pos.ne']
  have hinj : Set.InjOn Prod.snd J.support := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (hy : y₁ = y₂)
    subst hy
    suffices x₁ = x₂ by
      subst this
      rfl
    by_contra hne
    obtain ⟨i, hx₁, hx₂, hne_c⟩ := hcov x₁ x₂ hne
    have hy_mem : ∀ x : V, (x, y₁) ∈ J.support → y₁ ∈ (K x).support := fun x hx => by
      rw [PMF.mem_support_iff] at hx ⊢
      intro h0
      apply hx
      simp only [J, bind_map_prodMk_apply, h0, mul_zero]
    have hc_eq : ∀ x : V, x ∈ S i → (x, y₁) ∈ J.support → y₁ i = c i x := fun x hxS hxJ => by
      have hm := (mem_support_pi_iff _ y₁).1 (hy_mem x hxJ) i
      simp only [hxS, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hm
      exact hm
    exact hne_c ((hc_eq x₁ hx₁ h₁).symm.trans (hc_eq x₂ hx₂ h₂))
  have hsub : entropy J ≤ ∑ i : ι, Real.logb 2 (r i) := by
    calc entropy J
        = entropy (J.map Prod.snd) := ((entropy_map_eq_iff J _).2 hinj).symm
      _ ≤ ∑ i : ι, entropy ((J.map Prod.snd).map fun y => y i) :=
          entropy_le_sum_entropy_map_eval (J.map Prod.snd)
      _ ≤ ∑ i : ι, Real.logb 2 (r i) :=
          Finset.sum_le_sum fun i _ => by
            simpa only [Fintype.card_fin] using
              entropy_le_log_card ((J.map Prod.snd).map fun y => y i)
  have hsum_id :
      (∑ i : ι, (1 - ((S i).card : ℝ) / (Fintype.card V : ℝ)) * Real.logb 2 (r i)) +
        (∑ i : ι, ((S i).card : ℝ) / (Fintype.card V : ℝ) * Real.logb 2 (r i)) =
        ∑ i : ι, Real.logb 2 (r i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- Multiplied-out multipartite graph-covering entropy bound, valid for any finite type `V`
(including empty `V`): `|V| · log₂ |V| ≤ ∑ i, |S i| · log₂ (r i)`. -/
theorem card_mul_logb_card_le_sum_card_mul_logb_parts
    {V ι : Type*} [Fintype V] [Fintype ι]
    (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i)
    (S : ι → Finset V) (c : (i : ι) → V → Fin (r i))
    (hcov : ∀ u v : V, u ≠ v → ∃ i : ι, u ∈ S i ∧ v ∈ S i ∧ c i u ≠ c i v) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      ∑ i : ι, ((S i).card : ℝ) * Real.logb 2 (r i) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) ?_
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr i)
  · have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h := mul_le_mul_of_nonneg_left
      (logb_card_le_sum_card_div_mul_logb_parts r hr S c hcov) hV_pos.le
    rw [Finset.mul_sum] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    field_simp [hV_pos.ne']

/-- Subset-and-image form of the multipartite graph-covering entropy bound: if every distinct pair
`u, v ∈ W` is separated by some `c i` on `S i`, and `c i` takes at most `r i` values (`1 ≤ r i`) on
`W ∩ S i`, then `|W| · log₂ |W| ≤ ∑ i, |W ∩ S i| · log₂ (r i)`. -/
theorem card_mul_logb_card_le_sum_inter_mul_logb_of_card_image_le
    {V ι β : Type*} [DecidableEq V] [Fintype ι] [DecidableEq β]
    (W : Finset V) (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i)
    (S : ι → Finset V) (c : ι → V → β)
    (hcard : ∀ i, ((W ∩ S i).image (c i)).card ≤ r i)
    (hcov : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∃ i : ι, u ∈ S i ∧ v ∈ S i ∧ c i u ≠ c i v) :
    (W.card : ℝ) * Real.logb 2 W.card ≤
      ∑ i : ι, ((W ∩ S i).card : ℝ) * Real.logb 2 (r i) := by
  let S' : ι → Finset ↥W := fun i => Finset.univ.filter fun x : ↥W => x.val ∈ S i
  let c' : (i : ι) → ↥W → Fin (r i) := fun i x =>
    if hx : x.val ∈ S i then
      Fin.castLE (hcard i)
        (((W ∩ S i).image (c i)).equivFin
          ⟨c i x.val, Finset.mem_image.2 ⟨x.val, Finset.mem_inter.2 ⟨x.property, hx⟩, rfl⟩⟩)
    else
      ⟨0, hr i⟩
  have hcov' : ∀ u v : ↥W, u ≠ v → ∃ i : ι, u ∈ S' i ∧ v ∈ S' i ∧ c' i u ≠ c' i v := by
    intro u v huv
    have hne : u.val ≠ v.val := fun h => huv (Subtype.ext h)
    obtain ⟨i, huS, hvS, hne_c⟩ := hcov u.val u.property v.val v.property hne
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, huS⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hvS⟩, ?_⟩
    dsimp only [c']
    simp only [huS, hvS, ↓reduceDIte]
    intro heq
    have hfin := Fin.castLE_injective (hcard i) heq
    have hsub := ((W ∩ S i).image (c i)).equivFin.injective hfin
    exact hne_c (congrArg Subtype.val hsub)
  have hbound := card_mul_logb_card_le_sum_card_mul_logb_parts r hr S' c' hcov'
  rw [Fintype.card_coe] at hbound
  refine hbound.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  congr 2
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_inter.2 ⟨x.property, (Finset.mem_filter.1 hx).2⟩
  · intro x₁ _ x₂ _ hEq
    exact Subtype.ext hEq
  · intro x hx
    obtain ⟨hxW, hxS⟩ := Finset.mem_inter.1 hx
    exact ⟨⟨x, hxW⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS⟩, rfl⟩

/-- **Hansel / Katona–Szemerédi bipartite covering lemma** [Hansel1964] [KatonaSzemeredi1967]
[Jukna2011]: if a finite family of complete bipartite graphs with disjoint parts `(A i, B i)`
covers every pair of distinct vertices in `V`, then `|V| · log₂ |V| ≤ ∑ i, (|A i| + |B i|)`. -/
theorem hansel_bipartite_covering
    {V ι : Type*} [Fintype V] [Fintype ι]
    (A B : ι → Finset V) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcov : ∀ u v : V, u ≠ v →
      ∃ i : ι, (u ∈ A i ∧ v ∈ B i) ∨ (u ∈ B i ∧ v ∈ A i)) :
    (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V) ≤
      ∑ i : ι, ((A i).card + (B i).card : ℝ) := by
  classical
  let S : ι → Finset V := fun i => A i ∪ B i
  let c : (i : ι) → V → Fin 2 := fun i v => if v ∈ A i then 0 else 1
  have hcov' : ∀ u v : V, u ≠ v → ∃ i : ι, u ∈ S i ∧ v ∈ S i ∧ c i u ≠ c i v := by
    intro u v huv
    obtain ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hcov u v huv
    · have hvA : v ∉ A i := Finset.disjoint_right.1 (hdisj i) hv
      refine ⟨i, Finset.mem_union_left _ hu, Finset.mem_union_right _ hv, ?_⟩
      simp [c, hu, hvA]
    · have huA : u ∉ A i := Finset.disjoint_right.1 (hdisj i) hu
      refine ⟨i, Finset.mem_union_right _ hu, Finset.mem_union_left _ hv, ?_⟩
      simp [c, huA, hv]
  have h := card_mul_logb_card_le_sum_card_mul_logb_parts (fun _ => 2) (fun _ => by decide) S c
    hcov'
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  simp only [S, Finset.card_union_of_disjoint (hdisj i), Nat.cast_add, Nat.cast_ofNat, hlog2,
    mul_one]

end GraphCovering

/-! ### Section 2: Injective-subset counting and uniform-maximization bound -/

section InjectiveSubsets

open Classical in
/-- Ordered tuples `x : Fin t → α` for which `f ∘ x` is injective correspond `t!`-to-`1` to
`t`-element subsets `B ⊆ α` on which `f` is injective. -/
theorem card_filter_injective_comp_eq_factorial_mul
    {α β : Type*} [Fintype α] (f : α → β) (t : ℕ) :
    (Finset.univ.filter fun x : Fin t → α => Function.Injective (f ∘ x)).card =
      t.factorial *
        ((Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)).card := by
  classical
  let X := Finset.univ.filter fun x : Fin t → α => Function.Injective (f ∘ x)
  let Bs := (Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)
  have hpart : X = Bs.biUnion fun B => X.filter fun x => Finset.univ.image x = B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      Finset.mem_univ, true_and, X, Bs]
    constructor
    · intro hfx
      have hx : Function.Injective x := Function.Injective.of_comp hfx
      refine ⟨Finset.univ.image x, ⟨?_, ?_⟩, hfx, rfl⟩
      · rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      · intro a ha b hb hfab
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        exact congrArg x (hfx hfab)
    · rintro ⟨B, _, hfx, _⟩
      exact hfx
  have hdisj : Set.PairwiseDisjoint (↑Bs : Set (Finset α))
      (fun B => X.filter fun x => Finset.univ.image x = B) := by
    intro B₁ _ B₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h₁ h₂
    exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
  have hfiber : ∀ B ∈ Bs, (X.filter fun x => Finset.univ.image x = B).card = t.factorial := by
    intro B hB
    obtain ⟨hBpow, hBinj⟩ := Finset.mem_filter.1 hB
    have hBcard : B.card = t := (Finset.mem_powersetCard.1 hBpow).2
    let e : ↥B ≃ Fin t := B.equivFinOfCardEq hBcard
    have hbij : (X.filter fun x => Finset.univ.image x = B).card =
        (Finset.univ : Finset (Equiv.Perm (Fin t))).card := by
      refine Finset.card_bij
        (fun x hx => Equiv.ofBijective (fun i => e ⟨x i, by
          have him : Finset.univ.image x = B := (Finset.mem_filter.1 hx).2
          rw [← him]
          exact Finset.mem_image_of_mem x (Finset.mem_univ i)⟩) ?_) ?_ ?_ ?_
      · have hfx : Function.Injective (f ∘ x) := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2
        have hxinj : Function.Injective x := Function.Injective.of_comp hfx
        have hcomp : Function.Injective (fun i : Fin t => e ⟨x i, by
            have him : Finset.univ.image x = B := (Finset.mem_filter.1 hx).2
            rw [← him]
            exact Finset.mem_image_of_mem x (Finset.mem_univ i)⟩) := fun i j hij =>
          hxinj (congrArg Subtype.val (e.injective hij))
        exact (Finite.injective_iff_bijective).1 hcomp
      · intro _ _
        exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        funext i
        have hi := congrArg (fun σ : Equiv.Perm (Fin t) => σ i) heq
        exact congrArg Subtype.val (e.injective hi)
      · intro σ _
        let x : Fin t → α := fun i => (e.symm (σ i)).val
        have hxinj : Function.Injective x := fun i j hij =>
          σ.injective (e.symm.injective (Subtype.ext hij))
        have hxim : Finset.univ.image x = B := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
          constructor
          · rintro ⟨i, rfl⟩
            exact (e.symm (σ i)).property
          · intro ha
            exact ⟨σ.symm (e ⟨a, ha⟩), by simp⟩
        have hfx : Function.Injective (f ∘ x) := fun i j hij =>
          hxinj (hBinj (e.symm (σ i)).property (e.symm (σ j)).property hij)
        refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hfx⟩, hxim⟩, ?_⟩
        ext i
        simp [x]
    rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  calc X.card
      = ∑ B ∈ Bs, (X.filter fun x => Finset.univ.image x = B).card := by
          conv_lhs => rw [hpart]
          rw [Finset.card_biUnion hdisj]
    _ = ∑ _B ∈ Bs, t.factorial := Finset.sum_congr rfl hfiber
    _ = t.factorial * Bs.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **Injective `t`-subset maximization bound** (Maclaurin / uniform-birthday optimality):
for any map `f : α → β` into a nonempty finite codomain `β`, the number of `t`-element subsets of
`α` on which `f` is injective is at most `C(|β|, t) · (|α| / |β|) ^ t`. -/
theorem card_powersetCard_injOn_le_choose_mul_div_pow
    {α β : Type*} [Fintype α] [Fintype β]
    (hβ : 0 < Fintype.card β) (f : α → β) (t : ℕ) :
    (((Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)).card : ℝ) ≤
      ((Fintype.card β).choose t : ℝ) * ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) ^ t := by
  classical
  rcases isEmpty_or_nonempty α with hE | hNE
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp
    · have hemp : ((Finset.univ.powersetCard t).filter
          fun B : Finset α => Set.InjOn f (B : Set α)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        have hcard : B.card = t := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hB).1).2
        have h0 : B.card = 0 := by
          rw [Finset.card_eq_zero]
          ext a
          exact isEmptyElim a
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  · have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr hβ
    let μ : PMF β := (uniformOfFintype α).map f
    have hbd := iid_injective_le_descFactorial_div_pow μ t
    have hev : ((iid μ t).toOuterMeasure {y | Function.Injective y}).toReal =
        ((Finset.univ.filter fun x : Fin t → α => Function.Injective (f ∘ x)).card : ℝ) /
          (Fintype.card α : ℝ) ^ t := by
      dsimp only [μ]
      rw [iid_map, iid_uniformOfFintype, toOuterMeasure_toReal_eq_sum_ite, sum_map_mul]
      have hpt : ∀ x : Fin t → α,
          ((uniformOfFintype (Fin t → α)) x).toReal *
            (if (fun i => f (x i)) ∈ {y | Function.Injective y} then (1 : ℝ) else 0) =
          if Function.Injective (f ∘ x) then ((Fintype.card α : ℝ) ^ t)⁻¹ else 0 := fun x => by
        rw [uniformOfFintype_apply_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        change _ * (if Function.Injective (f ∘ x) then (1 : ℝ) else 0) = _
        split_ifs <;> ring
      simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, div_eq_mul_inv]
    rw [hev, card_filter_injective_comp_eq_factorial_mul, Nat.cast_mul,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hbd
    have hfac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hpow_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ t := pow_pos hα_pos t
    have hpowβ_pos : (0 : ℝ) < (Fintype.card β : ℝ) ^ t := pow_pos hβ_pos t
    rw [div_pow, ← mul_div_assoc]
    have hmul : (t.factorial : ℝ) *
        (((Finset.univ.powersetCard t).filter
          fun B : Finset α => Set.InjOn f (B : Set α)).card : ℝ) ≤
        (t.factorial : ℝ) *
          (((Fintype.card β).choose t : ℝ) * (Fintype.card α : ℝ) ^ t /
            (Fintype.card β : ℝ) ^ t) := by
      rw [div_le_div_iff₀ hpow_pos hpowβ_pos] at hbd
      rw [← mul_div_assoc, le_div_iff₀ hpowβ_pos]
      linarith
    exact le_of_mul_le_mul_left hmul hfac_pos

end InjectiveSubsets

/-! ### Section 3: Exact `(t - 1)`-prefix extension double-counting and binomial identity -/

section PrefixExtension

open Classical in
/-- Exact double-counting of `(t - 1)`-subset extensions: summing over all `(t - 1)`-subsets `A`
the number of elements `x ∉ A` for which `f` is injective on `insert x A` equals `t` times the
number of `t`-subsets on which `f` is injective. -/
theorem sum_powersetCard_extension_injOn
    {α β : Type*} [Fintype α] [DecidableEq α]
    (f : α → β) {t : ℕ} (ht : 1 ≤ t) :
    ∑ A ∈ Finset.univ.powersetCard (t - 1),
        ((Finset.univ \ A).filter fun x => Set.InjOn f ((insert x A : Finset α) : Set α)).card =
      t *
        ((Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)).card := by
  classical
  let L := (Finset.univ.powersetCard (t - 1)).sigma fun A =>
    (Finset.univ \ A).filter fun x => Set.InjOn f ((insert x A : Finset α) : Set α)
  let R :=
    ((Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)).sigma
      fun B => B
  have hcardL : L.card = ∑ A ∈ Finset.univ.powersetCard (t - 1),
      ((Finset.univ \ A).filter fun x => Set.InjOn f ((insert x A : Finset α) : Set α)).card :=
    Finset.card_sigma _ _
  have hcardR : R.card =
      t *
        ((Finset.univ.powersetCard t).filter fun B : Finset α => Set.InjOn f (B : Set α)).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ B ∈ (Finset.univ.powersetCard t).filter
        fun B : Finset α => Set.InjOn f (B : Set α), B.card = t := fun B hB =>
      (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hB).1).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hcardL, ← hcardR]
  refine Finset.card_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_
  · rintro ⟨A, x⟩ hp
    obtain ⟨hApow, hxfilt⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hxdiff, hxinj⟩ := Finset.mem_filter.1 hxfilt
    have hxnotA : x ∉ A := (Finset.mem_sdiff.1 hxdiff).2
    have hAcard : A.card = t - 1 := (Finset.mem_powersetCard.1 hApow).2
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, ?_⟩, hxinj⟩, Finset.mem_insert_self x A⟩
    rw [Finset.card_insert_of_notMem hxnotA, hAcard]
    omega
  · rintro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
    have hx₁ : x₁ ∉ A₁ :=
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₁).2).1).2
    have hx₂ : x₂ ∉ A₂ :=
      (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).1).2
    have hxEq : x₁ = x₂ := congrArg Sigma.snd heq
    subst hxEq
    have hsetEq : insert x₁ A₁ = insert x₁ A₂ := congrArg Sigma.fst heq
    have hAEq : A₁ = A₂ := by
      have h1 := congrArg (fun S => S.erase x₁) hsetEq
      simpa only [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h1
    subst hAEq
    rfl
  · rintro ⟨B, x⟩ hp
    obtain ⟨hBfilt, hxB⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hBpow, hBinj⟩ := Finset.mem_filter.1 hBfilt
    have hBcard : B.card = t := (Finset.mem_powersetCard.1 hBpow).2
    refine ⟨⟨B.erase x, x⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
      ⟨Finset.subset_univ _, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
      ⟨Finset.mem_univ _, Finset.notMem_erase x B⟩, ?_⟩⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hxB, hBcard]
    · simpa only [Finset.insert_erase hxB] using hBinj
    · exact Sigma.ext (Finset.insert_erase hxB) (heq_of_eq rfl)

/-- Exact binomial identity `C(n, t - 1) · (n - (t - 1)) = t · C(n, t)` for `1 ≤ t`. -/
theorem choose_pred_mul_sub_eq_mul_choose (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    n.choose (t - 1) * (n - (t - 1)) = t * n.choose t := by
  have h := Nat.choose_succ_right_eq n (t - 1)
  rw [Nat.sub_add_cancel ht] at h
  exact h.symm.trans (mul_comm _ _)

end PrefixExtension

end Cslib
