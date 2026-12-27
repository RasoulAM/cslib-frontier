/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.PACLearning.ListDSVandermonde.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity

/-!
# Universal `(L + 1)`-Pseudo-Cube Expected-Error Lower Bound

Original library proof of the information-theoretic expected `L`-list error lower bound for any
concept class `L`-DS-shattering a finite set `W` of cardinality at least `2`
([DanielyShalevShwartz2014]; [BrukhimCarmonDinurMoranYehudayoff2022]; [CharikarPabbaraju2023]). By
placing mass `1 - (|W| - 1) / (2 m)` on a base point `w₀ ∈ W` and spreading the remaining mass
uniformly over `W \ {w₀}`, averaging over the witnessing `(L + 1)`-pseudo-cube and applying
Bernoulli's inequality (`one_add_mul_le_pow`) yields expected `L`-list error at least
`(|W| - 1) / (4 (L + 1) m)`.

## Main results

- `listPseudoCube_expectedError_lowerBound`: if `ListDSShatters L C W` with `2 ≤ W.card`, `1 ≤ m`,
  and `W.card - 1 ≤ 2 * m`, then every deterministic `L`-list learner `A` incurs
  `discreteExpectedListError p A c ≥ (W.card - 1) / (4 * (L + 1) * m)` for some discrete
  distribution `p : PMF α` with `p.support ⊆ (W : Set α)` and target `c ∈ C`.

## References

* [N. Brukhim, D. Carmon, I. Dinur, S. Moran, A. Yehudayoff, *A Characterization of Multiclass
  Learnability*][BrukhimCarmonDinurMoranYehudayoff2022]
* [M. Charikar, C. Pabbaraju, *A Characterization of List
  Learnability*][CharikarPabbaraju2023]
* [A. Daniely, S. Shalev-Shwartz, *Optimal Learners for Multiclass
  Problems*][DanielyShalevShwartz2014]
-/

public section

open Finset BigOperators
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

private theorem fiber_miss_sum_ge {α β : Type*} [DecidableEq β] {L m : ℕ} {W : Finset α}
    {P : Finset (W → β)} (hP : IsListPseudoCube L P)
    (A : LabeledSample α β m → α → Finset β) (hA : ∀ S x, (A S x).card ≤ L)
    (x : Fin m → W) (z : W) (hxz : ∀ j : Fin m, x j ≠ z) :
    (P.card : ℝ) / ((L : ℝ) + 1) ≤
      ∑ f : P,
        (if f.val z ∈ A (fun j => ((x j).val, f.val (x j))) z.val then (0 : ℝ) else 1) := by
  classical
  let Q := P.image (dropCoord z)
  have hsum_part :
      ∑ f : P, (if f.val z ∈ A (fun j => ((x j).val, f.val (x j))) z.val then (0 : ℝ) else 1) =
      ∑ u ∈ Q, ∑ f ∈ P.filter (fun f => dropCoord z f = u),
        (if f z ∈ A (fun j => ((x j).val, f (x j))) z.val then (0 : ℝ) else 1) := by
    rw [Finset.sum_coe_sort P
      (fun f => if f z ∈ A (fun j => ((x j).val, f (x j))) z.val then (0 : ℝ) else 1)]
    exact (Finset.sum_fiberwise_of_maps_to (g := dropCoord z) (s := P) (t := Q)
      (fun f hf => Finset.mem_image_of_mem _ hf) _).symm
  rw [hsum_part]
  have hper_fib : ∀ u ∈ Q,
      ((P.filter fun f => dropCoord z f = u).card : ℝ) / ((L : ℝ) + 1) ≤
      ∑ f ∈ P.filter (fun f => dropCoord z f = u),
        (if f z ∈ A (fun j => ((x j).val, f (x j))) z.val then (0 : ℝ) else 1) := by
    intro u hu
    let fib := P.filter fun f => dropCoord z f = u
    let Su : LabeledSample α β m := fun j => ((x j).val, u ⟨x j, hxz j⟩)
    have hSu_eq : ∀ f ∈ fib, (fun j : Fin m => ((x j).val, f (x j))) = Su := fun f hf => by
      funext j
      have hfx : f (x j) = u ⟨x j, hxz j⟩ := by
        simpa only [dropCoord] using congrFun (Finset.mem_filter.mp hf).2 ⟨x j, hxz j⟩
      simp only [Su, hfx]
    have hfib_ge : L + 1 ≤ fib.card := by
      rcases Finset.mem_image.mp hu with ⟨f₀, hf₀P, rfl⟩
      obtain ⟨S, hSP, hScard, hSeq⟩ := hP.2 f₀ hf₀P z
      exact hScard.trans (Finset.card_le_card fun g hg =>
        Finset.mem_filter.mpr ⟨hSP hg, funext fun y => hSeq g hg y.val y.property⟩)
    have hhit_le : (fib.filter fun f => f z ∈ A Su z.val).card ≤ L :=
      (card_filter_eval_mem_le_of_dropCoord_eq
        (fun f hf => (Finset.mem_filter.mp hf).2) (A Su z.val)).trans (hA Su z.val)
    have hsum_fib :
        ∑ f ∈ fib, (if f z ∈ A (fun j => ((x j).val, f (x j))) z.val then (0 : ℝ) else 1) =
        ((fib.filter fun f => f z ∉ A Su z.val).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [hSu_eq f hf]; split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one]
    have hmiss_ge : fib.card - L ≤ (fib.filter fun f => f z ∉ A Su z.val).card := by
      have := Finset.card_filter_add_card_filter_not (s := fib) (p := fun f => f z ∈ A Su z.val)
      omega
    rw [hsum_fib, div_le_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
    have hnat : fib.card ≤ (fib.card - L) * (L + 1) := by
      have h1 : fib.card = (fib.card - L) + L := (Nat.sub_add_cancel (by omega)).symm
      have h2 : 1 ≤ fib.card - L := by omega
      nlinarith
    exact_mod_cast hnat.trans (Nat.mul_le_mul_right _ hmiss_ge)
  calc (P.card : ℝ) / ((L : ℝ) + 1)
      = (∑ u ∈ Q, ((P.filter fun f => dropCoord z f = u).card : ℝ)) / ((L : ℝ) + 1) := by
          congr 1; rw [← Nat.cast_sum]
          exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := dropCoord z) (s := P) (t := Q)
            fun f hf => Finset.mem_image_of_mem _ hf
    _ = ∑ u ∈ Q, ((P.filter fun f => dropCoord z f = u).card : ℝ) / ((L : ℝ) + 1) :=
          Finset.sum_div _ _ _
    _ ≤ _ := Finset.sum_le_sum hper_fib

private theorem sum_unseen_prod_eq_pow {α : Type*} [DecidableEq α] {m : ℕ}
    (W : Finset α) (p : α → ℝ) (hp1 : ∑ z ∈ W, p z = 1) {z : α} (hzW : z ∈ W) :
    ∑ x ∈ (Finset.univ : Finset (Fin m → W)).filter (fun x => ∀ j, (x j).val ≠ z),
      ∏ j : Fin m, p (x j).val = (1 - p z) ^ m := by
  have hsum_er : ∑ y ∈ W.erase z, p y = 1 - p z := by
    have := Finset.add_sum_erase W p hzW; linarith
  let Wz := W.erase z
  have hpow : (1 - p z) ^ m = ∑ y : Fin m → Wz, ∏ j : Fin m, p (y j).val := by
    rw [← hsum_er, ← Finset.sum_coe_sort Wz p,
      ← Fintype.prod_sum (fun (_ : Fin m) (y : Wz) => p y.val),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  refine Finset.sum_bij
    (fun x hx j =>
      ⟨(x j).val, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2 j, (x j).property⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => funext fun j => Subtype.ext (Subtype.mk.inj (congrFun h j)))
    (fun y _ => ⟨fun j => ⟨(y j).val, Finset.mem_of_mem_erase (y j).property⟩,
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j => (Finset.mem_erase.mp (y j).property).1⟩,
      funext fun j => Subtype.ext rfl⟩)
    (fun _ _ => rfl)

private theorem sum_discreteExpectedListError_ge_unseen {α β : Type*} [DecidableEq α] {L m : ℕ}
    {W : Finset α} {w₀ : α} {P : Finset (W → β)} (hP : IsListPseudoCube L P)
    (p : PMF α) (hsupp : p.support ⊆ (W : Set α))
    (A : LabeledSample α β m → α → Finset β) (hA : ∀ S x, (A S x).card ≤ L)
    (cOf : P → α → β) (hcOf_eq : ∀ (f : P) (x : W), cOf f x.val = f.val x) :
    ∑ z ∈ W.erase w₀, (p z).toReal *
      ∑ x ∈ (Finset.univ : Finset (Fin m → W)).filter (fun x => ∀ j, (x j).val ≠ z),
        (∏ j : Fin m, (p (x j).val).toReal) * ((P.card : ℝ) / ((L : ℝ) + 1)) ≤
    ∑ f : P, discreteExpectedListError p A (cOf f) := by
  classical
  have hrhs_eq : ∑ f : P, discreteExpectedListError p A (cOf f) =
      ∑ x : Fin m → W, (∏ j : Fin m, (p (x j).val).toReal) *
        ∑ z : W, (p z.val).toReal *
          ∑ f : P,
            (if f.val z ∈ A (fun j => ((x j).val, f.val (x j))) z.val
              then (0 : ℝ) else 1) := by
    have hrew (x : Fin m → W) (f : P) : ∑ z ∈ W, (p z).toReal *
          (if cOf f z ∈ A (fun j => ((x j).val, cOf f (x j).val)) z then (0 : ℝ) else 1) =
        ∑ z : W, (p z.val).toReal *
          (if f.val z ∈ A (fun j => ((x j).val, f.val (x j))) z.val then (0 : ℝ) else 1) := by
      rw [← Finset.sum_coe_sort W]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hcOf_eq f z, show (fun j : Fin m => ((x j).val, cOf f (x j).val)) =
          fun j => ((x j).val, f.val (x j)) from funext fun j => by rw [hcOf_eq f (x j)]]
    simp_rw [discreteExpectedListError_eq_sum_of_support_subset hsupp]
    sum_ring [hrew]
  rw [hrhs_eq]
  have h1 :
      ∑ x : Fin m → W, (∏ j : Fin m, (p (x j).val).toReal) *
        ∑ z : W, (p z.val).toReal *
          (if ∀ j : Fin m, x j ≠ z then (P.card : ℝ) / ((L : ℝ) + 1) else 0) ≤
      ∑ x : Fin m → W, (∏ j : Fin m, (p (x j).val).toReal) *
        ∑ z : W, (p z.val).toReal *
          ∑ f : P,
            (if f.val z ∈ A (fun j => ((x j).val, f.val (x j))) z.val
              then (0 : ℝ) else 1) := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    split_ifs with hunseen
    · exact fiber_miss_sum_ge hP A hA x z hunseen
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  refine le_trans ?_ h1
  have hswap :
      ∑ x : Fin m → W, (∏ j : Fin m, (p (x j).val).toReal) *
        ∑ z : W, (p z.val).toReal *
          (if ∀ j : Fin m, x j ≠ z then (P.card : ℝ) / ((L : ℝ) + 1) else 0) =
      ∑ z : W, (p z.val).toReal *
        ∑ x ∈ (Finset.univ : Finset (Fin m → W)).filter (fun x => ∀ j, (x j).val ≠ z.val),
          (∏ j : Fin m, (p (x j).val).toReal) * ((P.card : ℝ) / ((L : ℝ) + 1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : (∀ j : Fin m, x j ≠ z) ↔ (∀ j : Fin m, (x j).val ≠ z.val) :=
      forall_congr' fun _ => Subtype.coe_ne_coe.symm
    by_cases hu : ∀ j : Fin m, (x j).val ≠ z.val
    · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu]
      ring
    · rw [ite_eq_right (mt hiff.mp hu), ite_eq_right hu, mul_zero, mul_zero]
  rw [hswap, Finset.sum_coe_sort W (fun z => (p z).toReal *
    ∑ x ∈ (Finset.univ : Finset (Fin m → W)).filter (fun x => ∀ j, (x j).val ≠ z),
      (∏ j : Fin m, (p (x j).val).toReal) * ((P.card : ℝ) / ((L : ℝ) + 1)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset w₀ W) fun _ _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg) (by positivity))

/-- **Universal `(L + 1)`-Pseudo-Cube Expected-Error Lower Bound:** If `C` `L`-DS-shatters a
finite set `W` with `2 ≤ W.card`, then for every `m ≥ 1` with `W.card - 1 ≤ 2 * m` and every
deterministic `L`-list learner `A`, there exist a discrete probability distribution `p : PMF α`
with `p.support ⊆ (W : Set α)` and a target `c ∈ C` with expected `L`-list error at least
`(W.card - 1) / (4 (L + 1) m)`. -/
theorem listPseudoCube_expectedError_lowerBound {α β : Type*} {L m : ℕ}
    {C : ConceptClass α β} {W : Finset α} (hW : ListDSShatters L C W) (hW2 : 2 ≤ W.card)
    (hm1 : 1 ≤ m) (hmd : W.card - 1 ≤ 2 * m)
    (A : LabeledSample α β m → α → Finset β) (hA : ∀ S x, (A S x).card ≤ L) :
    ∃ (p : PMF α) (c : α → β),
      c ∈ C ∧ p.support ⊆ (W : Set α) ∧
      ((W.card - 1 : ℕ) : ℝ) / (4 * ((L : ℝ) + 1) * (m : ℝ)) ≤
        discreteExpectedListError p A c := by
  classical
  rcases hW with ⟨P, hPcube, hPmem⟩
  obtain ⟨w₀, hw₀W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  let p : α → ℝ := fun z => if z ∈ W then
    (if z = w₀ then 1 - ((W.card - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) else 1 / (2 * (m : ℝ))) else 0
  have hp0 : ∀ z ∈ W, 0 ≤ p z := fun z hz => by
    simp only [p, hz, ↓reduceIte]
    split_ifs
    · linarith [(div_le_one (by positivity : (0 : ℝ) < 2 * m)).mpr
        (by exact_mod_cast hmd : ((W.card - 1 : ℕ) : ℝ) ≤ 2 * m)]
    · positivity
  have hp_er : ∀ z ∈ W.erase w₀, p z = 1 / (2 * (m : ℝ)) := fun z hz => by
    simp only [p, Finset.mem_of_mem_erase hz, (Finset.mem_erase.mp hz).1, ↓reduceIte]
  have hsum_er_p : ∑ z ∈ W.erase w₀, p z = ((W.card - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) := by
    rw [Finset.sum_congr rfl hp_er, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hw₀W]
    ring
  have hp1 : ∑ z ∈ W, p z = 1 := by
    rw [← Finset.add_sum_erase W p hw₀W, hsum_er_p,
      show p w₀ = 1 - ((W.card - 1 : ℕ) : ℝ) / (2 * (m : ℝ)) by simp only [p, hw₀W, ↓reduceIte]]
    ring
  have h0 : ∀ z ∉ W, ENNReal.ofReal (p z) = 0 := fun z hz => by
    simp only [p, hz, ↓reduceIte, ENNReal.ofReal_zero]
  let pPMF : PMF α := PMF.ofFinset (fun z => ENNReal.ofReal (p z)) W
    (by rw [← ENNReal.ofReal_sum_of_nonneg hp0, hp1, ENNReal.ofReal_one]) h0
  have hsupp : pPMF.support ⊆ (W : Set α) := fun z hz =>
    by_contra fun hzW => (pPMF.mem_support_iff z).mp hz (h0 z hzW)
  have hp_toReal : ∀ z ∈ W, (pPMF z).toReal = p z := fun z hz => by
    simp only [pPMF, PMF.ofFinset_apply, ENNReal.toReal_ofReal (hp0 z hz)]
  choose cOf hcOf_mem hcOf_eq using fun f : P => hPmem f.val f.property
  have hhalf : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    have hdiv : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmul : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
    rw [sub_eq_add_neg]
    linarith [one_add_mul_le_pow (a := -(1 / (2 * (m : ℝ)))) (by linarith) m]
  have havg_ge : (P.card : ℝ) * (((W.card - 1 : ℕ) : ℝ) / (4 * ((L : ℝ) + 1) * (m : ℝ))) ≤
      ∑ f : P, discreteExpectedListError pPMF A (cOf f) := by
    calc (P.card : ℝ) * (((W.card - 1 : ℕ) : ℝ) / (4 * ((L : ℝ) + 1) * (m : ℝ)))
        = ∑ z ∈ W.erase w₀, p z * ((1 : ℝ) / 2 * ((P.card : ℝ) / ((L : ℝ) + 1))) := by
            rw [← Finset.sum_mul, hsum_er_p]
            field_simp
            ring
      _ ≤ ∑ z ∈ W.erase w₀, (pPMF z).toReal *
            ∑ x ∈ (Finset.univ : Finset (Fin m → W)).filter (fun x => ∀ j, (x j).val ≠ z),
              (∏ j : Fin m, (pPMF (x j).val).toReal) * ((P.card : ℝ) / ((L : ℝ) + 1)) :=
            Finset.sum_le_sum fun z hz => by
              rw [hp_toReal z (Finset.mem_of_mem_erase hz), ← Finset.sum_mul,
                Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun j _ =>
                  hp_toReal (x j).val (x j).property,
                sum_unseen_prod_eq_pow W p hp1 (Finset.mem_of_mem_erase hz)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hp_er z hz ▸ hhalf) (by positivity))
                (hp0 z (Finset.mem_of_mem_erase hz))
      _ ≤ _ := sum_discreteExpectedListError_ge_unseen hPcube pPMF hsupp A hA cOf hcOf_eq
  by_contra hno
  have hlt := Finset.sum_lt_sum_of_nonempty
    (let ⟨f₀, hf₀⟩ := hPcube.1; ⟨⟨f₀, hf₀⟩, Finset.mem_univ _⟩) fun f _ =>
      lt_of_not_ge fun hge => hno ⟨pPMF, cOf f, hcOf_mem f, hsupp, hge⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt
  linarith

end Cslib.MachineLearning.PACLearning
