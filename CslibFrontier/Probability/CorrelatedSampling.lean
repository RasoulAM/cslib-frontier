/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Ring

/-!
# Correlated sampling

Two parties hold distributions `P` and `Q` on a finite set and share randomness, but do not
communicate. Correlated sampling lets each party output a sample with exactly its own distribution
so that the two samples agree with probability at least `(1 - δ) / (1 + δ) ≥ 1 - 2δ`, where `δ` is
the statistical distance between `P` and `Q`. This is the sampling step of Holenstein's proof of
the parallel repetition theorem [Holenstein, §5, Figure 1 and the proof of Lemma 5.2,
pp. 152–153][Holenstein2009]. Lemma 5.2 itself is the embedding lemma
(`Cslib.Probability.CorrelatedSampling.isEmbeddable_diag`); the protocol and the agreement ratio
`(1 - δ) / (1 + δ)` appear in its proof.

Holenstein's parties scan a shared infinite sequence of uniform points of `S × [0, 1]` and output
the first point under the graph of their own distribution. We use a finite version of the same
idea. For a finite family `P : I → PMF S`, the region under the graph of each `P i` is a union of
finitely many *cells* (`Cslib.Probability.CorrelatedSampling.Cell`): above each `s`, the intervals
between consecutive values `P i s`. The shared randomness orders the cells by drawing them without
replacement, each draw proportional to the length of the cell (`weightedOrder`). In such an order
the first cell inside any region is distributed as a single draw from that region
(`map_firstIn_weightedOrder`). Party `i` outputs the point `s` of the first cell under the graph of
`P i` (`sample`), so its output has distribution `P i` (`map_sample`). If the first cell under the
graph of `P i ⊔ P j` lies under the graph of `P i ⊓ P j`, both parties output it, which gives the
agreement bound (`agree_ge`, `disagree_le`).

The finite construction of the shared randomness is an adaptation of Holenstein's argument; it
proves the same bound.

## Main definitions

* `Cslib.Probability.CorrelatedSampling.weightedOrder`: drawing all elements of a finite type
  without replacement, each draw proportional to a weight.
* `Cslib.Probability.CorrelatedSampling.shared`: the shared randomness of correlated sampling.
* `Cslib.Probability.CorrelatedSampling.sample`: the output of party `i`.

## Main results

* `Cslib.Probability.CorrelatedSampling.map_firstIn_weightedOrder`: the first element of a set in a
  weighted order is a weighted draw from that set.
* `Cslib.Probability.CorrelatedSampling.toOuterMeasure_weightedOrder_firstIn_ge`: lower bound
  `W / (2 - W)` on the probability that the first element of `S₁ ∪ S₂` falls in `Gset ⊆ S₁ ∩ S₂`.
* `Cslib.Probability.CorrelatedSampling.exists_threshold_decomp`: finite positive-weighted
  threshold decomposition of a nonnegative function and its pairwise minima.
* `Cslib.Probability.CorrelatedSampling.map_sample`: party `i` outputs a sample of `P i`.
* `Cslib.Probability.CorrelatedSampling.agree_ge`: the two outputs agree with probability at least
  `(1 - δ) / (1 + δ)`.
* `Cslib.Probability.CorrelatedSampling.disagree_le`: they disagree with probability at most `2δ`.

## References

* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
-/

@[expose] public section

namespace Cslib.Probability.CorrelatedSampling

open Finset
open scoped ENNReal NNReal

/-! ### Weighted orders -/

section WeightedOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- One element of `U`, drawn with probability proportional to the weight `w`. -/
noncomputable def weightedDraw (w : Ω → ℝ≥0) (U : Finset Ω) (hU : ∑ a ∈ U, (w a : ℝ≥0∞) ≠ 0) :
    PMF Ω :=
  PMF.normalize (fun a => if a ∈ U then (w a : ℝ≥0∞) else 0)
    (by rwa [tsum_fintype, sum_ite_mem, univ_inter])
    (by
      rw [tsum_fintype, sum_ite_mem, univ_inter]
      exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top)

theorem weightedDraw_apply (w : Ω → ℝ≥0) (U : Finset Ω) (hU : ∑ a ∈ U, (w a : ℝ≥0∞) ≠ 0)
    (a : Ω) :
    weightedDraw w U hU a = if a ∈ U then (w a : ℝ≥0∞) * (∑ b ∈ U, (w b : ℝ≥0∞))⁻¹ else 0 := by
  rw [weightedDraw, PMF.normalize_apply, tsum_fintype, sum_ite_mem, univ_inter]
  split_ifs <;> simp

/-- The first `m` draws without replacement from `U`, each proportional to `w`, stopping early
when the remaining elements have weight zero. -/
noncomputable def weightedOrderAux (w : Ω → ℝ≥0) : ℕ → Finset Ω → PMF (List Ω)
  | 0, _ => PMF.pure []
  | m + 1, U =>
    if hU : ∑ a ∈ U, (w a : ℝ≥0∞) = 0 then PMF.pure [] else
      (weightedDraw w U hU).bind fun a => (weightedOrderAux w m (U.erase a)).map (a :: ·)

/-- All elements of positive weight, drawn without replacement, each draw with probability
proportional to the weight `w`. -/
noncomputable def weightedOrder (w : Ω → ℝ≥0) : PMF (List Ω) :=
  weightedOrderAux w (Fintype.card Ω) univ

/-- The first element of the list `l` that lies in `R`. -/
def firstIn (R : Finset Ω) (l : List Ω) : Option Ω := l.find? (· ∈ R)

omit [Fintype Ω] in
theorem firstIn_cons (R : Finset Ω) (a : Ω) (l : List Ω) :
    firstIn R (a :: l) = if a ∈ R then some a else firstIn R l := by
  by_cases ha : a ∈ R <;> simp [firstIn, ha]

omit [Fintype Ω] in
/-- If the first element of `l` in `A ∪ B` lies in `A`, it is also the first element in `A`. -/
theorem firstIn_of_firstIn_union {A B : Finset Ω} {l : List Ω} {c : Ω}
    (h : firstIn (A ∪ B) l = some c) (hc : c ∈ A) : firstIn A l = some c := by
  obtain ⟨_, l₁, l₂, rfl, h₁⟩ := List.find?_eq_some_iff_append.1 h
  exact List.find?_eq_some_iff_append.2 ⟨by simpa using hc, l₁, l₂, rfl, fun x hx => by
    simpa using fun ha => by simpa [ha] using h₁ x hx⟩

/-- **Luce's choice axiom for weighted orders.** In the draws without replacement from `U`, the
first element of `R` is distributed as a single weighted draw from `R ∩ U`. -/
theorem map_firstIn_weightedOrderAux (w : Ω → ℝ≥0) :
    ∀ (m : ℕ) (U R : Finset Ω), U.card ≤ m → (hR : ∑ a ∈ R ∩ U, (w a : ℝ≥0∞) ≠ 0) →
      (weightedOrderAux w m U).map (firstIn R) = (weightedDraw w (R ∩ U) hR).map some
  | 0, U, R, hU, hR => by
    simp [card_eq_zero.mp (Nat.le_zero.mp hU)] at hR
  | m + 1, U, R, hU, hR => by
    have hU0 : ∑ a ∈ U, (w a : ℝ≥0∞) ≠ 0 := fun h =>
      hR (le_antisymm (h ▸ sum_le_sum_of_subset inter_subset_right) zero_le)
    rw [weightedOrderAux, dite_eq_right hU0, PMF.map_bind,
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => ?_]
    · simpa only [PMF.map_bind, apply_ite, PMF.pure_map, mem_coe] using
        congrArg (PMF.map some) (Cslib.Probability.PMF.bind_pure_or_resample_eq (R : Set Ω)
          (p := weightedDraw w U hU0) (q := weightedDraw w (R ∩ U) hR)
          (c := (∑ a ∈ R ∩ U, (w a : ℝ≥0∞)) * (∑ a ∈ U, (w a : ℝ≥0∞))⁻¹) fun a => by
            by_cases haR : a ∈ R <;> by_cases haU : a ∈ U
            · simp only [Set.indicator_of_mem (mem_coe.mpr haR), weightedDraw_apply, haR, haU,
                mem_inter, and_self, ↓reduceIte]
              rw [mul_comm (_ * _), mul_assoc, ← mul_assoc _⁻¹,
                ENNReal.inv_mul_cancel hR (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top),
                one_mul]
            all_goals simp [weightedDraw_apply, haR, haU])
    · have haU : a ∈ U := by_contra fun haU =>
        (PMF.mem_support_iff _ _).mp ha (by rw [weightedDraw_apply, ite_eq_right haU])
      rw [PMF.map_comp]
      by_cases haR : a ∈ R
      · rw [ite_eq_left haR, show firstIn R ∘ (a :: ·) = Function.const _ (some a) from
          funext fun _ => by simp [firstIn_cons, haR], PMF.map_const]
      · have hRU : R ∩ U.erase a = R ∩ U := by
          rw [inter_erase, erase_eq_of_notMem fun h => haR (mem_inter.mp h).1]
        rw [ite_eq_right haR, show firstIn R ∘ (a :: ·) = firstIn R from
          funext fun _ => by simp [firstIn_cons, haR],
          map_firstIn_weightedOrderAux w m (U.erase a) R
            (Nat.le_of_lt_succ ((card_erase_lt_of_mem haU).trans_le hU)) (hRU ▸ hR)]
        simp only [hRU]

/-- In a weighted order of all elements, the first element of `R` is distributed as a single
weighted draw from `R`. -/
theorem map_firstIn_weightedOrder (w : Ω → ℝ≥0) (R : Finset Ω)
    (hR : ∑ a ∈ R, (w a : ℝ≥0∞) ≠ 0) :
    (weightedOrder w).map (firstIn R) = (weightedDraw w R hR).map some := by
  simpa only [weightedOrder, inter_univ] using
    map_firstIn_weightedOrderAux w _ univ R card_univ.le (by rwa [inter_univ])

/-- If `S₁` and `S₂` each have total weight at most `1`, `Gset ⊆ S₁ ∩ S₂`, and the event `P` holds
whenever the first element of `S₁ ∪ S₂` in `weightedOrder w` lies in `Gset`, then `P` holds with
probability at least `W / (2 - W)`, where `W = ∑ j ∈ Gset, (w j : ℝ)`. -/
theorem toOuterMeasure_weightedOrder_firstIn_ge (w : Ω → ℝ≥0) {S₁ S₂ Gset : Finset Ω}
    (hS₁ : ∑ j ∈ S₁, (w j : ℝ) ≤ 1) (hS₂ : ∑ j ∈ S₂, (w j : ℝ) ≤ 1)
    (hGsub : Gset ⊆ S₁ ∩ S₂) {P : List Ω → Prop}
    (himp : ∀ l c, firstIn (S₁ ∪ S₂) l = some c → c ∈ Gset → P l) :
    (∑ j ∈ Gset, (w j : ℝ)) / (2 - ∑ j ∈ Gset, (w j : ℝ)) ≤
      ((weightedOrder w).toOuterMeasure {l | P l}).toReal := by
  have hGnn : 0 ≤ ∑ j ∈ Gset, (w j : ℝ) := sum_nonneg fun j _ => (w j).coe_nonneg
  rcases hGnn.eq_or_lt with hG0 | hGpos
  · rw [← hG0, zero_div]
    exact ENNReal.toReal_nonneg
  have hUpos : 0 < ∑ j ∈ S₁ ∪ S₂, (w j : ℝ) :=
    hGpos.trans_le (sum_le_sum_of_subset_of_nonneg (hGsub.trans inter_subset_union)
      fun j _ _ => (w j).coe_nonneg)
  have hU : ∑ j ∈ S₁ ∪ S₂, (w j : ℝ≥0∞) ≠ 0 := fun h => by
    have h0 : (∑ j ∈ S₁ ∪ S₂, w j : ℝ≥0) = 0 := by
      simpa only [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_zero] using h
    linarith [show (∑ j ∈ S₁ ∪ S₂, (w j : ℝ)) = 0 by rw [← NNReal.coe_sum, h0, NNReal.coe_zero]]
  refine le_trans ?_ (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _
    (s := firstIn (S₁ ∪ S₂) ⁻¹' (some '' (Gset : Set Ω)))
    fun l ⟨c, hc, hl⟩ => himp l c hl.symm hc)
  rw [← PMF.toOuterMeasure_map_apply, map_firstIn_weightedOrder w (S₁ ∪ S₂) hU,
    PMF.toOuterMeasure_map_apply, Set.preimage_image_eq _ (Option.some_injective _),
    PMF.toOuterMeasure_apply_finset,
    show ∑ c ∈ Gset, weightedDraw w (S₁ ∪ S₂) hU c =
        (∑ c ∈ Gset, (w c : ℝ≥0∞)) * (∑ c ∈ S₁ ∪ S₂, (w c : ℝ≥0∞))⁻¹ by
      rw [sum_mul]
      exact sum_congr rfl fun c hc => by
        rw [weightedDraw_apply, ite_eq_left (inter_subset_union (hGsub hc))],
    ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofNNReal_finsetSum, ← div_eq_mul_inv,
    ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sum, NNReal.coe_sum]
  have hunion := sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun j => (w j : ℝ))
  have hinter := sum_le_sum_of_subset_of_nonneg hGsub fun j _ _ => (w j).coe_nonneg
  exact div_le_div_of_nonneg_left hGnn hUpos (by linarith)

end WeightedOrder

/-! ### Cells -/

section Telescoping

/-- The largest element of `T` below `v`, or `0` if there is none. -/
noncomputable def predIn (T : Finset ℝ≥0) (v : ℝ≥0) : ℝ≥0 := (T.filter (· < v)).sup id

/-- The gaps between consecutive elements of `T` add up to its maximum. -/
theorem sum_sub_predIn (T : Finset ℝ≥0) : ∑ v ∈ T, (v - predIn T v) = T.sup id := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have hsup : T.sup id ≤ a := Finset.sup_le fun v hv => (hlt v hv).le
    rw [sum_insert fun ha => lt_irrefl a (hlt a ha),
      show predIn (insert a T) a = T.sup id by
        rw [predIn, filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem hlt],
      sum_congr rfl (g := fun v => v - predIn T v) fun v hv => by
        rw [predIn, predIn, filter_insert, ite_eq_right (lt_asymm (hlt v hv))],
      ih, sup_insert, tsub_add_cancel_of_le hsup, id, sup_of_le_left hsup]

/-- The gaps between consecutive elements of `T` up to `p ∈ T` add up to `p`. -/
theorem sum_filter_le_sub_predIn {T : Finset ℝ≥0} {p : ℝ≥0} (hp : p ∈ T) :
    ∑ v ∈ T.filter (· ≤ p), (v - predIn T v) = p := by
  rw [sum_congr rfl (g := fun v => v - predIn (T.filter (· ≤ p)) v) fun v hv => by
      rw [predIn, predIn, filter_filter]
      exact congrArg (fun S : Finset ℝ≥0 => v - S.sup id) (filter_congr fun u _ =>
        ⟨fun h => ⟨h.le.trans (mem_filter.mp hv).2, h⟩, And.right⟩),
    sum_sub_predIn]
  exact le_antisymm (Finset.sup_le fun v hv => (mem_filter.mp hv).2)
    (le_sup (f := id) (mem_filter.mpr ⟨hp, le_rfl⟩))

/-- Every nonnegative function `s` on a finite set `S` decomposes as a positive-weighted sum of
threshold indicators whose pairwise products sum to `min (s i) (s j)`. -/
theorem exists_threshold_decomp {ι : Type*} (S : Finset ι) {s : ι → ℝ} (hs : ∀ i ∈ S, 0 ≤ s i) :
    ∃ (m : ℕ) (Δ t : Fin m → ℝ),
      (∀ k, 0 < Δ k) ∧
      (∀ i ∈ S, ∑ k, Δ k * (if t k ≤ s i then 1 else 0) = s i) ∧
      (∀ i ∈ S, ∀ j ∈ S,
        ∑ k, Δ k * ((if t k ≤ s i then 1 else 0) * (if t k ≤ s j then 1 else 0)) =
          min (s i) (s j)) := by
  classical
  let sN : ι → ℝ≥0 := fun i => (s i).toNNReal
  have hsN : ∀ i ∈ S, (sN i : ℝ) = s i := fun i hi => Real.coe_toNNReal _ (hs i hi)
  let T : Finset ℝ≥0 := S.image sN
  let Tpos : Finset ℝ≥0 := T.filter (0 < ·)
  let eT : {v // v ∈ Tpos} ≃ Fin #Tpos := Fintype.equivFinOfCardEq (Fintype.card_coe Tpos)
  let Δ : Fin #Tpos → ℝ := fun k => (((eT.symm k).val - predIn T (eT.symm k).val : ℝ≥0) : ℝ)
  have htele : ∀ p ∈ T, ∑ k : Fin #Tpos, Δ k * (if (eT.symm k).val ≤ p then 1 else 0) = (p : ℝ) :=
    fun p hp => by
      let g : ℝ≥0 → ℝ := fun v => (((v - predIn T v : ℝ≥0) : ℝ)) * if v ≤ p then 1 else 0
      rw [Fintype.sum_equiv eT.symm _ (fun v : {v // v ∈ Tpos} => g v.val) (fun _ => rfl),
        Finset.sum_coe_sort Tpos g,
        show ∑ v ∈ Tpos, g v =
          ((∑ v ∈ Tpos.filter (· ≤ p), (v - predIn T v) : ℝ≥0) : ℝ) by
          rw [NNReal.coe_sum, Finset.sum_filter (s := Tpos)]
          exact sum_congr rfl fun _ _ => by dsimp only [g]; split_ifs <;> ring,
        sum_subset (filter_subset_filter _ (filter_subset _ _)) fun v hv hnot => by
          simp [le_antisymm (not_lt.mp fun hpos => hnot (mem_filter.mpr
            ⟨mem_filter.mpr ⟨(mem_filter.mp hv).left, hpos⟩, (mem_filter.mp hv).right⟩))
            (zero_le (a := v))], sum_filter_le_sub_predIn hp]
  refine ⟨#Tpos, Δ, fun k => ((eT.symm k).val : ℝ), fun k => NNReal.coe_pos.mpr <| tsub_pos_of_lt <|
    by rw [predIn, Finset.sup_lt_iff (mem_filter.mp (eT.symm k).property).right]
       exact fun _ hu => (mem_filter.mp hu).right,
    fun i hi => by
      simpa only [← hsN i hi, NNReal.coe_le_coe] using htele _ (mem_image_of_mem sN hi),
    fun i hi j hj => ?_⟩
  simp_rw [show ∀ k, (if ((eT.symm k).val : ℝ) ≤ s i then (1 : ℝ) else 0) *
      (if ((eT.symm k).val : ℝ) ≤ s j then (1 : ℝ) else 0) =
      if (eT.symm k).val ≤ min (sN i) (sN j) then 1 else 0 from fun k => by
    simp only [← hsN i hi, ← hsN j hj, NNReal.coe_le_coe, le_min_iff]
    split_ifs <;> simp_all]
  rw [htele _ (by rcases min_choice (sN i) (sN j) with h | h <;> rw [h] <;>
    exact mem_image_of_mem sN ‹_›), NNReal.coe_min, hsN i hi, hsN j hj]

end Telescoping

section Cells

variable {S I : Type*} [Fintype S] [Fintype I] (P : I → PMF S)

/-- The values `P i s` of the family at `s`. -/
noncomputable def values (s : S) : Finset ℝ≥0 :=
  open Classical in univ.image fun i => (P i s).toNNReal

/-- The cells of the family: a cell `⟨s, v⟩` stands for the interval from the next smaller value
at `s` up to the value `v`. -/
abbrev Cell := Σ s : S, {v // v ∈ values P s}

noncomputable instance : DecidableEq (Cell P) := Classical.decEq _

/-- The length of the interval of a cell. -/
noncomputable def weight (c : Cell P) : ℝ≥0 := c.2.val - predIn (values P c.1) c.2.val

/-- The cells under the graph of `t`. -/
noncomputable def under (t : S → ℝ≥0) : Finset (Cell P) := univ.filter fun c => c.2.val ≤ t c.1

/-- The cells under the graph of `P i`. -/
noncomputable def region (i : I) : Finset (Cell P) := under P fun s => (P i s).toNNReal

/-- The shared randomness of correlated sampling: a weighted order of the cells. -/
noncomputable def shared : PMF (List (Cell P)) := weightedOrder (weight P)

/-- The output of party `i`: the point of the first cell under the graph of `P i`. -/
noncomputable def sample (i : I) (l : List (Cell P)) : S :=
  ((firstIn (region P i) l).map Sigma.fst).getD (P i).support_nonempty.some

variable {P}

omit [Fintype S] in
theorem mem_values (i : I) (s : S) : (P i s).toNNReal ∈ values P s := by
  classical
  exact mem_image_of_mem _ (mem_univ i)

/-- Above each point, the cells under the graph of `t` have total length `t s`. -/
theorem sum_weight_fiber [DecidableEq S] {t : S → ℝ≥0} (s : S) (hts : t s ∈ values P s) :
    ∑ c ∈ (under P t).filter (·.1 = s), weight P c = t s := by
  rw [← sum_filter_le_sub_predIn hts, under, filter_filter, sum_filter, Fintype.sum_sigma,
    sum_filter, ← sum_coe_sort (values P s)]
  rw [sum_eq_single s (fun s' _ hs' => sum_eq_zero fun v _ => by simp [hs']) (by simp)]
  exact sum_congr rfl fun v _ => by simp [weight]

/-- The cells under the graph of `t` have total length `∑ s, t s`. -/
theorem sum_weight_under {t : S → ℝ≥0} (ht : ∀ s, t s ∈ values P s) :
    ∑ c ∈ under P t, weight P c = ∑ s, t s := by
  classical
  rw [← sum_fiberwise (under P t) (·.1) (weight P)]
  exact sum_congr rfl fun s _ => sum_weight_fiber s (ht s)

theorem under_inter_under (t t' : S → ℝ≥0) : under P t ∩ under P t' = under P (t ⊓ t') :=
  Finset.ext fun _ => by simp [under]

theorem under_union_under (t t' : S → ℝ≥0) : under P t ∪ under P t' = under P (t ⊔ t') :=
  Finset.ext fun _ => by simp [under, le_max_iff]

omit [Fintype S] [Fintype I] in
theorem coe_toNNReal_apply (i : I) (s : S) : ((P i s).toNNReal : ℝ≥0∞) = P i s :=
  ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)

/-- The region of each party has total length one. -/
theorem sum_weight_region (i : I) : ∑ c ∈ region P i, (weight P c : ℝ≥0∞) = 1 := by
  rw [← ENNReal.ofNNReal_finsetSum, region, sum_weight_under fun s => mem_values i s,
    ENNReal.ofNNReal_finsetSum]
  simp_rw [coe_toNNReal_apply]
  simpa [tsum_fintype] using (P i).tsum_coe

theorem sum_weight_region_ne_zero (i : I) : ∑ c ∈ region P i, (weight P c : ℝ≥0∞) ≠ 0 :=
  sum_weight_region (P := P) i ▸ one_ne_zero

/-- **Correlated sampling, marginals.** Party `i` outputs a sample of `P i`. -/
theorem map_sample (i : I) : (shared P).map (sample P i) = P i := by
  classical
  rw [show sample P i = (fun o => (o.map Sigma.fst).getD (P i).support_nonempty.some) ∘
      firstIn (region P i) from rfl,
    ← PMF.map_comp, shared, map_firstIn_weightedOrder _ _ (sum_weight_region_ne_zero i),
    PMF.map_comp]
  ext s
  rw [PMF.map_apply, tsum_fintype, ← coe_toNNReal_apply i s,
    ← sum_weight_fiber (t := fun s => (P i s).toNNReal) s (mem_values i s),
    ENNReal.ofNNReal_finsetSum, sum_filter, under, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, Option.map_some, Option.getD_some, weightedDraw_apply,
    sum_weight_region, inv_one, mul_one]
  by_cases hcs : c.1 = s
  · simp [region, under, hcs]
  · simp [hcs, Ne.symm hcs]

/-- The probability that the first cell under the graph of `P i ⊔ P j` lies under the graph of
`P i ⊓ P j`: the ratio of the lengths of the two regions. -/
theorem toOuterMeasure_firstIn_union (i j : I) :
    (shared P).toOuterMeasure (firstIn (region P i ∪ region P j) ⁻¹'
        (some '' ((region P i ∩ region P j : Finset (Cell P)) : Set (Cell P)))) =
      (∑ c ∈ region P i ∩ region P j, (weight P c : ℝ≥0∞)) *
        (∑ c ∈ region P i ∪ region P j, (weight P c : ℝ≥0∞))⁻¹ := by
  have hU : ∑ c ∈ region P i ∪ region P j, (weight P c : ℝ≥0∞) ≠ 0 := fun h =>
    sum_weight_region_ne_zero (P := P) i
      (le_antisymm (h ▸ sum_le_sum_of_subset subset_union_left) zero_le)
  rw [← PMF.toOuterMeasure_map_apply, shared, map_firstIn_weightedOrder _ _ hU,
    PMF.toOuterMeasure_map_apply, Set.preimage_image_eq _ (Option.some_injective _),
    PMF.toOuterMeasure_apply_finset, sum_mul]
  exact sum_congr rfl fun c hc => by rw [weightedDraw_apply, ite_eq_left (inter_subset_union hc)]

omit [Fintype S] in
private theorem mem_values_of_eq_or_eq {i j : I} {s : S} {x : ℝ≥0}
    (h : x = (P i s).toNNReal ∨ x = (P j s).toNNReal) : x ∈ values P s :=
  h.elim (· ▸ mem_values i s) (· ▸ mem_values j s)

/-- The regions of two parties meet in length `∑ s, min (P i s) (P j s)` and together have length
`∑ s, max (P i s) (P j s)`. -/
theorem sum_weight_region_inter (i j : I) :
    ∑ c ∈ region P i ∩ region P j, weight P c = ∑ s, min (P i s).toNNReal (P j s).toNNReal := by
  rw [region, region, under_inter_under]
  exact sum_weight_under fun s => mem_values_of_eq_or_eq (min_choice _ _)

theorem sum_weight_region_union (i j : I) :
    ∑ c ∈ region P i ∪ region P j, weight P c = ∑ s, max (P i s).toNNReal (P j s).toNNReal := by
  rw [region, region, under_union_under]
  exact sum_weight_under fun s => mem_values_of_eq_or_eq (max_choice _ _)

open scoped Cslib.Probability.PMF in
/-- **Correlated sampling** [Holenstein, proof of Lemma 5.2, p. 153][Holenstein2009]. The outputs of
parties `i` and `j` agree with probability at least `(1 - δ) / (1 + δ)`, where `δ` is the
statistical distance between `P i` and `P j`. -/
theorem agree_ge (i j : I) :
    (1 - dist (P i) (P j)) / (1 + dist (P i) (P j)) ≤
      ((shared P).toOuterMeasure {l | sample P i l = sample P j l}).toReal := by
  refine le_trans ?_ (PMF.toOuterMeasure_toReal_mono (shared P)
    (s := firstIn (region P i ∪ region P j) ⁻¹'
      (some '' ((region P i ∩ region P j : Finset (Cell P)) : Set (Cell P))))
    fun l ⟨c, hc, hl⟩ => by
      simp only [coe_inter, Set.mem_inter_iff, mem_coe] at hc
      simp [sample, firstIn_of_firstIn_union hl.symm hc.1,
        firstIn_of_firstIn_union (union_comm (region P i) _ ▸ hl.symm) hc.2])
  simp only [toOuterMeasure_firstIn_union, ← ENNReal.ofNNReal_finsetSum, sum_weight_region_inter,
    sum_weight_region_union, ← div_eq_mul_inv, ENNReal.toReal_div, ENNReal.coe_toReal,
    NNReal.coe_sum, NNReal.coe_min, NNReal.coe_max, ENNReal.coe_toNNReal_eq_toReal,
    Cslib.Probability.PMF.sum_min_toReal, Cslib.Probability.PMF.sum_max_toReal, le_rfl]

open scoped Cslib.Probability.PMF in
/-- **Correlated sampling, disagreement.** The outputs of parties `i` and `j` differ with
probability at most `2δ`, where `δ` is the statistical distance between `P i` and `P j`. -/
theorem disagree_le (i j : I) :
    ((shared P).toOuterMeasure {l | sample P i l ≠ sample P j l}).toReal ≤
      2 * dist (P i) (P j) := by
  rw [show {l | sample P i l ≠ sample P j l} = {l | sample P i l = sample P j l}ᶜ from rfl,
    Cslib.Probability.PMF.toOuterMeasure_toReal_compl]
  have hδ : 0 ≤ dist (P i) (P j) := dist_nonneg
  have : 1 - 2 * dist (P i) (P j) ≤ (1 - dist (P i) (P j)) / (1 + dist (P i) (P j)) :=
    (le_div_iff₀ (by linarith)).2 (by nlinarith)
  linarith [agree_ge (P := P) i j]

end Cells

end Cslib.Probability.CorrelatedSampling
