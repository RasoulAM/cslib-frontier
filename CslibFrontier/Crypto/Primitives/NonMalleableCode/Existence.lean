/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.NonMalleableCode
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.PRHL

/-!
# Probabilistic Existence of Non-Malleable Codes

Probabilistic existence of `ε`-non-malleable codes against arbitrary finite tampering families
[DziembowskiPietrzakWichs2018], proved via 3-coloring of loopless functional graphs and
multiplicative Chernoff concentration.

Given a total decoder `d : C → S` with nonempty fibers, `CodingScheme.ofTotalDecoder` encodes a
message `s` uniformly over its fiber `{c | d c = s}` and decodes `c` to `some (d c)`. For any
tampering function `f : C → C`, the canonical simulator `dpwCanonicalSim d f` samples `c ← U(C)`
and outputs `same*` (`none`) on fixed points `f c = c` and `d (f c)` otherwise. Whenever `d`
satisfies the DPW fiber, fixed-point, and 3-colored moving-point concentration bounds
(`IsDPWConcentrated`), `dist_tamperExp_dpwCanonicalSim_le` bounds the statistical distance by
`5 * δ`. Sampling `d : C → S` uniformly at random and taking a union bound over `ℱ` yields
`dpw_probabilistic_existence` whenever `dpwThreshold |S| |ℱ| ε < |C|`.

## Scope

This module models randomized encodings and simulators semantically as `PMF` distributions; no
machine execution, PPT encoding/decoding, or computational hardness assumption is claimed.
Standalone bounds following [DziembowskiPietrzakWichs2018] are formalized here without claiming
unverified JACM 2018 section/theorem locators or a `register_result` entry pending direct
primary-source verification.

Because the moved-point union bound quantifies over all subsets `T ⊆ S` (`2 ^ |S|` events),
`dpwThreshold M F ε = 75 * M / ε² * log (M * (1 + 4 * F * 2 ^ M))` requires
`log |C| ≳ max (2 log |S|, log |S| + log log |ℱ|) + 2 log (1 / ε)`, which yields positive
rate `< min (1 - α, 1 / 2)` for `|ℱ| ≤ 2 ^ (2 ^ (α * n))` (versus optimal capacity `1 - α` for
`α < 1 / 2`).

## Main definitions

* `Cslib.Crypto.Primitives.NonMalleableCode.CodingScheme.ofTotalDecoder`: uniform-fiber coding
  scheme induced by a surjective total decoder `d : C → S`.
* `Cslib.Crypto.Primitives.NonMalleableCode.dpwCanonicalSim`: canonical DPW simulator for `(d, f)`.
* `Cslib.Crypto.Primitives.NonMalleableCode.IsDPWConcentrated`: deterministic concentration
  predicate (fiber lower bound, fixed-point upper bound, and 3-colored moving-point upper bounds).
* `Cslib.Crypto.Primitives.NonMalleableCode.dpwThreshold`: explicit codeword-space size threshold
  `75 * M / ε² * log (M * (1 + 4 * F * 2^M))`.

## Main results

* `Cslib.Crypto.Primitives.NonMalleableCode.exists_three_coloring_functional_graph`: every loopless
  functional graph on a finite type is 3-colorable.
* `Cslib.Crypto.Primitives.NonMalleableCode.dist_tamperExp_dpwCanonicalSim_le`: deterministic
  `5 * δ` statistical-distance bound for any concentrated decoder `d`.
* `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_fiber_le`,
  `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_subset_fiber_ge`,
  `Cslib.Crypto.Primitives.NonMalleableCode.toOuterMeasure_indep_moved_ge`: Chernoff concentration
  bounds for fibers, arbitrary subsets, and independent moved-point sets under a uniformly random
  decoder.
* `Cslib.Crypto.Primitives.NonMalleableCode.exists_dpwConcentrated_decoder`,
  `Cslib.Crypto.Primitives.NonMalleableCode.dpw_probabilistic_existence`: existence of an
  `ε`-non-malleable coding scheme against any finite tampering family `ℱ` once
  `dpwThreshold |S| |ℱ| ε < |C|` [DziembowskiPietrzakWichs2018].

## References

* [S. Dziembowski, K. Pietrzak, and D. Wichs, *Non-Malleable Codes*][DziembowskiPietrzakWichs2018].
-/

public section

namespace Cslib.Crypto.Primitives.NonMalleableCode

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF

/-! ### 1. Three-Coloring of Loopless Functional Graphs -/

/-- Every loopless functional graph on a finite set is 3-colorable: there exists a coloring
`col : C → Fin 3` such that every non-fixed point `c` (`f c ≠ c`) satisfies `col (f c) ≠ col c`. -/
theorem exists_three_coloring_functional_graph {C : Type*} [Finite C] (f : C → C) :
    ∃ col : C → Fin 3, ∀ c : C, f c ≠ c → col (f c) ≠ col c := by
  classical
  have : Fintype C := Fintype.ofFinite C
  suffices h : ∀ (n : ℕ) (S : Finset C), S.card = n →
      ∃ col : C → Fin 3, ∀ c ∈ S, f c ≠ c → f c ∈ S → col (f c) ≠ col c by
    obtain ⟨col, hcol⟩ := h (Fintype.card C) Finset.univ Finset.card_univ
    exact ⟨col, fun c hc => hcol c (Finset.mem_univ c) hc (Finset.mem_univ (f c))⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    exact ⟨fun _ => 0, fun c hc => absurd (Finset.card_eq_zero.mp hS ▸ hc) (Finset.notMem_empty c)⟩
  | succ n ih =>
    intro S hS
    have hpick : ∃ v ∈ S, ∃ u : C, ∀ c ∈ S, f c = v → c = u := by
      by_cases hsrc : ∃ v ∈ S, ∀ u ∈ S, f u ≠ v
      · obtain ⟨v, hv, hno⟩ := hsrc
        exact ⟨v, hv, v, fun c hc hfc => absurd hfc (hno c hc)⟩
      · push Not at hsrc
        have hsub : S ⊆ S.image f := fun v hv =>
          let ⟨u, hu, hfu⟩ := hsrc v hv
          hfu ▸ Finset.mem_image_of_mem f hu
        have hinj : Set.InjOn f S := Finset.injOn_of_card_image_eq
          (le_antisymm Finset.card_image_le (Finset.card_le_card hsub))
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        obtain ⟨u, hu, hfu⟩ := hsrc v hv
        exact ⟨v, hv, u, fun c hc hfc => hinj hc hu (hfc.trans hfu.symm)⟩
    obtain ⟨v, hv, u, huniq⟩ := hpick
    obtain ⟨col', hcol'⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl)
    have hlt : ({col' u, col' (f v)} : Finset (Fin 3)).card <
        (Finset.univ : Finset (Fin 3)).card :=
      lt_of_le_of_lt Finset.card_le_two (by decide)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨Function.update col' v a, fun c hc hfc hfcS => ?_⟩
    by_cases hcv : c = v
    · subst hcv
      rw [Function.update_self, Function.update_of_ne hfc]
      exact Ne.symm ha.2
    · by_cases hfv : f c = v
      · have hcu : c = u := huniq c hc hfv
        subst hcu
        rw [hfv, Function.update_self, Function.update_of_ne hcv]
        exact ha.1
      · rw [Function.update_of_ne hfv, Function.update_of_ne hcv]
        exact hcol' c (Finset.mem_erase.mpr ⟨hcv, hc⟩) hfc (Finset.mem_erase.mpr ⟨hfv, hfcS⟩)

/-! ### 2. Fiber Coding Scheme, Canonical Simulator, and Deterministic Distance Bound -/

/-- Uniform-fiber coding scheme induced by a total decoder `d : C → S` with nonempty fibers:
`encode s` samples uniformly from `{c | d c = s}` and `decode c = some (d c)`. -/
noncomputable def CodingScheme.ofTotalDecoder {S C : Type*} [Fintype C] [DecidableEq S]
    (d : C → S) (hd : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty) :
    CodingScheme S C where
  encode s := uniformOfFinset (Finset.univ.filter fun c => d c = s) (hd s)
  decode c := some (d c)
  correct s c hc := by
    have hmem := (mem_support_uniformOfFinset_iff (hd s) c).mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem]

@[simp]
theorem CodingScheme.ofTotalDecoder_encode {S C : Type*} [Fintype C] [DecidableEq S]
    (d : C → S) (hd : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty) (s : S) :
    (CodingScheme.ofTotalDecoder d hd).encode s =
      uniformOfFinset (Finset.univ.filter fun c => d c = s) (hd s) := by rfl

@[simp]
theorem CodingScheme.ofTotalDecoder_decode {S C : Type*} [Fintype C] [DecidableEq S]
    (d : C → S) (hd : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty) (c : C) :
    (CodingScheme.ofTotalDecoder d hd).decode c = some (d c) := by rfl

/-- Canonical DPW simulator for a total decoder `d : C → S` and tampering function `f : C → C`:
sample `c ← U(C)` and output `same*` (`none`) if `f c = c`, otherwise `d (f c)`. -/
noncomputable def dpwCanonicalSim {S C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (d : C → S) (f : C → C) : PMF (Option (Option S)) :=
  (uniformOfFintype C).map fun c => if f c = c then none else some (some (d (f c)))

/-- Evaluating `dpwCanonicalSim d f` on `s` maps uniform `c ← U(C)` to `some s` on fixed points
and `some (d (f c))` elsewhere. -/
theorem evalSim_dpwCanonicalSim {S C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (d : C → S) (f : C → C) (s : S) :
    evalSim (dpwCanonicalSim d f) s =
      (uniformOfFintype C).map fun c => some (if f c = c then s else d (f c)) := by
  simp only [evalSim, dpwCanonicalSim, rhl_inline]
  exact congrArg (PMF.map · _) (funext fun c => by split_ifs <;> rfl)

/-- Deterministic DPW concentration conditions for a total decoder `d : C → S`, tampering function
`f : C → C`, 3-coloring `col : C → Fin 3`, and error tolerance `δ` (with `μ = |C| / |S|`):
1. Every fiber `{c | d c = s}` has size strictly above `(1 - δ) * μ`.
2. On fixed points `Fix f = {c | f c = c}`, every fiber exceeds its expectation by `< δ * μ`.
3. On each color class `V_k = {c | f c ≠ c ∧ col c = k}`, every `(s, T)` event exceeds its
   expectation by less than `δ * μ`. -/
@[expose] def IsDPWConcentrated {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S]
    [DecidableEq C] (d : C → S) (f : C → C) (col : C → Fin 3) (δ : ℝ) : Prop :=
  let μ : ℝ := (Fintype.card C : ℝ) / (Fintype.card S : ℝ)
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  (∀ s : S, (1 - δ) * μ < ((Finset.univ.filter fun c => d c = s).card : ℝ)) ∧
  (∀ s : S, ((Fix.filter fun c => d c = s).card : ℝ) <
      (Fix.card : ℝ) / (Fintype.card S : ℝ) + δ * μ) ∧
  (∀ (k : Fin 3) (s : S) (T : Finset S),
      ((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) <
        ((V k |>.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) + δ * μ)

/-- Every concentrated decoder with `δ < 1` has nonempty fibers. -/
theorem IsDPWConcentrated.fiber_nonempty {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S]
    [DecidableEq C] {d : C → S} {f : C → C} {col : C → Fin 3}
    {δ : ℝ} (hδ1 : δ < 1) (hd : IsDPWConcentrated d f col δ) (s : S) :
    (Finset.univ.filter fun c => d c = s).Nonempty := by
  have hpos : (0 : ℝ) < ((Finset.univ.filter fun c => d c = s).card : ℝ) :=
    lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hδ1.le) (by positivity)) (hd.1 s)
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- Any concentrated decoder over a nonempty message space has `0 < δ`. -/
theorem IsDPWConcentrated.pos {S C : Type*} [Fintype S] [Nonempty S] [Fintype C] [DecidableEq S]
    [DecidableEq C] {d : C → S} {f : C → C} {col : C → Fin 3} {δ : ℝ}
    (hd : IsDPWConcentrated d f col δ) : 0 < δ := by
  have hSpos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ _s : S, (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) <
      ∑ s : S, ((Finset.univ.filter fun c => d c = s).card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hd.1 s
  have hlhs : ∑ _s : S, (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) =
      (1 - δ) * (Fintype.card C : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hrhs : ∑ s : S, ((Finset.univ.filter fun c => d c = s).card : ℝ) = (Fintype.card C : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (f := d)
      (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    simp
  rw [hlhs, hrhs] at hsum
  exact pos_of_mul_pos_left (by linarith : 0 < δ * (Fintype.card C : ℝ)) (Nat.cast_nonneg _)

private theorem card_filter_eq_fixed_add_sum_colored {C : Type*} [Fintype C] [DecidableEq C]
    (f : C → C) (col : C → Fin 3) (P : C → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ((Finset.univ.filter fun c => f c = c).filter P).card +
        ∑ k : Fin 3, ((Finset.univ.filter fun c => f c ≠ c ∧ col c = k).filter P).card := by
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  have hunion : Finset.univ.filter P =
      (Fix.filter P) ∪ (Finset.univ : Finset (Fin 3)).biUnion (fun k => (V k).filter P) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Fix, V]
    refine ⟨fun hP => ?_, fun h => by rcases h with ⟨_, hP⟩ | ⟨_, _, hP⟩ <;> exact hP⟩
    by_cases hfc : f c = c
    · exact Or.inl ⟨hfc, hP⟩
    · exact Or.inr ⟨col c, ⟨hfc, rfl⟩, hP⟩
  have hdisj1 : Disjoint (Fix.filter P)
      ((Finset.univ : Finset (Fin 3)).biUnion (fun k => (V k).filter P)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fix, Finset.mem_biUnion, V] at hc1 hc2
    rcases hc2 with ⟨_, ⟨hfc, _⟩, _⟩
    exact hfc hc1.1
  have hdisj2 : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun k => (V k).filter P) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hc1 hc2
    exact hne (hc1.1.2.symm.trans hc2.1.2)
  rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]

/-- **Deterministic DPW distance bound**: if a total decoder `d : C → S` is `δ`-concentrated for
`(f, col)` with `0 ≤ δ < 1`, then `CodingScheme.ofTotalDecoder d _` is within statistical distance
`5 * δ` of `dpwCanonicalSim d f` for every message `s : S`. -/
theorem dist_tamperExp_dpwCanonicalSim_le {S C : Type*} [Fintype S] [Fintype C]
    [Nonempty C] [DecidableEq S] [DecidableEq C] (d : C → S) (f : C → C) (col : C → Fin 3)
    {δ : ℝ} (hδ1 : δ < 1) (hd : IsDPWConcentrated d f col δ) (s : S) :
    dist (tamperExp (CodingScheme.ofTotalDecoder d (hd.fiber_nonempty hδ1)) f s)
      (evalSim (dpwCanonicalSim d f) s) ≤ 5 * δ := by
  classical
  have : Nonempty S := ⟨s⟩
  set M : ℝ := (Fintype.card S : ℝ)
  set μ : ℝ := (Fintype.card C : ℝ) / M
  have hμpos : 0 < μ := by simp only [μ, M, Nat.cast_pos, Fintype.card_pos, div_pos]
  let g (c : C) : S := if f c = c then s else d (f c)
  let pS := (uniformOfFinset _ (hd.fiber_nonempty hδ1 s)).map fun c => d (f c)
  let qS : PMF S := (uniformOfFintype C).map g
  rw [show tamperExp (CodingScheme.ofTotalDecoder d (hd.fiber_nonempty hδ1)) f s = pS.map some by
      simp only [tamperExp, CodingScheme.ofTotalDecoder, pS, rhl_inline],
    show evalSim (dpwCanonicalSim d f) s = qS.map some by
      simp only [evalSim_dpwCanonicalSim, qS, g, rhl_inline],
    dist_map_of_injective pS qS (Option.some_injective S), dist_eq_toOuterMeasure_toReal_sub]
  let T : Finset S := Finset.univ.filter fun t : S => (qS t).toReal < (pS t).toReal
  rw [show {t : S | (qS t).toReal < (pS t).toReal} = (T : Set S) by simp [T],
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    toOuterMeasure_uniformOfFinset_toReal, toOuterMeasure_uniformOfFintype_toReal]
  let Fix : Finset C := Finset.univ.filter fun c => f c = c
  let V (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col c = k
  set C_T : ℝ := (((Finset.univ.filter fun c => d c = s).filter fun x =>
    x ∈ (fun c => d (f c)) ⁻¹' (T : Set S)).card : ℝ)
  set D_T : ℝ := ((Finset.univ.filter fun x => x ∈ g ⁻¹' (T : Set S)).card : ℝ)
  set m : ℝ := ((Finset.univ.filter fun c => d c = s).card : ℝ)
  have hm_pos : 0 < m := lt_trans (mul_pos (sub_pos.mpr hδ1) hμpos) (hd.1 s)
  have hterm1 : C_T / m - C_T / μ ≤ δ := by
    rw [show C_T / m - C_T / μ = (C_T / m) * (1 - m / μ) by field_simp]
    nlinarith [(show C_T / m ≤ 1 from (div_le_one hm_pos).mpr
      (Nat.cast_le.mpr (Finset.card_filter_le _ _))),
      (lt_div_iff₀ hμpos).mpr (hd.1 s), hd.pos, show 0 ≤ C_T / m by positivity]
  have hterm2 : C_T / μ - D_T / (Fintype.card C : ℝ) ≤ 4 * δ := by
    rw [show D_T / (Fintype.card C : ℝ) = (D_T / M) / μ from
        (div_div_div_cancel_right₀ (by simp [M]) D_T _).symm,
      ← sub_div, div_le_iff₀ hμpos,
      show C_T = ((Finset.univ.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) from
        congrArg (fun u : Finset C => (u.card : ℝ)) (by simp [Finset.ext_iff]),
      show D_T = ((Finset.univ.filter fun c => g c ∈ T).card : ℝ) from
        congrArg (fun u : Finset C => (u.card : ℝ)) (by simp),
      card_filter_eq_fixed_add_sum_colored f col, card_filter_eq_fixed_add_sum_colored f col,
      Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_div, Finset.sum_div]
    have hfix_le : ((Fix.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) -
        ((Fix.filter fun c => g c ∈ T).card : ℝ) / M ≤ δ * μ := by
      by_cases hsT : s ∈ T
      · rw [Finset.filter_true_of_mem (p := fun c => g c ∈ T) fun c hc => by
          simp [g, (Finset.mem_filter.mp hc).2, hsT]]
        linarith [hd.2.1 s, (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card
          (Finset.monotone_filter_right Fix (p := fun c => d c = s ∧ d (f c) ∈ T)
            (q := fun c => d c = s) fun _ _ h => h.1))]
      · rw [Finset.filter_eq_empty_iff.mpr fun c hc ⟨hcs, hT⟩ =>
          hsT (by rwa [(Finset.mem_filter.mp hc).2, hcs] at hT), Finset.card_empty, Nat.cast_zero]
        linarith [mul_nonneg hd.pos.le hμpos.le, show (0 : ℝ) ≤
          ((Fix.filter fun c => g c ∈ T).card : ℝ) / M by positivity]
    have hmove_le : ∑ k : Fin 3, (((V k |>.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) -
        ((V k |>.filter fun c => g c ∈ T).card : ℝ) / M) ≤ 3 * (δ * μ) := by
      refine (Finset.sum_le_sum (g := fun _ : Fin 3 => δ * μ) fun k _ => ?_).trans_eq (by simp)
      rw [Finset.filter_congr (p := fun c => g c ∈ T) (q := fun c => d (f c) ∈ T) fun c hc => by
        simp [g, (Finset.mem_filter.mp hc).2.1]]
      linarith [hd.2.2 k s T]
    rw [Finset.sum_sub_distrib] at hmove_le
    linarith
  linarith

/-! ### 3. Chernoff Concentration for a Uniformly Random Decoder -/

/-- Fiber lower-tail bound for a uniformly random decoder `d : C → S`. -/
theorem toOuterMeasure_fiber_le {S C : Type*} [Fintype S] [Nonempty S] [Fintype C] [DecidableEq S]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (s : S) :
    ((pi (fun _ : C => uniformOfFintype S)).toOuterMeasure
        {d | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤
          (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))}).toReal ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) / 2)) := by
  let score : C → S → ℝ := fun _ a => if a = s then 1 else 0
  have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := fun _ a _ => by
    dsimp [score]
    split_ifs <;> norm_num
  have hmean : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
      (Fintype.card C : ℝ) / (Fintype.card S : ℝ) := by
    have hinner : ∀ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
        (Fintype.card S : ℝ)⁻¹ := fun _ => by
      rw [Finset.sum_eq_single s]
      · simp [score, uniformOfFintype_apply]
      · intro a _ has
        simp [score, has]
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  have hset : {d : C → S | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤
      (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))} =
      {d : C → S | ∑ c : C, score c (d c) ≤
        (1 - δ) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ))} := by
    ext d
    simp [score, Finset.sum_boole]
  rw [hset]
  exact pi_sum_le_one_sub_mul (fun _ : C => uniformOfFintype S) score hscore
    (le_of_eq hmean.symm) hδ0

/-- Subset fiber upper-tail bound for a uniformly random assignment `d : ι → S`: for any subset
`A : Finset ι` and any upper bound `μ` with `|A| / |S| ≤ μ`, `|{i ∈ A | d i = s}|` exceeds
`|A| / |S| + δ * μ` with probability at most `exp (-(δ² * μ / 3))`. -/
theorem toOuterMeasure_subset_fiber_ge {S ι : Type*} [Fintype S] [Nonempty S] [Fintype ι]
    [DecidableEq S] (A : Finset ι) {μ δ : ℝ} (hμ : (A.card : ℝ) / (Fintype.card S : ℝ) ≤ μ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : S) :
    ((pi (fun _ : ι => uniformOfFintype S)).toOuterMeasure
        {d | (A.card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
          ((A.filter fun i => d i = s).card : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  classical
  let score : ι → S → ℝ := fun i a => if i ∈ A ∧ a = s then 1 else 0
  have hscore : ∀ i a, a ∈ (uniformOfFintype S).support → score i a ∈ Set.Icc 0 1 := fun _ a _ => by
    dsimp [score]
    split_ifs <;> norm_num
  have hmean : ∑ i : ι, ∑ a : S, (uniformOfFintype S a).toReal * score i a =
      (A.card : ℝ) / (Fintype.card S : ℝ) := by
    have hinner : ∀ i : ι, ∑ a : S, (uniformOfFintype S a).toReal * score i a =
        if i ∈ A then (Fintype.card S : ℝ)⁻¹ else 0 := fun i => by
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi, Finset.sum_eq_single s]
        · simp [score, hi, uniformOfFintype_apply]
        · intro a _ has
          simp [score, hi, has]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      · rw [ite_eq_right hi]
        exact Finset.sum_eq_zero fun _ _ => by simp [score, hi]
    simp only [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  have hset : {d : ι → S | (A.card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
      ((A.filter fun i => d i = s).card : ℝ)} =
      {d : ι → S | (∑ i : ι, ∑ a : S, (uniformOfFintype S a).toReal * score i a) + δ * μ ≤
        ∑ i : ι, score i (d i)} := by
    ext d
    rw [hmean]
    have hsum : (∑ i : ι, score i (d i)) = ((A.filter fun i => d i = s).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2
      ext i
      simp
    simp only [Set.mem_ofPred_eq, hsum]
  rw [hset]
  exact pi_sum_ge_mean_add_mul_of_mean_le _ score hscore (hmean.le.trans hμ) hδ0 hδ1

private def combineSplit {C S : Type*} [DecidableEq C] (V : Finset C)
    (d_out : {c : C // c ∉ V} → S) (d_in : {c : C // c ∈ V} → S) : C → S :=
  fun c => if h : c ∈ V then d_in ⟨c, h⟩ else d_out ⟨c, h⟩

private theorem pi_uniform_eq_bind_split {C S : Type*} [Fintype C] [DecidableEq C]
    [Fintype S] [Nonempty S] (V : Finset C) :
    pi (fun _ : C => uniformOfFintype S) =
      (pi (fun _ : {c : C // c ∉ V} => uniformOfFintype S)).bind fun d_out =>
        (pi (fun _ : {c : C // c ∈ V} => uniformOfFintype S)).map fun d_in =>
          combineSplit V d_out d_in := by
  let e : (({c : C // c ∉ V} → S) × ({c : C // c ∈ V} → S)) ≃ (C → S) :=
    { toFun := fun p => combineSplit V p.1 p.2
      invFun := fun d => (fun c => d c.val, fun c => d c.val)
      left_inv := fun ⟨_, _⟩ => by ext c <;> simp [combineSplit, c.property]
      right_inv := fun d => by ext c; by_cases h : c ∈ V <;> simp [combineSplit, h] }
  rw [pi_uniformOfFintype, pi_uniformOfFintype, pi_uniformOfFintype,
    uniformOfFintype_bind_map (combineSplit V)]
  exact (uniformOfFintype_map_equiv e).symm

/-- Moved-point upper-tail bound on an independent set `V : Finset C` (`∀ c ∈ V, f c ∉ V`):
conditioning on `d` outside `V`, the values `d (f c)` for `c ∈ V` are fixed while `d c` remain
i.i.d. uniform on `S`. -/
theorem toOuterMeasure_indep_moved_ge {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [DecidableEq S] (f : C → C) (V : Finset C) (hV : ∀ c ∈ V, f c ∉ V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : S) (T : Finset S) :
    ((pi (fun _ : C => uniformOfFintype S)).toOuterMeasure
        {d | ((V.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) +
            δ * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) ≤
          ((V.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) / 3)) := by
  classical
  set μ : ℝ := (Fintype.card C : ℝ) / (Fintype.card S : ℝ)
  rw [pi_uniform_eq_bind_split V]
  simpa using toOuterMeasure_bind_failure_toReal_le
    (pi (fun _ : {c : C // c ∉ V} => uniformOfFintype S))
    (fun d_out => (pi (fun _ : {c : C // c ∈ V} => uniformOfFintype S)).map
      (combineSplit V d_out))
    Set.univ _ (Real.exp_pos _).le fun d_out _ _ => by
      rw [PMF.toOuterMeasure_map_apply]
      let A : Finset {c : C // c ∈ V} :=
        Finset.univ.filter fun c => d_out ⟨f c.val, hV c.val c.property⟩ ∈ T
      have hμ : (A.card : ℝ) / (Fintype.card S : ℝ) ≤ μ :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_le_univ A).trans ((Fintype.card_coe V).le.trans (Finset.card_le_univ V))))
          (Nat.cast_nonneg _)
      have hpre : combineSplit V d_out ⁻¹'
          {d | ((V.filter fun c => d (f c) ∈ T).card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
            ((V.filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)} =
          {d_in | (A.card : ℝ) / (Fintype.card S : ℝ) + δ * μ ≤
            ((A.filter fun c => d_in c = s).card : ℝ)} := by
        have hcard (p : C → Prop) [DecidablePred p] :
            (V.filter p).card = (Finset.univ.filter fun c : {c : C // c ∈ V} => p c.val).card :=
          Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩)
            (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨c, hcV⟩ hc => ⟨c, Finset.mem_filter.mpr ⟨hcV, (Finset.mem_filter.mp hc).2⟩, rfl⟩)
        ext d_in
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcard]
        have hM : (Finset.univ.filter fun c : {c : C // c ∈ V} =>
            combineSplit V d_out d_in (f c.val) ∈ T) = A := by
          ext c
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [combineSplit, hV c.val c.property, ↓reduceDIte]
        have hB : (Finset.univ.filter fun c : {c : C // c ∈ V} =>
            combineSplit V d_out d_in c.val = s ∧ combineSplit V d_out d_in (f c.val) ∈ T) =
            A.filter fun c => d_in c = s := by
          ext c
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          simp only [combineSplit, c.property, hV c.val c.property, ↓reduceDIte, and_comm]
        rw [hM, hB]
      rw [hpre]
      exact toOuterMeasure_subset_fiber_ge A hμ hδ0 hδ1 s

/-! ### 4. DPW Threshold and Probabilistic Existence Theorem -/

/-- Explicit codeword-space size threshold for `dpw_probabilistic_existence`:
`75 * M / ε² * log (M * (1 + 4 * F * 2^M))`. -/
@[expose] noncomputable def dpwThreshold (M F : ℕ) (ε : ℝ) : ℝ :=
  75 * (M : ℝ) / ε ^ 2 * Real.log ((M : ℝ) * (1 + 4 * (F : ℝ) * (2 : ℝ) ^ M))

/-- Union-bound existence of a total decoder `d : C → S` whose fibers all exceed `(1 - ε / 5) * μ`
and which is simultaneously `(ε / 5)`-concentrated for every tampering function `f ∈ ℱ`. -/
theorem exists_dpwConcentrated_decoder {S C : Type*} [Fintype S] [Nonempty S] [Fintype C]
    [DecidableEq S] [DecidableEq C] (ℱ : Finset (C → C)) (col : (C → C) → C → Fin 3)
    (hcol : ∀ f ∈ ℱ, ∀ c : C, f c ≠ c → col f (f c) ≠ col f c) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hN : dpwThreshold (Fintype.card S) ℱ.card ε < (Fintype.card C : ℝ)) :
    ∃ d : C → S,
      (∀ s : S, (1 - ε / 5) * ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) <
          ((Finset.univ.filter fun c => d c = s).card : ℝ)) ∧
        ∀ f ∈ ℱ, IsDPWConcentrated d f (col f) (ε / 5) := by
  set M : ℕ := Fintype.card S
  set δ : ℝ := ε / 5
  set μ : ℝ := (Fintype.card C : ℝ) / (M : ℝ)
  set P : PMF (C → S) := pi (fun _ : C => uniformOfFintype S)
  set p₀ : ℝ := Real.exp (-(δ ^ 2 * μ / 3))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by norm_num)
  let V (f : C → C) (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col f c = k
  let Bad₁ : Set (C → S) := {d | ∃ s : S,
    ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤ (1 - δ) * μ}
  let Bad₂ : Set (C → S) := {d | ∃ f ∈ ℱ, ∃ s : S,
    ((Finset.univ.filter fun c => f c = c).card : ℝ) / (M : ℝ) + δ * μ ≤
      (((Finset.univ.filter fun c => f c = c).filter fun c => d c = s).card : ℝ)}
  let Bad₃ : Set (C → S) := {d | ∃ f ∈ ℱ, ∃ (k : Fin 3) (s : S) (T : Finset S),
    (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) / (M : ℝ) + δ * μ ≤
      (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}
  have hBad₁ : (P.toOuterMeasure Bad₁).toReal ≤ (M : ℝ) * p₀ := by
    simpa [M] using toOuterMeasure_toReal_le_card_mul P (Finset.univ : Finset S) _ (E := Bad₁)
      (fun _ ⟨s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩) fun s _ => (toOuterMeasure_fiber_le hδ0 s).trans
        (Real.exp_le_exp.mpr (by linarith [show 0 ≤ δ ^ 2 * μ by positivity]))
  have hBad₂ : (P.toOuterMeasure Bad₂).toReal ≤ (ℱ.card : ℝ) * (M : ℝ) * p₀ := by
    simpa [M, Finset.card_product, mul_assoc] using toOuterMeasure_toReal_le_card_mul P
      (ℱ ×ˢ (Finset.univ : Finset S)) _ (E := Bad₂)
      (fun _ ⟨f, hf, s, hs⟩ => ⟨(f, s), by simp [hf], hs⟩)
      (fun q _ => toOuterMeasure_subset_fiber_ge (Finset.univ.filter fun c => q.1 c = c)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _))
        hδ0 hδ1 q.2)
  have hBad₃ : (P.toOuterMeasure Bad₃).toReal ≤ (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M * p₀ := by
    simpa [M, Finset.card_product, Fintype.card_finset, mul_assoc] using
      toOuterMeasure_toReal_le_card_mul P (ℱ ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ
        (Finset.univ : Finset S) ×ˢ (Finset.univ : Finset (Finset S))) _ (E := Bad₃)
      (fun _ ⟨f, hf, k, s, T, hT⟩ => ⟨(f, k, s, T), by simp [hf], hT⟩)
      (fun q hq => toOuterMeasure_indep_moved_ge q.1 (V q.1 q.2.1) (fun c hc hfc => by
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hc hfc
        exact hcol q.1 (Finset.mem_product.mp hq).1 c hc.1 (hfc.2.trans hc.2.symm))
        hδ0 hδ1 q.2.2.1 q.2.2.2)
  have hBad_lt : (P.toOuterMeasure (Bad₁ ∪ (Bad₂ ∪ Bad₃))).toReal < 1 := by
    set A : ℝ := (M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M)
    have hlog_lt : Real.log A < δ ^ 2 * μ / 3 := by
      have heq : 75 * (M : ℝ) / ε ^ 2 * (δ ^ 2 * μ / 3) = (Fintype.card C : ℝ) := by
        simp only [δ, μ, M]
        field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := S))]
        ring
      exact lt_of_mul_lt_mul_left (heq.symm ▸ hN) (by positivity)
    have hAp₀ : A * p₀ < 1 := by
      have hApos : 0 < A := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
      rw [← Real.exp_log hApos, ← Real.exp_add]
      exact (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
    nlinarith [toOuterMeasure_toReal_le_add P (E := Bad₁ ∪ (Bad₂ ∪ Bad₃)) (fun _ hx => hx),
      toOuterMeasure_toReal_le_add P (E := Bad₂ ∪ Bad₃) (fun _ hx => hx),
      le_mul_of_one_le_right (show (0 : ℝ) ≤ (ℱ.card : ℝ) * (M : ℝ) by positivity)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := M)), Real.exp_pos (-(δ ^ 2 * μ / 3))]
  obtain ⟨d, hd_good, _⟩ := (toOuterMeasure_toReal_pos_iff P (Bad₁ ∪ (Bad₂ ∪ Bad₃))ᶜ).mp
    (by linarith [toOuterMeasure_toReal_add_compl P (Bad₁ ∪ (Bad₂ ∪ Bad₃))])
  have hd₁ : ∀ s : S, (1 - δ) * μ < ((Finset.univ.filter fun c => d c = s).card : ℝ) := fun s =>
    lt_of_not_ge fun hle => hd_good (Or.inl ⟨s, hle⟩)
  exact ⟨d, hd₁, fun f hf => ⟨hd₁,
    fun s => lt_of_not_ge fun hle => hd_good (Or.inr (Or.inl ⟨f, hf, s, hle⟩)),
    fun k s T => lt_of_not_ge fun hle => hd_good (Or.inr (Or.inr ⟨f, hf, k, s, T, hle⟩))⟩⟩

/-- **DPW probabilistic existence theorem** [DziembowskiPietrzakWichs2018]: for any finite nonempty
message space `S`, any finite codeword space `C`, any finite family `ℱ` of tampering functions
`C → C`, and any `0 < ε ≤ 1`, if `dpwThreshold |S| ℱ.card ε < |C|`, then there exists a coding
scheme `cs : CodingScheme S C` that is `ε`-non-malleable with respect to `ℱ`.

With `dpwThreshold M F ε = 75 * M / ε² * log (M * (1 + 4 * F * 2 ^ M))`, this requires
`log |C| ≳ max (2 log |S|, log |S| + log log |ℱ|) + 2 log (1 / ε)`, achieving positive rate
`< min (1 - α, 1 / 2)` for `|ℱ| ≤ 2 ^ (2 ^ (α * n))`. -/
theorem dpw_probabilistic_existence {S C : Type*} [Fintype S] [Nonempty S]
    [Fintype C] (ℱ : Finset (C → C)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : dpwThreshold (Fintype.card S) ℱ.card ε < (Fintype.card C : ℝ)) :
    ∃ cs : CodingScheme S C, IsNonMalleableCode cs (ℱ : Set (C → C)) ε := by
  classical
  have h1le : (1 : ℝ) ≤
      (Fintype.card S : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ Fintype.card S) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos)
      (le_add_of_nonneg_right (by positivity))
  have hthresh_nonneg : 0 ≤ dpwThreshold (Fintype.card S) ℱ.card ε :=
    mul_nonneg (by positivity) (Real.log_nonneg h1le)
  have : Nonempty C := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hthresh_nonneg.trans_lt hN))
  choose col hcol using fun f : C → C => exists_three_coloring_functional_graph f
  obtain ⟨d, hd₁, hd⟩ := exists_dpwConcentrated_decoder ℱ col (fun f _ => hcol f) hε0 hε1 hN
  have hδ1 : ε / 5 < 1 := by linarith
  have hμpos : (0 : ℝ) < (Fintype.card C : ℝ) / (Fintype.card S : ℝ) :=
    div_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hd_fib : ∀ s : S, (Finset.univ.filter fun c => d c = s).Nonempty := fun s =>
    Finset.card_pos.mp (Nat.cast_pos.mp (lt_trans (mul_pos (sub_pos.mpr hδ1) hμpos) (hd₁ s)))
  refine ⟨CodingScheme.ofTotalDecoder d hd_fib, fun f hf => ⟨dpwCanonicalSim d f, fun s => ?_⟩⟩
  have hdist := dist_tamperExp_dpwCanonicalSim_le d f (col f) hδ1 (hd f hf) s
  linarith

end Cslib.Crypto.Primitives.NonMalleableCode
