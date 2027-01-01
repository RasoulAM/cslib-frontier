/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.KPlayerGame.ConnectionGraph
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Punctured question tuples and edge-TV coupling for multiplayer games

This module defines `(k - 1)`-punctured question tuples (`Punctured`, `puncture`,
`puncturedGiven`) and proves the edge-TV coupling inequality (`edgeDist_le_of_punctured_dist`;
core of [Dinur, Harsha, Venkat, and Yuen, Section 2.3, Lemma 12,
pp. 11-12][DinurHarshaVenkatYuen2017]) used by
`CslibFrontier.Computability.PCP.KPlayerGame.ExpandingRepetition`.

Specifically, for any joint distribution `J : PMF ((∀ i, Q i) × R)` of a full question tuple and
side information `R`, the `G.connectionChain` average edge statistical distance of
`x ↦ conditionalSnd J x` is bounded above by twice the uniform punctured resampling shift plus
four times `dist (J.map Prod.fst) G.questions`.

## Main definitions

* `Cslib.PCP.KPlayerGame.Punctured`: a `(k - 1)`-punctured question tuple (a hidden player `t : P`
  and the questions of all other players).
* `Cslib.PCP.KPlayerGame.puncture`: hide player `t`'s question in a full question tuple.
* `Cslib.PCP.KPlayerGame.puncturedGiven`: conditional law of a full question tuple of `G` given a
  `(k - 1)`-punctured tuple.

## Main results

* `Cslib.PCP.KPlayerGame.puncturedGiven_mk`, `Cslib.PCP.KPlayerGame.puncturedGiven_puncture`,
  `Cslib.PCP.KPlayerGame.map_puncture_eq_bind`: unfolding, resampling-coincidence, and
  disintegration equations for `puncturedGiven`.
* `Cslib.PCP.KPlayerGame.edgeDist_le_of_punctured_dist`: edge-TV coupling inequality
  ([DinurHarshaVenkatYuen2017, Section 2.3, Lemma 12, pp. 11-12]).

## References

* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer Parallel Repetition for Expander
  Games*][DinurHarshaVenkatYuen2017]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* Builds on discrete probability infrastructure in `CslibFrontier.Probability.PMF.Bind` authored by
  Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, and Samuel Schlesinger.
-/

public section

namespace Cslib.PCP.KPlayerGame

open Finset
open scoped BigOperators ENNReal Cslib.Probability.PMF

universe u v w

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-! ### Punctured question tuples and edge-TV coupling (DHVY17 Lemma 12 core) -/

/-- A **`(k - 1)`-punctured question tuple**: a player `t : P` and the questions of all other
players. -/
abbrev Punctured (Q : P → Type v) :=
  Σ t : P, ∀ i : {i : P // i ≠ t}, Q i.val

/-- Puncture a full question tuple `q` by hiding player `t`'s question. -/
@[expose] def puncture (t : P) (q : ∀ i : P, Q i) : Punctured Q :=
  ⟨t, fun i => q i.val⟩

/-- Conditional law of a full question tuple of `G` given a `(k - 1)`-punctured tuple `⟨t, u⟩`,
defined by filling coordinate `t` with a default value and invoking `G.resampleCoord t`. -/
noncomputable def puncturedGiven (G : KPlayerGame P Q A) : Punctured Q → PMF (∀ i : P, Q i)
  | ⟨t, u⟩ => open scoped Classical in
      G.resampleCoord t fun i =>
        if h : i = t then G.questions.support_nonempty.choose i else u ⟨i, h⟩

/-- Unfolding equation for `KPlayerGame.puncturedGiven` in terms of `conditionalSnd`. -/
@[scoped grind =]
theorem puncturedGiven_mk (G : KPlayerGame P Q A) (t : P) (u : ∀ i : {i // i ≠ t}, Q i.val) :
    G.puncturedGiven ⟨t, u⟩ =
      Probability.PMF.conditionalSnd
        (G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q)) u := by
  classical
  rw [puncturedGiven, resampleCoord_eq]
  congr 1
  funext ⟨i, hi⟩
  exact dite_eq_right hi

/-- On `puncture t x`, `puncturedGiven G` coincides with single-coordinate resampling
`G.resampleCoord t x`. -/
@[simp, scoped grind =]
theorem puncturedGiven_puncture (G : KPlayerGame P Q A) (t : P) (x : ∀ i : P, Q i) :
    G.puncturedGiven (puncture t x) = G.resampleCoord t x := by
  rw [puncture, puncturedGiven_mk, resampleCoord_eq]

/-- Sampling from `G.questions` and puncturing at `t` equals sampling the punctured tuple and
resampling from `puncturedGiven G`. -/
theorem map_puncture_eq_bind (G : KPlayerGame P Q A) (t : P) :
    G.questions.map (fun q => (puncture t q, q)) =
      (G.questions.map (puncture t)).bind fun r => (G.puncturedGiven r).map (r, ·) := by
  let J := G.questions.map fun q => ((fun i : {i // i ≠ t} => q i.val), q)
  have h := congrArg (PMF.map fun uq : (∀ i : {i // i ≠ t}, Q i.val) × (∀ i : P, Q i) =>
      ((⟨t, uq.1⟩ : Punctured Q), uq.2)) (Probability.PMF.bind_conditionalSnd J)
  simpa only [J, pmf_norm, puncture, puncturedGiven_mk] using h.symm

/-- Distance between the full conditional kernel `K x` and the punctured conditional kernel
`L (x_{-t})` averaged over `G.questions`. -/
private theorem avg_dist_conditionalSnd_punctured_le [Fintype P] [DecidableEq P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) (t : P) :
    let drop (q : ∀ i : P, Q i) : ∀ i : {i // i ≠ t}, Q i.val := fun i => q i.val
    ∑ x, (G.questions x).toReal * dist (Probability.PMF.conditionalSnd J x)
        (Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2)) (drop x)) ≤
      dist (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
        ((J.map fun xr => (puncture t xr.1, xr.2)).bind
          fun sr => (G.puncturedGiven sr.1).map (sr, ·)) +
      2 * dist (J.map Prod.fst) G.questions := by
  intro drop
  let K := Probability.PMF.conditionalSnd J
  let M := J.map Prod.fst
  let L := Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2))
  let μt := (G.questions.map drop).bind fun u =>
    (G.puncturedGiven ⟨t, u⟩).bind fun x => (L u).map (x, ·)
  let νt := (M.map drop).bind fun u => (G.puncturedGiven ⟨t, u⟩).bind fun x => (L u).map (x, ·)
  have hμt : μt = G.questions.bind fun x => (L (drop x)).map (x, ·) := by
    simpa only [μt, drop, pmf_norm, puncturedGiven_mk] using
      congrArg (·.bind fun ux : (∀ i : {i // i ≠ t}, Q i.val) × _ => (L ux.1).map (ux.2, ·))
        (Probability.PMF.bind_conditionalSnd (G.questions.map fun q => (drop q, q)))
  have hνt : νt = ((J.map fun xr => (puncture t xr.1, xr.2)).bind
      fun sr => (G.puncturedGiven sr.1).map (sr, ·)).map fun srx => (srx.2, srx.1.2) := by
    rw [show J.map (fun xr => (puncture t xr.1, xr.2)) =
        (M.map drop).bind fun u => (L u).map fun r => (⟨t, u⟩, r) by
      simpa only [L, M, pmf_norm, puncture] using
        (congrArg (PMF.map fun ur : (∀ i : {i // i ≠ t}, Q i.val) × R =>
            ((⟨t, ur.1⟩ : Punctured Q), ur.2))
          (Probability.PMF.bind_conditionalSnd (J.map fun xr => (drop xr.1, xr.2)))).symm,
      PMF.map_bind, PMF.bind_bind]
    exact congrArg (M.map drop).bind (funext fun u => by
      simpa only [pmf_norm, PMF.map] using
        PMF.bind_comm (G.puncturedGiven ⟨t, u⟩) (L u) fun x r => PMF.pure (x, r))
  have hd1 : dist (G.questions.bind fun x => (K x).map (x, ·)) J ≤ dist M G.questions := by
    rw [dist_comm M, ← Probability.PMF.bind_conditionalSnd J]
    exact Probability.PMF.dist_bind_le G.questions M _
  have hd2 := Probability.PMF.dist_map_le (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
    ((J.map fun xr => (puncture t xr.1, xr.2)).bind fun sr => (G.puncturedGiven sr.1).map (sr, ·))
    (fun srx => (srx.2, srx.1.2))
  rw [← hνt, PMF.map_comp, show (fun srx : (Punctured Q × R) × _ => (srx.2, srx.1.2)) ∘
      (fun xr => ((puncture t xr.1, xr.2), xr.1)) = id from rfl, PMF.map_id] at hd2
  rw [← Probability.PMF.dist_bind_pair G.questions K (fun x => L (drop x)), ← hμt]
  linarith [dist_triangle (G.questions.bind fun x => (K x).map (x, ·)) J μt,
    dist_triangle J νt μt,
    (Probability.PMF.dist_bind_le (M.map drop) (G.questions.map drop) fun u =>
      (G.puncturedGiven ⟨t, u⟩).bind fun x => (L u).map (x, ·)).trans
      (Probability.PMF.dist_map_le M G.questions drop)]

/-- Single-coordinate edge-TV coupling bound for `G.resampleCoord t`. -/
private theorem resampleCoord_edgeDist_le_of_punctured_dist [Fintype P] [DecidableEq P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) (t : P) :
    ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) ≤
      2 * dist (J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
          ((J.map fun xr => (puncture t xr.1, xr.2)).bind
            fun sr => (G.puncturedGiven sr.1).map (sr, ·)) +
      4 * dist (J.map Prod.fst) G.questions := by
  let drop (q : ∀ i : P, Q i) : ∀ i : {i // i ≠ t}, Q i.val := fun i => q i.val
  let K := Probability.PMF.conditionalSnd J
  let L := Probability.PMF.conditionalSnd (J.map fun xr => (drop xr.1, xr.2))
  have hstep (x y) : (G.questions x).toReal * (G.resampleCoord t x y).toReal * dist (K x) (K y) ≤
      (G.questions x).toReal * (G.resampleCoord t x y).toReal * dist (K x) (L (drop x)) +
      (G.questions y).toReal * (G.resampleCoord t y x).toReal * dist (K y) (L (drop y)) := by
    by_cases h0 : (G.questions x).toReal * (G.resampleCoord t x y).toReal = 0
    · rw [h0, zero_mul]
      positivity
    have hx : x ∈ G.questions.support := (PMF.mem_support_iff _ _).mpr fun h => by simp [h] at h0
    have hxy : drop y = drop x := by_contra fun hne => h0 <| by
      rw [G.resampleCoord_apply_of_mem_support t hx y, ite_eq_right hne, ENNReal.toReal_zero,
        mul_zero]
    exact (mul_le_mul_of_nonneg_left (by
      simpa only [hxy, dist_comm (L (drop x))] using dist_triangle (K x) (L (drop x)) (K y))
      (by positivity)).trans_eq (by
        rw [mul_add, ← hxy, ← show (G.questions x).toReal * (G.resampleCoord t x y).toReal =
          (G.questions y).toReal * (G.resampleCoord t y x).toReal by
          simpa only [ENNReal.toReal_mul] using
            congrArg ENNReal.toReal (G.questions_mul_resampleCoord_comm t x y)])
  have htri : ∑ x, ∑ y, (G.questions x).toReal * (G.resampleCoord t x y).toReal *
        dist (K x) (K y) ≤ 2 * ∑ x, (G.questions x).toReal * dist (K x) (L (drop x)) := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hstep x y).trans_eq ?_
    simp_rw [Finset.sum_add_distrib]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    simp_rw [mul_right_comm (G.questions _).toReal (G.resampleCoord t _ _).toReal,
      ← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one, two_mul]
  linarith [G.avg_dist_conditionalSnd_punctured_le J t]

/-- **Edge-TV coupling inequality**
(core of [DinurHarshaVenkatYuen2017, Section 2.3, Lemma 12, pp. 11-12]). -/
theorem edgeDist_le_of_punctured_dist [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] {R : Type*} [Fintype R] (G : KPlayerGame P Q A)
    (J : PMF ((∀ i : P, Q i) × R)) :
    let U := Probability.PMF.uniformOfFintype P
    ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y) ≤
      2 * dist (U.bind fun t => J.map fun xr => ((puncture t xr.1, xr.2), xr.1))
          ((U.bind fun t => J.map fun xr => (puncture t xr.1, xr.2)).bind
            fun sr => (G.puncturedGiven sr.1).map (sr, ·)) +
      4 * dist (J.map Prod.fst) G.questions := by
  intro U
  let D x y := dist (Probability.PMF.conditionalSnd J x) (Probability.PMF.conditionalSnd J y)
  let Pt (t : P) := J.map fun xr => ((puncture t xr.1, xr.2), xr.1)
  let Rt (t : P) := (J.map fun xr => (puncture t xr.1, xr.2)).bind
    fun sr => (G.puncturedGiven sr.1).map (sr, ·)
  have hlhs : ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal * D x y =
      (Fintype.card P : ℝ)⁻¹ * ∑ t : P, ∑ x, ∑ y,
        (G.questions x).toReal * (G.resampleCoord t x y).toReal * D x y := by
    simp_rw [G.connectionWeight_eq_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have havg : (Fintype.card P : ℝ)⁻¹ * ∑ t : P, dist (Pt t) (Rt t) =
      dist (U.bind Pt) (U.bind Rt) := by
    rw [← Probability.PMF.dist_map_of_injective (U.bind Pt) (U.bind Rt)
        (f := fun z => (z.1.1.1, z)) (fun _ _ h => congrArg Prod.snd h),
      show (U.bind Pt).map (fun z => (z.1.1.1, z)) = U.bind fun t => (Pt t).map (t, ·) by
        simp only [Pt, pmf_norm, puncture],
      show (U.bind Rt).map (fun z => (z.1.1.1, z)) = U.bind fun t => (Rt t).map (t, ·) by
        simp only [Rt, pmf_norm, puncture], Probability.PMF.dist_bind_pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by simp [U, Probability.PMF.uniformOfFintype_apply]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    G.resampleCoord_edgeDist_le_of_punctured_dist J t
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hk_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hlhs, PMF.bind_bind]
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hk_pos.le)).trans_eq ?_
  dsimp only [Pt, Rt] at havg
  rw [← havg]
  field_simp [hk_pos.ne']

end Cslib.PCP.KPlayerGame
