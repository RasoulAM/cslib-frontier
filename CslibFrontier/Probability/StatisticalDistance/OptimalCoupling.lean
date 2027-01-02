/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/StatisticalDistance.lean`)

public import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Markov

/-!
# Optimal couplings

On a finite type, two distributions have a coupling whose disagreement probability equals their
statistical distance (`Cslib.Probability.PMF.exists_coupling_toReal_eq_dist`). Together with the
coupling inequality `Cslib.Probability.PMF.CoupledWithin.dist_le` this characterizes statistical
distance as the minimum disagreement probability over all couplings. The coupling puts
`min (μ a) (ν a)` on each diagonal point `(a, a)` and spreads the excesses `μ - ν` and `ν - μ`
independently over the off-diagonal.

As a consequence, running a common kernel `K` from two coupled distributions moves them at most
the disagreement probability times the largest distance between two rows of `K`
(`Cslib.Probability.PMF.CoupledWithin.dist_bind_le`). With an optimal coupling this gives
`dist (μ.bind K) (ν.bind K) ≤ dist μ ν * D`, the step behind the submultiplicativity of the
pairwise distance of a Markov chain. Pushing an optimal coupling through a conditional kernel also
yields Holenstein's marginal-adjustment lemma (`Cslib.Probability.PMF.exists_marginal_adjust_fst`
and `Cslib.Probability.PMF.exists_marginal_adjust_snd`): either marginal of a finite joint
distribution can be replaced by a target distribution while preserving the complementary marginal,
at statistical distance at most the marginal distance.

## Main results

* `Cslib.Probability.PMF.exists_coupling_toReal_eq_dist`: an optimal coupling exists.
* `Cslib.Probability.PMF.coupledWithin_dist`: two distributions are coupled within their
  statistical distance.
* `Cslib.Probability.PMF.CoupledWithin.dist_bind_le`: contraction of a common kernel through a
  coupling.
* `Cslib.Probability.PMF.dist_bind_le_mul`: contraction through an optimal coupling.
* `Cslib.Probability.PMF.exists_marginal_adjust_fst`,
  `Cslib.Probability.PMF.exists_marginal_adjust_snd`: marginal adjustment preserving the
  complementary marginal (Holenstein Lemma 9.4).

## References

* [LevinPeres2017], Proposition 4.7 and Remark 4.8 (optimal coupling).
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*, Theory of
  Computing 5(8):141-172, 2009][Holenstein2009] (Section 2.1 Lemma 2.1 eq. (2.4) and Section 9
  Lemma 9.4, pp. 145 and 165).
* Builds on `CslibFrontier.Probability.StatisticalDistance.Coupling` and
  `CslibFrontier.Probability.PMF.EventCalculus` authored by Samuel Schlesinger and Renfei Zhou.
-/

public section

open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Probability.PMF

variable {α β : Type*}

/-- **Optimal coupling** ([LevinPeres2017], Proposition 4.7 and Remark 4.8). On a finite
type, two distributions have a coupling whose disagreement probability is exactly their
statistical distance. -/
theorem exists_coupling_toReal_eq_dist [Fintype α] (μ ν : PMF α) :
    ∃ ω : PMF (α × α), ω.map Prod.fst = μ ∧ ω.map Prod.snd = ν ∧
      (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal = dist μ ν := by
  obtain ⟨ω, hfst, hsnd, hdisagree⟩ := exists_coupling_toOuterMeasure_eq_tsum_tsub μ ν
  refine ⟨ω, hfst, hsnd, ?_⟩
  rw [hdisagree, ← ofReal_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Two distributions on a finite type are coupled within their statistical distance. -/
theorem coupledWithin_dist [Fintype α] (μ ν : PMF α) :
    CoupledWithin μ ν (ENNReal.ofReal (dist μ ν)) :=
  (closeTo_of_dist_le_ofReal le_rfl).coupledWithin

/-- Running a common kernel `K` from two distributions coupled within `ε` moves them at most
`ε * D`, where `D` bounds the distance between any two rows of `K`. -/
theorem CoupledWithin.dist_bind_le [Finite α] [Fintype β] {μ ν : PMF α} {ε : ℝ≥0∞}
    (h : CoupledWithin μ ν ε) (hε : ε ≠ ⊤) (K : α → PMF β) {D : ℝ}
    (hD : ∀ x y, dist (K x) (K y) ≤ D) :
    dist (μ.bind K) (ν.bind K) ≤ ε.toReal * D := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨ω, rfl, rfl, hω⟩ := h
  have hD0 : 0 ≤ D := let ⟨a, _⟩ := ω.support_nonempty; dist_nonneg.trans (hD a.1 a.1)
  rw [PMF.bind_map, PMF.bind_map, ← map_snd_bind_pair ω (K ∘ Prod.fst),
    ← map_snd_bind_pair ω (K ∘ Prod.snd)]
  refine (dist_map_le _ _ _).trans ?_
  rw [dist_bind_pair]
  refine (sum_toReal_mul_le_toOuterMeasure_mul ω _ {p : α × α | p.1 ≠ p.2}
      (fun p _ hp => by simp [of_not_not hp]) (fun p _ _ => hD p.1 p.2)).trans ?_
  gcongr

/-- Running a common kernel `K` moves two distributions at most their statistical distance times
the largest distance `D` between two rows of `K`. -/
theorem dist_bind_le_mul [Fintype α] [Fintype β] (μ ν : PMF α) (K : α → PMF β) {D : ℝ}
    (hD : ∀ x y, dist (K x) (K y) ≤ D) :
    dist (μ.bind K) (ν.bind K) ≤ dist μ ν * D := by
  have h := (coupledWithin_dist μ ν).dist_bind_le ENNReal.ofReal_ne_top K hD
  rwa [ENNReal.toReal_ofReal dist_nonneg] at h

/-- **Holenstein Lemma 9.4** ([Holenstein, Section 2.1 Lemma 2.1 eq. (2.4) and Section 9 Lemma 9.4,
pp. 145 and 165][Holenstein2009]): any finite joint distribution `P : PMF (α × β)` can have its
first marginal replaced by `μ : PMF α` while keeping its second marginal `P.map Prod.snd` unchanged,
at statistical distance at most `dist (P.map Prod.fst) μ`. -/
theorem exists_marginal_adjust_fst [Fintype α] [Fintype β] (P : PMF (α × β)) (μ : PMF α) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = μ ∧ Q.map Prod.snd = P.map Prod.snd ∧
      dist P Q ≤ dist (P.map Prod.fst) μ := by
  obtain ⟨ω, hfst, hsnd, hdis⟩ := exists_coupling_toReal_eq_dist (P.map Prod.fst) μ
  let K : α → PMF α := conditionalSnd ω
  let T : PMF ((α × β) × (α × β)) := P.bind fun ab => (K ab.1).map fun a' => (ab, (a', ab.2))
  let Q : PMF (α × β) := T.map Prod.snd
  have hTfst : T.map Prod.fst = P := by
    rw [show T.map Prod.fst = P.bind fun ab => (K ab.1).map fun _ => id ab by
      simp only [T, PMF.map_bind, PMF.map_comp, Function.comp_def, id_eq]]
    exact (bind_map_const P (fun ab => K ab.1) id).trans (PMF.map_id P)
  have hQeq : Q = P.bind fun ab => (K ab.1).map fun a' => (a', ab.2) := by
    simp only [Q, T, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hQfst : Q.map Prod.fst = μ := by
    have h1 : Q.map Prod.fst = (P.map Prod.fst).bind K := by
      simp only [hQeq, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map]
      exact congrArg (PMF.bind P) (funext fun ab => PMF.map_id (K ab.1))
    rw [h1, ← hfst, ← map_snd_bind_pair (ω.map Prod.fst) K, bind_conditionalSnd ω, hsnd]
  have hQsnd : Q.map Prod.snd = P.map Prod.snd := by
    simpa only [hQeq, PMF.map_bind, PMF.map_comp, Function.comp_def] using
      bind_map_const P (fun ab => K ab.1) Prod.snd
  have hTpair : T.map (fun p => (p.1.1, p.2.1)) = ω := by
    have h1 : T.map (fun p => (p.1.1, p.2.1)) =
        (P.map Prod.fst).bind fun a => (K a).map (a, ·) := by
      simp only [T, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map]
    rw [h1, ← hfst]
    exact bind_conditionalSnd ω
  have hTsub : (T.toOuterMeasure {p | p.1 ≠ p.2}).toReal ≤
      (ω.toOuterMeasure {q | q.1 ≠ q.2}).toReal := by
    rw [← hTpair, PMF.toOuterMeasure_map_apply]
    refine toOuterMeasure_toReal_mono_on_support T fun p hp hne => ?_
    simp only [T, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
    obtain ⟨ab, -, a', -, rfl⟩ := hp
    exact fun hEq => hne (Prod.ext hEq rfl)
  refine ⟨Q, hQfst, hQsnd, ?_⟩
  calc dist P Q = dist (T.map Prod.fst) (T.map Prod.snd) := by rw [hTfst]
    _ ≤ (T.toOuterMeasure {p | p.1 ≠ p.2}).toReal := dist_map_map_le T Prod.fst Prod.snd
    _ ≤ (ω.toOuterMeasure {q | q.1 ≠ q.2}).toReal := hTsub
    _ = dist (P.map Prod.fst) μ := hdis

/-- Symmetric form of Holenstein Lemma 9.4: adjust the second marginal of `P : PMF (α × β)` to `ν`
while keeping its first marginal `P.map Prod.fst` unchanged, at statistical distance at most
`dist (P.map Prod.snd) ν`. -/
theorem exists_marginal_adjust_snd [Fintype α] [Fintype β] (P : PMF (α × β)) (ν : PMF β) :
    ∃ Q : PMF (α × β), Q.map Prod.fst = P.map Prod.fst ∧ Q.map Prod.snd = ν ∧
      dist P Q ≤ dist (P.map Prod.snd) ν := by
  obtain ⟨Q', hfst, hsnd, hdist⟩ := exists_marginal_adjust_fst (P.map Prod.swap) ν
  refine ⟨Q'.map Prod.swap, ?_, ?_, ?_⟩
  · simpa only [PMF.map_comp, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using hsnd
  · simpa only [PMF.map_comp, Function.comp_def, Prod.snd_swap] using hfst
  · have hP : (P.map Prod.swap).map Prod.swap = P := map_map_eq_self P fun _ => rfl
    have hm : (P.map Prod.swap).map Prod.fst = P.map Prod.snd := map_map_eq_map P fun _ => rfl
    rw [← hm]
    conv_lhs => rw [← hP]
    exact (dist_map_le (P.map Prod.swap) Q' Prod.swap).trans hdist

end Cslib.Probability.PMF
