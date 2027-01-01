/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.KPlayerGame.ExpandingRepetition.Coupling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.PCP.ParallelRepetition.Recursion
import CslibFrontier.Probability.MarkovChain.PoincareRounding
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.ProductConditioning.SideInformation
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Algebra.Order.Chebyshev

/-!
# Exponential parallel repetition for expanding multiplayer games

This module proves the **Dinur-Harsha-Venkat-Yuen exponential parallel repetition theorem** for
`k`-player one-round games whose `(k - 1)`-connection graph has positive spectral gap
([Dinur, Harsha, Venkat, and Yuen, Theorem 6 and Corollary 7][DinurHarshaVenkatYuen2017]), together
with its instantiations for free games, `α`-anchored games, and `(k - 1)`-connected games.

Given a finite `k`-player game `G` with `G.value ≤ 1 - ε` and connection spectral gap
`0 ≤ λ ≤ G.connectionSpectralGap`, the `n`-fold parallel repetition `G.pow n` satisfies, for
**every** `n : ℕ`,
```
(G.pow n).value ≤ exp (-(1 / 80000) * ε^5 * λ^2 * n / max 1 (log |∏ i, A i|)).
```

## Proof outline and errata notes (`DinurHarshaVenkatYuen2017`)

1. **Punctured coordinate model (`winEvent`, `winProbOn`, `PuncturedView`, `DepBreak`,
   `puncturedCondLaw`, `sum_dist_puncturedCondLaw_le`, Section 2.3, Lemma 12, pp. 11-12):** Reveals
   a uniformly random `(k - 1)`-tuple at every free coordinate `i ∉ S` plus `(X_S, A_S)` and applies
   Holenstein's Corollary 4.3 (`sum_dist_filter_sideJoint_le`) to bound the summed punctured
   resampling shift.
2. **Exact conditional-independence factorization (`exists_local_factorization_puncturedCondLaw`,
   Section 2.3, Claim 11, p. 11):** Shows that given `(X_j, R_{-j})` under `W_S`, the `|P|` players'
   full `n`-coordinate question transcripts factor independently across players.
3. **Single-step average bound (`avg_winProbOn_insert_div_le`, Section 2.5, pp. 13-14):**
   Combines Claim 11, Poincaré rounding
   (`MarkovChain.exists_global_dist_le_sqrt_two_mul_div_spectralGap`), edge-TV coupling
   (`edgeDist_le_of_punctured_dist`), and Raz's conditioning lemma.
4. **Threshold-free Theorem 6 (`value_pow_le_exp_of_connectionSpectralGap`, pp. 6-14):** Printed
   Section 2.5 eq. (4) on p. 14 states `n ≥ log(4 / ε) / (ε^5 λ^2)` without the `log |A|` factor in
   `|S| log |A|`. Replacing Proposition 10 by `ParallelRepetition.exists_antitone_chain` and
   `ParallelRepetition.le_exp_of_fourthRoot_step` removes the `n`-threshold completely for all
   `n : ℕ`.
5. **Corollary 7 (`value_pow_le_exp_of_isFreeGame`, `value_pow_le_exp_of_anchored`,
   `value_pow_anchored_le_exp`, `value_pow_le_exp_of_isConnected`,
   `value_pow_le_exp_of_isConnected_uniform`):** Combines Theorem 6 with `ConnectionGraph.lean`,
   handling subsingleton supports and boundary parameters without unnecessary positivity side
   conditions.

## Main results

* `Cslib.PCP.KPlayerGame.sum_dist_puncturedCondLaw_le`,
  `Cslib.PCP.KPlayerGame.sum_edgeDist_puncturedCondLaw_le`,
  `Cslib.PCP.KPlayerGame.exists_local_factorization_puncturedCondLaw`: DHVY17 Lemma 12
  (Holenstein Corollary 4.3 step and aggregated edge-TV bound) and Claim 11 (local transcript
  factorization).
* `Cslib.PCP.KPlayerGame.avg_winProbOn_insert_div_le`: single-step coordinate average bound.
* `Cslib.PCP.KPlayerGame.value_pow_le_exp_of_connectionSpectralGap`: **DHVY17 Theorem 6**.
* `Cslib.PCP.KPlayerGame.value_pow_le_exp_of_isFreeGame`, `value_pow_le_exp_of_anchored`,
  `value_pow_anchored_le_exp`, `value_pow_le_exp_of_isConnected`,
  `value_pow_le_exp_of_isConnected_uniform`: **DHVY17 Corollary 7**.

## References

* [I. Dinur, P. Harsha, R. Venkat, H. Yuen, *Multiplayer Parallel Repetition for Expander
  Games*][DinurHarshaVenkatYuen2017]
* [T. Holenstein, *Parallel repetition: simplifications and the no-signaling case*][Holenstein2009]
* Builds on discrete probability and product-conditioning infrastructure in
  `CslibFrontier.Probability.*` authored by Christian Reitwiessner, Josha Dekker, Devon Tuma,
  Kexing Ying, Karn Seth, Renfei Zhou, and Samuel Schlesinger.
-/

public section

namespace Cslib.PCP.KPlayerGame

open Finset
open scoped BigOperators ENNReal unitInterval Cslib.Probability.PMF

universe u v w

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-! ### Coordinate winning events and punctured coordinate model -/

/-- The event that a deterministic `n`-round strategy `f` wins every coordinate in `S`. -/
@[expose] def winEvent {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) :
    Set (Fin n → ∀ p : P, Q p) :=
  {q | ∀ r ∈ S, G.accepts (q r) fun p => f p (fun s => q s p) r}

/-- The winning probability of an `n`-round strategy `f` on a coordinate subset `S`. -/
noncomputable def winProbOn [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) : ℝ :=
  ((Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure (G.winEvent f S)).toReal

/-- Unfolding equation for `KPlayerGame.winProbOn`. -/
@[scoped grind =]
theorem winProbOn_eq [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) :
    G.winProbOn f S =
      ((Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure (G.winEvent f S)).toReal :=
  by rw [winProbOn]

/-- Winning on the empty set of coordinates has probability `1`. -/
@[simp, scoped grind =]
theorem winProbOn_empty [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) :
    G.winProbOn f ∅ = 1 := by
  have huniv : G.winEvent f ∅ = Set.univ := by
    ext q
    simp [winEvent]
  rw [winProbOn_eq, huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
    ENNReal.toReal_one]

/-- Winning on all `n` coordinates equals `(G.pow n).winProb f`. -/
@[simp, scoped grind =]
theorem winProbOn_univ [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) :
    G.winProbOn f Finset.univ = (G.pow n).winProb f := by
  rw [winProbOn_eq, winProb_eq, pow_questions, PMF.toOuterMeasure_map_apply]
  congr 2
  ext q
  simp [winEvent, pow_accepts]

/-- Winning probability on a coordinate subset is antitone in the subset. -/
theorem winProbOn_anti [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    G.winProbOn f T ≤ G.winProbOn f S :=
  Probability.PMF.toOuterMeasure_toReal_mono _ fun _ hq r hr => hq r (hST hr)

/-- Winning probability on any coordinate subset is nonnegative. -/
theorem winProbOn_nonneg [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) :
    0 ≤ G.winProbOn f S :=
  ENNReal.toReal_nonneg

/-- Winning probability on any coordinate subset is at most `1`. -/
theorem winProbOn_le_one [Finite P] [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) :
    G.winProbOn f S ≤ 1 :=
  Probability.PMF.toOuterMeasure_toReal_le_one _ _

scoped grind_pattern winProbOn_nonneg => G.winProbOn f S
scoped grind_pattern winProbOn_le_one => G.winProbOn f S

/-- Sample space for the DHVY17 punctured coordinate model on free coordinates `Sᶜ`. -/
abbrev PuncturedSample (P : Type u) (Q : P → Type v) {n : ℕ} (S : Finset (Fin n)) :=
  ({i : Fin n // i ∉ S} → P) × (Fin n → ∀ p : P, Q p)

/-- Revealed punctured view `(X_S, X_{Sᶜ}^{-T})`: full questions on `S` and punctured `(k - 1)`-
tuples on every free coordinate `i ∉ S`. -/
@[ext]
structure PuncturedView (P : Type u) (Q : P → Type v) {n : ℕ} (S : Finset (Fin n)) where
  /-- Full question tuples on the conditioned coordinates `S`. -/
  qOnS : S → ∀ p : P, Q p
  /-- Punctured `(k - 1)`-question tuples on the free coordinates `Sᶜ`. -/
  puncFree : {i : Fin n // i ∉ S} → Punctured Q

/-- Equivalence between `PuncturedView P Q S` and its product of fields. -/
@[expose] def PuncturedView.equiv {n : ℕ} (S : Finset (Fin n)) :
    PuncturedView P Q S ≃ (S → ∀ p : P, Q p) × ({i : Fin n // i ∉ S} → Punctured Q) where
  toFun v := (v.qOnS, v.puncFree)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePuncturedView [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)] {n : ℕ}
    (S : Finset (Fin n)) : Fintype (PuncturedView P Q S) :=
  Fintype.ofEquiv _ (PuncturedView.equiv S).symm

/-- Coordinate-`j` dependency-breaking variable `R_{-j} = (X_S, X_{Sᶜ \ {j}}^{-T}, A_S)`
([DinurHarshaVenkatYuen2017, Section 2.3, p. 11]). -/
@[ext]
structure DepBreak (P : Type u) (Q : P → Type v) (A : P → Type w) {n : ℕ}
    (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S}) where
  /-- Full question tuples on the conditioned coordinates `S`. -/
  qOnS : S → ∀ p : P, Q p
  /-- Punctured `(k - 1)`-question tuples on `Sᶜ \ {j}`. -/
  puncOff : {i : {i : Fin n // i ∉ S} // i ≠ j} → Punctured Q
  /-- Strategy answer tuples on the conditioned coordinates `S`. -/
  ansOnS : S → ∀ p : P, A p

/-- Equivalence between `DepBreak P Q A S j` and its product of fields. -/
@[expose] def DepBreak.equiv {n : ℕ} (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S}) :
    DepBreak P Q A S j ≃
      (S → ∀ p : P, Q p) × ({i : {i : Fin n // i ∉ S} // i ≠ j} → Punctured Q) ×
        (S → ∀ p : P, A p) where
  toFun r := (r.qOnS, r.puncOff, r.ansOnS)
  invFun | (q, p, a) => ⟨q, p, a⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDepBreak [Fintype P] [DecidableEq P] [∀ i, Fintype (Q i)]
    [∀ i, Fintype (A i)] {n : ℕ} (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S}) :
    Fintype (DepBreak P Q A S j) :=
  Fintype.ofEquiv _ (DepBreak.equiv S j).symm

/-- Unconditioned law of `(T, X)` with independent uniform punctured indices on `Sᶜ`. -/
private noncomputable def puncturedSampleLaw [Fintype P] [Nonempty P] [∀ i, Finite (Q i)] {n : ℕ}
    (G : KPlayerGame P Q A) (S : Finset (Fin n)) : PMF (PuncturedSample P Q S) :=
  (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} => Probability.PMF.uniformOfFintype P).bind
    fun d => (Probability.PMF.pi fun _ : Fin n => G.questions).map (d, ·)

/-- Conditioned law of `(T, X)` given `W_S`, with independent uniform punctured indices on `Sᶜ`. -/
noncomputable def puncturedCondLaw [Fintype P] [Nonempty P] [∀ i, Finite (Q i)] {n : ℕ}
    (G : KPlayerGame P Q A) (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    PMF (PuncturedSample P Q S) :=
  (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} => Probability.PMF.uniformOfFintype P).bind
    fun d => ((Probability.PMF.pi fun _ : Fin n => G.questions).filter (G.winEvent f S) hS).map
      (d, ·)

/-- Unfolding equation for `KPlayerGame.puncturedCondLaw`. -/
@[scoped grind =]
theorem puncturedCondLaw_eq [Fintype P] [Nonempty P] [∀ i, Finite (Q i)] {n : ℕ}
    (G : KPlayerGame P Q A) (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    G.puncturedCondLaw f S hS =
      (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} => Probability.PMF.uniformOfFintype P).bind
        fun d => ((Probability.PMF.pi fun _ : Fin n => G.questions).filter (G.winEvent f S) hS).map
          (d, ·) := by
  rw [puncturedCondLaw]

/-- Extract the revealed punctured view `(X_S, X_{Sᶜ}^{-T})` from a sample `ω`. -/
@[expose] def puncturedView {n : ℕ} (S : Finset (Fin n)) (ω : PuncturedSample P Q S) :
    PuncturedView P Q S :=
  ⟨fun s => ω.2 s.val, fun i => puncture (ω.1 i) (ω.2 i.val)⟩

/-- Extract the strategy answers `A_S` on coordinates `S`. -/
@[expose] def answersOn {n : ℕ} (S : Finset (Fin n))
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (q : Fin n → ∀ p : P, Q p) : S → ∀ p : P, A p :=
  fun s p => f p (fun r => q r p) s.val

/-- Extract the coordinate-`j` dependency-breaking variable `R_{-j}` from a sample `ω`. -/
@[expose] def depBreak {n : ℕ} {S : Finset (Fin n)} (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p))
    (j : {i : Fin n // i ∉ S}) (ω : PuncturedSample P Q S) : DepBreak P Q A S j :=
  ⟨fun s => ω.2 s.val, fun i => puncture (ω.1 i.val) (ω.2 i.val.val), answersOn S f ω.2⟩

/-! ### Holenstein Corollary 4.3 and DHVY17 Claim 11 -/

/-- Product factorization of `G.puncturedSampleLaw S` given `puncturedView S`. -/
private theorem puncturedSampleLaw_map_puncturedView_eq [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A) (S : Finset (Fin n)) :
    (G.puncturedSampleLaw S).map (fun ω => (puncturedView S ω, fun i : {i // i ∉ S} => ω.2 i.val)) =
      ((G.puncturedSampleLaw S).map (puncturedView S)).bind fun t =>
        (Probability.PMF.pi fun i => G.puncturedGiven (t.puncFree i)).map (t, ·) := by
  classical
  let pLaw := (Probability.PMF.uniformOfFintype P).bind fun t => G.questions.map (puncture t)
  have hfree : ((Probability.PMF.pi fun _ : {i // i ∉ S} =>
        Probability.PMF.uniformOfFintype P).bind fun d =>
      (Probability.PMF.pi fun _ : {i // i ∉ S} => G.questions).map
        fun u i => (puncture (d i) (u i), u i)) =
      (Probability.PMF.pi fun _ : {i // i ∉ S} => pLaw).bind fun pU =>
        (Probability.PMF.pi fun i => G.puncturedGiven (pU i)).map fun u i => (pU i, u i) := by
    refine (congrArg (PMF.bind _) (funext fun (d : {i // i ∉ S} → P) => (Probability.PMF.pi_map
        _ fun i q => (puncture (d i) q, q)).symm)).trans ((Probability.PMF.pi_bind _
      fun _ t => G.questions.map fun q => (puncture t q, q)).symm.trans ?_)
    simp_rw [← Probability.PMF.pi_map]
    rw [← Probability.PMF.pi_bind (fun _ => pLaw) fun _ r => (G.puncturedGiven r).map (r, ·)]
    exact congrArg Probability.PMF.pi (funext fun _ =>
      (congrArg _ (funext fun t => G.map_puncture_eq_bind t)).trans (PMF.bind_bind _ _ _).symm)
  have hpair : (G.puncturedSampleLaw S).map
        (fun ω => (puncturedView S ω, fun i : {i // i ∉ S} => ω.2 i.val)) =
      (Probability.PMF.pi fun _ : S => G.questions).bind fun qS =>
        (Probability.PMF.pi fun _ : {i // i ∉ S} => pLaw).bind fun pU =>
          (Probability.PMF.pi fun i => G.puncturedGiven (pU i)).map fun u => (⟨qS, pU⟩, u) := by
    have hsplit := Probability.PMF.pi_eq_bind_map_piEquivPiSubtypeProd_symm (· ∈ S)
      (fun _ : Fin n => G.questions)
    rw [show @Probability.PMF.pi {i : Fin n // i ∈ S} (Subtype.fintype (· ∈ S)) _ _
        (fun _ => G.questions) = Probability.PMF.pi (fun _ : S => G.questions) from
      congrArg (fun inst => @Probability.PMF.pi _ inst _ _ _) (Subsingleton.elim _ _)] at hsplit
    simp only [puncturedSampleLaw, hsplit, pmf_norm]
    pmf_swap with qS
    have hstep := congrArg (PMF.map fun ps : {i // i ∉ S} → Punctured Q × (∀ p, Q p) =>
        ((⟨qS, fun i => (ps i).1⟩ : PuncturedView P Q S), fun i => (ps i).2)) hfree
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hstep
    refine (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg PMF.pure ?_))).trans
      hstep
    exact Prod.ext (PuncturedView.ext (funext fun s => by
        simp [puncturedView, Equiv.piEquivPiSubtypeProd_symm_apply])
      (funext fun i => by simp [puncturedView, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]))
      (funext fun i => by simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.property])
  have hμ := congrArg (PMF.map Prod.fst) hpair
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def] at hμ
  rw [hpair, hμ]
  simp only [pmf_norm, PMF.bind_const]

/-- The winning event `W_S` has the same outer measure under `puncturedSampleLaw` as under the
product question law. -/
private theorem puncturedSampleLaw_toOuterMeasure_winEvent [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) :
    (G.puncturedSampleLaw S).toOuterMeasure {ω | ω.2 ∈ G.winEvent f S} =
      (Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure (G.winEvent f S) := by
  simp only [puncturedSampleLaw, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  change (∑' a, (Probability.PMF.pi fun _ => Probability.PMF.uniformOfFintype P) a *
    (Probability.PMF.pi fun _ => G.questions).toOuterMeasure (G.winEvent f S)) = _
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Conditioning `G.puncturedSampleLaw S` on `ω.2 ∈ G.winEvent f S` equals
`G.puncturedCondLaw f S hS`. -/
private theorem puncturedSampleLaw_filter_eq_puncturedCondLaw [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (hω : ∃ ω ∈ {ω : PuncturedSample P Q S | ω.2 ∈ G.winEvent f S},
      ω ∈ (G.puncturedSampleLaw S).support) :
    (G.puncturedSampleLaw S).filter {ω | ω.2 ∈ G.winEvent f S} hω =
      G.puncturedCondLaw f S hS := by
  ext ⟨d, q⟩
  rw [PMF.filter_apply, puncturedCondLaw_eq, Probability.PMF.bind_map_prodMk_apply,
    PMF.filter_apply, ← PMF.toOuterMeasure_apply, G.puncturedSampleLaw_toOuterMeasure_winEvent f S,
    PMF.toOuterMeasure_apply]
  simp only [puncturedSampleLaw, Probability.PMF.bind_map_prodMk_apply, Set.indicator]
  by_cases hq : q ∈ G.winEvent f S <;> simp [hq, mul_assoc]

/-- **Holenstein Corollary 4.3 for punctured multiplayer coordinates**
(first half of [DinurHarshaVenkatYuen2017, Section 2.3, Lemma 12, pp. 11-12]). -/
theorem sum_dist_puncturedCondLaw_le [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    ∑ j : {i : Fin n // i ∉ S}, dist
        ((G.puncturedCondLaw f S hS).map fun ω =>
          ((puncturedView S ω, answersOn S f ω.2), ω.2 j.val))
        (((G.puncturedCondLaw f S hS).map fun ω => (puncturedView S ω, answersOn S f ω.2)).bind
          fun ⟨v, aS⟩ => (G.puncturedGiven (v.puncFree j)).map ((v, aS), ·)) ≤
      Real.sqrt (#Sᶜ * (#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
        Real.log (1 / G.winProbOn f S)) / 2) := by
  let combine (t : PuncturedView P Q S) (u : {i : Fin n // i ∉ S} → ∀ p : P, Q p) :=
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => ∀ p : P, Q p).symm (t.qOnS, u)
  have hcomb (ω : PuncturedSample P Q S) : combine (puncturedView S ω) (fun i => ω.2 i.val) = ω.2 :=
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => ∀ p : P, Q p).symm_apply_apply ω.2
  let μ := (G.puncturedSampleLaw S).map (puncturedView S)
  let J (t : PuncturedView P Q S) :=
    (Probability.PMF.pi fun i => G.puncturedGiven (t.puncFree i)).map
      fun u => (u, answersOn S f (combine t u))
  let F (ω : PuncturedSample P Q S) :=
    ((puncturedView S ω, answersOn S f ω.2), fun i : {i // i ∉ S} => ω.2 i.val)
  have hside : (G.puncturedSampleLaw S).map F = Probability.PMF.sideJoint μ J := by
    rw [show F = (fun tu : PuncturedView P Q S × _ =>
          ((tu.1, answersOn S f (combine tu.1 tu.2)), tu.2)) ∘
          fun ω => (puncturedView S ω, fun i => ω.2 i.val) from
        funext fun ω => by simp only [Function.comp_apply, F, hcomb],
      ← PMF.map_comp, G.puncturedSampleLaw_map_puncturedView_eq S, PMF.map_bind]
    simp only [μ, Probability.PMF.sideJoint, J, PMF.map_comp, Function.comp_def]
  let W : Set ((PuncturedView P Q S × (S → ∀ p : P, A p)) × ({i // i ∉ S} → ∀ p : P, Q p)) :=
    (fun z => combine z.1.1 z.2) ⁻¹' G.winEvent f S
  have hFW : F ⁻¹' W = {ω : PuncturedSample P Q S | ω.2 ∈ G.winEvent f S} :=
    Set.ext fun ω => by simp only [F, W, Set.mem_preimage, Set.mem_ofPred_eq, hcomb]
  have hω : ∃ ω ∈ {ω : PuncturedSample P Q S | ω.2 ∈ G.winEvent f S},
      ω ∈ (G.puncturedSampleLaw S).support :=
    let ⟨q, hqW, hqS⟩ := hS
    let ⟨d₀, hd₀⟩ := (Probability.PMF.pi fun _ : {i // i ∉ S} =>
      Probability.PMF.uniformOfFintype P).support_nonempty
    ⟨(d₀, q), hqW, by
      rw [puncturedSampleLaw, PMF.mem_support_iff, Probability.PMF.bind_map_prodMk_apply]
      exact mul_ne_zero ((PMF.mem_support_iff _ _).mp hd₀) ((PMF.mem_support_iff _ _).mp hqS)⟩
  have hW : ∃ x ∈ W, x ∈ (Probability.PMF.sideJoint μ J).support :=
    let ⟨ω, hωW, hωS⟩ := hω
    ⟨F ω, (Set.ext_iff.mp hFW ω).mpr hωW, hside ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hωS, rfl⟩⟩
  have hcor := Probability.PMF.sum_dist_filter_sideJoint_le μ
    (fun i t => G.puncturedGiven (t.puncFree i)) J
    (fun _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) W hW
  have hfil : (Probability.PMF.sideJoint μ J).filter W hW = (G.puncturedCondLaw f S hS).map F := by
    rw [← G.puncturedSampleLaw_filter_eq_puncturedCondLaw f S hS hω]
    simp only [← hside]
    rw [Probability.PMF.filter_map _ _ _ _ (hFW ▸ hω)]
    simp only [hFW]
  rw [hfil, show ((Probability.PMF.sideJoint μ J).toOuterMeasure W).toReal = G.winProbOn f S by
      rw [← hside, PMF.toOuterMeasure_map_apply, hFW,
        G.puncturedSampleLaw_toOuterMeasure_winEvent f S, winProbOn_eq],
    show Fintype.card {i : Fin n // i ∉ S} = #Sᶜ by
      simp only [← Finset.mem_compl, Fintype.card_coe]] at hcor
  simp only [PMF.map_comp, Function.comp_def, F] at hcor
  refine hcor.trans (Real.sqrt_le_sqrt (le_of_eq ?_))
  have hVpos : (0 : ℝ) < Fintype.card (S → ∀ p : P, A p) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨answersOn S f hS.choose⟩)
  have hp : 0 < G.winProbOn f S := (Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hS
  rw [Real.log_div hVpos.ne' hp.ne', Fintype.card_fun, Fintype.card_coe, Nat.cast_pow,
    Real.log_pow, one_div, Real.log_inv]
  ring

/-- Player `p`'s transcript `qp` agrees with `(xp, r)` in Claim 11. -/
private def PlayerAgrees {n : ℕ} (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p))
    (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S}) (p : P) (xp : Q p) (r : DepBreak P Q A S j)
    (qp : Fin n → Q p) : Prop :=
  qp j.val = xp ∧ (∀ s : S, qp s.val = r.qOnS s p) ∧ (∀ s : S, f p qp s.val = r.ansOnS s p) ∧
    ∀ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, ∀ h : p ≠ (r.puncOff i).1,
      qp i.val.val = (r.puncOff i).2 ⟨p, h⟩

/-- Player `p`'s local factorization weight in Claim 11 given their coordinate-`j` question `xp`,
the dependency-breaking variable `r`, and their full `n`-coordinate transcript `qp`. -/
private noncomputable def playerFactor {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S})
    (p : P) (xp : Q p) (r : DepBreak P Q A S j) (qp : Fin n → Q p) : ℝ≥0∞ :=
  open scoped Classical in
  if PlayerAgrees f S j p xp r qp then
    ∏ i : {i : {i : Fin n // i ∉ S} // i ≠ j},
      if h : p = (r.puncOff i).1 then
        G.questions (fun p' => if h' : p' = (r.puncOff i).1 then h' ▸ (h ▸ qp i.val.val)
          else (r.puncOff i).2 ⟨p', h'⟩)
      else 1
  else 0

/-- Sum of uniform puncture probabilities over `d : Sᶜ → P` matching `target` on `Sᶜ \ {j}`. -/
private theorem sum_uniform_puncture_match [Fintype P] [Nonempty P] {n : ℕ}
    (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S})
    (target : {i : {i : Fin n // i ∉ S} // i ≠ j} → P) :
    open scoped Classical in
    ∑ d : {i : Fin n // i ∉ S} → P,
        (if ∀ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, d i.val = target i then
          (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} =>
            Probability.PMF.uniformOfFintype P) d else 0) =
      (Fintype.card P : ℝ≥0∞)⁻¹ ^ (#Sᶜ - 1) := by
  classical
  let d0 (t : P) : {i : Fin n // i ∉ S} → P := fun i => if h : i = j then t else target ⟨i, h⟩
  have hcard : Fintype.card {i : {i : Fin n // i ∉ S} // i ≠ j} = #Sᶜ - 1 := by
    rw [Fintype.card_subtype_compl (fun i : {i : Fin n // i ∉ S} => i = j),
      Fintype.card_subtype_eq j]
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hconst (d : {i : Fin n // i ∉ S} → P) :
      (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} =>
        Probability.PMF.uniformOfFintype P) d =
      (Fintype.card P : ℝ≥0∞)⁻¹ * (Fintype.card P : ℝ≥0∞)⁻¹ ^ (#Sᶜ - 1) := by
    rw [Probability.PMF.pi_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    simp [Probability.PMF.uniformOfFintype_apply, hcard]
  have hfc : (Finset.univ.filter fun d : {i : Fin n // i ∉ S} → P =>
      ∀ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, d i.val = target i).card = Fintype.card P :=
    Finset.card_bij (fun d _ => d j) (fun _ _ => Finset.mem_univ _)
      (fun d₁ h₁ d₂ h₂ h => funext fun i => by
        by_cases hij : i = j
        · exact hij ▸ h
        · rw [(Finset.mem_filter.mp h₁).2 ⟨i, hij⟩, (Finset.mem_filter.mp h₂).2 ⟨i, hij⟩])
      (fun t _ => ⟨d0 t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => by
        simp [d0, hi]⟩, by simp [d0]⟩)
  rw [← Finset.sum_filter, Finset.sum_congr rfl fun d _ => hconst d, Finset.sum_const, nsmul_eq_mul,
    hfc, ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

/-- Product of `playerFactor` over all players collapses to the `Sᶜ \ {j}` question mass under
transcript agreement. -/
private theorem prod_playerFactor_of_agrees [Fintype P] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) (j : {i : Fin n // i ∉ S})
    (x : ∀ p : P, Q p) (r : DepBreak P Q A S j) (qt : ∀ p : P, Fin n → Q p)
    (hag : ∀ p, PlayerAgrees f S j p (x p) r (qt p)) :
    ∏ p : P, G.playerFactor f S j p (x p) r (qt p) =
      ∏ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, G.questions (fun p => qt p i.val.val) := by
  classical
  simp only [playerFactor, hag, ↓reduceIte]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_eq_single (r.puncOff i).1 (fun _ _ hp => dite_eq_right hp) (by simp),
    dite_eq_left rfl]
  refine congrArg G.questions (funext fun p => ?_)
  rcases eq_or_ne p (r.puncOff i).1 with rfl | hp
  · simp
  · simp [hp, (hag p).2.2.2 i hp]

/-- Evaluation of the conditioned transcript joint law as a sum over puncture choices `d`. -/
private theorem puncturedCondLaw_transcripts_eq_sum [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) (x : ∀ p : P, Q p) (r : DepBreak P Q A S j)
    (qt : ∀ p : P, Fin n → Q p) :
    ((G.puncturedCondLaw f S hS).map fun ω =>
        ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)) ((x, r), qt) =
      open scoped Classical in
      ∑ d : {i : Fin n // i ∉ S} → P,
        if ((fun s p => qt p s) j.val, depBreak f j (d, fun s p => qt p s)) = (x, r) then
          (Probability.PMF.pi fun _ : {i : Fin n // i ∉ S} =>
            Probability.PMF.uniformOfFintype P) d *
          ((Probability.PMF.pi fun _ : Fin n => G.questions).filter (G.winEvent f S) hS)
            (fun s p => qt p s)
        else 0 := by
  classical
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  let q : Fin n → ∀ p : P, Q p := fun s p => qt p s
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => (Finset.sum_eq_single q (fun q' _ hq' => ?_)
    (by simp)).trans ?_
  · refine ite_eq_right fun h => hq' (funext fun s => funext fun p => ?_)
    exact (congrFun (congrFun (congrArg Prod.snd h) p) s).symm
  · simp only [puncturedCondLaw_eq, Probability.PMF.bind_map_prodMk_apply]
    by_cases h : (q j.val, depBreak f j (d, q)) = (x, r)
    · have h' : ((x, r), qt) = ((q j.val, depBreak f j (d, q)), fun p s => q s p) :=
        Prod.ext h.symm rfl
      rw [ite_eq_left h', ite_eq_left h]
    · rw [ite_eq_right fun h' => h (congrArg Prod.fst h').symm, ite_eq_right h]

/-- When a transcript profile `qt` disagrees with `(x, r)`, both the conditioned transcript
probability and the product of `playerFactor` vanish. -/
private theorem puncturedCondLaw_transcripts_apply_of_not_agrees [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) (x : ∀ p : P, Q p) (r : DepBreak P Q A S j)
    (qt : ∀ p : P, Fin n → Q p) (hag : ¬ ∀ p, PlayerAgrees f S j p (x p) r (qt p)) :
    ((G.puncturedCondLaw f S hS).map fun ω =>
        ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)) ((x, r), qt) = 0 ∧
      ∏ p : P, G.playerFactor f S j p (x p) r (qt p) = 0 := by
  classical
  rw [G.puncturedCondLaw_transcripts_eq_sum f S hS j x r qt]
  refine ⟨Finset.sum_eq_zero fun d _ => ite_eq_right fun h => hag fun p =>
    ⟨congrFun (congrArg Prod.fst h) p,
      fun s => congrFun (congrFun (congrArg (fun z => z.2.qOnS) h) s) p,
      fun s => congrFun (congrFun (congrArg (fun z => z.2.ansOnS) h) s) p, fun i hp => by
        have hpi := congrFun (congrArg (fun z => z.2.puncOff) h) i
        revert hp hpi
        cases r.puncOff i with
        | mk t u =>
          intro hp hpi
          cases congrArg Sigma.fst hpi
          exact congrFun (eq_of_heq (Sigma.mk.inj hpi).2) ⟨p, hp⟩⟩, ?_⟩
  obtain ⟨p, hp⟩ := not_forall.mp hag
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [playerFactor, ite_eq_right hp])

/-- Pointwise factorization of the conditioned joint law `((X_j, R_{-j}), (X^p)_{p ∈ P})` across
players `p` (explicit weight identity behind
[DinurHarshaVenkatYuen2017, Section 2.3, Claim 11, p. 11]). -/
private theorem puncturedCondLaw_transcripts_apply [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) (x : ∀ p : P, Q p) (r : DepBreak P Q A S j)
    (qt : ∀ p : P, Fin n → Q p) :
    ((G.puncturedCondLaw f S hS).map fun ω =>
        ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)) ((x, r), qt) =
      (open scoped Classical in
        if ∀ s : S, G.accepts (r.qOnS s) (r.ansOnS s) then
          ((Fintype.card P : ℝ≥0∞)⁻¹ ^ (#Sᶜ - 1)) *
            ((Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure (G.winEvent f S))⁻¹ *
            G.questions x * ∏ s : S, G.questions (r.qOnS s)
        else 0) * ∏ p : P, G.playerFactor f S j p (x p) r (qt p) := by
  classical
  by_cases hag : ∀ p, PlayerAgrees f S j p (x p) r (qt p)
  · rw [G.puncturedCondLaw_transcripts_eq_sum f S hS j x r qt]
    let q : Fin n → ∀ p : P, Q p := fun s p => qt p s
    have hq_j : q j.val = x := funext fun p => (hag p).1
    have hq_S : (fun s : S => q s.val) = r.qOnS := funext fun s => funext fun p => (hag p).2.1 s
    have ha_S : answersOn S f q = r.ansOnS := funext fun s => funext fun p => (hag p).2.2.1 s
    have hd_iff (d : {i : Fin n // i ∉ S} → P) : (q j.val, depBreak f j (d, q)) = (x, r) ↔
        ∀ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, d i.val = (r.puncOff i).1 :=
      ⟨fun h i => congrArg Sigma.fst (congrFun (congrArg (fun z => z.2.puncOff) h) i), fun hd =>
        Prod.ext hq_j (DepBreak.ext hq_S (funext fun i => by
          change puncture (d i.val) (q i.val.val) = r.puncOff i
          cases hri : r.puncOff i with
          | mk t u =>
            cases show d i.val = t by simpa [hri] using hd i
            exact Sigma.ext rfl (heq_of_eq (funext fun ⟨p, hp⟩ => by
              have hpu := (hag p).2.2.2 i
              rw [hri] at hpu
              exact hpu hp))) ha_S)⟩
    have hite (d : {i : Fin n // i ∉ S} → P) (a b : ℝ≥0∞) :
        (if (q j.val, depBreak f j (d, q)) = (x, r) then a * b else 0) =
          (if ∀ i, d i.val = (r.puncOff i).1 then a else 0) * b := by
      simp only [hd_iff d, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl fun d _ => hite d _ _, ← Finset.sum_mul, sum_uniform_puncture_match]
    have hwin_iff : q ∈ G.winEvent f S ↔ ∀ s : S, G.accepts (r.qOnS s) (r.ansOnS s) := by
      simp only [winEvent, Set.mem_ofPred_eq, Subtype.forall, ← hq_S, ← ha_S]
      rfl
    have hpi : (Probability.PMF.pi fun _ : Fin n => G.questions) q =
        G.questions x * (∏ s : S, G.questions (r.qOnS s)) *
          ∏ i : {i : {i : Fin n // i ∉ S} // i ≠ j}, G.questions (q i.val.val) := by
      have hSprod : (@Finset.univ {i : Fin n // i ∈ S} (Subtype.fintype (· ∈ S))).prod
            (fun s => G.questions (q s.val)) = ∏ s : S, G.questions (r.qOnS s) :=
        Finset.prod_congr (Finset.ext fun _ => by simp) fun s _ =>
          congrArg G.questions (congrFun hq_S s)
      rw [Probability.PMF.pi_apply, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ S),
        Fintype.prod_eq_mul_prod_subtype_ne (fun i : {i : Fin n // i ∉ S} => G.questions (q i.val))
          j, hq_j, hSprod]
      ring
    rw [G.prod_playerFactor_of_agrees f S j x r qt hag, PMF.filter_apply,
      ← PMF.toOuterMeasure_apply]
    by_cases hwin : ∀ s : S, G.accepts (r.qOnS s) (r.ansOnS s)
    · rw [Set.indicator_of_mem (hwin_iff.mpr hwin), hpi, ite_eq_left hwin]
      ring
    · rw [Set.indicator_of_notMem (fun h => hwin (hwin_iff.mp h)), ite_eq_right hwin]
      simp
  · obtain ⟨hL, hR⟩ := G.puncturedCondLaw_transcripts_apply_of_not_agrees f S hS j x r qt hag
    rw [hL, hR, mul_zero]

/-- **Exact conditional-independence factorization**
([DinurHarshaVenkatYuen2017, Section 2.3, Claim 11, p. 11]): given `(X_j, R_{-j})` under `W_S`,
the `|P|` players' full `n`-coordinate question transcripts are mutually independent, with each
player `p`'s transcript depending only on `(X_j p, R_{-j})`. -/
theorem exists_local_factorization_puncturedCondLaw [Fintype P] [Nonempty P]
    [∀ i, Finite (Q i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) :
    ∃ localSample : ∀ p : P, Q p → DepBreak P Q A S j → PMF (Fin n → Q p),
      ∀ (x : ∀ p : P, Q p) (r : DepBreak P Q A S j),
        (x, r) ∈ ((G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)).support →
          Probability.PMF.conditionalSnd
            ((G.puncturedCondLaw f S hS).map fun ω =>
              ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)) (x, r) =
            Probability.PMF.pi fun p => localSample p (x p) r := by
  classical
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  let J := (G.puncturedCondLaw f S hS).map fun ω =>
    ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)
  let pw := (Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure (G.winEvent f S)
  let c (xr : (∀ p : P, Q p) × DepBreak P Q A S j) : ℝ≥0∞ :=
    if ∀ s : S, G.accepts (xr.2.qOnS s) (xr.2.ansOnS s) then
      ((Fintype.card P : ℝ≥0∞)⁻¹ ^ (#Sᶜ - 1)) * pw⁻¹ * G.questions xr.1 *
        ∏ s : S, G.questions (xr.2.qOnS s)
    else 0
  have ⟨q₀, _⟩ := hS
  let Z (p : P) (xp : Q p) (r : DepBreak P Q A S j) : ℝ≥0∞ :=
    ∑ qp : Fin n → Q p, G.playerFactor f S j p xp r qp
  have hZ_ne_top (p xp r) : Z p xp r ≠ ∞ := ENNReal.sum_ne_top.mpr fun qp _ => by
    simp only [playerFactor]
    split_ifs
    · exact ENNReal.prod_ne_top fun i _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.one_ne_top
    · exact ENNReal.zero_ne_top
  let localSample (p : P) (xp : Q p) (r : DepBreak P Q A S j) : PMF (Fin n → Q p) :=
    if hZ : Z p xp r = 0 then PMF.pure (fun s => q₀ s p)
    else PMF.ofFintype (fun qp => G.playerFactor f S j p xp r qp / Z p xp r) (by
      rw [← ENNReal.sum_div, ENNReal.div_self hZ (hZ_ne_top p xp r)])
  refine ⟨localSample, fun x r hxr => ?_⟩
  have hfst : J.map Prod.fst =
      (G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω) := by
    simp only [J, PMF.map_comp, Function.comp_def]
  have hmarg : (J.map Prod.fst) (x, r) = c (x, r) * ∏ p : P, Z p (x p) r := by
    rw [Probability.PMF.map_fst_apply, tsum_fintype]
    dsimp only [J, Z]
    simp_rw [G.puncturedCondLaw_transcripts_apply f S hS j x r]
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
  have hmarg0 : (J.map Prod.fst) (x, r) ≠ 0 := by rwa [hfst]
  have hc0 : c (x, r) ≠ 0 := fun h => hmarg0 (by rw [hmarg, h, zero_mul])
  have hc_top : c (x, r) ≠ ∞ := by
    have ⟨q, hqW, hqS⟩ := hS
    have hpw0 : pw ≠ 0 := (PMF.toOuterMeasure_apply_eq_zero_iff _ _).not.mpr
      (Set.not_disjoint_iff.mpr ⟨q, hqS, hqW⟩)
    simp only [c]
    split_ifs
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
        (ENNReal.inv_ne_top.mpr hpw0)) (PMF.apply_ne_top _ _))
        (ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _)
    · exact ENNReal.zero_ne_top
  have hZ0 (p : P) : Z p (x p) r ≠ 0 := fun h =>
    hmarg0 (by rw [hmarg, Finset.prod_eq_zero (Finset.mem_univ p) h, mul_zero])
  ext qt
  rw [Probability.PMF.conditionalSnd_apply J (x, r) (hfst.symm ▸ hxr) qt,
    G.puncturedCondLaw_transcripts_apply f S hS j x r qt, hmarg,
    ENNReal.mul_div_mul_left _ _ hc0 hc_top, Probability.PMF.pi_apply]
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.prod_inv_distrib fun p _ _ _ _ => Or.inl (hZ0 p), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by
    simp only [localSample, dite_eq_right (hZ0 p), PMF.ofFintype_apply, div_eq_mul_inv]

/-! ### Single-step coordinate average bound (DHVY17 Section 2.5) -/

/-- Marginalizing `G.puncturedCondLaw f S hS` onto the questions recovers the filtered product
question law. -/
private theorem map_snd_puncturedCondLaw [Fintype P] [Nonempty P] [∀ i, Finite (Q i)] {n : ℕ}
    (G : KPlayerGame P Q A) (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    (G.puncturedCondLaw f S hS).map Prod.snd =
      (Probability.PMF.pi fun _ : Fin n => G.questions).filter (G.winEvent f S) hS := by
  simp only [puncturedCondLaw_eq, pmf_norm, PMF.bind_const]
  exact PMF.map_id _

/-- Per-coordinate conditional winning probability bound from Claim 11 and Lemma 13. -/
private theorem winProbOn_insert_div_le_of_edgeDist [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam ≤ G.connectionSpectralGap)
    (j : {i : Fin n // i ∉ S}) :
    let Qj := (G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)
    G.winProbOn f (insert j.val S) / G.winProbOn f S ≤
      G.value + Real.sqrt (2 * (∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (Probability.PMF.conditionalSnd Qj x) (Probability.PMF.conditionalSnd Qj y)) / lam) +
      dist (Qj.map Prod.fst) G.questions := by
  intro Qj
  let K := Probability.PMF.conditionalSnd Qj
  obtain ⟨localSample, hloc⟩ := G.exists_local_factorization_puncturedCondLaw f S hS j
  obtain ⟨Ptilde, hPt⟩ := G.connectionChain.exists_global_dist_le_sqrt_two_mul_div_spectralGap
    G.questions K hlam_pos (G.connectionSpectralGap_eq ▸ hlam)
  let strat p xp r := (localSample p xp r).map fun qp => f p qp j.val
  let sim := G.questions.bind fun x =>
    (Ptilde.bind fun r => Probability.PMF.pi fun p => strat p (x p) r).map (x, ·)
  let real := (G.puncturedCondLaw f S hS).map fun ω =>
    (ω.2 j.val, fun p => f p (fun s => ω.2 s p) j.val)
  have hreal_val : (real.toOuterMeasure {qa | G.accepts qa.1 qa.2}).toReal =
      G.winProbOn f (insert j.val S) / G.winProbOn f S := by
    rw [show real = ((G.puncturedCondLaw f S hS).map Prod.snd).map
        fun q => (q j.val, fun p => f p (fun s => q s p) j.val) by simp only [real, pmf_norm],
      G.map_snd_puncturedCondLaw f S hS, PMF.toOuterMeasure_map_apply, winProbOn_eq, winProbOn_eq,
      eq_div_iff ((Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hS).ne',
      ← ENNReal.toReal_mul, Probability.PMF.toOuterMeasure_filter_mul_eq_inter]
    exact congrArg (fun E => ((Probability.PMF.pi fun _ : Fin n => G.questions).toOuterMeasure
      E).toReal) (Set.ext fun q => by simp [winEvent, Finset.mem_insert, and_comm])
  have hreal_eq : real = Qj.bind fun xr =>
      (Probability.PMF.pi fun p => strat p (xr.1 p) xr.2).map (xr.1, ·) := by
    let J := (G.puncturedCondLaw f S hS).map fun ω =>
      ((ω.2 j.val, depBreak f j ω), fun p s => ω.2 s p)
    rw [show real = J.map fun z => (z.1.1, fun p => f p (z.2 p) j.val) by
        simp only [real, J, pmf_norm], ← Probability.PMF.bind_conditionalSnd J,
      show J.map Prod.fst = Qj by simp only [J, Qj, pmf_norm], PMF.map_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun xr hxr => ?_
    rw [PMF.map_comp, hloc xr.1 xr.2 hxr, Probability.PMF.pi_map]
    simp only [pmf_norm]
  have hdist : dist real sim ≤ dist (Qj.map Prod.fst) G.questions + Real.sqrt (2 *
      (∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal * dist (K x) (K y)) /
        lam) :=
    (show dist real sim ≤ dist Qj (G.questions.bind fun x => Ptilde.map (x, ·)) by
      rw [hreal_eq, show sim = (G.questions.bind fun x => Ptilde.map (x, ·)).bind fun xr =>
          (Probability.PMF.pi fun p => strat p (xr.1 p) xr.2).map (xr.1, ·) by
        simp only [sim, pmf_norm]]
      exact Probability.PMF.dist_bind_le _ _ _).trans <|
    (dist_triangle _ (G.questions.bind fun x => (K x).map (x, ·)) _).trans <|
    add_le_add (by
      conv_lhs => rw [← Probability.PMF.bind_conditionalSnd Qj]
      exact Probability.PMF.dist_bind_le _ _ _)
      ((Probability.PMF.dist_bind_pair G.questions K fun _ => Ptilde).le.trans hPt)
  linarith [(abs_le.mp (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist real sim
      {qa | G.accepts qa.1 qa.2})).2,
    show (sim.toOuterMeasure {qa | G.accepts qa.1 qa.2}).toReal ≤ G.value by
      simpa only [answersWinProb_eq, sim] using G.winProb_mixed_le_value Ptilde strat]

/-- Redrawing a single free coordinate's punctured player index uniformly leaves
`G.puncturedCondLaw f S hS` invariant. -/
private theorem bind_update_puncturedCondLaw [Fintype P] [Nonempty P] [∀ i, Finite (Q i)]
    {n : ℕ} (G : KPlayerGame P Q A) (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p))
    (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) :
    (Probability.PMF.uniformOfFintype P).bind (fun t =>
      (G.puncturedCondLaw f S hS).map fun ω => (Function.update ω.1 j t, ω.2)) =
      G.puncturedCondLaw f S hS := by
  simp only [puncturedCondLaw_eq, pmf_norm]
  exact (Probability.PMF.bind_pi_function_update
    (fun _ : {i : Fin n // i ∉ S} => Probability.PMF.uniformOfFintype P) j
    (Probability.PMF.uniformOfFintype P)
    (fun d => ((Probability.PMF.pi fun _ : Fin n => G.questions).filter (G.winEvent f S) hS).map
      (d, ·))).trans (by rw [Function.update_eq_self])

/-- Identifying the uniform punctured resampling distance of `(X_j, R_{-j})` with the punctured
resampling distance of `((Ω, A_S), X_j)`. -/
private theorem avg_punctured_dist_eq_puncturedCondLaw [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n))
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    (j : {i : Fin n // i ∉ S}) :
    let Qj := (G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)
    let U := Probability.PMF.uniformOfFintype P
    dist (U.bind fun t => Qj.map fun xr => ((puncture t xr.1, xr.2), xr.1))
        ((U.bind fun t => Qj.map fun xr => (puncture t xr.1, xr.2)).bind
          fun sr => (G.puncturedGiven sr.1).map (sr, ·)) =
      dist ((G.puncturedCondLaw f S hS).map fun ω =>
            ((puncturedView S ω, answersOn S f ω.2), ω.2 j.val))
        (((G.puncturedCondLaw f S hS).map fun ω => (puncturedView S ω, answersOn S f ω.2)).bind
          fun ⟨v, aS⟩ => (G.puncturedGiven (v.puncFree j)).map ((v, aS), ·)) := by
  intro Qj U
  let embS (sr : Punctured Q × DepBreak P Q A S j) :
      PuncturedView P Q S × (S → ∀ p : P, A p) :=
    (⟨sr.2.qOnS, fun i => if h : i = j then sr.1 else sr.2.puncOff ⟨i, h⟩⟩, sr.2.ansOnS)
  let emb (z : (Punctured Q × DepBreak P Q A S j) × (∀ p : P, Q p)) := (embS z.1, z.2)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨u₁, r₁⟩, x₁⟩ ⟨⟨u₂, r₂⟩, x₂⟩ h
    dsimp only [emb, embS] at h
    have ⟨h1, hx⟩ := Prod.mk.inj h
    have ⟨hv, ha⟩ := Prod.mk.inj h1
    have hp := congrArg PuncturedView.puncFree hv
    exact Prod.ext (Prod.ext (by simpa using congrFun hp j)
      (DepBreak.ext (congrArg PuncturedView.qOnS hv)
        (funext fun ⟨i, hi⟩ => by simpa [hi] using congrFun hp i) ha)) hx
  have hview (t : P) (ω : PuncturedSample P Q S) :
      embS (puncture t (ω.2 j.val), depBreak f j ω) =
        (puncturedView S (Function.update ω.1 j t, ω.2), answersOn S f ω.2) :=
    Prod.ext (PuncturedView.ext rfl (funext fun i => by
      rcases eq_or_ne i j with rfl | hi <;> simp [embS, puncturedView, depBreak, *])) rfl
  rw [← Probability.PMF.dist_map_of_injective _ _ hemb_inj]
  congr 1
  · conv_rhs => rw [← G.bind_update_puncturedCondLaw f S hS j]
    simp only [U, Qj, emb, pmf_norm, hview]
  · conv_rhs => rw [← G.bind_update_puncturedCondLaw f S hS j]
    simp only [U, Qj, emb, pmf_norm, hview]
    exact congrArg U.bind (funext fun _ => congrArg (G.puncturedCondLaw f S hS).bind
      (funext fun _ => by simp only [puncturedView, Function.update_self]))

/-- Raz-style marginal conditioning bound for the free-coordinate question marginals under `W_S`. -/
private theorem sum_dist_marginal_puncturedCondLaw_le [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) (hSc : Sᶜ.Nonempty)
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    ∑ j : {i : Fin n // i ∉ S}, dist
        (((G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)).map Prod.fst)
        G.questions ≤
      (#Sᶜ : ℝ) * Real.sqrt ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
        Real.log (1 / G.winProbOn f S)) / (#Sᶜ : ℝ) / 2) := by
  let m : ℝ := (#Sᶜ : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hSc.card_pos
  have : Nonempty (∀ p : P, A p) := ⟨fun p => f p (fun r => hS.choose r p) hSc.choose⟩
  have hlogA_nn : 0 ≤ Real.log (Fintype.card (∀ p : P, A p) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ∀ p : P, A p))
  have heq : (∑ j : {i : Fin n // i ∉ S}, dist (((G.puncturedCondLaw f S hS).map
        fun ω => (ω.2 j.val, depBreak f j ω)).map Prod.fst) G.questions) =
      ∑ i ∈ Sᶜ, dist (((Probability.PMF.pi fun _ : Fin n => G.questions).filter
        (G.winEvent f S) hS).map fun q => q i) G.questions := by
    rw [Finset.sum_subtype Sᶜ (fun _ => Finset.mem_compl)]
    exact Finset.sum_congr rfl fun j _ => congrArg (dist · G.questions) <| by
      rw [← G.map_snd_puncturedCondLaw f S hS]
      simp only [pmf_norm]
  rw [heq]
  refine (Real.le_sqrt_of_sq_le ((Probability.PMF.sq_sum_dist_map_filter_pi_le
    (fun _ : Fin n => G.questions) (G.winEvent f S) hS Sᶜ).trans (show _ ≤ m ^ 2 * ((#S *
      Real.log (Fintype.card (∀ p : P, A p) : ℝ) + Real.log (1 / G.winProbOn f S)) / m / 2) by
      rw [← winProbOn_eq, show m ^ 2 * ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
          Real.log (1 / G.winProbOn f S)) / m / 2) = m * (#S * Real.log
            (Fintype.card (∀ p : P, A p) : ℝ) + Real.log (1 / G.winProbOn f S)) / 2 by
          field_simp [hm_pos.ne']]
      nlinarith [mul_nonneg (Nat.cast_nonneg #S) hlogA_nn]))).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le])

/-- **Aggregated edge-TV smoothness across free coordinates**
([DinurHarshaVenkatYuen2017, Section 2.3, Lemma 12, pp. 11-12]): summing the `connectionChain`
edge statistical distance of `x ↦ conditionalSnd Qj x` over all free coordinates `j ∉ S` is
bounded by `6 * #Sᶜ * √(δ / 2)`. -/
theorem sum_edgeDist_puncturedCondLaw_le [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) (hSc : Sᶜ.Nonempty)
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support) :
    let Qj (j : {i : Fin n // i ∉ S}) :=
      (G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)
    ∑ j : {i : Fin n // i ∉ S}, ∑ x, ∑ y, (G.questions x).toReal * (G.connectionChain x y).toReal *
        dist (Probability.PMF.conditionalSnd (Qj j) x) (Probability.PMF.conditionalSnd (Qj j) y) ≤
      6 * (#Sᶜ : ℝ) * Real.sqrt ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
        Real.log (1 / G.winProbOn f S)) / (#Sᶜ : ℝ) / 2) := by
  intro Qj
  let m : ℝ := (#Sᶜ : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hSc.card_pos
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    (G.edgeDist_le_of_punctured_dist (Qj j)).trans_eq
      (congrArg (fun a => 2 * a + 4 * dist ((Qj j).map Prod.fst) G.questions)
        (G.avg_punctured_dist_eq_puncturedCondLaw f S hS j))
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : Real.sqrt (#Sᶜ * (#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
      Real.log (1 / G.winProbOn f S)) / 2) =
      m * Real.sqrt ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
        Real.log (1 / G.winProbOn f S)) / m / 2) := by
    rw [show (#Sᶜ : ℝ) * (#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
        Real.log (1 / G.winProbOn f S)) / 2 =
        m ^ 2 * ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
          Real.log (1 / G.winProbOn f S)) / m / 2) by
      dsimp only [m]
      field_simp [hm_pos.ne'], Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm_pos.le]
  linarith [G.sum_dist_puncturedCondLaw_le f S hS,
    G.sum_dist_marginal_puncturedCondLaw_le f S hSc hS]

/-- **Single-step average winning probability bound**
([DinurHarshaVenkatYuen2017, Section 2.5, pp. 13-14]): for any proper subset `S` with positive
winning probability under `f` and `0 < lam ≤ G.connectionSpectralGap`, the average conditional
winning probability over `i ∉ S` is at most `G.value + 3 * √(√δ) / √lam + √(δ / 2)`. -/
theorem avg_winProbOn_insert_div_le [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] {n : ℕ} (G : KPlayerGame P Q A)
    (f : ∀ p : P, (Fin n → Q p) → (Fin n → A p)) (S : Finset (Fin n)) (hSc : Sᶜ.Nonempty)
    (hS : ∃ q ∈ G.winEvent f S, q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam : lam ≤ G.connectionSpectralGap) :
    (#Sᶜ : ℝ)⁻¹ * ∑ i ∈ Sᶜ, G.winProbOn f (insert i S) / G.winProbOn f S ≤
      G.value +
        3 * Real.sqrt (Real.sqrt ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
          Real.log (1 / G.winProbOn f S)) / (#Sᶜ : ℝ))) / Real.sqrt lam +
        Real.sqrt ((#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
          Real.log (1 / G.winProbOn f S)) / (#Sᶜ : ℝ) / 2) := by
  let m : ℝ := (#Sᶜ : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hSc.card_pos
  have hcard : (Fintype.card {i : Fin n // i ∉ S} : ℝ) = m := by
    simp only [m, ← Finset.mem_compl, Fintype.card_coe]
  let δ : ℝ := (#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
    Real.log (1 / G.winProbOn f S)) / m
  have : Nonempty (∀ p : P, A p) := ⟨fun p => f p (fun r => hS.choose r p) hSc.choose⟩
  have hlogA_nn : 0 ≤ Real.log (Fintype.card (∀ p : P, A p) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ∀ p : P, A p))
  have hδ_nn : 0 ≤ δ := div_nonneg (add_nonneg (by positivity)
    (Real.log_nonneg ((one_le_div ((Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hS)).mpr
      (G.winProbOn_le_one f S)))) hm_pos.le
  let Qj (j : {i : Fin n // i ∉ S}) :=
    (G.puncturedCondLaw f S hS).map fun ω => (ω.2 j.val, depBreak f j ω)
  let Ej (j : {i : Fin n // i ∉ S}) : ℝ := ∑ x, ∑ y, (G.questions x).toReal *
    (G.connectionChain x y).toReal *
    dist (Probability.PMF.conditionalSnd (Qj j) x) (Probability.PMF.conditionalSnd (Qj j) y)
  have hmarg : ∑ j : {i : Fin n // i ∉ S}, dist ((Qj j).map Prod.fst) G.questions ≤
      m * Real.sqrt (δ / 2) := G.sum_dist_marginal_puncturedCondLaw_le f S hSc hS
  have hEj_sum : ∑ j : {i : Fin n // i ∉ S}, Ej j ≤ 6 * m * Real.sqrt (δ / 2) :=
    G.sum_edgeDist_puncturedCondLaw_le f S hSc hS
  have hcs_bound : ∑ j : {i : Fin n // i ∉ S}, Real.sqrt (2 * Ej j / lam) ≤
      m * (3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam) := by
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_sq (by positivity))
    have hEj_nn (j : {i : Fin n // i ∉ S}) : 0 ≤ 2 * Ej j / lam :=
      div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by positivity)) hlam_pos.le
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : {i : Fin n // i ∉ S} => Real.sqrt (2 * Ej j / lam))
    simp_rw [Finset.card_univ, hcard, Real.sq_sqrt (hEj_nn _), ← Finset.sum_div,
      ← Finset.mul_sum] at hcs
    have h12 : 12 * Real.sqrt (δ / 2) ≤ 9 * Real.sqrt δ := by
      nlinarith [Real.sq_sqrt (div_nonneg hδ_nn (by norm_num : (0 : ℝ) ≤ 2)), Real.sq_sqrt hδ_nn,
        Real.sqrt_nonneg (δ / 2), Real.sqrt_nonneg δ]
    calc (∑ j : {i : Fin n // i ∉ S}, Real.sqrt (2 * Ej j / lam)) ^ 2
        ≤ m * (2 * (6 * m * Real.sqrt (δ / 2)) / lam) := hcs.trans (by gcongr)
      _ = m ^ 2 * (12 * Real.sqrt (δ / 2) / lam) := by ring
      _ ≤ m ^ 2 * (9 * Real.sqrt δ / lam) := by gcongr
      _ = (m * (3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg δ),
            Real.sq_sqrt hlam_pos.le]
          ring
  have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    G.winProbOn_insert_div_le_of_edgeDist f S hS hlam_pos hlam j
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard] at hsum_all
  rw [Finset.sum_subtype Sᶜ (fun _ => Finset.mem_compl)]
  exact (mul_le_mul_of_nonneg_left (by linarith : ∑ j : {i : Fin n // i ∉ S},
      G.winProbOn f (insert j.val S) / G.winProbOn f S ≤
      m * (G.value + 3 * Real.sqrt (Real.sqrt δ) / Real.sqrt lam + Real.sqrt (δ / 2)))
    (by positivity)).trans_eq (inv_mul_cancel_left₀ hm_pos.ne' _)

/-! ### DHVY17 Theorem 6 and Corollary 7 -/

/-- When `ε ≤ 0`, the odd power `ε ^ 5 ≤ 0` makes the exponential bound at least `1`. -/
private theorem value_pow_le_exp_of_eps_nonpos [Finite P] [∀ i, Finite (Q i)]
    (G : KPlayerGame P Q A) {c ε a b : ℝ} (hc : 0 ≤ c) (hε : ε ≤ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-c * ε ^ 5 * a * (n : ℝ) / b) :=
  (G.pow n).value_le_one.trans (Real.one_le_exp (div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) (Odd.pow_nonpos (by decide : Odd 5) hε)) ha)
    (Nat.cast_nonneg n)) hb))

/-- **Dinur-Harsha-Venkat-Yuen exponential parallel repetition theorem for expanding multiplayer
games** ([DinurHarshaVenkatYuen2017, Theorem 6, p. 6], threshold-free for every `n : ℕ`). -/
theorem value_pow_le_exp_of_connectionSpectralGap [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) {ε lam : ℝ}
    (hval : G.value ≤ 1 - ε) (hlam_nn : 0 ≤ lam)
    (hlam : lam ≤ G.connectionSpectralGap) (n : ℕ) :
    (G.pow n).value ≤
      Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * lam ^ 2 * (n : ℝ) /
        max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ))) := by
  rcases hlam_nn.eq_or_lt with rfl | hlam_pos
  · simpa using (G.pow n).value_le_one
  have hlam1 : lam ≤ 1 := hlam.trans G.connectionSpectralGap_le_one
  let L : ℝ := max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ))
  refine (G.pow n).value_le (Real.exp_pos _).le fun f => ?_
  let step (m : ℕ) (x : ℝ) : ℝ :=
    x * (1 - ε + 3 * Real.sqrt (Real.sqrt (((m : ℝ) * L + Real.log (1 / x)) / ((n : ℝ) - m))) /
      Real.sqrt lam +
      Real.sqrt (((m : ℝ) * L + Real.log (1 / x)) / ((n : ℝ) - m) / 2))
  obtain ⟨p, hp0, hpn, hmem, hmono, hstep⟩ := ParallelRepetition.exists_antitone_chain
    (G.winProbOn f) step (fun _ _ h => G.winProbOn_anti f h) fun S hSn => by
      have hSc : Sᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, Fintype.card_fin]
        omega)
      rcases (G.winProbOn_nonneg f S).eq_or_lt with h0 | hpos
      · obtain ⟨j, hj⟩ := hSc
        refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
        simpa [step, ← h0] using (G.winProbOn_anti f (Finset.subset_insert j S)).trans_eq h0.symm
      · have hS : ∃ q ∈ G.winEvent f S,
            q ∈ (Probability.PMF.pi fun _ : Fin n => G.questions).support :=
          (Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
        have hδ_le : (#S * Real.log (Fintype.card (∀ p : P, A p) : ℝ) +
              Real.log (1 / G.winProbOn f S)) / (#Sᶜ : ℝ) ≤
            ((#S : ℝ) * L + Real.log (1 / G.winProbOn f S)) / ((n : ℝ) - #S) := by
          rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hSn.le]
          exact div_le_div_of_nonneg_right (add_le_add_left
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)) _)
            (sub_nonneg.mpr (Nat.cast_le.mpr hSn.le))
        have havg' : (#Sᶜ : ℝ)⁻¹ * ∑ i ∈ Sᶜ, G.winProbOn f (insert i S) / G.winProbOn f S ≤
            1 - ε + 3 * Real.sqrt (Real.sqrt (((#S : ℝ) * L + Real.log (1 / G.winProbOn f S)) /
              ((n : ℝ) - #S))) / Real.sqrt lam +
            Real.sqrt (((#S : ℝ) * L + Real.log (1 / G.winProbOn f S)) / ((n : ℝ) - #S) / 2) :=
          (G.avg_winProbOn_insert_div_le f S hSc hS hlam_pos hlam).trans
            (add_le_add (add_le_add hval (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hδ_le))
                (by norm_num)) (Real.sqrt_nonneg _)))
              (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hδ_le (by norm_num))))
        have hsum_le : ∑ i ∈ Sᶜ, G.winProbOn f (insert i S) / G.winProbOn f S ≤
            ∑ _i ∈ Sᶜ, (1 - ε + 3 * Real.sqrt (Real.sqrt (((#S : ℝ) * L +
              Real.log (1 / G.winProbOn f S)) / ((n : ℝ) - #S))) / Real.sqrt lam +
              Real.sqrt (((#S : ℝ) * L + Real.log (1 / G.winProbOn f S)) /
                ((n : ℝ) - #S) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hSc.card_pos)).mp havg'
        obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hSc hsum_le
        refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
        exact ((div_le_iff₀ hpos).mp hle).trans_eq (by
          dsimp only [step]
          ring)
  rw [← G.winProbOn_univ f, ← hpn]
  refine ParallelRepetition.le_exp_of_fourthRoot_step hlam_pos.le hlam1 (le_max_left _ _)
    (hp0.trans (G.winProbOn_empty f)) (fun m => ?_) hmono hstep
  obtain ⟨C, hC⟩ := hmem m
  exact hC ▸ G.winProbOn_nonneg f C

/-- When `G.questions.support` is a subsingleton and `G.value < 1`, the unique supported question
is unsatisfiable, so `(G.pow n).value ≤ exp (-c * n)` for every `c : ℝ` and `n : ℕ`. -/
private theorem value_pow_le_exp_of_subsingleton_support [Finite P] [∀ i, Finite (Q i)]
    (G : KPlayerGame P Q A) (hsub : G.questions.support.Subsingleton) (hval : G.value < 1)
    (c : ℝ) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-c * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨q₀, hq₀⟩ := G.questions.support_nonempty
  have hunsat : ∀ a : ∀ i : P, A i, ¬ G.accepts q₀ a := fun a hacc => by
    let f : ∀ i : P, Q i → A i := fun i _ => a i
    have hf1 : G.winProb f = 1 := (G.winProb_eq_one_iff f).mpr fun q hq => by
      rw [hsub hq hq₀]
      exact hacc
    linarith [G.winProb_le_value f]
  have hq1 : (G.questions q₀).toReal = 1 := by
    have ht := G.questions.tsum_coe
    rw [tsum_eq_single q₀ fun q hne =>
      (PMF.apply_eq_zero_iff _ _).mpr fun hq => hne (hsub hq hq₀)] at ht
    rw [ht, ENNReal.toReal_one]
  calc (G.pow n).value ≤ (1 - (G.questions q₀).toReal) ^ n :=
        G.value_pow_le_one_sub_pow_of_unsat hunsat n
    _ = 0 := by rw [hq1, sub_self, zero_pow hn.ne']
    _ ≤ Real.exp (-c * (n : ℝ)) := (Real.exp_pos _).le

/-- **Exponential parallel repetition for free multiplayer games**
([DinurHarshaVenkatYuen2017, Corollary 7(1), p. 7]). -/
theorem value_pow_le_exp_of_isFreeGame [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Finite (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) (hfree : G.IsFreeGame)
    {ε : ℝ} (hval : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤
      Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * (n : ℝ) /
        ((Fintype.card P : ℝ) ^ 2 * max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) := by
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  rcases G.questions.support.subsingleton_or_nontrivial with hsub | hnt
  · rcases le_or_gt ε 0 with hε | hε
    · exact (G.value_pow_le_exp_of_eps_nonpos (c := 1 / 80000) (a := 1)
        (b := (Fintype.card P : ℝ) ^ 2 * max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))
        (by norm_num) hε zero_le_one
        (mul_nonneg (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))) n).trans_eq
        (congrArg Real.exp (by ring))
    · exact (G.value_pow_le_exp_of_subsingleton_support hsub (by linarith)
        ((1 / 80000 : ℝ) * ε ^ 5 /
          ((Fintype.card P : ℝ) ^ 2 *
            max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) n).trans_eq
        (congrArg Real.exp (by ring))
  · have h := G.value_pow_le_exp_of_connectionSpectralGap hval (by positivity)
      (G.connectionSpectralGap_eq_one_div_card_of_isFreeGame hfree hnt).ge n
    exact h.trans_eq (congrArg Real.exp (by ring))

/-- **Exponential parallel repetition for `α`-anchored multiplayer games**
([DinurHarshaVenkatYuen2017, Corollary 7(2), p. 7]). For `α < 1` the proof uses the corrected
spectral-gap lower bound `α ^ |P| / (2 * |P|^2)`. At `α = 1` the question support is a singleton
and the gap is zero. The repetition inequality still holds by a separate argument. -/
theorem value_pow_le_exp_of_anchored [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Finite (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) {α : I}
    {ε : ℝ} (hval : (G.anchored α).value ≤ 1 - ε) (n : ℕ) :
    ((G.anchored α).pow n).value ≤
      Real.exp (-(1 / 320000 : ℝ) * ε ^ 5 * (α : ℝ) ^ (2 * Fintype.card P) * (n : ℝ) /
        ((Fintype.card P : ℝ) ^ 4 * max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) := by
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  rcases α.property.2.eq_or_lt with hα1 | hα1
  · by_cases hA : ∀ i : P, Nonempty (A i)
    · have h1 : (G.anchored α).value = 1 := by
        rw [G.value_anchored α, hα1, sub_self, zero_pow Fintype.card_ne_zero, zero_mul, sub_zero]
      exact (G.anchored α).value_pow_le_exp_of_eps_nonpos (c := 1 / 320000) (by norm_num)
        (by linarith) (pow_nonneg α.property.1 _)
        (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))) n
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hA
        exact ((G.anchored α).pow n).value_le (Real.exp_pos _).le fun f =>
          False.elim (hi₀ ⟨f i₀ (fun _ => none) ⟨0, hn⟩⟩)
  · have h := (G.anchored α).value_pow_le_exp_of_connectionSpectralGap hval
      (div_nonneg (pow_nonneg α.property.1 _) (by positivity))
      (G.pow_div_two_mul_sq_le_connectionSpectralGap_anchored hα1) n
    exact h.trans_eq (congrArg Real.exp (by
      rw [div_pow, ← pow_mul, mul_comm (Fintype.card P) 2]
      ring))

/-- **Base-game form of anchored multiplayer parallel repetition**: anchoring any finite game `G`
with `G.value ≤ 1 - ε` gives exponential decay for `ε > 0` and `0 < α < 1`. At either endpoint
the bound reduces to `1`. At `α = 1` every question is masked, so with nonempty answer alphabets
the repeated game has value `1` for every `n`. -/
theorem value_pow_anchored_le_exp [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Finite (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) {α : I}
    {ε : ℝ} (hval : G.value ≤ 1 - ε) (n : ℕ) :
    ((G.anchored α).pow n).value ≤
      Real.exp (-(1 / 320000 : ℝ) * ε ^ 5 * (1 - (α : ℝ)) ^ (5 * Fintype.card P) *
        (α : ℝ) ^ (2 * Fintype.card P) * (n : ℝ) /
        ((Fintype.card P : ℝ) ^ 4 * max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) := by
  have hε1 : ε ≤ 1 := by linarith [G.value_nonneg]
  have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr α.property.2
  have hpow0 : 0 ≤ (1 - (α : ℝ)) ^ Fintype.card P := pow_nonneg h1α _
  have hpow1 : (1 - (α : ℝ)) ^ Fintype.card P ≤ 1 := pow_le_one₀ h1α (by linarith [α.property.1])
  have hval_anc : (G.anchored α).value ≤ 1 - (1 - (α : ℝ)) ^ Fintype.card P * ε :=
    (G.anchored α).value_le (by nlinarith) fun f => by
      rw [G.winProb_anchored α f]
      have hf := (G.winProb_le_value fun i x => f i (some x)).trans hval
      nlinarith
  have h := G.value_pow_le_exp_of_anchored hval_anc n
  exact h.trans_eq (congrArg Real.exp (by
    rw [mul_pow, ← pow_mul, mul_comm (Fintype.card P) 5]
    ring))

/-- **Exponential parallel repetition for `(k - 1)`-connected games with off-diagonal positive
edge-weight lower bound `ρ`** ([DinurHarshaVenkatYuen2017, Corollary 7(3), p. 7], with
support-size scaling). -/
theorem value_pow_le_exp_of_isConnected [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Finite (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) (hconn : G.IsConnected)
    {ρ ε : ℝ} (hρ_nn : 0 ≤ ρ)
    (hρ : ∀ x y, x ≠ y → 0 < (G.questions x).toReal * (G.connectionChain x y).toReal →
      ρ ≤ (G.questions x).toReal * (G.connectionChain x y).toReal)
    (hval : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤
      Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * ρ ^ 2 * (n : ℝ) /
        ((G.questions.support.ncard : ℝ) ^ 2 *
          max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) := by
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  rcases G.questions.support.subsingleton_or_nontrivial with hsub | hnt
  · rcases le_or_gt ε 0 with hε | hε
    · exact G.value_pow_le_exp_of_eps_nonpos (c := 1 / 80000) (by norm_num) hε (sq_nonneg ρ)
        (mul_nonneg (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))) n
    · exact (G.value_pow_le_exp_of_subsingleton_support hsub (by linarith)
        ((1 / 80000 : ℝ) * ε ^ 5 * ρ ^ 2 /
          ((G.questions.support.ncard : ℝ) ^ 2 *
            max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) n).trans_eq
        (congrArg Real.exp (by ring))
  · have h := G.value_pow_le_exp_of_connectionSpectralGap hval
      (div_nonneg hρ_nn (Nat.cast_nonneg _))
      (div_support_ncard_le_connectionSpectralGap_of_isConnected hconn hnt hρ) n
    exact h.trans_eq (congrArg Real.exp (by ring))

/-- **Exponential parallel repetition for uniform-support `(k - 1)`-connected games**
([DinurHarshaVenkatYuen2017, Corollary 7(3), p. 7], with support-size scaling). -/
theorem value_pow_le_exp_of_isConnected_uniform [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ i, Finite (Q i)] [∀ i, Fintype (A i)] (G : KPlayerGame P Q A) (hconn : G.IsConnected)
    (hunif : ∀ x ∈ G.questions.support,
      (G.questions x).toReal = (G.questions.support.ncard : ℝ)⁻¹)
    {ε : ℝ} (hval : G.value ≤ 1 - ε) (n : ℕ) :
    (G.pow n).value ≤
      Real.exp (-(1 / 80000 : ℝ) * ε ^ 5 * (n : ℝ) /
        ((Fintype.card P : ℝ) ^ 2 * (G.questions.support.ncard : ℝ) ^ 6 *
          max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) := by
  have : ∀ i, Fintype (Q i) := fun i => Fintype.ofFinite (Q i)
  rcases G.questions.support.subsingleton_or_nontrivial with hsub | hnt
  · rcases le_or_gt ε 0 with hε | hε
    · exact (G.value_pow_le_exp_of_eps_nonpos (c := 1 / 80000) (a := 1)
        (b := (Fintype.card P : ℝ) ^ 2 * (G.questions.support.ncard : ℝ) ^ 6 *
          max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))
        (by norm_num) hε zero_le_one
        (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))) n).trans_eq
        (congrArg Real.exp (by ring))
    · exact (G.value_pow_le_exp_of_subsingleton_support hsub (by linarith)
        ((1 / 80000 : ℝ) * ε ^ 5 /
          ((Fintype.card P : ℝ) ^ 2 * (G.questions.support.ncard : ℝ) ^ 6 *
            max 1 (Real.log (Fintype.card (∀ i : P, A i) : ℝ)))) n).trans_eq
        (congrArg Real.exp (by ring))
  · have ⟨x₀, hx₀, _⟩ := hnt
    have hnc_pos : 0 < (G.questions.support.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, hx₀⟩)
    have hk_pos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h := G.value_pow_le_exp_of_connectionSpectralGap hval (by positivity)
      (inv_card_mul_support_ncard_cube_le_connectionSpectralGap_of_uniform hconn hnt hunif) n
    exact h.trans_eq (congrArg Real.exp (by field_simp [hk_pos.ne', hnc_pos.ne']))

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Non-vacuity witness: anchoring the disconnected 3-player GHZ game (`connectionSpectralGap = 0`,
`value = 3 / 4`) at `α = 1 / 2` yields unconditional exponential decay for every `n : ℕ`. -/
private example (n : ℕ) :
    let α : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((ghzGame.anchored α).pow n).value ≤
      Real.exp (-(1 / 320000 : ℝ) * (1 / 4 : ℝ) ^ 5 * (1 - (α : ℝ)) ^ (5 * Fintype.card (Fin 3)) *
        (α : ℝ) ^ (2 * Fintype.card (Fin 3)) * (n : ℝ) /
        ((Fintype.card (Fin 3) : ℝ) ^ 4 *
          max 1 (Real.log (Fintype.card (∀ _ : Fin 3, Bool) : ℝ)))) := by
  intro α
  exact ghzGame.value_pow_anchored_le_exp (α := α) (by norm_num [value_ghzGame]) n

/-- Full anchoring collapses the GHZ question support and removes all soundness amplification,
even though the original game has value `3 / 4`. -/
private example (n : ℕ) :
    (ghzGame.anchored 1).connectionSpectralGap = 0 ∧ ((ghzGame.anchored 1).pow n).value = 1 := by
  constructor
  · have hnone : ∀ q ∈ (ghzGame.anchored 1).questions.support, q = fun _ => none := by
      intro q hq
      rw [PMF.mem_support_iff, ghzGame.anchored_questions_apply, mul_ne_zero_iff,
        Finset.prod_ne_zero_iff] at hq
      funext i
      have h := hq.1 i (mem_univ i)
      cases hi : q i with
      | none => rfl
      | some a => simp [hi] at h
    rw [connectionSpectralGap_eq]
    apply (ghzGame.anchored 1).connectionChain.spectralGap_eq_zero_of_support_subsingleton
    intro x hx y hy
    exact (hnone x hx).trans (hnone y hy).symm
  · refine le_antisymm ((ghzGame.anchored 1).pow n).value_le_one ?_
    have hv : (ghzGame.anchored 1).value = 1 := by norm_num [ghzGame.value_anchored]
    simpa only [hv, one_pow] using (ghzGame.anchored 1).pow_value_le_value_pow n

/-- Boundary witness at `k = 1` player with singleton answer alphabet `Unit` (`log |A| = 0`,
exercising the `max 1 (log |A|)` floor) for free games at every `n : ℕ`. -/
private example (n : ℕ) :
    let G1 : KPlayerGame (Fin 1) (fun _ => Bool) (fun _ => Unit) :=
      { questions := (Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩).map fun b _ => b
        accepts := fun q _ => q 0 = true }
    (G1.pow n).value ≤
      Real.exp (-(1 / 80000 : ℝ) * (1 / 2 : ℝ) ^ 5 * (n : ℝ) /
        ((Fintype.card (Fin 1) : ℝ) ^ 2 *
          max 1 (Real.log (Fintype.card (∀ _ : Fin 1, Unit) : ℝ)))) := by
  intro G1
  have hinj : Function.Injective (fun (b : Bool) (_ : Fin 1) => b) := fun _ _ h => congrFun h 0
  have hfree : G1.IsFreeGame := (isFreeGame_iff_exists_pi G1).mpr
    ⟨fun _ => Probability.PMF.coin ⟨1 / 2, by norm_num, by norm_num⟩, by
      ext q
      rw [show q = fun _ => q 0 from funext fun i => by rw [Fin.eq_zero i],
        Probability.PMF.pi_apply, Fin.prod_univ_one]
      exact Probability.PMF.map_apply_of_injective _ hinj (q 0)⟩
  have hval : G1.value ≤ 1 - 1 / 2 := G1.value_le (by norm_num) fun f => by
    rw [G1.winProb_eq_sum]
    have hq (b : Bool) : (G1.questions (fun _ => b)).toReal = 1 / 2 := by
      rw [show G1.questions (fun _ => b) = _ from
        Probability.PMF.map_apply_of_injective _ hinj b, Probability.PMF.coin_apply_toReal]
      cases b <;> norm_num
    have hsum : (∑ q : Fin 1 → Bool,
        if G1.accepts q (fun i => f i (q i)) then (G1.questions q).toReal else 0) = 1 / 2 := by
      have hpt (q : Fin 1 → Bool) :
          (if G1.accepts q (fun i => f i (q i)) then (G1.questions q).toReal else 0) =
          if q = fun _ => true then 1 / 2 else 0 := by
        have hqe : q = fun _ => q 0 := funext fun i => by rw [Fin.eq_zero i]
        by_cases h : q 0 = true
        · rw [hqe, h, ite_eq_left (by simp [G1]), ite_eq_left rfl, hq true]
        · rw [ite_eq_right (by simpa [G1] using h), ite_eq_right fun h' => h (congrFun h' 0)]
      simp [hpt]
    linarith
  exact G1.value_pow_le_exp_of_isFreeGame hfree hval n

end BoundaryWitnesses

end Cslib.PCP.KPlayerGame
