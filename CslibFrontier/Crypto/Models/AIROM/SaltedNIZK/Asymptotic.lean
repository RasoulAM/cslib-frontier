/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZeroKnowledge
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Fiat-Shamir NIZK: Asymptotic `AI-ROM` Soundness and Zero Knowledge

Instantiating the concrete `AI-ROM` soundness and zero-knowledge bounds with polynomial-factor
presampling budgets (and splitting `S n = 0` via the zero-advice pure-ROM bounds so no lower
bound on `|Salt n|` is required) yields negligible soundness and zero-knowledge errors under sharp
`Filter.Eventually` hypotheses without spurious `(d : Nat)` inflation.

## Main results

* `Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkSound`: asymptotic `AI-ROM` soundness.
* `Cslib.Crypto.AIROM.SaltedNIZK.negligible_airom_nizkZk`: asymptotic `AI-ROM` adaptive
  zero knowledge.
-/

namespace Cslib.Crypto.AIROM.SaltedNIZK

open Cslib.Crypto.Protocols Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem rom_nizkSound_le_of_eq_zero {Wit Stmt Com Chal Resp Salt : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {sp : SigmaProtocol Wit Stmt Com Chal Resp} {L : Set Stmt} [DecidablePred (· ∈ L)]
    {bad : Stmt → Com → Chal} (hbad : UniqueBadChallenge sp L bad) {S T : ℕ}
    (A : AIROMAdversary (Salt × (Stmt × Com)) Chal S Salt (Stmt × Com × Resp))
    (hA : A.IsQueryBounded T) (hS : S = 0) :
    (Game.succProbability (nizkSoundGame sp L A) : ℝ) ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card Chal : ℝ) := by
  subst hS
  exact rom_nizkSound_le hbad A hA

private theorem rom_nizkZk_le_of_eq_zero {Wit Stmt Com Chal Resp Salt State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Stmt] [DecidableEq Stmt]
    [Fintype Com] [DecidableEq Com] [Fintype Chal] [Nonempty Chal]
    {S q T : ℕ} {δ : ℝ≥0}
    (sp : SigmaProtocol Wit Stmt Com Chal Resp)
    {sampleCommit : Wit → Stmt → ProbComp (Com × sp.State)}
    (hcommit : sp.CommitRealizedBy sampleCommit)
    {R : Wit → Stmt → Prop} (valid : Wit → Stmt → Bool) (hvalid : ∀ w x, valid w x = true → R w x)
    {simulate : Stmt → Chal → PMF (Com × Resp)} (hHVZK : sp.SpecialHVZK R simulate)
    (sim : Stmt → Chal → ProbComp (Com × Resp))
    (hsim : ∀ x c, ProbComp.eval (sim x c) = simulate x c)
    (hUnpred : sp.UnpredictableCommitments R δ)
    (A : NizkZkAdversary Salt Wit Stmt Com Chal Resp State S)
    (hA : A.IsQueryBounded T) (hS : S = 0) :
    (Game.advantage (nizkZkRealGame sp sampleCommit valid q A)
      (nizkZkSimGame valid sim q A) : ℝ) ≤
      ((q * ((q + 1) * T) + q.choose 2 : ℕ) : ℝ) * (δ : ℝ) := by
  subst hS
  exact rom_nizkZk_le sp hcommit valid hvalid hHVZK sim hsim hUnpred A hA

/-- **Asymptotic `AI-ROM` Adaptive Soundness of Salted Fiat-Shamir.** Assume eventually unique
bad challenges, `T` polynomially bounded, `Negligible (S n / |Salt n|)`, and
`Negligible (|Chal n|⁻¹)`. Then every eventually `T n`-query `(S n, T n)`-`AI-ROM` adaptive prover
family has negligible soundness error. -/
public theorem negligible_airom_nizkSound {Salt Wit Stmt Com Chal Resp : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Stmt n)] [∀ n, DecidableEq (Stmt n)] [∀ n, Fintype (Com n)]
    [∀ n, DecidableEq (Com n)] [∀ n, Fintype (Chal n)] [∀ n, Nonempty (Chal n)]
    (sp : ∀ n, SigmaProtocol (Wit n) (Stmt n) (Com n) (Chal n) (Resp n))
    (L : ∀ n, Set (Stmt n)) [∀ n, DecidablePred (· ∈ L n)] (bad : ∀ n, Stmt n → Com n → Chal n)
    (hbad : ∀ᶠ n in Filter.atTop, UniqueBadChallenge (sp n) (L n) (bad n)) {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hChal : Negligible (fun n => (Fintype.card (Chal n) : ℝ≥0)⁻¹))
    (A : ∀ n, AIROMAdversary (Salt n × (Stmt n × Com n)) (Chal n) (S n) (Salt n)
      (Stmt n × Com n × Resp n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (nizkSoundGame (sp n) (L n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 1)
  let polyC : ℕ → ℕ := fun n => 2 * (T n + 1)
  have hpolyS : PolynomiallyBounded polyS := by fun_prop
  have hpolyC : PolynomiallyBounded polyC := by fun_prop
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
        (polyC n : ℝ≥0) * (Fintype.card (Chal n) : ℝ≥0)⁻¹ + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hS.polynomiallyBounded_mul hpolyS).add (hChal.polynomiallyBounded_mul hpolyC)).add
      (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hbad, hA] with n hbadn hAn
  have hchal_term : 2 * (((T n + 1 : ℕ) : ℝ) / (Fintype.card (Chal n) : ℝ)) =
      (polyC n : ℝ) * (Fintype.card (Chal n) : ℝ)⁻¹ := by
    dsimp only [polyC]
    push_cast
    ring
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  by_cases hS0 : S n = 0
  · have hb := rom_nizkSound_le_of_eq_zero hbadn (A n) hAn hS0
    have h1 : (((T n + 1 : ℕ) : ℝ) / (Fintype.card (Chal n) : ℝ)) ≤
        (polyC n : ℝ) * (Fintype.card (Chal n) : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) / (Fintype.card (Chal n) : ℝ) := by positivity
      linarith
    have hrem1 : (0 : ℝ) ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      positivity
    have hrem2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
    linarith
  · have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS0
    let P : ℕ := (S n + (n + 1)) * (T n + 1)
    have hP : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have hb := airom_nizkSound_le hbadn (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    have hratio : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) / (P : ℝ) = 1 := by
      rw [div_eq_one_iff_eq hPpos.ne']
      simp only [P]
      push_cast
      ring
    rw [mul_assoc, mul_div_assoc, hratio, mul_one, Real.exp_log two_pos, Real.rpow_neg zero_le_two,
      Real.rpow_natCast] at hb
    have hP_le : 2 * (P : ℝ) ≤ (polyS n : ℝ) * (S n : ℝ) := by
      dsimp only [P, polyS]
      push_cast
      have hsum : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
      nlinarith [show (0 : ℝ) ≤ ((T n : ℝ) + 1) by positivity]
    have hPsplit : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
        (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      rw [← mul_div_assoc, mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    linarith

/-- **Asymptotic `AI-ROM` Adaptive Zero Knowledge of Salted Fiat-Shamir.** Assume eventually
realized commitment sampling, valid witness checking, `SpecialHVZK`, `delta n`-unpredictable
commitments with `Negligible delta`, polynomially bounded `q` and `T`,
`Negligible (S n / |Salt n|)`, and an adversary eventually making at most `T n` RO queries per
round. Then the distinguishing advantage between `nizkZkRealGame` and `nizkZkSimGame` is
negligible. -/
public theorem negligible_airom_nizkZk {Salt Wit Stmt Com Chal Resp State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (Stmt n)] [∀ n, DecidableEq (Stmt n)] [∀ n, Fintype (Com n)]
    [∀ n, DecidableEq (Com n)] [∀ n, Fintype (Chal n)] [∀ n, Nonempty (Chal n)]
    (sp : ∀ n, SigmaProtocol (Wit n) (Stmt n) (Com n) (Chal n) (Resp n))
    (sampleCommit : ∀ n, Wit n → Stmt n → ProbComp (Com n × (sp n).State))
    (hcommit : ∀ᶠ n in Filter.atTop, (sp n).CommitRealizedBy (sampleCommit n))
    (R : ∀ n, Wit n → Stmt n → Prop) (valid : ∀ n, Wit n → Stmt n → Bool)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ w x, valid n w x = true → R n w x)
    (simulate : ∀ n, Stmt n → Chal n → PMF (Com n × Resp n))
    (hHVZK : ∀ᶠ n in Filter.atTop, (sp n).SpecialHVZK (R n) (simulate n))
    (sim : ∀ n, Stmt n → Chal n → ProbComp (Com n × Resp n))
    (hsim : ∀ᶠ n in Filter.atTop, ∀ x c, ProbComp.eval (sim n x c) = simulate n x c)
    {δ : ℕ → ℝ≥0} (hUnpred : ∀ᶠ n in Filter.atTop, (sp n).UnpredictableCommitments (R n) (δ n))
    (hδ : Negligible δ) {S q T : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (A : ∀ n, NizkZkAdversary (Salt n) (Wit n) (Stmt n) (Com n) (Chal n) (Resp n) (State n)
      (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (nizkZkRealGame (sp n) (sampleCommit n) (valid n) (q n) (A n))
        (nizkZkSimGame (valid n) (sim n) (q n) (A n))) := by
  let T_exp : ℕ → ℕ := fun n => (q n + 1) * T n + q n + 1
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  have hT0 : ∀ n, 0 < T_exp n := fun n => by
    dsimp only [T_exp]
    omega
  let polyQ : ℕ → ℕ := fun n => q n * ((q n + 1) * T n) + q n * q n
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let ε : ℕ → ℕ → ℝ≥0 := fun _ n =>
    ((q n * ((q n + 1) * T n) + (q n).choose 2 : ℕ) : ℝ≥0) * δ n
  have hε : ∀ d, Negligible (ε d) := fun d => by
    refine negligible_of_eventually_le (hδ.polynomiallyBounded_mul hpolyQ) (.of_forall fun n => ?_)
    have hch : (q n).choose 2 ≤ q n * q n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left (q n) (Nat.sub_le (q n) 1))
    dsimp only [ε, polyQ]
    gcongr
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := ε) (c := 1)
    hT_exp hT0 hS hε ?_ ?_
  · intro _
    filter_upwards [hcommit, hvalid, hHVZK, hsim, hUnpred, hA] with
      n hcn hvn hzn hsn hun hAn hS0
    simpa only [ε, NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      rom_nizkZk_le_of_eq_zero (sp n) hcn (valid n) hvn hzn (sim n) hsn hun (A n) hAn hS0
  · intro d
    filter_upwards [hcommit, hvalid, hHVZK, hsim, hUnpred, hA] with
      n hcn hvn hzn hsn hun hAn _
    let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP : 1 ≤ P := Nat.succ_le_of_lt (by
      dsimp only [P, T_exp]
      positivity)
    have hb := airom_nizkZk_le (q := q n) (sp n) hcn (valid n) hvn hzn (sim n) hsn hun (A n) hAn
      hP (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    have hTe : (((q n + 1) * T n + q n : ℕ) : ℝ) ≤ (T_exp n : ℝ) := by
      exact_mod_cast Nat.le_succ ((q n + 1) * T n + q n)
    have hlog : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * T n + q n : ℕ) : ℝ) / (P : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) := by
      gcongr
    simpa only [ε, NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      hb.trans (by linarith)

end Cslib.Crypto.AIROM.SaltedNIZK
