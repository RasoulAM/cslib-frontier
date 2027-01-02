/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` and Pure-ROM Reduction Steps for Salted NAXOS-Style AKE

This module lifts the concrete `(S, T)`-`AI-ROM` and pure-ROM session-key bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security` to `Negligible` reduction steps via
`Cslib.Crypto.AIROM.negligible_of_airom_poly`, over the polynomial-factor bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)` with `slack := n + 1`.

**Scope disclosure:** These asymptotic theorems are intermediate reduction steps, not standalone
computational security theorems: their `hCDH` hypothesis directly bounds the salted `CDH` experiment
`saltedAKEExtractCDHExperiment` on the proof-built reduction `akeToCDH` for a computationally
unbounded `AIROMAdversary`, without an adversary efficiency class or reduction efficiency
certificate.

The positive sufficient hypotheses are: `T` polynomially bounded; `S n / (|Salt n| * q n ^ 4)`
negligible (only needed when `S n >= 1`); `A n` eventually `T n`-query bounded; and, for every `d`,
eventually every `P_d(n)`-bit-fixing oracle and advice string give `saltedAKEExtractCDHExperiment`
success at most `eps d n` with `eps d` negligible. For zero advice (`S = 0`), both the salt-size
hypothesis and `hg` (injectivity of `k |-> k smul g`) are dropped.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.negligible_airom_saltedAKE_of_cdh_le`: asymptotic `AI-ROM`
  reduction step.
* `Cslib.Crypto.AIROM.SaltedAKE.negligible_rom_saltedAKE_of_cdh_le`: asymptotic pure-ROM (`S = 0`)
  reduction step.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section Asymptotic

variable {Salt Pid G : ℕ → Type} {q kLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Pid n)] [∀ n, DecidableEq (Pid n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)]

/-- **Asymptotic `AI-ROM` Salted AKE Session-Key Reduction Step.** Intermediate reduction step (not
a standalone computational security theorem): `hCDH` directly bounds the salted `CDH` experiment
`saltedAKEExtractCDHExperiment` on the proof-built reduction `akeToCDH` against every
`P_d(n)`-bit-fixing oracle with `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`, for a
computationally unbounded `AIROMAdversary` with no efficiency class or reduction efficiency
certificate. Under polynomially bounded `T`, negligible `S n / (|Salt n| * q n ^ 4)`, eventual
`T n`-query bounds, and negligible `eps d`, the session-key advantage is negligible for every
reveal pattern `rev`. -/
public theorem negligible_airom_saltedAKE_of_cdh_le
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective (fun k : ZMod (q n) => k • g n))
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    (hSN : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 4))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n) (g n)
          rev (idA n) (idB n) (T n) ((A n).online σ))) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_airom_poly
    (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (q n : ℝ≥0) ^ 4)
    (ε := fun d n => (T n : ℝ≥0) * ε d n) (c := 1)
    (by fun_prop) (fun n => Nat.succ_pos (T n)) hSN
    (fun d => (hε d).polynomiallyBounded_mul hT) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hCDH d] with n hAn hCn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) s)
        (hAn' : An.IsQueryBounded (T n))
        (hH : ∀ (O : BitFixingOracle (SaltedAKEDomain (Salt n) (Pid n) (G n))
            (BitString (kLen n)) ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1)))
          (σ : BitString s),
          Game.succProbability (evalAgainstOracle O.toPMF (saltedAKEExtractCDHExperiment (q n)
            (g n) rev (idA n) (idB n) (T n) (An.online σ))) ≤ ε d n) :
        (Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) An)
          (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) An) : ℝ) ≤
          ((1 : ℝ≥0) : ℝ) * (((T n : ℝ≥0) * ε d n : ℝ≥0) : ℝ) := by
      subst hs
      rw [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast]
      refine (rom_saltedAKE_le (g n) rev (idA n) (idB n) An hAn').trans
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, fun _ _ => false⟩ fun _ => false)
      simpa only [BitFixingOracle.toPMF_empty_eq_uniformOracle] using hh
    exact hstep hS0 (A n) hAn hCn
  · filter_upwards [hA, hCDH d] with n hAn hCn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast] using
      airom_saltedAKE_le_of_cdh_le (g n) (hg n) rev (idA n) (idB n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hCn O σ)

/-- **Asymptotic Pure-ROM (`S = 0`) Salted AKE Session-Key Reduction Step.** Intermediate reduction
step (not a standalone computational security theorem): `hCDH` directly bounds the salted `CDH`
experiment `saltedAKEExtractCDHExperiment` on the proof-built reduction `akeToCDH` against a
uniform random oracle, for a computationally unbounded adversary with no efficiency class or
reduction efficiency certificate. Requires no salt-size hypothesis and no `hg` injectivity
hypothesis. -/
public theorem negligible_rom_saltedAKE_of_cdh_le
    (g : ∀ n, G n)
    (rev : AKEReveal) (idA idB : ∀ n, Pid n) (hT : PolynomiallyBounded T)
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedAKEAdversary (Salt n) (Pid n) (G n) (q n) (kLen n) 0)
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCDH : ∀ᶠ n in Filter.atTop,
      Game.succProbability (evalAgainstOracle
        (uniformOracle (SaltedAKEDomain (Salt n) (Pid n) (G n)) (BitString (kLen n)))
        (saltedAKEExtractCDHExperiment (q n) (g n) rev (idA n) (idB n) (T n)
          ((A n).online fun _ => false))) ≤ ε n) :
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (q n) (g n) rev (idA n) (idB n) (A n))
        (saltedAKERandGame (q n) (g n) rev (idA n) (idB n) (A n)) := by
  refine negligible_of_eventually_le (hε.polynomiallyBounded_mul hT) ?_
  filter_upwards [hA, hCDH] with n hAn hCn
  refine NNReal.coe_le_coe.mp ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    (rom_saltedAKE_le (g n) rev (idA n) (idB n) (A n) hAn).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hCn) (Nat.cast_nonneg _))

end Asymptotic

/-! ### Closed Asymptotic Non-Vacuity Witnesses -/

section Witnesses

private def asympProbeB {Salt : Type} {q kLen : ℕ} :
    SaltedAKEOnline Salt Unit (ZMod q) q kLen :=
  fun ((salt, ctx, _), _) => ProbOracleComp.query (salt, ctx, 1, 1, 1) >>= fun _ => pure true

private theorem isQueryBounded_asympProbeB {Salt : Type} {q kLen : ℕ}
    (c : AKEView Salt Unit (ZMod q) q × BitString kLen) :
    (asympProbeB c).IsQueryBounded 1 :=
  (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_akeToCDH_asympProbeB {Salt : Type} {q kLen : ℕ} [NeZero q]
    (g : ZMod q) (rev : AKEReveal) (c : Salt × ZMod q × ZMod q)
    (H : SaltedAKEDomain Salt Unit (ZMod q) → BitString kLen) :
    ProbComp.eval ((akeToCDH g rev () () 1 (asympProbeB (Salt := Salt) (q := q) (kLen := kLen))
      c).run fun d => pure (H d)) = PMF.pure 1 := by
  obtain ⟨salt, U, V⟩ := c
  have hpick (ctx : AKECtx Unit (ZMod q)) (i : Fin 1) :
      ([((salt, ctx, 1, 1, 1) : SaltedAKEDomain Salt Unit (ZMod q))].map rev.pick).getD i.val 0 =
        1 := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases rev with
    | bothStatic => rfl
    | initStaticRespEph => rfl
    | initEphRespStatic => rfl
  have hsim (ctx : AKECtx Unit (ZMod q)) (r : ZMod q × ZMod q) (K : BitString kLen) :
      (ProbOracleComp.simulateState (OracleComp.traceHandler
        (ProbOracleComp.query
          (spec := fun _ : SaltedAKEDomain Salt Unit (ZMod q) => BitString kLen))
        (fun d _ => [d])) (asympProbeB ((salt, ctx, r), K))).run [] =
        ProbOracleComp.query (salt, ctx, 1, 1, 1) >>= fun _ =>
          pure (true, [((salt, ctx, 1, 1, 1) : SaltedAKEDomain Salt Unit (ZMod q))]) := by
    rw [asympProbeB, simulateState_bind, simulateState_query, StateT.run_bind]
    simp only [StateT.run, OracleComp.traceHandler_apply, simulateState_pure,
      List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  simp only [akeToCDH, akeQueryLog, akeGuess, hsim, map_eq_pure_bind, bind_assoc, pure_bind,
    run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, hpick, PMF.bind_const]

private theorem succ_cdh_one_le_inv {Salt : Type} [Fintype Salt] [Nonempty Salt]
    (m kLen : ℕ) [NeZero m] (μ : PMF (SaltedAKEDomain Salt Unit (ZMod m) → BitString kLen))
    (rev : AKEReveal) :
    Game.succProbability (evalAgainstOracle μ
      (saltedAKEExtractCDHExperiment m (1 : ZMod m) rev () () 1
        (asympProbeB (Salt := Salt) (q := m) (kLen := kLen)))) ≤
      (m : ℝ≥0)⁻¹ := by
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, NNReal.coe_inv, NNReal.coe_natCast]
  have hinner (H : SaltedAKEDomain Salt Unit (ZMod m) → BitString kLen) :
      ProbComp.eval ((saltedAKEExtractCDHExperiment m (1 : ZMod m) rev () () 1
          (asympProbeB (Salt := Salt) (q := m) (kLen := kLen))).run fun d => pure (H d)) =
        (PMF.uniformOfFintype (ZMod m)).bind fun u =>
          (PMF.uniformOfFintype (ZMod m)).bind fun v =>
            PMF.pure (decide ((1 : ZMod m) = (u * v) • (1 : ZMod m))) := by
    simp only [saltedAKEExtractCDHExperiment, saltedAKECDHExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_akeToCDH_asympProbeB, PMF.pure_bind, PMF.bind_const]
  rw [evalAgainstOracle]
  simp only [hinner, PMF.bind_const, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    ZMod.card, smul_eq_mul, mul_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hrow (u : ZMod m) :
      (∑ v : ZMod m, (PMF.pure (decide ((1 : ZMod m) = u * v)) true).toReal) ≤ 1 := by
    by_cases hex : ∃ v₀ : ZMod m, (1 : ZMod m) = u * v₀
    · obtain ⟨v₀, hv₀⟩ := hex
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀, PMF.pure_apply]
      · intro v _ hne
        have hne' : (1 : ZMod m) ≠ u * v := fun h => hne (by
          calc v = 1 * v := (one_mul v).symm
            _ = (u * v₀) * v := by rw [← hv₀]
            _ = v₀ * (u * v) := by ring
            _ = v₀ * 1 := by rw [← h]
            _ = v₀ := mul_one v₀)
        simp [hne', PMF.pure_apply]
      · intro h
        exact absurd (Finset.mem_univ v₀) h
    · push Not at hex
      have hzero : (∑ v : ZMod m, (PMF.pure (decide ((1 : ZMod m) = u * v)) true).toReal) = 0 :=
        Finset.sum_eq_zero fun v _ => by simp [hex v, PMF.pure_apply]
      exact hzero.le.trans zero_le_one
  have hinv_le : (m : ℝ)⁻¹ *
      (∑ u : ZMod m, (m : ℝ)⁻¹ *
        ∑ v : ZMod m, (PMF.pure (decide ((1 : ZMod m) = u * v)) true).toReal) ≤
      (m : ℝ)⁻¹ * 1 := by
    calc (m : ℝ)⁻¹ *
          (∑ u : ZMod m, (m : ℝ)⁻¹ *
            ∑ v : ZMod m, (PMF.pure (decide ((1 : ZMod m) = u * v)) true).toReal)
        ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (m : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ u : ZMod m, (m : ℝ)⁻¹ *
                ∑ v : ZMod m, (PMF.pure (decide ((1 : ZMod m) = u * v)) true).toReal)
              ≤ ∑ _u : ZMod m, (m : ℝ)⁻¹ * 1 :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hrow u) (by positivity)
            _ = (m : ℝ) * (m : ℝ)⁻¹ := by simp [ZMod.card]
      _ = (m : ℝ)⁻¹ * 1 := by rw [mul_inv_cancel₀ hm_pos.ne']
  simpa only [div_eq_inv_mul, mul_one] using hinv_le

/-- Closed asymptotic `AI-ROM` non-vacuity witness at `T = 1`, `S n = n`, `Salt n = BitString n`,
and `q n = 2 ^ n`. -/
private example (rev : AKEReveal) :
    let A : ∀ n, SaltedAKEAdversary (BitString n) Unit (ZMod (2 ^ n)) (2 ^ n) 1 n :=
      fun _ => { preprocess := fun _ _ => false, online := fun _ => asympProbeB }
    Negligible fun n =>
      Game.advantage (saltedAKERealGame (2 ^ n) (1 : ZMod (2 ^ n)) rev () () (A n))
        (saltedAKERandGame (2 ^ n) (1 : ZMod (2 ^ n)) rev () () (A n)) := by
  intro A
  have hg : ∀ n, Function.Injective (fun k : ZMod (2 ^ n) => k • (1 : ZMod (2 ^ n))) :=
    fun _ _ _ h => by simpa only [smul_eq_mul, mul_one] using h
  have hSN : Negligible fun n : ℕ =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * ((2 ^ n : ℕ) : ℝ≥0) ^ 4) := by
    have hle : ∀ n : ℕ,
        (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * ((2 ^ n : ℕ) : ℝ≥0) ^ 4) ≤
          (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
      rw [hcard]
      have hpow : (1 : ℝ≥0) ≤ ((2 ^ n : ℕ) : ℝ≥0) ^ 4 := by
        exact_mod_cast Nat.one_le_pow 4 (2 ^ n) (Nat.pow_pos (by decide))
      have hden : ((2 : ℝ≥0) ^ n) ≤ ((2 ^ n : ℕ) : ℝ≥0) * ((2 ^ n : ℕ) : ℝ≥0) ^ 4 := by
        simpa using mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    negligible using hle
  have hε : ∀ _d : ℕ, Negligible (fun n => ((2 ^ n : ℕ) : ℝ≥0)⁻¹) := fun _ => by
    have hle : ∀ n, ((2 ^ n : ℕ) : ℝ≥0)⁻¹ ≤ 1 / (2 : ℝ≥0) ^ n := fun n => by
      simp [one_div]
    negligible using hle
  refine negligible_airom_saltedAKE_of_cdh_le (fun _ => (1 : ZMod _)) hg rev
    (fun _ => ()) (fun _ => ()) (.const 1) hSN hε A
    (Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_asympProbeB c)
    fun _ => Filter.Eventually.of_forall fun n O _ => by
      simpa only using succ_cdh_one_le_inv (2 ^ n) 1 O.toPMF rev

/-- Closed asymptotic pure-ROM (`S = 0`) non-vacuity witness at `T = 1` and `g n = 0` (where `hg`
fails). -/
private example (rev : AKEReveal) :
    let A : ∀ n, SaltedAKEAdversary (BitString n) Unit (ZMod 2) 2 1 0 :=
      fun _ => { preprocess := fun _ _ => false, online := fun _ => asympProbeB }
    Negligible fun n =>
      Game.advantage (saltedAKERealGame 2 (0 : ZMod 2) rev () () (A n))
        (saltedAKERandGame 2 (0 : ZMod 2) rev () () (A n)) := by
  intro A
  refine negligible_rom_saltedAKE_of_cdh_le (fun _ => (0 : ZMod 2)) rev
    (fun _ => ()) (fun _ => ()) (.const 1) (ε := fun _ => 0) (by simp) A
    (Filter.Eventually.of_forall fun _ =>
      AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_asympProbeB c)
    (Filter.Eventually.of_forall fun n => by
      have hinner (H : SaltedAKEDomain (BitString n) Unit (ZMod 2) → BitString 1) :
          ProbComp.eval ((saltedAKEExtractCDHExperiment 2 (0 : ZMod 2) rev () () 1
              ((A n).online fun _ => false)).run fun d => pure (H d)) = PMF.pure false := by
        simp only [saltedAKEExtractCDHExperiment, saltedAKECDHExperiment, A,
          eval_akeToCDH_asympProbeB, run_bind, run_sample, run_pure, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind, smul_zero, PMF.bind_const]
        have hne : (1 : ZMod 2) ≠ 0 := by decide
        simp [hne]
      rw [← NNReal.coe_le_coe, Game.coe_succProbability, NNReal.coe_zero, evalAgainstOracle]
      simp [hinner, PMF.bind_const])

end Witnesses

end Cslib.Crypto.AIROM.SaltedAKE
