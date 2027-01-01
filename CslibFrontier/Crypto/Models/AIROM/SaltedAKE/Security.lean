/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.Transport
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Probability.PMF.UniformPoint
import Mathlib.Tactic.Positivity

/-!
# BF-ROM and AI-ROM Session-Key Bounds for Salted NAXOS-Style AKE

This module reduces single-test-session session-key indistinguishability of the salted
three-Diffie-Hellman AKE (for every static-vs-ephemeral reveal pattern `AKEReveal`) in the
`(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` to the salted `CDH` experiment `saltedAKECDHExperiment`
run on the black-box reduction `akeToCDH`.

In the `(P, T)`-`BF-ROM`, test-session inputs hitting `O.fixed` are charged `P / (|Salt| * q ^ 4)`
(the session input is injective in `(salt, skA, skB, x, y)`), and unfixed inputs are resampled via
`BitFixingOracle.toPMF_bind_update_uniform`, so the real and random games are identical until the
adversary queries the session input, which `akeToCDH` converts into a `CDH` solution with loss `T`.

The `(S, T)`-`AI-ROM` theorems are intermediate reduction steps, not standalone computational
security theorems: their `hcdh` hypothesis directly bounds the `CDH` experiment on the proof-built
reduction `akeToCDH g rev idA idB T (A.online sigma)` for a computationally unbounded
`AIROMAdversary`, without an adversary efficiency class or reduction efficiency certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.bfrom_saltedAKE_le`: concrete `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedAKE.airom_saltedAKE_le_exp_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAKE.airom_saltedAKE_le_of_cdh_le`: concrete `(S, T)`-`AI-ROM` reduction
  steps (exponential and linear presampling forms) for `1 <= P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedAKE.rom_saltedAKE_le`: zero-advice (`S = 0`) pure-ROM bound
  `T * Pr[CDH on akeToCDH]`.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Query-Log Extraction -/

section Extraction

variable {Salt Pid G : Type} {q kLen : ℕ} [AddCommGroup G]

private abbrev queryTrace (Salt Pid G : Type) (kLen : ℕ) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedAKEDomain Salt Pid G => BitString kLen))
    (fun d _ => [d])

omit [AddCommGroup G] in
private theorem length_le_of_mem_akeQueryLog {T : ℕ} (v : AKEView Salt Pid G q)
    (H : SaltedAKEDomain Salt Pid G → BitString kLen) {B : SaltedAKEOnline Salt Pid G q kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) {l : List (SaltedAKEDomain Salt Pid G)}
    (hl : l ∈ (ProbComp.eval ((akeQueryLog v B).run fun d => pure (H d))).support) :
    l.length ≤ T := by
  rw [akeQueryLog, run_bind, run_sample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hl
  obtain ⟨K, _, hl⟩ := hl
  rw [run_map, ProbComp.eval_map, PMF.mem_support_map_iff] at hl
  obtain ⟨⟨_, l'⟩, h1, rfl⟩ := hl
  rw [ProbOracleComp.eval_run_simulateState_traceHandler] at h1
  simpa only [List.length_nil, zero_add] using
    length_le_of_mem_support_runWith_traceHandler (hB (v, K)) _ _ (fun _ _ => le_rfl) h1

private theorem prob_hit_le_guess [DecidableEq G] {T : ℕ} (rev : AKEReveal)
    (v : AKEView Salt Pid G q) (qStar : SaltedAKEDomain Salt Pid G)
    (H : SaltedAKEDomain Salt Pid G → BitString kLen) {B : SaltedAKEOnline Salt Pid G q kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (ProbComp.eval ((akeQueryLog v B).run fun d => pure (H d))).toOuterMeasure {l | qStar ∈ l} ≤
      (T : ℝ≥0∞) * (ProbComp.eval (((akeQueryLog v B >>= akeGuess rev T) >>= fun w =>
        pure (decide (w = rev.pick qStar))).run fun d => pure (H d))) true := by
  classical
  cases T with
  | zero =>
    have hz : (ProbComp.eval ((akeQueryLog v B).run fun d => pure (H d))).toOuterMeasure
        {l | qStar ∈ l} = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr <|
        Set.disjoint_left.mpr fun l hl hm => by
          have h0 : l.length = 0 := Nat.le_zero.mp (length_le_of_mem_akeQueryLog v H hB hl)
          exact List.not_mem_nil (List.length_eq_zero_iff.mp h0 ▸ hm)
    simp [hz]
  | succ t =>
    rw [← Probability.PMF.bind_pure_decide_apply_true, bind_assoc, run_bind, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply_on_support _ fun l hl => ?_
    by_cases hm : qStar ∈ l
    · have htake : rev.pick qStar ∈ (l.map rev.pick).take (t + 1) := by
        rw [List.take_of_length_le (by
          simpa only [List.length_map] using length_le_of_mem_akeQueryLog v H hB hl)]
        exact List.mem_map.mpr ⟨qStar, hm, rfl⟩
      simp only [hm, decide_true, PMF.pure_apply_self, akeGuess, bind_assoc, pure_bind, run_bind,
        run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      have hmap : ((PMF.uniformOfFintype (Fin (t + 1))).bind fun i =>
          PMF.pure (decide ((l.map rev.pick).getD i.val 0 = rev.pick qStar))) =
        ((PMF.uniformOfFintype (Fin (t + 1))).map
          (fun i : Fin (t + 1) => (l.map rev.pick).getD i.val 0)).bind
          fun w => PMF.pure (decide (w = rev.pick qStar)) := by
        rw [PMF.bind_map]
        rfl
      rw [hmap, Probability.PMF.bind_pure_decide_eq_apply_true']
      have hmul : (1 : ℝ≥0∞) = ((t + 1 : ℕ) : ℝ≥0∞) * ((t + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        (ENNReal.mul_inv_cancel (by simp : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0)
          (ENNReal.natCast_ne_top _)).symm
      rw [hmul]
      exact mul_le_mul' le_rfl (Probability.PMF.inv_le_map_uniformOfFintype_getD 0 htake)
    · simp [hm]

end Extraction

/-! ### Per-Session Resampling -/

section Resampling

variable {Salt Pid G : Type} {q kLen : ℕ}
  [Fintype Salt] [DecidableEq Salt] [Fintype Pid] [DecidableEq Pid] [Fintype G] [DecidableEq G]

private theorem advantage_keyLoops_le_hit {P : ℕ}
    (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P)
    (v : AKEView Salt Pid G q) (qStar : SaltedAKEDomain Salt Pid G) (hfix : qStar ∉ O.fixed)
    (B : SaltedAKEOnline Salt Pid G q kLen) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (ProbOracleComp.query qStar >>= fun K => B (v, K)))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun K => B (v, K))) : ℝ≥0∞) ≤
      ∑' H, O.toPMF H *
        (ProbComp.eval ((akeQueryLog v B).run fun d => pure (H d))).toOuterMeasure
          {l | qStar ∈ l} := by
  let U := PMF.uniformOfFintype (BitString kLen)
  let o (K : SaltedAKEDomain Salt Pid G → BitString kLen) d := (pure (K d) : ProbComp _)
  have hreal : evalAgainstOracle O.toPMF (ProbOracleComp.query qStar >>= fun K => B (v, K)) =
      O.toPMF.bind fun H => U.bind fun y =>
        ProbComp.eval ((B (v, y)).run (o (Function.update H qStar y))) := by
    conv_lhs => rw [evalAgainstOracle, ← O.toPMF_bind_update_uniform hfix]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_bind, run_query,
      Function.update_self, pure_bind, U, o]
  have hrand : evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun K => B (v, K)) =
      O.toPMF.bind fun H => U.bind fun y => ProbComp.eval ((B (v, y)).run (o H)) := by
    simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      U, o]
  rw [hreal, hrand]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans
    (tsum_le_tsum fun H => mul_le_mul_right ?_ _)
  refine (Game.coe_advantage_bind_le_tsum U _ _).trans <|
    (tsum_le_tsum (g := fun y => U y * (ProbComp.eval (((simulateState
      (queryTrace Salt Pid G kLen) (B (v, y))).run []).run (o H))).toOuterMeasure
        {z | qStar ∈ z.2}) fun y => mul_le_mul_right ?_ _).trans_eq ?_
  · have hc := (OracleComp.identicalUntilBad_traceHandler (fun d => PMF.pure (H d))
      (fun d => PMF.pure (Function.update H qStar y d)) (fun d _ => [d]) (qStar ∈ ·)
      (fun hsub hm => hsub hm) fun d _ hd => by
        simp [Function.update_of_ne (Ne.symm (by simpa using hd))]
      ).probOracleComp.closeTo_run (B (v, y)) []
    have hc1 := hc.map Prod.fst
    have hc' := hc1.symm
    simp only [runWith_traceHandler_map_fst, interpret_pure_eq_eval_run] at hc'
    rw [← ProbOracleComp.eval_run_simulateState_traceHandler
      H (fun d _ => [d]) (B (v, y)) []] at hc'
    exact Game.closeTo_iff_coe_advantage_le.mp hc'
  · simp only [akeQueryLog, run_bind, run_sample, run_map, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_map, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_map_apply, U, o]
    rfl

end Resampling

/-! ### Averaging over Salts and Secrets -/

section Averaging

variable {Salt Pid G : Type} {q kLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]

private theorem sessionView_split_symm (g : G) (rev : AKEReveal) (salt : Salt) (idA idB : Pid)
    (u v : ZMod q) (r : ZMod q × ZMod q) :
    sessionView g rev salt idA idB ((rev.split q).symm ((u, v), r)) =
      let p := rev.pubs g (u • g) (v • g) r
      (salt, ⟨idA, idB, p.1, p.2.1, p.2.2.1, p.2.2.2⟩, r) := by
  obtain ⟨r₁, r₂⟩ := r
  cases rev with
  | bothStatic => rfl
  | initStaticRespEph => rfl
  | initEphRespStatic => rfl

private theorem pick_sessionInput_split_symm (g : G) (rev : AKEReveal) (salt : Salt)
    (idA idB : Pid) (u v : ZMod q) (r : ZMod q × ZMod q) :
    rev.pick (sessionInput g salt idA idB ((rev.split q).symm ((u, v), r))) = (u * v) • g := by
  obtain ⟨r₁, r₂⟩ := r
  cases rev with
  | bothStatic => exact (mul_smul u v g).symm
  | initStaticRespEph => exact (mul_smul u v g).symm
  | initEphRespStatic => exact (mul_smul u v g).symm

/-- `akeToCDH`'s guessing game at fixed salt and test-session secrets. -/
private noncomputable def guessGame [DecidableEq G]
    (μ : PMF (SaltedAKEDomain Salt Pid G → BitString kLen)) (g : G) (rev : AKEReveal)
    (idA idB : Pid) (T : ℕ) (B : SaltedAKEOnline Salt Pid G q kLen) :
    Salt × AKESecrets q → Game
  | (salt, s) => evalAgainstOracle μ
    ((akeQueryLog (sessionView g rev salt idA idB s) B >>= akeGuess rev T) >>= fun w =>
      pure (decide (w = rev.pick (sessionInput g salt idA idB s))))

private theorem evalAgainstOracle_cdh_eq [Fintype Salt] [Nonempty Salt] [DecidableEq G]
    [NeZero q] (μ : PMF (SaltedAKEDomain Salt Pid G → BitString kLen)) (g : G)
    (rev : AKEReveal) (idA idB : Pid) (T : ℕ) (B : SaltedAKEOnline Salt Pid G q kLen) :
    evalAgainstOracle μ (saltedAKEExtractCDHExperiment q g rev idA idB T B) =
      (PMF.uniformOfFintype (Salt × AKESecrets q)).bind (guessGame μ g rev idA idB T B) := by
  simp only [saltedAKEExtractCDHExperiment, saltedAKECDHExperiment, akeToCDH, bind_assoc,
    evalAgainstOracle_sample_bind]
  refine Eq.trans ?_ (Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl _) _)
  refine congrArg _ (funext fun salt => Eq.trans ?_
    (Probability.PMF.uniformOfFintype_bind_bind_equiv (rev.split q).symm _))
  refine Eq.trans ?_
    (Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (ZMod q × ZMod q)) _)
  refine congrArg _ (funext fun u => congrArg _ (funext fun v => congrArg _ (funext fun r => ?_)))
  simp only [guessGame, Equiv.refl_apply, sessionView_split_symm, pick_sessionInput_split_symm,
    bind_assoc]

variable [Fintype Salt] [DecidableEq Salt] [Fintype Pid] [DecidableEq Pid] [Fintype G]
  [DecidableEq G]

private theorem advantage_loops_le_guess {P T : ℕ}
    (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P) (g : G)
    (rev : AKEReveal) (idA idB : Pid) (salt : Salt) (s : AKESecrets q)
    (hfix : sessionInput g salt idA idB s ∉ O.fixed) {B : SaltedAKEOnline Salt Pid G q kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (evalAgainstOracle O.toPMF (saltedAKERealLoop g rev idA idB salt s B))
      (evalAgainstOracle O.toPMF (saltedAKERandLoop g rev idA idB salt s B)) : ℝ) ≤
      (T : ℝ) * (guessGame O.toPMF g rev idA idB T B (salt, s) true).toReal := by
  rw [← ENNReal.coe_toReal]
  refine (ENNReal.toReal_mono (b := (T : ℝ≥0∞) * guessGame O.toPMF g rev idA idB T B (salt, s) true)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) ?_).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast])
  refine (advantage_keyLoops_le_hit O _ _ hfix B).trans ?_
  simp only [guessGame, evalAgainstOracle, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun H =>
    (mul_le_mul_right (prob_hit_le_guess rev _ _ H hB) _).trans_eq (mul_left_comm _ _ _)

omit [Fintype Pid] [Fintype G] in
private theorem card_sessionInput_fixed_le [NeZero q] {P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (idA idB : Pid)
    (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P) :
    (Finset.univ.filter fun t : Salt × AKESecrets q =>
      sessionInput g t.1 idA idB t.2 ∈ O.fixed).card ≤ P := by
  refine (Finset.card_le_card_of_injOn
    (fun t : Salt × AKESecrets q => sessionInput g t.1 idA idB t.2)
    (fun _ ht => (Finset.mem_filter.mp ht).2) ?_).trans O.card_le
  rintro ⟨salt, skA, skB, x, y⟩ - ⟨salt', skA', skB', x', y'⟩ - h
  simp only [sessionInput, initInput, Prod.mk.injEq, AKECtx.mk.injEq] at h
  obtain ⟨rfl, ⟨-, -, ha, hb, hx, hy⟩, -⟩ := h
  rw [hg ha, hg hb, hg hx, hg hy]

end Averaging

/-! ### Public `BF-ROM` and `AI-ROM` Bounds -/

section Bounds

variable {Salt Pid G : Type} {q kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Pid] [DecidableEq Pid]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **BF-ROM Salted AKE Session-Key Bound.** For every reveal pattern `rev` and `P`-bit-fixing
oracle `O`, a `T`-query test-session adversary `B` distinguishes the real session key from a
uniform key with advantage at most `P / (|Salt| * q ^ 4)` plus `T` times the success probability
of `saltedAKEExtractCDHExperiment`, the salted `CDH` experiment on `akeToCDH g rev idA idB T B`.
Valid for all `P`, `T`, and `|Salt|`. -/
public theorem bfrom_saltedAKE_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (rev : AKEReveal) (idA idB : Pid)
    (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P)
    (B : SaltedAKEOnline Salt Pid G q kLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedAKERealExp q g rev idA idB) B)
      (bfromGame O (saltedAKERandExp q g rev idA idB) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 4) +
        (T : ℝ) * (Game.succProbability (evalAgainstOracle O.toPMF
          (saltedAKEExtractCDHExperiment q g rev idA idB T B)) : ℝ) := by
  have hcard : (Fintype.card (Salt × AKESecrets q) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    ring
  rw [bfromGame_eq, bfromGame_eq, saltedAKERealExp, saltedAKERandExp,
    evalAgainstOracle_sample_pair, evalAgainstOracle_sample_pair, Game.coe_succProbability,
    evalAgainstOracle_cdh_eq, Probability.PMF.uniformOfFintype_bind_apply_toReal]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, hcard]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if sessionInput g t.1 idA idB t.2 ∈ O.fixed then (1 : ℝ) else 0) +
        (T : ℝ) * (guessGame O.toPMF g rev idA idB T B t true).toReal) fun ⟨salt, s⟩ _ => ?_)
    (by positivity)).trans ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
    refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
    rw [Finset.sum_boole]
    exact_mod_cast card_sessionInput_fixed_le g hg idA idB O
  · dsimp only
    by_cases hfix : sessionInput g salt idA idB s ∈ O.fixed
    · simp only [hfix, ↓reduceIte]
      exact le_add_of_le_of_nonneg (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _))
        (by positivity)
    · simp only [hfix, ↓reduceIte, zero_add]
      exact advantage_loops_le_guess O g rev idA idB salt s hfix hB

/-- **AI-ROM Salted AKE Session-Key Reduction Step (exponential form).** Lifts
`bfrom_saltedAKE_le` through `airom_to_bfrom_distinguish_exp_of_le` for any `1 <= P` and
`0 < slack`.

**Scope disclosure:** This is an intermediate reduction step, not a standalone computational
security theorem. The hypothesis `hcdh` directly bounds the salted `CDH` experiment on the
proof-built reduction `akeToCDH g rev idA idB T (A.online sigma)` against every `P`-bit-fixing
oracle `O` and advice string `sigma`, for a computationally unbounded `AIROMAdversary` with no
efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedAKE_le_exp_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (rev : AKEReveal) (idA idB : Pid)
    (A : SaltedAKEAdversary Salt Pid G q kLen S) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedAKEExtractCDHExperiment q g rev idA idB T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedAKERealGame q g rev idA idB A)
      (saltedAKERandGame q g rev idA idB A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 4) + (T : ℝ) * ε) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedAKERealExp q g rev idA idB)
    (saltedAKERandExp q g rev idA idB)
    (fun _ hB => isQueryBounded_saltedAKERealExp g rev idA idB hB)
    (fun _ hB => (isQueryBounded_saltedAKERandExp g rev idA idB hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedAKE_le g hg rev idA idB O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcdh O σ) (Nat.cast_nonneg _)))

/-- **AI-ROM Salted AKE Session-Key Reduction Step (linear form).** Linearizes
`1 - exp(-x) <= x` via `airom_to_bfrom_distinguish_of_le`, for any `1 <= P` and `0 < slack`, with
the same scope disclosure as `airom_saltedAKE_le_exp_of_cdh_le`. -/
public theorem airom_saltedAKE_le_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g)) (rev : AKEReveal) (idA idB : Pid)
    (A : SaltedAKEAdversary Salt Pid G q kLen S) (hA : A.IsQueryBounded T) (hP : 1 ≤ P)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (evalAgainstOracle O.toPMF
        (saltedAKEExtractCDHExperiment q g rev idA idB T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedAKERealGame q g rev idA idB A)
      (saltedAKERandGame q g rev idA idB A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 4) + (T : ℝ) * ε) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedAKERealExp q g rev idA idB)
    (saltedAKERandExp q g rev idA idB)
    (fun _ hB => isQueryBounded_saltedAKERealExp g rev idA idB hB)
    (fun _ hB => (isQueryBounded_saltedAKERandExp g rev idA idB hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedAKE_le g hg rev idA idB O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcdh O σ) (Nat.cast_nonneg _)))

/-- **Pure-ROM (`S = 0`) Salted AKE Session-Key Bound.** Without advice, the real and random
test-session games differ by at most `T` times the success probability of
`saltedAKEExtractCDHExperiment` on `akeToCDH` against a uniform random oracle; requires no `hg`
(injectivity of `k |-> k smul g`), `P`, `slack`, or salt-size term. -/
public theorem rom_saltedAKE_le {T : ℕ} (g : G) (rev : AKEReveal) (idA idB : Pid)
    (A : SaltedAKEAdversary Salt Pid G q kLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedAKERealGame q g rev idA idB A)
      (saltedAKERandGame q g rev idA idB A) : ℝ) ≤
      (T : ℝ) * (Game.succProbability (evalAgainstOracle
        (uniformOracle (SaltedAKEDomain Salt Pid G) (BitString kLen))
        (saltedAKEExtractCDHExperiment q g rev idA idB T (A.online fun _ => false))) : ℝ) := by
  let v₀ : SaltedAKEDomain Salt Pid G → BitString kLen := fun _ _ => false
  let O : BitFixingOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) 0 :=
    ⟨∅, Nat.zero_le 0, v₀⟩
  have hO : O.toPMF = uniformOracle (SaltedAKEDomain Salt Pid G) (BitString kLen) :=
    toPMF_emptyOracle O rfl
  rw [saltedAKERealGame, saltedAKERandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    bfromGame_eq, bfromGame_eq, saltedAKERealExp, saltedAKERandExp,
    evalAgainstOracle_sample_pair, evalAgainstOracle_sample_pair, Game.coe_succProbability,
    ← hO, evalAgainstOracle_cdh_eq, Probability.PMF.uniformOfFintype_bind_apply_toReal]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun ⟨salt, s⟩ _ =>
    advantage_loops_le_guess O g rev idA idB salt s (Finset.notMem_empty _) (hA.online_bounded _)

end Bounds

end Cslib.Crypto.AIROM.SaltedAKE
