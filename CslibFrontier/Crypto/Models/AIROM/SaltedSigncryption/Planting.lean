/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformIndex
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp

/-!
# Slice Planting, Identical-Until-Bad Coupling, and CDH Guessing for Salted Signcryption

This module provides the shared `BF-ROM` proof engine for salted dual-DH signcryption:

* Domain slice embeddings `signcryptSliceEmb` (for adaptive outsider `INT-CTXT` / `IND-CCA` /
  `IND$-CPA`) and `signcryptChallEmb` (for single-challenge insider-sender `IND-CPA`).
* Generic identical-until-bad coupling (`abs_run_sub_le_trace_mem`) built directly on
  `Cslib.OracleComp.identicalUntilBad_traceHandler`, `Cslib.ProbOracleComp.IdenticalUntilBad`,
  and `Cslib.ProbOracleComp.interpret_simulateState_traceHandler`.
* Uniform-index CDH guessing built directly on
  `Cslib.ProbOracleComp.length_le_of_mem_support_runWith_traceHandler` and
  `Cslib.Probability.PMF.inv_le_map_uniformOfFintype_getD`, giving the four hit-to-CDH bridges
  (`succProbability_signcryptIntCtxtHit_le_cdh`, `succProbability_signcryptCcaHit_le_cdh`,
  `succProbability_signcryptCpaHit_le_cdh`, `succProbability_signcryptInsiderHit_le_cdh`) and
  zero-query vanishing corollaries.
* Presampling bad-triple counting (`sum_triple_mem_image_le`) giving `P / (|Salt| * q ^ 2)` under
  injectivity of `x |-> x * g`.
* Prime-order target-collision calculation (`prob_mul_smul_eq_one_smul`) for genuine `T = 1`
  concrete and asymptotic non-vacuity witnesses.

## Main definitions

* `Cslib.Crypto.AIROM.signcryptSliceEmb`: static+ephemeral slice embedding for outsider games.
* `Cslib.Crypto.AIROM.signcryptChallEmb`: single-challenge slice embedding for insider games.

## Main results

* `Cslib.Crypto.AIROM.signcryptSliceEmb_injective`,
  `Cslib.Crypto.AIROM.signcryptChallEmb_injective`: injectivity of both slice embeddings.
* `Cslib.Crypto.AIROM.abs_run_sub_le_trace_mem`: identical-until-bad difference bound via
  `OracleComp.traceHandler`.
* `Cslib.Crypto.AIROM.succProbability_signcryptIntCtxtHit_le_cdh`,
  `Cslib.Crypto.AIROM.succProbability_signcryptCcaHit_le_cdh`,
  `Cslib.Crypto.AIROM.succProbability_signcryptCpaHit_le_cdh`,
  `Cslib.Crypto.AIROM.succProbability_signcryptInsiderHit_le_cdh`: blind DH-hit to single-guess
  CDH extraction bounds.
* `Cslib.Crypto.AIROM.succProbability_signcryptIntCtxtHit_eq_zero_of_zero_queries`,
  `Cslib.Crypto.AIROM.succProbability_signcryptCcaHit_eq_zero_of_zero_queries`,
  `Cslib.Crypto.AIROM.succProbability_signcryptInsiderHit_eq_zero_of_zero_queries`: zero-query
  vanishing of the blind DH-hit probability.
* `Cslib.Crypto.AIROM.prob_mul_smul_eq_one_smul`: exact prime-order collision probability
  `(q - 1) / q ^ 2` for `x * y = 1` in `ZMod q`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Slice Embeddings -/

/-- Outsider slice embedding mapping `(ephPK, op)` to the domain point queried by `signcrypt` and
`unsigncrypt` under `(a, pkS, pkR, skR)`. -/
@[expose] public def signcryptSliceEmb {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (a : Salt) (pkS pkR : G) (skR : ZMod q) :
    G × SigncryptOp n → SigncryptDomain Salt G n :=
  fun (ephPK, op) => ⟨a, pkS, pkR, ephPK, skR • pkS, skR • ephPK, op⟩

/-- `signcryptSliceEmb` is injective unconditionally. -/
public theorem signcryptSliceEmb_injective {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (a : Salt) (pkS pkR : G) (skR : ZMod q) :
    Function.Injective (signcryptSliceEmb (n := n) a pkS pkR skR) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl

/-- Any domain point not matching `(a, pkS, pkR, skR * pkS)` lies outside the range of
`signcryptSliceEmb`. -/
public theorem signcryptSliceEmb_notMem_range {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] {a : Salt} {pkS pkR : G} {skR : ZMod q}
    {d : SigncryptDomain Salt G n}
    (hne : ¬ (d.salt = a ∧ d.senderPK = pkS ∧ d.receiverPK = pkR ∧ d.dhStat = skR • pkS)) :
    ¬ ∃ p : G × SigncryptOp n, signcryptSliceEmb a pkS pkR skR p = d := by
  rintro ⟨⟨_, _⟩, rfl⟩
  exact hne ⟨rfl, rfl, rfl, rfl⟩

/-- Single-challenge insider slice embedding mapping `op` to
`(a, pkS, pkR, ephPK, dhStat, dhEph, op)`. -/
@[expose] public def signcryptChallEmb {Salt G : Type} {n : ℕ}
    (a : Salt) (pkS pkR ephPK dhStat dhEph : G) :
    SigncryptOp n → SigncryptDomain Salt G n :=
  fun op => ⟨a, pkS, pkR, ephPK, dhStat, dhEph, op⟩

/-- `signcryptChallEmb` is injective unconditionally. -/
public theorem signcryptChallEmb_injective {Salt G : Type} {n : ℕ}
    (a : Salt) (pkS pkR ephPK dhStat dhEph : G) :
    Function.Injective (signcryptChallEmb (n := n) a pkS pkR ephPK dhStat dhEph) :=
  fun _ _ h => by
    cases h
    rfl

/-- Any domain point not matching `(a, pkS, pkR, ephPK, dhStat, dhEph)` lies outside the range of
`signcryptChallEmb`. -/
public theorem signcryptChallEmb_notMem_range {Salt G : Type} {n : ℕ}
    {a : Salt} {pkS pkR ephPK dhStat dhEph : G} {d : SigncryptDomain Salt G n}
    (hne : ¬ (d.salt = a ∧ d.senderPK = pkS ∧ d.receiverPK = pkR ∧ d.ephPK = ephPK ∧
      d.dhStat = dhStat ∧ d.dhEph = dhEph)) :
    ¬ ∃ op : SigncryptOp n, signcryptChallEmb a pkS pkR ephPK dhStat dhEph op = d := by
  rintro ⟨_, rfl⟩
  exact hne ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Generic Identical-Until-Bad Coupling via `OracleComp.traceHandler` -/

/-- Two deterministic oracles `H1, H2 : D -> R` that agree on every query not emitting `target`
yield acceptance probabilities on any `ProbOracleComp` differing by at most the probability that
the `OracleComp.traceHandler`-traced execution under `H2` emits `target`. -/
public theorem abs_run_sub_le_trace_mem {D R Ev : Type} [DecidableEq Ev]
    (H₁ H₂ : D → R) (emit : D → R → List Ev) (target : Ev)
    (hagree : ∀ d y, target ∉ emit d y → H₁ d = H₂ d)
    (prog : ProbOracleComp (fun _ : D => R) Bool) :
    |Pr[prog.run fun x => pure (H₁ x)] - Pr[prog.run fun x => pure (H₂ x)]| ≤
      Pr[((simulateState (OracleComp.traceHandler ProbOracleComp.query emit) prog).run [] >>=
        fun p => pure (decide (target ∈ p.2))).run fun x => pure (H₂ x)] := by
  let o₁ : D → PMF R := fun d => PMF.pure (H₁ d)
  let o₂ : D → PMF R := fun d => PMF.pure (H₂ d)
  have hiub : ProbOracleComp.IdenticalUntilBad
      (OracleComp.traceHandler o₁ emit) (OracleComp.traceHandler o₂ emit)
      (fun log => target ∈ log) :=
    (OracleComp.identicalUntilBad_traceHandler o₁ o₂ emit (fun log => target ∈ log)
      (fun hsub hmem => hsub hmem) fun d y hnot => by
        simp only [o₁, o₂, hagree d y hnot]).probOracleComp
  have hrun (o : D → PMF R) (H : D → R) (ho : o = fun d => PMF.pure (H d)) :
      ((runWith (OracleComp.traceHandler o emit) prog []).bind fun p => PMF.pure p.1) true =
        ProbComp.eval (prog.run fun x => pure (H x)) true := by
    change ((runWith (OracleComp.traceHandler o emit) prog []).map Prod.fst) true = _
    rw [ProbOracleComp.runWith_traceHandler_map_fst, ho,
      ← ProbOracleComp.interpret_pure_eq_eval_run]
  have hbad_eq : (runWith (OracleComp.traceHandler o₂ emit) prog []).toOuterMeasure
        {x | target ∈ x.2} =
      ProbComp.eval (((simulateState
        (OracleComp.traceHandler ProbOracleComp.query emit) prog).run [] >>=
        fun p => pure (decide (target ∈ p.2))).run fun x => pure (H₂ x)) true := by
    rw [← ProbOracleComp.interpret_pure_eq_eval_run, OracleComp.interpret_bind,
      ProbOracleComp.interpret_simulateState_traceHandler]
    have hq : (fun d => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂)
        (ProbOracleComp.query d)) = o₂ := by
      funext d
      simp [o₂, ProbOracleComp.query, OracleComp.sumHandler]
    change _ = ((runWith (OracleComp.traceHandler (fun q =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂)
          (ProbOracleComp.query q)) emit) prog []).bind fun p =>
        OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle o₂)
          (pure (decide (target ∈ p.2)))) true
    rw [hq, PMF.toOuterMeasure_apply, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    simp only [OracleComp.interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_apply]
    by_cases hm : target ∈ p.2
    · have hmem : p ∈ {x : Bool × List Ev | target ∈ x.2} := hm
      rw [Set.indicator_of_mem hmem, decide_eq_true hm, ite_eq_left rfl, mul_one]
    · have hnot : p ∉ {x : Bool × List Ev | target ∈ x.2} := hm
      rw [Set.indicator_of_notMem hnot, decide_eq_false hm, ite_eq_right Bool.false_ne_true.symm,
        mul_zero]
  have habs := hiub.abs_sub_le prog [] (fun p => PMF.pure p.1) true
  rw [hiub.bad_eq prog [], hrun o₁ H₁ rfl, hrun o₂ H₂ rfl, hbad_eq] at habs
  exact habs

/-! ### Generic Uniform-Index CDH Guessing via `PMF.UniformIndex` -/

private theorem prob_trace_mem_le_pickUniform_ennreal {D R G α : Type}
    [Zero G] [DecidableEq G] (H : D → R) (emit : D → R → List G)
    (hemit : ∀ d r, (emit d r).length ≤ 1)
    {prog : ProbOracleComp (fun _ : D => R) α} {Q : ℕ} (hprog : prog.IsQueryBounded Q)
    (target : G) :
    ProbComp.eval (((simulateState
        (OracleComp.traceHandler ProbOracleComp.query emit) prog).run [] >>=
        fun p => pure (decide (target ∈ p.2))).run fun x => pure (H x)) true ≤
      (Q : ℝ≥0∞) *
        ProbComp.eval (((simulateState
          (OracleComp.traceHandler ProbOracleComp.query emit) prog).run [] >>=
          fun p => pickUniformCandidate Q p.2 >>= fun z => pure (decide (z = target))).run
            fun x => pure (H x)) true := by
  have hsim : ProbComp.eval (((simulateState
      (OracleComp.traceHandler ProbOracleComp.query emit) prog).run []).run fun x => pure (H x)) =
      runWith (OracleComp.traceHandler (fun d => PMF.pure (H d)) emit) prog [] := by
    rw [← ProbOracleComp.interpret_pure_eq_eval_run,
      ProbOracleComp.interpret_simulateState_traceHandler]
    congr 2
    funext d
    simp [ProbOracleComp.query, OracleComp.sumHandler]
  have hlen : ∀ p ∈ (ProbComp.eval (((simulateState
      (OracleComp.traceHandler ProbOracleComp.query emit) prog).run []).run
        fun x => pure (H x))).support, p.2.length ≤ Q := fun p hp => by
    rw [hsim] at hp
    simpa only [List.length_nil, zero_add] using
      ProbOracleComp.length_le_of_mem_support_runWith_traceHandler hprog
        (fun d => PMF.pure (H d)) emit hemit hp
  simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
  by_cases hQ : Q = 0
  · subst hQ
    rw [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero, PMF.bind_apply, tsum_eq_zero_iff]
    intro p
    by_cases hp : p ∈ (ProbComp.eval (((simulateState
        (OracleComp.traceHandler ProbOracleComp.query emit) prog).run []).run
          fun x => pure (H x))).support
    · have hnil : p.2 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen p hp))
      simp [hnil]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul]
  · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
    have : NeZero Q := ⟨hQ⟩
    have : Nonempty (Fin Q) := ⟨⟨0, hQpos⟩⟩
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ (ProbComp.eval (((simulateState
        (OracleComp.traceHandler ProbOracleComp.query emit) prog).run []).run
          fun x => pure (H x))).support
    · rw [← mul_assoc, mul_comm (Q : ℝ≥0∞), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      by_cases hm : target ∈ p.2
      · have htake : target ∈ p.2.take Q := by rwa [List.take_of_length_le (hlen p hp)]
        have hidx := Probability.PMF.inv_le_map_uniformOfFintype_getD (0 : G) htake
        have hpick : ((ProbComp.eval ((pickUniformCandidate (D := D) (R := R) Q p.2).run
              fun x => pure (H x))).bind fun a => PMF.pure (decide (a = target))) true =
            (PMF.uniformOfFintype (Fin Q)).map (fun idx : Fin Q => p.2.getD idx.val 0) target := by
          simp only [pickUniformCandidate, dite_eq_left hQpos, run_bind, run_sample, run_pure,
            ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
            PMF.pure_bind, PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
          refine tsum_congr fun (i : Fin Q) => ?_
          by_cases he : p.2.getD i.val 0 = target
          · simp only [he, decide_true, ↓reduceIte, mul_one]
          · simp only [he, Ne.symm he, decide_false, Bool.true_eq_false, ↓reduceIte, mul_zero]
        rw [hpick, decide_eq_true hm, PMF.pure_apply_self]
        calc (1 : ℝ≥0∞) = (Q : ℝ≥0∞) * (Q : ℝ≥0∞)⁻¹ :=
              (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hQ) (ENNReal.natCast_ne_top Q)).symm
          _ ≤ (Q : ℝ≥0∞) * _ := mul_le_mul_of_nonneg_left hidx zero_le
      · simp [hm]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul, mul_zero]

/-! ### Hit-to-CDH Extraction Bounds and Zero-Query Vanishing -/

private theorem signcryptStatEmit_length_le {Salt G : Type} {n : ℕ}
    [DecidableEq Salt] [DecidableEq G] (a : Salt) (pkS pkR : G)
    (d : SigncryptDomain Salt G n) (y : BitString n) :
    (signcryptStatEmit a pkS pkR d y).length ≤ 1 := by
  unfold signcryptStatEmit
  split_ifs
  · simp
  · simp

private theorem signcryptEphEmit_length_le {Salt G : Type} {n : ℕ}
    [DecidableEq Salt] [DecidableEq G] (a : Salt) (pkS pkR eph dhS : G)
    (d : SigncryptDomain Salt G n) (y : BitString n) :
    (signcryptEphEmit a pkS pkR eph dhS d y).length ≤ 1 := by
  unfold signcryptEphEmit
  split_ifs
  · simp
  · simp

section HitToCdh

variable {Salt G State Req : Type} {q n P qOps T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **Outsider `INT-CTXT` Hit-to-CDH Reduction.** Any `T`-query adversary's blind static-DH
hitting probability is at most `(qOps * T)` times `signcryptIntCtxtCdhExperiment`. -/
public theorem succProbability_signcryptIntCtxtHit_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B) : ℝ) ≤
      ((qOps * T : ℕ) : ℝ) *
        (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment q g qOps T) B) : ℝ) := by
  have henn : bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B true ≤
      ((qOps * T : ℕ) : ℝ≥0∞) *
        bfromGame O (signcryptIntCtxtCdhExperiment q g qOps T) B true := by
    simp only [bfromGame, evalAgainstOracle, signcryptIntCtxtHitExperiment,
      signcryptIntCtxtCdhExperiment, signcryptIntCtxtCdhSolver, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_le_mul_bind_apply O.toPMF fun H => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype Salt)]
    refine le_of_eq_of_le (congrArg (fun ν : Game => ν true) (congrArg (PMF.bind _)
      (funext fun skS => PMF.bind_comm (PMF.uniformOfFintype Salt) _ _))) ?_
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun skS =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun skR => ?_
    simp only [PMF.bind_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun a =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun f => ?_
    simpa only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind] using
      prob_trace_mem_le_pickUniform_ennreal H (signcryptStatEmit a (skS • g) (skR • g))
        (signcryptStatEmit_length_le a (skS • g) (skR • g))
        (isQueryBounded_signcryptBlindIntCtxtProg g a (skS • g) (skR • g) f hB qOps [] none false)
        ((skS * skR) • g)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn
  simpa only [Game.coe_succProbability, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

/-- **Outsider `IND-CCA` Hit-to-CDH Reduction.** Any `T`-query adversary's blind static-DH hitting
probability is at most `((qOps + 1) * T)` times `signcryptCcaCdhExperiment`. -/
public theorem succProbability_signcryptCcaHit_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (signcryptCcaHitExperiment q g qOps) B) : ℝ) ≤
      (((qOps + 1) * T : ℕ) : ℝ) *
        (Game.succProbability (bfromGame O (signcryptCcaCdhExperiment q g qOps T) B) : ℝ) := by
  have henn : bfromGame O (signcryptCcaHitExperiment q g qOps) B true ≤
      (((qOps + 1) * T : ℕ) : ℝ≥0∞) *
        bfromGame O (signcryptCcaCdhExperiment q g qOps T) B true := by
    simp only [bfromGame, evalAgainstOracle, signcryptCcaHitExperiment,
      signcryptCcaCdhExperiment, signcryptCcaCdhSolver, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_le_mul_bind_apply O.toPMF fun H => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype Salt)]
    refine le_of_eq_of_le (congrArg (fun ν : Game => ν true) (congrArg (PMF.bind _)
      (funext fun skS => PMF.bind_comm (PMF.uniformOfFintype Salt) _ _))) ?_
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun skS =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun skR => ?_
    simp only [PMF.bind_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun a =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun f => ?_
    simpa only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind] using
      prob_trace_mem_le_pickUniform_ennreal H (signcryptStatEmit a (skS • g) (skR • g))
        (signcryptStatEmit_length_le a (skS • g) (skR • g))
        (isQueryBounded_signcryptBlindCcaProg g a (skS • g) (skR • g) f hB qOps [] none)
        ((skS * skR) • g)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn
  simpa only [Game.coe_succProbability, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

/-- **Outsider `IND$-CPA` Hit-to-CDH Reduction.** -/
public theorem succProbability_signcryptCpaHit_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (signcryptCpaHitExperiment q g qOps) B) : ℝ) ≤
      (((qOps + 1) * T : ℕ) : ℝ) *
        (Game.succProbability (bfromGame O (signcryptCpaCdhExperiment q g qOps T) B) : ℝ) :=
  succProbability_signcryptCcaHit_le_cdh O g (isQueryBounded_embedSigncryptCpaOnline hB)

/-- **Insider-Sender Hit-to-CDH Reduction.** Any per-stage `T`-query insider adversary's blind
ephemeral-DH hitting probability is at most `(2 * T)` times `signcryptInsiderCdhExperiment`. -/
public theorem succProbability_signcryptInsiderHit_le_cdh
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) *
        (Game.succProbability (bfromGame O (signcryptInsiderCdhExperiment q g T) B) : ℝ) := by
  have hreord (k : Salt → ZMod q → ZMod q → ZMod q → Game) :
      ((PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skS =>
          (PMF.uniformOfFintype (ZMod q)).bind fun skR =>
            (PMF.uniformOfFintype (ZMod q)).bind fun e => k a skS skR e) =
      (PMF.uniformOfFintype (ZMod q)).bind fun e =>
        (PMF.uniformOfFintype (ZMod q)).bind fun skR =>
          (PMF.uniformOfFintype Salt).bind fun a =>
            (PMF.uniformOfFintype (ZMod q)).bind fun skS => k a skS skR e := by
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (f := fun skR e => k _ _ skR e)]
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (f := fun skS e => (PMF.uniformOfFintype (ZMod q)).bind fun skR => k _ skS skR e)]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun e => ?_)
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (f := fun skS skR => k _ skS skR e)]
    exact PMF.bind_comm ..
  have henn : bfromGame O (signcryptInsiderHitExperiment q g) B true ≤
      ((2 * T : ℕ) : ℝ≥0∞) *
        bfromGame O (signcryptInsiderCdhExperiment q g T) B true := by
    simp only [bfromGame, evalAgainstOracle, signcryptInsiderHitExperiment,
      signcryptInsiderCdhExperiment, signcryptInsiderCdhSolver, run_bind, run_sample, run_pure,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine Probability.PMF.bind_apply_le_mul_bind_apply O.toPMF fun H => ?_
    rw [hreord]
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun e =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun skR => ?_
    simp only [PMF.bind_bind]
    refine Probability.PMF.bind_apply_le_mul_bind_apply _ fun a =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun skS =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun uB =>
      Probability.PMF.bind_apply_le_mul_bind_apply _ fun uT => ?_
    simpa only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind] using
      prob_trace_mem_le_pickUniform_ennreal H
        (signcryptEphEmit a (skS • g) (skR • g) (e • g) (skS • (skR • g)))
        (signcryptEphEmit_length_le a (skS • g) (skR • g) (e • g) (skS • (skR • g)))
        (isQueryBounded_signcryptInsiderBlindBody hB a skS (skS • g) (skR • g) (e • g) uB uT)
        ((e * skR) • g)
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) henn
  simpa only [Game.coe_succProbability, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hr

/-- Zero-query outsider `INT-CTXT` adversaries have zero blind static-DH hitting probability. -/
public theorem succProbability_signcryptIntCtxtHit_eq_zero_of_zero_queries
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) B) = 0 := by
  have h := succProbability_signcryptIntCtxtHit_le_cdh (q := q) (qOps := qOps) O g hB
  simp only [mul_zero, Nat.cast_zero, zero_mul] at h
  exact le_antisymm (NNReal.coe_le_coe.mp (by simpa using h)) zero_le

/-- Zero-query outsider `IND-CCA` adversaries have zero blind static-DH hitting probability. -/
public theorem succProbability_signcryptCcaHit_eq_zero_of_zero_queries
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (signcryptCcaHitExperiment q g qOps) B) = 0 := by
  have h := succProbability_signcryptCcaHit_le_cdh (q := q) (qOps := qOps) O g hB
  simp only [mul_zero, Nat.cast_zero, zero_mul] at h
  exact le_antisymm (NNReal.coe_le_coe.mp (by simpa using h)) zero_le

/-- Zero-query insider-sender adversaries have zero blind ephemeral-DH hitting probability. -/
public theorem succProbability_signcryptInsiderHit_eq_zero_of_zero_queries
    (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (g : G)
    {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) B) = 0 := by
  have h := succProbability_signcryptInsiderHit_le_cdh (q := q) O g hB
  simp only [mul_zero, Nat.cast_zero, zero_mul] at h
  exact le_antisymm (NNReal.coe_le_coe.mp (by simpa using h)) zero_le

end HitToCdh

/-! ### Presampling Bad-Triple Mass and Prime-Order CDH Calculation -/

/-- Under any injection `phi : K -> G`, the number of triples `(a, x, y)` in `Salt x K x K`
whose image `(a, phi x, phi y)` hits `proj '' fixed` is at most `fixed.card`. -/
public theorem sum_triple_mem_image_le {D Salt K G : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq G]
    (fixed : Finset D) (proj : D → Salt × G × G) {phi : K → G} (hphi : Function.Injective phi) :
    ∑ a : Salt, ∑ x : K, ∑ y : K,
        (if (a, phi x, phi y) ∈ fixed.image proj then (1 : ℝ) else 0) ≤
      (fixed.card : ℝ) := by
  classical
  let e : (Salt × K) × K ↪ Salt × G × G :=
    ⟨fun ((a, x), y) => (a, phi x, phi y), fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨hx, hy⟩
      rw [hphi hx, hphi hy]⟩
  have hsum : ∑ a : Salt, ∑ x : K, ∑ y : K,
        (if (a, phi x, phi y) ∈ fixed.image proj then (1 : ℝ) else 0) =
      (((Finset.univ : Finset ((Salt × K) × K)).filter fun t =>
        e t ∈ fixed.image proj).card : ℝ) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    simp only [Finset.sum_boole]
    rfl
  rw [hsum]
  have hsub : ((Finset.univ : Finset ((Salt × K) × K)).filter fun t =>
      e t ∈ fixed.image proj).image e ⊆ fixed.image proj := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp ht).2
  have hle : ((Finset.univ : Finset ((Salt × K) × K)).filter fun t =>
      e t ∈ fixed.image proj).card ≤ fixed.card := by
    rw [← Finset.card_image_of_injective _ e.injective]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact_mod_cast hle

/-- Exact prime-order probability that uniform `(x, y) : ZMod q x ZMod q` satisfy
`(x * y) * g = (1 : ZMod q) * g` when `k |-> k * g` is injective: equals `(q - 1) / q ^ 2`. -/
public theorem prob_mul_smul_eq_one_smul {G : Type} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [DecidableEq G] [Module (ZMod q) G] {g : G}
    (hgen : Function.Injective (fun x : ZMod q => x • g)) :
    (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (ZMod q)).bind fun y =>
        PMF.pure (decide ((x * y) • g = (1 : ZMod q) • g))) : ℝ) =
      ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hinner (x : ZMod q) :
      ∑ y : ZMod q, (if (x * y) • g = (1 : ZMod q) • g then (1 : ℝ) else 0) =
        if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · subst hx
      have h01 : (0 : G) ≠ g := fun h => zero_ne_one (hgen (by simpa using h))
      simp [h01]
    · rw [ite_eq_right hx, Finset.sum_eq_single x⁻¹]
      · simp [mul_inv_cancel₀ hx]
      · intro y _ hy
        have hne : (x * y) • g ≠ g := fun h => hy (by
          have h1 : x * y = 1 := hgen (by simpa using h)
          have := congrArg (x⁻¹ * ·) h1
          simpa [inv_mul_cancel_left₀ hx] using this)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have hpt (x y : ZMod q) :
      (PMF.pure (decide ((x * y) • g = (1 : ZMod q) • g)) true).toReal =
        if (x * y) • g = (1 : ZMod q) • g then (1 : ℝ) else 0 := by
    by_cases h : (x * y) • g = (1 : ZMod q) • g
    · simp only [h, decide_true, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one]
    · simp only [h, decide_false, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
        ENNReal.toReal_zero]
  rw [Game.coe_succProbability, Probability.PMF.bind_apply_toReal]
  simp_rw [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    ZMod.card, hpt, ← Finset.mul_sum, hinner]
  have hcard : ∑ x : ZMod q, (if x = 0 then (0 : ℝ) else 1) = ((q - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun x : ZMod q => ¬ x = 0) = Finset.univ.erase 0 := by
      ext x
      simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  rw [hcard]
  field_simp [hqpos.ne']

end Cslib.Crypto.AIROM
