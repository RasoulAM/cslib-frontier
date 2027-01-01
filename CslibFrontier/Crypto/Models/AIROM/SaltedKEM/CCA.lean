/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCASim
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `BF-ROM` Explicit-Rejection IND-CCA and IND$-CCA Bounds for Salted KEM

This module combines the trapdoor-free decapsulation simulation bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCASim` with single/double-point reprogramming via
`BitFixingOracle.toPMF_bind_update_uniform` and `identicalUntilBad_latchHandler` to prove concrete
`(P, T)`-`BF-ROM` explicit-rejection IND$-CCA and IND-CCA bounds reduced to the forward-only
trapdoor-free OWF preimage-extraction experiment `saltedKEMCCAOWFExperiment`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedKEMCCAHit_eq_owf`: blind CCA seed-hitting and forward-only OWF
  preimage extraction coincide identically because each `f pk : X ~ X` is injective.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealUniform_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealUniform_le_owf`: `(P, T)`-`BF-ROM` IND$-CCA bounds
  (`P / |Salt| + 2 * q / 2 ^ kLen + Pr[OWF]`).
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealIdeal_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedKEMCCARealIdeal_le_owf`: `(P, T)`-`BF-ROM` IND-CCA bounds
  (`P / |Salt| + 2 * q / 2 ^ kLen + 2 * Pr[OWF]`).
* `Cslib.Crypto.AIROM.succProbability_saltedKEMCCAOWF_eq_zero_of_zero_queries`: zero-RO-query
  online adversaries have zero OWF extraction probability for every decapsulation budget `q`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Reprogramming Hops on Unfixed Salts -/

section ReprogramHops

variable {Salt PK X State : Type} {kLen : ℕ}

private theorem adv_simLoop_reprogram_le [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK) (x : X)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) (q : ℕ)
    (H₁ H₀ : SaltedKEMDomain Salt PK X → BitString kLen)
    (hagree : ∀ q', q' ≠ (a, Sum.inl (pk, x)) → q' ≠ (a, Sum.inr (pk, x)) → H₁ q' = H₀ q') :
    (Game.advantage
      (ProbComp.eval ((saltedKEMCCASimLoop fFwd a pk ctStar kStar B q [] none).run
        fun q' => pure (H₁ q')))
      (ProbComp.eval ((saltedKEMCCASimLoop fFwd a pk ctStar kStar B q [] none).run
        fun q' => pure (H₀ q'))) : ℝ≥0∞) ≤
      ((ProbComp.eval ((saltedKEMCCASimLoop fFwd a pk ctStar kStar B q [] none).runLog
        fun q' => pure (H₀ q'))).map fun z =>
          z.2.any fun (q', _) => decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x))))
        true := by
  let prog := saltedKEMCCASimLoop fFwd a pk ctStar kStar B q [] none
  let bad : SaltedKEMDomain Salt PK X → BitString kLen → Bool :=
    fun q' _ => decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun q' => PMF.pure (H₀ q'))
    (fun q' => PMF.pure (H₁ q')) bad fun q' _ hq => by
      simp only [bad, decide_eq_false_iff_not, not_or] at hq
      simp [hagree q' hq.1 hq.2]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun q' => PMF.pure (H₀ q')) = fun q' => ProbComp.eval (pure (H₀ q')) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun q' => pure (H₀ q')) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem adv_unfixed_simReal_simBlind_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ k B q [] none))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)) : ℝ≥0∞) ≤
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun t =>
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q []
            none).runLog fun q' => pure (H q'))).map fun z =>
              z.2.any fun (q', _) =>
                decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))) true := by
  have hsReal_eq : evalAgainstOracle O.toPMF
      (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
        ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
          saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ k B q [] none) =
      O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString kLen)).bind fun t =>
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none).run
            fun q' => pure (Function.update
              (Function.update H₀ (a, Sum.inr (pk, x)) t) (a, Sum.inl (pk, x)) u q')) := by
    simp only [evalAgainstOracle, run_bind, run_query, pure_bind]
    conv_lhs => rw [← O.toPMF_bind_update_uniform (hfree (Sum.inl (pk, x)))]
    conv_lhs =>
      arg 1
      rw [← O.toPMF_bind_update_uniform (hfree (Sum.inr (pk, x)))]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Function.update_self]
    refine congrArg (PMF.bind O.toPMF) (funext fun H₀ => congrArg (PMF.bind _) (funext fun t =>
      congrArg (PMF.bind _) (funext fun u => ?_)))
    have hne : (a, Sum.inr (pk, x)) ≠ (a, Sum.inl (pk, x)) := by simp
    simp [hne]
  rw [hsReal_eq]
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun t => mul_le_mul_of_nonneg_left ?_ zero_le
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  exact tsum_le_tsum fun u => mul_le_mul_of_nonneg_left
    (adv_simLoop_reprogram_le (fun pk => f pk) a pk x ⟨f pk x, t⟩ u B q _ H₀
      fun q' h1 h2 => by simp [h1, h2]) zero_le

private theorem adv_unfixed_simIdeal_simBlind_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none))
      (evalAgainstOracle O.toPMF
        (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
          ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
            saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)) : ℝ≥0∞) ≤
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun t =>
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q []
            none).runLog fun q' => pure (H q'))).map fun z =>
              z.2.any fun (q', _) =>
                decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))) true := by
  have hsIdeal_eq : evalAgainstOracle O.toPMF
      (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none) =
      O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString kLen)).bind fun t =>
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none).run
            fun q' => pure (Function.update H₀ (a, Sum.inr (pk, x)) t q')) := by
    simp only [evalAgainstOracle, run_bind, run_query, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    conv_lhs => rw [← O.toPMF_bind_update_uniform (hfree (Sum.inr (pk, x)))]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hsIdeal_eq]
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun t => mul_le_mul_of_nonneg_left ?_ zero_le
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans ?_
  rw [PMF.bind_apply]
  exact tsum_le_tsum fun u => mul_le_mul_of_nonneg_left
    (adv_simLoop_reprogram_le (fun pk => f pk) a pk x ⟨f pk x, t⟩ u B q _ H₀
      fun q' _ h2 => by simp [h2]) zero_le

private theorem coe_le_div_ennreal {g₁ g₂ : Game} {q kLen : ℕ}
    (h : (Game.advantage g₁ g₂ : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ kLen) :
    (Game.advantage g₁ g₂ : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen := by
  have hd : (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)
  rw [← ENNReal.toReal_le_toReal ENNReal.coe_ne_top hd]
  simpa only [ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] using h

private theorem eval_ccaHit_eq_map
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) :
    evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          (simulateState logHandler
            (saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)).run [] >>=
            fun (_, log) => pure (log.any fun (q', _) =>
              decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x))))) =
      O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun t =>
        (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
          (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q []
            none).runLog fun q' => pure (H q'))).map fun z =>
              z.2.any fun (q', _) =>
                decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x))) := by
  simp only [evalAgainstOracle, run_bind, run_sample, run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, run_simulateState_log, PMF.map, Function.comp_def]

private theorem adv_unfixed_ccaReal_blind_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    let gReal : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
        ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
          saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ k B q none)
    let gBlind : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none)
    let gHit : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          (simulateState logHandler
            (saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)).run [] >>=
            fun (_, log) => pure (log.any fun (q', _) =>
              decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))))
    (Game.advantage gReal gBlind : ℝ≥0∞) ≤
      2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) + gHit true := by
  intro gReal gBlind gHit
  let sReal : Game := evalAgainstOracle O.toPMF
    (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
      ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
        saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ k B q [] none)
  let sBlind : Game := evalAgainstOracle O.toPMF
    (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
      ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)
  have h1R : (Game.advantage gReal sReal : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen :=
    coe_le_div_ennreal (adv_unfixed_ccaReal_sim_le O f B a pk x hfree)
  have h1B : (Game.advantage gBlind sBlind : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen :=
    coe_le_div_ennreal (adv_unfixed_ccaBlind_sim_le O f B a pk x hfree)
  have h2R : (Game.advantage sReal sBlind : ℝ≥0∞) ≤ gHit true := by
    rw [show gHit = _ from eval_ccaHit_eq_map O f B a pk x]
    exact adv_unfixed_simReal_simBlind_le O f B a pk x hfree
  have t1 := ENNReal.coe_le_coe.mpr (Game.advantage_triangle gReal sReal gBlind)
  have t2 := ENNReal.coe_le_coe.mpr (Game.advantage_triangle sReal sBlind gBlind)
  rw [Game.advantage_comm sBlind gBlind] at t2
  rw [ENNReal.coe_add] at t1 t2
  calc (Game.advantage gReal gBlind : ℝ≥0∞)
      ≤ _ := t1.trans (add_le_add le_rfl t2)
    _ ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen + (gHit true + (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) :=
        add_le_add h1R (add_le_add h2R h1B)
    _ = 2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) + gHit true := by
        rw [two_mul]
        ac_rfl

private theorem adv_unfixed_ccaReal_ideal_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P q : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : ∀ q', (a, q') ∉ O.fixed) :
    let gReal : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
        ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
          saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ k B q none)
    let gIdeal : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none)
    let gHit : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          (simulateState logHandler
            (saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)).run [] >>=
            fun (_, log) => pure (log.any fun (q', _) =>
              decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))))
    (Game.advantage gReal gIdeal : ℝ≥0∞) ≤
      2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) + 2 * gHit true := by
  intro gReal gIdeal gHit
  let sReal : Game := evalAgainstOracle O.toPMF
    (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
      ProbOracleComp.query (a, Sum.inl (pk, x)) >>= fun k =>
        saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ k B q [] none)
  let sIdeal : Game := evalAgainstOracle O.toPMF
    (ProbOracleComp.query (a, Sum.inr (pk, x)) >>= fun t =>
      ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)
  let sBlind : Game := evalAgainstOracle O.toPMF
    (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
      ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
        saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)
  have h1R : (Game.advantage gReal sReal : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen :=
    coe_le_div_ennreal (adv_unfixed_ccaReal_sim_le O f B a pk x hfree)
  have h1I : (Game.advantage gIdeal sIdeal : ℝ≥0∞) ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen :=
    coe_le_div_ennreal (adv_unfixed_ccaIdeal_sim_le O f B a pk x hfree)
  have h2R : (Game.advantage sReal sBlind : ℝ≥0∞) ≤ gHit true := by
    rw [show gHit = _ from eval_ccaHit_eq_map O f B a pk x]
    exact adv_unfixed_simReal_simBlind_le O f B a pk x hfree
  have h2I : (Game.advantage sIdeal sBlind : ℝ≥0∞) ≤ gHit true := by
    rw [show gHit = _ from eval_ccaHit_eq_map O f B a pk x]
    exact adv_unfixed_simIdeal_simBlind_le O f B a pk x hfree
  have t1 := ENNReal.coe_le_coe.mpr (Game.advantage_triangle gReal sReal gIdeal)
  have t2 := ENNReal.coe_le_coe.mpr (Game.advantage_triangle sReal sBlind gIdeal)
  have t3 := ENNReal.coe_le_coe.mpr (Game.advantage_triangle sBlind sIdeal gIdeal)
  rw [Game.advantage_comm sBlind sIdeal, Game.advantage_comm sIdeal gIdeal] at t3
  rw [ENNReal.coe_add] at t1 t2 t3
  calc (Game.advantage gReal gIdeal : ℝ≥0∞)
      ≤ _ := t1.trans (add_le_add le_rfl (t2.trans (add_le_add le_rfl t3)))
    _ ≤ (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen +
          (gHit true + (gHit true + (q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen)) :=
        add_le_add h1R (add_le_add h2R (add_le_add h2I h1I))
    _ = 2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) + 2 * gHit true := by
        rw [two_mul, two_mul]
        ac_rfl

end ReprogramHops

/-! ### Main `BF-ROM` IND-CCA and IND$-CCA Bounds -/

section MainCCA

variable {Salt PK X State : Type} {kLen : ℕ}

private theorem findAnyPreimage_eq_any [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (x : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) :
    (match saltedKEMFindAnyPreimage (fun pk => f pk) a pk (f pk x) log with
      | some x' => decide (f pk x' = f pk x)
      | none => false) =
      log.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)) ∨ q = (a, Sum.inr (pk, x))) := by
  cases hf : saltedKEMFindAnyPreimage (fun pk => f pk) a pk (f pk x) log with
  | some x' =>
    obtain ⟨_, ⟨q, m⟩, _, hmem, hres, _⟩ := List.findSome?_eq_some_iff.mp hf
    rcases q with ⟨a', ⟨pk', x₀⟩ | ⟨pk', x₀⟩⟩
    · dsimp only at hres
      split_ifs at hres with hcond
      cases hres
      obtain ⟨ha, hpk, hfx⟩ := hcond
      have hx0 : x' = x := (f pk).injective hfx
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun _ => ⟨((a', Sum.inl (pk', x')), m), by simp [hmem], by simp [ha, hpk, hx0]⟩,
        fun _ => hfx⟩
    · dsimp only at hres
      split_ifs at hres with hcond
      cases hres
      obtain ⟨ha, hpk, hfx⟩ := hcond
      have hx0 : x' = x := (f pk).injective hfx
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun _ => ⟨((a', Sum.inr (pk', x')), m), by simp [hmem], by simp [ha, hpk, hx0]⟩,
        fun _ => hfx⟩
  | none =>
    symm
    refine List.any_eq_false.mpr fun ⟨q, m⟩ hp h => ?_
    have hnone := List.findSome?_eq_none_iff.mp hf (q, m) hp
    rcases of_decide_eq_true h with rfl | rfl <;> simp at hnone

private theorem bind_const_add_mul_le {α : Type} (μ : PMF α) (g₁ g₂ hit : α → Game)
    {constTerm c : ℝ≥0∞}
    (h : ∀ v, (Game.advantage (g₁ v) (g₂ v) : ℝ≥0∞) ≤ constTerm + c * hit v true) :
    (Game.advantage (μ.bind g₁) (μ.bind g₂) : ℝ≥0∞) ≤ constTerm + c * (μ.bind hit) true := by
  refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
  refine (tsum_le_tsum fun v =>
    (mul_le_mul_of_nonneg_left (h v) zero_le).trans_eq (mul_add ..)).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, PMF.bind_apply,
    ← ENNReal.tsum_mul_left]
  exact add_le_add le_rfl (tsum_le_tsum fun _ => (mul_left_comm ..).le)

private theorem avg_salt_split_fixed [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (g₁ g₂ hit : Salt → PK → X → Game) {constTerm c : ℝ≥0∞}
    (hconst : constTerm ≠ ⊤) (hc : c ≠ ⊤)
    (hfree : ∀ a pk x, (∀ q', (a, q') ∉ O.fixed) →
      (Game.advantage (g₁ a pk x) (g₂ a pk x) : ℝ≥0∞) ≤ constTerm + c * hit a pk x true) :
    let avg (h : Salt → PK → X → Game) : Game := (PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype X).bind fun x => h a pk x
    (Game.advantage (avg g₁) (avg g₂) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + constTerm.toReal +
        c.toReal * (Game.succProbability (avg hit) : ℝ) := by
  classical
  intro avg
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let fixedSalts : Finset Salt := O.fixed.image Prod.fst
  have hsalt_le (a : Salt) :
      (Game.advantage
        ((ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype X).bind fun x => g₁ a pk x)
        ((ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype X).bind fun x => g₂ a pk x) :
        ℝ≥0∞) ≤
        (if a ∈ fixedSalts then (1 : ℝ≥0∞) else 0) + constTerm +
          c * ((ProbComp.eval pkGen).bind fun pk =>
            (PMF.uniformOfFintype X).bind fun x => hit a pk x) true := by
    by_cases ha : a ∈ fixedSalts
    · rw [ite_eq_left ha]
      exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans
        (le_self_add.trans le_self_add)
    · rw [ite_eq_right ha, zero_add]
      have hf : ∀ q', (a, q') ∉ O.fixed := fun q' hq =>
        ha (Finset.mem_image.mpr ⟨(a, q'), hq, rfl⟩)
      exact bind_const_add_mul_le (ProbComp.eval pkGen) _ _ _ fun pk =>
        bind_const_add_mul_le (PMF.uniformOfFintype X) _ _ _ fun x => hfree a pk x hf
  have hbd : (Game.advantage (avg g₁) (avg g₂) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) + constTerm + c * avg hit true := by
    refine (Game.coe_advantage_bind_le_tsum (PMF.uniformOfFintype Salt) _ _).trans ?_
    refine (tsum_le_tsum fun a => (mul_le_mul_of_nonneg_left (hsalt_le a) zero_le).trans_eq
      (by rw [mul_add, mul_add])).trans ?_
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, (PMF.uniformOfFintype Salt).tsum_coe, one_mul]
    refine add_le_add (add_le_add ?_ le_rfl) ?_
    · rw [ENNReal.div_eq_inv_mul]
      simp only [PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_image_le.trans O.card_le)) zero_le
    · rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun _ => (mul_left_comm ..).le
  have hd : (P : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hS0
  have hc' : c * avg hit true ≠ ⊤ := ENNReal.mul_ne_top hc (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hd, hconst⟩, hc'⟩) hbd
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hd, hconst⟩) hc', ENNReal.toReal_add hd hconst,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  simpa only [ENNReal.coe_toReal, Game.coe_succProbability] using hr

private theorem eval_sample_triple_eq [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    (μ : PMF (SaltedKEMDomain Salt PK X → BitString kLen)) (pkGen : ProbComp PK)
    (body : Salt → PK → X →
      ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool) :
    evalAgainstOracle μ (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let pk ← ProbOracleComp.sample pkGen
      let x ← ProbOracleComp.sample ($ᵗ X)
      body a pk x) =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype X).bind fun x => evalAgainstOracle μ (body a pk x) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact bind_comm_triple μ _ _ _ _

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

/-- Because each `f pk : X ~ X` is injective, blind CCA seed-hitting and forward-only OWF
preimage extraction induce identical `BF-ROM` games. -/
public theorem bfrom_saltedKEMCCAHit_eq_owf {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    bfromGame O (saltedKEMCCAHitExperiment pkGen f q) B =
      bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) B := by
  simp only [bfromGame, evalAgainstOracle, saltedKEMCCAHitExperiment, saltedKEMCCAOWFExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    run_simulateState_log]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun pk => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun t => congrArg (PMF.bind _) (funext fun u =>
      congrArg (PMF.bind _) (funext fun z => ?_)))))
  rw [← findAnyPreimage_eq_any f a pk x z.2]
  cases saltedKEMFindAnyPreimage (fun pk => f pk) a pk (f pk x) z.2 <;>
    simp [run_pure, ProbComp.eval_pure]

/-- **BF-ROM Salted KEM Explicit-Rejection IND$-CCA Bound (seed-hitting form).** -/
public theorem bfrom_saltedKEMCCARealUniform_le {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    (Game.advantage (bfromGame O (saltedKEMCCARealExperiment pkGen f q) B)
      (bfromGame O (saltedKEMCCAUniformExperiment pkGen f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability (bfromGame O (saltedKEMCCAHitExperiment pkGen f q) B) : ℝ) := by
  have hunif : bfromGame O (saltedKEMCCAUniformExperiment pkGen f q) B =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype X).bind fun x => evalAgainstOracle O.toPMF
          (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
            ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
              saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none) := by
    rw [bfromGame, saltedKEMCCAUniformExperiment, eval_sample_triple_eq]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun pk => ?_))
    let k (y : X) : Game := evalAgainstOracle O.toPMF
      (ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun t =>
        ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun u =>
          saltedKEMCCARealLoop f a pk ⟨y, t⟩ u B q none)
    simpa only [k, PMF.bind_map, Function.comp_def] using
      (congrArg (fun ν => ν.bind k) (Probability.PMF.uniformOfFintype_map_equiv (f pk))).symm
  rw [hunif, bfromGame, saltedKEMCCARealExperiment, eval_sample_triple_eq,
    bfromGame, saltedKEMCCAHitExperiment, eval_sample_triple_eq]
  have hq_ne : 2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
  refine (avg_salt_split_fixed O pkGen _ _ _ hq_ne ENNReal.one_ne_top fun a pk x hf => by
    simpa only [one_mul] using adv_unfixed_ccaReal_blind_le O f B a pk x hf).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_one, one_mul, mul_div_assoc]

/-- **BF-ROM Salted KEM Explicit-Rejection IND$-CCA Bound (forward-only OWF form).** -/
public theorem bfrom_saltedKEMCCARealUniform_le_owf {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    (Game.advantage (bfromGame O (saltedKEMCCARealExperiment pkGen f q) B)
      (bfromGame O (saltedKEMCCAUniformExperiment pkGen f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) B) : ℝ) := by
  rw [← bfrom_saltedKEMCCAHit_eq_owf O pkGen f B]
  exact bfrom_saltedKEMCCARealUniform_le O pkGen f B

/-- **BF-ROM Salted KEM Explicit-Rejection IND-CCA Bound (seed-hitting form).** -/
public theorem bfrom_saltedKEMCCARealIdeal_le {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    (Game.advantage (bfromGame O (saltedKEMCCARealExperiment pkGen f q) B)
      (bfromGame O (saltedKEMCCAIdealExperiment pkGen f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        2 * (Game.succProbability (bfromGame O (saltedKEMCCAHitExperiment pkGen f q) B) : ℝ) := by
  rw [bfromGame, saltedKEMCCARealExperiment, eval_sample_triple_eq,
    bfromGame, saltedKEMCCAIdealExperiment, eval_sample_triple_eq,
    bfromGame, saltedKEMCCAHitExperiment, eval_sample_triple_eq]
  have hq_ne : 2 * ((q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ kLen) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp))
  refine (avg_salt_split_fixed O pkGen _ _ _ hq_ne ENNReal.ofNat_ne_top fun a pk x hf =>
    adv_unfixed_ccaReal_ideal_le O f B a pk x hf).trans_eq ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, mul_div_assoc]

/-- **BF-ROM Salted KEM Explicit-Rejection IND-CCA Bound (forward-only OWF form).** -/
public theorem bfrom_saltedKEMCCARealIdeal_le_owf {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    (Game.advantage (bfromGame O (saltedKEMCCARealExperiment pkGen f q) B)
      (bfromGame O (saltedKEMCCAIdealExperiment pkGen f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        2 * (Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) B) : ℝ) := by
  rw [← bfrom_saltedKEMCCAHit_eq_owf O pkGen f B]
  exact bfrom_saltedKEMCCARealIdeal_le O pkGen f B

omit [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype X] [Nonempty X] in
private theorem isQueryBounded_ccaSimLoop_zero (fFwd : PK → X → X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ (r : ℕ) (prev : Option (State × Option (BitString kLen))),
      (saltedKEMCCASimLoop fFwd a pk ctStar kStar B r [] prev).IsQueryBounded 0
  | 0, prev =>
    ((hB ⟨a, pk, ctStar, kStar, prev⟩).bind (m := 0) fun resp => by
      cases resp <;> exact .pure _ 0).mono (by omega)
  | r + 1, prev => by
    have hnil : ∀ {α : Type} {n : ℕ} (p : ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X =>
        BitString kLen) α) (_ : p.IsQueryBounded n) (_ : n = 0)
        (cont : α × List (SaltedKEMDomain Salt PK X × BitString kLen) →
          ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool),
        (∀ v, (cont (v, [])).IsQueryBounded 0) →
        ((simulateState logHandler p).run [] >>= cont).IsQueryBounded 0 := by
      intro α n p hp hn cont hcont
      induction hp with
      | pure v m => simpa [simulateState_pure, StateT.run_pure, pure_bind] using hcont v
      | liftBind q contP m hq ih =>
        cases q with
        | inl d =>
          have hm : m = 0 := by simp only [Sum.elim_inl, add_zero] at hn; exact hn
          simp only [simulateState_bind, StateT.run_bind, bind_assoc]
          exact ((IsQueryBounded.sample (ProbComp.unifFin d)).bind fun c => ih c hm).mono (by omega)
        | inr q => simp at hn
    exact hnil (B ⟨a, pk, ctStar, kStar, prev⟩) (hB _) rfl _ fun resp => by
      cases resp with
      | inr b => exact .pure b 0
      | inl p =>
        rcases p with ⟨ct, st'⟩
        by_cases hct : ct = ctStar
        · simp only [hct, ↓reduceIte]
          exact isQueryBounded_ccaSimLoop_zero fFwd a pk ctStar kStar hB r _
        · simp only [hct, ↓reduceIte, saltedKEMFindTagPreimage, List.findSome?_nil]
          exact isQueryBounded_ccaSimLoop_zero fFwd a pk ctStar kStar hB r _

/-- Any zero-RO-query online IND-CCA adversary has zero OWF preimage-extraction probability for
every decapsulation query budget `q`. -/
public theorem succProbability_saltedKEMCCAOWF_eq_zero_of_zero_queries {P q : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (fFwd : PK → X → X)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedKEMCCAOWFExperiment pkGen fFwd q) B) = 0 := by
  have hgame : bfromGame O (saltedKEMCCAOWFExperiment pkGen fFwd q) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedKEMCCAOWFExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, run_simulateState_log]
    have hz (H : SaltedKEMDomain Salt PK X → BitString kLen) (pk : PK) (x : X) (a : Salt)
        (t u : BitString kLen) :
        ((ProbComp.eval ((saltedKEMCCASimLoop fFwd a pk ⟨fFwd pk x, t⟩ u B q [] none).runLog
          fun q' => pure (H q'))).bind fun z => match z with
            | (_, log) =>
              ProbComp.eval ((match saltedKEMFindAnyPreimage fFwd a pk (fFwd pk x) log with
                | some x' => pure (decide (fFwd pk x' = fFwd pk x))
                | none => pure false :
                  ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool).run
                fun q' => pure (H q'))) = PMF.pure false := by
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z h => ?_)
        |>.trans (PMF.bind_const _ _)
      have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
        ((isQueryBounded_ccaSimLoop_zero fFwd a pk ⟨fFwd pk x, t⟩ u hB q none).length_runLog_le
          _ z h))
      simp [hnil, saltedKEMFindAnyPreimage, run_pure, ProbComp.eval_pure]
    refine (congrArg (PMF.bind O.toPMF) (funext fun H =>
      (congrArg (PMF.bind _) (funext fun pk =>
        (congrArg (PMF.bind _) (funext fun x =>
          (congrArg (PMF.bind _) (funext fun a =>
            (congrArg (PMF.bind _) (funext fun t =>
              (congrArg (PMF.bind _) (funext fun u => hz H pk x a t u)).trans
                (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
            (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
      (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

end MainCCA

end Cslib.Crypto.AIROM
