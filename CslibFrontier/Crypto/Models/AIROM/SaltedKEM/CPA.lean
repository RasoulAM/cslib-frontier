/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.PointReprogram
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete `BF-ROM` IND-CPA and IND$-CPA Bounds for Salted Random-Oracle KEM

This module proves concrete `(P, T)`-`BF-ROM` key-indistinguishability bounds for the plain salted
random-oracle KEM (`ct = f pk x`, `K = H (a, Sum.inl (pk, x))`) defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs`, reducing IND-CPA and IND$-CPA to the
forward-only trapdoor-free OWF preimage-extraction experiment `saltedKEMCPAOWFExperiment`.

All bounds hold unconditionally for every `P, T : Nat`, including `P = 0`, `T = 0`, and
`|Salt| = 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPAIdeal_eq_uniform`: ideal-key and uniform-`(ct, K)`
  experiments coincide identically because each `f pk : X ~ X` is a bijection.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPAHit_eq_owf`: blind seed-hitting and forward-only OWF
  preimage extraction coincide identically because each `f pk` is injective.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le`: `(P, T)`-`BF-ROM` real-vs-ideal bound in
  seed-hitting form.
* `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealIdeal_le_owf`,
  `Cslib.Crypto.AIROM.bfrom_saltedKEMCPARealUniform_le_owf`: `(P, T)`-`BF-ROM` IND-CPA and
  IND$-CPA bounds reduced to `saltedKEMCPAOWFExperiment`.
* `Cslib.Crypto.AIROM.succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries`: zero-query
  online adversaries have zero OWF extraction probability.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Reprogramming and Fixed-Coordinate Helpers -/

section Helpers

variable {Salt PK X : Type} {kLen : ℕ}

private theorem adv_unfixed_cpa_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
    {P : ℕ} (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen)
    (a : Salt) (pk : PK) (x : X) (hfree : (a, Sum.inl (pk, x)) ∉ O.fixed) :
    Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
        ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run fun q => pure (H q))) ≤
      Game.succProbability (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind
        fun u => (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).runLog fun q => pure (H q))).map
          fun z => z.2.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)))) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [show (O.toPMF.bind fun H =>
      ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q))) =
      O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
        ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run
          fun q => pure (Function.update H₀ (a, Sum.inl (pk, x)) u q)) by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_apply]
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans <| tsum_le_tsum fun u =>
    mul_le_mul_of_nonneg_left ?_ zero_le
  have hpt := ENNReal.coe_le_coe.mpr
    (advantage_run_pointUpdate_le (B ⟨a, pk, f pk x, u⟩) H₀ (a, Sum.inl (pk, x)) u)
  rwa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hpt

private theorem findKeyPreimage_eq_any
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (x : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) :
    (match saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) log with
      | some x' => decide (f pk x' = f pk x)
      | none => false) =
      log.any fun (q, _) => decide (q = (a, Sum.inl (pk, x))) := by
  cases hf : saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) log with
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
    · simp at hres
  | none =>
    symm
    refine List.any_eq_false.mpr fun ⟨q, m⟩ hp h => ?_
    have hnone := List.findSome?_eq_none_iff.mp hf (q, m) hp
    obtain rfl := of_decide_eq_true h
    simp at hnone

end Helpers

/-! ### Main `BF-ROM` IND-CPA and IND$-CPA Bounds -/

section MainCPA

variable {Salt PK X : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

omit [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [DecidableEq X] in
private theorem eval_cpaIdeal_eq_uniform (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (B : SaltedKEMCPAOnline Salt PK X kLen) (H : SaltedKEMDomain Salt PK X → BitString kLen) :
    ProbComp.eval ((saltedKEMCPAIdealExperiment pkGen f B).run fun q => pure (H q)) =
      ProbComp.eval ((saltedKEMCPAUniformExperiment pkGen B).run fun q => pure (H q)) := by
  simp only [saltedKEMCPAIdealExperiment, saltedKEMCPAUniformExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun pk => ?_))
  let k (y : X) : Game := (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
    ProbComp.eval ((B ⟨a, pk, y, u⟩).run fun q => pure (H q))
  simpa only [k, PMF.bind_map, Function.comp_def] using
    congrArg (fun ν => ν.bind k) (Probability.PMF.uniformOfFintype_map_equiv (f pk))

/-- Because `f pk : X ~ X` is a bijection for every `pk`, the ideal-key and uniform-`(ct, K)`
IND-CPA experiments induce identical `BF-ROM` games. -/
public theorem bfrom_saltedKEMCPAIdeal_eq_uniform {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B =
      bfromGame O (saltedKEMCPAUniformExperiment pkGen) B :=
  congrArg (PMF.bind O.toPMF) (funext (eval_cpaIdeal_eq_uniform pkGen f B))

/-- Because `f pk : X ~ X` is a bijection for every `pk`, the ideal-key and uniform-`(ct, K)`
`AI-ROM` IND-CPA games are identical. -/
public theorem saltedKEMCPAIdealGame_eq_uniformGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (A : SaltedKEMCPAAdversary Salt PK X kLen S) :
    saltedKEMCPAIdealGame pkGen f A = saltedKEMCPAUniformGame pkGen A :=
  congrArg (PMF.bind _)
    (funext fun H => eval_cpaIdeal_eq_uniform pkGen f (A.online (A.preprocess H)) H)

/-- Because each `f pk : X ~ X` is injective, blind seed-hitting and forward-only OWF preimage
extraction induce identical `BF-ROM` games. -/
public theorem bfrom_saltedKEMCPAHit_eq_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    bfromGame O (saltedKEMCPAHitExperiment pkGen f) B =
      bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B := by
  simp only [bfromGame, evalAgainstOracle, saltedKEMCPAHitExperiment, saltedKEMCPAOWFExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    run_simulateState_log]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun pk => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun z => ?_))))
  rw [← findKeyPreimage_eq_any f a pk x z.2]
  cases saltedKEMFindKeyPreimage (fun pk => f pk) a pk (f pk x) z.2 <;>
    simp [run_pure, ProbComp.eval_pure]

/-- **BF-ROM Salted KEM IND-CPA Bound (seed-hitting form).** -/
public theorem bfrom_saltedKEMCPARealIdeal_le {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability (bfromGame O (saltedKEMCPAHitExperiment pkGen f) B) : ℝ) := by
  simp only [bfromGame, evalAgainstOracle, saltedKEMCPARealExperiment, saltedKEMCPAIdealExperiment,
    saltedKEMCPAHitExperiment, run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, run_simulateState_log]
  simp_rw [bind_comm_triple O.toPMF]
  refine (bfrom_avg_salt_pk_split_fixed O pkGen (fun a pk x => (a, Sum.inl (pk, x)))
    (fun pk _ _ h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2.2)
    (fun a pk x => O.toPMF.bind fun H =>
      ProbComp.eval ((B ⟨a, pk, f pk x, H (a, Sum.inl (pk, x))⟩).run fun q => pure (H q)))
    (fun a pk x => O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).run fun q => pure (H q)))
    (fun a pk x => O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString kLen)).bind fun u =>
      (ProbComp.eval ((B ⟨a, pk, f pk x, u⟩).runLog fun q => pure (H q))).map
        fun z => z.2.any fun (q, _) => decide (q = (a, Sum.inl (pk, x))))
    1 fun a pk x hf => by
      simpa only [one_mul] using adv_unfixed_cpa_le O f B a pk x hf).trans_eq (by
    simp only [NNReal.coe_one, one_mul, PMF.map, Function.comp_def])

/-- **BF-ROM Salted KEM IND-CPA Bound (forward-only OWF form).** -/
public theorem bfrom_saltedKEMCPARealIdeal_le_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B) : ℝ) := by
  rw [← bfrom_saltedKEMCPAHit_eq_owf O pkGen f B]
  exact bfrom_saltedKEMCPARealIdeal_le O pkGen f B

/-- **BF-ROM Salted KEM IND$-CPA Bound (real vs. uniform `(ct, K)`, forward-only OWF form).** -/
public theorem bfrom_saltedKEMCPARealUniform_le_owf {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    (Game.advantage (bfromGame O (saltedKEMCPARealExperiment pkGen f) B)
      (bfromGame O (saltedKEMCPAUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) +
        (Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) B) : ℝ) := by
  rw [← bfrom_saltedKEMCPAIdeal_eq_uniform O pkGen f B]
  exact bfrom_saltedKEMCPARealIdeal_le_owf O pkGen f B

/-- Any zero-query online IND-CPA adversary has zero OWF preimage-extraction probability. -/
public theorem succProbability_saltedKEMCPAOWF_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
    (pkGen : ProbComp PK) (fFwd : PK → X → X)
    {B : SaltedKEMCPAOnline Salt PK X kLen} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedKEMCPAOWFExperiment pkGen fFwd) B) = 0 := by
  have hgame : bfromGame O (saltedKEMCPAOWFExperiment pkGen fFwd) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedKEMCPAOWFExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, run_simulateState_log]
    have hz (H : SaltedKEMDomain Salt PK X → BitString kLen) (pk : PK) (x : X) (a : Salt)
        (u : BitString kLen) :
        ((ProbComp.eval ((B ⟨a, pk, fFwd pk x, u⟩).runLog fun q => pure (H q))).bind
          fun z => match z with
            | (_, log) =>
              ProbComp.eval ((match saltedKEMFindKeyPreimage fFwd a pk (fFwd pk x) log with
                | some x' => pure (decide (fFwd pk x' = fFwd pk x))
                | none => pure false :
                  ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool).run
                fun q => pure (H q))) = PMF.pure false := by
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z h => ?_)
        |>.trans (PMF.bind_const _ _)
      have hnil := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero ((hB ⟨a, pk, fFwd pk x, u⟩).length_runLog_le _ z h))
      simp [hnil, saltedKEMFindKeyPreimage, run_pure, ProbComp.eval_pure]
    refine (congrArg (PMF.bind O.toPMF) (funext fun H =>
      (congrArg (PMF.bind _) (funext fun pk =>
        (congrArg (PMF.bind _) (funext fun x =>
          (congrArg (PMF.bind _) (funext fun a =>
            (congrArg (PMF.bind _) (funext fun u => hz H pk x a u)).trans
              (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans
          (PMF.bind_const _ _))).trans (PMF.bind_const _ _))).trans (PMF.bind_const _ _)
  simp [hgame, Game.succProbability]

end MainCPA

end Cslib.Crypto.AIROM
