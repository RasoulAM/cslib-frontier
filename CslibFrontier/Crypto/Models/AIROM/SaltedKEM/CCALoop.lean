/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
import CslibFrontier.Crypto.Game.Mixture

/-!
# Pointwise Real-vs-Simulated Decapsulation Loop Bound for Salted Explicit-Rejection KEM

This module establishes the per-oracle (`H`-pointwise) comparison between the real trapdoor
decapsulation loop `saltedKEMCCARealLoop` and the trapdoor-free query-log simulator
`saltedKEMCCASimLoop`, bounding their distinguishing advantage by the sum over rounds `i < r` of
the per-round unlogged tag-forgery experiment `saltedKEMCCASimBadAtExperiment`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedKEMCCASimBadZeroStep`, `Cslib.Crypto.AIROM.saltedKEMCCASimDecapsCont`,
  `Cslib.Crypto.AIROM.saltedKEMCCASimBadAtExperiment`: per-round unlogged tag-forgery experiment.

## Main results

* `Cslib.Crypto.AIROM.findTagPreimage_some_spec`: any preimage recovered by
  `saltedKEMFindTagPreimage` matches `(f pk).symm c` and occurred in the adversary's query log.
* `Cslib.Crypto.AIROM.adv_realLoop_simLoop_le`: pointwise in `H`, the gap between
  `saltedKEMCCARealLoop` and `saltedKEMCCASimLoop` is at most the sum over `i < r` of
  `Pr[(saltedKEMCCASimBadAtExperiment ... i ...).run H]`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section LoopComparison

variable {Salt PK X State : Type} {kLen : ℕ}

/-- Base step checking whether an unlogged decapsulation query carries the valid confirmation tag.
-/
@[expose] public noncomputable def saltedKEMCCASimBadZeroStep
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (ctStar : SaltedKEMCCACiphertext X kLen)
    (resp : (SaltedKEMCCACiphertext X kLen × State) ⊕ Bool)
    (log' : List (SaltedKEMDomain Salt PK X × BitString kLen)) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool :=
  match resp with
  | .inr _ => pure false
  | .inl (ct, _) =>
    if ct = ctStar then pure false
    else match saltedKEMFindTagPreimage (fun pk => f pk) a pk ct.head log' with
      | some _ => pure false
      | none =>
        ProbOracleComp.query (a, Sum.inr (pk, (f pk).symm ct.head)) >>= fun t' =>
          pure (decide (ct.tag = t'))

/-- One simulated decapsulation transition feeding the next continuation `next`. -/
@[expose] public noncomputable def saltedKEMCCASimDecapsCont
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK) (ctStar : SaltedKEMCCACiphertext X kLen)
    (next : List (SaltedKEMDomain Salt PK X × BitString kLen) →
      Option (State × Option (BitString kLen)) →
      ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool)
    (resp : (SaltedKEMCCACiphertext X kLen × State) ⊕ Bool)
    (log' : List (SaltedKEMDomain Salt PK X × BitString kLen)) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool :=
  match resp with
  | .inr _ => pure false
  | .inl (ct, st') =>
    if ct = ctStar then next log' (some (st', none))
    else match saltedKEMFindTagPreimage fFwd a pk ct.head log' with
      | some x' =>
        ProbOracleComp.query (a, Sum.inr (pk, x')) >>= fun t' =>
          if ct.tag = t' then
            ProbOracleComp.query (a, Sum.inl (pk, x')) >>= fun k => next log' (some (st', some k))
          else next log' (some (st', none))
      | none => next log' (some (st', none))

/-- Per-round unlogged tag-forgery experiment: runs the simulated decapsulation loop for `i` rounds
and checks at round `i` whether an unlogged decapsulation query has the valid tag. -/
@[expose] public noncomputable def saltedKEMCCASimBadAtExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ℕ → List (SaltedKEMDomain Salt PK X × BitString kLen) →
      Option (State × Option (BitString kLen)) →
      ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool
  | 0, log, prev =>
    (simulateState logHandler (B ⟨a, pk, ctStar, kStar, prev⟩)).run log >>= fun z =>
      saltedKEMCCASimBadZeroStep f a pk ctStar z.1 z.2
  | i + 1, log, prev =>
    (simulateState logHandler (B ⟨a, pk, ctStar, kStar, prev⟩)).run log >>= fun z =>
      saltedKEMCCASimDecapsCont (fun pk => f pk) a pk ctStar
        (saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i) z.1 z.2

/-- Any preimage found by `saltedKEMFindTagPreimage` equals `(f pk).symm c` and was logged. -/
public theorem findTagPreimage_some_spec [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK) (c : X)
    {log : List (SaltedKEMDomain Salt PK X × BitString kLen)} {x' : X}
    (h : saltedKEMFindTagPreimage (fun pk => f pk) a pk c log = some x') :
    x' = (f pk).symm c ∧ ∃ m, ((a, Sum.inr (pk, x')), m) ∈ log := by
  obtain ⟨_, ⟨q, m⟩, _, hmem, hres, _⟩ := List.findSome?_eq_some_iff.mp h
  rcases q with ⟨a', ⟨pk', x₀⟩ | ⟨pk', x₀⟩⟩
  · simp at hres
  · dsimp only at hres
    split_ifs at hres with hcond
    cases hres
    obtain ⟨ha, hpk, hfc⟩ := hcond
    exact ⟨by simp [← hfc], m, by simp [hmem, ha, hpk]⟩

private theorem adv_realLoop_simLoop_le_ennreal
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) (H : SaltedKEMDomain Salt PK X → BitString kLen) :
    ∀ (r : ℕ) (log : List (SaltedKEMDomain Salt PK X × BitString kLen))
      (prev : Option (State × Option (BitString kLen))),
      (Game.advantage
        (ProbComp.eval ((saltedKEMCCARealLoop f a pk ctStar kStar B r prev).run
          fun q => pure (H q)))
        (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ctStar kStar B r log prev).run
          fun q => pure (H q))) : ℝ≥0∞) ≤
        ∑ i ∈ Finset.range r,
          ProbComp.eval ((saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i log prev).run
            fun q => pure (H q)) true
  | 0, _, _ => by simp [saltedKEMCCARealLoop, saltedKEMCCASimLoop]
  | r + 1, log, prev => by
    rw [Finset.sum_range_succ']
    simp only [saltedKEMCCARealLoop, saltedKEMCCASimLoop, saltedKEMCCASimBadAtExperiment, run_bind,
      ProbComp.eval_bind]
    let μ := ProbComp.eval (((simulateState logHandler
      (B ⟨a, pk, ctStar, kStar, prev⟩)).run log).run fun q => pure (H q))
    let gCont i (z : ((SaltedKEMCCACiphertext X kLen × State) ⊕ Bool) × _) :=
      ProbComp.eval ((saltedKEMCCASimDecapsCont (fun pk => f pk) a pk ctStar
        (saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i) z.1 z.2).run fun q => pure (H q))
    let gZero (z : ((SaltedKEMCCACiphertext X kLen × State) ⊕ Bool) × _) :=
      ProbComp.eval ((saltedKEMCCASimBadZeroStep f a pk ctStar z.1 z.2).run fun q => pure (H q))
    rw [← map_fst_eval_run_simulateState_log (B ⟨a, pk, ctStar, kStar, prev⟩) log
      (fun q => pure (H q)), PMF.bind_map]
    have hrhs :
        (∑ i ∈ Finset.range r, (μ.bind (gCont i)) true) + (μ.bind gZero) true =
          ∑' z, μ z * ((∑ i ∈ Finset.range r, gCont i z true) + gZero z true) := by
      simp_rw [PMF.bind_apply, mul_add, Finset.mul_sum, tsum_add,
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    rw [hrhs]
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans (tsum_le_tsum fun ⟨resp, log'⟩ =>
      mul_le_mul_of_nonneg_left ?_ zero_le)
    let ih := adv_realLoop_simLoop_le_ennreal f a pk ctStar kStar B H r log'
    dsimp only [gCont, gZero, Function.comp_def]
    cases resp with
    | inr _ => simp
    | inl p =>
      rcases p with ⟨ct, st'⟩
      by_cases hct : ct = ctStar
      · simp only [saltedKEMCCASimDecapsCont, hct, ↓reduceIte]
        exact (ih _).trans le_self_add
      · simp only [saltedKEMCCASimDecapsCont, saltedKEMCCASimBadZeroStep, hct, ↓reduceIte]
        cases hf : saltedKEMFindTagPreimage (fun pk => f pk) a pk ct.head log' with
        | some x' =>
          obtain ⟨rfl, -⟩ := findTagPreimage_some_spec f a pk ct.head hf
          simp only [run_bind, run_query, pure_bind]
          split_ifs
          · simp only [run_bind, run_query, pure_bind]
            exact (ih _).trans le_self_add
          · exact (ih _).trans le_self_add
        | none =>
          simp only [run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure]
          by_cases ht : ct.tag = H (a, Sum.inr (pk, (f pk).symm ct.head))
          · simp only [ht, decide_true, PMF.pure_apply_self]
            exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_add_self
          · simp only [ht, ↓reduceIte]
            exact (ih _).trans le_self_add

/-- Pointwise in `H`, the real and simulated decapsulation loops differ by at most the sum of the
per-round unlogged tag-forgery probabilities. -/
public theorem adv_realLoop_simLoop_le [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen)
    (H : SaltedKEMDomain Salt PK X → BitString kLen) (r : ℕ) :
    (Game.advantage
      (ProbComp.eval ((saltedKEMCCARealLoop f a pk ctStar kStar B r none).run fun q => pure (H q)))
      (ProbComp.eval ((saltedKEMCCASimLoop (fun pk => f pk) a pk ctStar kStar B r [] none).run
        fun q => pure (H q))) : ℝ) ≤
      ∑ i ∈ Finset.range r,
        Pr[(saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i [] none).run
          fun q => pure (H q)] := by
  have h := adv_realLoop_simLoop_le_ennreal f a pk ctStar kStar B H r [] none
  have hne : ∑ i ∈ Finset.range r,
      ProbComp.eval ((saltedKEMCCASimBadAtExperiment f a pk ctStar kStar B i [] none).run
        fun q => pure (H q)) true ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _
  have hr := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hr
  simpa only [ENNReal.coe_toReal] using hr

end LoopComparison

end Cslib.Crypto.AIROM
