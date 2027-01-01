/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith

/-!
# Concrete `BF-ROM` IND-CPA Bounds for Salted Random-Oracle PKE

This module proves concrete `(P, T)`-`BF-ROM` distinguishing bounds for the salted hashed-trapdoor
PKE scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedPKE.Defs`, reducing IND-CPA (both
real-vs-ideal / IND$-CPA and left-vs-right IND-CPA) to the blind seed-hitting and one-wayness
preimage-extraction games (`saltedPKEHitExperiment`, `saltedPKEInvertExperiment`, and the
stage-2-only split with `T / |R|`).

All bounds hold unconditionally for all `P, T : Nat`, including `P = 0`, `T = 0`, and `|Salt| = 1`.
In the left-vs-right bound, presampled triples `(a, pk, r) in O.fixed` are bounded once by `1`
before the triangle inequality through the ideal game, yielding `P / (|Salt| * |R|)` rather than
`2 * P / (|Salt| * |R|)`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedPKEIdeal_eq_uniform_of_bijective`: ideal-pad and
  uniform-ciphertext experiments coincide whenever `f pk` is bijective on the support of `pkGen`.
* `Cslib.Crypto.AIROM.bfrom_saltedPKERealSel_le`, `Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedPKERealUniform_le`: `(P, T)`-`BF-ROM` real-vs-ideal and
  real-vs-uniform bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedPKELR_le`: `(P, T)`-`BF-ROM` left-vs-right IND-CPA bound.
* `Cslib.Crypto.AIROM.succProbability_saltedPKEHit_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedPKEHit_eq_invert_of_injective`,
  `Cslib.Crypto.AIROM.succProbability_saltedPKEStage2Hit_le_invert`,
  `Cslib.Crypto.AIROM.succProbability_saltedPKEHit_le_stage2`,
  `Cslib.Crypto.AIROM.succProbability_saltedPKEHit_eq_zero_of_zero_queries`: relations between
  seed-hitting, one-wayness preimage extraction, stage-2 splitting, and the zero-query case.
* `Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedPKELR_le_invert`,
  `Cslib.Crypto.AIROM.bfrom_saltedPKERealIdeal_le_stage2`,
  `Cslib.Crypto.AIROM.bfrom_saltedPKELR_le_stage2`: one-wayness and stage-2 corollaries.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Logging and Reprogramming Helpers -/

section Helpers

variable {Salt PK R C State Req : Type} {mLen : ℕ}

private theorem run_simulateState_log {Q M α : Type}
    (p : ProbOracleComp (fun _ : Q => M) α) (H : Q → M) :
    ((simulateState saltedPKELogHandler p).run []).run (fun x => pure (H x)) =
      p.runLog fun x => pure (H x) := by
  rw [run_simulateState, runLog]
  rfl

private theorem runState_log_append {Q M α : Type} (H : Q → M)
    (p : ProbOracleComp (fun _ : Q => M) α) (l : List (Q × M)) :
    (runState p fun q log => (fun r => (r, log ++ [(q, r)])) <$> pure (H q)).run l =
      (fun z => (z.1, l ++ z.2)) <$> runLog p fun x => pure (H x) := by
  induction p generalizing l with
  | pure _ => simp [runState_pure, runLog]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change ProbComp.unifFin m >>= (fun a => (runState (cont a) _).run l) =
        (fun z => (z.1, l ++ z.2)) <$> (ProbComp.unifFin m >>= fun a => runLog (cont a) _)
      simp only [ih, map_bind]
    | inr q =>
      change (runState (cont (H q)) _).run (l ++ [(q, H q)]) =
        (fun z => (z.1, l ++ z.2)) <$> (runState (cont (H q)) _).run [(q, H q)]
      rw [ih (H q) (l ++ [(q, H q)]), ih (H q) [(q, H q)], Functor.map_map]
      simp [List.append_assoc]

private theorem bind_eval_runLog_fixedPad_eq_blind
    (sel : Req → BitString mLen) (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (y : C) (H : SaltedPKEDomain Salt PK R → BitString mLen) :
    (PMF.uniformOfFintype (BitString mLen)).bind (fun pad =>
        ProbComp.eval ((saltedPKEFixedPadBody sel B a pk y pad).runLog fun x => pure (H x))) =
      (PMF.uniformOfFintype (BitString mLen)).bind (fun u =>
        ProbComp.eval ((saltedPKEBlindBody B a pk y u).runLog fun x => pure (H x))) := by
  simp only [saltedPKEFixedPadBody, saltedPKEBlindBody, runLog, runState_bind, StateT.run_bind,
    ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (BitString mLen))]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  cases z.1 with
  | inr b => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl p =>
    exact Probability.PMF.uniformOfFintype_bind_add_left (sel p.1) fun u =>
      ProbComp.eval (((saltedPKEStage2 B a pk p.2 ⟨y, u⟩).runState _).run z.2)

private theorem run_realBody_update_eq_fixedPad
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R]
    (f : PK → R → C) (sel : Req → BitString mLen)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) (a : Salt) (pk : PK) (r : R)
    (H₀ : SaltedPKEDomain Salt PK R → BitString mLen) (pad : BitString mLen) :
    (saltedPKERealBody f sel B a pk r).run (fun x => pure (Function.update H₀ (a, pk, r) pad x)) =
      (saltedPKEFixedPadBody sel B a pk (f pk r) pad).run
        fun x => pure (Function.update H₀ (a, pk, r) pad x) := by
  simp only [saltedPKERealBody, saltedPKEFixedPadBody, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp <;> simp

private theorem adv_fixedPad_update_le
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R]
    (sel : Req → BitString mLen) (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (r : R) (y : C)
    (H₀ : SaltedPKEDomain Salt PK R → BitString mLen) (pad : BitString mLen) :
    (Game.advantage
      (ProbComp.eval ((saltedPKEFixedPadBody sel B a pk y pad).run
        fun x => pure (Function.update H₀ (a, pk, r) pad x)))
      (ProbComp.eval ((saltedPKEFixedPadBody sel B a pk y pad).run fun x => pure (H₀ x))) :
      ℝ≥0∞) ≤
      ((ProbComp.eval ((saltedPKEFixedPadBody sel B a pk y pad).runLog fun x => pure (H₀ x))).map
        fun z => z.2.any fun p => decide (p.1 = (a, pk, r))) true := by
  let prog := saltedPKEFixedPadBody sel B a pk y pad
  let bad : SaltedPKEDomain Salt PK R → BitString mLen → Bool := fun x _ => decide (x = (a, pk, r))
  have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H₀ x))
    (fun x => PMF.pure (Function.update H₀ (a, pk, r) pad x)) bad fun x _ hx => by
      have hne : x ≠ (a, pk, r) := fun h => by simp [bad, h] at hx
      simp [hne]).closeTo_run prog false).map Prod.fst
  rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
    interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
    show (fun x => PMF.pure (H₀ x)) = fun x => ProbComp.eval (pure (H₀ x)) from rfl,
    Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
    ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H₀ x)) bad prog,
    PMF.toOuterMeasure_map_apply] at hclose
  rwa [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

private theorem adv_unfixed_realSel_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [Fintype R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (f : PK → R → C) (sel : Req → BitString mLen)
    (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (r : R) (hfree : (a, pk, r) ∉ O.fixed) :
    (Game.advantage
      (O.toPMF.bind fun H =>
        ProbComp.eval ((saltedPKERealBody f sel B a pk r).run fun x => pure (H x)))
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).run fun x => pure (H x))) : ℝ≥0∞) ≤
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
        (ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).runLog fun x => pure (H x))).map
          fun z => z.2.any fun p => decide (p.1 = (a, pk, r))) true := by
  rw [show (O.toPMF.bind fun H =>
      ProbComp.eval ((saltedPKERealBody f sel B a pk r).run fun x => pure (H x))) =
      O.toPMF.bind fun H₀ => (PMF.uniformOfFintype (BitString mLen)).bind fun pad =>
        ProbComp.eval ((saltedPKEFixedPadBody sel B a pk (f pk r) pad).run
          fun x => pure (Function.update H₀ (a, pk, r) pad x)) by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_realBody_update_eq_fixedPad]]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun H₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  have hlog := bind_eval_runLog_fixedPad_eq_blind sel B a pk (f pk r) H₀
  have hideal := (congrArg (PMF.map Prod.fst) hlog).symm
  simp only [PMF.map_bind, map_fst_eval_runLog] at hideal
  have hhit := congrArg (PMF.map fun z => z.2.any fun p => decide (p.1 = (a, pk, r))) hlog
  simp only [PMF.map_bind] at hhit
  rw [hideal, ← hhit, PMF.bind_apply]
  exact (Game.coe_advantage_bind_le_tsum _ _ _).trans <| tsum_le_tsum fun pad =>
    mul_le_mul_of_nonneg_left (adv_fixedPad_update_le sel B a pk r (f pk r) H₀ pad) zero_le

private theorem card_fixed_slice_le
    [Fintype Salt] [DecidableEq Salt] [DecidableEq PK] [Fintype R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P) (pk : PK) :
    ∑ a : Salt, ∑ r : R, (if (a, pk, r) ∈ O.fixed then (1 : ℝ≥0∞) else 0) ≤ (P : ℝ≥0∞) := by
  let s := (O.fixed.filter fun p => p.2.1 = pk).image fun p => (p.1, p.2.2)
  have heq : ∑ a : Salt, ∑ r : R, (if (a, pk, r) ∈ O.fixed then (1 : ℝ≥0∞) else 0) = s.card := by
    rw [← Fintype.sum_prod_type',
      show (s.card : ℝ≥0∞) = ∑ p : Salt × R, if p ∈ s then (1 : ℝ≥0∞) else 0 by simp]
    refine Finset.sum_congr rfl fun ⟨a, r⟩ _ => ?_
    have hm : (a, pk, r) ∈ O.fixed ↔ (a, r) ∈ s := by simp [s]
    simp [hm]
  rw [heq]
  exact Nat.cast_le.mpr (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans O.card_le))

private theorem bad_fixed_mass_le [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) :
    let μ := (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype Salt).bind fun a =>
      (PMF.uniformOfFintype R).bind fun r => PMF.pure (a, pk, r)
    open scoped Classical in (μ.bind fun p => PMF.pure (decide (p ∈ O.fixed))) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)) := by
  classical
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply]
  have hpk_le (pk : PK) : ∑' a : Salt, (Fintype.card Salt : ℝ≥0∞)⁻¹ *
      ∑' r : R, (Fintype.card R : ℝ≥0∞)⁻¹ * PMF.pure (decide ((a, pk, r) ∈ O.fixed)) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)) := by
    simp_rw [tsum_fintype, ← Finset.mul_sum]
    have hc' : ∑ a : Salt, ∑ r : R, PMF.pure (decide ((a, pk, r) ∈ O.fixed)) true ≤ (P : ℝ≥0∞) := by
      simpa only [PMF.pure_apply, Bool.true_eq, decide_eq_true_eq] using card_fixed_slice_le O pk
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' zero_le) zero_le).trans_eq ?_
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  calc _ ≤ ∑' pk : PK, ProbComp.eval pkGen pk *
        ((P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞))) :=
        tsum_le_tsum fun pk => mul_le_mul_of_nonneg_left (hpk_le pk) zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right, (ProbComp.eval pkGen).tsum_coe, one_mul]

private theorem avg_salt_pk_r_split_fixed
    [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (g₁ g₂ hit : Salt → PK → R → Game) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hfree : ∀ a pk r, (a, pk, r) ∉ O.fixed →
      (Game.advantage (g₁ a pk r) (g₂ a pk r) : ℝ≥0∞) ≤ c * hit a pk r true) :
    let avg (h : Salt → PK → R → Game) : Game := (PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype R).bind fun r => h a pk r
    (Game.advantage (avg g₁) (avg g₂) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        c.toReal * (Game.succProbability (avg hit) : ℝ) := by
  classical
  intro avg
  have hS0 : (Fintype.card Salt : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hR0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let μ := (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype Salt).bind fun a =>
    (PMF.uniformOfFintype R).bind fun r => PMF.pure (a, pk, r)
  have havg (h : Salt → PK → R → Game) : avg h = μ.bind fun p => h p.1 p.2.1 p.2.2 := by
    simp only [avg, μ, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
  have hpt (p : SaltedPKEDomain Salt PK R) :
      (Game.advantage (g₁ p.1 p.2.1 p.2.2) (g₂ p.1 p.2.1 p.2.2) : ℝ≥0∞) ≤
        PMF.pure (decide (p ∈ O.fixed)) true + c * hit p.1 p.2.1 p.2.2 true := by
    by_cases hp : p ∈ O.fixed
    · simp only [hp, decide_true, PMF.pure_apply_self]
      exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans le_self_add
    · simp only [hp, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      exact hfree p.1 p.2.1 p.2.2 hp
  have hbd : (Game.advantage (avg g₁) (avg g₂) : ℝ≥0∞) ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card R) + c * avg hit true := by
    rw [havg g₁, havg g₂, havg hit]
    refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
    refine (tsum_le_tsum fun p =>
      (mul_le_mul_of_nonneg_left (hpt p) zero_le).trans_eq (mul_add ..)).trans ?_
    rw [tsum_add, ← PMF.bind_apply]
    refine add_le_add (bad_fixed_mass_le O pkGen) ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun _ => (mul_left_comm ..).le
  have hd : (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * Fintype.card R) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (mul_ne_zero hS0 hR0)
  have hc' : c * avg hit true ≠ ⊤ := ENNReal.mul_ne_top hc (PMF.apply_ne_top _ _)
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd, hc'⟩) hbd
  rw [ENNReal.toReal_add hd hc', ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
  simpa only [ENNReal.coe_toReal, Game.coe_succProbability] using hr

private theorem bind_comm_triple {α β γ δ ε : Type}
    (μ : PMF α) (ν₁ : PMF β) (ν₂ : PMF γ) (ν₃ : PMF δ) (k : α → β → γ → δ → PMF ε) :
    (μ.bind fun h => ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => k h a b c) =
      ν₁.bind fun a => ν₂.bind fun b => ν₃.bind fun c => μ.bind fun h => k h a b c := by
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind ν₁) (funext fun _ => ?_)
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind ν₂) (funext fun _ => PMF.bind_comm ..)

private theorem findSome_preimage_eq_any
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq C]
    (f : PK → R → C) (a : Salt) (pk : PK) (y : C)
    (log : List (SaltedPKEDomain Salt PK R × BitString mLen)) :
    (match log.findSome? fun ((a', pk', r'), _) =>
        if a' = a ∧ pk' = pk ∧ f pk r' = y then some r' else none with
      | some r' => decide (f pk r' = y)
      | none => false) =
      log.any fun p => decide (p.1.1 = a ∧ p.1.2.1 = pk ∧ f pk p.1.2.2 = y) := by
  cases hf : log.findSome? (fun ((a', pk', r'), _) =>
      if a' = a ∧ pk' = pk ∧ f pk r' = y then some r' else none) with
  | some r' =>
    obtain ⟨l₁, ⟨⟨a', pk', r₀⟩, m⟩, l₂, rfl, hres, _⟩ := List.findSome?_eq_some_iff.mp hf
    dsimp only at hres
    split_ifs at hres with hcond
    cases hres
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.any_eq_true]
    exact ⟨fun _ => ⟨((a', pk', r'), m), by simp, hcond⟩, fun _ => hcond.2.2⟩
  | none =>
    symm
    refine List.any_eq_false.mpr fun ⟨⟨a', pk', r'⟩, m⟩ hp h => ?_
    have hnone := List.findSome?_eq_none_iff.mp hf ((a', pk', r'), m) hp
    obtain ⟨rfl, rfl, h3⟩ := of_decide_eq_true h
    simp [h3] at hnone

private theorem pure_any_hit_le_findSome
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R] [DecidableEq C]
    (f : PK → R → C) (a : Salt) (pk : PK) (r : R)
    (H : SaltedPKEDomain Salt PK R → BitString mLen)
    (log : List (SaltedPKEDomain Salt PK R × BitString mLen)) :
    PMF.pure (log.any fun p => decide (p.1 = (a, pk, r))) true ≤
      ProbComp.eval (((match log.findSome? fun ((a', pk', r'), _) =>
          if a' = a ∧ pk' = pk ∧ f pk r' = f pk r then some r' else none with
        | some r' => pure (decide (f pk r' = f pk r))
        | none => pure false) :
          ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool).run
        fun x => pure (H x)) true := by
  have heq : ProbComp.eval (((match log.findSome? fun ((a', pk', r'), _) =>
        if a' = a ∧ pk' = pk ∧ f pk r' = f pk r then some r' else none with
      | some r' => pure (decide (f pk r' = f pk r)) | none => pure false) :
        ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool).run
      fun x => pure (H x)) =
      PMF.pure (log.any fun p => decide (p.1.1 = a ∧ p.1.2.1 = pk ∧ f pk p.1.2.2 = f pk r)) := by
    rw [← findSome_preimage_eq_any]
    cases log.findSome? _ <;> simp [run_pure, ProbComp.eval_pure]
  rw [heq]
  by_cases hh : (log.any fun p => decide (p.1 = (a, pk, r))) = true
  · obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hh
    have hp' : p.1 = (a, pk, r) := of_decide_eq_true he
    have hi : (log.any fun q => decide (q.1.1 = a ∧ q.1.2.1 = pk ∧ f pk q.1.2.2 = f pk r)) =
        true :=
      List.any_eq_true.mpr ⟨p, hp, decide_eq_true ⟨by simp [hp'], by simp [hp'], by simp [hp']⟩⟩
    rw [hh, hi]
  · simp [Bool.eq_false_iff.mpr hh]

end Helpers

/-! ### Main `BF-ROM` Bounds and One-Wayness Relations -/

section MainBFROM

variable {Salt PK R C State Req : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R]

/-- When `f pk` is bijective on every generated public key, the ideal-pad and uniform-ciphertext
experiments induce identical `BF-ROM` games. -/
public theorem bfrom_saltedPKEIdeal_eq_uniform_of_bijective [Fintype C] [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hbij : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Bijective (f pk))
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    bfromGame O (saltedPKEIdealExperiment pkGen f) B =
      bfromGame O (saltedPKEUniformExperiment pkGen) B := by
  simp only [bfromGame, evalAgainstOracle, saltedPKEIdealExperiment, saltedPKEUniformExperiment,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun a =>
    Probability.PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_))
  have hm := Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective (f pk) (hbij pk hpk))
  let k (y : C) : Game := (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
    ProbComp.eval ((saltedPKEBlindBody B a pk y u).run fun x => pure (H x))
  simpa only [k, PMF.bind_map, Function.comp_def, Equiv.ofBijective_apply] using
    congrArg (fun ν => ν.bind k) hm

/-- **BF-ROM Real-vs-Ideal Bound (general message selector).** -/
public theorem bfrom_saltedPKERealSel_le {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C) (sel : Req → BitString mLen)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    (Game.advantage (bfromGame O (saltedPKERealSelExperiment pkGen f sel) B)
      (bfromGame O (saltedPKEIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) : ℝ) := by
  simp only [bfromGame, evalAgainstOracle, saltedPKERealSelExperiment, saltedPKEIdealExperiment,
    saltedPKEHitExperiment, run_bind, run_sample, run_pure, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, run_simulateState_log]
  simp_rw [bind_comm_triple O.toPMF]
  refine (avg_salt_pk_r_split_fixed O pkGen _ _
    (fun a pk r => O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
      (ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).runLog fun x => pure (H x))).map
        fun z => z.2.any fun p => decide (p.1 = (a, pk, r)))
    (c := 1) ENNReal.one_ne_top fun a pk r hf => ?_).trans_eq (by
      simp only [ENNReal.toReal_one, one_mul, PMF.map, Function.comp_def])
  simpa only [one_mul] using adv_unfixed_realSel_le O f sel B a pk r hf

/-- **BF-ROM Salted PKE Real-vs-Ideal IND-CPA Bound.** -/
public theorem bfrom_saltedPKERealIdeal_le {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedPKERealExperiment pkGen f) B)
      (bfromGame O (saltedPKEIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) : ℝ) :=
  bfrom_saltedPKERealSel_le O pkGen f id B

/-- **BF-ROM Salted PKE IND$-CPA Bound** (real vs. uniformly random ciphertext) for bijective `f`.
-/
public theorem bfrom_saltedPKERealUniform_le [Fintype C] [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hbij : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Bijective (f pk))
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedPKERealExperiment pkGen f) B)
      (bfromGame O (saltedPKEUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) : ℝ) := by
  rw [← bfrom_saltedPKEIdeal_eq_uniform_of_bijective O pkGen hbij B]
  exact bfrom_saltedPKERealIdeal_le O pkGen f B

/-- **BF-ROM Salted PKE Left-vs-Right IND-CPA Bound.** Presampled triples are charged only once. -/
public theorem bfrom_saltedPKELR_le {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen × BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedPKELRExperiment pkGen f false) B)
      (bfromGame O (saltedPKELRExperiment pkGen f true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) : ℝ) := by
  simp only [bfromGame, evalAgainstOracle, saltedPKELRExperiment, saltedPKERealSelExperiment,
    saltedPKEHitExperiment, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, run_simulateState_log]
  simp_rw [bind_comm_triple O.toPMF]
  refine (avg_salt_pk_r_split_fixed O pkGen _ _
    (fun a pk r => O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
      (ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).runLog fun x => pure (H x))).map
        fun z => z.2.any fun p => decide (p.1 = (a, pk, r)))
    (c := 2) ENNReal.ofNat_ne_top fun a pk r hf => ?_).trans_eq (by
      simp only [ENNReal.toReal_ofNat, PMF.map, Function.comp_def])
  have hL := adv_unfixed_realSel_le O f Prod.fst B a pk r hf
  have hR := adv_unfixed_realSel_le O f Prod.snd B a pk r hf
  rw [Game.advantage_comm] at hR
  let mid : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (BitString mLen)).bind fun u =>
    ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).run fun x => pure (H x))
  refine (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ mid _)).trans ?_
  rw [ENNReal.coe_add, two_mul]
  exact add_le_add hL hR

/-- Seed-hitting implies preimage extraction in `saltedPKEInvertExperiment`. -/
public theorem succProbability_saltedPKEHit_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) ≤
      Game.succProbability (bfromGame O (saltedPKEInvertExperiment pkGen f) B) := by
  rw [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal]
  simp only [bfromGame, evalAgainstOracle, saltedPKEHitExperiment, saltedPKEInvertExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    run_simulateState_log]
  refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun H _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun pk _ => ?_
  rw [PMF.bind_comm]
  exact Probability.PMF.bind_apply_mono_on_support _ true fun r _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun u _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun z _ =>
          pure_any_hit_le_findSome f a pk r H z.2

/-- When `f pk` is injective on the support of `pkGen`, seed-hitting and preimage extraction
coincide identically. -/
public theorem bfrom_saltedPKEHit_eq_invert_of_injective [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hinj : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Injective (f pk))
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    bfromGame O (saltedPKEHitExperiment pkGen f) B =
      bfromGame O (saltedPKEInvertExperiment pkGen f) B := by
  simp only [bfromGame, evalAgainstOracle, saltedPKEHitExperiment, saltedPKEInvertExperiment,
    run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    run_simulateState_log]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun z => ?_))))
  have heq : (z.2.any fun p => decide (p.1 = (a, pk, r))) =
      z.2.any fun p => decide (p.1.1 = a ∧ p.1.2.1 = pk ∧ f pk p.1.2.2 = f pk r) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rcases p.1 with ⟨a', pk', r'⟩
    simp [(hinj pk hpk).eq_iff]
  rw [heq, ← findSome_preimage_eq_any]
  cases z.2.findSome? _ <;> simp [run_pure, ProbComp.eval_pure]

/-- Stage-2 seed-hitting implies stage-2 preimage extraction. -/
public theorem succProbability_saltedPKEStage2Hit_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    Game.succProbability (bfromGame O (saltedPKEStage2HitExperiment pkGen f) B) ≤
      Game.succProbability (bfromGame O (saltedPKEStage2InvertExperiment pkGen f) B) := by
  rw [Game.succProbability_le_iff_apply_true_le, Game.coe_succProbability_ennreal]
  simp only [bfromGame, evalAgainstOracle, saltedPKEStage2HitExperiment,
    saltedPKEStage2InvertExperiment, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun H _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun pk _ => ?_
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun r _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun u _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun resp _ => ?_
  cases resp with
  | inr _ => exact le_rfl
  | inl p =>
    simp only [run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure, run_simulateState_log]
    exact Probability.PMF.bind_apply_mono_on_support _ true fun z _ =>
      pure_any_hit_le_findSome f a pk r H z.2

omit [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype R] [Nonempty R] in
private theorem prob_blind_hit_le_stage1_add_stage2
    (f : PK → R → C) {B : SaltedPKEOnline Salt PK R C State Req mLen}
    (a : Salt) (pk : PK) (r : R) (u : BitString mLen)
    (H : SaltedPKEDomain Salt PK R → BitString mLen) :
    ((ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).runLog fun x => pure (H x))).bind
      fun z => PMF.pure (z.2.any fun p => decide (p.1 = (a, pk, r)))) true ≤
    ((ProbComp.eval ((B (a, pk, none)).runLog fun x => pure (H x))).bind
      fun z => PMF.pure (z.2.any fun p => decide (p.1 = (a, pk, r)))) true +
    ((ProbComp.eval ((B (a, pk, none)).run fun x => pure (H x))).bind fun resp =>
      match resp with
      | .inr _ => PMF.pure false
      | .inl p => (ProbComp.eval ((B (a, pk, some (p.2, ⟨f pk r, u⟩))).runLog
          fun x => pure (H x))).bind
        fun z => PMF.pure (z.2.any fun q => decide (q.1 = (a, pk, r)))) true := by
  rw [← map_fst_eval_runLog (B (a, pk, none)) fun x => pure (H x), PMF.bind_map,
    saltedPKEBlindBody, runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun z₁ _ => ?_
  cases hresp : z₁.1 with
  | inr b => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure]
  | inl p =>
    simp only [Function.comp_def, runState_log_append, ProbComp.eval_map, PMF.bind_map,
      List.any_append]
    have hst2 : ProbComp.eval ((saltedPKEStage2 B a pk p.2 ⟨f pk r, u⟩).runLog
        fun x => pure (H x)) =
        (ProbComp.eval ((B (a, pk, some (p.2, ⟨f pk r, u⟩))).runLog fun x => pure (H x))).map
          fun z => (match z.1 with | .inr b => b | .inl _ => false, z.2) := by
      simp only [saltedPKEStage2, runLog, runState_bind, StateT.run_bind, ProbComp.eval_bind,
        PMF.map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun z => by
        cases z.1 <;> simp [runState_pure, StateT.run_pure, ProbComp.eval_pure])
    rw [hst2, hresp, PMF.bind_map, ← PMF.bind_const (ProbComp.eval _) (PMF.pure _)]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun z₂ _ => ?_
    dsimp only [Function.comp_def]
    cases (z₁.2.any fun q => decide (q.1 = (a, pk, r))) <;>
      cases (z₂.2.any fun q => decide (q.1 = (a, pk, r))) <;> simp

omit [Fintype Salt] [Nonempty Salt] [Fintype PK] in
private theorem stage1_hit_avg_le {T : ℕ}
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (H : SaltedPKEDomain Salt PK R → BitString mLen) (a : Salt) (pk : PK) :
    ((PMF.uniformOfFintype R).bind fun r =>
      (ProbComp.eval ((B (a, pk, none)).runLog fun x => pure (H x))).map
        fun z => z.2.any fun p => decide (p.1 = (a, pk, r))) true ≤
      (T : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le _ _
    ((T : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card R)) fun z hz => ?_).trans_eq (by simp [div_eq_mul_inv])
  refine (MeasureTheory.measure_mono fun r hr => by
    obtain ⟨y, hy⟩ : ∃ y, ((a, pk, r), y) ∈ z.2 := by simpa using hr
    exact List.mem_filterMap.mpr ⟨((a, pk, r), y), hy, by simp⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
      (z.2.filterMap fun p => if p.1.1 = a ∧ p.1.2.1 = pk then some p.1.2.2 else none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr ((List.length_filterMap_le ..).trans
        ((hB (a, pk, none)).length_runLog_le _ z hz))) _))

/-- **Stage-1 / Stage-2 Split.** Stage-1 queries are independent of the uniform seed `r` and hit
`(a, pk, r)` with probability at most `T / |R|`. -/
public theorem succProbability_saltedPKEHit_le_stage2 {P T : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) : ℝ) ≤
      (T : ℝ) / (Fintype.card R : ℝ) +
        (Game.succProbability (bfromGame O (saltedPKEStage2HitExperiment pkGen f) B) : ℝ) := by
  have henn : bfromGame O (saltedPKEHitExperiment pkGen f) B true ≤
      bfromGame O (saltedPKEStage2HitExperiment pkGen f) B true +
        (T : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) := by
    simp only [bfromGame, evalAgainstOracle, saltedPKEHitExperiment, saltedPKEStage2HitExperiment,
      run_bind, run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      run_simulateState_log]
    refine Probability.PMF.bind_apply_le_add_const_on_support O.toPMF true fun H _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun a _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun pk _ => ?_
    refine (Probability.PMF.bind_apply_le_add_on_support _ true fun r _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun u _ =>
        (prob_blind_hit_le_stage1_add_stage2 f a pk r u H).trans_eq (add_comm _ _)).trans
      (add_le_add (le_of_eq ?_) ?_)
    · exact congrArg (fun g : Game => g true) <|
        congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun u =>
          congrArg (PMF.bind _) (funext fun resp => by
            cases resp <;> simp [run_pure, ProbComp.eval_pure, run_simulateState_log, PMF.map,
              Function.comp_def])))
    · simpa only [PMF.bind_const, PMF.map, Function.comp_def] using stage1_hit_avg_le hB H a pk
  have hT0 : (T : ℝ≥0∞) / (Fintype.card R : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [ENNReal.toReal_add hT0 (PMF.apply_ne_top _ _), ENNReal.toReal_div,
    Game.coe_succProbability] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hT0, PMF.apply_ne_top _ _⟩)
      (henn.trans_eq (add_comm _ _))

/-- Any zero-query online adversary has zero hitting probability in `saltedPKEHitExperiment`. -/
public theorem succProbability_saltedPKEHit_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) B) = 0 := by
  have hbl (a : Salt) (pk : PK) (y : C) (u : BitString mLen) :
      (saltedPKEBlindBody B a pk y u).IsQueryBounded 0 := by
    refine (hB (a, pk, none)).bind (m := 0) fun resp => ?_
    cases resp with
    | inr b => exact .pure b 0
    | inl p =>
      exact ((hB _).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)
  have hgame : bfromGame O (saltedPKEHitExperiment pkGen f) B = PMF.pure false := by
    simp only [bfromGame, evalAgainstOracle, saltedPKEHitExperiment, run_bind, run_sample,
      run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      run_simulateState_log]
    have hz (H : SaltedPKEDomain Salt PK R → BitString mLen) (a : Salt) (pk : PK) (r : R)
        (u : BitString mLen) : ((ProbComp.eval ((saltedPKEBlindBody B a pk (f pk r) u).runLog
          fun x => pure (H x))).bind fun z => PMF.pure (z.2.any fun q =>
            decide (q.1 = (a, pk, r)))) = PMF.pure false := by
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun z h => ?_)
        |>.trans (PMF.bind_const _ _)
      have hnil := List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero ((hbl a pk (f pk r) u).length_runLog_le _ z h))
      simp [hnil]
    simp_rw [hz, PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- **BF-ROM Real-vs-Ideal One-Wayness Bound.** -/
public theorem bfrom_saltedPKERealIdeal_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedPKERealExperiment pkGen f) B)
      (bfromGame O (saltedPKEIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (Game.succProbability (bfromGame O (saltedPKEInvertExperiment pkGen f) B) : ℝ) :=
  (bfrom_saltedPKERealIdeal_le O pkGen f B).trans <| add_le_add le_rfl
    (NNReal.coe_le_coe.mpr (succProbability_saltedPKEHit_le_invert O pkGen f B))

/-- **BF-ROM Left-vs-Right One-Wayness Bound.** -/
public theorem bfrom_saltedPKELR_le_invert [DecidableEq C] {P : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen × BitString mLen) mLen) :
    (Game.advantage (bfromGame O (saltedPKELRExperiment pkGen f false) B)
      (bfromGame O (saltedPKELRExperiment pkGen f true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * (Game.succProbability (bfromGame O (saltedPKEInvertExperiment pkGen f) B) : ℝ) :=
  (bfrom_saltedPKELR_le O pkGen f B).trans <| add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (succProbability_saltedPKEHit_le_invert O pkGen f B)) zero_le_two)

/-- **BF-ROM Real-vs-Ideal Stage-2 One-Wayness Bound.** -/
public theorem bfrom_saltedPKERealIdeal_le_stage2 [DecidableEq C] {P T : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedPKERealExperiment pkGen f) B)
      (bfromGame O (saltedPKEIdealExperiment pkGen f) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (T : ℝ) / (Fintype.card R : ℝ) +
        (Game.succProbability (bfromGame O (saltedPKEStage2InvertExperiment pkGen f) B) : ℝ) := by
  have h1 := bfrom_saltedPKERealIdeal_le O pkGen f B
  have h2 := succProbability_saltedPKEHit_le_stage2 O pkGen f hB
  have h3 := NNReal.coe_le_coe.mpr (succProbability_saltedPKEStage2Hit_le_invert O pkGen f B)
  linarith

/-- **BF-ROM Left-vs-Right Stage-2 One-Wayness Bound.** -/
public theorem bfrom_saltedPKELR_le_stage2 [DecidableEq C] {P T : ℕ}
    (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedPKELRExperiment pkGen f false) B)
      (bfromGame O (saltedPKELRExperiment pkGen f true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * ((T : ℝ) / (Fintype.card R : ℝ)) +
        2 * (Game.succProbability
          (bfromGame O (saltedPKEStage2InvertExperiment pkGen f) B) : ℝ) := by
  have h1 := bfrom_saltedPKELR_le O pkGen f B
  have h2 := succProbability_saltedPKEHit_le_stage2 O pkGen f hB
  have h3 := NNReal.coe_le_coe.mpr (succProbability_saltedPKEStage2Hit_le_invert O pkGen f B)
  linarith

end MainBFROM

end Cslib.Crypto.AIROM
