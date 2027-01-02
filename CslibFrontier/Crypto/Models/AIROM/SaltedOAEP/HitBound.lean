/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
import CslibFrontier.Crypto.Models.AIROM.PointReprogram
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform

/-!
# `G`-Query Hitting Partition and OWF Extraction Helper for Salted Two-Round OAEP

Internal helper module used by `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM` (not
re-exported by the `SaltedOAEP` umbrella). It provides:

* `Cslib.Crypto.AIROM.saltedOAEPHitGPred`, `Cslib.Crypto.AIROM.saltedOAEPHitHPred`: Boolean log
  predicates checking whether a query log contains the challenge `G`-query `(a, Sum.inl (pk, r))`
  or `H`-query `(a, Sum.inr (pk, s))`.
* `Cslib.Crypto.AIROM.saltedOAEPHitG_not_hitH_le`: information-theoretic randomness-hiding bound
  `Pr[HitG and not HitH] <= P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0`.
* `Cslib.Crypto.AIROM.saltedOAEPHitG_and_hitH_le_owfInvert`: full-domain preimage extraction
  soundness `Pr[HitG and HitH] <= Pr[OWFInvert]`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Shared Helpers for `HitG` Partition and Fixed-Coordinate Mass -/

section Helpers

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}

/-- Boolean log predicate testing whether `log` contains the challenge `G`-query
`(a, Sum.inl (pk, r))`. -/
@[expose] public def saltedOAEPHitGPred [DecidableEq Salt] [DecidableEq PK] (a : Salt) (pk : PK)
    (r : BitString k0)
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1)) : Bool :=
  log.any fun p => decide (p.1 = (a, Sum.inl (pk, r)))

/-- Boolean log predicate testing whether `log` contains the challenge `H`-query
`(a, Sum.inr (pk, s))`. -/
@[expose] public def saltedOAEPHitHPred [DecidableEq Salt] [DecidableEq PK] (a : Salt) (pk : PK)
    (s : BitString (mLen + k1))
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1)) : Bool :=
  log.any fun p => decide (p.1 = (a, Sum.inr (pk, s)))

private theorem prob_runLog_hitG_not_hitH_update_le [DecidableEq Salt] [DecidableEq PK]
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) (a : Salt) (pk : PK)
    (r : BitString k0) (s : BitString (mLen + k1)) (y : BitString k0 × BitString (mLen + k1))
    (Φ₁ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (hVal : SaltedOAEPOut k0 mLen k1) :
    ((ProbComp.eval ((saltedOAEPBlindBody B a pk y).runLog
        fun x => pure (Function.update Φ₁ (a, Sum.inr (pk, s)) hVal x))).bind fun z =>
      PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) true ≤
    ((ProbComp.eval ((saltedOAEPBlindBody B a pk y).runLog fun x => pure (Φ₁ x))).bind fun z =>
      PMF.pure (saltedOAEPHitGPred a pk r z.2)) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun z => ?_
  by_cases hH : saltedOAEPHitHPred a pk s z.2 = true
  · simp [hH]
  · have hH' : ∀ p ∈ z.2, p.1 ≠ (a, Sum.inr (pk, s)) := fun p hp heq =>
      hH (List.any_eq_true.mpr ⟨p, hp, decide_eq_true heq⟩)
    rw [ProbOracleComp.eval_runLog_apply_eq_of_agree (O' := fun x => pure (Φ₁ x))
      (bad := fun q => q = (a, Sum.inr (pk, s)))
      (fun q hne => by simp [Function.update_of_ne hne]) _ hH']
    simp [Bool.eq_false_iff.mpr hH]

private theorem hitG_unfixed_H_le [DecidableEq Salt] [DecidableEq PK] {T : ℕ}
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : PK) (s : BitString (mLen + k1))
    (Φ₁ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) :
    ((PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun hVal =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk (fwd pk (r + hVal.hOut, s))).runLog
          fun x => pure (Function.update Φ₁ (a, Sum.inr (pk, s)) hVal x))).bind fun z =>
            PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) true ≤
      ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
  let runAt (t : BitString k0) :=
    ProbComp.eval ((saltedOAEPBlindBody B a pk (fwd pk (t, s))).runLog fun x => pure (Φ₁ x))
  refine (Probability.PMF.bind_apply_mono_on_support _ true
    (g := fun hVal => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
      (runAt (r + hVal.hOut)).bind fun z => PMF.pure (saltedOAEPHitGPred a pk r z.2))
    fun hVal _ => Probability.PMF.bind_apply_mono_on_support _ true fun r _ =>
      prob_runLog_hitG_not_hitH_update_le B a pk r s (fwd pk (r + hVal.hOut, s)) Φ₁ hVal).trans ?_
  have hshift (hVal : SaltedOAEPOut k0 mLen k1) :
      (PMF.uniformOfFintype (BitString k0)).bind (fun r =>
        (runAt (r + hVal.hOut)).bind fun z => PMF.pure (saltedOAEPHitGPred a pk r z.2)) =
      (PMF.uniformOfFintype (BitString k0)).bind fun t =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2) := by
    simpa only [BitString.add_cancel_right] using
      Probability.PMF.uniformOfFintype_bind_add_right hVal.hOut fun t =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2)
  simp_rw [hshift]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun t _ => ?_
  have hmarg : (PMF.uniformOfFintype (BitString k0)).bind (fun r' =>
      (runAt t).map fun z => saltedOAEPHitGPred a pk r' z.2) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun hVal =>
        (runAt t).bind fun z => PMF.pure (saltedOAEPHitGPred a pk (t + hVal.hOut) z.2) := by
    rw [← Probability.PMF.uniformOfFintype_bind_add_left t
        (fun r' => (runAt t).map fun z => saltedOAEPHitGPred a pk r' z.2),
      ← uniformOfFintype_map_saltedOAEPOut_hOut k0 mLen k1, PMF.bind_map]
    rfl
  rw [← hmarg]
  refine (Probability.PMF.bind_uniformOfFintype_map_true_le _ _
    (((2 * T : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card (BitString k0))) fun z hz => ?_).trans_eq
    (by simp [div_eq_mul_inv])
  exact (MeasureTheory.measure_mono fun r' hr' => by
    obtain ⟨out, hout⟩ : ∃ out, ((a, Sum.inl (pk, r')), out) ∈ z.2 := by
      simpa [saltedOAEPHitGPred] using hr'
    exact List.mem_filterMap.mpr ⟨((a, Sum.inl (pk, r')), out), hout, by simp⟩).trans
    ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le
      (z.2.filterMap fun
        | ((a', Sum.inl (pk', r')), _) => if a' = a ∧ pk' = pk then some r' else none
        | _ => none)).trans
      (mul_le_mul_left (Nat.cast_le.mpr ((List.length_filterMap_le ..).trans
        ((isQueryBounded_saltedOAEPBlindBody hB a pk (fwd pk (t, s))).length_runLog_le
          _ z hz))) _))

/-- Information-theoretic randomness-hiding bound on `HitG and not HitH`:
`Pr[HitG and not HitH] <= P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0`. -/
public theorem saltedOAEPHitG_not_hitH_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk
            (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) := by
  let step a pk r Φ s :=
    (ProbComp.eval ((saltedOAEPBlindBody B a pk (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog
      fun x => pure (Φ x))).bind fun z =>
        PMF.pure (saltedOAEPHitGPred a pk r z.2 && !saltedOAEPHitHPred a pk s z.2)
  have hpt a pk s :
      (O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        step a pk r Φ s) true ≤
      PMF.pure (decide ((a, Sum.inr (pk, s)) ∈ O.fixed)) true +
        ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
    by_cases hf : (a, Sum.inr (pk, s)) ∈ O.fixed
    · simp only [hf, decide_true, PMF.pure_apply_self]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [hf, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      conv_lhs => rw [← O.toPMF_bind_update_uniform hf]
      simp only [step, PMF.bind_bind, PMF.bind_map, Function.comp_def, saltedOAEPH,
        Function.update_self]
      exact Probability.PMF.bind_apply_le_on_support O.toPMF fun Φ₁ _ =>
        hitG_unfixed_H_le fwd hB a pk s Φ₁
  have henn : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s => step a pk r Φ s) true ≤
      (P : ℝ≥0∞) / ((Fintype.card Salt : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ k0) := by
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (BitString k0)) O.toPMF,
      PMF.bind_comm (PMF.uniformOfFintype (BitString k0)) (PMF.uniformOfFintype _),
      PMF.bind_comm O.toPMF (PMF.uniformOfFintype (BitString (mLen + k1)))]
    refine (Probability.PMF.bind_apply_le_add_const_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun pk _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun s _ => hpt a pk s).trans
      (add_le_add ?_ le_rfl)
    have hmass := ENNReal.coe_le_coe.mpr (badFixedMassEmb_le O pkGen
      (fun a pk s => (a, Sum.inr (pk, s)))
      fun pk _ _ h => match Prod.mk.inj h with
        | ⟨ha, hp⟩ => match Prod.mk.inj (Sum.inr.inj hp) with | ⟨_, hs⟩ => Prod.ext ha hs)
    have hS0 : (Fintype.card Salt : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hB0 : (Fintype.card (BitString (mLen + k1)) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (mul_ne_zero hS0 hB0),
      ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_natCast, ENNReal.coe_natCast] at hmass
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using hmass
  have hd1 := ENNReal.div_ne_top (ENNReal.natCast_ne_top P)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Salt)))
      (show (2 : ℝ≥0∞) ^ (mLen + k1) ≠ 0 by positivity))
  have hd2 := ENNReal.div_ne_top (ENNReal.natCast_ne_top (2 * T))
    (show (2 : ℝ≥0∞) ^ k0 ≠ 0 by positivity)
  simpa only [step, Game.coe_succProbability, ENNReal.toReal_add hd1 hd2, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hd1, hd2⟩) henn

private theorem exists_extract_of_hitG_and_hitH [DecidableEq Salt] [DecidableEq PK]
    (fwd : BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (a : Salt) (pk : PK) (t : BitString k0) (s : BitString (mLen + k1))
    (log : List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1))
    (hlog : ∀ e ∈ log, e.2 = Φ e.1)
    (hG : saltedOAEPHitGPred a pk (t + saltedOAEPH Φ a pk s) log = true)
    (hH : saltedOAEPHitHPred a pk s log = true) :
    ∃ x', extractOAEPPreimage fwd a pk (fwd (t, s)) log = some x' ∧ fwd x' = fwd (t, s) := by
  obtain ⟨e₁, he₁, hq₁⟩ := List.any_eq_true.mp hG
  obtain ⟨e₂, he₂, hq₂⟩ := List.any_eq_true.mp hH
  have heq₁ : e₁.1 = (a, Sum.inl (pk, t + saltedOAEPH Φ a pk s)) := of_decide_eq_true hq₁
  have heq₂ : e₂.1 = (a, Sum.inr (pk, s)) := of_decide_eq_true hq₂
  have hout₂ : e₂.2 = Φ (a, Sum.inr (pk, s)) := heq₂ ▸ hlog e₂ he₂
  cases hex : extractOAEPPreimage fwd a pk (fwd (t, s)) log with
  | some x' =>
    obtain ⟨_, ⟨⟨a₁, q₁⟩, _⟩, _, _, houter, _⟩ := List.findSome?_eq_some_iff.mp hex
    rcases q₁ with ⟨pk₁, r'⟩ | _
    · dsimp only at houter
      split_ifs at houter
      obtain ⟨_, ⟨⟨a₂, q₂⟩, outH⟩, _, _, hinner, _⟩ := List.findSome?_eq_some_iff.mp houter
      rcases q₂ with _ | ⟨pk₂, s'⟩
      · simp at hinner
      · dsimp only at hinner
        split_ifs at hinner with hc₂
        cases hinner
        obtain ⟨_, _, hfwd⟩ := hc₂
        exact ⟨_, rfl, hfwd⟩
    · simp at houter
  | none =>
    have hnone₁ := List.findSome?_eq_none_iff.mp hex e₁ he₁
    rcases e₁ with ⟨q₁, out₁⟩
    dsimp only at heq₁
    subst heq₁
    simp only [and_self, ↓reduceIte] at hnone₁
    have hnone₂ := List.findSome?_eq_none_iff.mp hnone₁ e₂ he₂
    rcases e₂ with ⟨q₂, out₂⟩
    dsimp only at heq₂ hout₂
    subst heq₂
    have hval : (t + saltedOAEPH Φ a pk s) + out₂.hOut = t := by
      rw [hout₂, saltedOAEPH, BitString.add_cancel_right]
    simp [hval] at hnone₂

/-- Full-domain preimage extraction soundness on `HitG and HitH`:
`Pr[HitG and HitH] <= Pr[OWFInvert]`. -/
public theorem saltedOAEPHitG_and_hitH_le_owfInvert
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk
            (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) : ℝ) ≤
      (Game.succProbability (saltedOAEPOwfInvertGame O pkGen fwd B) : ℝ) := by
  have henn : ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk
            (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).bind fun z =>
              PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) true ≤
      saltedOAEPOwfInvertGame O pkGen fwd B true := by
    simp_rw [PMF.bind_comm (PMF.uniformOfFintype (BitString k0)) O.toPMF,
      PMF.bind_comm (ProbComp.eval pkGen) O.toPMF]
    rw [PMF.bind_comm (PMF.uniformOfFintype Salt) O.toPMF]
    have hlog_run (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) a pk y :=
      (run_simulateState logHandler (saltedOAEPBlindBody B a pk y) []
        (fun x => pure (Φ x))).trans rfl
    simp only [saltedOAEPOwfInvertGame, bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment,
      saltedOAEPInverter, run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hlog_run, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_apply_mono_on_support O.toPMF true fun Φ _ => ?_
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun pk _ => ?_
    have hshift (a : Salt) :
        ((PMF.uniformOfFintype (BitString k0)).bind fun r =>
          (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
            (ProbComp.eval ((saltedOAEPBlindBody B a pk
              (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).bind fun z =>
                PMF.pure (saltedOAEPHitGPred a pk r z.2 && saltedOAEPHitHPred a pk s z.2)) =
        (PMF.uniformOfFintype (BitString k0 × BitString (mLen + k1))).bind fun x =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (fwd pk x)).runLog fun q => pure (Φ q))).bind
            fun z => PMF.pure (saltedOAEPHitGPred a pk (x.1 + saltedOAEPH Φ a pk x.2) z.2 &&
              saltedOAEPHitHPred a pk x.2 z.2) := by
      rw [PMF.bind_comm]
      have h1 (s : BitString (mLen + k1)) :=
        Probability.PMF.uniformOfFintype_bind_add_right (saltedOAEPH Φ a pk s) fun t =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (fwd pk (t, s))).runLog
            fun q => pure (Φ q))).bind fun z => PMF.pure
              (saltedOAEPHitGPred a pk (t + saltedOAEPH Φ a pk s) z.2 &&
                saltedOAEPHitHPred a pk s z.2)
      simp_rw [BitString.add_cancel_right] at h1
      simp_rw [h1]
      rw [PMF.bind_comm, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp_rw [PMF.bind_map]
      rfl
    simp_rw [hshift]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun z hz => ?_
    have hlog : ∀ e ∈ z.2, e.2 = Φ e.1 :=
      ProbOracleComp.forall_mem_runLog (P := fun e => e.2 = Φ e.1)
        (fun q r hr => by simpa [ProbComp.eval_pure] using hr) _ hz
    cases hG : saltedOAEPHitGPred a pk (x.1 + saltedOAEPH Φ a pk x.2) z.2
    · simp
    · cases hH : saltedOAEPHitHPred a pk x.2 z.2
      · simp
      · obtain ⟨x', hx', hfx'⟩ :=
          exists_extract_of_hitG_and_hitH (fwd pk) Φ a pk x.1 x.2 z.2 hlog hG hH
        simp [hx', hfx', run_pure, ProbComp.eval_pure]
  simpa only [Game.coe_succProbability] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) henn

end Helpers

end Cslib.Crypto.AIROM
