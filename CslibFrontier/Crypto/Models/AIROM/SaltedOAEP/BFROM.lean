/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Models.AIROM.PointReprogram
import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.HitBound
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith

/-!
# Concrete `BF-ROM` and Pure-ROM IND-CPA Bounds for Salted Two-Round OAEP

This module proves concrete `(P, T)`-`BF-ROM` and junk-free pure-ROM (`P = 0`) IND$-CPA
(real-vs-uniform ciphertext) and left-vs-right IND-CPA security bounds for salted two-round
Bellare-Rogaway OAEP over any keyed trapdoor bijection family
`f : PK -> (BitString k0 x BitString (mLen + k1)) Equiv (BitString k0 x BitString (mLen + k1))`.

Every theorem states its OWF inversion bound via `saltedOAEPOwfInvertGame` (in `BF-ROM`) or
`saltedOAEPRomOwfInvertGame` (in pure `ROM`), running the explicit trapdoor-free inverter
reduction `saltedOAEPInverter` inside `saltedOAEPOwfInvertExperiment`.

## Proof outline

1. On every `(a, pk, r)` with `(a, Sum.inl (pk, r)) not in O.fixed` (all but at most
   `P / (|Salt| * 2 ^ k0)` mass), reprogramming `G(a, pk, r)` via
   `BitFixingOracle.toPMF_bind_update_uniform` and applying `identicalUntilBad_latchHandler` +
   `uniformOfFintype_bind_add_left` reduces `RealSel` to the message-independent intermediate game
   `Mid` (with uniform `s : BitString (mLen + k1)` and `t := r + H(a, pk, s)`) up to `HitG`.
2. Because `r |-> r + H(a, pk, s)` and `f pk` are bijections, averaging `Mid` over `(r, s)` equals
   the uniform-ciphertext game `saltedOAEPUniformExperiment` identically (zero loss).
3. `saltedOAEPHitG_not_hitH_le` and `saltedOAEPHitG_and_hitH_le_owfInvert` (`SaltedOAEP.HitBound`)
   bound `HitG` by `P / (|Salt| * 2 ^ (mLen + k1)) + (2 * T) / 2 ^ k0 + Pr[OWFInvert]`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedOAEPRealSel_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedOAEPRealUniform_le`: `(P, T)`-`BF-ROM` IND$-CPA bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedOAEPLR_le`: `(P, T)`-`BF-ROM` left-vs-right IND-CPA bound.
* `Cslib.Crypto.AIROM.rom_saltedOAEPRealUniform_le`,
  `Cslib.Crypto.AIROM.rom_saltedOAEPLR_le`: junk-free pure-ROM (`P = 0`) corollaries.
* `Cslib.Crypto.AIROM.succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries`: zero-query
  OWF inversion evaluation.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Stage-1 Reprogramming and Uniform-Mid Equivalence -/

section Helpers

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}

private noncomputable def saltedOAEPFixedGBody
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (gPad : BitString (mLen + k1))
    (hFn : BitString (mLen + k1) → BitString k0) :
    ProbOracleComp (fun _ : SaltedOAEPDomain Salt PK k0 mLen k1 => SaltedOAEPOut k0 mLen k1)
      Bool := do
  match ← B ⟨a, pk, none⟩ with
  | .inr b => pure b
  | .inl (req, st) =>
    let s := saltedOAEPPad (k1 := k1) (sel req) + gPad
    saltedOAEPStage2 B a pk st (f pk (r + hFn s, s))

private theorem run_realBody_update_eq_fixedG [DecidableEq Salt] [DecidableEq PK]
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0)
    (Φ₀ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
    (gVal : SaltedOAEPOut k0 mLen k1) :
    (saltedOAEPRealBody f sel B a pk r).run
        (fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) =
      (saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
        (fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) := by
  simp only [saltedOAEPRealBody, saltedOAEPFixedGBody, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | inr b => rfl
  | inl p =>
    have hne : (a, Sum.inr (pk, saltedOAEPPad (k1 := k1) (sel p.1) + gVal.gOut)) ≠
        (a, Sum.inl (pk, r)) := fun h => by cases h
    simp only [run_bind, run_query, pure_bind, Function.update_self, Function.update_of_ne hne,
      saltedOAEPH]

private theorem bind_eval_runLog_fixedG_eq_blind
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0)
    (Φ₀ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1) :
    (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun gPad =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gPad (saltedOAEPH Φ₀ a pk)).runLog
          fun x => pure (Φ₀ x))) =
      (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runLog
          fun x => pure (Φ₀ x))) := by
  simp only [saltedOAEPFixedGBody, saltedOAEPBlindBody, runLog, runState_bind, StateT.run_bind,
    ProbComp.eval_bind]
  rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformOfFintype (BitString (mLen + k1)))]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  cases z.1 with
  | inr b => simp [runState_pure, StateT.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | inl p =>
    exact Probability.PMF.uniformOfFintype_bind_add_left (saltedOAEPPad (k1 := k1) (sel p.1))
      fun s => ProbComp.eval (((saltedOAEPStage2 B a pk p.2
        (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runState _).run z.2)

private theorem adv_unfixed_G_realSel_le
    [Fintype Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1)
    (a : Salt) (pk : PK) (r : BitString k0) (hfree : (a, Sum.inl (pk, r)) ∉ O.fixed) :
    Game.advantage
      (O.toPMF.bind fun Φ =>
        ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x)))
      (O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
          fun x => pure (Φ x))) ≤
      Game.succProbability (O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).runLog
            fun x => pure (Φ x))).map fun z => saltedOAEPHitGPred a pk r z.2) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  rw [show (O.toPMF.bind fun Φ =>
      ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x))) =
      O.toPMF.bind fun Φ₀ => (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
          fun x => pure (Function.update Φ₀ (a, Sum.inl (pk, r)) gVal x)) by
    conv_lhs => rw [← O.toPMF_bind_update_uniform hfree]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, run_realBody_update_eq_fixedG]]
  refine (Game.coe_advantage_bind_le_tsum O.toPMF _ _).trans ?_
  rw [PMF.bind_apply]
  refine tsum_le_tsum fun Φ₀ => mul_le_mul_of_nonneg_left ?_ zero_le
  have hlog := bind_eval_runLog_fixedG_eq_blind f sel B a pk r Φ₀
  have hmid : (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).run
        fun x => pure (Φ₀ x))) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk)).run
          fun x => pure (Φ₀ x)) := by
    have h1 := (congrArg (PMF.map Prod.fst) hlog).symm
    simp only [PMF.map_bind, map_fst_eval_runLog] at h1
    rw [h1, ← uniformOfFintype_map_saltedOAEPOut_gOut k0 mLen k1, PMF.bind_map]
    rfl
  have hhit : (PMF.uniformOfFintype (BitString (mLen + k1))).bind (fun s =>
      (ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ₀ a pk s, s))).runLog
        fun x => pure (Φ₀ x))).map fun z => saltedOAEPHitGPred a pk r z.2) =
      (PMF.uniformOfFintype (SaltedOAEPOut k0 mLen k1)).bind fun gVal =>
        (ProbComp.eval ((saltedOAEPFixedGBody f sel B a pk r gVal.gOut
          (saltedOAEPH Φ₀ a pk)).runLog fun x => pure (Φ₀ x))).map
            fun z => saltedOAEPHitGPred a pk r z.2 := by
    have h1 := (congrArg (PMF.map fun z => saltedOAEPHitGPred a pk r z.2) hlog).symm
    simp only [PMF.map_bind] at h1
    rw [h1, ← uniformOfFintype_map_saltedOAEPOut_gOut k0 mLen k1, PMF.bind_map]
    rfl
  rw [hmid, hhit, PMF.bind_apply]
  refine (Game.coe_advantage_bind_le_tsum _ _ _).trans <| tsum_le_tsum fun gVal =>
    mul_le_mul_of_nonneg_left ?_ zero_le
  have hpt := ENNReal.coe_le_coe.mpr (advantage_run_pointUpdate_le
    (saltedOAEPFixedGBody f sel B a pk r gVal.gOut (saltedOAEPH Φ₀ a pk))
    Φ₀ (a, Sum.inl (pk, r)) gVal)
  rwa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hpt

private theorem saltedOAEPHitG_total_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability ((PMF.uniformOfFintype Salt).bind fun a =>
      (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
        O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          (ProbComp.eval ((saltedOAEPBlindBody B a pk
            (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).map
              (fun z => saltedOAEPHitGPred a pk r z.2)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (saltedOAEPOwfInvertGame O pkGen fwd B) : ℝ) := by
  let mkGame (pred : Salt → PK → BitString k0 → BitString (mLen + k1) →
      List (SaltedOAEPDomain Salt PK k0 mLen k1 × SaltedOAEPOut k0 mLen k1) → Bool) : Game :=
    (PMF.uniformOfFintype Salt).bind fun a =>
    (ProbComp.eval pkGen).bind fun pk => (PMF.uniformOfFintype (BitString k0)).bind fun r =>
      O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        (ProbComp.eval ((saltedOAEPBlindBody B a pk
          (fwd pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).bind fun z =>
            PMF.pure (pred a pk r s z.2)
  let gNotH := mkGame fun a pk r s log =>
    saltedOAEPHitGPred a pk r log && !saltedOAEPHitHPred a pk s log
  let gAndH := mkGame fun a pk r s log =>
    saltedOAEPHitGPred a pk r log && saltedOAEPHitHPred a pk s log
  have hpart : (mkGame fun a pk r _ log => saltedOAEPHitGPred a pk r log) true ≤
      gNotH true + gAndH true :=
    Probability.PMF.bind_apply_le_add_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_le_add_on_support _ true fun pk _ =>
        Probability.PMF.bind_apply_le_add_on_support _ true fun r _ =>
          Probability.PMF.bind_apply_le_add_on_support _ true fun Φ _ =>
            Probability.PMF.bind_apply_le_add_on_support _ true fun s _ =>
              Probability.PMF.bind_apply_le_add_on_support _ true fun z _ => by
                cases hG : saltedOAEPHitGPred a pk r z.2
                · simp [hG]
                · cases hH : saltedOAEPHitHPred a pk s z.2
                  · simp [hG, hH]
                  · simp [hG, hH]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) hpart
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hreal
  simpa only [Game.coe_succProbability, mkGame, gNotH, gAndH, PMF.map, Function.comp_def] using
    hreal.trans (add_le_add (saltedOAEPHitG_not_hitH_le O pkGen fwd hB)
      (saltedOAEPHitG_and_hitH_le_owfInvert O pkGen fwd B))

private theorem avg_mid_eq_uniform
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    ((PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
      (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
        (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
          ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
            fun x => pure (Φ x))) =
      bfromGame O (saltedOAEPUniformExperiment pkGen) B := by
  simp_rw [PMF.bind_comm (PMF.uniformOfFintype (BitString k0)) O.toPMF,
    PMF.bind_comm (ProbComp.eval pkGen) O.toPMF]
  rw [PMF.bind_comm (PMF.uniformOfFintype Salt) O.toPMF]
  simp only [bfromGame, evalAgainstOracle, saltedOAEPUniformExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind O.toPMF) (funext fun Φ => congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun pk => ?_)))
  rw [PMF.bind_comm (PMF.uniformOfFintype (BitString k0))]
  have hshift (s : BitString (mLen + k1)) :
      (PMF.uniformOfFintype (BitString k0)).bind (fun r =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (r + saltedOAEPH Φ a pk s, s))).run
          fun x => pure (Φ x))) =
      (PMF.uniformOfFintype (BitString k0)).bind fun t =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x)) :=
    Probability.PMF.uniformOfFintype_bind_add_right (saltedOAEPH Φ a pk s) fun t =>
      ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x))
  simp_rw [hshift]
  rw [PMF.bind_comm]
  have hprod : ((PMF.uniformOfFintype (BitString k0)).bind fun t =>
      (PMF.uniformOfFintype (BitString (mLen + k1))).bind fun s =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk (t, s))).run fun x => pure (Φ x))) =
      (PMF.uniformOfFintype (BitString k0 × BitString (mLen + k1))).bind fun x =>
        ProbComp.eval ((saltedOAEPBlindBody B a pk (f pk x)).run fun x => pure (Φ x)) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rfl
  rw [hprod]
  exact Probability.PMF.uniformOfFintype_bind_equiv (f pk) fun y =>
    ProbComp.eval ((saltedOAEPBlindBody B a pk y).run fun x => pure (Φ x))

private theorem bfromGame_realSel_eq
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK] {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) (B : SaltedOAEPOnline Salt PK State Req k0 mLen k1) :
    bfromGame O (saltedOAEPRealSelExperiment pkGen f sel) B =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
          ProbComp.eval ((saltedOAEPRealBody f sel B a pk r).run fun x => pure (Φ x)) := by
  simp only [bfromGame, evalAgainstOracle, saltedOAEPRealSelExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm O.toPMF]
  refine congrArg (PMF.bind _) (funext fun _ => ?_)
  rw [PMF.bind_comm O.toPMF]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..)

end Helpers

/-! ### Main `BF-ROM` and Pure-ROM Bounds -/

section MainBFROM

variable {Salt PK State Req : Type} {k0 mLen k1 : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]

/-- **BF-ROM Salted OAEP Real-vs-Uniform Bound (general message selector).** -/
public theorem bfrom_saltedOAEPRealSel_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    (sel : Req → BitString mLen) {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPRealSelExperiment pkGen f sel) B)
      (bfromGame O (saltedOAEPUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (saltedOAEPOwfInvertGame O pkGen (fun pk => f pk) B) : ℝ) := by
  rw [bfromGame_realSel_eq, ← avg_mid_eq_uniform O pkGen f B]
  have h1 := bfrom_avg_salt_pk_split_fixed O pkGen (fun a pk r => (a, Sum.inl (pk, r)))
    (fun pk _ _ h => match Prod.mk.inj h with
      | ⟨ha, hp⟩ => match Prod.mk.inj (Sum.inl.inj hp) with | ⟨_, hr⟩ => Prod.ext ha hr)
    _ _
    (fun a pk r => O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
      fun s => (ProbComp.eval ((saltedOAEPBlindBody B a pk
        (f pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).map
          fun z => saltedOAEPHitGPred a pk r z.2)
    1 fun a pk r hf => by
      simpa only [one_mul] using adv_unfixed_G_realSel_le O f sel B a pk r hf
  have h2 := saltedOAEPHitG_total_le O pkGen (fun pk => f pk) hB
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_one, one_mul] at h1
  linarith

/-- **BF-ROM Salted OAEP IND$-CPA Bound** (real encryption vs. uniformly random ciphertext),
stating the OWF inversion bound via `saltedOAEPOwfInvertGame`. -/
public theorem bfrom_saltedOAEPRealUniform_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPRealExperiment pkGen f) B)
      (bfromGame O (saltedOAEPUniformExperiment pkGen) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
        ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (saltedOAEPOwfInvertGame O pkGen (fun pk => f pk) B) : ℝ) :=
  bfrom_saltedOAEPRealSel_le O pkGen f id hB

/-- **BF-ROM Salted OAEP Left-vs-Right IND-CPA Bound**, charging presampled `G`-coordinates once
and stating the OWF inversion bound via `saltedOAEPOwfInvertGame`. -/
public theorem bfrom_saltedOAEPLR_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOAEPLRExperiment pkGen f false) B)
      (bfromGame O (saltedOAEPLRExperiment pkGen f true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k0) +
        2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ (mLen + k1)) +
          ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
          (Game.succProbability (saltedOAEPOwfInvertGame O pkGen (fun pk => f pk) B) : ℝ)) := by
  have hside (side : Bool) : bfromGame O (saltedOAEPLRExperiment pkGen f side) B =
      (PMF.uniformOfFintype Salt).bind fun a => (ProbComp.eval pkGen).bind fun pk =>
        (PMF.uniformOfFintype (BitString k0)).bind fun r => O.toPMF.bind fun Φ =>
          ProbComp.eval ((saltedOAEPRealBody f (if side then Prod.snd else Prod.fst) B a pk r).run
            fun x => pure (Φ x)) := by
    cases side
    · exact bfromGame_realSel_eq O pkGen f Prod.fst B
    · exact bfromGame_realSel_eq O pkGen f Prod.snd B
  rw [hside false, hside true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := bfrom_avg_salt_pk_split_fixed O pkGen (fun a pk r => (a, Sum.inl (pk, r)))
    (fun pk _ _ h => match Prod.mk.inj h with
      | ⟨ha, hp⟩ => match Prod.mk.inj (Sum.inl.inj hp) with | ⟨_, hr⟩ => Prod.ext ha hr)
    _ _
    (fun a pk r => O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
      fun s => (ProbComp.eval ((saltedOAEPBlindBody B a pk
        (f pk (r + saltedOAEPH Φ a pk s, s))).runLog fun x => pure (Φ x))).map
          fun z => saltedOAEPHitGPred a pk r z.2)
    2 fun a pk r hf => by
      have hL := adv_unfixed_G_realSel_le O f Prod.fst B a pk r hf
      have hR := adv_unfixed_G_realSel_le O f Prod.snd B a pk r hf
      rw [Game.advantage_comm] at hR
      let mid : Game := O.toPMF.bind fun Φ => (PMF.uniformOfFintype (BitString (mLen + k1))).bind
        fun s => ProbComp.eval ((saltedOAEPBlindBody B a pk
          (f pk (r + saltedOAEPH Φ a pk s, s))).run fun x => pure (Φ x))
      refine (Game.advantage_triangle _ mid _).trans ?_
      rw [two_mul]
      exact add_le_add hL hR
  have h2 := saltedOAEPHitG_total_le O pkGen (fun pk => f pk) hB
  simp only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, NNReal.coe_ofNat] at h1
  linarith

/-- **Pure-ROM (`P = 0`) Salted OAEP IND$-CPA Bound** (junk-free, no `P`/`slack` terms). -/
public theorem rom_saltedOAEPRealUniform_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPRealExperiment pkGen f B))
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPUniformExperiment pkGen B)) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (saltedOAEPRomOwfInvertGame pkGen (fun pk => f pk) B) : ℝ) := by
  let d : SaltedOAEPOut k0 mLen k1 := ⟨fun _ => false, fun _ => false⟩
  let O₀ : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) 0 :=
    ⟨∅, le_rfl, fun _ => d⟩
  have hb := bfrom_saltedOAEPRealUniform_le O₀ pkGen f hB
  simp only [O₀, bfromGame, BitFixingOracle.toPMF_empty_eq_uniformOracle, Nat.cast_zero, zero_div,
    zero_add, saltedOAEPOwfInvertGame_empty] at hb
  exact hb

/-- **Pure-ROM (`P = 0`) Salted OAEP Left-vs-Right IND-CPA Bound** (junk-free, no `P`/`slack`). -/
public theorem rom_saltedOAEPLR_le {T : ℕ}
    (pkGen : ProbComp PK)
    (f : PK → (BitString k0 × BitString (mLen + k1)) ≃ (BitString k0 × BitString (mLen + k1)))
    {B : SaltedOAEPOnline Salt PK State (BitString mLen × BitString mLen) k0 mLen k1}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPLRExperiment pkGen f false B))
      (evalAgainstOracle (uniformOracle _ _) (saltedOAEPLRExperiment pkGen f true B)) : ℝ) ≤
      2 * (((2 * T : ℕ) : ℝ) / ((2 : ℝ) ^ k0) +
        (Game.succProbability (saltedOAEPRomOwfInvertGame pkGen (fun pk => f pk) B) : ℝ)) := by
  let d : SaltedOAEPOut k0 mLen k1 := ⟨fun _ => false, fun _ => false⟩
  let O₀ : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) 0 :=
    ⟨∅, le_rfl, fun _ => d⟩
  have hb := bfrom_saltedOAEPLR_le O₀ pkGen f hB
  simp only [O₀, bfromGame, BitFixingOracle.toPMF_empty_eq_uniformOracle, Nat.cast_zero, zero_div,
    zero_add, saltedOAEPOwfInvertGame_empty] at hb
  exact hb

/-- Any zero-query online adversary causes `saltedOAEPInverter` in `saltedOAEPOwfInvertGame` to
fail with probability `1`. -/
public theorem succProbability_saltedOAEPOwfInvert_eq_zero_of_zero_queries {P : ℕ}
    (O : BitFixingOracle (SaltedOAEPDomain Salt PK k0 mLen k1) (SaltedOAEPOut k0 mLen k1) P)
    (pkGen : ProbComp PK)
    (fwd : PK → BitString k0 × BitString (mLen + k1) → BitString k0 × BitString (mLen + k1))
    {B : SaltedOAEPOnline Salt PK State Req k0 mLen k1} (hB : ∀ c, (B c).IsQueryBounded 0) :
    Game.succProbability (saltedOAEPOwfInvertGame O pkGen fwd B) = 0 := by
  have hzero : saltedOAEPOwfInvertGame O pkGen fwd B true = 0 := by
    have hlog_run (Φ : SaltedOAEPDomain Salt PK k0 mLen k1 → SaltedOAEPOut k0 mLen k1)
        (a : Salt) (pk : PK) (y : BitString k0 × BitString (mLen + k1)) :
        ((simulateState logHandler (saltedOAEPBlindBody B a pk y)).run []).run
            (fun x => pure (Φ x)) =
          (saltedOAEPBlindBody B a pk y).runLog fun x => pure (Φ x) :=
      (run_simulateState ..).trans rfl
    simp only [saltedOAEPOwfInvertGame, bfromGame, evalAgainstOracle, saltedOAEPOwfInvertExperiment,
      saltedOAEPInverter, run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hlog_run, PMF.bind_bind, PMF.pure_bind]
    refine le_antisymm (Probability.PMF.bind_apply_le_on_support O.toPMF fun Φ _ =>
      Probability.PMF.bind_apply_le_on_support _ fun pk _ =>
        Probability.PMF.bind_apply_le_on_support _ fun x _ =>
          Probability.PMF.bind_apply_le_on_support _ fun a _ =>
            Probability.PMF.bind_apply_le_on_support _ fun z hz => ?_) zero_le
    have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      ((isQueryBounded_saltedOAEPBlindBody hB a pk (fwd pk x)).length_runLog_le _ z hz))
    rcases z with ⟨_, log⟩
    simp only at hnil
    simp [hnil, extractOAEPPreimage, run_pure, ProbComp.eval_pure]
  simp [Game.succProbability, hzero]

end MainBFROM

end Cslib.Crypto.AIROM
