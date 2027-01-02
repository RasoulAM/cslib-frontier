/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAKE.Security
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith

/-!
# Unsalted AKE Preprocessing Break and Salted-vs-Unsalted Separation

This module gives a zero-random-oracle-query preprocessing adversary against the unsalted
(`Salt = Unit`) three-Diffie-Hellman AKE using `S >= |G| ^ 4` advice bits: the advice stores the
first bit of `H((), ctx, CDH(pkA, Y), CDH(X, pkB), CDH(X, Y))` indexed by the public values
`(pkA, pkB, X, Y)`, so the adversary recognizes the real session key under every reveal pattern
(requiring no `Function.Injective` hypothesis on `k |-> k smul g`). It achieves exact session-key
advantage `1 / 2`.

Combined with `airom_saltedAKE_le_of_cdh_le` at `T = 0`, this yields the concrete separation witness
`salted_vs_unsalted_ake_separation` at `q = 3`, `G = ZMod 3`, `g = 1`, one-bit keys, `S = 81`,
`T = 0`, and `Salt = BitString 10`: `1 / 2` unsalted versus `< 1 / 4` salted. Closed `T = 1`
non-vacuity witnesses (`< 1`) cover the `BF-ROM`, `AI-ROM`, and pure-ROM bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAKE.unsaltedAKETableAdversary`: zero-RO-query preprocessing
  distinguisher against the unsalted AKE.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_unsaltedAKETableAdversary`: zero RO queries.
* `Cslib.Crypto.AIROM.SaltedAKE.advantage_unsaltedAKETableAdversary_eq`: exact advantage `1 / 2`.
* `Cslib.Crypto.AIROM.SaltedAKE.salted_vs_unsalted_ake_separation`: concrete separation witness.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted `|G| ^ 4`-Bit Table Distinguisher -/

section Table

variable {Pid G : Type} [AddCommGroup G]

private noncomputable def cdhOf (q : ℕ) [Module (ZMod q) G] (g U V : G) : G :=
  open scoped Classical in
  if h : ∃ u v : ZMod q, u • g = U ∧ v • g = V then
    let u := Classical.choose h
    let v := Classical.choose (Classical.choose_spec h)
    (u * v) • g
  else 0

private theorem cdhOf_smul {q : ℕ} [Module (ZMod q) G] (g : G) (u v : ZMod q) :
    cdhOf q g (u • g) (v • g) = u • v • g := by
  have hex : ∃ u' v' : ZMod q, u' • g = u • g ∧ v' • g = v • g := ⟨u, v, rfl, rfl⟩
  rw [cdhOf, dite_eq_left hex]
  have h1 := Classical.choose_spec hex
  obtain ⟨hu, hv⟩ := Classical.choose_spec h1
  rw [mul_smul, hv, smul_comm, hu, smul_comm]

private noncomputable def keyBit (q : ℕ) [Module (ZMod q) G] {kLen : ℕ} (g : G) (idA idB : Pid)
    (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1)) : G × G × G × G → Bool
  | (pkA, pkB, X, Y) =>
    H ((), ⟨idA, idB, pkA, pkB, X, Y⟩, cdhOf q g pkA Y, cdhOf q g X pkB, cdhOf q g X Y) 0

private noncomputable def tableAdvice [Fintype G] (q : ℕ) [Module (ZMod q) G] {kLen S : ℕ}
    (g : G) (idA idB : Pid) (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1)) :
    BitString S :=
  fun i =>
    if h : i.val < Fintype.card (G × G × G × G) then
      keyBit q g idA idB H ((Fintype.equivFin (G × G × G × G)).symm ⟨i.val, h⟩)
    else false

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) AKE using
`S >= |G| ^ 4` advice bits: it looks up the stored first key bit for the public values
`(pkA, pkB, X, Y)` and accepts iff it matches the first bit of the candidate key. -/
public noncomputable def unsaltedAKETableAdversary [Fintype G] (q : ℕ) [Module (ZMod q) G]
    {kLen S : ℕ} (g : G) (idA idB : Pid) (hS : Fintype.card (G × G × G × G) ≤ S) :
    SaltedAKEAdversary Unit Pid G q (kLen + 1) S where
  preprocess H := tableAdvice q g idA idB H
  online σ := fun ((_, ctx, _), K) =>
    let idx := Fintype.equivFin (G × G × G × G) (ctx.pkA, ctx.pkB, ctx.X, ctx.Y)
    pure (K 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩)

/-- `unsaltedAKETableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedAKETableAdversary [Fintype G] (q : ℕ)
    [Module (ZMod q) G] {kLen S : ℕ} (g : G) (idA idB : Pid)
    (hS : Fintype.card (G × G × G × G) ≤ S) :
    (unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0

private theorem tableAdvice_session [Fintype G] {q : ℕ} [Module (ZMod q) G] {kLen S : ℕ}
    (g : G) (idA idB : Pid) (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1))
    (hS : Fintype.card (G × G × G × G) ≤ S) (skA skB x y : ZMod q) :
    tableAdvice (S := S) q g idA idB H
        ⟨(Fintype.equivFin (G × G × G × G) (skA • g, skB • g, x • g, y • g)).val,
          lt_of_lt_of_le (Fintype.equivFin _ _).isLt hS⟩ =
      H (sessionInput g () idA idB (skA, skB, x, y)) 0 := by
  simp only [tableAdvice, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, keyBit,
    cdhOf_smul, sessionInput, initInput]

variable [Fintype Pid] [DecidableEq Pid] [Fintype G] [DecidableEq G]

private theorem succProb_table_real {q : ℕ} [NeZero q] [Module (ZMod q) G] {kLen S : ℕ}
    (g : G) (rev : AKEReveal) (idA idB : Pid) (hS : Fintype.card (G × G × G × G) ≤ S) :
    (Game.succProbability (saltedAKERealGame (Salt := Unit) q g rev idA idB
      (unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS)) : ℝ) = 1 := by
  have hloop (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1)) (s : AKESecrets q) :
      ProbComp.eval ((saltedAKERealLoop g rev idA idB () s
        ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).online
          ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).preprocess H))).run
        fun d => pure (H d)) = PMF.pure true := by
    obtain ⟨skA, skB, x, y⟩ := s
    simp only [saltedAKERealLoop, unsaltedAKETableAdversary, sessionView, run_bind, run_query,
      pure_bind, run_pure, ProbComp.eval_pure]
    rw [tableAdvice_session g idA idB H hS, beq_self_eq_true]
  rw [Game.coe_succProbability, saltedAKERealGame, airomGame]
  simp only [saltedAKERealExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
    hloop, PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]

private theorem succProb_table_rand {q : ℕ} [NeZero q] [Module (ZMod q) G] {kLen S : ℕ}
    (g : G) (rev : AKEReveal) (idA idB : Pid) (hS : Fintype.card (G × G × G × G) ≤ S) :
    (Game.succProbability (saltedAKERandGame (Salt := Unit) q g rev idA idB
      (unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS)) : ℝ) = 1 / 2 := by
  have hloop (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1)) (s : AKESecrets q) :
      ProbComp.eval ((saltedAKERandLoop g rev idA idB () s
        ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).online
          ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).preprocess H))).run
        fun d => pure (H d)) true = 2⁻¹ := by
    obtain ⟨skA, skB, x, y⟩ := s
    simp only [saltedAKERandLoop, unsaltedAKETableAdversary, sessionView, run_bind,
      run_sample, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    let b := tableAdvice (S := S) q g idA idB H
      ⟨(Fintype.equivFin (G × G × G × G) (skA • g, skB • g, x • g, y • g)).val,
        lt_of_lt_of_le (Fintype.equivFin _ _).isLt hS⟩
    have hbool : ∀ x y : Bool, (x == y) = decide (y = x) := by decide
    have hbeq : (fun K : BitString (kLen + 1) => PMF.pure (K 0 == b)) =
        fun K => PMF.pure (decide (b = K 0)) :=
      funext fun K => congrArg PMF.pure (hbool (K 0) b)
    rw [hbeq]
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using
      Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (kLen + 1)) (α := Bool) 0 b
  have hinner (H : SaltedAKEDomain Unit Pid G → BitString (kLen + 1)) :
      ProbComp.eval ((saltedAKERandExp q g rev idA idB
        ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).online
          ((unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS).preprocess H))).run
        fun d => pure (H d)) true = 2⁻¹ := by
    simp only [saltedAKERandExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_apply, hloop H, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability, saltedAKERandGame, airomGame, PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Unsalted AKE Session-Key Break.** Exact advantage `1 / 2` under every reveal pattern, with
zero RO queries and `S >= |G| ^ 4` advice bits. -/
public theorem advantage_unsaltedAKETableAdversary_eq {q : ℕ} [NeZero q] [Module (ZMod q) G]
    {kLen S : ℕ} (g : G) (rev : AKEReveal) (idA idB : Pid)
    (hS : Fintype.card (G × G × G × G) ≤ S) :
    (Game.advantage
      (saltedAKERealGame (Salt := Unit) q g rev idA idB
        (unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS))
      (saltedAKERandGame (Salt := Unit) q g rev idA idB
        (unsaltedAKETableAdversary (kLen := kLen) q g idA idB hS)) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, succProb_table_real g rev idA idB hS,
    succProb_table_rand g rev idA idB hS]
  norm_num

end Table

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

private theorem injective_smul_one_zmod (n : ℕ) :
    Function.Injective (fun k : ZMod n => k • (1 : ZMod n)) := fun x y h => by
  simpa only [smul_eq_mul, mul_one] using h

/-- **Salted vs. Unsalted AKE Separation Witness.** At `q = 3`, `G = ZMod 3`, `g = 1`, one-bit
keys, `S = 81`, and `T = 0`, under every reveal pattern: the unsalted AKE is broken with exact
advantage `1 / 2`, while every `(81, 0)`-`AI-ROM` adversary against `Salt = BitString 10` has
advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_ake_separation (rev : AKEReveal) :
    (∃ hS : Fintype.card (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) ≤ 81,
      (unsaltedAKETableAdversary (Pid := Unit) (kLen := 0) 3 (1 : ZMod 3) () () hS).IsQueryBounded
        0 ∧
      (Game.advantage
        (saltedAKERealGame (Salt := Unit) 3 (1 : ZMod 3) rev () ()
          (unsaltedAKETableAdversary (kLen := 0) 3 (1 : ZMod 3) () () hS))
        (saltedAKERandGame (Salt := Unit) 3 (1 : ZMod 3) rev () ()
          (unsaltedAKETableAdversary (kLen := 0) 3 (1 : ZMod 3) () () hS)) : ℝ) = 1 / 2) ∧
    ∀ A : SaltedAKEAdversary (BitString 10) Unit (ZMod 3) 3 1 81, A.IsQueryBounded 0 →
      (Game.advantage (saltedAKERealGame 3 (1 : ZMod 3) rev () () A)
        (saltedAKERandGame 3 (1 : ZMod 3) rev () () A) : ℝ) < 1 / 4 := by
  have hS : Fintype.card (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) ≤ 81 := by
    simp [Fintype.card_prod, ZMod.card]
  refine ⟨⟨hS, isQueryBounded_unsaltedAKETableAdversary _ _ _ _ hS,
    advantage_unsaltedAKETableAdversary_eq _ rev _ _ hS⟩, fun A hA => ?_⟩
  have h := airom_saltedAKE_le_of_cdh_le (1 : ZMod 3) (injective_smul_one_zmod 3) rev () () A hA
    (P := 2048) (by norm_num) (slack := 4) (by norm_num) (ε := 1) fun _ _ =>
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  have hSalt : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  refine h.trans_lt ?_
  norm_num
  linarith

/-! ### Non-Vacuity Witnesses (`T = 1`, Strictly Below `1`) -/

/-- One-query probe: queries `(salt, ctx, 1, 1, 1)` and accepts. -/
private def probeB {Salt : Type} {kLen : ℕ} : SaltedAKEOnline Salt Unit (ZMod 2) 2 kLen :=
  fun ((salt, ctx, _), _) => ProbOracleComp.query (salt, ctx, 1, 1, 1) >>= fun _ => pure true

private theorem isQueryBounded_probeB {Salt : Type} {kLen : ℕ}
    (c : AKEView Salt Unit (ZMod 2) 2 × BitString kLen) :
    (probeB c).IsQueryBounded 1 :=
  (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem eval_akeToCDH_probeB {Salt : Type} {kLen : ℕ}
    (rev : AKEReveal) (c : Salt × ZMod 2 × ZMod 2)
    (H : SaltedAKEDomain Salt Unit (ZMod 2) → BitString kLen) :
    ProbComp.eval ((akeToCDH (1 : ZMod 2) rev () () 1 (probeB (Salt := Salt) (kLen := kLen))
      c).run fun d => pure (H d)) = PMF.pure 1 := by
  obtain ⟨salt, U, V⟩ := c
  have hpick (ctx : AKECtx Unit (ZMod 2)) (i : Fin 1) :
      ([((salt, ctx, 1, 1, 1) : SaltedAKEDomain Salt Unit (ZMod 2))].map rev.pick).getD i.val 0 =
        1 := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases rev with
    | bothStatic => rfl
    | initStaticRespEph => rfl
    | initEphRespStatic => rfl
  have hsim (ctx : AKECtx Unit (ZMod 2)) (r : ZMod 2 × ZMod 2) (K : BitString kLen) :
      (ProbOracleComp.simulateState (OracleComp.traceHandler
        (ProbOracleComp.query
          (spec := fun _ : SaltedAKEDomain Salt Unit (ZMod 2) => BitString kLen))
        (fun d _ => [d])) (probeB ((salt, ctx, r), K))).run [] =
        ProbOracleComp.query (salt, ctx, 1, 1, 1) >>= fun _ =>
          pure (true, [((salt, ctx, 1, 1, 1) : SaltedAKEDomain Salt Unit (ZMod 2))]) := by
    rw [probeB, simulateState_bind, simulateState_query, StateT.run_bind]
    simp only [StateT.run, OracleComp.traceHandler_apply, simulateState_pure,
      List.singleton_append, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
  simp only [akeToCDH, akeQueryLog, akeGuess, hsim, map_eq_pure_bind, bind_assoc, pure_bind,
    run_bind, run_sample, run_query, run_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, hpick, PMF.bind_const]

private theorem pure_decide_one_toReal (u v : ZMod 2) :
    (PMF.pure (decide ((1 : ZMod 2) = (u * v) • 1)) true).toReal =
      if u = 1 ∧ v = 1 then 1 else 0 := by
  have hd : decide ((1 : ZMod 2) = (u * v) • 1) = (decide (u = 1) && decide (v = 1)) := by
    revert u v
    decide
  rw [hd]
  by_cases hu : u = 1
  · by_cases hv : v = 1
    · simp [hu, hv, PMF.pure_apply]
    · simp [hu, hv, PMF.pure_apply]
  · simp [hu, PMF.pure_apply]

private theorem succ_cdh_const_one {Salt : Type} [Fintype Salt] [Nonempty Salt] {kLen : ℕ}
    (μ : PMF (SaltedAKEDomain Salt Unit (ZMod 2) → BitString kLen))
    (C : Salt × ZMod 2 × ZMod 2 →
      ProbOracleComp (fun _ : SaltedAKEDomain Salt Unit (ZMod 2) => BitString kLen) (ZMod 2))
    (hC : ∀ c (H : SaltedAKEDomain Salt Unit (ZMod 2) → BitString kLen),
      ProbComp.eval ((C c).run fun d => pure (H d)) = PMF.pure 1) :
    (Game.succProbability (evalAgainstOracle μ (saltedAKECDHExperiment 2 (1 : ZMod 2) C)) : ℝ) =
      1 / 4 := by
  have hinner (H : SaltedAKEDomain Salt Unit (ZMod 2) → BitString kLen) :
      ProbComp.eval ((saltedAKECDHExperiment 2 (1 : ZMod 2) C).run fun d => pure (H d)) =
        (PMF.uniformOfFintype (ZMod 2)).bind fun u => (PMF.uniformOfFintype (ZMod 2)).bind
          fun v => PMF.pure (decide ((1 : ZMod 2) = (u * v) • 1)) := by
    simp only [saltedAKECDHExperiment, run_bind, run_sample, run_pure, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, hC, PMF.pure_bind, PMF.bind_const]
  rw [Game.coe_succProbability, evalAgainstOracle]
  simp only [hinner, PMF.bind_const, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    pure_decide_one_toReal, ZMod.card]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  norm_num

private example (rev : AKEReveal) :
    let O : BitFixingOracle (SaltedAKEDomain (BitString 4) Unit (ZMod 2)) (BitString 2) 4 :=
      { fixed := {(fun _ => false, ⟨(), (), 0, 0, 0, 0⟩, 0, 0, 0)}, card_le := by simp,
        vals := fun _ _ => false }
    (Game.advantage (bfromGame O (saltedAKERealExp 2 (1 : ZMod 2) rev () ()) probeB)
      (bfromGame O (saltedAKERandExp 2 (1 : ZMod 2) rev () ()) probeB) : ℝ) < 1 := by
  intro O
  have hbd := bfrom_saltedAKE_le (1 : ZMod 2) (injective_smul_one_zmod 2) rev () () O probeB
    isQueryBounded_probeB
  rw [saltedAKEExtractCDHExperiment,
    succ_cdh_const_one _ _ fun c H => eval_akeToCDH_probeB rev c H] at hbd
  have hSalt : Fintype.card (BitString 4) = 2 ^ 4 := by simp [BitString]
  rw [hSalt] at hbd
  refine hbd.trans_lt ?_
  norm_num

private example (rev : AKEReveal) :
    let A : SaltedAKEAdversary (BitString 8) Unit (ZMod 2) 2 2 4 :=
      { preprocess := fun _ _ => false, online := fun _ => probeB }
    (Game.advantage (saltedAKERealGame 2 (1 : ZMod 2) rev () () A)
      (saltedAKERandGame 2 (1 : ZMod 2) rev () () A) : ℝ) < 1 := by
  intro A
  have hbd := airom_saltedAKE_le_of_cdh_le (1 : ZMod 2) (injective_smul_one_zmod 2) rev () () A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_probeB c) (P := 1024)
    (by norm_num) (slack := 4) (by norm_num) (ε := 1 / 4) fun O _ =>
      (succ_cdh_const_one O.toPMF _ fun c H =>
        eval_akeToCDH_probeB rev c H).le
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt, h2pow] at hbd
  refine hbd.trans_lt ?_
  norm_num
  linarith

private example (rev : AKEReveal) :
    let A : SaltedAKEAdversary (BitString 4) Unit (ZMod 2) 2 2 0 :=
      { preprocess := fun _ _ => false, online := fun _ => probeB }
    (Game.advantage (saltedAKERealGame 2 (1 : ZMod 2) rev () () A)
      (saltedAKERandGame 2 (1 : ZMod 2) rev () () A) : ℝ) < 1 := by
  intro A
  have hbd := rom_saltedAKE_le (1 : ZMod 2) rev () () A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_probeB c)
  rw [saltedAKEExtractCDHExperiment,
    succ_cdh_const_one _ _ fun c H => eval_akeToCDH_probeB rev c H] at hbd
  refine hbd.trans_lt ?_
  norm_num

end Cslib.Crypto.AIROM.SaltedAKE
