/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOT.Defs
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity

/-!
# Multi-Instance Parallel Hybrid Bound for Idealized Hidden-Preimage Salted OT

This module proves the `q`-instance parallel bound `bfrom_saltedOTMultiHiddenPreimage_le` in the
`(P, T)`-`BF-ROM` for the idealized hidden-preimage RO-masking game
`saltedOTMultiHiddenPreimageHybridExp` (NOT `saltedOTSenderRespond` in `AI-ROM`), via
`Game.advantage_hybrid_le` reducing each slot flip to `bfrom_saltedOTHiddenPreimage_le_linear` from
`CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedOTMultiHiddenPreimage_le`: `q`-instance parallel bound for the
  idealized hidden-preimage RO-masking game against a shared `P`-bit-fixing random oracle.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section MultiHybrid

variable {Salt K State : Type} {q mLen : ℕ} [Fintype K] [Nonempty K]

private noncomputable def evalOtherSlotsLoop
    (a : Fin q → Salt) (chs : Fin q → SaltedOTChallenge K Unit mLen)
    (j : ℕ) (ctStar : BitString mLen × BitString mLen) :
    ∀ (k : ℕ), k ≤ q →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
        (Fin q → BitString mLen × BitString mLen)
  | 0, _ => pure (fun _ => (fun _ => false, fun _ => false))
  | k + 1, hk => do
    let cts ← evalOtherSlotsLoop a chs j ctStar k (Nat.le_of_succ_le hk)
    let idx : Fin q := ⟨k, hk⟩
    if k = j then
      return Function.update cts idx ctStar
    else
      let ch := chs idx
      let s ← ProbOracleComp.sample ($ᵗ K)
      let padKeep ← ProbOracleComp.query (a idx, ch.secret, ch.choice)
      let padHide ← ProbOracleComp.query (a idx, s, !ch.choice)
      let ct := saltedOTEncryptPair ch.mKeep (if k < j then ch.mAlt₁ else ch.mAlt₀)
        ch.choice padKeep padHide
      return Function.update cts idx ct

private theorem isQueryBounded_evalOtherSlotsLoop
    (a : Fin q → Salt) (chs : Fin q → SaltedOTChallenge K Unit mLen)
    (j : ℕ) (ctStar : BitString mLen × BitString mLen) :
    ∀ (k : ℕ) (hk : k ≤ q), (evalOtherSlotsLoop a chs j ctStar k hk).IsQueryBounded (2 * k)
  | 0, _ => .pure _ 0
  | k + 1, hk => by
    unfold evalOtherSlotsLoop
    refine ((isQueryBounded_evalOtherSlotsLoop a chs j ctStar k (Nat.le_of_succ_le hk)).bind
      (m := 2) fun cts => ?_).mono (by omega)
    dsimp only
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]
      exact .pure _ 2
    · simp only [hkj, ↓reduceIte]
      let idx : Fin q := ⟨k, hk⟩
      let ch := chs idx
      have h := (IsQueryBounded.sample ($ᵗ K) :
          (ProbOracleComp.sample ($ᵗ K) :
            ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) K).IsQueryBounded 0
        ).bind (m := 2) fun s =>
        ((IsQueryBounded.query (a idx, ch.secret, ch.choice)).bind (m := 1) fun padKeep =>
          ((IsQueryBounded.query (a idx, s, !ch.choice)).bind (m := 0) fun padHide =>
            .pure (Function.update cts idx
              (saltedOTEncryptPair ch.mKeep (if k < j then ch.mAlt₁ else ch.mAlt₀)
                ch.choice padKeep padHide)) 0).mono (le_of_eq (by omega))).mono
        (le_of_eq (by omega))
      exact h.mono (le_of_eq (Nat.zero_add 2))

private theorem evalOtherSlotsLoop_eq_multiLoop (side : Bool) (j : Fin q)
    (a : Fin q → Salt) (chs : Fin q → SaltedOTChallenge K Unit mLen)
    (ctStar : BitString mLen × BitString mLen) :
    ∀ (k : ℕ) (hk : k ≤ q), ¬ j.val < k →
      evalOtherSlotsLoop a chs j.val ctStar k hk =
        saltedOTMultiHiddenPreimageLoop a chs (if side then j.val + 1 else j.val) k hk
  | 0, _, _ => rfl
  | k + 1, hk, hnot => by
    have hkj : k ≠ j.val := by omega
    have hms : (k < if side then j.val + 1 else j.val) = (k < j.val) := by
      cases side
      · simp
      · simp
        omega
    have hih := evalOtherSlotsLoop_eq_multiLoop side j a chs ctStar k
      (Nat.le_of_succ_le hk) (by omega)
    simp [evalOtherSlotsLoop, saltedOTMultiHiddenPreimageLoop, hkj, hms, hih]

private noncomputable def otMultiToSingleRed [Fintype Salt] [Nonempty Salt] (j : Fin q)
    (B : SaltedOTMultiOnline Salt K State q mLen) :
    SaltedOTOnline Salt K
      ((Fin q → Salt) × (Fin q → SaltedOTChallenge K Unit mLen) × State) mLen
  | .inl aStar => do
    let a0 ← ProbOracleComp.sample ($ᵗ (Fin q → Salt))
    let a := Function.update a0 j aStar
    match ← B (.inl a) with
    | .inr guess => return .inr guess
    | .inl (chs, st) =>
      let ch := chs j
      return .inl ⟨ch.choice, ch.secret, ch.mKeep, ch.mAlt₀, ch.mAlt₁, (a, chs, st)⟩
  | .inr (_, (a, chs, st), ctStar) => do
    let cts ← evalOtherSlotsLoop a chs j.val ctStar q le_rfl
    match ← B (.inr (a, st, cts)) with
    | .inr guess => return .inr guess
    | .inl _ => return .inr false

private theorem isQueryBounded_otMultiToSingleRed [Fintype Salt] [Nonempty Salt] {T : ℕ} (j : Fin q)
    {B : SaltedOTMultiOnline Salt K State q mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (otMultiToSingleRed j B c).IsQueryBounded (T + 2 * q)
  | .inl aStar => by
    unfold otMultiToSingleRed
    refine ((IsQueryBounded.sample ($ᵗ (Fin q → Salt))).bind (m := T) fun a0 => ?_).mono (by omega)
    let f : ((Fin q → SaltedOTChallenge K Unit mLen) × State) ⊕ Bool →
        ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
          (SaltedOTChallenge K ((Fin q → Salt) ×
            (Fin q → SaltedOTChallenge K Unit mLen) × State) mLen ⊕ Bool) := fun resp =>
      match resp with
      | Sum.inr guess => pure (Sum.inr guess)
      | Sum.inl (chs, st) =>
        let ch := chs j
        pure (Sum.inl ⟨ch.choice, ch.secret, ch.mKeep, ch.mAlt₀, ch.mAlt₁,
          (Function.update a0 j aStar, chs, st)⟩)
    have h : (B (.inl (Function.update a0 j aStar)) >>= f).IsQueryBounded (T + 0) :=
      (hB (.inl (Function.update a0 j aStar))).bind (next := f) fun resp => by
        cases resp with
        | inr guess => exact .pure (Sum.inr guess) 0
        | inl p =>
          rcases p with ⟨chs, st⟩
          exact .pure _ 0
    exact h.mono (le_of_eq (Nat.add_zero T))
  | .inr (_, (a, chs, st), ctStar) => by
    unfold otMultiToSingleRed
    refine ((isQueryBounded_evalOtherSlotsLoop a chs j.val ctStar q le_rfl).bind (m := T)
      fun cts => ?_).mono (by omega)
    let f : ((Fin q → SaltedOTChallenge K Unit mLen) × State) ⊕ Bool →
        ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
          (SaltedOTChallenge K ((Fin q → Salt) ×
            (Fin q → SaltedOTChallenge K Unit mLen) × State) mLen ⊕ Bool) := fun resp =>
      match resp with
      | Sum.inr guess => pure (Sum.inr guess)
      | Sum.inl _ => pure (Sum.inr false)
    have h : (B (.inr (a, st, cts)) >>= f).IsQueryBounded (T + 0) :=
      (hB (.inr (a, st, cts))).bind (next := f) fun resp => by
        cases resp with
        | inr guess => exact .pure (Sum.inr guess) 0
        | inl _ => exact .pure (Sum.inr false) 0
    exact h.mono (le_of_eq (Nat.add_zero T))

private theorem eval_multiLoop_eq_other (side : Bool) (j : Fin q)
    (a : Fin q → Salt) (chs : Fin q → SaltedOTChallenge K Unit mLen)
    (H : SaltedOTDomain Salt K → BitString mLen) :
    ∀ (k : ℕ) (hk : k ≤ q), j.val < k →
      let jv := if side then j.val + 1 else j.val
      ((PMF.uniformOfFintype K).bind fun s =>
        let ch := chs j
        let ctStar := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
          ch.choice (H (a j, ch.secret, ch.choice)) (H (a j, s, !ch.choice))
        ProbComp.eval ((evalOtherSlotsLoop a chs j.val ctStar k hk).run fun x => pure (H x))) =
      ProbComp.eval ((saltedOTMultiHiddenPreimageLoop a chs jv k hk).run fun x => pure (H x))
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | k + 1, hk, hlt => by
    intro jv
    by_cases hkj : k = j.val
    · simp only [evalOtherSlotsLoop, hkj, ↓reduceIte, saltedOTMultiHiddenPreimageLoop,
        run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      have hpull (s : K) :
          evalOtherSlotsLoop a chs j.val
            (saltedOTEncryptPair (chs j).mKeep (if side then (chs j).mAlt₁ else (chs j).mAlt₀)
              (chs j).choice (H (a j, (chs j).secret, (chs j).choice))
              (H (a j, s, !(chs j).choice))) j.val (Nat.le_of_succ_le (hkj ▸ hk)) =
          saltedOTMultiHiddenPreimageLoop a chs jv j.val (Nat.le_of_succ_le (hkj ▸ hk)) :=
        evalOtherSlotsLoop_eq_multiLoop side j a chs _ j.val
          (Nat.le_of_succ_le (hkj ▸ hk)) (Nat.lt_irrefl _)
      have hidx' : (⟨j.val, hkj ▸ hk⟩ : Fin q) = j := Fin.ext rfl
      have hside' : (j.val < jv) = side := by cases side <;> simp [jv]
      simp_rw [hpull, hidx', hside']
      exact PMF.bind_comm ..
    · have hlt' : j.val < k := by omega
      have hms : (k < jv) = (k < j.val) := by
        cases side
        · simp [jv]
        · simp [jv]
          omega
      simp only [evalOtherSlotsLoop, hkj, ↓reduceIte, saltedOTMultiHiddenPreimageLoop,
        run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, hms]
      rw [← eval_multiLoop_eq_other side j a chs H k (Nat.le_of_succ_le hk) hlt',
        PMF.bind_bind]

private theorem eval_multiHybrid_step_eq [Fintype Salt] [Nonempty Salt] (j : Fin q) (side : Bool)
    (B : SaltedOTMultiOnline Salt K State q mLen)
    (H : SaltedOTDomain Salt K → BitString mLen) :
    ProbComp.eval ((saltedOTHiddenPreimageExp side (otMultiToSingleRed j B)).run
        fun x => pure (H x)) =
      ProbComp.eval ((saltedOTMultiHiddenPreimageHybridExp (if side then j.val + 1 else j.val)
        B).run fun x => pure (H x)) := by
  simp only [saltedOTHiddenPreimageExp, otMultiToSingleRed, saltedOTMultiHiddenPreimageHybridExp,
    run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hupd := Probability.PMF.uniformOfFintype_update (ι := Fin q) (γ := Salt) j
  conv_rhs => rw [← hupd]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun aStar =>
    congrArg (PMF.bind _) (funext fun a0 => ?_))
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr guess => simp [run_pure, ProbComp.eval_pure]
  | inl p =>
    rcases p with ⟨chs, st⟩
    have hstep := eval_multiLoop_eq_other side j (Function.update a0 j aStar) chs H q le_rfl j.isLt
    simp only [Function.update_self] at hstep
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, run_bind, run_sample, run_query,
      pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [← hstep]
    simp only [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind _) (funext fun r => ?_)))
    cases r <;> simp

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`):
`q`-instance parallel `BF-ROM` bound obtained via `Game.advantage_hybrid_le` reducing each slot
flip to `bfrom_saltedOTHiddenPreimage_le_linear`. -/
public theorem bfrom_saltedOTMultiHiddenPreimage_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq K] {P T : ℕ}
    (O : BitFixingOracle (SaltedOTDomain Salt K) (BitString mLen) P)
    (B : SaltedOTMultiOnline Salt K State q mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedOTMultiHiddenPreimageHybridExp 0 B))
      (evalAgainstOracle O.toPMF (saltedOTMultiHiddenPreimageHybridExp q B)) : ℝ) ≤
      (q : ℝ) * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (6 * (T + 2 * q) : ℝ) / (Fintype.card K : ℝ)) := by
  let ε : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card K : ℝ≥0)) +
    (6 * (T + 2 * q) : ℝ≥0) / (Fintype.card K : ℝ≥0)
  have h := Game.advantage_hybrid_le
    (fun j => evalAgainstOracle O.toPMF (saltedOTMultiHiddenPreimageHybridExp j B))
    q ε fun j hj => by
      have h0 : bfromGame O (saltedOTHiddenPreimageExp false) (otMultiToSingleRed ⟨j, hj⟩ B) =
          evalAgainstOracle O.toPMF (saltedOTMultiHiddenPreimageHybridExp j B) := by
        simp [bfromGame, evalAgainstOracle, eval_multiHybrid_step_eq]
      have h1 : bfromGame O (saltedOTHiddenPreimageExp true) (otMultiToSingleRed ⟨j, hj⟩ B) =
          evalAgainstOracle O.toPMF (saltedOTMultiHiddenPreimageHybridExp (j + 1) B) := by
        simp [bfromGame, evalAgainstOracle, eval_multiHybrid_step_eq]
      rw [← h0, ← h1, ← NNReal.coe_le_coe]
      simpa only [ε, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        bfrom_saltedOTHiddenPreimage_le_linear O (otMultiToSingleRed ⟨j, hj⟩ B)
          (isQueryBounded_otMultiToSingleRed ⟨j, hj⟩ hB)
  have hc := NNReal.coe_le_coe.mpr h
  simpa only [ε, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_ofNat] using hc

end MultiHybrid

end Cslib.Crypto.AIROM
