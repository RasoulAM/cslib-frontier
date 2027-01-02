/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.PRF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EUF-CMA Unforgeability Bounds for Salted Domain-Separated Keyed Sponge / KMAC

This module derives adaptive `q`-signing-query EUF-CMA (equivalently SUF-CMA for deterministic
MACs) forgery bounds for the salted keyed-RO sponge / KMAC construction in `(P, T)`-`BF-ROM` and
`(S, T)`-`AI-ROM` via a PRF-to-MAC reduction from `bfrom_saltedKmacPRF_le` and
`Cslib.Crypto.AIROM.cylinderAcc_blindMacLoop_le`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKMAC.bfrom_saltedKmacMac_le`: unconditional `(P, T)`-`BF-ROM` EUF-CMA
  bound `P / (|Salt| * |K|) + ((q + 2) * T) / |K| + ((q + 1) * L + 1).choose 2 / |Ch| + 1 / |Tag|`
  for all `P, L, q, T : ℕ`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_le`: concrete `(S, T)`-`AI-ROM` bound for
  `1 ≤ P` and `0 < slack`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_le_two`: factor-2 `(S, T)`-`AI-ROM` bound in
  the standard regime `(S + slack) * (q + 1) * (T + L + 2) ≤ P`.
* `Cslib.Crypto.AIROM.SaltedKMAC.airom_saltedKmacMac_zero_le`: junk-free pure-ROM (`S = 0`)
  corollary without `P` or `slack`.
* `Cslib.Crypto.AIROM.SaltedKMAC.negligible_airom_saltedKmacMac`: asymptotic `Negligible` EUF-CMA
  security for polynomially bounded `(q, T, L)` whenever `S n / (|Salt n| * |K n|)` is negligible,
  `2 ^ n ≤ |K n|`, `2 ^ n ≤ |Ch n|`, and `2 ^ n ≤ |Tag n|` (no redundant `|Salt n|` lower bound).
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### PRF-to-MAC Reduction -/

section Reduction

variable {Salt K Ch Block Tag State : Type} {L : ℕ}

private abbrev MacPrfState (Block Tag State : Type) (L : ℕ) : Type :=
  (ℕ × List (KmacMsg Block L) × State) ⊕ (List (KmacMsg Block L) × KmacMsg Block L × Tag)

private abbrev KmacComp (Salt K Ch Block Tag α : Type) :=
  ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) α

private abbrev MacAdv (Salt K Ch Block Tag State : Type) (L : ℕ) :=
  Salt × Option (State × Tag) → KmacComp Salt K Ch Block Tag
    ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))

private noncomputable def macPrfStep
    (B : MacAdv Salt K Ch Block Tag State L)
    (a : Salt) (r : ℕ) (log : List (KmacMsg Block L)) (st : Option (State × Tag)) :=
  B (a, st) >>= fun
    | .inr (m, t) => pure (Sum.inl (m, Sum.inr (log, m, t)))
    | .inl (m, st') => match r with
      | 0 => pure (Sum.inr false)
      | r' + 1 => pure (Sum.inl (m, Sum.inl (r', m :: log, st')))

private noncomputable def macToPrfAdv [DecidableEq Block] [DecidableEq Tag] (q : ℕ)
    (B : MacAdv Salt K Ch Block Tag State L) :
    Salt × Option (MacPrfState Block Tag State L × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × MacPrfState Block Tag State L) ⊕ Bool)
  | (a, none) => macPrfStep B a q [] none
  | (a, some (.inl (r, log, st), t0)) => macPrfStep B a r log (some (st, t0))
  | (_, some (.inr (log, m, t), t')) => pure (.inr (decide (m ∉ log ∧ t' = t)))

private theorem isQueryBounded_macToPrfAdv [DecidableEq Block] [DecidableEq Tag] {T : ℕ} (q : ℕ)
    {B : MacAdv Salt K Ch Block Tag State L} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (macToPrfAdv q B c).IsQueryBounded T := by
  have hstep a r log st : (macPrfStep B a r log st).IsQueryBounded T :=
    ((hB (a, st)).bind (m := 0) fun resp => by
      cases resp with
      | inr _ => exact .pure _ 0
      | inl _ => cases r <;> exact .pure _ 0).mono (by simp)
  rintro ⟨a, _ | ⟨⟨r, log, st⟩ | ⟨log, m, t⟩, t0⟩⟩
  · exact hstep a q [] none
  · exact hstep a r log (some (st, t0))
  · exact .pure _ T

private theorem macPrfLoop_eq_spec [DecidableEq Block] [DecidableEq Tag]
    {m : Type → Type} [Monad m]
    (interp : ∀ {α}, KmacComp Salt K Ch Block Tag α → m α)
    (hbind : ∀ {α β} (p : KmacComp Salt K Ch Block Tag α)
      (k : α → KmacComp Salt K Ch Block Tag β),
      interp (p >>= k) = interp p >>= fun x => interp (k x))
    (hpure : ∀ {α} (x : α), interp (pure x) = pure x)
    (q : ℕ) (a : Salt) (f : KmacMsg Block L → KmacComp Salt K Ch Block Tag Tag)
    (B : MacAdv Salt K Ch Block Tag State L)
    (loop : ℕ → List (KmacMsg Block L) → Option (State × Tag) → m Bool)
    (hloop : ∀ r log st, loop r log st = interp (B (a, st)) >>= fun
      | .inr (msg, t) => interp (f msg) >>= fun t' => pure (decide (msg ∉ log ∧ t' = t))
      | .inl (msg, st') => match r with
        | 0 => pure false
        | r' + 1 => interp (f msg) >>= fun t => loop r' (msg :: log) (some (st', t))) :
    interp (kmacLoop a f (macToPrfAdv q B) (q + 1) none) = loop q [] none := by
  let cont (r : ℕ) : (KmacMsg Block L × MacPrfState Block Tag State L) ⊕ Bool →
      KmacComp Salt K Ch Block Tag Bool
    | .inr b => pure b
    | .inl (msg, st') => f msg >>= fun t => kmacLoop a f (macToPrfAdv q B) r (some (st', t))
  have hkmac r st :
      kmacLoop a f (macToPrfAdv q B) (r + 1) st = macToPrfAdv q B (a, st) >>= cont r := by
    rw [kmacLoop]
    exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
  suffices hstep : ∀ r log st, interp (macPrfStep B a r log st >>= cont r) = loop r log st by
    rw [hkmac, macToPrfAdv]
    exact hstep q [] none
  intro r log st
  induction r using Nat.strong_induction_on generalizing log st with
  | ind r ih =>
    rw [hloop r log st, macPrfStep, bind_assoc, hbind]
    refine congrArg (interp (B (a, st)) >>= ·) (funext fun resp => by
      cases resp with
      | inr p =>
        simp only [pure_bind, cont, hbind]
        exact congrArg (interp (f p.1) >>= ·) (funext fun _ => by
          rw [kmacLoop]
          simp only [macToPrfAdv, pure_bind, hpure])
      | inl p =>
        cases r with
        | zero => simp only [cont, pure_bind, hpure]
        | succ r' =>
          simp only [pure_bind, cont, hbind]
          exact congrArg (interp (f p.1) >>= ·) (funext fun t => by
            rw [hkmac, macToPrfAdv]
            exact ih r' (Nat.lt_succ_self r') (p.1 :: log) (some (p.2, t))))

end Reduction

private theorem eval_blindMacLoop_step {Salt K Ch Block Tag State : Type} {L : ℕ}
    [DecidableEq Block] [DecidableEq Tag] (B : MacAdv Salt K Ch Block Tag State L)
    (H₀ : Salt × K × KmacInput Ch Block → Ch × Tag) (a : Salt) (rf : KmacMsg Block L → Tag)
    (r : ℕ) (log : List (KmacMsg Block L)) (st : Option (State × Tag)) :
    ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
        fun m => pure (rf m)) =
      ProbComp.eval ((B (a, st)).run fun x => pure (H₀ x)) >>= fun
        | .inr (msg, t) => ProbComp.eval ((pure (rf msg) : KmacComp Salt K Ch Block Tag Tag).run
            fun x => pure (H₀ x)) >>= fun t' => pure (decide (msg ∉ log ∧ t' = t))
        | .inl (msg, st') => match r with
          | 0 => pure false
          | r' + 1 => ProbComp.eval ((pure (rf msg) : KmacComp Salt K Ch Block Tag Tag).run
              fun x => pure (H₀ x)) >>= fun t =>
            ProbComp.eval ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x))
              r' (msg :: log) (some (st', t))).run fun m => pure (rf m)) := by
  unfold blindMacLoop
  simp only [run_bind, run_sample, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun resp => ?_)
  cases resp with
  | inr _ =>
    simp only [run_bind, run_query, run_pure, ProbComp.eval_pure, pure_bind,
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    rfl
  | inl _ => cases r with
    | zero =>
      simp only [run_pure, ProbComp.eval_pure]
      rfl
    | succ _ =>
      simp only [run_bind, run_query, run_pure, ProbComp.eval_pure, pure_bind,
        PMF.monad_bind_eq_bind, PMF.pure_bind]
      rw [blindMacLoop, run_bind, run_sample, ProbComp.eval_bind]

/-! ### Main `BF-ROM`, `AI-ROM`, and Asymptotic EUF-CMA Bounds -/

section MainBounds

variable {Salt K Ch Block Tag State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
  [Fintype Block] [DecidableEq Block]
  [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- **BF-ROM Salted Keyed-Sponge / KMAC EUF-CMA Bound.** Derived via PRF-to-MAC reduction from
`bfrom_saltedKmacPRF_le`. Holds unconditionally for all `P, L, q, T : ℕ`. -/
public theorem bfrom_saltedKmacMac_le {P L q T : ℕ}
    (O : BitFixingOracle (Salt × K × KmacInput Ch Block) (Ch × Tag) P)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedKmacMacExp L q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((((q + 1) * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  let _ : Fintype (Salt × K × KmacInput Ch Block → Ch × Tag) := Pi.instFintype
  have hreal_eq : bfromGame O (saltedKmacMacExp L q) B =
      bfromGame O (saltedKmacRealExp L (q + 1)) (macToPrfAdv q B) := by
    have hloop a k :
        kmacLoop a (fun m => kmacEvalM a k m.blocks) (macToPrfAdv q B) (q + 1) none =
          saltedKmacMacLoop a k B q [] none :=
      macPrfLoop_eq_spec (m := KmacComp Salt K Ch Block Tag)
        id (fun _ _ => rfl) (fun _ => rfl) q a (fun m => kmacEvalM a k m.blocks) B
        (saltedKmacMacLoop a k B) fun _ _ _ => by
          rw [saltedKmacMacLoop]
          rfl
    simp only [bfromGame, evalAgainstOracle, saltedKmacMacExp, saltedKmacRealExp,
      saltedKmacRealLoop, hloop]
  have hrand_le : (Game.succProbability
      (bfromGame O (saltedKmacRandExp L (q + 1)) (macToPrfAdv q B)) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    refine Probability.PMF.sum_mul_le O.toPMF _ (1 / (Fintype.card Tag : ℝ)) fun H₀ => ?_
    simp only [saltedKmacRandExp, saltedKmacRandLoop, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (g := fun _ => 1 / (Fintype.card Tag : ℝ)) fun a _ => ?_)
        (by positivity : (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹)).trans_eq ?_
    · have hrand a (rf : KmacMsg Block L → Tag) := macPrfLoop_eq_spec (m := PMF)
        (fun p => ProbComp.eval (p.run fun x => pure (H₀ x)))
        (fun _ _ => by simp only [run_bind, ProbComp.eval_bind, PMF.monad_bind_eq_bind])
        (fun _ => rfl) q a (fun m => pure (rf m)) B
        (fun r log st => ProbComp.eval
          ((blindMacLoop (fun s => (B (a, s)).run fun x => pure (H₀ x)) r log st).run
            fun m => pure (rf m))) (eval_blindMacLoop_step B H₀ a rf)
      simp_rw [hrand a]
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, List.toFinset_nil,
        Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le (fun s => (B (a, s)).run fun x => pure (H₀ x)) q [] none
          (fun _ => Classical.choice ‹Nonempty Tag›)
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := Salt)), one_mul]
  have hprf := bfrom_saltedKmacPRF_le (L := L) (q := q + 1) O (macToPrfAdv q B)
    (isQueryBounded_macToPrfAdv q hB)
  rw [Game.coe_advantage] at hprf
  rw [hreal_eq]
  linarith [(le_abs_self _).trans hprf, hrand_le]

/-- **AI-ROM Salted Keyed-Sponge / KMAC EUF-CMA Bound.** Valid for all `P ≥ 1` and `slack > 0`. -/
public theorem airom_saltedKmacMac_le {S L q T P : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedKmacMacGame L q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((((q + 1) * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedKmacMacExp L q)
    (fun _ hB => isQueryBounded_saltedKmacMacExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedKmacMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Keyed-Sponge / KMAC EUF-CMA Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + L + 2) ≤ P`.** -/
public theorem airom_saltedKmacMac_le_two {S L q T P : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + L + 2) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedKmacMacGame L q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            ((((q + 1) * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) +
            1 / (Fintype.card Tag : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + L + 2) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 2) : ℕ) : ℝ) / (P : ℝ)) ≤
        2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + L + 2) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedKmacMac_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Pure-ROM (`S = 0`) Salted Keyed-Sponge / KMAC EUF-CMA Bound.** Junk-free specialization with
no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedKmacMac_zero_le {L q T : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) 0
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedKmacMacGame L q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((((q + 1) * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) +
        1 / (Fintype.card Tag : ℝ) := by
  let v₀ : Salt × K × KmacInput Ch Block → Ch × Tag :=
    fun _ => (Classical.choice ‹Nonempty Ch›, Classical.choice ‹Nonempty Tag›)
  rw [saltedKmacMacGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedKmacMac_le (P := 0) ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

end MainBounds

private theorem mac_negl_step {Salt K Ch Block Tag State : Type} {S L q T n : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (hKn : 2 ^ n ≤ Fintype.card K) (hCn : 2 ^ n ≤ Fintype.card Ch)
    (hTn : 2 ^ n ≤ Fintype.card Tag)
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag)))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedKmacMacGame L q A) : ℝ) ≤
      (2 * ((q + 1) * (T + L + 2)) : ℕ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
      (2 * ((q + 1) * (T + L + 2) * (n + 1) + (q + 2) * T +
        ((q + 1) * L + 1) * ((q + 1) * L + 1) + 1) : ℕ) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  set P : ℕ := (S + (n + 1)) * ((q + 1) * (T + L + 2))
  have hb := airom_saltedKmacMac_le_two A hA (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    (P := P) (by dsimp only [P]; push_cast; rfl)
  have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ) := by
    exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have ht1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) ≤
      (((q + 1) * (T + L + 2) : ℕ) : ℝ) *
        ((S : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ))) +
        (((q + 1) * (T + L + 2) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [show (P : ℝ) = (((q + 1) * (T + L + 2) : ℕ) : ℝ) * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) by
      dsimp only [P]; push_cast; ring, mul_div_assoc, add_div, mul_add, mul_div_assoc]
    gcongr
  have ht2 : (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr; exact_mod_cast hKn
  have hch : ((q + 1) * L + 1).choose 2 ≤ ((q + 1) * L + 1) * ((q + 1) * L + 1) := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have ht3 : ((((q + 1) * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) ≤
      ((((q + 1) * L + 1) * ((q + 1) * L + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hCn))
  have ht4 : 1 / (Fintype.card Tag : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr; exact_mod_cast hTn
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [ht1, ht2, ht3, ht4, show (2 : ℝ) * (((q : ℝ) + 1) * ((T : ℝ) + (L : ℝ) + 2) *
      ((n : ℝ) + 1) + ((q : ℝ) + 2) * (T : ℝ) +
      (((q : ℝ) + 1) * (L : ℝ) + 1) * (((q : ℝ) + 1) * (L : ℝ) + 1) + 1) / (2 : ℝ) ^ n =
      2 * (((q : ℝ) + 1) * ((T : ℝ) + (L : ℝ) + 2) * ((n : ℝ) + 1) / (2 : ℝ) ^ n +
        ((q : ℝ) + 2) * (T : ℝ) / (2 : ℝ) ^ n +
        (((q : ℝ) + 1) * (L : ℝ) + 1) * (((q : ℝ) + 1) * (L : ℝ) + 1) / (2 : ℝ) ^ n +
        1 / (2 : ℝ) ^ n) by ring]

/-- **Asymptotic `AI-ROM` Salted Keyed-Sponge / KMAC EUF-CMA Security.** Holds without any
redundant lower bound on `|Salt n|`; accepts canonical `Salt n = K n = Ch n = Tag n = BitString n`
with `S n ≤ 2 ^ n` and polynomially bounded `(q, T, L)`. -/
public theorem negligible_airom_saltedKmacMac
    {Salt K Ch Block Tag State : ℕ → Type} {S L q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)] [∀ n, DecidableEq (Ch n)]
    [∀ n, Fintype (Block n)] [∀ n, DecidableEq (Block n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)] [∀ n, DecidableEq (Tag n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hCh : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Ch n))
    (hTag : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Tag n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × KmacInput (Ch n) (Block n)) (Ch n × Tag n) (S n)
      (Salt n × Option (State n × Tag n))
      ((KmacMsg (Block n) (L n) × State n) ⊕ (KmacMsg (Block n) (L n) × Tag n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedKmacMacGame (L n) (q n) (A n))) := by
  let p1 : ℕ → ℕ := fun n => 2 * ((q n + 1) * (T n + L n + 2))
  let ql1 : ℕ → ℕ := fun n => (q n + 1) * L n + 1
  let p2 : ℕ → ℕ := fun n =>
    2 * ((q n + 1) * (T n + L n + 2) * (n + 1) + (q n + 2) * T n + ql1 n * ql1 n + 1)
  have hq1tl : PolynomiallyBounded (fun n => (q n + 1) * (T n + L n + 2)) :=
    (hq.add (.const 1)).mul ((hT.add hL).add (.const 2))
  have hp1 : PolynomiallyBounded p1 := (PolynomiallyBounded.const 2).mul hq1tl
  have hql1 : PolynomiallyBounded ql1 := ((hq.add (.const 1)).mul hL).add (.const 1)
  have hp2 : PolynomiallyBounded p2 :=
    (PolynomiallyBounded.const 2).mul
      (((hq1tl.mul (PolynomiallyBounded.id.add (.const 1))).add
        ((hq.add (.const 2)).mul hT)).add ((hql1.mul hql1).add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedKmacMacGame (L n) (q n) (A n)) : ℝ) ≤
        (p1 n : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) +
          (p2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hCh, hTag] with n hKn hCn hTn
    exact mac_negl_step hKn hCn hTn (A n) (hA n)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedKMAC
