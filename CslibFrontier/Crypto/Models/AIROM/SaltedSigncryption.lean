/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Blind
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Outsider
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Insider
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Asymptotic
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Salted Dual-DH Random-Oracle Encrypt-then-MAC Signcryption in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the asymmetric, identity-bound `(pkS, pkR)`
dual-Diffie-Hellman salted random-oracle Encrypt-then-MAC signcryption scheme and its security
bounds across `CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.*`:

* Exact correctness, receiver deniability (honest boundary), and direction separation (`Defs`).
* Explicit trapdoor-free blind simulators and `OracleComp.traceHandler` CDH solvers (`Experiments`,
  `Planting`).
* Blind information-theoretic `INT-CTXT`, `IND$-CPA`, and `IND-CCA` bounds (`Blind`).
* Concrete `BF-ROM` outsider (`Outsider`) and insider-sender (`Insider`) bounds.
* Junk-free pure-ROM (`S = 0`) corollaries, concrete `AI-ROM` reduction steps, and unconditional
  `T = 0` balanced square-root bounds (`AIROM`).
* Asymptotic `Negligible` reduction steps and internal `T = 1` concrete and asymptotic
  non-vacuity checks (`Asymptotic`).

This module additionally provides zero-RO-query preprocessing attacks against the unsalted
(`Salt = Unit`) variant breaking outsider `INT-CTXT`, outsider `IND-CCA`, and insider-sender
left-vs-right `IND-CPA` with exact probability / advantage `1`, together with a concrete
salted-vs-unsalted separation witness on `G = ZMod 5`, `n = 4`, `S = 125`, `qOps = 1`, `T = 0`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Zero-RO-Query Preprocessing Breaks Against Unsalted (`Salt = Unit`) Signcryption -/

section UnsaltedBreaks

variable {G : Type} {q n S : ℕ}

private noncomputable def unsaltedForgeEmb [Fintype G]
    (hS : Fintype.card G * Fintype.card G * n ≤ S) : (G × G → BitString n) ↪ BitString S :=
  letI := Classical.decEq G
  BitString.fintypeEncodingOfCardLe (G × G → BitString n) (by
    rw [Fintype.card_fun, Fintype.card_prod, BitString.card, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos hS)

private theorem invFun_mul_smul [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (a b : ZMod q) :
    (Function.invFun (fun k : ZMod q => k • g) (a • g) *
      Function.invFun (fun k : ZMod q => k • g) (b • g)) • g = a • (b • g) := by
  have ha : Function.invFun (fun k : ZMod q => k • g) (a • g) • g = a • g :=
    Function.invFun_eq (f := fun k : ZMod q => k • g) ⟨a, rfl⟩
  have hb : Function.invFun (fun k : ZMod q => k • g) (b • g) • g = b • g :=
    Function.invFun_eq (f := fun k : ZMod q => k • g) ⟨b, rfl⟩
  calc _ = Function.invFun (fun k : ZMod q => k • g) (a • g) •
          (Function.invFun (fun k : ZMod q => k • g) (b • g) • g) := mul_smul ..
    _ = (Function.invFun (fun k : ZMod q => k • g) (a • g) * b) • g := by rw [hb, mul_smul]
    _ = b • (Function.invFun (fun k : ZMod q => k • g) (a • g) • g) := by rw [mul_comm, mul_smul]
    _ = a • (b • g) := by rw [ha, smul_comm]

private noncomputable def unsaltedForgeTable [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (H : SigncryptDomain Unit G n → BitString n) : G × G → BitString n :=
  open scoped Classical in
  fun ⟨pkS, pkR⟩ =>
    let x := Function.invFun (fun k : ZMod q => k • g) pkS
    let y := Function.invFun (fun k : ZMod q => k • g) pkR
    H ⟨(), pkS, pkR, 0, (x * y) • g, 0, .tag (fun _ => false)⟩

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) signcryption storing the
forged tag for ciphertext `(0, 0, tag)` across all `(pkS, pkR) : G x G` in
`S >= |G| * |G| * n` advice bits. -/
public noncomputable def unsaltedSigncryptForgeAdversary
    [AddCommGroup G] [Fintype G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (hS : Fintype.card G * Fintype.card G * n ≤ S) :
    SigncryptAdversary Unit G Unit n S where
  preprocess H := unsaltedForgeEmb hS (unsaltedForgeTable q g H)
  online σ ch :=
    match ch.reply with
    | none =>
      let tag := Function.invFun (unsaltedForgeEmb hS) σ (ch.senderPK, ch.receiverPK)
      pure (.inl (.unsigncrypt ⟨0, fun _ => false, tag⟩ ()))
    | some ((), .inr (some _)) => pure (.inr true)
    | some _ => pure (.inr false)

/-- `unsaltedSigncryptForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedSigncryptForgeAdversary
    [AddCommGroup G] [Fintype G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (hS : Fintype.card G * Fintype.card G * n ≤ S) :
    (unsaltedSigncryptForgeAdversary (n := n) q g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ ch => by
    rcases ch with ⟨_, _, _, rep⟩
    cases rep with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      cases p with
      | mk u r =>
        cases u
        cases r with
        | inl _ => exact OracleComp.IsCostBounded.pure _ 0
        | inr m =>
          cases m with
          | none => exact OracleComp.IsCostBounded.pure _ 0
          | some _ => exact OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted `INT-CTXT` Exact Break (`= 1`).** With `S >= |G|^2 * n` advice bits, zero online
RO queries, and `qOps >= 1` oracle query, `unsaltedSigncryptForgeAdversary` wins
`signcryptIntCtxtGame` with probability `1`. -/
public theorem succProbability_unsaltedSigncrypt_intCtxt_eq_one
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (q' : ℕ) (hS : Fintype.card G * Fintype.card G * n ≤ S) :
    (Game.succProbability (signcryptIntCtxtGame q g (q' + 1)
      (unsaltedSigncryptForgeAdversary (n := n) q g hS)) : ℝ) = 1 := by
  have hgame : signcryptIntCtxtGame q g (q' + 1)
      (unsaltedSigncryptForgeAdversary (n := n) q g hS) = PMF.pure true := by
    simp only [signcryptIntCtxtGame, airomGame, signcryptIntCtxtExperiment, signcryptIntCtxtLoop,
      unsaltedSigncryptForgeAdversary, run_bind, run_sample, run_query, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skS _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skR _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have htag : Function.invFun (unsaltedForgeEmb hS)
        (unsaltedForgeEmb hS (unsaltedForgeTable q g H)) (skS • g, skR • g) =
        H ⟨(), skS • g, skR • g, 0, skR • (skS • g), skR • (0 : G), .tag (fun _ => false)⟩ := by
      rw [Function.leftInverse_invFun (unsaltedForgeEmb hS).injective]
      simp only [unsaltedForgeTable, invFun_mul_smul, smul_zero, smul_comm skS skR g]
    rw [htag]
    cases q' with
    | zero => simp [signcryptIntCtxtLoop, run_pure, ProbComp.eval_pure]
    | succ q'' => simp [signcryptIntCtxtLoop, run_pure, pure_bind, ProbComp.eval_pure]
  simp [hgame, Game.succProbability]

/-- **Unsalted `IND-CCA` Exact Break (`= 1`).** With `S >= |G|^2 * n` advice bits, zero online
RO queries, and `qOps >= 1`, `unsaltedSigncryptForgeAdversary` distinguishes real and ideal
`IND-CCA` with exact advantage `1`. -/
public theorem advantage_unsaltedSigncrypt_indCca_eq_one
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (q' : ℕ) (hS : Fintype.card G * Fintype.card G * n ≤ S) :
    (Game.advantage
      (signcryptCcaRealGame q g (q' + 1) (unsaltedSigncryptForgeAdversary (n := n) q g hS))
      (signcryptCcaIdealGame q g (q' + 1) (unsaltedSigncryptForgeAdversary (n := n) q g hS)) : ℝ) =
      1 := by
  have hreal : signcryptCcaRealGame q g (q' + 1)
      (unsaltedSigncryptForgeAdversary (n := n) q g hS) = PMF.pure true := by
    simp only [signcryptCcaRealGame, airomGame, signcryptCcaRealExperiment, signcryptCcaRealLoop,
      unsaltedSigncryptForgeAdversary, List.not_mem_nil, ↓reduceIte, run_bind, run_sample,
      run_query, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skS _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun skR _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have htag : Function.invFun (unsaltedForgeEmb hS)
        (unsaltedForgeEmb hS (unsaltedForgeTable q g H)) (skS • g, skR • g) =
        H ⟨(), skS • g, skR • g, 0, skR • (skS • g), skR • (0 : G), .tag (fun _ => false)⟩ := by
      rw [Function.leftInverse_invFun (unsaltedForgeEmb hS).injective]
      simp only [unsaltedForgeTable, invFun_mul_smul, smul_zero, smul_comm skS skR g]
    rw [htag]
    cases q' with
    | zero => simp [signcryptCcaRealLoop, run_query, pure_bind, ProbComp.eval_pure]
    | succ q'' => simp [signcryptCcaRealLoop, run_query, pure_bind, ProbComp.eval_pure]
  have hideal : signcryptCcaIdealGame q g (q' + 1)
      (unsaltedSigncryptForgeAdversary (n := n) q g hS) = PMF.pure false := by
    simp only [signcryptCcaIdealGame, airomGame, signcryptCcaIdealExperiment, signcryptCcaIdealLoop,
      unsaltedSigncryptForgeAdversary, run_bind, run_sample, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skS _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun skR _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases q' with
    | zero => simp [signcryptCcaIdealLoop, run_pure, pure_bind, ProbComp.eval_pure]
    | succ q'' => simp [signcryptCcaIdealLoop, run_pure, pure_bind, ProbComp.eval_pure]
  rw [hreal, hideal, Game.coe_advantage]
  simp [Game.succProbability]

private noncomputable def unsaltedInsiderEmb [Fintype G]
    (hS : Fintype.card G * Fintype.card G * Fintype.card G ≤ S) :
    (G × G × G → Bool) ↪ BitString S :=
  letI := Classical.decEq G
  BitString.fintypeEncodingOfCardLe (G × G × G → Bool) (by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    exact Nat.pow_le_pow_right two_pos (by rwa [← mul_assoc]))

private noncomputable def unsaltedInsiderTable [AddCommGroup G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (H : SigncryptDomain Unit G (n + 1) → BitString (n + 1)) :
    G × G × G → Bool :=
  open scoped Classical in
  fun ⟨pkS, pkR, ephPK⟩ =>
    let x := Function.invFun (fun k : ZMod q => k • g) pkS
    let y := Function.invFun (fun k : ZMod q => k • g) pkR
    let z := Function.invFun (fun k : ZMod q => k • g) ephPK
    H ⟨(), pkS, pkR, ephPK, (x * y) • g, (z * y) • g, .pad⟩ 0

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) insider-sender
left-vs-right `IND-CPA` storing the 1-bit pad table across `G x G x G` in `S >= |G|^3` bits. -/
public noncomputable def unsaltedSigncryptInsiderAdversary
    [AddCommGroup G] [Fintype G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (hS : Fintype.card G * Fintype.card G * Fintype.card G ≤ S) :
    SigncryptInsiderAdversary Unit G Unit (BitString (n + 1) × BitString (n + 1)) q (n + 1) S where
  preprocess H := unsaltedInsiderEmb hS (unsaltedInsiderTable q g H)
  online σ ch :=
    match ch.challenge with
    | none => pure (.inl ((fun _ => false, fun _ => true), ()))
    | some ((), ct) =>
      let b := Function.invFun (unsaltedInsiderEmb hS) σ (ch.senderPK, ch.receiverPK, ct.ephPK)
      pure (.inr (ct.body 0 == b))

/-- `unsaltedSigncryptInsiderAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedSigncryptInsiderAdversary
    [AddCommGroup G] [Fintype G] (q : ℕ) [Module (ZMod q) G]
    (g : G) (hS : Fintype.card G * Fintype.card G * Fintype.card G ≤ S) :
    (unsaltedSigncryptInsiderAdversary (n := n) q g hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ ch => by
    rcases ch with ⟨_, _, _, _, chal⟩
    cases chal with
    | none => exact OracleComp.IsCostBounded.pure _ 0
    | some p =>
      rcases p with ⟨⟨⟩, _⟩
      exact OracleComp.IsCostBounded.pure _ 0

/-- **Unsalted Insider-Sender Left-vs-Right Exact Break (`= 1`).** With `S >= |G|^3` advice bits
and zero online RO queries, `unsaltedSigncryptInsiderAdversary` achieves exact advantage `1`. -/
public theorem advantage_unsaltedSigncrypt_insiderLR_eq_one
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    (g : G) (hS : Fintype.card G * Fintype.card G * Fintype.card G ≤ S) :
    (Game.advantage
      (signcryptInsiderLRGame q g false (unsaltedSigncryptInsiderAdversary (n := n) q g hS))
      (signcryptInsiderLRGame q g true (unsaltedSigncryptInsiderAdversary (n := n) q g hS)) : ℝ) =
      1 := by
  have hside (side : Bool) : signcryptInsiderLRGame q g side
      (unsaltedSigncryptInsiderAdversary (n := n) q g hS) = PMF.pure (!side) := by
    simp only [signcryptInsiderLRGame, airomGame, signcryptInsiderLRExperiment,
      signcryptInsiderRealSelExperiment, signcryptInsiderRealBody, signcryptInsiderStage2,
      unsaltedSigncryptInsiderAdversary, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun a _ => ?_).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    cases a
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun skS _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun skR _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!side)) fun e _ => ?_).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
    have htab : Function.invFun (unsaltedInsiderEmb hS)
        (unsaltedInsiderEmb hS (unsaltedInsiderTable q g H)) (skS • g, skR • g, e • g) =
        H ⟨(), skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ 0 := by
      rw [Function.leftInverse_invFun (unsaltedInsiderEmb hS).injective]
      simp only [unsaltedInsiderTable, invFun_mul_smul]
    simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind, run_bind, run_query, pure_bind, htab]
    change PMF.pure (xor ((if side = true then fun _ => true else fun _ => false) 0)
        (H ⟨(), skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ 0) ==
      H ⟨(), skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ 0) = PMF.pure (!side)
    cases side with
    | false =>
      cases H ⟨(), skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ 0 with
      | false => rfl
      | true => rfl
    | true =>
      cases H ⟨(), skS • g, skR • g, e • g, skS • (skR • g), e • (skR • g), .pad⟩ 0 with
      | false => rfl
      | true => rfl
  rw [hside false, hside true, Game.coe_advantage]
  simp [Game.succProbability]

end UnsaltedBreaks

/-! ### Concrete Salted-vs-Unsalted Separation and Closed Non-Vacuity Examples -/

private theorem signcrypt_sep_cca_arith {adv : ℝ}
    (h : adv ≤ (100000 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (5 : ℝ) ^ 2) + 0 +
      (1 : ℝ) / (2 ^ 4 : ℝ) + ((Nat.choose 1 2 : ℕ) : ℝ) / (5 : ℝ) +
      2 * Real.log 2 * ((125 : ℝ) + 6) * (((1 + 1) * (0 + 2) : ℕ) : ℝ) / (100000 : ℝ) +
      (2 : ℝ) ^ (-(6 : ℝ))) : adv < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  norm_num [BitString.card, Real.rpow_neg zero_le_two] at h
  linarith

private theorem signcrypt_sep_intCtxt_arith {adv : ℝ}
    (h : adv ≤ Real.exp (Real.log 2 * ((125 : ℝ) + 6) * ((1 * (0 + 2) : ℕ) : ℝ) / (100000 : ℝ)) *
      ((100000 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (5 : ℝ) ^ 2) + 0 +
        (1 : ℝ) / (2 ^ 4 : ℝ)) + (2 : ℝ) ^ (-(6 : ℝ))) : adv < 1 / 4 := by
  have hexp : Real.exp (Real.log 2 * ((125 : ℝ) + 6) * ((1 * (0 + 2) : ℕ) : ℝ) / (100000 : ℝ)) ≤
      2 :=
    (Real.exp_le_exp.mpr (by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      push_cast
      linarith)).trans_eq (Real.exp_log two_pos)
  norm_num [BitString.card, Real.rpow_neg zero_le_two] at h
  nlinarith

private theorem signcrypt_sep_insider_arith {adv : ℝ}
    (h : adv ≤ (100000 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (5 : ℝ) ^ 2) + 2 * 0 +
      2 * Real.log 2 * ((125 : ℝ) + 6) * ((2 * 0 + 2 : ℕ) : ℝ) / (100000 : ℝ) +
      (2 : ℝ) ^ (-(6 : ℝ))) : adv < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  norm_num [BitString.card, Real.rpow_neg zero_le_two] at h
  linarith

/-- **Salted vs. Unsalted Dual-DH Signcryption Separation Witness.**
On `G = ZMod 5` (`q = 5`, `g = 1`), `n = 4`, `S = 125`, `qOps = 1`, `T = 0`:
* In the unsalted (`Salt = Unit`) variant, explicit zero-RO-query preprocessing adversaries break
  outsider `INT-CTXT`, outsider `IND-CCA`, and insider-sender left-vs-right `IND-CPA` with exact
  probability / advantage `1`.
* In the salted (`Salt = BitString 20`) variant, every `(125, 0)`-`AI-ROM` adversary achieves
  probability / advantage strictly below `1 / 4` across all three security notions. -/
public theorem salted_vs_unsalted_signcrypt_separation :
    (∃ (hS₁ : Fintype.card (ZMod 5) * Fintype.card (ZMod 5) * 4 ≤ 125)
       (hS₂ : Fintype.card (ZMod 5) * Fintype.card (ZMod 5) * Fintype.card (ZMod 5) ≤ 125),
      (unsaltedSigncryptForgeAdversary (n := 4) 5 (1 : ZMod 5) hS₁).IsQueryBounded 0 ∧
      (unsaltedSigncryptInsiderAdversary (n := 3) 5 (1 : ZMod 5) hS₂).IsQueryBounded 0 ∧
      (Game.succProbability (signcryptIntCtxtGame 5 (1 : ZMod 5) 1
        (unsaltedSigncryptForgeAdversary (n := 4) 5 (1 : ZMod 5) hS₁)) : ℝ) = 1 ∧
      (Game.advantage
        (signcryptCcaRealGame 5 (1 : ZMod 5) 1
          (unsaltedSigncryptForgeAdversary (n := 4) 5 (1 : ZMod 5) hS₁))
        (signcryptCcaIdealGame 5 (1 : ZMod 5) 1
          (unsaltedSigncryptForgeAdversary (n := 4) 5 (1 : ZMod 5) hS₁)) : ℝ) = 1 ∧
      (Game.advantage
        (signcryptInsiderLRGame 5 (1 : ZMod 5) false
          (unsaltedSigncryptInsiderAdversary (n := 3) 5 (1 : ZMod 5) hS₂))
        (signcryptInsiderLRGame 5 (1 : ZMod 5) true
          (unsaltedSigncryptInsiderAdversary (n := 3) 5 (1 : ZMod 5) hS₂)) : ℝ) = 1) ∧
    (∀ {State : Type} (A : SigncryptAdversary (BitString 20) (ZMod 5) State 4 125),
      A.IsQueryBounded 0 →
      (Game.succProbability (signcryptIntCtxtGame 5 (1 : ZMod 5) 1 A) : ℝ) < 1 / 4 ∧
      (Game.advantage (signcryptCcaRealGame 5 (1 : ZMod 5) 1 A)
        (signcryptCcaIdealGame 5 (1 : ZMod 5) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SigncryptInsiderAdversary (BitString 20) (ZMod 5) State (BitString 4 × BitString 4) 5 4
        125),
      A.IsQueryBounded 0 →
      (Game.advantage (signcryptInsiderLRGame 5 (1 : ZMod 5) false A)
        (signcryptInsiderLRGame 5 (1 : ZMod 5) true A) : ℝ) < 1 / 4) := by
  have hgen : Function.Injective (fun x : ZMod 5 => x • (1 : ZMod 5)) := fun x y h => by
    simpa using h
  have hS₁ : Fintype.card (ZMod 5) * Fintype.card (ZMod 5) * 4 ≤ 125 := by decide
  have hS₂ : Fintype.card (ZMod 5) * Fintype.card (ZMod 5) * Fintype.card (ZMod 5) ≤ 125 := by
    decide
  refine ⟨⟨hS₁, hS₂, isQueryBounded_unsaltedSigncryptForgeAdversary 5 _ hS₁,
    isQueryBounded_unsaltedSigncryptInsiderAdversary 5 _ hS₂,
    succProbability_unsaltedSigncrypt_intCtxt_eq_one (1 : ZMod 5) 0 hS₁,
    advantage_unsaltedSigncrypt_indCca_eq_one (1 : ZMod 5) 0 hS₁,
    advantage_unsaltedSigncrypt_insiderLR_eq_one (1 : ZMod 5) hS₂⟩,
    fun A hA => ⟨?_, ?_⟩, fun A hA => ?_⟩
  · refine signcrypt_sep_intCtxt_arith ?_
    simpa only [Nat.cast_ofNat, Nat.cast_one] using airom_signcrypt_intCtxt_le_of_hit_le (q := 5)
      (qOps := 1) (P := 100000) (slack := 6) (ε := 0) hgen A hA (by norm_num) (by norm_num)
      fun O σ => by
        simp [succProbability_signcryptIntCtxtHit_eq_zero_of_zero_queries (q := 5) (qOps := 1)
          O (1 : ZMod 5) (hA.online_bounded σ)]
  · refine signcrypt_sep_cca_arith ?_
    simpa only [Nat.cast_ofNat, Nat.cast_one] using airom_signcrypt_indCca_le_of_hit_le (q := 5)
      (qOps := 1) (P := 100000) (slack := 6) (ε := 0) hgen A hA (by norm_num) (by norm_num)
      fun O σ => by
        simp [succProbability_signcryptCcaHit_eq_zero_of_zero_queries (q := 5) (qOps := 1)
          O (1 : ZMod 5) (hA.online_bounded σ)]
  · refine signcrypt_sep_insider_arith ?_
    simpa only [Nat.cast_ofNat, Nat.cast_one] using airom_signcrypt_insiderLR_le_of_hit_le (q := 5)
      (P := 100000) (slack := 6) (ε := 0) hgen A hA (by norm_num) (by norm_num) fun O σ => by
        simp [succProbability_signcryptInsiderHit_eq_zero_of_zero_queries (q := 5)
          O (1 : ZMod 5) (hA.online_bounded σ)]

/-- Closed non-vacuity check: exact correctness, receiver deniability, and direction separation
on `G = ZMod 5`. -/
private example (H : SigncryptDomain (BitString 4) (ZMod 5) 4 → BitString 4)
    (a : BitString 4) (skS skR e : ZMod 5) (m : BitString 4) :
    saltedUnsigncrypt H a skR (skS • (1 : ZMod 5)) (skR • (1 : ZMod 5))
        (saltedSigncrypt (1 : ZMod 5) H a skS (skS • (1 : ZMod 5)) (skR • (1 : ZMod 5)) e m) =
      some m ∧
    saltedSigncryptAsReceiver (1 : ZMod 5) H a skR (skS • (1 : ZMod 5)) (skR • (1 : ZMod 5)) e m =
      saltedSigncrypt (1 : ZMod 5) H a skS (skS • (1 : ZMod 5)) (skR • (1 : ZMod 5)) e m ∧
    (⟨a, (1 : ZMod 5), (2 : ZMod 5), 0, 0, 0, .pad⟩ : SigncryptDomain (BitString 4) (ZMod 5) 4) ≠
      ⟨a, (2 : ZMod 5), (1 : ZMod 5), 0, 0, 0, .pad⟩ :=
  ⟨saltedUnsigncrypt_signcrypt (1 : ZMod 5) H a skS skR e m,
   saltedSigncryptAsReceiver_eq_signcrypt (1 : ZMod 5) H a skS skR e m,
   signcryptDomain_direction_ne (by decide)⟩

/-- Closed non-vacuity check: boundary pure-ROM (`S = 0, P = 0, T = 0`) zero-advantage bound. -/
private example :
    let A : SigncryptInsiderAdversary Unit (ZMod 5) Unit (BitString 4 × BitString 4) 5 4 0 :=
      { preprocess := fun _ _ => false, online := fun _ _ => pure (.inr false) }
    (Game.advantage (signcryptInsiderLRGame 5 (1 : ZMod 5) false A)
      (signcryptInsiderLRGame 5 (1 : ZMod 5) true A) : ℝ) ≤ 0 := by
  intro A
  have hA : A.IsQueryBounded 0 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have h := rom_signcrypt_insiderLR_le_cdh (q := 5) (g := (1 : ZMod 5)) A hA
  simpa using h

end Cslib.Crypto.AIROM
