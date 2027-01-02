/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BellareMicaliOT.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security bounds for Bellare–Micali OT

Provides concrete finite-control (`ControlProfile` and `StageControlBudgets`) security reductions
with explicit wrapper resource formulas (`twoStageWrapperControlProfile`,
`twoStageWrapperControlBudget`, `keepPrepPostControlProfile`, `keepPrepPostControlBudget`) and
`F`-only existential glue constants in `Prop` (hoisted before `setup`, `maxLen`, and `ε`),
asymptotic recoveries, and fixed-group refutations for Bellare–Micali 1-out-of-2 oblivious transfer
with independent per-branch sender randomness
(`CslibFrontier/Crypto/Computational/BellareMicaliOT/Security.lean`), using the shared
`PrimeOrderGroupFamily.WithinWordCDHControl` / `PrimeOrderGroupFamily.WithinCDHControl` predicates
and `DecodablePrimeOrderGroupFamily.wordToTypedCDHAdversary` finite-control bridge in
`DiffieHellman.WordControlConcrete` and `DiffieHellman.Decodable.ControlConcrete`.

* **Receiver privacy:** unconditional statistical bound `2 / 2 ^ n` against arbitrary unbounded
  distinguishers (`bmOTReceiverPrivacy_indistinguishableWithin`).
* **Semi-honest sender privacy (`DDH`):** finite-control admissibility `WithinBMSemiHonestControl`
  and length-capped `WithinBMSemiHonestControlUpTo`, `F`-only existential reduction overheads
  `(kGlue, sGlue, c, d)` into `PrimeOrderGroupFamily.WithinDDHControl` via
  `Encryption.twoStageWrapperControlProfile`, concrete bound
  `ε_ddh + 4 * (∑' d, setup n d * (F.order d)⁻¹).toNNReal + 5 / 2 ^ n`
  (`bmOTSemiHonestSender_indistinguishableWithin_of_ddh`), and asymptotic recovery
  (`bmOTSemiHonestSenderSecure_of_ddhControlWithin`).
* **Malicious-receiver simultaneous recovery of independent uniform random group-element messages
  (`WordCDH` / `CDH`):** finite-control bounds `WithinBMMaliciousControl`,
  `WithinBMMaliciousControlUpTo`, and scalar `StageControlBudget` lifts into
  `WithinWordCDHControl` and `WithinCDHControl`, concrete bound
  `ε_cdh + (∑' d, setup n d * (F.order d)⁻¹).toNNReal + 8 / 2 ^ n`
  (`bmOTMaliciousBothMessages_succWithin_of_wordCDH`,
  `bmOTMaliciousBothMessages_succWithin_of_cdh`), and asymptotic recoveries.
* **Non-vacuity and fixed-group refutations:** `bmOTDoubleGenReceiver` and `bmOTGenCRSEnv` provide
  explicit finite-control witnesses whose lower bounds refute any sub-threshold concrete security
  claim on a fixed odd prime-order group (`not_bmOTMaliciousBothMessages_succWithin_const`,
  `not_bmOTSemiHonestSender_indistinguishableWithin_const`).

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.WithinBMSemiHonestControl`,
  `Cslib.Crypto.BellareMicaliOT.WithinBMSemiHonestControlUpTo`: two-stage finite-control
  admissibility predicates for semi-honest Bellare-Micali environments.
* `Cslib.Crypto.BellareMicaliOT.WithinBMMaliciousControl`,
  `Cslib.Crypto.BellareMicaliOT.WithinBMMaliciousControlUpTo`: two-stage finite-control
  admissibility predicates for malicious Bellare-Micali receivers.
* `Cslib.Crypto.BellareMicaliOT.bmOTDoubleGenReceiver`,
  `Cslib.Crypto.BellareMicaliOT.bmOTGenCRSEnv`: explicit uniform strict-PPT fixed-group
  refutation witnesses.

## Main results

* `Cslib.Crypto.BellareMicaliOT.bmOTReceiverPrivacy_indistinguishableWithin`:
  unconditional `2 / 2 ^ n` statistical receiver privacy.
* `Cslib.Crypto.BellareMicaliOT.exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher`,
  `Cslib.Crypto.BellareMicaliOT.exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary`,
  `Cslib.Crypto.BellareMicaliOT.exists_withinCDHControl_bmOTMalicious`: `F`-only existential
  finite-control reduction overheads into `WithinDDHControl`, `WithinWordCDHControl`, and
  `WithinCDHControl`.
* `Cslib.Crypto.BellareMicaliOT.bmOTSemiHonestSender_indistinguishableWithin_of_ddh`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSemiHonestSender_indistinguishableWithinUpTo_of_ddh`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSemiHonestSenderSecure_of_ddhControlWithin`: concrete and
  asymptotic semi-honest sender privacy from finite-control DDH bounds.
* `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessages_succWithin_of_wordCDH`,
  `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessages_succWithin_of_cdh`,
  `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessages_succWithinUpTo_of_wordCDH`,
  `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessages_succWithinUpTo_of_cdh`,
  `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin`,
  `Cslib.Crypto.BellareMicaliOT.bmOTMaliciousBothMessagesSecure_of_cdhControlWithin`: concrete and
  asymptotic malicious-receiver simultaneous-recovery bounds from `WordCDH` / `CDH`.
* `Cslib.Crypto.BellareMicaliOT.bmOTDoubleGenReceiver_succ_lower`,
  `Cslib.Crypto.BellareMicaliOT.not_bmOTMaliciousBothMessages_succWithin_const`,
  `Cslib.Crypto.BellareMicaliOT.bmOTGenCRSEnv_advantage_lower`,
  `Cslib.Crypto.BellareMicaliOT.not_bmOTSemiHonestSender_indistinguishableWithin_const`: fixed-group
  lower bounds and concrete finite-control refutations.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, so the theorems here
are presented as standalone concrete finite-control security results for this word-level CRS
Diffie–Hellman OT construction rather than cited-paper locator claims.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Cslib.Probability.ControlTime
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

attribute [local program_certificate]
  Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleExp
  Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
attribute [local fun_prop]
  Turing.MultiTapeTM.ComputableInPolyTime.binary_modInv'
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

/-! ### Concrete receiver privacy -/

/-- **Concrete statistical receiver privacy:** for every `setup`, `chooseCRS`, and even unbounded
distinguishers, Bellare–Micali OT hides the receiver's choice bit within statistical distance
`2 / 2 ^ n` (`< 1` whenever `n ≥ 2`). -/
theorem bmOTReceiverPrivacy_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (List Bool × List Bool)) :
    Game.IndistinguishableWithin
      (fun distinguish n => bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
      (fun distinguish n => bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n)
      (fun _ (_ : Unit) _ => True)
      (fun n _ => 2 / 2 ^ n) :=
  fun n _ distinguish _ => advantage_bmOTReceiverPrivacyGame_le F setup chooseCRS distinguish n

/-! ### Concrete semi-honest sender privacy -/

/-- Finite-control admissibility of a Bellare–Micali semi-honest environment `env` under separate
`choose` and `distinguish` `ControlProfile`s. -/
@[expose] def WithinBMSemiHonestControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (env : BMOTSemiHonestEnv F) : Prop :=
  WithinControlProfile (encBMOTEnvChooseIn F) encBMOTEnvChooseOut n B.choose env.choose ∧
    WithinControlProfile (encBMOTEnvDistIn F) encBool n B.guess env.distinguish

/-- Length-capped scalar `StageControlBudgets` admissibility of a Bellare–Micali semi-honest
environment `env`. -/
@[expose] def WithinBMSemiHonestControlUpTo (F : PrimeOrderGroupFamily)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (env : BMOTSemiHonestEnv F) : Prop :=
  WithinControlProfileUpTo (encBMOTEnvChooseIn F) encBMOTEnvChooseOut chooseLen n B.choose
      env.choose ∧
    WithinControlProfileUpTo (encBMOTEnvDistIn F) encBool
      (fun k => guessLen k B.choose.steps) n B.guess env.distinguish

/-- Enlarging both stage profiles preserves `WithinBMSemiHonestControl`. -/
theorem WithinBMSemiHonestControl.mono {F : PrimeOrderGroupFamily} {n : ℕ}
    {B₁ B₂ : StageControlProfile} {env : BMOTSemiHonestEnv F}
    (hw : WithinBMSemiHonestControl F n B₁ env)
    (hcT : B₁.choose.tapes ≤ B₂.choose.tapes) (hcS : B₁.choose.states ≤ B₂.choose.states)
    (hcP : ∀ m, B₁.choose.profile m ≤ B₂.choose.profile m)
    (hgT : B₁.guess.tapes ≤ B₂.guess.tapes) (hgS : B₁.guess.states ≤ B₂.guess.states)
    (hgP : ∀ m, B₁.guess.profile m ≤ B₂.guess.profile m) :
    WithinBMSemiHonestControl F n B₂ env :=
  ⟨hw.1.mono hcT hcS fun _ => hcP _, hw.2.mono hgT hgS fun _ => hgP _⟩

/-- Zero `choose` control states reject every semi-honest environment under
`WithinBMSemiHonestControl`. -/
theorem not_withinBMSemiHonestControl_zero_choose_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {guess : ControlProfile}
    {env : BMOTSemiHonestEnv F} :
    ¬ WithinBMSemiHonestControl F n ⟨⟨tapes, 0, profile⟩, guess⟩ env :=
  fun h => not_computesInControlTimeOn_zero_states h.1

/-- Zero `distinguish` control states reject every semi-honest environment under
`WithinBMSemiHonestControl`. -/
theorem not_withinBMSemiHonestControl_zero_guess_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {choose : ControlProfile}
    {env : BMOTSemiHonestEnv F} :
    ¬ WithinBMSemiHonestControl F n ⟨choose, ⟨tapes, 0, profile⟩⟩ env :=
  fun h => not_computesInControlTimeOn_zero_states h.2

/-- Every uniform strict-PPT semi-honest environment `env` runs within a single polynomial
`StageControlProfile` for all security parameters `n`. -/
theorem BMOTSemiHonestEnv.IsPPT.exists_withinBMSemiHonestControl {F : PrimeOrderGroupFamily}
    {env : BMOTSemiHonestEnv F} (henv : env.IsPPT) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinBMSemiHonestControl F n B env := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn henv.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn henv.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- **Adversary-independent finite-control overhead for the semi-honest DDH reduction:** fixed
constants `(kGlue, sGlue, c, d)` map every `WithinBMSemiHonestControl` environment to
`PrimeOrderGroupFamily.WithinDDHControl` for `bmOTSemiHonestToDDHDistinguisher`. -/
theorem exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : StageControlProfile) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily),
        WithinBMSemiHonestControl F.toPrimeOrderGroupFamily n B env →
        F.toPrimeOrderGroupFamily.WithinDDHControl n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (bmOTSemiHonestToDDHDistinguisher F env) := by
  let prep₁ (x : F.toPrimeOrderGroupFamily.DDHInput) :
      BMOTEnvChooseIn F.toPrimeOrderGroupFamily :=
    ⟨x.secParam, x.groupParameters, F.encode x.groupParameters x.leftPublic⟩
  let cond (xc : F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) : Bool :=
    F.isElem (xc.1.groupParameters, xc.2.msg₀) && F.isElem (xc.1.groupParameters, xc.2.msg₁) &&
      (F.encode xc.1.groupParameters xc.1.leftPublic != F.encode xc.1.groupParameters 0) &&
      decide (2 < F.order xc.1.groupParameters)
  let glue (xc : F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) : ProbComp (ℕ × ℕ) := do
    let bRaw ← F.sampleNonzeroExp xc.1.secParam xc.1.groupParameters
    let rChosen ← F.sampleNonzeroExp xc.1.secParam xc.1.groupParameters
    return (bRaw, rChosen)
  let prep₂ (w : (F.toPrimeOrderGroupFamily.DDHInput × BMOTEnvChooseOut) × (ℕ × ℕ)) :
      BMOTEnvDistIn F.toPrimeOrderGroupFamily :=
    let x := w.1.1
    let ch := w.1.2
    let cWord := F.encode x.groupParameters x.leftPublic
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily x.groupParameters cWord ch.choice w.2.1
    let msg := (bmOTReceiverMsgOf F x.groupParameters cWord ch.choice b).getD ⟨[], []⟩
    let ephC := F.encodeElGamalPublicKey (x.groupParameters, w.2.2)
    let ephU := F.encode x.groupParameters x.rightPublic
    let bodyC := F.add (x.groupParameters, F.smul (x.groupParameters, b, ephC),
      if ch.choice then ch.msg₁ else ch.msg₀)
    let bodyU := F.add (x.groupParameters,
      F.decodeElGamal (x.groupParameters, b, ephU, F.encode x.groupParameters x.candidateShared),
      if ch.choice then ch.msg₀ else ch.msg₁)
    let resp : BMOTSenderResp :=
      if ch.choice then ⟨true, ephU, ephC, bodyU, bodyC⟩
      else ⟨true, ephC, ephU, bodyC, bodyU⟩
    ⟨x.secParam, x.groupParameters, cWord, b, msg, resp, ch.state⟩
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStageMasked_controlTime (fallback := false)
      (encX := F.toPrimeOrderGroupFamily.encDDHInput)
      (encI₁ := encBMOTEnvChooseIn F.toPrimeOrderGroupFamily)
      (encC₁ := encBMOTEnvChooseOut) (encΓ := encProd encNat encNat)
      (encI₂ := encBMOTEnvDistIn F.toPrimeOrderGroupFamily) (encC₂ := encBool) (encOut := encBool)
      (prep₁ := prep₁) (cond := cond) (glue := glue) (prep₂ := prep₂) (post := fun u => u.2)
      (by polytime) (by polytime) (by realize_ppt [glue]) (by polytime) (by polytime)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B env henv => ?_⟩
  refine (hwrap n B env.choose env.distinguish henv.1 henv.2).congr fun x => ?_
  dsimp only [bmOTSemiHonestToDDHDistinguisher, prep₁, cond, glue, prep₂]
  simp only [ProbComp.eval_bind, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  by_cases hcnd : (F.isElem (x.groupParameters, c₁.msg₀) &&
      F.isElem (x.groupParameters, c₁.msg₁) &&
      (F.encode x.groupParameters x.leftPublic != F.encode x.groupParameters 0) &&
      decide (2 < F.order x.groupParameters)) = true
  · simp only [hcnd, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcnd
    obtain ⟨c, hcEq⟩ := F.smul_generator_surjective x.groupParameters x.leftPublic
    dsimp only at hcEq
    have hcz : c ≠ 0 := fun h => hcnd.1.2 (by rw [← hcEq, h, zero_smul])
    refine PMF.bind_congr_on_support _ _ _ fun bRaw hbRaw => ?_
    obtain ⟨hb1, hblt⟩ := F.mem_support_sampleNonzeroExp x.secParam x.groupParameters hbRaw
    simp only [← hcEq,
      bmOTReceiverMsgOf_bmOTReceiverScalar F x.groupParameters hcnd.2 hcz c₁.choice hb1 hblt,
      Option.getD_some]
  · simp [hcnd, ProbComp.eval_pure, pmf_norm]

/-- **Concrete finite-control semi-honest sender privacy (`ControlProfile`):** `F`-only existential
glue constants `(kGlue, sGlue, c, d)` (independent of `setup` and `ε`) lift concrete DDH security
`(WithinDDHControl F, ε)` through the explicit `twoStageWrapperControlProfile` formula with
additive expected inverse-order slack `4 * expected_inv_order` plus fair-coin slack `5 / 2 ^ n`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem bmOTSemiHonestSender_indistinguishableWithin_of_ddh
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame setup)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
          (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) ε →
        Game.IndistinguishableWithin
          (fun env n => bmOTSemiHonestSenderRealGame F setup env n)
          (fun env n => bmOTSemiHonestSenderIdealGame F setup env n)
          (WithinBMSemiHonestControl F.toPrimeOrderGroupFamily)
          fun n B =>
            ε n (twoStageWrapperControlProfile kGlue sGlue c d B) +
              4 * (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal + 5 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher F
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup {ε} hDDH n B env henv => ?_⟩
  exact (advantage_bmOTSemiHonestSender_le_ddh F setup env n).trans
    (add_le_add (add_le_add (hDDH n _ _ (hmap n B env henv)) le_rfl) le_rfl)

/-- **Concrete finite-control semi-honest sender privacy (`StageControlBudgets`):** `F`-only
existential glue constants `(kGlue, sGlue, c, d)` (independent of `setup`, `maxLen`, and `ε`) lift
length-capped scalar DDH security through `twoStageWrapperControlBudget` with additive expected
inverse-order slack `4 * expected_inv_order` plus fair-coin slack `5 / 2 ^ n`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem bmOTSemiHonestSender_indistinguishableWithinUpTo_of_ddh
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.IndistinguishableWithin
          (F.toPrimeOrderGroupFamily.ddhRealGame setup)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
          (fun n b D =>
            WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encDDHInput encBool maxLen n b
              fun x => D x.secParam x.groupParameters x.leftPublic x.rightPublic x.candidateShared)
          ε →
        Game.IndistinguishableWithin
          (fun env n => bmOTSemiHonestSenderRealGame F setup env n)
          (fun env n => bmOTSemiHonestSenderIdealGame F setup env n)
          (WithinBMSemiHonestControlUpTo F.toPrimeOrderGroupFamily
            (fun k => gluePoly c d (maxLen k))
            (fun k tMax => stageGuessControlLen c d tMax (maxLen k)))
          fun n B =>
            ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
              4 * (∑' desc, setup n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal + 5 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinDDHControl_bmOTSemiHonestToDDHDistinguisher F
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup maxLen {ε} hDDH n B env henv => ?_⟩
  have hred := withinControlProfileUpTo_of_twoStageControl
    (fun B' h1 h2 => hmap n B' env ⟨h1, h2⟩) henv.1 henv.2
  exact (advantage_bmOTSemiHonestSender_le_ddh F setup env n).trans
    (add_le_add (add_le_add (hDDH n _ _ hred) le_rfl) le_rfl)

/-- Recover asymptotic `DDH.bmOTSemiHonestSenderSecure`-style security for every PPT semi-honest
environment from finite-control `WithinBMSemiHonestControl` bounds whose concrete error is
negligible along every polynomially bounded `StageControlProfile`. -/
theorem bmOTSemiHonestSenderSecure_of_ddhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame setup)
      (F.toPrimeOrderGroupFamily.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily, env.IsPPT →
      Negligible fun n =>
        Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
          (bmOTSemiHonestSenderIdealGame F setup env n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ :=
    bmOTSemiHonestSender_indistinguishableWithin_of_ddh F
  have hord := (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg).negligible_expected_inv_order
  intro env henv
  obtain ⟨B, hBc, hBg, hwithin⟩ := henv.exists_withinBMSemiHonestControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hBc hBg)
  negligible using fun n => hconc setup hDDH n B env (hwithin n)

/-! ### Concrete malicious-receiver simultaneous-recovery security -/

/-- Finite-control admissibility of a malicious receiver `R` under separate `choose` and `guess`
`ControlProfile`s. -/
@[expose] def WithinBMMaliciousControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (R : BMOTMaliciousReceiver F) : Prop :=
  WithinControlProfile (encBMOTEnvChooseIn F) encBMOTMalChooseOut n B.choose R.choose ∧
    WithinControlProfile (encBMOTMalGuessIn F) (encProd encBits encBits) n B.guess R.guess

/-- Length-capped scalar `StageControlBudgets` admissibility of a malicious receiver `R`. -/
@[expose] def WithinBMMaliciousControlUpTo (F : PrimeOrderGroupFamily)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ) (B : StageControlBudgets)
    (R : BMOTMaliciousReceiver F) : Prop :=
  WithinControlProfileUpTo (encBMOTEnvChooseIn F) encBMOTMalChooseOut chooseLen n B.choose
      R.choose ∧
    WithinControlProfileUpTo (encBMOTMalGuessIn F) (encProd encBits encBits)
      (fun k => guessLen k B.choose.steps) n B.guess R.guess

/-- Enlarging both stage profiles preserves `WithinBMMaliciousControl`. -/
theorem WithinBMMaliciousControl.mono {F : PrimeOrderGroupFamily} {n : ℕ}
    {B₁ B₂ : StageControlProfile} {R : BMOTMaliciousReceiver F}
    (hw : WithinBMMaliciousControl F n B₁ R)
    (hcT : B₁.choose.tapes ≤ B₂.choose.tapes) (hcS : B₁.choose.states ≤ B₂.choose.states)
    (hcP : ∀ m, B₁.choose.profile m ≤ B₂.choose.profile m)
    (hgT : B₁.guess.tapes ≤ B₂.guess.tapes) (hgS : B₁.guess.states ≤ B₂.guess.states)
    (hgP : ∀ m, B₁.guess.profile m ≤ B₂.guess.profile m) :
    WithinBMMaliciousControl F n B₂ R :=
  ⟨hw.1.mono hcT hcS fun _ => hcP _, hw.2.mono hgT hgS fun _ => hgP _⟩

/-- Zero `choose` control states reject every malicious receiver under
`WithinBMMaliciousControl`. -/
theorem not_withinBMMaliciousControl_zero_choose_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {guess : ControlProfile} {R : BMOTMaliciousReceiver F} :
    ¬ WithinBMMaliciousControl F n ⟨⟨tapes, 0, profile⟩, guess⟩ R :=
  fun h => not_computesInControlTimeOn_zero_states h.1

/-- Zero `guess` control states reject every malicious receiver under
`WithinBMMaliciousControl`. -/
theorem not_withinBMMaliciousControl_zero_guess_states {F : PrimeOrderGroupFamily}
    {n tapes : ℕ} {profile : ℕ → ℕ} {choose : ControlProfile} {R : BMOTMaliciousReceiver F} :
    ¬ WithinBMMaliciousControl F n ⟨choose, ⟨tapes, 0, profile⟩⟩ R :=
  fun h => not_computesInControlTimeOn_zero_states h.2

/-- Every uniform strict-PPT malicious receiver `R` runs within a single polynomial
`StageControlProfile` for all security parameters `n`. -/
theorem BMOTMaliciousReceiver.IsPPT.exists_withinBMMaliciousControl {F : PrimeOrderGroupFamily}
    {R : BMOTMaliciousReceiver F} (hR : R.IsPPT) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧ ∀ n, WithinBMMaliciousControl F n B R := by
  obtain ⟨bChoose, hcChoose, hwChoose⟩ := exists_withinControlProfile_of_isPPTOn hR.1
  obtain ⟨bGuess, hcGuess, hwGuess⟩ := exists_withinControlProfile_of_isPPTOn hR.2
  exact ⟨⟨bChoose, bGuess⟩, hcChoose, hcGuess, fun n => ⟨hwChoose n, hwGuess n⟩⟩

/-- **Adversary-independent finite-control overhead for `bmOTMaliciousToWordCDHAdversary`:** fixed
constants `(kGlue, sGlue, c, d)` lift every `WithinBMMaliciousControl` receiver to
`WithinWordCDHControl`. -/
theorem exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : StageControlProfile) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily),
        WithinBMMaliciousControl F.toPrimeOrderGroupFamily n B R →
        PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (bmOTMaliciousToWordCDHAdversary F R) := by
  let prep₁ (x : ℕ × F.Desc × List Bool × List Bool) :
      BMOTEnvChooseIn F.toPrimeOrderGroupFamily :=
    ⟨x.1, x.2.1, x.2.2.1⟩
  let cond (xc : (ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) : Bool :=
    bmOTValidQuery F xc.1.2.1 xc.1.2.2.1 xc.2.query
  let glue (xc : (ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) :
      ProbComp (ℕ × ℕ × ℕ) := do
    let α ← F.sampleNonzeroExp xc.1.1 xc.1.2.1
    let u₀ ← F.sampleExp xc.1.1 xc.1.2.1
    let u₁ ← F.sampleExp xc.1.1 xc.1.2.1
    return (α, u₀, u₁)
  let prep₂ (w : ((ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) × (ℕ × ℕ × ℕ)) :
      BMOTMalGuessIn F.toPrimeOrderGroupFamily :=
    let x := w.1.1
    let ch := w.1.2
    let u := w.2
    let eph₁ := F.smul (x.2.1, u.1, x.2.2.2)
    let c₀Word := F.encodeElGamalPublicKey (x.2.1, u.2.1)
    let c₁Word := F.encodeElGamalPublicKey (x.2.1, u.2.2)
    let resp : BMOTSenderResp := ⟨true, x.2.2.2, eph₁, c₀Word, c₁Word⟩
    ⟨x.1, x.2.1, x.2.2.1, resp, ch.state⟩
  let post (u : (((ℕ × F.Desc × List Bool × List Bool) × BMOTMalChooseOut) × (ℕ × ℕ × ℕ)) ×
      (List Bool × List Bool)) : List Bool :=
    let d := u.1.1.1.2.1
    let bWord := u.1.1.1.2.2.2
    let α := u.1.2.1
    let c₀Word := F.encodeElGamalPublicKey (d, u.1.2.2.1)
    let c₁Word := F.encodeElGamalPublicKey (d, u.1.2.2.2)
    let zeroWord := F.encodeElGamalPublicKey (d, 0)
    if bWord == zeroWord then zeroWord
    else F.add (d, F.decodeElGamal (d, 1, u.2.1, c₀Word),
      F.smul (d, BinaryGcd.modInv α (F.order d), F.decodeElGamal (d, 1, u.2.2, c₁Word)))
  have hprep₁ : ComputableInPolyTime prep₁ F.toPrimeOrderGroupFamily.encWordCDHInput
      (encBMOTEnvChooseIn F.toPrimeOrderGroupFamily) := by
    polytime [prep₁]
  have hcond : ComputableInPolyTime cond
      (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut) encBool := by
    polytime [cond]
  have hglue : IsPPTOn
      (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
      (encProd encNat (encProd encNat encNat)) glue := by
    realize_ppt [glue]
  have hprep₂ : ComputableInPolyTime prep₂
      (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
        (encProd encNat (encProd encNat encNat)))
      (encBMOTMalGuessIn F.toPrimeOrderGroupFamily) := by
    polytime [prep₂]
  have hpost : ComputableInPolyTime post
      (encProd (encProd (encProd F.toPrimeOrderGroupFamily.encWordCDHInput encBMOTMalChooseOut)
        (encProd encNat (encProd encNat encNat))) (encProd encBits encBits)) encBits := by
    polytime [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStageMasked_controlTime (fallback := []) hprep₁ hcond hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B R hR => ?_⟩
  exact (hwrap n B R.choose R.guess hR.1 hR.2).congr fun x => by
    simp only [bmOTMaliciousToWordCDHAdversary, prep₁, cond, glue, prep₂, post, ProbComp.eval_bind,
      pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    by_cases hv : bmOTValidQuery F x.2.1 x.2.2.1 ch.query = true
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun u₀ =>
        congrArg (PMF.bind _) (funext fun u₁ => congrArg (PMF.bind _) (funext fun g => ?_))))
      rw [apply_ite ProbComp.eval, ProbComp.eval_pure, ProbComp.eval_pure, apply_ite PMF.pure]
    · simp [hv, ProbComp.eval_pure, pmf_norm]

/-- **Adversary-independent finite-control overhead for the composed typed-CDH reduction:** `F`-only
existential constants `(kW, sW, cW, dW, kR, sR, cR, dR)` lift every `WithinBMMaliciousControl`
receiver to `WithinCDHControl` for
`F.wordToTypedCDHAdversary (bmOTMaliciousToWordCDHAdversary F R)`. -/
theorem exists_withinCDHControl_bmOTMalicious (F : DecodablePrimeOrderGroupFamily) :
    ∃ kW sW cW dW kR sR cR dR : ℕ, 1 ≤ cW ∧ 1 ≤ dW ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ (n : ℕ) (B : StageControlProfile) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily),
        WithinBMMaliciousControl F.toPrimeOrderGroupFamily n B R →
        PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily n
          (keepPrepPostControlProfile kW sW cW dW
            (twoStageWrapperControlProfile kR sR cR dR B))
          (F.wordToTypedCDHAdversary (bmOTMaliciousToWordCDHAdversary F R)) := by
  obtain ⟨kW, sW, cW, dW, hcW, hdW, hwordMap⟩ :=
    DecodablePrimeOrderGroupFamily.exists_withinCDHControl_wordToTypedCDHAdversary F
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hmalMap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  exact ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR,
    fun n B R hR => hwordMap n _ _ (hmalMap n B R hR)⟩

/-- **Concrete finite-control malicious-receiver security (`WordCDH`, `ControlProfile`):** `F`-only
existential glue constants `(kGlue, sGlue, c, d)` (independent of `setup` and `ε`) lift concrete
word-CDH security `(WithinWordCDHControl F, ε)` through `twoStageWrapperControlProfile` to
simultaneous-recovery security for independent uniform random group-element messages, with expected
inverse-order slack plus `8 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithin_of_wordCDH
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
          (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) ε →
        Game.SuccWithin
          (bmOTMaliciousBothMessagesGame F setup)
          (WithinBMMaliciousControl F.toPrimeOrderGroupFamily)
          fun n B =>
            ε n (twoStageWrapperControlProfile kGlue sGlue c d B) +
              (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup {ε} hCDH n B R hR => ?_⟩
  exact (succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n).trans
    (add_le_add (add_le_add (hCDH n _ _ (hmap n B R hR)) le_rfl) le_rfl)

/-- **Concrete finite-control malicious-receiver security (`CDH`, `ControlProfile`):** `F`-only
existential glue constants `(kW, sW, cW, dW, kR, sR, cR, dR)` (independent of `setup` and `ε`) lift
concrete typed CDH security `(WithinCDHControl F, ε)` through `keepPrepPostControlProfile` and
`twoStageWrapperControlProfile` to simultaneous-recovery security for independent uniform random
group-element messages, with expected inverse-order slack plus `8 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithin_of_cdh
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kW sW cW dW kR sR cR dR : ℕ, 1 ≤ cW ∧ 1 ≤ dW ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ (setup : ℕ → PMF F.Desc) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
          (PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily) ε →
        Game.SuccWithin
          (bmOTMaliciousBothMessagesGame F setup)
          (WithinBMMaliciousControl F.toPrimeOrderGroupFamily)
          fun n B =>
            ε n (keepPrepPostControlProfile kW sW cW dW
              (twoStageWrapperControlProfile kR sR cR dR B)) +
              (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  obtain ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR, hmap⟩ :=
    exists_withinCDHControl_bmOTMalicious F
  refine ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR, fun setup {ε} hCDH n B R hR => ?_⟩
  have hword := F.succProbability_cdhWordGame_le_cdhGame setup
    (bmOTMaliciousToWordCDHAdversary F R) n
  exact (succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n).trans
    (add_le_add (add_le_add (hword.trans (hCDH n _ _ (hmap n B R hR))) le_rfl) le_rfl)

/-- **Concrete finite-control malicious-receiver security (`WordCDH`, `StageControlBudgets`):**
`F`-only existential glue constants `(kGlue, sGlue, c, d)` (independent of `setup`, `maxLen`, and
`ε`) lift length-capped scalar word-CDH security through `twoStageWrapperControlBudget` to
simultaneous-recovery security for independent uniform random group-element messages, with expected
inverse-order slack plus `8 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithinUpTo_of_wordCDH
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
          (fun n b A => WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encWordCDHInput encBits
            maxLen n b fun x => A x.1 x.2)
          ε →
        Game.SuccWithin
          (bmOTMaliciousBothMessagesGame F setup)
          (WithinBMMaliciousControlUpTo F.toPrimeOrderGroupFamily
            (fun k => gluePoly c d (maxLen k))
            (fun k tMax => stageGuessControlLen c d tMax (maxLen k)))
          fun n B =>
            ε n (twoStageWrapperControlBudget kGlue sGlue c d B (maxLen n)) +
              (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun setup maxLen {ε} hCDH n B R hR => ?_⟩
  have hred := withinControlProfileUpTo_of_twoStageControl
    (fun B' h1 h2 => hmap n B' R ⟨h1, h2⟩) hR.1 hR.2
  exact (succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n).trans
    (add_le_add (add_le_add (hCDH n _ _ hred) le_rfl) le_rfl)

/-- **Concrete finite-control malicious-receiver security (`CDH`, `StageControlBudgets`):**
`F`-only existential glue constants `(kW, sW, cW, dW, kR, sR, cR, dR)` (independent of `setup`,
`maxLen`, and `ε`) lift length-capped scalar typed CDH security through `keepPrepPostControlBudget`
and `twoStageWrapperControlBudget` to simultaneous-recovery security for independent uniform random
group-element messages, with expected inverse-order slack plus `8 / 2 ^ n`. -/
theorem bmOTMaliciousBothMessages_succWithinUpTo_of_cdh
    (F : DecodablePrimeOrderGroupFamily) :
    ∃ kW sW cW dW kR sR cR dR : ℕ, 1 ≤ cW ∧ 1 ≤ dW ∧ 1 ≤ cR ∧ 1 ≤ dR ∧
      ∀ (setup : ℕ → PMF F.Desc) (maxLen : ℕ → ℕ) {ε : ℕ → StageControlBudget → ℝ≥0},
        Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
          (fun n b A => WithinControlProfileUpTo F.toPrimeOrderGroupFamily.encCDHInput encBits
            maxLen n b fun x => F.encode x.groupParameters <$>
              A x.secParam x.groupParameters x.leftPublic x.rightPublic)
          ε →
        Game.SuccWithin
          (bmOTMaliciousBothMessagesGame F setup)
          (WithinBMMaliciousControlUpTo F.toPrimeOrderGroupFamily
            (fun k => gluePoly cR dR (gluePoly cW dW (maxLen k)))
            (fun k tMax => stageGuessControlLen cR dR tMax (gluePoly cW dW (maxLen k))))
          fun n B =>
            ε n (keepPrepPostControlBudget kW sW cW dW
              (twoStageWrapperControlBudget kR sR cR dR B (gluePoly cW dW (maxLen n))) (maxLen n)) +
              (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  obtain ⟨kW, sW, cW, dW, hcW, hdW, hwordMap⟩ :=
    DecodablePrimeOrderGroupFamily.exists_withinCDHControl_wordToTypedCDHAdversary F
  obtain ⟨kR, sR, cR, dR, hcR, hdR, hmalMap⟩ :=
    exists_withinWordCDHControl_bmOTMaliciousToWordCDHAdversary F
  refine ⟨kW, sW, cW, dW, kR, sR, cR, dR, hcW, hdW, hcR, hdR,
    fun setup maxLen {ε} hCDH n B R hR => ?_⟩
  have hwordUpTo := withinControlProfileUpTo_of_twoStageControl
    (fun B' h1 h2 => hmalMap n B' R ⟨h1, h2⟩) hR.1 hR.2
  have hcdhUpTo := DecodablePrimeOrderGroupFamily.withinCDHControlUpTo_wordToTypedCDHAdversary
    (hwordMap n · (bmOTMaliciousToWordCDHAdversary F R)) hwordUpTo
  have hword := F.succProbability_cdhWordGame_le_cdhGame setup
    (bmOTMaliciousToWordCDHAdversary F R) n
  exact (succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R n).trans
    (add_le_add (add_le_add (hword.trans (hCDH n _ _ hcdhUpTo)) le_rfl) le_rfl)

/-- Recover asymptotic malicious-receiver simultaneous-recovery security (for independent uniform
random group-element messages) from finite-control `WithinWordCDHControl` bounds. -/
theorem bmOTMaliciousBothMessagesSecure_of_wordCDHControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (PrimeOrderGroupFamily.WithinWordCDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily, R.IsPPT →
      Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ :=
    bmOTMaliciousBothMessages_succWithin_of_wordCDH F
  have hord :=
    (PrimeOrderGroupFamily.cdh_of_wordControlWithin hCDH hneg).negligible_expected_inv_order
  intro R hR
  obtain ⟨B, hBc, hBg, hwithin⟩ := hR.exists_withinBMMaliciousControl
  have _ := hneg (twoStageWrapperControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_twoStageWrapperSteps hBc hBg)
  negligible using fun n => hconc setup hCDH n B R (hwithin n)

/-- Recover asymptotic malicious-receiver simultaneous-recovery security (for independent uniform
random group-element messages) from finite-control `WithinCDHControl` bounds. -/
theorem bmOTMaliciousBothMessagesSecure_of_cdhControlWithin
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhGame setup)
      (PrimeOrderGroupFamily.WithinCDHControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    ∀ R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily, R.IsPPT →
      Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  obtain ⟨kW, sW, cW, dW, kR, sR, cR, dR, _, _, _, _, hconc⟩ :=
    bmOTMaliciousBothMessages_succWithin_of_cdh F
  have hord := (PrimeOrderGroupFamily.cdh_of_controlWithin hCDH hneg).negligible_expected_inv_order
  intro R hR
  obtain ⟨B, hBc, hBg, hwithin⟩ := hR.exists_withinBMMaliciousControl
  have _ := hneg (keepPrepPostControlProfile kW sW cW dW
    (twoStageWrapperControlProfile kR sR cR dR B))
    (polynomiallyBounded_keepPrepPostSteps (polynomiallyBounded_twoStageWrapperSteps hBc hBg))
  negligible using fun n => hconc setup hCDH n B R (hwithin n)

/-! ### Non-vacuity and fixed-group refutation witnesses -/

/-- Uniform strict-PPT malicious receiver that sets `pk₀ = g`, `pk₁ = g` and decrypts both
branches with secret key `1`. On any odd prime-order group (`2 < F.order d`), whenever the
non-identity CRS hits `C = 2 • g` (probability `≈ 1 / (q - 1) ≥ 1 / q`), both branches decrypt to
`(m₀, m₁)`. -/
@[expose] noncomputable def bmOTDoubleGenReceiver (F : DecodablePrimeOrderGroupFamily) :
    BMOTMaliciousReceiver F.toPrimeOrderGroupFamily where
  choose inp :=
    let gWord := F.encodeElGamalPublicKey (inp.desc, 1)
    pure ⟨⟨gWord, gWord⟩, []⟩
  guess inp :=
    pure (F.decodeElGamal (inp.desc, 1, inp.resp.ephemeral₀, inp.resp.body₀),
      F.decodeElGamal (inp.desc, 1, inp.resp.ephemeral₁, inp.resp.body₁))

/-- `bmOTDoubleGenReceiver` is uniform strict PPT. -/
theorem isPPT_bmOTDoubleGenReceiver (F : DecodablePrimeOrderGroupFamily) :
    (bmOTDoubleGenReceiver F).IsPPT := by
  refine ⟨?_, ?_⟩
  · realize_ppt [bmOTDoubleGenReceiver]
  · realize_ppt [bmOTDoubleGenReceiver]

/-- Kernel reduction for `bmOTDoubleGenReceiver` on a fixed group `d`. -/
private noncomputable def bmOTDoubleGenKernel (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) (c : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let gWord := F.encode d g
  (ProbComp.eval (F.sampleExp n d)).bind fun μ₀ =>
    (ProbComp.eval (F.sampleExp n d)).bind fun μ₁ =>
      if bmOTValidQuery F d (F.encode d (c • g)) ⟨gWord, gWord⟩ then
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r₀ =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun r₁ =>
            let m₀ := F.encode d ((μ₀ : ZMod (F.order d)) • g)
            let m₁ := F.encode d ((μ₁ : ZMod (F.order d)) • g)
            let c₀ := F.encodeElGamalEncrypt (d, gWord, m₀, r₀)
            let c₁ := F.encodeElGamalEncrypt (d, gWord, m₁, r₁)
            PMF.pure
              ((F.decodeElGamal (d, 1, F.encode d ((r₀ : ZMod (F.order d)) • g), c₀.2) == m₀) &&
               (F.decodeElGamal (d, 1, F.encode d ((r₁ : ZMod (F.order d)) • g), c₁.2) == m₁))
      else PMF.pure false

private theorem bmOTDoubleGenReceiver_game_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (n : ℕ) :
    bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) (bmOTDoubleGenReceiver F) n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun cNat =>
        bmOTDoubleGenKernel F d n (cNat : ZMod (F.order d)) := by
  let g := F.generator d
  simp only [bmOTMaliciousBothMessagesGame, Game.withSetup, bmOTSetup, bmOTDoubleGenReceiver,
    bmOTSenderRespond, F.encodeElGamalPublicKey_eq_encode, F.isElem_encode, Bool.and_true,
    Nat.cast_one, one_smul, bmOTDoubleGenKernel]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun cNat => congrArg (PMF.bind _) (funext fun μ₀ =>
    congrArg (PMF.bind _) (funext fun μ₁ => ?_)))
  by_cases hv : bmOTValidQuery F d (F.encode d ((cNat : ZMod (F.order d)) • g))
      ⟨F.encode d g, F.encode d g⟩ = true
  · simp only [g, hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, Bool.true_and, pmf_norm]
  · simp only [g, hv, Bool.false_eq_true, ↓reduceIte, Bool.false_and, rhl_inline]

/-- Concrete fixed-group success lower bound for `bmOTDoubleGenReceiver` on any odd prime-order
group (`2 < F.order d`): `(F.order d)⁻¹ ≤ succProbability + 1 / 2 ^ n`. -/
theorem bmOTDoubleGenReceiver_succ_lower (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) :
    ((F.order d : ℝ≥0)⁻¹) ≤
      Game.succProbability (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d)
        (bmOTDoubleGenReceiver F) n) + 1 / 2 ^ n := by
  have h2ne : (2 : ZMod (F.order d)) ≠ 0 := by
    intro h
    have hdvd : F.order d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (F.order d)).mp h
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  let u2 : (ZMod (F.order d))ˣ := Units.mk0 2 h2ne
  have hK2 : bmOTDoubleGenKernel F d n (u2 : ZMod (F.order d)) = PMF.pure true := by
    have hv2 : bmOTValidQuery F d (F.encode d ((2 : ZMod (F.order d)) • F.generator d))
        ⟨F.encode d (F.generator d), F.encode d (F.generator d)⟩ = true := by
      rw [bmOTValidQuery_eq_true_iff]
      refine ⟨?_, F.generator d, F.generator d, F.generator_ne_zero d, F.generator_ne_zero d,
        rfl, rfl, by module⟩
      intro h0
      rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
      exact h2ne (F.smul_generator_injective d h0)
    have hdec (μ r : ℕ) :
        F.decodeElGamal (d, 1, F.encode d ((r : ZMod (F.order d)) • F.generator d),
          (F.encodeElGamalEncrypt (d, F.encode d (F.generator d),
            F.encode d ((μ : ZMod (F.order d)) • F.generator d), r)).2) =
          F.encode d ((μ : ZMod (F.order d)) • F.generator d) := by
      simp only [F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
        ElGamal.encrypt, F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt,
        ElGamal.decrypt, Nat.cast_one, one_smul]
      congr 1
      abel
    simp only [bmOTDoubleGenKernel, u2, Units.val_mk0, hv2, ↓reduceIte, hdec, beq_self_eq_true,
      Bool.and_self, PMF.bind_const]
  have hunif_ge : ((F.order d : ℝ≥0)⁻¹) ≤
      Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind
        fun u => bmOTDoubleGenKernel F d n (u : ZMod (F.order d))) := by
    have hcard : Fintype.card (ZMod (F.order d))ˣ = F.order d - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
    have hle : (F.order d : ℝ≥0∞)⁻¹ ≤
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind
          fun u => bmOTDoubleGenKernel F d n (u : ZMod (F.order d))) true := by
      rw [PMF.bind_apply]
      calc (F.order d : ℝ≥0∞)⁻¹
          ≤ ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
        _ = (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u2 *
              bmOTDoubleGenKernel F d n (u2 : ZMod (F.order d)) true := by
            simp [hcard, hK2]
        _ ≤ ∑' u : (ZMod (F.order d))ˣ, (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u *
              bmOTDoubleGenKernel F d n (u : ZMod (F.order d)) true :=
            le_tsum (fun u => (PMF.uniformOfFintype (ZMod (F.order d))ˣ) u *
              bmOTDoubleGenKernel F d n (u : ZMod (F.order d)) true) u2
    have hcoe : (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
        ((Game.succProbability ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind
          fun u => bmOTDoubleGenKernel F d n (u : ZMod (F.order d))) : ℝ≥0) : ℝ≥0∞) := by
      rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)]
      simpa [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)] using hle
    exact ENNReal.coe_le_coe.mp hcoe
  have hadv := F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d
    (bmOTDoubleGenKernel F d n)
  rw [← bmOTDoubleGenReceiver_game_eq, Game.advantage_comm] at hadv
  exact hunif_ge.trans (Game.succProbability_le_add_of_advantage_le hadv)

/-- **Concrete fixed-group refutation for malicious-receiver recovery:** on any odd prime-order
group (`2 < F.order d`), any concrete finite-control bound `ε` whose premise `hbelow` drops below
`(F.order d)⁻¹ - 1 / 2 ^ n` at some `n` for every polynomial `StageControlProfile` `B` fails
`Game.SuccWithin`. -/
theorem not_bmOTMaliciousBothMessages_succWithin_const (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hq2 : 2 < F.order d) {ε : ℕ → StageControlProfile → ℝ≥0}
    (hbelow : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < (F.order d : ℝ≥0)⁻¹ - 1 / 2 ^ n) :
    ¬ Game.SuccWithin (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d))
        (WithinBMMaliciousControl F.toPrimeOrderGroupFamily) ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := (isPPT_bmOTDoubleGenReceiver F).exists_withinBMMaliciousControl
  obtain ⟨n, hn⟩ := hbelow B hBc hBg
  have hlt : ε n B < Game.succProbability
      (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) (bmOTDoubleGenReceiver F) n) :=
    lt_of_lt_of_le hn (tsub_le_iff_right.mpr (bmOTDoubleGenReceiver_succ_lower F d hq2 n))
  exact Game.SuccWithin.not_of_lt n B (bmOTDoubleGenReceiver F) (hw n) hlt

/-- Uniform strict-PPT semi-honest environment that chooses `σ = false`, `m₀ = 0`, `m₁ = g` and
tests whether `C = g` and `body₁ + b • ephemeral₁ = ephemeral₁ + g`. On any odd prime-order group
(`2 < F.order d`), when `C = g` (probability `≈ 1 / (q - 1)`), the real game always passes
(`pk₁ = (1 - b) • g`), whereas the ideal simulator passes only with probability `≈ 1 / q`, yielding
exact gap `1 / (q - 1) - 1 / ((q - 1) * q) = 1 / q`. -/
@[expose] noncomputable def bmOTGenCRSEnv (F : DecodablePrimeOrderGroupFamily) :
    BMOTSemiHonestEnv F.toPrimeOrderGroupFamily where
  choose inp := pure ⟨F.encodeElGamalPublicKey (inp.desc, 0),
    F.encodeElGamalPublicKey (inp.desc, 1), false, []⟩
  distinguish inp := pure (inp.resp.accepted &&
    decide (inp.crs = F.encodeElGamalPublicKey (inp.desc, 1)) &&
    decide (F.add (inp.desc, inp.resp.body₁, F.smul (inp.desc, inp.secret, inp.resp.ephemeral₁)) =
      F.add (inp.desc, inp.resp.ephemeral₁, F.encodeElGamalPublicKey (inp.desc, 1))))

/-- `bmOTGenCRSEnv` is uniform strict PPT. -/
theorem isPPT_bmOTGenCRSEnv (F : DecodablePrimeOrderGroupFamily) :
    (bmOTGenCRSEnv F).IsPPT := by
  refine ⟨?_, ?_⟩
  · realize_ppt [bmOTGenCRSEnv]
  · realize_ppt [bmOTGenCRSEnv]

private theorem encode_smul_eq_encode_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (a b : ZMod (F.order d)) :
    F.encode d (a • F.generator d) = F.encode d (b • F.generator d) ↔ a = b :=
  (F.encode_injective d).eq_iff.trans (F.smul_generator_injective d).eq_iff

private theorem bmOTGenCRSEnv_encode_smul_eq_one (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (c : ZMod (F.order d)) :
    F.encode d (c • F.generator d) = F.encode d (F.generator d) ↔ c = 1 := by
  simpa [one_smul] using encode_smul_eq_encode_iff F.toPrimeOrderGroupFamily d c 1

private theorem bmOTGenCRSEnv_crs_valid (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) {cNat : ℕ}
    (hcNat : cNat ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    ((F.encode d ((cNat : ZMod (F.order d)) • F.generator d) != F.encode d 0) &&
      decide (2 < F.order d)) = true := by
  have hne : F.encode d ((cNat : ZMod (F.order d)) • F.generator d) ≠ F.encode d 0 := fun h =>
    F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hcNat
      ((encode_smul_eq_encode_iff F.toPrimeOrderGroupFamily d _ 0).mp
        (by simpa only [zero_smul] using h))
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨hne, hq2⟩

private theorem bmOTGenCRSEnv_msg (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) {cNat bRaw : ℕ}
    (hc : cNat ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support)
    (hb : bRaw ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    let cWord := F.encode d ((cNat : ZMod (F.order d)) • F.generator d)
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord false bRaw
    let p := Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg (F.generator d) false
      (b : ZMod (F.order d)) ((cNat : ZMod (F.order d)) • F.generator d)
    bmOTReceiverMsgOf F d cWord false b = some ⟨F.encode d p.1, F.encode d p.2⟩ :=
  bmOTReceiverMsgOf_bmOTReceiverScalar F d hq2
    (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hc) false
    (F.mem_support_sampleNonzeroExp n d hb).1 (F.mem_support_sampleNonzeroExp n d hb).2

private theorem bmOTGenCRSEnv_real_eq (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) :
    bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun cNat =>
        PMF.pure (decide ((cNat : ZMod (F.order d)) = 1)) := by
  simp only [bmOTSemiHonestSenderRealGame, Game.withSetup, bmOTSetup, bmOTGenCRSEnv, rhl_inline]
  peel_binds cNat
  simp only [bmOTReceiverQuery, F.encodeElGamalPublicKey_eq_encode, F.isElem_encode, Bool.true_and,
    bmOTGenCRSEnv_crs_valid F d hq2 n cNat_mem, Bool.and_self, ↓reduceIte, rhl_inline]
  refine (PMF.bind_congr_on_support _ _ _ fun bRaw hbRaw => ?_).trans (PMF.bind_const _ _)
  have hmsg := bmOTGenCRSEnv_msg F d hq2 n cNat_mem hbRaw
  simp only [hmsg, Option.map_some, bmOTSenderRespond, bmOTValidQuery_bmOTReceiverMsgOf F d hmsg,
    F.isElem_encode, Bool.and_self, ↓reduceIte, rhl_inline]
  by_cases hc1 : (cNat : ZMod (F.order d)) = 1
  · simp [hc1, Protocols.MPC.ddhOTReceiverMsg, F.encodeElGamalPublicKey_eq_encode, F.smul_encode,
      F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt,
      F.add_encode, PMF.bind_const, show ∀ (a b : ZMod (F.order d)) (g : F.Carrier d),
        a • (g - b • g) + g + b • (a • g) = a • g + g from fun _ _ _ => by module]
  · simp [hc1, bmOTGenCRSEnv_encode_smul_eq_one, PMF.bind_const]

private noncomputable def bmOTGenCRSEnvIdealKernel (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (n : ℕ) (c u : ZMod (F.order d)) : Game :=
  (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun bRaw =>
    (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun rUnch =>
      let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d
        (F.encode d (c • F.generator d)) false bRaw
      PMF.pure (decide (c = 1) &&
        decide (u + (b : ZMod (F.order d)) * (rUnch : ZMod (F.order d)) =
          (rUnch : ZMod (F.order d)) + 1))

private theorem bmOTGenCRSEnv_ideal_eq_sample (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) :
    bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleExp n d)).bind fun uNat =>
          bmOTGenCRSEnvIdealKernel F d n (cNat : ZMod (F.order d))
            (uNat : ZMod (F.order d)) := by
  simp only [bmOTSemiHonestSenderIdealGame, Game.withSetup, bmOTSetup, bmOTGenCRSEnv,
    bmOTSemiHonestSenderSim, F.encodeElGamalPublicKey_eq_encode, F.isElem_encode, Bool.and_self,
    Bool.true_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte, bmOTGenCRSEnvIdealKernel,
    rhl_inline]
  peel_binds cNat
  simp only [bmOTGenCRSEnv_crs_valid F d hq2 n cNat_mem, ↓reduceIte, rhl_inline]
  rhl_swap right bRaw before uNat
  peel_binds bRaw
  simp only [bmOTGenCRSEnv_msg F d hq2 n cNat_mem bRaw_mem, Bool.true_and, Nat.cast_one, one_smul,
    bmOTGenCRSEnv_encode_smul_eq_one, F.smul_encode, F.add_encode, PMF.bind_const, rhl_inline]
  rhl_swap right rUnch before uNat
  peel_binds rUnch uNat
  simp only [smul_smul, ← add_smul, encode_smul_eq_encode_iff, show ∀ (x : ZMod (F.order d))
    (g : F.Carrier d), x • g + g = (x + 1) • g from fun _ _ => by module]

private theorem bmOTGenCRSEnv_ideal_advantage_unif (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (hq2 : 2 < F.order d) (n : ℕ) :
    Game.advantage (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
          PMF.pure (decide ((c : ZMod (F.order d)) = 1) && decide (u = 1))) ≤ 2 / 2 ^ n := by
  rw [bmOTGenCRSEnv_ideal_eq_sample F d hq2 n]
  refine ((Game.advantage_triangle _ _ _).trans (add_le_add
    (F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d fun c =>
      (ProbComp.eval (F.sampleExp n d)).bind fun u => bmOTGenCRSEnvIdealKernel F d n c u)
    (Game.advantage_bind_le_nnreal _ _ _ fun c => ?_))).trans_eq
    (by rw [← add_div, one_add_one_eq_two])
  refine (F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d
    (bmOTGenCRSEnvIdealKernel F d n c)).trans_eq' (congrArg (Game.advantage _) ?_)
  unfold bmOTGenCRSEnvIdealKernel
  rhl_swap left u after rUnch
  have hshift (p : Bool) (a b : ZMod (F.order d)) : ((PMF.uniformOfFintype (ZMod (F.order d))).bind
      fun u => PMF.pure (p && decide (u + a = b + 1))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u => PMF.pure (p && decide (u = 1)) := by
    rw [← PMF.uniformOfFintype_bind_sub_right (a - b)]
    simp only [sub_sub_eq_add_sub, sub_add_cancel, add_comm b, add_left_inj]
  simp only [hshift, PMF.bind_const]

/-- Concrete fixed-group advantage lower bound for `bmOTGenCRSEnv` on any odd prime-order group
(`2 < F.order d`): `(F.order d)⁻¹ ≤ advantage + 3 / 2 ^ n`. -/
theorem bmOTGenCRSEnv_advantage_lower (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) (n : ℕ) :
    ((F.order d : ℝ≥0)⁻¹) ≤
      Game.advantage
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n)
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n) +
        3 / 2 ^ n := by
  let Uu := PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  let Preal : Game := Uu.bind fun c => PMF.pure (decide ((c : ZMod (F.order d)) = 1))
  let Pideal : Game := Uu.bind fun c => U.bind fun u =>
    PMF.pure (decide ((c : ZMod (F.order d)) = 1) && decide (u = 1))
  have h1 : Game.advantage Preal
      (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n) ≤ 1 / 2 ^ n := by
    rw [bmOTGenCRSEnv_real_eq F d hq2 n, Game.advantage_comm]
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d
      (fun c => PMF.pure (decide (c = 1)))
  have hPreal : Game.succProbability Preal = ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability, Preal, Units.val_eq_one,
      Probability.PMF.bind_pure_decide_eq_apply_true', Uu, PMF.uniformOfFintype_apply,
      ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)]
  have hPideal : Game.succProbability Pideal =
      ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ * (F.order d : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability, Pideal, Units.val_eq_one,
      Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true, Uu, U,
      PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d),
      ZMod.card]
  have hu : Game.advantage Preal Pideal = (F.order d : ℝ≥0)⁻¹ := by
    have hq0 : (0 : ℝ) < F.order d := by exact_mod_cast (by omega : 0 < F.order d)
    have hq1 : (F.order d : ℝ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : F.order d ≠ 1))
    apply NNReal.eq
    rw [Game.coe_advantage, hPreal, hPideal]
    simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
      Nat.cast_sub (by omega : 1 ≤ F.order d), Nat.cast_one]
    rw [show ((F.order d : ℝ) - 1)⁻¹ - ((F.order d : ℝ) - 1)⁻¹ * (F.order d : ℝ)⁻¹ =
        (F.order d : ℝ)⁻¹ by field_simp, abs_of_pos (inv_pos.mpr hq0)]
  rw [← hu]
  game_trans
    (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n),
    (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n)
    using [h1, le_rfl, bmOTGenCRSEnv_ideal_advantage_unif F d hq2 n]

/-- **Concrete fixed-group refutation for semi-honest sender privacy:** on any odd prime-order
group (`2 < F.order d`), any concrete finite-control bound `ε` whose premise `hbelow` drops below
`(F.order d)⁻¹ - 3 / 2 ^ n` at some `n` for every polynomial `StageControlProfile` `B` fails
`Game.IndistinguishableWithin`. -/
theorem not_bmOTSemiHonestSender_indistinguishableWithin_const
    (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (hq2 : 2 < F.order d)
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hbelow : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      ∃ n, ε n B < (F.order d : ℝ≥0)⁻¹ - 3 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d))
        (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d))
        (WithinBMSemiHonestControl F.toPrimeOrderGroupFamily) ε := by
  obtain ⟨B, hBc, hBg, hw⟩ := (isPPT_bmOTGenCRSEnv F).exists_withinBMSemiHonestControl
  obtain ⟨n, hn⟩ := hbelow B hBc hBg
  have hlt : ε n B < Game.advantage
      (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n)
      (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) (bmOTGenCRSEnv F) n) :=
    lt_of_lt_of_le hn (tsub_le_iff_right.mpr (bmOTGenCRSEnv_advantage_lower F d hq2 n))
  exact Game.IndistinguishableWithin.not_of_lt n B (bmOTGenCRSEnv F) (hw n) hlt

end Cslib.Crypto.BellareMicaliOT
