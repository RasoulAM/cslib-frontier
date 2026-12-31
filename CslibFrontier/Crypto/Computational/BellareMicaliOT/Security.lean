/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.BellareMicaliOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational Security of Word-Level CRS Bellare-Micali Oblivious Transfer

This module proves three security properties for the word-level common-reference-string (CRS)
Bellare-Micali 1-out-of-2 oblivious transfer protocol defined in
`CslibFrontier.Crypto.Computational.BellareMicaliOT.Scheme`, using only the standard
`PrimeOrderGroupFamily.DDH` and `PrimeOrderGroupFamily.CDH` assumptions (no new hardness
assumptions and no random oracle):

1. **Unconditional statistical receiver privacy (`closeTo_bmOTReceiverQuery_choice`,
   `negligible_advantage_bmOTReceiverPrivacy`):** for any CRS word `cWord : List Bool` (valid,
   identity, malformed, or over an order-`2` group, even chosen by an unbounded malicious sender),
   the receiver's Round 1 message distributions for choice bits `false` and `true` are within total
   variation distance `2 / 2 ^ n` (exact `0` on invalid or order-`2` inputs, and proved via an
   involution on `(ZMod (F.order d))ˣ` and `PrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units`
   on valid odd-order inputs).
2. **Semi-honest sender privacy under `DDH` (`DDH.bmOTSemiHonestSenderSecure`):** an explicit
   uniform strict-PPT simulator `bmOTSemiHonestSenderSim` (seeing only the receiver's choice bit
   `σ` and chosen message `m_σ`, never `m_{1-σ}`) reproduces the receiver's full view
   `(cWord, b, msg, resp)` within distinguishing advantage
   `ddhAdv + 4 * expected_inv_order + 5 / 2 ^ n`, proved via the explicit uniform strict-PPT DDH
   distinguisher `bmOTSemiHonestToDDHDistinguisher` and `DDH.negligible_expected_inv_order`.
3. **Malicious-receiver simultaneous-recovery security for independent uniform random group-element
   messages under `CDH` (`CDH.bmOTMaliciousBothRandomMessagesSecure`):** against any uniform
   strict-PPT two-stage malicious receiver `R` outputting an arbitrary Round 1 query `msg` after
   seeing `(n, d, cWord)`, the probability that the sender accepts (`bmOTValidQuery`) and `R`
   recovers both independent uniform random group-element sender messages `(m₀, m₁)` is at most
   `cdhWordSucc + expected_inv_order + 8 / 2 ^ n`, proved via the explicit uniform strict-PPT
   word-CDH reduction `bmOTMaliciousToWordCDHAdversary` and
   `DecodablePrimeOrderGroupFamily.cdh_iff_encoded` (together with
   `CDH.negligible_expected_inv_order`). Full simulation-based malicious-receiver security for
   arbitrary chosen messages is not proved here.

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.bmOTReceiverPrivacyGame`: receiver choice-bit distinguishing
  experiment against an arbitrary (possibly unbounded, malicious) sender choosing any CRS word.
* `Cslib.Crypto.BellareMicaliOT.BMOTEnvChooseIn`, `.BMOTEnvChooseOut`, `.BMOTEnvDistIn`,
  `.BMOTSemiHonestEnv`, `.BMOTSimIn`, `.BMOTSimOut`, `.bmOTSemiHonestSenderSim`,
  `.bmOTSemiHonestSenderRealGame`, `.bmOTSemiHonestSenderIdealGame`,
  `.bmOTSemiHonestToDDHDistinguisher`: semi-honest sender-privacy game, PPT simulator, and DDH
  reduction.
* `Cslib.Crypto.BellareMicaliOT.BMOTMalChooseOut`, `.BMOTMalGuessIn`, `.BMOTMaliciousReceiver`,
  `.bmOTMaliciousBothMessagesGame`, `.bmOTMaliciousToWordCDHAdversary`: malicious-receiver
  simultaneous-recovery game and word-CDH reduction.

## Main results

* `Cslib.Crypto.BellareMicaliOT.closeTo_bmOTReceiverQuery_choice`,
  `Cslib.Crypto.BellareMicaliOT.advantage_bmOTReceiverPrivacyGame_le`,
  `Cslib.Crypto.BellareMicaliOT.negligible_advantage_bmOTReceiverPrivacy`: unconditional
  statistical receiver privacy (`≤ 2 / 2 ^ n`).
* `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSemiHonestSenderSim`,
  `Cslib.Crypto.BellareMicaliOT.isPPT_bmOTSemiHonestToDDHDistinguisher`,
  `Cslib.Crypto.BellareMicaliOT.advantage_bmOTSemiHonestSender_le_ddh`,
  `Cslib.Crypto.BellareMicaliOT.DDH.bmOTSemiHonestSenderSecure`: semi-honest sender privacy under
  `PrimeOrderGroupFamily.DDH`.
* `Cslib.Crypto.BellareMicaliOT.isPPT_bmOTMaliciousToWordCDHAdversary`,
  `Cslib.Crypto.BellareMicaliOT.succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord`,
  `Cslib.Crypto.BellareMicaliOT.CDH.bmOTMaliciousBothRandomMessagesSecure`: malicious-receiver
  simultaneous-recovery security for independent uniform random group-element messages under
  `PrimeOrderGroupFamily.CDH`.

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, so the theorems here
are presented as standalone computational security results for this word-level CRS Diffie-Hellman
OT construction rather than cited-paper locator claims.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

private theorem advantage_bind_sampleNonzeroExp_sampleExp_pair_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (K : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          (ProbComp.eval (F.sampleExp n d)).bind fun z => K x y z)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z => K x y z) ≤ 3 / 2 ^ n := by
  game_trans ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
      (ProbComp.eval (F.sampleExp n d)).bind fun y =>
        (ProbComp.eval (F.sampleExp n d)).bind fun z => K x y z) using
    [F.advantage_bind_sampleNonzeroExp_units_le n d (fun x =>
       (ProbComp.eval (F.sampleExp n d)).bind fun y =>
         (ProbComp.eval (F.sampleExp n d)).bind fun z => K x y z),
     Game.advantage_bind_le_nnreal _ _ _ fun x => F.advantage_bind_sampleExp_pair_le n d (K x)]

/-! ### Unconditional statistical receiver privacy -/

private noncomputable def bmUnitsInvFun {q : ℕ} [Fact q.Prime] (c u : (ZMod q)ˣ) : (ZMod q)ˣ :=
  if h : u = c then c
  else Units.mk0 ((c : ZMod q) - u) (sub_ne_zero.mpr fun heq => h (Units.ext heq.symm))

private theorem bmUnitsInvFun_invol {q : ℕ} [Fact q.Prime] (c u : (ZMod q)ˣ) :
    bmUnitsInvFun c (bmUnitsInvFun c u) = u := by
  unfold bmUnitsInvFun
  by_cases h : u = c
  · simp [h]
  · have hne : Units.mk0 ((c : ZMod q) - u)
        (sub_ne_zero.mpr fun heq => h (Units.ext heq.symm)) ≠ c := fun heq =>
      u.ne_zero (by
        have hv : (c : ZMod q) - u = c := by simpa using congrArg Units.val heq
        linear_combination -hv)
    simp only [h, ↓reduceDIte, hne]
    exact Units.ext (by simp)

/-- For any CRS word `cWord : List Bool` (valid, identity, malformed, or over an order-`2` group,
even chosen maliciously with known discrete log), the receiver's Round 1 message distributions for
`σ = false` and `σ = true` are within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_bmOTReceiverQuery_choice (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord : List Bool) :
    CloseTo
      ((ProbComp.eval (bmOTReceiverQuery F n d cWord false)).map (Option.map Prod.fst))
      ((ProbComp.eval (bmOTReceiverQuery F n d cWord true)).map (Option.map Prod.fst))
      (((2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  by_cases hcond : F.isElem (d, cWord) && (cWord != F.encode d 0) && decide (2 < F.order d)
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨his, hCne⟩, hq2⟩ := hcond
    obtain ⟨C, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    obtain ⟨c, rfl⟩ := F.smul_generator_surjective d C
    have hc : c ≠ 0 := fun hc0 => hCne (by simp [hc0])
    let U := PMF.uniformOfFintype (ZMod (F.order d))ˣ
    let f (σ : Bool) (b : ZMod (F.order d)) : Option BMOTReceiverMsg :=
      let p := ddhOTReceiverMsg (F.generator d) σ (bmOTSafeExp c σ b) (c • F.generator d)
      some ⟨F.encode d p.1, F.encode d p.2⟩
    have hσ (σ : Bool) : CloseTo
        ((ProbComp.eval (bmOTReceiverQuery F n d (F.encode d (c • F.generator d)) σ)).map
          (Option.map Prod.fst))
        (U.map fun u : (ZMod (F.order d))ˣ => f σ u.val) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      have hL : (ProbComp.eval (bmOTReceiverQuery F n d (F.encode d (c • F.generator d)) σ)).map
            (Option.map Prod.fst) =
          ((ProbComp.eval (F.sampleNonzeroExp n d)).map
            (Nat.cast : ℕ → ZMod (F.order d))).map (f σ) := by
        rw [bmOTReceiverQuery_eq_map_sampleNonzeroExp F n d hq2 hc σ, PMF.map_comp, PMF.map_comp]
        rfl
      rw [hL, show U.map (fun u : (ZMod (F.order d))ˣ => f σ u.val) =
        (U.map Units.val).map (f σ) from (PMF.map_comp Units.val U (f σ)).symm]
      exact (F.closeTo_sampleNonzeroExp_units n d).map (f σ)
    let e : (ZMod (F.order d))ˣ ≃ (ZMod (F.order d))ˣ :=
      ⟨bmUnitsInvFun (Units.mk0 c hc), bmUnitsInvFun (Units.mk0 c hc),
        bmUnitsInvFun_invol _, bmUnitsInvFun_invol _⟩
    have hEq : U.map (fun u : (ZMod (F.order d))ˣ => f false u.val) =
        U.map (fun u : (ZMod (F.order d))ˣ => f true u.val) := by
      have hf (u : (ZMod (F.order d))ˣ) : f false (e u).val = f true u.val := by
        simp only [e, Equiv.coe_fn_mk, f, bmUnitsInvFun, bmOTSafeExp, ddhOTReceiverMsg]
        by_cases hu : u = Units.mk0 c hc
        · subst hu
          simp only [↓reduceDIte, Units.val_mk0, ↓reduceIte, Bool.false_eq_true, sub_smul,
            sub_sub_cancel]
        · have huc : (u : ZMod (F.order d)) ≠ c := fun h => hu (Units.ext h)
          have hne : (c - (u : ZMod (F.order d))) ≠ c :=
            fun h => u.ne_zero (by linear_combination -h)
          simp only [hu, ↓reduceDIte, Units.val_mk0, huc, hne, ↓reduceIte,
            Bool.false_eq_true, sub_smul, sub_sub_cancel]
      ext x
      simp only [PMF.map_apply, U, PMF.uniformOfFintype_apply]
      rw [← e.tsum_eq]
      exact tsum_congr fun u => by rw [hf u]
    exact ((hσ false).trans (hEq ▸ (hσ true).symm)).mono
      (le_of_eq (by rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]))
  · simp only [bmOTReceiverQuery, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure]
    exact (CloseTo.refl _).mono zero_le

/-- Receiver choice-bit privacy game against an arbitrary (possibly unbounded, malicious) sender
that picks any CRS word `cWord : List Bool` and state `st` from `(n, d)` and distinguishes the
receiver's Round 1 message option for choice bit `σ`. -/
@[expose] noncomputable def bmOTReceiverPrivacyGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (List Bool × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → Option BMOTReceiverMsg → Game)
    (σ : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (chooseCRS n d)).bind fun (cWord, st) =>
      ((ProbComp.eval (bmOTReceiverQuery F n d cWord σ)).map (Option.map Prod.fst)).bind
        fun msg => distinguish n d st msg

/-- Concrete statistical bound `≤ 2 / 2 ^ n` for receiver choice-bit privacy against any sender. -/
theorem advantage_bmOTReceiverPrivacyGame_le (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (List Bool × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → Option BMOTReceiverMsg → Game) (n : ℕ) :
    Game.advantage (bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
      (bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n) ≤ 2 / 2 ^ n := by
  unfold bmOTReceiverPrivacyGame
  peel_binds d crs
  exact Game.advantage_bind_le_of_closeTo (closeTo_bmOTReceiverQuery_choice F n d crs.1)
    (distinguish n d crs.2)

/-- **Unconditional receiver privacy**: against every (possibly unbounded, malicious) sender
choosing any CRS word `cWord : List Bool`, the choice-bit distinguishing advantage is
negligible. -/
theorem negligible_advantage_bmOTReceiverPrivacy (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (chooseCRS : ℕ → (d : F.Desc) → ProbComp (List Bool × List Bool))
    (distinguish : ℕ → F.Desc → List Bool → Option BMOTReceiverMsg → Game) :
    Negligible fun n =>
      Game.advantage (bmOTReceiverPrivacyGame F setup chooseCRS distinguish false n)
        (bmOTReceiverPrivacyGame F setup chooseCRS distinguish true n) := by
  negligible using advantage_bmOTReceiverPrivacyGame_le F setup chooseCRS distinguish

/-! ### Semi-honest sender privacy under `DDH` -/

/-- Stage-1 input to an OT environment or malicious receiver: `(n, d, cWord)`. -/
structure BMOTEnvChooseIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool

/-- Canonical encoding for `BMOTEnvChooseIn`. -/
enc_structure encBMOTEnvChooseIn (F : PrimeOrderGroupFamily) : BMOTEnvChooseIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits

/-- Stage-1 output of a semi-honest sender-privacy environment: sender messages `(msg₀, msg₁)`,
receiver choice `choice`, and saved state `state`. -/
structure BMOTEnvChooseOut where
  /-- Encoded branch-`false` message `m₀`. -/
  msg₀ : List Bool
  /-- Encoded branch-`true` message `m₁`. -/
  msg₁ : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Auxiliary state passed to the distinguishing stage. -/
  state : List Bool

/-- Canonical encoding for `BMOTEnvChooseOut`. -/
enc_structure encBMOTEnvChooseOut : BMOTEnvChooseOut where
  msg₀ : encBits,
  msg₁ : encBits,
  choice : encBool,
  state : encBits

/-- Stage-2 distinguishing input for semi-honest sender privacy: the receiver's full view
`(n, d, cWord, b, msg, resp)` together with Stage-1 state `state`. -/
structure BMOTEnvDistIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's sampled secret exponent `b` (binary `encNat`). -/
  secret : ℕ
  /-- Receiver's Round 1 query. -/
  query : BMOTReceiverMsg
  /-- Sender's Round 2 response. -/
  resp : BMOTSenderResp
  /-- Stage-1 auxiliary state. -/
  state : List Bool

/-- Canonical encoding for `BMOTEnvDistIn`. -/
enc_structure encBMOTEnvDistIn (F : PrimeOrderGroupFamily) : BMOTEnvDistIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  secret : encNat,
  query : encBMOTReceiverMsg,
  resp : encBMOTSenderResp,
  state : encBits

/-- Two-stage environment for semi-honest sender privacy. -/
structure BMOTSemiHonestEnv (F : PrimeOrderGroupFamily) where
  /-- Chooses `(m₀, m₁, σ, st)` given `(n, d, cWord)`. -/
  choose : BMOTEnvChooseIn F → ProbComp BMOTEnvChooseOut
  /-- Distinguishes real vs. simulated receiver views. -/
  distinguish : BMOTEnvDistIn F → ProbComp Bool

/-- Uniform strict-PPT membership for a two-stage semi-honest sender-privacy environment. -/
@[expose] def BMOTSemiHonestEnv.IsPPT {F : PrimeOrderGroupFamily} (env : BMOTSemiHonestEnv F) :
    Prop :=
  IsPPTOn (encBMOTEnvChooseIn F) encBMOTEnvChooseOut env.choose ∧
    IsPPTOn (encBMOTEnvDistIn F) encBool env.distinguish

/-- Input record for the semi-honest sender-privacy simulator (receives only the chosen message
`chosenMsg`, never the unchosen message). -/
structure BMOTSimIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Encoded chosen message `m_σ`. -/
  chosenMsg : List Bool

/-- Canonical encoding for `BMOTSimIn`. -/
enc_structure encBMOTSimIn (F : PrimeOrderGroupFamily) : BMOTSimIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  choice : encBool,
  chosenMsg : encBits

/-- Output record of `bmOTSemiHonestSenderSim`: simulated `(secret, query, resp)`. -/
structure BMOTSimOut where
  /-- Simulated receiver exponent `b`. -/
  secret : ℕ
  /-- Simulated receiver query. -/
  query : BMOTReceiverMsg
  /-- Simulated sender response. -/
  resp : BMOTSenderResp

/-- Canonical encoding for `BMOTSimOut`. -/
enc_structure encBMOTSimOut : BMOTSimOut where
  secret : encNat,
  query : encBMOTReceiverMsg,
  resp : encBMOTSenderResp

/-- Semi-honest sender-privacy simulator: given `(n, d, cWord, σ, chosenMsgWord)` without the
unchosen message, checks canonical non-identity CRS, `2 < F.order d`, and canonical `chosenMsgWord`,
samples nonzero `bRaw, rChosen, rUnchosen ← F.sampleNonzeroExp n d` and `u ← F.sampleExp n d`,
adjusts `b := bmOTReceiverScalar`, builds the honest chosen ciphertext
`(rChosen • g, b • (rChosen • g) + m_σ)`, and fills the unchosen branch with
`(rUnchosen • g, u • g)`. -/
@[expose] noncomputable def bmOTSemiHonestSenderSim (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord : List Bool) (σ : Bool) (chosenMsgWord : List Bool) :
    ProbComp (Option BMOTSimOut) :=
  if F.isElem (d, cWord) && (cWord != F.encode d 0) && decide (2 < F.order d) &&
      F.isElem (d, chosenMsgWord) then do
    let bRaw ← F.sampleNonzeroExp n d
    let rChosen ← F.sampleNonzeroExp n d
    let rUnchosen ← F.sampleNonzeroExp n d
    let u ← F.sampleExp n d
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord σ bRaw
    match bmOTReceiverMsgOf F d cWord σ b with
    | some msg =>
      let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
      let ephUnchosen := F.encodeElGamalPublicKey (d, rUnchosen)
      let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsgWord)
      let unchosenBody := F.encodeElGamalPublicKey (d, u)
      let resp : BMOTSenderResp :=
        if σ then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
        else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩
      return some ⟨b, msg, resp⟩
    | none => return none
  else
    return none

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

/-- Uniform strict-PPT certificate for `bmOTSemiHonestSenderSim`. -/
@[program_certificate] theorem isPPTOn_bmOTSemiHonestSenderSim
    (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encBMOTSimIn F.toPrimeOrderGroupFamily) (encSilentOption encBMOTSimOut)
      (fun s : BMOTSimIn F.toPrimeOrderGroupFamily =>
        bmOTSemiHonestSenderSim F s.secParam s.desc s.crs s.choice s.chosenMsg) := by
  realize_ppt [bmOTSemiHonestSenderSim]

/-- Real game for semi-honest sender privacy: runs `bmOTSetup`, lets `env.choose` pick group
element messages `(m₀, m₁)` and choice `σ`, executes the honest protocol, and feeds the receiver's
view to `env.distinguish`. -/
@[expose] noncomputable def bmOTSemiHonestSenderRealGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← env.choose ⟨n, d, cWord⟩
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      match ← bmOTReceiverQuery F n d cWord ch.choice with
      | some (msg, b) =>
        let resp ← bmOTSenderRespond F n d cWord ch.msg₀ ch.msg₁ msg
        env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩
      | none => pure false
    else pure false

/-- Ideal game for semi-honest sender privacy: replaces the honest protocol execution by
`bmOTSemiHonestSenderSim`, which receives only `if ch.choice then ch.msg₁ else ch.msg₀`. -/
@[expose] noncomputable def bmOTSemiHonestSenderIdealGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← env.choose ⟨n, d, cWord⟩
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) then
      match ← bmOTSemiHonestSenderSim F n d cWord ch.choice
          (if ch.choice then ch.msg₁ else ch.msg₀) with
      | some sim => env.distinguish ⟨n, d, cWord, sim.secret, sim.query, sim.resp, ch.state⟩
      | none => pure false
    else pure false

/-- Explicit DDH distinguisher reducing semi-honest sender privacy of CRS Bellare-Micali OT to
`PrimeOrderGroupFamily.DDH`: sets `C := A`, checks non-identity CRS and `2 < F.order d`, samples
nonzero `bRaw` and `rChosen`, adjusts `b := bmOTReceiverScalar`, places `ephChosen := rChosen • g`
and `b • ephChosen + m_σ` on the chosen branch, and embeds the DDH challenge
`(B, (Z - b • B) + m_{1-σ})` on the unchosen branch. -/
@[expose] noncomputable def bmOTSemiHonestToDDHDistinguisher
    (F : DecodablePrimeOrderGroupFamily) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.DDHDistinguisher := fun n d A B Z => do
  let cWord := F.encode d A
  let ch ← env.choose ⟨n, d, cWord⟩
  if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) &&
      (cWord != F.encode d 0) && decide (2 < F.order d) then
    let bRaw ← F.sampleNonzeroExp n d
    let rChosen ← F.sampleNonzeroExp n d
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord ch.choice bRaw
    match bmOTReceiverMsgOf F d cWord ch.choice b with
    | some msg =>
      let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
      let ephUnchosen := F.encode d B
      let chosenMsg := if ch.choice then ch.msg₁ else ch.msg₀
      let unchosenMsg := if ch.choice then ch.msg₀ else ch.msg₁
      let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsg)
      let unchosenBody := F.add (d, F.decodeElGamal (d, b, ephUnchosen, F.encode d Z), unchosenMsg)
      let resp : BMOTSenderResp :=
        if ch.choice then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
        else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩
      env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩
    | none => pure false
  else pure false

/-- Uniform strict-PPT witness for `bmOTSemiHonestToDDHDistinguisher`. -/
theorem isPPT_bmOTSemiHonestToDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (henv : env.IsPPT) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (bmOTSemiHonestToDDHDistinguisher F env) := by
  obtain ⟨hc, hd⟩ := henv
  rw [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith]
  realize_ppt [bmOTSemiHonestToDDHDistinguisher]

/-- Exact algebraic equivalence between the honest sender response and the DDH reduction's
constructed response when `Z = (c * r) • g`. -/
private theorem bmOT_real_resp_eq_ddh (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (c r : ZMod (F.order d)) (b rChosen : ℕ) (m₀ m₁ : F.Carrier d) (σ : Bool) :
    let g := F.generator d
    let ephChosen := F.encodeElGamalPublicKey (d, rChosen)
    let ephUnchosen := F.encode d (r • g)
    let pair := ddhOTReceiverMsg g σ (b : ZMod (F.order d)) (c • g)
    let msg : BMOTReceiverMsg := ⟨F.encode d pair.1, F.encode d pair.2⟩
    let chosenMsg := if σ then F.encode d m₁ else F.encode d m₀
    let unchosenMsg := if σ then F.encode d m₀ else F.encode d m₁
    let chosenBody := F.add (d, F.smul (d, b, ephChosen), chosenMsg)
    let unchosenBody := F.add (d, F.decodeElGamal (d, b, ephUnchosen, F.encode d ((c * r) • g)),
      unchosenMsg)
    let r₀ := if σ then r.val else rChosen
    let r₁ := if σ then rChosen else r.val
    (⟨true, F.encodeElGamalPublicKey (d, r₀), F.encodeElGamalPublicKey (d, r₁),
      (F.encodeElGamalEncrypt (d, msg.pk₀, F.encode d m₀, r₀)).2,
      (F.encodeElGamalEncrypt (d, msg.pk₁, F.encode d m₁, r₁)).2⟩ : BMOTSenderResp) =
      if σ then ⟨true, ephUnchosen, ephChosen, unchosenBody, chosenBody⟩
      else ⟨true, ephChosen, ephUnchosen, chosenBody, unchosenBody⟩ := by
  cases σ <;>
    simp only [ddhOTReceiverMsg, Bool.false_eq_true, ↓reduceIte,
      F.encodeElGamalPublicKey_eq_encode, F.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.smul_encode, F.add_encode,
      F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt,
      ZMod.natCast_zmod_val, BMOTSenderResp.mk.injEq, true_and] <;>
    exact ⟨congrArg _ (by module), congrArg _ (by module)⟩

private noncomputable def bmOTRealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let cWord := F.encode d (c • g)
  (ProbComp.eval (env.choose ⟨n, d, cWord⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) &&
        (cWord != F.encode d 0) && decide (2 < F.order d) then
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun bRaw =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun rChosen =>
          let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord ch.choice bRaw
          match bmOTReceiverMsgOf F d cWord ch.choice b with
          | some msg =>
            let r₀ := if ch.choice then r.val else rChosen
            let r₁ := if ch.choice then rChosen else r.val
            let resp : BMOTSenderResp :=
              ⟨true, F.encodeElGamalPublicKey (d, r₀), F.encodeElGamalPublicKey (d, r₁),
                (F.encodeElGamalEncrypt (d, msg.pk₀, ch.msg₀, r₀)).2,
                (F.encodeElGamalEncrypt (d, msg.pk₁, ch.msg₁, r₁)).2⟩
            ProbComp.eval (env.distinguish ⟨n, d, cWord, b, msg, resp, ch.state⟩)
          | none => PMF.pure false
    else PMF.pure false

private theorem bmOT_crs_ne_zero_of_mem_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {cNat : ℕ} (hcNat : cNat ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support) :
    (F.encode d ((cNat : ZMod (F.order d)) • F.generator d) != F.encode d 0) = true :=
  bne_iff_ne.mpr fun h => F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hcNat
    (F.smul_generator_injective d ((F.encode_injective d h).trans (zero_smul _ _).symm))

private theorem bmOT_semiHonestReal_eq_sample (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) env n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun rNat =>
          bmOTRealKernel F n d env (cNat : ZMod (F.order d)) (rNat : ZMod (F.order d)) := by
  by_cases hq2 : 2 < F.order d
  · simp only [bmOTSemiHonestSenderRealGame, Game.withSetup, bmOTSetup, bmOTRealKernel,
      F.encodeElGamalPublicKey_eq_encode, hq2, decide_true, Bool.and_true]
    simp only [rhl_inline]
    rhl_swap right ch before rNat
    peel_binds cNat ch
    cases hv : F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)
    · simp [PMF.bind_const]
    · obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hv
      obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem h0
      obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem h1
      simp only [bmOT_crs_ne_zero_of_mem_sampleNonzeroExp _ _ _ cNat_mem, bmOTReceiverQuery, hq2,
        F.isElem_encode, decide_true, Bool.and_self, ↓reduceIte]
      simp only [rhl_inline]
      rhl_swap right bRaw before rNat
      peel_binds bRaw
      have hmsg := bmOTReceiverMsgOf_bmOTReceiverScalar F d hq2
        (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d cNat_mem) ch.choice
        (F.mem_support_sampleNonzeroExp n d bRaw_mem).1
        (F.mem_support_sampleNonzeroExp n d bRaw_mem).2
      simp only [hmsg, Option.map_some, bmOTSenderRespond, bmOTValidQuery_bmOTReceiverMsgOf F d
        hmsg, h0, h1, Bool.and_self, ↓reduceIte, F.encodeElGamalPublicKey_eq_encode]
      simp only [rhl_inline, ← hm₀, ← hm₁, F.encodeElGamalEncrypt_encode]
      cases ch.choice <;> simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val]
      rhl_swap right rNat after rChosen
  · simp [bmOTSemiHonestSenderRealGame, Game.withSetup, bmOTSetup, bmOTReceiverQuery,
      bmOTRealKernel, hq2, PMF.bind_const, rhl_inline]

private theorem bmOT_semiHonestReal_advantage_ddhReal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    Game.advantage (bmOTSemiHonestSenderRealGame F (fun _ => PMF.pure d) env n)
      (ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d))) ≤
      2 * (F.order d : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  rw [bmOT_semiHonestReal_eq_sample]
  refine (F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_pair_le n d
    (bmOTRealKernel F n d env)).trans_eq' (congrArg (Game.advantage _) ?_)
  simp only [ddhRealExperiment, bmOTSemiHonestToDDHDistinguisher, ProbComp.eval_uniform,
    bmOTRealKernel, rhl_inline]
  peel_binds c r ch
  cases hcond : F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) &&
      (F.encode d (c • F.generator d) != F.encode d 0) && decide (2 < F.order d)
  · simp
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨m₀, _, hm₀⟩ := F.exists_decode_eq_some_of_isElem hcond.1.1.1
    obtain ⟨m₁, _, hm₁⟩ := F.exists_decode_eq_some_of_isElem hcond.1.1.2
    simp only [↓reduceIte, rhl_inline]
    peel_binds bRaw rChosen
    simp only [bmOTReceiverMsgOf_bmOTReceiverScalar F d hcond.2 (c := c)
      (fun h => hcond.1.2 (by rw [h, zero_smul])) ch.choice
      (F.mem_support_sampleNonzeroExp n d bRaw_mem).1
      (F.mem_support_sampleNonzeroExp n d bRaw_mem).2,
      ← hm₀, ← hm₁, ← bmOT_real_resp_eq_ddh F d c r _ rChosen m₀ m₁ ch.choice]

private noncomputable def bmOTIdealResp (F : PrimeOrderGroupFamily) (d : F.Desc)
    (r : ZMod (F.order d)) (b rChosen : ℕ) (ch : BMOTEnvChooseOut) (unch : F.Carrier d) :
    BMOTSenderResp :=
  let ephC := F.encodeElGamalPublicKey (d, rChosen)
  let ephU := F.encode d (r • F.generator d)
  let bodyC := F.add (d, F.smul (d, b, ephC), if ch.choice then ch.msg₁ else ch.msg₀)
  if ch.choice then ⟨true, ephU, ephC, F.encode d unch, bodyC⟩
  else ⟨true, ephC, ephU, bodyC, F.encode d unch⟩

private noncomputable def bmOTIdealKernel (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (c r u : ZMod (F.order d)) : Game :=
  let cWord := F.encode d (c • F.generator d)
  (ProbComp.eval (env.choose ⟨n, d, cWord⟩)).bind fun ch =>
    if F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) &&
        (cWord != F.encode d 0) && decide (2 < F.order d) then
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun bRaw =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun rChosen =>
          let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord ch.choice bRaw
          match bmOTReceiverMsgOf F d cWord ch.choice b with
          | some msg =>
            ProbComp.eval (env.distinguish ⟨n, d, cWord, b, msg,
              bmOTIdealResp F.toPrimeOrderGroupFamily d r b rChosen ch (u • F.generator d),
              ch.state⟩)
          | none => PMF.pure false
    else PMF.pure false

private theorem bmOT_ddhRandom_eq_uniform (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
            bmOTIdealKernel F n d env c r u := by
  simp only [ddhRandomExperiment, bmOTSemiHonestToDDHDistinguisher, ProbComp.eval_uniform,
    bmOTIdealKernel, bmOTIdealResp, rhl_inline]
  rhl_swap left ch before c
  rhl_swap right ch before u
  peel_binds c r ch
  by_cases hcond : (F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁) &&
      (F.encode d (c • F.generator d) != F.encode d 0) && decide (2 < F.order d)) = true
  · simp only [hcond, ↓reduceIte, rhl_inline]
    obtain ⟨mOther, _, hmOther⟩ := F.exists_decode_eq_some_of_isElem (d := d)
      (w := if ch.choice then ch.msg₀ else ch.msg₁) (by cases ch.choice <;> simp_all)
    rhl_swap left c after rChosen
    rhl_swap right u after rChosen
    peel_binds bRaw rChosen
    set b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d
      (F.encode d (c • F.generator d)) ch.choice bRaw
    cases bmOTReceiverMsgOf F d (F.encode d (c • F.generator d)) ch.choice b with
    | none => simp [PMF.bind_const]
    | some msg =>
      let shift := mOther - (b : ZMod (F.order d)) • (r • F.generator d)
      simp_rw [show ∀ z : ZMod (F.order d), F.add (d, F.decodeElGamal (d, b,
          F.encode d (r • F.generator d), F.encode d (z • F.generator d)),
          if ch.choice then ch.msg₀ else ch.msg₁) = F.encode d (z • F.generator d + shift) from
        fun z => by
          simp only [← hmOther, F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt,
            ElGamal.decrypt, F.add_encode, shift]
          exact congrArg (F.encode d) (by abel)]
      exact F.toPrimeOrderGroupFamily.uniform_smul_generator_add d shift
        (fun x => ProbComp.eval (env.distinguish ⟨n, d, F.encode d (c • F.generator d), b, msg,
          bmOTIdealResp F.toPrimeOrderGroupFamily d r b rChosen ch x, ch.state⟩))
  · simp [hcond, PMF.bind_const]

private theorem bmOT_semiHonestIdeal_eq_sample (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) env n =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun cNat =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun rNat =>
          (ProbComp.eval (F.sampleExp n d)).bind fun uNat =>
            bmOTIdealKernel F n d env (cNat : ZMod (F.order d)) (rNat : ZMod (F.order d))
              (uNat : ZMod (F.order d)) := by
  by_cases hq2 : 2 < F.order d
  · simp only [bmOTSemiHonestSenderIdealGame, Game.withSetup, bmOTSetup, bmOTSemiHonestSenderSim,
      F.encodeElGamalPublicKey_eq_encode, bmOTIdealKernel, bmOTIdealResp, hq2, decide_true,
      Bool.and_true]
    simp only [rhl_inline]
    rhl_swap right ch before rNat
    peel_binds cNat ch
    cases hv : F.isElem (d, ch.msg₀) && F.isElem (d, ch.msg₁)
    · simp [PMF.bind_const]
    · simp only [bmOT_crs_ne_zero_of_mem_sampleNonzeroExp _ _ _ cNat_mem, F.isElem_encode,
        hq2, decide_true, Bool.and_self, ↓reduceIte, rhl_inline,
        show F.isElem (d, if ch.choice then ch.msg₁ else ch.msg₀) = true by
          cases ch.choice <;> simp_all]
      rhl_swap right rNat after rChosen
      rhl_swap right uNat after rNat
      peel_binds bRaw rChosen rNat uNat
      cases bmOTReceiverMsgOf F d _ ch.choice _ <;> simp [ProbComp.eval_pure]
  · simp [bmOTSemiHonestSenderIdealGame, Game.withSetup, bmOTSetup, bmOTSemiHonestSenderSim,
      bmOTIdealKernel, hq2, PMF.bind_const, rhl_inline]

private theorem bmOT_ddhRandom_advantage_semiHonestIdeal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) :
    Game.advantage
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d)
        (bmOTSemiHonestToDDHDistinguisher F env n d)))
      (bmOTSemiHonestSenderIdealGame F (fun _ => PMF.pure d) env n) ≤
      2 * (F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n := by
  rw [bmOT_ddhRandom_eq_uniform, bmOT_semiHonestIdeal_eq_sample, Game.advantage_comm]
  let U := PMF.uniformOfFintype (ZMod (F.order d))
  let K (c r : ZMod (F.order d)) :=
    (ProbComp.eval (F.sampleExp n d)).bind fun uNat => bmOTIdealKernel F n d env c r uNat
  have h2 : Game.advantage (U.bind fun c => U.bind (K c))
      (U.bind fun c => U.bind fun r => U.bind (bmOTIdealKernel F n d env c r)) ≤ 1 / 2 ^ n := by
    peel_binds c r
    exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d (bmOTIdealKernel F n d env c r)
  game_trans (U.bind fun c => U.bind (K c)) using
    [F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_pair_le n d K, h2]

/-- Concrete distinguishing advantage bound for semi-honest sender privacy: real vs. simulated
receiver view is within `ddhAdv + 4 * expected_inv_order + 5 / 2 ^ n`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_bmOTSemiHonestSender_le_ddh (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
      (bmOTSemiHonestSenderIdealGame F setup env n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup
          (bmOTSemiHonestToDDHDistinguisher F env) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (bmOTSemiHonestToDDHDistinguisher F env) n) +
        4 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 5 / 2 ^ n := by
  have hlift (c : ℝ≥0) (f g : F.Desc → Game)
      (h : ∀ d, Game.advantage (f d) (g d) ≤ 2 * (F.order d : ℝ≥0)⁻¹ + c) :=
    F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order (setup n) c 2 f g
      fun d _ => (h d).trans_eq (add_comm _ _)
  let r := bmOTSemiHonestToDDHDistinguisher F env
  simp only [bmOTSemiHonestSenderRealGame, bmOTSemiHonestSenderIdealGame,
    PrimeOrderGroupFamily.ddhRealGame_eq, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup]
  game_trans ((setup n).bind fun d => (ddhRealExperiment (F.order d) (F.generator d) (r n d)).eval),
    ((setup n).bind fun d => (ddhRandomExperiment (F.order d) (F.generator d) (r n d)).eval) using
    [hlift (2 / 2 ^ n) _ _ fun d => by simpa only [bmOTSemiHonestSenderRealGame, Game.withSetup,
       PMF.pure_bind] using bmOT_semiHonestReal_advantage_ddhReal F n d env, le_rfl,
     hlift (3 / 2 ^ n) _ _ fun d => by simpa only [bmOTSemiHonestSenderIdealGame, Game.withSetup,
       PMF.pure_bind] using bmOT_ddhRandom_advantage_semiHonestIdeal F n d env]

/-- **Semi-honest sender privacy under `DDH`**: for any `DecodablePrimeOrderGroupFamily` `F` and
setup law `setup` satisfying `F.DDH setup`, every uniform strict-PPT two-stage environment has
negligible advantage in distinguishing the real receiver view of CRS Bellare-Micali OT from the
PPT simulator `bmOTSemiHonestSenderSim` (which never sees the unchosen message). -/
theorem DDH.bmOTSemiHonestSenderSecure (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (env : BMOTSemiHonestEnv F.toPrimeOrderGroupFamily) (henv : env.IsPPT) :
    Negligible fun n =>
      Game.advantage (bmOTSemiHonestSenderRealGame F setup env n)
        (bmOTSemiHonestSenderIdealGame F setup env n) := by
  have hred := hDDH (bmOTSemiHonestToDDHDistinguisher F env)
    (isPPT_bmOTSemiHonestToDDHDistinguisher F env henv)
  have hord := hDDH.negligible_expected_inv_order
  negligible using advantage_bmOTSemiHonestSender_le_ddh F setup env

/-! ### Malicious-receiver simultaneous-recovery security under `CDH` -/

/-- Stage-1 output of a malicious receiver: an arbitrary Round 1 query `query` and state `state`. -/
structure BMOTMalChooseOut where
  /-- Arbitrary receiver Round 1 message `(pk₀, pk₁)`. -/
  query : BMOTReceiverMsg
  /-- Auxiliary state passed to the guessing stage. -/
  state : List Bool

/-- Canonical encoding for `BMOTMalChooseOut`. -/
enc_structure encBMOTMalChooseOut : BMOTMalChooseOut where
  query : encBMOTReceiverMsg,
  state : encBits

/-- Stage-2 input to a malicious receiver trying to recover both sender messages. -/
structure BMOTMalGuessIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Sender's Round 2 response. -/
  resp : BMOTSenderResp
  /-- Stage-1 auxiliary state. -/
  state : List Bool

/-- Canonical encoding for `BMOTMalGuessIn`. -/
enc_structure encBMOTMalGuessIn (F : PrimeOrderGroupFamily) : BMOTMalGuessIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  resp : encBMOTSenderResp,
  state : encBits

/-- Two-stage malicious receiver attempting to recover both random sender messages `(m₀, m₁)`. -/
structure BMOTMaliciousReceiver (F : PrimeOrderGroupFamily) where
  /-- Chooses an arbitrary Round 1 query and state given `(n, d, cWord)`. -/
  choose : BMOTEnvChooseIn F → ProbComp BMOTMalChooseOut
  /-- Attempts to guess both sender messages `(m₀, m₁)` from the sender's response. -/
  guess : BMOTMalGuessIn F → ProbComp (List Bool × List Bool)

/-- Uniform strict-PPT membership for a two-stage malicious receiver. -/
@[expose] def BMOTMaliciousReceiver.IsPPT {F : PrimeOrderGroupFamily}
    (R : BMOTMaliciousReceiver F) : Prop :=
  IsPPTOn (encBMOTEnvChooseIn F) encBMOTMalChooseOut R.choose ∧
    IsPPTOn (encBMOTMalGuessIn F) (encProd encBits encBits) R.guess

/-- Simultaneous-recovery experiment against a malicious receiver: samples CRS `C` and two
independent uniform random group-element sender messages `m₀ = μ₀ • g`, `m₁ = μ₁ • g` (via
`F.sampleExp n d`), runs `bmOTSenderRespond` on the malicious receiver's query, and accepts when
the sender accepted and `R` outputs both `(m₀Word, m₁Word)`. -/
@[expose] noncomputable def bmOTMaliciousBothMessagesGame (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game :=
  Game.withSetup (setup n) fun d => do
    let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
    let ch ← R.choose ⟨n, d, cWord⟩
    let μ₀ ← F.sampleExp n d
    let μ₁ ← F.sampleExp n d
    let m₀Word := F.encodeElGamalPublicKey (d, μ₀)
    let m₁Word := F.encodeElGamalPublicKey (d, μ₁)
    let resp ← bmOTSenderRespond F n d cWord m₀Word m₁Word ch.query
    let (g₀, g₁) ← R.guess ⟨n, d, cWord, resp, ch.state⟩
    return resp.accepted && (g₀ == m₀Word) && (g₁ == m₁Word)

/-- Explicit word-CDH reduction from a malicious receiver recovering both independent uniform random
group-element sender messages: sets `C := aWord`, checks `bmOTValidQuery`, samples a nonzero
multiplier `α ← F.sampleNonzeroExp n d` and random masks `u₀, u₁ ← F.sampleExp n d`, feeds
`(bWord, α • bWord, u₀ • g, u₁ • g)` as the sender's response, and outputs `0` when `bWord = 0` or
`(c₀ - g₀) + α⁻¹ • (c₁ - g₁)` otherwise. -/
@[expose] noncomputable def bmOTMaliciousToWordCDHAdversary
    (F : DecodablePrimeOrderGroupFamily) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) := fun n inp => do
  let (d, aWord, bWord) := inp
  let ch ← R.choose ⟨n, d, aWord⟩
  if bmOTValidQuery F d aWord ch.query then
    let α ← F.sampleNonzeroExp n d
    let u₀ ← F.sampleExp n d
    let u₁ ← F.sampleExp n d
    let eph₁ := F.smul (d, α, bWord)
    let c₀Word := F.encodeElGamalPublicKey (d, u₀)
    let c₁Word := F.encodeElGamalPublicKey (d, u₁)
    let resp : BMOTSenderResp := ⟨true, bWord, eph₁, c₀Word, c₁Word⟩
    let (g₀, g₁) ← R.guess ⟨n, d, aWord, resp, ch.state⟩
    let zeroWord := F.encodeElGamalPublicKey (d, 0)
    if bWord == zeroWord then
      return zeroWord
    else
      let αInv := BinaryGcd.modInv α (F.order d)
      return F.add (d, F.decodeElGamal (d, 1, g₀, c₀Word),
        F.smul (d, αInv, F.decodeElGamal (d, 1, g₁, c₁Word)))
  else
    return []

/-- Uniform strict-PPT witness for `bmOTMaliciousToWordCDHAdversary`. -/
theorem isPPT_bmOTMaliciousToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => bmOTMaliciousToWordCDHAdversary F R x.1 x.2) := by
  obtain ⟨hc, hg⟩ := hR
  realize_ppt [bmOTMaliciousToWordCDHAdversary]

/-- Algebraic recovery identity: when `pk₀ + pk₁ = c • g`, `c₀ = r₀ • pk₀ + m₀`, and
`c₁ = (α * r₀) • pk₁ + m₁` for a unit `α`, combining `(c₀ - m₀) + α⁻¹ • (c₁ - m₁)` recovers
`(c * r₀) • g`. -/
private theorem bmOT_cdh_recovery_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (c r₀ s₀ s₁ u₀ u₁ : ZMod (F.order d)) (α : (ZMod (F.order d))ˣ)
    (hsum : s₀ • F.generator d + s₁ • F.generator d = c • F.generator d) :
    let g := F.generator d
    F.add (d,
      F.decodeElGamal (d, 1, F.encode d ((u₀ - r₀ * s₀) • g), F.encode d (u₀ • g)),
      F.smul (d, BinaryGcd.modInv (α : ZMod (F.order d)).val (F.order d),
        F.decodeElGamal (d, 1,
          F.encode d ((u₁ - ((α : ZMod (F.order d)) * r₀) * s₁) • g), F.encode d (u₁ • g)))) =
      F.encode d ((c * r₀) • g) := by
  have hinv : (BinaryGcd.modInv (α : ZMod (F.order d)).val (F.order d) : ZMod (F.order d)) =
      (α : ZMod (F.order d))⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (F.prime_order d).pos (ZMod.val_coe_unit_coprime α),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hsr : s₀ + s₁ = c :=
    F.smul_generator_injective d (by simpa only [add_smul] using hsum)
  simp only [F.decodeElGamal_encode, PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt,
    F.smul_encode, F.add_encode, hinv, Nat.cast_one, smul_smul, one_mul, ← sub_smul,
    sub_sub_cancel, ← add_smul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ α.ne_zero, one_mul, ← hsr]
  congr 2
  ring

private noncomputable def bmOTMaliciousRealStep (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (r₁ μ₀ μ₁ : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let m₀ := F.encode d (μ₀ • g)
  let m₁ := F.encode d (μ₁ • g)
  let resp : BMOTSenderResp :=
    ⟨true, F.encode d (r₀ • g), F.encode d (r₁ • g),
      (F.encodeElGamalEncrypt (d, ch.query.pk₀, m₀, r₀.val)).2,
      (F.encodeElGamalEncrypt (d, ch.query.pk₁, m₁, r₁.val)).2⟩
  (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map
    fun (g₀, g₁) => (g₀ == m₀) && (g₁ == m₁)

private noncomputable def bmOTMaliciousRealBranch (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (r₁ : ZMod (F.order d)) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₀ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun μ₁ =>
      bmOTMaliciousRealStep F n d R c r₀ ch r₁ μ₀ μ₁

private noncomputable def bmOTMaliciousRealIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r₀ =>
      (ProbComp.eval (R.choose ⟨n, d, F.encode d ((c : ZMod (F.order d)) • g)⟩)).bind fun ch =>
        if bmOTValidQuery F d (F.encode d ((c : ZMod (F.order d)) • g)) ch.query then
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r₁ =>
            bmOTMaliciousRealBranch F n d R (c : ZMod (F.order d)) (r₀ : ZMod (F.order d)) ch
              (r₁ : ZMod (F.order d))
        else PMF.pure false

private theorem bmOT_malicious_real_advantage_ideal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    Game.advantage (bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n)
      (bmOTMaliciousRealIdeal F n d R) ≤ 5 / 2 ^ n := by
  let S := ProbComp.eval (F.sampleNonzeroExp n d)
  let E := ProbComp.eval (F.sampleExp n d)
  let Ksamp (c r₀ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • F.generator d)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query then
        S.bind fun r₁ => E.bind fun μ₀ => E.bind fun μ₁ =>
          bmOTMaliciousRealStep F n d R c r₀ ch r₁ μ₀ μ₁
      else PMF.pure false
  have hreal_eq : bmOTMaliciousBothMessagesGame F (fun _ => PMF.pure d) R n =
      S.bind fun cNat => S.bind fun r₀Nat => Ksamp cNat r₀Nat := by
    simp only [bmOTMaliciousBothMessagesGame, Game.withSetup, bmOTSetup, bmOTSenderRespond,
      F.encodeElGamalPublicKey_eq_encode, F.isElem_encode, Bool.and_true, Ksamp,
      bmOTMaliciousRealStep, S, E]
    simp only [rhl_inline]
    rhl_swap right ch before r₀Nat
    peel_binds cNat ch
    by_cases hvalid :
        bmOTValidQuery F d (F.encode d ((cNat : ZMod (F.order d)) • F.generator d)) ch.query = true
    · obtain ⟨_, pk₀, pk₁, _, _, hp0, hp1, _⟩ :=
        (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
      simp only [hvalid, ↓reduceIte, rhl_inline, hp0, hp1, F.encodeElGamalEncrypt_encode,
        ZMod.natCast_zmod_val, Bool.true_and, PMF.map]
      rhl_swap right r₀Nat after μ₁
      rhl_swap right r₁ after r₀Nat
    · simp [hvalid, PMF.bind_const]
  rw [hreal_eq]
  let Uu := PMF.uniformOfFintype (ZMod (F.order d))ˣ
  have h3 : Game.advantage (Uu.bind fun c => Uu.bind fun r₀ => Ksamp c r₀)
      (bmOTMaliciousRealIdeal F n d R) ≤ 3 / 2 ^ n := by
    unfold bmOTMaliciousRealIdeal bmOTMaliciousRealBranch
    dsimp only [Ksamp, Uu]
    peel_binds c r₀ ch
    by_cases hv : bmOTValidQuery F d
        (F.encode d ((c : ZMod (F.order d)) • F.generator d)) ch.query = true
    · simp only [hv, ↓reduceIte]
      exact advantage_bind_sampleNonzeroExp_sampleExp_pair_le F.toPrimeOrderGroupFamily n d
        (bmOTMaliciousRealStep F n d R c r₀ ch)
    · simp [hv]
  game_trans (Uu.bind fun c => S.bind fun r₀Nat => Ksamp c r₀Nat),
    (Uu.bind fun c => Uu.bind fun r₀ => Ksamp c r₀) using
    [F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d
       (fun c => S.bind fun r₀Nat => Ksamp c r₀Nat),
     Game.advantage_bind_le_nnreal _ _ _ fun c =>
       F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d (Ksamp c), h3]

private noncomputable def bmOTMaliciousCDHStep (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c r₀ : ZMod (F.order d)) (ch : BMOTMalChooseOut) (α u₀ u₁ : ZMod (F.order d)) : Game :=
  let g := F.generator d
  let c₀ := F.encode d (u₀ • g)
  let c₁ := F.encode d (u₁ • g)
  let resp : BMOTSenderResp := ⟨true, F.encode d (r₀ • g), F.encode d ((α * r₀) • g), c₀, c₁⟩
  (ProbComp.eval (R.guess ⟨n, d, F.encode d (c • g), resp, ch.state⟩)).map fun (g₀, g₁) =>
    let ans :=
      if F.encode d (r₀ • g) == F.encode d 0 then F.encode d 0
      else F.add (d, F.decodeElGamal (d, 1, g₀, c₀),
        F.smul (d, BinaryGcd.modInv α.val (F.order d), F.decodeElGamal (d, 1, g₁, c₁)))
    decide (ans = F.encode d ((c * r₀) • g))

private noncomputable def bmOTMaliciousCDHBody (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily)
    (c : ZMod (F.order d)) : Game :=
  let g := F.generator d
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r₀ =>
    (ProbComp.eval (R.choose ⟨n, d, F.encode d (c • g)⟩)).bind fun ch =>
      if bmOTValidQuery F d (F.encode d (c • g)) ch.query then
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₀ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u₁ =>
              bmOTMaliciousCDHStep F n d R c r₀ ch (α : ZMod (F.order d)) u₀ u₁
      else PMF.pure (decide (([] : List Bool) = F.encode d ((c * r₀) • g)))

private noncomputable def bmOTMaliciousCDHIdeal (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c => bmOTMaliciousCDHBody F n d R c

private theorem bmOT_malicious_ideal_le_cdhIdeal (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) :
    (bmOTMaliciousRealIdeal F n d R) true ≤
      (bmOTMaliciousCDHIdeal F n d R) true + (F.order d : ℝ≥0∞)⁻¹ := by
  have hstep1 : (bmOTMaliciousRealIdeal F n d R) true ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun c =>
        bmOTMaliciousCDHBody F n d R c) true := by
    dsimp only [bmOTMaliciousRealIdeal, bmOTMaliciousCDHBody]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun c _ => ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d))ˣ),
      PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ch _ => ?_
    by_cases hvalid : bmOTValidQuery F d
        (F.encode d ((c : ZMod (F.order d)) • F.generator d)) ch.query = true
    · simp only [hvalid, ↓reduceIte]
      rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
        ENNReal.coe_le_coe]
      refine (uniform_units_bind_le_uniform_zmod _ _ 0
        (ENNReal.coe_inj.mp (by simp [bmOTMaliciousCDHStep,
          PMF.map, Function.comp_def, PMF.bind_const])) fun r₀ => ?_).trans_eq (add_zero _)
      rw [add_zero, ← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
        Game.coe_succProbability_ennreal]
      obtain ⟨_, pk₀, pk₁, _, _, hp0, hp1, hsum⟩ :=
        (bmOTValidQuery_eq_true_iff F d _ ch.query).mp hvalid
      obtain ⟨s₀, rfl⟩ := F.smul_generator_surjective d pk₀
      obtain ⟨s₁, rfl⟩ := F.smul_generator_surjective d pk₁
      have hr₀_beq : (F.encode d ((r₀ : ZMod (F.order d)) • F.generator d) == F.encode d 0) =
          false := beq_false_of_ne fun heq => r₀.ne_zero (F.smul_generator_injective d
            ((F.encode_injective d heq).trans (zero_smul _ _).symm))
      rw [← Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight r₀)]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun α _ => ?_
      dsimp only [Function.comp_apply, bmOTMaliciousRealBranch, bmOTMaliciousRealStep,
        bmOTMaliciousCDHStep, Equiv.coe_mulRight, Units.val_mul]
      rw [← Probability.PMF.uniformOfFintype_bind_equiv
        (Equiv.subRight ((r₀ : ZMod (F.order d)) * s₀))]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun u₀ _ => ?_
      rw [← Probability.PMF.uniformOfFintype_bind_equiv
        (Equiv.subRight (((α : ZMod (F.order d)) * (r₀ : ZMod (F.order d))) * s₁))]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun u₁ _ => ?_
      have hc (pk : List Bool) (s r u : ZMod (F.order d))
          (hpk : pk = F.encode d (s • F.generator d)) :
          (F.encodeElGamalEncrypt (d, pk, F.encode d ((u - r * s) • F.generator d), r.val)).2 =
            F.encode d (u • F.generator d) := by
        simpa only [hpk, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
          ElGamal.encrypt, ZMod.natCast_zmod_val] using congrArg (F.encode d) (by module)
      simp only [Equiv.subRight_apply, hc _ s₀ r₀ u₀ hp0,
        hc _ s₁ ((α : ZMod (F.order d)) * r₀) u₁ hp1, PMF.map]
      refine Probability.PMF.bind_apply_mono_on_support _ true fun ⟨g₀, g₁⟩ _ => ?_
      cases hwin : ((g₀ == F.encode d ((u₀ - (r₀ : ZMod (F.order d)) * s₀) • F.generator d)) &&
          (g₁ == F.encode d
            ((u₁ - ((α : ZMod (F.order d)) * (r₀ : ZMod (F.order d))) * s₁) • F.generator d)))
      · simp only [Function.comp_apply, hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          zero_le]
      · obtain ⟨rfl, rfl⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hwin
        simp [hr₀_beq, bmOT_cdh_recovery_encode F.toPrimeOrderGroupFamily d c r₀ s₀ s₁ u₀ u₁ α hsum]
    · simp [hvalid, PMF.bind_const]
  exact hstep1.trans (by
    simpa only [PMF.toOuterMeasure_apply_singleton, PMF.bind_map, Function.comp_def,
      bmOTMaliciousCDHIdeal] using
      ((closeTo_uniformOfFintype_zmod_units (F.order d)).symm.bind_left
        (bmOTMaliciousCDHBody F n d R)) {true})

private theorem bmOT_malicious_cdhIdeal_advantage_cdhWord (F : DecodablePrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.advantage ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R)
      (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (bmOTMaliciousToWordCDHAdversary F R) n) ≤ 3 / 2 ^ n := by
  unfold PrimeOrderGroupFamily.cdhWordGame Game.withSetup
  peel_binds d
  simp only [bmOTMaliciousCDHIdeal, bmOTMaliciousCDHBody, bmOTMaliciousToWordCDHAdversary,
    ProbComp.eval_uniform, rhl_inline]
  peel_binds c r₀ ch
  by_cases hv : bmOTValidQuery F d (F.encode d (c • F.generator d)) ch.query = true
  · simp only [hv, ↓reduceIte, apply_ite ProbComp.eval, F.encodeElGamalPublicKey_eq_encode,
      Nat.cast_zero, zero_smul, rhl_inline]
    rw [Game.advantage_comm]
    convert advantage_bind_sampleNonzeroExp_sampleExp_pair_le F.toPrimeOrderGroupFamily n d
      (bmOTMaliciousCDHStep F n d R c r₀ ch) using 2
    refine PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    have hval := ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n d hα).2
    dsimp only [bmOTMaliciousCDHStep]
    peel_binds u₀ u₁
    rw [F.smul_encode, smul_smul, hval, PMF.map]
    congr 1 with x : 1
    by_cases h0 : (F.encode d (r₀ • F.generator d) == F.encode d 0) = true <;> simp [h0]
  · simp [hv]

/-- Concrete malicious-receiver simultaneous-recovery bound for independent uniform random
group-element messages: recovering both `(m₀, m₁)` succeeds with probability at most
`cdhWordSucc + (∑' d, setup n d * (F.order d)⁻¹).toNNReal + 8 / 2 ^ n`. -/
theorem succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord
    (F : DecodablePrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (n : ℕ) :
    Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) ≤
      Game.succProbability
        (F.toPrimeOrderGroupFamily.cdhWordGame setup (bmOTMaliciousToWordCDHAdversary F R) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal + 8 / 2 ^ n := by
  have h1 : Game.advantage (bmOTMaliciousBothMessagesGame F setup R n)
      ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤ 5 / 2 ^ n :=
    Game.advantage_bind_le_nnreal (setup n) _ _ fun d => by
      simpa only [bmOTMaliciousBothMessagesGame, Game.withSetup, PMF.pure_bind] using
        bmOT_malicious_real_advantage_ideal F n d R
  have h2 : Game.succProbability ((setup n).bind fun d => bmOTMaliciousRealIdeal F n d R) ≤
      Game.succProbability ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have hcdh_ne := PMF.apply_ne_top ((setup n).bind fun d => bmOTMaliciousCDHIdeal F n d R) true
    have hord_ne := F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n)
    simpa only [Game.succProbability, ENNReal.toNNReal_add hcdh_ne hord_ne] using
      ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨hcdh_ne, hord_ne⟩) (by
        simp only [PMF.bind_apply, ← tsum_add]
        exact tsum_le_tsum fun d => (mul_le_mul_of_nonneg_left
          (bmOT_malicious_ideal_le_cdhIdeal F n d R) zero_le).trans_eq (mul_add _ _ _))
  have h3 := Game.succProbability_le_add_of_advantage_le
    (bmOT_malicious_cdhIdeal_advantage_cdhWord F setup R n)
  calc _ ≤ _ + 5 / 2 ^ n := Game.succProbability_le_add_of_advantage_le h1
    _ ≤ (_ + _) + 5 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ ((_ + 3 / 2 ^ n) + _) + 5 / 2 ^ n := add_le_add (add_le_add h3 le_rfl) le_rfl
    _ = _ := by rw [add_right_comm _ ((3 : ℝ≥0) / 2 ^ n), add_assoc, ← add_div]; norm_num

/-- **Malicious-receiver simultaneous-recovery security for independent uniform random group-element
messages under `CDH`**: for any `DecodablePrimeOrderGroupFamily` `F` and setup law `setup`
satisfying `F.CDH setup`, no uniform strict-PPT malicious receiver can cause the sender to accept
and recover both independent uniform random group-element messages `(m₀, m₁)` with non-negligible
probability. -/
theorem CDH.bmOTMaliciousBothRandomMessagesSecure (F : DecodablePrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (R : BMOTMaliciousReceiver F.toPrimeOrderGroupFamily) (hR : R.IsPPT) :
    Negligible fun n => Game.succProbability (bmOTMaliciousBothMessagesGame F setup R n) := by
  have hWordCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hred := hWordCDH (bmOTMaliciousToWordCDHAdversary F R)
    (isPPT_bmOTMaliciousToWordCDHAdversary F R hR)
  have hord := hCDH.negligible_expected_inv_order
  negligible using succProbability_bmOTMaliciousBothMessagesGame_le_cdhWord F setup R

end Cslib.Crypto.BellareMicaliOT
