/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control bounds, runtime certificates, and refutations for BGW broadcast encryption

Equips the asymmetric word-level Boneh–Gentry–Waters (BGW) broadcast encryption reduction of
`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security` with concrete finite-control bounds,
adversary-independent two-stage overhead transfers, and explicit adversary refutations:

* **Concrete sampling slack and `< 1` regime:** `bgwConcreteSlack n = 9 / 2 ^ n`, strictly below `1`
  whenever `4 ≤ n` (`bgwConcreteSlack_lt_one`).
* **Finite-control Decision `ℓ`-BDHE and BGW transfers:** `WithinBDHEControl` bounds
  `BDHEAdversary P` against `ControlTime.ControlProfile`, while `WithinStaticControl` bounds the
  two stages of `StaticAdversary P` (`choose` and `distinguish`) against
  `Encryption.StageControlProfile`. `exists_withinBDHEControl_bdheAdversary` lifts any
  `WithinStaticControl P n B A` to
  `WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)`
  for `bdheAdversary P A` using adversary-independent machine overheads `(kGlue, sGlue, c, d)`,
  yielding the concrete transfer `bgw_indistinguishableWithin_of_control`, two-stage profile
  extraction (`StaticAdversary.IsPPT.exists_withinStaticControl`), and asymptotic recovery
  (`decisionBDHEHard_of_controlWithin`, `staticIndCpa_of_controlWithin`).
* **Pairing discrete-log and constant-setup refutations:**
  - `bgwDLogAdversary P decodeG1Exp`: a uniform strict-PPT `StaticAdversary P` whenever
    `decodeG1Exp` is polynomial time (`isPPT_bgwDLogAdversary`), pairing `pk₁[1]` with `pk₂[ℓ]` and
    raising to `decodeG1Exp (d, hdr.c₀Word)` to achieve advantage at least `1 - (qMin⁻¹ + 2⁻ⁿ)`
    (`advantage_bgwDLogAdversary_ge`) against any setup and schedule `1 ≤ ℓ n`, refuting concrete
    `Game.IndistinguishableWithin`, `StaticINDCPA`, and `DecisionBDHEHard`.
  - `bgwIdentityTest P`: an unconditional uniform strict-PPT distinguisher (`isPPT_bgwIdentityTest`)
    breaking constant-group setups `fun _ => PMF.pure d` with advantage at least
    `(q - 1) / q ^ 2 - 3 / 2 ^ n` (`advantage_bgwIdentityTest_const`, `not_staticINDCPA_const`).

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack`: concrete `sampleExp` sampling slack `9 / 2 ^ n`.
* `Cslib.Crypto.BGWBroadcastEnc.WithinBDHEControl`,
  `Cslib.Crypto.BGWBroadcastEnc.WithinStaticControl`: finite-control concrete predicates on
  `BDHEAdversary P` (`ControlProfile`) and `StaticAdversary P` (`Encryption.StageControlProfile`).
* `Cslib.Crypto.BGWBroadcastEnc.bgwReductionSteps`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwReductionControlProfile`: adversary-independent step-schedule
  and machine-dimension transform for `bdheAdversary`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwDLogAdversary`: uniform strict-PPT `StaticAdversary P`
  reconstructing `bgwEncapKey` from a `G₁` discrete-log decoder `decodeG1Exp`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwIdentityTest`: unconditional uniform strict-PPT adversary
  detecting zero target-group keys under constant setups.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack_lt_one`: `bgwConcreteSlack n < 1` for `4 ≤ n`.
* `Cslib.Crypto.BGWBroadcastEnc.polynomiallyBounded_bgwReductionSteps`,
  `Cslib.Crypto.BGWBroadcastEnc.StaticAdversary.IsPPT.exists_withinStaticControl`,
  `Cslib.Crypto.BGWBroadcastEnc.exists_withinBDHEControl_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.exists_withinBDHEControl_bdheSignedAdversary`:
  polynomial-boundedness of the reduction schedule, two-stage profile extraction for strict-PPT
  `StaticAdversary P`, and adversary-independent finite-control lifts for `bdheAdversary P A` and
  `bdheSignedAdversary P A flip`.
* `Cslib.Crypto.BGWBroadcastEnc.decisionBDHEHard_of_controlWithin`: recovers `DecisionBDHEHard` from
  finite-control `WithinBDHEControl` bounds.
* `Cslib.Crypto.BGWBroadcastEnc.bgw_indistinguishableWithin_of_control`,
  `Cslib.Crypto.BGWBroadcastEnc.staticIndCpa_of_controlWithin`: concrete finite-control BGW
  indistinguishability bound
  `εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) + bgwConcreteSlack n`
  and asymptotic recovery of `StaticINDCPA`.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwDLogAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwDLogAdversary_ge`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_decisionBDHEHard_of_dLog`: pairing discrete-log concrete
  lower bound and refutations.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwIdentityTest`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwIdentityTest_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_const`: unconditional constant-setup
  refutations.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete sampling slack and `< 1` regime -/

/-- Concrete `sampleExp` / `sampleNonzeroExp` sampling slack `9 / 2 ^ n` in the `StaticINDCPA` to
Decision `ℓ`-BDHE reduction `advantage_bgwGame_le_max_signed`. -/
@[expose] noncomputable def bgwConcreteSlack (n : ℕ) : ℝ≥0 :=
  (9 : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Concrete `< 1` regime check for `bgwConcreteSlack`: holds whenever `4 ≤ n`
(`9 < 16 ≤ 2 ^ n`). -/
theorem bgwConcreteSlack_lt_one {n : ℕ} (hn : 4 ≤ n) : bgwConcreteSlack n < 1 := by
  unfold bgwConcreteSlack
  rw [div_lt_one (by positivity)]
  have h16 : (16 : ℕ) ≤ 2 ^ n := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 9 < 2 ^ n)

/-! ### Finite-control Decision `ℓ`-BDHE and BGW bounds -/

/-- Finite-control concrete predicate on Decision `ℓ`-BDHE distinguishers over
`encProd encUnary (encBDHEInput P)`. -/
abbrev WithinBDHEControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (A : BDHEAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary (encBDHEInput P)) encBool n B fun input =>
    A input.1 input.2

/-- Two-stage finite-control concrete predicate on `StaticAdversary P` indexed by
`Encryption.StageControlProfile`: `choose` runs within `B.choose` on `(n, d)` and `distinguish`
runs within `B.guess` on `encDistinguishInput P A.encState`. -/
@[expose] noncomputable def WithinStaticControl (P : PairingGroupFamily) (n : ℕ)
    (B : Encryption.StageControlProfile) (A : StaticAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary P.G₀.encDesc) (encProd encBits A.encState) n B.choose
    (fun input => A.choose input.1 input.2) ∧
  WithinControlProfile (encDistinguishInput P A.encState) encBool n B.guess A.distinguish

/-- Step-schedule transform lifting a two-stage `StaticAdversary P` budget `(tChoose, tGuess)` to a
Decision `ℓ`-BDHE step schedule under glue overheads `(c, d)`. -/
@[expose] def bgwReductionSteps (c d : ℕ) (tChoose tGuess : ℕ → ℕ) : ℕ → ℕ :=
  seqTime
    (seqTime (fun k => 2 * gluePoly c d k) (Encryption.twoStageStep1 c d tChoose))
    (keepPrepPostSteps c d tGuess)

/-- Adversary-independent `ControlProfile` obtained by running `bdheAdversary P A` or
`bdheSignedAdversary P A flip` on any `StaticAdversary P` satisfying `WithinStaticControl P n B A`,
with fixed machine overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def bgwReductionControlProfile (kGlue sGlue c d : ℕ)
    (B : Encryption.StageControlProfile) : ControlProfile where
  tapes := B.choose.tapes + B.guess.tapes + kGlue
  states := B.choose.states + B.guess.states + sGlue
  profile := bgwReductionSteps c d B.choose.profile B.guess.profile

/-- `bgwReductionSteps c d tChoose tGuess` is polynomially bounded whenever `tChoose` and `tGuess`
are. -/
theorem polynomiallyBounded_bgwReductionSteps (c d : ℕ) {tChoose tGuess : ℕ → ℕ}
    (ht₁ : PolynomiallyBounded tChoose) (ht₂ : PolynomiallyBounded tGuess) :
    PolynomiallyBounded (bgwReductionSteps c d tChoose tGuess) :=
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime
      ((PolynomiallyBounded.const 2).mul (polynomiallyBounded_gluePoly c d))
      (Encryption.polynomiallyBounded_twoStageStep1 ht₁))
    (polynomiallyBounded_keepPrepPostSteps ht₂)

private theorem bgwReductionSteps_le {c d c' d' : ℕ} {tChoose tGuess : ℕ → ℕ}
    (hc : c ≤ c') (hd : d ≤ d') (m : ℕ) :
    bgwReductionSteps c d tChoose tGuess m ≤ bgwReductionSteps c' d' tChoose tGuess m :=
  seqTime_le
    (fun k => seqTime_le
      (fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
      (fun r => Encryption.twoStageStep1_le hc hd (fun _ => le_rfl) r)
      (Encryption.twoStageStep1_mono c' d' tChoose) k)
    (fun k => keepPrepPostSteps_le hc hd (fun _ => le_rfl) k)
    (keepPrepPostSteps_mono c' d' tGuess) m

/-- Every uniform strict-PPT `StaticAdversary P` admits a single `Encryption.StageControlProfile`
with polynomially bounded stage schedules witnessing `WithinStaticControl P n B A` for all `n`. -/
theorem StaticAdversary.IsPPT.exists_withinStaticControl {P : PairingGroupFamily}
    {A : StaticAdversary P} (hA : A.IsPPT) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      ∀ n, WithinStaticControl P n B A := by
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun n => ⟨hw₁ n, hw₂ n⟩⟩

private abbrev encBGWStage3Of (P : PairingGroupFamily) {Γ State : Type}
    (encΓ : Γ ↪ List Bool) (encState : State ↪ List Bool) :=
  encProd (encProd (encProd encUnary (encBDHEInput P)) encΓ) (encProd encBits encState)

private noncomputable def bgwPrepDistinguishOf (P : PairingGroupFamily) {Γ : Type}
    (sim : ((ℕ × BDHEInput P) × Γ) × List Bool →
      PublicKey P × List (List Bool) × HeaderWord)
    (State : Type) (p : ((ℕ × BDHEInput P) × Γ) × (List Bool × State)) :
    DistinguishInput P State :=
  let (pkSim, keysSim, hdrSim) := sim (p.1, p.2.1)
  ⟨p.1.1.1, pkSim, keysSim, hdrSim, p.1.1.2.candWord, p.2.2⟩

attribute [local fun_prop] computableInPolyTime_bdheSimTuple

private theorem exists_bgwControl_of_sample_sim (P : PairingGroupFamily) {Γ : Type}
    {encΓ : Γ ↪ List Bool}
    {samp : ℕ × BDHEInput P → ProbComp Γ}
    {sim : ((ℕ × BDHEInput P) × Γ) × List Bool →
      PublicKey P × List (List Bool) × HeaderWord}
    {flags : ℕ × BDHEInput P → Bool × Bool}
    {post : (Bool × Bool) × Bool → Bool}
    (hsamp : IsPPTOn (encProd encUnary (encBDHEInput P)) encΓ samp)
    (hsim : ComputableInPolyTime sim
      (encProd (encProd (encProd encUnary (encBDHEInput P)) encΓ) encBits)
      (encProd (encPublicKey P) (encProd (encList encBits) encHeaderWord)))
    (hflags : ComputableInPolyTime flags (encProd encUnary (encBDHEInput P))
      (encProd encBool encBool))
    (hpost : ComputableInPolyTime post (encProd (encProd encBool encBool) encBool) encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : Encryption.StageControlProfile) (A : StaticAdversary P),
        WithinStaticControl P n B A →
        WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)
          (fun n inp => do
            let g ← samp (n, inp)
            let (S, st) ← A.choose n inp.desc
            let (pkSim, keysSim, hdrSim) := sim (((n, inp), g), S)
            let b ← A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩
            pure (post (flags (n, inp), b))) := by
  let encXG := encProd (encProd encUnary (encBDHEInput P)) encΓ
  obtain ⟨t₁, s₁, c₁, d₁, _, _, hS1⟩ := exists_keep_ppt_controlTime hsamp
  obtain ⟨tp₂, sp₂, cp₂, dp₂, _, _, hPrep₂⟩ := exists_prepare_controlTime
    (input := encXG) (middle := encProd encUnary P.G₀.encDesc)
    (prepare := fun xg : (ℕ × BDHEInput P) × Γ => (xg.1.1, xg.1.2.desc)) (by realize_ppt)
  obtain ⟨tk₂, sk₂, ck₂, dk₂, _, _, hKeep₂⟩ :=
    exists_keep_controlTime (input := encXG) (keepEnc := encXG) (keep := id) (by realize_ppt)
  obtain ⟨tp₃, sp₃, cp₃, dp₃, _, _, hPureBits⟩ := exists_pure_controlTime
    (f := bgwPrepDistinguishOf P sim (List Bool)) (input := encBGWStage3Of P encΓ encBits)
    (output := encDistinguishInput P encBits) (by realize_ppt [bgwPrepDistinguishOf])
  obtain ⟨tk₃, sk₃, ck₃, dk₃, _, _, hKeep₃⟩ := exists_keep_controlTime_of_enc
    (enc₀ := encBGWStage3Of P encΓ encBits) (keepEnc := encProd encBool encBool)
    (keep₀ := fun p : ((ℕ × BDHEInput P) × Γ) × List Bool × List Bool => flags p.1.1)
    (by realize_ppt)
  obtain ⟨tPost, sPost, cPost, dPost, _, _, hPostCT⟩ := exists_pure_controlTime hpost
  let c := c₁ + cp₂ + ck₂ + cp₃ + ck₃ + cPost
  let d := d₁ + dp₂ + dk₂ + dp₃ + dk₃ + dPost
  refine ⟨tPost + tk₃ + tp₃ + tk₂ + tp₂ + t₁ + 10,
    s₁ + sk₂ + sp₂ + sk₃ + sp₃ + sPost + 5 * compOverheadStates, c, d,
    by omega, by omega, fun n B A hA => ?_⟩
  let enc3 := encBGWStage3Of P encΓ A.encState
  let toBits (p : ((ℕ × BDHEInput P) × Γ) × List Bool × A.State) := (p.1, (p.2.1, A.encState p.2.2))
  have hin (p) : enc3 p = encBGWStage3Of P encΓ encBits (toBits p) := by
    simp only [enc3, encBGWStage3Of, toBits, encProd_apply, encBits_apply]
  have hPure : ComputesInControlTimeOn enc3 (encDistinguishInput P A.encState) tp₃ sp₃
      (fun p => gluePoly cp₃ dp₃ (enc3 p).length)
      fun p => pure (bgwPrepDistinguishOf P sim A.State p) := by
    rcases hPureBits with ⟨k, S, hfin, m, hk, hs, hrun⟩
    refine ⟨k, S, hfin, m, hk, hs, fun p => ?_⟩
    rw [hin p]
    simpa only [rhl_inline, hin p, show encDistinguishInput P A.encState
      (bgwPrepDistinguishOf P sim A.State p) = encDistinguishInput P encBits
      (bgwPrepDistinguishOf P sim (List Bool) (toBits p)) by
      simp only [bgwPrepDistinguishOf, toBits, encDistinguishInput_apply,
        encDistinguishInputFields, encProd_apply, encBits_apply]] using hrun (toBits p)
  have hstep (cp dp ck dk : ℕ) (h1 : cp ≤ c) (h2 : dp ≤ d) (h3 : ck ≤ c) (h4 : dk ≤ d) (T m) :
      gluePoly ck dk m + (2 * gluePoly cp dp m + stepEnvelope T (gluePoly cp dp m) + 4) ≤
        3 * gluePoly c d m + stepEnvelope T (gluePoly c d m) + 4 :=
    (Nat.add_le_add (gluePoly_mono h3 h4 le_rfl) (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left 2 (gluePoly_mono h1 h2 le_rfl))
      (stepEnvelope_mono T (gluePoly_mono h1 h2 le_rfl))) 4)).trans_eq (by ring)
  have h1 := hS1.mono le_rfl le_rfl
    (t₂ := fun x => 2 * gluePoly c d (encProd encUnary (encBDHEInput P) x).length)
    fun _ => Nat.mul_le_mul_left 2 (gluePoly_mono (by omega) (by omega) le_rfl)
  have h2 := (hKeep₂ (hPrep₂ hA.1)).mono le_rfl le_rfl
    (t₂ := fun xg => Encryption.twoStageStep1 c d B.choose.profile (encXG xg).length) fun xg =>
    hstep cp₂ dp₂ ck₂ dk₂ (by omega) (by omega) (by omega) (by omega) _ (encXG xg).length
  have h3b := (hKeep₃ hin (hPure.bind hA.2
      (t₂' := fun p => stepEnvelope B.guess.profile (gluePoly cp₃ dp₃ (enc3 p).length))
      fun p q hq => le_stepEnvelope B.guess.profile
        (hPure.length_le p (by simpa [ProbComp.eval_pure] using hq)))).mono le_rfl le_rfl
    (t₂ := fun p => keepPrepSteps c d B.guess.profile (enc3 p).length) fun p =>
    hstep cp₃ dp₃ ck₃ dk₃ (by omega) (by omega) (by omega) (by omega) _ (enc3 p).length
  exact (((h1.bind_seqTime (Encryption.twoStageStep1_mono c d B.choose.profile) h2).bind_seqTime
    (keepPrepPostSteps_mono c d B.guess.profile) (h3b.bind_seqTime (gluePoly_mono_right c d)
      (hPostCT.mono le_rfl le_rfl (t₂ := fun _ => gluePoly c d _) fun _ =>
        gluePoly_mono (by omega) (by omega) le_rfl))).congr fun x => by
      simp only [bgwPrepDistinguishOf, toBits, id_eq, rhl_inline]).mono
    (show _ ≤ B.choose.tapes + B.guess.tapes + _ by omega)
    (show _ ≤ B.choose.states + B.guess.states + _ by omega) fun _ => le_rfl

/-- Recover asymptotic `DecisionBDHEHard P setup` from concrete `WithinBDHEControl` bounds that
are negligible along every polynomially bounded user schedule `ℓ` and `ControlProfile`. -/
theorem decisionBDHEHard_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hBDHE : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      Game.IndistinguishableWithin (bdheRealGame P ℓ setup) (bdheRandomGame P ℓ setup)
        (WithinBDHEControl P) (ε ℓ))
    (hneg : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε ℓ n B) :
    DecisionBDHEHard P setup := by
  intro ℓ hpoly hℓ A hA
  obtain ⟨B, hBpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg ℓ hpoly hℓ B hBpoly) fun n => hBDHE ℓ hpoly hℓ n B A (hw n)

/-- **Adversary-independent finite-control lift:** for any `PairingGroupFamily P`, there exist
universal reduction overheads `(kGlue, sGlue, c, d)` with `1 ≤ c` and `1 ≤ d` such that every
`StaticAdversary P` satisfying `WithinStaticControl P n B A` induces
`WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B) (bdheAdversary P A)`. -/
theorem exists_withinBDHEControl_bdheAdversary (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : Encryption.StageControlProfile) (A : StaticAdversary P),
        WithinStaticControl P n B A →
        WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)
          (bdheAdversary P A) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_bgwControl_of_sample_sim P
    (encΓ := encNat)
    (samp := fun x : ℕ × BDHEInput P => P.G₀.sampleExp x.1 x.2.desc)
    (sim := fun p : ((ℕ × BDHEInput P) × ℕ) × List Bool => bdheSimTuple P p.1.1.2 p.2 p.1.2)
    (flags := fun _ => (false, false))
    (post := fun q => q.2)
    (P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A hA => (hctrl n B A hA).congr fun x => ?_⟩
  simp only [bdheAdversary, rhl_inline]
  rhl_swap right rNat to_front

/-- **Adversary-independent finite-control lift for `bdheSignedAdversary`:** for any
`PairingGroupFamily P`, there exist universal reduction overheads `(kGlue, sGlue, c, d)` with
`1 ≤ c` and `1 ≤ d` (independent of `flip`, `n`, `B`, and `A`) such that every `StaticAdversary P`
satisfying `WithinStaticControl P n B A` induces
`WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)
(bdheSignedAdversary P A flip)`. -/
theorem exists_withinBDHEControl_bdheSignedAdversary (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (flip : Bool) (n : ℕ) (B : Encryption.StageControlProfile) (A : StaticAdversary P),
        WithinStaticControl P n B A →
        WithinBDHEControl P n (bgwReductionControlProfile kGlue sGlue c d B)
          (bdheSignedAdversary P A flip) := by
  let samp : ℕ × BDHEInput P → ProbComp (ℕ × ℕ) := fun x => do
    let r₁ ← P.G₀.sampleExp (x.1 + 1) x.2.desc
    let r₂ ← P.G₀.sampleNonzeroExp (x.1 + 1) x.2.desc
    return (r₁, r₂)
  let sim : ((ℕ × BDHEInput P) × (ℕ × ℕ)) × List Bool →
      PublicKey P × List (List Bool) × HeaderWord := fun p =>
    let t₁ := bdheSimTuple P p.1.1.2 p.2 p.1.2.1
    if t₁.1.vWord == P.G₁.encode p.1.1.2.desc 0 then
      bdheSimTuple P p.1.1.2 p.2 (p.1.2.1 + p.1.2.2)
    else t₁
  let flags : ℕ × BDHEInput P → Bool × Bool := fun x =>
    ((x.2.g₁Powers.getD 1 [] == P.G₀.encode x.2.desc 0) ||
      (x.2.hWord == P.G₁.encode x.2.desc 0),
      x.2.candWord == P.GT.encode x.2.desc 0)
  have hS : IsPPTOn (encProd encUnary (encBDHEInput P)) (encProd encNat encNat) samp := by
    realize_ppt [samp]
  have hSim : ComputableInPolyTime sim
      (encProd (encProd (encProd encUnary (encBDHEInput P)) (encProd encNat encNat)) encBits)
      (encProd (encPublicKey P) (encProd (encList encBits) encHeaderWord)) := by
    realize_ppt [sim]
  have hFl : ComputableInPolyTime flags (encProd encUnary (encBDHEInput P))
      (encProd encBool encBool) := by
    realize_ppt [flags]
  have hInst (flip : Bool) := exists_bgwControl_of_sample_sim P (encΓ := encProd encNat encNat)
    (samp := samp) (sim := sim) (flags := flags)
    (post := fun q => if q.1.1 then xor flip q.1.2 else q.2)
    hS hSim hFl (by cases flip <;> realize_ppt)
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, h₀⟩ := hInst false
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h₁⟩ := hInst true
  refine ⟨k₀ + k₁, s₀ + s₁, c₀ + c₁, d₀ + d₁, by omega, by omega, fun flip n B A hA => ?_⟩
  have hcongr (h : WithinBDHEControl P n
      (bgwReductionControlProfile (k₀ + k₁) (s₀ + s₁) (c₀ + c₁) (d₀ + d₁) B)
      (fun n inp => do
        let g ← samp (n, inp)
        let (S, st) ← A.choose n inp.desc
        let (pkSim, keysSim, hdrSim) := sim (((n, inp), g), S)
        let b ← A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩
        pure (if (flags (n, inp)).1 then xor flip (flags (n, inp)).2 else b))) :
      WithinBDHEControl P n (bgwReductionControlProfile (k₀ + k₁) (s₀ + s₁) (c₀ + c₁) (d₀ + d₁) B)
        (bdheSignedAdversary P A flip) := h.congr fun x => by
    by_cases hd : ((x.2.g₁Powers.getD 1 [] == P.G₀.encode x.2.desc 0) ||
        (x.2.hWord == P.G₁.encode x.2.desc 0)) = true
    · simp only [bdheSignedAdversary, samp, sim, flags, hd, ↓reduceIte, rhl_inline, PMF.bind_const]
    · simp only [bdheSignedAdversary, samp, sim, flags, hd, Bool.false_eq_true, ↓reduceIte,
        rhl_inline]
      rhl_swap right r₁ to_front
      rhl_swap right r₂ after r₁
  cases flip
  · exact hcongr <| (h₀ n B A hA).mono
      (show B.choose.tapes + B.guess.tapes + k₀ ≤ B.choose.tapes + B.guess.tapes + (k₀ + k₁) by
        omega)
      (show B.choose.states + B.guess.states + s₀ ≤ B.choose.states + B.guess.states + (s₀ + s₁) by
        omega) fun _ => bgwReductionSteps_le (by omega) (by omega) _
  · exact hcongr <| (h₁ n B A hA).mono
      (show B.choose.tapes + B.guess.tapes + k₁ ≤ B.choose.tapes + B.guess.tapes + (k₀ + k₁) by
        omega)
      (show B.choose.states + B.guess.states + s₁ ≤ B.choose.states + B.guess.states + (s₀ + s₁) by
        omega) fun _ => bgwReductionSteps_le (by omega) (by omega) _

/-- Concrete finite-control security transfer for word-level BGW broadcast encryption: for any
`PairingGroupFamily P`, fixed machine overheads `(kGlue, sGlue, c, d)` depending only on `P`
(independent of `ℓ`, `setup`, `εBDHE`, `n`, `B`, and `A`) lift any concrete
`WithinBDHEControl` bound `εBDHE` on `bdheRealGame`/`bdheRandomGame` (whenever `∀ n, 1 ≤ ℓ n`)
to `Game.IndistinguishableWithin` for `bgwRealGame`/`bgwRandomGame` under `WithinStaticControl`
with loss `εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) + bgwConcreteSlack n`. -/
theorem bgw_indistinguishableWithin_of_control (P : PairingGroupFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {ℓ : ℕ → ℕ}, (∀ n, 1 ≤ ℓ n) →
        ∀ {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0},
          Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
            (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE →
          Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
            (WithinStaticControl P)
            (fun n B => εBDHE n (bgwReductionControlProfile kGlue sGlue c d B) +
              bgwConcreteSlack n) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinBDHEControl_bdheSignedAdversary P
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {ℓ} hℓ {setup εBDHE} hBDHE n B A hA => ?_⟩
  have hred := advantage_bgwGame_le_max_signed P ℓ n (hℓ n) setup A
  have hf := hBDHE n (bgwReductionControlProfile kGlue sGlue c d B)
    (bdheSignedAdversary P A false) (hctrl false n B A hA)
  have ht := hBDHE n (bgwReductionControlProfile kGlue sGlue c d B)
    (bdheSignedAdversary P A true) (hctrl true n B A hA)
  exact hred.trans (add_le_add (max_le hf ht) le_rfl)

/-- **Asymptotic recovery from concrete finite-control Decision `ℓ`-BDHE:** if concrete BDHE
advantage against `WithinBDHEControl P` is negligible along every polynomially bounded
`ControlProfile`, then `bgw_indistinguishableWithin_of_control` recovers
`StaticINDCPA P ℓ setup`. -/
theorem staticIndCpa_of_controlWithin {P : PairingGroupFamily} {ℓ : ℕ → ℕ} (hℓ : ∀ n, 1 ≤ ℓ n)
    {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
      (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εBDHE n B) :
    StaticINDCPA P ℓ setup := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hconc⟩ := bgw_indistinguishableWithin_of_control P
  intro A hA
  obtain ⟨B, hBc, hBg, hB⟩ := hA.exists_withinStaticControl
  have _ := hneg (bgwReductionControlProfile kGlue sGlue c d B)
    (polynomiallyBounded_bgwReductionSteps c d hBc hBg)
  negligible [bgwConcreteSlack] using fun n => hconc hℓ hBDHE n B A (hB n)

/-! ### Pairing discrete-log refutation (`bgwDLogAdversary`) -/

/-- A `StaticAdversary P` attacking word-level BGW via any `G₁`-exponent extractor
`decodeG1Exp : P.G₀.Desc × List Bool → ℕ`: it selects target bitmask `[true]`, recovers
`tNat := decodeG1Exp (d, hdr.c₀Word)`, pairs `pk₁[1] = α • g₀` with `pk₂[ℓ] = α^ℓ • g₁`, raises
the pairing base to `tNat`, and checks equality with `inp.candKey`. -/
@[expose] def bgwDLogAdversary (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    let tNat := decodeG1Exp (inp.pk.desc, inp.hdr.c₀Word)
    let base := P.pairEncoded (inp.pk.desc, inp.pk.pk₁.getD 1 [],
      inp.pk.pk₂.getD inp.pk.numUsers [])
    return decide (inp.candKey = P.GT.smul (inp.pk.desc, tNat, base))

/-- `bgwDLogAdversary P decodeG1Exp` is uniform strict PPT whenever `decodeG1Exp` is computable
in polynomial time. -/
theorem isPPT_bgwDLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bgwDLogAdversary P decodeG1Exp).IsPPT := by
  constructor
  · realize_ppt [bgwDLogAdversary]
  · realize_ppt [bgwDLogAdversary]

private theorem bgwEncap_bind_c₀_key (P : PairingGroupFamily) (n : ℕ) (S : List Bool)
    {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (αNat γNat : ℕ)
    (f : List Bool → List Bool → PMF Bool) :
    let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
      P.G₁.toFamily.powerTableWord d ℓ αNat,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    ((ProbComp.eval (bgwEncap P n pk S)).bind fun p => f p.1.c₀Word p.2) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun tNat =>
        f (P.G₁.encode d ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d))
          (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d)
            ℓ (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d)))) := by
  intro pk
  simpa only [rhl_inline] using
    congrArg (fun μ => μ.bind fun q => f q.1 q.2) (bgwEncap_map_c₀_key P n S hℓ αNat γNat)

private theorem succProb_bgwReal_dLogAdversary_ge (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ} (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hExp : ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hℓ : 1 ≤ ℓ n) :
    1 ≤ Game.succProbability (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) := by
  have h1le : 1 ≤ 2 * ℓ n := by omega
  have h1ne : 1 ≠ ℓ n + 1 := by omega
  simp only [bgwRealGame, bgwKeyGen, bgwDLogAdversary, rhl_inline]
  refine Game.le_succProbability_bind_of_support (setup n) _ fun d hd => ?_
  have hinner (αNat γNat : ℕ) :
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ n, bgwPk₁Table P d αNat (ℓ n),
        P.G₁.toFamily.powerTableWord d (ℓ n) αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.smul (d, decodeG1Exp (d, p.1.c₀Word),
          P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
            (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) []))))) =
        PMF.pure true := by
    rw [bgwEncap_bind_c₀_key P n [true] hℓ αNat γNat
      (f := fun c₀ key => PMF.pure (decide (key = P.GT.smul (d, decodeG1Exp (d, c₀),
        P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
          (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [])))))]
    have hpk1 : (bgwPk₁Table P d αNat (ℓ n)).getD 1 [] =
        P.G₀.encode d ((αNat : ZMod (P.G₀.order d)) • P.G₀.generator d) := by
      simpa only [bgwPk₁Table_eq_bdheG₁Powers, pkPow, pow_one] using
        getD_bdheG₁Powers P d (ℓ n) (αNat : ZMod (P.G₀.order d)) h1le h1ne
    have hpk2 : (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [] =
        P.G₁.encode d (((αNat : ZMod (P.G₀.order d)) ^ ℓ n) • P.G₁.generator d) := by
      simpa only [P.G₁.toFamily.powerTableWord_eq_powerTable, pkPow] using
        P.G₁.toFamily.getD_powerTable d (ℓ n) (αNat : ZMod (P.G₀.order d)) (le_refl (ℓ n))
    have ht : ∀ tNat : ℕ,
        P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n)
          (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d))) =
        P.GT.smul (d, decodeG1Exp (d, P.G₁.encode d
          ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d)),
          P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
            (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [])) := fun tNat => by
      rw [hpk1, hpk2, P.pairEncoded_encode, P.GT.smul_encode, hExp d hd]
      simp only [sessionKey, P.pair_smul_generator_smul_generator, P.pair_generator, smul_smul]
      congr 1; congr 1; ring
    simp_rw [ht, decide_true, PMF.bind_const]
  simp_rw [hinner, PMF.bind_const]
  simp [Game.succProbability]

private theorem prob_sampleExp_eq_word_le (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (expected : List Bool) :
    Game.succProbability ((ProbComp.eval (P.G₀.sampleExp n d)).map fun z =>
      decide (P.GT.smul (d, z, P.GT.encode d (P.GT.generator d)) = expected)) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n := by
  have hinj : Function.Injective fun x : ZMod (P.G₀.order d) =>
      P.GT.encode d (x • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  rw [← PMF.bind_pure_comp]
  simp only [Function.comp_def, P.GT.smul_encode]
  by_cases hex : ∃ x₀ : ZMod (P.G₀.order d), P.GT.encode d (x₀ • P.GT.generator d) = expected
  · obtain ⟨x₀, hx₀⟩ := hex
    have hadv := P.G₀.advantage_bind_sampleExp_of_eq_of_ne n d x₀
      (fun x => PMF.pure (decide (P.GT.encode d (x • P.GT.generator d) = expected)))
      (fun _ => PMF.pure false) fun x hx => by
        have hdiff : P.GT.encode d (x • P.GT.generator d) ≠ expected := by
          rw [← hx₀]
          exact fun h => hx (hinj h)
        simp [hdiff]
    simpa only [Game.advantage_pure_false, PMF.bind_const] using hadv
  · have hzero : ∀ z : ℕ,
        decide (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) = expected) =
          false := fun z =>
      decide_eq_false_iff_not.mpr fun h => hex ⟨(z : ZMod (P.G₀.order d)), h⟩
    simp [hzero, PMF.bind_const, Game.succProbability]

private theorem succProb_bgwRandom_dLogAdversary_le (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (n : ℕ) {qMin : ℕ} (hqPos : 0 < qMin)
    (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    Game.succProbability (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) ≤
      1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n := by
  simp only [bgwRandomGame, bgwDLogAdversary, ProbComp.eval_pure, Bind.bind, PMF.pure_bind]
  refine Game.succProbability_bind_le_of_support (setup n) _ fun d hd =>
    Game.succProbability_bind_le_of_support _ _ fun pksk _ =>
      Game.succProbability_bind_le_of_support _ _ fun hkey _ => ?_
  refine (prob_sampleExp_eq_word_le P n d _).trans ?_
  rw [inv_eq_one_div]
  exact add_le_add
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hqPos) (Nat.cast_le.mpr (hqMin d hd))) le_rfl

/-- **Pairing discrete-log concrete lower bound:** whenever `decodeG1Exp` computes `G₁` discrete
logarithms modulo `P.G₀.order d` for all `d ∈ (setup n).support`, `1 ≤ ℓ n`, and every setup group
order on `(setup n).support` is at least `qMin > 0`, `bgwDLogAdversary P decodeG1Exp` distinguishes
`bgwRealGame` from `bgwRandomGame` with advantage at least `1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem advantage_bgwDLogAdversary_ge (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (hExp : ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (hℓ : 1 ≤ ℓ n)
    {qMin : ℕ} (hqPos : 0 < qMin) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    (1 : ℝ≥0) - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) ≤
      Game.advantage (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n)
        (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) :=
  Game.tsub_le_advantage_of_le (succProb_bgwReal_dLogAdversary_ge P ℓ setup n hExp hℓ)
    (succProb_bgwRandom_dLogAdversary_le P decodeG1Exp ℓ setup n hqPos hqMin)

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation from a polynomial-time
`G₁` discrete-log extractor `decodeG1Exp`: exhibits a fixed `Encryption.StageControlProfile`
witnessing `WithinStaticControl P` for `bgwDLogAdversary P decodeG1Exp` across all `n` and refutes
`WithinStaticControl P` indistinguishability at any error `ε n B < 1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem not_bgw_indistinguishableWithin_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ n, WithinStaticControl P n B (bgwDLogAdversary P decodeG1Exp)) ∧
      ∀ (n : ℕ), 1 ≤ ℓ n →
        (∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
          (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) →
        ∀ {qMin : ℕ}, 0 < qMin → (∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) →
        ∀ (ε : ℕ → Encryption.StageControlProfile → ℝ≥0),
          ε n B < 1 - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) →
          ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
            (WithinStaticControl P) ε := by
  obtain ⟨B, hBc, hBg, hB⟩ := (isPPT_bgwDLogAdversary P hExpPoly).exists_withinStaticControl
  refine ⟨B, hBc, hBg, hB, fun n hℓ hExp qMin hqPos hqMin ε hε => ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwDLogAdversary P decodeG1Exp) (hB n)
    (lt_of_lt_of_le hε (advantage_bgwDLogAdversary_ge P ℓ setup n hExp hℓ hqPos hqMin))

/-- Asymptotic `StaticINDCPA` refutation from a polynomial-time `G₁` discrete-log extractor over
`(setup n).support`. -/
theorem not_staticINDCPA_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc)
    (hExp : ∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ StaticINDCPA P ℓ setup := by
  intro hsec
  have hnegl := hsec (bgwDLogAdversary P decodeG1Exp) (isPPT_bgwDLogAdversary P hExpPoly)
  have hhalf : (1 : ℝ≥0) / 2 ≤ 1 - 1 / ((2 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num)]
    norm_num
  have hle := fun n => hhalf.trans <| tsub_le_iff_right.mp <|
    (tsub_add_eq_tsub_tsub (1 : ℝ≥0) (1 / ((2 : ℕ) : ℝ≥0)) _).symm.le.trans <|
      advantage_bgwDLogAdversary_ge P ℓ setup n (hExp n) (hℓ n) (qMin := 2)
        (by norm_num) fun d _ => (P.G₀.prime_order d).two_le
  exact not_negligible_const (c := 1 / 2) (by norm_num) (by negligible using hle)

/-- Asymptotic `DecisionBDHEHard` refutation via `DecisionBDHEHard.staticIndCpa` and
`not_staticINDCPA_of_dLog`. -/
theorem not_decisionBDHEHard_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (setup : ℕ → PMF P.G₀.Desc)
    (hExp : ∀ n, ∀ d ∈ (setup n).support, ∀ s : ZMod (P.G₀.order d),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s) :
    ¬ DecisionBDHEHard P setup :=
  fun hbdhe => not_staticINDCPA_of_dLog P hExpPoly (fun _ => 1) (fun _ => le_rfl) setup hExp
    (DecisionBDHEHard.staticIndCpa hbdhe (by fun_prop) (fun _ => le_rfl))

/-! ### Unconditional constant-setup identity refutation (`bgwIdentityTest`) -/

/-- Unconditional `StaticAdversary P` testing whether the candidate session key equals the
identity element `0 : P.GT.Carrier d`. -/
@[expose] def bgwIdentityTest (P : PairingGroupFamily) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    return decide (inp.candKey = P.GT.encode inp.pk.desc (0 : P.GT.Carrier inp.pk.desc))

/-- `bgwIdentityTest P` is uniform strict PPT for every `PairingGroupFamily P`. -/
theorem isPPT_bgwIdentityTest (P : PairingGroupFamily) : (bgwIdentityTest P).IsPPT := by
  constructor
  · realize_ppt [bgwIdentityTest]
  · realize_ppt [bgwIdentityTest]

private theorem gt_encode_smul_eq_zero_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (z : ZMod (P.G₀.order d)) :
    (P.GT.encode d (z • P.GT.generator d) = P.GT.encode d (0 : P.GT.Carrier d)) ↔ z = 0 := by
  have hinj : Function.Injective fun α : ZMod (P.G₀.order d) =>
      P.GT.encode d (α • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  rw [show (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d by simp]
  exact hinj.eq_iff

private theorem eval_bgwReal_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) :
    bgwRealGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n = PMF.pure false := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  simp only [bgwRealGame, bgwKeyGen, bgwIdentityTest, rhl_inline]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun αNat hα => ?_).trans
    (PMF.bind_const _ _)
  simp_rw [bgwEncap_bind_c₀_key P n [true] hℓ αNat _
    (f := fun _ key => PMF.pure (decide (key = P.GT.encode d (0 : P.GT.Carrier d))))]
  simp only [sessionKey, P.pair_generator, gt_encode_smul_eq_zero_iff, mul_eq_zero,
    pow_eq_zero_iff (by omega : ℓ + 1 ≠ 0), PMF.bind_const]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun tNat ht => ?_).trans
    (PMF.bind_const _ _)
  have hαz := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  have htz := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
  simp [hαz, htz]

private theorem eval_bgwRandom_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    bgwRandomGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
        PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) := by
  simp only [bgwRandomGame, bgwKeyGen, bgwIdentityTest, rhl_inline, PMF.bind_const,
    P.GT.smul_encode, gt_encode_smul_eq_zero_iff]
  simp_rw [eq_comm (a := (0 : ZMod (P.G₀.order d)))]

/-- Unconditional concrete lower bound for `bgwIdentityTest P` against constant group setup
`fun _ => PMF.pure d` whenever `1 ≤ ℓ n`:
`((q - 1) / q ^ 2) - 3 / 2 ^ n ≤ Game.advantage ...`. -/
theorem advantage_bgwIdentityTest_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (n : ℕ) (hℓ : 1 ≤ ℓ n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n)
        (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) := by
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hreal : bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n = PMF.pure false :=
    eval_bgwReal_identityTest P d hℓ n
  have hrand_ge : (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) := by
    have heq : bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n =
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
          PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d)))) :=
      eval_bgwRandom_identityTest P d (ℓ n) n
    rw [heq, Game.succProbability]
    have h0 : (ProbComp.eval (P.G₀.sampleExp n d)) 0 ≤
        ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
          PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) true := by
      rw [PMF.bind_apply]
      refine (le_tsum (f := fun zNat : ℕ =>
        (ProbComp.eval (P.G₀.sampleExp n d)) zNat *
          PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d)))) true) 0).trans_eq' ?_
      simp
    ennreal_to_nnreal using (P.G₀.inv_order_le_sampleExp_zero n d).trans h0
  have hadv : (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.advantage (bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n)
        (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) := by
    rw [hreal, Game.advantage_comm, Game.advantage_pure_false]
    exact hrand_ge
  refine tsub_le_self.trans (le_trans ?_ hadv)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ P.G₀.order d), Nat.cast_one]
  have hq : (0 : ℝ) < P.G₀.order d := by positivity
  rw [div_le_iff₀ (sq_pos_of_pos hq), inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hq.ne']
  linarith

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation for constant setups
`fun _ => PMF.pure d` via `bgwIdentityTest P`, exposing a single `Encryption.StageControlProfile`
witness `B` outside `n` and `ε`. -/
theorem not_bgw_indistinguishableWithin_const (P : PairingGroupFamily) (d : P.G₀.Desc)
    (ℓ : ℕ → ℕ) :
    ∃ B : Encryption.StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ n, WithinStaticControl P n B (bgwIdentityTest P)) ∧
      ∀ (n : ℕ), 1 ≤ ℓ n → ∀ (ε : ℕ → Encryption.StageControlProfile → ℝ≥0),
        ε n B < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 -
          3 / (2 : ℝ≥0) ^ n →
        ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ (fun _ => PMF.pure d))
          (bgwRandomGame P ℓ (fun _ => PMF.pure d)) (WithinStaticControl P) ε := by
  obtain ⟨B, hBc, hBg, hB⟩ := (isPPT_bgwIdentityTest P).exists_withinStaticControl
  refine ⟨B, hBc, hBg, hB, fun n hℓ ε hε => ?_⟩
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwIdentityTest P) (hB n)
    (lt_of_lt_of_le hε (advantage_bgwIdentityTest_const P d n hℓ))

/-- Every constant group setup `fun _ => PMF.pure d` violates `StaticINDCPA P ℓ` whenever
`∀ n, 1 ≤ ℓ n`. -/
theorem not_staticINDCPA_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, 1 ≤ ℓ n) : ¬ StaticINDCPA P ℓ (fun _ => PMF.pure d) := by
  intro hsec
  have hnegl := hsec (bgwIdentityTest P) (isPPT_bgwIdentityTest P)
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  let c : ℝ≥0 := ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hnum : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (P.G₀.order d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact div_ne_zero hnum hden
  refine not_negligible_const hc_ne (by
    negligible using fun n => tsub_le_iff_right.mp (advantage_bgwIdentityTest_const P d n (hℓ n)))

end Cslib.Crypto.BGWBroadcastEnc
