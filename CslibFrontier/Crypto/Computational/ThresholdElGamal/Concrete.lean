/-
Copyright (c) 2026 Cslib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ThresholdElGamal.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security for static-corruption threshold ElGamal

This module lifts the asymptotic `DDH → INDCPAOn` reduction in
`CslibFrontier.Crypto.Computational.ThresholdElGamal.Security` to explicit finite-control
`(tapes, states, steps, ε)` concrete `Game.IndistinguishableWithin` bounds, proves the `< 1`
threshold-slack regime, recovers the asymptotic `INDCPAOn` / `INDCPA` theorems from finite-control
DDH hypotheses, and certifies concrete finite-control sharpness witnesses for corruptions of size
`≥ threshold` and fixed-group schedules (refuting `Game.IndistinguishableWithin` via
`Game.IndistinguishableWithin.not_of_lt`). While [BonehShoup2023] Sections 11.5 (pp. 445-451),
11.8 (Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1 and Corollary 22.2, pp. 928-929), and 22.5.2
(pp. 977-984) and [Shamir1979] supply the underlying ElGamal encryption and
Shamir/Lagrange-in-the-exponent building blocks, this finite-control concrete security treatment is
an original composition for trusted-dealer static-corruption threshold ElGamal (without a
partial-decryption oracle or DKG, and distinct from [BonehShoup2023] Section 22.3 / Attack
Game 22.5).

## Main definitions

* `Cslib.Crypto.ThresholdElGamal.thresholdElGamalIdealSlack`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalConcreteSlack`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalIdealError`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalConcreteError`: statistical sampling slacks and
  composed concrete distinguishing error surfaces.
* `Cslib.Crypto.ThresholdElGamal.thresholdControlProfile`: explicit finite-control profile of
  `thresholdToDDHDistinguisher` from an adversary's `StageControlProfile`.

## Ideal-sampling step

* `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_thresholdElGamalCPAGameOn_ideal`:
  ideal-exponent `Game.IndistinguishableWithin` step toward `indcpaControlWithin_thresholdElGamal`.

## Main results

* `Cslib.Crypto.ThresholdElGamal.thresholdElGamalIdealSlack_lt_one`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalConcreteSlack_lt_one`: explicit `< 1` slack
  regimes.
* `Cslib.Crypto.ThresholdElGamal.polynomiallyBounded_thresholdControlProfile`,
  `Cslib.Crypto.ThresholdElGamal.exists_withinControlProfile_thresholdToDDHDistinguisher`: uniform
  finite-control timing and polynomial closure of the DDH reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_thresholdElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpaControlWithin_thresholdElGamalBit`: finite-control
  concrete `Game.IndistinguishableWithin` IND-CPA bounds for `(thresholdElGamalKeyGenProb,
  thresholdElGamalEncryptProb)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.indcpaOn_thresholdElGamal_of_controlWithin`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indcpa_thresholdElGamalBit_of_controlWithin`: asymptotic
  `INDCPAOn` / `INDCPA` recovery from finite-control DDH bounds.
* `Cslib.Crypto.ThresholdElGamal.exists_withinStageControl_corruptThreshold_advantage_eq_one`,
  `Cslib.Crypto.ThresholdElGamal.exists_withinStageControl_const_advantage_ge`: concrete
  finite-control sharpness witnesses for corruptions of size `≥ threshold` and fixed-group
  schedules.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (pp. 445-451), 11.8 (Exercise 11.5, p. 459),
  22.1.1 (Lemma 22.1 and Corollary 22.2, pp. 928-929), and 22.5.2 (pp. 977-984).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption
open Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete error bounds and the nontrivial `< 1` regime -/

/-- Statistical sampling slack of the ideal-exponent threshold ElGamal CPA game at threshold `t` and
security parameter `n`: `2 * ((t - 1) / 2 ^ n)`. -/
@[expose] noncomputable def thresholdElGamalIdealSlack (t n : ℕ) : ℝ≥0 :=
  2 * (((t - 1 : ℕ) : ℝ≥0) / 2 ^ n)

/-- Total statistical sampling slack between `Encryption.gameOn` for threshold ElGamal and the
two DDH hybrid hops at group order `q`, threshold `t ≥ 1`, and security parameter `n`:
`4 * t / 2 ^ n + 6 * q⁻¹`. -/
@[expose] noncomputable def thresholdElGamalConcreteSlack (q t n : ℕ) : ℝ≥0 :=
  4 * (t : ℝ≥0) / 2 ^ n + 6 * (q : ℝ≥0)⁻¹

/-- Concrete distinguishing advantage bound for `thresholdElGamalCPAGameOn` when the DDH
distinguisher advantage is bounded by `e` at threshold `t` and security parameter `n`. -/
@[expose] noncomputable def thresholdElGamalIdealError (e : ℝ≥0) (t n : ℕ) : ℝ≥0 :=
  2 * e + thresholdElGamalIdealSlack t n

/-- Concrete distinguishing advantage bound for `Encryption.gameOn` of threshold ElGamal when the
DDH distinguisher advantage is bounded by `e` at group order `q`, threshold `t ≥ 1`, and security
parameter `n`. -/
@[expose] noncomputable def thresholdElGamalConcreteError (e : ℝ≥0) (q t n : ℕ) : ℝ≥0 :=
  2 * e + thresholdElGamalConcreteSlack q t n

private theorem mul_natCast_div_two_pow_lt_one {k n : ℕ} (hk : k < 2 ^ n) :
    (k : ℝ≥0) / 2 ^ n < 1 := by
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast hk

/-- The ideal sampling slack `thresholdElGamalIdealSlack t n` is strictly below `1` whenever
`2 * (t - 1) < 2 ^ n`. -/
theorem thresholdElGamalIdealSlack_lt_one {t n : ℕ} (ht : 2 * (t - 1) < 2 ^ n) :
    thresholdElGamalIdealSlack t n < 1 := by
  have heq : thresholdElGamalIdealSlack t n = ((2 * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n := by
    simp [thresholdElGamalIdealSlack, mul_div_assoc]
  rw [heq]
  exact mul_natCast_div_two_pow_lt_one ht

/-- The concrete sampling slack `thresholdElGamalConcreteSlack q t n` is strictly below `1`
whenever `4 * t * q + 6 * 2 ^ n < q * 2 ^ n`. -/
theorem thresholdElGamalConcreteSlack_lt_one {q t n : ℕ}
    (ht : 4 * t * q + 6 * 2 ^ n < q * 2 ^ n) :
    thresholdElGamalConcreteSlack q t n < 1 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun hq => by simp [hq] at ht
  have hqpos : (0 : ℝ≥0) < (q : ℝ≥0) := Nat.cast_pos.mpr hq0
  have hpow : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  have hprod : (0 : ℝ≥0) < (q : ℝ≥0) * (2 : ℝ≥0) ^ n := mul_pos hqpos hpow
  have hnum : (4 * (t : ℝ≥0) * (q : ℝ≥0) + 6 * (2 : ℝ≥0) ^ n) < (q : ℝ≥0) * (2 : ℝ≥0) ^ n := by
    exact_mod_cast ht
  have heq : thresholdElGamalConcreteSlack q t n =
      (4 * (t : ℝ≥0) * (q : ℝ≥0) + 6 * (2 : ℝ≥0) ^ n) / ((q : ℝ≥0) * (2 : ℝ≥0) ^ n) := by
    simp only [thresholdElGamalConcreteSlack]
    field_simp [hqpos.ne', hpow.ne']
  rw [heq, div_lt_one hprod]
  exact hnum

private theorem slack_four_hop_eq {q t n : ℕ} (ht1 : 1 ≤ t) :
    (((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 3 * (q : ℝ≥0)⁻¹) + thresholdElGamalIdealSlack t n +
      (((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 3 * (q : ℝ≥0)⁻¹) = thresholdElGamalConcreteSlack q t n := by
  have htEq : 2 * (t + 1) + 2 * (t - 1) = 4 * t := by omega
  calc (((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 3 * (q : ℝ≥0)⁻¹) +
        2 * (((t - 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        (((t + 1 : ℕ) : ℝ≥0) / 2 ^ n + 3 * (q : ℝ≥0)⁻¹)
      = ((2 * (t + 1) + 2 * (t - 1) : ℕ) : ℝ≥0) / 2 ^ n + 6 * (q : ℝ≥0)⁻¹ := by
          push_cast
          ring
    _ = thresholdElGamalConcreteSlack q t n := by
          rw [htEq]
          simp [thresholdElGamalConcreteSlack]

/-! ## Finite-control timing of the DDH reduction -/

/-- Explicit finite-control profile obtained by composing the threshold share-exponent sampler with
the two-stage wrapper running `adversary.choose` and `adversary.guess`. -/
@[expose] def thresholdControlProfile (kSamp sSamp cSamp dSamp kWrap sWrap cWrap dWrap : ℕ)
    (B : StageControlProfile) : ControlProfile :=
  samplePrepareControlProfile kSamp sSamp cSamp dSamp
    (twoStageWrapperControlProfile kWrap sWrap cWrap dWrap B)

/-- Polynomial closure of `thresholdControlProfile`: polynomial bounds on `B.choose.profile` and
`B.guess.profile` yield a polynomially bounded profile for the DDH distinguisher. -/
theorem polynomiallyBounded_thresholdControlProfile {k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ}
    {B : StageControlProfile} (hChoose : PolynomiallyBounded B.choose.profile)
    (hGuess : PolynomiallyBounded B.guess.profile) :
    PolynomiallyBounded (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B).profile :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_twoStageWrapperSteps hChoose hGuess)

/-- **Uniform finite-control timing of `thresholdToDDHDistinguisher`.** Fixed reduction overhead
constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` lift every `WithinStageControl` threshold ElGamal
adversary (for both challenge bits `false` and `true`) into `F.WithinDDHControl` under
`thresholdControlProfile`. -/
theorem exists_withinControlProfile_thresholdToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        F.WithinDDHControl n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit) := by
  let viewFn (q : F.DDHInput × List ℕ) : List Bool :=
    encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F q.1.groupParameters (params q.1.secParam)
        (corrupt q.1.secParam) q.1.leftPublic q.2)
  have _ := @F.encDDHInput_secParam_polyTime
  have _ := @F.encDDHInput_groupParameters_polyTime
  have _ := @F.encDDHInput_leftPublic_polyTime
  have _ := @F.encDDHInput_rightPublic_polyTime
  have _ := @F.encDDHInput_candidateShared_polyTime
  have _ := encThresholdParams_threshold_polyTime hp
  have hview : ComputableInPolyTime viewFn (encProd F.encDDHInput (encList encNat)) encBits :=
    (computableInPolyTime_simulateViewFromExps F (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)).encoding_comp
  let prepChoose : F.DDHInput × List ℕ → ℕ × List Bool := fun q => (q.1.secParam, viewFn q)
  let glue : Bool → (F.DDHInput × List ℕ) × ChoiceOut Msg → ProbComp Unit := fun _ _ => pure ()
  let prepGuess : Bool → ((F.DDHInput × List ℕ) × ChoiceOut Msg) × Unit →
      ℕ × List Bool × List Bool := fun bit ⟨⟨q, choice⟩, _⟩ =>
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct : Ciphertext := ⟨F.encode q.1.groupParameters q.1.rightPublic,
      F.add (q.1.groupParameters, F.encode q.1.groupParameters q.1.candidateShared,
        encodeMsg q.1.groupParameters m)⟩
    (q.1.secParam, choice.state, encCiphertext ct)
  let post : (((F.DDHInput × List ℕ) × ChoiceOut Msg) × Unit) × Bool → Bool :=
    fun ⟨⟨⟨q, choice⟩, _⟩, b⟩ =>
      if valid q.1.secParam (viewFn q) choice.msg₀ choice.msg₁ then b else false
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrap⟩ :=
    exists_twoStageWrapper_bool_controlTime (encX := encProd F.encDDHInput (encList encNat))
      (encΓ := encUnit) (encOut := encBool) (encMsg := encMsg)
      (prepChoose := prepChoose) (glue := glue) (prepGuess := prepGuess) (post := post)
      (by realize_ppt [prepChoose]) (fun _ => by realize_ppt [glue])
      (fun bit => by cases bit <;> realize_ppt [prepGuess]) (by realize_ppt [post])
  let samp : F.DDHInput → ProbComp (List ℕ) := fun x =>
    OracleComp.replicate ((params x.secParam).threshold - 1)
      (F.sampleExp x.secParam x.groupParameters)
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hSP⟩ :=
    exists_withinControlProfile_samplePrepare (samp := samp) (prep := id)
      (by realize_ppt) (ComputableInPolyTime.of_eq (f := id) (encIn := _) fun _ => rfl)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n adversary B bit hB => ?_⟩
  refine (hSP n (twoStageWrapperControlProfile k₂ s₂ c₂ d₂ B) _ (hwrap n adversary B bit hB)).congr
    fun x => ?_
  simp only [samp, id_eq, prepChoose, glue, prepGuess, post, viewFn, thresholdToDDHDistinguisher,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun exps => congrArg _ (funext fun choice => ?_))
  split_ifs <;> simp [ProbComp.eval_pure, PMF.bind_const]

end Cslib.Crypto.ThresholdElGamal

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption Cslib.Crypto.ThresholdElGamal Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete IND-CPA bounds and asymptotic recovery -/

/-- Ideal-sampling step toward `indcpaControlWithin_thresholdElGamal`: for the ideal-exponent
threshold ElGamal CPA game `thresholdElGamalCPAGameOn` under `setup`, any finite-control DDH
advantage bound `ε` against `WithinDDHControl F` yields `Game.IndistinguishableWithin` over
`WithinStageControl encMsg` with error
`thresholdElGamalIdealError (ε n (thresholdControlProfile ... B)) (params n).threshold n`. -/
theorem indcpaControlWithin_thresholdElGamalCPAGameOn_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (WithinDDHControl F) ε)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid)
    (hpValid : ∀ n, ∀ d ∈ (setup n).support, (params n).Valid F d)
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (fun adversary n =>
          thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n)
        (WithinStageControl encMsg)
        fun n B => thresholdElGamalIdealError
          (ε n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B)) (params n).threshold n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hwrap⟩ :=
    exists_withinControlProfile_thresholdToDDHDistinguisher (F := F) hp hc hvalid hencMsg
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hB => ?_⟩
  have h0 := hDDH n _ _ (hwrap n adversary B false hB)
  have h1 := hDDH n _ _ (hwrap n adversary B true hB)
  have hmain := advantage_thresholdElGamalCPAGameOn_le_ideal F valid encodeMsg setup params corrupt
    adversary n (hpValid n) (hnodup n) (hbound n) (hle n) hsound
  refine hmain.trans ((add_le_add (add_le_add h0 h1) le_rfl).trans_eq ?_)
  simp [thresholdElGamalIdealError, thresholdElGamalIdealSlack, two_mul]

/-- **Concrete finite-control IND-CPA bound** for strict-PPT threshold ElGamal
`(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)` under fixed schedule `d : ℕ → F.Desc`:
every `WithinStageControl` adversary running in `(B.choose, B.guess)` has advantage at most
`2 * ε n (thresholdControlProfile ... B) + 4 * threshold / 2 ^ n + 6 * (F.order (d n))⁻¹`. -/
theorem indcpaControlWithin_thresholdElGamal {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame fun m => PMF.pure (d m)) (F.ddhRandomGame fun m => PMF.pure (d m))
      (WithinDDHControl F) ε)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
            (thresholdElGamalEncryptProb F isElem encodeMsg d) adversary false n))
        (fun adversary n =>
          ProbComp.eval (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
            (thresholdElGamalEncryptProb F isElem encodeMsg d) adversary true n))
        (WithinStageControl encMsg)
        fun n B => thresholdElGamalConcreteError
          (ε n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B))
          (F.order (d n)) (params n).threshold n := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hmid⟩ :=
    indcpaControlWithin_thresholdElGamalCPAGameOn_ideal hDDH hp hc hvalid hencMsg hsound
      (fun n _ hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; exact hpValid n)
      hnodup hbound hle
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun n B adversary hB => ?_⟩
  have h4 := Game.advantage_four_hop_le
    (advantage_gameOn_thresholdElGamal_le_ideal F hmem valid encodeMsg d params corrupt hsound
      adversary false n (hpValid n))
    (advantage_gameOn_thresholdElGamal_le_ideal F hmem valid encodeMsg d params corrupt hsound
      adversary true n (hpValid n))
  refine h4.trans ((add_le_add (add_le_add le_rfl (hmid n B adversary hB)) le_rfl).trans_eq ?_)
  dsimp only [thresholdElGamalIdealError, thresholdElGamalConcreteError]
  rw [← slack_four_hop_eq (q := F.order (d n)) (hpValid n).1]
  ring

/-- Bit-message specialization of `indcpaControlWithin_thresholdElGamal` using `F.encodeBit`. -/
theorem indcpaControlWithin_thresholdElGamalBit {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame fun m => PMF.pure (d m)) (F.ddhRandomGame fun m => PMF.pure (d m))
      (WithinDDHControl F) ε)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval (game (thresholdElGamalKeyGenProb F d params corrupt)
            (thresholdElGamalEncryptProb F isElem F.encodeBit d) adversary false n))
        (fun adversary n =>
          ProbComp.eval (game (thresholdElGamalKeyGenProb F d params corrupt)
            (thresholdElGamalEncryptProb F isElem F.encodeBit d) adversary true n))
        (WithinStageControl encBool)
        fun n B => thresholdElGamalConcreteError
          (ε n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B))
          (F.order (d n)) (params n).threshold n :=
  indcpaControlWithin_thresholdElGamal hmem hDDH hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

/-- **Asymptotic recovery (`INDCPAOn`)** from uniform finite-control DDH bounds: whenever every
polynomially bounded `ControlProfile` admits negligible DDH advantage along `d`, threshold ElGamal
satisfies `Encryption.INDCPAOn`. -/
theorem indcpaOn_thresholdElGamal_of_controlWithin {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame fun m => PMF.pure (d m)) (F.ddhRandomGame fun m => PMF.pure (d m))
      (WithinDDHControl F) ε)
    (hneg : ∀ B' : ControlProfile, PolynomiallyBounded B'.profile → Negligible fun n => ε n B')
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn valid encMsg
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F isElem encodeMsg d) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hctrl⟩ :=
    indcpaControlWithin_thresholdElGamal hmem hDDH hp hc hvalid hsound hencMsg
      hpValid hnodup hbound hle
  have hpb : PolynomiallyBounded fun n => 4 * (params n).threshold :=
    (PolynomiallyBounded.const 4).mul (encThresholdParams_threshold_polyTime hp).polynomiallyBounded
  have hpow : Negligible fun n => 4 * ((params n).threshold : ℝ≥0) / 2 ^ n := by
    simpa [mul_div_assoc] using PolynomiallyBounded.negligible_div_two_pow hpb
  have hord : Negligible fun n => (F.order (d n) : ℝ≥0)⁻¹ :=
    (ddh_of_controlWithin hDDH hneg).negligible_inv_order
  have hslack : Negligible fun n =>
      thresholdElGamalConcreteSlack (F.order (d n)) (params n).threshold n := by
    unfold thresholdElGamalConcreteSlack
    negligible
  intro adversary hA
  obtain ⟨B, hBc, hBg, hBA⟩ := hA.exists_withinStageControl
  have _ : Negligible fun n => ε n (thresholdControlProfile k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ B) :=
    hneg _ (polynomiallyBounded_thresholdControlProfile hBc hBg)
  negligible using fun n => by
    simpa [thresholdElGamalConcreteError] using hctrl n B adversary (hBA n)

/-- Bit-message asymptotic recovery (`INDCPA`) from uniform finite-control DDH bounds. -/
theorem indcpa_thresholdElGamalBit_of_controlWithin {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.ddhRealGame fun m => PMF.pure (d m)) (F.ddhRandomGame fun m => PMF.pure (d m))
      (WithinDDHControl F) ε)
    (hneg : ∀ B' : ControlProfile, PolynomiallyBounded B'.profile → Negligible fun n => ε n B')
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPA
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F isElem F.encodeBit d) :=
  indcpaOn_thresholdElGamal_of_controlWithin hmem hDDH hneg hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Encryption Turing.MultiTapeTM
open scoped NNReal

/-! ## Concrete finite-control sharpness witnesses -/

/-- **Concrete coalition sharpness**: for every `F : DecodablePrimeOrderGroupFamily`,
polynomial-time group schedule `d`, parameters `params`, and `corrupt`, there is a fixed
polynomially bounded `StageControlProfile` `B` and uniform `WithinStageControl` adversary
(witnessed by `corruptCoalitionBitAdversary`) such that at any `n` with `(params n).Valid` and
`(params n).threshold ≤ (corrupt n).length`, its distinguishing advantage equals `1`. -/
theorem exists_withinStageControl_corruptThreshold_advantage_eq_one
    (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∃ adversary : Adversary, (∀ n, WithinStageControl encBool n B adversary) ∧
        ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n) →
          (corrupt n).Nodup → (∀ i ∈ corrupt n, i < (params n).numParties) →
          (params n).threshold ≤ (corrupt n).length →
          Game.advantage
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
              (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
                F.toPrimeOrderGroupFamily.encodeBit d) adversary false n))
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
              (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily F.isElem
                F.toPrimeOrderGroupFamily.encodeBit d) adversary true n)) = 1 := by
  obtain ⟨B, hBc, hBg, hBA⟩ :=
    (isPPT_corruptCoalitionBitAdversary F hd).exists_withinStageControl
  exact ⟨B, hBc, hBg, corruptCoalitionBitAdversary F d, hBA,
    fun n hvalid hnodup hbound hsize =>
      advantage_corruptCoalitionBitAdversary_eq_one F d params corrupt n
        hvalid hnodup hbound hsize⟩

/-- **Concrete fixed-group sharpness**: for every fixed `d₀` and constant valid
`(params₀, corrupt₀)`, there is a uniform polynomially bounded `StageControlProfile` `B` and
uniform `WithinStageControl` adversary (witnessed by `unitEphemeralBitAdversary`) with advantage
at least `(F.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n`. -/
theorem exists_withinStageControl_const_advantage_ge (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ d x, isElem (d, x) = true ↔ x ∈ Set.range (F.encode d))
    (d₀ : F.Desc) (params₀ : ThresholdParams) (hvalid : params₀.Valid F d₀)
    (corrupt₀ : List ℕ) :
    ∃ B : StageControlProfile, PolynomiallyBounded B.choose.profile ∧
      PolynomiallyBounded B.guess.profile ∧
      ∃ adversary : Adversary, (∀ n, WithinStageControl encBool n B adversary) ∧
        ∀ n, (F.order d₀ : ℝ≥0)⁻¹ ≤
          Game.advantage
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
              (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀))
              adversary false n))
            (ProbComp.eval (game
              (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
              (thresholdElGamalEncryptProb F isElem F.encodeBit (fun _ => d₀))
              adversary true n)) +
          (1 : ℝ≥0) / 2 ^ n := by
  obtain ⟨B, hBc, hBg, hBA⟩ := (isPPT_unitEphemeralBitAdversary F d₀).exists_withinStageControl
  exact ⟨B, hBc, hBg, unitEphemeralBitAdversary F d₀, hBA,
    fun n => inv_order_le_advantage_unitEphemeral_add F hmem d₀ params₀ hvalid corrupt₀ n⟩

end Cslib.Crypto.ThresholdElGamal
