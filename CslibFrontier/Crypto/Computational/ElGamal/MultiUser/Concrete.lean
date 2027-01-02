/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.ControlConcrete
public import CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-control concrete security and sharpness witnesses for batch multi-user ElGamal

Provides resource-indexed finite-control concrete security bounds (`Game.IndistinguishableWithin`)
and a matching unit-exponent refutation witness for executable `ProbComp` batch multi-user,
multi-challenge group-element ElGamal over `DecodablePrimeOrderGroupFamily`
(`CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch`, `#4088`, `#5285`, `#11120`; generic
`PrimeOrderGroupFamily` Multi-DDH finite-control bounds live in
`CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH.ControlConcrete`):

* **Finite-control batch multi-user ElGamal IND-CPA (`WithinMultiUserBatchControl`,
  `multiUserBatchProb_of_controlWithin`, `exists_withinControlProfile_batchToMultiDDH`,
  `multiUserBatchProbControlWithin_of_multiDDH`, `multiUserBatchProbControlWithin_of_ddh`)**: reuses
  `Encryption.StageControlProfile` for two-stage `MultiUserBatchAdversary` attackers, gives
  adversary-independent two-stage wrapper overheads for `batchToMultiDDH` (uniform across challenge
  bits), proves tight two-world transfers from `multiUserBatchProbGame` to `WithinMultiDDHControl`
  and `WithinDDHControl` with zero `users n * challenges n` hybrid loss and fixed overheads hoisted
  outside `d` and `ε`, bounds the additive inverse-order and fair-coin sampling error
  (`multiUserBatchConcreteErr_lt_one`), and recovers uniform strict-PPT IND-CPA.
* **Sharpness and refutation witness (`batchUnitExpAdversary`)**: detects unit ephemeral exponent
  (`v₀ = g` and `e₀ = u₀ + g`) on one challenge query `[0, g]`, achieving advantage at least
  `(F.order (d n) : ℝ≥0)⁻¹ - 1 / 2 ^ n` (truncated `ℝ≥0` subtraction, strictly positive when
  `F.order (d n) < 2 ^ n`) for any schedule `d` with `1 ≤ users n` and `1 ≤ challenges n`,
  refuting tighter `WithinMultiUserBatchControl` bounds from one hoisted polynomial
  `StageControlProfile` and refuting asymptotic batch multi-user IND-CPA whenever bounded-order
  conditions hold frequently.

## Scope

* Covers finite-control resource accounting for the closed non-adaptive two-stage batch multi-user
  ElGamal game `multiUserBatchProbGame` over `DecodablePrimeOrderGroupFamily`. Asymptotic
  (`Negligible`) adaptive LR-oracle bounds remain in
  `CslibFrontier/Crypto/Computational/ElGamal/MultiUser.lean`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchConcreteErr`: additive inverse-order
  and fair-coin sampling error incurred by reducing executable `multiUserBatchProbGame` to `DDH`
  (excluding the `2 * ε` `DDH` advantage term).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinMultiUserBatchControl`: finite-control
  `StageControlProfile` admissibility predicate on `MultiUserBatchAdversary` attackers (whose
  `WithinControlProfile` predicates ignore the security-parameter index `n`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.batchUnitExpAdversary`: unit-exponent sharpness and
  refutation attacker for `multiUserBatchProbGame`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProb_of_controlWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_withinControlProfile_batchToMultiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_multiDDH`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.multiUserBatchProbControlWithin_of_ddh`:
  finite-control batch multi-user ElGamal IND-CPA transfers to `MultiDDH` and `DDH` and asymptotic
  recovery.
* Unit-exponent refutations (`inv_order_sub_le_advantage_multiUserBatchProbGame_unitExp`,
  `not_multiUserBatchProbControlWithin_unitExp`, `not_indcpa_multiUserBatchProb_of_order_le`):
  concrete unit-exponent advantage lower bound, hoisted-profile `WithinMultiUserBatchControl`
  refutation, and asymptotic frequently-bounded-order refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.5 (Exercise 11.5(a), p. 459; Exercise 11.11, pp. 461–462).
* [M. Bellare, A. Boldyreva, S. Micali, *Public-Key Encryption in a Multi-User Setting: Security
  Proofs and Improvements*, EUROCRYPT 2000][BellareBoldyrevaMicali2000].
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Probability.ControlTime Encryption Game Turing.MultiTapeTM
open PrimeOrderGroupFamily
open scoped ENNReal NNReal

/-! ### Batch reduction additive error regime -/

section BatchErr

/-- Additive inverse-order and fair-coin sampling error incurred by reducing executable
`multiUserBatchProbGame` (with deterministic group schedule `desc`, `u` users, `q` challenges) to
single-instance `DDH` (excluding the `2 * ε` `DDH` advantage term). -/
@[expose] noncomputable def multiUserBatchConcreteErr (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (u q n : ℕ) : ℝ≥0 :=
  2 * ((F.order desc : ℝ≥0)⁻¹ + (2 * u * (1 + 2 * q) : ℝ≥0) / 2 ^ n) +
    2 * ((u + q : ℝ≥0) * (F.order desc : ℝ≥0)⁻¹ + (u + q : ℝ≥0) / 2 ^ n)

/-- Any group of prime order `≥ 3 * (1 + u + q)` together with
`12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n` keeps `F.multiUserBatchConcreteErr desc u q n`
strictly below `1`. -/
theorem multiUserBatchConcreteErr_lt_one (F : DecodablePrimeOrderGroupFamily) {desc : F.Desc}
    {u q n : ℕ} (hord : 3 * (1 + u + q) ≤ F.order desc)
    (hn : 12 * u * (1 + 2 * q) + 6 * (u + q) < 2 ^ n) :
    F.multiUserBatchConcreteErr desc u q n < 1 := by
  have hqpos : (0 : ℝ≥0) < F.order desc := Nat.cast_pos.mpr (by omega)
  have hord_le : (2 * (1 + u + q : ℝ≥0)) * (F.order desc : ℝ≥0)⁻¹ ≤ 2 / 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ≥0) < 3)]
    exact_mod_cast (by omega : 2 * (1 + u + q) * 3 ≤ 2 * F.order desc)
  have hpow : (0 : ℝ≥0) < 2 ^ n := pow_pos (by norm_num) n
  have hnum_nat : 3 * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n :=
    (by ring : 3 * (4 * u * (1 + 2 * q) + 2 * (u + q)) = 12 * u * (1 + 2 * q) + 6 * (u + q)) ▸ hn
  have hnum : (3 : ℝ≥0) * (4 * u * (1 + 2 * q) + 2 * (u + q)) < 2 ^ n := by
    exact_mod_cast hnum_nat
  have hsamp_lt : (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n < 1 / 3 := by
    rw [div_lt_div_iff₀ hpow (by norm_num : (0 : ℝ≥0) < 3)]
    simpa [mul_comm, one_mul] using hnum
  have hrew : F.multiUserBatchConcreteErr desc u q n =
      (2 * (1 + u + q : ℝ≥0)) * (F.order desc : ℝ≥0)⁻¹ +
        (4 * u * (1 + 2 * q) + 2 * (u + q) : ℝ≥0) / 2 ^ n := by
    simp only [multiUserBatchConcreteErr]
    ring
  rw [hrew]
  exact (add_lt_add_of_le_of_lt hord_le hsamp_lt).trans_eq (by norm_num)

end BatchErr

/-! ### Finite-control batch multi-user, multi-challenge ElGamal IND-CPA bounds -/

section BatchControl

/-- A two-stage `MultiUserBatchAdversary` over `F` satisfies finite-control `StageControlProfile`
`B` at security parameter `n` when `choose` runs within `B.choose` on `encMultiUserPKInput F` and
`guess` runs within `B.guess` on `encMultiUserGuessInput` (each `WithinControlProfile` ignores its
security-parameter argument `n`). -/
@[expose] def WithinMultiUserBatchControl (F : PrimeOrderGroupFamily) (n : ℕ)
    (B : StageControlProfile) (A : MultiUserBatchAdversary F) : Prop :=
  WithinControlProfile (encMultiUserPKInput F) encMultiUserChoiceOut n B.choose
      (fun x => A.choose x.secParam x.groupParameters x.publicKeys) ∧
    WithinControlProfile encMultiUserGuessInput encBool n B.guess
      (fun x => A.guess x.secParam x.advState x.ciphertexts)

/-- Recover uniform strict-PPT IND-CPA security for executable `multiUserBatchProbGame` from
finite-control `WithinMultiUserBatchControl` bounds whose error surface is negligible for every
polynomially bounded `StageControlProfile`. -/
theorem multiUserBatchProb_of_controlWithin {F : DecodablePrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
      (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
      (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
      Negligible fun n => ε n B) :
    ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
      Negligible fun n =>
        Game.advantage
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro A hA
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hA.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hA.2
  exact negligible_of_le (hneg ⟨B₁, B₂⟩ hB₁ hB₂) fun n =>
    hconc n ⟨B₁, B₂⟩ A ⟨hw₁ n, hw₂ n⟩

private theorem exists_withinControlProfile_batchToMultiDDH_bit
    (F : DecodablePrimeOrderGroupFamily) {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) (bit : Bool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  let encX := F.encMultiDDHInput
  let encC₁ := encMultiUserChoiceOut
  let encPair := encProd encX encC₁
  let encIn₂ := encProd encPair encUnit
  let glue : F.MultiDDHInput × MultiUserChoiceOut → ProbComp Unit := fun _ => pure ()
  let toRawPair : (F.MultiDDHInput × MultiUserChoiceOut) × Unit →
      RawBatchPostIn F.toPrimeOrderGroupFamily :=
    fun w => ⟨rawMultiDDHInput F w.1.1, w.1.2⟩
  let prep₂ : (F.MultiDDHInput × MultiUserChoiceOut) × Unit → MultiUserGuessInput :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w)).2
  let post : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool → Bool :=
    fun w => (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1 && w.2
  have hprep₁ := F.computableInPolyTime_multiDDHPKInput
  have hglue : IsPPTOn encPair encUnit glue := by realize_ppt [glue]
  have hdet := F.computableInPolyTime_batchPostChooseDet husers hchallenges bit
  have hrawPair : ComputableInPolyTime toRawPair encIn₂
      (encRawBatchPostIn F.toPrimeOrderGroupFamily) := by
    have hr := (F.computableInPolyTime_rawMultiDDHInput).comp
      ((ComputableInPolyTime.fst encX encC₁).comp (ComputableInPolyTime.fst encPair encUnit))
    have hc := (ComputableInPolyTime.snd encX encC₁).comp
      (ComputableInPolyTime.fst encPair encUnit)
    exact encRawBatchPostIn_mk_polyTime F.toPrimeOrderGroupFamily hr hc
  have hprep₂ : ComputableInPolyTime prep₂ encIn₂ encMultiUserGuessInput :=
    (hdet.comp hrawPair).snd'
  have hpostL : ComputableInPolyTime
      (fun w : ((F.MultiDDHInput × MultiUserChoiceOut) × Unit) × Bool =>
        (F.batchPostChooseDet users challenges bit (toRawPair w.1)).1)
      (encProd encIn₂ encBool) encBool :=
    (hdet.comp (hrawPair.comp (ComputableInPolyTime.fst encIn₂ encBool))).fst'
  have hpost : ComputableInPolyTime post (encProd encIn₂ encBool) encBool :=
    ComputableInPolyTime.bool_and.comp (hpostL.prod (ComputableInPolyTime.snd encIn₂ encBool))
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_twoStage_controlTime hprep₁ hglue hprep₂ hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n A B hA => ?_⟩
  exact (hwrap n B _ _ hA.1 hA.2).congr fun x => by
    simp [batchToMultiDDH, rawMultiDDHInput, glue, toRawPair, prep₂, post, multiDDHPKInput,
      pmf_norm, PMF.map]

/-- Adversary-independent finite-control lift for `F.batchToMultiDDH`: fixed wrapper overheads
`(kGlue, sGlue, c, d)` (depending only on `(F, users, challenges)`, uniform across `n`, `A`, `B`,
and `bit`) lift any `WithinMultiUserBatchControl` adversary to `WithinMultiDDHControl`. -/
theorem exists_withinControlProfile_batchToMultiDDH (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily)
        (B : StageControlProfile) (bit : Bool),
        WithinMultiUserBatchControl F.toPrimeOrderGroupFamily n B A →
        WithinMultiDDHControl F.toPrimeOrderGroupFamily n
          (twoStageWrapperControlProfile kGlue sGlue c d B)
          (F.batchToMultiDDH users challenges A bit) := by
  obtain ⟨k0, s0, c0, d0, hc0, hd0, h0⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges false
  obtain ⟨k1, s1, c1, d1, hc1, hd1, h1⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH_bit husers hchallenges true
  let kGlue := max k0 k1
  let sGlue := max s0 s1
  let c := max c0 c1
  let d := max d0 d1
  refine ⟨kGlue, sGlue, c, d, le_trans hc0 (le_max_left _ _), le_trans hd0 (le_max_left _ _),
    fun n A B bit hA => ?_⟩
  cases bit
  · exact (h0 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_left _ _) (le_max_left _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _
  · exact (h1 n A B hA).mono
      (by simp only [twoStageWrapperControlProfile]; omega)
      (by simp only [twoStageWrapperControlProfile]; omega)
      fun _ => twoStageWrapperSteps_le (le_max_right _ _) (le_max_right _ _)
        (fun _ => le_rfl) (fun _ => le_rfl) _

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to
`WithinMultiDDHControl`**: tight two-world reduction with zero `users n * challenges n` hybrid loss,
additive nonzero-exponent and fair-coin sampling error
`2 * ((users n + challenges n : ℝ≥0) * (F.order (d n) : ℝ≥0)⁻¹ + (users n + challenges n : ℝ≥0) /
2 ^ n)`, and fixed reduction overheads `(kGlue, sGlue, c, dGlue)` hoisted outside `d` and `ε`. -/
theorem multiUserBatchProbControlWithin_of_multiDDH (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {d : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.multiDDHRealGame (PMF.pure ∘ d) users challenges)
          (F.multiDDHRandomGame (PMF.pure ∘ d) users challenges)
          (WithinMultiDDHControl F.toPrimeOrderGroupFamily) ε →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
          (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
          fun n B =>
            2 * ε n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
              2 * ((users n + challenges n : ℝ≥0) * (F.order (d n) : ℝ≥0)⁻¹ +
                (users n + challenges n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, htime⟩ :=
    F.exists_withinControlProfile_batchToMultiDDH husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, fun {d ε} hMDDH n B A hA => ?_⟩
  refine (F.advantage_multiUserBatchProbGame_le_multiDDH d users challenges A n).trans ?_
  refine add_le_add ?_ le_rfl
  rw [two_mul]
  exact add_le_add (hMDDH n _ _ (htime n A B false hA)) (hMDDH n _ _ (htime n A B true hA))

/-- **Finite-control concrete batch multi-user ElGamal IND-CPA transfer to `WithinDDHControl`**:
an original `#4088` concrete finite-control transfer built by composing
`multiDDHControlWithin_of_ddh` and `multiUserBatchProbControlWithin_of_multiDDH` (motivated by
[BonehShoup2023], Exercise 11.11, pp. 461–462, and [BellareBoldyrevaMicali2000]). Unlike the
adaptive multi-key oracle game in Exercise 11.11, `multiUserBatchProbGame` is a non-adaptive
two-stage batch game with total `challenges n` cap, `F.isElem`-checked group-element messages,
deterministic group schedule `d : ℕ → F.Desc`, nonzero-exponent and fair-coin `sampleNonzeroExp`
sampling loss, and fixed reduction overheads
`(kGlue, sGlue, c, dGlue, kSamp, sSamp, cSamp, dSamp)` hoisted outside `d` and `ε`, yielding
`2 * ε (...) + F.multiUserBatchConcreteErr (d n) (users n) (challenges n) n`. -/
theorem multiUserBatchProbControlWithin_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {users challenges : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hchallenges : ComputableInPolyTime challenges encUnary encUnary) :
    ∃ kGlue sGlue c dGlue kSamp sSamp cSamp dSamp : ℕ,
      1 ≤ c ∧ 1 ≤ dGlue ∧ 1 ≤ cSamp ∧ 1 ≤ dSamp ∧
      ∀ {d : ℕ → F.Desc} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin
          (F.ddhRealGame (PMF.pure ∘ d)) (F.ddhRandomGame (PMF.pure ∘ d))
          (WithinDDHControl F.toPrimeOrderGroupFamily) ε →
        Game.IndistinguishableWithin
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
          (fun A n => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n))
          (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily)
          fun n B =>
            2 * ε n (samplePrepareControlProfile kSamp sSamp cSamp dSamp
              (twoStageWrapperControlProfile kGlue sGlue c dGlue B)) +
              F.multiUserBatchConcreteErr (d n) (users n) (challenges n) n := by
  obtain ⟨kSamp, sSamp, cSamp, dSamp, hcSamp, hdSamp, hMDDH⟩ :=
    F.toPrimeOrderGroupFamily.multiDDHControlWithin_of_ddh husers hchallenges
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hdGlue, hBM⟩ :=
    F.multiUserBatchProbControlWithin_of_multiDDH husers hchallenges
  refine ⟨kGlue, sGlue, c, dGlue, kSamp, sSamp, cSamp, dSamp, hc, hdGlue, hcSamp, hdSamp,
    fun {d ε} hDDH n B A hA => ?_⟩
  have hbound := hBM (hMDDH hDDH) n B A hA
  dsimp only at hbound
  rw [show (∑' desc, (PMF.pure ∘ d) n desc * (F.order desc : ℝ≥0∞)⁻¹).toNNReal =
      (F.order (d n) : ℝ≥0)⁻¹ by
    simp [Function.comp_apply, PMF.pure_apply, ENNReal.toNNReal_inv]] at hbound
  dsimp only [multiUserBatchConcreteErr]
  exact hbound.trans_eq (by ring)

end BatchControl

/-! ### Unit-exponent sharpness and refutation witnesses -/

section Refutations

/-- Explicit batch multi-user ElGamal adversary testing whether the first challenge ciphertext's
ephemeral element equals the generator `g` (`b₀ = 1`) and its masked payload equals `u₀ + g`:
when `b₀ = 1`, the mask equals user `0`'s public key `u₀`, revealing the challenge bit `(0, g)`
with probability `1` on world `true` and `0` on world `false`. -/
@[expose] def batchUnitExpAdversary (F : PrimeOrderGroupFamily) :
    MultiUserBatchAdversary F where
  choose _ d pks := pure
    ⟨[⟨0, F.encode d 0, F.encode d (F.generator d)⟩],
      encProd encBits encBits
        (F.encode d (F.generator d),
          F.add (d, F.encode d (pks.headD 0), F.encode d (F.generator d)))⟩
  guess _ st cts := pure <|
    let encGen := undelimit st
    let encTarget := dropDelimited st
    let ct := cts.headD []
    decide (undelimit ct = encGen) && decide (dropDelimited ct = encTarget)

/-- `batchUnitExpAdversary F` is uniform strict PPT unconditionally for any
`PrimeOrderGroupFamily`. -/
theorem isPPT_batchUnitExpAdversary (F : PrimeOrderGroupFamily) :
    (batchUnitExpAdversary F).IsPPT := by
  constructor
  · let encRaw := encProd encUnary (encProd F.encDesc (encList encBits))
    let toRaw : MultiUserPKInput F → ℕ × F.Desc × List (List Bool) :=
      fun x => (x.secParam, x.groupParameters, x.publicKeys.map (F.encode x.groupParameters))
    have htoRaw : ComputableInPolyTime toRaw (encMultiUserPKInput F) encRaw :=
      ComputableInPolyTime.of_eq fun x => by
        simp only [toRaw, encRaw, encMultiUserPKInput_apply, encProd_apply]
        conv_rhs => rw [encList_eq_encList_bits_map]
        rfl
    let rawChoose : ℕ × F.Desc × List (List Bool) → MultiUserChoiceOut := fun r =>
      let z := F.encode r.2.1 0
      let g := F.encode r.2.1 (F.generator r.2.1)
      let pk0 := r.2.2.headD z
      ⟨[⟨0, z, g⟩], encProd encBits encBits (g, F.add (r.2.1, pk0, g))⟩
    have hraw : ComputableInPolyTime rawChoose encRaw encMultiUserChoiceOut := by
      polytime
    have hprog : ComputableInPolyTime (fun x => rawChoose (toRaw x))
        (encMultiUserPKInput F) encMultiUserChoiceOut := hraw.comp htoRaw
    refine hprog.isPPTOn.congr fun x => congrArg PMF.pure ?_
    rcases x with ⟨n, d, pks⟩
    cases pks with
    | nil => simp [rawChoose, toRaw]
    | cons pk₀ _ =>
      simp [rawChoose, toRaw]
  · have hg : ComputableInPolyTime
        (fun x : MultiUserGuessInput =>
          let encGen := undelimit x.advState
          let encTarget := dropDelimited x.advState
          let ct := x.ciphertexts.headD []
          decide (undelimit ct = encGen) && decide (dropDelimited ct = encTarget))
        encMultiUserGuessInput encBool := by
      polytime
    exact hg.isPPTOn.congr fun _ => rfl

private theorem prob_multiUserBatchProbGame_unitExp (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {users challenges : ℕ → ℕ} {n : ℕ}
    (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) (bit : Bool) :
    ProbComp.eval (F.multiUserBatchProbGame d users challenges
      (batchUnitExpAdversary F.toPrimeOrderGroupFamily) bit n) =
      if bit then
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b₀ =>
          PMF.pure (decide ((b₀ : ZMod (F.order (d n))) = 1))
      else
        PMF.pure false := by
  have hval : F.batchQueriesValid (users n) (challenges n) (d n)
      [⟨0, F.encode (d n) 0, F.encode (d n) (F.generator (d n))⟩] = true := by
    simp [batchQueriesValid, (by omega : 0 < users n), hc, F.isElem_encode]
  simp only [multiUserBatchProbGame, batchUnitExpAdversary, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind, hval, ↓reduceIte, List.mapM_cons, List.mapM_nil]
  refine (PMF.bind_congr_on_support _ _ _ fun α hα => ?_).trans (PMF.bind_const _ _)
  obtain ⟨hlen_α, hall_α⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hα
  cases α with
  | nil =>
    simp only [List.length_nil] at hlen_α
    omega
  | cons a₀ tl =>
    have ha₀_nz : (a₀ : ZMod (F.order (d n))) • F.generator (d n) ≠ 0 := fun h0 =>
      F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) (hall_α a₀ (by simp))
        ((smul_eq_zero_iff_left (F.generator_ne_zero (d n))).mp h0)
    cases bit
    · simp only [List.map_cons, List.headD_cons, List.getD_cons_zero, Bool.false_eq_true,
        ↓reduceIte, F.eval_elGamalEncryptProb_encode F.isElem_eq_true_iff d n _ _ ha₀_nz,
        elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt, F.add_encode, add_zero,
        pmf_norm, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
        (F.encode_injective (d n)).eq_iff]
      refine (PMF.bind_congr_on_support _ _ _ fun b₀ _ => congrArg PMF.pure ?_).trans
        (PMF.bind_const _ _)
      refine Bool.eq_false_iff.mpr fun h => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hb1 : (b₀ : ZMod (F.order (d n))) = 1 :=
        F.smul_generator_injective (d n) (by simpa only [one_smul] using h.1)
      have heq := h.2
      rw [hb1, one_smul] at heq
      exact F.generator_ne_zero (d n) (add_eq_left.mp heq.symm)
    · simp only [List.map_cons, List.headD_cons, List.getD_cons_zero, ↓reduceIte,
        F.eval_elGamalEncryptProb_encode F.isElem_eq_true_iff d n _ _ ha₀_nz,
        elGamalExplicitCoinPKEWith, Protocols.ExplicitCoinPKE.encrypt, F.add_encode, pmf_norm,
        undelimit_encProd_encBits, dropDelimited_encProd_encBits,
        (F.encode_injective (d n)).eq_iff]
      refine PMF.bind_congr_on_support _ _ _ fun b₀ _ => congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · exact fun h => F.smul_generator_injective (d n) (by simpa only [one_smul] using h.1)
      · rintro hb
        simp [hb]

/-- In executable `multiUserBatchProbGame` for any schedule `d` with `1 ≤ users n` and
`1 ≤ challenges n`, `batchUnitExpAdversary F.toPrimeOrderGroupFamily` achieves distinguishing
advantage at least `(F.order (d n) : ℝ≥0)⁻¹ - 1 / 2 ^ n` (truncated `ℝ≥0` subtraction, strictly
positive when `F.order (d n) < 2 ^ n` and independent of `users n` and `challenges n`). -/
theorem inv_order_sub_le_advantage_multiUserBatchProbGame_unitExp
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) {users challenges : ℕ → ℕ}
    {n : ℕ} (hu : 1 ≤ users n) (hc : 1 ≤ challenges n) :
    (F.order (d n) : ℝ≥0)⁻¹ - 1 / 2 ^ n ≤
      Game.advantage
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchUnitExpAdversary F.toPrimeOrderGroupFamily) false n))
        (ProbComp.eval
          (F.multiUserBatchProbGame d users challenges
            (batchUnitExpAdversary F.toPrimeOrderGroupFamily) true n)) := by
  rw [F.prob_multiUserBatchProbGame_unitExp d hu hc false,
    F.prob_multiUserBatchProbGame_unitExp d hu hc true]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage_pure_false_left]
  exact tsub_le_iff_right.mpr
    (F.inv_order_le_succProbability_sampleNonzeroExp_eq_one_add n (d n))

/-- Hoisted finite-control `WithinMultiUserBatchControl` refutation for executable
`multiUserBatchProbGame`: there exists one polynomially bounded `StageControlProfile` `B` covering
`batchUnitExpAdversary F.toPrimeOrderGroupFamily` at every security parameter `m`, refuting any
`Game.IndistinguishableWithin` bound strictly below `(F.order (d n) : ℝ≥0)⁻¹ - 1 / 2 ^ n`
(truncated `ℝ≥0` subtraction, strictly positive when `F.order (d n) < 2 ^ n`) whenever
`1 ≤ users n` and `1 ≤ challenges n`. -/
theorem not_multiUserBatchProbControlWithin_unitExp (F : DecodablePrimeOrderGroupFamily) :
    ∃ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile ∧ PolynomiallyBounded B.guess.profile ∧
      (∀ m, WithinMultiUserBatchControl F.toPrimeOrderGroupFamily m B
        (batchUnitExpAdversary F.toPrimeOrderGroupFamily)) ∧
      ∀ (d : ℕ → F.Desc) {users challenges : ℕ → ℕ} {ε : ℕ → StageControlProfile → ℝ≥0}
        (n : ℕ), 1 ≤ users n → 1 ≤ challenges n →
        ε n B < (F.order (d n) : ℝ≥0)⁻¹ - 1 / 2 ^ n →
        ¬ Game.IndistinguishableWithin
            (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A false k))
            (fun A k => ProbComp.eval (F.multiUserBatchProbGame d users challenges A true k))
            (WithinMultiUserBatchControl F.toPrimeOrderGroupFamily) ε := by
  have hppt := isPPT_batchUnitExpAdversary F.toPrimeOrderGroupFamily
  obtain ⟨B₁, hB₁, hw₁⟩ := exists_withinControlProfile_of_isPPTOn hppt.1
  obtain ⟨B₂, hB₂, hw₂⟩ := exists_withinControlProfile_of_isPPTOn hppt.2
  exact ⟨⟨B₁, B₂⟩, hB₁, hB₂, fun m => ⟨hw₁ m, hw₂ m⟩, fun d users challenges ε n hu hc hlt =>
    Game.IndistinguishableWithin.not_of_lt n ⟨B₁, B₂⟩
      (batchUnitExpAdversary F.toPrimeOrderGroupFamily) ⟨hw₁ n, hw₂ n⟩
      (hlt.trans_le (F.inv_order_sub_le_advantage_multiUserBatchProbGame_unitExp d hu hc))⟩

/-- Group schedules whose order and non-zero user/challenge counts are frequently bounded
(`∃ᶠ n in Filter.atTop, F.order (d n) ≤ M ∧ 1 ≤ users n ∧ 1 ≤ challenges n`) cannot satisfy
batch multi-user ElGamal IND-CPA. -/
theorem not_indcpa_multiUserBatchProb_of_order_le (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {users challenges : ℕ → ℕ} {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop,
      F.order (d n) ≤ M ∧ 1 ≤ users n ∧ 1 ≤ challenges n) :
    ¬ ∀ A : MultiUserBatchAdversary F.toPrimeOrderGroupFamily, A.IsPPT →
        Negligible fun n =>
          Game.advantage
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A false n))
            (ProbComp.eval (F.multiUserBatchProbGame d users challenges A true n)) := by
  intro hind
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  have hMpos : 0 < M := lt_of_lt_of_le (F.prime_order (d n₀)).pos hn₀.1
  have hneg := hind (batchUnitExpAdversary F.toPrimeOrderGroupFamily)
    (isPPT_batchUnitExpAdversary F.toPrimeOrderGroupFamily)
  have hpow : Negligible fun n : ℕ => (1 : ℝ≥0) / 2 ^ n := by negligible
  refine not_negligible_of_frequently_ge (inv_ne_zero (Nat.cast_ne_zero.mpr hMpos.ne'))
    (hfreq.mono fun n hn => ?_) (hneg.add hpow)
  have hord : (M : ℝ≥0)⁻¹ ≤ (F.order (d n) : ℝ≥0)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (F.prime_order (d n)).pos) (by exact_mod_cast hn.1)
  have hlower := F.inv_order_sub_le_advantage_multiUserBatchProbGame_unitExp d hn.2.1 hn.2.2
  exact hord.trans (le_tsub_add.trans (add_le_add hlower le_rfl))

end Refutations

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
