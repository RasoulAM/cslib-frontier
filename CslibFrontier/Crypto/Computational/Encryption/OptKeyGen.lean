/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic

/-!
# Chosen-message security for public-key encryption with fallible key generation

Extends the single-challenge chosen-message experiment `Cslib.Crypto.Encryption.gameOn` and security
notion `Cslib.Crypto.Encryption.INDCPAOn` to fallible key generators
`keyGen : ℕ → ProbComp (Option (List Bool × List Bool))`. When key generation returns `none`, both
challenge worlds `optGameOn` output `false` without invoking the adversary, contributing zero
distinguishing advantage. To prevent a key generator from satisfying security vacuously by returning
`none` with non-negligible probability, `INDCPAOptOn` additionally requires negligible
key-generation failure mass `Negligible (fun n => ((ProbComp.eval (keyGen n)) none).toNNReal)`.
Whenever the admissibility predicate `valid n []` rejects all challenge pairs on the empty public
key `[]`, `optGameOn` agrees distributionally with `gameOn` over the empty-key totalizer
`orEmptyKeyGen keyGen`. Unconditionally (for every `valid`), `INDCPAOptOn` is equivalent to
negligible key-generation failure mass conjoined with `INDCPAOn` over `orEmptyKeyGen keyGen`,
since `optGameOn` and `gameOn` over `orEmptyKeyGen keyGen` differ only on the negligible `none`
branch.

## Main definitions

* `Cslib.Crypto.Encryption.optGameOn`: single-challenge chosen-message experiment for a fallible key
  generator, returning `false` on `none`.
* `Cslib.Crypto.Encryption.INDCPAOptOn`: single-challenge IND-CPA security for encryption with a
  fallible key generator against uniform strict-PPT adversaries, requiring negligible `none`
  key-generation failure probability.
* `Cslib.Crypto.Encryption.orEmptyKeyGen`: empty-key totalizer mapping `none` to `([], [])`.

## Main results

* `Cslib.Crypto.Encryption.eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen`: distributional equality
  between `optGameOn` and `gameOn` over `orEmptyKeyGen` whenever `valid n []` rejects all challenge
  pairs.
* `Cslib.Crypto.Encryption.indcpaOptOn_iff_indcpaOn_orEmptyKeyGen`: unconditional equivalence
  between `INDCPAOptOn` and negligible `none` failure mass conjoined with `INDCPAOn` over
  `orEmptyKeyGen`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.2 (Attack Game 11.1, pp. 436-437).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- Single-challenge chosen-message experiment with admissibility predicate `valid` for a fallible
key generator `keyGen : ℕ → ProbComp (Option (List Bool × List Bool))`: returns `false` when key
generation fails (`none`), and runs the chosen-message experiment on the emitted key pair
otherwise. -/
@[expose] def optGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (Option (List Bool × List Bool)))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  match ← keyGen n with
  | none => return false
  | some keys => gameOn valid (fun _ => pure keys) encrypt adversary bit n

/-- Single-challenge IND-CPA security for encryption with a fallible key generator
`keyGen : ℕ → ProbComp (Option (List Bool × List Bool))` against every uniform strict PPT adversary
over message encoding `encMsg`, requiring both negligible key-generation failure (`none`) mass and
negligible distinguishing advantage in `optGameOn`. -/
@[expose] def INDCPAOptOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool)
    (keyGen : ℕ → ProbComp (Option (List Bool × List Bool)))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  Negligible (fun n => ((ProbComp.eval (keyGen n)) none).toNNReal) ∧
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary false n))
      (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary true n))
      (AdversaryOf.IsPPT encMsg)

/-- Wrap a fallible key generator `keyGen : ℕ → ProbComp (Option (List Bool × List Bool))` as a
total key generator mapping `none` to `([], [])` (for delegating to `gameOn` when `valid` rejects
empty public keys `[]`). -/
@[expose] def orEmptyKeyGen (keyGen : ℕ → ProbComp (Option (List Bool × List Bool))) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  (·.getD ([], [])) <$> keyGen n

/-- Whenever `valid n []` rejects every challenge pair, `optGameOn` has the exact same output
distribution as `gameOn` over `orEmptyKeyGen keyGen`. -/
theorem eval_optGameOn_eq_eval_gameOn_orEmptyKeyGen {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (Option (List Bool × List Bool))}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg} {bit : Bool} {n : ℕ}
    (hnil : ∀ m₀ m₁, valid n [] m₀ m₁ = false) :
    ProbComp.eval (optGameOn valid keyGen encrypt adversary bit n) =
      ProbComp.eval (gameOn valid (orEmptyKeyGen keyGen) encrypt adversary bit n) := by
  simp only [optGameOn, gameOn, orEmptyKeyGen, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun keys? => ?_)
  cases keys? with
  | none =>
    simp only [Function.comp_apply, Option.getD_none, hnil, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.bind_const]
  | some keys =>
    simp only [Function.comp_apply, Option.getD_some, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]

/-- Unconditionally (for every admissibility predicate `valid`), `INDCPAOptOn` is equivalent to
negligible key-generation failure (`none`) mass conjoined with `INDCPAOn` over
`orEmptyKeyGen keyGen`. -/
theorem indcpaOptOn_iff_indcpaOn_orEmptyKeyGen {Msg : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (Option (List Bool × List Bool))}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)} :
    INDCPAOptOn valid encMsg keyGen encrypt ↔
      Negligible (fun n => ((ProbComp.eval (keyGen n)) none).toNNReal) ∧
        INDCPAOn valid encMsg (orEmptyKeyGen keyGen) encrypt := by
  have hadv (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
      Game.advantage (ProbComp.eval (optGameOn valid keyGen encrypt adversary bit n))
        (ProbComp.eval (gameOn valid (orEmptyKeyGen keyGen) encrypt adversary bit n)) ≤
        ((ProbComp.eval (keyGen n)) none).toNNReal := by
    simp only [optGameOn, gameOn, orEmptyKeyGen, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_map]
    refine (Game.advantage_bind_le_succProbability_bind (ProbComp.eval (keyGen n)) _ _
      (fun keys? => PMF.pure keys?.isNone) fun keys? => ?_).trans_eq ?_
    · cases keys? with
      | none =>
        simp only [Option.isNone_none, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
          ↓reduceIte, zero_add]
        exact ⟨zero_le, PMF.coe_le_one _ true⟩
      | some keys =>
        simp only [Function.comp_apply, Option.getD_some, Option.isNone_some, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          add_zero, le_refl, and_self]
    · simp only [Game.succProbability, PMF.bind_apply]
      rw [tsum_eq_single none]
      · simp
      · intro keys? hne
        cases keys? with
        | none => exact absurd rfl hne
        | some _ => simp
  have hclose (hfail : Negligible (fun n => ((ProbComp.eval (keyGen n)) none).toNNReal))
      (bit : Bool) :
      Game.Indistinguishable
        (fun adversary n => ProbComp.eval (optGameOn valid keyGen encrypt adversary bit n))
        (fun adversary n =>
          ProbComp.eval (gameOn valid (orEmptyKeyGen keyGen) encrypt adversary bit n))
        (AdversaryOf.IsPPT encMsg) :=
    fun adversary _ => negligible_of_le hfail (hadv adversary bit)
  exact ⟨fun ⟨hfail, hopt⟩ =>
      ⟨hfail, (hclose hfail false).symm.trans (hopt.trans (hclose hfail true))⟩,
    fun ⟨hfail, htot⟩ =>
      ⟨hfail, (hclose hfail false).trans (htot.trans (hclose hfail true).symm)⟩⟩

end Cslib.Crypto.Encryption
