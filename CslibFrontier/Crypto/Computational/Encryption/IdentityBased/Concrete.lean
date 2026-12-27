/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete decryption-error games, query preservation, and certified attacks for IBE

Concrete game-level correctness characterization (`IBE.decryptionErrorGame`), pointwise key-oracle
query preservation for the standard IBE adversary embeddings (`toPrivate`, `toAdaptive`), and
general `n`-dependent, `mpk`-aware certified strict-PPT and query-bounded attack families for
`CslibFrontier.Crypto.Computational.Encryption.IdentityBased`.

All definitions and theorems here are original concrete game packagings and attack templates
supporting `IdentityBased.lean` (not new cited textbook endpoints); standard-model concrete time
bounds await machine description-size bounds (#5285).

## Main definitions

* `Cslib.Crypto.IBE.decryptionErrorGame`: single-run decryption-error game for typed `IBE`, where
  the selector receives `mpk` and outputs `(id, m)`.
* `Cslib.Crypto.Encryption.idRevealPrivateAdv`: `(0, 0)`-query `n`-dependent private-IBE
  distinguisher (Attack Game 15.6) using a public predicate on `(n, mpk, ct)`.
* `Cslib.Crypto.Encryption.plaintextRevealSelectiveAdv`: `(0, 0)`-query `n`-dependent selective-IBE
  distinguisher (Attack Game 15.7) using a public predicate on `(n, mpk, ct)`.
* `Cslib.Crypto.Encryption.keyQuerySemanticAdv`: `(1, 0)`-query `n`-dependent adaptive semantic-IBE
  distinguisher (Attack Game 15.5) querying `queryId n` and running a predicate on `(n, sk, ct)`.

## Main results

* `Cslib.Crypto.IBE.correct_iff_forall_succProbability_decryptionErrorGame_zero`,
  `Cslib.Crypto.IBE.succWithin_decryptionErrorGame_of_correct`: exact characterization of
  `IBE.Correct` via `IBE.decryptionErrorGame` and `0`-error family `Game.SuccWithin` bound.
* `Cslib.Crypto.Encryption.SelectiveIBEAdversaryOf.isQueryBounded_toAdaptive_choose`: pointwise
  zero-overhead key-oracle query preservation over supported target states (for arbitrary
  input-length-dependent budgets).
* `Cslib.Crypto.Encryption.isPPT_idRevealPrivateAdv`,
  `Cslib.Crypto.Encryption.advantage_idRevealPrivateAdv`,
  `Cslib.Crypto.Encryption.not_ibePrivateOn_idReveal`: exact `= 1` advantage and frequent-`n`
  certified PPT refutation of `IBEPrivateOn`.
* `Cslib.Crypto.Encryption.isPPT_plaintextRevealSelectiveAdv`,
  `Cslib.Crypto.Encryption.advantage_plaintextRevealSelectiveAdv`,
  `Cslib.Crypto.Encryption.not_ibeSelectiveOn_plaintextReveal`: exact `= 1` advantage and
  frequent-`n` certified PPT refutation of `IBESelectiveOn` (and hence `IBESemanticOn` /
  `IBEPrivateOn`).
* `Cslib.Crypto.Encryption.isPPT_keyQuerySemanticAdv`,
  `Cslib.Crypto.Encryption.advantage_privateIBEGameOn_challengeKeyQuery_zero`,
  `Cslib.Crypto.Encryption.advantage_privateIBEGameOn_aliasKeyQuery_eq_one`,
  `Cslib.Crypto.Encryption.not_ibeSemanticOn_aliasKey`: log-guard `0`-advantage self-query theorem,
  exact `= 1` alias-key advantage, and frequent-`n` certified PPT refutation of `IBESemanticOn`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.6.1–15.6.2 (Definition 15.8, p. 644; Attack Games
  15.5–15.7 and Definitions 15.9–15.11, pp. 645–647): background for the typed `IBE` record and
  word-level security games formalized in `IdentityBased.lean`.
-/

public section

namespace Cslib.Crypto

open Filter Probability
open scoped NNReal

namespace IBE

/-- Concrete single-run decryption-error game for a typed `IBE` scheme: after honest setup, the
selector receives the master public key `mpk`, samples `(id, m)`, and wins iff honest key
generation and encryption yield a decryption mismatch. -/
@[expose] noncomputable def decryptionErrorGame {MPK MSK ID SK M C : Type} [DecidableEq M]
    (E : IBE MPK MSK ID SK M C) (A : MPK → ProbComp (ID × M)) : Game :=
  ProbComp.eval do
    let keys ← E.setup
    let p ← A keys.1
    let sk ← E.keyGen keys.2 p.1
    let ct ← E.encrypt keys.1 p.1 p.2
    return decide (E.decrypt sk ct ≠ some p.2)

/-- Under `E.Correct`, `decryptionErrorGame` succeeds with probability `0` for every selector `A`.
-/
private theorem succProbability_decryptionErrorGame_zero_of_correct {MPK MSK ID SK M C : Type}
    [DecidableEq M] {E : IBE MPK MSK ID SK M C} (hcorr : E.Correct)
    (A : MPK → ProbComp (ID × M)) :
    Game.succProbability (E.decryptionErrorGame A) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [decryptionErrorGame] with ⟨keys, hkeys, p, _, sk, hsk, ct, hct, rfl⟩
  simp [hcorr keys hkeys p.1 p.2 sk hsk ct hct]

/-- Exact game characterization of `IBE.Correct`: a typed `IBE` scheme is correct iff every
`mpk`-aware selector achieves `0` success probability in `decryptionErrorGame`. -/
theorem correct_iff_forall_succProbability_decryptionErrorGame_zero {MPK MSK ID SK M C : Type}
    [DecidableEq M] (E : IBE MPK MSK ID SK M C) :
    E.Correct ↔ ∀ A : MPK → ProbComp (ID × M), Game.succProbability (E.decryptionErrorGame A) = 0 :=
  ⟨fun h A => succProbability_decryptionErrorGame_zero_of_correct h A, fun h => by
    intro keys hkeys id m sk hsk ct hct
    by_contra hne
    have hmem : true ∈ (E.decryptionErrorGame (fun _ => pure (id, m))).support := by
      unfold decryptionErrorGame
      simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      exact ⟨keys, hkeys, sk, hsk, ct, hct, by simp [hne]⟩
    exact hmem ((Game.succProbability_eq_iff_apply_true_eq.mp (h _)).trans ENNReal.coe_zero)⟩

/-- Typed `IBE` family correctness expressed as an unconditional `0`-error `Game.SuccWithin` bound
over arbitrary resource classes `{Within}` and `mpk`-aware selectors. -/
theorem succWithin_decryptionErrorGame_of_correct {MPK MSK ID SK M C : Type} {Resource : Type*}
    [DecidableEq M] {E : ℕ → IBE MPK MSK ID SK M C} (hcorr : ∀ n, (E n).Correct)
    (Within : ℕ → Resource → (ℕ → MPK → ProbComp (ID × M)) → Prop) :
    Game.SuccWithin (fun A n => (E n).decryptionErrorGame (A n)) Within (fun _ _ => 0) :=
  fun n _ A _ => (succProbability_decryptionErrorGame_zero_of_correct (hcorr n) (A n)).le

end IBE

namespace Encryption

open Turing.MultiTapeTM

/-! ### Pointwise key-oracle query preservation across IBE embeddings -/

/-- `IBEAdversaryOf.toPrivate` preserves stage-1 key-oracle query bounds at every `(n, mpk, q)`
(including input-length-dependent query budgets `q`). -/
theorem IBEAdversaryOf.isQueryBounded_toPrivate_choose_iff {Msg : Type} (A : IBEAdversaryOf Msg)
    {n q : ℕ} {mpk : List Bool} :
    (A.toPrivate.choose n mpk).IsQueryBounded q ↔ (A.choose n mpk).IsQueryBounded q :=
  OracleComp.isCostBounded_map_iff _ _ _

/-- `SelectiveIBEAdversaryOf.toAdaptive` preserves stage-1 key-oracle query bounds pointwise at
every `(n, mpk, q)` over supported target outputs because sampling `A.target n` makes `0`
key-oracle queries. -/
theorem SelectiveIBEAdversaryOf.isQueryBounded_toAdaptive_choose {Msg : Type}
    (A : SelectiveIBEAdversaryOf Msg) {n q : ℕ} {mpk : List Bool}
    (h : ∀ t ∈ (ProbComp.eval (A.target n)).support, (A.choose n t.2 mpk).IsQueryBounded q) :
    (A.toAdaptive.choose n mpk).IsQueryBounded q := by
  simpa only [SelectiveIBEAdversaryOf.toAdaptive, Nat.zero_add] using
    (ProbOracleComp.IsQueryBounded.sample (A.target n)).bind_on_support fun t ht => by
      rw [ProbOracleComp.support_sample] at ht
      simpa only [bind_pure_comp, ProbOracleComp.IsQueryBounded,
        OracleComp.isCostBounded_map_iff] using h t ht

/-! ### Certified strict-PPT and query-bounded IBE attacks -/

/-- Zero-query `n`-dependent private-IBE adversary (Attack Game 15.6) saving `mpk` in its state and
deciding between `(id₀ n, m₀ n)` and `(id₁ n, m₁ n)` via `pred n mpk ct`. -/
@[expose] def idRevealPrivateAdv {Msg : Type} (id₀ id₁ : ℕ → List Bool) (m₀ m₁ : ℕ → Msg)
    (pred : ℕ → List Bool → List Bool → Bool) : PrivateIBEAdversaryOf Msg where
  choose n mpk := pure (((id₀ n, m₀ n), (id₁ n, m₁ n)), mpk)
  guess n mpk ct := pure (pred n mpk ct)

/-- `idRevealPrivateAdv` is uniform strict oracle PPT whenever `id₀`, `id₁`, `m₀`, `m₁`, and `pred`
are `ComputableInPolyTime`. -/
theorem isPPT_idRevealPrivateAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    {id₀ id₁ : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {pred : ℕ → List Bool → List Bool → Bool}
    (hid₀ : ComputableInPolyTime id₀ encUnary encBits)
    (hid₁ : ComputableInPolyTime id₁ encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool) :
    (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred).IsPPT encMsg where
  choose := by
    have hchoose : ComputableInPolyTime
        (fun x : ℕ × List Bool => (((id₀ x.1, m₀ x.1), (id₁ x.1, m₁ x.1)), x.2))
        (encProd encUnary encBits) (encIBEPairChoice encMsg) := by fun_prop
    exact hchoose.isOraclePPTOn
  guess := hpred.isOraclePPTOn

/-- When `pred n mpk ct` separates ciphertexts of `(id₀ n, m₀ n)` from `(id₁ n, m₁ n)` on setup's
support, `idRevealPrivateAdv` achieves exact advantage `1` in Attack Game 15.6. -/
theorem advantage_idRevealPrivateAdv {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (id₀ id₁ : ℕ → List Bool) (m₀ m₁ : ℕ → Msg)
    (pred : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (id₀ n, m₀ n) (id₁ n, m₁ n) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (id₀ n) (m₀ n))).support,
        pred n keys.1 ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (id₁ n) (m₁ n))).support,
        pred n keys.1 ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) false n))
      (ProbComp.eval (privateIBEGameOn valid E (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred) true n)) =
      1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb [privateIBEGameOn, idRevealPrivateAdv, OracleComp.interpret_pure,
      StateT.run_pure] with ⟨keys, hkeys, hrest⟩
    supp_cases hrest [hvalid keys hkeys] with ⟨ct, hct, rfl⟩
    simp [h0 keys hkeys ct hct]
  · supp_cases hb [privateIBEGameOn, idRevealPrivateAdv, OracleComp.interpret_pure,
      StateT.run_pure] with ⟨keys, hkeys, hrest⟩
    supp_cases hrest [hvalid keys hkeys] with ⟨ct, hct, rfl⟩
    simp [h1 keys hkeys ct hct]

/-- Asymptotic refutation of `IBEPrivateOn` whenever `pred` separates `(id₀ n, m₀ n)` from
`(id₁ n, m₁ n)` at infinitely many security parameters `n`. -/
theorem not_ibePrivateOn_idReveal {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {id₀ id₁ : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {pred : ℕ → List Bool → List Bool → Bool}
    (hid₀ : ComputableInPolyTime id₀ encUnary encBits)
    (hid₁ : ComputableInPolyTime id₁ encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool)
    (hfreq : ∃ᶠ n in atTop,
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        valid n keys.1 (id₀ n, m₀ n) (id₁ n, m₁ n) = true) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (id₀ n) (m₀ n))).support,
          pred n keys.1 ct = false) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (id₁ n) (m₁ n))).support,
          pred n keys.1 ct = true)) :
    ¬ IBEPrivateOn valid encMsg E := fun hpriv =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hv, h0, h1⟩ =>
      (advantage_idRevealPrivateAdv valid E id₀ id₁ m₀ m₁ pred n hv h0 h1).symm.le)
    (hpriv (idRevealPrivateAdv id₀ id₁ m₀ m₁ pred)
      (isPPT_idRevealPrivateAdv encMsg hid₀ hid₁ hm₀ hm₁ hpred))

/-- Zero-query `n`-dependent selective-IBE adversary (Attack Game 15.7) committing to `targetId n`,
saving `mpk`, and deciding between `m₀ n` and `m₁ n` via `pred n mpk ct`. -/
@[expose] def plaintextRevealSelectiveAdv {Msg : Type} (targetId : ℕ → List Bool)
    (m₀ m₁ : ℕ → Msg) (pred : ℕ → List Bool → List Bool → Bool) :
    SelectiveIBEAdversaryOf Msg where
  target n := pure (targetId n, [])
  choose n _ mpk := pure { msg₀ := m₀ n, msg₁ := m₁ n, state := mpk }
  guess n mpk ct := pure (pred n mpk ct)

/-- `plaintextRevealSelectiveAdv` is uniform strict (oracle) PPT whenever `targetId`, `m₀`, `m₁`,
and `pred` are `ComputableInPolyTime`. -/
theorem isPPT_plaintextRevealSelectiveAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    {targetId : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {pred : ℕ → List Bool → List Bool → Bool}
    (htargetId : ComputableInPolyTime targetId encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool) :
    (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).IsPPT encMsg where
  target := by
    have htarget : ComputableInPolyTime (fun n : ℕ => (targetId n, ([] : List Bool)))
        encUnary (encProd encBits encBits) := by fun_prop
    exact htarget.isPPTOn
  choose := by
    have hchoose : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool =>
          ({ msg₀ := m₀ x.1, msg₁ := m₁ x.1, state := x.2.2 } : ChoiceOut Msg))
        (encProd encUnary (encProd encBits encBits)) (encChoiceOut encMsg) := by fun_prop
    exact hchoose.isOraclePPTOn
  guess := hpred.isOraclePPTOn

/-- When `pred n mpk ct` separates ciphertexts of `m₀ n` from `m₁ n` under `targetId n`,
`plaintextRevealSelectiveAdv` achieves exact advantage `1` in Attack Game 15.7. -/
theorem advantage_plaintextRevealSelectiveAdv {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId : ℕ → List Bool) (m₀ m₁ : ℕ → Msg)
    (pred : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId n, m₀ n) (targetId n, m₁ n) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₀ n))).support,
        pred n keys.1 ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₁ n))).support,
        pred n keys.1 ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate true n)) = 1 := by
  have heq : ∀ bit : Bool,
      ProbComp.eval (privateIBEGameOn valid E
        (plaintextRevealSelectiveAdv targetId m₀ m₁ pred).toAdaptive.toPrivate bit n) =
        ProbComp.eval (privateIBEGameOn valid E
          (idRevealPrivateAdv targetId targetId m₀ m₁ pred) bit n) := fun bit => by
    rw [eval_privateIBEGameOn_toAdaptive]
    simp [privateIBEGameOn, plaintextRevealSelectiveAdv, idRevealPrivateAdv]
  rw [heq false, heq true]
  exact advantage_idRevealPrivateAdv valid E targetId targetId m₀ m₁ pred n hvalid h0 h1

/-- Asymptotic refutation of `IBESelectiveOn` (and hence `IBESemanticOn` and `IBEPrivateOn` via
`IBESemanticOn.ibeSelectiveOn` and `IBEPrivateOn.ibeSemanticOn`) whenever `pred` separates
ciphertexts of `m₀ n` from `m₁ n` under `targetId n` at infinitely many `n`. -/
theorem not_ibeSelectiveOn_plaintextReveal {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {targetId : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {pred : ℕ → List Bool → List Bool → Bool}
    (htargetId : ComputableInPolyTime targetId encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool)
    (hfreq : ∃ᶠ n in atTop,
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        valid n keys.1 (targetId n, m₀ n) (targetId n, m₁ n) = true) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₀ n))).support,
          pred n keys.1 ct = false) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₁ n))).support,
          pred n keys.1 ct = true)) :
    ¬ IBESelectiveOn valid encMsg E := fun hsel =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hv, h0, h1⟩ =>
      (advantage_plaintextRevealSelectiveAdv valid E targetId m₀ m₁ pred n hv h0 h1).symm.le)
    (hsel (plaintextRevealSelectiveAdv targetId m₀ m₁ pred)
      (isPPT_plaintextRevealSelectiveAdv encMsg htargetId hm₀ hm₁ hpred))

/-- Generic `(1, 0)`-query `n`-dependent semantic-IBE adversary (Attack Game 15.5) that queries
the key oracle on `queryId n`, stores the prefix of length `keyLen n`, submits
`(targetId n, m₀ n, m₁ n)`, and runs `pred n sk ct`. -/
@[expose] def keyQuerySemanticAdv {Msg : Type} (targetId queryId : ℕ → List Bool)
    (m₀ m₁ : ℕ → Msg) (keyLen : ℕ → ℕ) (pred : ℕ → List Bool → List Bool → Bool) :
    IBEAdversaryOf Msg where
  choose n _ := do
    let sk ← List.take (keyLen n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), queryId n)
    return ((targetId n, m₀ n, m₁ n), sk)
  guess n sk ct := pure (pred n sk ct)

/-- `keyQuerySemanticAdv` makes at most `1` key-oracle query in stage 1 and `0` in stage 2. -/
theorem isQueryBounded_keyQuerySemanticAdv {Msg : Type} (targetId queryId : ℕ → List Bool)
    (m₀ m₁ : ℕ → Msg) (keyLen : ℕ → ℕ) (pred : ℕ → List Bool → List Bool → Bool)
    (n : ℕ) (mpk state ct : List Bool) :
    ((keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).choose n mpk).IsQueryBounded 1 ∧
      ((keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).guess n state ct).IsQueryBounded
        0 := by
  refine ⟨?_, OracleComp.IsCostBounded.pure _ 0⟩
  simpa only [keyQuerySemanticAdv, bind_map_left] using
    ProbOracleComp.IsQueryBounded.query_bind_pure ((), queryId n)
      fun (sk : List Bool) => ((targetId n, m₀ n, m₁ n), sk.take (keyLen n))

/-- `keyQuerySemanticAdv` is uniform strict oracle PPT whenever `targetId`, `queryId`, `m₀`, `m₁`,
`keyLen`, and `pred` are `ComputableInPolyTime`. -/
theorem isPPT_keyQuerySemanticAdv {Msg : Type} (encMsg : Msg ↪ List Bool)
    {targetId queryId : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {keyLen : ℕ → ℕ}
    {pred : ℕ → List Bool → List Bool → Bool}
    (htargetId : ComputableInPolyTime targetId encUnary encBits)
    (hqueryId : ComputableInPolyTime queryId encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool) :
    (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).IsPPT encMsg where
  choose := by
    have hq := IsOraclePPTOn.query_take (Operation := Unit) (input := encProd encUnary encBits) ()
      (hqueryId.comp (by fun_prop : ComputableInPolyTime
        (fun x : ℕ × List Bool => x.1) (encProd encUnary encBits) encUnary))
      (hkeyLen.comp (by fun_prop : ComputableInPolyTime
        (fun x : ℕ × List Bool => x.1) (encProd encUnary encBits) encUnary))
    have hpost : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => ((targetId p.1.1, m₀ p.1.1, m₁ p.1.1), p.2))
        (encProd (encProd encUnary encBits) encBits) (encIBEChoice encMsg) := by fun_prop
    exact (hq.bind_with hpost.isOraclePPTOn).isOraclePPT
  guess := hpred.isOraclePPTOn

/-- Helper evaluating a single `ibeKeyOracle` mapped-and-bound query from the empty log. -/
private theorem eval_keyQuery_choose_run {Msg : Type} (E : WordIBE Msg) (n : ℕ) (msk : List Bool)
    (targetId queryId : ℕ → List Bool) (m₀ m₁ : ℕ → Msg) (keyLen : ℕ → ℕ)
    (pred : ℕ → List Bool → List Bool → Bool) (mpk : List Bool) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ibeKeyOracle E n msk))
      ((keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate.choose n mpk)).run []) =
      (ProbComp.eval ((E n).keyGen msk (queryId n))).bind fun sk =>
        PMF.pure ((((targetId n, m₀ n), (targetId n, m₁ n)), List.take (keyLen n) sk),
          [queryId n]) := by
  simp only [IBEAdversaryOf.toPrivate, keyQuerySemanticAdv, ProbOracleComp.query,
    OracleComp.interpret_map, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.interpret_pure, run_ibeKeyOracle, StateT.run_map, StateT.run_bind, StateT.run_pure,
    pmf_norm]

/-- In `privateIBEGameOn`, querying `queryId n = targetId n` is voided by the key-oracle log guard
and yields exact `0` advantage. -/
theorem advantage_privateIBEGameOn_challengeKeyQuery_zero {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId queryId : ℕ → List Bool) (m₀ m₁ : ℕ → Msg)
    (keyLen : ℕ → ℕ) (pred : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (heqId : queryId n = targetId n) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate true n)) = 0 := by
  have hzero (bit : Bool) : Game.succProbability (ProbComp.eval (privateIBEGameOn valid E
      (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate bit n)) = 0 := by
    refine Game.succProbability_eq_zero_of_support fun b hb => ?_
    supp_cases hb [privateIBEGameOn, eval_keyQuery_choose_run] with
      ⟨_, _, _, ⟨_, _, rfl⟩, hrest⟩
    supp_cases hrest [apply_ite ProbComp.eval, IBEAdversaryOf.toPrivate, keyQuerySemanticAdv,
      OracleComp.interpret_pure, StateT.run_pure] with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · simp [heqId]
    · rfl
  simp [Game.advantage, hzero false, hzero true]

/-- In `privateIBEGameOn`, if a distinct word `queryId n ≠ targetId n` returns a key enabling
`pred n (List.take (keyLen n) sk) ct` to distinguish `m₀ n` from `m₁ n` under `targetId n` (for
instance, a non-canonical identity alias), `keyQuerySemanticAdv` achieves exact advantage `1`. -/
theorem advantage_privateIBEGameOn_aliasKeyQuery_eq_one {Msg : Type}
    (valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool)
    (E : WordIBE Msg) (targetId queryId : ℕ → List Bool) (m₀ m₁ : ℕ → Msg)
    (keyLen : ℕ → ℕ) (pred : ℕ → List Bool → List Bool → Bool) (n : ℕ)
    (hne : queryId n ≠ targetId n)
    (hvalid : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      valid n keys.1 (targetId n, m₀ n) (targetId n, m₁ n) = true)
    (h0 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 (queryId n))).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₀ n))).support,
        pred n (List.take (keyLen n) sk) ct = false)
    (h1 : ∀ keys ∈ (ProbComp.eval (E n).setup).support,
      ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 (queryId n))).support,
      ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₁ n))).support,
        pred n (List.take (keyLen n) sk) ct = true) :
    Game.advantage
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate false n))
      (ProbComp.eval (privateIBEGameOn valid E
        (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate true n)) = 1 := by
  suffices h : ∀ bit : Bool, ∀ b ∈ (ProbComp.eval (privateIBEGameOn valid E
      (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred).toPrivate bit n)).support,
      b = bit from
    Game.advantage_eq_one_of_support Bool.false_ne_true (h false) (h true)
  intro bit b hb
  supp_cases hb [privateIBEGameOn, eval_keyQuery_choose_run] with
    ⟨keys, hkeys, _, ⟨sk, hsk, rfl⟩, hrest⟩
  supp_cases hrest [hvalid keys hkeys, IBEAdversaryOf.toPrivate, keyQuerySemanticAdv,
    OracleComp.interpret_pure, StateT.run_pure] with ⟨ct, hct, rfl⟩
  cases bit
  · simp [hne.symm, h0 keys hkeys sk hsk ct hct]
  · simp [hne.symm, h1 keys hkeys sk hsk ct hct]

/-- Asymptotic refutation of `IBESemanticOn` (and hence `IBEPrivateOn`) whenever an alias word
`queryId n ≠ targetId n` yields a key distinguishing `m₀ n` from `m₁ n` at infinitely many `n`. -/
theorem not_ibeSemanticOn_aliasKey {Msg : Type}
    {valid : ℕ → List Bool → List Bool × Msg → List Bool × Msg → Bool}
    {encMsg : Msg ↪ List Bool} {E : WordIBE Msg}
    {targetId queryId : ℕ → List Bool} {m₀ m₁ : ℕ → Msg} {keyLen : ℕ → ℕ}
    {pred : ℕ → List Bool → List Bool → Bool}
    (htargetId : ComputableInPolyTime targetId encUnary encBits)
    (hqueryId : ComputableInPolyTime queryId encUnary encBits)
    (hm₀ : ComputableInPolyTime m₀ encUnary encMsg)
    (hm₁ : ComputableInPolyTime m₁ encUnary encMsg)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => pred x.1 x.2.1 x.2.2)
      encGuessInput encBool)
    (hfreq : ∃ᶠ n in atTop,
      queryId n ≠ targetId n ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        valid n keys.1 (targetId n, m₀ n) (targetId n, m₁ n) = true) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 (queryId n))).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₀ n))).support,
          pred n (List.take (keyLen n) sk) ct = false) ∧
      (∀ keys ∈ (ProbComp.eval (E n).setup).support,
        ∀ sk ∈ (ProbComp.eval ((E n).keyGen keys.2 (queryId n))).support,
        ∀ ct ∈ (ProbComp.eval ((E n).encrypt keys.1 (targetId n) (m₁ n))).support,
          pred n (List.take (keyLen n) sk) ct = true)) :
    ¬ IBESemanticOn valid encMsg E := fun hsem =>
  not_negligible_of_frequently_ge one_ne_zero
    (hfreq.mono fun n ⟨hne, hv, h0, h1⟩ =>
      (advantage_privateIBEGameOn_aliasKeyQuery_eq_one valid E targetId queryId m₀ m₁ keyLen
        pred n hne hv h0 h1).symm.le)
    (hsem (keyQuerySemanticAdv targetId queryId m₀ m₁ keyLen pred)
      (isPPT_keyQuerySemanticAdv encMsg htargetId hqueryId hm₀ hm₁ hkeyLen hpred))

end Encryption

end Cslib.Crypto
