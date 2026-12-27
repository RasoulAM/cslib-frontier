/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Joux One-Round Tripartite Diffie–Hellman Key Exchange

Formalization of Joux's one-round three-party Diffie–Hellman key-exchange protocol over a
`PairingGroupFamily` (`Cslib.Crypto.PairingGroupFamily`, [BonehShoup2023], Section 15.4,
Definition 15.2 and equation (15.7), p. 625; background attribution to Joux, ANTS 2000 / *J.
Cryptology* 2004, without claimed primary-source locators). Groups are written additively as
`ZMod q`-modules with bilinear pairing `P.pair d : G₀ d → G₁ d → GT d`.

To match `PairingGroupFamily.DBDHInput` ([BonehShoup2023], Attack Game 15.8, p. 649), whether
`P` is asymmetric or symmetric (where `u₀ = u₁ = α • g₀`):

* Alice draws a nonzero exponent `α ∈ (ZMod q)ˣ`, publishes `(u₀, u₁) = (α • g₀, α • g₁)`, and
  runs `aliceDeriveKey` (verifying `α ≠ 0`, `v₀ ≠ 0`, `w₁ ≠ 0` before returning
  `some (α • P.pair d v₀ w₁)`);
* Bob draws a nonzero exponent `β ∈ (ZMod q)ˣ`, publishes `v₀ = β • g₀`, and runs `bobDeriveKey`
  (verifying `β ≠ 0`, `w₁ ≠ 0`, and `ValidAlicePair` (`u₀ ≠ 0`, `u₁ ≠ 0`, and cross-group
  consistency `e(u₀, g₁) = e(g₀, u₁)`) before returning `some (β • P.pair d u₀ w₁)`);
* Carol draws a nonzero exponent `γ ∈ (ZMod q)ˣ`, publishes `w₁ = γ • g₁`, and runs
  `carolDeriveKey` (verifying `γ ≠ 0`, `v₀ ≠ 0`, and `ValidAlicePair` before returning
  `some (γ • P.pair d v₀ u₁)`).

Every honest execution yields a valid transcript and the shared non-identity target-group element
`some ((α * β * γ) • g_T)` for all three parties, while malformed identity shares or inconsistent
Alice pairs `(u₀, u₁)` with `e(u₀, g₁) ≠ e(g₀, u₁)` cause Bob and Carol to abort identically with
`none` (`bobDeriveKey_eq_carolDeriveKey`). Projecting `(aliceKey, bobKey)` connects directly to
`Cslib.Crypto.KeyExchange`, while `jouxExecutionProb_three_way_correct` (fair-coin three-party
key agreement) and `map_carolView_jouxExecution` / `map_carolView_jouxExecutionProb` verify that
Carol matches Alice and Bob.

## Main definitions

* `Cslib.Crypto.Protocols.TripartiteDH.JouxTranscript`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxTranscript`: the four-element broadcast transcript
  `(d, u₀, u₁, v₀, w₁)` matching `PairingGroupFamily.DBDHInput`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxKey`: optional validated target-group keys
  `Option (P.GT.Carrier d)` encoded via `encSilentOption`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxOutcome`,
  `Cslib.Crypto.Protocols.TripartiteDH.encJouxOutcome`: three-party execution outcomes.
* `Cslib.Crypto.Protocols.TripartiteDH.ValidAlicePair`,
  `Cslib.Crypto.Protocols.TripartiteDH.JouxTranscript.IsValid`,
  `Cslib.Crypto.Protocols.TripartiteDH.aliceDeriveKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.bobDeriveKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.carolDeriveKey`: non-identity and cross-group share
  validation predicates and validated party key derivations.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchange`: ideal nonzero-exponent tripartite DH
  execution and `KeyExchange` wrapper.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecutionProb`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb`: fair-coin tripartite DH execution
  using `PrimeOrderGroupFamily.sampleNonzeroExp` and its `KeyExchange` wrapper.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxIdealKey`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxEavToDBDH`: uniform nonzero target-group ideal key law
  and reduction from `KeyExchange.Eavesdropper` to `PairingGroupFamily.DBDHDistinguisher`.
* `Cslib.Crypto.Protocols.TripartiteDH.JouxMitmOutcome`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxMitmExecution`: active man-in-the-middle attack
  against unauthenticated tripartite DH with valid nonzero shares.

## Main results

* `Cslib.Crypto.Protocols.TripartiteDH.validAlicePair_iff_exists_unit`,
  `Cslib.Crypto.Protocols.TripartiteDH.computableInPolyTime_validAlicePair`,
  `Cslib.Crypto.Protocols.TripartiteDH.aliceDeriveKey_ne_some_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.bobDeriveKey_ne_some_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.carolDeriveKey_ne_some_zero`,
  `Cslib.Crypto.Protocols.TripartiteDH.bobDeriveKey_eq_carolDeriveKey`: cross-group share
  consistency characterization, polynomial-time checkability, rejection of zero keys, and exact
  Bob-Carol agreement even under arbitrary (possibly asymmetric) Alice shares.
* `Cslib.Crypto.Protocols.TripartiteDH.jouxExecution_support_valid`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxExecutionProb_support_valid`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxExecution_three_way_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxExecutionProb_three_way_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchange_correct`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb_correct`: every honest execution has a
  valid transcript and yields the exact same non-identity `some ((α * β * γ) • g_T)` key for all
  three parties.
* `Cslib.Crypto.Protocols.TripartiteDH.isPPTOn_jouxExecutionProb`: honest fair-coin execution is
  uniform strict polynomial-time.
* `Cslib.Crypto.Protocols.TripartiteDH.advantage_eavGame_jouxKeyExchangeProb_le`,
  `Cslib.Crypto.Protocols.TripartiteDH.jouxKeyExchangeProb_eavSecure`: explicit `6 / 2 ^ n`
  sampling-loss and `7 * E[1 / q]` nonzero-restriction bound and passive eavesdropper security
  (`KeyExchange.EavSecureForTarget`) against `jouxIdealKey` under `PairingGroupFamily.DecisionBDH`
  ([BonehShoup2023], Section 15.6.3.2, Attack Game 15.8 and Definition 15.12, pp. 649–650).
* `Cslib.Crypto.Protocols.TripartiteDH.jouxMitmExecution_keys`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_aliceView_jouxMitmExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_bobView_jouxMitmExecution`,
  `Cslib.Crypto.Protocols.TripartiteDH.map_carolView_jouxMitmExecution`: an active adversary with
  valid nonzero shares learns both session keys while every party's marginal view matches an
  honest execution.

## Scope

Security is established against passive eavesdroppers (`KeyExchange.EavSecureForTarget`) under
`PairingGroupFamily.DecisionBDH` (valid for both asymmetric and symmetric pairing families that
satisfy `DecisionBDH`; in a symmetric pairing `P.G₁ = P.G₀.self`, Alice's shares satisfy
`u₀ = u₁` and source-group DDH breaks via `PairingGroupFamily.not_ddh_of_symmetric` without
refuting `DecisionBDH`) with validated nonzero target-group keys (`jouxIdealKey`) rather than
KDF-derived bit strings (`KeyExchange.EavSecureBits`). Restricting `α, β, γ, δ` to `(ZMod q)ˣ`
(excluding `0`) and requiring non-identity shares with `e(u₀, g₁) = e(g₀, u₁)` is a
library-hardening choice relative to `DecisionBDH`'s `ZMod q` sampling; at `q = 2`, `(ZMod 2)ˣ`
is a singleton `{1}`, while `DecisionBDH` rules out non-negligible `q = 2` mass via
`DecisionBDH.negligible_expected_inv_order`. Fair-coin execution incurs statistical error
`≤ 3 / 2 ^ n` per execution (`#5293`). Unauthenticated tripartite DH does not resist active
man-in-the-middle attacks (`jouxMitmExecution`); deriving uniform bit-string keys and
authenticated tripartite key exchange are tracked in `#640` and `#5739`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (Definition 15.2 and equation (15.7), p. 625) and
  Section 15.6.3.2 (Attack Game 15.8 and Definition 15.12, pp. 649–650).
-/

public section

namespace Cslib.Crypto.Protocols.TripartiteDH

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.KeyExchange (Eavesdropper View realView idealView)
open scoped ENNReal NNReal Cslib.Probability.PMF
open scoped Cslib.Crypto.KeyExchange Cslib.Crypto.PairingGroupFamily
open scoped Cslib.Crypto.PrimeOrderGroupFamily

variable (P : PairingGroupFamily)

/-! ### Transcript, keys, and outcomes -/

/-- A one-round Joux tripartite Diffie–Hellman transcript over `P`: public group parameters `d`,
Alice's pair `(u₀, u₁)`, Bob's `v₀`, and Carol's `w₁`. -/
structure JouxTranscript where
  /-- Public pairing-group parameters chosen by Alice. -/
  groupParameters : P.G₀.Desc
  /-- Alice's first-group share `u₀ ∈ G₀` (honestly `α • g₀`). -/
  aliceZero : P.G₀.Carrier groupParameters
  /-- Alice's second-group share `u₁ ∈ G₁` (honestly `α • g₁`). -/
  aliceOne : P.G₁.Carrier groupParameters
  /-- Bob's first-group share `v₀ ∈ G₀` (honestly `β • g₀`). -/
  bobZero : P.G₀.Carrier groupParameters
  /-- Carol's second-group share `w₁ ∈ G₁` (honestly `γ • g₁`). -/
  carolOne : P.G₁.Carrier groupParameters

/-- The encoding of a Joux transcript: `d` and the four group shares, each framed except the last.
-/
enc_structure encJouxTranscript (P : PairingGroupFamily) : JouxTranscript P where
  groupParameters : P.G₀.encDesc,
  aliceZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  aliceOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  bobZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  carolOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters)

/-- Optional validated session key of Joux tripartite DH in the target group `P.GT.Carrier d`
(`none` on share validation abort). -/
abbrev JouxKey (transcript : JouxTranscript P) : Type :=
  Option (P.GT.Carrier transcript.groupParameters)

/-- Encoding of `JouxKey P transcript` via `encSilentOption` over `P.GT.encode`
(`none ↦ []`, `some k ↦ true :: P.GT.encode transcript.groupParameters k`). -/
@[expose] def encJouxKey (transcript : JouxTranscript P) : JouxKey P transcript ↪ List Bool :=
  encSilentOption ⟨P.GT.encode transcript.groupParameters, P.GT.encode_injective _⟩

/-- Unfold `encJouxKey` to `encSilentOption` over `P.GT.encode`. -/
@[simp] theorem encJouxKey_apply (transcript : JouxTranscript P) (key : JouxKey P transcript) :
    encJouxKey P transcript key =
      encSilentOption ⟨P.GT.encode transcript.groupParameters, P.GT.encode_injective _⟩ key :=
  rfl

variable {P} in
/-- Encoding `some k` as a `JouxKey` is computable in polynomial time from the encoded element. -/
@[fun_prop] theorem computableInPolyTime_encJouxKey_some {α : Type} {enc : α ↪ List Bool}
    {t : α → JouxTranscript P} {key : (a : α) → P.GT.Carrier (t a).groupParameters}
    (h : ComputableInPolyTime (fun a => P.GT.encode (t a).groupParameters (key a)) enc encBits) :
    ComputableInPolyTime (fun a => encJouxKey P (t a) (some (key a))) enc encBits :=
  (by realize_ppt : ComputableInPolyTime
    (fun a => ([true] : List Bool) ++ P.GT.encode (t a).groupParameters (key a))
    enc encBits).of_enc_eq fun _ => rfl

/-- The three-party outcome of one execution of Joux tripartite DH. -/
structure JouxOutcome (P : PairingGroupFamily) where
  /-- Public four-element transcript seen by an eavesdropper. -/
  transcript : JouxTranscript P
  /-- Validated key output by Alice (`aliceDeriveKey`). -/
  aliceKey : JouxKey P transcript
  /-- Validated key output by Bob (`bobDeriveKey`). -/
  bobKey : JouxKey P transcript
  /-- Validated key output by Carol (`carolDeriveKey`). -/
  carolKey : JouxKey P transcript

/-- The encoding of a three-party Joux outcome. -/
enc_structure encJouxOutcome (P : PairingGroupFamily) : JouxOutcome P where
  transcript : (encJouxTranscript P),
  aliceKey : (encJouxKey P transcript) using ((encJouxKey P transcript).injective),
  bobKey : (encJouxKey P transcript) using ((encJouxKey P transcript).injective),
  carolKey : (encJouxKey P transcript) using ((encJouxKey P transcript).injective)

/-- Project a three-party outcome to a two-party `KeyExchange.Outcome` carrying
`(aliceKey, bobKey)` for the `KeyExchange` interface. Three-party agreement including Carol is
established by `jouxExecution_three_way_correct`, `jouxExecutionProb_three_way_correct`, and
`bobDeriveKey_eq_carolDeriveKey`. -/
@[expose] def JouxOutcome.toKeyExchangeOutcome {P : PairingGroupFamily}
    (outcome : JouxOutcome P) : KeyExchange.Outcome (JouxTranscript P) (JouxKey P) where
  transcript := outcome.transcript
  aliceKey := outcome.aliceKey
  bobKey := outcome.bobKey

/-! ### Share validation and party key derivation -/

/-- Alice's broadcast pair `(u₀, u₁) ∈ G₀ × G₁` is valid when both shares are non-identity and
satisfy the cross-group pairing consistency check `e(u₀, g₁) = e(g₀, u₁)`. -/
@[expose] def ValidAlicePair (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) :
    Prop :=
  u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ P.pair d u₀ (P.G₁.generator d) = P.pair d (P.G₀.generator d) u₁

/-- Decidability of `ValidAlicePair` from decidable group equality. -/
instance instDecidableValidAlicePair (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d)
    (u₁ : P.G₁.Carrier d) : Decidable (ValidAlicePair P d u₀ u₁) :=
  inferInstanceAs (Decidable (u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
    P.pair d u₀ (P.G₁.generator d) = P.pair d (P.G₀.generator d) u₁))

/-- A Joux transcript `(d, u₀, u₁, v₀, w₁)` is valid when Alice's pair `(u₀, u₁)` satisfies
`ValidAlicePair` and both peer shares `v₀` and `w₁` are non-identity. -/
@[expose] def JouxTranscript.IsValid {P : PairingGroupFamily} (t : JouxTranscript P) : Prop :=
  ValidAlicePair P t.groupParameters t.aliceZero t.aliceOne ∧
    t.bobZero ≠ 0 ∧ t.carolOne ≠ 0

/-- Decidability of `JouxTranscript.IsValid`. -/
instance JouxTranscript.instDecidableIsValid {P : PairingGroupFamily} (t : JouxTranscript P) :
    Decidable t.IsValid :=
  inferInstanceAs (Decidable (ValidAlicePair P t.groupParameters t.aliceZero t.aliceOne ∧
    t.bobZero ≠ 0 ∧ t.carolOne ≠ 0))

/-- `ValidAlicePair P d u₀ u₁` holds if and only if `(u₀, u₁) = (α • g₀, α • g₁)` for a common
nonzero unit exponent `α : (ZMod q)ˣ`. -/
theorem validAlicePair_iff_exists_unit (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) :
    ValidAlicePair P d u₀ u₁ ↔
      ∃ α : (ZMod (P.G₀.order d))ˣ,
        u₀ = (α : ZMod (P.G₀.order d)) • P.G₀.generator d ∧
        u₁ = (α : ZMod (P.G₀.order d)) • P.G₁.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  constructor
  · rintro ⟨hu₀, -, hpair⟩
    obtain ⟨α₀, h₀⟩ := P.G₀.smul_generator_surjective d u₀
    obtain ⟨(α₁ : ZMod (P.G₀.order d)), h₁⟩ := P.G₁.toFamily.smul_generator_surjective d u₁
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at h₀ h₁
    subst h₀ h₁
    have hα : α₀ = α₁ := by
      have h1 : P.pair d (α₀ • P.G₀.generator d) ((1 : ZMod (P.G₀.order d)) • P.G₁.generator d) =
          P.pair d ((1 : ZMod (P.G₀.order d)) • P.G₀.generator d) (α₁ • P.G₁.generator d) := by
        simpa only [one_smul] using hpair
      rw [P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator,
        mul_one, one_mul] at h1
      exact P.GT.toFamily.smul_generator_injective d h1
    subst hα
    have hα0 : α₀ ≠ 0 := fun h0 => hu₀ (by rw [h0, zero_smul])
    exact ⟨Units.mk0 α₀ hα0, rfl, rfl⟩
  · rintro ⟨α, rfl, rfl⟩
    refine ⟨smul_ne_zero α.ne_zero (P.G₀.generator_ne_zero d),
      smul_ne_zero α.ne_zero (P.G₁.generator_ne_zero d), ?_⟩
    have h1 := P.pair_smul_generator_smul_generator (d := d) (α : ZMod (P.G₀.order d)) 1
    have h2 := P.pair_smul_generator_smul_generator (d := d) 1 (α : ZMod (P.G₀.order d))
    rw [one_smul, mul_one] at h1
    rw [one_smul, one_mul] at h2
    exact h1.trans h2.symm

/-- A consistent pair `(α • g₀, α • g₁)` satisfies `ValidAlicePair` if and only if `α ≠ 0`. -/
theorem validAlicePair_smul_generator (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    ValidAlicePair P d (α • P.G₀.generator d) (α • P.G₁.generator d) ↔ α ≠ 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [validAlicePair_iff_exists_unit]
  refine ⟨fun ⟨u, hu, _⟩ h0 => ?_, fun hα => ⟨Units.mk0 α hα, rfl, rfl⟩⟩
  subst h0
  exact u.ne_zero (P.G₀.smul_generator_injective d hu.symm)

/-- Checking `ValidAlicePair P d u₀ u₁` (`u₀ ≠ 0`, `u₁ ≠ 0`, and `e(u₀, g₁) = e(g₀, u₁)`) is
computable in polynomial time from `(d, u₀, u₁)`. -/
theorem computableInPolyTime_validAlicePair {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {u₀ : (a : α) → P.G₀.Carrier (d a)}
    {u₁ : (a : α) → P.G₁.Carrier (d a)}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu₀ : ComputableInPolyTime (fun a => P.G₀.encode (d a) (u₀ a)) enc encBits)
    (hu₁ : ComputableInPolyTime (fun a => P.G₁.encode (d a) (u₁ a)) enc encBits) :
    ComputableInPolyTime (fun a => decide (ValidAlicePair P (d a) (u₀ a) (u₁ a))) enc encBool := by
  have hraw : ComputableInPolyTime
      (fun a =>
        !decide (P.G₀.encode (d a) (u₀ a) = P.G₀.encode (d a) 0) &&
          !decide (P.G₁.encode (d a) (u₁ a) = P.G₁.encode (d a) 0) &&
          decide (P.GT.encode (d a) (P.pair (d a) (u₀ a) (P.G₁.generator (d a))) =
            P.GT.encode (d a) (P.pair (d a) (P.G₀.generator (d a)) (u₁ a))))
      enc encBool := by
    realize_ppt
  refine hraw.of_enc_eq fun a => ?_
  simp only [encBool_apply, (P.G₀.encode_injective _).eq_iff, (P.G₁.encode_injective _).eq_iff,
    (P.GT.encode_injective _).eq_iff]
  by_cases h0 : u₀ a = 0 <;> by_cases h1 : u₁ a = 0 <;>
    by_cases hp : P.pair (d a) (u₀ a) (P.G₁.generator (d a)) =
      P.pair (d a) (P.G₀.generator (d a)) (u₁ a) <;>
    simp [ValidAlicePair, h0, h1, hp]

/-- Alice's validated key derivation: given secret exponent `α` and received peer shares
`(v₀, w₁)`, returns `some (α • e(v₀, w₁))` when `α ≠ 0`, `v₀ ≠ 0`, and `w₁ ≠ 0`, and aborts with
`none` otherwise. -/
@[expose] def aliceDeriveKey (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d) : Option (P.GT.Carrier d) :=
  if α ≠ 0 ∧ v₀ ≠ 0 ∧ w₁ ≠ 0 then some (α • P.pair d v₀ w₁) else none

/-- Bob's validated key derivation: given secret exponent `β` and received peer shares
`(u₀, u₁, w₁)`, returns `some (β • e(u₀, w₁))` when `β ≠ 0`, `w₁ ≠ 0`, and Alice's pair
`(u₀, u₁)` satisfies `ValidAlicePair` (`u₀ ≠ 0`, `u₁ ≠ 0`, and `e(u₀, g₁) = e(g₀, u₁)`), and
aborts with `none` otherwise. -/
@[expose] def bobDeriveKey (d : P.G₀.Desc) (β : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (w₁ : P.G₁.Carrier d) :
    Option (P.GT.Carrier d) :=
  if β ≠ 0 ∧ w₁ ≠ 0 ∧ ValidAlicePair P d u₀ u₁ then some (β • P.pair d u₀ w₁) else none

/-- Carol's validated key derivation: given secret exponent `γ` and received peer shares
`(u₀, u₁, v₀)`, returns `some (γ • e(v₀, u₁))` when `γ ≠ 0`, `v₀ ≠ 0`, and Alice's pair
`(u₀, u₁)` satisfies `ValidAlicePair` (`u₀ ≠ 0`, `u₁ ≠ 0`, and `e(u₀, g₁) = e(g₀, u₁)`), and
aborts with `none` otherwise. -/
@[expose] def carolDeriveKey (d : P.G₀.Desc) (γ : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    Option (P.GT.Carrier d) :=
  if γ ≠ 0 ∧ v₀ ≠ 0 ∧ ValidAlicePair P d u₀ u₁ then some (γ • P.pair d v₀ u₁) else none

/-- Characterization of when `aliceDeriveKey` accepts with `some k`. -/
theorem aliceDeriveKey_eq_some_iff (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d) (k : P.GT.Carrier d) :
    aliceDeriveKey P d α v₀ w₁ = some k ↔
      α ≠ 0 ∧ v₀ ≠ 0 ∧ w₁ ≠ 0 ∧ α • P.pair d v₀ w₁ = k := by
  unfold aliceDeriveKey
  split_ifs with h
  · simp only [Option.some.injEq, h.1, h.2.1, h.2.2, ne_eq, not_false_eq_true, true_and]
  · exact ⟨False.elim, fun ⟨hα, hv, hw, _⟩ => (h ⟨hα, hv, hw⟩).elim⟩

/-- Characterization of when `bobDeriveKey` accepts with `some k`. -/
theorem bobDeriveKey_eq_some_iff (d : P.G₀.Desc) (β : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (w₁ : P.G₁.Carrier d) (k : P.GT.Carrier d) :
    bobDeriveKey P d β u₀ u₁ w₁ = some k ↔
      β ≠ 0 ∧ w₁ ≠ 0 ∧ ValidAlicePair P d u₀ u₁ ∧ β • P.pair d u₀ w₁ = k := by
  unfold bobDeriveKey
  split_ifs with h
  · simp only [Option.some.injEq, h.1, h.2.1, h.2.2, ne_eq, not_false_eq_true, true_and]
  · exact ⟨False.elim, fun ⟨hβ, hw, hu, _⟩ => (h ⟨hβ, hw, hu⟩).elim⟩

/-- Characterization of when `carolDeriveKey` accepts with `some k`. -/
theorem carolDeriveKey_eq_some_iff (d : P.G₀.Desc) (γ : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) (k : P.GT.Carrier d) :
    carolDeriveKey P d γ u₀ u₁ v₀ = some k ↔
      γ ≠ 0 ∧ v₀ ≠ 0 ∧ ValidAlicePair P d u₀ u₁ ∧ γ • P.pair d v₀ u₁ = k := by
  unfold carolDeriveKey
  split_ifs with h
  · simp only [Option.some.injEq, h.1, h.2.1, h.2.2, ne_eq, not_false_eq_true, true_and]
  · exact ⟨False.elim, fun ⟨hγ, hv, hu, _⟩ => (h ⟨hγ, hv, hu⟩).elim⟩

private theorem smul_pair_ne_zero {d : P.G₀.Desc} {s : ZMod (P.G₀.order d)}
    {x : P.G₀.Carrier d} {y : P.G₁.Carrier d} (hs : s ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    s • P.pair d x y ≠ 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨a, haEq⟩ := P.G₀.smul_generator_surjective d x
  obtain ⟨b, hbEq⟩ := P.G₁.toFamily.smul_generator_surjective d y
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at haEq hbEq
  subst haEq hbEq
  have ha : a ≠ 0 := fun h0 => hx (by rw [h0, zero_smul])
  have hb : b ≠ 0 := fun h0 => hy (by rw [h0, zero_smul])
  rw [P.pair_smul_generator_smul_generator, smul_smul]
  exact smul_ne_zero (mul_ne_zero hs (mul_ne_zero ha hb)) (P.GT.generator_ne_zero d)

/-- `aliceDeriveKey` never outputs the identity session key `some 0`. -/
theorem aliceDeriveKey_ne_some_zero (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (v₀ : P.G₀.Carrier d) (w₁ : P.G₁.Carrier d) :
    aliceDeriveKey P d α v₀ w₁ ≠ some 0 := by
  intro h
  obtain ⟨hα, hv, hw, hk⟩ := (aliceDeriveKey_eq_some_iff P d α v₀ w₁ 0).mp h
  exact smul_pair_ne_zero P hα hv hw hk

/-- `bobDeriveKey` never outputs the identity session key `some 0`. -/
theorem bobDeriveKey_ne_some_zero (d : P.G₀.Desc) (β : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (w₁ : P.G₁.Carrier d) :
    bobDeriveKey P d β u₀ u₁ w₁ ≠ some 0 := by
  intro h
  obtain ⟨hβ, hw, ⟨hu₀, -, -⟩, hk⟩ := (bobDeriveKey_eq_some_iff P d β u₀ u₁ w₁ 0).mp h
  exact smul_pair_ne_zero P hβ hu₀ hw hk

/-- `carolDeriveKey` never outputs the identity session key `some 0`. -/
theorem carolDeriveKey_ne_some_zero (d : P.G₀.Desc) (γ : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    carolDeriveKey P d γ u₀ u₁ v₀ ≠ some 0 := by
  intro h
  obtain ⟨hγ, hv, ⟨-, hu₁, -⟩, hk⟩ := (carolDeriveKey_eq_some_iff P d γ u₀ u₁ v₀ 0).mp h
  exact smul_pair_ne_zero P hγ hv hu₁ hk

/-- Honest Bob (`v₀ = β • g₀`) and honest Carol (`w₁ = γ • g₁`) always derive the exact same
`Option` key on any broadcast pair `(u₀, u₁)` from Alice, returning `none` together whenever
`β = 0`, `γ = 0`, or `(u₀, u₁)` fails `ValidAlicePair`, and equal non-identity `some k`
otherwise. -/
theorem bobDeriveKey_eq_carolDeriveKey (d : P.G₀.Desc) (β γ : ZMod (P.G₀.order d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) :
    bobDeriveKey P d β u₀ u₁ (γ • P.G₁.generator d) =
      carolDeriveKey P d γ u₀ u₁ (β • P.G₀.generator d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hβ : β • P.G₀.generator d ≠ 0 ↔ β ≠ 0 := by
    simp only [ne_eq, smul_eq_zero, P.G₀.generator_ne_zero, or_false]
  have hγ : γ • P.G₁.generator d ≠ 0 ↔ γ ≠ 0 := by
    simp only [ne_eq, smul_eq_zero, P.G₁.generator_ne_zero, or_false]
  unfold bobDeriveKey carolDeriveKey
  split_ifs with h1 h2 h2
  · obtain ⟨α, rfl, rfl⟩ := (validAlicePair_iff_exists_unit P d u₀ u₁).mp h1.2.2
    congr 1
    simp only [P.pair_smul_generator_smul_generator, smul_smul]
    congr 1
    ring
  · exact (h2 ⟨hγ.mp h1.2.1, hβ.mpr h1.1, h1.2.2⟩).elim
  · exact (h1 ⟨hβ.mp h2.2.1, hγ.mpr h2.1, h2.2.2⟩).elim
  · rfl

private theorem joux_three_way_derive_units (d : P.G₀.Desc) (α β γ : (ZMod (P.G₀.order d))ˣ) :
    let a : ZMod (P.G₀.order d) := α
    let b : ZMod (P.G₀.order d) := β
    let c : ZMod (P.G₀.order d) := γ
    aliceDeriveKey P d a (b • P.G₀.generator d) (c • P.G₁.generator d) =
        some ((a * b * c) • P.GT.generator d) ∧
      bobDeriveKey P d b (a • P.G₀.generator d) (a • P.G₁.generator d)
          (c • P.G₁.generator d) =
        some ((a * b * c) • P.GT.generator d) ∧
      carolDeriveKey P d c (a • P.G₀.generator d) (a • P.G₁.generator d)
          (b • P.G₀.generator d) =
        some ((a * b * c) • P.GT.generator d) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hA : (α : ZMod (P.G₀.order d)) • P.pair d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((γ : ZMod (P.G₀.order d)) • P.G₁.generator d) =
      ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d := by
    simp only [P.pair_smul_generator_smul_generator, smul_smul]; congr 1; ring
  have hB : (β : ZMod (P.G₀.order d)) • P.pair d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((γ : ZMod (P.G₀.order d)) • P.G₁.generator d) =
      ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d := by
    simp only [P.pair_smul_generator_smul_generator, smul_smul]; congr 1; ring
  have hC : (γ : ZMod (P.G₀.order d)) • P.pair d ((β : ZMod (P.G₀.order d)) • P.G₀.generator d)
      ((α : ZMod (P.G₀.order d)) • P.G₁.generator d) =
      ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d := by
    simp only [P.pair_smul_generator_smul_generator, smul_smul]; congr 1; ring
  refine ⟨(aliceDeriveKey_eq_some_iff ..).mpr ⟨α.ne_zero,
      smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
      smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d), hA⟩,
    (bobDeriveKey_eq_some_iff ..).mpr ⟨β.ne_zero,
      smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d),
      (validAlicePair_smul_generator P d α).mpr α.ne_zero, hB⟩,
    (carolDeriveKey_eq_some_iff ..).mpr ⟨γ.ne_zero,
      smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
      (validAlicePair_smul_generator P d α).mpr α.ne_zero, hC⟩⟩

/-! ### Ideal-exponent protocol and reduction to Decision BDH -/

/-- Exact-uniform nonzero-exponent honest execution of Joux tripartite DH at group parameters `d`:
draws independent nonzero units `α, β, γ ← PMF.uniformOfFintype (ZMod q)ˣ` and derives each
party's validated key. -/
@[expose] noncomputable def jouxExecution (d : P.G₀.Desc) : PMF (JouxOutcome P) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let a : ZMod (P.G₀.order d) := α
  let b : ZMod (P.G₀.order d) := β
  let c : ZMod (P.G₀.order d) := γ
  let u₀ := a • P.G₀.generator d
  let u₁ := a • P.G₁.generator d
  let v₀ := b • P.G₀.generator d
  let w₁ := c • P.G₁.generator d
  return {
    transcript := ⟨d, u₀, u₁, v₀, w₁⟩
    aliceKey := aliceDeriveKey P d a v₀ w₁
    bobKey := bobDeriveKey P d b u₀ u₁ w₁
    carolKey := carolDeriveKey P d c u₀ u₁ v₀ }

/-- Ideal-exponent Joux `KeyExchange` protocol drawing group parameters from `setup n`. -/
@[expose] noncomputable def jouxKeyExchange (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange (JouxTranscript P) (JouxKey P) where
  execute n := (setup n).bind fun d => (jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome

/-- Every honest ideal-exponent execution uses nonzero units `(α, β, γ) : (ZMod q)ˣ` and yields
`some ((α * β * γ) • g_T)` for all three parties. -/
theorem mem_support_jouxExecution {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (jouxExecution P d).support) :
    ∃ α β γ : (ZMod (P.G₀.order d))ˣ, outcome = {
      transcript :=
        ⟨d, (α : ZMod (P.G₀.order d)) • P.G₀.generator d,
          (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
          (β : ZMod (P.G₀.order d)) • P.G₀.generator d,
          (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
      aliceKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d)
      bobKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d)
      carolKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d) } := by
  supp_cases h [jouxExecution] with ⟨α, β, γ, rfl⟩
  obtain ⟨hA, hB, hC⟩ := joux_three_way_derive_units P d α β γ
  exact ⟨α, β, γ, by simp only [hA, hB, hC]⟩

/-- Every outcome in the support of `jouxExecution` has a valid transcript (non-identity shares
and `e(u₀, g₁) = e(g₀, u₁)`) and equal non-identity `some` session keys for all three parties. -/
theorem jouxExecution_support_valid {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (jouxExecution P d).support) :
    outcome.transcript.IsValid ∧
      outcome.aliceKey = outcome.bobKey ∧
      outcome.bobKey = outcome.carolKey ∧
      ∃ k : P.GT.Carrier outcome.transcript.groupParameters,
        outcome.aliceKey = some k ∧ k ≠ 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rcases mem_support_jouxExecution P h with ⟨α, β, γ, rfl⟩
  exact ⟨⟨(validAlicePair_smul_generator P d α).mpr α.ne_zero,
      smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
      smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d)⟩,
    rfl, rfl, ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d, rfl,
    smul_ne_zero (mul_ne_zero (mul_ne_zero α.ne_zero β.ne_zero) γ.ne_zero)
      (P.GT.generator_ne_zero d)⟩

/-- All three parties agree on the exact same session key in `jouxExecution`. -/
theorem jouxExecution_three_way_correct {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (jouxExecution P d).support) :
    outcome.aliceKey = outcome.bobKey ∧ outcome.bobKey = outcome.carolKey := by
  obtain ⟨-, hAB, hBC, -⟩ := jouxExecution_support_valid P h
  exact ⟨hAB, hBC⟩

/-- `jouxKeyExchange` satisfies `KeyExchange.Correct`. -/
theorem jouxKeyExchange_correct (setup : ℕ → PMF P.G₀.Desc) :
    (jouxKeyExchange P setup).Correct := by
  intro n outcome h
  supp_cases h [jouxKeyExchange] with ⟨d, -, outcome', h', rfl⟩
  exact (jouxExecution_three_way_correct P h').left

/-- Carol's marginal key-and-transcript view coincides with `realView` in `jouxExecution`. -/
theorem map_carolView_jouxExecution (d : P.G₀.Desc) :
    (jouxExecution P d).map (fun o => (⟨o.transcript, o.carolKey⟩ : View _ _)) =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, realView, jouxExecution, JouxOutcome.toKeyExchangeOutcome]
  peel_binds α β γ
  obtain ⟨hA, -, hC⟩ := joux_three_way_derive_units P d α β γ
  rw [hA, hC]

/-- The ideal session key for a Joux transcript: `some (δ • g_T)` for a uniform nonzero unit
`δ : (ZMod q)ˣ`. At `q = 2`, `(ZMod 2)ˣ = {1}` makes `jouxIdealKey` deterministic `{some g_T}`
(advantage `0`, while `DecisionBDH` rules out non-negligible `q = 2` mass via
`DecisionBDH.negligible_expected_inv_order`). -/
@[expose] noncomputable def jouxIdealKey (transcript : JouxTranscript P) :
    PMF (JouxKey P transcript) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order transcript.groupParameters))ˣ).map
    fun δ : (ZMod (P.G₀.order transcript.groupParameters))ˣ =>
      some ((δ : ZMod (P.G₀.order transcript.groupParameters)) •
        P.GT.generator transcript.groupParameters)

/-- The support of `jouxIdealKey` is exactly the set of `some k` with `k ≠ 0` in `P.GT`
(excluding both `none` and `some 0`). -/
theorem mem_support_jouxIdealKey_iff {transcript : JouxTranscript P}
    {key : JouxKey P transcript} :
    key ∈ (jouxIdealKey P transcript).support ↔
      ∃ k : P.GT.Carrier transcript.groupParameters, key = some k ∧ k ≠ 0 := by
  have : Fact (P.G₀.order transcript.groupParameters).Prime :=
    ⟨P.G₀.prime_order transcript.groupParameters⟩
  rw [jouxIdealKey, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨δ, _, rfl⟩
    exact ⟨_, rfl, smul_ne_zero δ.ne_zero (P.GT.generator_ne_zero _)⟩
  · rintro ⟨k, rfl, hk⟩
    obtain ⟨δ, hδ⟩ := P.GT.toFamily.smul_generator_surjective transcript.groupParameters k
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hδ
    subst hδ
    have hδ0 : δ ≠ 0 := fun h0 => hk (by rw [h0, zero_smul])
    exact ⟨Units.mk0 δ hδ0, Probability.PMF.mem_support_uniformOfFintype _, rfl⟩

/-- Embed an eavesdropper on Joux views into a `PairingGroupFamily.DBDHDistinguisher`. -/
@[expose] def jouxEavToDBDH (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) :
    P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => adversary n ⟨⟨d, u₀, u₁, v₀, w₁⟩, some z⟩

/-- `jouxEavToDBDH` preserves uniform strict polynomial time. -/
theorem isPPT_jouxEavToDBDH {adversary : Eavesdropper (JouxTranscript P) (JouxKey P)}
    (hA : adversary.IsPPT (encJouxTranscript P) (encJouxKey P)) :
    (jouxEavToDBDH P adversary).IsPPT := by
  unfold Eavesdropper.IsPPT at hA
  realize_ppt [PairingGroupFamily.DBDHDistinguisher.IsPPT, jouxEavToDBDH]

private theorem closeTo_uniform_units_zmod (d : P.G₀.Desc) :
    CloseTo ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val)
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))) ((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  simpa only [ENNReal.coe_inv hq, ENNReal.coe_natCast] using
    (closeTo_uniformOfFintype_zmod_units (P.G₀.order d)).symm

private theorem advantage_bind_triple_of_closeTo {α : Type} {p q : PMF α} {ε : ℝ≥0}
    (h : CloseTo p q ε) (k : α → α → α → Game) :
    Game.advantage (p.bind fun a => p.bind fun b => p.bind fun c => k a b c)
      (q.bind fun a => q.bind fun b => q.bind fun c => k a b c) ≤ 3 * ε := by
  have h3 := Game.closeTo_iff_coe_advantage_le.mp
    (h.bind fun a _ => h.bind fun b _ => h.bind_left fun c => k a b c)
  rw [← ENNReal.coe_le_coe]
  refine h3.trans_eq ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ring)

private theorem advantage_realView_jouxExecution_dbdh_le
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) (d : P.G₀.Desc) :
    Game.advantage
      (Game.withSetup (realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome))
        (adversary n))
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (jouxEavToDBDH P adversary n d))) ≤
      3 / (P.G₀.order d : ℝ≥0) := by
  have heq :
      Game.withSetup (realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome))
          (adversary n) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val).bind fun α =>
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val).bind fun β =>
            ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map Units.val).bind fun γ =>
              ProbComp.eval (jouxEavToDBDH P adversary n d (α • P.G₀.generator d)
                (α • P.G₁.generator d) (β • P.G₀.generator d) (γ • P.G₁.generator d)
                ((α * β * γ) • P.GT.generator d)) := by
    simp only [pmf_norm, Game.withSetup, realView, jouxExecution, JouxOutcome.toKeyExchangeOutcome,
      jouxEavToDBDH]
    peel_binds α β γ
    obtain ⟨hA, -, -⟩ := joux_three_way_derive_units P d α β γ
    rw [hA]
  rw [heq, eval_dbdhRealExperiment, div_eq_mul_inv]
  exact advantage_bind_triple_of_closeTo (closeTo_uniform_units_zmod P d) fun α β γ =>
    ProbComp.eval (jouxEavToDBDH P adversary n d (α • P.G₀.generator d) (α • P.G₁.generator d)
      (β • P.G₀.generator d) (γ • P.G₁.generator d) ((α * β * γ) • P.GT.generator d))

private theorem advantage_idealView_jouxExecution_dbdh_le
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) (d : P.G₀.Desc) :
    Game.advantage
      (Game.withSetup (idealView (jouxIdealKey P)
          ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome)) (adversary n))
      (ProbComp.eval (dbdhRandomExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (jouxEavToDBDH P adversary n d))) ≤
      4 / (P.G₀.order d : ℝ≥0) := by
  simp only [pmf_norm, Game.withSetup, idealView, jouxExecution, jouxIdealKey,
    JouxOutcome.toKeyExchangeOutcome, eval_dbdhRandomExperiment, jouxEavToDBDH]
  have h1 := advantage_bind_triple_of_closeTo (closeTo_uniform_units_zmod P d) fun α β γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
      ProbComp.eval (adversary n ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β • P.G₀.generator d, γ • P.G₁.generator d⟩,
        some ((δ : ZMod (P.G₀.order d)) • P.GT.generator d)⟩)
  simp only [PMF.bind_map, Function.comp_def] at h1
  have h2 : Game.advantage
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun δ =>
              ProbComp.eval (adversary n ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
                β • P.G₀.generator d, γ • P.G₁.generator d⟩,
                some ((δ : ZMod (P.G₀.order d)) • P.GT.generator d)⟩))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
              ProbComp.eval (adversary n ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
                β • P.G₀.generator d, γ • P.G₁.generator d⟩,
                some (δ • P.GT.generator d)⟩)) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ := by
    peel_binds α β γ
    exact P.G₀.advantage_bind_uniform_units_le d fun δ =>
      ProbComp.eval (adversary n ⟨⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
        β • P.G₀.generator d, γ • P.G₁.generator d⟩, some (δ • P.GT.generator d)⟩)
  game_trans using [h1, h2]

private theorem advantage_realGame_jouxKeyExchange_dbdh_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    Game.advantage
      ((jouxKeyExchange P setup).realGame adversary n)
      (P.dbdhRealGame setup (jouxEavToDBDH P adversary) n) ≤
      3 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  rw [PairingGroupFamily.dbdhRealGame, Game.withSetup]
  simp only [KeyExchange.realGame, jouxKeyExchange, KeyExchange.withSetup_realView_bind]
  exact P.G₀.advantage_bind_le_mul_expected_inv_order (setup n) 3 _ _ fun d _ =>
    advantage_realView_jouxExecution_dbdh_le P adversary n d

private theorem advantage_idealGame_jouxKeyExchange_dbdh_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    Game.advantage
      ((jouxKeyExchange P setup).idealGame (fun _ => jouxIdealKey P) adversary n)
      (P.dbdhRandomGame setup (jouxEavToDBDH P adversary) n) ≤
      4 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  rw [PairingGroupFamily.dbdhRandomGame, Game.withSetup]
  simp only [KeyExchange.idealGame, jouxKeyExchange, KeyExchange.withSetup_idealView_bind]
  exact P.G₀.advantage_bind_le_mul_expected_inv_order (setup n) 4 _ _ fun d _ =>
    advantage_idealView_jouxExecution_dbdh_le P adversary n d

/-! ### Fair-coin Joux protocol -/

/-- Fair-coin execution of Joux tripartite DH using `P.G₀.sampleNonzeroExp n d` for each party
(each exponent in `{1, ..., q - 1}`) and validated party key derivations. -/
@[expose] noncomputable def jouxExecutionProb (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (JouxOutcome P) := do
  let α ← P.G₀.sampleNonzeroExp n d
  let β ← P.G₀.sampleNonzeroExp n d
  let γ ← P.G₀.sampleNonzeroExp n d
  let a : ZMod (P.G₀.order d) := α
  let b : ZMod (P.G₀.order d) := β
  let c : ZMod (P.G₀.order d) := γ
  let u₀ := a • P.G₀.generator d
  let u₁ := a • P.G₁.generator d
  let v₀ := b • P.G₀.generator d
  let w₁ := c • P.G₁.generator d
  return {
    transcript := ⟨d, u₀, u₁, v₀, w₁⟩
    aliceKey := aliceDeriveKey P d a v₀ w₁
    bobKey := bobDeriveKey P d b u₀ u₁ w₁
    carolKey := carolDeriveKey P d c u₀ u₁ v₀ }

/-- Fair-coin Joux tripartite `KeyExchange` protocol over `setup`. -/
@[expose] noncomputable def jouxKeyExchangeProb (setup : ℕ → PMF P.G₀.Desc) :
    KeyExchange (JouxTranscript P) (JouxKey P) where
  execute n := (setup n).bind fun d =>
    (ProbComp.eval (jouxExecutionProb P n d)).map JouxOutcome.toKeyExchangeOutcome

/-- Honest fair-coin execution `jouxExecutionProb` is uniform strict PPT when `n` and `d` are
computable in polynomial time. -/
theorem isPPTOn_jouxExecutionProb {ξ : Type} {encIn : ξ ↪ List Bool}
    {n : ξ → ℕ} {d : ξ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (encJouxOutcome P) (fun a => jouxExecutionProb P (n a) (d a)) := by
  let raw : ξ → ProbComp (JouxOutcome P) := fun x => do
    let α ← P.G₀.sampleNonzeroExp (n x) (d x)
    let β ← P.G₀.sampleNonzeroExp (n x) (d x)
    let γ ← P.G₀.sampleNonzeroExp (n x) (d x)
    let a : ZMod (P.G₀.order (d x)) := α
    let b : ZMod (P.G₀.order (d x)) := β
    let c : ZMod (P.G₀.order (d x)) := γ
    let u₀ := a • P.G₀.generator (d x)
    let u₁ := a • P.G₁.generator (d x)
    let v₀ := b • P.G₀.generator (d x)
    let w₁ := c • P.G₁.generator (d x)
    return {
      transcript := ⟨d x, u₀, u₁, v₀, w₁⟩
      aliceKey := some (a • P.pair (d x) v₀ w₁)
      bobKey := some (b • P.pair (d x) u₀ w₁)
      carolKey := some (c • P.pair (d x) v₀ u₁) }
  have hraw : IsPPTOn encIn (encJouxOutcome P) raw := by realize_ppt [raw]
  refine hraw.congr fun x => ?_
  have : Fact (P.G₀.order (d x)).Prime := ⟨P.G₀.prime_order (d x)⟩
  simp only [raw, jouxExecutionProb, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun α hα =>
    PMF.bind_congr_on_support _ _ _ fun β hβ =>
      PMF.bind_congr_on_support _ _ _ fun γ hγ => ?_
  have hα0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp (n x) (d x) hα
  have hβ0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp (n x) (d x) hβ
  have hγ0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp (n x) (d x) hγ
  have hv0 : (β : ZMod (P.G₀.order (d x))) • P.G₀.generator (d x) ≠ 0 :=
    smul_ne_zero hβ0 (P.G₀.generator_ne_zero (d x))
  have hw1 : (γ : ZMod (P.G₀.order (d x))) • P.G₁.generator (d x) ≠ 0 :=
    smul_ne_zero hγ0 (P.G₁.generator_ne_zero (d x))
  have hvalid := (validAlicePair_smul_generator P (d x) (α : ZMod (P.G₀.order (d x)))).mpr hα0
  simp only [aliceDeriveKey, bobDeriveKey, carolDeriveKey,
    ite_eq_left (⟨hα0, hv0, hw1⟩ : _ ∧ _ ∧ _),
    ite_eq_left (⟨hβ0, hw1, hvalid⟩ : _ ∧ _ ∧ _),
    ite_eq_left (⟨hγ0, hv0, hvalid⟩ : _ ∧ _ ∧ _)]

/-- Characterize every honest fair-coin Joux execution outcome in terms of nonzero units
`(α, β, γ) : (ZMod q)ˣ`. -/
theorem mem_support_jouxExecutionProb {n : ℕ} {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (ProbComp.eval (jouxExecutionProb P n d)).support) :
    ∃ α β γ : (ZMod (P.G₀.order d))ˣ, outcome = {
      transcript :=
        ⟨d, (α : ZMod (P.G₀.order d)) • P.G₀.generator d,
          (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
          (β : ZMod (P.G₀.order d)) • P.G₀.generator d,
          (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
      aliceKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d)
      bobKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d)
      carolKey := some (((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d) } := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  supp_cases h [jouxExecutionProb] with ⟨a, ha, b, hb, c, hc, rfl⟩
  let α : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 (a : ZMod (P.G₀.order d)) (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha)
  let β : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 (b : ZMod (P.G₀.order d)) (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hb)
  let γ : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 (c : ZMod (P.G₀.order d)) (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hc)
  obtain ⟨hA, hB, hC⟩ := joux_three_way_derive_units P d α β γ
  dsimp only [α, β, γ] at hA hB hC
  simp only [Units.val_mk0] at hA hB hC
  exact ⟨α, β, γ, by simp only [α, β, γ, Units.val_mk0, hA, hB, hC]⟩

/-- Every outcome in the support of `jouxExecutionProb` has a valid transcript (non-identity
shares and `e(u₀, g₁) = e(g₀, u₁)`) and equal non-identity `some` session keys for all three
parties. -/
theorem jouxExecutionProb_support_valid {n : ℕ} {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (ProbComp.eval (jouxExecutionProb P n d)).support) :
    outcome.transcript.IsValid ∧
      outcome.aliceKey = outcome.bobKey ∧
      outcome.bobKey = outcome.carolKey ∧
      ∃ k : P.GT.Carrier outcome.transcript.groupParameters,
        outcome.aliceKey = some k ∧ k ≠ 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rcases mem_support_jouxExecutionProb P h with ⟨α, β, γ, rfl⟩
  exact ⟨⟨(validAlicePair_smul_generator P d α).mpr α.ne_zero,
      smul_ne_zero β.ne_zero (P.G₀.generator_ne_zero d),
      smul_ne_zero γ.ne_zero (P.G₁.generator_ne_zero d)⟩,
    rfl, rfl, ((α : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d, rfl,
    smul_ne_zero (mul_ne_zero (mul_ne_zero α.ne_zero β.ne_zero) γ.ne_zero)
      (P.GT.generator_ne_zero d)⟩

/-- All three parties derive the same key in every supported fair-coin execution. -/
theorem jouxExecutionProb_three_way_correct {n : ℕ} {d : P.G₀.Desc} {outcome : JouxOutcome P}
    (h : outcome ∈ (ProbComp.eval (jouxExecutionProb P n d)).support) :
    outcome.aliceKey = outcome.bobKey ∧ outcome.bobKey = outcome.carolKey := by
  obtain ⟨-, hAB, hBC, -⟩ := jouxExecutionProb_support_valid P h
  exact ⟨hAB, hBC⟩

/-- `jouxKeyExchangeProb` satisfies `KeyExchange.Correct`. -/
theorem jouxKeyExchangeProb_correct (setup : ℕ → PMF P.G₀.Desc) :
    (jouxKeyExchangeProb P setup).Correct := by
  intro n outcome h
  supp_cases h [jouxKeyExchangeProb] with ⟨d, -, outcome', h', rfl⟩
  exact (jouxExecutionProb_three_way_correct P h').left

/-- Carol's marginal key-and-transcript view coincides with `realView` in `jouxExecutionProb`. -/
theorem map_carolView_jouxExecutionProb (n : ℕ) (d : P.G₀.Desc) :
    (ProbComp.eval (jouxExecutionProb P n d)).map
        (fun o => (⟨o.transcript, o.carolKey⟩ : View _ _)) =
      realView ((ProbComp.eval (jouxExecutionProb P n d)).map
        JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, realView, JouxOutcome.toKeyExchangeOutcome, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun o ho => ?_
  obtain ⟨hAB, hBC⟩ := jouxExecutionProb_three_way_correct P ho
  rw [hAB, hBC]

/-- Replacing `jouxKeyExchangeProb` by `jouxKeyExchange` before a Boolean continuation changes
`Game.advantage` by at most `3 / 2 ^ n` (from three `sampleNonzeroExp` draws). -/
theorem advantage_bind_jouxKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc) (n : ℕ)
    (k : KeyExchange.Outcome (JouxTranscript P) (JouxKey P) → Game) :
    Game.advantage
      (((jouxKeyExchangeProb P setup).execute n).bind k)
      (((jouxKeyExchange P setup).execute n).bind k) ≤
      3 / 2 ^ n := by
  simp only [jouxKeyExchangeProb, jouxKeyExchange, PMF.bind_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have h3 := advantage_bind_triple_of_closeTo (P.G₀.closeTo_sampleNonzeroExp_units n d)
    fun α β γ => k
      { transcript := ⟨d, α • P.G₀.generator d, α • P.G₁.generator d,
          β • P.G₀.generator d, γ • P.G₁.generator d⟩
        aliceKey := aliceDeriveKey P d α (β • P.G₀.generator d) (γ • P.G₁.generator d)
        bobKey := bobDeriveKey P d β (α • P.G₀.generator d) (α • P.G₁.generator d)
          (γ • P.G₁.generator d) }
  simpa only [jouxExecutionProb, jouxExecution, JouxOutcome.toKeyExchangeOutcome, pmf_norm,
    mul_one_div] using h3

/-- Quantitative passive-eavesdropping bound for `jouxKeyExchangeProb`: distinguishing from
`jouxIdealKey` has advantage at most the `DecisionBDH` advantage via `jouxEavToDBDH` plus
`6 / 2 ^ n` (fair-coin nonzero sampling loss) and `7 * E[1 / q]` (nonzero restriction loss). -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_eavGame_jouxKeyExchangeProb_le (setup : ℕ → PMF P.G₀.Desc)
    (adversary : Eavesdropper (JouxTranscript P) (JouxKey P)) (n : ℕ) :
    Game.advantage
      ((jouxKeyExchangeProb P setup).realGame adversary n)
      ((jouxKeyExchangeProb P setup).idealGame (fun _ => jouxIdealKey P) adversary n) ≤
      Game.advantage
        (P.dbdhRealGame setup (jouxEavToDBDH P adversary) n)
        (P.dbdhRandomGame setup (jouxEavToDBDH P adversary) n) +
      6 / 2 ^ n +
      7 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have hreal : Game.advantage ((jouxKeyExchangeProb P setup).realGame adversary n)
      ((jouxKeyExchange P setup).realGame adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      advantage_bind_jouxKeyExchangeProb_le P setup n
        (fun o => ProbComp.eval (adversary n ⟨o.transcript, o.aliceKey⟩))
  have hideal : Game.advantage
      ((jouxKeyExchangeProb P setup).idealGame (fun _ => jouxIdealKey P) adversary n)
      ((jouxKeyExchange P setup).idealGame (fun _ => jouxIdealKey P) adversary n) ≤ 3 / 2 ^ n := by
    simpa only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using
      advantage_bind_jouxKeyExchangeProb_le P setup n
        (fun o => (jouxIdealKey P o.transcript).bind
          fun key => ProbComp.eval (adversary n ⟨o.transcript, key⟩))
  have hdbdhReal := advantage_realGame_jouxKeyExchange_dbdh_le P setup adversary n
  have hdbdhIdeal := Game.advantage_comm _ _ ▸
    advantage_idealGame_jouxKeyExchange_dbdh_le P setup adversary n
  have hideal' := Game.advantage_comm _ _ ▸ hideal
  game_trans using [hreal, hdbdhReal, le_rfl, hdbdhIdeal, hideal']

/-- **Under Decision BDH, Joux tripartite Diffie–Hellman is passive-eavesdropper secure**: the
fair-coin protocol `jouxKeyExchangeProb setup` satisfies `KeyExchange.EavSecureForTarget` against
uniform strict PPT eavesdroppers relative to `jouxIdealKey`. -/
theorem jouxKeyExchangeProb_eavSecure {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup) :
    (jouxKeyExchangeProb P setup).EavSecureForTarget (encJouxTranscript P) (encJouxKey P)
      fun _ => jouxIdealKey P := by
  intro adversary hA
  have hdbdh := hDBDH _ (isPPT_jouxEavToDBDH P hA)
  have hinv := hDBDH.negligible_expected_inv_order
  negligible using advantage_eavGame_jouxKeyExchangeProb_le P setup adversary

/-! ### Active man-in-the-middle attack -/

/-- Outcome of an active man-in-the-middle attack against unauthenticated Joux tripartite DH: the
attacker replaces Bob's broadcast with nonzero `β' • g₀` toward Alice and Carol, and replaces
Alice's broadcast with consistent nonzero `(α' • g₀, α' • g₁)` toward Bob. -/
structure JouxMitmOutcome (P : PairingGroupFamily) where
  /-- Alice's view with substituted Bob share `β' • g₀`. -/
  aliceView : View (JouxTranscript P) (JouxKey P)
  /-- Bob's view with substituted Alice share `(α' • g₀, α' • g₁)`. -/
  bobView : View (JouxTranscript P) (JouxKey P)
  /-- Carol's view with substituted Bob share `β' • g₀`. -/
  carolView : View (JouxTranscript P) (JouxKey P)
  /-- The attacker's session key shared with Alice and Carol. -/
  adversaryACKey : JouxKey P aliceView.transcript
  /-- The attacker's session key shared with Bob. -/
  adversaryBobKey : JouxKey P bobView.transcript

/-- Distributional man-in-the-middle execution over group parameters `d` using nonzero unit
exponents and validated party key derivations. -/
@[expose] noncomputable def jouxMitmExecution (d : P.G₀.Desc) : PMF (JouxMitmOutcome P) := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let α' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let β' ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let a : ZMod (P.G₀.order d) := α
  let b : ZMod (P.G₀.order d) := β
  let c : ZMod (P.G₀.order d) := γ
  let a' : ZMod (P.G₀.order d) := α'
  let b' : ZMod (P.G₀.order d) := β'
  let u₀ := a • P.G₀.generator d
  let u₁ := a • P.G₁.generator d
  let v₀ := b • P.G₀.generator d
  let w₁ := c • P.G₁.generator d
  let u₀' := a' • P.G₀.generator d
  let u₁' := a' • P.G₁.generator d
  let v₀' := b' • P.G₀.generator d
  return {
    aliceView := ⟨⟨d, u₀, u₁, v₀', w₁⟩, aliceDeriveKey P d a v₀' w₁⟩
    bobView := ⟨⟨d, u₀', u₁', v₀, w₁⟩, bobDeriveKey P d b u₀' u₁' w₁⟩
    carolView := ⟨⟨d, u₀, u₁, v₀', w₁⟩, carolDeriveKey P d c u₀ u₁ v₀'⟩
    adversaryACKey := bobDeriveKey P d b' u₀ u₁ w₁
    adversaryBobKey := aliceDeriveKey P d a' v₀ w₁ }

/-- In `jouxMitmExecution`, the attacker computes the exact same non-identity `some` session key
as Alice and Carol on their shared transcript, and the exact same non-identity `some` session key
as Bob on Bob's transcript. -/
theorem jouxMitmExecution_keys (d : P.G₀.Desc) :
    ∀ outcome ∈ (jouxMitmExecution P d).support,
      ∃ α β γ α' β' : (ZMod (P.G₀.order d))ˣ,
        let acTranscript : JouxTranscript P :=
          ⟨d, (α : ZMod (P.G₀.order d)) • P.G₀.generator d,
            (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
            (β' : ZMod (P.G₀.order d)) • P.G₀.generator d,
            (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
        let bobTranscript : JouxTranscript P :=
          ⟨d, (α' : ZMod (P.G₀.order d)) • P.G₀.generator d,
            (α' : ZMod (P.G₀.order d)) • P.G₁.generator d,
            (β : ZMod (P.G₀.order d)) • P.G₀.generator d,
            (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
        outcome = {
          aliceView := ⟨acTranscript,
            some (((α : ZMod (P.G₀.order d)) * β' * γ) • P.GT.generator d)⟩
          bobView := ⟨bobTranscript,
            some (((α' : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d)⟩
          carolView := ⟨acTranscript,
            some (((α : ZMod (P.G₀.order d)) * β' * γ) • P.GT.generator d)⟩
          adversaryACKey := some (((α : ZMod (P.G₀.order d)) * β' * γ) • P.GT.generator d)
          adversaryBobKey := some (((α' : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d) } := by
  intro outcome h
  supp_cases h [jouxMitmExecution] with ⟨α, β, γ, α', β', rfl⟩
  obtain ⟨hA1, hB1, hC1⟩ := joux_three_way_derive_units P d α β' γ
  obtain ⟨hA2, hB2, _⟩ := joux_three_way_derive_units P d α' β γ
  refine ⟨α, β, γ, α', β', ?_⟩
  rw [hB1, hC1, hA2]
  exact congrArg₂
    (fun (kA kB : Option (P.GT.Carrier d)) => ({
      aliceView := ⟨⟨d, (α : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
        (β' : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩, kA⟩
      bobView := ⟨⟨d, (α' : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (α' : ZMod (P.G₀.order d)) • P.G₁.generator d,
        (β : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩, kB⟩
      carolView := ⟨⟨d, (α : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (α : ZMod (P.G₀.order d)) • P.G₁.generator d,
        (β' : ZMod (P.G₀.order d)) • P.G₀.generator d,
        (γ : ZMod (P.G₀.order d)) • P.G₁.generator d⟩,
        some (((α : ZMod (P.G₀.order d)) * β' * γ) • P.GT.generator d)⟩
      adversaryACKey := some (((α : ZMod (P.G₀.order d)) * β' * γ) • P.GT.generator d)
      adversaryBobKey := some (((α' : ZMod (P.G₀.order d)) * β * γ) • P.GT.generator d) } :
      JouxMitmOutcome P))
    hA1 hB2

/-- Alice's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality of transcript and key, omitting
private exponents). -/
theorem map_aliceView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.aliceView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, jouxMitmExecution, realView, jouxExecution,
    JouxOutcome.toKeyExchangeOutcome, PMF.bind_const]
  peel_binds α
  rw [PMF.bind_comm]

/-- Carol's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality matching
`map_aliceView_jouxMitmExecution`). -/
theorem map_carolView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.carolView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  rw [← map_aliceView_jouxMitmExecution]
  simp only [pmf_norm, jouxMitmExecution]
  peel_binds α β γ α' β'
  obtain ⟨hA, _, hC⟩ := joux_three_way_derive_units P d α β' γ
  rw [hA, hC]

/-- Bob's marginal view in `jouxMitmExecution` equals the honest eavesdropper view
`KeyExchange.realView` of `jouxExecution` (exact `PMF` equality of transcript and key, omitting
private exponents). -/
theorem map_bobView_jouxMitmExecution (d : P.G₀.Desc) :
    (jouxMitmExecution P d).map JouxMitmOutcome.bobView =
      realView ((jouxExecution P d).map JouxOutcome.toKeyExchangeOutcome) := by
  simp only [pmf_norm, jouxMitmExecution, realView, jouxExecution,
    JouxOutcome.toKeyExchangeOutcome, PMF.bind_const]
  conv_lhs => enter [2, β]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  peel_binds α β γ
  obtain ⟨hA, hB, -⟩ := joux_three_way_derive_units P d α β γ
  rw [hB, hA]

end Cslib.Crypto.Protocols.TripartiteDH
