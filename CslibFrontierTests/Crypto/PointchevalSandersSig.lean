/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Security
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontierTests.Crypto.Pairing

/-!
# Pointcheval–Sanders signatures: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Computational.PointchevalSandersSig`, with
all three groups `ZMod q` and multiplication as the pairing.

* `ps7` (`q = 7`, `g₂ = 3`) with a key for two messages and a key for one message: completeness
  for every nonzero base, a concrete signature, two-step re-randomization, and the set of accepted
  signatures checked exhaustively against `verify_iff_eq_sign`.
* Signing a committed message: the unblinded reply is the honest signature and is accepted, while
  the reply before unblinding is rejected.
* Negative witnesses. The pair `(0, 0)` satisfies the pairing equation for every message and is
  rejected only by the nonzero-base check. Re-randomizing with `0`, changing a message, and
  verifying under another key all give rejection. With the zero pairing every pair with a nonzero
  base is accepted, so the nondegeneracy hypothesis of `verify_iff_eq_sign` cannot be dropped.
* `unlinkable_ps7`: the hypotheses of `map_rerand_eq_map_rerand` are met by `ps7`, so two
  concrete signatures on the same message have the same distribution after re-randomization.
* Word-level codec checks (`scalarModDecoder`, `isMsgVector`, `decodeMsgVector`, `bitsPairDecoder`),
  constant-group nonvacuity of `PSAssumptionHard` (`not_psAssumptionHard_const`), and word-level
  `psVectorVerify`, `psVectorSign`, and `psVectorRerand` positive/negative regression tests over
  `biDecodablePrimePairing` and the shared cofactor-2 fixture `cofactor2PairingFamily` covering
  honest verification, honest signing and rerandomization (including `r = 0`, `q = 2`, and zero
  second signature component `σ₂ = 0`), universal torsion/zero-key rejection, shifted-key cross-key
  substitution rejection, non-canonical `G₁`/`G₀` word rejection, partial-key slot-0 torsion and
  identity rejection, zero/out-of-range/aliased/unframed secret-key rejection in `psVectorSign`,
  and identity/non-subgroup/unframed signature rejection in `psVectorRerand`.
-/

public section

namespace CslibFrontierTests.Crypto.PointchevalSandersSig

open Cslib.Crypto.PointchevalSandersSig Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### `q = 7` -/

/-- All groups are `ZMod 7`, the pairing is multiplication and `g₂ = 3`. -/
def ps7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- A key for blocks of two messages. -/
def sk2 : SecretKey 7 2 := ⟨2, ![5, 4]⟩

/-- A key for a single message. -/
def sk1 : SecretKey 7 1 := ⟨2, ![5]⟩

/-- A block of two messages; its signing exponent under `sk2` is `2 + 5 * 3 + 4 * 6 = 6`. -/
def msg : Fin 2 → ZMod 7 := ![3, 6]

/-- The signature on `msg` with base `4`. -/
def sig4 : Sig (ZMod 7) := sign sk2 msg (4 : ZMod 7)

example : sk2.exponent msg = 6 ∧ sig4 = ⟨4, 3⟩ := by decide

/-- Completeness for every nonzero base, for two messages and for every single message. -/
example :
    (∀ h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (sign sk2 msg h)) ∧
      ∀ m h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk1) ![m] (sign sk1 ![m] h) := by
  decide

/-- Re-randomizing by `3` and then by `5` returns the signature, since `5 * 3 = 1`, and every
nonzero re-randomization is accepted. -/
example :
    rerand (5 : ZMod 7) (rerand (3 : ZMod 7) sig4) = sig4 ∧
      ∀ t : ZMod 7, t ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (rerand t sig4) := by
  decide

/-- The accepted signatures on `msg`, exhaustively: the pairs `(a, 6 * a)` with `a ≠ 0`. -/
example : ∀ a b : ZMod 7,
    ps7.Verify (ps7.publicKey sk2) msg ⟨a, b⟩ ↔ a ≠ 0 ∧ b = 6 * a := by
  decide

/-! ### Signing a committed message -/

/-- The signer's reply to the commitment to `msg` with randomness `5`, for the generator `2` of
the first group and the signer's scalar `3`. -/
def blindReply : Sig (ZMod 7) :=
  blindSign sk2.x (2 : ZMod 7) 3 (commit (2 : ZMod 7) (fun i => sk2.y i • (2 : ZMod 7)) 5 msg)

/-- Unblinding gives the honest signature with base `3 • 2`, which is accepted; the reply before
unblinding is rejected. -/
example :
    unblind (5 : ZMod 7) blindReply = sign sk2 msg ((3 : ZMod 7) • (2 : ZMod 7)) ∧
      ps7.Verify (ps7.publicKey sk2) msg (unblind (5 : ZMod 7) blindReply) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) msg blindReply := by
  decide

/-! ### Negative witnesses -/

/-- The pair `(0, 0)` satisfies the pairing equation for every message block and is rejected. -/
example : ∀ m₀ m₁ : ZMod 7,
    ps7.pair 0 ((ps7.publicKey sk2).X + ∑ i, ![m₀, m₁] i • (ps7.publicKey sk2).Y i) =
        ps7.pair 0 ps7.g₂ ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![m₀, m₁] ⟨0, 0⟩ := by
  decide

/-- Re-randomizing with `0`, changing the second message, and verifying under the key of
`⟨3, ![5, 4]⟩` all give rejection. -/
example :
    ¬ ps7.Verify (ps7.publicKey sk2) msg (rerand (0 : ZMod 7) sig4) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![3, 5] sig4 ∧
      ¬ ps7.Verify (ps7.publicKey ⟨3, ![5, 4]⟩) msg sig4 := by
  decide

/-- `ps7` with the zero pairing. -/
def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { ps7 with pair := 0 }

/-- With the zero pairing every pair with a nonzero base is accepted, and the pairing is
degenerate at `g₂`. -/
example :
    (∀ a b : ZMod 7, a ≠ 0 → zeroPairing7.Verify (zeroPairing7.publicKey sk2) msg ⟨a, b⟩) ∧
      ¬ ∀ a : ZMod 7, zeroPairing7.pair a zeroPairing7.g₂ = 0 → a = 0 := by
  decide

/-! ### Unlinkability on a concrete instance -/

/-- The signature on `msg` with base `2`. -/
def sig2 : Sig (ZMod 7) := sign sk2 msg (2 : ZMod 7)

/-- `ps7` meets the hypotheses of `map_rerand_eq_map_rerand`: the pairing is nondegenerate at
`g₂` and `1` generates `ZMod 7`. So `sig4` and `sig2`, two different signatures on `msg`, have the
same distribution after re-randomization by a uniform nonzero scalar. -/
theorem unlinkable_ps7 :
    sig4 ≠ sig2 ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig4) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig2) := by
  refine ⟨by decide, ?_⟩
  refine ps7.map_rerand_eq_map_rerand (g₁ := (1 : ZMod 7)) (by decide)
    (fun a => ⟨a, by rw [smul_eq_mul, mul_one]⟩) sk2 msg ?_ ?_
  · exact ps7.verify_sign sk2 msg (by decide)
  · exact ps7.verify_sign sk2 msg (by decide)

section PointchevalSandersSigSecurity

open Cslib Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete word-codec and arithmetic checks -/

/-- `scalarModDecoder 7` accepts canonical residues in `0..6` and rejects out-of-range (`7`) and
non-canonical (`[false]`, whose `ofBits [false] = 0` differs from `encNat 0 = []`) words. -/
example :
    scalarModDecoder 7 (encNat 3) = some (3 : ZMod 7) ∧
    scalarModDecoder 7 (encNat 7) = none ∧
    scalarModDecoder 7 [false] = none := by
  decide

/-! ### Nonvacuity of `PSAssumptionHard` -/

/-- `PSAssumptionHard` fails for every fixed pairing group description `d`: the zero-query
adversary breaks the assumption with probability `1 / q` via
`PSAssumptionHard.negligible_expected_inv_order`. -/
private theorem not_psAssumptionHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ PSAssumptionHard P fun _ => PMF.pure d := by
  intro hHard
  have hneg : Negligible fun _ : ℕ => (P.G₀.order d : ℝ≥0)⁻¹ := by
    refine hHard.negligible_expected_inv_order.congr fun n => ?_
    simp [PMF.pure_apply]
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    hneg

end PointchevalSandersSigSecurity

section PointchevalSandersSigWordValidation

open Cslib Cslib.Crypto Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing
  (Cofactor2OddPrime biDecodablePrimePairing cofactor2PairingFamily cofactor2ShiftedWord
    cofactor2ShiftedWord_spec cofactor2TorsionWord cofactor2TorsionWord_spec d7)

/-! ### Positive and negative `psVectorVerify` checks on `biDecodablePrimePairing` (`q = 7`) -/

/-- On `biDecodablePrimePairing` at `d7`, `psVectorVerify` accepts the honest nonzero key
`pk = (2, [5, 4])`, message `![3, 6]`, and signature `(4, 3)`, and rejects a modified message,
the identity signature base `σ₁ = 0`, an identity `X = 0` or `Y 0 = 0` key component, and
non-canonical `G₁` words (`Nat.bits 8` and `[true, false]`). -/
example :
    let pkHonest : PublicKey (ZMod 7) 2 := ⟨2, ![5, 4]⟩
    let pkWord := encPKPayload
      (biDecodablePrimePairing.G₁.encode d7 pkHonest.X,
        List.ofFn fun i => biDecodablePrimePairing.G₁.encode d7 (pkHonest.Y i))
    let sigWord := encProd encBits encBits
      (biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7),
        biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7))
    let sigZero := encProd encBits encBits
      (biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7),
        biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7))
    let pkZeroX := encPKPayload
      (biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7),
        List.ofFn fun i => biDecodablePrimePairing.G₁.encode d7 (pkHonest.Y i))
    let pkZeroY0 := encPKPayload
      (biDecodablePrimePairing.G₁.encode d7 pkHonest.X,
        [biDecodablePrimePairing.G₁.encode d7 (0 : ZMod 7),
          biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)])
    let pkUnreducedX := encPKPayload
      ((8 : ℕ).bits, List.ofFn fun i => biDecodablePrimePairing.G₁.encode d7 (pkHonest.Y i))
    let pkPaddedY0 := encPKPayload
      (biDecodablePrimePairing.G₁.encode d7 pkHonest.X,
        [[true, false], biDecodablePrimePairing.G₁.encode d7 (4 : ZMod 7)])
    psVectorVerify biDecodablePrimePairing d7 2 pkWord (encodeMsgVector msg) sigWord = true ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkWord (encodeMsgVector (q := 7) ![3, 5])
        sigWord = false ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkWord (encodeMsgVector msg) sigZero = false ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkZeroX (encodeMsgVector msg) sigWord = false ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkZeroY0 (encodeMsgVector msg) sigWord = false ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkUnreducedX (encodeMsgVector msg)
        sigWord = false ∧
      psVectorVerify biDecodablePrimePairing d7 2 pkPaddedY0 (encodeMsgVector msg)
        sigWord = false := by
  intro pkHonest pkWord sigWord sigZero pkZeroX pkZeroY0 pkUnreducedX pkPaddedY0
  have hpos : psVectorVerify biDecodablePrimePairing d7 2 pkWord
      (encodeMsgVector msg) sigWord = true := by
    refine (psVectorVerify_encode_iff biDecodablePrimePairing d7 2 pkHonest msg ⟨4, 3⟩).mpr
      ⟨by decide, fun i => by fin_cases i <;> decide, by decide, ?_⟩
    change ((4 : ZMod 7) * (2 + ∑ i : Fin 2, msg i • pkHonest.Y i)) = (3 : ZMod 7) * 1
    decide
  have hbadMsg : psVectorVerify biDecodablePrimePairing d7 2 pkWord
      (encodeMsgVector (q := 7) ![3, 5]) sigWord = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hp := ((psVectorVerify_encode_iff biDecodablePrimePairing d7 2 pkHonest
      (![3, 5] : Fin 2 → ZMod 7) ⟨4, 3⟩).mp h).2.2.2
    change ((4 : ZMod 7) * (2 + ∑ i : Fin 2, (![3, 5] : Fin 2 → ZMod 7) i • pkHonest.Y i)) =
      (3 : ZMod 7) * 1 at hp
    exact absurd hp (by decide)
  have hbadSig : psVectorVerify biDecodablePrimePairing d7 2 pkWord
      (encodeMsgVector msg) sigZero = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact ((psVectorVerify_encode_iff biDecodablePrimePairing d7 2 pkHonest msg ⟨0, 0⟩).mp
      h).2.2.1 rfl
  have hbadUnred : biDecodablePrimePairing.isElem₁ (d7, (8 : ℕ).bits) = false := by decide
  have hbadPad : biDecodablePrimePairing.isElem₁ (d7, [true, false]) = false := by decide
  refine ⟨hpos, hbadMsg, hbadSig,
    psVectorVerify_eq_false_of_invalid_pk biDecodablePrimePairing d7 2 _ _ _ _
      (Or.inr (Or.inl rfl)),
    psVectorVerify_eq_false_of_invalid_pk biDecodablePrimePairing d7 2 _ _ _ _
      (Or.inr (Or.inr ⟨_, List.mem_cons_self .., Or.inr rfl⟩)),
    psVectorVerify_eq_false_of_invalid_pk biDecodablePrimePairing d7 2 _ _ _ _ (Or.inl hbadUnred),
    psVectorVerify_eq_false_of_invalid_pk biDecodablePrimePairing d7 2 _ _ _ _
      (Or.inr (Or.inr ⟨[true, false], List.mem_cons_self .., Or.inl hbadPad⟩))⟩

/-- Honest keygen, signing, and rerandomization always pass `psVectorVerify` on any
`BiDecodablePairingGroupFamily`. -/
example (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) {pkWord skWord sigWord rerandWord : List Bool}
    (hkeys : (pkWord, skWord) ∈
      (ProbComp.eval (psVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d))
    (hsig : sigWord ∈ (ProbComp.eval
      (psVectorSign P.toDecodablePairingGroupFamily n d r skWord (encodeMsgVector m))).support)
    (hrerand : rerandWord ∈
      (ProbComp.eval (psVectorRerand P.toDecodablePairingGroupFamily n d sigWord)).support) :
    psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ∧
      psVectorVerify P d r pkWord (encodeMsgVector m) rerandWord = true := by
  have h1 := psVectorVerify_sign P n d r hkeys m hsig
  refine ⟨h1, ?_⟩
  simp only [psVectorKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  obtain ⟨x, _, ys, _, rfl, -⟩ := hkeys
  let pk : PublicKey (P.G₁.Carrier d) r :=
    ⟨(x : ZMod (P.G₀.order d)) • P.G₁.generator d,
      fun i => (ys i : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
  exact psVectorVerify_rerand P n d r pk m h1 hrerand

/-! ### Cofactor-2 `BiDecodablePairingGroupFamily` regression suite -/

/-- Regression 1: on `cofactor2PairingFamily`, `psVectorVerify` rejects both the non-identity
torsion key `(q.bits, replicate r q.bits)` and the canonical zero key `(encode₁ d 0, replicate r
(encode₁ d 0))` on the universal forgery `(encode₀ d 1, encode₀ d 0)` (and every message/sig). -/
example (d : Cofactor2OddPrime) (r : ℕ) (m : Fin r → ZMod d.val) :
    let pkTwist := encPKPayload (cofactor2TorsionWord d, List.replicate r (cofactor2TorsionWord d))
    let pkZero := encPKPayload
      (cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val),
        List.replicate r (cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val)))
    let sig := encProd encBits encBits
      (cofactor2PairingFamily.G₀.encode d (1 : ZMod d.val),
        cofactor2PairingFamily.G₀.encode d (0 : ZMod d.val))
    cofactor2TorsionWord d ≠ cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      psVectorVerify cofactor2PairingFamily d r pkTwist (encodeMsgVector m) sig = false ∧
      psVectorVerify cofactor2PairingFamily d r pkZero (encodeMsgVector m) sig = false := by
  have hspec := cofactor2TorsionWord_spec d
  exact ⟨hspec.1, hspec.2,
    psVectorVerify_eq_false_of_invalid_pk cofactor2PairingFamily d r _ _ _ _ (Or.inl hspec.2),
    psVectorVerify_eq_false_of_invalid_pk cofactor2PairingFamily d r _ _ _ _ (Or.inr (Or.inl rfl))⟩

/-- Regression 2: on `cofactor2PairingFamily`, an honest nonzero key `(X, Y)` accepts its honest
signature, while replacing every component by non-subgroup `cofactor2ShiftedWord` produces a
distinct key rejected by `psVectorVerify` on every `(msgWord, sigWord)`. -/
example (d : Cofactor2OddPrime) (r : ℕ) (X : ZMod d.val) (Y : Fin r → ZMod d.val)
    (hX : X ≠ 0) (hY : ∀ i, Y i ≠ 0) (m : Fin r → ZMod d.val) (msgWord sigWord : List Bool) :
    let pkHonest := encPKPayload
      (cofactor2PairingFamily.G₁.encode d X,
        List.ofFn fun i => cofactor2PairingFamily.G₁.encode d (Y i))
    let pkShift := encPKPayload
      (cofactor2ShiftedWord d X, List.ofFn fun i => cofactor2ShiftedWord d (Y i))
    let sk : SecretKey d.val r := ⟨X, Y⟩
    let honestSig := sign sk m (1 : ZMod d.val)
    let honestSigWord := encProd encBits encBits
      (cofactor2PairingFamily.G₀.encode d honestSig.σ₁,
        cofactor2PairingFamily.G₀.encode d honestSig.σ₂)
    pkShift ≠ pkHonest ∧
      cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d X) = false ∧
      (∀ i : Fin r, cofactor2PairingFamily.isElem₁ (d, cofactor2ShiftedWord d (Y i)) = false) ∧
      psVectorVerify cofactor2PairingFamily d r pkHonest (encodeMsgVector m) honestSigWord = true ∧
      psVectorVerify cofactor2PairingFamily d r pkShift msgWord sigWord = false := by
  have : Fact d.val.Prime := ⟨d.property.1⟩
  have hXs := cofactor2ShiftedWord_spec d X
  have hne : encPKPayload
        (cofactor2ShiftedWord d X, List.ofFn fun i => cofactor2ShiftedWord d (Y i)) ≠
      encPKPayload (cofactor2PairingFamily.G₁.encode d X,
        List.ofFn fun i => cofactor2PairingFamily.G₁.encode d (Y i)) := fun h =>
    hXs.1 (congrArg Prod.fst (encPKPayload.injective h))
  let sk : SecretKey d.val r := ⟨X, Y⟩
  let pk := (toPSParams cofactor2PairingFamily.toPairingGroupFamily d).publicKey sk
  let s := sign sk m (cofactor2PairingFamily.G₀.generator d)
  have h0 := (psVectorVerify_encode_iff cofactor2PairingFamily d r pk m s).mpr
    ⟨smul_ne_zero hX (cofactor2PairingFamily.G₁.generator_ne_zero d),
      fun i => smul_ne_zero (hY i) (cofactor2PairingFamily.G₁.generator_ne_zero d),
      (toPSParams cofactor2PairingFamily.toPairingGroupFamily d).verify_sign sk m
        (cofactor2PairingFamily.G₀.generator_ne_zero d)⟩
  have hhonest : psVectorVerify cofactor2PairingFamily d r
      (encPKPayload (cofactor2PairingFamily.G₁.encode d X,
        List.ofFn fun i => cofactor2PairingFamily.G₁.encode d (Y i)))
      (encodeMsgVector m)
      (encProd encBits encBits
        (cofactor2PairingFamily.G₀.encode d (sign (G₁ := ZMod d.val) ⟨X, Y⟩ m 1).σ₁,
          cofactor2PairingFamily.G₀.encode d (sign (G₁ := ZMod d.val) ⟨X, Y⟩ m 1).σ₂)) =
      true := by
    change psVectorVerify cofactor2PairingFamily d r
      (encPKPayload (cofactor2PairingFamily.G₁.encode d (X * (1 : ZMod d.val)),
        List.ofFn fun i => cofactor2PairingFamily.G₁.encode d (Y i * (1 : ZMod d.val))))
      (encodeMsgVector m)
      (encProd encBits encBits
        (cofactor2PairingFamily.G₀.encode d (sign (G₁ := ZMod d.val) ⟨X, Y⟩ m 1).σ₁,
          cofactor2PairingFamily.G₀.encode d (sign (G₁ := ZMod d.val) ⟨X, Y⟩ m 1).σ₂)) =
      true at h0
    simpa only [mul_one] using h0
  exact ⟨hne, hXs.2, fun i => (cofactor2ShiftedWord_spec d (Y i)).2, hhonest,
    psVectorVerify_eq_false_of_invalid_pk cofactor2PairingFamily d r _ _ _ _ (Or.inl hXs.2)⟩

/-- Regression 3: on `cofactor2PairingFamily`, even with honest nonzero `X` and `Ytail`,
replacing only `yWords[0]` by either non-identity torsion `cofactor2TorsionWord d` or identity
`encode₁ d 0` causes `psVectorVerify` to reject every `(msgWord, sigWord)`. -/
example (d : Cofactor2OddPrime) (r' : ℕ) (X : ZMod d.val) (Ytail : Fin r' → ZMod d.val)
    (msgWord sigWord : List Bool) :
    let tailWords := List.ofFn fun i => cofactor2PairingFamily.G₁.encode d (Ytail i)
    let pkPartialTorsion := encPKPayload
      (cofactor2PairingFamily.G₁.encode d X, cofactor2TorsionWord d :: tailWords)
    let pkPartialZero := encPKPayload
      (cofactor2PairingFamily.G₁.encode d X,
        cofactor2PairingFamily.G₁.encode d (0 : ZMod d.val) :: tailWords)
    cofactor2PairingFamily.isElem₁ (d, cofactor2TorsionWord d) = false ∧
      psVectorVerify cofactor2PairingFamily d (r' + 1) pkPartialTorsion msgWord sigWord = false ∧
      psVectorVerify cofactor2PairingFamily d (r' + 1) pkPartialZero msgWord sigWord = false :=
  ⟨(cofactor2TorsionWord_spec d).2,
    psVectorVerify_eq_false_of_invalid_pk cofactor2PairingFamily d (r' + 1) _ _ _ _
      (Or.inr (Or.inr
        ⟨cofactor2TorsionWord d, List.mem_cons_self .., Or.inl (cofactor2TorsionWord_spec d).2⟩)),
    psVectorVerify_eq_false_of_invalid_pk cofactor2PairingFamily d (r' + 1) _ _ _ _
      (Or.inr (Or.inr ⟨_, List.mem_cons_self .., Or.inr rfl⟩))⟩

/-! ### `psVectorSign` and `psVectorRerand` input-validation regressions -/

/-- Regression 4a: `psVectorSign` fails closed with `pure []` on all-zero secret keys, aliased
out-of-range scalars `xNat + k * q` (`k ≥ 1`), partial-zero or `≥ q` `y` scalars, wrong-length
`yNats`, and non-canonically framed `skWord = []`. -/
example (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (xNat k : ℕ) (hk : 1 ≤ k) (yNats : List ℕ) (msgWord : List Bool) :
    let q := P.G₀.order d
    let skZero := encProd encNat (encList encNat) (0, List.replicate r 0)
    let skAlias := encProd encNat (encList encNat) (xNat + k * q, yNats)
    let skPartialZero := encProd encNat (encList encNat) (1, 0 :: List.replicate r 1)
    let skOutOfRangeY := encProd encNat (encList encNat) (1, q :: List.replicate r 1)
    let skGood := encProd encNat (encList encNat) (1, List.replicate r 1)
    psVectorSign P n d r skZero msgWord = pure [] ∧
      psVectorSign P n d r skAlias msgWord = pure [] ∧
      psVectorSign P n d (r + 1) skPartialZero msgWord = pure [] ∧
      psVectorSign P n d (r + 1) skOutOfRangeY msgWord = pure [] ∧
      psVectorSign P n d (r + 1) skGood msgWord = pure [] ∧
      psVectorSign P n d r [] msgWord = pure [] := by
  have hnil : ∀ x y, skPayloadDecoder.decode [] = some (x, y) → False := fun x y h => by
    have heq := (skPayloadDecoder.decode_eq_some_iff [] (x, y)).mp h
    have hlen : 0 < (encProd encNat (encList encNat) (x, y)).length := by
      simp only [encProd_apply, List.length_append]
      have hdel : 0 < (delimit (encNat x)).length := by simp [delimit]
      omega
    rw [heq] at hlen
    exact Nat.lt_irrefl 0 hlen
  refine ⟨
    psVectorSign_eq_pure_nil_of_invalid_sk P n d r _ msgWord fun x y h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl h.1.symm,
    psVectorSign_eq_pure_nil_of_invalid_sk P n d r _ msgWord fun x y h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl (by nlinarith [h.1])),
    psVectorSign_eq_pure_nil_of_invalid_sk P n d (r + 1) _ msgWord fun x y h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨0, h.2 ▸ List.mem_cons_self .., Or.inl rfl⟩)),
    psVectorSign_eq_pure_nil_of_invalid_sk P n d (r + 1) _ msgWord fun x y h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr ⟨P.G₀.order d, h.2 ▸ List.mem_cons_self .., Or.inr le_rfl⟩)),
    psVectorSign_eq_pure_nil_of_invalid_sk P n d (r + 1) _ msgWord fun x y h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inl (by simp [← h.2]))),
    psVectorSign_eq_pure_nil_of_invalid_sk P n d r [] msgWord fun x y h => (hnil x y h).elim⟩

/-- Regression 4b: on any canonical nonzero secret key `(1, replicate r 1)`, `psVectorSign` emits
non-empty signatures accepted by `psVectorVerify`, separating canonical keys from rejected aliased
keys `(1 + k * q, replicate r 1)` (`k ≥ 1`). -/
example (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (m : Fin r → ZMod (P.G₀.order d)) :
    let skGood := encProd encNat (encList encNat) (1, List.replicate r 1)
    let pkGood := encPKPayload
      (P.G₁.encode d (P.G₁.generator d), List.replicate r (P.G₁.encode d (P.G₁.generator d)))
    ∃ sig ∈ (ProbComp.eval
        (psVectorSign P.toDecodablePairingGroupFamily n d r skGood (encodeMsgVector m))).support,
      sig ≠ [] ∧ psVectorVerify P d r pkGood (encodeMsgVector m) sig = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq2 : 2 ≤ P.G₀.order d := hprime.out.two_le
  obtain ⟨u, hu⟩ := (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).support_nonempty
  have hunz : (u : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hu
  let sk : SecretKey (P.G₀.order d) r := ⟨1, fun _ => 1⟩
  let pk := (toPSParams P.toPairingGroupFamily d).publicKey sk
  have h1 : decide (0 < 1) = true ∧ decide (1 < P.G₀.order d) = true :=
    ⟨by decide, decide_eq_true (by omega)⟩
  have hallY : (List.replicate r 1).all
      (fun y => decide (0 < y) && decide (y < P.G₀.order d)) = true := by
    simp only [List.all_eq_true, List.mem_replicate, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨_, rfl⟩
    omega
  have hexp : (1 + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d)
      (List.ofFn fun i => (m i).val) (List.replicate r 1)) % P.G₀.order d =
      (sk.exponent m).val := by
    have hrep : List.replicate r 1 = List.ofFn fun _ : Fin r => (1 : ZMod (P.G₀.order d)).val := by
      simp only [ZMod.val_one, List.ofFn_const]
    rw [hrep, show (1 : ℕ) = (1 : ZMod (P.G₀.order d)).val from (ZMod.val_one _).symm,
      PrimeOrderGroupFamily.dotProductNat_ofFn_val, ← ZMod.val_add]
    congr 1
    simp only [sk, SecretKey.exponent, dotProduct]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hsigMem : encProd encBits encBits
      (P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₀.encode d (sk.exponent m • ((u : ZMod (P.G₀.order d)) • P.G₀.generator d))) ∈
      (ProbComp.eval (psVectorSign P.toDecodablePairingGroupFamily n d r
        (encProd encNat (encList encNat) (1, List.replicate r 1))
        (encodeMsgVector m))).support := by
    simp only [psVectorSign, skPayloadDecoder.decode_enc, natListDecoder.decode_enc,
      encodeMsgVector, List.length_replicate, List.length_ofFn, beq_self_eq_true, h1.1, h1.2,
      hallY, list_ofFn_zmodVal_all_lt m, Bool.and_self, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨u, hu, by simp only [P.G₀.smul_encode, hexp, ZMod.natCast_zmod_val]⟩
  refine ⟨_, hsigMem, fun h0 => ?_, ?_⟩
  · let hEnc := P.G₀.encode d ((u : ZMod (P.G₀.order d)) • P.G₀.generator d)
    have hlen : 0 < (encProd encBits encBits
        (hEnc,
          P.G₀.encode d (sk.exponent m • ((u : ZMod (P.G₀.order d)) •
            P.G₀.generator d)))).length := by
      simp only [encProd_apply, encBits_apply, List.length_append]
      have hdel : 0 < (delimit hEnc).length := by simp [delimit]
      omega
    rw [h0] at hlen
    exact Nat.lt_irrefl 0 hlen
  · have hver := (psVectorVerify_encode_iff P d r pk m
      (sign sk m ((u : ZMod (P.G₀.order d)) • P.G₀.generator d))).mpr
      ⟨by simpa [pk, Params.publicKey, toPSParams, sk] using P.G₁.generator_ne_zero d,
       fun i => by simpa [pk, Params.publicKey, toPSParams, sk] using P.G₁.generator_ne_zero d,
       (toPSParams P.toPairingGroupFamily d).verify_sign sk m
         (smul_ne_zero hunz (P.G₀.generator_ne_zero d))⟩
    simpa only [pk, Params.publicKey, toPSParams, sk, one_smul, List.ofFn_const, sign] using hver

/-- Regression 5: `psVectorRerand` fails closed with `pure []` on identity signatures
`(encode₀ 0, s2)`, empty/unframed words `[]`, non-subgroup cofactor-2 torsion and shifted words in
either signature slot, and non-canonical `G₀` words on `biDecodablePrimePairing`, while still
accepting and preserving verification of an honest signature whose second component is `0`
(`σ₁ ≠ 0`, `σ₂ = 0`). -/
example (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (s2Word : List Bool)
    (dc : Cofactor2OddPrime) (u : ZMod dc.val) :
    let sigId := encProd encBits encBits (P.G₀.encode d 0, s2Word)
    let sigTorsion1 := encProd encBits encBits
      (cofactor2TorsionWord dc, cofactor2PairingFamily.G₀.encode dc (1 : ZMod dc.val))
    let sigShifted2 := encProd encBits encBits
      (cofactor2PairingFamily.G₀.encode dc (1 : ZMod dc.val), cofactor2ShiftedWord dc u)
    let sigUnred1 := encProd encBits encBits
      ((8 : ℕ).bits, biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7))
    let sigPad2 := encProd encBits encBits
      (biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7), [true, false])
    psVectorRerand P n d sigId = pure [] ∧
      psVectorRerand P n d [] = pure [] ∧
      psVectorRerand cofactor2PairingFamily.toDecodablePairingGroupFamily n dc sigTorsion1 =
        pure [] ∧
      psVectorRerand cofactor2PairingFamily.toDecodablePairingGroupFamily n dc sigShifted2 =
        pure [] ∧
      psVectorRerand biDecodablePrimePairing.toDecodablePairingGroupFamily n d7 sigUnred1 =
        pure [] ∧
      psVectorRerand biDecodablePrimePairing.toDecodablePairingGroupFamily n d7 sigPad2 =
        pure [] := by
  have hnil : ∀ s1 s2, bitsPairDecoder.decode [] = some (s1, s2) → False := fun s1 s2 h => by
    have heq := (bitsPairDecoder.decode_eq_some_iff [] (s1, s2)).mp h
    have hlen : 0 < (encProd encBits encBits (s1, s2)).length := by
      simp only [encProd_apply, encBits_apply, List.length_append]
      have hdel : 0 < (delimit s1).length := by simp [delimit]
      omega
    rw [heq] at hlen
    exact Nat.lt_irrefl 0 hlen
  have hbadUnred : biDecodablePrimePairing.isElem₀ (d7, (8 : ℕ).bits) = false := by decide
  have hbadPad : biDecodablePrimePairing.isElem₀ (d7, [true, false]) = false := by decide
  refine ⟨
    psVectorRerand_eq_pure_nil_of_invalid_sig P n d
      (encProd encBits encBits (P.G₀.encode d 0, s2Word)) fun _ _ h => by
      simp only [bitsPairDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inr h.1.symm),
    psVectorRerand_eq_pure_nil_of_invalid_sig P n d [] fun s1 s2 h => (hnil s1 s2 h).elim,
    psVectorRerand_eq_pure_nil_of_invalid_sig
      cofactor2PairingFamily.toDecodablePairingGroupFamily n dc
      (encProd encBits encBits
        (cofactor2TorsionWord dc, cofactor2PairingFamily.G₀.encode dc (1 : ZMod dc.val)))
      fun _ _ h => by
      simp only [bitsPairDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl (h.1 ▸ (cofactor2TorsionWord_spec dc).2),
    psVectorRerand_eq_pure_nil_of_invalid_sig
      cofactor2PairingFamily.toDecodablePairingGroupFamily n dc
      (encProd encBits encBits
        (cofactor2PairingFamily.G₀.encode dc (1 : ZMod dc.val), cofactor2ShiftedWord dc u))
      fun _ _ h => by
      simp only [bitsPairDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl (h.2 ▸ (cofactor2ShiftedWord_spec dc u).2)),
    psVectorRerand_eq_pure_nil_of_invalid_sig
      biDecodablePrimePairing.toDecodablePairingGroupFamily n d7
      (encProd encBits encBits
        ((8 : ℕ).bits, biDecodablePrimePairing.G₀.encode d7 (3 : ZMod 7)))
      fun _ _ h => by
      simp only [bitsPairDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl (h.1 ▸ hbadUnred),
    psVectorRerand_eq_pure_nil_of_invalid_sig
      biDecodablePrimePairing.toDecodablePairingGroupFamily n d7
      (encProd encBits encBits
        (biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7), [true, false]))
      fun _ _ h => by
      simp only [bitsPairDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl (h.2 ▸ hbadPad))⟩

/-- Regression 6: on `biDecodablePrimePairing` at `d7`, an honest signature `(4, 0)` on `![1, 0]`
under `pk = (2, [5, 4])` (where `2 + 5 * 1 + 4 * 0 = 0` in `ZMod 7`, so `σ₂ = 0` while `σ₁ ≠ 0`)
passes `psVectorVerify` and remains valid after `psVectorRerand`; at the edge prime `q = 2` and
`r = 0`, `psVectorSign` rejects `(0, [])`, `(2, [])`, and out-of-range message `[2]` (at `r = 1`)
with `pure []`. -/
example (n : ℕ) {rerandWord : List Bool}
    (hrerand : rerandWord ∈ (ProbComp.eval (psVectorRerand
      biDecodablePrimePairing.toDecodablePairingGroupFamily n d7
      (encProd encBits encBits
        (biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7),
          biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7))))).support) :
    let pkHonest : PublicKey (ZMod 7) 2 := ⟨2, ![5, 4]⟩
    let pkWord := encPKPayload
      (biDecodablePrimePairing.G₁.encode d7 pkHonest.X,
        List.ofFn fun i => biDecodablePrimePairing.G₁.encode d7 (pkHonest.Y i))
    let mZeroExp : Fin 2 → ZMod 7 := ![1, 0]
    let d2 : CslibFrontierTests.Crypto.PrimeFieldGroups.PrimeDesc := ⟨2, Nat.prime_two⟩
    psVectorVerify biDecodablePrimePairing d7 2 pkWord (encodeMsgVector mZeroExp) rerandWord =
        true ∧
      psVectorSign biDecodablePrimePairing.toDecodablePairingGroupFamily n d2 0
        (encProd encNat (encList encNat) (0, [])) (encList encNat []) = pure [] ∧
      psVectorSign biDecodablePrimePairing.toDecodablePairingGroupFamily n d2 0
        (encProd encNat (encList encNat) (2, [])) (encList encNat []) = pure [] ∧
      psVectorSign biDecodablePrimePairing.toDecodablePairingGroupFamily n d2 1
        (encProd encNat (encList encNat) (1, [1])) (encList encNat [2]) = pure [] := by
  intro pkHonest pkWord mZeroExp d2
  have hver0 : psVectorVerify biDecodablePrimePairing d7 2 pkWord (encodeMsgVector mZeroExp)
      (encProd encBits encBits
        (biDecodablePrimePairing.G₀.encode d7 (4 : ZMod 7),
          biDecodablePrimePairing.G₀.encode d7 (0 : ZMod 7))) = true := by
    refine (psVectorVerify_encode_iff biDecodablePrimePairing d7 2 pkHonest mZeroExp ⟨4, 0⟩).mpr
      ⟨by decide, fun i => by fin_cases i <;> decide, by decide, ?_⟩
    change ((4 : ZMod 7) * (2 + ∑ i : Fin 2, mZeroExp i • pkHonest.Y i)) = (0 : ZMod 7) * 1
    decide
  refine ⟨psVectorVerify_rerand biDecodablePrimePairing n d7 2 pkHonest mZeroExp hver0 hrerand,
    psVectorSign_eq_pure_nil_of_invalid_sk
      biDecodablePrimePairing.toDecodablePairingGroupFamily n d2 0
      (encProd encNat (encList encNat) (0, [])) (encList encNat []) fun _ _ h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl h.1.symm,
    psVectorSign_eq_pure_nil_of_invalid_sk
      biDecodablePrimePairing.toDecodablePairingGroupFamily n d2 0
      (encProd encNat (encList encNat) (2, [])) (encList encNat []) fun _ _ h => by
      simp only [skPayloadDecoder.decode_enc, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr (Or.inl (h.1 ▸ le_rfl)), ?_⟩
  simp only [psVectorSign, skPayloadDecoder.decode_enc, natListDecoder.decode_enc]
  rfl

end PointchevalSandersSigWordValidation

end CslibFrontierTests.Crypto.PointchevalSandersSig
