/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Diffie–Hellman OPRF protocols (`OPRF1` and `OPRF2`)

Building on `CslibFrontier/Crypto/Protocols/OPRF/DiffieHellman.lean`, this module formalizes the
fair-coin word-level interactive algorithms for Protocols `OPRF1` and `OPRF2` of [BonehShoup2023],
Section 11.6.3 (pp. 454–456, eq. (11.21) and Remark 11.3) over a
`DecodablePrimeOrderGroupFamily`:

* **Invertible blinding exponents (`expToUnit`, `invExpNat`):** reuses
  `PrimeOrderGroupFamily.sampleNonzeroExp` to draw a guaranteed nonzero exponent `1 ≤ r < q`
  within statistical distance `1 / 2 ^ n` of uniform units `(ZMod q)ˣ`, and unblinds with
  `BinaryGcd.modInv r q` in polynomial time.
* **Key generation, blinding, subgroup-validating sender evaluation, and unblinding:**
  `oprfKeyGenWord` (drawing guaranteed nonzero keys via `F.sampleNonzeroExp`), `oprfBlind1Word`,
  `oprfBlind2Word`, `oprfSenderEvalWord`, `oprfUnblind1Word`, and `oprfUnblind2Word` (all
  validating canonical group membership via `F.isElem` and nonzero keys/blinding exponents
  modulo `F.order d`, returning `Option` on invalid inputs, following Remark 11.3 on p. 456), all
  with uniform strict-PPT / polynomial-time certificates.
* **Correctness and unconditional request privacy:** every honest execution of `OPRF1` or `OPRF2`
  recovers `F.encode d (k • h)` (`oprfUnblind1Word_eval_blind1`, `oprfUnblind2Word_eval_blind2`).
  The receiver's blinded request word in `OPRF1` (for nonzero hashed inputs `h₀, h₁ ≠ 0`) and in
  `OPRF2` (for arbitrary `h₀, h₁`) is statistically blinded within `2 / 2 ^ n`
  (`oprf1_receiver_blindness`, `oprf2_receiver_blindness`), and against any arbitrary word-level
  `OPRF2` sender `senderReply : List Bool → List Bool` (which may selectively answer honestly,
  deviate within the subgroup, or emit malformed/non-subgroup words), running `oprfBlind2Word`
  followed by validated `oprfUnblind2Word` on `senderReply st.requestWord` is within `2 / 2 ^ n`
  of the joint ideal law (`oprf2_deviating_sender_joint`), lifting the exact `PMF` laws of
  `DiffieHellman.lean` to validated fair-coin bit strings.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.expToUnit`, `Cslib.Crypto.Protocols.OPRF.invExpNat`:
  unit interpretation and modular inversion mod `q`.
* `Cslib.Crypto.Protocols.OPRF.OPRFKeyPair`, `Cslib.Crypto.Protocols.OPRF.encOPRFKeyPair`,
  `Cslib.Crypto.Protocols.OPRF.OPRF1BlindState`, `Cslib.Crypto.Protocols.OPRF.encOPRF1BlindState`,
  `Cslib.Crypto.Protocols.OPRF.OPRF2BlindState`, `Cslib.Crypto.Protocols.OPRF.encOPRF2BlindState`:
  wire and state records with `enc_structure` layouts.
* `Cslib.Crypto.Protocols.OPRF.oprfKeyGenWord`, `Cslib.Crypto.Protocols.OPRF.oprfBlind1Word`,
  `Cslib.Crypto.Protocols.OPRF.oprfBlind2Word`, `Cslib.Crypto.Protocols.OPRF.oprfSenderEvalWord`,
  `Cslib.Crypto.Protocols.OPRF.oprfUnblind1Word`, `Cslib.Crypto.Protocols.OPRF.oprfUnblind2Word`:
  fair-coin word-level protocol algorithms.

## Main results

* `Cslib.Crypto.Protocols.OPRF.mem_support_oprfKeyGenWord`,
  `Cslib.Crypto.Protocols.OPRF.zero_not_mem_support_oprfKeyGenWord`: nonzero-key support
  guarantees for `oprfKeyGenWord`.
* `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfKeyGenWord`,
  `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfBlind1Word`,
  `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfBlind2Word`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfSenderEvalWord`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfUnblind1Word`,
  `Cslib.Crypto.Protocols.OPRF.computableInPolyTime_oprfUnblind2Word`: efficiency certificates.
* `Cslib.Crypto.Protocols.OPRF.oprfUnblind1Word_eval_blind1`,
  `Cslib.Crypto.Protocols.OPRF.oprfUnblind2Word_eval_blind2`: word-level correctness.
* `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`,
  `Cslib.Crypto.Protocols.OPRF.oprf2_receiver_blindness`,
  `Cslib.Crypto.Protocols.OPRF.oprf2_deviating_sender_joint`: fair-coin statistical privacy bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), `OPRF1`, `OPRF2`, Remark 11.3,
  pp. 454–456).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Invertible exponent sampling and modular inversion -/

/-- Interpret a natural number `r` as a unit in `(ZMod q)ˣ`, returning `1` if `¬ q.Prime` or
`r ≡ 0 [MOD q]`. -/
@[expose] def expToUnit (q r : ℕ) : (ZMod q)ˣ :=
  if h : q.Prime ∧ (r : ZMod q) ≠ 0 then
    letI : Fact q.Prime := ⟨h.1⟩
    Units.mk0 (r : ZMod q) h.2
  else 1

/-- When `q` is prime and `(r : ZMod q) ≠ 0`, `expToUnit q r` coerces back to `(r : ZMod q)`. -/
@[simp] theorem coe_expToUnit_of_ne_zero {q r : ℕ} [Fact q.Prime] (h : (r : ZMod q) ≠ 0) :
    ((expToUnit q r : (ZMod q)ˣ) : ZMod q) = (r : ZMod q) := by
  simp [expToUnit, Fact.out, h]

private theorem map_expToUnit_sampleNonzeroExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    (ProbComp.eval (F.sampleNonzeroExp n d)).map (expToUnit (F.order d)) =
      ProbComp.eval (F.sampleNonzeroExpUnit n d) := by
  simp only [PrimeOrderGroupFamily.sampleNonzeroExpUnit, ProbComp.eval_map]
  refine congrArg (fun f => PMF.map f (ProbComp.eval (F.sampleNonzeroExp n d))) (funext fun r => ?_)
  by_cases h : (r : ZMod (F.order d)) = 0 <;> simp [expToUnit, F.prime_order d, h]

private theorem closeTo_sampleNonzeroExp_expToUnit (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (F.order d))ˣ)
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (expToUnit (F.order d)))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [map_expToUnit_sampleNonzeroExp]
  exact F.closeTo_sampleNonzeroExpUnit n d

/-- Polynomial-time modular inverse of natural-number exponent `r` modulo `F.order d`. -/
@[expose] def invExpNat (F : PrimeOrderGroupFamily) (d : F.Desc) (r : ℕ) : ℕ :=
  BinaryGcd.modInv r (F.order d)

/-- On any `r` with `(r : ZMod (F.order d)) ≠ 0`, `invExpNat F d r` computes the inverse
`(r : ZMod (F.order d))⁻¹` in `ZMod (F.order d)`. -/
@[simp] theorem natCast_invExpNat {F : PrimeOrderGroupFamily} {d : F.Desc} {r : ℕ}
    (hr : (r : ZMod (F.order d)) ≠ 0) :
    (invExpNat F d r : ZMod (F.order d)) = (r : ZMod (F.order d))⁻¹ := by
  have hp := F.prime_order d
  have hndvd : ¬ F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).not.mp hr
  have hcop : Nat.Coprime r (F.order d) := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [invExpNat, BinaryGcd.modInv_eq_zmod_inv_val hp.pos hcop, ZMod.natCast_zmod_val]

/-- `invExpNat` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_invExpNat {F : PrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → F.Desc} {r : γ → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hr : ComputableInPolyTime r encIn encNat) :
    ComputableInPolyTime (fun a => invExpNat F (d a) (r a)) encIn encNat :=
  hr.binary_modInv' (F.computableInPolyTime_order.comp hd)

/-! ### Word-level OPRF1 and OPRF2 protocols -/

/-- A sender key pair in `OPRF2`: the secret key exponent `k` and public key word
`F.encode d (k • F.generator d)`. -/
@[ext] structure OPRFKeyPair where
  /-- Secret key exponent `k`. -/
  secretKey : ℕ
  /-- Encoded public key group element `F.encode d (k • g)`. -/
  publicKey : List Bool
  deriving DecidableEq

/-- Encoding of `OPRFKeyPair`: binary secret key `secretKey` followed by `publicKey`. -/
enc_structure encOPRFKeyPair : OPRFKeyPair where
  secretKey : encNat, publicKey : encBits

/-- Receiver blinding state in `OPRF1`: the blinding unit exponent `ρ` and blinded request word
`v = F.encode d (ρ • h)`. -/
@[ext] structure OPRF1BlindState where
  /-- Blinding unit exponent `ρ`. -/
  blindExp : ℕ
  /-- Encoded blinded request word `F.encode d (ρ • h)`. -/
  requestWord : List Bool
  deriving DecidableEq

/-- Encoding of `OPRF1BlindState`: binary `blindExp` followed by `requestWord`. -/
enc_structure encOPRF1BlindState : OPRF1BlindState where
  blindExp : encNat, requestWord : encBits

/-- Receiver blinding state in `OPRF2`: the blinding unit exponent `ρ`, the public-key mask `τ`,
and the blinded request word `v = F.encode d (ρ • h + τ • g)`. -/
@[ext] structure OPRF2BlindState where
  /-- Blinding unit exponent `ρ`. -/
  blindExp : ℕ
  /-- Additive mask exponent `τ`. -/
  maskExp : ℕ
  /-- Encoded blinded request word `F.encode d (ρ • h + τ • g)`. -/
  requestWord : List Bool
  deriving DecidableEq

/-- Encoding of `OPRF2BlindState`: binary `blindExp`, binary `maskExp`, and `requestWord`. -/
enc_structure encOPRF2BlindState : OPRF2BlindState where
  blindExp : encNat, maskExp : encNat, requestWord : encBits

/-- Sample an `OPRF2` key pair `(k, F.encode d ((k : ZMod (F.order d)) • F.generator d))` using
`F.sampleNonzeroExp n d`, guaranteeing `1 ≤ k < F.order d` and a non-identity public key
`pk ≠ F.encode d 0`. -/
@[expose] noncomputable def oprfKeyGenWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp OPRFKeyPair :=
  (fun k => ⟨k, F.smul (d, k, F.encode d (F.generator d))⟩) <$> F.sampleNonzeroExp n d

/-- Every key pair in the support of `oprfKeyGenWord` has a nonzero secret key
`1 ≤ kp.secretKey < F.order d` and a canonical non-identity public key
`kp.publicKey = F.encode d ((kp.secretKey : ZMod (F.order d)) • F.generator d) ≠ F.encode d 0`. -/
theorem mem_support_oprfKeyGenWord {F : PrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {kp : OPRFKeyPair} (hkp : kp ∈ (ProbComp.eval (oprfKeyGenWord F n d)).support) :
    1 ≤ kp.secretKey ∧ kp.secretKey < F.order d ∧
      (kp.secretKey : ZMod (F.order d)) ≠ 0 ∧
      kp.publicKey = F.encode d ((kp.secretKey : ZMod (F.order d)) • F.generator d) ∧
      kp.publicKey ≠ F.encode d 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfKeyGenWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨k, hksup, rfl⟩ := hkp
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d hksup
  have hkne := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hksup
  refine ⟨h1, hlt, hkne, F.smul_encode d k (F.generator d), fun h0 => ?_⟩
  rw [F.smul_encode] at h0
  exact smul_ne_zero hkne (F.generator_ne_zero d) (F.encode_injective d h0)

/-- The degenerate zero key pair `⟨0, F.encode d 0⟩` never lies in the support of
`oprfKeyGenWord`. -/
theorem zero_not_mem_support_oprfKeyGenWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    OPRFKeyPair.mk 0 (F.encode d 0) ∉ (ProbComp.eval (oprfKeyGenWord F n d)).support := fun h =>
  Nat.not_succ_le_zero 0 (mem_support_oprfKeyGenWord h).1

/-- `oprfKeyGenWord` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfKeyGenWord {F : PrimeOrderGroupFamily} {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc) :
    IsPPTOn encIn encOPRFKeyPair (fun a => oprfKeyGenWord F (n a) (d a)) := by
  ppt [oprfKeyGenWord]

/-- Receiver blinding step for `OPRF1` ([BonehShoup2023], Section 11.6.3, pp. 454-455): validate
canonical group membership via `F.isElem (d, hWord)` (returning `pure none` on non-subgroup or
non-canonical words), and otherwise draw an invertible exponent `ρ ← F.sampleNonzeroExp n d`
and return `some ⟨ρ, F.smul (d, ρ, hWord)⟩`. -/
@[expose] noncomputable def oprfBlind1Word (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (hWord : List Bool) : ProbComp (Option OPRF1BlindState) :=
  if F.isElem (d, hWord) then
    (fun ρ => some ⟨ρ, F.smul (d, ρ, hWord)⟩) <$> F.sampleNonzeroExp n d
  else
    pure none

/-- When `F.isElem (d, hWord) = false`, `oprfBlind1Word` rejects deterministically with
`pure none`. -/
@[simp] theorem oprfBlind1Word_of_isElem_false {F : DecodablePrimeOrderGroupFamily} (n : ℕ)
    {d : F.Desc} {hWord : List Bool} (h : F.isElem (d, hWord) = false) :
    oprfBlind1Word F n d hWord = pure none := by
  simp [oprfBlind1Word, h]

/-- On a canonically encoded element `F.encode d h`, `oprfBlind1Word` samples `ρ` via
`F.sampleNonzeroExp n d` and outputs `some ⟨ρ, F.encode d ((ρ : ZMod (F.order d)) • h)⟩`. -/
@[simp] theorem oprfBlind1Word_encode (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (h : F.Carrier d) :
    oprfBlind1Word F n d (F.encode d h) =
      (fun ρ => some ⟨ρ, F.encode d ((ρ : ZMod (F.order d)) • h)⟩) <$>
        F.toPrimeOrderGroupFamily.sampleNonzeroExp n d := by
  simp only [oprfBlind1Word, F.isElem_encode, ↓reduceIte, F.smul_encode]

/-- `oprfBlind1Word` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfBlind1Word {F : DecodablePrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc} {hWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hh : ComputableInPolyTime hWord encIn encBits) :
    IsPPTOn encIn (encOption encOPRF1BlindState)
      (fun a => oprfBlind1Word F (n a) (d a) (hWord a)) := by
  ppt [oprfBlind1Word]

/-- Receiver blinding step for `OPRF2` ([BonehShoup2023], Section 11.6.3, p. 456): validate
canonical group membership via `F.isElem (d, hWord)` (returning `pure none` on non-subgroup or
non-canonical words), and otherwise draw `ρ ← F.sampleNonzeroExp n d` and `τ ← F.sampleExp n d`
and compute
`some ⟨ρ, τ, F.add (d, F.smul (d, ρ, hWord), F.smul (d, τ, F.encode d (F.generator d)))⟩`. -/
@[expose] noncomputable def oprfBlind2Word (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (hWord : List Bool) : ProbComp (Option OPRF2BlindState) :=
  if F.isElem (d, hWord) then do
    let ρ ← F.sampleNonzeroExp n d
    (fun τ =>
        some ⟨ρ, τ,
          F.add (d, F.smul (d, ρ, hWord), F.smul (d, τ, F.encode d (F.generator d)))⟩) <$>
      F.sampleExp n d
  else
    pure none

/-- When `F.isElem (d, hWord) = false`, `oprfBlind2Word` rejects deterministically with
`pure none`. -/
@[simp] theorem oprfBlind2Word_of_isElem_false {F : DecodablePrimeOrderGroupFamily} (n : ℕ)
    {d : F.Desc} {hWord : List Bool} (h : F.isElem (d, hWord) = false) :
    oprfBlind2Word F n d hWord = pure none := by
  simp [oprfBlind2Word, h]

/-- `oprfBlind2Word` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_oprfBlind2Word {F : DecodablePrimeOrderGroupFamily} {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc} {hWord : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hh : ComputableInPolyTime hWord encIn encBits) :
    IsPPTOn encIn (encOption encOPRF2BlindState)
      (fun a => oprfBlind2Word F (n a) (d a) (hWord a)) := by
  ppt [oprfBlind2Word]

/-- Honest sender evaluation in `OPRF1` and `OPRF2` with nonzero-key and subgroup validation
([BonehShoup2023], Remark 11.3, p. 456): reject zero secret keys (`k % F.order d = 0`) and
candidate words outside `Set.range (F.encode d)` with `none`, and otherwise return
`some (F.smul (d, k, vWord))`. -/
@[expose] def oprfSenderEvalWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (k : ℕ)
    (vWord : List Bool) : Option (List Bool) :=
  if decide (k % F.order d ≠ 0) && F.isElem (d, vWord) then
    some (F.smul (d, k, vWord))
  else
    none

/-- `oprfSenderEvalWord` returns `none` if and only if `k % F.order d = 0` or `vWord` fails
`F.isElem`. -/
@[simp] theorem oprfSenderEvalWord_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (vWord : List Bool) :
    oprfSenderEvalWord F d k vWord = none ↔
      k % F.order d = 0 ∨ F.isElem (d, vWord) = false := by
  unfold oprfSenderEvalWord
  by_cases hk : k % F.order d = 0 <;> cases F.isElem (d, vWord) <;> simp [hk]

/-- On a canonically encoded element `F.encode d v`, `oprfSenderEvalWord` rejects
`(k : ZMod (F.order d)) = 0` with `none` and otherwise encodes `(k : ZMod (F.order d)) • v`. -/
@[simp] theorem oprfSenderEvalWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k : ℕ) (v : F.Carrier d) :
    oprfSenderEvalWord F d k (F.encode d v) =
      if (k : ZMod (F.order d)) = 0 then none
      else some (F.encode d ((k : ZMod (F.order d)) • v)) := by
  have hk_iff : k % F.order d = 0 ↔ (k : ZMod (F.order d)) = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ZMod.natCast_eq_zero_iff]
  by_cases hk : (k : ZMod (F.order d)) = 0
  · simp [oprfSenderEvalWord, hk_iff.mpr hk, hk]
  · simp [oprfSenderEvalWord, mt hk_iff.mp hk, hk, F.smul_encode]

/-- `oprfSenderEvalWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfSenderEvalWord {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {k : γ → ℕ} {vWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hk : ComputableInPolyTime k encIn encNat)
    (hv : ComputableInPolyTime vWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfSenderEvalWord F (d a) (k a) (vWord a))
      encIn (encOption encBits) := by
  polytime [oprfSenderEvalWord]

/-- Receiver unblinding in `OPRF1` with canonical subgroup and invertible-exponent validation
([BonehShoup2023], Section 11.6.3 and Remark 11.3): reject words failing `F.isElem (d, wWord)` or
non-invertible blinding exponents `ρ % F.order d = 0` with `none`, and otherwise multiply `wWord`
by `invExpNat F.toPrimeOrderGroupFamily d ρ`. -/
@[expose] def oprfUnblind1Word (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (ρ : ℕ)
    (wWord : List Bool) : Option (List Bool) :=
  if F.isElem (d, wWord) && decide (ρ % F.order d ≠ 0) then
    some (F.smul (d, invExpNat F.toPrimeOrderGroupFamily d ρ, wWord))
  else
    none

/-- `oprfUnblind1Word` returns `none` if and only if `wWord` fails `F.isElem` or
`ρ % F.order d = 0`. -/
@[simp] theorem oprfUnblind1Word_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (ρ : ℕ) (wWord : List Bool) :
    oprfUnblind1Word F d ρ wWord = none ↔
      F.isElem (d, wWord) = false ∨ ρ % F.order d = 0 := by
  unfold oprfUnblind1Word
  cases F.isElem (d, wWord) <;> by_cases hρ : ρ % F.order d = 0 <;> simp [hρ]

/-- `oprfUnblind1Word` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfUnblind1Word {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {ρ : γ → ℕ} {wWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hρ : ComputableInPolyTime ρ encIn encNat)
    (hw : ComputableInPolyTime wWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfUnblind1Word F (d a) (ρ a) (wWord a))
      encIn (encOption encBits) := by
  polytime [oprfUnblind1Word]

/-- Receiver unblinding in `OPRF2` with canonical subgroup and invertible-exponent validation
([BonehShoup2023], Section 11.6.3 and Remark 11.3): reject `pkWord` or `wWord` failing `F.isElem`
or non-invertible blinding exponents `ρ % F.order d = 0` with `none`, and otherwise subtract
`τ • pkWord` (implemented additively as `(F.order d - 1) • (τ • pkWord)`) and multiply by
`invExpNat F.toPrimeOrderGroupFamily d ρ`. -/
@[expose] def oprfUnblind2Word (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (ρ τ : ℕ) (wWord : List Bool) : Option (List Bool) :=
  if F.isElem (d, pkWord) && F.isElem (d, wWord) && decide (ρ % F.order d ≠ 0) then
    let negTauU := F.smul (d, F.order d - 1, F.smul (d, τ, pkWord))
    some (F.smul (d, invExpNat F.toPrimeOrderGroupFamily d ρ, F.add (d, wWord, negTauU)))
  else
    none

/-- `oprfUnblind2Word` returns `none` if and only if `pkWord` or `wWord` fails `F.isElem` or
`ρ % F.order d = 0`. -/
@[simp] theorem oprfUnblind2Word_eq_none_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pkWord : List Bool) (ρ τ : ℕ) (wWord : List Bool) :
    oprfUnblind2Word F d pkWord ρ τ wWord = none ↔
      F.isElem (d, pkWord) = false ∨ F.isElem (d, wWord) = false ∨ ρ % F.order d = 0 := by
  unfold oprfUnblind2Word
  cases F.isElem (d, pkWord) <;> cases F.isElem (d, wWord) <;>
    by_cases hρ : ρ % F.order d = 0 <;> simp [hρ]

/-- `oprfUnblind2Word` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_oprfUnblind2Word {F : DecodablePrimeOrderGroupFamily}
    {γ : Type} {encIn : γ ↪ List Bool} {d : γ → F.Desc} {pkWord : γ → List Bool} {ρ τ : γ → ℕ}
    {wWord : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pkWord encIn encBits)
    (hρ : ComputableInPolyTime ρ encIn encNat)
    (hτ : ComputableInPolyTime τ encIn encNat)
    (hw : ComputableInPolyTime wWord encIn encBits) :
    ComputableInPolyTime (fun a => oprfUnblind2Word F (d a) (pkWord a) (ρ a) (τ a) (wWord a))
      encIn (encOption encBits) := by
  polytime [oprfUnblind2Word]

/-! ### Correctness on encoded group elements -/

/-- On an encoded element `F.encode d w` and invertible `ρ`, `oprfUnblind1Word` computes
`some (F.encode d ((expToUnit (F.order d) ρ)⁻¹ • w))`. -/
theorem oprfUnblind1Word_encode {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {ρ : ℕ}
    (hρ : (ρ : ZMod (F.order d)) ≠ 0) (w : F.Carrier d) :
    oprfUnblind1Word F d ρ (F.encode d w) =
      some (F.encode d ((expToUnit (F.order d) ρ)⁻¹ • w)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hmod : ρ % F.order d ≠ 0 := by
    rwa [ne_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  simp only [oprfUnblind1Word, F.isElem_encode, Bool.true_and, hmod, ne_eq, not_false_eq_true,
    decide_true, ↓reduceIte, F.smul_encode, natCast_invExpNat hρ, Units.smul_def,
    Units.val_inv_eq_inv_val, coe_expToUnit_of_ne_zero hρ]

/-- On encoded `pk = F.encode d u`, reply `F.encode d w`, and invertible `ρ`, `oprfUnblind2Word`
computes `some (F.encode d (maskedUnblind u (expToUnit (F.order d) ρ) (τ : ZMod (F.order d)) w))`.
-/
theorem oprfUnblind2Word_encode {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {u w : F.Carrier d} {ρ : ℕ} (hρ : (ρ : ZMod (F.order d)) ≠ 0) (τ : ℕ) :
    oprfUnblind2Word F d (F.encode d u) ρ τ (F.encode d w) =
      some (F.encode d (maskedUnblind u (expToUnit (F.order d) ρ) (τ : ZMod (F.order d)) w)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hmod : ρ % F.order d ≠ 0 := by
    rwa [ne_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  have hsub1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    norm_cast
    rw [Nat.sub_add_cancel (F.prime_order d).pos, ZMod.natCast_self]
  simp only [oprfUnblind2Word, F.isElem_encode, Bool.and_self, hmod, ne_eq,
    not_false_eq_true, decide_true, ↓reduceIte, maskedUnblind, F.smul_encode, F.add_encode,
    natCast_invExpNat hρ, hsub1, neg_one_smul, ← sub_eq_add_neg, Units.smul_def,
    Units.val_inv_eq_inv_val, coe_expToUnit_of_ne_zero hρ]

/-- **Word-level correctness of `OPRF1`**: for every hashed point `h`, nonzero key
`(k : ZMod (F.order d)) ≠ 0`, and supported outcome `opt` of `oprfBlind1Word`, `opt = some st`,
the validated sender responds with `some wWord`, and `oprfUnblind1Word` recovers
`some (F.encode d ((k : ZMod (F.order d)) • h))`. -/
theorem oprfUnblind1Word_eval_blind1 {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {k : ℕ} (hk : (k : ZMod (F.order d)) ≠ 0) (h : F.Carrier d) {opt : Option OPRF1BlindState}
    (hopt : opt ∈ (ProbComp.eval (oprfBlind1Word F n d (F.encode d h))).support) :
    ∃ st wWord, opt = some st ∧
      oprfSenderEvalWord F d k st.requestWord = some wWord ∧
      oprfUnblind1Word F d st.blindExp wWord =
        some (F.encode d ((k : ZMod (F.order d)) • h)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfBlind1Word_encode, ProbComp.eval_map, PMF.mem_support_map_iff] at hopt
  obtain ⟨ρ, hρsup, rfl⟩ := hopt
  have hρne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρsup
  refine ⟨⟨ρ, F.encode d ((ρ : ZMod (F.order d)) • h)⟩,
    F.encode d ((k : ZMod (F.order d)) • (ρ : ZMod (F.order d)) • h), rfl, ?_, ?_⟩
  · simp [oprfSenderEvalWord_encode, hk]
  · rw [oprfUnblind1Word_encode hρne, Units.smul_def, Units.val_inv_eq_inv_val,
      coe_expToUnit_of_ne_zero hρne, smul_smul, smul_smul, mul_comm (ρ : ZMod (F.order d))⁻¹ _,
      mul_assoc, inv_mul_cancel₀ hρne, mul_one]

/-- **Word-level correctness of `OPRF2`**: for every hashed point `h`, nonzero key
`(k : ZMod (F.order d)) ≠ 0`, and supported outcome `opt` of `oprfBlind2Word`, `opt = some st`,
the validated sender responds with `some wWord`, and `oprfUnblind2Word` under
`pk = F.encode d ((k : ZMod (F.order d)) • F.generator d)` recovers
`some (F.encode d ((k : ZMod (F.order d)) • h))`. -/
theorem oprfUnblind2Word_eval_blind2 {F : DecodablePrimeOrderGroupFamily} {n : ℕ} {d : F.Desc}
    {k : ℕ} (hk : (k : ZMod (F.order d)) ≠ 0) (h : F.Carrier d) {opt : Option OPRF2BlindState}
    (hopt : opt ∈ (ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).support) :
    ∃ st wWord, opt = some st ∧
      oprfSenderEvalWord F d k st.requestWord = some wWord ∧
      oprfUnblind2Word F d (F.encode d ((k : ZMod (F.order d)) • F.generator d))
        st.blindExp st.maskExp wWord =
        some (F.encode d ((k : ZMod (F.order d)) • h)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  supp_cases hopt [oprfBlind2Word, F.isElem_encode] with ⟨ρ, hρsup, τ, _, rfl⟩
  have hρne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρsup
  let ρu := expToUnit (F.order d) ρ
  have hreq : F.add (d, F.smul (d, ρ, F.encode d h),
      F.smul (d, τ, F.encode d (F.generator d))) =
      F.encode d (maskedBlind (F.generator d) ρu (τ : ZMod (F.order d)) h) := by
    simp only [maskedBlind, F.smul_encode, F.add_encode, Units.smul_def, ρu,
      coe_expToUnit_of_ne_zero hρne]
  refine ⟨⟨ρ, τ, F.encode d (maskedBlind (F.generator d) ρu (τ : ZMod (F.order d)) h)⟩,
    F.encode d ((k : ZMod (F.order d)) •
      maskedBlind (F.generator d) ρu (τ : ZMod (F.order d)) h), by rw [hreq], ?_, ?_⟩
  · simp [oprfSenderEvalWord_encode, hk]
  · rw [oprfUnblind2Word_encode hρne τ, maskedUnblind_smul_maskedBlind]

/-! ### Unconditional receiver request privacy and deviating-sender joint law -/

/-- **Receiver request privacy for `OPRF1`** ([BonehShoup2023], Section 11.6.3, p. 455):
for any two nonzero hashed inputs `h₀ ≠ 0` and `h₁ ≠ 0` in `F.Carrier d`, the fair-coin blinded
request words from `oprfBlind1Word` are within statistical distance `2 / 2 ^ n`. -/
theorem oprf1_receiver_blindness (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {h₀ h₁ : F.Carrier d} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) :
    CloseTo
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h₀))).map
        (Option.map OPRF1BlindState.requestWord))
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h₁))).map
        (Option.map OPRF1BlindState.requestWord))
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hlaw (h : F.Carrier d) :
      ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h))).map
          (Option.map OPRF1BlindState.requestWord)) =
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map
            (expToUnit (F.order d))).map
          fun ρ : (ZMod (F.order d))ˣ => some (F.encode d (ρ • h)) := by
    simp only [oprfBlind1Word_encode, ProbComp.eval_map, PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ρ hρ => ?_
    have hρne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρ
    simp [Units.smul_def, coe_expToUnit_of_ne_zero hρne]
  have hid :
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => some (F.encode d (ρ • h₀))) =
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => some (F.encode d (ρ • h₁)) := by
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact (uniformOfFintype_bind_units_smul_of_ne_zero (F.smul_generator_surjective d) hh₀
      (fun y => PMF.pure (some (F.encode d y)))).trans
      (uniformOfFintype_bind_units_smul_of_ne_zero (F.smul_generator_surjective d) hh₁
        (fun y => PMF.pure (some (F.encode d y)))).symm
  have hc (h : F.Carrier d) :
      CloseTo
        ((ProbComp.eval (oprfBlind1Word F n d (F.encode d h))).map
          (Option.map OPRF1BlindState.requestWord))
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
          fun ρ : (ZMod (F.order d))ˣ => some (F.encode d (ρ • h)))
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [hlaw h]
    exact ((closeTo_sampleNonzeroExp_expToUnit F.toPrimeOrderGroupFamily n d).symm).map _
  refine ((hc h₀).trans (by rw [hid]; exact (hc h₁).symm)).mono (le_of_eq ?_)
  norm_cast
  ring

private theorem oprfBlind2Word_request_eq (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (h : F.Carrier d) :
    ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map
        (Option.map OPRF2BlindState.requestWord)) =
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map
          (expToUnit (F.order d))).bind
        fun ρ : (ZMod (F.order d))ˣ =>
          ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).map
              (Nat.cast : ℕ → ZMod (F.order d))).map
            fun τ => some (F.encode d (maskedBlind (F.generator d) ρ τ h)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [oprfBlind2Word, F.isElem_encode, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.map_bind, PMF.map_comp, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ρ hρ => ?_
  have hρne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρ
  congr 1 with τ
  simp [Function.comp_apply, maskedBlind, F.smul_encode, F.add_encode, Units.smul_def,
    coe_expToUnit_of_ne_zero hρne]

/-- **Receiver request privacy for `OPRF2`** ([BonehShoup2023], Section 11.6.3, p. 456):
for any two hashed inputs `h₀, h₁ : F.Carrier d` (with no nonzero restriction), the fair-coin
blinded request words from `oprfBlind2Word` are within statistical distance `2 / 2 ^ n`. -/
theorem oprf2_receiver_blindness (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (h₀ h₁ : F.Carrier d) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h₀))).map
        (Option.map OPRF2BlindState.requestWord))
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h₁))).map
        (Option.map OPRF2BlindState.requestWord))
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let gLaw : PMF (Option (List Bool)) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun τ => some (F.encode d (τ • F.generator d))
  have hc (h : F.Carrier d) :
      CloseTo
        ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map
          (Option.map OPRF2BlindState.requestWord))
        gLaw ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [oprfBlind2Word_request_eq, ← PMF.bind_const
      ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map
        (expToUnit (F.order d))) gLaw]
    refine CloseTo.bind_right _ fun ρ _ => ?_
    have hid :
        ((PMF.uniformOfFintype (ZMod (F.order d))).map
            fun τ => some (F.encode d (maskedBlind (F.generator d) ρ τ h))) = gLaw := by
      simpa only [← PMF.bind_pure_comp, Function.comp_def, gLaw] using
        uniformOfFintype_bind_maskedBlind (F.smul_generator_surjective d) ρ h
          (fun y => PMF.pure (some (F.encode d y)))
    rw [← hid]
    exact ((F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d).symm).map _
  refine ((hc h₀).trans (hc h₁).symm).mono (le_of_eq ?_)
  norm_cast
  ring

/-- **Word-level joint law of `(requestWord, unblinded)` against an arbitrary `OPRF2` sender**
([BonehShoup2023], Section 11.6.3 and Remark 11.3, p. 456): for any word-level sender reply
function `senderReply : List Bool → List Bool` (which may selectively answer honestly, deviate to
another subgroup element, or emit malformed/non-subgroup words), running `oprfBlind2Word` followed
by validated `oprfUnblind2Word` on `senderReply st.requestWord` is within statistical distance
`2 / 2 ^ n` of drawing independent uniform `τ : ZMod (F.order d)` (`v = τ • g`) and
`ρ : (ZMod (F.order d))ˣ` and outputting `none` when `senderReply (F.encode d v)` fails `F.isElem`,
`some (F.encode d (k • h))` when `senderReply (F.encode d v) = F.encode d (k • v)`, and
`some (F.encode d (k • h + ρ • g))` otherwise. -/
theorem oprf2_deviating_sender_joint (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (senderReply : List Bool → List Bool) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map
        (Option.map fun st =>
          (st.requestWord,
            oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
              (senderReply st.requestWord))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ =>
        let v := τ • F.generator d
        let vWord := F.encode d v
        let wWord := senderReply vWord
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun ρ =>
          some (vWord,
            if !F.isElem (d, wWord) then none
            else if wWord = F.encode d (k • v) then some (F.encode d (k • h))
            else some (F.encode d (k • h + ρ • F.generator d))))
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let dev (v : F.Carrier d) : F.Carrier d :=
    match F.decode d (senderReply (F.encode d v)) with
    | none => 0
    | some w => w - k • v
  let outWord (v u : F.Carrier d) : Option (List Bool × Option (List Bool)) :=
    some (F.encode d v,
      if F.isElem (d, senderReply (F.encode d v)) then some (F.encode d u) else none)
  let body (ρ : (ZMod (F.order d))ˣ) (τ : ZMod (F.order d)) :=
    let v := maskedBlind (F.generator d) ρ τ h
    outWord v (maskedUnblind (k • F.generator d) ρ τ (k • v + dev v))
  have hmid := ((closeTo_sampleNonzeroExp_expToUnit F.toPrimeOrderGroupFamily n d).bind
    fun ρ _ => (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d).map (body ρ)).symm
  have hmid' := hmid.mono (le_of_eq (show ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) by
    norm_cast
    ring))
  convert hmid' using 1
  · simp only [oprfBlind2Word, F.isElem_encode, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.map_bind, PMF.map_comp, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ρ hρ => congrArg (PMF.map · _) (funext fun τ => ?_)
    have hρne := F.toPrimeOrderGroupFamily.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρ
    have hv : F.add (d, F.smul (d, ρ, F.encode d h),
        F.smul (d, τ, F.encode d (F.generator d))) =
        F.encode d (maskedBlind (F.generator d) (expToUnit (F.order d) ρ) τ h) := by
      simp [maskedBlind, F.smul_encode, F.add_encode, Units.smul_def, coe_expToUnit_of_ne_zero hρne]
    simp only [Function.comp_apply, Option.map_some, body, outWord, hv]
    refine congrArg some (Prod.ext rfl ?_)
    set v := maskedBlind (F.generator d) (expToUnit (F.order d) ρ) τ h
    cases he : F.isElem (d, senderReply (F.encode d v))
    · simp [(oprfUnblind2Word_eq_none_iff F d _ ρ τ _).mpr (Or.inr (Or.inl he))]
    · obtain ⟨w, hdec, hw⟩ := F.exists_decode_eq_some_of_isElem he
      simp only [↓reduceIte, dev, hdec, add_sub_cancel]
      rw [← hw, oprfUnblind2Word_encode hρne τ]
  · symm
    simp only [← PMF.bind_pure_comp, Function.comp_def, body]
    rw [uniformOfFintype_bind_maskedUnblind_add (F.smul_generator_surjective d) k h dev
      fun v u => PMF.pure (outWord v u)]
    refine congrArg (PMF.bind _) (funext fun τ => ?_)
    set v := τ • F.generator d
    cases he : F.isElem (d, senderReply (F.encode d v))
    · simp [outWord, he]
    · obtain ⟨w, hdec, hw⟩ := F.exists_decode_eq_some_of_isElem he
      by_cases hhon : senderReply (F.encode d v) = F.encode d (k • v)
      · simp [outWord, hhon, dev, F.decode_encode]
      · have hdevne : dev v ≠ 0 := by
          simp only [dev, hdec, sub_ne_zero]
          exact fun hwk => hhon (hw.symm.trans (congrArg (F.encode d) hwk))
        simpa [outWord, he, hhon] using
          uniformOfFintype_bind_units_smul_of_ne_zero (F.smul_generator_surjective d) hdevne
            fun x => PMF.pure (some (F.encode d v, some (F.encode d (k • h + x))))

end Cslib.Crypto.Protocols.OPRF
