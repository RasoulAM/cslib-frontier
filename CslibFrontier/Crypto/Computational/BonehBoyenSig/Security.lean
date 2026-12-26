/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.ModPoly
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Weak chosen-message security of Boneh–Boyen short signatures under `QSDHHard`

As a step toward full Boneh-Boyen signatures (`#5739`) resting on the novel assumption `QSDHHard`,
this module formalizes word-level key generation, signing, and pairing verification for Weak
Boneh-Boyen signatures over a bi-decodable pairing-group family `P : BiDecodablePairingGroupFamily`,
together with the weak chosen-message attack game (`WeakCMA`) and a uniform strict-PPT reduction
to `QSDHHard`.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.PublicKey`, `SecretKey`, `weakKeyGen`, `weakSignWord`,
  `weakVerifyWord`: word-level Weak Boneh–Boyen signature scheme.
* `Cslib.Crypto.BonehBoyenSig.WeakForger`, `WeakForger.IsPPT`, `weakCmaGame`, `WeakCMA`:
  two-stage weak chosen-message security experiment and predicate.
* `Cslib.Crypto.BonehBoyenSig.qsdhAdversary`: uniform strict-PPT `q`-SDH reduction.

## Main results

* `Cslib.Crypto.BonehBoyenSig.weakSignWord_eq_none_iff`,
  `Cslib.Crypto.BonehBoyenSig.weakSignWord_eq_map_weakSign`,
  `Cslib.Crypto.BonehBoyenSig.weakVerifyWord_weakSignWord`: rejection boundary, exact typed
  correspondence, and completeness of word-level verification on honestly signed messages.
* `Cslib.Crypto.BonehBoyenSig.eq_encode_inv_of_weakVerifyWord`: algebraic extraction from an
  accepted word-level signature.
* `Cslib.Crypto.BonehBoyenSig.isPPT_qsdhAdversary`: uniform strict-PPT certificate for the
  `q`-SDH reduction.
* `Cslib.Crypto.BonehBoyenSig.succProbability_weakCmaGame_le`: concrete security bound
  `WeakCMA ≤ QSDH + 3 / 2 ^ n`.
* `Cslib.Crypto.BonehBoyenSig.QSDHHard.weakCma_bounded`, `QSDHHard.weakCma`: asymptotic
  `WeakCMA` security from `QSDHHard`.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Word-level Weak Boneh–Boyen signature scheme -/

/-- Word-level public key `(d, g₀', u)` where `g₀' = α • g₀` and `u = x • g₁`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized base generator `α • g₀`. -/
  g₀Word : List Bool
  /-- Encoded public key component `x • g₁`. -/
  uWord : List Bool

/-- Bit-string encoding of a Weak Boneh–Boyen public key as `(desc, g₀Word, uWord)`. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc, g₀Word : encBits, uWord : encBits

/-- Word-level secret key `(d, α, x)` storing scalar exponents in `ℕ`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Nonzero scalar exponent `α ∈ {1, …, q - 1}`. -/
  αNat : ℕ
  /-- Nonzero signing secret exponent `x ∈ {1, …, q - 1}`. -/
  xNat : ℕ

/-- Bit-string encoding of a Weak Boneh–Boyen secret key as `(desc, αNat, xNat)`. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc, αNat : encNat, xNat : encNat

/-- Deterministic pairing-group key-pair constructor from sampled scalars `(α, x)`. -/
@[expose] def weakKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (α x : ℕ) :
    PublicKey P × SecretKey P :=
  let g₀Word := P.G₀.smul (d, α, P.G₀.encode d (P.G₀.generator d))
  let uWord := P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d))
  (⟨d, g₀Word, uWord⟩, ⟨d, α, x⟩)

/-- Sample a Weak Boneh-Boyen key pair `(pk, sk)` at security parameter `n` and group parameters
`d`: draw nonzero `α, x ∈ {1, …, q - 1}`, setting `g₀' = α • g₀` and `u = x • g₁`. -/
@[expose] noncomputable def weakKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let α ← P.G₀.sampleNonzeroExp n d
  let x ← P.G₀.sampleNonzeroExp n d
  return weakKeyGenPair P d α x

/-- Every key pair `(pk, sk)` in the support of `weakKeyGen P n d` carries descriptor `d`, nonzero
canonical scalars `1 ≤ sk.αNat < P.G₀.order d` and `1 ≤ sk.xNat < P.G₀.order d`, and matching
encoded public components. -/
theorem mem_support_weakKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P} {sk : SecretKey P}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (weakKeyGen P n d)).support) :
    pk.desc = d ∧ sk.desc = d ∧ 1 ≤ sk.αNat ∧ sk.αNat < P.G₀.order d ∧
      1 ≤ sk.xNat ∧ sk.xNat < P.G₀.order d ∧
      pk.g₀Word = P.G₀.encode d ((sk.αNat : ZMod (P.G₀.order d)) • P.G₀.generator d) ∧
      pk.uWord = P.G₁.encode d ((sk.xNat : ZMod (P.G₀.order d)) • P.G₁.generator d) := by
  supp_cases hkeys [weakKeyGen, weakKeyGenPair] with ⟨α, hα, x, hx, rfl, rfl⟩
  obtain ⟨hα1, hαlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hα
  obtain ⟨hx1, hxlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hx
  exact ⟨rfl, rfl, hα1, hαlt, hx1, hxlt, P.G₀.smul_encode d α _, P.G₁.smul_encode d x _⟩

theorem isPPTOn_weakKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => weakKeyGen P input.1 input.2) := by
  realize_ppt [weakKeyGen, weakKeyGenPair]

/-- Deterministic word-level Weak Boneh-Boyen signing algorithm: returns
`some (((x + m)⁻¹ * α) • g₀)` when `0 < sk.αNat < q`, `0 < sk.xNat < q`, `m < q`, and
`(sk.xNat + m) % q ≠ 0`, and `none` otherwise. -/
@[expose] def weakSignWord (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    Option (List Bool) :=
  let q := P.G₀.order sk.desc
  let denom := (sk.xNat + m) % q
  if decide (0 < sk.αNat) && decide (sk.αNat < q) &&
      decide (0 < sk.xNat) && decide (sk.xNat < q) &&
      decide (m < q) && decide (denom ≠ 0) then
    let inv := BinaryGcd.modInv denom q
    some (P.G₀.smul (sk.desc, (inv * sk.αNat) % q,
      P.G₀.encode sk.desc (P.G₀.generator sk.desc)))
  else
    none

theorem computableInPolyTime_weakSignWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => weakSignWord P p.1 p.2)
      (encProd (encSecretKey P) encNat) (encSilentOption encBits) := by
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encBits).comp (by realize_ppt))
    (ComputableInPolyTime.const none)

/-- `weakSignWord` rejects with `none` iff `sk.αNat ∉ {1, …, q - 1}`, `sk.xNat ∉ {1, …, q - 1}`,
`m ≥ q`, or `(sk.xNat + m) % q = 0`. -/
theorem weakSignWord_eq_none_iff (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ) :
    weakSignWord P sk m = none ↔
      ¬ (0 < sk.αNat ∧ sk.αNat < P.G₀.order sk.desc ∧
        0 < sk.xNat ∧ sk.xNat < P.G₀.order sk.desc ∧
        m < P.G₀.order sk.desc ∧ (sk.xNat + m) % P.G₀.order sk.desc ≠ 0) := by
  simp only [weakSignWord, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]

/-- On canonical nonzero secret keys (`0 < sk.αNat < q`, `0 < sk.xNat < q`) and canonical messages
(`m < q`), `weakSignWord` agrees with `(weakSign ...).map (P.G₀.encode sk.desc)`. -/
theorem weakSignWord_eq_map_weakSign (P : PairingGroupFamily) (sk : SecretKey P) (m : ℕ)
    (hα0 : 0 < sk.αNat) (hαq : sk.αNat < P.G₀.order sk.desc)
    (hx0 : 0 < sk.xNat) (hxq : sk.xNat < P.G₀.order sk.desc)
    (hmq : m < P.G₀.order sk.desc) :
    weakSignWord P sk m =
      (weakSign ((sk.αNat : ZMod (P.G₀.order sk.desc)) • P.G₀.generator sk.desc)
        (sk.xNat : ZMod (P.G₀.order sk.desc)) (m : ZMod (P.G₀.order sk.desc))).map
        (P.G₀.encode sk.desc) := by
  have hq : (P.G₀.order sk.desc).Prime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hq.pos
  unfold weakSignWord weakSign weakSignVal
  dsimp only
  have hmod0 : (sk.xNat + m) % P.G₀.order sk.desc = 0 ↔
      (sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  by_cases h0 : (sk.xNat + m) % P.G₀.order sk.desc = 0
  · simp [h0, hmod0.mp h0]
  · have hne : (sk.xNat : ZMod (P.G₀.order sk.desc)) + (m : ZMod (P.G₀.order sk.desc)) ≠ 0 :=
      fun hz => h0 (hmod0.mpr hz)
    simp only [hα0, hαq, hx0, hxq, hmq, decide_true, Bool.true_and, decide_eq_true h0, ↓reduceIte,
      hne, Option.map_some, Option.some.injEq, P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul,
      smul_smul]
    have hlt : (sk.xNat + m) % P.G₀.order sk.desc < P.G₀.order sk.desc := Nat.mod_lt _ hpos
    have hcop : Nat.Coprime ((sk.xNat + m) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hlt)).symm
    rw [BinaryGcd.natCast_modInv_eq_inv hpos hcop, ZMod.natCast_mod, Nat.cast_add]

/-- Deterministic word-level Weak Boneh-Boyen verification algorithm: checks `m < q`, `σWord` and
`pk.g₀Word` encode `G₀` elements, `pk.g₀Word ≠ P.G₀.encode pk.desc 0`, `pk.uWord` encodes a
non-identity `G₁` element (`pk.uWord ≠ P.G₁.encode pk.desc 0`), and
`e(σ, u + m • g₁) = e(g₀', g₁)`. -/
@[expose] def weakVerifyWord (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (m : ℕ) (σWord : List Bool) : Bool :=
  decide (m < P.G₀.order pk.desc) &&
    P.isElem₀ (pk.desc, σWord) && P.isElem₀ (pk.desc, pk.g₀Word) &&
    (pk.g₀Word != P.G₀.encode pk.desc 0) &&
    P.isElem₁ (pk.desc, pk.uWord) && (pk.uWord != P.G₁.encode pk.desc 0) &&
    (P.pairEncoded (pk.desc, σWord,
      P.G₁.add (pk.desc, pk.uWord,
        P.G₁.smul (pk.desc, m, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))) ==
      P.pairEncoded (pk.desc, pk.g₀Word, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))

/-- `weakVerifyWord P pk m σWord` accepts iff `m < q`, `σWord` and `pk.g₀Word` are canonical `G₀`
encodings, `pk.g₀Word ≠ P.G₀.encode pk.desc 0`, `pk.uWord` is a canonical non-identity `G₁`
encoding, and their pairing equation holds. -/
theorem weakVerifyWord_eq_true_iff (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (m : ℕ) (σWord : List Bool) :
    weakVerifyWord P pk m σWord = true ↔
      m < P.G₀.order pk.desc ∧
        P.isElem₀ (pk.desc, σWord) = true ∧ P.isElem₀ (pk.desc, pk.g₀Word) = true ∧
        pk.g₀Word ≠ P.G₀.encode pk.desc 0 ∧
        P.isElem₁ (pk.desc, pk.uWord) = true ∧ pk.uWord ≠ P.G₁.encode pk.desc 0 ∧
        P.pairEncoded (pk.desc, σWord,
          P.G₁.add (pk.desc, pk.uWord,
            P.G₁.smul (pk.desc, m, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))) =
          P.pairEncoded (pk.desc, pk.g₀Word,
            P.G₁.encode pk.desc (P.G₁.generator pk.desc)) := by
  simp only [weakVerifyWord, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    and_assoc]

theorem computableInPolyTime_weakVerifyWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime (fun p : (PublicKey P.toPairingGroupFamily × ℕ) × List Bool =>
      weakVerifyWord P p.1.1 p.1.2 p.2)
      (encProd (encProd (encPublicKey P.toPairingGroupFamily) encNat) encBits) encBool := by
  have _ := P.computableInPolyTime_pairEncoded
  realize_ppt [weakVerifyWord]

/-- **Completeness of word-level Weak Boneh-Boyen**: any signature `some σWord` emitted by
`weakSignWord` under a supported key pair from `weakKeyGen` passes `weakVerifyWord`. -/
theorem weakVerifyWord_weakSignWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).support)
    (m : ℕ) {σWord : List Bool}
    (hsign : weakSignWord P.toPairingGroupFamily sk m = some σWord) :
    weakVerifyWord P pk m σWord = true := by
  rcases pk with ⟨d', g₀w, uw⟩
  rcases sk with ⟨d'', α, x⟩
  obtain ⟨hpkd, hskd, hα1, hαlt, hx1, hxlt, hg₀, hu⟩ :=
    mem_support_weakKeyGen P.toPairingGroupFamily n d hkeys
  dsimp only at hpkd hskd hα1 hαlt hx1 hxlt hg₀ hu
  subst d' d'' g₀w uw
  have hvalid : 0 < α ∧ α < P.G₀.order d ∧ 0 < x ∧ x < P.G₀.order d ∧ m < P.G₀.order d ∧
      (x + m) % P.G₀.order d ≠ 0 := by
    by_contra hbad
    have hnone := (weakSignWord_eq_none_iff P.toPairingGroupFamily ⟨d, α, x⟩ m).mpr hbad
    rw [hnone] at hsign
    cases hsign
  rw [weakSignWord_eq_map_weakSign P.toPairingGroupFamily ⟨d, α, x⟩ m hvalid.1 hvalid.2.1
    hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2.1] at hsign
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hsign
  have hneOf (a : ℕ) (ha1 : 1 ≤ a) (halt : a < P.G₀.order d) : (a : ZMod (P.G₀.order d)) ≠ 0 :=
    fun h0 => by
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt halt, ZMod.val_zero] at hv
      omega
  have hg₀ne : P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) ≠ P.G₀.encode d 0 :=
    fun h => hneOf α hα1 hαlt
      (P.G₀.smul_generator_injective d (by simpa using P.G₀.encode_injective d h))
  have hune : P.G₁.encode d ((x : ZMod (P.G₀.order d)) • P.G₁.generator d) ≠ P.G₁.encode d 0 :=
    fun h => hneOf x hx1 hxlt
      (P.G₁.toFamily.smul_generator_injective d (by simpa using P.G₁.encode_injective d h))
  rw [weakVerifyWord_eq_true_iff]
  refine ⟨hvalid.2.2.2.2.1, P.toDecodableG₀.isElem_encode d _, P.toDecodableG₀.isElem_encode d _,
    hg₀ne, P.G₁Dec.isElem_encode d _, hune, ?_⟩
  simp only [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    (P.GT.encode_injective d).eq_iff]
  exact weakVerify_of_weakSign_eq_some (P.pair d)
    ((α : ZMod (P.G₀.order d)) • P.G₀.generator d) (P.G₁.generator d) hσ

theorem eq_encode_inv_of_weakVerifyWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (m : ℕ) (σWord : List Bool)
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ m σWord = true) :
    m < P.G₀.order d ∧ x + (m : ZMod (P.G₀.order d)) ≠ 0 ∧
      σWord = P.G₀.encode d (((x + (m : ZMod (P.G₀.order d)))⁻¹ * (α : ZMod (P.G₀.order d))) •
        P.G₀.generator d) := by
  let q := P.G₀.order d
  rw [weakVerifyWord_eq_true_iff] at hver
  rcases hver with ⟨hmLt, hσElem, -, -, -, -, hpair⟩
  obtain ⟨σ, hdec⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (d := d) (w := σWord) hσElem
  let σ' : P.G₀.Carrier d := σ
  have hσEq : σWord = P.G₀.encode d σ' := hdec.2.symm
  rw [hσEq] at hpair
  rw [P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode, P.pairEncoded_encode,
    (P.GT.encode_injective d).eq_iff] at hpair
  obtain ⟨s, hs_gen⟩ := P.G₀.smul_generator_surjective d σ'
  rw [← hs_gen] at hpair hσEq
  simp only [map_smul, LinearMap.smul_apply, ← add_smul, smul_smul, P.pair_generator] at hpair
  have hscalar : (x + (m : ZMod q)) * s = (α : ZMod q) :=
    P.GT.toFamily.smul_generator_injective d hpair
  have hne : x + (m : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hscalar
    exact α.ne_zero hscalar.symm
  have hs : s = (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
    have hmul := congrArg ((x + (m : ZMod q))⁻¹ * ·) hscalar
    simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul
    exact hmul
  exact ⟨hmLt, hne, by rw [hσEq, hs]⟩

/-! ### Weak chosen-message attack experiment -/

/-- A two-stage weak chosen-message forger: `commit n d` outputs a list of chosen messages
`msgs : List ℕ` and state `st`, and `forge n pk sigs st` outputs a candidate `(m*, σ*)`. -/
structure WeakForger (P : PairingGroupFamily) where
  /-- Private state passed from the commit stage to the forgery stage. -/
  State : Type
  /-- Bit-string encoding of the forger's state. -/
  encState : State ↪ List Bool
  /-- First stage: select chosen messages and state given `(n, d)`. -/
  commit : ℕ → P.G₀.Desc → ProbComp (List ℕ × State)
  /-- Second stage: output a forgery `(m*, σ*)` given `(n, pk, sigs, st)`. -/
  forge : ℕ → PublicKey P → List (Option (List Bool)) → State → ProbComp (ℕ × List Bool)

/-- Uniform strict-PPT predicate on two-stage weak chosen-message forgers. -/
@[expose] def WeakForger.IsPPT {P : PairingGroupFamily} (A : WeakForger P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encList encNat) A.encState)
      (fun input => A.commit input.1 input.2) ∧
    IsPPTOn (encProd encUnary
        (encProd (encPublicKey P) (encProd (encList (encSilentOption encBits)) A.encState)))
      (encProd encNat encBits) (fun input => A.forge input.1 input.2.1 input.2.2.1 input.2.2.2)

/-- The Weak-CMA game (`weakCmaGame`): draw `d ← setup n`, run `A.commit n d` to obtain
`msgs`, generate `(pk, sk) ← weakKeyGen`, sign every message in `msgs`, run `A.forge`, and accept
when `m*` is fresh (`∀ m ∈ msgs, m ≠ m*`) and verifies under `pk`. -/
@[expose] noncomputable def weakCmaGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let (pk, sk) ← ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)
  let sigs := msgs.map (weakSignWord P.toPairingGroupFamily sk)
  let (mStar, σWord) ← ProbComp.eval (A.forge n pk sigs st)
  return decide ((∀ m ∈ msgs, m ≠ mStar) ∧ weakVerifyWord P pk mStar σWord = true)

/-- Weak chosen-message unforgeability (`WeakCMA`): every uniform strict-PPT two-stage forger
wins `weakCmaGame` with negligible probability. -/
@[expose] def WeakCMA (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : WeakForger P.toPairingGroupFamily, A.IsPPT →
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n)

/-! ### The `q`-SDH reduction -/

/-- Scan `msgs` for a message `m` whose `q`-SDH challenge satisfies `x + m = 0 (mod q)` by
testing `x • g₀ + m • g₀ = 0` from the encoded power table `powers`. -/
@[expose] def qsdhFindZero (P : PairingGroupFamily) (d : P.G₀.Desc) (powers : List (List Bool))
    (msgs : List ℕ) : Option ℕ :=
  let g₀Word := powers.getD 0 []
  let u₀Word := powers.getD 1 []
  let zeroWord := P.G₀.encode d 0
  msgs.find? fun m => P.G₀.add (d, u₀Word, P.G₀.smul (d, m, g₀Word)) == zeroWord

/-- Simulate Weak Boneh-Boyen signatures on `msgs` by returning `none` for out-of-range messages
`m ≥ q` and otherwise dividing the blinded polynomial `f` by `X + m` modulo `q` and evaluating the
quotient in the exponent using `powers`. -/
@[expose] def qsdhSimSignatures (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (msgs : List ℕ) : List (Option (List Bool)) :=
  let q := P.G₀.order d
  msgs.map fun m =>
    if m < q then some (P.G₀.evalPowers cap d (polyDivLinear q m f).1 powers)
    else none

/-- Extract a `q`-SDH candidate `(mStar, (x + mStar)⁻¹ • g₀)` from a forged Weak Boneh-Boyen
signature `(mStar, σWord)` via synthetic division of `f` by `X + mStar`. -/
@[expose] def qsdhFinish (P : PairingGroupFamily) (cap : ℕ) (d : P.G₀.Desc)
    (powers : List (List Bool)) (f : List ℕ) (mStar : ℕ) (σWord : List Bool) : ℕ × List Bool :=
  let q := P.G₀.order d
  let divRes := polyDivLinear q mStar f
  let qStarVal := P.G₀.evalPowers cap d divRes.1 powers
  let negQStar := P.G₀.smul (d, q - 1, qStarVal)
  let diff := P.G₀.add (d, σWord, negQStar)
  (mStar, P.G₀.smul (d, BinaryGcd.modInv divRes.2 q, diff))

/-- Direct uniform `q`-SDH reduction from a two-stage Weak-CMA forger `A`, bounded by `deg n`. -/
@[expose] noncomputable def qsdhAdversary (P : PairingGroupFamily) (deg : ℕ → ℕ) (A : WeakForger P)
    (n : ℕ) (inp : QSDHInput P) : ProbComp (ℕ × List Bool) := do
  let (msgs, st) ← A.commit n inp.desc
  if deg n < msgs.length then
    return (0, [])
  else if inp.uWord == P.G₁.encode inp.desc 0 then
    return (1, inp.powers.getD 0 [])
  else
    let q := P.G₀.order inp.desc
    let validMsgs := msgs.filter fun m => decide (m < q)
    match qsdhFindZero P inp.desc inp.powers validMsgs with
    | some m => return (m + 1, inp.powers.getD 0 [])
    | none =>
      let β ← P.G₀.sampleNonzeroExp n inp.desc
      let cap := P.G₀.elemLenBound inp.desc
      let f := polyProd q β validMsgs
      let g₀Word := P.G₀.evalPowers cap inp.desc f inp.powers
      let sigs := qsdhSimSignatures P cap inp.desc inp.powers f msgs
      let pkSim : PublicKey P := ⟨inp.desc, g₀Word, inp.uWord⟩
      let (mStar, σWord) ← A.forge n pkSim sigs st
      return qsdhFinish P cap inp.desc inp.powers f mStar σWord

@[local fun_prop]
private theorem computableInPolyTime_qsdhFindZero (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)} {msgs : γ → List ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hpow : ComputableInPolyTime powers encIn (encList encBits))
    (hmsgs : ComputableInPolyTime msgs encIn (encList encNat)) :
    ComputableInPolyTime (fun a => qsdhFindZero P (d a) (powers a) (msgs a))
      encIn (encSilentOption encNat) := by
  realize_ppt [qsdhFindZero]

@[local fun_prop]
private theorem computableInPolyTime_qsdhSimSignatures (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)}
    {f msgs : γ → List ℕ}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hpow : ComputableInPolyTime powers encIn (encList encBits))
    (hf : ComputableInPolyTime f encIn (encList encNat))
    (hmsgs : ComputableInPolyTime msgs encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => qsdhSimSignatures P (cap a) (d a) (powers a) (f a) (msgs a))
      encIn (encList (encSilentOption encBits)) := by
  realize_ppt [qsdhSimSignatures]

@[local fun_prop]
private theorem computableInPolyTime_qsdhFinish (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {cap : γ → ℕ} {d : γ → P.G₀.Desc} {powers : γ → List (List Bool)} {f : γ → List ℕ}
    {mStar : γ → ℕ} {σWord : γ → List Bool}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hpow : ComputableInPolyTime powers encIn (encList encBits))
    (hf : ComputableInPolyTime f encIn (encList encNat))
    (hm : ComputableInPolyTime mStar encIn encNat)
    (hσ : ComputableInPolyTime σWord encIn encBits) :
    ComputableInPolyTime
      (fun a => qsdhFinish P (cap a) (d a) (powers a) (f a) (mStar a) (σWord a))
      encIn (encProd encNat encBits) := by
  realize_ppt [qsdhFinish]

theorem isPPT_qsdhAdversary (P : PairingGroupFamily) {deg : ℕ → ℕ}
    (hdeg : ComputableInPolyTime deg encUnary encUnary) {A : WeakForger P} (hA : A.IsPPT) :
    QSDHAdversary.IsPPT (qsdhAdversary P deg A) := by
  rcases hA with ⟨hcommit, hforge⟩
  rw [QSDHAdversary.IsPPT]
  realize_ppt [qsdhAdversary]

/-! ### Three-hop security proof and asymptotic theorems -/

private noncomputable def weakCmaIdealInner (P : BiDecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) (α x : ZMod (P.G₀.order d)) : Game :=
  let q := P.G₀.order d
  let g₀' := α • P.G₀.generator d
  let pk : PublicKey P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d g₀', P.G₁.encode d (x • P.G₁.generator d)⟩
  let sigs := List.map (fun m : ℕ =>
    if m < q then (weakSign g₀' x (m : ZMod q)).map (P.G₀.encode d) else none) msgs
  (ProbComp.eval (A.forge n pk sigs st)).bind fun (mStar, σWord) =>
    PMF.pure (decide ((∀ m ∈ msgs, m ≠ mStar) ∧ weakVerifyWord P pk mStar σWord = true))

private noncomputable def weakCmaIdealExperiment (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  weakCmaIdealInner P A n d msgs st α x

private noncomputable def qsdhIdealInner (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (x : ZMod (P.G₀.order d))
    (msgs : List ℕ) (st : A.State) : PMF Bool :=
  let powers := P.G₀.powerTable d (deg n) x
  let uWord := P.G₁.encode d (x • P.G₁.generator d)
  if deg n < msgs.length then
    PMF.pure (decide (x + (0 : ZMod (P.G₀.order d)) ≠ 0 ∧
      ([] : List Bool) = P.G₀.encode d ((x + (0 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
  else if uWord == P.G₁.encode d 0 then
    PMF.pure (decide (x + ((1 : ℕ) : ZMod (P.G₀.order d)) ≠ 0 ∧
      powers.getD 0 [] = P.G₀.encode d
        ((x + ((1 : ℕ) : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))
  else
    let q := P.G₀.order d
    let validMsgs := msgs.filter fun m => decide (m < q)
    match qsdhFindZero P d powers validMsgs with
    | some m =>
      PMF.pure (decide (x + ((m + 1 : ℕ) : ZMod q) ≠ 0 ∧
        powers.getD 0 [] = P.G₀.encode d ((x + ((m + 1 : ℕ) : ZMod q))⁻¹ • P.G₀.generator d)))
    | none => do
      let β ← PMF.uniformOfFintype (ZMod q)ˣ
      let cap := P.G₀.elemLenBound d
      let f := polyProd q (β : ZMod q).val validMsgs
      let g₀Word := P.G₀.evalPowers cap d f powers
      let sigs := qsdhSimSignatures P cap d powers f msgs
      let pkSim : PublicKey P := ⟨d, g₀Word, uWord⟩
      let (mStar, σWord) ← ProbComp.eval (A.forge n pkSim sigs st)
      let res := qsdhFinish P cap d powers f mStar σWord
      PMF.pure (decide (x + (res.1 : ZMod q) ≠ 0 ∧
        res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d)))

private noncomputable def qsdhIdealExperiment (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) : Game := do
  let d ← setup n
  let (msgs, st) ← ProbComp.eval (A.commit n d)
  let x ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  qsdhIdealInner P deg A n d x msgs st

private theorem advantage_weakCmaCommit_ideal_le (P : BiDecodablePairingGroupFamily)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (msgs : List ℕ) (st : A.State) :
    Game.advantage
      ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
        (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
          fun (mStar, σWord) =>
            PMF.pure (decide ((∀ m ∈ msgs, m ≠ mStar) ∧ weakVerifyWord P pk mStar σWord = true)))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun x =>
          weakCmaIdealInner P A n d msgs st α x) ≤ 2 / 2 ^ n := by
  let kα : ZMod (P.G₀.order d) → Game := fun α =>
    (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun x =>
      weakCmaIdealInner P A n d msgs st α (x : ZMod (P.G₀.order d))
  have hrew : ((ProbComp.eval (weakKeyGen P.toPairingGroupFamily n d)).bind fun (pk, sk) =>
      (ProbComp.eval (A.forge n pk (msgs.map (weakSignWord P.toPairingGroupFamily sk)) st)).bind
        fun (mStar, σWord) =>
          PMF.pure (decide ((∀ m ∈ msgs, m ≠ mStar) ∧ weakVerifyWord P pk mStar σWord = true))) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).bind fun r => kα (r : ZMod (P.G₀.order d)) := by
    simp only [weakKeyGen, weakKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α hα => ?_
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    obtain ⟨hα1, hαlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hα
    obtain ⟨hx1, hxlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hx
    dsimp only [kα, weakCmaIdealInner]
    rw [P.G₀.smul_encode, P.G₁.smul_encode]
    have hsigs : msgs.map (weakSignWord P.toPairingGroupFamily ⟨d, α, x⟩) =
        List.map (fun m : ℕ =>
          if m < P.G₀.order d then
            (weakSign ((α : ZMod (P.G₀.order d)) • P.G₀.generator d)
              (x : ZMod (P.G₀.order d)) (m : ZMod (P.G₀.order d))).map (P.G₀.encode d)
          else none) msgs :=
      List.map_congr_left fun m _ => by
        by_cases hmq : m < P.G₀.order d
        · rw [ite_eq_left hmq]
          exact weakSignWord_eq_map_weakSign P.toPairingGroupFamily ⟨d, α, x⟩ m
            (show 0 < α by omega) hαlt (show 0 < x by omega) hxlt hmq
        · rw [ite_eq_right hmq]
          exact (weakSignWord_eq_none_iff P.toPairingGroupFamily ⟨d, α, x⟩ m).mpr
            fun h => hmq h.2.2.2.2.1
    rw [hsigs]
  rw [hrew]
  have h1 := P.G₀.advantage_bind_sampleNonzeroExp_units_le n d kα
  have h2 := Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) _ _
    fun α => P.G₀.advantage_bind_sampleNonzeroExp_units_le n d (weakCmaIdealInner P A n d msgs st α)
  game_trans using [h1, h2]

private theorem advantage_weakCmaGame_weakCmaIdealGame_le (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ) :
    Game.advantage (weakCmaGame P setup A n) (weakCmaIdealExperiment P setup A n) ≤ 2 / 2 ^ n := by
  unfold weakCmaGame weakCmaIdealExperiment
  peel_binds d res
  exact advantage_weakCmaCommit_ideal_le P A n d res.1 res.2

private theorem qsdhFindZero_some_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg) :
    (∀ m, qsdhFindZero P d (P.G₀.powerTable d deg x) msgs = some m →
      x + (m : ZMod (P.G₀.order d)) = 0) ∧
    (qsdhFindZero P d (P.G₀.powerTable d deg x) msgs = none →
      ∀ m ∈ msgs, x + (m : ZMod (P.G₀.order d)) ≠ 0) := by
  by_cases hempty : msgs = []
  · subst hempty
    simp [qsdhFindZero]
  · have hpos : 1 ≤ deg := by
      have : 0 < msgs.length := List.length_pos_of_ne_nil hempty
      omega
    have hp0 := P.G₀.getD_powerTable d deg x (Nat.zero_le deg)
    have hp1 := P.G₀.getD_powerTable d deg x hpos
    have hpred : ∀ m : ℕ,
        (P.G₀.add (d, (P.G₀.powerTable d deg x).getD 1 [],
          P.G₀.smul (d, m, (P.G₀.powerTable d deg x).getD 0 [])) == P.G₀.encode d 0) =
          decide (x + (m : ZMod (P.G₀.order d)) = 0) := by
      intro m
      rw [hp0, hp1, pow_zero, pow_one, one_smul, P.G₀.smul_encode, P.G₀.add_encode]
      refine Bool.eq_iff_iff.mpr ?_
      rw [beq_iff_eq, decide_eq_true_eq, (P.G₀.encode_injective d).eq_iff, ← add_smul,
        ← zero_smul (ZMod (P.G₀.order d)) (P.G₀.generator d)]
      exact (P.G₀.smul_generator_injective d).eq_iff
    constructor
    · intro m hm
      unfold qsdhFindZero at hm
      have hmem := List.find?_some hm
      simpa only [hpred m, decide_eq_true_eq] using hmem
    · intro hnone m hm
      unfold qsdhFindZero at hnone
      have hfalse := List.find?_eq_none.mp hnone m hm
      rw [hpred m, decide_eq_true_eq] at hfalse
      exact hfalse

private theorem evalPowers_polyDivLinear_powers (P : PairingGroupFamily) (d : P.G₀.Desc)
    (deg : ℕ) (x : ZMod (P.G₀.order d)) (f : List ℕ) (m : ℕ) (hf_len : f.length ≤ deg + 1) :
    P.G₀.evalPowers (P.G₀.elemLenBound d) d (polyDivLinear (P.G₀.order d) m f).1
        (P.G₀.powerTable d deg x) =
      P.G₀.encode d (Polynomial.evalCoeffList x
        ((polyDivLinear (P.G₀.order d) m f).1.map Nat.cast) • P.G₀.generator d) := by
  have hdiv_len : (polyDivLinear (P.G₀.order d) m f).1.length ≤ deg + 1 :=
    (polyDivLinear_quot_length_le f).trans hf_len
  exact P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
    (polyDivLinear (P.G₀.order d) m f).1 (P.G₀.powerTable d deg x) x (P.G₀.generator d)
    (by simpa using hdiv_len) fun i hi => P.G₀.getElem_powerTable d deg x _

private theorem uWord_beq_zero_of_unit (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : (ZMod (P.G₀.order d))ˣ) :
    (P.G₁.encode d ((x : ZMod (P.G₀.order d)) • P.G₁.generator d) == P.G₁.encode d 0) = false :=
  beq_false_of_ne fun h => x.ne_zero
    (P.G₁.toFamily.smul_generator_injective d (by simpa using P.G₁.encode_injective d h))

private theorem qsdhSimSignatures_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (hnone : ∀ m ∈ msgs.filter (fun m => decide (m < P.G₀.order d)),
      x + (m : ZMod (P.G₀.order d)) ≠ 0)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : Polynomial.evalCoeffList x
      ((polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val
        (msgs.filter fun m => decide (m < P.G₀.order d))).map Nat.cast) =
      (α : ZMod (P.G₀.order d))) :
    let q := P.G₀.order d
    let powers := P.G₀.powerTable d deg x
    let validMsgs := msgs.filter fun m => decide (m < q)
    let f := polyProd q (β : ZMod q).val validMsgs
    qsdhSimSignatures P (P.G₀.elemLenBound d) d powers f msgs =
      List.map (fun m : ℕ =>
        if m < q then
          (weakSign ((α : ZMod q) • P.G₀.generator d) x (m : ZMod q)).map (P.G₀.encode d)
        else none) msgs := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  let validMsgs := msgs.filter fun m => decide (m < q)
  let f := polyProd q (β : ZMod q).val validMsgs
  have hf_len : f.length ≤ deg + 1 :=
    (polyProd_length_le q _ validMsgs).trans
      (Nat.succ_le_succ ((List.length_filter_le _ _).trans hle))
  refine List.map_congr_left fun m hm => ?_
  by_cases hmq : m < q
  · rw [ite_eq_left hmq, ite_eq_left hmq]
    have hmValid : m ∈ validMsgs := List.mem_filter.mpr ⟨hm, decide_eq_true hmq⟩
    have hrem0 : (polyDivLinear q m f).2 = 0 := by
      have hev := evalCoeffList_polyDivLinear (m := m) hpos f (-(m : ZMod q))
      rw [evalCoeffList_polyProd hpos, List.prod_eq_zero (List.mem_map.mpr
        ⟨m, hmValid, neg_add_cancel _⟩), mul_zero, neg_add_cancel, zero_mul, zero_add] at hev
      rw [← ZMod.val_natCast_of_lt (polyDivLinear_rem_lt (m := m) hpos f), ← hev, ZMod.val_zero]
    have hq_eval : Polynomial.evalCoeffList x ((polyDivLinear q m f).1.map Nat.cast) =
        (x + (m : ZMod q))⁻¹ * (α : ZMod q) := by
      have hev := evalCoeffList_polyDivLinear (m := m) hpos f x
      rw [hf_eval, hrem0, Nat.cast_zero, add_zero] at hev
      simpa only [← mul_assoc, inv_mul_cancel₀ (hnone m hmValid), one_mul] using
        (congrArg ((x + (m : ZMod q))⁻¹ * ·) hev).symm
    rw [evalPowers_polyDivLinear_powers P d deg x f m hf_len, hq_eval]
    simp only [weakSign, hnone m hmValid, ↓reduceIte, Option.map_some, weakSignVal, smul_smul]
  · rw [ite_eq_right hmq, ite_eq_right hmq]

private theorem qsdhFinish_win_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (deg : ℕ)
    (x : ZMod (P.G₀.order d)) (msgs : List ℕ) (hle : msgs.length ≤ deg)
    (β α : (ZMod (P.G₀.order d))ˣ)
    (hf_eval : Polynomial.evalCoeffList x
      ((polyProd (P.G₀.order d) (β : ZMod (P.G₀.order d)).val
        (msgs.filter fun m => decide (m < P.G₀.order d))).map Nat.cast) =
      (α : ZMod (P.G₀.order d)))
    (mStar : ℕ) (σWord : List Bool)
    (hfresh : ∀ m ∈ msgs, m ≠ mStar)
    (hver : weakVerifyWord P
      ⟨d, P.G₀.encode d ((α : ZMod (P.G₀.order d)) • P.G₀.generator d),
        P.G₁.encode d (x • P.G₁.generator d)⟩ mStar σWord = true) :
    let q := P.G₀.order d
    let powers := P.G₀.powerTable d deg x
    let validMsgs := msgs.filter fun m => decide (m < q)
    let f := polyProd q (β : ZMod q).val validMsgs
    let res := qsdhFinish P.toPairingGroupFamily (P.G₀.elemLenBound d) d powers f mStar σWord
    x + (res.1 : ZMod q) ≠ 0 ∧
      res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d) := by
  let q := P.G₀.order d
  have hq : q.Prime := P.G₀.prime_order d
  let validMsgs := msgs.filter fun m => decide (m < q)
  let f := polyProd q (β : ZMod q).val validMsgs
  have hf_len : f.length ≤ deg + 1 :=
    (polyProd_length_le q _ validMsgs).trans
      (Nat.succ_le_succ ((List.length_filter_le _ _).trans hle))
  obtain ⟨hmStarLt, hxne, hσ⟩ := eq_encode_inv_of_weakVerifyWord P d α x mStar σWord hver
  have hfreshZ : ∀ m ∈ validMsgs, (m : ZMod q) ≠ (mStar : ZMod q) := fun m hm heq => by
    obtain ⟨hmMsgs, hmLt⟩ := List.mem_filter.mp hm
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (decide_eq_true_eq.mp hmLt), ZMod.val_natCast_of_lt hmStarLt] at hval
    exact hfresh m hmMsgs hval
  refine ⟨hxne, ?_⟩
  dsimp only [qsdhFinish]
  have hrem_spec : 0 < (polyDivLinear q mStar f).2 ∧ (polyDivLinear q mStar f).2 < q ∧
      Nat.Coprime (polyDivLinear q mStar f).2 q := by
    simpa only [f, ZMod.natCast_zmod_val] using
      polyDivLinear_polyProd_rem_ne_zero hq validMsgs
        ((ZMod.natCast_zmod_val (β : ZMod q)).symm ▸ β.ne_zero) hfreshZ
  have hev := evalCoeffList_polyDivLinear (m := mStar) hq.pos f x
  rw [hf_eval] at hev
  have hrem0 : ((polyDivLinear q mStar f).2 : ZMod q) ≠ 0 := fun hz =>
    (Nat.ne_of_gt hrem_spec.1) (by
      simpa only [ZMod.val_natCast_of_lt hrem_spec.2.1, ZMod.val_zero] using congrArg ZMod.val hz)
  have hcalc : ((polyDivLinear q mStar f).2 : ZMod q)⁻¹ *
      ((x + (mStar : ZMod q))⁻¹ * (α : ZMod q) +
        (-1) * Polynomial.evalCoeffList x ((polyDivLinear q mStar f).1.map Nat.cast)) =
      (x + (mStar : ZMod q))⁻¹ := by
    rw [hev]
    field_simp [hxne, hrem0]
    ring
  rw [hσ, evalPowers_polyDivLinear_powers P.toPairingGroupFamily d deg x f mStar hf_len,
    P.G₀.smul_encode, P.G₀.add_encode, P.G₀.smul_encode,
    BinaryGcd.natCast_modInv_eq_inv hq.pos hrem_spec.2.2, ZMod.natCast_self_sub_one q,
    smul_smul, ← add_smul, smul_smul, hcalc]

private theorem qsdhIdeal_none_case_le (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (x : (ZMod (P.G₀.order d))ˣ) (msgs : List ℕ) (st : A.State) (hle : msgs.length ≤ deg n)
    (hnone : ∀ m ∈ msgs.filter (fun m => decide (m < P.G₀.order d)),
      (x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)) ≠ 0)
    (hfind : qsdhFindZero P.toPairingGroupFamily d
      (P.G₀.powerTable d (deg n) (x : ZMod (P.G₀.order d)))
      (msgs.filter fun m => decide (m < P.G₀.order d)) = none) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
        weakCmaIdealInner P A n d msgs st α (x : ZMod (P.G₀.order d))) true ≤
      qsdhIdealInner P.toPairingGroupFamily deg A n d (x : ZMod (P.G₀.order d)) msgs st true := by
  let q := P.G₀.order d
  have hpos : 0 < q := (P.G₀.prime_order d).pos
  dsimp only [qsdhIdealInner]
  simp only [Nat.not_lt.mpr hle, uWord_beq_zero_of_unit P.toPairingGroupFamily d x,
    Bool.false_eq_true, ↓reduceIte, hfind]
  let validMsgs := msgs.filter fun m => decide (m < q)
  let prodUnit : (ZMod q)ˣ := Units.mk0
    ((List.map (fun m : ℕ => (x : ZMod q) + (m : ZMod q)) validMsgs).prod)
    (List.prod_ne_zero fun h0 => by
      obtain ⟨m, hm, hzm⟩ := List.mem_map.mp h0
      exact hnone m hm hzm)
  rhl_prob_le
  rhl_rnd using (Equiv.mulRight prodUnit).symm with α
  let β : (ZMod q)ˣ := (Equiv.mulRight prodUnit).symm α
  let powers := P.G₀.powerTable d (deg n) (x : ZMod q)
  let f := polyProd q (β : ZMod q).val validMsgs
  have hf_len : f.length ≤ deg n + 1 :=
    (polyProd_length_le q _ validMsgs).trans
      (Nat.succ_le_succ ((List.length_filter_le _ _).trans hle))
  have hf_eval : Polynomial.evalCoeffList (x : ZMod q) (f.map Nat.cast) = (α : ZMod q) := by
    rw [← Equiv.apply_symm_apply (Equiv.mulRight prodUnit) α]
    dsimp [f, β, prodUnit]
    rw [evalCoeffList_polyProd hpos, ZMod.natCast_zmod_val]
  have hg₀_eq : P.G₀.evalPowers (P.G₀.elemLenBound d) d f powers =
      P.G₀.encode d ((α : ZMod q) • P.G₀.generator d) := by
    rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      f powers (x : ZMod q) (P.G₀.generator d) (by simpa [powers] using hf_len)
      (fun i _ => P.G₀.getElem_powerTable _ _ _ _), hf_eval]
  dsimp only [weakCmaIdealInner]
  rw [hg₀_eq,
    qsdhSimSignatures_eq P.toPairingGroupFamily d (deg n) (x : ZMod q) msgs hle hnone β α hf_eval]
  rhl_bind with res
  rhl_pure
  simp only [decide_eq_true_eq]
  exact fun ⟨h1, h2⟩ =>
    qsdhFinish_win_eq P d (deg n) (x : ZMod q) msgs hle β α hf_eval res.1 res.2 h1 h2

private theorem succProbability_weakCmaIdealGame_le_qsdhIdealGame
    (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaIdealExperiment P setup A n) ≤
      Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) := by
  unfold weakCmaIdealExperiment qsdhIdealExperiment
  refine Game.succProbability_mono (Cslib.Probability.PMF.bind_apply_mono_on_support
    (setup n) true fun d hd => Cslib.Probability.PMF.bind_apply_mono_on_support _ true
      fun ⟨msgs, st⟩ hcommit => ?_)
  have hle : msgs.length ≤ deg n := hbound d hd (msgs, st) hcommit
  have hnotlt : ¬ deg n < msgs.length := Nat.not_lt.mpr hle
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun x =>
      weakCmaIdealInner P A n d msgs st α x) true ≤ _
  rw [PMF.bind_comm]
  refine (Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun x _ => ?_).trans
    (PMF.uniformOfFintype_units_bind_le_uniformOfFintype
      (fun x => qsdhIdealInner P.toPairingGroupFamily deg A n d x msgs st) ?_)
  · let validMsgs := msgs.filter fun m => decide (m < P.G₀.order d)
    have hfz := qsdhFindZero_some_iff P.toPairingGroupFamily d (deg n)
      (x : ZMod (P.G₀.order d)) validMsgs ((List.length_filter_le _ _).trans hle)
    cases hf : qsdhFindZero P.toPairingGroupFamily d
        (P.G₀.powerTable d (deg n) (x : ZMod (P.G₀.order d))) validMsgs with
    | some m =>
      have hm0 := hfz.1 m hf
      have hsum : (x : ZMod (P.G₀.order d)) + ((m + 1 : ℕ) : ZMod (P.G₀.order d)) = 1 := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hm0, zero_add]
      dsimp only [validMsgs] at hf
      dsimp only [qsdhIdealInner]
      simp only [hnotlt, uWord_beq_zero_of_unit P.toPairingGroupFamily d x, Bool.false_eq_true,
        ↓reduceIte, hf, P.G₀.getD_powerTable d (deg n) _ (Nat.zero_le _), pow_zero, one_smul,
        hsum, inv_one, and_true, decide_eq_true (one_ne_zero : (1 : ZMod (P.G₀.order d)) ≠ 0),
        PMF.pure_apply_self]
      exact PMF.coe_le_one _ _
    | none => exact qsdhIdeal_none_case_le P deg A n d x msgs st hle (hfz.2 hf) hf
  · dsimp only [qsdhIdealInner]
    simp only [hnotlt, ↓reduceIte, zero_smul, beq_self_eq_true, Nat.cast_one, zero_add, inv_one,
      one_smul, P.G₀.getD_powerTable d (deg n) 0 (Nat.zero_le _), pow_zero, and_true,
      decide_eq_true (one_ne_zero : (1 : ZMod (P.G₀.order d)) ≠ 0), PMF.pure_apply_self]

private theorem advantage_qsdhIdealInner_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (A : WeakForger P) (n : ℕ) (d : P.G₀.Desc) (msgs : List ℕ) (st : A.State)
    (x : ZMod (P.G₀.order d)) :
    Game.advantage (qsdhIdealInner P deg A n d x msgs st)
      (let inp : QSDHInput P :=
        ⟨d, P.G₀.powerTable d (deg n) x, P.G₁.encode d (x • P.G₁.generator d)⟩
      let rest : ProbComp (ℕ × List Bool) :=
        if deg n < msgs.length then return (0, [])
        else if inp.uWord == P.G₁.encode d 0 then return (1, inp.powers.getD 0 [])
        else
          let q := P.G₀.order d
          let validMsgs := msgs.filter fun m => decide (m < q)
          match qsdhFindZero P d inp.powers validMsgs with
          | some m => return (m + 1, inp.powers.getD 0 [])
          | none => do
            let β ← P.G₀.sampleNonzeroExp n d
            let cap := P.G₀.elemLenBound d
            let f := polyProd q β validMsgs
            let g₀Word := P.G₀.evalPowers cap d f inp.powers
            let sigs := qsdhSimSignatures P cap d inp.powers f msgs
            let pkSim : PublicKey P := ⟨d, g₀Word, inp.uWord⟩
            let (mStar, σWord) ← A.forge n pkSim sigs st
            return qsdhFinish P cap d inp.powers f mStar σWord
      (ProbComp.eval rest).bind fun (c, σWord) =>
        PMF.pure (decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
          σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d)))) ≤
      1 / 2 ^ n := by
  by_cases hlt : deg n < msgs.length
  · simp [qsdhIdealInner, hlt]
  · simp only [qsdhIdealInner, hlt, ↓reduceIte]
    cases hu0 : (P.G₁.encode d (x • P.G₁.generator d) == P.G₁.encode d 0) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hf : qsdhFindZero P d (P.G₀.powerTable d (deg n) x)
          (msgs.filter fun m => decide (m < P.G₀.order d)) with
      | some m => simp
      | none =>
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
        rw [Game.advantage_comm]
        let kβ : ZMod (P.G₀.order d) → Game := fun β =>
          let q := P.G₀.order d
          let cap := P.G₀.elemLenBound d
          let powers := P.G₀.powerTable d (deg n) x
          let validMsgs := msgs.filter fun m => decide (m < q)
          let f := polyProd q β.val validMsgs
          let g₀Word := P.G₀.evalPowers cap d f powers
          let sigs := qsdhSimSignatures P cap d powers f msgs
          let pkSim : PublicKey P := ⟨d, g₀Word, P.G₁.encode d (x • P.G₁.generator d)⟩
          (ProbComp.eval (A.forge n pkSim sigs st)).bind fun ⟨mStar, σWord⟩ =>
            let res := qsdhFinish P cap d powers f mStar σWord
            PMF.pure (decide (x + (res.1 : ZMod q) ≠ 0 ∧
              res.2 = P.G₀.encode d ((x + (res.1 : ZMod q))⁻¹ • P.G₀.generator d)))
        refine le_of_eq_of_le ?_ (P.G₀.advantage_bind_sampleNonzeroExp_units_le n d kβ)
        refine congrArg (fun g => Game.advantage g _) ?_
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun β hβ => ?_
        have hr := P.G₀.mem_support_sampleNonzeroExp n d hβ
        simp only [kβ, ZMod.val_natCast_of_lt hr.2]

private theorem advantage_qsdhIdealGame_qsdhGame_le (P : PairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P) (n : ℕ) :
    Game.advantage (qsdhIdealExperiment P deg setup A n)
      (qsdhGame P deg setup (qsdhAdversary P deg A) n) ≤ 1 / 2 ^ n := by
  unfold qsdhIdealExperiment qsdhGame qsdhAdversary
  peel_binds d res x
  exact advantage_qsdhIdealInner_le P deg A n d res.1 res.2 x

/-- Concrete security reduction: any Weak-CMA forger whose first stage outputs at most `deg n`
messages wins `weakCmaGame` with probability at most the success probability of `qsdhAdversary`
plus `3 / 2 ^ n`. -/
theorem succProbability_weakCmaGame_le (P : BiDecodablePairingGroupFamily) (deg : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : WeakForger P.toPairingGroupFamily) (n : ℕ)
    (hbound : ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Game.succProbability (weakCmaGame P setup A n) ≤
      Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
        (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
  have h1 := Game.succProbability_le_add_of_advantage_le
    (advantage_weakCmaGame_weakCmaIdealGame_le P setup A n)
  have h2 := succProbability_weakCmaIdealGame_le_qsdhIdealGame P deg setup A n hbound
  have h3 := Game.succProbability_le_add_of_advantage_le
    (advantage_qsdhIdealGame_qsdhGame_le P.toPairingGroupFamily deg setup A n)
  calc Game.succProbability (weakCmaGame P setup A n)
      ≤ Game.succProbability (weakCmaIdealExperiment P setup A n) + 2 / 2 ^ n := h1
    _ ≤ Game.succProbability (qsdhIdealExperiment P.toPairingGroupFamily deg setup A n) +
        2 / 2 ^ n := add_le_add h2 le_rfl
    _ ≤ (Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 1 / 2 ^ n) + 2 / 2 ^ n :=
        add_le_add h3 le_rfl
    _ = Game.succProbability (qsdhGame P.toPairingGroupFamily deg setup
          (qsdhAdversary P.toPairingGroupFamily deg A) n) + 3 / 2 ^ n := by
        rw [add_assoc, ← add_div]
        norm_num

/-- Step toward weak chosen-message unforgeability: under `QSDHHard`, any uniform strict-PPT
weak forger whose first-stage message list has polynomially bounded length `≤ deg n` succeeds with
negligible probability. -/
theorem QSDHHard.weakCma_bounded (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup) (deg : ℕ → ℕ)
    (hdeg : PolynomiallyBounded deg) (A : WeakForger P.toPairingGroupFamily) (hA : A.IsPPT)
    (hbound : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg n) :
    Negligible fun n => Game.succProbability (weakCmaGame P setup A n) := by
  unfold QSDHHard at hqsdh
  obtain ⟨c, k, hdeg_le⟩ := polynomiallyBounded_iff_le.mp hdeg
  let deg' : ℕ → ℕ := fun n => c * (n + 1) ^ k
  have hdeg'_poly : PolynomiallyBounded deg' := by dsimp [deg']; fun_prop
  have hdeg'_pt : ComputableInPolyTime deg' encUnary encUnary := by realize_ppt [deg']
  have hq := hqsdh deg' hdeg'_poly (qsdhAdversary P.toPairingGroupFamily deg' A)
    (isPPT_qsdhAdversary P.toPairingGroupFamily hdeg'_pt hA)
  have hbound' : ∀ n, ∀ d ∈ (setup n).support, ∀ res ∈ (ProbComp.eval (A.commit n d)).support,
      res.1.length ≤ deg' n := fun n d hd res hres => (hbound n d hd res hres).trans (hdeg_le n)
  have hpow : Negligible fun n : ℕ => ((1 / 2 : ℝ≥0) ^ n) :=
    negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hloss : Negligible fun n : ℕ => (3 / 2 ^ n : ℝ≥0) := by
    simpa only [mul_one_div, one_div_pow] using hpow.const_mul 3
  negligible using fun n => succProbability_weakCmaGame_le P deg' setup A n (hbound' n)

/-- Step toward full Boneh–Boyen signatures (`#5739`): under `QSDHHard` for any polynomially sized
parameter setup, the word-level Weak Boneh–Boyen signature scheme satisfies `WeakCMA`. -/
theorem QSDHHard.weakCma (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (hqsdh : QSDHHard P.toPairingGroupFamily setup)
    (hsetup : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k) :
    WeakCMA P setup := by
  intro A hA
  obtain ⟨c_s, k_s, hs⟩ := hsetup
  obtain ⟨c_a, k_a, ha⟩ := hA.1.length_le
  let deg : ℕ → ℕ := fun n => c_a * (2 * n + 1 + c_s * (n + 1) ^ k_s + 1) ^ k_a
  have hdeg_poly : PolynomiallyBounded deg := by dsimp [deg]; fun_prop
  refine QSDHHard.weakCma_bounded P setup hqsdh deg hdeg_poly A hA fun n d hd res hres => ?_
  have hlen1 := length_le_length_encList encNat res.1
  have hlen2 := length_le_encProd_left (encList encNat) A.encState res
  have hlen3 := ha (n, d) res hres
  have hsd := hs n d hd
  exact hlen1.trans (hlen2.trans (hlen3.trans
    (Nat.mul_le_mul_left c_a (Nat.pow_le_pow_left (by enc_len) k_a))))

end Cslib.Crypto.BonehBoyenSig
