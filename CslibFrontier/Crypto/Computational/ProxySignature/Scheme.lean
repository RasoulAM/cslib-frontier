/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Computational.SchnorrSignature
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Protocols.ProxySignature
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Word-level warrant-based Schnorr proxy signatures in the random-oracle model

This module gives the word-level algorithms, polynomial-time and strict-PPT certificates,
completeness, original-signer word extractor, shared random-oracle games, and
rogue-original-signer attack refutation for the unweighted two-Schnorr warrant-based proxy
signature variant (`Cslib.Crypto.Protocols.ProxySignature`, inspired by Kim-Park-Won, ICICS 1997,
omitting KPW97's and Boldyreva, Palacio, and Warinschi's (BPW) delegation-challenge weight on `skP`
and `pkP`, and omitting `pkO` from `Hw` and `(pkO, pkP)` from `Hm`).

## Security scope and unweighted-variant / BPW nuances

* **Single-honest-proxy malicious-proxy warrant EUF-CMA (`ProxyWarrantEUFCMA`)**: the original
  signer generates `(pkO, skO)` via `nonzeroSigKeyGen` and the single proxy generates `(pkP, skP)`
  via `nonzeroSigKeyGen` (excluding identity public keys). The forger receives the encoded bundle
  `(pkO, pkP, skP)` (no rogue-key or multi-proxy choice of `pkP`) and has adaptive oracle access to
  a delegation oracle `Delegate(w)` (drawing nonzero delegation nonces via `sampleNonzeroExp`;
  channel `false`) and a shared tagged random oracle (`Hw` on `proxyHwPoint`, `Hm` on
  `proxyHmPoint`; channel `true`). A forged `(msg, sig)` wins when it passes `proxyVerifyWord` under
  `(pkO, pkP)` (requiring non-identity `pkO` and nonzero `Hw` modulo `q`) and `sig.warrant` was
  never delegated. Because the forger holds `skP`, it can itself produce proxy signatures for every
  delegated warrant; security is proved under `PrimeOrderGroupFamily.DiscreteLog` for a
  deterministic setup `PMF.pure (description n)` in `Security.lean` and covers both corrupt-proxy
  and fresh-warrant outsider forgeries against `pkO`.
* **Fresh-`(w, m)` outsider reuse of delegated warrants (out of scope)**: when both `O` and `P`
  are honest and delegations remain confidential (`ProxySign(w, m)` oracle only), preventing
  outsider forgeries on fresh messages under an *already delegated* `(w, K)` requires a `ProxySign`
  simulator and `skP` extraction, left out of scope here.
* **Lack of proxy protection against a dishonest original signer
  (`not_proxyProtected_unweighted`)**: because
  `proxyPubKey Hw pkO pkP w K = K + Hw w pkP K • pkO + pkP` omits KPW97's delegation-challenge
  weight on `pkP` (leaving `+ pkP` unweighted), an original signer knowing `skO` (without `skP`)
  wins the proxy-protection game with probability `1 - 1 / 2 ^ m` whenever `2 ^ m ≤ q` (and at
  least `1 / 2` for every `m ≥ 1`, even in the random-oracle model;
  `originalSignerCancellationForger`, matching the fixed-group algebraic attack
  `Protocols.ProxySignature.succProbability_origSignerRogue_eq_one` in
  `CslibFrontier/Crypto/Protocols/ProxySignature/Concrete.lean`; compare the challenge-weighted
  Schnorr KPW variant in Boldyreva, Palacio, and Warinschi, IACR ePrint 2003/096 /
  *Journal of Cryptology* 25 (2012)). In addition, `proxyHwPoint` omits `pkO` and
  `proxyHmPoint` omits `(pkO, pkP)`; `ProxyWarrantEUFCMA` fixes honestly generated `(pkO, pkP)`,
  while rogue-key re-attribution remains possible against unconstrained verifier keys.

## Main definitions

* `Cslib.Crypto.ProxySignature.WordDelegation`, `WordProxySig`, `ProxyWarrantKeys`: wire structures
  with `enc_structure` encodings and total polynomial-time decoders.
* `Cslib.Crypto.ProxySignature.proxyHwPoint`, `proxyHmPoint`: disjoint query-point embeddings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyPubKeyWord`, `proxyDelegateCoins`,
  `proxyDeriveSkWord`, `proxySignCoins`, `proxyVerifyDelegationWord`, `proxyVerifyWord`: word
  operations for the unweighted two-Schnorr proxy signature variant.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyDelegateROM`, `proxySignROM`,
  `proxyVerifyROM`: sampled native random-oracle programs (`IsOraclePPTOn`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyWarrantEncodedROMScheme`,
  `proxyWarrantNativeROMScheme`, `proxyWarrantWordROMScheme`: ROM signature-style schemes for the
  malicious-proxy warrant-unforgeability game.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordProxyWarrantEufCmaGame`,
  `ProxyWarrantEUFCMA`: native word EUF-CMA game and asymptotic notion.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.wordProxyProtectionGame`,
  `originalSignerCancellationForger`: proxy-protection game and overwhelming unweighted-variant
  cancellation attack.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyVerifyWord_honest`,
  `eval_proxyVerifyROM_honest`: honest completeness of word delegation and proxy signing.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.exists_closeTo_wordProxyWarrantEufCmaGame`,
  `closeTo_wordProxyWarrantEufCmaGame_of_savedWordReplay`: reduction of native forgers to
  call-bounded typed-game forgers with sampling slack.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.succProbability_originalSignerCancellation`,
  `not_proxyProtected_unweighted`: the unweighted two-Schnorr variant fails proxy protection
  against dishonest original signers.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996 / IEICE Trans. Fundamentals 1996.
* S. Kim, S. Park, and D. Won, *Proxy Signatures, Revisited*, ICICS 1997.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, IACR ePrint 2003/096 / *Journal of Cryptology* 25 (2012).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
  Protocols.ProxySignature Interactive OracleComp
open scoped ENNReal NNReal

namespace ProxySignature

/-- Wire delegation record `(warrant, commitK, respSigma)` matching
`Protocols.ProxySignature.Delegation`. -/
@[ext]
structure WordDelegation where
  /-- Authorization warrant bits. -/
  warrant : List Bool
  /-- Encoded delegation commitment `commitK = encode (k • g)`. -/
  commitK : List Bool
  /-- Encoded delegation scalar `respSigma = (k + Hw w pkP K * skO) mod q`. -/
  respSigma : List Bool
  deriving DecidableEq

/-- Encoding of `WordDelegation` as a right-nested product of bit strings. -/
enc_structure encWordDelegation : WordDelegation where
  warrant : encBits, commitK : encBits, respSigma : encBits

/-- Total polynomial-time decoder for `WordDelegation`. -/
@[expose] def decodeWordDelegation : Decoder encWordDelegation :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (w, k, r) => ⟨w, k, r⟩) (fun d => (d.warrant, d.commitK, d.respSigma))
    (fun _ => rfl) (fun d => by simp [encWordDelegation_apply])

/-- `decodeWordDelegation.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeWordDelegation :
    ComputableInPolyTime decodeWordDelegation.decode encBits encWordDelegation :=
  decodeWordDelegation.computableInPolyTime

/-- Wire proxy signature record `(warrant, commitK, sigR, sigS)` matching
`Protocols.ProxySignature.ProxySig`. -/
@[ext]
structure WordProxySig where
  /-- Authorization warrant bits. -/
  warrant : List Bool
  /-- Encoded delegation commitment word. -/
  commitK : List Bool
  /-- Encoded ephemeral signing commitment `sigR = encode (r • g)`. -/
  sigR : List Bool
  /-- Encoded Schnorr signature response `sigS`. -/
  sigS : List Bool
  deriving DecidableEq

/-- Encoding of `WordProxySig` as a right-nested product of bit strings. -/
enc_structure encWordProxySig : WordProxySig where
  warrant : encBits, commitK : encBits, sigR : encBits, sigS : encBits

/-- Total polynomial-time decoder for `WordProxySig`. -/
@[expose] def decodeWordProxySig : Decoder encWordProxySig :=
  (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))).map
    (fun (w, k, r, s) => ⟨w, k, r, s⟩)
    (fun s => (s.warrant, s.commitK, s.sigR, s.sigS))
    (fun _ => rfl) (fun s => by simp [encWordProxySig_apply])

/-- `decodeWordProxySig.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeWordProxySig :
    ComputableInPolyTime decodeWordProxySig.decode encBits encWordProxySig :=
  decodeWordProxySig.computableInPolyTime

/-- Public input bundle `(pkO, pkP, skP)` handed to the malicious-proxy forger in the
warrant-unforgeability game. -/
@[ext]
structure ProxyWarrantKeys where
  /-- Encoded original signer public key `pkO`. -/
  pkO : List Bool
  /-- Encoded proxy signer public key `pkP`. -/
  pkP : List Bool
  /-- Encoded proxy signer secret key `skP`. -/
  skP : List Bool
  deriving DecidableEq

/-- Encoding of `ProxyWarrantKeys` as a right-nested product of bit strings. -/
enc_structure encProxyWarrantKeys : ProxyWarrantKeys where
  pkO : encBits, pkP : encBits, skP : encBits

/-- Total polynomial-time decoder for `ProxyWarrantKeys`. -/
@[expose] def decodeProxyWarrantKeys : Decoder encProxyWarrantKeys :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).map
    (fun (pkO, pkP, skP) => ⟨pkO, pkP, skP⟩) (fun k => (k.pkO, k.pkP, k.skP))
    (fun _ => rfl) (fun k => by simp [encProxyWarrantKeys_apply])

/-- `decodeProxyWarrantKeys.decode` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_decodeProxyWarrantKeys :
    ComputableInPolyTime decodeProxyWarrantKeys.decode encBits encProxyWarrantKeys :=
  decodeProxyWarrantKeys.computableInPolyTime

/-- Encoding of four bit strings as a right-nested product, named so compound proxy
key/delegation/verification inputs stay concise in public statements. -/
abbrev encBitQuad : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits (encProd encBits encBits))

/-- Domain-separated query embedding for delegation hash `Hw (warrant, pkP, commitK)` (tag
`false`). -/
@[expose] def proxyHwPoint : (List Bool × List Bool × List Bool) ↪ List Bool where
  toFun p := encProd encBool (encProd encBits (encProd encBits encBits)) (false, p)
  inj' _ _ h := Prod.mk.inj ((encProd encBool _).injective h) |>.2

/-- `proxyHwPoint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyHwPoint {γ : Type} {encIn : γ ↪ List Bool}
    {w pkP commitK : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits)
    (hpkP : ComputableInPolyTime pkP encIn encBits)
    (hK : ComputableInPolyTime commitK encIn encBits) :
    ComputableInPolyTime (fun x => proxyHwPoint (w x, pkP x, commitK x)) encIn encBits := by
  polytime [proxyHwPoint]

/-- Domain-separated query embedding for signing hash `Hm (warrant, commitK, msg, sigR)` (tag
`true`). -/
@[expose] def proxyHmPoint : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool where
  toFun p := encProd encBool encBitQuad (true, p)
  inj' _ _ h := Prod.mk.inj ((encProd encBool _).injective h) |>.2

/-- `proxyHmPoint` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyHmPoint {γ : Type} {encIn : γ ↪ List Bool}
    {w commitK msg sigR : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits)
    (hK : ComputableInPolyTime commitK encIn encBits)
    (hm : ComputableInPolyTime msg encIn encBits)
    (hR : ComputableInPolyTime sigR encIn encBits) :
    ComputableInPolyTime (fun x => proxyHmPoint (w x, commitK x, msg x, sigR x)) encIn encBits := by
  polytime [proxyHmPoint]

/-- `proxyHwPoint` and `proxyHmPoint` have strictly disjoint images. -/
theorem proxyHwPoint_ne_proxyHmPoint (a : List Bool × List Bool × List Bool)
    (b : List Bool × List Bool × List Bool × List Bool) :
    proxyHwPoint a ≠ proxyHmPoint b := by
  intro h
  simp [proxyHwPoint, proxyHmPoint, encProd_apply, encBool_apply, delimit] at h

/-- For any prime-order modulus `q ≥ 2` and positive bit-width `m ≥ 1`, at least half of all
uniform `m`-bit strings reduce to a nonzero residue modulo `q`. -/
theorem half_le_uniform_ofBits_mod_ne_zero {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    (2⁻¹ : ℝ≥0) ≤ Game.succProbability ((PMF.uniformOfFintype (BitString m)).map
      fun c => decide (ofBits (List.ofFn c) % q ≠ 0)) := by
  rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let flip : BitString (m' + 1) ≃ BitString (m' + 1) :=
    { toFun := fun c i => if i = 0 then !c 0 else c i
      invFun := fun c i => if i = 0 then !c 0 else c i
      left_inv := fun c => funext fun i => by by_cases h : i = 0 <;> simp [h]
      right_inv := fun c => funext fun i => by by_cases h : i = 0 <;> simp [h] }
  let P : BitString (m' + 1) → Prop := fun c => ofBits (List.ofFn c) % q ≠ 0
  have hcons (b : Bool) (l : List Bool) :
      ofBits (b :: l) = (if b then 1 else 0) + 2 * ofBits l := by
    cases b <;> simp [ofBits, Nat.bit, Nat.add_comm]
  have hor : ∀ c, P c ∨ P (flip c) := fun c => by
    have h1 : ofBits (List.ofFn c) = (if c 0 then 1 else 0) +
        2 * ofBits (List.ofFn fun i : Fin m' => c i.succ) := by rw [List.ofFn_succ, hcons]
    have h2 : ofBits (List.ofFn (flip c)) = (if !c 0 then 1 else 0) +
        2 * ofBits (List.ofFn fun i : Fin m' => c i.succ) := by
      rw [List.ofFn_succ, hcons]
      simp [flip, Fin.succ_ne_zero]
    by_contra h
    dsimp only [P] at h
    push Not at h
    obtain ⟨ha, hb⟩ := h
    rw [h1] at ha
    rw [h2] at hb
    cases hc : c 0 <;>
      simp only [hc, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        zero_add] at ha hb
    · rw [Nat.add_mod, ha, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hb
      exact one_ne_zero hb
    · rw [Nat.add_mod, hb, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at ha
      exact one_ne_zero ha
  let w : BitString (m' + 1) → ℝ≥0∞ := fun c => if P c then 1 else 0
  have hsum_le : (Fintype.card (BitString (m' + 1)) : ℝ≥0∞) ≤ 2 * ∑ c, w c :=
    calc (Fintype.card (BitString (m' + 1)) : ℝ≥0∞)
        = ∑ _c : BitString (m' + 1), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ c, (w c + w (flip c)) :=
          Finset.sum_le_sum fun c _ => by rcases hor c with h | h <;> simp [w, h]
      _ = 2 * ∑ c, w c := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp flip w, two_mul]
  have hmap : ((PMF.uniformOfFintype (BitString (m' + 1))).map
      fun c => decide (P c)) true = (Fintype.card (BitString (m' + 1)) : ℝ≥0∞)⁻¹ * ∑ c, w c := by
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by
      by_cases h : P c <;> simp [w, h, PMF.uniformOfFintype_apply]
  rw [hmap]
  calc (2 : ℝ≥0∞)⁻¹
      = (2 : ℝ≥0∞)⁻¹ * ((Fintype.card (BitString (m' + 1)) : ℝ≥0∞)⁻¹ *
          (Fintype.card (BitString (m' + 1)) : ℝ≥0∞)) := by
        rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), mul_one]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * ((Fintype.card (BitString (m' + 1)) : ℝ≥0∞)⁻¹ * (2 * ∑ c, w c)) := by
        gcongr
    _ = (Fintype.card (BitString (m' + 1)) : ℝ≥0∞)⁻¹ * ∑ c, w c := by
        rw [mul_left_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc (2 : ℝ≥0∞)⁻¹,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end ProxySignature

namespace DecodablePrimeOrderGroupFamily

open Cslib.Crypto.ProxySignature

variable (F : DecodablePrimeOrderGroupFamily)

/-- Encode a typed `Protocols.ProxySignature.Delegation` as a `WordDelegation`. -/
@[expose] def encodeDelegation (d : F.Desc)
    (del : Delegation (F.Carrier d) (List Bool) (F.order d)) : WordDelegation :=
  ⟨del.warrant, F.encode d del.commitK, F.toPrimeOrderGroupFamily.encScalar d del.respSigma⟩

/-- Unweighted derived proxy public key word `commitK + (ofBits hwOut) • pkO + pkP`. -/
@[expose] def proxyPubKeyWord (input : F.Desc × List Bool × List Bool × List Bool × List Bool) :
    List Bool :=
  let (d, pkO, pkP, commitK, hwOut) := input
  F.add (d, F.add (d, commitK, F.smul (d, ofBits hwOut, pkO)), pkP)

/-- On encoded group elements, `proxyPubKeyWord` equals the encoding of
`Protocols.ProxySignature.proxyPubKey`. -/
@[simp] theorem proxyPubKeyWord_encode (d : F.Desc) (uO uP K : F.Carrier d)
    (hwOut : List Bool) :
    F.proxyPubKeyWord (d, F.encode d uO, F.encode d uP, F.encode d K, hwOut) =
      F.encode d (K + (ofBits hwOut : ZMod (F.order d)) • uO + uP) := by
  simp only [proxyPubKeyWord, F.smul_encode, F.add_encode]

/-- `proxyPubKeyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyPubKeyWord :
    ComputableInPolyTime F.proxyPubKeyWord (encProd F.encDesc encBitQuad) encBits := by
  fun_prop [proxyPubKeyWord]

/-- Deterministic word delegation from commitment coins `kBits` and challenge word `hwOut`. -/
@[expose] def proxyDelegateCoins
    (input : F.Desc × List Bool × List Bool × List Bool × List Bool) : WordDelegation :=
  let (d, skO, warrant, kBits, hwOut) := input
  ⟨warrant, F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits),
    F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skO, kBits, hwOut)⟩

/-- `proxyDelegateCoins` agrees with `encodeDelegation` on scalar inputs. -/
@[simp] theorem proxyDelegateCoins_encScalar (d : F.Desc) (xO k : ZMod (F.order d))
    (warrant hwOut : List Bool) :
    F.proxyDelegateCoins (d, F.toPrimeOrderGroupFamily.encScalar d xO, warrant,
        F.toPrimeOrderGroupFamily.encScalar d k, hwOut) =
      F.encodeDelegation d
        ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩ := by
  simp [proxyDelegateCoins, encodeDelegation]

/-- `proxyDelegateCoins` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyDelegateCoins :
    ComputableInPolyTime F.proxyDelegateCoins (encProd F.encDesc encBitQuad) encWordDelegation := by
  let E := encProd F.encDesc encBitQuad
  have hp : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × List Bool =>
        (p.2.2.1, F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, p.2.2.2.1),
          F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2)))
      E (encProd encBits (encProd encBits encBits)) := by fun_prop
  exact hp.of_enc_eq fun x => by simp [proxyDelegateCoins, encWordDelegation_apply]

/-- Unweighted word proxy signing secret derivation `(ofBits del.respSigma + ofBits skP) mod q`. -/
@[expose] def proxyDeriveSkWord (input : F.Desc × List Bool × WordDelegation) : List Bool :=
  let (d, skP, del) := input
  ((ofBits del.respSigma + ofBits skP) % F.order d).bits

/-- On encoded scalars, `proxyDeriveSkWord` equals `encScalar d (deriveProxySk xP del)`. -/
@[simp] theorem proxyDeriveSkWord_encScalar (d : F.Desc) (xP : ZMod (F.order d))
    (del : Delegation (F.Carrier d) (List Bool) (F.order d)) :
    F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xP, F.encodeDelegation d del) =
      F.toPrimeOrderGroupFamily.encScalar d (deriveProxySk xP del) := by
  simp only [proxyDeriveSkWord, encodeDelegation, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, deriveProxySk]
  congr 1
  rw [← ZMod.val_natCast (F.order d), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- `proxyDeriveSkWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyDeriveSkWord :
    ComputableInPolyTime F.proxyDeriveSkWord
      (encProd F.encDesc (encProd encBits encWordDelegation)) encBits := by
  fun_prop [proxyDeriveSkWord]

/-- Deterministic word proxy signing from delegation `del`, derived proxy secret `skProxy`,
message nonce `rBits`, and challenge `hmOut`. -/
@[expose] def proxySignCoins
    (input : F.Desc × List Bool × WordDelegation × List Bool × List Bool) : WordProxySig :=
  let (d, skProxy, del, rBits, hmOut) := input
  ⟨del.warrant, del.commitK, F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits),
    F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skProxy, rBits, hmOut)⟩

/-- `proxySignCoins` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxySignCoins :
    ComputableInPolyTime F.proxySignCoins
      (encProd F.encDesc (encProd encBits (encProd encWordDelegation (encProd encBits encBits))))
      encWordProxySig := by
  polytime [proxySignCoins]

private theorem mod_ne_zero_iff_zmod_ne_zero (d : F.Desc) (w : List Bool) :
    (ofBits w % F.order d != 0) = true ↔ (ofBits w : ZMod (F.order d)) ≠ 0 := by
  simp only [bne_iff_ne, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- Word delegation verification against explicit challenge `hwOut`. Rejects identity original
public keys (`pkO = F.encode d 0`) and zero warrant challenges (`ofBits hwOut ≡ 0 [MOD q]`). -/
@[expose] def proxyVerifyDelegationWord
    (input : F.Desc × List Bool × WordDelegation × List Bool) : Bool :=
  let (d, pkO, del, hwOut) := input
  (pkO != F.encode d 0) && (ofBits hwOut % F.order d != 0) &&
    F.toPrimeOrderGroupFamily.encodeSchnorrVerify d pkO del.commitK hwOut del.respSigma

/-- `proxyVerifyDelegationWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyVerifyDelegationWord :
    ComputableInPolyTime F.proxyVerifyDelegationWord
      (encProd F.encDesc (encProd encBits (encProd encWordDelegation encBits))) encBool := by
  have hs : ComputableInPolyTime
      (fun p : F.Desc × List Bool × WordDelegation × List Bool =>
        F.toPrimeOrderGroupFamily.encodeSchnorrVerify p.1 p.2.1 p.2.2.1.commitK
          p.2.2.2 p.2.2.1.respSigma)
      (encProd F.encDesc (encProd encBits (encProd encWordDelegation encBits))) encBool :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_encodeSchnorrVerify_comp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  polytime [proxyVerifyDelegationWord]

/-- On a canonical original public key `pkO = F.encode d uO`, `proxyVerifyDelegationWord` accepts
if and only if `uO ≠ 0`, `hwOut` reduces to a nonzero scalar modulo `F.order d`, `del.commitK` is
canonical, and the delegation equation holds in `F.Carrier d`. -/
theorem proxyVerifyDelegationWord_encode (d : F.Desc) (uO : F.Carrier d)
    (del : WordDelegation) (hwOut : List Bool) :
    F.proxyVerifyDelegationWord (d, F.encode d uO, del, hwOut) = true ↔
      uO ≠ 0 ∧ (ofBits hwOut : ZMod (F.order d)) ≠ 0 ∧
      ∃ K : F.Carrier d, del.commitK = F.encode d K ∧
        (ofBits del.respSigma : ZMod (F.order d)) • F.generator d =
          K + (ofBits hwOut : ZMod (F.order d)) • uO := by
  simp only [proxyVerifyDelegationWord, Bool.and_eq_true,
    F.toPrimeOrderGroupFamily.bne_encode_zero, decide_eq_true_eq,
    F.mod_ne_zero_iff_zmod_ne_zero, F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff]
  constructor
  · rintro ⟨⟨huO, hhw⟩, h⟩
    refine ⟨huO, hhw, (ofBits del.respSigma : ZMod (F.order d)) • F.generator d -
      (ofBits hwOut : ZMod (F.order d)) • uO, h, by simp⟩
  · rintro ⟨huO, hhw, K, hK, h⟩
    refine ⟨⟨huO, hhw⟩, ?_⟩
    rw [hK, (F.encode_injective d).eq_iff, eq_sub_iff_add_eq]
    exact h.symm

/-- Word proxy signature verification against explicit challenges `(hwOut, hmOut)`. Enforces group
membership of `sig.commitK` via `F.isElem`, rejects identity original public keys
(`pkO = F.encode d 0`) and zero warrant challenges (`ofBits hwOut ≡ 0 [MOD q]`), and checks
`sig.sigR` via `encodeSchnorrVerify`. -/
@[expose] def proxyVerifyWord
    (input : F.Desc × List Bool × List Bool × WordProxySig × List Bool × List Bool) : Bool :=
  let (d, pkO, pkP, sig, hwOut, hmOut) := input
  F.isElem (d, sig.commitK) &&
    (pkO != F.encode d 0) &&
    (ofBits hwOut % F.order d != 0) &&
    F.toPrimeOrderGroupFamily.encodeSchnorrVerify d
      (F.proxyPubKeyWord (d, pkO, pkP, sig.commitK, hwOut)) sig.sigR hmOut sig.sigS

/-- `proxyVerifyWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyVerifyWord :
    ComputableInPolyTime F.proxyVerifyWord
      (encProd F.encDesc (encProd encBits (encProd encBits
        (encProd encWordProxySig (encProd encBits encBits)))))
      encBool := by
  have h2 : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × WordProxySig × List Bool × List Bool =>
        F.toPrimeOrderGroupFamily.encodeSchnorrVerify p.1
          (F.proxyPubKeyWord (p.1, p.2.1, p.2.2.1, p.2.2.2.1.commitK, p.2.2.2.2.1))
          p.2.2.2.1.sigR p.2.2.2.2.2 p.2.2.2.1.sigS)
      (encProd F.encDesc (encProd encBits (encProd encBits
        (encProd encWordProxySig (encProd encBits encBits))))) encBool :=
    F.toPrimeOrderGroupFamily.computableInPolyTime_encodeSchnorrVerify_comp
      (by fun_prop) (F.computableInPolyTime_proxyPubKeyWord.comp (by fun_prop))
      (by fun_prop) (by fun_prop) (by fun_prop)
  polytime [proxyVerifyWord]

/-- On canonical public keys `pkO = F.encode d uO` and `pkP = F.encode d uP`, `proxyVerifyWord`
accepts if and only if `uO ≠ 0`, `hwOut` reduces to a nonzero scalar modulo `F.order d`, and both
commitments are canonical encodings satisfying the unweighted proxy verification equation in
`F.Carrier d`. -/
theorem proxyVerifyWord_encode (d : F.Desc) (uO uP : F.Carrier d)
    (sig : WordProxySig) (hwOut hmOut : List Bool) :
    F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig, hwOut, hmOut) = true ↔
      uO ≠ 0 ∧ (ofBits hwOut : ZMod (F.order d)) ≠ 0 ∧
      ∃ K R : F.Carrier d, sig.commitK = F.encode d K ∧ sig.sigR = F.encode d R ∧
        (ofBits sig.sigS : ZMod (F.order d)) • F.generator d =
          R + (ofBits hmOut : ZMod (F.order d)) •
            (K + (ofBits hwOut : ZMod (F.order d)) • uO + uP) := by
  simp only [proxyVerifyWord, Bool.and_eq_true, F.isElem_eq_true_iff,
    F.toPrimeOrderGroupFamily.bne_encode_zero, decide_eq_true_eq,
    F.mod_ne_zero_iff_zmod_ne_zero]
  constructor
  · rintro ⟨⟨⟨⟨K, hK⟩, huO⟩, hhw⟩, h⟩
    rw [← hK, F.proxyPubKeyWord_encode,
      F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff] at h
    exact ⟨huO, hhw, K, _, hK.symm, h, by simp⟩
  · rintro ⟨huO, hhw, K, R, hK, hR, heq⟩
    refine ⟨⟨⟨⟨K, hK.symm⟩, huO⟩, hhw⟩, ?_⟩
    rw [hK, F.proxyPubKeyWord_encode, F.toPrimeOrderGroupFamily.encodeSchnorrVerify_eq_true_iff, hR,
      (F.encode_injective d).eq_iff]
    exact eq_sub_iff_add_eq.mpr heq.symm

/-- Word completeness: honest delegation followed by derived proxy signing verifies with
`proxyVerifyDelegationWord` and `proxyVerifyWord` for every nonzero original secret `xO ≠ 0`,
nonzero warrant challenge `(ofBits hwOut : ZMod (F.order d)) ≠ 0`, and any nonce scalars and
signing challenge word. -/
theorem proxyVerifyWord_honest (d : F.Desc) (xO xP k r : ZMod (F.order d))
    (warrant hwOut hmOut : List Bool)
    (hxO : xO ≠ 0) (hhw : (ofBits hwOut : ZMod (F.order d)) ≠ 0) :
    let pkO := F.encode d (xO • F.generator d)
    let pkP := F.encode d (xP • F.generator d)
    let del := F.proxyDelegateCoins
      (d, F.toPrimeOrderGroupFamily.encScalar d xO, warrant,
        F.toPrimeOrderGroupFamily.encScalar d k, hwOut)
    let skProxy := F.proxyDeriveSkWord (d, F.toPrimeOrderGroupFamily.encScalar d xP, del)
    let sig := F.proxySignCoins
      (d, skProxy, del, F.toPrimeOrderGroupFamily.encScalar d r, hmOut)
    F.proxyVerifyDelegationWord (d, pkO, del, hwOut) = true ∧
      F.proxyVerifyWord (d, pkO, pkP, sig, hwOut, hmOut) = true := by
  dsimp only
  rw [F.proxyDelegateCoins_encScalar, F.proxyDeriveSkWord_encScalar]
  have huO : xO • F.generator d ≠ 0 := by
    intro h
    rcases smul_eq_zero.mp h with hx | hg
    · exact hxO hx
    · exact F.generator_ne_zero d hg
  refine ⟨?_, ?_⟩
  · rw [F.proxyVerifyDelegationWord_encode]
    refine ⟨huO, hhw, k • F.generator d, rfl, ?_⟩
    simp only [encodeDelegation, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
      encNat_apply, ofBits_bits, ZMod.natCast_zmod_val, add_smul, mul_smul]
  · rw [F.proxyVerifyWord_encode]
    refine ⟨huO, hhw, k • F.generator d, r • F.generator d,
      by simp [proxySignCoins, encodeDelegation], by simp [proxySignCoins], ?_⟩
    have hs : (ofBits (F.proxySignCoins (d,
        F.toPrimeOrderGroupFamily.encScalar d (deriveProxySk xP
          ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩),
        F.encodeDelegation d
          ⟨warrant, k • F.generator d, k + (ofBits hwOut : ZMod (F.order d)) * xO⟩,
        F.toPrimeOrderGroupFamily.encScalar d r, hmOut)).sigS : ZMod (F.order d)) =
        r + (ofBits hmOut : ZMod (F.order d)) *
          (k + (ofBits hwOut : ZMod (F.order d)) * xO + xP) := by
      simp only [proxySignCoins, PrimeOrderGroupFamily.schnorrRespondBits,
        PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
        ofBits_bits, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        deriveProxySk]
    rw [hs, add_smul, mul_smul, add_smul, add_smul, mul_smul]

/-- Word extractor for original signer secret `skO` from two delegations or two proxy secrets
sharing `(K, uP)` at distinct `Hw` challenges `(c₁, c₂)`. -/
@[expose] def proxyExtractOriginalSk (d : F.Desc) (c₁ s₁ c₂ s₂ : List Bool) : List Bool :=
  (PrimeOrderGroupFamily.extractNat (F.order d) (ofBits c₁) (ofBits s₁)
    (ofBits c₂) (ofBits s₂)).bits

/-- `proxyExtractOriginalSk` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_proxyExtractOriginalSk {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {c₁ s₁ c₂ s₂ : γ → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hc₁ : ComputableInPolyTime c₁ encIn encBits)
    (hs₁ : ComputableInPolyTime s₁ encIn encBits)
    (hc₂ : ComputableInPolyTime c₂ encIn encBits)
    (hs₂ : ComputableInPolyTime s₂ encIn encBits) :
    ComputableInPolyTime (fun x => F.proxyExtractOriginalSk (d x) (c₁ x) (s₁ x) (c₂ x) (s₂ x))
      encIn encBits := by
  polytime [proxyExtractOriginalSk]

/-! ### Sampled native ROM oracle programs -/

/-- Native sampled warrant delegation oracle program (`FunctionOracleComp Unit (List Bool)`):
samples a nonzero nonce `k ← sampleNonzeroExp n d`, queries `proxyHwPoint (warrant, pkP, K)` for
`Hw`, and computes `respSigma`. -/
@[expose] noncomputable def proxyDelegateROM (n : ℕ) (d : F.Desc) (m : ℕ)
    (skO pkP warrant : List Bool) : FunctionOracleComp Unit (List Bool) := do
  let k ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)
  let kBits := (k % F.order d).bits
  let commitK := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits)
  let hwOut ← List.take m <$> ProbOracleComp.query ((), proxyHwPoint (warrant, pkP, commitK))
  return encWordDelegation (F.proxyDelegateCoins (d, skO, warrant, kBits, hwOut))

/-- `proxyDelegateROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxyDelegateROM :
    IsOraclePPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encBits encBits))))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × List Bool × List Bool =>
        F.proxyDelegateROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
    (encIn := encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encBits encBits)))))
    (n := fun p => p.1) (d := fun p => p.2.1) (by fun_prop) (by fun_prop)
  ppt [DecodablePrimeOrderGroupFamily.proxyDelegateROM]

/-- Native sampled proxy signing oracle program (`FunctionOracleComp Unit (List Bool)`): samples a
nonzero nonce `r ← sampleNonzeroExp n d`, queries `proxyHmPoint` for `Hm`, and returns
`encWordProxySig`. -/
@[expose] noncomputable def proxySignROM (n : ℕ) (d : F.Desc) (m : ℕ)
    (skProxy : List Bool) (del : WordDelegation) (msg : List Bool) :
    FunctionOracleComp Unit (List Bool) := do
  let r ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)
  let rBits := (r % F.order d).bits
  let sigR := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits)
  let hmOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHmPoint (del.warrant, del.commitK, msg, sigR))
  return encWordProxySig (F.proxySignCoins (d, skProxy, del, rBits, hmOut))

/-- `proxySignROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxySignROM :
    IsOraclePPTOn (encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encWordDelegation encBits))))) encBits
      (fun p : ℕ × F.Desc × ℕ × List Bool × WordDelegation × List Bool =>
        F.proxySignROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleNonzeroExp
    (encIn := encProd encUnary (encProd F.encDesc (encProd encUnary
      (encProd encBits (encProd encWordDelegation encBits)))))
    (n := fun p => p.1) (d := fun p => p.2.1) (by fun_prop) (by fun_prop)
  ppt [DecodablePrimeOrderGroupFamily.proxySignROM]

/-- Native proxy signature verification oracle program: queries `proxyHwPoint` and `proxyHmPoint`
and invokes `proxyVerifyWord`. -/
@[expose] noncomputable def proxyVerifyROM (d : F.Desc) (m : ℕ)
    (pkO pkP msg sigWord : List Bool) : FunctionOracleComp Unit Bool := do
  let sig := decodeWordProxySig.decode sigWord
  let hwOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHwPoint (sig.warrant, pkP, sig.commitK))
  let hmOut ← List.take m <$>
    ProbOracleComp.query ((), proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
  return F.proxyVerifyWord (d, pkO, pkP, sig, hwOut, hmOut)

/-- `proxyVerifyROM` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_proxyVerifyROM :
    IsOraclePPTOn (encProd F.encDesc (encProd encUnary encBitQuad)) encBool
      (fun p : F.Desc × ℕ × List Bool × List Bool × List Bool × List Bool =>
        F.proxyVerifyROM p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [DecodablePrimeOrderGroupFamily.proxyVerifyROM]

@[simp] private theorem proxyDelegateCoins_warrant (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skO warrant kBits hwOut : List Bool) :
    (F.proxyDelegateCoins (d, skO, warrant, kBits, hwOut)).warrant = warrant := rfl

@[simp] private theorem proxyDelegateCoins_commitK (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skO warrant kBits hwOut : List Bool) :
    (F.proxyDelegateCoins (d, skO, warrant, kBits, hwOut)).commitK =
      F.toPrimeOrderGroupFamily.schnorrCommitBits (d, kBits) := rfl

@[simp] private theorem proxySignCoins_warrant (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, rBits, hmOut)).warrant = del.warrant := rfl

@[simp] private theorem proxySignCoins_commitK (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, rBits, hmOut)).commitK = del.commitK := rfl

@[simp] private theorem proxySignCoins_sigR (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (skProxy : List Bool) (del : WordDelegation) (rBits hmOut : List Bool) :
    (F.proxySignCoins (d, skProxy, del, rBits, hmOut)).sigR =
      F.toPrimeOrderGroupFamily.schnorrCommitBits (d, rBits) := rfl

private theorem oracle_mem_support_lookup {Query : Type} [DecidableEq Query] {m : ℕ} {q : Query}
    {tr : List (Query × BitString m)} {res : BitString m × List (Query × BitString m)}
    (h : res ∈ ((oracle (BitString m) q).run tr).support) :
    @List.lookup _ _ instBEqOfDecidableEq q res.2 = some res.1 ∧
      ∀ k v, @List.lookup _ _ instBEqOfDecidableEq k tr = some v →
        @List.lookup _ _ instBEqOfDecidableEq k res.2 = some v := by
  have h' := @RandomOracle.mem_support_memoize_lookup Query (BitString m)
    instBEqOfDecidableEq inferInstance (fun _ => PMF.uniformOfFintype (BitString m))
    q tr res.2 res.1 h
  exact ⟨h'.1, h'.2.1⟩

private theorem succProbability_uniform_bitString_ofBits_ne_zero (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) :
    Game.succProbability ((PMF.uniformOfFintype (BitString m)).map
      fun c => decide ((ofBits (List.ofFn c) : ZMod (F.order d)) ≠ 0)) =
      1 - (1 / 2 ^ m : ℝ≥0) := by
  have hiff : ∀ c : BitString m,
      (ofBits (List.ofFn c) : ZMod (F.order d)) ≠ 0 ↔ c ≠ fun _ => false := fun c => by
    constructor
    · intro hne hc
      subst hc
      exact hne (by simp [List.ofFn_const, ofBits_replicate_false])
    · intro hc heq
      have hlt2 : ofBits (List.ofFn c) < 2 ^ m := by
        simpa only [List.length_ofFn] using ofBits_lt_two_pow (List.ofFn c)
      have hlt : ofBits (List.ofFn c) < F.order d := hlt2.trans_le hm
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      have h0 : ofBits (List.ofFn (fun _ : Fin m => false)) = 0 := by
        simp [List.ofFn_const, ofBits_replicate_false]
      exact hc (List.ofFn_injective (ofBits_injective_of_length_eq (by simp) (hv.trans h0.symm)))
  let μ : PMF Bool := (PMF.uniformOfFintype (BitString m)).map
    fun c => decide ((ofBits (List.ofFn c) : ZMod (F.order d)) ≠ 0)
  have hfalse : μ false = (2 ^ m : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (fun _ => false) (fun c hc => by simp [(hiff c).mpr hc])]
    simp [PMF.uniformOfFintype_apply, List.ofFn_const, ofBits_replicate_false,
      Fintype.card_bool, Fintype.card_fin]
  have hsum : μ true + μ false = 1 := by
    simpa [Fintype.sum_bool] using μ.tsum_coe
  have htop : (2 ^ m : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
  have htrue : μ true = 1 - (2 ^ m : ℝ≥0∞)⁻¹ := ENNReal.eq_sub_of_add_eq htop (hfalse ▸ hsum)
  rw [Game.succProbability, htrue, ← ENNReal.coe_inj, ENNReal.coe_toNNReal (by simp),
    ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_div (by positivity), ENNReal.coe_one,
    ENNReal.coe_pow, ENNReal.coe_ofNat, one_div]

/-- Native ROM completeness: for any nonzero original secret `xO ≠ 0`, proxy secret `xP`, challenge
width `2 ^ m ≤ F.order d`, warrant, and message, running `proxyDelegateROM`, deriving `skProxy`,
running `proxySignROM`, and verifying with `proxyVerifyROM` against a shared lazy random oracle
accepts with exact probability `1 - 1 / 2 ^ m` (rejecting only the all-zero `Hw` challenge). -/
theorem eval_proxyVerifyROM_honest (n : ℕ) (d : F.Desc) (m : ℕ)
    (hm : 2 ^ m ≤ F.order d)
    (xO xP : ZMod (F.order d)) (hxO : xO ≠ 0) (warrant msg : List Bool) :
    let pkO := F.encode d (xO • F.generator d)
    let skO := F.toPrimeOrderGroupFamily.encScalar d xO
    let pkP := F.encode d (xP • F.generator d)
    let skP := F.toPrimeOrderGroupFamily.encScalar d xP
    let reply : Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
      fun q cache => ((oracle (BitString m) q.2).run cache).map (Prod.map List.ofFn id)
    Game.succProbability ((ProbOracleComp.runWith reply (do
      let delWord ← F.proxyDelegateROM n d m skO pkP warrant
      let del := decodeWordDelegation.decode delWord
      let skProxy := F.proxyDeriveSkWord (d, skP, del)
      let sigWord ← F.proxySignROM n d m skProxy del msg
      F.proxyVerifyROM d m pkO pkP msg sigWord) []).map Prod.fst) =
      1 - (1 / 2 ^ m : ℝ≥0) := by
  dsimp only
  simp only [proxyDelegateROM, proxySignROM, proxyVerifyROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    decodeWordDelegation.decode_enc, decodeWordProxySig.decode_enc,
    proxyDelegateCoins_warrant, proxyDelegateCoins_commitK,
    proxySignCoins_warrant, proxySignCoins_commitK, proxySignCoins_sigR]
  refine (congrArg Game.succProbability ?_).trans
    (F.succProbability_uniform_bitString_ofBits_ne_zero d hm)
  refine (PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
  have hk : (k % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (k : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]
  let ptW := proxyHwPoint (warrant, F.encode d (xP • F.generator d),
    F.toPrimeOrderGroupFamily.schnorrCommitBits (d, (k % F.order d).bits))
  have hor0 : (oracle (BitString m) ptW).run [] =
      (PMF.uniformOfFintype (BitString m)).map fun c => (c, [(ptW, c)]) := by
    simp [oracle, memoize, StateT.run, PMF.map, Function.comp_def]
  change ((oracle (BitString m) ptW).run []).bind _ = _
  rw [hor0, PMF.bind_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun c _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun y hy => ?_
  have hxw : @List.lookup _ _ instBEqOfDecidableEq ptW [(ptW, c)] = some c := by simp
  have hym := (oracle_mem_support_lookup hy).1
  have hyw := (oracle_mem_support_lookup hy).2 _ _ hxw
  rw [run_oracle_of_lookup_eq_some hyw, PMF.pure_bind,
    run_oracle_of_lookup_eq_some hym, PMF.pure_bind]
  have hr : (r % F.order d).bits =
      F.toPrimeOrderGroupFamily.encScalar d (r : ZMod (F.order d)) := by
    simp [PrimeOrderGroupFamily.encScalar, ZMod.val_natCast]
  have htakeC : List.take m (List.ofFn c) = List.ofFn c := List.take_of_length_le (by simp)
  have htakeY : List.take m (List.ofFn y.1) = List.ofFn y.1 := List.take_of_length_le (by simp)
  rw [hk, hr, htakeC, htakeY]
  dsimp only
  congr 1
  by_cases hhw : (ofBits (List.ofFn c) : ZMod (F.order d)) = 0
  · have hmod : (ofBits (List.ofFn c) % F.order d != 0) = false :=
      Bool.eq_false_iff.mpr fun h => ((F.mod_ne_zero_iff_zmod_ne_zero d _).mp h) hhw
    simp only [proxyVerifyWord, hmod, Bool.and_false, Bool.false_and, hhw, ne_eq,
      not_true_eq_false, decide_false]
  · simp only [decide_eq_true hhw]
    exact (F.proxyVerifyWord_honest d xO xP k r warrant _ _ hxO hhw).2

/-! ### Malicious-proxy warrant EUF-CMA schemes and games -/

/-- Actual native key generation returning encoded `(pkO, pkP, skP)` alongside encoded
`(skO, pkP)`, drawing both original and proxy keys from `nonzeroSigKeyGen` to exclude identity
public keys. -/
@[expose] noncomputable def proxyWarrantNativeKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let o ← F.toPrimeOrderGroupFamily.nonzeroSigKeyGen n d
  let p ← F.toPrimeOrderGroupFamily.nonzeroSigKeyGen n d
  return (encProxyWarrantKeys ⟨o.1, p.1, p.2⟩, encProd encBits encBits (o.2, p.1))

/-- `proxyWarrantNativeKeyGen` is uniformly strict PPT. -/
theorem isPPTOn_proxyWarrantNativeKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)
      (fun p => F.proxyWarrantNativeKeyGen p.1 p.2) := by
  have := F.toPrimeOrderGroupFamily.isPPTOn_nonzeroSigKeyGen
  ppt [DecodablePrimeOrderGroupFamily.proxyWarrantNativeKeyGen]

/-- Ideal encoded key distribution for the warrant-unforgeability game. -/
private noncomputable def proxyWarrantIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) := do
  let o ← F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d
  let p ← F.toPrimeOrderGroupFamily.schnorrIdealKeyGen d
  return (encProxyWarrantKeys ⟨o.1, p.1, p.2⟩, encProd encBits encBits (o.2, p.1))

/-- Replacing native nonzero key generation by ideal key generation loses at most
`2 * ((F.order d)⁻¹ + 1 / 2 ^ n)`. -/
private theorem closeTo_proxyWarrantNativeKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)) (F.proxyWarrantIdealKeyGen d)
      (2 * ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) : ℝ≥0) := by
  unfold proxyWarrantNativeKeyGen proxyWarrantIdealKeyGen
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  let δ : ℝ≥0 := (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n
  have hstep : (δ : ℝ≥0∞) + ((δ : ℝ≥0∞) + 0) = ((2 * δ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (by ring : δ + (δ + 0) = 2 * δ)
  rw [← hstep]
  refine (F.toPrimeOrderGroupFamily.closeTo_nonzeroSigKeyGen_uniform n d).bind fun _ _ =>
    (F.toPrimeOrderGroupFamily.closeTo_nonzeroSigKeyGen_uniform n d).bind fun _ _ =>
      CloseTo.refl _

/-- Concrete word-interface warrant-unforgeability ROM scheme with explicit key and nonce laws.
`sign` implements delegation `Delegate(w)` returning `encWordDelegation`; `verify` checks a decoded
`WordProxySig`. -/
@[expose] noncomputable def proxyWarrantEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d)
  signCoins _ _ := nonceLaw
  sign skWord warrant k :=
    let sk := (Decoder.bits.pair Decoder.bits).decode skWord
    let commitK := F.toPrimeOrderGroupFamily.schnorrCommitBits
      (d, F.toPrimeOrderGroupFamily.encScalar d k)
    (fun c => encWordDelegation (F.proxyDelegateCoins
      (d, sk.1, warrant, F.toPrimeOrderGroupFamily.encScalar d k, List.ofFn c))) <$>
      OracleComp.query (proxyHwPoint (warrant, sk.2, commitK))
  verify keysWord msg sigWord := do
    let keys := decodeProxyWarrantKeys.decode keysWord
    let sig := decodeWordProxySig.decode sigWord
    let cW ← OracleComp.query (proxyHwPoint (sig.warrant, keys.pkP, sig.commitK))
    let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
    return F.proxyVerifyWord (d, keys.pkO, keys.pkP, sig, List.ofFn cW, List.ofFn eM)

/-- The native warrant-unforgeability proxy signature ROM scheme at security parameter `n`, group
description `d`, and challenge width `m`, using `proxyWarrantNativeKeyGen` (`nonzeroSigKeyGen`)
and nonzero delegation nonces (`sampleNonzeroExp`). -/
@[expose] noncomputable def proxyWarrantNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.proxyWarrantEncodedROMScheme d m (ProbComp.eval (F.proxyWarrantNativeKeyGen n d))
    ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map Nat.cast)

/-- **Warrant-EUF-CMA game of a native word forger** against a proxy signature scheme. The forger
receives `encProxyWarrantKeys ⟨pkO, pkP, skP⟩`, queries `Delegate(w)` on channel `false` and the
shared tagged random oracle on channel `true`, and outputs `(msg, sigWord)`. It wins when
`sigWord` verifies under `(pkO, pkP)` and `sig.warrant` was never queried to `Delegate`. -/
@[expose] noncomputable def wordProxyWarrantEufCmaGame {SK Digest : Type} [Fintype Digest]
    [Nonempty Digest] (digestEncoding : Digest ↪ List Bool)
    (scheme : ROMSignature.Scheme (List Bool) SK (List Bool) (List Bool) (List Bool) Digest)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) : Game :=
  worldGame scheme (fun pk => routeWordProgram digestEncoding (forger pk))
    (fun verified msig pairs =>
      verified && !(pairs.map Prod.fst).contains (decodeWordProxySig.decode msig.2).warrant)

/-- **Asymptotic malicious-proxy warrant EUF-CMA security** in the random-oracle model for a
deterministic group description family `description` and challenge width `width`: every uniform
oracle-PPT forger holding `(pkO, pkP, skP)` with adaptive `Delegate` and shared-ROM oracle access
wins `wordProxyWarrantEufCmaGame` with negligible probability. -/
@[expose] def ProxyWarrantEUFCMA (description : ℕ → F.Desc) (width : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun forger n => wordProxyWarrantEufCmaGame (encBitString (width n))
      (F.proxyWarrantNativeROMScheme n (description n) (width n)) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Custom warrant-fresh EUF-CMA game on an explicit-coin `ROMSignature.Forger`. -/
@[expose] noncomputable def typedProxyWarrantEufCmaGame {PK SK : Type} {m : ℕ}
    (scheme : ROMSignature.Scheme PK SK (List Bool) (List Bool) (List Bool) (BitString m))
    (forger : Forger PK (List Bool) (List Bool) (List Bool) (BitString m)) : Game := do
  let keys ← scheme.keyGen
  let coins ← forger.coins
  let (msig, (roLog, delLog)) ← (interpret (handler scheme keys.2)
    (forger.forge keys.1 coins)).run ([], [])
  let verified ← (interpret (oracle (BitString m))
    (scheme.verify keys.1 msig.1 msig.2)).run roLog
  return verified.1 &&
    !(delLog.contains (decodeWordProxySig.decode msig.2).warrant)

/-- Equivalence between `typedProxyWarrantEufCmaGame` and `worldGame` with warrant freshness. -/
private theorem typedProxyWarrantEufCmaGame_eq_worldGame {PK SK : Type} {m : ℕ}
    (scheme : ROMSignature.Scheme PK SK (List Bool) (List Bool) (List Bool) (BitString m))
    (forger : Forger PK (List Bool) (List Bool) (List Bool) (BitString m)) :
    typedProxyWarrantEufCmaGame scheme forger = (do
      let keys ← scheme.keyGen
      let coins ← forger.coins
      Interactive.World.eval (world scheme keys.2)
        (worldRealize scheme keys.1 (liftOracleForger (forger.forge keys.1 coins))
          (fun verified msig pairs =>
            verified &&
              !(pairs.map Prod.fst).contains (decodeWordProxySig.decode msig.2).warrant))) := by
  unfold typedProxyWarrantEufCmaGame
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [eval_world_worldRealize_liftOracleForger,
    ← runWith_world_runLoggedForger_liftOracleForger]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
  rfl

/-- Canonical word-carrier scheme for `ProxyWarrantEUFCMA` (`PK = Carrier d × Carrier d × ZMod q`,
`SK = ZMod q × Carrier d`, `Sig = List Bool`). -/
@[expose] noncomputable def proxyWarrantWordROMScheme (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (ZMod (F.order d) × F.Carrier d) (List Bool) (List Bool) (List Bool) (BitString m) where
  keyGen := do
    let xO ← PMF.uniformOfFintype (ZMod (F.order d))
    let xP ← PMF.uniformOfFintype (ZMod (F.order d))
    return ((xO • F.generator d, xP • F.generator d, xP), (xO, xP • F.generator d))
  SignCoins := ZMod (F.order d)
  signCoins _ _ := PMF.uniformOfFintype (ZMod (F.order d))
  sign sk warrant k :=
    (fun c => encWordDelegation ⟨warrant, F.encode d (k • F.generator d),
      F.toPrimeOrderGroupFamily.encScalar d
        (k + (ofBits (List.ofFn c) : ZMod (F.order d)) * sk.1)⟩) <$>
      OracleComp.query (proxyHwPoint (warrant, F.encode d sk.2, F.encode d (k • F.generator d)))
  verify pk msg sigWord := do
    let (uO, uP, _) := pk
    let sig := decodeWordProxySig.decode sigWord
    let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
    let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
    return F.proxyVerifyWord
      (d, F.encode d uO, F.encode d uP, sig, List.ofFn cW, List.ofFn eM)

/-- Wrap a native word forger into an explicit-coin typed forger on `(uO, uP, xP)`. -/
@[expose] def proxyWarrantDecodedForger (d : F.Desc) {m : ℕ}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    Forger (F.Carrier d × F.Carrier d × ZMod (F.order d)) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  Coins := A.Coins
  coins := A.coins
  forge pk coins :=
    let (uO, uP, xP) := pk
    A.forge (encProxyWarrantKeys ⟨F.encode d uO, F.encode d uP,
      F.toPrimeOrderGroupFamily.encScalar d xP⟩) coins

/-- `proxyWarrantDecodedForger` preserves both call budgets. -/
theorem callBounded_proxyWarrantDecodedForger (d : F.Desc) {m : ℕ}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.proxyWarrantDecodedForger d A).CallBounded Qs Qro :=
  fun _ _ => hA _ _

/-- Ideal representation bridge between `proxyWarrantEncodedROMScheme` and
`proxyWarrantWordROMScheme`. -/
private theorem eufCmaGame_proxyWarrantEncodedROMScheme_eq (d : F.Desc) (m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    typedProxyWarrantEufCmaGame
        (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
          (PMF.uniformOfFintype (ZMod (F.order d)))) A =
      typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m)
        (F.proxyWarrantDecodedForger d A) := by
  unfold typedProxyWarrantEufCmaGame proxyWarrantDecodedForger
  have hkg1 : (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))).keyGen =
      (do
        let xO ← PMF.uniformOfFintype (ZMod (F.order d))
        let xP ← PMF.uniformOfFintype (ZMod (F.order d))
        return (encProxyWarrantKeys ⟨F.encode d (xO • F.generator d),
          F.encode d (xP • F.generator d), F.toPrimeOrderGroupFamily.encScalar d xP⟩,
          encProd encBits encBits
            (F.toPrimeOrderGroupFamily.encScalar d xO, F.encode d (xP • F.generator d)))) := by
    simp only [proxyWarrantEncodedROMScheme, proxyWarrantIdealKeyGen,
      PrimeOrderGroupFamily.schnorrIdealKeyGen, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_map, Function.comp_def]
  have hkg2 : (F.proxyWarrantWordROMScheme d m).keyGen =
      (do
        let xO ← PMF.uniformOfFintype (ZMod (F.order d))
        let xP ← PMF.uniformOfFintype (ZMod (F.order d))
        return ((xO • F.generator d, xP • F.generator d, xP),
          (xO, xP • F.generator d))) := rfl
  rw [hkg1, hkg2]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun xO _ =>
    PMF.bind_congr_on_support _ _ _ fun xP _ =>
      PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hhandler :
      handler (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        (PMF.uniformOfFintype (ZMod (F.order d))))
        (encProd encBits encBits
          (F.toPrimeOrderGroupFamily.encScalar d xO, F.encode d (xP • F.generator d))) =
      handler (F.proxyWarrantWordROMScheme d m) (xO, xP • F.generator d) := by
    funext q st
    cases q with
    | inl w =>
      simp only [handler, proxyWarrantEncodedROMScheme, proxyWarrantWordROMScheme,
        (Decoder.bits.pair Decoder.bits).decode_enc]
      simp only [proxyDelegateCoins_encScalar, encodeDelegation]
      simp only [PrimeOrderGroupFamily.schnorrCommitBits, PrimeOrderGroupFamily.encScalar,
        Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, ZMod.natCast_zmod_val,
        F.smul_encode]
    | inr x => rfl
  have hv1 (msg sigWord : List Bool) :
      (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        (PMF.uniformOfFintype (ZMod (F.order d)))).verify
        (encProxyWarrantKeys ⟨F.encode d (xO • F.generator d),
          F.encode d (xP • F.generator d), F.toPrimeOrderGroupFamily.encScalar d xP⟩)
        msg sigWord =
      (F.proxyWarrantWordROMScheme d m).verify
        (xO • F.generator d, xP • F.generator d, xP) msg sigWord := by
    simp only [proxyWarrantEncodedROMScheme, proxyWarrantWordROMScheme,
      decodeProxyWarrantKeys_apply_enc]
  rw [hhandler]
  simp only [hv1]
where
  decodeProxyWarrantKeys_apply_enc (k : ProxyWarrantKeys) :
      decodeProxyWarrantKeys.decode (encProxyWarrantKeys k) = k :=
    decodeProxyWarrantKeys.decode_enc k

/-- Native adaptive nonzero delegation sampling pays `(F.order d)⁻¹ + 1 / 2 ^ n` per delegation
call, preserving state. -/
private theorem closeTo_runWith_proxyWarrantEncodedROMScheme (d : F.Desc) (n m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool)
    {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map Nat.cast)) sk)
        program state)
      (runWith (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk) program state)
      (Qs * ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0)) := by
  apply IsCostBounded.closeTo_runWith (h := h)
  intro q st
  cases q with
  | inl w =>
    simpa only [signingCost, Nat.cast_one, one_mul, handler, proxyWarrantEncodedROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, OracleComp.runWith_eq_run_interpret] using
      (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExp_uniform n d).symm.bind_left fun k => do
        let signed ← runWith (oracle (BitString m))
          ((F.proxyWarrantEncodedROMScheme d m keyLaw
            (PMF.uniformOfFintype (ZMod (F.order d)))).sign sk w k) st.1
        return (signed.1, (signed.2, w :: st.2))
  | inr word =>
    simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using
      CloseTo.refl (handler (F.proxyWarrantEncodedROMScheme d m keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk (Sum.inr word) st)

/-- Statistical transport from `proxyWarrantNativeROMScheme` to `proxyWarrantWordROMScheme`. -/
private theorem closeTo_eufCmaGame_proxyWarrantNativeROMScheme (d : F.Desc) (n m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo
      (typedProxyWarrantEufCmaGame (F.proxyWarrantNativeROMScheme n d m) A)
      (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m)
        (F.proxyWarrantDecodedForger d A))
      ((Qs + 2 : ℕ) * ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0)) := by
  unfold proxyWarrantNativeROMScheme
  rw [← F.eufCmaGame_proxyWarrantEncodedROMScheme_eq d m A]
  have hhandler (sk : List Bool) :
      handler (F.proxyWarrantEncodedROMScheme d m (ProbComp.eval (F.proxyWarrantNativeKeyGen n d))
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map Nat.cast)) sk =
      handler (F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
        ((ProbComp.eval (F.toPrimeOrderGroupFamily.sampleNonzeroExp n d)).map Nat.cast)) sk :=
    funext fun q => funext fun _ => by cases q <;> rfl
  unfold typedProxyWarrantEufCmaGame
  simp only [PMF.monad_bind_eq_bind, hhandler]
  let δ : ℝ≥0 := (F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n
  have hloss : ((2 * δ : ℝ≥0) : ℝ≥0∞) + ↑Qs * (δ : ℝ≥0∞) =
      (Qs + 2 : ℕ) * (δ : ℝ≥0∞) := by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    exact_mod_cast (by
      push_cast
      ring : (2 * δ : ℝ≥0) + (Qs : ℝ≥0) * δ = (Qs + 2 : ℕ) * δ)
  rw [← hloss]
  simpa only [proxyWarrantEncodedROMScheme, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    OracleComp.runWith_eq_run_interpret] using
    (F.closeTo_proxyWarrantNativeKeyGen n d).bind (δ := Qs * δ) fun keys _ =>
      CloseTo.bind_right A.coins fun coins _ =>
        (F.closeTo_runWith_proxyWarrantEncodedROMScheme d n m (F.proxyWarrantIdealKeyGen d)
          keys.2 (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun forged => do
            let verified ← runWith (oracle (BitString m))
              ((F.proxyWarrantEncodedROMScheme d m (F.proxyWarrantIdealKeyGen d)
                (PMF.uniformOfFintype (ZMod (F.order d)))).verify
                keys.1 forged.1.1 forged.1.2) forged.2.1
            return verified.1 &&
              !(forged.2.2.contains (decodeWordProxySig.decode forged.1.2).warrant)

/-- Concrete fixed-parameter statistical transport from `wordProxyWarrantEufCmaGame` to
`typedProxyWarrantEufCmaGame` for any native word forger realized by `savedRawWordReplay` on
generated keys. -/
theorem closeTo_wordProxyWarrantEufCmaGame_of_savedWordReplay (d : F.Desc) (n m : ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hrun : ∀ keys ∈ (ProbComp.eval (F.proxyWarrantNativeKeyGen n d)).support,
      ∀ (Store : Type) (h : Bool × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith h ((encProd encBits encBits) <$> adv keys.1) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith h
              (savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
                c e keyC keyD (n, keys.1, coins)) s) :
    CloseTo
      (wordProxyWarrantEufCmaGame (encBitString m) (F.proxyWarrantNativeROMScheme n d m) adv)
      (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m)
        (F.proxyWarrantDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n)))
      ((savedCoinBudget c e keyC keyD n + 2 : ℕ) *
        ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0)) := by
  let A := savedCoinForger machine (encBitString m) c e keyC keyD n
  have hworld :
      wordProxyWarrantEufCmaGame (encBitString m) (F.proxyWarrantNativeROMScheme n d m) adv =
        typedProxyWarrantEufCmaGame (F.proxyWarrantNativeROMScheme n d m) A := by
    rw [typedProxyWarrantEufCmaGame_eq_worldGame]
    unfold wordProxyWarrantEufCmaGame worldGame proxyWarrantNativeROMScheme
      proxyWarrantEncodedROMScheme
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine eval_worldRealize_eq_bind _ keys.1 keys.2 _ _ _ (fun Store handler s => ?_) _
    have heq := congrArg (PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id))
      (hrun keys hkeys Store
        (fun req => interpret handler (wordQuery (encBitString m) req.1 req.2)) s)
    simp only [PMF.map_bind, ← ProbOracleComp.runWith_map, Functor.map_map,
      (Decoder.bits.pair Decoder.bits).decode_enc, id_map'] at heq
    rw [run_interpret_routeWordProgram, heq]
    refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    dsimp only [A, savedCoinForger, savedWordReplay]
    rw [savedRawWordReplay_eq_interpret machine (wordQuery (encBitString m))]
    simp only [ProbOracleComp.runWith_eq_run_interpret, liftOracleForger, interpret_map,
      interpret_sumHandler_savedRawWordReplay, interpret_interpret, ProbOracleComp.interpret_query]
  rw [hworld]
  exact F.closeTo_eufCmaGame_proxyWarrantNativeROMScheme d n m A
    (callBounded_savedCoinForger machine _ c e keyC keyD n)

/-- Convert any native oracle-PPT forger into a call-bounded typed-game forger with uniform
polynomial query budget and `(budget + 2) * ((F.order d)⁻¹ + 1 / 2 ^ n)` statistical closeness. -/
theorem exists_closeTo_wordProxyWarrantEufCmaGame
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordProxyWarrantEufCmaGame (encBitString (width n))
            (F.proxyWarrantNativeROMScheme n (description n) (width n)) (program n))
          (typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme (description n) (width n))
            (F.proxyWarrantDecodedForger (description n) A))
          ((budget + 2 : ℕ) *
            ((F.order (description n) : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_proxyWarrantNativeKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]; fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, _, _, hrun⟩ :=
    hprogram.exists_savedCoins_of_length_le keyC keyD
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD,
    isOraclePPTOn_savedWordReplay machine c e keyC keyD, fun n => ?_⟩
  refine ⟨callBounded_savedCoinForger machine (encBitString (width n)) c e keyC keyD n, ?_⟩
  refine F.closeTo_wordProxyWarrantEufCmaGame_of_savedWordReplay (description n) n (width n)
    machine c e keyC keyD (program n) fun keys hkeys Store h s => ?_
  have hkeylen : keys.1.length ≤ keyC * (n + 1) ^ keyD :=
    (length_le_encProd_left encBits encBits keys).trans
      ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))
  simpa only [savedRawWordReplay, ite_eq_left hkeylen] using hrun n keys.1 hkeylen Store h s

/-! ### Rogue-original-signer attack refuting unweighted proxy protection -/

/-- Minimal proxy-protection game against a corrupt original signer: `O` generates `(pkO, skO)`
and `P` generates `(pkP, skP)` via `nonzeroSigKeyGen`; an adversary receiving
`encProd encBits (encProd encBits encBits) (pkO, skO, pkP)` (without `skP`) and random-oracle
access wins when its output `(msg, sigWord)` passes `proxyVerifyROM`. -/
@[expose] noncomputable def wordProxyProtectionGame (d : F.Desc) (m n : ℕ)
    (forger : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    Game := do
  let o ← ProbComp.eval (F.toPrimeOrderGroupFamily.nonzeroSigKeyGen n d)
  let p ← ProbComp.eval (F.toPrimeOrderGroupFamily.nonzeroSigKeyGen n d)
  let keysWord := encProd encBits (encProd encBits encBits) (o.1, o.2, p.1)
  let reply (ι : Type) : ι × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
    fun q cache => ((oracle (BitString m) q.2).run cache).map (Prod.map List.ofFn id)
  let ((msg, sigWord), roLog) ← ProbOracleComp.runWith (reply Bool) (forger keysWord) []
  let verified ← ProbOracleComp.runWith (reply Unit)
    (F.proxyVerifyROM d m o.1 p.1 msg sigWord) roLog
  return verified.1

/-- Explicit rogue-original-signer cancellation attack on the unweighted variant
(`ProxySignature.lean`; compare the challenge-weighted Schnorr KPW variant in Boldyreva, Palacio,
and Warinschi, IACR ePrint 2003/096 / *Journal of Cryptology* 25 (2012)): decodes
`(pkO, skO, pkP)`, sets `commitK = 0 - pkP` so the unweighted `+ pkP` cancels out of
`proxyPubKeyWord`, then answers `Hw(w, pkP, commitK)` with `skForge = c * skO` and signs with
`sigR = 0`, never using `skP`. -/
@[expose] noncomputable def originalSignerCancellationForger (d : F.Desc) (m : ℕ)
    (keysWord : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let (_, skO, pkP) := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode keysWord
  let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (d, [])
  let commitK := F.add (d, zeroPt, F.smul (d, F.order d - 1, pkP))
  let hwOut ← List.take m <$> ProbOracleComp.query (true, proxyHwPoint ([], pkP, commitK))
  let skForge := F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skO, [], hwOut)
  let hmOut ← List.take m <$> ProbOracleComp.query (true, proxyHmPoint ([], commitK, [], zeroPt))
  let sigS := F.toPrimeOrderGroupFamily.schnorrRespondBits (d, skForge, [], hmOut)
  return ([], encWordProxySig ⟨[], commitK, zeroPt, sigS⟩)

/-- `originalSignerCancellationForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_originalSignerCancellationForger :
    IsOraclePPTOn (encProd F.encDesc (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p : F.Desc × ℕ × List Bool =>
        F.originalSignerCancellationForger p.1 p.2.1 p.2.2) := by
  let core : F.Desc × ℕ × List Bool × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool) := fun p => do
    let zeroPt := F.toPrimeOrderGroupFamily.schnorrCommitBits (p.1, [])
    let commitK := F.add (p.1, zeroPt, F.smul (p.1, F.order p.1 - 1, p.2.2.2))
    let hwOut ← List.take p.2.1 <$>
      ProbOracleComp.query (true, proxyHwPoint ([], p.2.2.2, commitK))
    let skForge := F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, p.2.2.1, [], hwOut)
    let hmOut ← List.take p.2.1 <$>
      ProbOracleComp.query (true, proxyHmPoint ([], commitK, [], zeroPt))
    let sigS := F.toPrimeOrderGroupFamily.schnorrRespondBits (p.1, skForge, [], hmOut)
    return ([], encWordProxySig ⟨[], commitK, zeroPt, sigS⟩)
  have hcore : IsOraclePPTOn (encProd F.encDesc (encProd encUnary (encProd encBits encBits)))
      (encProd encBits encBits) core := by
    ppt [core]
  have hprep : ComputableInPolyTime
      (fun p : F.Desc × ℕ × List Bool =>
        let keys := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode p.2.2
        (p.1, p.2.1, keys.2.1, keys.2.2))
      (encProd F.encDesc (encProd encUnary encBits))
      (encProd F.encDesc (encProd encUnary (encProd encBits encBits))) := by
    fun_prop
  have heq : (fun p : F.Desc × ℕ × List Bool =>
      F.originalSignerCancellationForger p.1 p.2.1 p.2.2) =
      core ∘ (fun p : F.Desc × ℕ × List Bool =>
        let keys := (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode p.2.2
        (p.1, p.2.1, keys.2.1, keys.2.2)) := by
    funext p
    dsimp only [originalSignerCancellationForger, Function.comp_def, core]
  rw [heq]
  exact hcore.preprocess hprep

private theorem wordProxyProtectionGame_originalSignerCancellation_eq (d : F.Desc) (m n : ℕ) :
    F.wordProxyProtectionGame d m n (F.originalSignerCancellationForger d m) =
      (PMF.uniformOfFintype (BitString m)).map
        fun c => decide ((ofBits (List.ofFn c) : ZMod (F.order d)) ≠ 0) := by
  unfold wordProxyProtectionGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨o1, o2⟩ ho => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨p1, p2⟩ hp => ?_).trans (PMF.bind_const _ _)
  obtain ⟨xO, hxO, rfl, rfl⟩ := F.toPrimeOrderGroupFamily.mem_support_eval_nonzeroSigKeyGen n d ho
  obtain ⟨xP, _, rfl, _⟩ := F.toPrimeOrderGroupFamily.mem_support_eval_nonzeroSigKeyGen n d hp
  have huO : xO • F.generator d ≠ 0 := fun h =>
    (smul_eq_zero.mp h).elim hxO (F.generator_ne_zero d)
  simp only [originalSignerCancellationForger, proxyVerifyROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure,
    pmf_norm, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode_enc,
    decodeWordProxySig.decode_enc]
  have hzero : F.toPrimeOrderGroupFamily.schnorrCommitBits (d, []) = F.encode d 0 := by
    have hnil : ofBits [] = 0 := rfl
    simp [PrimeOrderGroupFamily.schnorrCommitBits, F.smul_encode, hnil]
  have hneg : F.add (d, F.encode d 0,
      F.smul (d, F.order d - 1, F.encode d (xP • F.generator d))) =
      F.encode d (-(xP • F.generator d)) := by
    simp only [F.smul_encode, F.add_encode, zero_add]
    rw [Nat.cast_sub (F.prime_order d).pos, ZMod.natCast_self, zero_sub, Nat.cast_one,
      neg_one_smul]
  rw [hzero, hneg]
  let ptW := proxyHwPoint ([], F.encode d (xP • F.generator d),
    F.encode d (-(xP • F.generator d)))
  have hor0 : (oracle (BitString m) ptW).run [] =
      (PMF.uniformOfFintype (BitString m)).map fun c => (c, [(ptW, c)]) := by
    simp [oracle, memoize, StateT.run, PMF.map, Function.comp_def]
  change ((oracle (BitString m) ptW).run []).bind _ = _
  rw [hor0, PMF.bind_map, PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun cW _ =>
    PMF.bind_eq_pure_of_forall_mem_support fun eM heM => ?_
  have hcWlu : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq ptW [(ptW, cW)] =
      some cW := by simp
  have heMlu := (oracle_mem_support_lookup heM).1
  have hcWlu' := (oracle_mem_support_lookup heM).2 _ _ hcWlu
  rw [run_oracle_of_lookup_eq_some hcWlu', PMF.pure_bind,
    run_oracle_of_lookup_eq_some heMlu, PMF.pure_bind]
  have ht1 : List.take m (List.ofFn cW) = List.ofFn cW := List.take_of_length_le (by simp)
  have ht2 : List.take m (List.ofFn eM.1) = List.ofFn eM.1 := List.take_of_length_le (by simp)
  rw [ht1, ht2]
  dsimp only
  congr 1
  by_cases hhw : (ofBits (List.ofFn cW) : ZMod (F.order d)) = 0
  · have hmod : (ofBits (List.ofFn cW) % F.order d != 0) = false :=
      Bool.eq_false_iff.mpr fun h => ((F.mod_ne_zero_iff_zmod_ne_zero d _).mp h) hhw
    simp only [proxyVerifyWord, hmod, Bool.and_false, Bool.false_and, hhw, ne_eq,
      not_true_eq_false, decide_false]
  · simp only [decide_eq_true hhw]
    rw [F.proxyVerifyWord_encode]
    refine ⟨huO, hhw, -(xP • F.generator d), 0, rfl, rfl, ?_⟩
    have hnil : ofBits [] = 0 := rfl
    simp only [PrimeOrderGroupFamily.schnorrRespondBits, PrimeOrderGroupFamily.encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, hnil, ofBits_bits, ZMod.natCast_mod,
      Nat.cast_mul, ZMod.natCast_zmod_val, mul_smul, zero_add]
    congr 1
    abel

/-- The rogue-original-signer cancellation attack wins `wordProxyProtectionGame` with exact
probability `1 - 1 / 2 ^ m` whenever `2 ^ m ≤ F.order d` (failing only on the all-zero `Hw`
challenge). Hence this unweighted two-Schnorr construction fails proxy protection against
dishonest original signers even in the random-oracle model (compare
`Protocols.ProxySignature.succProbability_origSignerRogue_eq_one`). -/
theorem succProbability_originalSignerCancellation (d : F.Desc) (m n : ℕ)
    (hm : 2 ^ m ≤ F.order d) :
    Game.succProbability (F.wordProxyProtectionGame d m n
      (F.originalSignerCancellationForger d m)) = 1 - (1 / 2 ^ m : ℝ≥0) := by
  rw [F.wordProxyProtectionGame_originalSignerCancellation_eq d m n,
    F.succProbability_uniform_bitString_ofBits_ne_zero d hm]

/-- The instantiated cancellation adversary for a computable description and width is uniform
oracle PPT. -/
private theorem isOraclePPT_originalSignerCancellationForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsOraclePPT (encProd encBits encBits)
      (fun n keys => F.originalSignerCancellationForger (description n) (width n) keys) := by
  have := F.isOraclePPTOn_originalSignerCancellationForger
  ppt

/-- Corollary: the unweighted two-Schnorr proxy signature variant (omitting KPW97's
delegation-challenge weight on `skP` and `pkP`) is unconditionally **not** proxy-protected against
dishonest original signers whenever `description` is computable in polynomial time and `width` is
computable in polynomial time in unary (`encUnary`) with `1 ≤ width n` (winning with probability
at least `1 / 2` for every `n`, independent of `2 ^ width n ≤ F.order (description n)`). -/
theorem not_proxyProtected_unweighted {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwpos : ∀ n, 1 ≤ width n) :
    ¬ (∀ forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool),
        IsOraclePPT (encProd encBits encBits) forger →
        Negligible fun n => Game.succProbability
          (F.wordProxyProtectionGame (description n) (width n) n (forger n))) := by
  intro h
  have hneg := h _ (F.isOraclePPT_originalSignerCancellationForger hdesc hwidth)
  have hconst : Negligible (fun _ : ℕ => (2⁻¹ : ℝ≥0)) :=
    negligible_of_le hneg fun n => by
      rw [F.wordProxyProtectionGame_originalSignerCancellation_eq (description n) (width n) n]
      have hcongr :
          (fun c : BitString (width n) =>
            decide (ofBits (List.ofFn c) % F.order (description n) ≠ 0)) =
          fun c => decide ((ofBits (List.ofFn c) : ZMod (F.order (description n))) ≠ 0) :=
        funext fun c => by simp only [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      rw [← hcongr]
      exact half_le_uniform_ofBits_mod_ne_zero (hwpos n) (F.prime_order (description n)).two_le
  exact not_negligible_const (by norm_num) hconst

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
