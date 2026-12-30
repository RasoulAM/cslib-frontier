/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import Mathlib.Data.List.GetD
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.IndexedSignature
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Merkle signatures

Merkle's tree signature ([Merkle1989], Section 6) authenticates `2 ^ d` one-time verification
keys by the root of a Merkle tree, which is the public key. The signature at leaf `u` is the
one-time key of leaf `u`, its one-time signature and its authentication path. Each leaf may be used
once, so the scheme is an indexed signature scheme (`IndexedSignatureScheme`) whose index is the
leaf ([BonehShoup2023], Section 14.6.1, "Shrinking the public-key").

`MerkleSignature.scheme S H depth` builds it from any signature scheme `S`, used as a one-time
scheme on `n`-bit messages, and a keyed hash `H` with `n`-bit digests under `n`-bit keys:

* key generation samples a hash key `k ← {0, 1}^n` and `2 ^ depth n` key pairs of `S`, and
  publishes `k` and the Merkle root of the one-time verification keys;
* signing `msg` at leaf `u` signs the digest `H k msg` with the one-time key of leaf `u`
  (hash-and-sign, [BonehShoup2023], Section 13.2), and attaches the verification key and the
  authentication path;
* verification requires canonical `encProd encBits encBits` public-key framing and canonical
  `encodeSignature` framing, checks the opening of leaf `u` with `merkleVerify` (which fixes the
  path length to `depth k.length` and checks `u < 2 ^ depth k.length`), and then checks the
  one-time signature on `H k msg`.

The capacity is `2 ^ depth n`, required to be computable in unary in polynomial time, hence
polynomial in `n`. Security is in `CslibFrontier.Crypto.Computational.MerkleSignature.Security`.

The scheme is stateful in use: the signer must sign at most once per leaf, for instance with a
counter. `IndexedSignatureScheme` makes the leaf an explicit input, and its security game refuses
a repeated leaf.

## Main definitions

* `Cslib.Crypto.MerkleSignature.encodeSignature`, `Cslib.Crypto.MerkleSignature.signatureDecoder`:
  the signature word.
* `Cslib.Crypto.MerkleSignature.publicKey`, `Cslib.Crypto.MerkleSignature.secretKey`,
  `Cslib.Crypto.MerkleSignature.secretKeyDecoder`: the key words.
* `Cslib.Crypto.MerkleSignature.keyGen`, `Cslib.Crypto.MerkleSignature.signWith`,
  `Cslib.Crypto.MerkleSignature.sign`, `Cslib.Crypto.MerkleSignature.verify`: the algorithms.
* `Cslib.Crypto.MerkleSignature.scheme`: the indexed signature scheme.

## Main results

* `Cslib.Crypto.MerkleSignature.verify_sign`: completeness.
* `Cslib.Crypto.MerkleSignature.isPPTOn_keyGen`, `Cslib.Crypto.MerkleSignature.isPPTOn_sign`,
  `Cslib.Crypto.MerkleSignature.computableInPolyTime_verify`: efficiency.

## References

* [R. C. Merkle, *A Certified Digital Signature*][Merkle1989], Section 6.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 8.9, 13.2 and 14.6.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace MerkleSignature

/-! ### Words -/

/-- A Merkle signature: the one-time verification key, the one-time signature and the
authentication path. -/
def encodeSignature (vk ots : List Bool) (path : List (List Bool)) : List Bool :=
  encProd encBits (encProd encBits (encList encBits)) (vk, ots, path)

/-- Read the one-time verification key, the one-time signature and the authentication path of a
signature word. -/
def signatureDecoder : Decoder (encProd encBits (encProd encBits (encList encBits))) :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits.list)

/-- The secret key: the hash key and the one-time key pairs. -/
def secretKey (k : List Bool) (keys : List (List Bool × List Bool)) : List Bool :=
  encProd encBits (encList (encProd encBits encBits)) (k, keys)

/-- Read the hash key and the one-time key pairs of a secret key word. -/
def secretKeyDecoder : Decoder (encProd encBits (encList (encProd encBits encBits))) :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits).list

variable (S : SignatureScheme) (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)

/-- The public key: the hash key and the Merkle root of the one-time verification keys. -/
def publicKey (k : List Bool) (keys : List (List Bool × List Bool)) : List Bool :=
  encProd encBits encBits (k, merkleRoot H k (keys.map Prod.fst))

/-! ### Algorithms -/

/-- Key generation: a uniform `n`-bit hash key and `2 ^ depth n` key pairs of `S`. -/
noncomputable def keyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  let keys ← OracleComp.replicate (2 ^ depth n) (S.keyGen n)
  return (publicKey H k keys, secretKey k keys)

/-- Sign `msg` at leaf `u`, given the hash key and the one-time key pairs: sign the digest
`H k msg` with the one-time key of leaf `u`, and attach its verification key and authentication
path. -/
def signWith (k : List Bool) (keys : List (List Bool × List Bool)) (u : ℕ)
    (msg : List Bool) : ProbComp (List Bool) := do
  let ots ← S.sign (keys.getD u ([], [])).2 (H k msg)
  return encodeSignature (keys.getD u ([], [])).1 ots (merklePath H k (keys.map Prod.fst) u)

/-- Sign `msg` at leaf `u` with a secret key word. -/
def sign (sk : List Bool) (u : ℕ) (msg : List Bool) : ProbComp (List Bool) :=
  signWith S H (secretKeyDecoder.decode sk).1 (secretKeyDecoder.decode sk).2 u msg

/-- Verify a signature on `msg` at leaf `u` under the public key `pk`: require canonical
`encProd encBits encBits` framing for `pk = (k, root)` and canonical `encodeSignature` framing
for `sig = (vk, ots, path)`, check that `vk` opens leaf `u` of the depth-`depth k.length` tree
with root `root` (`merkleVerify`, which checks the path length, digest-length sibling labels, and
`u < 2 ^ depth k.length`), and check the one-time signature on `H k msg`. -/
def verify (pk : List Bool) (u : ℕ) (msg sig : List Bool) : Bool :=
  let k := undelimit pk
  let root := dropDelimited pk
  let (vk, ots, path) := signatureDecoder.decode sig
  (encProd encBits encBits (k, root) == pk) &&
    (encodeSignature vk ots path == sig) &&
    merkleVerify H k (depth k.length) root u vk path &&
    S.verify vk (H k msg) ots

/-! ### Completeness -/

variable {S H depth}

/-- Every supported key generation produces an `n`-bit hash key and `2 ^ depth n` supported
one-time key pairs. -/
theorem mem_support_keyGen {n : ℕ} {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (keyGen S H depth n)).support) :
    ∃ k otsKeys, k.length = n ∧ otsKeys.length = 2 ^ depth n ∧
      (∀ x ∈ otsKeys, x ∈ (ProbComp.eval (S.keyGen n)).support) ∧
      keys = (publicKey H k otsKeys, secretKey k otsKeys) := by
  supp_cases h [keyGen, BitString.eval_sampleList] with ⟨k, hk, otsKeys, hotsKeys, rfl⟩
  obtain ⟨hlen, hmem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hotsKeys
  exact ⟨k, otsKeys, BitString.length_of_mem_support_uniformList hk, hlen, hmem, rfl⟩

/-- **Completeness**: an honest signature at a leaf `u < 2 ^ depth n` verifies. -/
theorem verify_sign (hlen : ∀ k m, (H k m).length = k.length) (n : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (keyGen S H depth n)).support)
    {u : ℕ} (hu : u < 2 ^ depth n) (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (sign S H keys.2 u msg)).support) :
    verify S H depth keys.1 u msg sig = true := by
  obtain ⟨k, otsKeys, hk, hotsLen, hots, rfl⟩ := mem_support_keyGen hkeys
  supp_cases hsig [sign, secretKey, secretKeyDecoder.decode_enc, signWith] with ⟨ots, hots_sig, rfl⟩
  have hu' : u < otsKeys.length := hotsLen ▸ hu
  have hkey : otsKeys.getD u ([], []) ∈ (ProbComp.eval (S.keyGen n)).support :=
    List.getD_eq_getElem otsKeys ([], []) hu' ▸ hots _ (List.getElem_mem hu')
  have hdepth : Nat.clog 2 (otsKeys.map Prod.fst).length = depth n := by
    rw [List.length_map, hotsLen, Nat.clog_pow _ _ (by norm_num)]
  have hvk : (otsKeys.map Prod.fst).getD u [] = (otsKeys.getD u ([], [])).1 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hu'), List.getD_eq_getElem _ _ hu',
      List.getElem_map]
  have hopen := merkleVerify_merklePath_of_clog_eq (H := H) (k := k) (hlen k) hdepth hu
  rw [hvk] at hopen
  have hverify := S.verify_sign n _ hkey (H k msg) (by rw [hlen, hk]) ots hots_sig
  simp only [verify, encodeSignature, signatureDecoder.decode_enc, beq_self_eq_true]
  simp only [publicKey, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    encBits_apply, beq_self_eq_true, hk, hopen, hverify, Bool.and_self]

/-! ### Efficiency -/

section Efficiency

variable (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
  (encProd encBits encBits) encBits)
  (hlen : ∀ k m, (H k m).length = k.length)
  (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary)

include hcap in
/-- The depth is computable from the capacity. -/
theorem computableInPolyTime_depth : ComputableInPolyTime depth encUnary encUnary := by
  simpa [Function.comp_def, Nat.log_pow] using
    (ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary).comp hcap

include hH hlen in
/-- Computing the public key from the hash key and the one-time key pairs takes polynomial
time. -/
theorem computableInPolyTime_publicKey :
    ComputableInPolyTime
      (fun p : List Bool × List (List Bool × List Bool) => publicKey H p.1 p.2)
      (encProd encBits (encList (encProd encBits encBits))) encBits := by
  have := computableInPolyTime_merkleRoot hH hlen
  realize_ppt [publicKey]

include hH hlen hcap in
/-- Merkle key generation is uniformly strict PPT. -/
theorem isPPTOn_keyGen :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen S H depth) := by
  have _ := S.keyGen_ppt
  have _ := computableInPolyTime_publicKey hH hlen
  realize_ppt [keyGen, secretKey]

include hH hlen in
/-- Merkle signing is uniformly strict PPT. -/
theorem isPPTOn_sign :
    IsPPTOn encIndexedSignInput encBits
      (fun (sk, u, msg) => sign S H sk u msg) := by
  have := S.sign_ppt
  have := computableInPolyTime_merklePath hH hlen
  realize_ppt [sign, signWith, encodeSignature, encIndexedSignInput]

include hH hlen hcap in
/-- Merkle verification is computable in polynomial time. -/
theorem computableInPolyTime_verify :
    ComputableInPolyTime
      (fun ((pk, u, msg, sig) : List Bool × ℕ × List Bool × List Bool) =>
        verify S H depth pk u msg sig)
      (encProd encBits encIndexedSignedMessage) encBool := by
  have := S.verify_polyTime
  have := computableInPolyTime_depth hcap
  have := computableInPolyTime_merkleVerify hH hlen
  have _ : ComputableInPolyTime (encProd encBits encBits) (encProd encBits encBits) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ : ComputableInPolyTime
      (encProd encBits (encProd encBits (encList encBits)))
      (encProd encBits (encProd encBits (encList encBits))) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [verify, encodeSignature, encIndexedSignedMessage]

end Efficiency

variable (S H depth) in
/-- **Merkle's tree signature** ([Merkle1989], Section 6; [BonehShoup2023], Section 14.6.1) as
an indexed signature scheme of capacity `2 ^ depth n`, from a signature scheme `S` used as a
one-time scheme and a keyed hash `H` with digests of the key's length. -/
noncomputable def scheme (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = k.length)
    (hcap : ComputableInPolyTime (fun n => 2 ^ depth n) encUnary encUnary) :
    IndexedSignatureScheme where
  capacity n := 2 ^ depth n
  keyGen := keyGen S H depth
  sign := sign S H
  verify := verify S H depth
  capacity_polyTime := hcap
  keyGen_ppt := isPPTOn_keyGen hH hlen hcap
  sign_ppt := isPPTOn_sign hH hlen
  verify_polyTime := computableInPolyTime_verify hH hlen hcap
  verify_sign n keys hkeys _ hu msg sig hsig := verify_sign hlen n keys hkeys hu msg sig hsig

end MerkleSignature

end Cslib.Crypto
