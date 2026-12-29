/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.IndexedSignature.Counter
import CslibFrontier.Crypto.Computational.MerkleSignature.Security
import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for Merkle and counter-stateful signatures

Merkle signatures over Lamport's one-time scheme on the identity function, with a toy truncating
hash and two leaves: an honest signature at each leaf verifies, and changing the message, the
leaf, or naming an index outside the tree is rejected. The indexed signing oracle signs at a fresh
leaf and refuses a repeated leaf or one outside the tree. The capacity hypothesis holds for constant
depth and for depth `Nat.clog 2 (n + 1)`, whose capacity grows linearly. Counter-stateful
verification accepts canonical `encProd encUnary encBits` signature words and rejects non-canonical
unary framing and malformed empty or single-bit words.
-/

namespace CslibFrontierTests.Crypto.MerkleSignature

open Cslib Cslib.Crypto Cslib.Crypto.MerkleSignature Turing.MultiTapeTM

/-- A toy keyed hash: the first `k.length` bits of the input, padded with `false`. -/
def truncHash (k x : List Bool) : List Bool :=
  (x ++ List.replicate k.length false).take k.length

theorem length_truncHash (k x : List Bool) : (truncHash k x).length = k.length := by
  simp [truncHash]

theorem computableInPolyTime_truncHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => truncHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold truncHash
  polytime

/-- Lamport's scheme on the identity function, a concrete (insecure) one-time scheme. -/
noncomputable abbrev lamportId : SignatureScheme :=
  lamportScheme id ComputableInPolyTime.id'

/-- Two leaves. -/
theorem hcapOne : ComputableInPolyTime (fun _ : ℕ => 2 ^ 1) encUnary encUnary :=
  ComputableInPolyTime.const _

/-- Capacity `2 ^ Nat.clog 2 (n + 1)`, between `n + 1` and `2 * n + 1`. -/
theorem hcapClog : ComputableInPolyTime (fun n => 2 ^ Nat.clog 2 (n + 1)) encUnary encUnary :=
  (ComputableInPolyTime.unary_pow_clog_const (by polytime) 2 2)

example : (scheme lamportId truncHash (fun n => Nat.clog 2 (n + 1)) computableInPolyTime_truncHash
    length_truncHash hcapClog).capacity 5 = 8 := by
  decide

/-! ### A run with explicit keys at `n = 4` -/

def key : List Bool := [true, false, true, false]
/-- Lamport secret words for two leaves; the identity makes them the public words too. -/
def sk₀ : List (List Bool) := (List.range 8).map fun j => [j % 2 == 1, j % 3 == 1, false, true]
def sk₁ : List (List Bool) := (List.range 8).map fun j => [true, j % 2 == 0, true, false]
def keys : List (List Bool × List Bool) :=
  [(encList encBits sk₀, encList encBits sk₀), (encList encBits sk₁, encList encBits sk₁)]

def msg : List Bool := [true, false, true, true, false]

/-- The Lamport signature on the digest of `m` with the secret words `sk`. -/
def otsOn (sk : List (List Bool)) (m : List Bool) : List Bool :=
  encList encBits ((List.range 4).map fun i =>
    sk.getD (2 * i + ((truncHash key m).getD i false).toNat) [])

def sigAt (u : ℕ) (sk : List (List Bool)) : List Bool :=
  encodeSignature (keys.getD u ([], [])).1 (otsOn sk msg)
    (merklePath truncHash key (keys.map Prod.fst) u)

-- Honest signatures at both leaves verify.
example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 0 msg
    (sigAt 0 sk₀) = true := by
  decide +kernel

example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 1 msg
    (sigAt 1 sk₁) = true := by
  decide +kernel

-- A message with another digest is rejected.
example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 0
    [false, false, true, true, false] (sigAt 0 sk₀) = false := by
  decide +kernel

-- A message with the same digest under the toy hash verifies: a collision of `truncHash`, which
-- the reduction to collision finding would output.
example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 0
    [true, false, true, true, true] (sigAt 0 sk₀) = true := by
  decide +kernel

-- The signature of leaf `0` is rejected at leaf `1`.
example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 1 msg
    (sigAt 0 sk₀) = false := by
  decide +kernel

-- At the index `0 + 2` outside the tree the same opening recomputes the root, and only the range
-- check rejects it.
example : merkleRootOfPath truncHash key (keys.getD 0 ([], [])).1 2
    (merklePath truncHash key (keys.map Prod.fst) 0) =
      merkleRoot truncHash key (keys.map Prod.fst) := by
  decide +kernel

example : verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 2 msg
    (sigAt 0 sk₀) = false := by
  decide +kernel

-- The signer produces exactly this signature.
example : signWith lamportId truncHash key keys 0 msg = pure (sigAt 0 sk₀) := by
  simp only [signWith, lamportId, lamportScheme, lamportSign, sigAt, otsOn, keys,
    List.getD_cons_zero, frames_encList, List.length_map,
    List.length_range, length_truncHash, sk₀]
  rfl

/-! ### The indexed signing oracle -/

/-- Merkle signatures with two leaves. -/
noncomputable abbrev twoLeaves : IndexedSignatureScheme :=
  scheme lamportId truncHash (fun _ => 1) computableInPolyTime_truncHash length_truncHash hcapOne

/-- The request word for `msg` at leaf `u`. -/
def request (u : ℕ) : Unit × List Bool := ((), encProd encUnary encBits (u, msg))

-- A fresh leaf is signed, and the request is logged.
example : twoLeaves.indexedSigningOracle 4 (secretKey key keys) (request 1) [(0, msg)] =
    (fun sig => (sig, [(1, msg), (0, msg)])) <$> sign lamportId truncHash (secretKey key keys) 1
      msg := by
  simp only [IndexedSignatureScheme.indexedSigningOracle, request,
    IndexedSignatureScheme.requestDecoder.decode_enc]
  simp [scheme]

-- A repeated leaf is refused, even for a new message: the reply is empty and the log is unchanged.
example : twoLeaves.indexedSigningOracle 4 (secretKey key keys) (request 0) [(0, [false])] =
    pure ([], [(0, [false])]) := by
  simp only [IndexedSignatureScheme.indexedSigningOracle, request,
    IndexedSignatureScheme.requestDecoder.decode_enc]
  simp [scheme]

-- So is a leaf outside the tree.
example : twoLeaves.indexedSigningOracle 4 (secretKey key keys) (request 2) [] = pure ([], []) := by
  simp only [IndexedSignatureScheme.indexedSigningOracle, request,
    IndexedSignatureScheme.requestDecoder.decode_enc]
  simp [scheme]

end CslibFrontierTests.Crypto.MerkleSignature

section

namespace CslibFrontierTests.Crypto.CounterSignature

open Cslib Cslib.Crypto Cslib.Crypto.MerkleSignature Cslib.Crypto.IndexedSignatureScheme
  CslibFrontierTests.Crypto.MerkleSignature Turing.MultiTapeTM

/-- The counter signature word of leaf `u` with the secret words `sk`. -/
def counterSigAt (u : ℕ) (sk : List (List Bool)) : List Bool :=
  encProd encUnary encBits (u, sigAt u sk)

/- ### The counter signing oracle -/

-- The first request is signed at leaf `0`, and the counter advances.
example : twoLeaves.counterSigningOracle 4 (secretKey key keys) ((), msg) (0, []) =
    (fun sig => (encProd encUnary encBits (0, sig), (1, [msg]))) <$>
      sign lamportId truncHash (secretKey key keys) 0 msg := by
  simp only [counterSigningOracle]
  simp [scheme]

-- The second request is signed at leaf `1`, whatever its message.
example : twoLeaves.counterSigningOracle 4 (secretKey key keys) ((), [false]) (1, [msg]) =
    (fun sig => (encProd encUnary encBits (1, sig), (2, [[false], msg]))) <$>
      sign lamportId truncHash (secretKey key keys) 1 [false] := by
  simp only [counterSigningOracle]
  simp [scheme]

-- The third request is refused: the reply is empty and the state is unchanged.
example : twoLeaves.counterSigningOracle 4 (secretKey key keys) ((), [true]) (2, [[false], msg]) =
    pure ([], (2, [[false], msg])) := by
  simp only [counterSigningOracle]
  simp [scheme]

/- ### Counter verification -/

-- The honest counter signature words of both leaves verify.
example : twoLeaves.counterVerify (publicKey truncHash key keys) msg (counterSigAt 0 sk₀) =
    true := by
  decide +kernel

example : twoLeaves.counterVerify (publicKey truncHash key keys) msg (counterSigAt 1 sk₁) =
    true := by
  decide +kernel

-- A message with another digest is rejected.
example : twoLeaves.counterVerify (publicKey truncHash key keys) [false, false, true, true, false]
    (counterSigAt 0 sk₀) = false := by
  decide +kernel

-- The signature of leaf `0` re-indexed to leaf `1` is rejected.
example : twoLeaves.counterVerify (publicKey truncHash key keys) msg
    (encProd encUnary encBits (1, sigAt 0 sk₀)) = false := by
  decide +kernel

-- Non-canonical unary framing of the valid leaf `1` signature is distinct from `counterSigAt 1 sk₁`
-- and rejected by `counterVerify`.
example : delimit (List.replicate 1 false) ++ sigAt 1 sk₁ ≠ counterSigAt 1 sk₁ ∧
    twoLeaves.counterVerify (publicKey truncHash key keys) msg
      (delimit (List.replicate 1 false) ++ sigAt 1 sk₁) = false := by
  decide +kernel

-- Malformed empty and single-bit signature words are rejected by `counterVerify`.
example : twoLeaves.counterVerify (publicKey truncHash key keys) msg [] = false ∧
    twoLeaves.counterVerify (publicKey truncHash key keys) msg [true] = false := by
  decide +kernel

-- Completeness, as a theorem instance: the counter word of any supported signature at a leaf below
-- the capacity verifies.
example (keys' : List Bool × List Bool)
    (hkeys : keys' ∈ (ProbComp.eval (twoLeaves.keyGen 4)).support) (sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (twoLeaves.sign keys'.2 1 msg)).support) :
    twoLeaves.counterVerify keys'.1 msg (encProd encUnary encBits (1, sig)) = true :=
  counterVerify_sign 4 keys' hkeys (by decide) msg sig hsig

/- ### The counter forger's handler -/

-- Below the capacity, the handler asks the indexed oracle to sign at the counter and advances.
example : twoLeaves.counterHandler 4 (fun _ L => L + 100) ((), msg) 1 =
    (fun sig => (encProd encUnary encBits (1, sig), 2)) <$>
      (List.take (msg.length + 100) <$>
        ProbOracleComp.query ((), encProd encUnary encBits (1, msg))) := by
  simp only [counterHandler]
  simp [scheme]

-- At the capacity, the handler answers the empty word without any query.
example : twoLeaves.counterHandler 4 (fun _ L => L + 100) ((), msg) 2 = pure ([], 2) := by
  simp only [counterHandler]
  simp [scheme]

/- ### Security, as instances -/

-- Indexed security of any indexed scheme transfers to its counter-stateful use.
example (S : IndexedSignatureScheme) (h : S.IndexedEUFCMA) : S.CounterEUFCMA :=
  h.counterEUFCMA

-- Merkle signatures over a one-way function and a hash family are counter EUF-CMA secure.
example {f : List Bool → List Bool} (hf : OneWay f) {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) :
    ∃ S : IndexedSignatureScheme, (∀ n, S.capacity n = 2 ^ Nat.clog 2 (n + 1)) ∧
      S.CounterEUFCMA :=
  hf.exists_counterEUFCMA hH hcapClog

end CslibFrontierTests.Crypto.CounterSignature

end
