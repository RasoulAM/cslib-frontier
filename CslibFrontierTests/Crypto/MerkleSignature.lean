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
leaf, naming an index outside the tree, altering the path length or digest width, or breaking
canonical `encProd encBits encBits` public-key or `encodeSignature` framing is rejected. The
indexed signing oracle signs at a fresh leaf and refuses a repeated leaf or one outside the tree.
The capacity hypothesis holds for constant depth and for depth `Nat.clog 2 (n + 1)`, whose
capacity grows linearly. Counter-stateful verification accepts canonical
`encProd encUnary encBits` signature words and rejects non-canonical unary framing, non-canonical
inner Merkle signature framing, and malformed empty or single-bit words.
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

/-! ### Canonical signature and public-key framing regressions -/

/-- Replace the terminating `false` of `delimit w` with `true`: strictly distinct from
`delimit w` yet decoded identically by `undelimit`, `dropDelimited`, and `frames`. -/
def delimitTrailingTrue : List Bool → List Bool
  | [] => [true]
  | b :: w => true :: b :: delimitTrailingTrue w

private theorem delimitTrailingTrue_ne_delimit :
    ∀ w : List Bool, delimitTrailingTrue w ≠ delimit w
  | [] => by decide
  | b :: w => fun h => by
    simp only [delimitTrailingTrue, delimit_cons, List.cons.injEq, true_and] at h
    exact delimitTrailingTrue_ne_delimit w h

private theorem undelimit_delimitTrailingTrue :
    ∀ w : List Bool, undelimit (delimitTrailingTrue w) = w
  | [] => rfl
  | b :: w => by
    simp only [delimitTrailingTrue, undelimit_true_cons_cons, undelimit_delimitTrailingTrue w]

private theorem dropDelimited_delimitTrailingTrue :
    ∀ w : List Bool, dropDelimited (delimitTrailingTrue w) = []
  | [] => rfl
  | b :: w => by
    simp only [delimitTrailingTrue, dropDelimited_true_cons_cons,
      dropDelimited_delimitTrailingTrue w]

/-- Replace the final frame terminator `false` of `encodeSignature vk ots path` with `true`
(on `path`'s last element when `path ≠ []`, or on `ots` when `path = []`). -/
def nonCanonicalSig (vk ots : List Bool) (path : List (List Bool)) : List Bool :=
  match h : path with
  | [] => delimit vk ++ delimitTrailingTrue ots
  | _ :: _ =>
    delimit vk ++ delimit ots ++ encList encBits path.dropLast ++
      delimitTrailingTrue (path.getLast (by simp [h]))

/-- On canonical `encProd encBits encBits` public keys and canonical `encodeSignature` words,
`verify` delegates directly to `merkleVerify` and `S.verify`. -/
theorem verify_canonical_eq (S : SignatureScheme) (H : List Bool → List Bool → List Bool)
    (depth : ℕ → ℕ) (k root : List Bool) (u : ℕ) (msg vk ots : List Bool)
    (path : List (List Bool)) :
    verify S H depth (encProd encBits encBits (k, root)) u msg (encodeSignature vk ots path) =
      (merkleVerify H k (depth k.length) root u vk path && S.verify vk (H k msg) ots) := by
  simp only [verify, encodeSignature, signatureDecoder.decode_enc, beq_self_eq_true]
  simp only [encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    beq_self_eq_true, Bool.true_and]

/-- Across every `S`, `H`, `depth`, `pk`, `u`, `msg`, and `(vk, ots, path)`, replacing the final
frame terminator `false` with `true` yields a distinct word that decodes identically under
`signatureDecoder` yet is unconditionally rejected by `verify`. -/
theorem verify_nonCanonicalSig_eq_false (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (pk : List Bool) (u : ℕ) (msg vk ots : List Bool) (path : List (List Bool)) :
    let sig := encodeSignature vk ots path
    let sig' := nonCanonicalSig vk ots path
    sig' ≠ sig ∧
      signatureDecoder.decode sig' = (vk, ots, path) ∧
      verify S H depth pk u msg sig' = false := by
  have hne : nonCanonicalSig vk ots path ≠ encodeSignature vk ots path := by
    cases path with
    | nil =>
      simp only [nonCanonicalSig, encodeSignature, encProd_apply, encBits_apply, encList_nil,
        List.append_nil]
      intro h
      exact delimitTrailingTrue_ne_delimit ots (List.append_cancel_left h)
    | cons x xs =>
      have hcons : (x :: xs) ≠ [] := List.cons_ne_nil x xs
      have hsplit : (x :: xs) = (x :: xs).dropLast ++ [(x :: xs).getLast hcons] :=
        (List.dropLast_append_getLast hcons).symm
      have henc : encList encBits (x :: xs) =
          encList encBits (x :: xs).dropLast ++ delimit ((x :: xs).getLast hcons) := by
        conv_lhs => rw [hsplit]
        simp only [encList_append, encList_cons, encList_nil, encBits_apply, List.append_nil]
      simp only [nonCanonicalSig, encodeSignature, encProd_apply, encBits_apply, henc,
        List.append_assoc]
      intro h
      exact delimitTrailingTrue_ne_delimit _
        (List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h)))
  have hdec : signatureDecoder.decode (nonCanonicalSig vk ots path) = (vk, ots, path) := by
    have hframes : ∀ (pre : List (List Bool)) (last : List Bool),
        frames (encList encBits pre ++ delimitTrailingTrue last) = pre ++ [last] := by
      intro pre last
      induction pre with
      | nil =>
        have hnonempty : delimitTrailingTrue last ≠ [] := by
          cases last <;> simp [delimitTrailingTrue]
        simp only [encList_nil, List.nil_append, frames_of_ne_nil hnonempty,
          undelimit_delimitTrailingTrue, dropDelimited_delimitTrailingTrue, frames_nil]
      | cons a as ih =>
        rw [encList_cons, List.append_assoc, frames_delimit_append, ih, List.cons_append]
        rfl
    cases path with
    | nil =>
      simp only [nonCanonicalSig, signatureDecoder, Decoder.pair, Decoder.bits, Decoder.list,
        undelimit_delimit_append, dropDelimited_delimit_append, undelimit_delimitTrailingTrue,
        dropDelimited_delimitTrailingTrue, frames_nil, List.map_nil, id_eq]
    | cons x xs =>
      have hcons : (x :: xs) ≠ [] := List.cons_ne_nil x xs
      have hsplit : (x :: xs).dropLast ++ [(x :: xs).getLast hcons] = x :: xs :=
        List.dropLast_append_getLast hcons
      simp only [nonCanonicalSig, signatureDecoder, Decoder.pair, Decoder.bits, Decoder.list,
        List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append, hframes,
        List.map_id_fun, id_eq, hsplit]
  refine ⟨hne, hdec, ?_⟩
  simp only [verify, hdec, beq_eq_false_iff_ne.mpr hne.symm, Bool.and_false, Bool.false_and]

/-- Empty, single-bit, and incomplete-frame public keys are unconditionally rejected by `verify`
across every `S`, `H`, `depth`, `u`, `msg`, and `sig`. -/
theorem verify_nonCanonicalPk_eq_false (S : SignatureScheme)
    (H : List Bool → List Bool → List Bool) (depth : ℕ → ℕ)
    (k : List Bool) (u : ℕ) (msg sig : List Bool) :
    verify S H depth [] u msg sig = false ∧
      verify S H depth [true] u msg sig = false ∧
      verify S H depth (delimitTrailingTrue k) u msg sig = false := by
  refine ⟨rfl, rfl, ?_⟩
  have hne : delimit k ≠ delimitTrailingTrue k := (delimitTrailingTrue_ne_delimit k).symm
  simp only [verify, encProd_apply, encBits_apply, undelimit_delimitTrailingTrue,
    dropDelimited_delimitTrailingTrue, List.append_nil, beq_eq_false_iff_ne.mpr hne, Bool.false_and]

-- Depth-0 discrimination: canonical `[false] = encProd encBits encBits ([], [])` accepts the
-- canonical empty signature, whereas malformed `[]` and `[true]` public keys and the
-- trailing-`true` non-canonical signature are rejected.
example :
    verify lamportId truncHash (fun _ => 0) [false] 0 [] (encodeSignature [] [] []) = true ∧
    verify lamportId truncHash (fun _ => 0) [] 0 [] (encodeSignature [] [] []) = false ∧
    verify lamportId truncHash (fun _ => 0) [true] 0 [] (encodeSignature [] [] []) = false ∧
    verify lamportId truncHash (fun _ => 0) [false] 0 [] (nonCanonicalSig [] [] []) = false := by
  decide +kernel

-- Concrete leaf-0 and leaf-1 signatures with the final `false` terminator flipped to `true`
-- decode identically under `signatureDecoder` yet are rejected by `verify`.
example :
    let vk₀ := (keys.getD 0 ([], [])).1
    let path₀ := merklePath truncHash key (keys.map Prod.fst) 0
    let sig' := nonCanonicalSig vk₀ (otsOn sk₀ msg) path₀
    sig' ≠ sigAt 0 sk₀ ∧
      signatureDecoder.decode sig' = (vk₀, otsOn sk₀ msg, path₀) ∧
      verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 0 msg sig' =
        false := by
  decide +kernel

example :
    let vk₁ := (keys.getD 1 ([], [])).1
    let path₁ := merklePath truncHash key (keys.map Prod.fst) 1
    let sig' := nonCanonicalSig vk₁ (otsOn sk₁ msg) path₁
    sig' ≠ sigAt 1 sk₁ ∧
      signatureDecoder.decode sig' = (vk₁, otsOn sk₁ msg, path₁) ∧
      verify lamportId truncHash (fun _ => 1) (publicKey truncHash key keys) 1 msg sig' =
        false := by
  decide +kernel

-- Malformed empty, single-bit, and trailing-bit signatures, plus wrong path length and wrong
-- sibling digest width, are all rejected by `verify`.
example :
    let pk := publicKey truncHash key keys
    let vk₀ := (keys.getD 0 ([], [])).1
    let ots₀ := otsOn sk₀ msg
    let path₀ := merklePath truncHash key (keys.map Prod.fst) 0
    verify lamportId truncHash (fun _ => 1) pk 0 msg [] = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg [true] = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg [false] = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg (sigAt 0 sk₀ ++ [true]) = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg (sigAt 0 sk₀ ++ [false]) = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg (encodeSignature vk₀ ots₀ []) = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg
      (encodeSignature vk₀ ots₀ (path₀ ++ path₀)) = false ∧
    verify lamportId truncHash (fun _ => 1) pk 0 msg (encodeSignature vk₀ ots₀ [[]]) = false := by
  decide +kernel

-- Malformed public keys (empty, single-bit, and incomplete key frames) reject an honest signature.
example :
    verify lamportId truncHash (fun _ => 1) [] 0 msg (sigAt 0 sk₀) = false ∧
    verify lamportId truncHash (fun _ => 1) [true] 0 msg (sigAt 0 sk₀) = false ∧
    verify lamportId truncHash (fun _ => 1) (delimitTrailingTrue key) 0 msg (sigAt 0 sk₀) = false ∧
    verify lamportId truncHash (fun _ => 1)
      (delimitTrailingTrue key ++ merkleRoot truncHash key (keys.map Prod.fst)) 0 msg
      (sigAt 0 sk₀) = false := by
  decide +kernel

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

-- Malformed empty and single-bit signature words, and a valid counter envelope wrapping a
-- non-canonical inner Merkle signature, are rejected by `counterVerify`.
example : twoLeaves.counterVerify (publicKey truncHash key keys) msg [] = false ∧
    twoLeaves.counterVerify (publicKey truncHash key keys) msg [true] = false ∧
    twoLeaves.counterVerify (publicKey truncHash key keys) msg
      (encProd encUnary encBits (0, nonCanonicalSig (keys.getD 0 ([], [])).1 (otsOn sk₀ msg)
        (merklePath truncHash key (keys.map Prod.fst) 0))) = false := by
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
