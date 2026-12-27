/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.TreeSignature
import CslibFrontier.Crypto.Computational.TreeSignature.Security
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tree-based signature construction and security tests
-/

set_option linter.privateModule false

/-!
## Tests for stateless tree signatures

A toy indexed scheme `echo` whose signature on `(u, msg)` is the word `encProd encUnary encBits
(u, msg)` itself, with empty keys: insecure, but deterministic, so its seeded algorithms are
concrete. The tree scheme over `echo` with all-`false` coins, depth `n + 1`, is run at `n = 2` on
the leaf `[true, false, true]`: the signature has two certificates and verifies; a message, leaf
or depth mismatch is rejected. The generic seeded algorithms `IndexedSignatureScheme.seeded` and the
packaged `TreeSignature.scheme` are instantiated.
-/

namespace CslibFrontierTests.Crypto.TreeSignature

open Cslib Cslib.Crypto Cslib.Crypto.TreeSignature Cslib.Probability Turing.MultiTapeTM

/-- A toy indexed scheme with empty keys whose signatures are the signed pairs themselves. -/
noncomputable def echo : IndexedSignatureScheme where
  capacity _ := 2
  keyGen _ := pure ([], [])
  sign _ u msg := pure (encProd encUnary encBits (u, msg))
  verify _ u msg sig := sig == encProd encUnary encBits (u, msg)
  capacity_polyTime := ComputableInPolyTime.const _
  keyGen_ppt := (ComputableInPolyTime.const _).isPPTOn
  sign_ppt := by
    exact (ComputableInPolyTime.snd encBits (encProd encUnary encBits)).encoding_comp.isPPTOn
  verify_polyTime := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encBits encIndexedSignedMessage)
    exact hp.snd'.snd'.snd'.beq (hp.snd'.fst'.prod hp.snd'.snd'.fst').encoding_comp
  verify_sign _ _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

/-- The concrete seeded algorithms of `echo`: no coins are needed. -/
noncomputable def echoSeeded : echo.Seeded where
  keyGenWith _ _ := ([], [])
  keyGenBudget _ := 0
  signWith _ u msg _ := encProd encUnary encBits (u, msg)
  signBudget _ _ _ := 0
  keyGenWith_polyTime := ComputableInPolyTime.const _
  keyGenBudget_polyTime := ComputableInPolyTime.const _
  keyGenWith_mem_support _ _ := by simp [echo]
  eval_keyGen _ _ _ := by
    simp only [echo, ProbComp.eval_pure]
    exact (PMF.map_const (BitString.uniformList _) ([], [])).symm
  signWith_polyTime := by polytime
  signBudget_polyTime := ComputableInPolyTime.const _
  signWith_mem_support _ _ _ _ := by simp [echo]
  eval_sign _ _ _ _ _ := by
    simp only [echo, ProbComp.eval_pure]
    exact (PMF.map_const (BitString.uniformList _) _).symm

/-- All-`false` coins of the requested length. -/
def zeroCoins (_ _ : List Bool) (L : ℕ) : List Bool := List.replicate L false

theorem computableInPolyTime_zeroCoins :
    ComputableInPolyTime (fun p : List Bool × List Bool × ℕ => zeroCoins p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encUnary)) encBits := by
  unfold zeroCoins
  polytime

/-- The tree scheme over `echo`, with secrets of length `n` and depth `n + 1`. -/
noncomputable abbrev echoTree : SignatureScheme :=
  scheme echo echoSeeded zeroCoins id (· + 1) computableInPolyTime_zeroCoins
    ComputableInPolyTime.id' (by polytime) (fun _ => le_rfl) (fun _ => Nat.succ_pos _)

/-! ### A run at `n = 2` -/

def key : List Bool := [true, false]
def leaf : List Bool := [true, false, true]
def msg : List Bool := [true, true]

/-- The public key: the parameter and the root's (empty) public key. -/
def pk : List Bool := encProd encUnary encBits (2, [])

-- The certification chain visits the nodes `[true]` and `[true, false]`, each certified by its
-- parent at the matching index.
example : (certify echo echoSeeded zeroCoins 2 key [true, false]).certificates =
    [([], encProd encUnary encBits (1, [])), ([], encProd encUnary encBits (0, []))] := by
  decide +kernel

-- The honest signature at the leaf verifies.
example : verify echo (· + 1) pk msg (signWithLeaf echo echoSeeded zeroCoins 2 key leaf msg) =
    true := by
  decide +kernel

-- Another message is rejected.
example : verify echo (· + 1) pk [false, true]
    (signWithLeaf echo echoSeeded zeroCoins 2 key leaf msg) = false := by
  decide +kernel

-- A leaf of the wrong depth is rejected, even though its chain verifies.
example : verify echo (· + 1) pk msg
    (signWithLeaf echo echoSeeded zeroCoins 2 key [true, false] msg) = false := by
  decide +kernel

-- Replaying an internal certificate as the final signature is rejected by the depth check.
example : verify echo (· + 1) pk []
    (encodeSignature [true] [] (encProd encUnary encBits (1, []))) = false := by
  decide +kernel

-- Completeness and the packaged scheme, as instances.
example : echoTree.verify pk msg (signWithLeaf echo echoSeeded zeroCoins 2 key leaf msg) =
    true := by
  decide +kernel

/-! ### Canonical public-key and signature framing regressions -/

-- Positive witness at `n = 0`: canonical `[false] = encProd encUnary encBits (0, [])` accepts a
-- canonical depth-1 signature.
example :
    encProd encUnary encBits (0, []) = [false] ∧
      verify echo (· + 1) [false] [] (signWithLeaf echo echoSeeded zeroCoins 0 [] [false] []) =
        true := by
  decide +kernel

/-- Unterminated trailing frame obtained from `delimit u` by flipping the closing `false` bit to
`true`. -/
private def malleateDelimit (u : List Bool) : List Bool :=
  (u.flatMap fun b => [true, b]) ++ [true]

private theorem undelimit_malleateDelimit : ∀ u : List Bool, undelimit (malleateDelimit u) = u
  | [] => rfl
  | b :: u => by
    simpa only [malleateDelimit, List.flatMap_cons, List.cons_append, List.nil_append,
      undelimit_true_cons_cons] using congrArg (b :: ·) (undelimit_malleateDelimit u)

private theorem dropDelimited_malleateDelimit :
    ∀ u : List Bool, dropDelimited (malleateDelimit u) = []
  | [] => rfl
  | b :: u => by
    simpa only [malleateDelimit, List.flatMap_cons, List.cons_append, List.nil_append,
      dropDelimited_true_cons_cons] using dropDelimited_malleateDelimit u

private theorem frames_append_malleateDelimit {α : Type} (enc : α ↪ List Bool)
    (cs : List α) (u : List Bool) :
    frames (encList enc cs ++ malleateDelimit u) = cs.map enc ++ [u] := by
  induction cs with
  | nil =>
    rw [encList_nil, List.nil_append, frames_of_ne_nil (by simp [malleateDelimit]),
      undelimit_malleateDelimit, dropDelimited_malleateDelimit, frames_nil]
    rfl
  | cons a cs ih =>
    rw [encList_cons, List.append_assoc, frames_delimit_append, ih, List.map_cons, List.cons_append]

private theorem malleateDelimit_ne_delimit (u : List Bool) : malleateDelimit u ≠ delimit u := by
  intro h
  have htail := List.append_cancel_left (by simpa only [malleateDelimit, delimit] using h)
  cases htail

/-- Non-canonical signature encoding whose trailing certificate list frame is left unterminated with
`[true]` instead of `[false]`. -/
private def malleateCertsSig (leaf : List Bool) (cs : List (List Bool × List Bool))
    (c : List Bool × List Bool) (last : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits)
    (leaf, encList (encProd encBits encBits) cs ++ malleateDelimit (encProd encBits encBits c),
      last)

-- Concrete malleation of the honest `n = 2` signature: `malleateCertsSig` is distinct from the
-- honest signature, decodes identically under `signatureDecoder`, and is rejected by `verify`.
example :
    let honest := signWithLeaf echo echoSeeded zeroCoins 2 key leaf msg
    let forged := malleateCertsSig leaf [([], encProd encUnary encBits (1, []))]
      ([], encProd encUnary encBits (0, [])) (encProd encUnary encBits (1, msg))
    forged ≠ honest ∧
      signatureDecoder.decode forged = signatureDecoder.decode honest ∧
      verify echo (· + 1) pk msg honest = true ∧
      verify echo (· + 1) pk msg forged = false := by
  decide +kernel

-- Universal trailing-delimiter certificate malleation: for every scheme, depth, key, message, and
-- nonempty certificate chain `cs ++ [c]`, `malleateCertsSig` decodes identically to
-- `encodeSignature`, differs from it, and is rejected by `verify`.
example (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (pk msg leaf last : List Bool)
    (cs : List (List Bool × List Bool)) (c : List Bool × List Bool) :
    let forged := malleateCertsSig leaf cs c last
    signatureDecoder.decode forged = (leaf, cs ++ [c], last) ∧
      forged ≠ encodeSignature leaf (cs ++ [c]) last ∧
      verify S depth pk msg forged = false := by
  have hdec :
      signatureDecoder.decode (malleateCertsSig leaf cs c last) = (leaf, cs ++ [c], last) := by
    simp only [malleateCertsSig, signatureDecoder, Decoder.pair, Decoder.list, Decoder.bits,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, id_eq,
      frames_append_malleateDelimit, List.map_append, List.map_map, List.map_singleton]
    simp only [Function.comp_def, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, Prod.mk.eta, List.map_id']
  have hne : malleateCertsSig leaf cs c last ≠ encodeSignature leaf (cs ++ [c]) last := by
    intro h
    have h1 := congrArg (undelimit ∘ dropDelimited) h
    simp only [Function.comp_apply, malleateCertsSig, encodeSignature, encProd_apply, encBits_apply,
      dropDelimited_delimit_append, undelimit_delimit_append, encList_append, encList_cons,
      encList_nil, List.append_nil] at h1
    exact malleateDelimit_ne_delimit (encProd encBits encBits c) (List.append_cancel_left h1)
  refine ⟨hdec, hne, ?_⟩
  simp only [verify, hdec, beq_false_of_ne hne.symm, Bool.and_false, Bool.false_and]

-- Universal unary public-key malleation (`n ≥ 1`): replacing `encUnary n` (`n` `true` bits) with
-- `n` `false` bits decodes to the same `(n, rootPk)` pair, differs from the canonical key, and is
-- rejected by `verify`.
example (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (rootPk msg sig : List Bool) :
    let badPk := delimit (List.replicate n false) ++ rootPk
    keyDecoder.decode badPk = (n, rootPk) ∧
      badPk ≠ encProd encUnary encBits (n, rootPk) ∧
      verify S depth badPk msg sig = false := by
  have hdec : keyDecoder.decode (delimit (List.replicate n false) ++ rootPk) = (n, rootPk) := by
    simp only [keyDecoder, Decoder.pair, Decoder.unary, Decoder.bits, undelimit_delimit_append,
      dropDelimited_delimit_append, List.length_replicate, id_eq]
  have hne : delimit (List.replicate n false) ++ rootPk ≠ encProd encUnary encBits (n, rootPk) := by
    intro h
    have hu := congrArg undelimit h
    simp only [encProd_apply, encUnary_apply, encBits_apply, undelimit_delimit_append] at hu
    rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
    simp only [Nat.add_comm 1 k, List.replicate_succ, List.cons.injEq] at hu
    exact Bool.false_ne_true hu.1
  refine ⟨hdec, hne, ?_⟩
  simp only [verify, hdec, beq_false_of_ne hne.symm, Bool.false_and]

-- Universal malformed `pk` and `sig` aliasing rejection: `[]` and `[true]` decode to `(0, [])`
-- like `[false]` under `keyDecoder`, and `[]`, `[true]`, `[false]` all decode to `([], [], [])`
-- under `signatureDecoder`, yet all of them are rejected by `verify`.
example (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (pk msg sig : List Bool) :
    keyDecoder.decode [] = (0, []) ∧
      keyDecoder.decode [true] = (0, []) ∧
      verify S depth [] msg sig = false ∧
      verify S depth [true] msg sig = false ∧
      verify S depth pk msg [] = false ∧
      verify S depth pk msg [true] = false ∧
      verify S depth pk msg [false] = false := by
  have hpkNil : (encProd encUnary encBits (keyDecoder.decode []) == []) = false := by
    decide +kernel
  have hpkTrue : (encProd encUnary encBits (keyDecoder.decode [true]) == [true]) = false := by
    decide +kernel
  have hsigNil : (let (l, c, s) := signatureDecoder.decode []
      encodeSignature l c s == []) = false := by decide +kernel
  have hsigTrue : (let (l, c, s) := signatureDecoder.decode [true]
      encodeSignature l c s == [true]) = false := by decide +kernel
  have hsigFalse : (let (l, c, s) := signatureDecoder.decode [false]
      encodeSignature l c s == [false]) = false := by decide +kernel
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [verify, hpkNil, Bool.false_and]
  · simp only [verify, hpkTrue, Bool.false_and]
  · simp only [verify, hsigNil, Bool.and_false, Bool.false_and]
  · simp only [verify, hsigTrue, Bool.and_false, Bool.false_and]
  · simp only [verify, hsigFalse, Bool.and_false, Bool.false_and]

noncomputable example (S : IndexedSignatureScheme) : S.Seeded := S.seeded

-- Exact word-layout preservation (`rfl`), `Inhabited`, `ext`, and `fun_prop` for `CertState`.
example (s : CertState) :
    encCertState s =
      encProd encBits (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
        (s.node, s.keyPair, s.certificates) :=
  rfl

example : (default : CertState) = ⟨[], ([], []), []⟩ := rfl

example (s₁ s₂ : CertState) (h1 : s₁.node = s₂.node) (h2 : s₁.keyPair = s₂.keyPair)
    (h3 : s₁.certificates = s₂.certificates) : s₁ = s₂ :=
  CertState.ext h1 h2 h3

example : ComputableInPolyTime
    (fun s : CertState => (⟨s.node, s.keyPair, s.certificates⟩ : CertState))
    encCertState encCertState := by
  fun_prop

end CslibFrontierTests.Crypto.TreeSignature

namespace CslibFrontierTests.Crypto.TreeSignatureUnopened

example : Turing.MultiTapeTM.ComputableInPolyTime
    (fun s : Cslib.Crypto.TreeSignature.CertState =>
      (⟨s.node, s.keyPair, s.certificates⟩ : Cslib.Crypto.TreeSignature.CertState))
    Cslib.Crypto.TreeSignature.encCertState Cslib.Crypto.TreeSignature.encCertState := by
  fun_prop

end CslibFrontierTests.Crypto.TreeSignatureUnopened

/-!
## Tests for stateless tree signature security

Behavioral and nonvacuity checks for `CslibFrontier.Crypto.Computational.TreeSignature.Security` and
the `n`-bit message-domain guard of `TreeSignature.sign`:

1. **Off-domain signing guard**: `TreeSignature.sign` returns `pure []` whenever `msg.length ≠ n`
   (preventing off-domain signing queries from leaking `n`-bit node public-key certificates), while
   every supported signature on an `n`-bit message is non-empty and verifies.
2. **Concrete forgery extraction (`extractForgery`)**: on a depth-`3` visited cache
   `[([true, false], 2), ([true], 1), ([], 0)]`, a path diverging at depth `1` (`[true, true, …]`)
   extracts the internal child-key forgery `(1, pk₂', σ₁')` at slot `1` (and the depth-`0`
   certificate `(1, pk₁, σ₀)` at root slot `0`), while a fresh message along `[true, false, false]`
   extracts the leaf-parent forgery `(0, msgStar, σLeaf)` at slot `2`.
3. **Leaf-collision abort vs. reduction nonvacuity**: at depth `1` (`2` leaves), any `3`-query
   forger triggers a leaf collision (`bad = true`, reply `[]`) by pigeonhole on `Bool`, giving exact
   success probability `0` when using the 3rd reply in `lazyTreeGame`. Conversely, a `0`-query
   forger against an insecure toy indexed scheme `echo` wins `lazyTreeGame` with exact probability
   `1`, and `succProbability_lazyTreeGame_le` forces `indexedForger` to win `echo.indexedEufCmaGame`
   with probability at least `1 / 2`.
4. **Asymptotic upgrades**: concrete instantiations of `negligible_inv_two_pow_of_le`,
   `IndexedSignatureScheme.IndexedEUFCMA.exists_eufCMA_of_prf`,
   `IndexedSignatureScheme.IndexedEUFCMA.exists_eufCMA_of_oneWay`, and
   `OneWay.exists_eufCMA_of_hashFamily`.
-/
namespace CslibFrontierTests.Crypto.TreeSignatureSecurity

open Cslib Cslib.Crypto Cslib.Crypto.TreeSignature Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Toy deterministic indexed scheme -/

/-- A toy indexed scheme with empty keys whose signatures are the encoded `(u, msg)` pairs. -/
noncomputable def echo : IndexedSignatureScheme where
  capacity _ := 2
  keyGen _ := pure ([], [])
  sign _ u msg := pure (encProd encUnary encBits (u, msg))
  verify _ u msg sig := sig == encProd encUnary encBits (u, msg)
  capacity_polyTime := ComputableInPolyTime.const 2
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  sign_ppt := by
    exact (ComputableInPolyTime.snd encBits (encProd encUnary encBits)).encoding_comp.isPPTOn
  verify_polyTime := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encBits encIndexedSignedMessage)
    exact hp.snd'.snd'.snd'.beq (hp.snd'.fst'.prod hp.snd'.snd'.fst').encoding_comp
  verify_sign _ _ _ _ _ _ sig hsig := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
    simp [hsig]

/-- Seeded interface for `echo` requiring `0` coin bits. -/
noncomputable def echoSeeded : echo.Seeded where
  keyGenWith _ _ := ([], [])
  keyGenBudget _ := 0
  signWith _ u msg _ := encProd encUnary encBits (u, msg)
  signBudget _ _ _ := 0
  keyGenWith_polyTime := ComputableInPolyTime.const ([], [])
  keyGenBudget_polyTime := ComputableInPolyTime.const 0
  keyGenWith_mem_support _ _ := by simp [echo]
  eval_keyGen _ _ _ := by
    simp only [echo, ProbComp.eval_pure]
    exact (PMF.map_const (BitString.uniformList _) ([], [])).symm
  signWith_polyTime := by polytime
  signBudget_polyTime := ComputableInPolyTime.const 0
  signWith_mem_support _ _ _ _ := by simp [echo]
  eval_sign _ _ _ _ _ := by
    simp only [echo, ProbComp.eval_pure]
    exact (PMF.map_const (BitString.uniformList _) _).symm

/-- Constant all-`false` coin generator. -/
def zeroCoins (_ _ : List Bool) (L : ℕ) : List Bool := List.replicate L false

theorem computableInPolyTime_zeroCoins :
    ComputableInPolyTime (fun ((k, inp, L) : List Bool × List Bool × ℕ) => zeroCoins k inp L)
      (encProd encBits (encProd encBits encUnary)) encBits := by
  unfold zeroCoins
  polytime

/-- Packaged stateless tree scheme over `echo` at depth `n + 1`. -/
noncomputable abbrev echoTree : SignatureScheme :=
  scheme echo echoSeeded zeroCoins id (· + 1) computableInPolyTime_zeroCoins
    ComputableInPolyTime.id' (by polytime) (fun _ => le_rfl) (fun _ => Nat.succ_pos _)

/-! ### 1. Off-domain signing guard (`msg.length = n`) -/

def sk2 : List Bool := encProd encUnary encBits (2, [true, false])
def pk2 : List Bool := encProd encUnary encBits (2, [])

-- Short (`1 ≠ 2`) and long (`3 ≠ 2`) messages are refused with `pure []` without certifying nodes.
example : echoTree.sign sk2 [true] = pure [] := by
  simp only [echoTree, scheme, sign, sk2, keyDecoder.decode_enc]
  simp

example : echoTree.sign sk2 [true, false, true] = pure [] := by
  simp only [echoTree, scheme, sign, sk2, keyDecoder.decode_enc]
  simp

-- Every supported signature on a `2`-bit message is non-empty and verifies under `pk2`.
example (sig : List Bool) (hsig : sig ∈ (ProbComp.eval (echoTree.sign sk2 [true, true])).support) :
    sig ≠ [] ∧ echoTree.verify pk2 [true, true] sig = true := by
  have hk : (pk2, sk2) ∈ (ProbComp.eval (echoTree.keyGen 2)).support := by
    simp only [echoTree, scheme, keyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨[true, false], BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩
  have hv := echoTree.verify_sign 2 (pk2, sk2) hk [true, true] rfl sig hsig
  refine ⟨?_, hv⟩
  rintro rfl
  revert hv
  decide +kernel

/-! ### 2. Concrete `extractForgery` cases at depth `3` -/

/-- Visited node-slot cache after querying leaf `[true, false, true]`:
root `[] ↦ 0`, `[true] ↦ 1`, `[true, false] ↦ 2`. -/
def sampleVisited : NodeSlotCache :=
  [([true, false], 2), ([true], 1), ([], 0)]

def pk₁ : List Bool := [false, false]
def pk₂ : List Bool := [true, false]
def pk₂' : List Bool := [true, true]
def σ₀ : List Bool := [true]
def σ₁ : List Bool := [false, true]
def σ₁' : List Bool := [true, false]
def σLeaf : List Bool := [true, true, true]
def msgStar : List Bool := [false, true]

-- Internal divergence: leaf `[true, true, false]` diverges from `sampleVisited` after `[true]`
-- (`j = 1 < 2`, slot `1`, child bit `true` so `u = 1`).
example :
    extractForgery 3 1 sampleVisited msgStar
      (encodeSignature [true, true, false] [(pk₁, σ₀), (pk₂', σ₁')] σLeaf) =
    (1, pk₂', σ₁') := by
  decide +kernel

-- Root slot (`target = 0`, `path = []`, `j = 0 < 2`) extracts the depth-`0` certificate
-- `(1, pk₁, σ₀)`.
example :
    extractForgery 3 0 sampleVisited msgStar
      (encodeSignature [true, true, false] [(pk₁, σ₀), (pk₂', σ₁')] σLeaf) =
    (1, pk₁, σ₀) := by
  decide +kernel

-- Leaf-parent forgery: leaf `[true, false, false]` reaches visited leaf-parent `[true, false]`
-- (`j = 2`, slot `2`, final bit `false` so `u = 0`) on fresh message `msgStar`.
example :
    extractForgery 3 2 sampleVisited msgStar
      (encodeSignature [true, false, false] [(pk₁, σ₀), (pk₂, σ₁)] σLeaf) =
    (0, msgStar, σLeaf) := by
  decide +kernel

/-! ### 3. Leaf-collision abort vs. `indexedForger` nonvacuity -/

/-- A `3`-query forger at `n = 2` that outputs the 3rd oracle reply `r₃` on fresh message
`[true, true]`. At depth `1` (`2` leaves `[false]` and `[true]`), three valid signing queries
necessarily repeat a leaf, so the 3rd query always aborts (`bad = true`) and returns `r₃ = []`. -/
def threeQueryForger : Forger := fun _ _ => do
  let _ ← ProbOracleComp.query ((), [false, false])
  let _ ← ProbOracleComp.query ((), [false, true])
  let r₃ ← ProbOracleComp.query ((), [true, false])
  return ([true, true], r₃)

private theorem bool_pigeonhole_three (b₁ b₂ b₃ : Bool) :
    b₂ = b₁ ∨ b₃ = b₂ ∨ b₃ = b₁ := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

private theorem lazySignHandler_depth_one {msg r : List Bool} {s s' : LazyTreeState}
    (hmsg : msg.length = 2)
    (hs : (r, s') ∈
      (ProbComp.eval (lazySignHandler echo (fun _ => 1) 2 ([], []) ((), msg) s)).support) :
    (r = [] ∧ s'.log.bad = true ∧ s'.log.seenLeaves = s.log.seenLeaves) ∨
      ∃ b : Bool, [b] ∉ s.log.seenLeaves ∧ s'.log.seenLeaves = [b] :: s.log.seenLeaves := by
  rcases s with ⟨caches, ⟨queried, seenLeaves, bad⟩⟩
  unfold lazySignHandler at hs
  simp only [hmsg, ↓reduceIte] at hs
  split_ifs at hs with hb
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs.symm
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp only [ProbComp.eval_bind, BitString.eval_sampleList, PMF.mem_support_bind_iff] at hs
    obtain ⟨l, hl, hsl⟩ := hs
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (BitString.length_of_mem_support_uniformList hl)
    split_ifs at hsl with hseen
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsl.symm
      exact Or.inl ⟨rfl, rfl, rfl⟩
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hsl
      obtain ⟨_, -, _, -, heq⟩ := hsl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      exact Or.inr ⟨b, fun hm => hseen (List.contains_iff_mem.mpr hm), rfl⟩

-- At depth `1`, `threeQueryForger` has exact success probability `0` in `lazyTreeGame` because the
-- 3rd query always hits a leaf collision (`s₃.log.bad = true`) and returns `r₃ = []`.
example :
    Game.succProbability (ProbComp.eval (lazyTreeGame echo (fun _ => 1) threeQueryForger 2)) =
      0 := by
  have hzero : (ProbComp.eval (lazyTreeGame echo (fun _ => 1) threeQueryForger 2)) true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    intro htrue
    simp only [lazyTreeGame, echo, threeQueryForger, interp_norm] at htrue
    simp only [StateT.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at htrue
    obtain ⟨⟨r₁, s₁⟩, hs₁, ⟨r₂, s₂⟩, hs₂, ⟨r₃, s₃⟩, hs₃, hwin⟩ := htrue
    have h₁ := lazySignHandler_depth_one rfl hs₁
    have h₂ := lazySignHandler_depth_one rfl hs₂
    have h₃ := lazySignHandler_depth_one rfl hs₃
    have hr₃ : r₃ = [] := by
      rcases h₃ with ⟨hr, _, _⟩ | ⟨b₃, hnot₃, _⟩
      · exact hr
      · rcases h₂ with ⟨_, hb₂, _⟩ | ⟨b₂, hnot₂, heq₂⟩
        · unfold lazySignHandler at hs₃
          simp only [List.length_cons, List.length_nil, hb₂, ↓reduceIte, ProbComp.eval_pure,
            PMF.mem_support_pure_iff] at hs₃
          exact (Prod.mk.inj hs₃).1
        · rcases h₁ with ⟨_, hb₁, _⟩ | ⟨b₁, _, heq₁⟩
          · unfold lazySignHandler at hs₂
            simp only [List.length_cons, List.length_nil, hb₁, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hs₂
            have hb₂ : s₂.log.bad = true := by
              obtain ⟨_, rfl⟩ := Prod.mk.inj hs₂.symm
              rfl
            unfold lazySignHandler at hs₃
            simp only [List.length_cons, List.length_nil, hb₂, ↓reduceIte, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hs₃
            exact (Prod.mk.inj hs₃).1
          · rw [heq₂, heq₁] at hnot₃
            rw [heq₁] at hnot₂
            have hne : b₂ ≠ b₁ := fun h => hnot₂ (h ▸ List.mem_singleton.mpr rfl)
            rcases bool_pigeonhole_three b₁ b₂ b₃ with rfl | rfl | rfl
            · exact (hne rfl).elim
            · exact (hnot₃ List.mem_cons_self).elim
            · exact (hnot₃ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).elim
    replace hwin := hwin.symm
    simp only [hr₃, Bool.and_eq_true] at hwin
    exact absurd hwin.2 (by decide +kernel)
  simp [Game.succProbability, hzero]

/-- A `0`-query tree forger against `echo` at depth `1`: forges on `0^n` at leaf `[false]`. -/
def zeroQueryEchoForger : Forger := fun n _ =>
  let msg := List.replicate n false
  pure (msg, encodeSignature [false] [] (encProd encUnary encBits (0, msg)))

theorem isOraclePPT_zeroQueryEchoForger :
    IsOraclePPT (encProd encBits encBits) zeroQueryEchoForger := by
  refine IsOraclePPTOn.isOraclePPT ?_
  have hn := ComputableInPolyTime.fst encUnary encBits
  have hmsg := (ComputableInPolyTime.bitsReplicate false).comp hn
  have hlast := ((ComputableInPolyTime.const (encOut := encUnary) 0).prod hmsg).encoding_comp
  have hcerts := ComputableInPolyTime.const
    (encIn := encProd encUnary encBits) (encOut := encList (encProd encBits encBits))
    ([] : List (List Bool × List Bool))
  have hsig := ((ComputableInPolyTime.const (encOut := encBits) [false]).prod
    (hcerts.prod hlast)).encoding_comp
  exact (hmsg.prod hsig).isOraclePPTOn

-- Nonvacuity of `indexedForger` via `succProbability_lazyTreeGame_le`: `zeroQueryEchoForger` wins
-- `lazyTreeGame` with probability `1` (`Q = 0`, `slotBound = 0`, `dyadicSize 0 = 2`), so
-- `indexedForger` wins `echo.indexedEufCmaGame` with probability at least `1 / 2`.
example (n : ℕ) :
    (1 : ℝ≥0) / 2 ≤ Game.succProbability (ProbComp.eval
      (echo.indexedEufCmaGame
        (indexedForger echo (fun _ => 1) (fun _ => 0) (fun m => m + 5)
          zeroQueryEchoForger) n)) := by
  have hlazy : Game.succProbability
      (ProbComp.eval (lazyTreeGame echo (fun _ => 1) zeroQueryEchoForger n)) = 1 := by
    have heval : ProbComp.eval (lazyTreeGame echo (fun _ => 1) zeroQueryEchoForger n) =
        PMF.pure true := by
      simp only [lazyTreeGame, echo, zeroQueryEchoForger, interp_norm, pmf_norm, verify,
        encodeSignature, keyDecoder.decode_enc, signatureDecoder.decode_enc]
      simp
    simp [Game.succProbability, heval]
  have hsigCap : ∀ keys ∈ (ProbComp.eval (echo.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      (msg.length = n ∨ ∃ keys' ∈ (ProbComp.eval (echo.keyGen n)).support, msg = keys'.1) →
      ∀ σ ∈ (ProbComp.eval (echo.sign keys.2 u msg)).support, σ.length ≤ n + 5 := by
    intro keys hkeys u hu msg hmsg σ hσ
    simp only [echo, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
    subst hσ
    simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
    rcases hmsg with hlen | ⟨keys', hk', rfl⟩
    · omega
    · simp only [echo, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk'
      subst hk'
      simp only [List.length_nil]
      omega
  have hbound := succProbability_lazyTreeGame_le echo (fun _ => 1) (fun _ => 0) (fun m => m + 5)
    (n := n) (Q := 0) le_rfl le_rfl (by omega) hsigCap zeroQueryEchoForger
    (fun _ _ => .pure _ 0)
  rw [hlazy] at hbound
  have hdyadic : dyadicSize 0 = 2 := rfl
  rw [hdyadic] at hbound
  exact (div_le_iff₀' (by norm_num)).mpr (by exact_mod_cast hbound)

/-! ### 4. Asymptotic security upgrades -/

-- Depth `2 * n + 1 ≥ n` yields negligible leaf-collision scale `(1 : ℝ≥0) / 2 ^ (2 * n + 1)`.
example : Negligible (fun n => (1 : ℝ≥0) / 2 ^ (2 * n + 1)) :=
  negligible_inv_two_pow_of_le fun n => by omega

-- Upgrading an indexed EUF-CMA scheme + PRF yields negligible forging probability against any
-- oracle-PPT forger.
example {S : IndexedSignatureScheme} (hS : S.IndexedEUFCMA) (hcap : ∀ n, 2 ≤ S.capacity n)
    {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    ∃ M : SignatureScheme,
      Negligible (fun n => Game.succProbability
        (ProbComp.eval (M.eufCmaGame zeroQueryEchoForger n))) := by
  obtain ⟨M, hM⟩ := hS.exists_eufCMA_of_prf hcap hF
  exact ⟨M, hM.negligible zeroQueryEchoForger isOraclePPT_zeroQueryEchoForger⟩

-- Upgrading an indexed EUF-CMA scheme + OWF, and OWF + CRHF, produces both full `EUFCMA` and
-- `OneTimeEUFCMA` stateless signature schemes.
example {S : IndexedSignatureScheme} (hS : S.IndexedEUFCMA) (hcap : ∀ n, 2 ≤ S.capacity n)
    {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ M : SignatureScheme, M.EUFCMA ∧ M.OneTimeEUFCMA := by
  obtain ⟨M, hM⟩ := hS.exists_eufCMA_of_oneWay hcap hf
  exact ⟨M, hM, hM.oneTimeEUFCMA⟩

example {f : List Bool → List Bool} (hf : OneWay f)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    ∃ M : SignatureScheme, M.EUFCMA ∧ M.OneTimeEUFCMA := by
  obtain ⟨M, hM⟩ := hf.exists_eufCMA_of_hashFamily hH
  exact ⟨M, hM, hM.oneTimeEUFCMA⟩

/-! ### 5. Ordinary-import surface checks across split `TreeSignature` modules -/

-- Disjointness of padded node-key and edge-signature requests on a concrete depth-`2` instance.
example : padRequest 8 (keyInput [true]) ≠ padRequest 8 (signInput [true] 0) :=
  padRequest_keyInput_ne_signInput (M := 8) (d := 2) (by decide) (by decide) (by decide) (by decide)

-- The public signature-length bound `exists_sigCap_polyTime` yields a concrete polynomial-time cap
-- on `echo` that bounds the signature of `[true, false]` at `n = 2`, index `1`.
example : ∃ cap : ℕ → ℕ,
    ComputableInPolyTime cap encUnary encUnary ∧
    (encProd encUnary encBits (1, [true, false])).length ≤ cap 2 := by
  obtain ⟨cap, hpoly, hbound⟩ := exists_sigCap_polyTime echo
  have hk : (([], []) : List Bool × List Bool) ∈ (ProbComp.eval (echo.keyGen 2)).support := by
    simp [echo]
  have hs : encProd encUnary encBits (1, [true, false]) ∈
      (ProbComp.eval (echo.sign [] 1 [true, false])).support := by
    simp [echo]
  exact ⟨cap, hpoly, hbound 2 ([], []) hk 1 (by decide) [true, false] (Or.inl rfl) _ hs⟩

-- Strict oracle-PPT preservation of `indexedForger` on the concrete `zeroQueryEchoForger`.
example : IsOraclePPT (encProd encUnary (encProd encBits encBits))
    (indexedForger echo (fun _ => 1) (fun _ => 0) (fun m => m + 5) zeroQueryEchoForger) :=
  isOraclePPT_indexedForger echo (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)
    (by polytime) isOraclePPT_zeroQueryEchoForger

-- Named fields and `Inhabited` defaults on `TreeState`, `PlantedCaches`, `LazyCaches`,
-- `LazyCertState`, `SlotCertState`, `PlantedCertState`, and `TreeLog`.
example : initPlantedState.inner.visited = [([], 0)] ∧ initPlantedState.inner.edges = [] ∧
    initPlantedState.log.queried = [] ∧ initPlantedState.log.seenLeaves = [] ∧
    initPlantedState.log.bad = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : (default : LazyTreeState) = ⟨⟨[], []⟩, ⟨[], [], false⟩⟩ ∧
    (default : LazyCertState) = ⟨⟨[], ([], []), []⟩, ⟨[], []⟩⟩ ∧
    (default : PlantedState) = ⟨⟨[], []⟩, ⟨[], [], false⟩⟩ ∧
    (default : SlotCertState) = ⟨[], 0, []⟩ ∧
    (default : PlantedCertState) = ⟨⟨[], 0, []⟩, ⟨[], []⟩⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (n : ℕ) (msg : List Bool) :
    TreeMsg echo n msg =
      (msg.length = n ∨ ∃ keys' ∈ (ProbComp.eval (echo.keyGen n)).support, msg = keys'.1) :=
  rfl

end CslibFrontierTests.Crypto.TreeSignatureSecurity
