/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level CRS Bellare-Micali 1-out-of-2 Oblivious Transfer

This module formalizes the two-message common-reference-string (CRS) Bellare-Micali 1-out-of-2
oblivious transfer protocol at the bit-string word level over any `DecodablePrimeOrderGroupFamily`
`F`, reusing the algebraic receiver-key construction `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg`
(studied in `CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean`) and the word-level ElGamal
operations (`encodeElGamalPublicKey`, `encodeElGamalEncrypt`, `decodeElGamal`) from
`CslibFrontier/Crypto/Computational/ElGamal.lean`:

1. **CRS generation (`bmOTSetup`):** sample a nonzero exponent `c ∈ {1, ..., F.order d - 1}` and
   publish `C = c • g` as a canonical non-identity group word via `encodeElGamalPublicKey`.
2. **Receiver message (`bmOTReceiverQuery`):** given `(d, C, σ)`, verify canonical non-identity
   subgroup membership of `C` and `2 < F.order d`, sample a nonzero exponent
   `bRaw ∈ {1, ..., F.order d - 1}`, adjust the single colliding draw `bRaw • g = C` via
   `bmOTReceiverScalar` so both `pk₀` and `pk₁` are non-identity, and output `some (msg, b)`
   (or `none` on invalid CRS or order-`2` groups).
3. **Sender response (`bmOTSenderRespond`):** verify `bmOTValidQuery` (canonical non-identity
   subgroup membership of `C`, `pk₀`, `pk₁`, and `pk₀ + pk₁ = C`) and canonical subgroup membership
   of both messages `m₀Word`, `m₁Word`. If valid, sample independent nonzero exponents
   `r₀, r₁ ∈ {1, ..., F.order d - 1}` and return
   `⟨true, r₀ • g, r₁ • g, r₀ • pk₀ + m₀, r₁ • pk₁ + m₁⟩` (`BMOTSenderResp`); otherwise abort
   with `⟨false, [], [], [], []⟩`.
4. **Receiver decryption (`bmOTReceiverDecrypt`):** verify `bmOTValidResp` (acceptance flag,
   canonical non-identity subgroup membership of both ephemerals, and canonical subgroup membership
   of both bodies, independently of `σ`) and `0 < b < F.order d`, then recover
   `some (body_σ - b • ephemeral_σ)` via `decodeElGamal`; otherwise return `none`.

Unlike `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean` (a three-message interactive protocol where
the sender samples and knows the discrete logarithm of its first message `u = a • g` and uses
independent per-branch coins `(rᵢ, sᵢ)`), here the CRS `C` has an unknown discrete logarithm.
Each branch is encrypted under its own fresh nonzero ElGamal exponent `(r₀, r₁)` (preventing the
shared-exponent linear-combination attack where a malicious receiver sends `pk₀ = pk₁ = 2⁻¹ • C`
and subtracts the two bodies to recover `m₀ - m₁`).

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.BMOTReceiverMsg`, `Cslib.Crypto.BellareMicaliOT.BMOTSenderResp`:
  wire records for the receiver's public-key pair and sender's response, encoded via
  `encBMOTReceiverMsg` and `encBMOTSenderResp`.
* `Cslib.Crypto.BellareMicaliOT.BMOTQueryIn`, `Cslib.Crypto.BellareMicaliOT.BMOTRespondIn`,
  `Cslib.Crypto.BellareMicaliOT.BMOTDecryptIn`: structured algorithm inputs with `enc_structure`
  encodings.
* `Cslib.Crypto.BellareMicaliOT.bmOTSetup`, `Cslib.Crypto.BellareMicaliOT.bmOTReceiverScalar`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSafeExp`, `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidResp`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverDecrypt`: word-level protocol algorithms and
  validation predicates.

## Main results

* `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSetup`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverScalar`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTValidResp`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverDecrypt`: uniform strict-PPT and
  polynomial-time certificates for every protocol algorithm.
* `Cslib.Crypto.BellareMicaliOT.of_mem_support_bmOTSetup`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverScalar_spec`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf_encode`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf_eq_none_of_invalid`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery_eq_true_iff`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery_bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidResp_eq_true_iff`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverDecrypt_eq_none_of_invalid`,
  `Cslib.Crypto.BellareMicaliOT.of_mem_support_bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverQuery_eq_map_sampleNonzeroExp`,
  `Cslib.Crypto.BellareMicaliOT.of_mem_support_bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.bmOT_correct`,
  `Cslib.Crypto.BellareMicaliOT.bmOT_complete`: support non-degeneracy, algebraic correspondence
  with `ddhOTReceiverMsg`, canonical validation characterizations, and protocol correctness and
  end-to-end completeness.

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, and the definitions
and security theorems in `Security.lean` are standalone results for this word-level CRS Diffie-
Hellman OT construction.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-! ### Wire structures and algorithm inputs -/

/-- Receiver's Round 1 message: two encoded group elements `(pk₀, pk₁)` intended to satisfy
`pk₀ + pk₁ = C`. -/
@[ext] structure BMOTReceiverMsg where
  /-- Encoded public key for branch `false` (`0`). -/
  pk₀ : List Bool
  /-- Encoded public key for branch `true` (`1`). -/
  pk₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTReceiverMsg` (`pk₀` framed, `pk₁` unframed). -/
enc_structure encBMOTReceiverMsg : BMOTReceiverMsg where
  pk₀ : encBits,
  pk₁ : encBits

/-- Sender's Round 2 response: an acceptance flag, independent per-branch ElGamal ephemerals
`(r₀ • g, r₁ • g)`, and masked branch bodies `(r₀ • pk₀ + m₀, r₁ • pk₁ + m₁)`. -/
@[ext] structure BMOTSenderResp where
  /-- Whether the sender accepted the receiver's public-key pair as valid. -/
  accepted : Bool
  /-- Ephemeral group element `r₀ • g` for branch `false` (empty when `accepted = false`). -/
  ephemeral₀ : List Bool
  /-- Ephemeral group element `r₁ • g` for branch `true` (empty when `accepted = false`). -/
  ephemeral₁ : List Bool
  /-- Masked ciphertext body for branch `false` (empty when `accepted = false`). -/
  body₀ : List Bool
  /-- Masked ciphertext body for branch `true` (empty when `accepted = false`). -/
  body₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTSenderResp` (fields framed in declaration order except `body₁`). -/
enc_structure encBMOTSenderResp : BMOTSenderResp where
  accepted : encBool,
  ephemeral₀ : encBits,
  ephemeral₁ : encBits,
  body₀ : encBits,
  body₁ : encBits

/-- Input record for `bmOTReceiverQuery`. -/
structure BMOTQueryIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool

/-- Canonical encoding for `BMOTQueryIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTQueryIn (F : PrimeOrderGroupFamily) : BMOTQueryIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  choice : encBool

/-- Input record for `bmOTSenderRespond`. -/
structure BMOTRespondIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Encoded branch-`false` message `m₀`. -/
  msg₀ : List Bool
  /-- Encoded branch-`true` message `m₁`. -/
  msg₁ : List Bool
  /-- Receiver's public-key pair `(pk₀, pk₁)`. -/
  query : BMOTReceiverMsg

/-- Canonical encoding for `BMOTRespondIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTRespondIn (F : PrimeOrderGroupFamily) : BMOTRespondIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  msg₀ : encBits,
  msg₁ : encBits,
  query : encBMOTReceiverMsg

/-- Input record for `bmOTReceiverDecrypt`. -/
structure BMOTDecryptIn (F : PrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Receiver's secret exponent `b` (binary natural number). -/
  secret : ℕ
  /-- Sender's response. -/
  resp : BMOTSenderResp

/-- Canonical encoding for `BMOTDecryptIn` (`secret` in binary `encNat`). -/
enc_structure encBMOTDecryptIn (F : PrimeOrderGroupFamily) : BMOTDecryptIn F where
  desc : (F.encDesc),
  choice : encBool,
  secret : encNat,
  resp : encBMOTSenderResp

/-! ### Word-level protocol algorithms and efficiency certificates -/

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalEncrypt
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal

/-- Sample a non-identity CRS group element `C = c • g` as an encoded word by drawing a nonzero
exponent `c ∈ {1, ..., F.order d - 1}` via `PrimeOrderGroupFamily.sampleNonzeroExp`. -/
@[expose] noncomputable def bmOTSetup (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) := do
  let c ← F.sampleNonzeroExp n d
  return F.encodeElGamalPublicKey (d, c)

/-- Uniform strict-PPT certificate for `bmOTSetup`. -/
@[program_certificate] theorem isPPTOn_bmOTSetup (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encBits (fun p : ℕ × F.Desc => bmOTSetup F p.1 p.2) := by
  ppt [bmOTSetup]

/-- Non-degenerate receiver scalar adjustment on odd prime-order groups (`2 < F.order d`): keeps
`bRaw` whenever `bRaw • g ≠ cWord`, and on the single collision `bRaw • g = cWord` redirects
`σ = false` to `jStar = if bRaw == 1 then 2 else 1` and `σ = true` to `c - jStar mod q` so both
choices emit the exact same non-identity key pair. -/
@[expose] def bmOTReceiverScalar (F : PrimeOrderGroupFamily) (d : F.Desc) (cWord : List Bool)
    (σ : Bool) (bRaw : ℕ) : ℕ :=
  if F.encodeElGamalPublicKey (d, bRaw) == cWord then
    if bRaw == 1 then
      if σ then F.order d - 1 else 2
    else
      if σ then bRaw - 1 else 1
  else
    bRaw

/-- Polynomial-time certificate for `bmOTReceiverScalar`. -/
@[fun_prop] theorem computableInPolyTime_bmOTReceiverScalar (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool} {σ : α → Bool}
    {bRaw : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) (hb : ComputableInPolyTime bRaw enc encNat) :
    ComputableInPolyTime (fun a => bmOTReceiverScalar F (d a) (cWord a) (σ a) (bRaw a))
      enc encNat := by
  have _ := ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order.comp hd)
    (ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 1)
  have _ := ComputableInPolyTime.binary_sub' hb
    (ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 1)
  polytime [bmOTReceiverScalar]

/-- Algebraic `ZMod q` scalar produced by `bmOTReceiverScalar` on `C = c • g` (`c ≠ 0`) and raw
nonzero exponent `b`. -/
@[expose] def bmOTSafeExp {q : ℕ} (c : ZMod q) (σ : Bool) (b : ZMod q) : ZMod q :=
  let j : ZMod q := if c = 1 then 2 else 1
  if b = c then (if σ then c - j else j) else b

/-- Deterministic construction of the receiver's message `(pk₀, pk₁)` from group parameters `d`,
CRS word `cWord`, choice bit `σ`, and exponent `b : ℕ`: validates that `cWord` is a canonical
non-identity group element, `0 < b < F.order d`, and `b • g ≠ C` (so both `pk₀` and `pk₁` are
canonical non-identity group elements summing to `C`), returning `none` otherwise. -/
@[expose] def bmOTReceiverMsgOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) (σ : Bool) (b : ℕ) : Option BMOTReceiverMsg :=
  let zeroWord := F.encode d 0
  if F.isElem (d, cWord) && (cWord != zeroWord) &&
      decide (0 < b) && decide (b < F.order d) then
    let vWord := F.encodeElGamalPublicKey (d, b)
    if vWord == cWord then
      none
    else
      let otherWord := F.decodeElGamal (d, 1, vWord, cWord)
      some (if σ then ⟨otherWord, vWord⟩ else ⟨vWord, otherWord⟩)
  else
    none

/-- Polynomial-time certificate for `bmOTReceiverMsgOf`. -/
@[fun_prop] theorem computableInPolyTime_bmOTReceiverMsgOf (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool} {σ : α → Bool}
    {b : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun a => bmOTReceiverMsgOf F (d a) (cWord a) (σ a) (b a))
      enc (encSilentOption encBMOTReceiverMsg) := by
  have _ := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 0).prod hb)
  have _ := ComputableInPolyTime.binary_lt.comp (hb.prod (F.computableInPolyTime_order.comp hd))
  polytime [bmOTReceiverMsgOf]

/-- Receiver Round 1 query algorithm: validates that `cWord` is a canonical non-identity group
element and `2 < F.order d`, samples a nonzero exponent `bRaw ∈ {1, ..., F.order d - 1}`, adjusts
the single colliding draw via `bmOTReceiverScalar`, and outputs `some (msg, b)` (or `none` on
invalid CRS or order-`2` groups). -/
@[expose] noncomputable def bmOTReceiverQuery (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord : List Bool) (σ : Bool) : ProbComp (Option (BMOTReceiverMsg × ℕ)) :=
  if F.isElem (d, cWord) && (cWord != F.encode d 0) && decide (2 < F.order d) then do
    let bRaw ← F.sampleNonzeroExp n d
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord σ bRaw
    return (bmOTReceiverMsgOf F d cWord σ b).map (·, b)
  else
    return none

/-- Uniform strict-PPT certificate for `bmOTReceiverQuery`. -/
@[program_certificate] theorem isPPTOn_bmOTReceiverQuery (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encBMOTQueryIn F.toPrimeOrderGroupFamily)
      (encSilentOption (encProd encBMOTReceiverMsg encNat))
      (fun q : BMOTQueryIn F.toPrimeOrderGroupFamily =>
        bmOTReceiverQuery F q.secParam q.desc q.crs q.choice) := by
  have _ : ComputableInPolyTime
      (fun q : BMOTQueryIn F.toPrimeOrderGroupFamily => decide (2 < F.order q.desc))
      (encBMOTQueryIn F.toPrimeOrderGroupFamily) encBool :=
    ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.const (encIn := encBMOTQueryIn F.toPrimeOrderGroupFamily)
        (encOut := encNat) 2).prod (F.computableInPolyTime_order.comp (by fun_prop)))
  ppt [bmOTReceiverQuery]

/-- Sender's validity check on a receiver message: the CRS and both public-key components are
canonical non-identity group encodings, and `pk₀ + pk₁ = C`. -/
@[expose] def bmOTValidQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) (msg : BMOTReceiverMsg) : Bool :=
  let zeroWord := F.encode d 0
  F.isElem (d, cWord) && (cWord != zeroWord) &&
    F.isElem (d, msg.pk₀) && (msg.pk₀ != zeroWord) &&
    F.isElem (d, msg.pk₁) && (msg.pk₁ != zeroWord) &&
    (F.add (d, msg.pk₀, msg.pk₁) == cWord)

/-- Polynomial-time certificate for `bmOTValidQuery`. -/
@[fun_prop] theorem computableInPolyTime_bmOTValidQuery (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool}
    {msg : α → BMOTReceiverMsg}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBMOTReceiverMsg) :
    ComputableInPolyTime (fun a => bmOTValidQuery F (d a) (cWord a) (msg a)) enc encBool := by
  polytime [bmOTValidQuery]

/-- Sender Round 2 response algorithm: checks `bmOTValidQuery` and canonical group membership of
both messages `m₀Word`, `m₁Word`; when valid, samples independent nonzero exponents
`r₀, r₁ ∈ {1, ..., F.order d - 1}` and ElGamal-encrypts `(m₀Word, m₁Word)` under `(pk₀, pk₁)`. -/
@[expose] noncomputable def bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord m₀Word m₁Word : List Bool) (msg : BMOTReceiverMsg) :
    ProbComp BMOTSenderResp :=
  if bmOTValidQuery F d cWord msg && F.isElem (d, m₀Word) && F.isElem (d, m₁Word) then do
    let r₀ ← F.sampleNonzeroExp n d
    let r₁ ← F.sampleNonzeroExp n d
    let eph₀ := F.encodeElGamalPublicKey (d, r₀)
    let eph₁ := F.encodeElGamalPublicKey (d, r₁)
    let body₀ := (F.encodeElGamalEncrypt (d, msg.pk₀, m₀Word, r₀)).2
    let body₁ := (F.encodeElGamalEncrypt (d, msg.pk₁, m₁Word, r₁)).2
    return ⟨true, eph₀, eph₁, body₀, body₁⟩
  else
    pure ⟨false, [], [], [], []⟩

/-- Uniform strict-PPT certificate for `bmOTSenderRespond`. -/
@[program_certificate] theorem isPPTOn_bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encBMOTRespondIn F.toPrimeOrderGroupFamily) encBMOTSenderResp
      (fun inp : BMOTRespondIn F.toPrimeOrderGroupFamily =>
        bmOTSenderRespond F inp.secParam inp.desc inp.crs inp.msg₀ inp.msg₁ inp.query) := by
  ppt [bmOTSenderRespond]

/-- Receiver's validity check on a sender response: `resp.accepted` holds, both ephemerals are
canonical non-identity group encodings, and both ciphertext bodies are canonical group encodings
(checked on both branches independently of the receiver's choice bit `σ`). -/
@[expose] def bmOTValidResp (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (resp : BMOTSenderResp) : Bool :=
  let zeroWord := F.encode d 0
  resp.accepted &&
    F.isElem (d, resp.ephemeral₀) && (resp.ephemeral₀ != zeroWord) &&
    F.isElem (d, resp.ephemeral₁) && (resp.ephemeral₁ != zeroWord) &&
    F.isElem (d, resp.body₀) && F.isElem (d, resp.body₁)

/-- Polynomial-time certificate for `bmOTValidResp`. -/
@[fun_prop] theorem computableInPolyTime_bmOTValidResp (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {resp : α → BMOTSenderResp}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hresp : ComputableInPolyTime resp enc encBMOTSenderResp) :
    ComputableInPolyTime (fun a => bmOTValidResp F (d a) (resp a)) enc encBool := by
  polytime [bmOTValidResp]

/-- Receiver output extraction: verifies `bmOTValidResp` (on both branches independently of `σ`)
and `0 < b < F.order d`, then ElGamal-decrypts the chosen branch ciphertext with secret exponent
`b`; returns `none` on rejected, malformed, non-subgroup, identity-ephemeral, or invalid-secret
inputs. -/
@[expose] def bmOTReceiverDecrypt (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (σ : Bool)
    (b : ℕ) (resp : BMOTSenderResp) : Option (List Bool) :=
  if bmOTValidResp F d resp && decide (0 < b) && decide (b < F.order d) then
    some (F.decodeElGamal (d, b, if σ then resp.ephemeral₁ else resp.ephemeral₀,
      if σ then resp.body₁ else resp.body₀))
  else
    none

/-- Polynomial-time certificate for `bmOTReceiverDecrypt`. -/
@[program_certificate, fun_prop] theorem computableInPolyTime_bmOTReceiverDecrypt
    (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun inp : BMOTDecryptIn F.toPrimeOrderGroupFamily =>
        bmOTReceiverDecrypt F inp.desc inp.choice inp.secret inp.resp)
      (encBMOTDecryptIn F.toPrimeOrderGroupFamily) (encSilentOption encBits) := by
  have hd : ComputableInPolyTime (fun inp : BMOTDecryptIn F.toPrimeOrderGroupFamily => inp.desc)
      (encBMOTDecryptIn F.toPrimeOrderGroupFamily) F.encDesc := by fun_prop
  have hb : ComputableInPolyTime (fun inp : BMOTDecryptIn F.toPrimeOrderGroupFamily => inp.secret)
      (encBMOTDecryptIn F.toPrimeOrderGroupFamily) encNat := by fun_prop
  have _ := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.const (encIn := encBMOTDecryptIn F.toPrimeOrderGroupFamily)
      (encOut := encNat) 0).prod hb)
  have _ := ComputableInPolyTime.binary_lt.comp (hb.prod (F.computableInPolyTime_order.comp hd))
  polytime [bmOTReceiverDecrypt]

/-! ### Support non-degeneracy, algebraic correspondence, and protocol correctness -/

/-- Every CRS word in `(ProbComp.eval (bmOTSetup F n d)).support` arises from a nonzero exponent
`1 ≤ c < F.order d` and is strictly non-identity (`cWord ≠ F.encode d 0`). -/
theorem of_mem_support_bmOTSetup (F : PrimeOrderGroupFamily) {n : ℕ} {d : F.Desc}
    {cWord : List Bool} (h : cWord ∈ (ProbComp.eval (bmOTSetup F n d)).support) :
    ∃ c : ℕ, 1 ≤ c ∧ c < F.order d ∧
      cWord = F.encode d ((c : ZMod (F.order d)) • F.generator d) ∧ cWord ≠ F.encode d 0 := by
  supp_cases h [bmOTSetup] with ⟨c, hc, rfl⟩
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n d hc
  have hcZ := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hc
  refine ⟨c, h1, hlt, F.encodeElGamalPublicKey_eq_encode d c, fun heq => ?_⟩
  rw [F.encodeElGamalPublicKey_eq_encode] at heq
  have h0 := F.encode_injective d heq
  rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h0
  exact hcZ (F.smul_generator_injective d h0)

/-- On an odd prime-order group (`2 < F.order d`), CRS `c • g`, and raw nonzero exponent
`1 ≤ bRaw < F.order d`, `bmOTReceiverScalar` returns a scalar `b ∈ {1, ..., q-1}` whose `ZMod q`
cast equals `bmOTSafeExp c σ bRaw` and avoids both `0` and `c`. -/
theorem bmOTReceiverScalar_spec (F : PrimeOrderGroupFamily) (d : F.Desc) (hq2 : 2 < F.order d)
    (c : ZMod (F.order d)) (σ : Bool) {bRaw : ℕ} (hb1 : 1 ≤ bRaw)
    (hblt : bRaw < F.order d) :
    let b := bmOTReceiverScalar F d (F.encode d (c • F.generator d)) σ bRaw
    1 ≤ b ∧ b < F.order d ∧
      (b : ZMod (F.order d)) = bmOTSafeExp c σ (bRaw : ZMod (F.order d)) ∧
      (b : ZMod (F.order d)) ≠ 0 ∧ (b : ZMod (F.order d)) ≠ c := by
  have hbZ : (bRaw : ZMod (F.order d)) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff bRaw (F.order d)).mp (Nat.not_dvd_of_pos_of_lt hb1 hblt)
  have h10 : (1 : ZMod (F.order d)) ≠ 0 := by simp
  have h20 : (2 : ZMod (F.order d)) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff 2 (F.order d)).mp (Nat.not_dvd_of_pos_of_lt (by omega) hq2)
  have hbeq : (F.encodeElGamalPublicKey (d, bRaw) == F.encode d (c • F.generator d)) =
      decide ((bRaw : ZMod (F.order d)) = c) := by
    rw [F.encodeElGamalPublicKey_eq_encode, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
      (F.encode_injective d).eq_iff, (F.smul_generator_injective d).eq_iff]
  dsimp only [bmOTReceiverScalar, bmOTSafeExp]
  rw [hbeq]
  by_cases hbc : (bRaw : ZMod (F.order d)) = c
  · have hcval : c.val = bRaw := by rw [← hbc, ZMod.val_natCast_of_lt hblt]
    have h1eq : (bRaw == 1) = decide (c = 1) := by
      have : Fact (1 < F.order d) := ⟨by omega⟩
      rw [← hcval, ← ZMod.val_one (F.order d), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
        (ZMod.val_injective (F.order d)).eq_iff]
    simp only [hbc, decide_true, ↓reduceIte, h1eq]
    by_cases hc1 : c = 1
    · subst hc1
      cases σ
      · simp only [decide_true, ↓reduceIte, Bool.false_eq_true]
        exact ⟨by omega, hq2, by simp, h20, fun h => h10 (by linear_combination h)⟩
      · have hcast : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = 1 - 2 := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
          ring
        simp only [decide_true, ↓reduceIte, hcast]
        exact ⟨by omega, by omega, by simp, fun h => h10 (by linear_combination -h),
          fun h => h20 (by linear_combination -h)⟩
    · have hb2 : 2 ≤ bRaw := by
        have hne1 : bRaw ≠ 1 := fun h => hc1 (by rw [← hbc, h, Nat.cast_one])
        omega
      cases σ
      · simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, by omega, by simp, by simp [h10], by simp [Ne.symm hc1]⟩
      · have hcast : ((bRaw - 1 : ℕ) : ZMod (F.order d)) = c - 1 := by
          rw [Nat.cast_sub (by omega), hbc, Nat.cast_one]
        simp only [hc1, decide_false, Bool.false_eq_true, ↓reduceIte, hcast]
        exact ⟨by omega, by omega, by simp, sub_ne_zero.mpr hc1,
          fun h => h10 (by linear_combination -h)⟩
  · simp only [hbc, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hb1, hblt, by simp, hbZ, hbc⟩

/-- `bmOTReceiverMsgOf` encodes `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg` componentwise on
every non-identity CRS `C ≠ 0` and non-colliding canonical nonzero exponent `0 < b < F.order d`. -/
theorem bmOTReceiverMsgOf_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {C : F.Carrier d} (hC : C ≠ 0) (σ : Bool) {b : ℕ} (hb0 : 0 < b) (hblt : b < F.order d)
    (hne : (b : ZMod (F.order d)) • F.generator d ≠ C) :
    bmOTReceiverMsgOf F d (F.encode d C) σ b =
      some ⟨F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).1,
        F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).2⟩ := by
  have hCword : F.encode d C ≠ F.encode d 0 := (F.encode_injective d).ne hC
  have hneWord : F.encode d ((b : ZMod (F.order d)) • F.generator d) ≠ F.encode d C :=
    (F.encode_injective d).ne hne
  have hother : F.decodeElGamal (d, 1, F.encode d ((b : ZMod (F.order d)) • F.generator d),
      F.encode d C) = F.encode d (C - (b : ZMod (F.order d)) • F.generator d) := by
    rw [F.decodeElGamal_encode]
    simp [PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  cases σ <;>
    simp [bmOTReceiverMsgOf, ddhOTReceiverMsg, F.isElem_encode, hCword, hb0, hblt,
      F.encodeElGamalPublicKey_eq_encode, hneWord, hother]

/-- On an odd prime-order group (`2 < F.order d`) with non-identity CRS `C = c • g` (`c ≠ 0`) and
canonical nonzero draw `1 ≤ bRaw < F.order d`, `bmOTReceiverMsgOf` succeeds at
`b := bmOTReceiverScalar` and emits the canonical encoding of `ddhOTReceiverMsg`. -/
theorem bmOTReceiverMsgOf_bmOTReceiverScalar (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hq2 : 2 < F.order d) {c : ZMod (F.order d)} (hc : c ≠ 0) (σ : Bool)
    {bRaw : ℕ} (hb1 : 1 ≤ bRaw) (hblt : bRaw < F.order d) :
    let cWord := F.encode d (c • F.generator d)
    let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord σ bRaw
    let pair := ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) (c • F.generator d)
    bmOTReceiverMsgOf F d cWord σ b = some ⟨F.encode d pair.1, F.encode d pair.2⟩ := by
  obtain ⟨hs1, hslt, _, _, hnec⟩ := bmOTReceiverScalar_spec F.toPrimeOrderGroupFamily d hq2 c σ
    hb1 hblt
  have hC : c • F.generator d ≠ 0 := fun h => by
    rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h
    exact hc (F.smul_generator_injective d h)
  have hne : (bmOTReceiverScalar F.toPrimeOrderGroupFamily d
      (F.encode d (c • F.generator d)) σ bRaw : ZMod (F.order d)) • F.generator d ≠
      c • F.generator d := fun h => hnec (F.smul_generator_injective d h)
  exact bmOTReceiverMsgOf_encode F d hC σ hs1 hslt hne

/-- `bmOTReceiverMsgOf` rejects non-subgroup CRS words, the identity CRS `F.encode d 0`, zero or
out-of-range receiver exponents, and colliding exponents `b • g = C` by returning `none`. -/
theorem bmOTReceiverMsgOf_eq_none_of_invalid (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) (σ : Bool) (b : ℕ)
    (hbad : F.isElem (d, cWord) = false ∨ cWord = F.encode d 0 ∨ b = 0 ∨ F.order d ≤ b ∨
      F.encodeElGamalPublicKey (d, b) = cWord) :
    bmOTReceiverMsgOf F d cWord σ b = none := by
  rcases hbad with h | h | h | h | h
  · simp [bmOTReceiverMsgOf, h]
  · simp [bmOTReceiverMsgOf, h]
  · simp [bmOTReceiverMsgOf, h]
  · simp [bmOTReceiverMsgOf, Nat.not_lt.mpr h]
  · simp [bmOTReceiverMsgOf, h]

/-- Canonical characterization of `bmOTValidQuery`: it returns `true` on `F.encode d C` if and only
if `C ≠ 0` and `msg.pk₀`, `msg.pk₁` encode non-identity group elements summing to `C`. -/
theorem bmOTValidQuery_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (C : F.Carrier d) (msg : BMOTReceiverMsg) :
    bmOTValidQuery F d (F.encode d C) msg = true ↔
      C ≠ 0 ∧ ∃ pk₀ pk₁ : F.Carrier d, pk₀ ≠ 0 ∧ pk₁ ≠ 0 ∧
        msg.pk₀ = F.encode d pk₀ ∧ msg.pk₁ = F.encode d pk₁ ∧ pk₀ + pk₁ = C := by
  constructor
  · intro h
    simp only [bmOTValidQuery, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨_, hCne⟩, he0⟩, h0ne⟩, he1⟩, h1ne⟩, hadd⟩ := h
    obtain ⟨pk₀, _, h0⟩ := F.exists_decode_eq_some_of_isElem he0
    obtain ⟨pk₁, _, h1⟩ := F.exists_decode_eq_some_of_isElem he1
    refine ⟨fun hC0 => hCne (hC0 ▸ rfl), pk₀, pk₁, fun h => h0ne (h0 ▸ h ▸ rfl),
      fun h => h1ne (h1 ▸ h ▸ rfl), h0.symm, h1.symm, ?_⟩
    rw [← h0, ← h1, F.add_encode] at hadd
    exact F.encode_injective d hadd
  · rintro ⟨hC, pk₀, pk₁, hpk0, hpk1, h0, h1, hsum⟩
    simp [bmOTValidQuery, h0, h1, F.add_encode, hsum, (F.encode_injective d).ne hC,
      (F.encode_injective d).ne hpk0, (F.encode_injective d).ne hpk1]

/-- Every receiver query accepted by `bmOTReceiverMsgOf` passes `bmOTValidQuery`. -/
theorem bmOTValidQuery_bmOTReceiverMsgOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {cWord : List Bool} {σ : Bool} {b : ℕ} {msg : BMOTReceiverMsg}
    (hmsg : bmOTReceiverMsgOf F d cWord σ b = some msg) :
    bmOTValidQuery F d cWord msg = true := by
  by_cases hcond : F.isElem (d, cWord) && (cWord != F.encode d 0) &&
      decide (0 < b) && decide (b < F.order d)
  · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨his, hCne⟩, hb0⟩, hblt⟩ := hcond
    obtain ⟨C, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    have hC : C ≠ 0 := fun h => hCne (h ▸ rfl)
    by_cases hcoll : F.encodeElGamalPublicKey (d, b) = F.encode d C
    · have hnone := bmOTReceiverMsgOf_eq_none_of_invalid F d (F.encode d C) σ b
        (Or.inr (Or.inr (Or.inr (Or.inr hcoll))))
      rw [hnone] at hmsg
      cases hmsg
    · have hne : (b : ZMod (F.order d)) • F.generator d ≠ C := fun h =>
        hcoll (by simp [F.encodeElGamalPublicKey_eq_encode, h])
      have hne0 : (b : ZMod (F.order d)) • F.generator d ≠ 0 := fun h => by
        rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h
        exact Nat.not_dvd_of_pos_of_lt hb0 hblt
          ((ZMod.natCast_eq_zero_iff b (F.order d)).mp (F.smul_generator_injective d h))
      have hsub0 : C - (b : ZMod (F.order d)) • F.generator d ≠ 0 := sub_ne_zero.mpr hne.symm
      have hsome := bmOTReceiverMsgOf_encode F d hC σ hb0 hblt hne
      rw [hsome, Option.some.injEq] at hmsg
      subst hmsg
      rw [bmOTValidQuery_eq_true_iff]
      refine ⟨hC, _, _, ?_, ?_, rfl, rfl,
        ddhOTReceiverMsg_add (F.generator d) σ (b : ZMod (F.order d)) C⟩
      · cases σ
        · exact hne0
        · exact hsub0
      · cases σ
        · exact hsub0
        · exact hne0
  · simp only [bmOTReceiverMsgOf, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq] at hmsg

/-- Canonical characterization of `bmOTValidResp`: `resp.accepted` holds, both ephemerals encode
non-identity group elements, and both bodies encode group elements. -/
theorem bmOTValidResp_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (resp : BMOTSenderResp) :
    bmOTValidResp F d resp = true ↔
      resp.accepted = true ∧
        ∃ e₀ e₁ y₀ y₁ : F.Carrier d, e₀ ≠ 0 ∧ e₁ ≠ 0 ∧
          resp.ephemeral₀ = F.encode d e₀ ∧ resp.ephemeral₁ = F.encode d e₁ ∧
          resp.body₀ = F.encode d y₀ ∧ resp.body₁ = F.encode d y₁ := by
  constructor
  · intro h
    simp only [bmOTValidResp, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨hacc, he0⟩, h0ne⟩, he1⟩, h1ne⟩, hb0⟩, hb1⟩ := h
    obtain ⟨e₀, _, he0'⟩ := F.exists_decode_eq_some_of_isElem he0
    obtain ⟨e₁, _, he1'⟩ := F.exists_decode_eq_some_of_isElem he1
    obtain ⟨y₀, _, hy0'⟩ := F.exists_decode_eq_some_of_isElem hb0
    obtain ⟨y₁, _, hy1'⟩ := F.exists_decode_eq_some_of_isElem hb1
    exact ⟨hacc, e₀, e₁, y₀, y₁, fun h0 => h0ne (he0' ▸ h0 ▸ rfl),
      fun h1 => h1ne (he1' ▸ h1 ▸ rfl), he0'.symm, he1'.symm, hy0'.symm, hy1'.symm⟩
  · rintro ⟨hacc, e₀, e₁, y₀, y₁, he0, he1, hpe0, hpe1, hpb0, hpb1⟩
    simp [bmOTValidResp, hacc, hpe0, hpe1, hpb0, hpb1,
      (F.encode_injective d).ne he0, (F.encode_injective d).ne he1]

/-- `bmOTReceiverDecrypt` returns `none` whenever `bmOTValidResp` fails or the secret exponent is
not in `{1, ..., F.order d - 1}`, independently of the choice bit `σ`. -/
theorem bmOTReceiverDecrypt_eq_none_of_invalid (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (σ : Bool) (b : ℕ) (resp : BMOTSenderResp)
    (hbad : bmOTValidResp F d resp = false ∨ b = 0 ∨ F.order d ≤ b) :
    bmOTReceiverDecrypt F d σ b resp = none := by
  rcases hbad with h | h | h
  · simp [bmOTReceiverDecrypt, h]
  · simp [bmOTReceiverDecrypt, h]
  · simp [bmOTReceiverDecrypt, Nat.not_lt.mpr h]

/-- Every `some (msg, b)` in `(ProbComp.eval (bmOTReceiverQuery F n d cWord σ)).support` validates
`cWord`, has `2 < F.order d`, satisfies `1 ≤ b < F.order d`, comes from `bmOTReceiverMsgOf`, and
passes `bmOTValidQuery`. -/
theorem of_mem_support_bmOTReceiverQuery (F : DecodablePrimeOrderGroupFamily) {n : ℕ} {d : F.Desc}
    {cWord : List Bool} {σ : Bool} {msg : BMOTReceiverMsg} {b : ℕ}
    (hq : some (msg, b) ∈ (ProbComp.eval (bmOTReceiverQuery F n d cWord σ)).support) :
    F.isElem (d, cWord) = true ∧ cWord ≠ F.encode d 0 ∧ 2 < F.order d ∧
      1 ≤ b ∧ b < F.order d ∧ bmOTReceiverMsgOf F d cWord σ b = some msg ∧
      bmOTValidQuery F d cWord msg = true := by
  by_cases hcond : F.isElem (d, cWord) && (cWord != F.encode d 0) && decide (2 < F.order d)
  · supp_cases hq [bmOTReceiverQuery, hcond] with ⟨bRaw, hbRaw, hsome⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨his, hCne⟩, hq2⟩ := hcond
    obtain ⟨C, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
    obtain ⟨c, rfl⟩ := F.smul_generator_surjective d C
    obtain ⟨hb1, hblt⟩ := F.mem_support_sampleNonzeroExp n d hbRaw
    obtain ⟨hs1, hslt, _, _, _⟩ := bmOTReceiverScalar_spec F.toPrimeOrderGroupFamily d hq2 c σ
      hb1 hblt
    cases hopt : bmOTReceiverMsgOf F d (F.encode d (c • F.generator d)) σ
        (bmOTReceiverScalar F.toPrimeOrderGroupFamily d
          (F.encode d (c • F.generator d)) σ bRaw) with
    | none => simp [hopt] at hsome
    | some m =>
      simp only [hopt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact ⟨his, hCne, hq2, hs1, hslt, hopt, bmOTValidQuery_bmOTReceiverMsgOf F d hopt⟩
  · simp only [bmOTReceiverQuery, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hq

/-- On an odd prime-order group (`2 < F.order d`) and non-identity CRS `C = c • g` (`c ≠ 0`),
`bmOTReceiverQuery` maps `F.sampleNonzeroExp n d` through `bmOTReceiverScalar` and `bmOTSafeExp`
into `some (ddhOTReceiverMsg ..., b)`. -/
theorem bmOTReceiverQuery_eq_map_sampleNonzeroExp (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (hq2 : 2 < F.order d) {c : ZMod (F.order d)} (hc : c ≠ 0) (σ : Bool) :
    ProbComp.eval (bmOTReceiverQuery F n d (F.encode d (c • F.generator d)) σ) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).map fun bRaw : ℕ =>
        let b := bmOTReceiverScalar F.toPrimeOrderGroupFamily d
          (F.encode d (c • F.generator d)) σ bRaw
        let pair := ddhOTReceiverMsg (F.generator d) σ
          (bmOTSafeExp c σ (bRaw : ZMod (F.order d))) (c • F.generator d)
        some (⟨F.encode d pair.1, F.encode d pair.2⟩, b) := by
  have hC : c • F.generator d ≠ 0 := fun h =>
    hc (F.smul_generator_injective d (h.trans (zero_smul _ _).symm))
  have hcond : (F.isElem (d, F.encode d (c • F.generator d)) &&
      (F.encode d (c • F.generator d) != F.encode d 0) && decide (2 < F.order d)) = true := by
    simp [F.isElem_encode, (F.encode_injective d).ne hC, hq2]
  simp only [bmOTReceiverQuery, hcond, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun bRaw hbRaw => ?_
  obtain ⟨hb1, hblt⟩ := F.mem_support_sampleNonzeroExp n d hbRaw
  have hcast := (bmOTReceiverScalar_spec F.toPrimeOrderGroupFamily d hq2 c σ hb1 hblt).2.2.1
  rw [bmOTReceiverMsgOf_bmOTReceiverScalar F d hq2 hc σ hb1 hblt, hcast]
  rfl

/-- Every accepted response in `(ProbComp.eval (bmOTSenderRespond ...)).support` satisfies
`bmOTValidResp F d resp = true` (canonical non-identity ephemerals and canonical bodies) and masks
both messages strictly (`resp.body₀ ≠ m₀Word` and `resp.body₁ ≠ m₁Word`). -/
theorem of_mem_support_bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) {n : ℕ} {d : F.Desc}
    {cWord m₀Word m₁Word : List Bool} {msg : BMOTReceiverMsg} {resp : BMOTSenderResp}
    (hs : resp ∈ (ProbComp.eval (bmOTSenderRespond F n d cWord m₀Word m₁Word msg)).support)
    (hacc : resp.accepted = true) :
    bmOTValidResp F d resp = true ∧ resp.body₀ ≠ m₀Word ∧ resp.body₁ ≠ m₁Word := by
  by_cases hcond : bmOTValidQuery F d cWord msg && F.isElem (d, m₀Word) && F.isElem (d, m₁Word)
  · supp_cases hs [bmOTSenderRespond, hcond] with ⟨r₀, hr₀, r₁, hr₁, rfl⟩
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨hv, hm0⟩, hm1⟩ := hcond
    have hcElem : F.isElem (d, cWord) = true := by
      simp only [bmOTValidQuery, Bool.and_eq_true] at hv
      exact hv.1.1.1.1.1.1
    obtain ⟨C, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hcElem
    obtain ⟨_, pk₀, pk₁, hpk0, hpk1, h0, h1, _⟩ := (bmOTValidQuery_eq_true_iff F d C msg).mp hv
    obtain ⟨m₀, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hm0
    obtain ⟨m₁, _, rfl⟩ := F.exists_decode_eq_some_of_isElem hm1
    have hr0Z := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr₀
    have hr1Z := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr₁
    have he0 : (r₀ : ZMod (F.order d)) • F.generator d ≠ 0 := fun h => by
      rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h
      exact hr0Z (F.smul_generator_injective d h)
    have he1 : (r₁ : ZMod (F.order d)) • F.generator d ≠ 0 := fun h => by
      rw [← zero_smul (ZMod (F.order d)) (F.generator d)] at h
      exact hr1Z (F.smul_generator_injective d h)
    have hsm0 : (r₀ : ZMod (F.order d)) • pk₀ ≠ 0 := smul_ne_zero hr0Z hpk0
    have hsm1 : (r₁ : ZMod (F.order d)) • pk₁ ≠ 0 := smul_ne_zero hr1Z hpk1
    refine ⟨?_, ?_, ?_⟩
    · rw [bmOTValidResp_eq_true_iff]
      exact ⟨rfl, _, _, (F.elGamalEncrypt d pk₀ m₀ r₀).2, (F.elGamalEncrypt d pk₁ m₁ r₁).2,
        he0, he1, F.encodeElGamalPublicKey_eq_encode d r₀,
        F.encodeElGamalPublicKey_eq_encode d r₁, by simp [h0, F.encodeElGamalEncrypt_encode],
        by simp [h1, F.encodeElGamalEncrypt_encode]⟩
    · simp only [h0, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
        ElGamal.encrypt, ne_eq, (F.encode_injective d).eq_iff, add_eq_right]
      exact hsm0
    · simp only [h1, F.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
        ElGamal.encrypt, ne_eq, (F.encode_injective d).eq_iff, add_eq_right]
      exact hsm1
  · simp only [bmOTSenderRespond, Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
    subst hs
    simp at hacc

/-- **Protocol correctness**: for every group element CRS `C`, messages `m₀, m₁`, and choice bit
`σ`, every honest execution of `bmOTReceiverQuery`, `bmOTSenderRespond`, and `bmOTReceiverDecrypt`
succeeds (`resp.accepted = true`) and outputs `some (F.encode d (if σ then m₁ else m₀))`. -/
theorem bmOT_correct (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (C m₀ m₁ : F.Carrier d) (σ : Bool) {msg : BMOTReceiverMsg} {b : ℕ} {resp : BMOTSenderResp}
    (hq : some (msg, b) ∈
      (ProbComp.eval (bmOTReceiverQuery F n d (F.encode d C) σ)).support)
    (hs : resp ∈ (ProbComp.eval (bmOTSenderRespond F n d (F.encode d C)
      (F.encode d m₀) (F.encode d m₁) msg)).support) :
    resp.accepted = true ∧
      bmOTReceiverDecrypt F d σ b resp = some (F.encode d (if σ then m₁ else m₀)) := by
  obtain ⟨_, hCne, _, hb1, hblt, hmsgOf, hvalid⟩ := of_mem_support_bmOTReceiverQuery F hq
  have hC : C ≠ 0 := fun h => hCne (h ▸ rfl)
  have hb0 : 0 < b := hb1
  have hne : (b : ZMod (F.order d)) • F.generator d ≠ C := fun h => by
    have hnone := bmOTReceiverMsgOf_eq_none_of_invalid F d (F.encode d C) σ b
      (Or.inr (Or.inr (Or.inr (Or.inr (by simp [F.encodeElGamalPublicKey_eq_encode, h])))))
    rw [hnone] at hmsgOf
    cases hmsgOf
  have hmsgEq : msg =
      ⟨F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).1,
        F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).2⟩ :=
    Option.some.inj (hmsgOf.symm.trans (bmOTReceiverMsgOf_encode F d hC σ hb0 hblt hne))
  have hcond : (bmOTValidQuery F d (F.encode d C) msg &&
      F.isElem (d, F.encode d m₀) && F.isElem (d, F.encode d m₁)) = true := by
    simp [hvalid, F.isElem_encode]
  have hs' := hs
  supp_cases hs [bmOTSenderRespond, hcond] with ⟨r₀, _, r₁, _, rfl⟩
  have hvresp : bmOTValidResp F d _ = true := (of_mem_support_bmOTSenderRespond F hs' rfl).1
  refine ⟨rfl, ?_⟩
  rw [bmOTReceiverDecrypt, hvresp]
  simp only [hb0, hblt, decide_true, Bool.and_self, ↓reduceIte, hmsgEq]
  cases σ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ddhOTReceiverMsg,
      F.encodeElGamalPublicKey_eq_encode, F.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.decodeElGamal_encode,
      PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  · congr 2
    rw [smul_comm]
    abel
  · congr 2
    rw [smul_comm]
    abel

/-- **End-to-end exact completeness**: on every odd prime-order group (`2 < F.order d`), running
`bmOTSetup`, `bmOTReceiverQuery`, `bmOTSenderRespond`, and `bmOTReceiverDecrypt` sequentially
recovers `some (F.encode d (if σ then m₁ else m₀))` with exact probability `1`. -/
theorem bmOT_complete (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (hq2 : 2 < F.order d) (m₀ m₁ : F.Carrier d) (σ : Bool) :
    ProbComp.eval (do
      let cWord ← bmOTSetup F.toPrimeOrderGroupFamily n d
      match ← bmOTReceiverQuery F n d cWord σ with
      | none => return none
      | some (msg, b) =>
        let resp ← bmOTSenderRespond F n d cWord (F.encode d m₀) (F.encode d m₁) msg
        return bmOTReceiverDecrypt F d σ b resp) =
      PMF.pure (some (F.encode d (if σ then m₁ else m₀))) := by
  rw [ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun cWord hcWord => ?_
  obtain ⟨c, _, _, rfl, hCne⟩ := of_mem_support_bmOTSetup F.toPrimeOrderGroupFamily hcWord
  have hC : (c : ZMod (F.order d)) • F.generator d ≠ 0 := fun h => hCne (by simp [h])
  set cWord := F.encode d ((c : ZMod (F.order d)) • F.generator d)
  rw [ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun qOpt hqOpt => ?_
  cases qOpt with
  | none =>
    have hcond : (F.isElem (d, cWord) && (cWord != F.encode d 0) && decide (2 < F.order d)) =
        true := by
      simp [cWord, F.isElem_encode, hCne, hq2]
    supp_cases hqOpt [bmOTReceiverQuery, hcond] with ⟨bRaw, hbRaw, hnone⟩
    obtain ⟨hb1, hblt⟩ := F.mem_support_sampleNonzeroExp n d hbRaw
    obtain ⟨hs1, hslt, _, _, hsnec⟩ := bmOTReceiverScalar_spec F.toPrimeOrderGroupFamily d hq2 c σ
      hb1 hblt
    have hneG : (bmOTReceiverScalar F.toPrimeOrderGroupFamily d cWord σ bRaw :
        ZMod (F.order d)) • F.generator d ≠ (c : ZMod (F.order d)) • F.generator d :=
      fun h => hsnec (F.smul_generator_injective d h)
    rw [bmOTReceiverMsgOf_encode F d hC σ hs1 hslt hneG] at hnone
    cases hnone
  | some p =>
    rcases p with ⟨msg, b⟩
    dsimp only
    rw [ProbComp.eval_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun resp hresp => ?_
    rw [ProbComp.eval_pure, (bmOT_correct F n d _ m₀ m₁ σ hqOpt hresp).2]

end Cslib.Crypto.BellareMicaliOT
