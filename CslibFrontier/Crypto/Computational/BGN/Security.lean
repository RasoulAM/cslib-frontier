/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.BGN.SubgroupDecision
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Boneh–Goh–Nissim encryption on binary words and IND-CPA privacy step

This module defines the word-level Boneh–Goh–Nissim (BGN) public-key encryption scheme over a
composite-order pairing group family `F : Cslib.Crypto.BGN.GroupFamily`, proves strict-PPT and
polynomial-time certificates, establishes support-level correctness and homomorphic evaluation on
words, and proves an IND-CPA privacy step (`Encryption.INDCPAOf`) by a direct uniform strict-PPT
reduction to `Cslib.Crypto.BGN.SubgroupDecisionHard` (Part of #5293; completing BGN requires an
efficient composite-order group generator with at least `n`-bit prime factors `q₁, q₂`,
plaintext-bounded decryption parameterized by a polynomially bounded message bound `T < q₂`
rather than exhaustive search over all of `Fin q₂`, and full 2-DNF circuit evaluation).

## Scope and validation

* `keyGen` draws `a' ← ProbComp.sampleModNat (n + (encNat kd.q₁).length) (kd.q₁ - 1)` and sets
  `a = a' + 1 ∈ {1, ..., kd.q₁ - 1}`, guaranteeing that the blinding element `h = (a * q₂) • g`
  is always non-identity in `F.G.Carrier kd.pub` (`hWord ≠ F.G.encode kd.pub 0`).
* `isValidPK` validates canonical `encPK` framing, source-group membership `F.isElemG`, and
  non-identity `pkH pk ≠ F.G.encode (pkDesc F pk) 0`. `isValidSK` validates canonical
  `encKeyDesc` framing, coprime factors `1 < q₁` and `1 < q₂`, and `q₁ * q₂ = F.G.order d`.
* Invalid keys or non-subgroup ciphertexts fail closed: `encrypt` returns `pure []`,
  `addCiphertexts` returns `none`, `mulCiphertexts` returns `pure none`, and `decrypt` /
  `decryptT` return `none`.

## Main definitions

* `Cslib.Crypto.BGN.encPK`, `Cslib.Crypto.BGN.pkDesc`, `Cslib.Crypto.BGN.pkH`: public-key word
  layout `(pub, encode pub h)` and projections.
* `Cslib.Crypto.BGN.isValidPK`, `Cslib.Crypto.BGN.isValidSK`: canonical public-key and
  secret-key validation predicates.
* `Cslib.Crypto.BGN.encAddCiphertextsInput`, `Cslib.Crypto.BGN.encMulCiphertextsInput`: framed input
  encodings for homomorphic addition and multiplication.
* `Cslib.Crypto.BGN.keyGen`, `Cslib.Crypto.BGN.encrypt`, `Cslib.Crypto.BGN.decrypt`: word-level
  BGN key generation, encryption, and exhaustive-search decryption.
* `Cslib.Crypto.BGN.addCiphertexts`, `Cslib.Crypto.BGN.mulCiphertexts`,
  `Cslib.Crypto.BGN.decryptT`: validated homomorphic addition in the source group, re-randomized
  pairing multiplication, and target decryption.
* `Cslib.Crypto.BGN.sdDistinguisher`: explicit uniform strict-PPT reduction from IND-CPA
  distinguishing to Subgroup Decision.

## Main results

* `Cslib.Crypto.BGN.isValidPK_encPK`, `Cslib.Crypto.BGN.isValidSK_encKeyDesc`,
  `Cslib.Crypto.BGN.mem_support_keyGen`, `Cslib.Crypto.BGN.decrypt_eq_none_of_invalid`,
  `Cslib.Crypto.BGN.decryptT_eq_none_of_invalid`: key-validation, nonzero-blinding support, and
  fail-closed rejection characterizations.
* `Cslib.Crypto.BGN.isPPTOn_keyGen`, `Cslib.Crypto.BGN.isPPTOn_encrypt`,
  `Cslib.Crypto.BGN.isPPTOn_mulCiphertexts`, `Cslib.Crypto.BGN.isPPT_sdDistinguisher`: strict-PPT
  certificates for key generation, encryption, homomorphic multiplication, and the reduction.
* `Cslib.Crypto.BGN.computableInPolyTime_addCiphertexts`: polynomial-time certificate for
  homomorphic addition.
* `Cslib.Crypto.BGN.decrypt_encrypt`, `Cslib.Crypto.BGN.decrypt_addCiphertexts`,
  `Cslib.Crypto.BGN.decryptT_mulCiphertexts`: word-level decryption correctness and additive and
  single-multiplication homomorphisms.
* `Cslib.Crypto.BGN.advantage_game_le`, `Cslib.Crypto.BGN.SubgroupDecisionHard.indcpaOf`:
  quantitative advantage bound and IND-CPA privacy step under `SubgroupDecisionHard` when both
  prime factors eventually have at least `n` bits.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Crypto.Encryption

/-! ### Word-level encodings, public-key projections, and validation -/

/-- Encoding of a BGN public key `(pub, hWord)`: framed public group parameters followed by the
encoded blinding element `hWord`. -/
abbrev encPK (F : GroupFamily) : (F.G.Desc × List Bool) ↪ List Bool :=
  encProd F.G.encDesc encBits

/-- Input `(pk, ct₁, ct₂)` for `addCiphertexts`: three binary bit words, with `pk` and `ct₁` framed
inside the nested product. -/
abbrev encAddCiphertextsInput : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Input `(1ⁿ, pk, ct₁, ct₂)` for `mulCiphertexts`: unary security parameter `n`, followed by
public key `pk` and ciphertexts `ct₁`, `ct₂` as binary bit words, with `1ⁿ`, `pk`, and `ct₁` framed.
-/
abbrev encMulCiphertextsInput : (ℕ × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBits))

/-- Public group parameters `d` extracted from a BGN public-key word `pk`. -/
@[expose] def pkDesc (F : GroupFamily) (pk : List Bool) : F.G.Desc :=
  F.decodeDesc (undelimit pk)

/-- Encoded blinding element `h` extracted from a BGN public-key word `pk`. -/
@[expose] def pkH (pk : List Bool) : List Bool :=
  dropDelimited pk

/-- Extracting the public group parameters from an encoded public key recovers `d`. -/
theorem pkDesc_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkDesc F (encPK F (d, hWord)) = d := by
  simp only [pkDesc, encPK, encProd_apply, undelimit_delimit_append, F.decodeDesc_enc]

/-- Extracting the blinding element from an encoded public key recovers `hWord`. -/
theorem pkH_encPK (F : GroupFamily) (d : F.G.Desc) (hWord : List Bool) :
    pkH (encPK F (d, hWord)) = hWord := by
  simp only [pkH, encPK, encProd_apply, dropDelimited_delimit_append, encBits_apply]

/-- Extracting `pkDesc` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkDesc (F : GroupFamily) {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkDesc F (pk a)) enc F.G.encDesc :=
  F.computableInPolyTime_decodeDesc.comp (ComputableInPolyTime.undelimit.comp hpk)

/-- Extracting `pkH` from a public-key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pkH {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => pkH (pk a)) enc encBits :=
  ComputableInPolyTime.dropDelimited.comp hpk

/-- Canonical public-key validation for BGN: `pk` must be canonically framed as
`encPK F (d, hWord)` with `hWord` a canonical non-identity element of `F.G.Carrier d`. -/
@[expose] def isValidPK (F : GroupFamily) (pk : List Bool) : Bool :=
  let d := pkDesc F pk
  let hWord := pkH pk
  (encPK F (d, hWord) == pk) && F.isElemG (d, hWord) && (hWord != F.G.encode d 0)

/-- An encoded public key `(d, F.G.encode d h)` passes `isValidPK` iff `h ≠ 0`. -/
theorem isValidPK_encPK (F : GroupFamily) (d : F.G.Desc) (h : F.G.Carrier d) :
    isValidPK F (encPK F (d, F.G.encode d h)) = decide (h ≠ 0) := by
  have hz : F.G.encode (pkDesc F (encPK F (d, F.G.encode d h))) 0 = F.G.encode d 0 := by
    rw [pkDesc_encPK]
  unfold isValidPK
  dsimp only
  rw [hz, pkDesc_encPK, pkH_encPK, beq_self_eq_true, F.isElemG_encode, Bool.true_and, Bool.true_and]
  by_cases hh : h = 0
  · simp [hh]
  · rw [bne_iff_ne.mpr ((F.G.encode_injective d).ne hh), decide_eq_true hh]

/-- Canonical secret-key validation for BGN: `sk` must be canonically framed as
`encProd F.G.encDesc (encProd encNat encNat) (d, q₁, q₂)` with coprime factors `1 < q₁` and
`1 < q₂` multiplying to `F.G.order d`. -/
@[expose] def isValidSK (F : GroupFamily) (sk : List Bool) : Bool :=
  let (d, q₁, q₂) := decodeKeyTriple F sk
  (encProd F.G.encDesc (encProd encNat encNat) (d, q₁, q₂) == sk) &&
    decide (1 < q₁) && decide (1 < q₂) && decide (Nat.Coprime q₁ q₂) &&
    decide (q₁ * q₂ = F.G.order d)

/-- Every encoded key descriptor `encKeyDesc F kd` passes `isValidSK`. -/
theorem isValidSK_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) :
    isValidSK F (encKeyDesc F kd) = true := by
  have hcop : Nat.Coprime kd.q₁ kd.q₂ :=
    (Nat.coprime_primes kd.prime_q₁ kd.prime_q₂).mpr kd.q₁_ne_q₂
  unfold isValidSK
  rw [decodeKeyTriple_encKeyDesc]
  simp only [encKeyDesc, Function.Embedding.coeFn_mk, beq_self_eq_true, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨kd.prime_q₁.one_lt, kd.prime_q₂.one_lt⟩, hcop⟩, kd.mul_eq⟩

/-- Validating a BGN public key word is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValidPK (F : GroupFamily) {α : Type}
    {enc : α ↪ List Bool} {pk : α → List Bool} (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a => isValidPK F (pk a)) enc encBool := by
  have henc : ComputableInPolyTime (encPK F) (encProd F.G.encDesc encBits) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [isValidPK]

private theorem encode_generator_pkDesc_encPK (F : GroupFamily) (d : F.G.Desc)
    (hWord : List Bool) :
    F.G.encode (pkDesc F (encPK F (d, hWord)))
        (F.G.generator (pkDesc F (encPK F (d, hWord)))) =
      F.G.encode d (F.G.generator d) := by
  rw [pkDesc_encPK]

/-! ### Word-level BGN scheme -/

/-- Word-level BGN key generation over a descriptor generator `gen`: draw `kd ← gen n`, sample
`a' ← sampleModNat (n + |q₁|) (q₁ - 1)`, set `a = a' + 1 ∈ {1, ..., q₁ - 1}`, compute
`h = (a * q₂) • g`, and output `(encPK (pub, h), encKeyDesc kd)`. -/
@[expose] noncomputable def keyGen (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let kd ← gen n
  let a' ← ProbComp.sampleModNat (n + (encNat kd.q₁).length) (kd.q₁ - 1)
  let a := a' + 1
  let hWord := F.G.smul (kd.pub, a * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))
  return (encPK F (kd.pub, hWord), encKeyDesc F kd)

/-- Word-level BGN encryption of `m` under public key `pk`: validate `isValidPK F pk`, then draw
`r ← sampleModNat (n + |order|) order` and output `m • g + r • h`, failing closed to `pure []`
on invalid public keys. -/
@[expose] noncomputable def encrypt (F : GroupFamily) (n : ℕ) (pk : List Bool) (m : ℕ) :
    ProbComp (List Bool) :=
  if isValidPK F pk then do
    let d := pkDesc F pk
    let hWord := pkH pk
    let order := F.G.order d
    let r ← ProbComp.sampleModNat (n + (encNat order).length) order
    return F.G.add (d, F.G.smul (d, m, F.G.encode d (F.G.generator d)), F.G.smul (d, r, hWord))
  else pure []

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over `F.G`. -/
private def dlogWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.G.smul (d, q₁, ct)
  let q₁Base := F.G.smul (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.G.smul (d, m.val, q₁Base))

/-- Word-level exhaustive discrete logarithm in the `q₂`-order base `q₁ • base` over
`F.CarrierT`. -/
private def dlogTWord (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ) (base ct : List Bool) :
    Option (Fin q₂) :=
  let lhs := F.smulT (d, q₁, ct)
  let q₁Base := F.smulT (d, q₁, base)
  (List.finRange q₂).find? fun m => decide (lhs = F.smulT (d, m.val, q₁Base))

/-- Word-level BGN decryption of source ciphertext `ct` under encoded secret key `sk`, failing
closed to `none` on invalid `sk` framing/factors or non-subgroup `ct`. -/
def decrypt (F : GroupFamily) (sk ct : List Bool) : Option ℕ :=
  if isValidSK F sk then
    let (d, q₁, q₂) := decodeKeyTriple F sk
    if F.isElemG (d, ct) then
      (dlogWord F d q₁ q₂ (F.G.encode d (F.G.generator d)) ct).map Fin.val
    else none
  else none

/-- Word-level BGN decryption of target ciphertext `ctT` under encoded secret key `sk`, failing
closed to `none` on invalid `sk` framing/factors or non-subgroup `ctT`. -/
def decryptT (F : GroupFamily) (sk ctT : List Bool) : Option ℕ :=
  if isValidSK F sk then
    let (d, q₁, q₂) := decodeKeyTriple F sk
    if F.isElemGT (d, ctT) then
      (dlogTWord F d q₁ q₂ (F.encodeT d (F.generatorT d)) ctT).map Fin.val
    else none
  else none

/-- Word-level validated homomorphic addition of two source ciphertexts under `pk`, failing closed
to `none` on invalid `pk` or non-subgroup ciphertexts. -/
@[expose] def addCiphertexts (F : GroupFamily) (pk ct₁ ct₂ : List Bool) : Option (List Bool) :=
  let d := pkDesc F pk
  if isValidPK F pk && F.isElemG (d, ct₁) && F.isElemG (d, ct₂) then
    some (F.G.add (d, ct₁, ct₂))
  else none

/-- Word-level validated homomorphic multiplication of two source ciphertexts under `pk`,
re-randomized by a fresh `r • hT` in the target group and failing closed to `pure none` on invalid
`pk` or non-subgroup ciphertexts. -/
@[expose] noncomputable def mulCiphertexts (F : GroupFamily) (n : ℕ) (pk ct₁ ct₂ : List Bool) :
    ProbComp (Option (List Bool)) :=
  let d := pkDesc F pk
  if isValidPK F pk && F.isElemG (d, ct₁) && F.isElemG (d, ct₂) then do
    let hWord := pkH pk
    let order := F.G.order d
    let r ← ProbComp.sampleModNat (n + (encNat order).length) order
    let hT := F.pairEncoded (d, F.G.encode d (F.G.generator d), hWord)
    return some (F.addT (d, F.pairEncoded (d, ct₁, ct₂), F.smulT (d, r, hT)))
  else pure none

/-! ### Efficiency certificates -/

attribute [local fun_prop] isPPTOn_sampleModNat

/-- `keyGen F gen` is uniformly strict PPT whenever `gen` is uniformly strict PPT. -/
theorem isPPTOn_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hgen : IsPPTOn encUnary (encKeyDesc F) gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen F gen) := by
  realize_ppt [keyGen, encPK]

/-- `encrypt F` is uniformly strict PPT. -/
theorem isPPTOn_encrypt (F : GroupFamily) :
    IsPPTOn (encKeyedInput encNat) encBits (fun ⟨n, pk, m⟩ => encrypt F n pk m) := by
  realize_ppt [encrypt]

/-- `addCiphertexts F` is computable in polynomial time. -/
theorem computableInPolyTime_addCiphertexts (F : GroupFamily) :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => addCiphertexts F pk ct₁ ct₂)
      encAddCiphertextsInput (encSilentOption encBits) := by
  realize_ppt [addCiphertexts]

/-- `mulCiphertexts F` is uniformly strict PPT. -/
theorem isPPTOn_mulCiphertexts (F : GroupFamily) :
    IsPPTOn encMulCiphertextsInput (encSilentOption encBits)
      (fun ⟨n, pk, ct₁, ct₂⟩ => mulCiphertexts F n pk ct₁ ct₂) := by
  realize_ppt [mulCiphertexts]

/-! ### Correctness, validation, and homomorphisms -/

/-- `decrypt` fails closed to `none` whenever `sk` fails `isValidSK` or `ct` fails `F.isElemG`. -/
theorem decrypt_eq_none_of_invalid {F : GroupFamily} {sk ct : List Bool}
    (h : isValidSK F sk = false ∨ F.isElemG ((decodeKeyTriple F sk).1, ct) = false) :
    decrypt F sk ct = none := by
  rcases h with hsk | hct
  · simp [decrypt, hsk]
  · simp only [decrypt]
    split_ifs <;> simp_all

/-- `decryptT` fails closed to `none` whenever `sk` fails `isValidSK` or `ctT` fails
`F.isElemGT`. -/
theorem decryptT_eq_none_of_invalid {F : GroupFamily} {sk ctT : List Bool}
    (h : isValidSK F sk = false ∨ F.isElemGT ((decodeKeyTriple F sk).1, ctT) = false) :
    decryptT F sk ctT = none := by
  rcases h with hsk | hct
  · simp [decryptT, hsk]
  · simp only [decryptT]
    split_ifs <;> simp_all

/-- Every key pair in the support of `keyGen F gen n` comes from a supported descriptor `kd` and
an exponent `a` whose blinding element `(kd.toParams a).h` is strictly non-identity. -/
theorem mem_support_keyGen {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support) :
    ∃ kd ∈ (ProbComp.eval (gen n)).support, ∃ a : ZMod (F.G.order kd.pub),
      (kd.toParams a).h ≠ 0 ∧
        keys = (encPK F (kd.pub, F.G.encode kd.pub (kd.toParams a).h), encKeyDesc F kd) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨kd, hkd, a', ha', rfl⟩ := hkeys
  have hlt : a' < kd.q₁ - 1 :=
    ProbComp.lt_of_mem_support_sampleModNat (Nat.sub_pos_of_lt kd.prime_q₁.one_lt) ha'
  refine ⟨kd, hkd, ((a' + 1 : ℕ) : ZMod (F.G.order kd.pub)), ?_, ?_⟩
  · intro hh0
    have hzero : (((a' + 1) * kd.q₂ : ℕ) : ZMod (F.G.order kd.pub)) = 0 := by
      have hh0' : (((a' + 1 : ℕ) : ZMod (F.G.order kd.pub)) * (kd.q₂ : ZMod (F.G.order kd.pub))) •
          F.G.generator kd.pub = (0 : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub := by
        simpa only [KeyDesc.toParams, Params.h, zero_smul] using hh0
      simpa only [Nat.cast_mul] using F.G.smul_generator_injective kd.pub hh0'
    have hdvd : kd.q₁ * kd.q₂ ∣ (a' + 1) * kd.q₂ :=
      kd.mul_eq ▸ (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hq₁ : kd.q₁ ∣ a' + 1 := (Nat.mul_dvd_mul_iff_right kd.prime_q₂.pos).mp hdvd
    exact absurd (Nat.le_of_dvd (Nat.succ_pos a') hq₁) (by omega)
  · simp only [F.G.smul_encode, Params.h, KeyDesc.toParams, Nat.cast_mul]

/-- Ciphertexts in the support of `encrypt F n (encPK F (d, F.G.encode d h)) m` for `h ≠ 0` are
encodings of `m • g + r • h`. -/
private theorem exists_of_mem_support_encrypt {F : GroupFamily} {n : ℕ} {d : F.G.Desc}
    {h : F.G.Carrier d} (hh : h ≠ 0) {m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt F n (encPK F (d, F.G.encode d h)) m)).support) :
    ∃ r : ZMod (F.G.order d),
      ct = F.G.encode d ((m : ZMod (F.G.order d)) • F.G.generator d + r • h) := by
  simp only [encrypt, isValidPK_encPK, decide_eq_true hh, ↓reduceIte, pkDesc_encPK, pkH_encPK,
    encode_generator_pkDesc_encPK, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, rfl⟩ := hct
  exact ⟨(r : ZMod (F.G.order d)), by simp only [F.G.smul_encode, F.G.add_encode]⟩

/-- `dlogWord` on encoded elements equals `BGN.dlog`. -/
private theorem dlogWord_encode (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.G.Carrier d) :
    dlogWord F d q₁ q₂ (F.G.encode d base) (F.G.encode d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogWord, dlog, F.G.smul_encode, (F.G.encode_injective d).eq_iff]

/-- `dlogTWord` on encoded target elements equals `BGN.dlog`. -/
private theorem dlogTWord_encodeT (F : GroupFamily) (d : F.G.Desc) (q₁ q₂ : ℕ)
    (base c : F.CarrierT d) :
    dlogTWord F d q₁ q₂ (F.encodeT d base) (F.encodeT d c) =
      dlog (n := F.G.order d) q₁ q₂ base c := by
  simp only [dlogTWord, dlog, F.smulT_encode, (F.encodeT_injective d).eq_iff]

private theorem decrypt_encKeyDesc_encode (F : GroupFamily) (kd : KeyDesc F)
    (c : F.G.Carrier kd.pub) :
    decrypt F (encKeyDesc F kd) (F.G.encode kd.pub c) =
      (dlog (n := F.G.order kd.pub) kd.q₁ kd.q₂ (F.G.generator kd.pub) c).map Fin.val := by
  unfold decrypt
  rw [isValidSK_encKeyDesc, ite_eq_left rfl, decodeKeyTriple_encKeyDesc]
  simp only [F.isElemG_encode, ↓reduceIte, dlogWord_encode]

private theorem decryptT_encKeyDesc_encodeT (F : GroupFamily) (kd : KeyDesc F)
    (c : F.CarrierT kd.pub) :
    decryptT F (encKeyDesc F kd) (F.encodeT kd.pub c) =
      (dlog (n := F.G.order kd.pub) kd.q₁ kd.q₂ (F.generatorT kd.pub) c).map Fin.val := by
  unfold decryptT
  rw [isValidSK_encKeyDesc, ite_eq_left rfl, decodeKeyTriple_encKeyDesc]
  simp only [F.isElemGT_encode, ↓reduceIte, dlogTWord_encodeT]

/-- **Correctness of word-level BGN encryption**: for every key pair in the support of `keyGen`,
every message `m`, and every ciphertext `ct` in the support of `encrypt F n keys.1 m`, decryption
returns `some (m % q₂)` (and `some m` when `m < q₂`). -/
theorem decrypt_encrypt {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m : ℕ} {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt F n keys.1 m)).support) :
    ∃ kd : KeyDesc F, keys.2 = encKeyDesc F kd ∧ decrypt F keys.2 ct = some (m % kd.q₂) := by
  obtain ⟨kd, _, a, hh, hk⟩ := mem_support_keyGen hkeys
  rw [hk] at hct ⊢
  obtain ⟨r, rfl⟩ := exists_of_mem_support_encrypt hh hct
  refine ⟨kd, rfl, ?_⟩
  rw [decrypt_encKeyDesc_encode]
  exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) m r

/-- **Additive homomorphism of word-level BGN encryption**: adding two valid ciphertexts of `m₁`
and `m₂` via `addCiphertexts` returns `some ctSum` decrypting to `(m₁ + m₂) % q₂`. -/
theorem decrypt_addCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support) :
    ∃ kd : KeyDesc F, ∃ ctSum : List Bool, keys.2 = encKeyDesc F kd ∧
      addCiphertexts F keys.1 ct₁ ct₂ = some ctSum ∧
      decrypt F keys.2 ctSum = some ((m₁ + m₂) % kd.q₂) := by
  obtain ⟨kd, _, a, hh, hk⟩ := mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hh hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hh hct₂
  refine ⟨kd, F.G.add (kd.pub, F.G.encode kd.pub
      ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h),
      F.G.encode kd.pub
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h)),
    rfl, ?_, ?_⟩
  · simp only [addCiphertexts, pkDesc_encPK, isValidPK_encPK, decide_eq_true hh, F.isElemG_encode,
      Bool.and_self, ↓reduceIte]
  · simp only [F.G.add_encode, decrypt_encKeyDesc_encode]
    have hsum : ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h) +
        ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) =
        (kd.toParams a).enc ((m₁ + m₂ : ℕ) : ZMod (F.G.order kd.pub)) (r₁ + r₂) := by
      rw [Nat.cast_add]
      exact (kd.toParams a).enc_add m₁ r₁ m₂ r₂
    rw [hsum]
    exact (kd.toParams a).decrypt_enc (F.G.smul_generator_injective kd.pub) (m₁ + m₂) (r₁ + r₂)

/-- **Multiplicative homomorphism of word-level BGN encryption**: every output in the support of
`mulCiphertexts F n keys.1 ct₁ ct₂` for valid encryptions of `m₁` and `m₂` is `some ctT`
decrypting via `decryptT` to `(m₁ * m₂) % q₂`. -/
theorem decryptT_mulCiphertexts {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen F gen n)).support)
    {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool} {ctProd : Option (List Bool)}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt F n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt F n keys.1 m₂)).support)
    (hprod : ctProd ∈ (ProbComp.eval (mulCiphertexts F n keys.1 ct₁ ct₂)).support) :
    ∃ kd : KeyDesc F, ∃ ctT : List Bool, keys.2 = encKeyDesc F kd ∧
      ctProd = some ctT ∧ decryptT F keys.2 ctT = some ((m₁ * m₂) % kd.q₂) := by
  obtain ⟨kd, _, a, hh, hk⟩ := mem_support_keyGen hkeys
  rw [hk] at hct₁ hct₂ hprod ⊢
  obtain ⟨r₁, rfl⟩ := exists_of_mem_support_encrypt hh hct₁
  obtain ⟨r₂, rfl⟩ := exists_of_mem_support_encrypt hh hct₂
  simp only [mulCiphertexts, pkDesc_encPK, pkH_encPK, isValidPK_encPK, decide_eq_true hh,
    F.isElemG_encode, Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hprod
  obtain ⟨r, _, rfl⟩ := hprod
  refine ⟨kd, _, rfl, rfl, ?_⟩
  simp only [encode_generator_pkDesc_encPK, F.pairEncoded_encode, F.smulT_encode, F.addT_encode,
    decryptT_encKeyDesc_encodeT]
  have hmul : F.pair kd.pub
      ((m₁ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₁ • (kd.toParams a).h)
      ((m₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub + r₂ • (kd.toParams a).h) +
      (r : ZMod (F.G.order kd.pub)) • F.pair kd.pub (F.G.generator kd.pub) (kd.toParams a).h =
      (kd.toParams a).mul ((kd.toParams a).enc m₁ r₁) ((kd.toParams a).enc m₂ r₂) r := rfl
  rw [hmul]
  have hgT : Function.Injective fun x : ZMod (F.G.order kd.pub) => x • (kd.toParams a).gT := by
    simpa only [Params.gT, KeyDesc.toParams, F.pair_generator] using
      F.smul_generatorT_injective kd.pub
  simpa only [Params.decryptT, Params.gT, KeyDesc.toParams, F.pair_generator] using
    (kd.toParams a).decryptT_mul_enc_enc hgT m₁ m₂ r₁ r₂ r

/-! ### Subgroup Decision reduction and IND-CPA security -/

/-- Direct uniform strict-PPT Subgroup Decision distinguisher constructed from an IND-CPA
adversary `adversary` and challenge bit `bit`. -/
@[expose] noncomputable def sdDistinguisher (F : GroupFamily)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) : SubgroupDecisionDistinguisher F :=
  fun n d x => do
    let pk := encPK F (d, F.G.encode d x)
    let choice ← adversary.choose n pk
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct ← encrypt F n pk m
    adversary.guess n choice.state ct

/-- `sdDistinguisher` is uniform strict PPT whenever `adversary` is uniform strict PPT over
`encNat`. -/
theorem isPPT_sdDistinguisher {F : GroupFamily}
    {adversary : Encryption.AdversaryOf ℕ} (hA : adversary.IsPPT encNat) (bit : Bool) :
    (sdDistinguisher F adversary bit).IsPPT := by
  have _ := hA.choose
  have _ := hA.guess
  have _ := isPPTOn_encrypt F
  cases bit <;>
    realize_ppt [SubgroupDecisionDistinguisher.IsPPT, sdDistinguisher, encPK]

/-- **Hop 1**: replacing `keyGen`'s nonzero exponent draw in `{1, ..., kd.q₁ - 1}` by the exact
uniform subgroup challenge of `sdSubgroupGame` changes the advantage by at most `3 / 2 ^ n`
(`1 / 2 ^ n` from modular sampling bias plus `1 / kd.q₁ ≤ 2 / 2 ^ n` from excluding `0`). -/
private theorem advantage_game_sdSubgroupGame_le (F : GroupFamily)
    (gen : ℕ → ProbComp (KeyDesc F)) (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size) :
    Game.advantage
      (ProbComp.eval (Encryption.game (keyGen F gen) (encrypt F) adversary bit n))
      (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
        (sdDistinguisher F adversary bit) n) ≤ 3 / 2 ^ n := by
  simp only [Encryption.game, Encryption.gameOn, ↓reduceIte, keyGen, sdSubgroupGame,
    Game.withSetup, sdSubgroupExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_of_support _ _ _ fun kd hkd => ?_
  let _ : Fact kd.q₁.Prime := ⟨kd.prime_q₁⟩
  have h2 : 2 ≤ kd.q₁ := kd.prime_q₁.two_le
  let _ : NeZero (kd.q₁ - 1) := ⟨by omega⟩
  let D (a : ZMod kd.q₁) : Game := ProbComp.eval (sdDistinguisher F adversary bit n kd.pub
    (a.val • ((kd.q₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub)))
  have heq :
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat kd.q₁).length) (kd.q₁ - 1))).bind
        (fun a' => (ProbComp.eval (adversary.choose n (encPK F (kd.pub,
          F.G.smul (kd.pub, (a' + 1) * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub)))))).bind
          fun choice => (ProbComp.eval (encrypt F n (encPK F (kd.pub,
            F.G.smul (kd.pub, (a' + 1) * kd.q₂, F.G.encode kd.pub (F.G.generator kd.pub))))
            (if bit then choice.msg₁ else choice.msg₀))).bind fun ct =>
          ProbComp.eval (adversary.guess n choice.state ct)) =
      (ProbComp.eval (sampleUnitZMod kd.q₁ (n + (encNat kd.q₁).length))).bind fun u => D u := by
    simp only [sampleUnitZMod, ProbComp.eval_map, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun a' ha' => ?_
    have hlt : a' < kd.q₁ - 1 := ProbComp.lt_of_mem_support_sampleModNat (by omega) ha'
    simp only [D, sdDistinguisher, Function.comp_apply, val_zmodPredEquivUnits,
      ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (show a' + 1 < kd.q₁ by omega),
      ProbComp.eval_bind, F.G.smul_encode,
      ← Nat.cast_smul_eq_nsmul (ZMod (F.G.order kd.pub)), smul_smul, Nat.cast_mul]
  have h1 : Game.advantage
      ((ProbComp.eval (sampleUnitZMod kd.q₁ (n + (encNat kd.q₁).length))).bind fun u => D u)
      ((PMF.uniformOfFintype (ZMod kd.q₁)ˣ).bind fun u => D u) ≤ 1 / 2 ^ n := by
    have hsz : kd.q₁ - 1 ≤ 2 ^ (encNat kd.q₁).length := (Nat.sub_le _ _).trans <| by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self kd.q₁).le
    refine (Game.advantage_bind_le_of_closeTo
      (closeTo_uniform_sampleUnitZMod kd.q₁ (n + (encNat kd.q₁).length)).symm _).trans ?_
    rw [Nat.add_comm n, pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr (by exact_mod_cast hsz))
      (by positivity)
  have hunit : Game.advantage ((PMF.uniformOfFintype (ZMod kd.q₁)ˣ).bind fun u => D u)
      ((PMF.uniformOfFintype (ZMod kd.q₁)).bind D) ≤ 2 / 2 ^ n := by
    have hpow : 2 ^ n ≤ 2 * kd.q₁ := match n with
      | 0 => by omega
      | m + 1 => (pow_succ' 2 m).trans_le (Nat.mul_le_mul_left 2 (Nat.lt_size.mp (hsize kd hkd)))
    have hq : ((kd.q₁ - kd.q₁.totient : ℕ) : ℝ≥0) / kd.q₁ ≤ 2 / 2 ^ n := by
      rw [Nat.totient_prime kd.prime_q₁, show kd.q₁ - (kd.q₁ - 1) = 1 by omega, Nat.cast_one,
        div_le_div_iff₀ (by exact_mod_cast kd.prime_q₁.pos) (by positivity), one_mul]
      exact_mod_cast hpow
    rw [Game.advantage_comm]
    exact (Game.advantage_bind_units_le kd.q₁ D).trans hq
  rw [heq]
  game_trans [(PMF.uniformOfFintype (ZMod kd.q₁)ˣ).bind fun u => D u] using [h1, hunit]

/-- For a unit full-group exponent `u : (ZMod (F.G.order kd.pub))ˣ`, the challenge ciphertext in
`sdDistinguisher` is within `1 / 2 ^ n` of an independent uniform group element. -/
private theorem advantage_unitFull_ideal_le (F : GroupFamily) (kd : KeyDesc F)
    (adversary : Encryption.AdversaryOf ℕ) (bit : Bool) (n : ℕ)
    (u : (ZMod (F.G.order kd.pub))ˣ) :
    Game.advantage
      (ProbComp.eval (sdDistinguisher F adversary bit n kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub)))
      ((ProbComp.eval (adversary.choose n (encPK F (kd.pub, F.G.encode kd.pub
        ((u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))))).bind fun choice =>
        (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun s =>
          ProbComp.eval (adversary.guess n choice.state
            (F.G.encode kd.pub (s • F.G.generator kd.pub)))) ≤ 1 / 2 ^ n := by
  have hord : 1 < F.G.order kd.pub :=
    kd.mul_eq ▸ one_lt_mul_of_lt_of_le kd.prime_q₁.one_lt kd.prime_q₂.one_le
  have hu0 : (u : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub ≠ 0 := by
    have : Nontrivial (ZMod (F.G.order kd.pub)) := ZMod.nontrivial_iff.mpr (by omega)
    exact fun h0 => u.ne_zero (F.G.smul_generator_injective kd.pub (by simpa using h0))
  simp only [sdDistinguisher, encrypt, isValidPK_encPK, decide_eq_true hu0, ↓reduceIte,
    pkDesc_encPK, pkH_encPK, encode_generator_pkDesc_encPK, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds choice
  let m : ZMod (F.G.order kd.pub) := ((if bit then choice.msg₁ else choice.msg₀ : ℕ) : ZMod _)
  let K : ZMod (F.G.order kd.pub) → Game := fun s =>
    ProbComp.eval (adversary.guess n choice.state (F.G.encode kd.pub (s • F.G.generator kd.pub)))
  have hrelabel :
      (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind (fun r => K (m + r * u)) =
        (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind K := by
    relabel_uniform ((MulAction.toPerm u).trans (Equiv.addLeft m)) with r
    simp only [Equiv.trans_apply, MulAction.toPerm_apply, Equiv.coe_addLeft, Units.smul_def,
      smul_eq_mul, mul_comm (u : ZMod (F.G.order kd.pub))]
  rw [← hrelabel]
  simpa only [K, m, F.G.smul_encode, F.G.add_encode, smul_smul, ← add_smul,
    ZMod.natCast_zmod_val] using Game.advantage_sampleModNat_zmod_le (F.G.order kd.pub) n
      (fun r => K (m + (r : ZMod (F.G.order kd.pub)) * u))

/-- **Quantitative IND-CPA bound for BGN encryption**: when every descriptor in `(gen n).support`
has primes of at least `n` bits, the IND-CPA advantage of `adversary` in `Encryption.game` is at
most the sum of the two Subgroup Decision advantages of `sdDistinguisher` plus `12 / 2 ^ n`. -/
theorem advantage_game_le (F : GroupFamily) (gen : ℕ → ProbComp (KeyDesc F))
    (adversary : Encryption.AdversaryOf ℕ) (n : ℕ)
    (hsize : ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.advantage (Encryption.game (keyGen F gen) (encrypt F) adversary) n ≤
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary false) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary false) n) +
      Game.advantage
        (sdSubgroupGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary true) n)
        (sdFullGame F (fun k => ProbComp.eval (gen k))
          (sdDistinguisher F adversary true) n) + 12 / 2 ^ n := by
  have h1 := advantage_game_sdSubgroupGame_le F gen adversary false n fun kd hkd => (hsize kd hkd).1
  have h3 := advantage_game_sdSubgroupGame_le F gen adversary true n fun kd hkd => (hsize kd hkd).1
  have h2 : Game.advantage
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n)
      (sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n) ≤
      6 / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun kd hkd => ?_
    simp only [sdFullExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hbad : Game.succProbability ((PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind
        fun a => PMF.pure (!decide (IsUnit a))) ≤ 4 / 2 ^ n := by
      have hu := Game.advantage_bind_units_le (F.G.order kd.pub)
        (fun a : ZMod (F.G.order kd.pub) => PMF.pure (!decide (IsUnit a)))
      simp only [Units.isUnit, decide_true, Bool.not_true, PMF.bind_const,
        Game.advantage_pure_false] at hu
      exact hu.trans (kd.mul_eq ▸ sub_totient_div_lt kd.prime_q₁ kd.prime_q₂ kd.q₁_ne_q₂
        (hsize kd hkd).1 (hsize kd hkd).2).le
    have hgood : Game.advantage
        ((PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun a => if decide (IsUnit a) then
          ProbComp.eval (sdDistinguisher F adversary false n kd.pub (a • F.G.generator kd.pub))
        else PMF.pure false)
        ((PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun a => if decide (IsUnit a) then
          ProbComp.eval (sdDistinguisher F adversary true n kd.pub (a • F.G.generator kd.pub))
        else PMF.pure false) ≤ 2 / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun a => by
        by_cases ha : IsUnit a
        · rcases ha with ⟨u, rfl⟩
          simp only [decide_eq_true u.isUnit, ↓reduceIte]
          have h0 := advantage_unitFull_ideal_le F kd adversary false n u
          have ht := advantage_unitFull_ideal_le F kd adversary true n u
          game_trans [_] using [h0, ht]
        · simp [ha]
    exact (Game.advantage_bind_split_bad _ (fun a => !decide (IsUnit a))
      (fun a => decide (IsUnit a)) _ _ fun a hb hg => by simp [hg] at hb).trans
      ((add_le_add hbad hgood).trans_eq (by ring))
  game_trans
    [sdSubgroupGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n,
     sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary false) n,
     sdFullGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n,
     sdSubgroupGame F (fun k => ProbComp.eval (gen k)) (sdDistinguisher F adversary true) n]
    using [h1, le_rfl, h2, le_rfl, h3]

/-- Step toward Boneh–Goh–Nissim semantic security under subgroup decision (#5293): under
`SubgroupDecisionHard`, the word-level BGN encryption scheme `(keyGen F gen, encrypt F)` satisfies
`Encryption.INDCPAOf encNat` whenever both prime factors eventually have at least `n` bits.

Remaining gaps relative to Boneh–Goh–Nissim (TCC 2005): `gen` is an uncertified descriptor
generator paired with an explicit bit-length hypothesis `hsize` (an efficient composite-order
bilinear group generator is not fixed), `decrypt` and `decryptT` currently use exhaustive
discrete logarithm over all of `Fin kd.q₂` (exponential in `n` when `n ≤ kd.q₂.size`), whereas
polynomial-time BGN decryption keeps both primes `q₁, q₂` at least `n` bits and parameterizes
decryption by a polynomially bounded message bound `T < kd.q₂` (searching discrete logarithms only
up to `T`), and full 2-DNF homomorphic evaluation is left open. -/
theorem SubgroupDecisionHard.indcpaOf {F : GroupFamily} {gen : ℕ → ProbComp (KeyDesc F)}
    (hsd : SubgroupDecisionHard F (fun n => ProbComp.eval (gen n)))
    (hsize : ∀ᶠ n in Filter.atTop,
      ∀ kd ∈ (ProbComp.eval (gen n)).support, n ≤ kd.q₁.size ∧ n ≤ kd.q₂.size) :
    Encryption.INDCPAOf encNat (keyGen F gen) (encrypt F) := by
  intro adversary hA
  have h0 := hsd (sdDistinguisher F adversary false) (isPPT_sdDistinguisher hA false)
  have h1 := hsd (sdDistinguisher F adversary true) (isPPT_sdDistinguisher hA true)
  negligible eventually by
    filter_upwards [hsize] with n hn
    exact advantage_game_le F gen adversary n hn

end Cslib.Crypto.BGN
