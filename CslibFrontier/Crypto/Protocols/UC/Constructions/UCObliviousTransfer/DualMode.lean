/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shifted-Key Dual-Mode DDH Cryptosystem for 1-out-of-2 Oblivious Transfer

Defines a shifted-key variant of the dual-mode DDH cryptosystem of
[PeikertVaikuntanathanWaters2008] (Sections 3-5; locator not verified) over
`PrimeOrderGroupFamily` / `DecodablePrimeOrderGroupFamily`: exact uniform and nonzero exponent
samplers (`pvwUnifExp`, `pvwUnifNonzeroExp`), canonical word length clamping (`F.elemLenBound`,
`clampWord`, `clampCRS`, `pvwClampRecvMsg`, `pvwClampCiphertext`, `pvwClampSendMsg`), core wire
record types (`CRSTriple`, `PVWRecvMsg`, `PVWCiphertext`, `PVWSendMsg`) and wire validation
predicates (`pvwValidRecvMsg`, `pvwValidCiphertext`, `pvwValidSendMsg`), CRS and ciphertext
samplers (`pvwRealCRS`, `pvwCRS`, `pvwSampleEncPairNonzero`, `pvwSampleEncPairSampled`),
encryption/decryption/choice-extraction primitives (`pvwEncryptBranch`,
`pvwEncryptBranchNonzero`, `pvwEncryptPairNonzero`, `pvwDecrypt`, `pvwExtractChoice`), exact
algebraic decryption correctness (`pvwDecrypt_encryptPairNonzero_correct`), and messy-branch
message hiding (`closeTo_pvwEncryptBranchNonzero_messy`,
`closeTo_pvwSampleEncPairNonzero_messy_match`, `closeTo_pvwSampleEncPairNonzero_messy_both`, via
`ProjectiveHash`).

## Protocol overview (additive `ZMod q`-module notation)

Over `F : PrimeOrderGroupFamily` with `desc := d κ`, prime `q := F.order desc`, and generator
`g := F.generator desc`:

* **CRS (`CRSTriple`)**: Triple `(h, u, v)` of encoded group elements beside the fixed
  generator `g`. Real setup `pvwRealCRS` / `pvwCRS` uses *decryption mode*
  `(α • g, y • g, (α * y) • g)`; the simulator's *messy mode* (`C = {1}`) uses `crsOfExponents`
  with independent `(α • g, y • g, z • g)`.
* **Receiver key (`pvwChoosePK`)**: Given choice `b` and nonzero `r ← {1, ..., q - 1}`
  (`pvwUnifNonzeroExp` / `sampleNonzeroExp`), outputs `(r • g, r • h)` for `false` and
  `(r • g + u, r • h + v)` for `true`.
* **Sender encryption (`pvwEncryptBranch`, `pvwEncryptBranchNonzero`, `pvwEncryptPairNonzero`)**:
  Branch `false` uses `(A, B)` and shifted branch `true` uses `(A - u, B - v)`. On branch `j`,
  draws nonzero `s_j, t_j ← {1, ..., q - 1}` and outputs
  `(s_j • g + t_j • h, s_j • A_j + t_j • B_j + encodeBit m_j)` (`false ↦ 0`, `true ↦ g`), falling
  back to `(0, t_j)` whenever `s_j • g + t_j • h = encode 0` so `c != encode 0` holds for every
  prime order `q ≥ 2` (including `q = 2`).
* **Decryption (`pvwDecrypt`)**: Recovers `decodeBit (d_b - r • c_b)`.

## Differences from the source

Compared with the DDH instantiation of [PeikertVaikuntanathanWaters2008] (Sections 3-5; locator
not verified):

1. **Three-word CRS beside fixed `g`**: The CRS stores three words `(h, u, v)` alongside the group
   family's fixed generator `g`, rather than a four-element tuple `(g₀, h₀, g₁, h₁)`.
2. **Shifted receiver key and branch encryption**: Receiver `1` posts `(r • g + u, r • h + v)` for
   `true` (instead of `(g_σ^r, h_σ^r)`), and both branches encrypt under the single base `(g, h)`
   with branch `true` using the shifted key `(A - u, B - v)`. Shifting is essential so that the
   identity public key `(0, 0)` does not make both branches simultaneously decryptable in messy
   mode: setting `D := B - α • A`, branch `false` is decryptable iff `D = 0` and branch `true` iff
   `D = (z - α * y) • g`, so whenever `z ≠ α * y` at most one branch is decryptable for every key,
   `(0, 0)` included.
3. **Additive decryption-mode trapdoors**: In decryption mode (`z = α * y`), the dual trapdoor
   exponents for `(w • g, w • h)` are `w` and `w - y`, rather than `r` and `r / y` (`y ≠ 0`).
4. **Full `ZMod q` CRS domain and nonzero party coins**: CRS exponents `α`, `y`, and `z` are drawn
   uniformly over all of `ZMod q` (including `y = 0` and `z = α * y`), matching the DDH game while
   party randomness (`r`, `s_j`, `t_j`) is drawn uniformly over `{1, ..., q - 1}` (`(ZMod q)ˣ`).
   Excluding zero party exponents contributes explicit `q⁻¹` terms (`q⁻¹` on `C = {0}`, `2 * q⁻¹`
   per messy branch).
5. **Fixed real-world CRS mode**: The real CRS `pvwRealCRS` is always sampled in decryption mode.
6. **Total word decryption paired with wire validation**: `pvwDecrypt` itself applies the total
   word operations `PrimeOrderGroupFamily.wordSub` and `pvwDecodeBit` without aborting, while
   protocol and simulator endpoints (in `Protocol.lean`) validate both corrupted-receiver public
   keys via `pvwValidRecvMsg` (`DecodablePrimeOrderGroupFamily.isElem` on both coordinates) and
   corrupted-sender ciphertexts via `pvwValidSendMsg` (`isElem` on all four words and non-identity
   `c != F.encode desc 0` on both branches).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwUnifExp`, `Cslib.Crypto.Protocols.UC.pvwUnifNonzeroExp`: exact
  uniform exponent samplers on `{0, ..., q - 1}` and `{1, ..., q - 1}`.
* `Cslib.Crypto.Protocols.UC.PVWRecvMsg`, `Cslib.Crypto.Protocols.UC.PVWCiphertext`,
  `Cslib.Crypto.Protocols.UC.PVWSendMsg`: OT-specific wire records (reusing `CRSTriple`, `clampCRS`,
  and `crsOfExponents` from `CslibFrontier.Crypto.Protocols.UC.Constructions.DualModeCRS`).
* `Cslib.Crypto.Protocols.UC.pvwValidRecvMsg`, `Cslib.Crypto.Protocols.UC.pvwValidCiphertext`,
  `Cslib.Crypto.Protocols.UC.pvwValidSendMsg`: canonical subgroup-membership and non-identity-`c`
  wire validation predicates.
* `Cslib.Crypto.Protocols.UC.pvwRealCRS`, `Cslib.Crypto.Protocols.UC.pvwDecodeBit`,
  `Cslib.Crypto.Protocols.UC.pvwChoosePK`, `Cslib.Crypto.Protocols.UC.pvwBranchPK`,
  `Cslib.Crypto.Protocols.UC.pvwEncryptBranch`,
  `Cslib.Crypto.Protocols.UC.pvwEncryptBranchNonzero`,
  `Cslib.Crypto.Protocols.UC.pvwEncryptPairNonzero`,
  `Cslib.Crypto.Protocols.UC.pvwSampleEncPairNonzero`, `Cslib.Crypto.Protocols.UC.pvwDecrypt`,
  `Cslib.Crypto.Protocols.UC.pvwExtractChoice`.
* `Cslib.Crypto.Protocols.UC.pvwClampRecvMsg`, `Cslib.Crypto.Protocols.UC.pvwClampCiphertext`,
  `Cslib.Crypto.Protocols.UC.pvwClampSendMsg`: record-level word clamping built on
  `Cslib.Crypto.Protocols.UC.clampWord` (alongside `clampCRS` from `DualModeCRS`).
* `Cslib.Crypto.Protocols.UC.pvwCRS`, `Cslib.Crypto.Protocols.UC.pvwSampleEncPairSampled`:
  fair-coin CRS (`sampleExp`) and ciphertext-pair (`sampleNonzeroExp`) samplers.

## Main results

* `Cslib.Crypto.Protocols.UC.mem_support_pvwUnifNonzeroExp`,
  `Cslib.Crypto.Protocols.UC.bind_eval_pvwUnifNonzeroExp`: support and unit-distribution laws for
  `pvwUnifNonzeroExp`.
* `Cslib.Crypto.Protocols.UC.pvwValidRecvMsg_encode`,
  `Cslib.Crypto.Protocols.UC.exists_encode_of_validRecvMsg`,
  `Cslib.Crypto.Protocols.UC.pvwValidCiphertext_encryptBranchNonzero`,
  `Cslib.Crypto.Protocols.UC.pvwValidSendMsg_encryptPairNonzero`: wire-validation soundness and
  inversion lemmas.
* `Cslib.Crypto.Protocols.UC.pvwDecrypt_encryptPairNonzero_correct`: exact algebraic correctness in
  both modes.
* `Cslib.Crypto.Protocols.UC.closeTo_pvwEncryptBranchNonzero_messy`,
  `Cslib.Crypto.Protocols.UC.closeTo_pvwSampleEncPairNonzero_messy_match`,
  `Cslib.Crypto.Protocols.UC.closeTo_pvwSampleEncPairNonzero_messy_both`: messy-branch message
  hiding and ciphertext-pair closeness bounds.
* `Cslib.Crypto.Protocols.UC.exists_exponents_of_mem_support_pvwCRS`: one-directional support
  characterization for `pvwCRS`.

Clamping and reduction lemmas (`pvwClampRecvMsg_idem`, `pvwClampSendMsg_idem`,
`pvwClampRecvMsg_encode`, `pvwClampRecvMsg_choosePK_ofExponents`,
`pvwClampSendMsg_encryptPairNonzero_encode`, `pvwEncryptBranchNonzero_mod`,
`eval_pvwSampleEncPairNonzero`) establish idempotence, modular reduction, and canonical-word
invariance.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3-5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Exact uniform and nonzero exponent sampling -/

/-- Exact uniform exponent sampler on `{0, ..., q - 1}` (for `q > 0`) via `ProbComp.unifFin`. -/
@[expose] def pvwUnifExp (q : ℕ) : ProbComp ℕ :=
  Fin.val <$> ProbComp.unifFin (q - 1)

/-- Binding against `pvwUnifExp q` rewrites to binding against uniform `ZMod q` via `ZMod.val`. -/
theorem bind_eval_pvwUnifExp {α : Type} (q : ℕ) [NeZero q] (f : ℕ → PMF α) :
    (pvwUnifExp q).eval.bind f = (PMF.uniformOfFintype (ZMod q)).bind fun x => f x.val := by
  rw [pvwUnifExp, ProbComp.eval_map_unifFinVal, PMF.bind_map]; rfl

/-- Exact uniform nonzero exponent sampler on `{1, ..., q - 1}` (for `q ≥ 2`) via
`ProbComp.unifFin (q - 2)`. -/
@[expose] def pvwUnifNonzeroExp (q : ℕ) : ProbComp ℕ :=
  (fun i => i.val + 1) <$> ProbComp.unifFin (q - 2)

/-- Every exponent in the support of `pvwUnifNonzeroExp q` (for `2 ≤ q`) lies in
`{1, ..., q - 1}`. -/
theorem mem_support_pvwUnifNonzeroExp {q r : ℕ} (hq : 2 ≤ q)
    (hr : r ∈ (pvwUnifNonzeroExp q).eval.support) : 1 ≤ r ∧ r < q := by
  simp only [pvwUnifNonzeroExp, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
  rcases hr with ⟨i, _, rfl⟩
  have hi := i.isLt
  omega

/-- Binding against `pvwUnifNonzeroExp q` for prime `q` rewrites to binding against uniform units
`(ZMod q)ˣ` via `(u : ZMod q).val`. -/
theorem bind_eval_pvwUnifNonzeroExp {α : Type} (q : ℕ) [Fact q.Prime] (f : ℕ → PMF α) :
    (pvwUnifNonzeroExp q).eval.bind f =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun u => f (u : ZMod q).val := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have : NeZero (q - 1) := ⟨by omega⟩
  have hsub : q - 2 = q - 1 - 1 := by omega
  rw [pvwUnifNonzeroExp, hsub, ProbComp.eval_map, PMF.bind_map]
  change (ProbComp.unifFin (q - 1 - 1)).eval.bind (fun a => f (a.val + 1)) = _
  rw [ProbComp.eval_bind_unifFin_val (q - 1) (fun n => f (n + 1))]
  relabel_uniform (zmodPredEquivUnits q) with a
  have hlt : a.val + 1 < q := by
    have := a.val_lt
    omega
  simp only [val_zmodPredEquivUnits, ZMod.val_natCast_of_lt hlt]

/-! ### Core wire record types -/

/-- Receiver `1`'s first-round OT message `(a, b) = (A, B)`. -/
structure PVWRecvMsg : Type where
  /-- First group-element word `A`. -/
  a : List Bool
  /-- Second group-element word `B`. -/
  b : List Bool
  deriving DecidableEq, Repr

/-- Single-branch dual-mode DDH ciphertext `(c, d)`. -/
structure PVWCiphertext : Type where
  /-- First component `c = s • g + t • h`. -/
  c : List Bool
  /-- Second component `d = s • A_j + t • B_j + encodeBit m_j`. -/
  d : List Bool
  deriving DecidableEq, Repr

/-- Sender `0`'s second-round OT message `(ct₀, ct₁)`. -/
structure PVWSendMsg : Type where
  /-- Branch `false` ciphertext. -/
  ct₀ : PVWCiphertext
  /-- Branch `true` ciphertext. -/
  ct₁ : PVWCiphertext
  deriving DecidableEq, Repr

/-! ### Wire validation predicates -/

/-- Canonical subgroup-membership check on both group-element words of a `PVWRecvMsg`. -/
@[expose] def pvwValidRecvMsg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (pk : PVWRecvMsg) : Bool :=
  F.isElem (desc, pk.a) && F.isElem (desc, pk.b)

/-- Canonical subgroup-membership and non-identity-`c` check on a single-branch `PVWCiphertext`. -/
@[expose] def pvwValidCiphertext (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (ct : PVWCiphertext) : Bool :=
  F.isElem (desc, ct.c) && F.isElem (desc, ct.d) && (ct.c != F.encode desc 0)

/-- Canonical subgroup-membership and non-identity-`c` check on both branches of a `PVWSendMsg`. -/
@[expose] def pvwValidSendMsg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (ct : PVWSendMsg) : Bool :=
  pvwValidCiphertext F desc ct.ct₀ && pvwValidCiphertext F desc ct.ct₁

/-- Any pair of encoded group elements satisfies `pvwValidRecvMsg`. -/
@[simp] theorem pvwValidRecvMsg_encode (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (A B : F.Carrier desc) :
    pvwValidRecvMsg F desc { a := F.encode desc A, b := F.encode desc B } = true := by
  simp [pvwValidRecvMsg]

/-- A receiver message passing `pvwValidRecvMsg` is the encoding of two group elements. -/
theorem exists_encode_of_validRecvMsg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {pk : PVWRecvMsg} (h : pvwValidRecvMsg F desc pk = true) :
    ∃ ga gb : F.Carrier desc, pk = { a := F.encode desc ga, b := F.encode desc gb } := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ga, hga⟩ := (F.isElem_eq_true_iff desc pk.a).mp ha
  obtain ⟨gb, hgb⟩ := (F.isElem_eq_true_iff desc pk.b).mp hb
  cases pk
  exact ⟨ga, gb, congrArg₂ PVWRecvMsg.mk hga.symm hgb.symm⟩

/-! ### Group-element word length bound and clamping -/

/-- Clamp both components of a `PVWRecvMsg` to length at most `bound`. -/
@[expose] def pvwClampRecvMsg (bound : ℕ) (pk : PVWRecvMsg) : PVWRecvMsg :=
  { a := clampWord bound pk.a, b := clampWord bound pk.b }

/-- Clamp both components of a `PVWCiphertext` to length at most `bound`. -/
@[expose] def pvwClampCiphertext (bound : ℕ) (ct : PVWCiphertext) : PVWCiphertext :=
  { c := clampWord bound ct.c, d := clampWord bound ct.d }

/-- Clamp all four words of a `PVWSendMsg` to length at most `bound`. -/
@[expose] def pvwClampSendMsg (bound : ℕ) (ct : PVWSendMsg) : PVWSendMsg :=
  { ct₀ := pvwClampCiphertext bound ct.ct₀
    ct₁ := pvwClampCiphertext bound ct.ct₁ }

/-! ### Algebraic primitives and bit encoding -/

/-- Real (Decryption Mode) CRS sampler: `(α • g, y • g, (α * y) • g)` for uniform `α, y`. -/
@[expose] def pvwRealCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ProbComp CRSTriple := do
  let desc := d κ
  let α ← pvwUnifExp (F.order desc); let y ← pvwUnifExp (F.order desc)
  let wg := F.encode desc (F.generator desc); let wh := F.smul (desc, α, wg)
  return { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }

/-- Encode a bit into the prime-order group: `false ↦ 0`, `true ↦ g`. -/
private def pvwEncodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) :
    F.Carrier desc :=
  if b then F.generator desc else 0

/-- Decode a group-element word back to `Bool` (`true` iff equal to `encode g`). -/
@[expose] def pvwDecodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (w : List Bool) : Bool :=
  decide (w = F.encode desc (F.generator desc))

/-- `pvwDecodeBit` is a left inverse to `F.encode desc ∘ pvwEncodeBit`. -/
private theorem pvwDecodeBit_encodeBit (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) :
    pvwDecodeBit F desc (F.encode desc (pvwEncodeBit F desc b)) = b := by
  cases b
  · simp only [pvwDecodeBit, pvwEncodeBit, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
    exact fun h => F.generator_ne_zero desc (F.encode_injective desc h).symm
  · simp only [pvwDecodeBit, pvwEncodeBit, ↓reduceIte, decide_true]

/-- Receiver's first-round key generation on choice `b` and exponent `r`. -/
@[expose] def pvwChoosePK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (b : Bool) (r : ℕ) : PVWRecvMsg :=
  let rG := F.smul (desc, r, F.encode desc (F.generator desc)); let rH := F.smul (desc, r, crs.h)
  if b then { a := F.add (desc, rG, crs.u), b := F.add (desc, rH, crs.v) } else { a := rG, b := rH }

/-- Shifted branch public key: `(A, B)` for branch `false`, `(A - u, B - v)` for branch `true`. -/
@[expose] def pvwBranchPK (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (branch : Bool) (pk : PVWRecvMsg) : PVWRecvMsg :=
  if branch then { a := F.wordSub desc pk.a crs.u, b := F.wordSub desc pk.b crs.v } else pk

/-- Encrypt bit `m` on `branch` under `crs` and `pk` using randomness `(s, t)`. -/
@[expose] def pvwEncryptBranch (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (branch : Bool) (pk : PVWRecvMsg) (s t : ℕ) (m : Bool) : PVWCiphertext :=
  let bpk := pvwBranchPK F desc crs branch pk; let wg := F.encode desc (F.generator desc)
  let c := F.add (desc, F.smul (desc, s, wg), F.smul (desc, t, crs.h))
  let mask := F.add (desc, F.smul (desc, s, bpk.a), F.smul (desc, t, bpk.b))
  { c := c, d := if m then F.add (desc, mask, wg) else mask }

/-- Encrypt bit `m` on `branch` under `crs` and `pk` using `(s, t)`, replacing `s` with `0`
whenever `s • g + t • crs.h` equals `F.encode desc 0` so any nonzero exponent `s` produces a
non-identity first component `c != F.encode desc 0` (even when `F.order desc = 2`). -/
@[expose] def pvwEncryptBranchNonzero (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (branch : Bool) (pk : PVWRecvMsg) (s t : ℕ) (m : Bool) : PVWCiphertext :=
  let ct := pvwEncryptBranch F desc crs branch pk s t m
  if ct.c == F.encode desc 0 then pvwEncryptBranch F desc crs branch pk 0 t m else ct

/-- Encrypt both bits of `msgs` on branches `false` and `true` via `pvwEncryptBranchNonzero`. -/
@[expose] def pvwEncryptPairNonzero (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk : PVWRecvMsg) (s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) : PVWSendMsg :=
  { ct₀ := pvwEncryptBranchNonzero F desc crs false pk s₀ t₀ msgs.m₀
    ct₁ := pvwEncryptBranchNonzero F desc crs true pk s₁ t₁ msgs.m₁ }

/-- Exact-unit (`pvwUnifNonzeroExp`) randomized encryption of `msgs` drawing four independent
nonzero exponents in `{1, ..., F.order desc - 1}` and applying `pvwEncryptPairNonzero`. -/
@[expose] def pvwSampleEncPairNonzero (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool) : ProbComp PVWSendMsg := do
  let s₀ ← pvwUnifNonzeroExp (F.order desc); let t₀ ← pvwUnifNonzeroExp (F.order desc)
  let s₁ ← pvwUnifNonzeroExp (F.order desc); let t₁ ← pvwUnifNonzeroExp (F.order desc)
  return pvwEncryptPairNonzero F desc crs pk s₀ t₀ s₁ t₁ msgs

/-- Split the law of `pvwSampleEncPairNonzero` into independent branch ciphertexts over uniform
units `(ZMod (F.order desc))ˣ`. -/
theorem eval_pvwSampleEncPairNonzero (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    (pvwSampleEncPairNonzero F desc crs pk msgs).eval =
      ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun s₀ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun t₀ =>
          PMF.pure (pvwEncryptBranchNonzero F desc crs false pk
            (s₀ : ZMod (F.order desc)).val (t₀ : ZMod (F.order desc)).val msgs.m₀)).bind fun ct₀ =>
      ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun s₁ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun t₁ =>
          PMF.pure (pvwEncryptBranchNonzero F desc crs true pk
            (s₁ : ZMod (F.order desc)).val (t₁ : ZMod (F.order desc)).val msgs.m₁)).bind fun ct₁ =>
        PMF.pure ⟨ct₀, ct₁⟩ := by
  have : Fact (F.order desc).Prime := ⟨F.prime_order desc⟩
  simp only [pvwSampleEncPairNonzero, ProbComp.eval_bind, ProbComp.eval_pure,
    bind_eval_pvwUnifNonzeroExp, pvwEncryptPairNonzero, PMF.bind_bind, PMF.pure_bind]

/-- Decrypt branch `b` of `ct` using discrete-log randomness `r`. -/
@[expose] def pvwDecrypt (F : PrimeOrderGroupFamily) (desc : F.Desc) (b : Bool) (r : ℕ)
    (ct : PVWSendMsg) : Bool :=
  let chosen := if b then ct.ct₁ else ct.ct₀
  pvwDecodeBit F desc (F.wordSub desc chosen.d (F.smul (desc, r, chosen.c)))

/-- Messy-mode choice extractor: `false` iff `pk.b = α • pk.a`, `true` otherwise. -/
@[expose] def pvwExtractChoice (F : PrimeOrderGroupFamily) (desc : F.Desc) (α : ℕ)
    (pk : PVWRecvMsg) : Bool :=
  !(pk.b == F.smul (desc, α, pk.a))

/-- Canonical evaluation law of `pvwRealCRS`. -/
theorem pvwRealCRS_eval (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    (pvwRealCRS F d κ).eval =
      (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d κ)))).bind fun y =>
          PMF.pure (crsOfExponents F (d κ) α y (α * y)) := by
  simp only [pvwRealCRS, ProbComp.eval_bind, ProbComp.eval_pure, bind_eval_pvwUnifExp,
    F.smul_encode, ZMod.natCast_zmod_val, smul_smul, crsOfExponents, mul_comm]

/-- Modulo reduction of both exponents `(s % F.order desc, t % F.order desc)` in
`pvwEncryptBranchNonzero` for any encoded CRS triple and receiver key. -/
theorem pvwEncryptBranchNonzero_mod (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (H U V A B : F.Carrier desc) (branch : Bool) (s t : ℕ) (m : Bool) :
    let crs : CRSTriple := { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V }
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    pvwEncryptBranchNonzero F desc crs branch pk (s % F.order desc) (t % F.order desc) m =
      pvwEncryptBranchNonzero F desc crs branch pk s t m := by
  have hcast (n : ℕ) : ((n % F.order desc : ℕ) : ZMod (F.order desc)) =
      (n : ZMod (F.order desc)) := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  have hbr (s' t' : ℕ) :
      pvwEncryptBranch F desc { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V }
        branch { a := F.encode desc A, b := F.encode desc B }
        (s' % F.order desc) (t' % F.order desc) m =
      pvwEncryptBranch F desc { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V }
        branch { a := F.encode desc A, b := F.encode desc B } s' t' m := by
    cases branch <;>
      simp only [pvwEncryptBranch, pvwBranchPK, Bool.false_eq_true, ↓reduceIte,
        F.wordSub_encode, F.smul_encode, hcast]
  dsimp only [pvwEncryptBranchNonzero]
  rw [hbr s t, ← hbr 0 t]
  simp only [Nat.zero_mod]

/-- Clamping is the identity on `pvwEncryptPairNonzero` whenever `crs` and `pk` carry encoded
group elements. -/
theorem pvwClampSendMsg_encryptPairNonzero_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (A B : F.Carrier desc) (s₀ t₀ s₁ t₁ : ℕ)
    (msgs : OTMessages Bool) :
    pvwClampSendMsg (F.elemLenBound desc)
        (pvwEncryptPairNonzero F desc (crsOfExponents F desc α y z)
          { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs) =
      pvwEncryptPairNonzero F desc (crsOfExponents F desc α y z)
        { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs := by
  have hbr : ∀ (br : Bool) (s t : ℕ) (m : Bool),
      pvwClampCiphertext (F.elemLenBound desc)
        (pvwEncryptBranch F desc (crsOfExponents F desc α y z) br
          { a := F.encode desc A, b := F.encode desc B } s t m) =
      pvwEncryptBranch F desc (crsOfExponents F desc α y z) br
        { a := F.encode desc A, b := F.encode desc B } s t m := fun br s t m => by
    cases br <;> cases m <;>
      simp only [pvwClampCiphertext, pvwEncryptBranch, pvwBranchPK, crsOfExponents,
        F.wordSub_encode, Bool.false_eq_true, ↓reduceIte, F.smul_encode, F.add_encode,
        clampWord_of_le (F.length_encode_le_elemLenBound desc _)]
  dsimp only [pvwClampSendMsg, pvwEncryptPairNonzero, pvwEncryptBranchNonzero]
  congr 1
  · split_ifs <;> exact hbr false _ _ _
  · split_ifs <;> exact hbr true _ _ _

/-- Clamping is the identity on `pvwChoosePK` under a canonical CRS triple. -/
theorem pvwClampRecvMsg_choosePK_ofExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    pvwClampRecvMsg (F.elemLenBound desc)
        (pvwChoosePK F desc (crsOfExponents F desc α y z) b r) =
      pvwChoosePK F desc (crsOfExponents F desc α y z) b r := by
  cases b <;>
    simp only [pvwClampRecvMsg, pvwChoosePK, crsOfExponents, Bool.false_eq_true, ↓reduceIte,
      F.smul_encode, F.add_encode, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

theorem pvwChoosePK_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r : ℕ) :
    pvwChoosePK F desc (crsOfExponents F desc α y z) b r =
      let g := F.generator desc; let ρ : ZMod (F.order desc) := (r : ZMod (F.order desc))
      if b then { a := F.encode desc ((ρ + y) • g), b := F.encode desc ((ρ * α + z) • g) }
      else { a := F.encode desc (ρ • g), b := F.encode desc ((ρ * α) • g) } := by
  cases b <;> simp only [pvwChoosePK, crsOfExponents, Bool.false_eq_true, ↓reduceIte,
    F.smul_encode, F.add_encode, smul_smul, add_smul]

/-- Explicit group-element form of `pvwChoosePK` in Decryption Mode (`z = α * y`). -/
theorem pvwChoosePK_decMode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y r : ZMod (F.order desc)) (b : Bool) :
    let w : ZMod (F.order desc) := if b then r + y else r
    pvwChoosePK F desc (crsOfExponents F desc α y (α * y)) b r.val =
      { a := F.encode desc (w • F.generator desc)
        b := F.encode desc ((α * w) • F.generator desc) } := by
  rw [pvwChoosePK_crsOfExponents]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val] <;>
    congr 1 <;> congr 1 <;> congr 1 <;> ring

private theorem pvwEncryptBranch_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) (A B : F.Carrier desc)
    (s t : ℕ) (m : Bool) :
    let g := F.generator desc
    let σ : ZMod (F.order desc) := (s : ZMod (F.order desc))
    let τ : ZMod (F.order desc) := (t : ZMod (F.order desc))
    let A' := if branch then A - y • g else A
    let B' := if branch then B - z • g else B
    pvwEncryptBranch F desc (crsOfExponents F desc α y z) branch
        { a := F.encode desc A, b := F.encode desc B } s t m =
      { c := F.encode desc (σ • g + τ • (α • g))
        d := F.encode desc (σ • A' + τ • B' + pvwEncodeBit F desc m) } := by
  cases branch <;> cases m <;>
    simp only [pvwEncryptBranch, pvwBranchPK, crsOfExponents, pvwEncodeBit,
      F.wordSub_encode, Bool.false_eq_true, ↓reduceIte, F.smul_encode, F.add_encode, add_zero]

private theorem pvwEncryptBranchNonzero_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) (A B : F.Carrier desc) (s t : ℕ) (m : Bool) :
    let g := F.generator desc
    let σ0 : ZMod (F.order desc) := (s : ZMod (F.order desc))
    let τ : ZMod (F.order desc) := (t : ZMod (F.order desc))
    let σ : ZMod (F.order desc) := if σ0 + τ * α = 0 then 0 else σ0
    let A' := if branch then A - y • g else A
    let B' := if branch then B - z • g else B
    pvwEncryptBranchNonzero F desc (crsOfExponents F desc α y z) branch
        { a := F.encode desc A, b := F.encode desc B } s t m =
      { c := F.encode desc ((σ + τ * α) • g)
        d := F.encode desc (σ • A' + τ • B' + pvwEncodeBit F desc m) } := by
  dsimp only [pvwEncryptBranchNonzero]
  rw [pvwEncryptBranch_encode, pvwEncryptBranch_encode]
  simp only [smul_smul, ← add_smul]
  by_cases h0 : (s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α = 0
  · simp [h0]
  · have hne : (((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α) •
        F.generator desc) ≠ 0 := fun h =>
      h0 (F.smul_generator_injective desc (by simpa using h))
    have henc : (F.encode desc (((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α) •
        F.generator desc) == F.encode desc 0) = false :=
      beq_false_of_ne ((F.encode_injective desc).ne hne)
    simp [h0, henc]

/-- Every branch ciphertext produced by `pvwEncryptBranchNonzero` under a canonical CRS and
encoded branch key with nonzero `s : ZMod (F.order desc)` satisfies `pvwValidCiphertext`. -/
theorem pvwValidCiphertext_encryptBranchNonzero (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (branch : Bool) (A B : F.Carrier desc)
    {s : ℕ} (hs : (s : ZMod (F.order desc)) ≠ 0) (t : ℕ) (m : Bool) :
    pvwValidCiphertext F desc
      (pvwEncryptBranchNonzero F.toPrimeOrderGroupFamily desc
        (crsOfExponents F.toPrimeOrderGroupFamily desc α y z) branch
        { a := F.encode desc A, b := F.encode desc B } s t m) = true := by
  rw [pvwEncryptBranchNonzero_encode]
  simp only [pvwValidCiphertext, F.isElem_encode, Bool.and_self, Bool.true_and,
    F.toPrimeOrderGroupFamily.bne_encode_zero, decide_eq_true_eq]
  intro hc
  have hsum : (if (s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α = 0 then 0
      else (s : ZMod (F.order desc))) + (t : ZMod (F.order desc)) * α = 0 :=
    F.toPrimeOrderGroupFamily.smul_generator_injective desc (by simpa using hc)
  split_ifs at hsum with h0
  · rw [zero_add] at hsum
    rw [hsum, add_zero] at h0
    exact hs h0
  · exact h0 hsum

/-- Every ciphertext pair produced by `pvwEncryptPairNonzero` under a canonical CRS and encoded
receiver key with nonzero `s₀, s₁ : ZMod (F.order desc)` satisfies `pvwValidSendMsg`. -/
theorem pvwValidSendMsg_encryptPairNonzero (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (α y z : ZMod (F.order desc)) (A B : F.Carrier desc)
    {s₀ s₁ : ℕ} (hs₀ : (s₀ : ZMod (F.order desc)) ≠ 0) (hs₁ : (s₁ : ZMod (F.order desc)) ≠ 0)
    (t₀ t₁ : ℕ) (msgs : OTMessages Bool) :
    pvwValidSendMsg F desc
      (pvwEncryptPairNonzero F.toPrimeOrderGroupFamily desc
        (crsOfExponents F.toPrimeOrderGroupFamily desc α y z)
        { a := F.encode desc A, b := F.encode desc B } s₀ t₀ s₁ t₁ msgs) = true := by
  simp only [pvwValidSendMsg, pvwEncryptPairNonzero,
    pvwValidCiphertext_encryptBranchNonzero F desc α y z false A B hs₀ t₀ msgs.m₀,
    pvwValidCiphertext_encryptBranchNonzero F desc α y z true A B hs₁ t₁ msgs.m₁, Bool.and_self]

/-- **Exact algebraic correctness for `pvwEncryptPairNonzero` (both modes):** decrypting branch `b`
of `pvwEncryptPairNonzero` with the receiver's exponent `r` always recovers `msgs.select b`. -/
theorem pvwDecrypt_encryptPairNonzero_correct (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (b : Bool) (r s₀ t₀ s₁ t₁ : ℕ) (msgs : OTMessages Bool) :
    let crs := crsOfExponents F desc α y z
    let pk := pvwChoosePK F desc crs b r
    pvwDecrypt F desc b r (pvwEncryptPairNonzero F desc crs pk s₀ t₀ s₁ t₁ msgs) =
      msgs.select b := by
  let g := F.generator desc; let ρ : ZMod (F.order desc) := (r : ZMod (F.order desc))
  have hbr : ∀ (s t : ℕ) (m : Bool),
      let ct := pvwEncryptBranch F desc (crsOfExponents F desc α y z) b
        (pvwChoosePK F desc (crsOfExponents F desc α y z) b r) s t m
      pvwDecodeBit F desc (F.wordSub desc ct.d (F.smul (desc, r, ct.c))) = m := by
    intro s t m
    have hct : pvwEncryptBranch F desc (crsOfExponents F desc α y z) b
        (pvwChoosePK F desc (crsOfExponents F desc α y z) b r) s t m =
        { c := F.encode desc (((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α) • g)
          d := F.encode desc ((ρ * ((s : ZMod (F.order desc)) + (t : ZMod (F.order desc)) * α)) • g
            + pvwEncodeBit F desc m) } := by
      rw [pvwChoosePK_crsOfExponents]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pvwEncryptBranch_encode,
        ← sub_smul, add_sub_cancel_right, smul_smul, ← add_smul] <;>
        exact congrArg (PVWCiphertext.mk _) (congrArg (F.encode desc)
          (congrArg (· + pvwEncodeBit F desc m) (congrArg (· • g) (by ring))))
    dsimp only; rw [hct, F.smul_encode, F.wordSub_encode, smul_smul, add_sub_cancel_left]
    exact pvwDecodeBit_encodeBit F desc m
  cases b
  · simp only [pvwDecrypt, pvwEncryptPairNonzero, pvwEncryptBranchNonzero, OTMessages.select,
      Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact hbr _ _ _
  · simp only [pvwDecrypt, pvwEncryptPairNonzero, pvwEncryptBranchNonzero, OTMessages.select,
      ↓reduceIte]
    split_ifs <;> exact hbr _ _ _

/-! ### Messy-branch hiding (via `ProjectiveHash`) -/

private theorem pvwShiftUnit_leftInv {q : ℕ} [Fact q.Prime] (c : ZMod q) (s : (ZMod q)ˣ) :
    (let δ : (ZMod q)ˣ := if h : (s : ZMod q) + c = 0 then -s else Units.mk0 ((s : ZMod q) + c) h
     if h : (δ : ZMod q) - c = 0 then -δ else Units.mk0 ((δ : ZMod q) - c) h) = s := by
  dsimp only
  by_cases h : (s : ZMod q) + c = 0
  · have hc : c = -(s : ZMod q) := eq_neg_of_add_eq_zero_right h
    have h2 : -(s : ZMod q) - c = 0 := by rw [hc, sub_neg_eq_add, neg_add_cancel]
    simp only [h, ↓reduceDIte, Units.val_neg, h2, neg_neg]
  · simp only [h, ↓reduceDIte, Units.val_mk0, add_sub_cancel_right, s.ne_zero, Units.mk0_val]

private theorem pvwShiftUnit_rightInv {q : ℕ} [Fact q.Prime] (c : ZMod q) (δ : (ZMod q)ˣ) :
    (let s : (ZMod q)ˣ := if h : (δ : ZMod q) - c = 0 then -δ else Units.mk0 ((δ : ZMod q) - c) h
     if h : (s : ZMod q) + c = 0 then -s else Units.mk0 ((s : ZMod q) + c) h) = δ := by
  dsimp only
  by_cases h : (δ : ZMod q) - c = 0
  · have hc : c = (δ : ZMod q) := (sub_eq_zero.mp h).symm
    have h2 : -(δ : ZMod q) + c = 0 := by rw [hc, neg_add_cancel]
    simp only [h, ↓reduceDIte, Units.val_neg, h2, neg_neg]
  · simp only [h, ↓reduceDIte, Units.val_mk0, sub_add_cancel, δ.ne_zero, Units.mk0_val]

private def pvwShiftUnitEquiv {q : ℕ} [Fact q.Prime] (c : ZMod q) : (ZMod q)ˣ ≃ (ZMod q)ˣ where
  toFun s := if h : (s : ZMod q) + c = 0 then -s else Units.mk0 ((s : ZMod q) + c) h
  invFun δ := if h : (δ : ZMod q) - c = 0 then -δ else Units.mk0 ((δ : ZMod q) - c) h
  left_inv := pvwShiftUnit_leftInv c
  right_inv := pvwShiftUnit_rightInv c

private theorem pvwEncryptBranchNonzero_unit_fiber (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) (A B : F.Carrier desc) (bit : Bool) :
    let uU := PMF.uniformOfFintype (ZMod (F.order desc))ˣ
    let A' := if branch then A - y • F.generator desc else A
    let B' := if branch then B - z • F.generator desc else B
    (uU.bind fun s => uU.bind fun t =>
      PMF.pure (pvwEncryptBranchNonzero F desc (crsOfExponents F desc α y z) branch
        { a := F.encode desc A, b := F.encode desc B }
        (s : ZMod (F.order desc)).val (t : ZMod (F.order desc)).val bit)) =
    uU.bind fun δ => ((uU.map (Units.val : (ZMod (F.order desc))ˣ → ZMod (F.order desc))).bind
      fun τ => PMF.pure
        { c := F.encode desc ((δ : ZMod (F.order desc)) • F.generator desc)
          d := F.encode desc (ProjectiveHash.projHash F desc
            ((δ : ZMod (F.order desc)) - α * τ) τ A' B' + pvwEncodeBit F desc bit) }) := by
  have : Fact (F.order desc).Prime := ⟨F.prime_order desc⟩
  dsimp only
  simp_rw [pvwEncryptBranchNonzero_encode, ZMod.natCast_zmod_val]
  rw [PMF.bind_comm]
  have hinner (t : (ZMod (F.order desc))ˣ) :
      ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun s =>
        PMF.pure
          ({ c := F.encode desc (((if (s : ZMod (F.order desc)) +
               (t : ZMod (F.order desc)) * α = 0 then 0 else (s : ZMod (F.order desc))) +
               (t : ZMod (F.order desc)) * α) • F.generator desc)
             d := F.encode desc ((if (s : ZMod (F.order desc)) +
               (t : ZMod (F.order desc)) * α = 0 then 0 else (s : ZMod (F.order desc))) •
               (if branch then A - y • F.generator desc else A) +
               (t : ZMod (F.order desc)) • (if branch then B - z • F.generator desc else B) +
               pvwEncodeBit F desc bit) } : PVWCiphertext)) =
      (PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun δ =>
        PMF.pure
          ({ c := F.encode desc ((δ : ZMod (F.order desc)) • F.generator desc)
             d := F.encode desc (ProjectiveHash.projHash F desc
               ((δ : ZMod (F.order desc)) - α * (t : ZMod (F.order desc)))
               (t : ZMod (F.order desc))
               (if branch then A - y • F.generator desc else A)
               (if branch then B - z • F.generator desc else B) +
               pvwEncodeBit F desc bit) } : PVWCiphertext) := by
    relabel_uniform ← (pvwShiftUnitEquiv ((t : ZMod (F.order desc)) * α)).symm with δ
    dsimp only [pvwShiftUnitEquiv, Equiv.coe_fn_symm_mk, ProjectiveHash.projHash]
    by_cases h : (δ : ZMod (F.order desc)) - (t : ZMod (F.order desc)) * α = 0
    · have hEq : (t : ZMod (F.order desc)) * α = (δ : ZMod (F.order desc)) :=
        (sub_eq_zero.mp h).symm
      have hsub : (δ : ZMod (F.order desc)) - α * (t : ZMod (F.order desc)) = 0 := by
        rw [mul_comm α, h]
      simp [hsub, hEq]
    · simp [h, mul_comm α]
  simp_rw [hinner]
  rw [PMF.bind_comm]
  simp only [PMF.bind_map, Function.comp_def]

/-- Word-level messy-branch message hiding for `pvwEncryptBranchNonzero` over uniform nonzero
exponents `(s, t) ← (ZMod (F.order desc))ˣ`: encrypting `m` is within statistical distance
`2 * (F.order desc : ℝ≥0)⁻¹` of encrypting `false`. -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; matches Sampling)
theorem closeTo_pvwEncryptBranchNonzero_messy (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (branch : Bool) {A B : F.Carrier desc}
    (hmessy : (if branch then B - z • F.generator desc else B) ≠
      α • (if branch then A - y • F.generator desc else A)) (m : Bool) :
    let crs := crsOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    let uU := PMF.uniformOfFintype (ZMod (F.order desc))ˣ
    CloseTo
      (uU.bind fun s => uU.bind fun t =>
        PMF.pure (pvwEncryptBranchNonzero F desc crs branch pk (s : ZMod (F.order desc)).val
          (t : ZMod (F.order desc)).val m))
      (uU.bind fun s => uU.bind fun t =>
        PMF.pure (pvwEncryptBranchNonzero F desc crs branch pk (s : ZMod (F.order desc)).val
          (t : ZMod (F.order desc)).val false))
      (((2 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  dsimp only
  have : Fact (F.order desc).Prime := ⟨F.prime_order desc⟩
  obtain ⟨a, ha⟩ := F.smul_generator_surjective desc
    (if branch then A - y • F.generator desc else A)
  obtain ⟨b, hb⟩ := F.smul_generator_surjective desc
    (if branch then B - z • F.generator desc else B)
  have hd : b ≠ α * a := fun h0 => hmessy (by rw [← ha, ← hb, smul_smul, h0])
  let k (δ : (ZMod (F.order desc))ˣ) (w : F.Carrier desc) : PMF PVWCiphertext :=
    PMF.pure
      { c := F.encode desc ((δ : ZMod (F.order desc)) • F.generator desc)
        d := F.encode desc w }
  let mid (bit : Bool) : PMF PVWCiphertext :=
    (PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun δ =>
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun τ =>
        k δ (ProjectiveHash.projHash F desc ((δ : ZMod (F.order desc)) - α * τ) τ
          (a • F.generator desc) (b • F.generator desc) + pvwEncodeBit F desc bit)
  have hclose (bit : Bool) :
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind fun t =>
            PMF.pure (pvwEncryptBranchNonzero F desc (crsOfExponents F desc α y z) branch
              { a := F.encode desc A, b := F.encode desc B }
              (s : ZMod (F.order desc)).val (t : ZMod (F.order desc)).val bit))
        (mid bit) ((F.order desc : ℝ≥0∞)⁻¹) := by
    rw [pvwEncryptBranchNonzero_unit_fiber]
    dsimp only [mid, k]
    simp_rw [← ha, ← hb]
    exact CloseTo.bind_right _ fun δ _ =>
      (closeTo_uniformOfFintype_zmod_units (F.order desc)).symm.bind_left _
  have hmid : mid m = mid false :=
    congrArg ((PMF.uniformOfFintype (ZMod (F.order desc))ˣ).bind ·) (funext fun δ =>
      (ProjectiveHash.uniform_projHash_fiber_add F desc hd (δ : ZMod (F.order desc))
        (pvwEncodeBit F desc m) (k δ)).trans
        (ProjectiveHash.uniform_projHash_fiber_add F desc hd (δ : ZMod (F.order desc))
          (pvwEncodeBit F desc false) (k δ)).symm)
  have hq0 : (F.order desc : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order desc).ne_zero
  refine ((hclose m).trans (hmid ▸ (hclose false).symm)).mono (le_of_eq ?_)
  rw [two_mul, ENNReal.coe_add, ENNReal.coe_inv hq0, ENNReal.coe_natCast]

/-- In Messy Mode (`z ≠ α * y`), for any canonical key `pk = (encode A, encode B)`, extracting
`b := pvwExtractChoice F desc α.val pk` leaves the opposite branch messy, so
`pvwSampleEncPairNonzero` on `msgs` is within `2 * (F.order desc : ℝ≥0)⁻¹` of encrypting only the
extracted branch bit. -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; matches Sampling)
theorem closeTo_pvwSampleEncPairNonzero_messy_match (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y z : ZMod (F.order desc)) (hz : z ≠ α * y) (A B : F.Carrier desc) (msgs : OTMessages Bool) :
    let crs := crsOfExponents F desc α y z
    let pk : PVWRecvMsg := { a := F.encode desc A, b := F.encode desc B }
    let b := pvwExtractChoice F desc α.val pk
    let simMsgs : OTMessages Bool :=
      if b then ⟨false, msgs.select true⟩ else ⟨msgs.select false, false⟩
    CloseTo (pvwSampleEncPairNonzero F desc crs pk msgs).eval
      (pvwSampleEncPairNonzero F desc crs pk simMsgs).eval
      (((2 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  dsimp only
  rw [eval_pvwSampleEncPairNonzero, eval_pvwSampleEncPairNonzero]
  by_cases hBA : B = α • A
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        false := by
      simp [pvwExtractChoice, hBA, F.smul_encode]
    have hm1 : B - z • F.generator desc ≠ α • (A - y • F.generator desc) := fun heq => hz (by
      have h0 : (z - α * y) • F.generator desc = 0 := by
        rw [sub_smul, mul_smul]
        rw [smul_sub, ← hBA] at heq
        exact sub_eq_zero.mpr (sub_right_inj.mp heq)
      exact sub_eq_zero.mp (F.smul_generator_injective desc (h0.trans (zero_smul _ _).symm)))
    simp only [hb, Bool.false_eq_true, ↓reduceIte, OTMessages.select]
    exact CloseTo.bind_right _ fun _ _ =>
      (closeTo_pvwEncryptBranchNonzero_messy F desc α y z true
        (by simpa only [↓reduceIte] using hm1) msgs.m₁).bind_left _
  · have hb : pvwExtractChoice F desc α.val { a := F.encode desc A, b := F.encode desc B } =
        true := by
      simp only [pvwExtractChoice, F.smul_encode, ZMod.natCast_zmod_val, Bool.not_eq_true',
        beq_eq_false_iff_ne]
      exact fun heq => hBA (F.encode_injective desc heq)
    simp only [hb, ↓reduceIte, OTMessages.select]
    exact (closeTo_pvwEncryptBranchNonzero_messy F desc α y z false
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hBA) msgs.m₀).bind_left _

/-- In Decryption Mode (`crsOfExponents F desc α y (α * y)`), for any non-DH key
`pk₀ = (encode (w₁ • g), encode (w₂ • g))` (`w₂ ≠ α * w₁`), both branches are simultaneously
messy, so `pvwSampleEncPairNonzero` on `msgs` is within `4 * (F.order desc : ℝ≥0)⁻¹` of encrypting
`⟨false, false⟩`. -/
-- game-spelling: exempt[ennreal-in-signature] (Probability.CloseTo uses ℝ≥0∞; matches Sampling)
theorem closeTo_pvwSampleEncPairNonzero_messy_both (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (α y w₁ w₂ : ZMod (F.order desc)) (hw : w₂ ≠ α * w₁) (msgs : OTMessages Bool) :
    let crs := crsOfExponents F desc α y (α * y)
    let pk₀ : PVWRecvMsg :=
      { a := F.encode desc (w₁ • F.generator desc), b := F.encode desc (w₂ • F.generator desc) }
    CloseTo (pvwSampleEncPairNonzero F desc crs pk₀ msgs).eval
      (pvwSampleEncPairNonzero F desc crs pk₀ ⟨false, false⟩).eval
      (((4 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  dsimp only
  let g := F.generator desc
  have hm0 : w₂ • g ≠ α • (w₁ • g) := fun h =>
    hw (F.smul_generator_injective desc (by simpa only [smul_smul] using h))
  have hm1 : w₂ • g - (α * y) • g ≠ α • (w₁ • g - y • g) := fun h => hw (by
    rw [← sub_smul, ← sub_smul, smul_smul] at h
    linear_combination F.smul_generator_injective desc h)
  rw [eval_pvwSampleEncPairNonzero, eval_pvwSampleEncPairNonzero,
    show (((4 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      (((2 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) +
        (((2 * (F.order desc : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) by
      rw [← ENNReal.coe_add]
      congr 1
      ring]
  exact (closeTo_pvwEncryptBranchNonzero_messy F desc α y (α * y) false
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hm0) msgs.m₀).bind fun _ _ =>
    (closeTo_pvwEncryptBranchNonzero_messy F desc α y (α * y) true
      (by simpa only [↓reduceIte] using hm1) msgs.m₁).bind_left _

/-! ### Clamping interface lemmas and fair-coin (`sampleExp`) CRS sampler -/

/-- Clamping a receiver message is idempotent. -/
theorem pvwClampRecvMsg_idem (B : ℕ) (pk : PVWRecvMsg) :
    pvwClampRecvMsg B (pvwClampRecvMsg B pk) = pvwClampRecvMsg B pk := by
  simp only [pvwClampRecvMsg, clampWord_clampWord]

/-- Clamping a sender message is idempotent. -/
theorem pvwClampSendMsg_idem (B : ℕ) (sm : PVWSendMsg) :
    pvwClampSendMsg B (pvwClampSendMsg B sm) = pvwClampSendMsg B sm := by
  simp only [pvwClampSendMsg, pvwClampCiphertext, clampWord_clampWord]

/-- Clamping is the identity on any pair of encoded group elements. -/
theorem pvwClampRecvMsg_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (A B : F.Carrier desc) :
    pvwClampRecvMsg (F.elemLenBound desc) { a := F.encode desc A, b := F.encode desc B } =
      { a := F.encode desc A, b := F.encode desc B } := by
  simp only [pvwClampRecvMsg, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

/-- Fair-coin (`F.sampleExp`) Decryption-Mode CRS sampler drawing `α, y ← F.sampleExp κ (d κ)`. -/
@[expose] noncomputable def pvwCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ProbComp CRSTriple := do
  let desc := d κ
  let α ← F.sampleExp κ desc
  let y ← F.sampleExp κ desc
  let wg := F.encode desc (F.generator desc)
  let wh := F.smul (desc, α, wg)
  return { h := wh, u := F.smul (desc, y, wg), v := F.smul (desc, y, wh) }

/-- Every CRS triple in the support of `pvwCRS F d κ` has the canonical exponent form
`crsOfExponents F (d κ) α y (α * y)`. -/
theorem exists_exponents_of_mem_support_pvwCRS (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) {crs : CRSTriple} (hcrs : crs ∈ (pvwCRS F d κ).eval.support) :
    ∃ α y : ZMod (F.order (d κ)), crs = crsOfExponents F (d κ) α y (α * y) := by
  supp_cases hcrs [pvwCRS] with ⟨a, -, b, -, rfl⟩
  refine ⟨(a : ZMod (F.order (d κ))), (b : ZMod (F.order (d κ))), ?_⟩
  simp only [crsOfExponents, F.smul_encode, smul_smul, mul_comm]

/-- Fair-coin (`F.sampleNonzeroExp`) randomized encryption of `msgs` drawing four independent
nonzero exponents in `{1, ..., F.order desc - 1}` and applying `pvwEncryptPairNonzero`. -/
@[expose] noncomputable def pvwSampleEncPairSampled (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) (crs : CRSTriple) (pk : PVWRecvMsg) (msgs : OTMessages Bool) :
    ProbComp PVWSendMsg := do
  let s₀ ← F.sampleNonzeroExp κ desc
  let t₀ ← F.sampleNonzeroExp κ desc
  let s₁ ← F.sampleNonzeroExp κ desc
  let t₁ ← F.sampleNonzeroExp κ desc
  return pvwEncryptPairNonzero F desc crs pk s₀ t₀ s₁ t₁ msgs

end Cslib.Crypto.Protocols.UC
