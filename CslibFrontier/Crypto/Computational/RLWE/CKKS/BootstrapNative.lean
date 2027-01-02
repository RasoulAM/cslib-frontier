/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative.Core
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaiseNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Four-Stage CKKS Bootstrapping

Full-input native residue-list realizations, exact semantic equivalences, `CKKS.decode` and
approximate-decryption error-bound bridges, uniform `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` certificates, and concrete active, boundary, and
guard-separation witnesses for the four-stage CKKS bootstrapping pipeline
(`ModRaise → CoeffToSlot → EvalMod [BSGS Chebyshev + homomorphic double-angle] → SlotToCoeff →
centered integer decryption`) in `CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean`,
reusing `CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative/Core.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaiseNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` (background:
[CheonHanKimKimSong2018], [CheonKimKimSong2017], [LeeLeeLeeKimNo2021]).

## Scope

All five `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in unary
(`encUnary`). Parameters `b`, `s`, `r`, `ℓ_out`, `q₀`, key-switching parameters `bC2s`, `ℓC2s`,
`bS2c`, `ℓS2c`, moduli and key bundles (`keys : CKKSBootstrapKeysResidues`), diagonal tables
(`diags : CKKSBootstrapDiagsResidues`), Chebyshev leaf tables (`leaves : List (List ℤ)`), signed
secret key `s_key` (reduced modulo both `q₀` and `q_{ℓ_out}`), masks, messages, errors, and
ciphertexts all use binary encodings (`encNat`, `encIntBin`, `encList`, `encCtResidues`,
`encIntPolyList`, `encCKKSBootstrapKeysResidues`, `encCKKSBootstrapDiagsResidues`). Step counts
for `ckksDoubleAngleResidues` are clamped at `min r keys.qs.length`, while baby/giant caps in
`ckksChebBSGSResidues` are derived from `leaves`, so `b`, `s`, and `r` remain binary throughout.

`bootstrapKeysResidues` (wrapping `leveledKeysResidues`) and `chebBSGSLeafCoeffs` are
`noncomputable` representation maps passed as precomputed binary inputs (`leaves` has `2 ^ s`
blocks of length `2 ^ b`, exponential in binary `b` and `s`, and `keys.leveled` has length
`top + 1`, exponential in binary `r`), so the PPT bounds are polynomial in their encoded sizes
rather than in binary `b`, `s`, `r`, or real coefficients. The PPT theorems cover native residue
evaluation and centered integer decryption only; complex-slot `CKKS.decode`
(`Negacyclic ℤ (2 ^ m) → Fin (2 ^ m / 2) → ℂ`) is `noncomputable` and lies outside the PPT
theorems (bridged solely in the exactness and error-bound theorems).

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
with level-table and input-modulus guards gated on non-trivial regimes:
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top` (`ckksDoubleAngleResidues_eq`),
`P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` (`ckksEvalModResidues_eq`),
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` (`ckksBootstrapFromRaisedResidues_eq`),
`m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + r + b + s + 1) → q₀ ≠ 0` and
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` (`ckksBootstrapResidues_eq`),
`m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0` and
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` (`ckksBootstrapDecryptResidues_eq`),
matching `m ≠ 0 →` guards on the three `decode_*_eq_decrypt` bridges (with
`decode_ckksBootstrapDecryptResidues_eq_decrypt` quantified over arbitrary `Δ : ℝ` and additionally
gating `hq₀`/`htop` on `Δ ≠ 0 →`, holding unconditionally at `Δ = 0`), and `2 * B_v < q₀` plus
`P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` on
`decode_ckksBootstrapDecryptResidues_error_le` (where `j : Fin (2 ^ m / 2)` forces `1 ≤ m`). Note
that `LeveledParams` allows non-monotone `P.q` with intermediate `P.q k = 1`, which are not
separately gated. All 14 headline theorems are registered in
`CslibFrontierResults.Entries.CKKSBootstrapNative`. Noise and real approximation bounds are chained
directly from `CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean`. Minimax coefficient
synthesis, BSGS hoisting for `CoeffToSlot`/`SlotToCoeff`, RNS execution, and computational security
reductions are out of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSBootstrapKeysResidues`: named `@[ext]` bundle and binary
  encoding for four-stage bootstrapping keys (`leveled`, `bC2s`, `ℓC2s`, `rotC2s`, `ckC2s`, `bS2c`,
  `ℓS2c`, `rotS2c`).
* `Cslib.Crypto.RLWE.CKKS.bootstrapKeysResidues` (noncomputable): canonical residue projection of
  `CKKS.BootstrapKeys` up through level `top`.
* `Cslib.Crypto.RLWE.CKKS.CKKSBootstrapDiagsResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSBootstrapDiagsResidues`: named `@[ext]` bundle and binary
  encoding for signed integer `CoeffToSlot` / `SlotToCoeff` diagonal tables (`c2sLo`, `c2sHi`,
  `s2cLo`, `s2cHi`), reusing `encIntPolyList`.
* `Cslib.Crypto.RLWE.CKKS.bootstrapDiagsResidues`: computable integer-coefficient projection of
  `CKKS.BootstrapDiags`.
* `Cslib.Crypto.RLWE.CKKS.ckksDoubleAngleResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalModResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaisedWithResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaisedResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapDecryptResidues`: native residue-list realizations of
  `ckksDoubleAngle`, `ckksEvalMod`, `ckksBootstrapFromRaised` (and its post-`EvalMod`
  generalization with `k` reserved levels), `ckksBootstrap`, and the end-to-end
  encrypt–bootstrap–centered-integer-decrypt pipeline.

## Main results

* `Cslib.Crypto.RLWE.CKKS.bootstrapFromRaised_q1`: collapse lemma at `P.q ℓ_out = 1`.
  (`slotToCoeff_one_eq`, `slotToCoeff_zero_of_le_one`, and `modRaiseResidues_q1` live in
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaiseNative.lean`.)
* `Cslib.Crypto.RLWE.CKKS.ckksDoubleAngleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksEvalModResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapFromRaisedResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksBootstrapDecryptResidues_eq`: exact semantic equivalences against
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Bootstrap.lean`.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksDoubleAngleResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksEvalModResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBootstrapDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksBootstrapDecryptResidues_error_le`: `CKKS.decode`
  equivalences and end-to-end error bound chaining to `CKKS.decrypt_ckksBootstrap_error_le`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDoubleAngleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEvalModResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapFromRaisedWithResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapFromRaisedResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksEncDecQ0`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary), shared post-`EvalMod`
  pipeline certificate, and shared `q₀ → q_{ℓ_out}` encrypt–evaluate–decrypt wrapper.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018, pp. 360–384, Springer International
  Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], EUROCRYPT 2021, pp. 618–647, Springer International Publishing,
  2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Turing.MultiTapeTM

/-! ### 1. Key and Diagonal Bundles and Native Bootstrapping Operations -/

/-- Named residue-list bundle of evaluation keys for four-stage CKKS bootstrapping. -/
@[ext] structure CKKSBootstrapKeysResidues where
  /-- Leveled moduli, rounded scales, gadget exponent, gadget lengths, and relinearization keys. -/
  leveled : CKKSLeveledKeysResidues
  /-- Gadget bit-width for `CoeffToSlot` key switching. -/
  bC2s : ℕ
  /-- Gadget digit count for `CoeffToSlot` key switching. -/
  ℓC2s : ℕ
  /-- Power-of-5 rotation keys at `L_top` for `CoeffToSlot`. -/
  rotC2s : List (List (List ℕ × List ℕ))
  /-- Conjugation key at `L_top` for `CoeffToSlot`. -/
  ckC2s : List (List ℕ × List ℕ)
  /-- Gadget bit-width for `SlotToCoeff` key switching. -/
  bS2c : ℕ
  /-- Gadget digit count for `SlotToCoeff` key switching. -/
  ℓS2c : ℕ
  /-- Power-of-5 rotation keys at `ℓ_out` for `SlotToCoeff`. -/
  rotS2c : List (List (List ℕ × List ℕ))
  deriving DecidableEq

/-- Binary encoding of `CKKSBootstrapKeysResidues` via `enc_structure`. -/
enc_structure encCKKSBootstrapKeysResidues : CKKSBootstrapKeysResidues where
  leveled : encCKKSLeveledKeysResidues,
  bC2s : encNat, ℓC2s : encNat,
  rotC2s : (encList encKeySwitchKeyResidues),
  ckC2s : encKeySwitchKeyResidues,
  bS2c : encNat, ℓS2c : encNat,
  rotS2c : (encList encKeySwitchKeyResidues)

/-- Canonical `CKKSBootstrapKeysResidues` representation of `CKKS.BootstrapKeys`, carrying
leveled parameters and relinearization keys up through level `top`. -/
@[expose] noncomputable def bootstrapKeysResidues {m L_top ℓ_out : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec} (keys : BootstrapKeys P L_top ℓ_out ksC2s ksS2c) (top : ℕ) :
    CKKSBootstrapKeysResidues where
  leveled := leveledKeysResidues P keys.rlk top
  bC2s := ksC2s.b
  ℓC2s := ksC2s.ℓ
  rotC2s := kskFamilyResidues keys.rotC2s
  ckC2s := kskResidues keys.ckC2s
  bS2c := ksS2c.b
  ℓS2c := ksS2c.ℓ
  rotS2c := kskFamilyResidues keys.rotS2c

/-- Named signed-integer polynomial bundle for `CoeffToSlot` and `SlotToCoeff` diagonal tables. -/
@[ext] structure CKKSBootstrapDiagsResidues where
  /-- Encoded lower-half diagonals for `CoeffToSlot`. -/
  c2sLo : List (List ℤ)
  /-- Encoded upper-half diagonals for `CoeffToSlot`. -/
  c2sHi : List (List ℤ)
  /-- Encoded lower-half diagonals for `SlotToCoeff`. -/
  s2cLo : List (List ℤ)
  /-- Encoded upper-half diagonals for `SlotToCoeff`. -/
  s2cHi : List (List ℤ)
  deriving DecidableEq

/-- Binary encoding of `CKKSBootstrapDiagsResidues` via `enc_structure`, reusing
`encIntPolyList`. -/
enc_structure encCKKSBootstrapDiagsResidues : CKKSBootstrapDiagsResidues where
  c2sLo : encIntPolyList, c2sHi : encIntPolyList,
  s2cLo : encIntPolyList, s2cHi : encIntPolyList

/-- Computable signed-integer projection of `CKKS.BootstrapDiags`. -/
@[expose] def bootstrapDiagsResidues {m : ℕ} (diags : BootstrapDiags m) :
    CKKSBootstrapDiagsResidues where
  c2sLo := List.ofFn fun j => List.ofFn (diags.diagC2s false j).coeffs
  c2sHi := List.ofFn fun j => List.ofFn (diags.diagC2s true j).coeffs
  s2cLo := List.ofFn fun j => List.ofFn (diags.diagS2c false j).coeffs
  s2cHi := List.ofFn fun j => List.ofFn (diags.diagS2c true j).coeffs

/-- Native `r`-step homomorphic double-angle map `y ↦ 2 * y ^ 2 - 1` matching
`CKKS.ckksDoubleAngle`, delegating the first `r - 1` steps to `ckksChebGiantChainResidues` with
step count clamped to `min r keys.qs.length` so `r` stays binary. -/
@[expose] def ckksDoubleAngleResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if r = 0 ∨ keys.qs.length = 0 then ct
  else
    let acc := (ckksChebGiantChainResidues d r ℓ keys.qs.length keys ct).getD 0 ([], [])
    ckksChebDouble d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0) keys.b
      (keys.ksLens.getD (ℓ + 1) 0) (keys.deltas.getD ℓ 0) (keys.rlks.getD (ℓ + 1) []) acc

/-- Native homomorphic `EvalMod` matching `CKKS.ckksEvalMod`: runs `ckksChebBSGSResidues` from
`ℓ_out + r + b + s + 1` down to `ℓ_out + r`, then `ckksDoubleAngleResidues` down to `ℓ_out`. -/
@[expose] def ckksEvalModResidues (d b s r ℓ_out : ℕ) (keys : CKKSLeveledKeysResidues)
    (leaves : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ckksDoubleAngleResidues d r ℓ_out keys
    (ckksChebBSGSResidues d b s (ℓ_out + r) keys leaves ct)

/-- Generalized native post-raise bootstrapping stages (`CoeffToSlot → EvalMod → f → SlotToCoeff`)
with `k` reserved levels above `ℓ_out`. -/
@[expose] def ckksBootstrapFromRaisedWithResidues (d b s r ℓ_out k : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (f : List ℕ × List ℕ → List ℕ × List ℕ)
    (ct_raised : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qTop := keys.leveled.qs.getD (ℓ_out + k + r + b + s + 1) 0
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let ctLo := coeffToSlotHalfResidues d qTop keys.bC2s keys.ℓC2s keys.rotC2s keys.ckC2s
    diags.c2sLo ct_raised
  let ctHi := coeffToSlotHalfResidues d qTop keys.bC2s keys.ℓC2s keys.rotC2s keys.ckC2s
    diags.c2sHi ct_raised
  let ctLoEv := f (ckksEvalModResidues d b s r (ℓ_out + k) keys.leveled leaves ctLo)
  let ctHiEv := f (ckksEvalModResidues d b s r (ℓ_out + k) keys.leveled leaves ctHi)
  slotToCoeffResidues d qOut keys.bS2c keys.ℓS2c keys.rotS2c diags.s2cLo diags.s2cHi ctLoEv ctHiEv

/-- Native post-raise bootstrapping stages (`CoeffToSlot → EvalMod → SlotToCoeff`) matching
`CKKS.ckksBootstrapFromRaised`. -/
@[expose] def ckksBootstrapFromRaisedResidues (d b s r ℓ_out : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (ct_raised : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ckksBootstrapFromRaisedWithResidues d b s r ℓ_out 0 keys diags leaves id ct_raised

/-- Native four-stage CKKS bootstrapping (`ModRaise → CoeffToSlot → EvalMod → SlotToCoeff`)
matching `CKKS.ckksBootstrap`, binding `ctRaised := modRaiseResidues ...` once. -/
@[expose] def ckksBootstrapResidues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let qTop := keys.leveled.qs.getD (ℓ_out + r + b + s + 1) 0
  let ctRaised := modRaiseResidues d q₀ qTop ct_in
  ckksBootstrapFromRaisedResidues d b s r ℓ_out keys diags leaves ctRaised

/-- End-to-end native CKKS encrypt → four-stage bootstrap → centered integer decrypt pipeline,
reducing the signed secret key `s_key` modulo both input modulus `q₀` and output modulus `q_ℓ_out`.
-/
@[expose] def ckksBootstrapDecryptResidues (d b s r ℓ_out q₀ : ℕ)
    (keys : CKKSBootstrapKeysResidues) (diags : CKKSBootstrapDiagsResidues)
    (leaves : List (List ℤ)) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let qOut := keys.leveled.qs.getD ℓ_out 0
  let sIn := s_key.map fun c => (c % (q₀ : ℤ)).toNat
  let sOut := s_key.map fun c => (c % (qOut : ℤ)).toNat
  let ctIn := ckksEncryptResidues d q₀ sIn a msg e
  let ctOut := ckksBootstrapResidues d b s r ℓ_out q₀ keys diags leaves ctIn
  ckksDecryptIntResidues d qOut sOut ctOut

/-! ### 2. Exact Semantic Equivalences and Analytic Bridges -/

private theorem ctLen_diagLinear (d q b ℓ : ℕ) (rot : List (List (List ℕ × List ℕ)))
    (diag : List (List ℤ)) (ct : List ℕ × List ℕ) :
    ctLen d (ckksDiagLinearResidues d q b ℓ rot diag ct) := by
  simp [ctLen, ckksDiagLinearResidues, ckksSparseDiagLinearResidues]

private theorem ctLen_coeffToSlotHalf (d q b ℓ : ℕ) (rot : List (List (List ℕ × List ℕ)))
    (ck : List (List ℕ × List ℕ)) (diag : List (List ℤ)) (ct : List ℕ × List ℕ) :
    ctLen d (coeffToSlotHalfResidues d q b ℓ rot ck diag ct) := by
  unfold coeffToSlotHalfResidues
  split_ifs
  · simp [ctLen]
  · have hu := ctLen_diagLinear d q b ℓ rot diag ct
    unfold ctLen
    simp [ctAddResidues, addResidues, conjugateResidues, automorphKeySwitchResidues,
      keySwitchResidues, keySwitchWithResidues, subResidues, padResidues,
      negacyclicInnerResidues, hu.1, hu.2]

private theorem ckksChebDouble_len_q1 (d qh ql b ksL : ℕ) (dl : ℤ)
    (rlk : List (List ℕ × List ℕ)) (ct : List ℕ × List ℕ) :
    ctLen d (ckksChebDouble d qh ql b ksL dl rlk ct) ∧
      (ql ≤ 1 → (ql = 0 → dl = 0) → ckksChebDouble d qh ql b ksL dl rlk ct = ctZ d) := by
  have hm := mulRescale_len_q1 d qh ql b ksL rlk ct ct
  have hsc := ckksScalar_len_q1 d ql dl
  refine ⟨by simp [ctLen, ckksChebDouble, ctSubResidues, ctAddResidues, subResidues, addResidues,
      hm.1, hsc.1], fun hq hd => ?_⟩
  simp [ckksChebDouble, hm.2 hq, hsc.2 hq hd, ctZ, ctAddResidues, ctSubResidues, addResidues,
    subResidues]

private theorem ckksDoubleAngleResidues_len_q1 (d r ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) (hct : ctLen d ct) :
    ctLen d (ckksDoubleAngleResidues d r ℓ K ct) ∧
      (r ≠ 0 → K.qs.length ≠ 0 → K.qs.getD ℓ 0 ≤ 1 →
        (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) →
        ckksDoubleAngleResidues d r ℓ K ct = ctZ d) := by
  unfold ckksDoubleAngleResidues
  split_ifs with h
  · exact ⟨hct, fun hr hl => (h.elim hr hl).elim⟩
  · have hd := ckksChebDouble_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
      (K.ksLens.getD (ℓ + 1) 0) (K.deltas.getD ℓ 0) (K.rlks.getD (ℓ + 1) [])
      ((ckksChebGiantChainResidues d r ℓ K.qs.length K ct).getD 0 ([], []))
    exact ⟨hd.1, fun _ _ hq hdl => hd.2 hq hdl⟩

private theorem ckksDoubleAngle_step_outer {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    ∀ (r ℓ : ℕ) (ct : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1)))),
      ckksDoubleAngle P rlk (r + 1) ℓ ct =
        let h := ckksDoubleAngle P rlk r (ℓ + 1) (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct)
        let t := mulRescale P rlk ℓ h h
        (t + t) - ckksScalar P ℓ 1
  | 0, ℓ, ct => by simp [ckksDoubleAngle_succ, ckksDoubleAngle_zero, ckksScalar]
  | r + 1, ℓ, ct => by
    have hstep (a b : ℕ) (hab : a = b) (x : Ciphertext (2 ^ m) (P.q (a + 1))) :
        let t1 := mulRescale P rlk a x x
        let x' : Ciphertext (2 ^ m) (P.q (b + 1)) := congrArg (fun k => P.q (k + 1)) hab ▸ x
        let t2 := mulRescale P rlk b x' x'
        congrArg P.q hab ▸ ((t1 + t1) - ⟨0, (round (P.Δ a) : ZMod (P.q a)) • 1⟩) =
          (t2 + t2) - ⟨0, (round (P.Δ b) : ZMod (P.q b)) • 1⟩ := by
      cases hab
      rfl
    rw [ckksDoubleAngle_succ, ckksDoubleAngle_step_outer P rlk r ℓ]
    dsimp only
    rw [ckksDoubleAngle_succ]
    dsimp only
    rw [hstep (ℓ + (r + 1)) ((ℓ + 1) + r) (Nat.add_right_comm ℓ r 1) ct]

private theorem buildGiantChain_head_eq {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    ∀ (r ℓ : ℕ) (g : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1)))),
      ∃ (h : Ciphertext (2 ^ m) (P.q (ℓ + 1))) (tl : GiantChain P (ℓ + 1) r),
        buildGiantChain P rlk (r + 1) ℓ g = .cons h tl ∧
        h = ckksDoubleAngle P rlk r (ℓ + 1) (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ g)
  | 0, _, g => ⟨g, .nil _, rfl, by simp [ckksDoubleAngle_zero]⟩
  | r + 1, ℓ, g => by
    let g' : Ciphertext (2 ^ m) (P.q ((ℓ + 1) + (r + 1))) :=
      congrArg P.q (Nat.add_right_comm ℓ (r + 1) 1) ▸ g
    obtain ⟨h, tl, hgc, hh⟩ := buildGiantChain_head_eq P rlk r (ℓ + 1) g'
    refine ⟨(mulRescale P rlk (ℓ + 1) h h + mulRescale P rlk (ℓ + 1) h h) -
      ckksScalar P (ℓ + 1) 1, .cons h tl, by
        simp only [buildGiantChain]
        rw [show (congrArg P.q (Nat.add_right_comm ℓ (r + 1) 1) ▸ g) = g' from rfl, hgc]
        rfl, ?_⟩
    rw [hh, ckksDoubleAngle_step_outer P rlk r (ℓ + 1) g']

/-- `ckksDoubleAngleResidues` agrees with `ctResidues (CKKS.ckksDoubleAngle P rlk r ℓ ct)` for all
`m, r, ℓ, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksDoubleAngleResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksDoubleAngleResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct) =
      ctResidues (ckksDoubleAngle P rlk r ℓ ct) := by
  cases r with
  | zero => simp [ckksDoubleAngleResidues, ckksDoubleAngle_zero]
  | succ r =>
    by_cases hq : P.q ℓ = 1
    · have hk := keys_q1 (top := top) P rlk hq
      rw [ctResidues_q1 P hq]
      exact (ckksDoubleAngleResidues_len_q1 (2 ^ m) (r + 1) ℓ (leveledKeysResidues P rlk top)
        (ctResidues ct) (by simp [ctLen, ctResidues, polyResidues])).2
        (Nat.succ_ne_zero r) (by simp [leveledKeysResidues]) hk.1 hk.2
    · have htop' := htop (Nat.succ_ne_zero r) hq
      have hlen : (leveledKeysResidues P rlk top).qs.length = top + 1 := by
        simp [leveledKeysResidues]
      rw [ckksDoubleAngleResidues, ite_eq_right (by simp [hlen]), hlen,
        ckksChebGiantChainResidues_eq P rlk (fun _ => htop') (by omega) ct]
      obtain ⟨h, tl, hgc, hh⟩ := buildGiantChain_head_eq P rlk r ℓ ct
      rw [hgc, giantChainResidues, List.getD_cons_zero,
        leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
        leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
        show (leveledKeysResidues P rlk top).b = P.b from rfl,
        show (leveledKeysResidues P rlk top).ksLens.getD (ℓ + 1) 0 = P.ksLen (ℓ + 1) from
          List.getD_ofFn_of_lt _ (by omega) 0,
        show (leveledKeysResidues P rlk top).deltas.getD ℓ 0 = round (P.Δ ℓ) from
          List.getD_ofFn_of_lt _ (by omega) 0,
        show (leveledKeysResidues P rlk top).rlks.getD (ℓ + 1) [] = kskResidues (rlk (ℓ + 1)) from
          List.getD_ofFn_of_lt _ (by omega) [],
        ckksChebDouble_eq P rlk h, hh]
      exact congrArg ctResidues (ckksDoubleAngle_step_outer P rlk r ℓ ct).symm

private theorem ckksEvalModResidues_len_q1 (d b s r ℓ_out : ℕ) (K : CKKSLeveledKeysResidues)
    (leaves : List (List ℤ)) (ct : List ℕ × List ℕ) (hct : ctLen d ct) :
    ctLen d (ckksEvalModResidues d b s r ℓ_out K leaves ct) ∧
      (K.qs.length ≠ 0 → K.qs.getD ℓ_out 0 ≤ 1 → (K.qs.getD ℓ_out 0 = 0 → K.deltas.getD ℓ_out 0 = 0)
        → ckksEvalModResidues d b s r ℓ_out K leaves ct = ctZ d) := by
  have hb := ckksChebBSGSResidues_len_q1 d b s (ℓ_out + r) K leaves ct
    (fun _ _ => ⟨hct.1.ge, hct.2.ge⟩)
  have hd := ckksDoubleAngleResidues_len_q1 d r ℓ_out K _ hb.1
  refine ⟨hd.1, fun hl hq hdl => ?_⟩
  cases r with
  | zero =>
    simp only [ckksEvalModResidues, ckksDoubleAngleResidues, true_or, ↓reduceIte,
      add_zero] at hb ⊢
    exact hb.2 hq
  | succ r' =>
    exact hd.2 (Nat.succ_ne_zero r') hl hq hdl

/-- `ckksEvalModResidues` agrees with `ctResidues (CKKS.ckksEvalMod P rlk b s r ℓ_out c ct)` for
all `m, b, s, r, ℓ_out, top : ℕ` with `P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top`. -/
theorem ckksEvalModResidues_eq {m b s r ℓ_out top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksEvalModResidues (2 ^ m) b s r ℓ_out (leveledKeysResidues P rlk top)
        (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) (ctResidues ct) =
      ctResidues (ckksEvalMod P rlk b s r ℓ_out c ct) := by
  by_cases hq : P.q ℓ_out = 1
  · have hk := keys_q1 (top := top) P rlk hq
    rw [ctResidues_q1 P hq]
    exact (ckksEvalModResidues_len_q1 (2 ^ m) b s r ℓ_out (leveledKeysResidues P rlk top) _
      (ctResidues ct) (by simp [ctLen, ctResidues, polyResidues])).2
      (by simp [leveledKeysResidues]) hk.1 hk.2
  · have htop' := htop hq
    rw [ckksEvalModResidues, ckksEvalMod_def,
      ckksChebBSGSResidues_eq P rlk (fun _ => htop') c ct,
      ckksDoubleAngleResidues_eq P rlk (fun _ _ => by omega)]

private theorem bootstrapFromRaised_m0 {b s r ℓ_out top : ℕ} (P : LeveledParams 0)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (diags : BootstrapDiags 0) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_raised : Ciphertext (2 ^ 0) (P.q (ℓ_out + r + b + s + 1))) :
    ckksBootstrapFromRaisedResidues (2 ^ 0) b s r ℓ_out (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (ctResidues ct_raised) = ctResidues (ckksBootstrapFromRaised P keys diags c ct_raised) ∧
    ckksBootstrapFromRaisedResidues (2 ^ 0) b s r ℓ_out (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (ctResidues ct_raised) = ([0], [0]) := by
  have hn : ckksBootstrapFromRaisedResidues (2 ^ 0) b s r ℓ_out (bootstrapKeysResidues P keys top)
      (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
      (ctResidues ct_raised) = ([0], [0]) := by
    rw [ckksBootstrapFromRaisedResidues, ckksBootstrapFromRaisedWithResidues]
    exact slotToCoeff_one_eq _ _ _ _ _ _ _ _
  refine ⟨hn.trans ?_, hn⟩
  rw [ckksBootstrapFromRaised_def]
  dsimp only
  rw [← slotToCoeffResidues_eq (m := 0) (fun h => absurd rfl h)]
  exact (slotToCoeff_one_eq _ _ _ _ _ _ _ _).symm

/-- `ckksBootstrapFromRaisedResidues` collapses to all-zero length-`2 ^ m` lists when
`P.q ℓ_out = 1`. -/
theorem bootstrapFromRaised_q1 {m b s r ℓ_out top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c) (hq : P.q ℓ_out = 1)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ) (ct_r : List ℕ × List ℕ) :
    ckksBootstrapFromRaisedResidues (2 ^ m) b s r ℓ_out (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) ct_r =
      ctZ (2 ^ m) := by
  have hk := keys_q1 (top := top) P keys.rlk hq
  have hev (ct : List ℕ × List ℕ) (h : ctLen (2 ^ m) ct) :
      ckksEvalModResidues (2 ^ m) b s r ℓ_out (leveledKeysResidues P keys.rlk top)
        (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) ct = ctZ (2 ^ m) :=
    (ckksEvalModResidues_len_q1 (2 ^ m) b s r ℓ_out (leveledKeysResidues P keys.rlk top)
      (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) ct h).2 (by simp [leveledKeysResidues]) hk.1 hk.2
  rw [ckksBootstrapFromRaisedResidues, ckksBootstrapFromRaisedWithResidues]
  dsimp only [bootstrapKeysResidues, id_eq]
  rw [show ℓ_out + 0 = ℓ_out from Nat.add_zero ℓ_out,
    hev _ (ctLen_coeffToSlotHalf _ _ _ _ _ _ _ _),
    hev _ (ctLen_coeffToSlotHalf _ _ _ _ _ _ _ _)]
  exact slotToCoeff_zero_of_le_one _ _ _ _ hk.1 _ _ _ _ _
    (fun _ _ => List.eq_of_mem_replicate) (fun _ _ => List.eq_of_mem_replicate)

/-- `ckksBootstrapFromRaisedResidues` agrees with
`ctResidues (CKKS.ckksBootstrapFromRaised P keys diags c ct_raised)` for all
`m, b, s, r, ℓ_out, top : ℕ` with `m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top`. -/
theorem ckksBootstrapFromRaisedResidues_eq {m b s r ℓ_out top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_raised : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    ckksBootstrapFromRaisedResidues (2 ^ m) b s r ℓ_out (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (ctResidues ct_raised) =
      ctResidues (ckksBootstrapFromRaised P keys diags c ct_raised) := by
  by_cases hm : m = 0
  · subst hm
    exact (bootstrapFromRaised_m0 P keys diags c ct_raised).1
  · by_cases hq : P.q ℓ_out = 1
    · rw [ctResidues_q1 P hq]
      exact bootstrapFromRaised_q1 P keys hq diags c _
    · have htop' := htop hm hq
      rw [ckksBootstrapFromRaisedResidues, ckksBootstrapFromRaisedWithResidues,
        ckksBootstrapFromRaised_def]
      dsimp only [bootstrapKeysResidues, bootstrapDiagsResidues, id_eq]
      rw [show ℓ_out + 0 = ℓ_out from Nat.add_zero ℓ_out, leveledKeys_qs_getD P keys.rlk htop',
        leveledKeys_qs_getD P keys.rlk (by omega : ℓ_out ≤ top),
        coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
        coeffToSlotHalfResidues_eq (fun _ => (P.q_pos _).ne'),
        ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
        ckksEvalModResidues_eq P keys.rlk (fun _ => htop'),
        slotToCoeffResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksBootstrapResidues` agrees with `ctResidues (CKKS.ckksBootstrap P keys diags c ct_in)` for
all `m, b, s, r, ℓ_out, q₀, top : ℕ` with
`m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + r + b + s + 1) → q₀ ≠ 0` and
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top`. -/
theorem ckksBootstrapResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → 2 < P.q (ℓ_out + r + b + s + 1) → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_in : Ciphertext (2 ^ m) q₀) :
    ckksBootstrapResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (ctResidues ct_in) =
      ctResidues (ckksBootstrap P keys diags c ct_in) := by
  by_cases hm : m = 0
  · subst hm
    rw [ckksBootstrapResidues, ckksBootstrap_eq_fromRaised]
    exact (slotToCoeff_one_eq _ _ _ _ _ _ _ _).trans
      ((bootstrapFromRaised_m0 (top := top) P keys diags c _).2.symm.trans
        (bootstrapFromRaised_m0 (top := top) P keys diags c _).1)
  · by_cases hq : P.q ℓ_out = 1
    · rw [ckksBootstrapResidues, ctResidues_q1 P hq]
      exact bootstrapFromRaised_q1 P keys hq diags c _
    · have htop' := htop hm hq
      rw [ckksBootstrapResidues, ckksBootstrap_eq_fromRaised]
      dsimp only [bootstrapKeysResidues]
      rw [leveledKeys_qs_getD P keys.rlk htop',
        modRaiseResidues_eq (fun _ hgt => hq₀ hm hq hgt) (fun _ _ => (P.q_pos _).ne')]
      exact ckksBootstrapFromRaisedResidues_eq P keys htop diags c _

/-- `ckksBootstrapDecryptResidues` agrees with
`List.ofFn (centerLiftPoly ((ckksBootstrap ...).phase (castPoly s_key))).coeffs` for all
`m, b, s, r, ℓ_out, q₀, top : ℕ` with
`m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0` and
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top`. -/
theorem ckksBootstrapDecryptResidues_eq {m b s r ℓ_out q₀ top : ℕ} (P : LeveledParams m)
    {ksC2s ksS2c : KeySwitchSpec}
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
        (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksBootstrap P keys diags c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ_out) s_key))).coeffs := by
  by_cases hm : m = 0
  · subst hm
    have hct0 : ctResidues (ckksBootstrap P keys diags c (encrypt (castPoly s_key) a msg e)) =
        ([0], [0]) := by
      rw [ckksBootstrap_eq_fromRaised]
      exact (bootstrapFromRaised_m0 (top := top) P keys diags c _).1.symm.trans
        (bootstrapFromRaised_m0 (top := top) P keys diags c _).2
    have hmk : ckksBootstrap P keys diags c (encrypt (castPoly s_key) a msg e) = 0 := by
      have : NeZero (P.q ℓ_out) := ⟨(P.q_pos ℓ_out).ne'⟩
      have hinj (p : Negacyclic (ZMod (P.q ℓ_out)) 1) (hp : polyResidues p.coeffs = [0]) :
          p = 0 := by
        ext i
        have hi : i = 0 := Fin.ext (by omega)
        exact ZMod.val_injective _ (by
          simpa [hi, polyResidues] using congrArg (fun l => l.getD 0 0) hp)
      exact Ciphertext.ext (hinj _ (congrArg Prod.fst hct0)) (hinj _ (congrArg Prod.snd hct0))
    rw [ckksBootstrapDecryptResidues]
    dsimp only
    rw [ckksBootstrapResidues, ckksBootstrapFromRaisedResidues,
      ckksBootstrapFromRaisedWithResidues]
    dsimp only [Nat.pow_zero]
    rw [slotToCoeff_one_eq, ckksDecryptIntResidues_zero_ct _ _ _ _ (by simp) (by simp), hmk]
    simp [Ciphertext.phase, centerLiftPoly]
  · by_cases hq : P.q ℓ_out = 1
    · have : Subsingleton (ZMod (P.q ℓ_out)) := hq ▸ inferInstance
      have hp0 : (ckksBootstrap P keys diags c (encrypt (castPoly s_key) a msg e)).phase
          (castPoly (q := P.q ℓ_out) s_key) = 0 := by
        ext i
        exact Subsingleton.elim _ 0
      rw [ckksBootstrapDecryptResidues]
      dsimp only
      rw [ckksBootstrapResidues, bootstrapFromRaised_q1 P keys hq diags c _,
        ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
          (fun _ h => List.eq_of_mem_replicate h), hp0]
      simp [centerLiftPoly]
    · have htop' := htop hm hq
      have : NeZero (P.q ℓ_out) := ⟨(P.q_pos _).ne'⟩
      rw [ckksBootstrapDecryptResidues]
      dsimp only
      rw [show (bootstrapKeysResidues P keys top).leveled.qs.getD ℓ_out 0 = P.q ℓ_out from
          leveledKeys_qs_getD P keys.rlk (by omega : ℓ_out ≤ top),
        intResidues_castPoly (q := P.q ℓ_out) (fun _ => P.q_pos _) s_key]
      by_cases hqTop : P.q (ℓ_out + r + b + s + 1) = 1
      · have hq1 : ctResidues (modRaise q₀ (P.q (ℓ_out + r + b + s + 1))
            (encrypt (castPoly s_key) a msg e)) =
            (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := ctResidues_q1 P hqTop _
        rw [ckksBootstrapResidues, ckksBootstrap_eq_fromRaised,
          show (bootstrapKeysResidues P keys top).leveled.qs.getD (ℓ_out + r + b + s + 1) 0 = 1
            from (leveledKeys_qs_getD P keys.rlk htop').trans hqTop]
        dsimp only
        rw [modRaiseResidues_q1, ← hq1, ckksBootstrapFromRaisedResidues_eq P keys htop diags c _]
        exact ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne') (castPoly s_key) _
      · have hq0' := hq₀ hm hq hqTop
        have : NeZero q₀ := ⟨hq0'⟩
        rw [intResidues_castPoly (q := q₀) (fun _ => Nat.pos_of_ne_zero hq0') s_key,
          ckksEncryptResidues_eq (fun _ => hq0'),
          ckksBootstrapResidues_eq P keys (fun _ _ _ => hq0') htop]
        exact ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne') (castPoly s_key) _

/-- Decoding `ckksDecryptIntResidues` applied to `ckksDoubleAngleResidues` agrees with
`CKKS.decrypt` on `ckksDoubleAngle` for all `m, r, ℓ, top : ℕ` with
`m ≠ 0 → r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem decode_ckksDoubleAngleResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : m ≠ 0 → r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues (2 ^ m) (P.q ℓ) (polyResidues (castPoly (q := P.q ℓ) s_key).coeffs)
          (ckksDoubleAngleResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
            (ctResidues ct))).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksDoubleAngle P rlk r ℓ ct) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · rw [ckksDoubleAngleResidues_eq P rlk (htop hm) ct]
    exact decode_ckksDecryptIntResidues_eq_decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (fun _ _ => (P.q_pos ℓ).ne') (castPoly s_key) _

/-- Decoding `ckksDecryptIntResidues` applied to `ckksEvalModResidues` agrees with `CKKS.decrypt`
on `ckksEvalMod` for all `m, b, s, r, ℓ_out, top : ℕ` with
`m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top`. -/
theorem decode_ckksEvalModResidues_eq_decrypt {m b s r ℓ_out top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : m ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (c : Fin (2 ^ (b + s)) → ℝ) (s_key : Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) (P.q (ℓ_out + r + b + s + 1))) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues (2 ^ m) (P.q ℓ_out)
          (polyResidues (castPoly (q := P.q ℓ_out) s_key).coeffs)
          (ckksEvalModResidues (2 ^ m) b s r ℓ_out (leveledKeysResidues P rlk top)
            (chebBSGSLeafCoeffs P b s (ℓ_out + r) c) (ctResidues ct))).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out) (castPoly (q := P.q ℓ_out) s_key)
        (ckksEvalMod P rlk b s r ℓ_out c ct) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · rw [ckksEvalModResidues_eq P rlk (htop hm) c ct]
    exact decode_ckksDecryptIntResidues_eq_decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ_out)
      (fun _ _ => (P.q_pos ℓ_out).ne') (castPoly s_key) _

/-- Decoding `ckksBootstrapDecryptResidues` at an arbitrary scale `Δ : ℝ` agrees with
`CKKS.decrypt` on `ckksBootstrap` for all `m, b, s, r, ℓ_out, q₀, top : ℕ` with
`m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0` and
`m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top` (holding unconditionally at `m = 0`
or `Δ = 0`, including `q₀ = 0` and `top < ℓ_out`). -/
theorem decode_ckksBootstrapDecryptResidues_eq_decrypt {m b s r ℓ_out q₀ top : ℕ}
    (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec} (Δ : ℝ)
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hq₀ : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → P.q (ℓ_out + r + b + s + 1) ≠ 1 → q₀ ≠ 0)
    (htop : m ≠ 0 → Δ ≠ 0 → P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod q₀) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) Δ (Negacyclic.ofCoeffs fun i =>
        (ckksBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
          (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
        (ckksBootstrap P keys diags c (encrypt (castPoly s_key) a msg e)) :=
  decode_eq_of_centerLift (pow_ne_zero m two_ne_zero) Δ (castPoly (q := P.q ℓ_out) s_key)
    (ckksBootstrap P keys diags c (encrypt (castPoly s_key) a msg e)) _ fun hd2 hΔ =>
    ckksBootstrapDecryptResidues_eq P keys (fun _ => hq₀ (fun h => absurd (h ▸ hd2) (by decide)) hΔ)
      (fun _ => htop (fun h => absurd (h ▸ hd2) (by decide)) hΔ) diags c s_key a msg e

/-- End-to-end approximate decryption error bound chaining `ckksBootstrapDecryptResidues` directly
to `CKKS.decrypt_ckksBootstrap_error_le` (existence of `j : Fin (2 ^ m / 2)` forces `1 ≤ m`). -/
theorem decode_ckksBootstrapDecryptResidues_error_le {m b s r ℓ_out q₀ B_v top : ℕ}
    (hBv : 2 * B_v < q₀) (P : LeveledParams m) {ksC2s ksS2c : KeySwitchSpec}
    (s_key : Negacyclic ℤ (2 ^ m))
    (keys : BootstrapKeys P (ℓ_out + r + b + s + 1) ℓ_out ksC2s ksS2c)
    (hkeys : ValidBootstrapKeys s_key keys)
    (htop : P.q ℓ_out ≠ 1 → ℓ_out + r + b + s + 1 ≤ top)
    (diags : BootstrapDiags m) (c : Fin (2 ^ (b + s)) → ℝ)
    {B_range Δ_out ε_c2s ε_s2c ε_approx Δ_msg E_msg : ℝ}
    (hBr : 0 < B_range) (hΔ_out : 0 < Δ_out) (hΔ_msg : 0 < Δ_msg)
    (hK : (B_v : ℝ) + (q₀ : ℝ) * (((2 ^ m * P.secretBound + 1) / 2 : ℕ) : ℝ) ≤ B_range)
    (hdiags : ValidBootstrapDiags
      (P.Δ (ℓ_out + r + b + s + 1) / (((2 ^ m : ℕ) : ℝ) * B_range))
      (Δ_out * ((q₀ : ℝ) / (2 * Real.pi)) / P.Δ ℓ_out) ε_c2s ε_s2c diags)
    (happrox : ∀ y : ℝ, |y| ≤ 1 →
      |chebSum c y - Real.cos ((2 * Real.pi * (B_range * y) / (q₀ : ℝ) - Real.pi / 2) / 2 ^ r)| ≤
        ε_approx)
    (a : Negacyclic (ZMod q₀) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ)
    (hv_in : ∀ i : Fin (2 ^ m), |(msg + e).coeffs i| ≤ B_v)
    (hz : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j - (Δ_msg : ℂ) * z j‖ ≤ E_msg)
    (hnowrap : Δ_out * (((2 ^ m : ℕ) : ℝ) * (B_v : ℝ)) +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx <
      (P.q ℓ_out : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (Δ_out * Δ_msg) (Negacyclic.ofCoeffs fun i =>
        (ckksBootstrapDecryptResidues (2 ^ m) b s r ℓ_out q₀ (bootstrapKeysResidues P keys top)
          (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P b s (ℓ_out + r) c)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
          (List.ofFn e.coeffs)).getD i.val 0) j - z j‖ ≤
      E_msg / Δ_msg +
        ckksBootstrapErr P b s r ℓ_out q₀ B_v ksC2s ksS2c c B_range Δ_out ε_c2s ε_s2c ε_approx /
          (Δ_out * Δ_msg) := by
  rw [decode_ckksBootstrapDecryptResidues_eq_decrypt P (Δ_out * Δ_msg) keys
    (fun _ _ _ _ => by omega) (fun _ _ => htop) diags c s_key a msg e]
  exact decrypt_ckksBootstrap_error_le hBv P s_key keys hkeys diags c hBr hΔ_out hΔ_msg hK hdiags
    happrox (encrypt (castPoly s_key) a msg e) (msg + e) z hv_in (by rw [phase_encrypt, map_add])
    hz hnowrap j

/-! ### 3. `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksDoubleAngleResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDoubleAngleResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDoubleAngleResidues (d x) (r x) (ℓ x) (keys x) (ct x))
      enc encCtResidues := by
  have hqs : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hqlen : ComputableInPolyTime (fun x => (keys x).qs.length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hqs
  have hcond : ComputableInPolyTime (fun x => decide (r x = 0 ∨ (keys x).qs.length = 0))
      enc encBool := by realize_ppt
  have hacc : ComputableInPolyTime
      (fun x => (ckksChebGiantChainResidues (d x) (r x) (ℓ x) (keys x).qs.length (keys x)
        (ct x)).getD 0 ([], [])) enc encCtResidues :=
    ComputableInPolyTime.listGetD_binary (encA := encCtResidues) ([], [])
      (computableInPolyTime_ckksChebGiantChainResidues hd hr hℓ hqlen hkeys hct) (.const 0)
  have hhi : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat := by realize_ppt
  have hstep := computableInPolyTime_ckksChebDouble hd
    (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hhi)
    (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hℓ)
    (by polytime : ComputableInPolyTime (fun x => (keys x).b) enc encNat)
    (ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (by polytime : ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat)) hhi)
    (ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0
      (by polytime : ComputableInPolyTime (fun x => (keys x).deltas) enc (encList encIntBin)) hℓ)
    (ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) []
      (by polytime : ComputableInPolyTime (fun x => (keys x).rlks) enc
        (encList encKeySwitchKeyResidues)) hhi)
    hacc
  have hite := ComputableInPolyTime.ite hcond hct hstep
  simpa only [ckksDoubleAngleResidues, decide_eq_true_eq] using hite

/-- `ckksEvalModResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `r`, `ℓ_out`, `keys`, `leaves`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksEvalModResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {leaves : α → List (List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hℓ : ComputableInPolyTime ℓ_out enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksEvalModResidues (d x) (b x) (s x) (r x) (ℓ_out x) (keys x) (leaves x) (ct x))
      enc encCtResidues := by
  realize_ppt [ckksEvalModResidues]

/-- `ckksBootstrapFromRaisedWithResidues` is computable in uniform polynomial time for any PPT
post-`EvalMod` map `f`, with unary `d`, binary remaining inputs, and `k` reserved levels. -/
theorem computableInPolyTime_ckksBootstrapFromRaisedWithResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out : α → ℕ} {k : ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {ct_raised : α → List ℕ × List ℕ} {f : α → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hℓ : ComputableInPolyTime ℓ_out enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct_raised enc encCtResidues)
    (hf : ∀ ct, ComputableInPolyTime ct enc encCtResidues →
      ComputableInPolyTime (fun x => f x (ct x)) enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksBootstrapFromRaisedWithResidues (d x) (b x) (s x) (r x) (ℓ_out x) k
        (keys x) (diags x) (leaves x) (f x) (ct_raised x))
      enc encCtResidues := by
  have hqs : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat) := by polytime
  have hqTop := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs
    (by realize_ppt : ComputableInPolyTime
      (fun x => ℓ_out x + k + r x + b x + s x + 1) enc encNat)
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hℓ
  have hlev : ComputableInPolyTime (fun x => (keys x).leveled) enc encCKKSLeveledKeysResidues := by
    polytime
  have hℓk : ComputableInPolyTime (fun x => ℓ_out x + k) enc encNat := by realize_ppt
  have hc2s (g : α → List (List ℤ)) (hg : ComputableInPolyTime g enc encIntPolyList) :=
    computableInPolyTime_coeffToSlotHalfResidues hd hqTop
      (by polytime : ComputableInPolyTime (fun x => (keys x).bC2s) enc encNat)
      (by polytime : ComputableInPolyTime (fun x => (keys x).ℓC2s) enc encNat)
      (by polytime : ComputableInPolyTime (fun x => (keys x).rotC2s) enc
        (encList encKeySwitchKeyResidues))
      (by polytime : ComputableInPolyTime (fun x => (keys x).ckC2s) enc encKeySwitchKeyResidues)
      hg hct
  have hloEv := hf _ (computableInPolyTime_ckksEvalModResidues hd hb hs hr hℓk hlev hleaves
    (hc2s (fun x => (diags x).c2sLo) (by polytime)))
  have hhiEv := hf _ (computableInPolyTime_ckksEvalModResidues hd hb hs hr hℓk hlev hleaves
    (hc2s (fun x => (diags x).c2sHi) (by polytime)))
  exact computableInPolyTime_slotToCoeffResidues hd hqOut
    (by polytime : ComputableInPolyTime (fun x => (keys x).bS2c) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (keys x).ℓS2c) enc encNat)
    (by polytime : ComputableInPolyTime (fun x => (keys x).rotS2c) enc
      (encList encKeySwitchKeyResidues))
    (by polytime : ComputableInPolyTime (fun x => (diags x).s2cLo) enc encIntPolyList)
    (by polytime : ComputableInPolyTime (fun x => (diags x).s2cHi) enc encIntPolyList) hloEv hhiEv

/-- `ckksBootstrapFromRaisedResidues` is computable in uniform polynomial time with unary `d` and
binary `b`, `s`, `r`, `ℓ_out`, `keys`, `diags`, `leaves`, and `ct_raised`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBootstrapFromRaisedResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {ct_raised : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hℓ : ComputableInPolyTime ℓ_out enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct_raised enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksBootstrapFromRaisedResidues (d x) (b x) (s x) (r x) (ℓ_out x) (keys x)
        (diags x) (leaves x) (ct_raised x))
      enc encCtResidues :=
  computableInPolyTime_ckksBootstrapFromRaisedWithResidues (k := 0) (f := fun _ y => y)
    hd hb hs hr hℓ hkeys hdiags hleaves hct (fun _ h => h)

/-- `ckksBootstrapResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `r`, `ℓ_out`, `q₀`, `keys`, `diags`, `leaves`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBootstrapResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hℓ : ComputableInPolyTime ℓ_out enc encNat)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksBootstrapResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x) (keys x)
        (diags x) (leaves x) (ct_in x))
      enc encCtResidues := by
  have hqTop := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
    (by polytime : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat))
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ_out x + r x + b x + s x + 1) enc encNat)
  exact computableInPolyTime_ckksBootstrapFromRaisedResidues hd hb hs hr hℓ hkeys hdiags hleaves
    (computableInPolyTime_modRaiseResidues hd hq₀ hqTop hct)

/-- Shared uniform polynomial-time encrypt-at-`q₀`, evaluate, and centered integer decrypt wrapper
at output level `ℓ_out` (with unary `d` and all other inputs binary). -/
theorem computableInPolyTime_ckksEncDecQ0 {α : Type} {enc : α ↪ List Bool}
    {d ℓ q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    {f : α → List ℕ × List ℕ → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin))
    (hf : ∀ ct, ComputableInPolyTime ct enc encCtResidues →
      ComputableInPolyTime (fun x => f x (ct x)) enc encCtResidues) : ComputableInPolyTime (fun x =>
      let qOut := (keys x).leveled.qs.getD (ℓ x) 0
      let sIn := (s_key x).map fun c => (c % (q₀ x : ℤ)).toNat
      let sOut := (s_key x).map fun c => (c % (qOut : ℤ)).toNat
      let ctIn := ckksEncryptResidues (d x) (q₀ x) sIn (a x) (msg x) (e x)
      ckksDecryptIntResidues (d x) qOut sOut (f x ctIn)) enc (encList encIntBin) := by
  have hqs : ComputableInPolyTime (fun x => (keys x).leveled.qs) enc (encList encNat) := by polytime
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hℓ
  have hsIn := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hq₀.comp (ComputableInPolyTime.fst enc encIntBin))) ComputableInPolyTime.id' hskey
  have hsOut := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqOut.comp (ComputableInPolyTime.fst enc encIntBin))) ComputableInPolyTime.id' hskey
  have hctIn := computableInPolyTime_ckksEncryptResidues hd hq₀ hsIn ha hm he
  exact computableInPolyTime_ckksDecryptIntResidues hd hqOut hsOut (hf _ hctIn)

/-- `ckksBootstrapDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `b`, `s`, `r`, `ℓ_out`, `q₀`, `keys`, `diags`, `leaves`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s r ℓ_out q₀ : α → ℕ} {keys : α → CKKSBootstrapKeysResidues}
    {diags : α → CKKSBootstrapDiagsResidues} {leaves : α → List (List ℤ)}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat) (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hℓ : ComputableInPolyTime ℓ_out enc encNat)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encCKKSBootstrapDiagsResidues)
    (hleaves : ComputableInPolyTime leaves enc encIntPolyList)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksBootstrapDecryptResidues (d x) (b x) (s x) (r x) (ℓ_out x) (q₀ x) (keys x)
        (diags x) (leaves x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDecQ0 hd hℓ hq₀ hkeys hskey ha hm he fun _ hct =>
    computableInPolyTime_ckksBootstrapResidues hd hb hs hr hℓ hq₀ hkeys hdiags hleaves hct

/-! ### 4. Concrete Active, Boundary, and Guard-Separation Witnesses -/

private def bootWitRlk (k : ℕ) : List (List ℕ × List ℕ) :=
  List.ofFn fun j : Fin (k + 2) =>
    ([(2 * k + 3 * j.val + 1) % 2 ^ (4 + k), (3 * k + 5 * j.val + 2) % 2 ^ (4 + k)],
     [(5 * k + 7 * j.val + 3) % 2 ^ (4 + k), (7 * k + 11 * j.val + 4) % 2 ^ (4 + k)])

private def witKsk2 (q c : ℕ) : List (List ℕ × List ℕ) :=
  [([(c + 1) % q, (c + 2) % q], [(c + 3) % q, (c + 5) % q]),
   ([(c + 7) % q, (c + 11) % q], [(c + 13) % q, (c + 17) % q])]

private def witBootLeveled : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin 5 => 2 ^ (4 + k.val)
  deltas := List.replicate 5 2
  b := 2
  ksLens := List.ofFn fun k : Fin 5 => k.val + 2
  rlks := List.ofFn fun k : Fin 5 => bootWitRlk k.val

private def witBootKeys : CKKSBootstrapKeysResidues where
  leveled := witBootLeveled
  bC2s := 2
  ℓC2s := 2
  rotC2s := [witKsk2 256 1]
  ckC2s := witKsk2 256 10
  bS2c := 2
  ℓS2c := 2
  rotS2c := [witKsk2 16 3]

private def witBootDiags : CKKSBootstrapDiagsResidues where
  c2sLo := [[2, -1]]
  c2sHi := [[-1, 3]]
  s2cLo := [[1, 2]]
  s2cHi := [[3, -2]]

private def witBootLeaves : List (List ℤ) := [[3, -2], [1, 4]]
private def witBootSKey : List ℤ := [-1, 1]
private def witBootA : List ℕ := [11, 5]
private def bootWitMsg : List ℤ := [6, -3]
private def witBootE : List ℤ := [1, -1]
private def witBootCtIn : List ℕ × List ℕ := ([11, 5], [8, 2])
private def witBootCtRaised : List ℕ × List ℕ := ([251, 5], [252, 253])

private theorem witParams1_exists :
    ∃ P : LeveledParams 1, P.b = 2 ∧ (∀ k, P.q k = 2 ^ (4 + k)) ∧ (∀ k, P.Δ k = 2) ∧
      (∀ k, P.ksLen k = k + 2) :=
  ⟨⟨fun ℓ => 2 ^ (4 + ℓ), fun _ => Nat.pow_pos (by decide), fun _ => 2, fun _ => by norm_num,
    fun ℓ => by
      have : (2 : ℝ) ^ (4 + (ℓ + 1)) = (2 : ℝ) ^ (4 + ℓ) * 2 := by
        rw [show 4 + (ℓ + 1) = (4 + ℓ) + 1 by omega, pow_succ]
      have hpos : (2 : ℝ) ^ (4 + ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
      field_simp,
    2, fun ℓ => ℓ + 2, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩,
   rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem witBootKeys_eq (P : LeveledParams 1) (hb : P.b = 2)
    (hQ : ∀ k, P.q k = 2 ^ (4 + k)) (hΔ : ∀ k, P.Δ k = 2) (hks : ∀ k, P.ksLen k = k + 2) :
    let mkKsk (q ℓ : ℕ) (ls : List (List ℕ × List ℕ)) : KeySwitchKey (2 ^ 1) q ℓ :=
      ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).1.getD i.val 0 : ZMod q),
        Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).2.getD i.val 0 : ZMod q)⟩⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
      mkKsk (P.q k) (P.ksLen k) (bootWitRlk k)
    let keys : BootstrapKeys P 4 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨rlk, fun _ => mkKsk (P.q 4) 2 (witKsk2 256 1),
       mkKsk (P.q 4) 2 (witKsk2 256 10),
       fun _ => mkKsk (P.q 0) 2 (witKsk2 16 3)⟩
    bootstrapKeysResidues P keys 4 = witBootKeys := by
  intro mkKsk rlk keys
  have hksk2 (q c : ℕ) : kskResidues (mkKsk q 2 (witKsk2 q c)) = witKsk2 q c := by
    simp only [kskResidues, ctResidues, polyResidues, mkKsk, witKsk2, List.ofFn_succ,
      List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
      ZMod.val_natCast, Nat.mod_mod]
  have hrlk (k : ℕ) : kskResidues (rlk k) = bootWitRlk k := by
    refine List.ext_getElem (by simp [rlk, kskResidues, bootWitRlk, hks]) fun j hj _ => ?_
    have hjk : j < k + 2 := by
      simpa only [rlk, kskResidues, List.length_ofFn, hks] using hj
    have hget : (bootWitRlk k).getD j ([], []) =
        ([(2 * k + 3 * j + 1) % 2 ^ (4 + k), (3 * k + 5 * j + 2) % 2 ^ (4 + k)],
         [(5 * k + 7 * j + 3) % 2 ^ (4 + k), (7 * k + 11 * j + 4) % 2 ^ (4 + k)]) := by
      rw [bootWitRlk, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjk,
        Option.getD_some]
    simp only [rlk, kskResidues, ctResidues, polyResidues, mkKsk, hQ, hks,
      List.getElem_ofFn, Fin.val_cast, ZMod.val_natCast]
    rw [hget]
    simp only [bootWitRlk, List.getElem_ofFn]
    refine Prod.ext (List.ext_getElem (by simp) fun i hi _ => ?_)
      (List.ext_getElem (by simp) fun i hi _ => ?_) <;>
    · have hi2 : i < 2 := by simpa using hi
      interval_cases i <;> simp
  have hlev : leveledKeysResidues P rlk 4 = witBootLeveled := by
    simp only [leveledKeysResidues, witBootLeveled, hQ, hΔ, hb, hks, hrlk,
      show round (2 : ℝ) = 2 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Fin.val_succ, List.replicate_succ, List.replicate_zero]
  have h1 (ℓ q c : ℕ) (hq : P.q ℓ = q) :
      List.ofFn (fun _ : Fin 1 => kskResidues (mkKsk (P.q ℓ) 2 (witKsk2 q c))) =
        [witKsk2 q c] := by
    rw [hq, List.ofFn_succ, List.ofFn_zero, hksk2]
  have hq4 : P.q 4 = 256 := by
    rw [hQ]
    decide
  have hq0 : P.q 0 = 16 := by
    rw [hQ]
    decide
  ext : 1
  · exact hlev
  · rfl
  · rfl
  · exact h1 4 256 1 hq4
  · change kskResidues (mkKsk (P.q 4) 2 (witKsk2 256 10)) = witKsk2 256 10
    rw [hq4, hksk2]
  · rfl
  · rfl
  · exact h1 0 16 3 hq0

private theorem witBootDiags_eq :
    let d : BootstrapDiags 1 :=
      ⟨fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [-1, 3] else [2, -1]).getD i.val 0),
       fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [3, -2] else [1, 2]).getD i.val 0)⟩
    bootstrapDiagsResidues d = witBootDiags := by
  decide

private theorem witBootLeaves_eq (P : LeveledParams 1) (hΔ : ∀ k, P.Δ k = 2) :
    let c : Fin (2 ^ (1 + 1)) → ℝ := ![1 / 2, 3 / 2, 3 / 2, -1 / 2]
    chebBSGSLeafCoeffs P 1 1 1 c = witBootLeaves := by
  simp only [chebBSGSLeafCoeffs, chebQuot, chebRem, witBootLeaves, hΔ, List.ofFn_succ,
    List.ofFn_zero, Fin.cast_mk]
  norm_num

-- Active `decide +kernel` evaluations pinning concrete outputs for all five native operations at
-- `m = 1` (`d = 2`), `b = 1, s = 1, r = 1, ℓ_out = 0, q₀ = 17` (`L_top = 4`).
private example :
    ckksDoubleAngleResidues 2 1 0 witBootLeveled witBootCtRaised = ([14, 14], [14, 6]) ∧
    ckksEvalModResidues 2 1 1 1 0 witBootLeveled witBootLeaves witBootCtRaised =
      ([10, 14], [8, 14]) ∧
    ckksBootstrapFromRaisedResidues 2 1 1 1 0 witBootKeys witBootDiags witBootLeaves
        witBootCtRaised = ([6, 12], [12, 2]) ∧
    ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn =
      ([10, 0], [12, 14]) ∧
    ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg witBootE = [6, 4] := by
  decide +kernel

-- Semantic chain linking `ckksBootstrapResidues_eq`, `ckksBootstrapDecryptResidues_eq`, and
-- `decode_ckksBootstrapDecryptResidues_eq_decrypt` to the pinned outputs on `LeveledParams 1`.
private example :
    ∃ P : LeveledParams 1,
      let mkKsk (q ℓ : ℕ) (ls : List (List ℕ × List ℕ)) : KeySwitchKey (2 ^ 1) q ℓ :=
        ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).1.getD i.val 0 : ZMod q),
          Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).2.getD i.val 0 : ZMod q)⟩⟩
      let rlk (k : ℕ) := mkKsk (P.q k) (P.ksLen k) (bootWitRlk k)
      let keys : BootstrapKeys P 4 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨rlk, fun _ => mkKsk (P.q 4) 2 (witKsk2 256 1),
         mkKsk (P.q 4) 2 (witKsk2 256 10),
         fun _ => mkKsk (P.q 0) 2 (witKsk2 16 3)⟩
      let diags : BootstrapDiags 1 :=
        ⟨fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [-1, 3] else [2, -1]).getD i.val 0),
         fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [3, -2] else [1, 2]).getD i.val 0)⟩
      let c : Fin (2 ^ (1 + 1)) → ℝ := ![1 / 2, 3 / 2, 3 / 2, -1 / 2]
      let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witBootSKey.getD i.val 0
      let a : Negacyclic (ZMod 17) (2 ^ 1) := Negacyclic.ofCoeffs fun i => witBootA.getD i.val 0
      let msg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => bootWitMsg.getD i.val 0
      let e : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witBootE.getD i.val 0
      let ctIn : Ciphertext (2 ^ 1) 17 := encrypt (castPoly (q := 17) s_key) a msg e
      let ctOut : Ciphertext (2 ^ 1) (P.q 0) :=
        ckksBootstrap (m := 1) (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (q₀ := 17)
          P keys diags c ctIn
      ctResidues ctOut = ([10, 0], [12, 14]) ∧
      List.ofFn (centerLiftPoly (ctOut.phase (castPoly (q := P.q 0) s_key))).coeffs = [6, 4] ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0)
          (Negacyclic.ofCoeffs fun i => ([6, 4] : List ℤ).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key) ctOut := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := witParams1_exists
  refine ⟨P, ?_⟩
  intro mkKsk rlk keys diags c s_key a msg e ctIn ctOut
  have hk := witBootKeys_eq P hb hQ hΔ hks
  have hd : bootstrapDiagsResidues diags = witBootDiags := witBootDiags_eq
  have hl : chebBSGSLeafCoeffs P 1 1 1 c = witBootLeaves := witBootLeaves_eq P hΔ
  have hs' : List.ofFn s_key.coeffs = witBootSKey := by decide
  have ha' : polyResidues a.coeffs = witBootA := by decide
  have hm' : List.ofFn msg.coeffs = bootWitMsg := by decide
  have he' : List.ofFn e.coeffs = witBootE := by decide
  have hct : ctResidues ctIn = witBootCtIn := by
    rw [← ckksEncryptResidues_eq (by decide),
      ← intResidues_castPoly (q := 17) (fun _ => by decide),
      hs', ha', hm', he']
    decide +kernel
  have hboot : ctResidues ctOut = ([10, 0], [12, 14]) := by
    rw [← ckksBootstrapResidues_eq (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (q₀ := 17) (top := 4)
      P keys (fun _ _ _ => by decide) (fun _ _ => le_rfl) diags c, hk, hd, hl, hct]
    decide +kernel
  have hdecN : ckksBootstrapDecryptResidues (2 ^ 1) 1 1 1 0 17 (bootstrapKeysResidues P keys 4)
      (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P 1 1 (0 + 1) c)
      (List.ofFn s_key.coeffs) (polyResidues a.coeffs) (List.ofFn msg.coeffs)
      (List.ofFn e.coeffs) = [6, 4] := by
    rw [hk, hd, hl, hs', ha', hm', he']
    decide +kernel
  have hdec : List.ofFn (centerLiftPoly (ctOut.phase (castPoly (q := P.q 0) s_key))).coeffs =
      [6, 4] := by
    rw [← ckksBootstrapDecryptResidues_eq (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (q₀ := 17)
      (top := 4) P keys (fun _ _ _ => by decide) (fun _ _ => le_rfl) diags c, hdecN]
  have hdecode := decode_ckksBootstrapDecryptResidues_eq_decrypt
    (m := 1) (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (q₀ := 17) (top := 4)
    P (P.Δ 0) keys (fun _ _ _ _ => by decide) (fun _ _ _ => le_rfl) diags c s_key a msg e
  rw [hdecN] at hdecode
  exact ⟨hboot, hdec, hdecode⟩

-- Semantic chain linking `ckksDoubleAngleResidues_eq`, `ckksEvalModResidues_eq`,
-- `ckksBootstrapFromRaisedResidues_eq`, `decode_ckksDoubleAngleResidues_eq_decrypt`, and
-- `decode_ckksEvalModResidues_eq_decrypt` to the pinned `witBootCtRaised` outputs
-- (`ctDa` reduced modulo `P.q 1 = 32`).
private example :
    ∃ P : LeveledParams 1,
      let mkKsk (q ℓ : ℕ) (ls : List (List ℕ × List ℕ)) : KeySwitchKey (2 ^ 1) q ℓ :=
        ⟨fun j => ⟨Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).1.getD i.val 0 : ZMod q),
          Negacyclic.ofCoeffs fun i => ((ls.getD j.val ([], [])).2.getD i.val 0 : ZMod q)⟩⟩
      let rlk (k : ℕ) := mkKsk (P.q k) (P.ksLen k) (bootWitRlk k)
      let keys : BootstrapKeys P 4 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨rlk, fun _ => mkKsk (P.q 4) 2 (witKsk2 256 1),
         mkKsk (P.q 4) 2 (witKsk2 256 10),
         fun _ => mkKsk (P.q 0) 2 (witKsk2 16 3)⟩
      let diags : BootstrapDiags 1 :=
        ⟨fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [-1, 3] else [2, -1]).getD i.val 0),
         fun hi _ => Negacyclic.ofCoeffs fun i => ((if hi then [3, -2] else [1, 2]).getD i.val 0)⟩
      let c : Fin (2 ^ (1 + 1)) → ℝ := ![1 / 2, 3 / 2, 3 / 2, -1 / 2]
      let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witBootSKey.getD i.val 0
      let ctDa : Ciphertext (2 ^ 1) (P.q 1) :=
        ⟨Negacyclic.ofCoeffs fun i => (witBootCtRaised.1.getD i.val 0 : ZMod (P.q 1)),
         Negacyclic.ofCoeffs fun i => (witBootCtRaised.2.getD i.val 0 : ZMod (P.q 1))⟩
      let ctR : Ciphertext (2 ^ 1) (P.q 4) :=
        ⟨Negacyclic.ofCoeffs fun i => (witBootCtRaised.1.getD i.val 0 : ZMod (P.q 4)),
         Negacyclic.ofCoeffs fun i => (witBootCtRaised.2.getD i.val 0 : ZMod (P.q 4))⟩
      let dOut := ckksDoubleAngle (m := 1) P rlk 1 0 ctDa
      let eOut := ckksEvalMod (m := 1) P rlk 1 1 1 0 c ctR
      ctResidues dOut = ([14, 14], [14, 6]) ∧
      ctResidues eOut = ([10, 14], [8, 14]) ∧
      ctResidues (ckksBootstrapFromRaised (m := 1) (b := 1) (s := 1) (r := 1) (ℓ_out := 0)
        P keys diags c ctR) = ([6, 12], [12, 2]) ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues (2 ^ 1) (P.q 0) (polyResidues (castPoly (q := P.q 0) s_key).coeffs)
          ([14, 14], [14, 6])).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key) dOut ∧
      decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksDecryptIntResidues (2 ^ 1) (P.q 0) (polyResidues (castPoly (q := P.q 0) s_key).coeffs)
          ([10, 14], [8, 14])).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key) eOut := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := witParams1_exists
  refine ⟨P, ?_⟩
  intro mkKsk rlk keys diags c s_key ctDa ctR dOut eOut
  have hk := witBootKeys_eq P hb hQ hΔ hks
  have hlev : leveledKeysResidues P rlk 4 = witBootLeveled := congrArg (·.leveled) hk
  have hd : bootstrapDiagsResidues diags = witBootDiags := witBootDiags_eq
  have hl : chebBSGSLeafCoeffs P 1 1 1 c = witBootLeaves := witBootLeaves_eq P hΔ
  have hctDa : ctResidues ctDa = ([27, 5], [28, 29]) := by
    have hq1 : P.q 1 = 32 := hQ 1
    simp only [ctResidues, polyResidues, ctDa, witBootCtRaised]
    rw [hq1]
    decide
  have hctR : ctResidues ctR = witBootCtRaised := by
    have hq4 : P.q 4 = 256 := hQ 4
    simp only [ctResidues, polyResidues, ctR, witBootCtRaised]
    rw [hq4]
    decide
  have hdaN : ckksDoubleAngleResidues (2 ^ 1) 1 0 (leveledKeysResidues P rlk 4) (ctResidues ctDa) =
      ([14, 14], [14, 6]) := by
    rw [hlev, hctDa]
    decide +kernel
  have hevN : ckksEvalModResidues (2 ^ 1) 1 1 1 0 (leveledKeysResidues P rlk 4)
      (chebBSGSLeafCoeffs P 1 1 (0 + 1) c) (ctResidues ctR) = ([10, 14], [8, 14]) := by
    rw [hlev, hl, hctR]
    decide +kernel
  have hda : ctResidues dOut = ([14, 14], [14, 6]) :=
    (ckksDoubleAngleResidues_eq (r := 1) (ℓ := 0) (top := 4) P rlk (fun _ _ => by decide)
      ctDa).symm.trans hdaN
  have hev : ctResidues eOut = ([10, 14], [8, 14]) :=
    (ckksEvalModResidues_eq (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (top := 4) P rlk
      (fun _ => le_rfl) c ctR).symm.trans hevN
  have hfr : ctResidues (ckksBootstrapFromRaised (m := 1) (b := 1) (s := 1) (r := 1) (ℓ_out := 0)
      P keys diags c ctR) = ([6, 12], [12, 2]) := by
    rw [← ckksBootstrapFromRaisedResidues_eq (b := 1) (s := 1) (r := 1) (ℓ_out := 0) (top := 4)
      P keys (fun _ _ => le_rfl) diags c, hk, hd, hl, hctR]
    decide +kernel
  have hdda := decode_ckksDoubleAngleResidues_eq_decrypt (m := 1) (r := 1) (ℓ := 0) (top := 4)
    P rlk (fun _ _ _ => by decide) s_key ctDa
  have hdev := decode_ckksEvalModResidues_eq_decrypt (m := 1) (b := 1) (s := 1) (r := 1)
    (ℓ_out := 0) (top := 4) P rlk (fun _ _ => le_rfl) c s_key ctR
  rw [hdaN] at hdda
  rw [hevN] at hdev
  exact ⟨hda, hev, hfr, hdda, hdev⟩

-- Boundary collapses (`r = 0` and `b = s = r = 0`) plus isolated `≠` input separations
-- on keys, diagonals, leaves, `s_key`, `a`, `msg`, and `e` with `q₀ = 17` fixed.
private example :
    ckksDoubleAngleResidues 2 0 0 witBootLeveled witBootCtRaised = witBootCtRaised ∧
    ckksEvalModResidues 2 0 0 0 0 witBootLeveled [[3]] witBootCtRaised = ([0, 0], [3, 0]) ∧
    ckksBootstrapResidues 2 1 1 1 0 17
        ⟨witBootLeveled, 1, 2, [witKsk2 256 1], witKsk2 256 10, 2, 2, [witKsk2 16 3]⟩
        witBootDiags witBootLeaves witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapResidues 2 1 1 1 0 17
        ⟨witBootLeveled, 2, 2, [witKsk2 256 1], witKsk2 256 11, 2, 2, [witKsk2 16 3]⟩
        witBootDiags witBootLeaves witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapResidues 2 1 1 1 0 17
        ⟨witBootLeveled, 2, 2, [witKsk2 256 1], witKsk2 256 10, 1, 2, [witKsk2 16 3]⟩
        witBootDiags witBootLeaves witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys
        ⟨[[3, -1]], [[-1, 3]], [[1, 2]], [[3, -2]]⟩ witBootLeaves witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys
        ⟨[[2, -1]], [[-1, 3]], [[1, 2]], [[4, -2]]⟩ witBootLeaves witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags [[3, -2], [1, 5]] witBootCtIn ≠
      ckksBootstrapResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves witBootCtIn ∧
    ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        [1, 1] witBootA bootWitMsg witBootE ≠
      ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg witBootE ∧
    ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey [12, 5] bootWitMsg witBootE ≠
      ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg witBootE ∧
    ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA [14, -3] witBootE ≠
      ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg witBootE ∧
    ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg [9, -1] ≠
      ckksBootstrapDecryptResidues 2 1 1 1 0 17 witBootKeys witBootDiags witBootLeaves
        witBootSKey witBootA bootWitMsg witBootE := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Concrete `≠` separations for the kept `htop` guards across all five `*_eq` theorems.
private example :
    let P : LeveledParams 1 :=
      ⟨fun ℓ => 2 ^ (4 + ℓ), fun _ => Nat.pow_pos (by decide), fun _ => 2, fun _ => by norm_num,
       fun ℓ => by
         have : (2 : ℝ) ^ (4 + (ℓ + 1)) = (2 : ℝ) ^ (4 + ℓ) * 2 := by
           rw [show 4 + (ℓ + 1) = (4 + ℓ) + 1 by omega, pow_succ]
         have hpos : (2 : ℝ) ^ (4 + ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
         rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
         field_simp,
       2, fun ℓ => ℓ + 2, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let keys : BootstrapKeys P 1 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨rlk, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let diags : BootstrapDiags 1 :=
      ⟨fun _ _ => Negacyclic.ofCoeffs ![1, 0], fun _ _ => Negacyclic.ofCoeffs ![1, 0]⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![1 / 2]
    let ct1 : Ciphertext (2 ^ 1) (P.q 1) :=
      ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩
    let ct17 : Ciphertext (2 ^ 1) 17 :=
      ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩
    let s1 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    ckksDoubleAngleResidues 2 1 0 (leveledKeysResidues P rlk 0) (ctResidues ct1) ≠
      ctResidues (ckksDoubleAngle P rlk 1 0 ct1) ∧
    ckksEvalModResidues 2 0 0 0 0 (leveledKeysResidues P rlk 0) (chebBSGSLeafCoeffs P 0 0 0 c0)
        (ctResidues ct1) ≠ ctResidues (ckksEvalMod P rlk 0 0 0 0 c0 ct1) ∧
    ckksBootstrapFromRaisedResidues 2 0 0 0 0 (bootstrapKeysResidues P keys 0)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P 0 0 0 c0) (ctResidues ct1) ≠
      ctResidues (ckksBootstrapFromRaised (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
        P keys diags c0 ct1) ∧
    ckksBootstrapResidues 2 0 0 0 0 17 (bootstrapKeysResidues P keys 0)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P 0 0 0 c0) (ctResidues ct17) ≠
      ctResidues (ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 0) P keys diags c0 ct17) ∧
    ckksBootstrapDecryptResidues 2 0 0 0 0 17 (bootstrapKeysResidues P keys 0)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P 0 0 0 c0)
        (List.ofFn s1.coeffs) [0, 0] [1, 0] [0, 0] ≠
      List.ofFn (centerLiftPoly ((ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
        P keys diags c0 (encrypt (castPoly s1) (0 : Negacyclic (ZMod 17) (2 ^ 1))
          (Negacyclic.ofCoeffs ![1, 0]) 0)).phase
        (castPoly (q := P.q 0) s1))).coeffs := by
  intro P rlk keys diags c0 ct1 ct17 s1
  let hz := [([0, 0], [0, 0]), ([0, 0], [0, 0])]
  have hl : chebBSGSLeafCoeffs P 0 0 0 c0 = [[1]] := by
    simp only [chebBSGSLeafCoeffs, P, c0, List.ofFn_succ, List.ofFn_zero]
    norm_num
  have hks_z (n : ℕ) : bootstrapKeysResidues P keys n =
      ⟨⟨List.ofFn fun k : Fin (n + 1) => 2 ^ (4 + k.val), List.replicate (n + 1) 2, 2,
        List.ofFn fun k : Fin (n + 1) => k.val + 2,
        List.ofFn fun k : Fin (n + 1) => List.replicate (k.val + 2) ([0, 0], [0, 0])⟩,
       2, 2, [hz], hz, 2, 2, [hz]⟩ := by
    have hz0 (q : ℕ) (i : Fin 2) : ((0 : Negacyclic (ZMod q) 2).coeffs i).val = 0 := by simp
    simp only [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, kskResidues,
      ctResidues, polyResidues, P, keys, rlk, hz, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Fin.val_succ, List.replicate_succ, List.replicate_zero, hz0, List.ofFn_const,
      show round (2 : ℝ) = 2 by norm_num]
    rfl
  have hdd : bootstrapDiagsResidues diags = ⟨[[1, 0]], [[1, 0]], [[1, 0]], [[1, 0]]⟩ := by decide
  have hct1 : ctResidues ct1 = ([0, 0], [1, 0]) := by decide
  have hlk (n : ℕ) : leveledKeysResidues P rlk n = (bootstrapKeysResidues P keys n).leveled := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksDoubleAngleResidues_eq (r := 1) (ℓ := 0) (top := 1) P rlk (fun _ _ => le_rfl) ct1,
      hlk 0, hlk 1, hks_z 0, hks_z 1, hct1]
    decide +kernel
  · rw [← ckksEvalModResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (top := 1) P rlk
      (fun _ => le_rfl) c0 ct1, hl, hlk 0, hlk 1, hks_z 0, hks_z 1, hct1]
    decide +kernel
  · rw [← ckksBootstrapFromRaisedResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (top := 1)
      P keys (fun _ _ => le_rfl) diags c0 ct1, hks_z 0, hks_z 1, hdd, hl, hct1]
    decide +kernel
  · rw [← ckksBootstrapResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (top := 1) P keys
      (fun _ _ _ => by decide) (fun _ _ => le_rfl) diags c0 ct17, hks_z 0, hks_z 1, hdd, hl,
      show ctResidues ct17 = ([0, 0], [1, 0]) by decide]
    decide +kernel
  · rw [← ckksBootstrapDecryptResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (q₀ := 17)
      (top := 1) P keys (fun _ _ _ => by decide) (fun _ _ => le_rfl) diags c0 s1
      (0 : Negacyclic (ZMod 17) (2 ^ 1)) (Negacyclic.ofCoeffs ![1, 0]) 0,
      hks_z 0, hks_z 1, hdd, hl,
      show List.ofFn (Negacyclic.ofCoeffs ![1, 0] : Negacyclic ℤ (2 ^ 1)).coeffs = [1, 0] by decide,
      show polyResidues (0 : Negacyclic (ZMod 17) (2 ^ 1)).coeffs = [0, 0] by decide,
      show List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs = [0, 0] by decide]
    decide +kernel

-- Concrete `q₀ = 0` separation on `ckksBootstrapResidues_eq` (`m = 1`, `P.q L_top = 64 > 2`).
private example :
    ∃ P : LeveledParams 1,
      let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
      let keys2 : BootstrapKeys P 2 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨rlk, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
      let diags : BootstrapDiags 1 :=
        ⟨fun _ _ => Negacyclic.ofCoeffs ![1, 0], fun _ _ => Negacyclic.ofCoeffs ![1, 0]⟩
      let cLin : Fin (2 ^ (1 + 0)) → ℝ := ![0, 1]
      let ctNeg : Ciphertext (2 ^ 1) 0 :=
        ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![-1, 0]⟩
      ckksBootstrapResidues 2 1 0 0 0 0 (bootstrapKeysResidues P keys2 2)
          (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P 1 0 0 cLin) (ctResidues ctNeg) ≠
        ctResidues (ckksBootstrap (b := 1) (s := 0) (r := 0) (ℓ_out := 0)
          P keys2 diags cLin ctNeg) := by
  obtain ⟨P, hb, hQ, hΔ, hks⟩ := witParams1_exists
  refine ⟨P, ?_⟩
  intro rlk keys2 diags cLin ctNeg
  let hz := [([0, 0], [0, 0]), ([0, 0], [0, 0])]
  have hz0 (q : ℕ) (i : Fin 2) : ((0 : Negacyclic (ZMod q) 2).coeffs i).val = 0 := by simp
  have hk2 : bootstrapKeysResidues P keys2 2 =
      ⟨⟨[16, 32, 64], [2, 2, 2], 2, [2, 3, 4],
        [hz, List.replicate 3 ([0, 0], [0, 0]), List.replicate 4 ([0, 0], [0, 0])]⟩,
       2, 2, [hz], hz, 2, 2, [hz]⟩ := by
    simp only [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, kskResidues,
      ctResidues, polyResidues, hQ, hΔ, hb, hks, rlk, keys2, hz, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, Fin.val_succ, List.replicate_succ, List.replicate_zero, hz0, List.ofFn_const,
      show round (2 : ℝ) = 2 by norm_num]
    rfl
  have hl2 : chebBSGSLeafCoeffs P 1 0 0 cLin = [[0, 2]] := by
    simp only [chebBSGSLeafCoeffs, hΔ, cLin, List.ofFn_succ, List.ofFn_zero]
    norm_num
  have hdd : bootstrapDiagsResidues diags = ⟨[[1, 0]], [[1, 0]], [[1, 0]], [[1, 0]]⟩ := by decide
  rw [ckksBootstrap_eq_fromRaised,
    ← ckksBootstrapFromRaisedResidues_eq (b := 1) (s := 0) (r := 0) (ℓ_out := 0) (top := 2)
      P keys2 (fun _ _ => le_rfl) diags cLin, ckksBootstrapResidues, hk2, hdd, hl2,
    show ctResidues ctNeg = ([0, 0], [1, 0]) by simp [ctResidues, polyResidues, ctNeg, ZMod.val],
    show ctResidues (modRaise 0 (P.q (0 + 0 + 1 + 0 + 1)) ctNeg) = ([0, 0], [63, 0]) by
      rw [hQ]
      simp only [modRaise, centerLiftPoly, castPoly, ctNeg, ctResidues, polyResidues]
      decide]
  decide +kernel

-- Concrete `q₀ = 0` separation on `ckksBootstrapDecryptResidues_eq` at `m = 2` (`d = 4`) and
-- `P.q L_top = 2`, plus `q₀ = 0, P.q L_top = 2` boundary agreement on `ckksBootstrapResidues_eq`.
private example :
    let P2 : LeveledParams 2 :=
      ⟨fun ℓ => if ℓ = 0 then 16 else 2, fun ℓ => by split_ifs <;> decide,
       fun ℓ => if ℓ = 0 then 8 else 1, fun ℓ => by split_ifs <;> norm_num,
       fun ℓ => by
         cases ℓ <;> simp
         norm_num,
       2, fun _ => 2, fun ℓ => by split_ifs <;> decide, 1, 1, 1⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 2) (P2.q k) (P2.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let keys : BootstrapKeys P2 2 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨rlk, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let diags : BootstrapDiags 2 :=
      ⟨fun hi k => if !hi && k.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else 0,
       fun hi k => if !hi && k.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else 0⟩
    let cLin : Fin (2 ^ (1 + 0)) → ℝ := ![0, 1]
    let s_neg : Negacyclic ℤ (2 ^ 2) := Negacyclic.ofCoeffs ![-1, 0, 0, 0]
    let a_x : Negacyclic (ZMod 0) (2 ^ 2) := Negacyclic.ofCoeffs ![0, 1, 0, 0]
    let ct0 : Ciphertext (2 ^ 2) 0 := ⟨Negacyclic.ofCoeffs ![-1, 0, 0, 0], 0⟩
    ckksBootstrapResidues (2 ^ 2) 1 0 0 0 0 (bootstrapKeysResidues P2 keys 2)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P2 1 0 0 cLin) (ctResidues ct0) =
      ctResidues (ckksBootstrap (b := 1) (s := 0) (r := 0) (ℓ_out := 0) P2 keys diags cLin ct0) ∧
    ckksBootstrapDecryptResidues (2 ^ 2) 1 0 0 0 0 (bootstrapKeysResidues P2 keys 2)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P2 1 0 0 cLin)
        (List.ofFn s_neg.coeffs) (polyResidues a_x.coeffs)
        (List.ofFn (0 : Negacyclic ℤ (2 ^ 2)).coeffs)
        (List.ofFn (0 : Negacyclic ℤ (2 ^ 2)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksBootstrap (b := 1) (s := 0) (r := 0) (ℓ_out := 0)
        P2 keys diags cLin (encrypt (castPoly s_neg) a_x 0 0)).phase
        (castPoly (q := P2.q 0) s_neg))).coeffs := by
  intro P2 rlk keys diags cLin s_neg a_x ct0
  refine ⟨ckksBootstrapResidues_eq (b := 1) (s := 0) (r := 0) (ℓ_out := 0) (q₀ := 0) (top := 2)
    P2 keys (fun _ _ h => by simp [P2] at h) (fun _ _ => le_rfl) diags cLin ct0, ?_⟩
  have hk : bootstrapKeysResidues P2 keys 2 =
      ⟨⟨[16, 2, 2], [8, 1, 1], 2, [2, 2, 2],
        [[([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
         [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
         [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]]⟩,
       2, 2,
       [[([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
        [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]],
       [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
       2, 2,
       [[([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])],
        [([0, 0, 0, 0], [0, 0, 0, 0]), ([0, 0, 0, 0], [0, 0, 0, 0])]]⟩ := by
    simp [bootstrapKeysResidues, leveledKeysResidues, kskFamilyResidues, kskResidues, ctResidues,
      polyResidues, P2, rlk, keys]
  have hl : chebBSGSLeafCoeffs P2 1 0 0 cLin = [[0, 1]] := by
    simp only [chebBSGSLeafCoeffs, P2, cLin, List.ofFn_succ, List.ofFn_zero]
    norm_num
  have hdd : bootstrapDiagsResidues diags =
      ⟨[[1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0]],
       [[1, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 0]]⟩ := by decide
  rw [hk, hl, hdd,
    show List.ofFn s_neg.coeffs = [-1, 0, 0, 0] by decide,
    show polyResidues a_x.coeffs = [0, 1, 0, 0] by decide,
    show List.ofFn (0 : Negacyclic ℤ (2 ^ 2)).coeffs = [0, 0, 0, 0] by decide]
  intro heq
  have hct_eq := ckksBootstrapResidues_eq (b := 1) (s := 0) (r := 0) (ℓ_out := 0) (q₀ := 0)
    (top := 2) P2 keys (fun _ _ h => by simp [P2] at h) (fun _ _ => le_rfl) diags cLin
    (encrypt (castPoly s_neg) a_x 0 0)
  have hctin : ctResidues (encrypt (castPoly s_neg) a_x 0 0) = ([0, 1, 0, 0], [0, 1, 0, 0]) := by
    have hs_cast : castPoly (q := 0) s_neg = -1 := by
      ext j
      fin_cases j <;> simp [castPoly, s_neg]
    rw [encrypt_eq, hs_cast, mul_neg, mul_one, map_zero, add_zero, add_zero]
    refine Prod.ext (by decide) ?_
    decide
  have hne : ckksDecryptIntResidues (2 ^ 2) 16 [15, 0, 0, 0]
      (ckksBootstrapResidues (2 ^ 2) 1 0 0 0 0 (bootstrapKeysResidues P2 keys 2)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs P2 1 0 0 cLin)
        (ctResidues (encrypt (castPoly s_neg) a_x 0 0))) ≠ [0, 0, 0, 0] := by
    rw [hk, hl, hdd, hctin]
    decide +kernel
  have hzero : ckksBootstrapDecryptResidues (2 ^ 2) 1 0 0 0 0 (bootstrapKeysResidues P2 keys 2)
      (bootstrapDiagsResidues diags) [[0, 1]] [-1, 0, 0, 0] [0, 1, 0, 0]
      [0, 0, 0, 0] [0, 0, 0, 0] = [0, 0, 0, 0] := by
    rw [hk, hdd]
    decide +kernel
  rw [hct_eq] at hne
  have hs16 : polyResidues (castPoly (q := P2.q 0) s_neg).coeffs = [15, 0, 0, 0] := by
    simp [P2, polyResidues, castPoly, s_neg]
  rw [← hs16, ckksDecryptIntResidues_eq (fun _ => by simp), ← heq] at hne
  rw [hk, hdd] at hzero
  exact hne hzero

-- Boundary collapses at `P.q ℓ_out = 1, top = 0 < ℓ_out = 1` and `m = 0, q₀ = 0, top = 0`.
private example :
    let P1 : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P1.q k) (P1.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let k1 : BootstrapKeys P1 3 1 ⟨2, 1, 1⟩ ⟨2, 1, 1⟩ :=
      ⟨rlk1, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let d1 : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c1 : Fin (2 ^ (0 + 1)) → ℝ := ![0, 0]
    let P0 : LeveledParams 0 :=
      ⟨fun _ => 16, fun _ => by decide, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 2, fun _ => by decide, 1, 1, 1⟩
    let rlk0 (k : ℕ) : KeySwitchKey (2 ^ 0) (P0.q k) (P0.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let k0 : BootstrapKeys P0 2 1 ⟨2, 1, 1⟩ ⟨2, 1, 1⟩ :=
      ⟨rlk0, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let d0 : BootstrapDiags 0 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![0]
    ckksDoubleAngleResidues 2 1 1 (leveledKeysResidues P1 rlk1 0)
      (ctResidues (0 : Ciphertext 2 1)) =
      ctResidues (ckksDoubleAngle P1 rlk1 1 1 0) ∧
    ckksEvalModResidues 2 0 1 0 1 (leveledKeysResidues P1 rlk1 0) (chebBSGSLeafCoeffs P1 0 1 1 c1)
      (ctResidues (0 : Ciphertext 2 1)) = ctResidues (ckksEvalMod P1 rlk1 0 1 0 1 c1 0) ∧
    ckksBootstrapFromRaisedResidues 2 0 1 0 1 (bootstrapKeysResidues P1 k1 0)
      (bootstrapDiagsResidues d1) (chebBSGSLeafCoeffs P1 0 1 1 c1)
      (ctResidues (0 : Ciphertext 2 1)) =
      ctResidues (ckksBootstrapFromRaised (b := 0) (s := 1) (r := 0) (ℓ_out := 1) P1 k1 d1 c1 0) ∧
    ckksBootstrapResidues 2 0 1 0 1 0 (bootstrapKeysResidues P1 k1 0) (bootstrapDiagsResidues d1)
      (chebBSGSLeafCoeffs P1 0 1 1 c1) (ctResidues (0 : Ciphertext 2 0)) =
      ctResidues (ckksBootstrap (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (q₀ := 0)
        P1 k1 d1 c1 0) ∧
    ckksBootstrapDecryptResidues 2 0 1 0 1 0 (bootstrapKeysResidues P1 k1 0)
      (bootstrapDiagsResidues d1) (chebBSGSLeafCoeffs P1 0 1 1 c1)
      (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (polyResidues (0 : Negacyclic (ZMod 0) 2).coeffs)
      (List.ofFn (0 : Negacyclic ℤ 2).coeffs) (List.ofFn (0 : Negacyclic ℤ 2).coeffs) =
      List.ofFn (centerLiftPoly ((ckksBootstrap (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (q₀ := 0)
        P1 k1 d1 c1 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs ∧
    ckksBootstrapResidues 1 0 0 0 1 0 (bootstrapKeysResidues P0 k0 0) (bootstrapDiagsResidues d0)
      (chebBSGSLeafCoeffs P0 0 0 1 c0) (ctResidues (0 : Ciphertext 1 0)) =
      ctResidues (ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 1) (q₀ := 0)
        P0 k0 d0 c0 0) ∧
    ckksBootstrapDecryptResidues 1 0 0 0 1 0 (bootstrapKeysResidues P0 k0 0)
      (bootstrapDiagsResidues d0) (chebBSGSLeafCoeffs P0 0 0 1 c0)
      (List.ofFn (0 : Negacyclic ℤ 1).coeffs) (polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs)
      (List.ofFn (0 : Negacyclic ℤ 1).coeffs) (List.ofFn (0 : Negacyclic ℤ 1).coeffs) =
      List.ofFn (centerLiftPoly ((ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 1) (q₀ := 0)
        P0 k0 d0 c0 (encrypt (q := 0) 0 0 0 0)).phase 0)).coeffs := by
  intro P1 rlk1 k1 d1 c1 P0 rlk0 k0 d0 c0
  exact ⟨ckksDoubleAngleResidues_eq (r := 1) (ℓ := 1) (top := 0)
      P1 rlk1 (fun _ h => absurd rfl h) 0,
    ckksEvalModResidues_eq (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (top := 0)
      P1 rlk1 (fun h => absurd rfl h) c1 0,
    ckksBootstrapFromRaisedResidues_eq (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (top := 0)
      P1 k1 (fun _ h => absurd rfl h) d1 c1 0,
    ckksBootstrapResidues_eq (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (q₀ := 0) (top := 0)
      P1 k1 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h) d1 c1 0,
    ckksBootstrapDecryptResidues_eq (b := 0) (s := 1) (r := 0) (ℓ_out := 1) (q₀ := 0) (top := 0)
      P1 k1 (fun _ h _ => absurd rfl h) (fun _ h => absurd rfl h) d1 c1 0 0 0 0,
    ckksBootstrapResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 1) (q₀ := 0) (top := 0)
      P0 k0 (fun h => absurd rfl h) (fun h => absurd rfl h) d0 c0 0,
    ckksBootstrapDecryptResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 1) (q₀ := 0) (top := 0)
      P0 k0 (fun h => absurd rfl h) (fun h => absurd rfl h) d0 c0 0 0 0 0⟩

-- Boundary agreement at `P.q L_top = 1, q₀ = 0, P.q ℓ_out = 16` on both decrypt theorems
-- (where `modRaise` collapses to zero independently of `q₀`).
private example :
    let Pt : LeveledParams 1 :=
      ⟨fun ℓ => if ℓ = 0 then 16 else 1, fun ℓ => by split_ifs <;> decide,
       fun ℓ => if ℓ = 0 then 16 else 1, fun ℓ => by split_ifs <;> norm_num,
       fun ℓ => by cases ℓ <;> simp,
       2, fun _ => 2, fun ℓ => by split_ifs <;> decide, 1, 1, 1⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (Pt.q k) (Pt.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let keys : BootstrapKeys Pt 1 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
      ⟨rlk, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
    let diags : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
    let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![1 / 2]
    let s1 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 0]
    let a1 : Negacyclic (ZMod 0) (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
    ckksBootstrapDecryptResidues 2 0 0 0 0 0 (bootstrapKeysResidues Pt keys 1)
        (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs Pt 0 0 0 c0)
        (List.ofFn s1.coeffs) (polyResidues a1.coeffs)
        (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs)
        (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) =
      List.ofFn (centerLiftPoly ((ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
        Pt keys diags c0 (encrypt (castPoly s1) a1 0 0)).phase
        (castPoly (q := Pt.q 0) s1))).coeffs ∧
    decode (pow_ne_zero 1 two_ne_zero) (Pt.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksBootstrapDecryptResidues 2 0 0 0 0 0 (bootstrapKeysResidues Pt keys 1)
          (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs Pt 0 0 0 c0)
          (List.ofFn s1.coeffs) (polyResidues a1.coeffs)
          (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs)
          (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero 1 two_ne_zero) (Pt.Δ 0) (castPoly (q := Pt.q 0) s1)
        (ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
          Pt keys diags c0 (encrypt (castPoly s1) a1 0 0)) := by
  intro Pt rlk keys diags c0 s1 a1
  exact ⟨ckksBootstrapDecryptResidues_eq (b := 0) (s := 0) (r := 0) (ℓ_out := 0) (q₀ := 0)
      (top := 1) Pt keys (fun _ _ h => absurd rfl h) (fun _ _ => le_rfl) diags c0 s1 a1 0 0,
    decode_ckksBootstrapDecryptResidues_eq_decrypt (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
      (q₀ := 0) (top := 1) Pt (Pt.Δ 0) keys (fun _ _ _ h => absurd rfl h) (fun _ _ _ => le_rfl)
      diags c0 s1 a1 0 0⟩

-- Boundary agreement at `Δ = 0` with `m = 1, P.q ℓ_out = 16, P.q L_top = 32, q₀ = 0, top = 0`
-- on `decode_ckksBootstrapDecryptResidues_eq_decrypt`.
private example :
    ∃ Pz : LeveledParams 1,
      let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (Pz.q k) (Pz.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
      let keys : BootstrapKeys Pz 1 0 ⟨2, 2, 1⟩ ⟨2, 2, 1⟩ :=
        ⟨rlk, fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩, fun _ => ⟨fun _ => ⟨0, 0⟩⟩⟩
      let diags : BootstrapDiags 1 := ⟨fun _ _ => 0, fun _ _ => 0⟩
      let c0 : Fin (2 ^ (0 + 0)) → ℝ := ![1 / 2]
      let s1 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![-1, 0]
      let a1 : Negacyclic (ZMod 0) (2 ^ 1) := Negacyclic.ofCoeffs ![0, 1]
      decode (pow_ne_zero 1 two_ne_zero) 0 (Negacyclic.ofCoeffs fun i =>
          (ckksBootstrapDecryptResidues 2 0 0 0 0 0 (bootstrapKeysResidues Pz keys 0)
            (bootstrapDiagsResidues diags) (chebBSGSLeafCoeffs Pz 0 0 0 c0)
            (List.ofFn s1.coeffs) (polyResidues a1.coeffs)
            (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs)
            (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs)).getD i.val 0) =
        decrypt (pow_ne_zero 1 two_ne_zero) 0 (castPoly (q := Pz.q 0) s1)
          (ckksBootstrap (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
            Pz keys diags c0 (encrypt (castPoly s1) a1 0 0)) := by
  obtain ⟨Pz, _, _, _, _⟩ := witParams1_exists
  refine ⟨Pz, ?_⟩
  intro rlk keys diags c0 s1 a1
  exact decode_ckksBootstrapDecryptResidues_eq_decrypt (b := 0) (s := 0) (r := 0) (ℓ_out := 0)
    (q₀ := 0) (top := 0) Pz 0 keys (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    diags c0 s1 a1 0 0

end Cslib.Crypto.RLWE.CKKS
