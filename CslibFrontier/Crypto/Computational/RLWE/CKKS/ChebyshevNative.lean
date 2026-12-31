/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Chebyshev
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Chebyshev BSGS Evaluation

Provides full-input native `List ℕ` / `List ℤ` realizations, exact semantic equivalences,
end-to-end decoding and bootstrapping `EvalMod` error-bound bridges, unconditional `@[fun_prop]`
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses, and concrete active/boundary/separation
witnesses for the leveled CKKS Paterson–Stockmeyer Chebyshev evaluator in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean` (background:
[CheonKimKimSong2017, CheonHanKimKimSong2018]):

1. **Leveled key bundle and leaf coefficients** (`CKKSLeveledKeysResidues`,
   `encCKKSLeveledKeysResidues`, `leveledKeysResidues`, `chebBSGSLeafCoeffs`,
   `giantChainResidues`): named `@[ext]` structure with `enc_structure` bundling per-level moduli,
   integer-rounded scales, gadget exponent, gadget lengths, and relinearization keys (since
   `rlk k` has level-dependent `P.q k` and `P.ksLen k`, `kskFamilyResidues` does not apply here).
2. **Scalar, linear-combination, and level-drop operations** (`ckksScalarResidues`,
   `ckksLinCombRescaleResidues`, `ckksDropLevelResidues`, `ckksDropLevelsResidues`): reuse
   `ctAddResidues`, `ctScalarMulResidues`, and `ctModSwitchResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch/Native.lean`.
3. **Iterative bottom-up Chebyshev BSGS stages** (`ckksChebDouble`, `ckksChebBabyStep`,
   `ckksChebBabyTableResidues`, `ckksChebGiantChainResidues`, `ckksChebCombineStep`,
   `ckksChebBSGSResidues`): linear `drop`/`zip`/`flatMap` baby-step doubling rounds capped by
   `maxBaby`, iterative giant-step squaring capped by `maxSteps`, and bottom-up giant-step
   combination via `StreamPasses.pairAdjacent`.
4. **End-to-end pipeline and analytic bridge** (`ckksChebBSGSDecryptResidues`,
   `decode_ckksChebBSGSDecryptResidues_eq_decrypt`, `decode_ckksChebBSGSDecryptResidues_error_le`):
   composes `ckksEncryptResidues`, `ckksChebBSGSResidues`, and `ckksDecryptIntResidues`, chaining
   directly to `CKKS.decrypt_ckksChebBSGS_error_le`.

## Scope

The six registered headline PPT theorems (plus `ckksChebDouble` and `ckksChebCombineStep`) keep only
the ring degree `d` in unary (`encUnary`). Moduli `q`, `q'`, parameters `b`, `s`, `k`, `ℓ`, `keys`,
`leafCoeffs`, signed secret key `s_key` (reduced modulo both `q_{ℓ+b+s+1}` and `q_ℓ` in the decrypt
pipeline), mask `a`, message `m`, error `e`, and ciphertexts use binary encodings (`encNat`,
`encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`). Scalar lists `cs` are also
binary. The three stage helpers
`ckksChebBabyStep`, `ckksChebBabyTableResidues`, and `ckksChebGiantChainResidues` take
caller-supplied unary caps `maxBaby` and `maxSteps`, which are derived from `leafCoeffs` inside
`ckksChebBSGSResidues` so `b`, `s`, and `ℓ` stay binary throughout. `leveledKeysResidues` and
`chebBSGSLeafCoeffs` are noncomputable representation maps passed as precomputed binary inputs
(`leafCoeffs` has `2 ^ s` blocks of length `2 ^ b`, exponential in binary `b` and `s`), so the PPT
bounds are polynomial in their encoded sizes rather than in binary `b`, `s`, or real coefficients.

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
plus level-table bounds `ℓ + 1 ≤ top` (`ckksChebCombineStep_eq`),
`ℓ + r ≤ top` (`ckksDropLevelsResidues_eq`, `ckksChebBabyTableResidues_eq`), `ℓ + (r + 1) ≤ top`
(`ckksChebBabyStep_eq`), `ℓ + s ≤ top` (`ckksChebGiantChainResidues_eq`), `ℓ + s + 1 ≤ top`
(`ckksChebBSGSRec_fold_eq`), and `ℓ + b + s + 1 ≤ top`
(`ckksChebBSGSResidues_eq`, `ckksChebBSGSDecryptResidues_eq`, `decode_*`), and stage cap bounds
`2 ^ r ≤ maxBaby` (`ckksChebBabyTableResidues_eq`), `2 ^ (r + 1) ≤ maxBaby` (`ckksChebBabyStep_eq`),
and `s ≤ maxSteps` (`ckksChebGiantChainResidues_eq`). `decode_ckksChebBSGSDecryptResidues_error_le`
inherits the analytic input and no-wrap-around hypotheses from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`.

The 14 headline theorems (6 `*_eq`, `decode_ckksChebBSGSDecryptResidues_eq_decrypt`,
`decode_ckksChebBSGSDecryptResidues_error_le`, and 6 headline `@[fun_prop]` PPT witnesses) are
registered in `CslibFrontierResults.Entries.CKKSChebyshevNative`. Eleven stage theorems (six `*_eq`
and five PPT) for `ckksChebDouble`, `ckksChebBabyStep`, `ckksChebBabyTableResidues`,
`ckksChebGiantChainResidues`, `ckksChebCombineStep`, and `ckksChebBSGSRec_fold_eq` remain public in
this module. Noise bounds are chained from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean` rather than reproved. Coefficient
synthesis (Remez / Chebyshev interpolation), `ModRaise`, and linear transforms are out of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSLeveledKeysResidues`: named `@[ext]` bundle and encoding for
  leveled CKKS moduli, rounded scales, gadget parameters, and per-level relinearization keys.
* `Cslib.Crypto.RLWE.CKKS.leveledKeysResidues` (noncomputable),
  `Cslib.Crypto.RLWE.CKKS.chebBSGSLeafCoeffs` (noncomputable),
  `Cslib.Crypto.RLWE.CKKS.giantChainResidues`: representation maps from `LeveledParams`, real
  Chebyshev coefficient tables, and `GiantChain` into native residue lists.
* `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelsResidues`: native scalar encryption, linear-combination
  rescaling, and single- or multi-level drops.
* `Cslib.Crypto.RLWE.CKKS.ckksChebDouble`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBabyStep`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBabyTableResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebGiantChainResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebCombineStep`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSDecryptResidues`: Chebyshev doubling step, bottom-up
  baby-step round and table, giant-step chain, giant-step combine round, full Chebyshev BSGS
  evaluator, and encrypt-evaluate-decrypt pipeline.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksScalarResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksLinCombRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDropLevelsResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebDouble_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBabyStep_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBabyTableResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebGiantChainResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebCombineStep_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSRec_fold_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSDecryptResidues_eq`: exact semantic equivalences against
  `CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksChebBSGSDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksChebBSGSDecryptResidues_error_le`: end-to-end decoding
  equivalence and error bound against `CKKS.decrypt` and `CKKS.decrypt_ckksChebBSGS_error_le`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksScalarResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksLinCombRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDropLevelsResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebDouble`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBabyStep`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBabyTableResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebGiantChainResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebCombineStep`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBSGSResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksChebBSGSDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary on headline theorems, and
  `maxBaby`/`maxSteps` are derived from `leafCoeffs` inside `ckksChebBSGSResidues`).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.ForMathlib.Polynomial.Chebyshev Turing.MultiTapeTM

/-! ### 1. Leveled Key Bundle, Representation Maps, and Native Operations -/

/-- Named residue-list bundle of leveled CKKS moduli, integer-rounded scaling factors, gadget
exponent, gadget lengths, and per-level relinearization keys. -/
@[ext] structure CKKSLeveledKeysResidues where
  /-- Ciphertext moduli `[q 0, ..., q top]`. -/
  qs : List ℕ
  /-- Integer-rounded scaling factors `[round (Δ 0), ..., round (Δ top)]`. -/
  deltas : List ℤ
  /-- Base exponent `b` of the `2 ^ b` key-switching gadget. -/
  b : ℕ
  /-- Gadget digit counts `[ksLen 0, ..., ksLen top]`. -/
  ksLens : List ℕ
  /-- Per-level relinearization keys `[kskResidues (rlk 0), ..., kskResidues (rlk top)]`. -/
  rlks : List (List (List ℕ × List ℕ))
  deriving DecidableEq

/-- Binary encoding of `CKKSLeveledKeysResidues` via `enc_structure`. -/
enc_structure encCKKSLeveledKeysResidues : CKKSLeveledKeysResidues where
  qs : (encList encNat), deltas : (encList encIntBin), b : encNat,
  ksLens : (encList encNat), rlks : (encList encKeySwitchKeyResidues)

/-- Canonical `CKKSLeveledKeysResidues` representation of leveled parameters `P` and
relinearization keys `rlk` up through level `top`. -/
@[expose] noncomputable def leveledKeysResidues {m : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (top : ℕ) :
    CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin (top + 1) => P.q k.val
  deltas := List.ofFn fun k : Fin (top + 1) => round (P.Δ k.val)
  b := P.b
  ksLens := List.ofFn fun k : Fin (top + 1) => P.ksLen k.val
  rlks := List.ofFn fun k : Fin (top + 1) => kskResidues (rlk k.val)

/-- Pre-encoded integer-rounded leaf coefficient blocks for `ckksChebBSGS` in left-to-right
(`chebQuot`, then `chebRem`) order, producing `2 ^ s` blocks of length `2 ^ b`. -/
@[expose] noncomputable def chebBSGSLeafCoeffs {m : ℕ} (P : LeveledParams m) (b : ℕ) :
    (s ℓ : ℕ) → (Fin (2 ^ (b + s)) → ℝ) → List (List ℤ)
  | 0, ℓ, c =>
      [List.ofFn fun i : Fin (2 ^ b) => round (P.Δ (ℓ + 1) * c (Fin.cast (by rw [add_zero]) i))]
  | s + 1, ℓ, c =>
      let c' : Fin (2 * 2 ^ (b + s)) → ℝ :=
        fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      chebBSGSLeafCoeffs P b s (ℓ + 1) (chebQuot (2 ^ (b + s)) c') ++
        chebBSGSLeafCoeffs P b s (ℓ + 1) (chebRem (2 ^ (b + s)) c')

/-- Extract the native residue-list representation of each ciphertext in a `GiantChain`. -/
@[expose] def giantChainResidues {m : ℕ} {P : LeveledParams m} :
    {s ℓ : ℕ} → GiantChain P ℓ s → List (List ℕ × List ℕ)
  | 0, _, .nil _ => []
  | _ + 1, _, .cons hd tl => ctResidues hd :: giantChainResidues tl

/-- Native trivial noiseless-mask CKKS scalar encryption matching `CKKS.ckksScalar`. -/
@[expose] def ckksScalarResidues (d q : ℕ) (c : ℤ) : List ℕ × List ℕ :=
  if d = 0 then ([], [])
  else (List.replicate d 0, (c % (q : ℤ)).toNat :: List.replicate (d - 1) 0)

/-- Native real-scalar linear combination and rescaling matching `CKKS.ckksLinCombRescale`,
reusing `ctScalarMulResidues`, `ctAddResidues`, and `ctModSwitchResidues`. -/
@[expose] def ckksLinCombRescaleResidues (d q q' : ℕ) (cs : List ℤ)
    (cts : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  if q = 0 then (List.replicate d 0, List.replicate d 0)
  else
    let acc := (cs.zip cts).foldl (fun acc p =>
      ctAddResidues q acc (ctScalarMulResidues q p.1 p.2))
      (List.replicate d 0, List.replicate d 0)
    ctModSwitchResidues q q' acc

/-- Native single-level drop matching `CKKS.ckksDropLevel`. -/
@[expose] def ckksDropLevelResidues (d q q' : ℕ) (delta : ℤ) (ct : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  ckksLinCombRescaleResidues d q q' [delta] [ct]

/-- Native multi-level drop matching `CKKS.ckksDropLevels`, clamping step count to
`min k keys.qs.length` so `k` remains binary. -/
@[expose] def ckksDropLevelsResidues (d k ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let steps := min k keys.qs.length
  (List.range steps).foldl (fun acc i =>
    let lvl := ℓ + steps - 1 - i
    ckksDropLevelResidues d (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0)
      (keys.deltas.getD (lvl + 1) 0) acc) ct

/-- Native Chebyshev doubling step `2 * h ^ 2 - 1` followed by rescaling from `q_hi` to `q_lo`. -/
@[expose] def ckksChebDouble (d q_hi q_lo b ℓ_ks : ℕ) (delta_lo : ℤ)
    (rlk : List (List ℕ × List ℕ)) (h : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let t := ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk h h
  ctSubResidues q_lo (ctAddResidues q_lo t t) (ckksScalarResidues d q_lo delta_lo)

/-- One linear doubling round of the bottom-up Chebyshev baby-step table at level `ℓ`, dropping
entries `1 ..` from level `ℓ + 1` and extending via `T_{2n-1} = 2 T_n T_{n-1} - T_1` and
`T_{2n} = 2 T_n^2 - 1`, capped to length `maxBaby + 1`. -/
@[expose] def ckksChebBabyStep (d lvl maxBaby : ℕ) (keys : CKKSLeveledKeysResidues)
    (prev : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  let zero := (List.replicate d 0, List.replicate d 0)
  let q_hi := keys.qs.getD (lvl + 1) 0
  let q_lo := keys.qs.getD lvl 0
  let d_hi := keys.deltas.getD (lvl + 1) 0
  let d_lo := keys.deltas.getD lvl 0
  let rlk := keys.rlks.getD (lvl + 1) []
  let ksL := keys.ksLens.getD (lvl + 1) 0
  let dropped := ckksScalarResidues d q_lo d_lo ::
    (prev.drop 1).map (ckksDropLevelResidues d q_hi q_lo d_hi)
  let upper := if prev.length ≤ 2 then
      [ckksChebDouble d q_hi q_lo keys.b ksL d_lo rlk (prev.getD 1 zero)]
    else
      let x1 := ckksDropLevelResidues d q_hi q_lo d_hi (prev.getD 1 zero)
      let hi := prev.drop ((prev.length - 1) / 2)
      (hi.zip (hi.drop 1)).flatMap fun p =>
        let t := ckksMulRescaleResidues d q_hi q_lo keys.b ksL rlk p.2 p.1
        [ctSubResidues q_lo (ctAddResidues q_lo t t) x1,
         ckksChebDouble d q_hi q_lo keys.b ksL d_lo rlk p.2]
  (dropped ++ upper).take (maxBaby + 1)

/-- Bottom-up native Chebyshev baby-step table `[T_0(x), ..., T_{2 ^ b}(x)]` at level `ℓ`,
running `min b maxBaby` linear doubling rounds capped to length `maxBaby + 1`. -/
@[expose] def ckksChebBabyTableResidues (d b ℓ maxBaby : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct_x : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let steps := min b maxBaby
  let tbl0 := [ckksScalarResidues d (keys.qs.getD (ℓ + steps) 0) (keys.deltas.getD (ℓ + steps) 0),
    ct_x]
  (List.range steps).foldl (fun prev i => ckksChebBabyStep d (ℓ + steps - 1 - i) maxBaby keys prev)
    tbl0

/-- Iterative native giant-step chain matching `giantChainResidues (buildGiantChain ...)`,
running `min s maxSteps` steps so `s` remains binary. -/
@[expose] def ckksChebGiantChainResidues (d s ℓ maxSteps : ℕ) (keys : CKKSLeveledKeysResidues)
    (g : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  let steps := min s maxSteps
  if steps = 0 then []
  else
    let zero := (List.replicate d 0, List.replicate d 0)
    (List.range (steps - 1)).foldl (fun acc i =>
      let lvl := ℓ + steps - 1 - i
      ckksChebDouble d (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0) keys.b
        (keys.ksLens.getD (lvl + 1) 0) (keys.deltas.getD lvl 0) (keys.rlks.getD (lvl + 1) [])
        (acc.getD 0 zero) :: acc) [g]

/-- One bottom-up Paterson–Stockmeyer giant-step combination round, pairing consecutive
ciphertexts `(qCt, rCt)` as `mulRescale giant qCt + dropLevel rCt` and decrementing the level. -/
@[expose] def ckksChebCombineStep (d : ℕ) (keys : CKKSLeveledKeysResidues)
    (st : List (List ℕ × List ℕ) × ℕ) (giant : List ℕ × List ℕ) :
    List (List ℕ × List ℕ) × ℕ :=
  let lvl := st.2
  let lvl' := lvl - 1
  let q_hi := keys.qs.getD lvl 0
  let q_lo := keys.qs.getD lvl' 0
  let d_hi := keys.deltas.getD lvl 0
  let rlk := keys.rlks.getD lvl []
  let ksL := keys.ksLens.getD lvl 0
  let cur' := pairAdjacent (fun qCt rCt =>
    ctAddResidues q_lo (ckksMulRescaleResidues d q_hi q_lo keys.b ksL rlk giant qCt)
      (ckksDropLevelResidues d q_hi q_lo d_hi rCt)) st.1
  (cur', lvl')

/-- Native leveled CKKS Paterson–Stockmeyer Chebyshev BSGS evaluator matching `CKKS.ckksChebBSGS`,
pairing giant-step subtrees bottom-up with `StreamPasses.pairAdjacent`. -/
@[expose] def ckksChebBSGSResidues (d b s ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (leafCoeffs : List (List ℤ)) (ct_x : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let maxBaby := (leafCoeffs.getD 0 []).length
  let maxSteps := leafCoeffs.length
  let zero := (List.replicate d 0, List.replicate d 0)
  let tbl := ckksChebBabyTableResidues d b (ℓ + s + 1) maxBaby keys ct_x
  let baby := tbl.take maxBaby
  let g0 := ckksDropLevelResidues d (keys.qs.getD (ℓ + s + 1) 0) (keys.qs.getD (ℓ + s) 0)
    (keys.deltas.getD (ℓ + s + 1) 0) (tbl.getD maxBaby zero)
  let giants := ckksChebGiantChainResidues d s ℓ maxSteps keys g0
  let cur0 := leafCoeffs.map fun leaf =>
    ckksLinCombRescaleResidues d (keys.qs.getD (ℓ + s + 1) 0) (keys.qs.getD (ℓ + s) 0) leaf baby
  (giants.reverse.foldl (ckksChebCombineStep d keys) (cur0, ℓ + s)).1.getD 0 zero

/-- End-to-end native CKKS encrypt → Chebyshev BSGS → centered integer decrypt pipeline, taking a
signed secret key `s_key` and reducing it modulo both input and output level moduli. -/
@[expose] def ckksChebBSGSDecryptResidues (d b s ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (leafCoeffs : List (List ℤ)) (s_key : List ℤ) (a : List ℕ) (m e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + b + s + 1) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a m e
  let out := ckksChebBSGSResidues d b s ℓ keys leafCoeffs ct
  ckksDecryptIntResidues d q_out s_out out

/-! ### 2. Exact Semantic Equivalences and Analytic Bridges -/

private theorem leveledKeys_qs_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).qs.getD k 0 = P.q k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

private theorem leveledKeys_deltas_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).deltas.getD k 0 = round (P.Δ k) :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

private theorem leveledKeys_ksLens_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).ksLens.getD k 0 = P.ksLen k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

private theorem leveledKeys_rlks_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).rlks.getD k [] = kskResidues (rlk k) :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) []

private theorem leveledKeys_step_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hℓ : ℓ + 1 ≤ top) :
    let K := leveledKeysResidues P rlk top
    K.qs.getD (ℓ + 1) 0 = P.q (ℓ + 1) ∧ K.qs.getD ℓ 0 = P.q ℓ ∧
      K.deltas.getD (ℓ + 1) 0 = round (P.Δ (ℓ + 1)) ∧ K.deltas.getD ℓ 0 = round (P.Δ ℓ) ∧
      K.rlks.getD (ℓ + 1) [] = kskResidues (rlk (ℓ + 1)) ∧ K.ksLens.getD (ℓ + 1) 0 = P.ksLen (ℓ + 1)
    :=
  ⟨leveledKeys_qs_getD P rlk hℓ, leveledKeys_qs_getD P rlk (by omega),
   leveledKeys_deltas_getD P rlk hℓ, leveledKeys_deltas_getD P rlk (by omega),
   leveledKeys_rlks_getD P rlk hℓ, leveledKeys_ksLens_getD P rlk hℓ⟩

private theorem ctResidues_cast {m : ℕ} {P : LeveledParams m} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ = ℓ₂)
    (ct : Ciphertext (2 ^ m) (P.q ℓ₁)) :
    ctResidues (congrArg P.q h ▸ ct) = ctResidues ct := by
  subst h
  rfl

private theorem foldl_range_congr {α : Type} (n : ℕ) (init : α) (f g : α → ℕ → α)
    (h : ∀ acc i, i < n → f acc i = g acc i) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, List.foldl_nil,
      ih init (fun acc i hi => h acc i (Nat.lt_succ_of_lt hi)), h _ n (Nat.lt_succ_self n)]

private theorem chebBSGSLeafCoeffs_len {m : ℕ} (P : LeveledParams m) (b : ℕ) :
    ∀ (s ℓ : ℕ) (c : Fin (2 ^ (b + s)) → ℝ),
      (chebBSGSLeafCoeffs P b s ℓ c).length = 2 ^ s
  | 0, _, _ => rfl
  | s + 1, ℓ, c => by
      simp only [chebBSGSLeafCoeffs, List.length_append, chebBSGSLeafCoeffs_len P b s (ℓ + 1),
        pow_succ']
      omega

private theorem chebBSGSLeafCoeffs_getD0_len {m : ℕ} (P : LeveledParams m) (b : ℕ) :
    ∀ (s ℓ : ℕ) (c : Fin (2 ^ (b + s)) → ℝ),
      ((chebBSGSLeafCoeffs P b s ℓ c).getD 0 []).length = 2 ^ b
  | 0, _, _ => by simp [chebBSGSLeafCoeffs]
  | s + 1, ℓ, c => by
      dsimp only [chebBSGSLeafCoeffs]
      have hpos : 0 < (chebBSGSLeafCoeffs P b s (ℓ + 1) (chebQuot (2 ^ (b + s))
          (fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)))).length := by
        rw [chebBSGSLeafCoeffs_len]
        exact Nat.two_pow_pos s
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
      exact chebBSGSLeafCoeffs_getD0_len P b s (ℓ + 1) _

private theorem map_emod_polyResidues {d q : ℕ} [NeZero q] (s : Negacyclic ℤ d) :
    (List.ofFn s.coeffs).map (fun c : ℤ => (c % (q : ℤ)).toNat) =
      polyResidues (castPoly (q := q) s).coeffs := by
  rw [List.map_ofFn, polyResidues]
  exact congrArg List.ofFn <| funext fun i => by
    simp only [Function.comp_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
    rw [← ZMod.val_intCast, Int.toNat_natCast]

/-- `ckksScalarResidues` agrees with `ctResidues (CKKS.ckksScalar P ℓ a)` for all `m, ℓ : ℕ`. -/
theorem ckksScalarResidues_eq {m ℓ : ℕ} (P : LeveledParams m) (a : ℝ) :
    ckksScalarResidues (2 ^ m) (P.q ℓ) (round (P.Δ ℓ * a)) =
      ctResidues (ckksScalar P ℓ a) := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  have hne : (2 ^ m : ℕ) ≠ 0 := pow_ne_zero m two_ne_zero
  simp only [ckksScalarResidues, hne, ↓reduceIte, ckksScalar, ctResidues]
  refine Prod.ext (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues])
    (List.ext_getElem (by
      have := Nat.two_pow_pos m
      simp only [polyResidues, List.length_cons, List.length_replicate, List.length_ofFn]
      omega) fun i hi _ => ?_)
  simp only [polyResidues, List.getElem_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Negacyclic.coeffs_one]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, ↓reduceIte, mul_one]
    rw [← ZMod.val_intCast, Int.toNat_natCast]
  | succ _ =>
    simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.succ_ne_zero, ↓reduceIte,
      mul_zero, ZMod.val_zero]

/-- `ckksLinCombRescaleResidues` agrees with `ctResidues (CKKS.ckksLinCombRescale P ℓ c cts)`
for all `m, N, ℓ : ℕ` (including `N = 0`). -/
theorem ckksLinCombRescaleResidues_eq {m N ℓ : ℕ} (P : LeveledParams m)
    (c : Fin N → ℝ) (cts : Fin N → Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksLinCombRescaleResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ)
        (List.ofFn fun i => round (P.Δ (ℓ + 1) * c i))
        (List.ofFn fun i => ctResidues (cts i)) =
      ctResidues (ckksLinCombRescale P ℓ c cts) := by
  have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
  have hgen : ∀ (pairs : List (ℤ × Ciphertext (2 ^ m) (P.q (ℓ + 1))))
      (acc : Ciphertext (2 ^ m) (P.q (ℓ + 1))),
      (pairs.map fun p => (p.1, ctResidues p.2)).foldl
        (fun a p => ctAddResidues (P.q (ℓ + 1)) a (ctScalarMulResidues (P.q (ℓ + 1)) p.1 p.2))
        (ctResidues acc) =
      ctResidues (pairs.foldl (fun a p => a + (p.1 : ZMod (P.q (ℓ + 1))) • p.2) acc) := by
    intro pairs
    induction pairs with
    | nil =>
      intro _
      rfl
    | cons _ _ ih =>
      intro _
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ctScalarMulResidues_eq,
        ctAddResidues_eq]
      exact ih _
  have hzip : (List.ofFn fun i : Fin N => round (P.Δ (ℓ + 1) * c i)).zip
      (List.ofFn fun i : Fin N => ctResidues (cts i)) =
      (List.ofFn fun i : Fin N => (round (P.Δ (ℓ + 1) * c i), cts i)).map
        fun p => (p.1, ctResidues p.2) := by
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    rfl
  have hsum : (List.ofFn fun i : Fin N => (round (P.Δ (ℓ + 1) * c i), cts i)).foldl
      (fun a p => a + (p.1 : ZMod (P.q (ℓ + 1))) • p.2) 0 =
      ⟨∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).mask,
       ∑ i : Fin N, (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • (cts i).body⟩ := by
    rw [List.foldl_ofFn]
    have hrec : ∀ (k : ℕ) (f : Fin k → Ciphertext (2 ^ m) (P.q (ℓ + 1))),
        Fin.foldl k (fun a i => a + f i) 0 = ⟨∑ i, (f i).mask, ∑ i, (f i).body⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Ciphertext.ext (by simp) (by simp)
      | succ k ih =>
        intro f
        rw [Fin.foldl_succ_last, ih]
        exact Ciphertext.ext (by simp [Fin.sum_univ_castSucc]) (by simp [Fin.sum_univ_castSucc])
    exact hrec N fun i => (round (P.Δ (ℓ + 1) * c i) : ZMod (P.q (ℓ + 1))) • cts i
  have hzero : (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
      ctResidues (0 : Ciphertext (2 ^ m) (P.q (ℓ + 1))) := ctResidues_zero.symm
  rw [ckksLinCombRescaleResidues, ite_eq_right (P.q_pos (ℓ + 1)).ne', hzip, hzero, hgen, hsum,
    ctModSwitchResidues_eq]
  exact Prod.ext
    (congrArg (fun p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m) => polyResidues p.coeffs)
      (by
        ext i
        simp [ckksLinCombRescale, rescale_mask_coeffs, polyModSwitch_coeffs]))
    (congrArg (fun p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m) => polyResidues p.coeffs)
      (by
        ext i
        simp [ckksLinCombRescale, rescale_body_coeffs, polyModSwitch_coeffs]))

/-- `ckksDropLevelResidues` agrees with `ctResidues (CKKS.ckksDropLevel P ℓ ct)` for all
`m, ℓ : ℕ`. -/
theorem ckksDropLevelResidues_eq {m ℓ : ℕ} (P : LeveledParams m)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksDropLevelResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) (round (P.Δ (ℓ + 1))) (ctResidues ct) =
      ctResidues (ckksDropLevel P ℓ ct) := by
  have h := ckksLinCombRescaleResidues_eq P (fun _ : Fin 1 => (1 : ℝ)) (fun _ => ct)
  simpa only [ckksDropLevelResidues, ckksDropLevel, List.ofFn_succ, List.ofFn_zero, mul_one] using h

/-- `ckksDropLevelsResidues` agrees with `ctResidues (CKKS.ckksDropLevels P r ℓ ct)` for all
`m, r, ℓ, top : ℕ` with `ℓ + r ≤ top`. -/
theorem ckksDropLevelsResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + r ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksDropLevelsResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct) =
      ctResidues (ckksDropLevels P r ℓ ct) := by
  have hmin (k : ℕ) (hk : ℓ + k ≤ top) : min k (leveledKeysResidues P rlk top).qs.length = k := by
    simp only [leveledKeysResidues, List.length_ofFn]
    omega
  induction r with
  | zero =>
    rw [ckksDropLevelsResidues, hmin 0 htop]
    rfl
  | succ r ih =>
    rw [ckksDropLevelsResidues, hmin (r + 1) htop]
    dsimp only
    have hrange : List.range (r + 1) = 0 :: (List.range r).map (· + 1) :=
      List.ext_getElem (by simp) fun i _ _ => by
        cases i <;> simp
    rw [hrange, List.foldl_cons, List.foldl_map]
    have hlvl0 : ℓ + (r + 1) - 1 - 0 = ℓ + r := by omega
    rw [hlvl0, leveledKeys_qs_getD P rlk (by omega : ℓ + r + 1 ≤ top),
      leveledKeys_qs_getD P rlk (by omega : ℓ + r ≤ top),
      leveledKeys_deltas_getD P rlk (by omega : ℓ + r + 1 ≤ top),
      ckksDropLevelResidues_eq]
    rw [foldl_range_congr r _ _ _ fun acc i _ => by
      rw [show ℓ + (r + 1) - 1 - (i + 1) = ℓ + r - 1 - i by omega]]
    have hih := ih (by omega) (ckksDropLevel P (ℓ + r) ct)
    rw [ckksDropLevelsResidues, hmin r (by omega)] at hih
    dsimp only at hih
    rw [ckksDropLevels]
    exact hih

/-- One call to `ckksChebDouble` computes `2 * mulRescale P rlk ℓ h h - ckksScalar P ℓ 1`. -/
theorem ckksChebDouble_eq {m ℓ : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (h : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksChebDouble (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) P.b (P.ksLen (ℓ + 1)) (round (P.Δ ℓ))
        (kskResidues (rlk (ℓ + 1))) (ctResidues h) =
      let t := mulRescale P rlk ℓ h h
      ctResidues ((t + t) - ckksScalar P ℓ 1) := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  dsimp only [ckksChebDouble]
  rw [ckksMulRescaleResidues_eq, show round (P.Δ ℓ) = round (P.Δ ℓ * 1) by simp,
    ckksScalarResidues_eq, ctAddResidues_eq, ctSubResidues_eq]
  rfl

/-- One call to `ckksChebBabyStep` advances the residue baby-step table from radius `2 ^ r` at
level `ℓ + 1` to radius `2 ^ (r + 1)` at level `ℓ`. -/
theorem ckksChebBabyStep_eq {m r ℓ maxBaby top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + (r + 1) ≤ top) (hmax : 2 ^ (r + 1) ≤ maxBaby)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1)))) :
    ckksChebBabyStep (2 ^ m) ℓ maxBaby (leveledKeysResidues P rlk top)
        (List.ofFn fun n : Fin (2 ^ r + 1) =>
          ctResidues (ckksBabyTable P rlk r (ℓ + 1)
            (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct_x) n.val (Nat.lt_succ_iff.mp n.isLt))) =
      List.ofFn fun n : Fin (2 ^ (r + 1) + 1) =>
        ctResidues (ckksBabyTable P rlk (r + 1) ℓ ct_x n.val (Nat.lt_succ_iff.mp n.isLt)) := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  let ctPrev n (hn : n ≤ 2 ^ r) :=
    ckksBabyTable P rlk r (ℓ + 1) (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct_x) n hn
  let prev := List.ofFn fun n : Fin (2 ^ r + 1) => ctResidues (ctPrev n.val (by omega))
  have hdrop : (ckksScalarResidues (2 ^ m) (P.q ℓ) (round (P.Δ ℓ)) :: (prev.drop 1).map
      (ckksDropLevelResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) (round (P.Δ (ℓ + 1))))) =
      List.ofFn fun n : Fin (2 ^ r + 1) =>
        ctResidues (ckksBabyTable P rlk (r + 1) ℓ ct_x n.val (by omega)) :=
    List.ext_getElem (by simp [prev]) fun i hi _ => match i with
      | 0 => by simp [ckksBabyTable, show round (P.Δ ℓ) = round (P.Δ ℓ * 1) by simp,
          ckksScalarResidues_eq]
      | i' + 1 => by
        have := Nat.lt_of_succ_lt_succ (by simpa [prev] using hi)
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_drop, List.getElem_ofFn,
          prev, ckksDropLevelResidues_eq, ckksBabyTable, Nat.succ_ne_zero,
          show i' + 1 ≤ 2 ^ r by omega, ↓reduceIte, ↓reduceDIte, ctPrev, Nat.add_comm 1 i']
  obtain ⟨hq1, hq0, hd1, hd0, hrlk, hks⟩ := leveledKeys_step_eq P rlk (by omega : ℓ + 1 ≤ top)
  dsimp only [ckksChebBabyStep]
  rw [hq1, hq0, hd1, hd0, hrlk, hks, show (leveledKeysResidues P rlk top).b = P.b from rfl, hdrop]
  cases r with
  | zero =>
    rw [ite_eq_left (by simp), List.getD_ofFn_of_lt _ (by decide) _,
      List.take_of_length_le (by simpa using hmax)]
    exact List.ext_getElem (by simp) fun i _ _ => match i with
      | 0 | 1 => by simp [ckksBabyTable]
      | 2 => (List.getElem_append_right (by simp)).trans (by
          conv_rhs => unfold ckksBabyTable
          simpa [ckksBabyTable, ctPrev] using ckksChebDouble_eq P rlk ct_x)
  | succ r' =>
    have ⟨hpow, _⟩ : 2 ^ (r' + 1) = 2 * 2 ^ r' ∧ 0 < 2 ^ r' := ⟨pow_succ' 2 r', Nat.two_pow_pos r'⟩
    rw [List.length_ofFn, ite_eq_right (by omega),
      show (2 ^ (r' + 1) + 1 - 1) / 2 = 2 ^ r' by omega, List.take_of_length_le (by
        rw [pow_succ, hpow] at hmax
        simp [List.length_flatMap, hpow]
        omega)]
    refine List.ext_getElem (by
      simp [List.length_flatMap, hpow, pow_succ]
      omega) fun i hi _ => ?_
    by_cases hle : i < 2 ^ (r' + 1) + 1
    · exact (List.getElem_append_left (by simpa using hle)).trans (by simp only [List.getElem_ofFn])
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hle)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      set j := i - (2 ^ (r' + 1) + 1)
      rw [← Option.some_inj, ← List.getElem?_eq_getElem]
      conv_lhs => rw [show i - (2 ^ (r' + 1) + 1) = j / 2 * 2 + j % 2 by omega]
      rw [List.getElem?_flatMap_mul_add _ _ 2 (fun _ _ => rfl) (by
        simp [List.length_flatMap, hpow] at hi ⊢
        omega) (Nat.mod_lt _ (by decide))]
      conv_rhs => unfold ckksBabyTable
      simp only [List.getElem_zip, List.getElem_drop, List.getElem_ofFn,
        show i ≠ 0 by omega, show ¬ i ≤ 2 ^ (r' + 1) by omega,
        show 2 ^ r' + (1 + j / 2) = 2 ^ r' + j / 2 + 1 by omega, ↓reduceIte, ↓reduceDIte]
      rcases Nat.mod_two_eq_zero_or_one j with hm | hm
      · simp [hm, ckksMulRescaleResidues_eq, ckksDropLevelResidues_eq, ctAddResidues_eq,
          ctSubResidues_eq, mulRescale, show ¬ i % 2 = 0 by omega,
          show i / 2 = 2 ^ r' + j / 2 by omega]
      · simp only [hm, List.getElem?_cons_succ, List.getElem?_cons_zero,
          show i % 2 = 0 by omega, show i / 2 = 2 ^ r' + j / 2 + 1 by omega]
        exact congrArg some (ckksChebDouble_eq P rlk _)

/-- `ckksChebBabyTableResidues` computes `[ctResidues (ckksBabyTable ... n) | n ≤ 2 ^ r]` for all
`m, r, ℓ, maxBaby, top : ℕ` with `ℓ + r ≤ top` and `2 ^ r ≤ maxBaby`. -/
theorem ckksChebBabyTableResidues_eq {m r ℓ maxBaby top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + r ≤ top) (hmax : 2 ^ r ≤ maxBaby)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksChebBabyTableResidues (2 ^ m) r ℓ maxBaby (leveledKeysResidues P rlk top)
        (ctResidues ct_x) =
      List.ofFn fun n : Fin (2 ^ r + 1) =>
        ctResidues (ckksBabyTable P rlk r ℓ ct_x n.val (Nat.lt_succ_iff.mp n.isLt)) := by
  have hmin (k : ℕ) (hk : 2 ^ k ≤ maxBaby) : min k maxBaby = k :=
    Nat.min_eq_left ((Nat.lt_two_pow_self (n := k)).le.trans hk)
  induction r generalizing ℓ with
  | zero =>
    rw [ckksChebBabyTableResidues, hmin 0 hmax]
    simp only [List.range_zero, List.foldl_nil, add_zero,
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      leveledKeys_deltas_getD P rlk (by omega : ℓ ≤ top),
      show round (P.Δ ℓ) = round (P.Δ ℓ * 1) by simp, ckksScalarResidues_eq]
    exact List.ext_getElem (by simp) fun i _ _ => by match i with | 0 | 1 => simp [ckksBabyTable]
  | succ r ih =>
    rw [ckksChebBabyTableResidues, hmin (r + 1) hmax]
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcast : ℓ + (r + 1) = (ℓ + 1) + r := Nat.add_right_comm ℓ r 1
    have hm := (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)).trans hmax
    have hprev := ih (ℓ := ℓ + 1) (by omega) hm (congrArg P.q hcast ▸ ct_x)
    rw [ckksChebBabyTableResidues, hmin r hm] at hprev
    have harg : [ckksScalarResidues (2 ^ m)
        ((leveledKeysResidues P rlk top).qs.getD (ℓ + (r + 1)) 0)
        ((leveledKeysResidues P rlk top).deltas.getD (ℓ + (r + 1)) 0), ctResidues ct_x] =
      [ckksScalarResidues (2 ^ m) ((leveledKeysResidues P rlk top).qs.getD ((ℓ + 1) + r) 0)
        ((leveledKeysResidues P rlk top).deltas.getD ((ℓ + 1) + r) 0),
        ctResidues (congrArg P.q hcast ▸ ct_x)] :=
      congrArg₂ (fun a b => [a, b])
        (congrArg₂ (ckksScalarResidues (2 ^ m)) (by rw [hcast]) (by rw [hcast]))
        (ctResidues_cast hcast ct_x).symm
    change ckksChebBabyStep (2 ^ m) (ℓ + (r + 1) - 1 - r) maxBaby (leveledKeysResidues P rlk top)
      ((List.range r).foldl (fun prev i => ckksChebBabyStep (2 ^ m) (ℓ + (r + 1) - 1 - i) maxBaby
        (leveledKeysResidues P rlk top) prev) _) = _
    rw [harg, foldl_range_congr r _ _ _ (fun acc i _ => by
      rw [show ℓ + (r + 1) - 1 - i = (ℓ + 1) + r - 1 - i by omega]),
      show ℓ + (r + 1) - 1 - r = ℓ by omega]
    exact (congrArg (ckksChebBabyStep (2 ^ m) ℓ maxBaby _) hprev).trans
      (ckksChebBabyStep_eq P rlk htop hmax ct_x)

/-- `ckksChebGiantChainResidues` agrees with `giantChainResidues (buildGiantChain P rlk s ℓ g)`
for all `m, s, ℓ, maxSteps, top : ℕ` with `ℓ + s ≤ top` and `s ≤ maxSteps`. -/
theorem ckksChebGiantChainResidues_eq {m s ℓ maxSteps top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + s ≤ top) (hmax : s ≤ maxSteps)
    (g : Ciphertext (2 ^ m) (P.q (ℓ + s))) :
    ckksChebGiantChainResidues (2 ^ m) s ℓ maxSteps (leveledKeysResidues P rlk top)
        (ctResidues g) =
      giantChainResidues (buildGiantChain P rlk s ℓ g) := by
  rw [ckksChebGiantChainResidues, Nat.min_eq_left hmax]
  dsimp only
  induction s generalizing ℓ with
  | zero => simp [buildGiantChain, giantChainResidues]
  | succ s ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases s with
    | zero => simp [buildGiantChain, giantChainResidues]
    | succ s' =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrec := ih (ℓ := ℓ + 1) (by omega) (by omega)
        (congrArg P.q (Nat.add_right_comm ℓ (s' + 1) 1) ▸ g)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
      have hfold : (List.range s').foldl (fun acc i =>
          let lvl := ℓ + (s' + 2) - 1 - i
          let keys := leveledKeysResidues P rlk top
          let h := acc.getD 0 (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
          ckksChebDouble (2 ^ m) (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0) keys.b
            (keys.ksLens.getD (lvl + 1) 0) (keys.deltas.getD lvl 0) (keys.rlks.getD (lvl + 1) [])
            h :: acc) [ctResidues g] =
          giantChainResidues (buildGiantChain P rlk (s' + 1) (ℓ + 1)
            (congrArg P.q (Nat.add_right_comm ℓ (s' + 1) 1) ▸ g)) := by
        rw [← hrec, ← ctResidues_cast (P := P) (Nat.add_right_comm ℓ (s' + 1) 1) g]
        exact foldl_range_congr s' _ _ _ fun acc i _ => by
          simp only [show ℓ + (s' + 2) - 1 - i = (ℓ + 1) + (s' + 1) - 1 - i by omega]
      change (let lvl := ℓ + (s' + 2) - 1 - s'
        let keys := leveledKeysResidues P rlk top
        let init := (List.range s').foldl (fun acc i =>
          let lvl := ℓ + (s' + 2) - 1 - i
          let keys := leveledKeysResidues P rlk top
          let h := acc.getD 0 (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
          ckksChebDouble (2 ^ m) (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0) keys.b
            (keys.ksLens.getD (lvl + 1) 0) (keys.deltas.getD lvl 0) (keys.rlks.getD (lvl + 1) [])
            h :: acc) [ctResidues g]
        let h := init.getD 0 (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
        ckksChebDouble (2 ^ m) (keys.qs.getD (lvl + 1) 0) (keys.qs.getD lvl 0) keys.b
          (keys.ksLens.getD (lvl + 1) 0) (keys.deltas.getD lvl 0) (keys.rlks.getD (lvl + 1) [])
          h :: init) = _
      rw [hfold, show ℓ + (s' + 2) - 1 - s' = ℓ + 1 by omega]
      simp only [buildGiantChain]
      generalize buildGiantChain P rlk (s' + 1) (ℓ + 1)
        (congrArg P.q (Nat.add_right_comm ℓ (s' + 1) 1) ▸ g) = chain
      cases chain with
      | cons hd tl =>
        simp only [giantChainResidues, List.getD_cons_zero,
          leveledKeys_qs_getD P rlk (by omega : ℓ + 1 + 1 ≤ top),
          leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
          leveledKeys_ksLens_getD P rlk (by omega : ℓ + 1 + 1 ≤ top),
          leveledKeys_deltas_getD P rlk (by omega : ℓ + 1 ≤ top),
          leveledKeys_rlks_getD P rlk (by omega : ℓ + 1 + 1 ≤ top)]
        exact congrArg (· :: _) (ckksChebDouble_eq P rlk hd)

private theorem pairAdjacent_length {α β : Type*} (f : α → α → β) :
    ∀ l : List α, (pairAdjacent f l).length = l.length / 2
  | [] | [_] => by simp [pairAdjacent]
  | _ :: _ :: xs => by
      simp only [pairAdjacent, List.length_cons, pairAdjacent_length f xs]
      omega

private theorem pairAdjacent_append_even {α β : Type*} (f : α → α → β) :
    ∀ (xs ys : List α), xs.length % 2 = 0 →
      pairAdjacent f (xs ++ ys) = pairAdjacent f xs ++ pairAdjacent f ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | _ :: _ :: xs, ys, h => by
      simpa only [List.cons_append, pairAdjacent] using
        congrArg (_ :: ·) (pairAdjacent_append_even f xs ys
          (by rwa [List.length_cons, List.length_cons, Nat.add_assoc, Nat.add_mod_right] at h))

/-- One call to `ckksChebCombineStep` pairs `[qCt, rCt]` at level `ℓ + 1` with giant step `hd`
into `[mulRescale P rlk ℓ hd qCt + ckksDropLevel P ℓ rCt]` at level `ℓ`. -/
theorem ckksChebCombineStep_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (htop : ℓ + 1 ≤ top)
    (hd qCt rCt : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksChebCombineStep (2 ^ m) (leveledKeysResidues P rlk top)
        ([ctResidues qCt, ctResidues rCt], ℓ + 1) (ctResidues hd) =
      ([ctResidues (mulRescale P rlk ℓ hd qCt + ckksDropLevel P ℓ rCt)], ℓ) := by
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  obtain ⟨hq1, hq0, hd1, _, hrlk, hks⟩ := leveledKeys_step_eq P rlk htop
  dsimp only [ckksChebCombineStep, pairAdjacent]
  rw [Nat.add_sub_cancel, hq1, hq0, hd1, hrlk, hks,
    show (leveledKeysResidues P rlk top).b = P.b from rfl,
    ckksMulRescaleResidues_eq, ckksDropLevelResidues_eq, ctAddResidues_eq]
  rfl

private theorem foldl_combine_append (d : ℕ) (keys : CKKSLeveledKeysResidues) :
    ∀ (gs : List (List ℕ × List ℕ)) (lvl : ℕ) (xs ys : List (List ℕ × List ℕ)),
      xs.length = 2 ^ gs.length → ys.length = 2 ^ gs.length →
      gs.foldl (ckksChebCombineStep d keys) (xs ++ ys, lvl) =
        ((gs.foldl (ckksChebCombineStep d keys) (xs, lvl)).1 ++
          (gs.foldl (ckksChebCombineStep d keys) (ys, lvl)).1,
         (gs.foldl (ckksChebCombineStep d keys) (xs, lvl)).2)
  | [], _, _, _, _, _ => rfl
  | g :: gs, lvl, xs, ys, hx, hy => by
      have hp : 2 ^ (g :: gs).length = 2 ^ gs.length * 2 := pow_succ 2 gs.length
      simp only [List.foldl_cons, ckksChebCombineStep]
      rw [pairAdjacent_append_even _ xs ys (by omega)]
      exact foldl_combine_append d keys gs (lvl - 1) _ _
        ((pairAdjacent_length _ _).trans (by omega))
        ((pairAdjacent_length _ _).trans (by omega))

private theorem giantChainResidues_length {m : ℕ} {P : LeveledParams m} :
    ∀ {s ℓ : ℕ} (gc : GiantChain P ℓ s), (giantChainResidues gc).length = s
  | 0, _, .nil _ => rfl
  | _ + 1, _, .cons _ tl => by simp [giantChainResidues, giantChainResidues_length tl]

/-- Bottom-up giant-step combination of `chebBSGSLeafCoeffs` along `giantChainResidues gc` agrees
with `CKKS.ckksChebBSGSRec` for all `m, b, s, ℓ, top : ℕ` with `ℓ + s + 1 ≤ top`. -/
theorem ckksChebBSGSRec_fold_eq {m b top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    ∀ {s ℓ : ℕ} (_ : ℓ + s + 1 ≤ top) (gc : GiantChain P ℓ s)
      (baby : Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q (ℓ + s + 1))) (c : Fin (2 ^ (b + s)) → ℝ),
      let keys := leveledKeysResidues P rlk top
      let cur0 := (chebBSGSLeafCoeffs P b s ℓ c).map fun leaf =>
        ckksLinCombRescaleResidues (2 ^ m) (keys.qs.getD (ℓ + s + 1) 0) (keys.qs.getD (ℓ + s) 0)
          leaf (List.ofFn fun i => ctResidues (baby i))
      (giantChainResidues gc).reverse.foldl (ckksChebCombineStep (2 ^ m) keys) (cur0, ℓ + s) =
        ([ctResidues (ckksChebBSGSRec P rlk b gc baby c)], ℓ)
  | 0, ℓ, htop, .nil _, baby, c => by
      simp only [giantChainResidues, List.reverse_nil, List.foldl_nil, chebBSGSLeafCoeffs,
        List.map_singleton, add_zero, leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
        leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top), ckksChebBSGSRec]
      exact Prod.ext (congrArg (fun x => [x]) (ckksLinCombRescaleResidues_eq P _ baby)) rfl
  | s + 1, ℓ, htop, .cons hd tl, baby, c => by
      have hlev : ℓ + (s + 1) = (ℓ + 1) + s := by omega
      have hlev1 : ℓ + (s + 1) + 1 = (ℓ + 1) + s + 1 := by omega
      let baby' (i : Fin (2 ^ b)) := congrArg P.q hlev1 ▸ baby i
      let c' : Fin (2 * 2 ^ (b + s)) → ℝ :=
        fun i => c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      have hb : (List.ofFn fun i => ctResidues (baby' i)) =
          List.ofFn fun i => ctResidues (baby i) :=
        congrArg List.ofFn <| funext fun i => ctResidues_cast hlev1 (baby i)
      have hcur (ls : List (List ℤ)) : ls.map (fun leaf => ckksLinCombRescaleResidues (2 ^ m)
          ((leveledKeysResidues P rlk top).qs.getD (ℓ + (s + 1) + 1) 0)
          ((leveledKeysResidues P rlk top).qs.getD (ℓ + (s + 1)) 0)
          leaf (List.ofFn fun i => ctResidues (baby i))) = ls.map (fun leaf =>
          ckksLinCombRescaleResidues (2 ^ m)
            ((leveledKeysResidues P rlk top).qs.getD ((ℓ + 1) + s + 1) 0)
            ((leveledKeysResidues P rlk top).qs.getD ((ℓ + 1) + s) 0)
            leaf (List.ofFn fun i => ctResidues (baby' i))) := List.map_congr_left fun leaf _ => by
        rw [← hb, hlev1, hlev]
      have hq := ckksChebBSGSRec_fold_eq P rlk (by omega : (ℓ + 1) + s + 1 ≤ top) tl baby'
        (chebQuot (2 ^ (b + s)) c')
      have hr := ckksChebBSGSRec_fold_eq P rlk (by omega : (ℓ + 1) + s + 1 ≤ top) tl baby'
        (chebRem (2 ^ (b + s)) c')
      dsimp only at hq hr ⊢
      simp only [giantChainResidues, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, chebBSGSLeafCoeffs, List.map_append]
      rw [foldl_combine_append _ _ _ _ _ _
        (by simp [chebBSGSLeafCoeffs_len, giantChainResidues_length])
        (by simp [chebBSGSLeafCoeffs_len, giantChainResidues_length]), hcur, hcur, hlev, hq, hr,
        List.singleton_append]
      exact ckksChebCombineStep_eq P rlk (by omega : ℓ + 1 ≤ top) hd _ _

/-- `ckksChebBSGSResidues` agrees with `ctResidues (CKKS.ckksChebBSGS P rlk b s ℓ c ct_x)` for
all `m, b, s, ℓ, top : ℕ` with `ℓ + b + s + 1 ≤ top`. -/
theorem ckksChebBSGSResidues_eq {m b s ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) :
    ckksChebBSGSResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
        (chebBSGSLeafCoeffs P b s ℓ c) (ctResidues ct_x) =
      ctResidues (ckksChebBSGS P rlk b s ℓ c ct_x) := by
  let tblSpec := ckksBabyTable P rlk b (ℓ + s + 1)
    (congrArg P.q (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ▸ ct_x)
  have htbl := ckksChebBabyTableResidues_eq P rlk (ℓ := ℓ + s + 1) (maxBaby := 2 ^ b)
    (top := top) (by omega) le_rfl (congrArg P.q (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ▸
      ct_x)
  have hbaby : (List.ofFn fun n : Fin (2 ^ b + 1) =>
      ctResidues (tblSpec n.val (Nat.lt_succ_iff.mp n.isLt))).take (2 ^ b) =
      List.ofFn fun i : Fin (2 ^ b) => ctResidues (tblSpec i.val i.isLt.le) :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_take, List.getElem_ofFn]
  have hg0 : (List.ofFn fun n : Fin (2 ^ b + 1) =>
      ctResidues (tblSpec n.val (Nat.lt_succ_iff.mp n.isLt))).getD (2 ^ b)
      (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
      ctResidues (tblSpec (2 ^ b) le_rfl) :=
    List.getD_ofFn_of_lt _ (Nat.lt_succ_self _) _
  have hgc := ckksChebGiantChainResidues_eq P rlk (s := s) (ℓ := ℓ) (maxSteps := 2 ^ s)
    (top := top) (by omega) Nat.lt_two_pow_self.le
    (ckksDropLevel P (ℓ + s) (tblSpec (2 ^ b) le_rfl))
  rw [ckksChebBSGSResidues]
  dsimp only
  rw [chebBSGSLeafCoeffs_getD0_len, chebBSGSLeafCoeffs_len,
    ← ctResidues_cast (P := P) (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ct_x,
    htbl, hbaby, hg0,
    leveledKeys_qs_getD P rlk (by omega : ℓ + s + 1 ≤ top),
    leveledKeys_qs_getD P rlk (by omega : ℓ + s ≤ top),
    leveledKeys_deltas_getD P rlk (by omega : ℓ + s + 1 ≤ top),
    ckksDropLevelResidues_eq, hgc]
  have hrec := ckksChebBSGSRec_fold_eq P rlk (by omega : ℓ + s + 1 ≤ top)
    (buildGiantChain P rlk s ℓ (ckksDropLevel P (ℓ + s) (tblSpec (2 ^ b) le_rfl)))
    (fun i => tblSpec i.val i.isLt.le) c
  dsimp only at hrec
  simp only [leveledKeys_qs_getD P rlk (by omega : ℓ + s + 1 ≤ top),
    leveledKeys_qs_getD P rlk (by omega : ℓ + s ≤ top)] at hrec
  exact congrArg (fun p => p.1.getD 0 (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)) hrec

/-- `ckksChebBSGSDecryptResidues` agrees with `List.ofFn (centerLiftPoly ((ckksChebBSGS ...).phase
(castPoly s_key))).coeffs` for all `m, b, s, ℓ, top : ℕ` with `ℓ + b + s + 1 ≤ top`. -/
theorem ckksChebBSGSDecryptResidues_eq {m b s ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksChebBSGSDecryptResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
        (chebBSGSLeafCoeffs P b s ℓ c) (List.ofFn s_key.coeffs)
        (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk b s ℓ c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  have : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
  rw [ckksChebBSGSDecryptResidues]
  dsimp only
  rw [leveledKeys_qs_getD P rlk htop, leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
    map_emod_polyResidues, map_emod_polyResidues,
    ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
    ckksChebBSGSResidues_eq P rlk htop c,
    ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- Decoding `ckksChebBSGSDecryptResidues` agrees with `CKKS.decrypt` applied to the evaluated
ciphertext `CKKS.ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e)` for all
`m, b, s, ℓ, top : ℕ` with `ℓ + b + s + 1 ≤ top`. -/
theorem decode_ckksChebBSGSDecryptResidues_eq_decrypt {m b s ℓ top : ℕ}
    (P : LeveledParams m) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksChebBSGSDecryptResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e)) := by
  have : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
  rw [ckksChebBSGSDecryptResidues]
  dsimp only
  rw [leveledKeys_qs_getD P rlk htop, leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
    map_emod_polyResidues, map_emod_polyResidues,
    ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
    ckksChebBSGSResidues_eq P rlk htop c]
  exact decode_ckksDecryptIntResidues_eq_decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
    (fun _ _ => (P.q_pos ℓ).ne') (castPoly (q := P.q ℓ) s_key) _

/-- End-to-end decoding error bound chaining `ckksChebBSGSDecryptResidues` to
`CKKS.decrypt_ckksChebBSGS_error_le` for real slot inputs in `[-1, 1]`. -/
theorem decode_ckksChebBSGSDecryptResidues_error_le {m b s ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + b + s + 1 ≤ top)
    (c : Fin (2 ^ (b + s)) → ℝ)
    (a : Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {E_in : ℝ}
    (hx : ∀ j, |x j| ≤ 1)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ (ℓ + b + s + 1) : ℂ) * (x j : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (∑ i : Fin (2 ^ (b + s)), |c i|) + ckksChebBSGSErr P b s ℓ E_in c <
      (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksChebBSGSDecryptResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      ((chebSum c (x j) : ℝ) : ℂ)‖ ≤ ckksChebBSGSErr P b s ℓ E_in c / P.Δ ℓ := by
  rw [decode_ckksChebBSGSDecryptResidues_eq_decrypt P rlk htop c s_key a msg e]
  exact decrypt_ckksChebBSGS_error_le P s_key rlk hrlk c (encrypt (castPoly s_key) a msg e)
    (msg + e) x (by rw [phase_encrypt, map_add]) hx hE hnowrap j

/-! ### 3. Encoding-Length Bounds and `@[fun_prop]` Polynomial-Time Certificates -/

private def ctBounded (maxLen maxBits : ℕ) (ct : List ℕ × List ℕ) : Prop :=
  ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen ∧
    (∀ r ∈ ct.1, (encNat r).length ≤ maxBits) ∧ (∀ r ∈ ct.2, (encNat r).length ≤ maxBits)

private theorem ctBounded_enc_le {maxLen maxBits : ℕ} {ct : List ℕ × List ℕ}
    (h : ctBounded maxLen maxBits ct) :
    (encCtResidues ct).length ≤ 3 * (maxLen * (2 * maxBits + 1)) + 1 := by
  obtain ⟨hl1, hl2, hb1, hb2⟩ := h
  have h1 := length_encList_le_mul encNat hl1 hb1
  have h2 := length_encList_le_mul encNat hl2 hb2
  enc_len [encCtResidues]

private theorem ctBounded_zero {d maxLen maxBits : ℕ} (hd : d ≤ maxLen)
    (hz : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (List.replicate d 0, List.replicate d 0) :=
  ⟨by simp [hd], by simp [hd],
   fun _ hr => by
     rw [List.eq_of_mem_replicate hr]
     exact hz,
   fun _ hr => by
     rw [List.eq_of_mem_replicate hr]
     exact hz⟩

private theorem ctAllZero_bounded {maxLen maxBits : ℕ} {ct : List ℕ × List ℕ}
    (h1 : ct.1.length ≤ maxLen) (h2 : ct.2.length ≤ maxLen)
    (hz1 : ∀ r ∈ ct.1, r = 0) (hz2 : ∀ r ∈ ct.2, r = 0)
    (hzB : (encNat 0).length ≤ maxBits) : ctBounded maxLen maxBits ct :=
  ⟨h1, h2,
   fun r hr => by
     rw [hz1 r hr]
     exact hzB,
   fun r hr => by
     rw [hz2 r hr]
     exact hzB⟩

private theorem keys_enc_le (keys : CKKSLeveledKeysResidues) :
    (encList encNat keys.qs).length ≤ (encCKKSLeveledKeysResidues keys).length ∧
      (encList encIntBin keys.deltas).length ≤ (encCKKSLeveledKeysResidues keys).length := by
  enc_len [encCKKSLeveledKeysResidues_apply]

private theorem encElem_getD_le {β : Type} (e : β ↪ List Bool) {maxBits : ℕ}
    {xs : List β} {k : ℕ} (dflt : β)
    (hxs : (encList e xs).length ≤ maxBits) (hd : (e dflt).length ≤ maxBits) :
    (e (xs.getD k dflt)).length ≤ maxBits := by
  rcases List.getD_mem_or xs k dflt with hmem | hdef
  · have := length_two_encElem_le_encList e hmem
    omega
  · rw [hdef]
    exact hd

private theorem keys_qs_getD_le {maxBits : ℕ} (keys : CKKSLeveledKeysResidues) (k : ℕ)
    (hk : (encNat 0).length + (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat (keys.qs.getD k 0)).length ≤ maxBits :=
  encElem_getD_le encNat 0 ((keys_enc_le keys).1.trans (by omega)) (by omega)

private theorem ckksScalarResidues_ctBounded (d k maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encIntBin 0).length +
      (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksScalarResidues d (keys.qs.getD k 0) (keys.deltas.getD k 0)) := by
  if h0 : d = 0 then simp [ckksScalarResidues, h0, ctBounded] else
  simp only [ckksScalarResidues, h0, ↓reduceIte, ctBounded, List.length_replicate,
    List.length_cons, List.mem_cons, List.mem_replicate]
  refine ⟨hd, by omega, fun _ hr => hr.2.symm ▸ by omega,
    fun _ hr => hr.elim (· ▸ ?_) (fun h => h.2.symm ▸ by omega)⟩
  cases hq : keys.qs.getD k 0 with
  | zero =>
    exact (length_encNat_mono (show _ ≤ (keys.deltas.getD k 0).natAbs by omega)).trans
      ((by simp [encIntBin_apply, encNat_apply] : (encNat _).length ≤ _).trans
        (encElem_getD_le encIntBin (k := k) 0 ((keys_enc_le keys).2.trans (by omega)) (by omega)))
  | succ q' =>
    have hp : (0 : ℤ) < (q' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q')
    exact (length_encNat_mono ((Int.toNat_lt (Int.emod_nonneg _ hp.ne')).mpr
      (Int.emod_lt_of_pos _ hp)).le).trans (hq ▸ keys_qs_getD_le keys k (by omega))

private theorem ctModSwitchResidues_zero_target (q maxLen : ℕ) (ct : List ℕ × List ℕ)
    (hl : ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen) :
    let out := ctModSwitchResidues q 0 ct
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  have hz (l : List ℕ) : ∀ r ∈ l.map (fun x : ℕ => ZMod.modulusSwitchResidue q 0 (x : ℤ)),
      r = 0 := fun _ hr => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr (Nat.zero_le 1)) _
  exact ⟨by simpa [ctModSwitchResidues] using hl.1, by simpa [ctModSwitchResidues] using hl.2,
    hz ct.1, hz ct.2⟩

private theorem ctModSwitchResidues_ctBounded (q q' maxLen maxBits : ℕ)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits)
    (ct : List ℕ × List ℕ) (hl : ct.1.length ≤ maxLen ∧ ct.2.length ≤ maxLen) :
    ctBounded maxLen maxBits (ctModSwitchResidues q q' ct) := by
  have hres (r : ℕ) : (encNat (ZMod.modulusSwitchResidue q q' (r : ℤ))).length ≤ maxBits := by
    by_cases h : q ≤ 1 ∨ q' ≤ 1
    · rw [Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one h]
      exact hzB
    · have hq : 0 < q := by omega
      have hq' : 0 < q' := by omega
      have : NeZero q' := ⟨hq'.ne'⟩
      rw [ZMod.modulusSwitchResidue_eq_val hq hq']
      exact (length_encNat_mono (ZMod.val_lt _).le).trans hq'B
  refine ⟨by simpa [ctModSwitchResidues] using hl.1, by simpa [ctModSwitchResidues] using hl.2,
    fun _ hr => ?_, fun _ hr => ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact hres r
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    exact hres r

private theorem ctAddSub_ctBounded (q maxLen maxBits : ℕ) (hq : q ≠ 0)
    (hqB : (encNat q).length ≤ maxBits)
    (c₁ c₂ : List ℕ × List ℕ) (h₁ : c₁.1.length ≤ maxLen ∧ c₁.2.length ≤ maxLen) :
    ctBounded maxLen maxBits (ctAddResidues q c₁ c₂) ∧
      ctBounded maxLen maxBits (ctSubResidues q c₁ c₂) := by
  have hqP : 0 < q := Nat.pos_of_ne_zero hq
  have hbin (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b < q) (p₁ p₂ : List ℕ) (hl : p₁.length ≤ maxLen) :
      ((p₁.zip p₂).map fun x => f x.1 x.2).length ≤ maxLen ∧
        ∀ r ∈ (p₁.zip p₂).map (fun x => f x.1 x.2), (encNat r).length ≤ maxBits :=
    ⟨by
        simp only [List.length_map, List.length_zip]
        omega,
      fun _ hr =>
        let ⟨⟨a, b⟩, _, h⟩ := List.mem_map.mp hr
        h ▸ (length_encNat_mono (hf a b).le).trans hqB⟩
  have hmod (a b : ℕ) : (a + b) % q < q := Nat.mod_lt _ hqP
  have hsm (a b : ℕ) : (((a : ℤ) - b) % (q : ℤ)).toNat < q :=
    (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ (by omega))
  exact ⟨⟨(hbin _ hmod _ _ h₁.1).1, (hbin _ hmod _ _ h₁.2).1,
      (hbin _ hmod _ _ h₁.1).2, (hbin _ hmod _ _ h₁.2).2⟩,
    ⟨(hbin _ hsm _ _ h₁.1).1, (hbin _ hsm _ _ h₁.2).1,
      (hbin _ hsm _ _ h₁.1).2, (hbin _ hsm _ _ h₁.2).2⟩⟩

private theorem linComb_foldl_length_le (q maxLen : ℕ) :
    ∀ (ps : List (ℤ × (List ℕ × List ℕ))) (acc : List ℕ × List ℕ),
      acc.1.length ≤ maxLen ∧ acc.2.length ≤ maxLen →
      (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) acc).1.length ≤
        maxLen ∧
      (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) acc).2.length ≤
        maxLen
  | [], _, h => h
  | _ :: ps, acc, h =>
    linComb_foldl_length_le q maxLen ps _ ⟨by
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega, by
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega⟩

private theorem ckksLinCombRescaleResidues_zero_target (d q maxLen : ℕ) (cs : List ℤ)
    (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen) :
    let out := ckksLinCombRescaleResidues d q 0 cs cts
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq, hd]
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_zero_target q maxLen _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

private theorem ckksLinCombRescaleResidues_ctBounded (d q q' maxLen maxBits : ℕ)
    (cs : List ℤ) (cts : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksLinCombRescaleResidues d q q' cs cts) := by
  by_cases hq : q = 0
  · subst hq
    simpa [ckksLinCombRescaleResidues] using ctBounded_zero hd hzB
  · simp only [ckksLinCombRescaleResidues, hq, ↓reduceIte]
    exact ctModSwitchResidues_ctBounded q q' maxLen maxBits hq'B hzB _
      (linComb_foldl_length_le q maxLen _ _ ⟨by simpa using hd, by simpa using hd⟩)

private theorem ckksMulRescaleResidues_zero_target (d q b ℓ maxLen : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) (hd : d ≤ maxLen) :
    let out := ckksMulRescaleResidues d q 0 b ℓ rlk c₁ c₂
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  cases q with
  | zero =>
    rw [ckksMulRescaleResidues_zero_q]
    exact ⟨by simp [hd], by simp [hd],
      fun _ hr => List.eq_of_mem_replicate hr, fun _ hr => List.eq_of_mem_replicate hr⟩
  | succ q'' =>
    have hb := relinResidues_bounds d (q'' + 1) b ℓ (fun _ => Nat.succ_ne_zero q'') rlk
      (ctTensorResidues d (q'' + 1) c₁ c₂)
    exact ctModSwitchResidues_zero_target (q'' + 1) maxLen _ ⟨hb.1.trans hd, hb.2.1.trans hd⟩

private theorem ckksMulRescaleResidues_ctBounded (d q q' b ℓ maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hq'B : (encNat q').length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂) := by
  cases q with
  | zero =>
    rw [ckksMulRescaleResidues_zero_q]
    exact ctBounded_zero hd hzB
  | succ q'' =>
    have hb := relinResidues_bounds d (q'' + 1) b ℓ (fun _ => Nat.succ_ne_zero q'') rlk
      (ctTensorResidues d (q'' + 1) c₁ c₂)
    exact ctModSwitchResidues_ctBounded (q'' + 1) q' maxLen maxBits hq'B hzB _
      ⟨hb.1.trans hd, hb.2.1.trans hd⟩

private theorem ctAdd_zero_mod_allZero {maxLen : ℕ} {a b : List ℕ × List ℕ}
    (ha : a.1.length ≤ maxLen ∧ a.2.length ≤ maxLen ∧ (∀ r ∈ a.1, r = 0) ∧ (∀ r ∈ a.2, r = 0))
    (hb : ∀ r ∈ b.1, r = 0) (hb2 : ∀ r ∈ b.2, r = 0) :
    let out := ctAddResidues 0 a b
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  have hz (l₁ l₂ : List ℕ) (h1 : ∀ r ∈ l₁, r = 0) (h2 : ∀ r ∈ l₂, r = 0) :
      ∀ r ∈ addResidues 0 l₁ l₂, r = 0 := fun _ hr => by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hr
    rw [h1 x (List.of_mem_zip hxy).1, h2 y (List.of_mem_zip hxy).2]
    rfl
  obtain ⟨hl1, hl2, hz1, hz2⟩ := ha
  exact ⟨by
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega,
    by
      simp only [ctAddResidues, addResidues, List.length_map, List.length_zip]
      omega,
    hz a.1 b.1 hz1 hb, hz a.2 b.2 hz2 hb2⟩

private theorem ctSub_zero_mod_left_allZero {maxLen : ℕ} {a b : List ℕ × List ℕ}
    (ha : a.1.length ≤ maxLen ∧ a.2.length ≤ maxLen ∧ (∀ r ∈ a.1, r = 0) ∧ (∀ r ∈ a.2, r = 0)) :
    let out := ctSubResidues 0 a b
    out.1.length ≤ maxLen ∧ out.2.length ≤ maxLen ∧
      (∀ r ∈ out.1, r = 0) ∧ (∀ r ∈ out.2, r = 0) := by
  have hz (l₁ l₂ : List ℕ) (h1 : ∀ r ∈ l₁, r = 0) : ∀ r ∈ subResidues 0 l₁ l₂, r = 0 :=
    fun _ hr => by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hr
      rw [h1 x (List.of_mem_zip hxy).1]
      simp
  obtain ⟨hl1, hl2, hz1, hz2⟩ := ha
  exact ⟨by
      simp only [ctSubResidues, subResidues, List.length_map, List.length_zip]
      omega,
    by
      simp only [ctSubResidues, subResidues, List.length_map, List.length_zip]
      omega,
    hz a.1 b.1 hz1, hz a.2 b.2 hz2⟩

private theorem ctAdd_bounded_of_mul (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ rhs : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits)
    (hrhs : q_lo = 0 → (∀ r ∈ rhs.1, r = 0) ∧ ∀ r ∈ rhs.2, r = 0) :
    ctBounded maxLen maxBits
      (ctAddResidues q_lo (ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂) rhs) := by
  by_cases hq0 : q_lo = 0
  · subst hq0
    obtain ⟨z1, z2⟩ := hrhs rfl
    obtain ⟨a1, a2, az1, az2⟩ := ctAdd_zero_mod_allZero
      (ckksMulRescaleResidues_zero_target d q_hi b ℓ_ks maxLen rlk c₁ c₂ hd) z1 z2
    exact ctAllZero_bounded a1 a2 az1 az2 hzB
  · have ht := ckksMulRescaleResidues_ctBounded d q_hi q_lo b ℓ_ks maxLen maxBits rlk c₁ c₂
      hd hqloB hzB
    exact (ctAddSub_ctBounded q_lo maxLen maxBits hq0 hqloB _ rhs ⟨ht.1, ht.2.1⟩).1

private theorem ctBounded_mulSub (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (rlk : List (List ℕ × List ℕ)) (c₁ c₂ rhs : List ℕ × List ℕ) (hd : d ≤ maxLen)
    (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    let t := ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂
    ctBounded maxLen maxBits (ctSubResidues q_lo (ctAddResidues q_lo t t) rhs) := by
  by_cases hq0 : q_lo = 0
  · subst hq0
    obtain ⟨l1, l2, z1, z2⟩ := ckksMulRescaleResidues_zero_target d q_hi b ℓ_ks maxLen rlk c₁ c₂ hd
    obtain ⟨s1, s2, sz1, sz2⟩ := ctSub_zero_mod_left_allZero (b := rhs)
      (ctAdd_zero_mod_allZero ⟨l1, l2, z1, z2⟩ z1 z2)
    exact ctAllZero_bounded s1 s2 sz1 sz2 hzB
  · have h2 := ctAdd_bounded_of_mul d q_hi q_lo b ℓ_ks maxLen maxBits rlk c₁ c₂
      (ckksMulRescaleResidues d q_hi q_lo b ℓ_ks rlk c₁ c₂) hd hqloB hzB (fun h => (hq0 h).elim)
    exact (ctAddSub_ctBounded q_lo maxLen maxBits hq0 hqloB _ rhs ⟨h2.1, h2.2.1⟩).2

private theorem ckksChebDouble_ctBounded (d q_hi q_lo b ℓ_ks maxLen maxBits : ℕ)
    (d_lo : ℤ) (rlk : List (List ℕ × List ℕ)) (h : List ℕ × List ℕ)
    (hd : d ≤ maxLen) (hqloB : (encNat q_lo).length ≤ maxBits) (hzB : (encNat 0).length ≤ maxBits) :
    ctBounded maxLen maxBits (ckksChebDouble d q_hi q_lo b ℓ_ks d_lo rlk h) :=
  ctBounded_mulSub d q_hi q_lo b ℓ_ks maxLen maxBits rlk h h _ hd hqloB hzB

private theorem ckksChebBabyStep_ctBounded (d lvl maxBaby maxLen maxBits : ℕ)
    (keys : CKKSLeveledKeysResidues) (prev : List (List ℕ × List ℕ)) (hd : d ≤ maxLen)
    (hk : (encNat 0).length + (encIntBin 0).length +
      (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (ckksChebBabyStep d lvl maxBaby keys prev).length ≤ maxBaby + 1 ∧
      ∀ ct ∈ ckksChebBabyStep d lvl maxBaby keys prev, ctBounded maxLen maxBits ct := by
  have hqlo := keys_qs_getD_le (maxBits := maxBits) keys lvl (by omega)
  exact ⟨List.length_take_le _ _, fun _ hct => (List.mem_append.mp (List.mem_of_mem_take hct)).elim
    (fun hd' => (List.mem_cons.mp hd').elim
      (· ▸ ckksScalarResidues_ctBounded d lvl maxLen maxBits keys hd hk) fun h =>
        let ⟨_, _, h⟩ := List.mem_map.mp h
        h ▸ ckksLinCombRescaleResidues_ctBounded _ _ _ _ _ _ _ hd hqlo (by omega))
    fun hup => by split_ifs at hup
                  · exact List.mem_singleton.mp hup ▸ ckksChebDouble_ctBounded _ _ _ _ _ _ _ _ _ _
                      hd hqlo (by omega)
                  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hup
                    exact (List.mem_cons.mp hp).elim
                      (· ▸ ctBounded_mulSub _ _ _ _ _ _ _ _ p.2 p.1 _ hd hqlo (by omega)) (fun h =>
                        List.mem_singleton.mp h ▸ ckksChebDouble_ctBounded _ _ _ _ _ _ _ _ _ _ hd
                          hqlo (by omega))⟩

private theorem ctBounded_input_ct {d : ℕ} (ct : List ℕ × List ℕ) :
    ctBounded (d + (encCtResidues ct).length)
      ((encNat 0).length + (encCtResidues ct).length) ct := by
  have hl1 : ct.1.length ≤ (encList encNat ct.1).length :=
    Cslib.Encoding.length_le_length_encList encNat ct.1
  have hl2 : ct.2.length ≤ (encList encNat ct.2).length :=
    Cslib.Encoding.length_le_length_encList encNat ct.2
  have hc : (encList encNat ct.1).length ≤ (encCtResidues ct).length ∧
      (encList encNat ct.2).length ≤ (encCtResidues ct).length := by
    enc_len [encCtResidues]
  refine ⟨by omega, by omega, fun r hr => ?_, fun r hr => ?_⟩
  · have := length_two_encElem_le_encList encNat hr
    omega
  · have := length_two_encElem_le_encList encNat hr
    omega

private theorem ctBounded_input_le {d maxBits : ℕ} (ct : List ℕ × List ℕ)
    (hb : (encNat 0).length + (encCtResidues ct).length ≤ maxBits) :
    ctBounded (d + (encCtResidues ct).length) maxBits ct :=
  let ⟨hl1, hl2, hb1, hb2⟩ := ctBounded_input_ct (d := d) ct
  ⟨hl1, hl2, fun r hr => (hb1 r hr).trans (by omega), fun r hr => (hb2 r hr).trans (by omega)⟩

private theorem computableInPolyTime_zeroCt {α : Type} {enc : α ↪ List Bool} {d : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues :=
  (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encNat) 0)).prod
    (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encNat) 0))

private theorem computableInPolyTime_minUnary {α : Type} {enc : α ↪ List Bool}
    {a cap : α → ℕ} (ha : ComputableInPolyTime a enc encNat)
    (hcap : ComputableInPolyTime cap enc encUnary) :
    ComputableInPolyTime (fun x => min (a x) (cap x)) enc encUnary :=
  (show (fun x => min (a x) (cap x)) = fun x => min (cap x) (a x) from
    funext fun _ => Nat.min_comm _ _) ▸ ComputableInPolyTime.binary_min_unary' hcap ha

private theorem computableInPolyTime_keysLookup {α : Type} {enc : α ↪ List Bool}
    {keys : α → CKKSLeveledKeysResidues} {hi lo : α → ℕ}
    (hk : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hhi : ComputableInPolyTime hi enc encNat) (hlo : ComputableInPolyTime lo enc encNat) :
    ComputableInPolyTime (fun x => (keys x).qs.getD (hi x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).qs.getD (lo x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).deltas.getD (hi x) 0) enc encIntBin ∧
    ComputableInPolyTime (fun x => (keys x).deltas.getD (lo x) 0) enc encIntBin ∧
    ComputableInPolyTime (fun x => (keys x).b) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).ksLens.getD (hi x) 0) enc encNat ∧
    ComputableInPolyTime (fun x => (keys x).rlks.getD (hi x) []) enc encKeySwitchKeyResidues := by
  have hqs : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hds : ComputableInPolyTime (fun x => (keys x).deltas) enc (encList encIntBin) := by polytime
  have hks : ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat) := by polytime
  have hrk : ComputableInPolyTime (fun x => (keys x).rlks) enc
      (encList encKeySwitchKeyResidues) := by polytime
  exact ⟨ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hhi,
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqs hlo,
    ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hds hhi,
    ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0 hds hlo,
    by polytime,
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hks hhi,
    ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) [] hrk hhi⟩

/-- `ckksScalarResidues` is computable in uniform polynomial time with unary `d` and binary `q`
and `c`. -/
@[fun_prop]
theorem computableInPolyTime_ckksScalarResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {c : α → ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encIntBin) :
    ComputableInPolyTime (fun x => ckksScalarResidues (d x) (q x) (c x)) enc encCtResidues := by
  have hzero := ComputableInPolyTime.const (encIn := enc) (encOut := encNat) 0
  simpa only [ckksScalarResidues, Nat.le_zero, decide_eq_true_eq, Function.comp_apply] using
    ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' hd (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const (encOut := encCtResidues) ([], []))
      ((ComputableInPolyTime.replicate hd hzero).prod
        ((ComputableInPolyTime.intBin_emodNat' hc hq).cons'
          (ComputableInPolyTime.replicate
            (ComputableInPolyTime.unary_sub.comp (hd.prod (ComputableInPolyTime.const 1))) hzero)))

/-- `ckksLinCombRescaleResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `q'`, `cs`, and `cts`. -/
@[fun_prop]
theorem computableInPolyTime_ckksLinCombRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {cs : α → List ℤ} {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hcs : ComputableInPolyTime cs enc (encList encIntBin))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksLinCombRescaleResidues (d x) (q x) (q' x) (cs x) (cts x))
      enc encCtResidues := by
  let maxLen (x : α) := d x
  let maxBits (x : α) := (encNat 0).length + (encNat (q x)).length
  have hcond : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool := by realize_ppt
  have hzip := (ComputableInPolyTime.zip encIntBin encCtResidues).comp (hcs.prod hcts)
  have hinit := computableInPolyTime_zeroCt hd
  let encStep := encProd (encProd encNat encCtResidues) (encProd encIntBin encCtResidues)
  let hp1 := ComputableInPolyTime.fst (encProd encNat encCtResidues)
    (encProd encIntBin encCtResidues)
  let hp2 := ComputableInPolyTime.snd (encProd encNat encCtResidues)
    (encProd encIntBin encCtResidues)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (List ℕ × List ℕ)) × (ℤ × (List ℕ × List ℕ)) =>
        if p.1.1 = 0 then p.1.2
        else ctAddResidues p.1.1 p.1.2 (ctScalarMulResidues p.1.1 p.2.1 p.2.2))
      encStep encCtResidues := by
    have hz : ComputableInPolyTime
        (fun p : (ℕ × (List ℕ × List ℕ)) × (ℤ × (List ℕ × List ℕ)) => decide (p.1.1 = 0))
        encStep encBool := by realize_ppt
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hz hp1.snd'
      (computableInPolyTime_ctAddResidues hp1.fst' hp1.snd'
        (computableInPolyTime_ctScalarMulResidues hp1.fst' hp2.fst' hp2.snd'))
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have _ := hd.polyBounded_length
    have _ := hq.polyBounded_length
    dsimp only [maxLen, maxBits]
    growth_poly
  have hacc := ComputableInPolyTime.foldlWith_inv
    (step := fun q acc (p : ℤ × (List ℕ × List ℕ)) =>
      if q = 0 then acc else ctAddResidues q acc (ctScalarMulResidues q p.1 p.2))
    hq hzip hinit hstep (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_zero le_rfl (Nat.le_add_right _ _))
    (fun x acc p _ hinv => by
      by_cases hq0 : q x = 0
      · simpa only [hq0, ↓reduceIte] using hinv
      · simpa only [hq0, ↓reduceIte] using (ctAddSub_ctBounded (q x) (maxLen x) (maxBits x) hq0
          (Nat.le_add_left _ _) acc (ctScalarMulResidues (q x) p.1 p.2) ⟨hinv.1, hinv.2.1⟩).1)
    hsize (fun _ _ hinv => ctBounded_enc_le hinv)
  have heq : (fun x => if decide (q x = 0) = true
        then (List.replicate (d x) 0, List.replicate (d x) 0)
      else ctModSwitchResidues (q x) (q' x) (((cs x).zip (cts x)).foldl (fun acc p =>
        if q x = 0 then acc else ctAddResidues (q x) acc (ctScalarMulResidues (q x) p.1 p.2))
        (List.replicate (d x) 0, List.replicate (d x) 0))) =
      fun x => ckksLinCombRescaleResidues (d x) (q x) (q' x) (cs x) (cts x) := funext fun x => by
    by_cases hq0 : q x = 0
    · simp [ckksLinCombRescaleResidues, hq0]
    · simp only [ckksLinCombRescaleResidues, hq0, ↓reduceIte, decide_false, Bool.false_eq_true]
  exact heq ▸ ComputableInPolyTime.ite' hcond hinit
    (computableInPolyTime_ctModSwitchResidues hq hq' hacc)

/-- `ckksDropLevelResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `q'`, `delta`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDropLevelResidues {α : Type} {enc : α ↪ List Bool}
    {d q q' : α → ℕ} {delta : α → ℤ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hdelta : ComputableInPolyTime delta enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDropLevelResidues (d x) (q x) (q' x) (delta x) (ct x))
      enc encCtResidues :=
  computableInPolyTime_ckksLinCombRescaleResidues hd hq hq'
    (hdelta.cons' (ComputableInPolyTime.const []))
    (hct.cons' (ComputableInPolyTime.const []))

/-- `ckksDropLevelsResidues` is computable in uniform polynomial time with unary `d` and binary
`k`, `ℓ`, `keys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDropLevelsResidues {α : Type} {enc : α ↪ List Bool}
    {d k ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksDropLevelsResidues (d x) (k x) (ℓ x) (keys x) (ct x))
      enc encCtResidues := by
  let maxLen (x : α) := d x + (encCtResidues (ct x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct x)).length
  have hsteps := computableInPolyTime_minUnary hk
    ((ComputableInPolyTime.length_list encNat).comp
      (by polytime : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat)))
  have hsteps_b : ComputableInPolyTime (fun x => min (k x) (keys x).qs.length) enc encNat := by
    realize_ppt
  have hrange := ComputableInPolyTime.range_binary' hsteps
  have hpar := (hd.prod hkeys).prod (hℓ.prod hsteps_b)
  let encStep := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encNat)) encCtResidues) encNat
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        let lvl := p.1.1.2.1 + p.1.1.2.2 - 1 - p.2
        ckksDropLevelResidues p.1.1.1.1 (p.1.1.1.2.qs.getD (lvl + 1) 0)
          (p.1.1.1.2.qs.getD lvl 0) (p.1.1.1.2.deltas.getD (lvl + 1) 0) p.1.2)
      encStep encCtResidues := by
    have ⟨hqh, hql, hdh, _⟩ := computableInPolyTime_keysLookup
      (by polytime : ComputableInPolyTime (fun p => p.1.1.1.2) encStep encCKKSLeveledKeysResidues)
      (by realize_ppt : ComputableInPolyTime
        (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
          p.1.1.2.1 + p.1.1.2.2 - 1 - p.2 + 1) encStep encNat)
      (by realize_ppt : ComputableInPolyTime
        (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × (List ℕ × List ℕ)) × ℕ =>
          p.1.1.2.1 + p.1.1.2.2 - 1 - p.2) encStep encNat)
    exact computableInPolyTime_ckksDropLevelResidues (by polytime) hqh hql hdh (by polytime)
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have _ := hd.polyBounded_length
    have _ := hkeys.polyBounded_length
    have _ := hct.polyBounded_length
    dsimp only [maxLen, maxBits]
    growth_poly
  exact ComputableInPolyTime.foldlWith_inv
    (step := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) acc i =>
      let lvl := par.2.1 + par.2.2 - 1 - i
      ckksDropLevelResidues par.1.1 (par.1.2.qs.getD (lvl + 1) 0) (par.1.2.qs.getD lvl 0)
        (par.1.2.deltas.getD (lvl + 1) 0) acc)
    hpar hrange hct hstep (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_input_le (ct x) (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (fun x _ _ _ _ => ckksLinCombRescaleResidues_ctBounded _ _ _ (maxLen x) (maxBits x) _ _
      (Nat.le_add_right _ _) (keys_qs_getD_le (keys x) _ (Nat.le_add_right _ _))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    hsize (fun _ _ hinv => ctBounded_enc_le hinv)

/-- `ckksChebDouble` is computable in uniform polynomial time with unary `d` and binary `q_hi`,
`q_lo`, `b`, `ℓ_ks`, `delta_lo`, `rlk`, and `h`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebDouble {α : Type} {enc : α ↪ List Bool}
    {d q_hi q_lo b ℓ_ks : α → ℕ} {delta_lo : α → ℤ}
    {rlk : α → List (List ℕ × List ℕ)} {h : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqh : ComputableInPolyTime q_hi enc encNat)
    (hql : ComputableInPolyTime q_lo enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ_ks enc encNat)
    (hdlo : ComputableInPolyTime delta_lo enc encIntBin)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hh : ComputableInPolyTime h enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebDouble (d x) (q_hi x) (q_lo x) (b x) (ℓ_ks x) (delta_lo x) (rlk x) (h x))
      enc encCtResidues := by
  have ht := computableInPolyTime_ckksMulRescaleResidues hd hqh hql hb hℓ hrlk hh hh
  exact computableInPolyTime_ctSubResidues hql
    (computableInPolyTime_ctAddResidues hql ht ht)
    (computableInPolyTime_ckksScalarResidues hd hql hdlo)

/-- `ckksChebBabyStep` is computable in uniform polynomial time with unary `d` and `maxBaby`, and
binary `lvl`, `keys`, and `prev`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBabyStep {α : Type} {enc : α ↪ List Bool}
    {d lvl maxBaby : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {prev : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hlvl : ComputableInPolyTime lvl enc encNat)
    (hmax : ComputableInPolyTime maxBaby enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hprev : ComputableInPolyTime prev enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => ckksChebBabyStep (d x) (lvl x) (maxBaby x) (keys x) (prev x))
      enc (encList encCtResidues) := by
  have ⟨hqh, hql, hdh, hdl, hb_k, hksl, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => lvl x + 1) enc encNat) hlvl
  have hdrop := (computableInPolyTime_ckksScalarResidues hd hql hdl).cons'
    (ComputableInPolyTime.mapWith
      (computableInPolyTime_ckksDropLevelResidues (hd.comp (ComputableInPolyTime.fst _ _))
        (hqh.comp (ComputableInPolyTime.fst _ _)) (hql.comp (ComputableInPolyTime.fst _ _))
        (hdh.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.listDropWithInput hprev (ComputableInPolyTime.const 1)))
  have hp1 := ComputableInPolyTime.listGetD_dyn hprev (ComputableInPolyTime.const 1)
    (computableInPolyTime_zeroCt hd)
  have hcond : ComputableInPolyTime (fun x => decide ((prev x).length ≤ 2)) enc encBool := by
    realize_ppt
  have hle_br := (computableInPolyTime_ckksChebDouble hd hqh hql hb_k hksl hdl hrlk hp1)
    |>.cons' (ComputableInPolyTime.const (encOut := encList encCtResidues) [])
  have hhi := ComputableInPolyTime.listDropWithInput hprev
    ((ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length_list encCtResidues).comp hprev).prod
        (ComputableInPolyTime.const 1))))
  have hpairs := (ComputableInPolyTime.zip encCtResidues encCtResidues).comp
    (hhi.prod (ComputableInPolyTime.listDropWithInput hhi (ComputableInPolyTime.const 1)))
  have hx1 := computableInPolyTime_ckksDropLevelResidues hd hqh hql hdh hp1
  have hf := ComputableInPolyTime.fst enc (encProd encCtResidues encCtResidues)
  have hs := ComputableInPolyTime.snd enc (encProd encCtResidues encCtResidues)
  have ht := computableInPolyTime_ckksMulRescaleResidues (hd.comp hf) (hqh.comp hf)
    (hql.comp hf) (hb_k.comp hf) (hksl.comp hf) (hrlk.comp hf) hs.snd' hs.fst'
  have hgt_br := ComputableInPolyTime.flatMapWithInput
    (f := fun x (p : (List ℕ × List ℕ) × (List ℕ × List ℕ)) =>
      let qh := (keys x).qs.getD (lvl x + 1) 0
      let ql := (keys x).qs.getD (lvl x) 0
      let t := ckksMulRescaleResidues (d x) qh ql (keys x).b
        ((keys x).ksLens.getD (lvl x + 1) 0) ((keys x).rlks.getD (lvl x + 1) []) p.2 p.1
      [ctSubResidues ql (ctAddResidues ql t t) (ckksDropLevelResidues (d x) qh ql
          ((keys x).deltas.getD (lvl x + 1) 0)
          ((prev x).getD 1 (List.replicate (d x) 0, List.replicate (d x) 0))),
       ckksChebDouble (d x) qh ql (keys x).b ((keys x).ksLens.getD (lvl x + 1) 0)
          ((keys x).deltas.getD (lvl x) 0) ((keys x).rlks.getD (lvl x + 1) []) p.2])
    hpairs ((computableInPolyTime_ctSubResidues (hql.comp hf)
      (computableInPolyTime_ctAddResidues (hql.comp hf) ht ht) (hx1.comp hf)).cons'
      ((computableInPolyTime_ckksChebDouble (hd.comp hf) (hqh.comp hf) (hql.comp hf)
        (hb_k.comp hf) (hksl.comp hf) (hdl.comp hf) (hrlk.comp hf) hs.snd').cons'
        (ComputableInPolyTime.const (encOut := encList encCtResidues) [])))
  have hres := ComputableInPolyTime.listTakeWithInput
    ((ComputableInPolyTime.listAppend encCtResidues).comp
      (hdrop.prod (ComputableInPolyTime.ite hcond hle_br hgt_br)))
    (ComputableInPolyTime.unary_succ.comp hmax)
  simpa only [Function.comp_apply, ckksChebBabyStep, decide_eq_true_eq] using hres

/-- `ckksChebBabyTableResidues` is computable in uniform polynomial time with unary `d` and
`maxBaby`, and binary `b`, `ℓ`, `keys`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBabyTableResidues {α : Type} {enc : α ↪ List Bool}
    {d b ℓ maxBaby : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hmax : ComputableInPolyTime maxBaby enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebBabyTableResidues (d x) (b x) (ℓ x) (maxBaby x) (keys x) (ct_x x))
      enc (encList encCtResidues) := by
  let maxLen (x : α) := d x + (encCtResidues (ct_x x)).length
  let maxBits (x : α) := (encNat 0).length + (encIntBin 0).length +
    (encCKKSLeveledKeysResidues (keys x)).length + (encCtResidues (ct_x x)).length
  have hsteps := computableInPolyTime_minUnary hb hmax
  have hl0 : ComputableInPolyTime (fun x => ℓ x + min (b x) (maxBaby x)) enc encNat := by
    realize_ppt
  have ⟨_, hq0, _, hd0, _⟩ := computableInPolyTime_keysLookup hkeys hl0 hl0
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => (maxBaby x + 2) * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1)) := by
    have ⟨_, _, _, _⟩ := (⟨hd.polyBounded_length, hmax.polyBounded_length,
      hkeys.polyBounded_length, hct.polyBounded_length⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  exact ComputableInPolyTime.foldlWith_inv
    (step := fun (par : ((ℕ × ℕ) × CKKSLeveledKeysResidues) × (ℕ × ℕ)) prev i =>
      ckksChebBabyStep par.1.1.1 (par.2.1 + par.2.2 - 1 - i) par.1.1.2 par.1.2 prev)
    (((hd.prod hmax).prod hkeys).prod (hℓ.prod (by realize_ppt))) (.range_binary' hsteps)
    ((computableInPolyTime_ckksScalarResidues hd hq0 hd0).cons' (hct.cons' (.const [])))
    (computableInPolyTime_ckksChebBabyStep
      (by polytime) (by realize_ppt) (by polytime) (by polytime) (by polytime))
    (fun x prev => prev.length ≤ maxBaby x + 2 ∧ ∀ ct ∈ prev, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, fun _ hct' => (List.mem_cons.mp hct').elim
      (· ▸ ckksScalarResidues_ctBounded _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (fun h => List.mem_singleton.mp h ▸ ctBounded_input_le (ct_x x)
        (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _))⟩)
    (fun x _ _ _ _ => And.imp_left Nat.le_succ_of_le (ckksChebBabyStep_ctBounded _ _ _ (maxLen x)
      (maxBits x) _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    hsize (fun _ _ h => length_encList_le_mul _ h.1 fun _ c => ctBounded_enc_le (h.2 _ c))

/-- `ckksChebGiantChainResidues` is computable in uniform polynomial time with unary `d` and
`maxSteps`, and binary `s`, `ℓ`, `keys`, and `g`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebGiantChainResidues {α : Type} {enc : α ↪ List Bool}
    {d s ℓ maxSteps : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {g : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hs : ComputableInPolyTime s enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hmax : ComputableInPolyTime maxSteps enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hg : ComputableInPolyTime g enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebGiantChainResidues (d x) (s x) (ℓ x) (maxSteps x) (keys x) (g x))
      enc (encList encCtResidues) := by
  let maxLen (x : α) := d x + (encCtResidues (g x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (g x)).length
  have hsteps := computableInPolyTime_minUnary hs hmax
  have hsteps_b : ComputableInPolyTime (fun x => min (s x) (maxSteps x)) enc encNat := by
    realize_ppt
  let encStep := encProd (encProd (encProd (encProd encUnary encCKKSLeveledKeysResidues)
    (encProd encNat encNat)) (encList encCtResidues)) encNat
  let hp1 := ComputableInPolyTime.fst (encProd (encProd (encProd encUnary
    encCKKSLeveledKeysResidues) (encProd encNat encNat)) (encList encCtResidues)) encNat
  have ⟨hqh, hql, _, hdl, hb_s, hksl, hrlk⟩ := computableInPolyTime_keysLookup
    hp1.fst'.fst'.snd'
    (by realize_ppt : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × ℕ =>
        p.1.1.2.1 + p.1.1.2.2 - 1 - p.2 + 1) encStep encNat)
    (by realize_ppt : ComputableInPolyTime
      (fun p : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) × List (List ℕ × List ℕ)) × ℕ =>
        p.1.1.2.1 + p.1.1.2.2 - 1 - p.2) encStep encNat)
  have hstep := (computableInPolyTime_ckksChebDouble hp1.fst'.fst'.fst' hqh hql hb_s hksl hdl hrlk
    (ComputableInPolyTime.listGetD_dyn hp1.snd' (ComputableInPolyTime.const 0)
      (computableInPolyTime_zeroCt hp1.fst'.fst'.fst'))).cons' hp1.snd'
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => (maxSteps x + 1) * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1)) := by
    have ⟨_, _, _, _⟩ := (⟨hd.polyBounded_length, hmax.polyBounded_length,
      hkeys.polyBounded_length, hg.polyBounded_length⟩ : _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (step := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × ℕ)) acc i =>
      let lvl := par.2.1 + par.2.2 - 1 - i
      ckksChebDouble par.1.1 (par.1.2.qs.getD (lvl + 1) 0) (par.1.2.qs.getD lvl 0)
        par.1.2.b (par.1.2.ksLens.getD (lvl + 1) 0) (par.1.2.deltas.getD lvl 0)
        (par.1.2.rlks.getD (lvl + 1) [])
        (acc.getD 0 (List.replicate par.1.1 0, List.replicate par.1.1 0)) :: acc)
    ((hd.prod hkeys).prod (hℓ.prod hsteps_b))
    (ComputableInPolyTime.range_binary' (ComputableInPolyTime.unary_sub.comp
      (hsteps.prod (ComputableInPolyTime.const 1))))
    (hg.cons' (ComputableInPolyTime.const [])) hstep
    (fun x pre acc => acc.length ≤ pre.length + 1 ∧ ∀ ct ∈ acc, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, fun _ hct' => List.mem_singleton.mp hct' ▸
      ctBounded_input_le (g x) (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩)
    (fun x _ _ _ _ hinv => ⟨by
      rw [List.length_cons, List.length_append]
      exact Nat.succ_le_succ hinv.1, fun ct hct' => (List.mem_cons.mp hct').elim
      (· ▸ ckksChebDouble_ctBounded _ _ _ _ _ (maxLen x) (maxBits x) _ _ _ (Nat.le_add_right _ _)
        (keys_qs_getD_le (keys x) _ (Nat.le_add_right _ _))
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) (hinv.2 ct)⟩)
    hsize (fun x pre _ hpre hinv => by
      have hp : pre.length ≤ min (s x) (maxSteps x) - 1 := by simpa using hpre.length_le
      exact length_encList_le_mul encCtResidues (by omega) fun _ hct' =>
        ctBounded_enc_le (hinv.2 _ hct'))).1
  have hite := ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_le' hsteps (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const []) hfold
  simpa only [Function.comp_apply, ckksChebGiantChainResidues, Nat.le_zero, decide_eq_true_eq]
    using hite

/-- `ckksChebCombineStep` is computable in uniform polynomial time with unary `d` and binary
`keys`, `st`, and `giant`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebCombineStep {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {st : α → List (List ℕ × List ℕ) × ℕ} {giant : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hst : ComputableInPolyTime st enc (encProd (encList encCtResidues) encNat))
    (hg : ComputableInPolyTime giant enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksChebCombineStep (d x) (keys x) (st x) (giant x))
      enc (encProd (encList encCtResidues) encNat) := by
  let encP := encProd (encProd encUnary encCKKSLeveledKeysResidues) (encProd encNat encCtResidues)
  let hp := ComputableInPolyTime.fst (encProd encP encCtResidues) encCtResidues
  let hp1 := hp.fst'
  have ⟨hqh, hql, hdh, _, hb_q, hksl, hrlk⟩ := computableInPolyTime_keysLookup hp1.fst'.snd'
    hp1.snd'.fst' (by realize_ppt : ComputableInPolyTime
      (fun q : (((ℕ × CKKSLeveledKeysResidues) × (ℕ × (List ℕ × List ℕ))) ×
        (List ℕ × List ℕ)) × (List ℕ × List ℕ) => q.1.1.2.1 - 1)
      (encProd (encProd encP encCtResidues) encCtResidues) encNat)
  have hpa := (ComputableInPolyTime.pairAdjacentWith (encP := encP)
    (f := fun (par : (ℕ × CKKSLeveledKeysResidues) × (ℕ × (List ℕ × List ℕ))) qCt rCt =>
      ctAddResidues (par.1.2.qs.getD (par.2.1 - 1) 0)
        (ckksMulRescaleResidues par.1.1 (par.1.2.qs.getD par.2.1 0)
          (par.1.2.qs.getD (par.2.1 - 1) 0) par.1.2.b (par.1.2.ksLens.getD par.2.1 0)
          (par.1.2.rlks.getD par.2.1 []) par.2.2 qCt)
        (ckksDropLevelResidues par.1.1 (par.1.2.qs.getD par.2.1 0)
          (par.1.2.qs.getD (par.2.1 - 1) 0) (par.1.2.deltas.getD par.2.1 0) rCt))
    (computableInPolyTime_ctAddResidues hql (computableInPolyTime_ckksMulRescaleResidues
      hp1.fst'.fst' hqh hql hb_q hksl hrlk hp1.snd'.snd' hp.snd')
      (computableInPolyTime_ckksDropLevelResidues hp1.fst'.fst' hqh hql hdh
        (ComputableInPolyTime.snd _ _)))).comp
    (((hd.prod hkeys).prod (hst.snd'.prod hg)).prod hst.fst')
  exact hpa.prod (by realize_ppt)

/-- `ckksChebBSGSResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `ℓ`, `keys`, `leafCoeffs`, and `ct_x` (`maxBaby` and `maxSteps` are derived from
`leafCoeffs`). -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBSGSResidues {α : Type} {enc : α ↪ List Bool}
    {d b s ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {leafCoeffs : α → List (List ℤ)} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hleaf : ComputableInPolyTime leafCoeffs enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksChebBSGSResidues (d x) (b x) (s x) (ℓ x) (keys x) (leafCoeffs x) (ct_x x))
      enc encCtResidues := by
  let maxLen (x : α) := d x + (encCtResidues (ct_x x)).length
  let maxBits (x : α) := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct_x x)).length
  have hzero := computableInPolyTime_zeroCt hd
  have hmaxB := (ComputableInPolyTime.length_list encIntBin).comp
    (ComputableInPolyTime.listGetDWithInput hleaf (.const 0) [])
  have hl0 : ComputableInPolyTime (fun x => ℓ x + s x) enc encNat := by realize_ppt
  have hl1 : ComputableInPolyTime (fun x => ℓ x + s x + 1) enc encNat := by realize_ppt
  have htbl := computableInPolyTime_ckksChebBabyTableResidues hd hb hl1 hmaxB hkeys hct
  have ⟨hq1, hq0, hd1, _⟩ := computableInPolyTime_keysLookup hkeys hl1 hl0
  have hgiants := computableInPolyTime_ckksChebGiantChainResidues hd hs hℓ
    ((ComputableInPolyTime.length_list (encList encIntBin)).comp hleaf) hkeys
    (computableInPolyTime_ckksDropLevelResidues hd hq1 hq0 hd1 (.listGetD_dyn htbl hmaxB hzero))
  have hcur0 := ComputableInPolyTime.mapWith (computableInPolyTime_ckksLinCombRescaleResidues
    (hd.comp (.fst _ _)) (hq1.comp (.fst _ _)) (hq0.comp (.fst _ _)) (.snd enc _)
    ((ComputableInPolyTime.listTakeWithInput htbl hmaxB).comp (.fst _ _))) .id' hleaf
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 2 * ((leafCoeffs x).length * (2 * (3 * (maxLen x * (2 * maxBits x + 1)) + 1) + 1))
        + 1 + (encNat (ℓ x + s x)).length) := by
    have ⟨_, _, _, _, _⟩ := (⟨hd.polyBounded_length, hkeys.polyBounded_length,
      hleaf.polyBounded_length, hct.polyBounded_length, hl0.polyBounded_length⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hres := ComputableInPolyTime.foldlWith_inv
    (step := fun (par : ℕ × CKKSLeveledKeysResidues) st g => ckksChebCombineStep par.1 par.2 st g)
    (hd.prod hkeys) ((ComputableInPolyTime.listReverse encCtResidues).comp hgiants) (hcur0.prod hl0)
    (computableInPolyTime_ckksChebCombineStep (by polytime) (by polytime) (by polytime)
      (by polytime))
    (fun x st => st.1.length ≤ (leafCoeffs x).length ∧ st.2 ≤ ℓ x + s x ∧
      ∀ ct ∈ st.1, ctBounded (maxLen x) (maxBits x) ct)
    (fun x => ⟨by simp, le_rfl, fun _ hct' => let ⟨_, _, h⟩ := List.mem_map.mp hct'
      h ▸ ckksLinCombRescaleResidues_ctBounded _ _ _ (maxLen x) (maxBits x) _ _ (Nat.le_add_right
        _ _) (keys_qs_getD_le _ _ (Nat.le_add_right _ _)) ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))⟩)
    (fun x st g _ hinv =>
      ⟨(pairAdjacent_length _ _).le.trans ((Nat.div_le_self _ _).trans hinv.1),
       (Nat.sub_le _ _).trans hinv.2.1, fun ct hct' =>
        let ⟨qCt, _, rCt, _, h⟩ := (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 ct hct'
        h ▸ ctAdd_bounded_of_mul (d x) ((keys x).qs.getD st.2 0) ((keys x).qs.getD (st.2 - 1) 0)
          (keys x).b ((keys x).ksLens.getD st.2 0) (maxLen x) (maxBits x)
          ((keys x).rlks.getD st.2 []) g qCt _ (Nat.le_add_right _ _)
          (keys_qs_getD_le (keys x) _ (Nat.le_add_right _ _))
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) fun hq0 => by
            rw [hq0]
            exact (ckksLinCombRescaleResidues_zero_target (d x) ((keys x).qs.getD st.2 0)
              (maxLen x) [(keys x).deltas.getD st.2 0] [rCt] (Nat.le_add_right _ _)).2.2⟩)
    hsize (fun _ _ hinv =>
      have := length_encList_le_mul encCtResidues hinv.1 fun _ h => ctBounded_enc_le (hinv.2.2 _ h)
      have := length_encNat_mono hinv.2.1
      by simpa only [encProd_apply, List.length_append, length_delimit] using by omega)
  exact ComputableInPolyTime.listGetD_dyn (.comp (.fst _ _) hres) (.const 0) hzero

/-- `ckksChebBSGSDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`b`, `s`, `ℓ`, `keys`, `leafCoeffs`, `s_key`, `a`, `m`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksChebBSGSDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d b s ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {leafCoeffs : α → List (List ℤ)} {s_key : α → List ℤ}
    {a : α → List ℕ} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encNat)
    (hs : ComputableInPolyTime s enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hleaf : ComputableInPolyTime leafCoeffs enc (encList (encList encIntBin)))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksChebBSGSDecryptResidues (d x) (b x) (s x) (ℓ x) (keys x)
        (leafCoeffs x) (s_key x) (a x) (m x) (e x))
      enc (encList encIntBin) := by
  have hqsr : ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) := by polytime
  have hqt := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqsr (by realize_ppt :
    ComputableInPolyTime (fun x => ℓ x + b x + s x + 1) enc encNat)
  have hq0 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hqsr hℓ
  have hst := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqt.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hs0 := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hq0.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hct := computableInPolyTime_ckksEncryptResidues hd hqt hst ha hm he
  have hout := computableInPolyTime_ckksChebBSGSResidues hd hb hs hℓ hkeys hleaf hct
  exact computableInPolyTime_ckksDecryptIntResidues hd hq0 hs0 hout

/-! ### 4. Concrete Active, Boundary, and Input-Separation Witnesses -/

private def witKeys : CKKSLeveledKeysResidues where
  qs := [16, 32, 64, 128]
  deltas := [2, 2, 2, 2]
  b := 2
  ksLens := [2, 3, 4, 5]
  rlks := [
    [([3, 5], [7, 9]), ([11, 13], [1, 3])],
    [([5, 7], [11, 13]), ([17, 19], [23, 29]), ([3, 1], [9, 5])],
    [([13, 17], [19, 23]), ([29, 31], [37, 41]), ([7, 11], [13, 17]), ([5, 9], [3, 1])],
    [([19, 23], [29, 31]), ([37, 41], [43, 47]), ([11, 13], [17, 19]),
     ([7, 5], [3, 1]), ([2, 3], [5, 7])]
  ]

private def witCt : List ℕ × List ℕ := ([12, 5], [27, 3])
private def witCt2 : List ℕ × List ℕ := ([7, 9], [20, 14])
private def witLeaves : List (List ℤ) := [[3, -2], [1, 4]]
private def witLeavesB2 : List (List ℤ) := [[3, -2, 1, 5]]
private def witSKey : List ℤ := [-1, 1]
private def witA : List ℕ := [17, 29]
private def chebWitM : List ℤ := [48, -12]
private def witE : List ℤ := [1, -1]

-- Active evaluations matching `q ℓ = 2 ^ (4 + ℓ), Δ ℓ = 2, b = 2, ksLen ℓ = ℓ + 2`,
-- including `b = 2` baby-step doubling (the `prev.length > 2` branch) and `ckksChebCombineStep`.
private example :
    ckksScalarResidues 2 64 (-5) = ([0, 0], [59, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [3, -2] [witCt, witCt2] = ([11, 31], [21, 23]) ∧
    ckksDropLevelResidues 2 64 32 2 witCt = ([12, 5], [27, 3]) ∧
    ckksDropLevelsResidues 2 2 0 witKeys witCt = ([12, 5], [11, 3]) ∧
    ckksChebBabyTableResidues 2 1 2 2 witKeys witCt =
      [([0, 0], [2, 0]), ([12, 5], [27, 3]), ([50, 34], [46, 52])] ∧
    ckksChebBabyTableResidues 2 2 0 4 witKeys witCt =
      [([0, 0], [2, 0]), ([12, 5], [11, 3]), ([4, 8], [14, 4]),
       ([14, 1], [9, 3]), ([4, 2], [12, 6])] ∧
    ckksChebGiantChainResidues 2 1 0 2 witKeys witCt = [witCt] ∧
    ckksChebGiantChainResidues 2 2 0 3 witKeys witCt = [([4, 24], [14, 20]), witCt] ∧
    ckksChebCombineStep 2 witKeys ([witCt, witCt2], 2) ([3, 1], [5, 7]) =
      ([([31, 19], [20, 5])], 1) ∧
    ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt = ([4, 2], [4, 14]) ∧
    ckksChebBSGSResidues 2 2 0 0 witKeys witLeavesB2 witCt = ([6, 12], [15, 10]) ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE = [2, 5] := by
  decide +kernel

-- Isolated boundary witnesses (`d = 0`, `q = 0`, `q' = 0`, `q = 1`, `cs = []`, `cts = []`,
-- `k = 0`, `k > qs.length`, `b = 0`, `maxBaby = 0`, `s = 0`, `maxSteps = 0`, empty `leafCoeffs`).
private example :
    ckksScalarResidues 0 64 5 = ([], []) ∧
    ckksScalarResidues 2 0 5 = ([0, 0], [5, 0]) ∧
    ckksDropLevelResidues 2 0 32 2 witCt = ([0, 0], [0, 0]) ∧
    ckksDropLevelResidues 2 64 0 2 witCt = ([0, 0], [0, 0]) ∧
    ckksDropLevelResidues 2 1 32 2 witCt = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 0 32 [3] [witCt] = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [] [witCt] = ([0, 0], [0, 0]) ∧
    ckksLinCombRescaleResidues 2 64 32 [3] [] = ([0, 0], [0, 0]) ∧
    ckksDropLevelsResidues 2 0 0 witKeys witCt = witCt ∧
    ckksDropLevelsResidues 2 10 0 witKeys witCt = ckksDropLevelsResidues 2 4 0 witKeys witCt ∧
    ckksChebBabyTableResidues 2 0 2 1 witKeys witCt = [([0, 0], [2, 0]), witCt] ∧
    ckksChebBabyTableResidues 2 1 2 0 witKeys witCt = [([0, 0], [2, 0]), witCt] ∧
    ckksChebGiantChainResidues 2 0 0 2 witKeys witCt = [] ∧
    ckksChebGiantChainResidues 2 2 0 0 witKeys witCt = [] ∧
    ckksChebBSGSResidues 2 0 0 0 witKeys [[3]] witCt = ([0, 0], [3, 0]) ∧
    ckksChebBSGSResidues 2 1 1 0 witKeys [] witCt = ([0, 0], [0, 0]) := by
  decide +kernel

-- Isolated separations: `leafCoeffs`, `rlks`, `s_key`, `a`, `m`, `e`, short `keys` (`top`),
-- `maxBaby < 2 ^ b`, and `maxSteps < s`.
private example :
    ckksChebBSGSResidues 2 1 1 0 witKeys [[3, -2], [1, 5]] witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBSGSResidues 2 1 1 0
        { witKeys with rlks := witKeys.rlks.set 1 [([1, 2], [3, 4]), ([5, 6], [7, 8]),
          ([9, 10], [11, 12])] } witLeaves witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves [1, 1] witA chebWitM witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey [18, 29] chebWitM witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA [49, -12] witE ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM [2, -1] ≠
      ckksChebBSGSDecryptResidues 2 1 1 0 witKeys witLeaves witSKey witA chebWitM witE ∧
    ckksChebBSGSResidues 2 1 1 0 { witKeys with qs := witKeys.qs.take 2 } witLeaves witCt ≠
      ckksChebBSGSResidues 2 1 1 0 witKeys witLeaves witCt ∧
    ckksChebBabyTableResidues 2 2 0 2 witKeys witCt ≠
      ckksChebBabyTableResidues 2 2 0 4 witKeys witCt ∧
    ckksChebGiantChainResidues 2 2 0 1 witKeys witCt ≠
      ckksChebGiantChainResidues 2 2 0 2 witKeys witCt := by
  decide +kernel

-- Zero-binder semantic chain instantiating `*_eq` and `decode_*_eq_decrypt` on a genuine
-- `LeveledParams 1` (`q ℓ = 2 ^ (4 + ℓ), Δ ℓ = 2, b = 2, ksLen ℓ = ℓ + 2`) with pinned outputs.
private example :
    let P : LeveledParams 1 :=
      ⟨fun ℓ => 2 ^ (4 + ℓ), fun _ => Nat.pow_pos (by decide),
       fun _ => 2, fun _ => by norm_num,
       fun ℓ => by
         have : (2 : ℝ) ^ (4 + (ℓ + 1)) = (2 : ℝ) ^ (4 + ℓ) * 2 := by
           rw [show 4 + (ℓ + 1) = (4 + ℓ) + 1 by omega, pow_succ]
         have hpos : (2 : ℝ) ^ (4 + ℓ) ≠ 0 := pow_ne_zero _ (by norm_num)
         rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, this]
         field_simp,
       2, fun ℓ => ℓ + 2, fun _ => Nat.pow_le_pow_right (by decide) (by omega), 1, 1, 1⟩
    let rlk (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) :=
      ⟨fun j => ⟨Negacyclic.ofCoeffs fun i =>
          (((witKeys.rlks.getD k []).getD j.val ([], [])).1.getD i.val 0 : ZMod (P.q k)),
        Negacyclic.ofCoeffs fun i =>
          (((witKeys.rlks.getD k []).getD j.val ([], [])).2.getD i.val 0 : ZMod (P.q k))⟩⟩
    let c : Fin (2 ^ (1 + 1)) → ℝ := ![1 / 2, 3 / 2, 3 / 2, -1 / 2]
    let s_key : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witSKey.getD i.val 0
    let a : Negacyclic (ZMod (P.q 3)) (2 ^ 1) := Negacyclic.ofCoeffs fun i => witA.getD i.val 0
    let msg : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => chebWitM.getD i.val 0
    let e : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => witE.getD i.val 0
    let ct_x := encrypt (castPoly s_key) a msg e
    leveledKeysResidues P rlk 3 = witKeys ∧
    chebBSGSLeafCoeffs P 1 1 0 c = witLeaves ∧
    ctResidues ct_x = ckksEncryptResidues 2 128
      (witSKey.map fun z => (z % (128 : ℤ)).toNat) witA chebWitM witE ∧
    ctResidues (ckksChebBSGS P rlk 1 1 0 c ct_x) = ([5, 1], [12, 9]) ∧
    List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk 1 1 0 c ct_x).phase
      (castPoly (q := P.q 0) s_key))).coeffs = [2, 5] ∧
    decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i =>
        (ckksChebBSGSDecryptResidues 2 1 1 0 (leveledKeysResidues P rlk 3)
          (chebBSGSLeafCoeffs P 1 1 0 c) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s_key)
        (ckksChebBSGS P rlk 1 1 0 c ct_x) := by
  intro P rlk c s_key a msg e ct_x
  have hkeys : leveledKeysResidues P rlk 3 = witKeys := by
    simp only [leveledKeysResidues, witKeys, kskResidues, ctResidues, polyResidues, P, rlk,
      List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
      List.getD_cons_succ, ZMod.val_natCast, show round (2 : ℝ) = 2 by norm_num]
    decide
  have hleaves : chebBSGSLeafCoeffs P 1 1 0 c = witLeaves := by
    simp only [chebBSGSLeafCoeffs, chebQuot, chebRem, witLeaves, List.ofFn_succ, List.ofFn_zero,
      P, c, Fin.cast_mk]
    norm_num
  have hs' : List.ofFn s_key.coeffs = witSKey := by decide
  have ha' : polyResidues a.coeffs = witA := by
    simp only [polyResidues, a, witA, P, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, ZMod.val_natCast]
    decide
  have hm' : List.ofFn msg.coeffs = chebWitM := by decide
  have he' : List.ofFn e.coeffs = witE := by decide
  have hsp : polyResidues (castPoly (q := P.q 3) s_key).coeffs =
      witSKey.map fun z => (z % (128 : ℤ)).toNat := by
    simp only [polyResidues, castPoly, s_key, witSKey, P, List.ofFn_succ, List.ofFn_zero,
      List.map_cons, List.map_nil]
    decide
  have hct : ctResidues ct_x = ckksEncryptResidues 2 128
      (witSKey.map fun z => (z % (128 : ℤ)).toNat) witA chebWitM witE := by
    rw [← ckksEncryptResidues_eq (by decide), hsp, ha', hm', he']
    rfl
  have heval : ctResidues (ckksChebBSGS P rlk 1 1 0 c ct_x) = ([5, 1], [12, 9]) := by
    rw [← ckksChebBSGSResidues_eq P rlk le_rfl c ct_x, hkeys, hleaves, hct]
    decide +kernel
  have hdec : List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk 1 1 0 c ct_x).phase
      (castPoly (q := P.q 0) s_key))).coeffs = [2, 5] := by
    rw [← ckksChebBSGSDecryptResidues_eq P rlk le_rfl c s_key a msg e, hkeys, hleaves,
      hs', ha', hm', he']
    decide +kernel
  exact ⟨hkeys, hleaves, hct, heval, hdec,
    decode_ckksChebBSGSDecryptResidues_eq_decrypt P rlk le_rfl c s_key a msg e⟩

end Cslib.Crypto.RLWE.CKKS
