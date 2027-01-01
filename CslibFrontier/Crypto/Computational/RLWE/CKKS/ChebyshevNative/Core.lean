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

import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Native Residue Arithmetic and Exactness for Leveled CKKS Chebyshev BSGS

Core definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, and decoding / error-bound
bridges for the leveled CKKS Paterson–Stockmeyer Chebyshev evaluator in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`. Uniform `@[fun_prop]`
polynomial-time witnesses and concrete witnesses live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ChebyshevNative.lean` (background:
[CheonHanKimKimSong2018, CheonKimKimSong2017]).

## Scope

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
plus level-table bounds guarded on non-trivial output modulus/size: `P.q ℓ ≠ 1 → ℓ + 1 ≤ top`
(`ckksChebBabyStep_eq`, `ckksChebCombineStep_eq`), `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`
(`ckksDropLevelsResidues_eq`), `P.q ℓ ≠ 1 → ℓ + r ≤ top` (`ckksChebBabyTableResidues_eq`),
`2 ≤ s → ℓ + s ≤ top` (`ckksChebGiantChainResidues_eq`), `P.q ℓ ≠ 1 → ℓ + s + 1 ≤ top`
(`ckksChebBSGSRec_fold_eq`), `P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top` (`ckksChebBSGSResidues_eq`,
`ckksChebBSGSDecryptResidues_eq`), `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top`
(`decode_ckksChebBSGSDecryptResidues_eq_decrypt`), and `ℓ + b + s + 1 ≤ top`
(`decode_ckksChebBSGSDecryptResidues_error_le`), plus stage cap bounds `r ≠ 0 → 2 ^ r ≤ maxBaby`
(`ckksChebBabyTableResidues_eq`), `2 ^ (r + 1) ≤ maxBaby` (`ckksChebBabyStep_eq`), and
`s ≤ maxSteps` (`ckksChebGiantChainResidues_eq`). `decode_ckksChebBSGSDecryptResidues_error_le`
inherits the analytic input and no-wrap-around hypotheses from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean`.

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
* `Cslib.Crypto.RLWE.CKKS.leveledKeys_qs_getD`, `Cslib.Crypto.RLWE.CKKS.leveledKeys_deltas_getD`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeys_ksLens_getD`,
  `Cslib.Crypto.RLWE.CKKS.leveledKeys_rlks_getD`, `Cslib.Crypto.RLWE.CKKS.keys_q1`,
  `Cslib.Crypto.RLWE.CKKS.ctResidues_q1`, `Cslib.Crypto.RLWE.CKKS.ckksScalar_len_q1`,
  `Cslib.Crypto.RLWE.CKKS.linComb_len_q1`, `Cslib.Crypto.RLWE.CKKS.mulRescale_len_q1`,
  `Cslib.Crypto.RLWE.CKKS.ckksChebBSGSResidues_len_q1`: shared key-lookup and `q ≤ 1` collapse
  lemmas reused by downstream native CKKS evaluators.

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

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).qs` recovers `P.q k`. -/
theorem leveledKeys_qs_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).qs.getD k 0 = P.q k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).deltas` recovers
`round (P.Δ k)`. -/
theorem leveledKeys_deltas_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).deltas.getD k 0 = round (P.Δ k) :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).ksLens` recovers `P.ksLen k`. -/
theorem leveledKeys_ksLens_getD {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    (leveledKeysResidues P rlk top).ksLens.getD k 0 = P.ksLen k :=
  List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0

/-- Looking up level `k ≤ top` in `(leveledKeysResidues P rlk top).rlks` recovers
`kskResidues (rlk k)`. -/
theorem leveledKeys_rlks_getD {m top k : ℕ} (P : LeveledParams m)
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

private abbrev ctLen (d : ℕ) (c : List ℕ × List ℕ) := c.1.length = d ∧ c.2.length = d
private abbrev ctZ (d : ℕ) := (List.replicate d 0, List.replicate d 0)

/-- When `P.q ℓ = 1`, `leveledKeysResidues` reports modulus `≤ 1` at level `ℓ`, and reports
scale `0` whenever the looked-up modulus is `0` (out of range). -/
theorem keys_q1 {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hq : P.q ℓ = 1) :
    let K := leveledKeysResidues P rlk top
    K.qs.getD ℓ 0 ≤ 1 ∧ (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) := by
  by_cases h : ℓ ≤ top
  · exact ⟨by rw [leveledKeys_qs_getD P rlk h, hq],
      fun h0 => absurd (by rwa [leveledKeys_qs_getD P rlk h, hq] at h0) one_ne_zero⟩
  · simp only [leveledKeysResidues, List.getD_eq_getElem?_getD]
    have hnone : top + 1 ≤ ℓ := Nat.lt_of_not_ge h
    rw [List.getElem?_eq_none (List.length_ofFn.symm ▸ hnone),
      List.getElem?_eq_none (List.length_ofFn.symm ▸ hnone)]
    simp

/-- A ciphertext modulo `P.q ℓ = 1` encodes as the pair of length-`2 ^ m` zero residue lists. -/
theorem ctResidues_q1 {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) :
    ctResidues ct = (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
  have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
  have hz (p : Negacyclic (ZMod (P.q ℓ)) (2 ^ m)) :
      polyResidues p.coeffs = List.replicate (2 ^ m) 0 := by
    simp [polyResidues, show ∀ i, p.coeffs i = 0 from fun i => Subsingleton.elim _ 0]
  exact Prod.ext (hz ct.mask) (hz ct.body)

/-- `ckksScalarResidues` produces component length `d` and collapses to zero when `q ≤ 1` (with
`dl = 0` at `q = 0`). -/
theorem ckksScalar_len_q1 (d q : ℕ) (dl : ℤ) :
    ((ckksScalarResidues d q dl).1.length = d ∧ (ckksScalarResidues d q dl).2.length = d) ∧
      (q ≤ 1 → (q = 0 → dl = 0) → ckksScalarResidues d q dl =
        (List.replicate d 0, List.replicate d 0)) := by
  refine ⟨by cases d <;> simp [ckksScalarResidues], fun hq hd => ?_⟩
  cases d with
  | zero => simp [ckksScalarResidues]
  | succ d' =>
    cases q with
    | zero => simp [ckksScalarResidues, hd rfl, List.replicate_succ]
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      simp [ckksScalarResidues, List.replicate_succ]

private theorem linComb_foldl_len (d q : ℕ) :
    ∀ (ps : List (ℤ × (List ℕ × List ℕ))) a,
      (∀ p ∈ ps, d ≤ p.2.1.length ∧ d ≤ p.2.2.length) → ctLen d a →
      ctLen d (ps.foldl (fun a p => ctAddResidues q a (ctScalarMulResidues q p.1 p.2)) a)
  | [], _, _, ha => ha
  | p :: ps, _, hp, ha => linComb_foldl_len d q ps _ (fun x hx => hp x (.tail _ hx))
      ⟨by simp [ctAddResidues, addResidues, ctScalarMulResidues, ha.1,
            Nat.min_eq_left (hp p List.mem_cons_self).1],
       by simp [ctAddResidues, addResidues, ctScalarMulResidues, ha.2,
            Nat.min_eq_left (hp p List.mem_cons_self).2]⟩

/-- `ckksLinCombRescaleResidues` preserves component length `d` and collapses to zero when
`q' ≤ 1`. -/
theorem linComb_len_q1 (d q q' : ℕ) (cs : List ℤ) (cts : List (List ℕ × List ℕ))
    (hcts : ∀ c ∈ cts, d ≤ c.1.length ∧ d ≤ c.2.length) :
    ((ckksLinCombRescaleResidues d q q' cs cts).1.length = d ∧
      (ckksLinCombRescaleResidues d q q' cs cts).2.length = d) ∧
      (q' ≤ 1 → ckksLinCombRescaleResidues d q q' cs cts =
        (List.replicate d 0, List.replicate d 0)) := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq]
  · have hl := linComb_foldl_len d q (cs.zip cts) (ctZ d)
      (fun p hp => hcts p.2 (List.of_mem_zip hp).2) (by simp)
    exact ⟨by simpa [ckksLinCombRescaleResidues, hq, ctModSwitchResidues, ctLen] using hl,
      fun hq' => by
        simp [ckksLinCombRescaleResidues, hq, ctModSwitchResidues,
          Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq'), hl.1, hl.2]⟩

/-- `ckksMulRescaleResidues` preserves component length `d` and collapses to zero when `q' ≤ 1`. -/
theorem mulRescale_len_q1 (d q q' b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (c₁ c₂ : List ℕ × List ℕ) :
    ((ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂).1.length = d ∧
      (ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂).2.length = d) ∧
      (q' ≤ 1 → ckksMulRescaleResidues d q q' b ℓ rlk c₁ c₂ =
        (List.replicate d 0, List.replicate d 0)) := by
  cases q with
  | zero => simp [ckksMulRescaleResidues_zero_q]
  | succ q'' =>
    have hl : ctLen d (mulRelinResidues d (q'' + 1) b ℓ rlk c₁ c₂) := by
      simp [ctLen, mulRelinResidues, relinResidues, keySwitchResidues, keySwitchWithResidues,
        ctSubResidues, subResidues, padResidues, negacyclicInnerResidues, ctTensorResidues]
    exact ⟨by simpa [ckksMulRescaleResidues, ctModSwitchResidues, ctLen] using hl, fun hq' => by
      simp [ckksMulRescaleResidues, ctModSwitchResidues,
        Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq'), hl.1, hl.2]⟩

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

private theorem ckksChebBabyStep_mem (d ℓ maxBaby : ℕ) (K : CKKSLeveledKeysResidues)
    (prev : List (List ℕ × List ℕ)) (hp : ∀ c ∈ prev, d ≤ c.1.length ∧ d ≤ c.2.length) :
    ∀ c ∈ ckksChebBabyStep d ℓ maxBaby K prev, ctLen d c ∧
      (K.qs.getD ℓ 0 ≤ 1 → (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) → c = ctZ d) := by
  intro c hc
  have hdl c' (h' : d ≤ c'.1.length ∧ d ≤ c'.2.length) := linComb_len_q1 d (K.qs.getD (ℓ + 1) 0)
    (K.qs.getD ℓ 0) [K.deltas.getD (ℓ + 1) 0] [c'] (by simpa using h')
  have hsc := ckksScalar_len_q1 d (K.qs.getD ℓ 0) (K.deltas.getD ℓ 0)
  have ht a e (ha : ctLen d a) (he : ctLen d e) (az : K.qs.getD ℓ 0 ≤ 1 → a = ctZ d)
      (ez : K.qs.getD ℓ 0 ≤ 1 → (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) → e = ctZ d) :
      ctLen d (ctSubResidues (K.qs.getD ℓ 0) (ctAddResidues (K.qs.getD ℓ 0) a a) e) ∧
      (K.qs.getD ℓ 0 ≤ 1 → (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) →
        ctSubResidues (K.qs.getD ℓ 0) (ctAddResidues (K.qs.getD ℓ 0) a a) e = ctZ d) :=
    ⟨by simp [ctLen, ctAddResidues, ctSubResidues, addResidues, subResidues, ha, he],
     fun hq hd => by simp [az hq, ez hq hd, ctZ, ctAddResidues, ctSubResidues,
       addResidues, subResidues]⟩
  rcases List.mem_append.mp (List.mem_of_mem_take hc) with hd' | hu
  · rcases List.mem_cons.mp hd' with rfl | hm
    · exact hsc
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact ⟨(hdl x (hp x (List.mem_of_mem_drop hx))).1,
        fun hq _ => (hdl x (hp x (List.mem_of_mem_drop hx))).2 hq⟩
  · split_ifs at hu
    · obtain rfl := List.mem_singleton.mp hu
      have hm := mulRescale_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
        (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) [])
        (prev.getD 1 (ctZ d)) (prev.getD 1 (ctZ d))
      exact ht _ _ hm.1 hsc.1 hm.2 hsc.2
    · obtain ⟨p, _, hp'⟩ := List.mem_flatMap.mp hu
      rcases List.mem_cons.mp hp' with rfl | hs'
      · have hm := mulRescale_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
          (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) []) p.2 p.1
        have hx1 := hdl _ (by
          rcases List.getD_mem_or prev 1 (ctZ d) with h | h
          · exact hp _ h
          · rw [h]
            simp)
        exact ht _ _ hm.1 hx1.1 hm.2 (fun hq _ => hx1.2 hq)
      · obtain rfl := List.mem_singleton.mp hs'
        have hm := mulRescale_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
          (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) []) p.2 p.2
        exact ht _ _ hm.1 hsc.1 hm.2 hsc.2

private theorem ckksChebBabyStep_len_q1 (d ℓ maxBaby : ℕ) (K : CKKSLeveledKeysResidues)
    (prev : List (List ℕ × List ℕ)) (hp : ∀ c ∈ prev, ctLen d c)
    (hpos : 1 ≤ prev.length) (hodd : 2 < prev.length → prev.length % 2 = 1) :
    let n := min (prev.length + if prev.length ≤ 2 then 1 else 2 * ((prev.length - 1) / 2))
      (maxBaby + 1)
    (ckksChebBabyStep d ℓ maxBaby K prev).length = n ∧
    (K.qs.getD ℓ 0 ≤ 1 → (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) →
      ckksChebBabyStep d ℓ maxBaby K prev = List.replicate n (ctZ d)) := by
  have hlen : (ckksChebBabyStep d ℓ maxBaby K prev).length =
      min (prev.length + if prev.length ≤ 2 then 1 else 2 * ((prev.length - 1) / 2))
        (maxBaby + 1) := by
    dsimp only [ckksChebBabyStep]
    by_cases h : prev.length ≤ 2
    · simp only [h, ↓reduceIte, List.length_take, List.length_append, List.length_cons,
        List.length_drop, List.length_map, List.length_nil]
      omega
    · have ho := hodd (by omega)
      simp only [h, ↓reduceIte, List.length_take, List.length_append, List.length_cons,
        List.length_drop, List.length_map, List.length_flatMap, List.length_zip,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
      omega
  exact ⟨hlen, fun hq hd => List.eq_replicate_iff.mpr ⟨hlen, fun c hc =>
    (ckksChebBabyStep_mem d ℓ maxBaby K prev (fun x hx => ⟨(hp x hx).1.ge, (hp x hx).2.ge⟩)
      c hc).2 hq hd⟩⟩

private theorem ckksChebBabyTable_take_len (d b ℓ maxBaby : ℕ) (K : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) (hct : 2 ≤ maxBaby → d ≤ ct.1.length ∧ d ≤ ct.2.length) :
    ∀ c ∈ (ckksChebBabyTableResidues d b ℓ maxBaby K ct).take maxBaby,
      d ≤ c.1.length ∧ d ≤ c.2.length := by
  have hsc q dl := (ckksScalar_len_q1 d q dl).1.elim fun h1 h2 => And.intro h1.ge h2.ge
  match maxBaby with
  | 0 => simp
  | 1 => exact b.casesOn (by simpa [ckksChebBabyTableResidues] using hsc _ _)
           (fun _ => by simpa [ckksChebBabyTableResidues, ckksChebBabyStep] using hsc _ _)
  | k + 2 => exact fun c hc => Nat.rec (motive := fun n => ∀ x ∈ (List.range n).foldl (fun p i =>
              ckksChebBabyStep d (ℓ + min b (k + 2) - 1 - i) (k + 2) K p) [ckksScalarResidues d
              (K.qs.getD (ℓ + min b (k + 2)) 0) (K.deltas.getD (ℓ + min b (k + 2)) 0), ct],
              d ≤ x.1.length ∧ d ≤ x.2.length)
              (fun x hx => (List.mem_cons.mp hx).elim (· ▸ hsc _ _)
                (List.mem_singleton.mp · ▸ hct (by omega)))
              (fun _ ih x hx => by
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hx
                exact (ckksChebBabyStep_mem _ _ _ _ _ ih x hx).1.elim fun h1 h2 => ⟨h1.ge, h2.ge⟩)
              (min b (k + 2)) c (List.mem_of_mem_take hc)

/-- `pairAdjacent f l` has length `l.length / 2`. -/
private theorem pairAdjacent_length {α β : Type*} (f : α → α → β) :
    ∀ l : List α, (pairAdjacent f l).length = l.length / 2
  | [] | [_] => by simp [pairAdjacent]
  | _ :: _ :: xs => by
      simp only [pairAdjacent, List.length_cons, pairAdjacent_length f xs]
      omega

private theorem foldl_combine_len_q1 (d : ℕ) (K : CKKSLeveledKeysResidues) :
    ∀ (gs cur : List (List ℕ × List ℕ)) (ℓ : ℕ),
      let out := gs.foldl (ckksChebCombineStep d K) (cur, ℓ + gs.length)
      out.1.length = cur.length / 2 ^ gs.length ∧ out.2 = ℓ ∧
        ((∀ c ∈ cur, ctLen d c) →
          (∀ c ∈ out.1, ctLen d c) ∧ (gs ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ∀ c ∈ out.1, c = ctZ d)) := by
  intro gs cur
  induction gs using List.reverseRecOn with
  | nil => exact fun _ => ⟨by simp, by simp, fun hcl => ⟨hcl, fun h => absurd rfl h⟩⟩
  | append_singleton gs' g ih =>
    intro ℓ
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    have hih := ih (ℓ + 1)
    rw [show (ℓ + 1) + gs'.length = ℓ + (gs'.length + 1) by omega] at hih
    generalize gs'.foldl (ckksChebCombineStep d K) (cur, ℓ + (gs'.length + 1)) = st at hih ⊢
    obtain ⟨hlen, hlvl, hmem⟩ := hih
    refine ⟨by
        rw [ckksChebCombineStep, pairAdjacent_length, hlen, Nat.div_div_eq_div_mul, ← pow_succ],
      by simp [ckksChebCombineStep, hlvl], fun hcl => ?_⟩
    have hstep (c : List ℕ × List ℕ) (hc : c ∈ (ckksChebCombineStep d K st g).1) :
        ctLen d c ∧ (K.qs.getD ℓ 0 ≤ 1 → c = ctZ d) := by
      obtain ⟨qCt, _, rCt, hr', rfl⟩ :=
        (ComputableInOWithOutput.pairAdjacent_mem_args st.1).2 c hc
      have hm := mulRescale_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0) K.b
        (K.ksLens.getD (ℓ + 1) 0) (K.rlks.getD (ℓ + 1) []) g qCt
      have hrc := (hmem hcl).1 rCt hr'
      have hd' := linComb_len_q1 d (K.qs.getD (ℓ + 1) 0) (K.qs.getD ℓ 0)
        [K.deltas.getD (ℓ + 1) 0] [rCt] (by simpa using And.intro hrc.1.ge hrc.2.ge)
      rw [hlvl, Nat.add_sub_cancel]
      exact ⟨by
          simp only [ctLen, ckksDropLevelResidues, ctAddResidues, addResidues, List.length_map,
            List.length_zip, hm.1.1, hm.1.2, hd'.1.1, hd'.1.2, min_self, and_self],
        fun hq => by
          rw [ckksDropLevelResidues, hm.2 hq, hd'.2 hq]
          simp only [ctAddResidues, addResidues, ctZ, List.zip_replicate, List.map_replicate,
            add_zero, Nat.zero_mod, min_self]⟩
    exact ⟨fun c hc => (hstep c hc).1, fun _ hq c hc => (hstep c hc).2 hq⟩

private theorem foldl_combine_q1_singleton (d : ℕ) (K : CKKSLeveledKeysResidues)
    (gs cur : List (List ℕ × List ℕ)) (ℓ : ℕ) (hgs : gs ≠ [])
    (hlen : cur.length = 2 ^ gs.length) (hcl : ∀ c ∈ cur, ctLen d c)
    (hq : K.qs.getD ℓ 0 ≤ 1) :
    gs.foldl (ckksChebCombineStep d K) (cur, ℓ + gs.length) = ([ctZ d], ℓ) := by
  have hf := foldl_combine_len_q1 d K gs cur ℓ
  have hlen1 : (gs.foldl (ckksChebCombineStep d K) (cur, ℓ + gs.length)).1.length = 1 := by
    rw [hf.1, hlen, Nat.div_self (Nat.two_pow_pos _)]
  rcases hcs : (gs.foldl (ckksChebCombineStep d K) (cur, ℓ + gs.length)).1 with _ | ⟨x, xs⟩
  · rw [hcs] at hlen1
    simp at hlen1
  · have hnil : xs = [] := List.eq_nil_of_length_eq_zero <| by
      rw [hcs] at hlen1
      simpa using hlen1
    have hx0 := (hf.2.2 hcl).2 hgs hq x (hcs.symm ▸ List.mem_cons_self)
    exact Prod.ext (by rw [hcs, hnil, hx0]) hf.2.1

private theorem ckksChebGiantChain_len (d s ℓ maxSteps : ℕ) (K : CKKSLeveledKeysResidues)
    (g : List ℕ × List ℕ) :
    (ckksChebGiantChainResidues d s ℓ maxSteps K g).length = min s maxSteps := by
  dsimp only [ckksChebGiantChainResidues]
  split_ifs with h
  · exact h.symm
  · suffices ∀ (f : _ → _ → _) n, ((List.range n).foldl (fun a i => f a i :: a) [g]).length = 1 + n
      from (this _ _).trans (by omega)
    exact fun _ => Nat.rec rfl fun _ ih => by simp [List.range_succ, ih, Nat.add_assoc]

/-- `ckksChebBSGSResidues` preserves component length `d` and collapses to the zero ciphertext
pair when `K.qs.getD ℓ 0 ≤ 1`, assuming `d ≤ ct.1.length ∧ d ≤ ct.2.length` whenever `ct` is
read (`2 ^ s ≤ leafCoeffs.length` and `2 ≤ (leafCoeffs.getD 0 []).length`). -/
theorem ckksChebBSGSResidues_len_q1 (d b s ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (leafCoeffs : List (List ℤ)) (ct : List ℕ × List ℕ)
    (hct : 2 ^ s ≤ leafCoeffs.length → 2 ≤ (leafCoeffs.getD 0 []).length →
      d ≤ ct.1.length ∧ d ≤ ct.2.length) :
    ((ckksChebBSGSResidues d b s ℓ K leafCoeffs ct).1.length = d ∧
      (ckksChebBSGSResidues d b s ℓ K leafCoeffs ct).2.length = d) ∧
      (K.qs.getD ℓ 0 ≤ 1 → ckksChebBSGSResidues d b s ℓ K leafCoeffs ct =
        (List.replicate d 0, List.replicate d 0)) := by
  dsimp only [ckksChebBSGSResidues]
  cases s with
  | zero => cases leafCoeffs with
    | nil => simp [ckksChebGiantChainResidues]
    | cons l0 _ => simpa [ckksChebGiantChainResidues] using linComb_len_q1 d _ _ l0 _
                     (ckksChebBabyTable_take_len d b (ℓ + 1) l0.length K ct (hct (by simp)))
  | succ s' =>
    let mb := (leafCoeffs.getD 0 []).length
    let bt := ckksChebBabyTableResidues d b (ℓ + (s' + 1) + 1) mb K ct
    let gs := (ckksChebGiantChainResidues d (s' + 1) ℓ leafCoeffs.length K
      (ckksDropLevelResidues d (K.qs.getD (ℓ + (s' + 1) + 1) 0) (K.qs.getD (ℓ + (s' + 1)) 0)
        (K.deltas.getD (ℓ + (s' + 1) + 1) 0) (bt.getD mb (ctZ d)))).reverse
    let cur0 := leafCoeffs.map fun leaf => ckksLinCombRescaleResidues d
      (K.qs.getD (ℓ + (s' + 1) + 1) 0) (K.qs.getD (ℓ + (s' + 1)) 0) leaf (bt.take mb)
    have hrev := (List.length_reverse : gs.length = _).trans (ckksChebGiantChain_len _ _ _ _ _ _)
    let out := (gs.foldl (ckksChebCombineStep d K) (cur0, ℓ + (s' + 1))).1
    change ctLen d (out.getD 0 (ctZ d)) ∧ (K.qs.getD ℓ 0 ≤ 1 → out.getD 0 (ctZ d) = ctZ d)
    by_cases hL : 2 ^ (s' + 1) ≤ leafCoeffs.length
    · have hgs : gs.length = _ := hrev.trans (Nat.min_eq_left (Nat.lt_two_pow_self.le.trans hL))
      have hf := (hgs ▸ foldl_combine_len_q1 d K gs cur0 ℓ).2.2 fun _ hc =>
        let ⟨_, _, h⟩ := List.mem_map.mp hc
        h ▸ (linComb_len_q1 _ _ _ _ _ (ckksChebBabyTable_take_len _ _ _ _ _ _ (hct hL))).1
      rcases hcs : out with _ | ⟨c, _⟩
      · simp [ctLen, ctZ]
      · have hc := hcs.symm ▸ List.mem_cons_self
        exact ⟨hf.1 c hc, fun hq => hf.2 (fun h => by cases h ▸ hgs) hq c hc⟩
    · have hf := (foldl_combine_len_q1 d K gs cur0 (ℓ + (s' + 1) - gs.length)).1
      rw [Nat.sub_add_cancel ((hrev ▸ Nat.min_le_left _ _).trans (Nat.le_add_left _ _))] at hf
      have hz : out = [] := List.eq_nil_of_length_eq_zero <| hf.trans <| by
        rw [List.length_map, hrev]
        exact Nat.div_eq_of_lt <| (min_choice _ _).elim (fun h => h ▸ Nat.lt_of_not_ge hL)
          (fun h => Nat.lt_of_lt_of_eq Nat.lt_two_pow_self (congrArg (2 ^ ·) h.symm))
      exact hz.symm ▸ by simp [ctLen, ctZ]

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
`m, r, ℓ, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksDropLevelsResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksDropLevelsResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct) =
      ctResidues (ckksDropLevels P r ℓ ct) := by
  cases r with
  | zero => simp [ckksDropLevelsResidues, ckksDropLevels]
  | succ r' =>
    by_cases hq : P.q ℓ = 1
    · rw [ckksDropLevelsResidues, ctResidues_q1 P hq]
      generalize hst : min (r' + 1) (leveledKeysResidues P rlk top).qs.length = st
      cases st with
      | zero => simp [leveledKeysResidues] at hst
      | succ k =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlen : ∀ n acc, ctLen (2 ^ m) acc → ctLen (2 ^ m)
            ((List.range n).foldl (fun a i => ckksDropLevelResidues (2 ^ m)
              ((leveledKeysResidues P rlk top).qs.getD (ℓ + (k + 1) - 1 - i + 1) 0)
              ((leveledKeysResidues P rlk top).qs.getD (ℓ + (k + 1) - 1 - i) 0)
              ((leveledKeysResidues P rlk top).deltas.getD
                (ℓ + (k + 1) - 1 - i + 1) 0) a) acc) := by
          intro n
          induction n with
          | zero => exact fun _ ha => ha
          | succ n ih =>
            intro acc ha
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact (linComb_len_q1 _ _ _ _ _ (by
              simpa using And.intro (ih acc ha).1.ge (ih acc ha).2.ge)).1
        rw [show ℓ + (k + 1) - 1 - k = ℓ by omega]
        have hk' := hlen k (ctResidues ct) (by simp [ctLen, ctResidues, polyResidues])
        exact (linComb_len_q1 _ _ _ _ _ (by
          simpa using And.intro hk'.1.ge hk'.2.ge)).2 (keys_q1 (top := top) P rlk hq).1
    · have htop' := htop (Nat.succ_ne_zero r') hq
      have hmin (k : ℕ) (hk : ℓ + k ≤ top) :
          min k (leveledKeysResidues P rlk top).qs.length = k := by
        simp only [leveledKeysResidues, List.length_ofFn]
        omega
      rw [ckksDropLevelsResidues, hmin (r' + 1) htop']
      dsimp only
      have hrange : List.range (r' + 1) = 0 :: (List.range r').map (· + 1) :=
        List.ext_getElem (by simp) fun i _ _ => by cases i <;> simp
      rw [hrange, List.foldl_cons, List.foldl_map, show ℓ + (r' + 1) - 1 - 0 = ℓ + r' by omega,
        leveledKeys_qs_getD P rlk (by omega : ℓ + r' + 1 ≤ top),
        leveledKeys_qs_getD P rlk (by omega : ℓ + r' ≤ top),
        leveledKeys_deltas_getD P rlk (by omega : ℓ + r' + 1 ≤ top),
        ckksDropLevelResidues_eq,
        foldl_range_congr r' _ _ _ fun acc i _ => by
          rw [show ℓ + (r' + 1) - 1 - (i + 1) = ℓ + r' - 1 - i by omega]]
      have hih := ckksDropLevelsResidues_eq (r := r') P rlk
        (fun _ _ => show ℓ + r' ≤ top by omega) (ckksDropLevel P (ℓ + r') ct)
      rw [ckksDropLevelsResidues, hmin r' (by omega)] at hih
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

private theorem ctResidues_ofFn_len {m q n : ℕ} (f : Fin n → Ciphertext (2 ^ m) q) :
    ∀ c ∈ List.ofFn (fun i : Fin n => ctResidues (f i)), ctLen (2 ^ m) c :=
  fun _ h =>
    let ⟨_, e⟩ := List.mem_ofFn.mp h
    e ▸ ⟨List.length_ofFn, List.length_ofFn⟩

private theorem ckksChebBabyStep_pow_len_q1 (d ℓ r maxBaby : ℕ) (K : CKKSLeveledKeysResidues)
    (prev : List (List ℕ × List ℕ)) (hp : ∀ c ∈ prev, ctLen d c)
    (hl : prev.length = 2 ^ r + 1) (hmax : 2 ^ (r + 1) ≤ maxBaby) :
    (ckksChebBabyStep d ℓ maxBaby K prev).length = 2 ^ (r + 1) + 1 ∧
    (K.qs.getD ℓ 0 ≤ 1 → (K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) →
      ckksChebBabyStep d ℓ maxBaby K prev = List.replicate (2 ^ (r + 1) + 1) (ctZ d)) := by
  have hodd : 2 < prev.length → prev.length % 2 = 1 := fun hgt => by
    rw [hl] at hgt ⊢
    cases r with
    | zero => simp at hgt
    | succ r' => simp [pow_succ']
  have hn : min (prev.length + if prev.length ≤ 2 then 1 else 2 * ((prev.length - 1) / 2))
      (maxBaby + 1) = 2 ^ (r + 1) + 1 := by
    rw [hl]
    cases r with
    | zero =>
      simp only [Nat.pow_zero, Nat.reduceAdd, le_refl, ↓reduceIte, Nat.pow_one] at hmax ⊢
      omega
    | succ r' =>
      have := Nat.two_pow_pos r'
      rw [ite_eq_right (by
        rw [pow_succ']
        omega)]
      rw [pow_succ'] at hmax ⊢
      omega
  simpa only [hn] using
    ckksChebBabyStep_len_q1 d ℓ maxBaby K prev hp (hl ▸ Nat.succ_pos _) hodd

private theorem ckksChebBabyStep_q1_ofFn {m r ℓ maxBaby top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (hq : P.q ℓ = 1)
    (hmax : 2 ^ (r + 1) ≤ maxBaby) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1))))
    (prev : List (List ℕ × List ℕ)) (hc : ∀ c ∈ prev, ctLen (2 ^ m) c)
    (hl : prev.length = 2 ^ r + 1) :
    ckksChebBabyStep (2 ^ m) ℓ maxBaby (leveledKeysResidues P rlk top) prev =
      List.ofFn fun n : Fin (2 ^ (r + 1) + 1) =>
        ctResidues (ckksBabyTable P rlk (r + 1) ℓ ct_x n.val (Nat.lt_succ_iff.mp n.isLt)) := by
  have hk := keys_q1 (top := top) P rlk hq
  rw [(ckksChebBabyStep_pow_len_q1 (2 ^ m) ℓ r maxBaby _ _ hc hl hmax).2 hk.1 hk.2]
  exact List.ext_getElem (by simp) fun _ _ _ => by
    rw [List.getElem_replicate, List.getElem_ofFn, ctResidues_q1 P hq]

/-- One call to `ckksChebBabyStep` advances the residue baby-step table from radius `2 ^ r` at
level `ℓ + 1` to radius `2 ^ (r + 1)` at level `ℓ` for all `m, r, ℓ, maxBaby, top : ℕ` with
`P.q ℓ ≠ 1 → ℓ + 1 ≤ top` and `2 ^ (r + 1) ≤ maxBaby`. -/
theorem ckksChebBabyStep_eq {m r ℓ maxBaby top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 ≤ top) (hmax : 2 ^ (r + 1) ≤ maxBaby)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + (r + 1)))) :
    ckksChebBabyStep (2 ^ m) ℓ maxBaby (leveledKeysResidues P rlk top)
        (List.ofFn fun n : Fin (2 ^ r + 1) =>
          ctResidues (ckksBabyTable P rlk r (ℓ + 1)
            (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct_x) n.val (Nat.lt_succ_iff.mp n.isLt))) =
      List.ofFn fun n : Fin (2 ^ (r + 1) + 1) =>
        ctResidues (ckksBabyTable P rlk (r + 1) ℓ ct_x n.val (Nat.lt_succ_iff.mp n.isLt)) := by
  by_cases hq1 : P.q ℓ = 1
  · exact ckksChebBabyStep_q1_ofFn P rlk hq1 hmax ct_x _
      (ctResidues_ofFn_len _) List.length_ofFn
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  let ctPrev n (hn : n ≤ 2 ^ r) :=
    ckksBabyTable P rlk r (ℓ + 1) (congrArg P.q (Nat.add_right_comm ℓ r 1) ▸ ct_x) n hn
  have hdrop : (ckksScalarResidues (2 ^ m) (P.q ℓ) (round (P.Δ ℓ)) ::
      ((List.ofFn fun n : Fin (2 ^ r + 1) => ctResidues (ctPrev n.val (by omega))).drop 1).map
        (ckksDropLevelResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) (round (P.Δ (ℓ + 1))))) =
      List.ofFn fun n : Fin (2 ^ r + 1) =>
        ctResidues (ckksBabyTable P rlk (r + 1) ℓ ct_x n.val (by omega)) :=
    List.ext_getElem (by simp) fun
      | 0, _, _ => by
        simp [ckksBabyTable, show round (P.Δ ℓ) = round (P.Δ ℓ * 1) by simp, ckksScalarResidues_eq]
      | i' + 1, hi, _ => by
        have := Nat.lt_of_succ_lt_succ (by simpa using hi)
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_drop, List.getElem_ofFn,
          ckksDropLevelResidues_eq, ckksBabyTable, Nat.succ_ne_zero,
          show i' + 1 ≤ 2 ^ r by omega, ↓reduceIte, ↓reduceDIte, ctPrev, Nat.add_comm 1 i']
  obtain ⟨hq1', hq0, hd1, hd0, hrlk, hks⟩ := leveledKeys_step_eq P rlk (htop hq1)
  dsimp only [ckksChebBabyStep]
  rw [hq1', hq0, hd1, hd0, hrlk, hks, show (leveledKeysResidues P rlk top).b = P.b from rfl, hdrop]
  cases r with
  | zero =>
    rw [ite_eq_left (by simp), List.getD_ofFn_of_lt _ (by decide) _]
    refine List.ext_getElem (by simpa using hmax) fun
      | 0, _, _ | 1, _, _ => by simp [ckksBabyTable]
      | 2, _, _ => by
        rw [List.getElem_take, List.getElem_append_right (by simp)]
        conv_rhs => unfold ckksBabyTable
        simpa [ckksBabyTable, ctPrev] using ckksChebDouble_eq P rlk ct_x
  | succ r' =>
    have ⟨hpow, _⟩ : 2 ^ (r' + 1) = 2 * 2 ^ r' ∧ 0 < 2 ^ r' := ⟨pow_succ' 2 r', Nat.two_pow_pos r'⟩
    rw [List.length_ofFn, ite_eq_right (by omega),
      show (2 ^ (r' + 1) + 1 - 1) / 2 = 2 ^ r' by omega]
    refine List.ext_getElem (by
      simp [List.length_flatMap, hpow, pow_succ]
      omega) fun i hi _ => ?_
    rw [List.getElem_take]
    by_cases hle : i < 2 ^ (r' + 1) + 1
    · exact (List.getElem_append_left (by simpa using hle)).trans (by simp only [List.getElem_ofFn])
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hle)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    set j := i - (2 ^ (r' + 1) + 1)
    rw [← Option.some_inj, ← List.getElem?_eq_getElem,
      show i - (2 ^ (r' + 1) + 1) = j / 2 * 2 + j % 2 by omega,
      List.getElem?_flatMap_mul_add _ _ 2 (fun _ _ => rfl) (by
        simp [List.length_flatMap, hpow] at hi ⊢
        omega) (Nat.mod_lt _ (by decide))]
    conv_rhs => unfold ckksBabyTable
    simp only [List.getElem_zip, List.getElem_drop, List.getElem_ofFn, show i ≠ 0 by omega,
      show ¬ i ≤ 2 ^ (r' + 1) by omega, show 2 ^ r' + (1 + j / 2) = 2 ^ r' + j / 2 + 1 by omega,
      ↓reduceIte, ↓reduceDIte]
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm
    · simp [hm, ckksMulRescaleResidues_eq, ckksDropLevelResidues_eq, ctAddResidues_eq,
        ctSubResidues_eq, mulRescale, show ¬ i % 2 = 0 by omega,
        show i / 2 = 2 ^ r' + j / 2 by omega]
    · simp only [hm, List.getElem?_cons_succ, List.getElem?_cons_zero, show i % 2 = 0 by omega,
        show i / 2 = 2 ^ r' + j / 2 + 1 by omega]
      exact congrArg some (ckksChebDouble_eq P rlk _)

/-- `ckksChebBabyTableResidues` computes `[ctResidues (ckksBabyTable ... n) | n ≤ 2 ^ r]` for all
`m, r, ℓ, maxBaby, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + r ≤ top` and `r ≠ 0 → 2 ^ r ≤ maxBaby`. -/
theorem ckksChebBabyTableResidues_eq {m r ℓ maxBaby top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + r ≤ top) (hmax : r ≠ 0 → 2 ^ r ≤ maxBaby)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksChebBabyTableResidues (2 ^ m) r ℓ maxBaby (leveledKeysResidues P rlk top)
        (ctResidues ct_x) =
      List.ofFn fun n : Fin (2 ^ r + 1) =>
        ctResidues (ckksBabyTable P rlk r ℓ ct_x n.val (Nat.lt_succ_iff.mp n.isLt)) := by
  let K := leveledKeysResidues P rlk top
  have hmin (k : ℕ) (hk : 2 ^ k ≤ maxBaby) : min k maxBaby = k :=
    Nat.min_eq_left ((Nat.lt_two_pow_self (n := k)).le.trans hk)
  cases r with
  | zero =>
    rw [ckksChebBabyTableResidues, Nat.zero_min]
    by_cases hq : P.q ℓ = 1
    · have hk := keys_q1 (top := top) P rlk hq
      simp only [List.range_zero, List.foldl_nil, add_zero, (ckksScalar_len_q1 _ _ _).2 hk.1 hk.2,
        ctResidues_q1 P hq ct_x]
      exact List.ext_getElem (by simp) fun | 0, _, _ | 1, _, _ => by simp [ctResidues_q1 P hq]
    · have htop' := htop hq
      simp only [List.range_zero, List.foldl_nil, add_zero, ckksScalarResidues_eq,
        leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
        leveledKeys_deltas_getD P rlk (by omega : ℓ ≤ top),
        show round (P.Δ ℓ) = round (P.Δ ℓ * 1) by simp]
      exact List.ext_getElem (by simp) fun | 0, _, _ | 1, _, _ => by simp [ckksBabyTable]
  | succ r' =>
    have hmax' := hmax (Nat.succ_ne_zero r')
    rw [ckksChebBabyTableResidues, hmin (r' + 1) hmax']
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show ℓ + (r' + 1) - 1 - r' = ℓ by omega]
    by_cases hq : P.q ℓ = 1
    · let step p i := ckksChebBabyStep (2 ^ m) (ℓ + (r' + 1) - 1 - i) maxBaby K p
      let init := [ckksScalarResidues (2 ^ m) (K.qs.getD (ℓ + (r' + 1)) 0)
        (K.deltas.getD (ℓ + (r' + 1)) 0), ctResidues ct_x]
      have hfold : ∀ n ≤ r' + 1, ((List.range n).foldl step init).length = 2 ^ n + 1 ∧
          ∀ c ∈ (List.range n).foldl step init, ctLen (2 ^ m) c :=
        Nat.rec (fun _ => ⟨rfl, fun _ hc => (List.mem_cons.mp hc).elim
          (· ▸ (ckksScalar_len_q1 _ _ _).1) fun h =>
            List.mem_singleton.mp h ▸ by simp [ctLen, ctResidues, polyResidues]⟩)
          fun n ih hn => by
            obtain ⟨hl, hc⟩ := ih (Nat.le_of_succ_le hn)
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact ⟨(ckksChebBabyStep_pow_len_q1 (2 ^ m) _ n maxBaby K _ hc hl
              ((Nat.pow_le_pow_right (by decide) hn).trans hmax')).1,
              fun c hc' => (ckksChebBabyStep_mem (2 ^ m) _ maxBaby K _
                (fun x hx => ⟨(hc x hx).1.ge, (hc x hx).2.ge⟩) c hc').1⟩
      obtain ⟨hl, hc⟩ := hfold r' (Nat.le_succ r')
      exact ckksChebBabyStep_q1_ofFn P rlk hq hmax' ct_x _ hc hl
    · have htop' := htop hq
      have hcast : ℓ + (r' + 1) = (ℓ + 1) + r' := Nat.add_right_comm ℓ r' 1
      have hm := (Nat.pow_le_pow_right (by decide) (Nat.le_succ r')).trans hmax'
      have hprev := ckksChebBabyTableResidues_eq (r := r') (ℓ := ℓ + 1) P rlk
        (fun _ => show (ℓ + 1) + r' ≤ top by omega) (fun _ => hm) (congrArg P.q hcast ▸ ct_x)
      rw [ckksChebBabyTableResidues, hmin r' hm] at hprev
      have harg := congrArg₂ (fun a b => [a, b])
        (congrArg₂ (ckksScalarResidues (2 ^ m)) (congrArg (K.qs.getD · 0) hcast)
          (congrArg (K.deltas.getD · 0) hcast)) (ctResidues_cast hcast ct_x).symm
      rw [harg, foldl_range_congr r' _ _ _ fun _ i _ => by
        rw [show ℓ + (r' + 1) - 1 - i = (ℓ + 1) + r' - 1 - i by omega]]
      exact (congrArg (ckksChebBabyStep (2 ^ m) ℓ maxBaby K) hprev).trans
        (ckksChebBabyStep_eq P rlk (fun _ => show ℓ + 1 ≤ top by omega) hmax' ct_x)

/-- `ckksChebGiantChainResidues` agrees with `giantChainResidues (buildGiantChain P rlk s ℓ g)`
for all `m, s, ℓ, maxSteps, top : ℕ` with `2 ≤ s → ℓ + s ≤ top` and `s ≤ maxSteps`. -/
theorem ckksChebGiantChainResidues_eq {m s ℓ maxSteps top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : 2 ≤ s → ℓ + s ≤ top) (hmax : s ≤ maxSteps)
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
      have htop' := htop (by omega)
      let K := leveledKeysResidues P rlk top
      let step (b : ℕ) acc i :=
        let lvl := b - i
        ckksChebDouble (2 ^ m) (K.qs.getD (lvl + 1) 0) (K.qs.getD lvl 0) K.b
          (K.ksLens.getD (lvl + 1) 0) (K.deltas.getD lvl 0) (K.rlks.getD (lvl + 1) [])
          (acc.getD 0 (ctZ (2 ^ m))) :: acc
      have hrec := ih (ℓ := ℓ + 1) (fun _ => by omega) (by omega)
        (congrArg P.q (Nat.add_right_comm ℓ (s' + 1) 1) ▸ g)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrec
      change (List.range (s' + 1)).foldl (step (ℓ + (s' + 2) - 1)) [ctResidues g] = _
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_congr s' _ _ (step ((ℓ + 1) + (s' + 1) - 1)) fun _ i _ => by
          dsimp only [step]
          rw [show ℓ + (s' + 2) - 1 - i = (ℓ + 1) + (s' + 1) - 1 - i by omega],
        ← ctResidues_cast (P := P) (Nat.add_right_comm ℓ (s' + 1) 1) g, hrec]
      dsimp only [step, K]
      rw [show ℓ + (s' + 2) - 1 - s' = ℓ + 1 by omega]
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

private theorem pairAdjacent_append_even {α β : Type*} (f : α → α → β) :
    ∀ (xs ys : List α), xs.length % 2 = 0 →
      pairAdjacent f (xs ++ ys) = pairAdjacent f xs ++ pairAdjacent f ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | _ :: _ :: xs, ys, h => congrArg (_ :: ·) (pairAdjacent_append_even f xs ys
      (by rwa [List.length_cons, List.length_cons, Nat.add_assoc, Nat.add_mod_right] at h))

/-- One call to `ckksChebCombineStep` pairs `[qCt, rCt]` at level `ℓ + 1` with giant step `hd`
into `[mulRescale P rlk ℓ hd qCt + ckksDropLevel P ℓ rCt]` at level `ℓ`. -/
theorem ckksChebCombineStep_eq {m top ℓ : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) (htop : P.q ℓ ≠ 1 → ℓ + 1 ≤ top)
    (hd qCt rCt : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksChebCombineStep (2 ^ m) (leveledKeysResidues P rlk top)
        ([ctResidues qCt, ctResidues rCt], ℓ + 1) (ctResidues hd) =
      ([ctResidues (mulRescale P rlk ℓ hd qCt + ckksDropLevel P ℓ rCt)], ℓ) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    exact foldl_combine_q1_singleton (2 ^ m) (leveledKeysResidues P rlk top)
      [ctResidues hd] [ctResidues qCt, ctResidues rCt] ℓ (by simp) (by simp)
      (by simp [ctLen, ctResidues, polyResidues]) (keys_q1 (top := top) P rlk hq).1
  have : NeZero (P.q ℓ) := ⟨(P.q_pos ℓ).ne'⟩
  obtain ⟨hq1, hq0, hd1, _, hrlk, hks⟩ := leveledKeys_step_eq P rlk (htop hq)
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
      simp only [List.foldl_cons, ckksChebCombineStep, pairAdjacent_append_even _ xs ys (by omega)]
      exact foldl_combine_append d keys gs (lvl - 1) _ _
        ((pairAdjacent_length _ _).trans (by omega)) ((pairAdjacent_length _ _).trans (by omega))

private theorem giantChainResidues_length {m : ℕ} {P : LeveledParams m} :
    ∀ {s ℓ : ℕ} (gc : GiantChain P ℓ s), (giantChainResidues gc).length = s
  | 0, _, .nil _ => rfl
  | _ + 1, _, .cons _ tl => by simp [giantChainResidues, giantChainResidues_length tl]

/-- Bottom-up giant-step combination of `chebBSGSLeafCoeffs` along `giantChainResidues gc` agrees
with `CKKS.ckksChebBSGSRec` for all `m, b, s, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + s + 1 ≤ top`. -/
theorem ckksChebBSGSRec_fold_eq {m b top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k)) :
    ∀ {s ℓ : ℕ} (_ : P.q ℓ ≠ 1 → ℓ + s + 1 ≤ top) (gc : GiantChain P ℓ s)
      (baby : Fin (2 ^ b) → Ciphertext (2 ^ m) (P.q (ℓ + s + 1))) (c : Fin (2 ^ (b + s)) → ℝ),
      let keys := leveledKeysResidues P rlk top
      let cur0 := (chebBSGSLeafCoeffs P b s ℓ c).map fun leaf =>
        ckksLinCombRescaleResidues (2 ^ m) (keys.qs.getD (ℓ + s + 1) 0) (keys.qs.getD (ℓ + s) 0)
          leaf (List.ofFn fun i => ctResidues (baby i))
      (giantChainResidues gc).reverse.foldl (ckksChebCombineStep (2 ^ m) keys) (cur0, ℓ + s) =
        ([ctResidues (ckksChebBSGSRec P rlk b gc baby c)], ℓ)
  | 0, ℓ, htop, .nil _, baby, c => by
      by_cases hq : P.q ℓ = 1
      · simp only [giantChainResidues, List.reverse_nil, List.foldl_nil, chebBSGSLeafCoeffs,
          List.map_singleton, add_zero, ctResidues_q1 P hq]
        exact Prod.ext (congrArg ([·]) ((linComb_len_q1 _ _ _ _ _
          (fun x hx => ⟨(ctResidues_ofFn_len _ x hx).1.ge,
            (ctResidues_ofFn_len _ x hx).2.ge⟩)).2 (keys_q1 P rlk hq).1)) rfl
      have htop' := htop hq
      simp only [giantChainResidues, List.reverse_nil, List.foldl_nil, chebBSGSLeafCoeffs,
        List.map_singleton, add_zero, leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
        leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top), ckksChebBSGSRec]
      exact Prod.ext (congrArg ([·]) (ckksLinCombRescaleResidues_eq P _ baby)) rfl
  | s + 1, ℓ, htop, .cons hd tl, baby, c => by
      let K := leveledKeysResidues P rlk top
      by_cases hq : P.q ℓ = 1
      · have hrev : (giantChainResidues (.cons hd tl)).reverse.length = s + 1 := by
          simp [giantChainResidues_length]
        rw [ctResidues_q1 P hq]
        have hf := foldl_combine_q1_singleton (2 ^ m) K (giantChainResidues (.cons hd tl)).reverse
          ((chebBSGSLeafCoeffs P b (s + 1) ℓ c).map
            (ckksLinCombRescaleResidues (2 ^ m) (K.qs.getD (ℓ + (s + 1) + 1) 0)
              (K.qs.getD (ℓ + (s + 1)) 0) · (List.ofFn fun i => ctResidues (baby i)))) ℓ
          (List.ne_nil_of_length_pos (by omega)) (by simp [hrev, chebBSGSLeafCoeffs_len])
          (fun _ hx => let ⟨_, _, h⟩ := List.mem_map.mp hx
            h ▸ (linComb_len_q1 _ _ _ _ _ (fun y hy =>
              ⟨(ctResidues_ofFn_len _ y hy).1.ge, (ctResidues_ofFn_len _ y hy).2.ge⟩)).1)
          (keys_q1 (top := top) P rlk hq).1
        rwa [hrev] at hf
      have htop' := htop hq
      have ⟨hlev, hlev1⟩ : ℓ + (s + 1) = (ℓ + 1) + s ∧ ℓ + (s + 1) + 1 = (ℓ + 1) + s + 1 :=
        ⟨by omega, by omega⟩
      let baby' (i : Fin (2 ^ b)) := congrArg P.q hlev1 ▸ baby i
      let c' (i : Fin (2 * 2 ^ (b + s))) := c (Fin.cast (by rw [Nat.add_succ, pow_succ']) i)
      have hb := congrArg List.ofFn <| funext fun i => ctResidues_cast hlev1 (baby i)
      have hcur (ls : List (List ℤ)) : ls.map (ckksLinCombRescaleResidues (2 ^ m)
            (K.qs.getD (ℓ + (s + 1) + 1) 0) (K.qs.getD (ℓ + (s + 1)) 0) ·
            (List.ofFn fun i => ctResidues (baby i))) =
          ls.map (ckksLinCombRescaleResidues (2 ^ m) (K.qs.getD ((ℓ + 1) + s + 1) 0)
            (K.qs.getD ((ℓ + 1) + s) 0) · (List.ofFn fun i => ctResidues (baby' i))) :=
        List.map_congr_left fun _ _ => hb ▸ congrArg₂ (ckksLinCombRescaleResidues (2 ^ m) · · _ _)
          (congrArg (K.qs.getD · 0) hlev1) (congrArg (K.qs.getD · 0) hlev)
      have htop1 : P.q (ℓ + 1) ≠ 1 → (ℓ + 1) + s + 1 ≤ top := fun _ => by omega
      have hq' := ckksChebBSGSRec_fold_eq P rlk htop1 tl baby' (chebQuot _ c')
      have hr := ckksChebBSGSRec_fold_eq P rlk htop1 tl baby' (chebRem _ c')
      dsimp only at hq' hr ⊢
      simp only [giantChainResidues, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, chebBSGSLeafCoeffs, List.map_append]
      rw [foldl_combine_append _ _ _ _ _ _ ?_ ?_, hcur, hcur, hlev, hq', hr, List.singleton_append]
      · exact ckksChebCombineStep_eq P rlk (fun _ => by omega) hd _ _
      all_goals simp [chebBSGSLeafCoeffs_len, giantChainResidues_length]

/-- `ckksChebBSGSResidues` agrees with `ctResidues (CKKS.ckksChebBSGS P rlk b s ℓ c ct_x)` for
all `m, b, s, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top`. -/
theorem ckksChebBSGSResidues_eq {m b s ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + b + s + 1))) :
    ckksChebBSGSResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
        (chebBSGSLeafCoeffs P b s ℓ c) (ctResidues ct_x) =
      ctResidues (ckksChebBSGS P rlk b s ℓ c ct_x) := by
  by_cases hq : P.q ℓ = 1
  · rw [(ckksChebBSGSResidues_len_q1 (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) (ctResidues ct_x)
          (fun _ _ => by simp [ctResidues, polyResidues])).2 (keys_q1 P rlk hq).1,
      ctResidues_q1 P hq]
  have htop' := htop hq
  let tblSpec := ckksBabyTable P rlk b (ℓ + s + 1)
    (congrArg P.q (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ▸ ct_x)
  have htbl := ckksChebBabyTableResidues_eq P rlk (ℓ := ℓ + s + 1) (maxBaby := 2 ^ b)
    (top := top) (fun _ => by omega) (fun _ => le_rfl)
    (congrArg P.q (show ℓ + b + s + 1 = (ℓ + s + 1) + b by omega) ▸ ct_x)
  have hbaby : (List.ofFn fun n : Fin (2 ^ b + 1) =>
      ctResidues (tblSpec n.val (Nat.lt_succ_iff.mp n.isLt))).take (2 ^ b) =
      List.ofFn fun i : Fin (2 ^ b) => ctResidues (tblSpec i.val i.isLt.le) :=
    List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_take, List.getElem_ofFn]
  have hg0 : (List.ofFn fun n : Fin (2 ^ b + 1) =>
      ctResidues (tblSpec n.val (Nat.lt_succ_iff.mp n.isLt))).getD (2 ^ b) (ctZ (2 ^ m)) =
      ctResidues (tblSpec (2 ^ b) le_rfl) := List.getD_ofFn_of_lt _ (Nat.lt_succ_self _) _
  have hgc := ckksChebGiantChainResidues_eq P rlk (s := s) (ℓ := ℓ) (maxSteps := 2 ^ s)
    (top := top) (fun _ => by omega) Nat.lt_two_pow_self.le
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
  have hrec := ckksChebBSGSRec_fold_eq P rlk (fun _ => show ℓ + s + 1 ≤ top by omega)
    (buildGiantChain P rlk s ℓ (ckksDropLevel P (ℓ + s) (tblSpec (2 ^ b) le_rfl)))
    (fun i => tblSpec i.val i.isLt.le) c
  dsimp only at hrec
  rw [leveledKeys_qs_getD P rlk (by omega : ℓ + s + 1 ≤ top),
    leveledKeys_qs_getD P rlk (by omega : ℓ + s ≤ top)] at hrec
  exact congrArg (fun p => p.1.getD 0 (ctZ (2 ^ m))) hrec

/-- `ckksChebBSGSDecryptResidues` agrees with `List.ofFn (centerLiftPoly ((ckksChebBSGS ...).phase
(castPoly s_key))).coeffs` for all `m, b, s, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top`. -/
theorem ckksChebBSGSDecryptResidues_eq {m b s ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksChebBSGSDecryptResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
        (chebBSGSLeafCoeffs P b s ℓ c) (List.ofFn s_key.coeffs)
        (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksChebBSGS P rlk b s ℓ c
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
    rw [ckksChebBSGSDecryptResidues]
    dsimp only
    rw [(ckksChebBSGSResidues_len_q1 (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) _
          (fun _ _ => by simp [ckksEncryptResidues, padResidues])).2 (keys_q1 P rlk hq).1,
      ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
        (fun _ h => List.eq_of_mem_replicate h)]
    have hp0 : ((ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e)).phase
        (castPoly (q := P.q ℓ) s_key)) = 0 := by
      ext i
      exact Subsingleton.elim _ 0
    rw [hp0]
    simp [centerLiftPoly]
  have htop' := htop hq
  have : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
  rw [ckksChebBSGSDecryptResidues]
  dsimp only
  rw [leveledKeys_qs_getD P rlk htop', leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
    map_emod_polyResidues, map_emod_polyResidues,
    ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
    ckksChebBSGSResidues_eq P rlk htop c,
    ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- Decoding `ckksChebBSGSDecryptResidues` agrees with `CKKS.decrypt` applied to the evaluated
ciphertext `CKKS.ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e)` for all
`m, b, s, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top`. -/
theorem decode_ckksChebBSGSDecryptResidues_eq_decrypt {m b s ℓ top : ℕ}
    (P : LeveledParams m) (rlk : (k : ℕ) → KeySwitchKey (2 ^ m) (P.q k) (P.ksLen k))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + b + s + 1 ≤ top) (c : Fin (2 ^ (b + s)) → ℝ)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + b + s + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksChebBSGSDecryptResidues (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  by_cases hq : P.q ℓ = 1
  · have hct := ctResidues_q1 P hq (ckksChebBSGS P rlk b s ℓ c (encrypt (castPoly s_key) a msg e))
    rw [ckksChebBSGSDecryptResidues]
    dsimp only
    rw [(ckksChebBSGSResidues_len_q1 (2 ^ m) b s ℓ (leveledKeysResidues P rlk top)
          (chebBSGSLeafCoeffs P b s ℓ c) _
          (fun _ _ => by simp [ckksEncryptResidues, padResidues])).2 (keys_q1 P rlk hq).1,
      ckksDecryptIntResidues_zero_ct _ _ _ _ (fun _ h => List.eq_of_mem_replicate h)
        (fun _ h => List.eq_of_mem_replicate h),
      ← ckksDecryptIntResidues_zero_ct (2 ^ m) (P.q ℓ) (polyResidues (castPoly s_key).coeffs)
        (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
        (fun _ h => List.eq_of_mem_replicate h)
        (fun _ h => List.eq_of_mem_replicate h), ← hct]
    exact decode_ckksDecryptIntResidues_eq_decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ)
      (fun _ _ => (P.q_pos ℓ).ne') (castPoly (q := P.q ℓ) s_key) _
  have htop' := htop hm hq
  have : NeZero (P.q (ℓ + b + s + 1)) := ⟨(P.q_pos _).ne'⟩
  have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
  rw [ckksChebBSGSDecryptResidues]
  dsimp only
  rw [leveledKeys_qs_getD P rlk htop', leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
    map_emod_polyResidues, map_emod_polyResidues,
    ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
    ckksChebBSGSResidues_eq P rlk (htop hm) c]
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
  rw [decode_ckksChebBSGSDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) c s_key a msg e]
  exact decrypt_ckksChebBSGS_error_le P s_key rlk hrlk c (encrypt (castPoly s_key) a msg e)
    (msg + e) x (by rw [phase_encrypt, map_add]) hx hE hnowrap j

end Cslib.Crypto.RLWE.CKKS
