/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative.Core
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.InverseApprox
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.SqrtApprox
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.LinarithCast

/-!
# Native Residue Arithmetic and Exactness for Leveled CKKS Exp, Inv, Div, Sqrt, and InvSqrt

Core residue-list definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, and
`CKKS.decode` / error-bound bridges for the leveled CKKS repeat-squaring exponential
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`), Goldschmidt inverse and division
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`), and
Wilkes–Goldschmidt square root and inverse square root
(`CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean`). Uniform
`@[fun_prop]` polynomial-time witnesses and concrete witnesses live in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative.lean` (background:
[CheonHanKimKimSong2018, CheonKimKimSong2017]).

## Scope

All exactness theorems quantify over `P : LeveledParams m` (supplying `P.q_pos` at every level),
with level-table bounds guarded on non-trivial output modulus/iteration count:
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top` (`ckksRepeatSquareResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top` (`ckksExpResidues_eq`, `ckksExpDecryptResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + r ≤ top` (`ckksInvResidues_eq`, `ckksInvDecryptResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top` (`ckksDivResidues_eq`, `ckksDivDecryptResidues_eq`),
`r ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top` (`ckksSqrtResidues_eq`),
`P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top` (`ckksInvSqrtResidues_eq`, `ckksInvSqrtDecryptResidues_eq`),
`(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top` (`ckksSqrtDecryptResidues_eq`),
`m ≠ 0 → ...` on all five `decode_*_eq_decrypt` bridges, unconditional `ℓ + r + 1 ≤ top` /
`ℓ + 1 + r ≤ top` on `decode_ckks{Exp,Div}DecryptResidues_error_le`, and `2 < P.q ℓ → ℓ + ... ≤ top`
on `decode_ckks{Inv,Sqrt,InvSqrt}DecryptResidues_error_le` (where `j : Fin (2 ^ m / 2)` forces
`m ≥ 1`, and at `r = 0, P.q ℓ ≤ 2`, no-wrap-around forces trivial `0` outputs).

`ckksRepeatSquareResidues` and `ckksInvResidues` clamp the iteration count against
`keys.qs.length`, while `ckksWilkesLoopResidues`, `ckksSqrtResidues`, and `ckksInvSqrtResidues`
derive `r = wilkesConsts.length`. On the final Wilkes step, `cQuarter` and `cThreeQuarter` are
unused. `ckksDivDecryptResidues` reduces the signed secret key `s_key` modulo `q_{ℓ+1}`,
`q_{ℓ+1+r}`, and `q_ℓ`. `leveledKeysResidues`, `invTwoPow`, and `ckksWilkesConsts` are
`noncomputable` / precomputed inputs. Noise and approximation bounds are chained directly from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean`. Range reduction and
IND-CPA security reductions are out of scope.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.WilkesStepConsts`, `Cslib.Crypto.RLWE.CKKS.encWilkesStepConsts`,
  `Cslib.Crypto.RLWE.CKKS.ckksWilkesConsts` (noncomputable): named bundle, binary encoding, and
  precomputed integer constants for each Wilkes–Goldschmidt iteration.
* `Cslib.Crypto.RLWE.CKKS.ckksRepeatSquareResidues`, `Cslib.Crypto.RLWE.CKKS.ckksExpResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvResidues`, `Cslib.Crypto.RLWE.CKKS.ckksDivResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksWilkesStepAResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksWilkesLoopResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSqrtResidues`, `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtResidues`: native
  residue-list leveled CKKS evaluators.
* `Cslib.Crypto.RLWE.CKKS.ckksExpDecryptResidues`, `Cslib.Crypto.RLWE.CKKS.ckksInvDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksDivDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksSqrtDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtDecryptResidues`: end-to-end encrypt–evaluate–centered
  integer decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksRepeatSquareResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksExpResidues_eq`, `Cslib.Crypto.RLWE.CKKS.ckksInvResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDivResidues_eq`, `Cslib.Crypto.RLWE.CKKS.ckksSqrtResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtResidues_eq`: exact semantic equivalences.
* `Cslib.Crypto.RLWE.CKKS.ckksExpDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksDivDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksSqrtDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksInvSqrtDecryptResidues_eq`: centered integer decryption
  equivalences.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksExpDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksInvDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksDivDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksSqrtDecryptResidues_eq_decrypt`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksInvSqrtDecryptResidues_eq_decrypt`: `CKKS.decode`
  equivalences.
* `Cslib.Crypto.RLWE.CKKS.decode_ckksExpDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksInvDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksDivDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksSqrtDecryptResidues_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksInvSqrtDecryptResidues_error_le`: end-to-end error bounds.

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

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM
open Cslib.ForMathlib.List (drop_take_ofFn reverse_ofFn zip_ofFn)

/-! ### 1. Wilkes Step Constants and Native Residue-List Evaluators -/

/-- Per-step integer-rounded scalar constants for one Wilkes–Goldschmidt iteration at level pair
`(mid + 1, mid)` with `mid = next + 1`. On the final iteration, only `cHalf` is read. -/
@[ext] structure WilkesStepConsts where
  /-- Rounded coefficient `round (Δ (mid + 1) * (-1 / 2))` for the factor `1 - b / 2`. -/
  cHalf : ℤ
  /-- Rounded coefficient `round (Δ (mid + 1) * (1 / 4))` for the factor `b / 4 - 3 / 4`. -/
  cQuarter : ℤ
  /-- Rounded constant `round (Δ mid * (3 / 4))` for the factor `b / 4 - 3 / 4`. -/
  cThreeQuarter : ℤ
  deriving DecidableEq

/-- Binary encoding of `WilkesStepConsts` via `enc_structure`. -/
enc_structure encWilkesStepConsts : WilkesStepConsts where
  cHalf : encIntBin, cQuarter : encIntBin, cThreeQuarter : encIntBin

/-- Precomputed per-step integer constants for `r` Wilkes–Goldschmidt iterations ending at level
`ℓ`, ordered from top level `ℓ + 2 * (r - 1)` down to `ℓ`. -/
@[expose] noncomputable def ckksWilkesConsts {m : ℕ} (P : LeveledParams m) :
    (r ℓ : ℕ) → List WilkesStepConsts
  | 0, _ => []
  | s + 1, ℓ =>
      let mid := ℓ + 2 * s + 1
      ⟨round (P.Δ (mid + 1) * (-(1 / 2 : ℝ))), round (P.Δ (mid + 1) * (1 / 4 : ℝ)),
        round (P.Δ mid * (3 / 4 : ℝ))⟩ :: ckksWilkesConsts P s ℓ

/-- Native repeated homomorphic squaring matching `CKKS.ckksRepeatSquare`, clamping iterations to
`min r keys.qs.length` and folding over linear `drop`/`take`/`zip`/`reverse` key slices so `r`
remains binary. -/
@[expose] def ckksRepeatSquareResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let steps := min r keys.qs.length
  let qLo := (keys.qs.drop ℓ).take steps
  let qHi := (keys.qs.drop (ℓ + 1)).take steps
  let ksL := (keys.ksLens.drop (ℓ + 1)).take steps
  let rlk := (keys.rlks.drop (ℓ + 1)).take steps
  let sched := ((qHi.zip qLo).zip (ksL.zip rlk)).reverse
  if r ≠ 0 ∧ keys.qs.getD ℓ 0 ≤ 1 then
    (List.replicate d 0, List.replicate d 0)
  else
    sched.foldl (fun acc ((qh, ql), (kl, rk)) =>
      ckksMulRescaleResidues d qh ql keys.b kl rk acc acc) ct

/-- Native leveled CKKS exponential approximation matching `CKKS.ckksExp`, given precomputed
`invTwoPow = round (Δ (ℓ + r + 1) * (1 / 2 ^ r))`. -/
@[expose] def ckksExpResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (invTwoPow : ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let q_hi := keys.qs.getD (ℓ + r + 1) 0
  let q_mid := keys.qs.getD (ℓ + r) 0
  let d_mid := keys.deltas.getD (ℓ + r) 0
  let scaled := ckksLinCombRescaleResidues d q_hi q_mid [invTwoPow] [ct]
  let base := ctAddResidues q_mid scaled (ckksScalarResidues d q_mid d_mid)
  ckksRepeatSquareResidues d r ℓ keys base

/-- Native leveled CKKS Goldschmidt reciprocal matching `CKKS.ckksInv`, clamping loop iterations to
`min (r - 1) keys.qs.length` and folding over linear `drop`/`take`/`zip`/`reverse` key slices when
`r ≥ 1` so `r` remains binary. -/
@[expose] def ckksInvResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct_x : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if r = 0 then
    ckksScalarResidues d (keys.qs.getD ℓ 0) (keys.deltas.getD ℓ 0)
  else
    let steps := min (r - 1) keys.qs.length
    let topLvl := ℓ + steps + 1
    let q_top := keys.qs.getD topLvl 0
    let acc₀ := ckksScalarResidues d q_top (keys.deltas.getD topLvl 0)
    let y₀ := ctSubResidues q_top acc₀ ct_x
    let qLo := (keys.qs.drop (ℓ + 1)).take steps
    let qHi := (keys.qs.drop (ℓ + 2)).take steps
    let dHi := (keys.deltas.drop (ℓ + 2)).take steps
    let ksL := (keys.ksLens.drop (ℓ + 2)).take steps
    let rlk := (keys.rlks.drop (ℓ + 2)).take steps
    let sched := ((qHi.zip qLo).zip (dHi.zip (ksL.zip rlk))).reverse
    let (pAcc, pY) := sched.foldl (fun (acc, y) ((qh, ql), (dh, (kl, rk))) =>
      let one_hi := ckksScalarResidues d qh dh
      (ckksMulRescaleResidues d qh ql keys.b kl rk acc (ctAddResidues qh one_hi y),
       ckksMulRescaleResidues d qh ql keys.b kl rk y y)) (acc₀, y₀)
    let q1 := keys.qs.getD (ℓ + 1) 0
    let one_1 := ckksScalarResidues d q1 (keys.deltas.getD (ℓ + 1) 0)
    ckksMulRescaleResidues d q1 (keys.qs.getD ℓ 0) keys.b (keys.ksLens.getD (ℓ + 1) 0)
      (keys.rlks.getD (ℓ + 1) []) pAcc (ctAddResidues q1 one_1 pY)

/-- Native leveled CKKS division matching `CKKS.ckksDiv`. -/
@[expose] def ckksDivResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (ct_a ct_b : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ckksMulRescaleResidues d (keys.qs.getD (ℓ + 1) 0) (keys.qs.getD ℓ 0) keys.b
    (keys.ksLens.getD (ℓ + 1) 0) (keys.rlks.getD (ℓ + 1) [])
    ct_a (ckksInvResidues d r (ℓ + 1) keys ct_b)

/-- One native Wilkes–Goldschmidt accumulator update `a ↦ a * (1 - b / 2)` dropping two levels
from `next + 2` to `next`. -/
@[expose] def ckksWilkesStepAResidues (d next : ℕ) (keys : CKKSLeveledKeysResidues)
    (cHalf : ℤ) (ct_a ct_b : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let mid := next + 1
  let q_top := keys.qs.getD (mid + 1) 0
  let q_mid := keys.qs.getD mid 0
  let q_next := keys.qs.getD next 0
  let ct_a_drop := ckksDropLevelResidues d q_top q_mid (keys.deltas.getD (mid + 1) 0) ct_a
  let ct_factor := ctAddResidues q_mid
    (ckksScalarResidues d q_mid (keys.deltas.getD mid 0))
    (ckksLinCombRescaleResidues d q_top q_mid [cHalf] [ct_b])
  ckksMulRescaleResidues d q_mid q_next keys.b (keys.ksLens.getD mid 0)
    (keys.rlks.getD mid []) ct_a_drop ct_factor

/-- Native synchronized Wilkes–Goldschmidt loop running `wilkesConsts.length` iterations from
level `ℓ + 2 * wilkesConsts.length` to `ℓ`, skipping the residual update on the final step. -/
@[expose] def ckksWilkesLoopResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (wilkesConsts : List WilkesStepConsts) (ct_a ct_b : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ((out, _), _) := wilkesConsts.foldl (fun ((curA, curB), rem) c =>
    let next := ℓ + 2 * (rem - 1)
    let mid := next + 1
    let ct_a' := ckksWilkesStepAResidues d next keys c.cHalf curA curB
    if rem ≤ 1 then
      ((ct_a', curB), rem - 1)
    else
      let q_top := keys.qs.getD (mid + 1) 0
      let q_mid := keys.qs.getD mid 0
      let q_next := keys.qs.getD next 0
      let ct_b2 := ckksMulRescaleResidues d q_top q_mid keys.b
        (keys.ksLens.getD (mid + 1) 0) (keys.rlks.getD (mid + 1) []) curB curB
      let ct_b3 := ctSubResidues q_mid
        (ckksLinCombRescaleResidues d q_top q_mid [c.cQuarter] [curB])
        (ckksScalarResidues d q_mid c.cThreeQuarter)
      let ct_b' := ckksMulRescaleResidues d q_mid q_next keys.b
        (keys.ksLens.getD mid 0) (keys.rlks.getD mid []) ct_b2 ct_b3
      ((ct_a', ct_b'), rem - 1))
    ((ct_a, ct_b), wilkesConsts.length)
  out

/-- Native leveled CKKS square root matching `CKKS.ckksSqrt`, deriving `r = wilkesConsts.length`.
Returns `ct_x` unchanged when `wilkesConsts` is empty. -/
@[expose] def ckksSqrtResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (wilkesConsts : List WilkesStepConsts) (ct_x : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match wilkesConsts with
  | [] => ct_x
  | _ :: _ =>
      let topLvl := ℓ + 2 * wilkesConsts.length
      let q_top := keys.qs.getD topLvl 0
      let ct_b₀ := ctSubResidues q_top ct_x (ckksScalarResidues d q_top (keys.deltas.getD topLvl 0))
      ckksWilkesLoopResidues d ℓ keys wilkesConsts ct_x ct_b₀

/-- Native leveled CKKS inverse square root matching `CKKS.ckksInvSqrt`, deriving
`r = wilkesConsts.length`. Returns `ckksScalarResidues` of `1` at level `ℓ` when empty. -/
@[expose] def ckksInvSqrtResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (wilkesConsts : List WilkesStepConsts) (ct_x : List ℕ × List ℕ) : List ℕ × List ℕ :=
  match wilkesConsts with
  | [] => ckksScalarResidues d (keys.qs.getD ℓ 0) (keys.deltas.getD ℓ 0)
  | _ :: _ =>
      let topLvl := ℓ + 2 * wilkesConsts.length
      let q_top := keys.qs.getD topLvl 0
      let c1 := ckksScalarResidues d q_top (keys.deltas.getD topLvl 0)
      let ct_b₀ := ctSubResidues q_top ct_x c1
      ckksWilkesLoopResidues d ℓ keys wilkesConsts c1 ct_b₀

/-- End-to-end native CKKS encrypt → exponential → centered integer decrypt pipeline, reducing the
signed secret key `s_key` modulo both `q_{ℓ+r+1}` and `q_ℓ`. -/
@[expose] def ckksExpDecryptResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (invTwoPow : ℤ) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + r + 1) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  ckksDecryptIntResidues d q_out s_out (ckksExpResidues d r ℓ keys invTwoPow ct)

/-- End-to-end native CKKS encrypt → Goldschmidt reciprocal → centered integer decrypt pipeline,
reducing the signed secret key `s_key` modulo both `q_{ℓ+r}` and `q_ℓ`. -/
@[expose] def ckksInvDecryptResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) : List ℤ :=
  let q_top := keys.qs.getD (ℓ + r) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  ckksDecryptIntResidues d q_out s_out (ckksInvResidues d r ℓ keys ct)

/-- End-to-end native CKKS encrypt pair → division → centered integer decrypt pipeline, reducing
the signed secret key `s_key` modulo `q_{ℓ+1}`, `q_{ℓ+1+r}`, and `q_ℓ`. -/
@[expose] def ckksDivDecryptResidues (d r ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (s_key : List ℤ) (a_a a_b : List ℕ) (msg_a e_a msg_b e_b : List ℤ) : List ℤ :=
  let q_a := keys.qs.getD (ℓ + 1) 0
  let q_b := keys.qs.getD (ℓ + 1 + r) 0
  let q_out := keys.qs.getD ℓ 0
  let s_a := s_key.map fun c => (c % (q_a : ℤ)).toNat
  let s_b := s_key.map fun c => (c % (q_b : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct_a := ckksEncryptResidues d q_a s_a a_a msg_a e_a
  let ct_b := ckksEncryptResidues d q_b s_b a_b msg_b e_b
  ckksDecryptIntResidues d q_out s_out (ckksDivResidues d r ℓ keys ct_a ct_b)

/-- End-to-end native CKKS encrypt → square root → centered integer decrypt pipeline, reducing the
signed secret key `s_key` modulo both `q_{ℓ+2*r}` and `q_ℓ`. -/
@[expose] def ckksSqrtDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (wilkesConsts : List WilkesStepConsts) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) :
    List ℤ :=
  let q_top := keys.qs.getD (ℓ + 2 * wilkesConsts.length) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  ckksDecryptIntResidues d q_out s_out (ckksSqrtResidues d ℓ keys wilkesConsts ct)

/-- End-to-end native CKKS encrypt → inverse square root → centered integer decrypt pipeline,
reducing the signed secret key `s_key` modulo both `q_{ℓ+2*r}` and `q_ℓ`. -/
@[expose] def ckksInvSqrtDecryptResidues (d ℓ : ℕ) (keys : CKKSLeveledKeysResidues)
    (wilkesConsts : List WilkesStepConsts) (s_key : List ℤ) (a : List ℕ) (msg e : List ℤ) :
    List ℤ :=
  let q_top := keys.qs.getD (ℓ + 2 * wilkesConsts.length) 0
  let q_out := keys.qs.getD ℓ 0
  let s_top := s_key.map fun c => (c % (q_top : ℤ)).toNat
  let s_out := s_key.map fun c => (c % (q_out : ℤ)).toNat
  let ct := ckksEncryptResidues d q_top s_top a msg e
  ckksDecryptIntResidues d q_out s_out (ckksInvSqrtResidues d ℓ keys wilkesConsts ct)

/-! ### 2. Shared `q ≤ 1` Collapse Helpers and Exact Semantic Equivalences -/

private abbrev zCt (d : ℕ) : List ℕ × List ℕ := (List.replicate d 0, List.replicate d 0)

private theorem keyLookup_eq {m top k : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hk : k ≤ top) :
    let K := leveledKeysResidues P rlk top
    K.qs.getD k 0 = P.q k ∧ K.deltas.getD k 0 = round (P.Δ k) ∧
      K.ksLens.getD k 0 = P.ksLen k ∧ K.rlks.getD k [] = kskResidues (rlk k) :=
  ⟨leveledKeys_qs_getD P rlk hk, List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0,
   List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) 0,
   List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hk) []⟩

private theorem scalar_q1 (d q : ℕ) (c : ℤ) (hq : q ≤ 1) (hc : q = 0 → c = 0) :
    ckksScalarResidues d q c = zCt d := by
  cases d with
  | zero => simp [ckksScalarResidues, zCt]
  | succ d' =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with rfl | rfl
    · simp [ckksScalarResidues, hc rfl, zCt, List.replicate_succ]
    · simp [ckksScalarResidues, zCt, List.replicate_succ]

private theorem add_zCt_q1 (d q : ℕ) :
    ctAddResidues q (zCt d) (zCt d) = zCt d := by
  simp [ctAddResidues, addResidues, zCt, List.zip_replicate, List.map_replicate]

private theorem linComb_singleton_q1 (d q q' : ℕ) (c : ℤ) (ct : List ℕ × List ℕ)
    (h1 : ct.1.length = d) (h2 : ct.2.length = d) (hq' : q' ≤ 1) :
    ckksLinCombRescaleResidues d q q' [c] [ct] = zCt d := by
  by_cases hq : q = 0
  · simp [ckksLinCombRescaleResidues, hq, zCt]
  · simp [ckksLinCombRescaleResidues, hq, ctAddResidues, addResidues, ctScalarMulResidues,
      ctModSwitchResidues, zCt,
      Cslib.ForMathlib.ZMod.modulusSwitchResidue_eq_zero_of_le_one (Or.inr hq'),
      Function.comp_def, List.map_const', h1, h2]

private theorem linComb_singleton_eq {m ℓ : ℕ} (P : LeveledParams m) (c : ℝ)
    (ct : Ciphertext (2 ^ m) (P.q (ℓ + 1))) :
    ckksLinCombRescaleResidues (2 ^ m) (P.q (ℓ + 1)) (P.q ℓ) [round (P.Δ (ℓ + 1) * c)]
        [ctResidues ct] = ctResidues (ckksLinCombRescale P ℓ ![c] ![ct]) := by
  simpa [List.ofFn_succ, List.ofFn_zero] using ckksLinCombRescaleResidues_eq P ![c] ![ct]

private theorem scalar_one_eq {m ℓ : ℕ} (P : LeveledParams m) :
    ckksScalarResidues (2 ^ m) (P.q ℓ) (round (P.Δ ℓ)) = ctResidues (ckksScalar P ℓ 1) := by
  simpa only [mul_one] using ckksScalarResidues_eq P (ℓ := ℓ) 1

private theorem trivialOne_eq_scalar {m ℓ : ℕ} (P : LeveledParams m) :
    (⟨0, (round (P.Δ ℓ) : ZMod (P.q ℓ)) • 1⟩ : Ciphertext (2 ^ m) (P.q ℓ)) =
      ckksScalar P ℓ 1 := by
  simp [ckksScalar]

private theorem rev_ofFn_succ {α : Type} {n : ℕ} (f : Fin (n + 1) → α) :
    (List.ofFn f).reverse =
      f ⟨n, Nat.lt_succ_self n⟩ :: List.ofFn fun i : Fin n => f i.rev.castSucc := by
  rw [reverse_ofFn, List.ofFn_succ]
  simp only [Fin.rev_zero, Fin.rev_succ]
  rfl

private theorem ckksRepeatSquareResidues_q1 (d r ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) (hr : r ≠ 0) (hq : K.qs.getD ℓ 0 ≤ 1) :
    ckksRepeatSquareResidues d r ℓ K ct = zCt d := by
  rw [ckksRepeatSquareResidues, ite_eq_left ⟨hr, hq⟩]

/-- `ckksRepeatSquareResidues` agrees with `ctResidues (CKKS.ckksRepeatSquare P rlk r ℓ ct)` for
all `m, r, ℓ, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksRepeatSquareResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksRepeatSquareResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct) =
      ctResidues (ckksRepeatSquare P rlk r ℓ ct) := by
  induction r with
  | zero => simp [ckksRepeatSquareResidues, ckksRepeatSquare]
  | succ r ih =>
    by_cases hq : P.q ℓ = 1
    · rw [ctResidues_q1 P hq]
      exact ckksRepeatSquareResidues_q1 _ _ _ _ _ r.succ_ne_zero
        (keys_q1 (top := top) P rlk hq).1
    · have htop' := htop r.succ_ne_zero hq
      have hmin (k : ℕ) (hk : ℓ + k ≤ top) :
          min k (leveledKeysResidues P rlk top).qs.length = k := by
        simp only [leveledKeysResidues, List.length_ofFn]
        omega
      have hcond : ¬ (r + 1 ≠ 0 ∧ (leveledKeysResidues P rlk top).qs.getD ℓ 0 ≤ 1) := by
        obtain ⟨hqℓ, _, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ ≤ top)
        have hpos := P.q_pos ℓ
        rw [hqℓ]
        omega
      rw [ckksRepeatSquareResidues, ite_eq_right hcond, hmin (r + 1) htop']
      dsimp only [leveledKeysResidues]
      rw [drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega),
        drop_take_ofFn _ (by omega), zip_ofFn, zip_ofFn, zip_ofFn, rev_ofFn_succ, List.foldl_cons]
      dsimp only
      rw [show ℓ + 1 + r = ℓ + r + 1 by omega, ckksMulRescaleResidues_eq]
      have hih := ih (fun _ _ => by omega) (materializeCiphertext (mulRescale P rlk (ℓ + r) ct ct))
      rw [ckksRepeatSquareResidues, ite_eq_right (fun ⟨_, hq1⟩ => hcond ⟨r.succ_ne_zero, hq1⟩),
        hmin r (by omega)] at hih
      dsimp only [leveledKeysResidues] at hih
      rw [drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega),
        drop_take_ofFn _ (by omega), zip_ofFn, zip_ofFn, zip_ofFn, reverse_ofFn] at hih
      simpa only [ckksRepeatSquare, mulRescale, materializeCiphertext_eq, Fin.val_castSucc]
        using hih

private theorem ckksExpResidues_q1 (d r ℓ : ℕ) (K : CKKSLeveledKeysResidues) (invTwoPow : ℤ)
    (ct : List ℕ × List ℕ) (h1 : ct.1.length = d) (h2 : ct.2.length = d)
    (hq : K.qs.getD ℓ 0 ≤ 1) (hd : K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) :
    ckksExpResidues d r ℓ K invTwoPow ct = zCt d := by
  cases r with
  | zero =>
    simp only [ckksExpResidues, ckksRepeatSquareResidues, add_zero, Nat.zero_min, List.take_zero,
      List.zip_nil_left, List.reverse_nil, List.foldl_nil, ne_eq, not_true_eq_false, false_and,
      ↓reduceIte, linComb_singleton_q1 d _ _ _ _ h1 h2 hq, scalar_q1 d _ _ hq hd, add_zCt_q1]
  | succ r' =>
    exact ckksRepeatSquareResidues_q1 d (r' + 1) ℓ K _ r'.succ_ne_zero hq

/-- `ckksExpResidues` agrees with `ctResidues (CKKS.ckksExp P rlk r ℓ ct)` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top`. -/
theorem ckksExpResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top) (ct : Ciphertext (2 ^ m) (P.q (ℓ + r + 1))) :
    ckksExpResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
        (round (P.Δ (ℓ + r + 1) * ((1 : ℝ) / 2 ^ r))) (ctResidues ct) =
      ctResidues (ckksExp P rlk r ℓ ct) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    have hk := keys_q1 (top := top) P rlk hq
    exact ckksExpResidues_q1 _ r ℓ _ _ _ (by simp [ctResidues, polyResidues])
      (by simp [ctResidues, polyResidues]) hk.1 hk.2
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + r)) := ⟨(P.q_pos _).ne'⟩
    obtain ⟨hq1, _, _, _⟩ := keyLookup_eq P rlk htop'
    obtain ⟨hq0, hd0, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ + r ≤ top)
    rw [ckksExpResidues]
    dsimp only
    rw [hq1, hq0, hd0,
      show ckksLinCombRescaleResidues (2 ^ m) (P.q (ℓ + r + 1)) (P.q (ℓ + r))
          [round (P.Δ (ℓ + r + 1) * ((1 : ℝ) / 2 ^ r))] [ctResidues ct] =
        ctResidues (ckksLinCombRescale P (ℓ + r) (fun _ : Fin 1 => (1 : ℝ) / 2 ^ r) (fun _ => ct))
        from by
          simpa [List.ofFn_succ, List.ofFn_zero] using
            ckksLinCombRescaleResidues_eq P (fun _ : Fin 1 => (1 : ℝ) / 2 ^ r) (fun _ => ct),
      scalar_one_eq P, ctAddResidues_eq]
    exact ckksRepeatSquareResidues_eq P rlk (fun _ _ => by omega) (ckksExpBase P r ℓ ct)

private theorem ckksInvResidues_q1 (d r ℓ : ℕ) (K : CKKSLeveledKeysResidues)
    (ct : List ℕ × List ℕ) (hq : K.qs.getD ℓ 0 ≤ 1)
    (hd : K.qs.getD ℓ 0 = 0 → K.deltas.getD ℓ 0 = 0) :
    ckksInvResidues d r ℓ K ct = zCt d := by
  by_cases hr : r = 0
  · rw [ckksInvResidues, ite_eq_left hr]
    exact scalar_q1 d _ _ hq hd
  · simp only [ckksInvResidues, hr, ↓reduceIte]
    exact (mulRescale_len_q1 d _ _ _ _ _ _ _).2 hq

private theorem ckksInvLoop_fold_eq {m s ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (htop : ℓ + s + 1 ≤ top)
    (acc y : Ciphertext (2 ^ m) (P.q (ℓ + s + 1))) :
    let K := leveledKeysResidues P rlk top
    let qLo := (K.qs.drop (ℓ + 1)).take s
    let qHi := (K.qs.drop (ℓ + 2)).take s
    let dHi := (K.deltas.drop (ℓ + 2)).take s
    let ksL := (K.ksLens.drop (ℓ + 2)).take s
    let rlkL := (K.rlks.drop (ℓ + 2)).take s
    let sched := ((qHi.zip qLo).zip (dHi.zip (ksL.zip rlkL))).reverse
    let (pAcc, pY) := sched.foldl (fun (a, b) ((qh, ql), (dh, (kl, rk))) =>
      let one_hi := ckksScalarResidues (2 ^ m) qh dh
      (ckksMulRescaleResidues (2 ^ m) qh ql K.b kl rk a (ctAddResidues qh one_hi b),
       ckksMulRescaleResidues (2 ^ m) qh ql K.b kl rk b b)) (ctResidues acc, ctResidues y)
    let q1 := K.qs.getD (ℓ + 1) 0
    let one_1 := ckksScalarResidues (2 ^ m) q1 (K.deltas.getD (ℓ + 1) 0)
    ckksMulRescaleResidues (2 ^ m) q1 (K.qs.getD ℓ 0) K.b (K.ksLens.getD (ℓ + 1) 0)
        (K.rlks.getD (ℓ + 1) []) pAcc (ctAddResidues q1 one_1 pY) =
      ctResidues (ckksInvLoop P rlk s ℓ acc y) := by
  induction s with
  | zero =>
    have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos _).ne'⟩
    obtain ⟨hq1, hd1, hks1, hrlk1⟩ := keyLookup_eq P rlk (by omega : ℓ + 1 ≤ top)
    obtain ⟨hq0, _, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ ≤ top)
    dsimp only
    rw [List.take_zero, List.zip_nil_left, List.zip_nil_left, List.reverse_nil, List.foldl_nil,
      hq1, hd1, hks1, hrlk1, hq0,
      show (leveledKeysResidues P rlk top).b = P.b from rfl, scalar_one_eq P, ctAddResidues_eq,
      ckksMulRescaleResidues_eq]
    simp [ckksInvLoop, mulRescale, ckksScalar, materializeCiphertext_eq]
  | succ s ih =>
    have : NeZero (P.q (ℓ + s + 1 + 1)) := ⟨(P.q_pos _).ne'⟩
    dsimp only [leveledKeysResidues]
    rw [drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega),
      drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), zip_ofFn, zip_ofFn, zip_ofFn,
      zip_ofFn, rev_ofFn_succ, List.foldl_cons]
    dsimp only
    rw [show ℓ + 2 + s = ℓ + s + 1 + 1 by omega, show ℓ + 1 + s = ℓ + s + 1 by omega,
      scalar_one_eq P, ctAddResidues_eq, ckksMulRescaleResidues_eq, ckksMulRescaleResidues_eq]
    have hstep := ih (by omega)
      (materializeCiphertext (mulRescale P rlk (ℓ + s + 1) acc
        (⟨0, (round (P.Δ (ℓ + s + 2)) : ZMod (P.q (ℓ + s + 2))) • 1⟩ + y)))
      (materializeCiphertext (mulRescale P rlk (ℓ + s + 1) y y))
    dsimp only [leveledKeysResidues] at hstep
    rw [drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega),
      drop_take_ofFn _ (by omega), drop_take_ofFn _ (by omega), zip_ofFn, zip_ofFn, zip_ofFn,
      zip_ofFn, reverse_ofFn] at hstep
    simpa only [ckksInvLoop, mulRescale, ckksScalar, materializeCiphertext_eq, mul_one,
      Fin.val_castSucc] using hstep

/-- `ckksInvResidues` agrees with `ctResidues (CKKS.ckksInv P rlk r ℓ ct_x)` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksInvResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + r ≤ top) (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + r))) :
    ckksInvResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top) (ctResidues ct_x) =
      ctResidues (ckksInv P rlk r ℓ ct_x) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    have hk := keys_q1 (top := top) P rlk hq
    exact ckksInvResidues_q1 _ r ℓ _ _ hk.1 hk.2
  · have htop' := htop hq
    cases r with
    | zero =>
      obtain ⟨hq0, hd0, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ ≤ top)
      rw [ckksInvResidues, ite_eq_left rfl, hq0, hd0, ckksInv, trivialOne_eq_scalar]
      exact scalar_one_eq P (ℓ := ℓ)
    | succ s =>
      have : NeZero (P.q (ℓ + s + 1)) := ⟨(P.q_pos _).ne'⟩
      have hmin : min s (leveledKeysResidues P rlk top).qs.length = s := by
        simp only [leveledKeysResidues, List.length_ofFn]
        omega
      obtain ⟨hqt, hdt, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ + s + 1 ≤ top)
      rw [ckksInvResidues, ite_eq_right s.succ_ne_zero, Nat.add_sub_cancel, hmin]
      dsimp only
      rw [hqt, hdt, scalar_one_eq P, ctSubResidues_eq]
      let acc₀ : Ciphertext (2 ^ m) (P.q (ℓ + s + 1)) :=
        ⟨0, (round (P.Δ (ℓ + s + 1)) : ZMod (P.q (ℓ + s + 1))) • 1⟩
      have h := ckksInvLoop_fold_eq P rlk htop' acc₀ (acc₀ - ct_x)
      simpa only [ckksInv, acc₀, trivialOne_eq_scalar] using h

/-- `ckksDivResidues` agrees with `ctResidues (CKKS.ckksDiv P rlk r ℓ ct_a ct_b)` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top`. -/
theorem ckksDivResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top) (ct_a : Ciphertext (2 ^ m) (P.q (ℓ + 1)))
    (ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 1 + r))) :
    ckksDivResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
        (ctResidues ct_a) (ctResidues ct_b) =
      ctResidues (ckksDiv P rlk r ℓ ct_a ct_b) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    exact (mulRescale_len_q1 _ _ _ _ _ _ _ _).2 (keys_q1 (top := top) P rlk hq).1
  · have htop' := htop hq
    obtain ⟨hq1, _, hks1, hrlk1⟩ := keyLookup_eq P rlk (by omega : ℓ + 1 ≤ top)
    obtain ⟨hq0, _, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ ≤ top)
    rw [ckksDivResidues, hq1, hq0, hks1, hrlk1,
      show (leveledKeysResidues P rlk top).b = P.b from rfl,
      ckksInvResidues_eq P rlk (fun _ => htop') ct_b, ckksMulRescaleResidues_eq]
    simp [ckksDiv, mulRescale, materializeCiphertext_eq]

private theorem ckksWilkesConsts_length {m : ℕ} (P : LeveledParams m) :
    ∀ r ℓ, (ckksWilkesConsts P r ℓ).length = r
  | 0, _ => rfl
  | s + 1, ℓ => congrArg (· + 1) (ckksWilkesConsts_length P s ℓ)

private theorem ckksWilkesLoopResidues_q1 (d ℓ : ℕ) (K : CKKSLeveledKeysResidues) :
    ∀ (ws : List WilkesStepConsts) (ct_a ct_b : List ℕ × List ℕ),
      ws ≠ [] → K.qs.getD ℓ 0 ≤ 1 → ckksWilkesLoopResidues d ℓ K ws ct_a ct_b = zCt d
  | [], _, _, h, _ => absurd rfl h
  | [c], ct_a, ct_b, _, hq => by
    simp only [ckksWilkesLoopResidues, List.length_singleton, List.foldl_cons, List.foldl_nil,
      Nat.sub_self, mul_zero, add_zero, le_refl, ↓reduceIte, ckksWilkesStepAResidues]
    exact (mulRescale_len_q1 d _ _ _ _ _ _ _).2 hq
  | c :: c' :: cs, ct_a, ct_b, _, hq => by
    have hfold : ∀ (l : List WilkesStepConsts) st, st.2 = l.length → l ≠ [] →
        (let ((out, _), _) := l.foldl (fun ((curA, curB), rem) c =>
          let next := ℓ + 2 * (rem - 1)
          let mid := next + 1
          let ct_a' := ckksWilkesStepAResidues d next K c.cHalf curA curB
          if rem ≤ 1 then ((ct_a', curB), rem - 1)
          else
            let q_top := K.qs.getD (mid + 1) 0
            let q_mid := K.qs.getD mid 0
            let q_next := K.qs.getD next 0
            let ct_b2 := ckksMulRescaleResidues d q_top q_mid K.b
              (K.ksLens.getD (mid + 1) 0) (K.rlks.getD (mid + 1) []) curB curB
            let ct_b3 := ctSubResidues q_mid
              (ckksLinCombRescaleResidues d q_top q_mid [c.cQuarter] [curB])
              (ckksScalarResidues d q_mid c.cThreeQuarter)
            let ct_b' := ckksMulRescaleResidues d q_mid q_next K.b
              (K.ksLens.getD mid 0) (K.rlks.getD mid []) ct_b2 ct_b3
            ((ct_a', ct_b'), rem - 1)) st
         out) = zCt d := by
      intro l
      induction l with
      | nil => exact fun _ _ h => absurd rfl h
      | cons x xs ih =>
        intro st hlen _
        cases xs with
        | nil =>
          simp only [List.length_singleton] at hlen
          simp only [List.foldl_cons, List.foldl_nil, hlen, Nat.sub_self, mul_zero, add_zero,
            le_refl, ↓reduceIte, ckksWilkesStepAResidues]
          exact (mulRescale_len_q1 d _ _ _ _ _ _ _).2 hq
        | cons y ys =>
          rw [List.foldl_cons]
          have hgt : ¬ st.2 ≤ 1 := by
            simp only [List.length_cons] at hlen
            omega
          simp only [hgt, ↓reduceIte]
          exact ih _ (by
            simp only [List.length_cons] at hlen ⊢
            omega) (List.cons_ne_nil y ys)
    rw [ckksWilkesLoopResidues]
    exact hfold (c :: c' :: cs) ((ct_a, ct_b), (c :: c' :: cs).length) rfl (List.cons_ne_nil _ _)

private theorem ckksWilkesStepAResidues_eq {m next top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (htop : next + 2 ≤ top)
    (ct_a ct_b : Ciphertext (2 ^ m) (P.q (next + 2))) :
    ckksWilkesStepAResidues (2 ^ m) next (leveledKeysResidues P rlk top)
        (round (P.Δ (next + 2) * (-(1 / 2 : ℝ)))) (ctResidues ct_a) (ctResidues ct_b) =
      ctResidues (ckksWilkesStepA P rlk next ct_a ct_b) := by
  have : NeZero (P.q (next + 1)) := ⟨(P.q_pos _).ne'⟩
  obtain ⟨hqt, hdt, _, _⟩ := keyLookup_eq P rlk (by omega : next + 1 + 1 ≤ top)
  obtain ⟨hqm, hdm, hksm, hrlkm⟩ := keyLookup_eq P rlk (by omega : next + 1 ≤ top)
  obtain ⟨hqn, _, _, _⟩ := keyLookup_eq P rlk (by omega : next ≤ top)
  rw [ckksWilkesStepAResidues]
  dsimp only
  rw [hqt, hdt, hqm, hdm, hksm, hrlkm, hqn,
    show (leveledKeysResidues P rlk top).b = P.b from rfl,
    ckksDropLevelResidues_eq, scalar_one_eq P, linComb_singleton_eq P,
    ctAddResidues_eq, ckksMulRescaleResidues_eq]
  simp [ckksWilkesStepA, mulRescale, materializeCiphertext_eq]

private theorem ckksWilkesLoop_fold_eq {m top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) :
    ∀ (s ℓ : ℕ) (_ : ℓ + 2 * (s + 1) ≤ top)
      (ct_a ct_b : Ciphertext (2 ^ m) (P.q (ℓ + 2 * (s + 1)))),
      ckksWilkesLoopResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (ckksWilkesConsts P (s + 1) ℓ) (ctResidues ct_a) (ctResidues ct_b) =
        ctResidues (ckksWilkesLoop P rlk s ℓ ct_a ct_b)
  | 0, ℓ, htop, ct_a, ct_b => by
    simp only [ckksWilkesLoopResidues, ckksWilkesConsts, List.length_singleton, List.foldl_cons,
      List.foldl_nil, Nat.sub_self, mul_zero, add_zero, le_refl, ↓reduceIte, ckksWilkesLoop]
    exact ckksWilkesStepAResidues_eq P rlk (by omega) ct_a ct_b
  | s + 1, ℓ, htop, ct_a, ct_b => by
    let next := ℓ + 2 * (s + 1)
    let mid := next + 1
    have : NeZero (P.q mid) := ⟨(P.q_pos _).ne'⟩
    obtain ⟨hqt, _, hkst, hrlkt⟩ := keyLookup_eq P rlk (by omega : mid + 1 ≤ top)
    obtain ⟨hqm, _, hksm, hrlkm⟩ := keyLookup_eq P rlk (by omega : mid ≤ top)
    obtain ⟨hqn, _, _, _⟩ := keyLookup_eq P rlk (by omega : next ≤ top)
    have hlen : (ckksWilkesConsts P (s + 2) ℓ).length = s + 2 := ckksWilkesConsts_length P _ ℓ
    have hgt : ¬ s + 2 ≤ 1 := by omega
    rw [ckksWilkesLoopResidues, hlen]
    dsimp only [ckksWilkesConsts]
    rw [List.foldl_cons]
    dsimp only
    have hstepA : ckksWilkesStepAResidues (2 ^ m) next (leveledKeysResidues P rlk top)
        (round (P.Δ (mid + 1) * (-(1 / 2 : ℝ)))) (ctResidues ct_a) (ctResidues ct_b) =
      ctResidues (ckksWilkesStepA P rlk next ct_a ct_b) :=
      ckksWilkesStepAResidues_eq P rlk (by omega) ct_a ct_b
    rw [ite_eq_right hgt, show s + 2 - 1 = s + 1 by omega, hstepA,
      hqt, hkst, hrlkt, hqm, hksm, hrlkm, hqn,
      show (leveledKeysResidues P rlk top).b = P.b from rfl,
      ckksMulRescaleResidues_eq, linComb_singleton_eq P, ckksScalarResidues_eq,
      ctSubResidues_eq, ckksMulRescaleResidues_eq]
    have hih := ckksWilkesLoop_fold_eq (top := top) P rlk s ℓ (by omega)
      (ckksWilkesStepA P rlk next ct_a ct_b)
      (materializeCiphertext (mulRescale P rlk next
        (materializeCiphertext (mulRescale P rlk mid ct_b ct_b))
        (materializeCiphertext
          (ckksLinCombRescale P mid ![(1 / 4 : ℝ)] ![ct_b] - ckksScalar P mid (3 / 4 : ℝ)))))
    rw [ckksWilkesLoopResidues, ckksWilkesConsts_length] at hih
    dsimp only [next, mid, ckksWilkesConsts] at hih ⊢
    simpa only [ckksWilkesLoop, mulRescale, mulRescaleWith, materializeCiphertext_eq,
      show (leveledKeysResidues P rlk top).b = P.b from rfl] using hih

/-- `ckksSqrtResidues` agrees with `ctResidues (CKKS.ckksSqrt P rlk r ℓ ct_x)` for all
`m, r, ℓ, top : ℕ` with `r ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top`. -/
theorem ckksSqrtResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : r ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) :
    ckksSqrtResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
        (ctResidues ct_x) =
      ctResidues (ckksSqrt P rlk r ℓ ct_x) := by
  cases r with
  | zero => simp [ckksSqrtResidues, ckksWilkesConsts, ckksSqrt]
  | succ s =>
    by_cases hq : P.q ℓ = 1
    · rw [ctResidues_q1 P hq]
      dsimp only [ckksSqrtResidues, ckksWilkesConsts]
      exact ckksWilkesLoopResidues_q1 _ ℓ _ _ _ _ (List.cons_ne_nil _ _)
        (keys_q1 (top := top) P rlk hq).1
    · have htop' := htop s.succ_ne_zero hq
      have : NeZero (P.q (ℓ + 2 * (s + 1))) := ⟨(P.q_pos _).ne'⟩
      obtain ⟨hqt, hdt, _, _⟩ := keyLookup_eq P rlk htop'
      have hlen : (ckksWilkesConsts P (s + 1) ℓ).length = s + 1 := ckksWilkesConsts_length P _ ℓ
      change ckksWilkesLoopResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (ckksWilkesConsts P (s + 1) ℓ) (ctResidues ct_x) _ = _
      rw [hlen, hqt, hdt, scalar_one_eq P, ctSubResidues_eq]
      simpa only [ckksSqrt, materializeCiphertext_eq] using
        ckksWilkesLoop_fold_eq P rlk s ℓ htop' ct_x
          (materializeCiphertext (ct_x - ckksScalar P (ℓ + 2 * (s + 1)) 1))

/-- `ckksInvSqrtResidues` agrees with `ctResidues (CKKS.ckksInvSqrt P rlk r ℓ ct_x)` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top`. -/
theorem ckksInvSqrtResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top)
    (ct_x : Ciphertext (2 ^ m) (P.q (ℓ + 2 * r))) :
    ckksInvSqrtResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
        (ctResidues ct_x) =
      ctResidues (ckksInvSqrt P rlk r ℓ ct_x) := by
  by_cases hq : P.q ℓ = 1
  · rw [ctResidues_q1 P hq]
    have hk := keys_q1 (top := top) P rlk hq
    cases r with
    | zero => exact scalar_q1 _ _ _ hk.1 hk.2
    | succ s =>
      dsimp only [ckksInvSqrtResidues, ckksWilkesConsts]
      exact ckksWilkesLoopResidues_q1 _ ℓ _ _ _ _ (List.cons_ne_nil _ _) hk.1
  · have htop' := htop hq
    cases r with
    | zero =>
      obtain ⟨hq0, hd0, _, _⟩ := keyLookup_eq P rlk (by omega : ℓ ≤ top)
      dsimp only [ckksInvSqrtResidues, ckksWilkesConsts]
      rw [hq0, hd0, ckksInvSqrt]
      exact scalar_one_eq P (ℓ := ℓ)
    | succ s =>
      have : NeZero (P.q (ℓ + 2 * (s + 1))) := ⟨(P.q_pos _).ne'⟩
      obtain ⟨hqt, hdt, _, _⟩ := keyLookup_eq P rlk htop'
      have hlen : (ckksWilkesConsts P (s + 1) ℓ).length = s + 1 := ckksWilkesConsts_length P _ ℓ
      change ckksWilkesLoopResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (ckksWilkesConsts P (s + 1) ℓ) _ _ = _
      rw [hlen, hqt, hdt, scalar_one_eq P, ctSubResidues_eq]
      simpa only [ckksInvSqrt, materializeCiphertext_eq] using
        ckksWilkesLoop_fold_eq P rlk s ℓ htop' (ckksScalar P (ℓ + 2 * (s + 1)) 1)
          (materializeCiphertext (ct_x - ckksScalar P (ℓ + 2 * (s + 1)) 1))

/-! ### 3. Centered Integer Decryption Equivalences and `CKKS.decode` Bridges -/

private theorem encrypt_ct_len (d q : ℕ) (s a : List ℕ) (m e : List ℤ) :
    (ckksEncryptResidues d q s a m e).1.length = d ∧
      (ckksEncryptResidues d q s a m e).2.length = d := by
  simp [ckksEncryptResidues, padResidues]

private theorem decryptInt_of_zero_ct (d q : ℕ) (s : List ℕ) :
    ckksDecryptIntResidues d q s (zCt d) = List.replicate d 0 :=
  ckksDecryptIntResidues_zero_ct d q s (zCt d)
    (fun _ h => List.eq_of_mem_replicate h) (fun _ h => List.eq_of_mem_replicate h)

private theorem centerLift_zero_of_q1 {m ℓ : ℕ} (P : LeveledParams m) (hq : P.q ℓ = 1)
    (ct : Ciphertext (2 ^ m) (P.q ℓ)) (s_key : Negacyclic ℤ (2 ^ m)) :
    List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q ℓ) s_key))).coeffs =
      List.replicate (2 ^ m) 0 := by
  have : Subsingleton (ZMod (P.q ℓ)) := hq ▸ inferInstance
  have hp : ct.phase (castPoly (q := P.q ℓ) s_key) = 0 := by
    ext i
    exact Subsingleton.elim _ 0
  rw [hp]
  simp [centerLiftPoly]

private theorem decode_eq_of_centerLift {m ℓ : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m)) (ct : Ciphertext (2 ^ m) (P.q ℓ)) (xs : List ℤ)
    (h : xs = List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q ℓ) s_key))).coeffs) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key) ct := by
  have heq : (Negacyclic.ofCoeffs fun i : Fin (2 ^ m) => xs.getD i.val 0) =
      centerLiftPoly (ct.phase (castPoly (q := P.q ℓ) s_key)) := by
    rw [h]
    ext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  exact heq ▸ funext fun j => (decrypt_apply _ _ _ _ j).symm

/-- `ckksExpDecryptResidues` agrees with centered integer decryption of `CKKS.ckksExp` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top`. -/
theorem ckksExpDecryptResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + r + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksExpDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
        (round (P.Δ (ℓ + r + 1) * ((1 : ℝ) / 2 ^ r))) (List.ofFn s_key.coeffs)
        (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksExp P rlk r ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · have hk := keys_q1 (top := top) P rlk hq
    have hl := encrypt_ct_len (2 ^ m) ((leveledKeysResidues P rlk top).qs.getD (ℓ + r + 1) 0)
      ((List.ofFn s_key.coeffs).map fun c =>
        (c % (((leveledKeysResidues P rlk top).qs.getD (ℓ + r + 1) 0) : ℤ)).toNat)
      (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)
    dsimp only [ckksExpDecryptResidues]
    rw [ckksExpResidues_q1 _ r ℓ _ _ _ hl.1 hl.2 hk.1 hk.2,
      decryptInt_of_zero_ct, centerLift_zero_of_q1 P hq]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + r + 1)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksExpDecryptResidues]
    rw [leveledKeys_qs_getD P rlk htop', leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksExpResidues_eq P rlk htop, ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksInvDecryptResidues` agrees with centered integer decryption of `CKKS.ckksInv` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem ckksInvDecryptResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksInvDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksInv P rlk r ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · have hk := keys_q1 (top := top) P rlk hq
    dsimp only [ckksInvDecryptResidues]
    rw [ckksInvResidues_q1 _ r ℓ _ _ hk.1 hk.2, decryptInt_of_zero_ct, centerLift_zero_of_q1 P hq]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + r)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksInvDecryptResidues]
    rw [leveledKeys_qs_getD P rlk htop', leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksInvResidues_eq P rlk htop, ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksDivDecryptResidues` agrees with centered integer decryption of `CKKS.ckksDiv` for all
`m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top`. -/
theorem ckksDivDecryptResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a_a : Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (a_b : Negacyclic (ZMod (P.q (ℓ + 1 + r))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    ckksDivDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
        (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
        (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
        (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs) =
      List.ofFn (centerLiftPoly ((ckksDiv P rlk r ℓ (encrypt (castPoly s_key) a_a msg_a e_a)
        (encrypt (castPoly s_key) a_b msg_b e_b)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · dsimp only [ckksDivDecryptResidues, ckksDivResidues]
    rw [(mulRescale_len_q1 _ _ _ _ _ _ _ _).2 (keys_q1 (top := top) P rlk hq).1,
      decryptInt_of_zero_ct, centerLift_zero_of_q1 P hq]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q (ℓ + 1 + r)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksDivDecryptResidues]
    rw [leveledKeys_qs_getD P rlk (by omega : ℓ + 1 ≤ top),
      leveledKeys_qs_getD P rlk htop', leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksDivResidues_eq P rlk htop, ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksSqrtDecryptResidues` agrees with centered integer decryption of `CKKS.ckksSqrt` for all
`m, r, ℓ, top : ℕ` with `(r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top`. -/
theorem ckksSqrtDecryptResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksSqrt P rlk r ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · rw [centerLift_zero_of_q1 P hq]
    dsimp only [ckksSqrtDecryptResidues]
    rw [ckksWilkesConsts_length]
    cases r with
    | zero =>
      rw [leveledKeys_qs_getD P rlk (by simpa using htop (Or.inl rfl)), hq]
      simp [ckksDecryptIntResidues, subResidues, padResidues, negacyclicMulResidues,
        valMinAbsResidue]
    | succ s =>
      dsimp only [ckksSqrtResidues, ckksWilkesConsts]
      rw [ckksWilkesLoopResidues_q1 _ ℓ _ _ _ _ (List.cons_ne_nil _ _)
          (keys_q1 (top := top) P rlk hq).1, decryptInt_of_zero_ct]
  · have htop' := htop (Or.inr hq)
    have : NeZero (P.q (ℓ + 2 * r)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksSqrtDecryptResidues]
    rw [ckksWilkesConsts_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksSqrtResidues_eq P rlk (fun _ _ => htop'),
      ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- `ckksInvSqrtDecryptResidues` agrees with centered integer decryption of `CKKS.ckksInvSqrt` for
all `m, r, ℓ, top : ℕ` with `P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top`. -/
theorem ckksInvSqrtDecryptResidues_eq {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    ckksInvSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
        (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn e.coeffs) =
      List.ofFn (centerLiftPoly ((ckksInvSqrt P rlk r ℓ
        (encrypt (castPoly s_key) a msg e)).phase (castPoly (q := P.q ℓ) s_key))).coeffs := by
  by_cases hq : P.q ℓ = 1
  · have hk := keys_q1 (top := top) P rlk hq
    rw [centerLift_zero_of_q1 P hq]
    dsimp only [ckksInvSqrtDecryptResidues]
    cases r with
    | zero =>
      dsimp only [ckksInvSqrtResidues, ckksWilkesConsts]
      rw [scalar_q1 _ _ _ hk.1 hk.2, decryptInt_of_zero_ct]
    | succ s =>
      dsimp only [ckksInvSqrtResidues, ckksWilkesConsts]
      rw [ckksWilkesLoopResidues_q1 _ ℓ _ _ _ _ (List.cons_ne_nil _ _) hk.1, decryptInt_of_zero_ct]
  · have htop' := htop hq
    have : NeZero (P.q (ℓ + 2 * r)) := ⟨(P.q_pos _).ne'⟩
    have : NeZero (P.q ℓ) := ⟨(P.q_pos _).ne'⟩
    dsimp only [ckksInvSqrtDecryptResidues]
    rw [ckksWilkesConsts_length, leveledKeys_qs_getD P rlk htop',
      leveledKeys_qs_getD P rlk (by omega : ℓ ≤ top),
      intResidues_castPoly (fun _ => P.q_pos _), intResidues_castPoly (fun _ => P.q_pos _),
      ckksEncryptResidues_eq (fun _ => (P.q_pos _).ne'),
      ckksInvSqrtResidues_eq P rlk htop, ckksDecryptIntResidues_eq (fun _ => (P.q_pos _).ne')]

/-- Decoding `ckksExpDecryptResidues` agrees with `CKKS.decrypt` on `ckksExp` for all
`m, r, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top`. -/
theorem decode_ckksExpDecryptResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + r + 1 ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + r + 1))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksExpDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (round (P.Δ (ℓ + r + 1) * ((1 : ℝ) / 2 ^ r))) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksExp P rlk r ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift P s_key _ _
      (ckksExpDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding `ckksInvDecryptResidues` agrees with `CKKS.decrypt` on `ckksInv` for all
`m, r, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top`. -/
theorem decode_ckksInvDecryptResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksInvDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksInv P rlk r ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift P s_key _ _
      (ckksInvDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding `ckksDivDecryptResidues` agrees with `CKKS.decrypt` on `ckksDiv` for all
`m, r, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top`. -/
theorem decode_ckksDivDecryptResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 1 + r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a_a : Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (a_b : Negacyclic (ZMod (P.q (ℓ + 1 + r))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksDivDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksDiv P rlk r ℓ (encrypt (castPoly s_key) a_a msg_a e_a)
          (encrypt (castPoly s_key) a_b msg_b e_b)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift P s_key _ _
      (ckksDivDecryptResidues_eq P rlk (htop hm) s_key a_a a_b msg_a e_a msg_b e_b)

/-- Decoding `ckksSqrtDecryptResidues` agrees with `CKKS.decrypt` on `ckksSqrt` for all
`m, r, ℓ, top : ℕ` with `m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top`. -/
theorem decode_ckksSqrtDecryptResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → (r = 0 ∨ P.q ℓ ≠ 1) → ℓ + 2 * r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksSqrt P rlk r ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift P s_key _ _
      (ckksSqrtDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- Decoding `ckksInvSqrtDecryptResidues` agrees with `CKKS.decrypt` on `ckksInvSqrt` for all
`m, r, ℓ, top : ℕ` with `m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top`. -/
theorem decode_ckksInvSqrtDecryptResidues_eq_decrypt {m r ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (htop : m ≠ 0 → P.q ℓ ≠ 1 → ℓ + 2 * r ≤ top)
    (s_key : Negacyclic ℤ (2 ^ m)) (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m))
    (msg e : Negacyclic ℤ (2 ^ m)) :
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksInvSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (ckksWilkesConsts P r ℓ) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) =
      decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
        (ckksInvSqrt P rlk r ℓ (encrypt (castPoly s_key) a msg e)) := by
  by_cases hm : m = 0
  · subst hm
    exact funext fun j => Fin.elim0 (by simpa using j)
  · exact decode_eq_of_centerLift P s_key _ _
      (ckksInvSqrtDecryptResidues_eq P rlk (htop hm) s_key a msg e)

/-- End-to-end decoding error bound chaining `ckksExpDecryptResidues` to
`CKKS.decrypt_ckksExp_error_le`. -/
theorem decode_ckksExpDecryptResidues_error_le {m r ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hs : r = 0 → ∀ i, |s_key.coeffs i| ≤ P.secretBound)
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (htop : ℓ + r + 1 ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + r + 1))) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {B E : ℝ} (hx : ∀ j, |x j| ≤ B)
    (hE : ∀ j, ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j -
      (P.Δ (ℓ + r + 1) : ℂ) * (x j : ℂ)‖ ≤ E)
    (hnowrap : P.Δ ℓ * Real.exp B + ckksExpErr P r ℓ B E < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hlow : -(2 ^ r : ℝ) ≤ x j) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksExpDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (round (P.Δ (ℓ + r + 1) * ((1 : ℝ) / 2 ^ r))) (List.ofFn s_key.coeffs)
          (polyResidues a.coeffs) (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      (Real.exp (x j) : ℂ)‖ ≤
      ckksExpErr P r ℓ B E / P.Δ ℓ + x j ^ 2 / 2 ^ r * Real.exp (x j) := by
  rw [decode_ckksExpDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a msg e]
  exact decrypt_ckksExp_error_le P s_key rlk r ℓ hs hrlk (encrypt (castPoly s_key) a msg e)
    (msg + e) x (by rw [phase_encrypt, map_add]) hx hE hnowrap j hlow

private theorem one_le_mulRescaleErr {m ℓ : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    {M₁ M₂ E₁ E₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    1 ≤ mulRescaleErr P ℓ M₁ M₂ E₁ E₂ := by
  have hd : (2 : ℝ) ≤ (2 ^ m : ℕ) := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hm : 2 ≤ 2 ^ m)
  have hs : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (P.secretBound : ℝ) := by positivity
  have hr : 1 ≤ rescaleNoise P := by
    unfold rescaleNoise rescaleNoiseOfBound
    nlinarith
  have hq : 0 ≤ (P.q ℓ : ℝ) / (P.q (ℓ + 1) : ℝ) := by positivity
  have hΔ : 0 ≤ P.Δ (ℓ + 1) := (P.Δ_pos _).le
  have h1 : 0 ≤ P.Δ (ℓ + 1) * M₁ * E₂ + P.Δ (ℓ + 1) * M₂ * E₁ + E₁ * E₂ +
      ((2 ^ m : ℕ) : ℝ) * (P.ksLen (ℓ + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
        ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ) := by positivity
  unfold mulRescaleErr
  nlinarith

private theorem one_le_ckksInvLoopErr {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m) :
    ∀ s ℓ {M_acc M_y E_acc E_y : ℝ}, 0 ≤ M_acc → 0 ≤ M_y → 0 ≤ E_acc → 0 ≤ E_y →
      1 ≤ ckksInvLoopErr P s ℓ M_acc M_y E_acc E_y
  | 0, _, _, _, _, _, hMa, hMy, hEa, hEy =>
      one_le_mulRescaleErr hm P hMa (by linarith) hEa (by linarith)
  | s + 1, ℓ, _, _, _, _, hMa, hMy, hEa, hEy =>
      one_le_ckksInvLoopErr hm P s ℓ (by positivity) (by positivity)
        (le_trans zero_le_one (one_le_mulRescaleErr hm P hMa (by linarith) hEa (by linarith)))
        (le_trans zero_le_one (one_le_mulRescaleErr hm P hMy hMy hEy hEy))

private theorem one_le_ckksWilkesLoopErr {m : ℕ} (hm : 1 ≤ m) (P : LeveledParams m) :
    ∀ s ℓ {M_a M_b E_a E_b : ℝ}, 0 ≤ M_a → 0 ≤ M_b → 0 ≤ E_a → 0 ≤ E_b →
      1 ≤ ckksWilkesLoopErr P s ℓ M_a M_b E_a E_b := by
  have hn : 0 ≤ rescaleNoise P := by
    unfold rescaleNoise rescaleNoiseOfBound
    positivity
  have hdrop (k : ℕ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) : 0 ≤ dropErr P k M E := by
    have hΔ := (P.Δ_pos (k + 1)).le
    have h1 : 0 ≤ P.Δ (k + 1) * M / 2 := by positivity
    have h2 : 0 ≤ (P.Δ (k + 1) + 1 / 2) * E := by positivity
    exact add_nonneg (mul_nonneg (by positivity) (by linarith)) hn
  have hlin (k : ℕ) (c : Fin 1 → ℝ) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) :
      0 ≤ linCombErr P k c M E := by
    have hΔ := (P.Δ_pos (k + 1)).le
    have hs : 0 ≤ ∑ i : Fin 1, ((P.Δ (k + 1) * |c i| + 1 / 2) * E + P.Δ (k + 1) * M / 2) :=
      Finset.sum_nonneg fun i _ => by
        have h1 : 0 ≤ (P.Δ (k + 1) * |c i| + 1 / 2) * E := by positivity
        have h2 : 0 ≤ P.Δ (k + 1) * M / 2 := by positivity
        linarith
    exact add_nonneg (mul_nonneg (by positivity) hs) hn
  intro s
  induction s with
  | zero =>
    intro ℓ _ _ _ _ hMa hMb hEa hEb
    exact one_le_mulRescaleErr hm P hMa (by linarith) (hdrop _ hMa hEa)
      (by linarith [hlin (ℓ + 1) ![-(1 / 2 : ℝ)] hMb hEb])
  | succ s ih =>
    intro ℓ _ _ _ _ hMa hMb hEa hEb
    set mid := ℓ + 2 * (s + 1) + 1
    have hEf := hlin mid ![-(1 / 2 : ℝ)] hMb hEb
    have hEb3 := hlin mid ![(1 / 4 : ℝ)] hMb hEb
    have hEb2 := le_trans zero_le_one (one_le_mulRescaleErr (ℓ := mid) hm P hMb hMb hEb hEb)
    exact ih ℓ (by positivity) (by positivity)
      (le_trans zero_le_one (one_le_mulRescaleErr hm P hMa (by linarith)
        (hdrop mid hMa hEa) (by linarith)))
      (le_trans zero_le_one (one_le_mulRescaleErr hm P (by positivity) (by linarith)
        hEb2 (by linarith)))

private theorem keys_qs_getD_zero_of_not_le {m ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (hlt : ¬ ℓ ≤ top) :
    (leveledKeysResidues P rlk top).qs.getD ℓ 0 = 0 := by
  have hlen : (leveledKeysResidues P rlk top).qs.length ≤ ℓ := by
    simp only [leveledKeysResidues, List.length_ofFn]
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]

private theorem padResidues_zero_of_len {d : ℕ} {xs : List ℕ} (h : xs.length = d) :
    padResidues d 0 xs = xs :=
  List.ext_getElem (by simp [padResidues, h]) fun i hi _ => by
    have hix : i < xs.length := by simpa [padResidues, h] using hi
    simp [padResidues, List.getD_eq_getElem?_getD, hix]

private theorem subResidues_self_valMinAbs (xs : List ℕ) :
    (subResidues 0 xs xs).map (valMinAbsResidue 0) = List.replicate xs.length 0 :=
  List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues, valMinAbsResidue]

private theorem decode_scalar_q0_eq_zero {m ℓ top : ℕ} (P : LeveledParams m)
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j)) (s_key : Negacyclic ℤ (2 ^ m))
    (hlt : ¬ ℓ ≤ top) (hΔ : P.Δ ℓ < 1 / 2) :
    let K := leveledKeysResidues P rlk top
    decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
      (ckksDecryptIntResidues (2 ^ m) (K.qs.getD ℓ 0)
        ((List.ofFn s_key.coeffs).map fun c => (c % (K.qs.getD ℓ 0 : ℤ)).toNat)
        (ckksScalarResidues (2 ^ m) (K.qs.getD ℓ 0) (K.deltas.getD ℓ 0))).getD i.val 0) =
    decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s_key)
      (⟨0, (round (P.Δ ℓ) : ZMod (P.q ℓ)) • 1⟩ : Ciphertext (2 ^ m) (P.q ℓ)) := by
  have hq0 := keys_qs_getD_zero_of_not_le P rlk hlt
  have hlend : (leveledKeysResidues P rlk top).deltas.length ≤ ℓ := by
    simp only [leveledKeysResidues, List.length_ofFn]
    omega
  have hd0 : (leveledKeysResidues P rlk top).deltas.getD ℓ 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlend, Option.getD_none]
  have hround : round (P.Δ ℓ) = 0 :=
    round_eq_zero_iff.mpr ⟨by linarith [P.Δ_pos ℓ], hΔ⟩
  refine decode_eq_of_centerLift P s_key _ _ ?_
  simp only [hq0, hd0, scalar_q1 (2 ^ m) 0 0 (by omega) (fun _ => rfl), hround, Int.cast_zero,
    zero_smul, Nat.cast_zero, Int.emod_zero, Ciphertext.phase, centerLiftPoly,
    Negacyclic.coeffs_ofCoeffs, decryptInt_of_zero_ct]
  simp

private theorem decode_eq_of_low_q_cases {m ℓ top : ℕ} (P : LeveledParams m) (r : ℕ) {A B : ℝ}
    {lhs rhs : Fin (2 ^ m / 2) → ℂ} (hA : r ≠ 0 → 0 ≤ A) (hB : ∀ s, r = s + 1 → 1 ≤ B)
    (hnowrap : P.Δ ℓ * A + B < (P.q ℓ : ℝ) / 2)
    (heq : (2 < P.q ℓ ∨ (r = 0 ∧ ℓ ≤ top)) → lhs = rhs)
    (hq0 : r = 0 → ¬ ℓ ≤ top → P.Δ ℓ * A + B < 1 → lhs = rhs) :
    lhs = rhs := by
  by_cases hq2 : 2 < P.q ℓ
  · exact heq (Or.inl hq2)
  · have hqle : P.q ℓ ≤ 2 := Nat.le_of_not_lt hq2
    cases r with
    | zero =>
      by_cases hlt : ℓ ≤ top
      · exact heq (Or.inr ⟨rfl, hlt⟩)
      · exact hq0 rfl hlt (by cast_linarith)
    | succ s =>
      have h1 := hB s rfl
      have h2 := mul_nonneg (P.Δ_pos ℓ).le (hA s.succ_ne_zero)
      cast_linarith

/-- End-to-end decoding error bound chaining `ckksInvDecryptResidues` to
`CKKS.decrypt_ckksInv_error_le`. -/
theorem decode_ckksInvDecryptResidues_error_le {m r ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (htop : 2 < P.q ℓ → ℓ + r ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + r))) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (z : Fin (2 ^ m / 2) → ℂ) {M_y E_in : ℝ}
    (hM_y : r ≠ 0 → ∀ j', ‖1 - z j'‖ ≤ M_y)
    (hE_in : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j' -
      (P.Δ (ℓ + r) : ℂ) * z j'‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) + ckksInvErr P M_y r ℓ E_in <
      (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hz : z j ≠ 0) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksInvDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j - (z j)⁻¹‖ ≤
      ckksInvErr P M_y r ℓ E_in / P.Δ ℓ + ‖1 - z j‖ ^ (2 ^ r) / ‖z j‖ := by
  have heq := decode_eq_of_low_q_cases (top := top) P r
    (fun hr => Finset.prod_nonneg fun _ _ =>
      add_nonneg zero_le_one (pow_nonneg ((norm_nonneg _).trans (hM_y hr j)) _))
    (fun s hs => by
      subst hs
      exact one_le_ckksInvLoopErr (one_le_of_fin_half j) P s ℓ (M_acc := 1) (M_y := M_y)
        (E_acc := 1 / 2) (E_y := 1 / 2 + E_in) zero_le_one
        ((norm_nonneg _).trans (hM_y s.succ_ne_zero j)) (by norm_num)
        (by linarith [(norm_nonneg _).trans (hE_in s.succ_ne_zero j)]))
    hnowrap
    (fun h => decode_ckksInvDecryptResidues_eq_decrypt P rlk
      (fun hr _ => h.elim htop (fun ⟨h0, hlt⟩ => by simpa only [h0, add_zero] using hlt))
      s_key a msg e)
    (fun hr hlt h1 => by
      subst hr
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, ckksInvErr] at h1
      simpa only [ckksInvDecryptResidues, add_zero, ckksInvResidues, ↓reduceIte, ckksInv] using
        decode_scalar_q0_eq_zero P rlk s_key hlt (by linarith))
  rw [heq]
  exact decrypt_ckksInv_error_le P hrlk (encrypt (castPoly s_key) a msg e) (msg + e) z hM_y
    (fun _ => by rw [phase_encrypt, map_add]) hE_in hnowrap j hz

/-- End-to-end decoding error bound chaining `ckksDivDecryptResidues` to
`CKKS.decrypt_ckksDiv_error_le`. -/
theorem decode_ckksDivDecryptResidues_error_le {m r ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : P.ValidRelinKeys s_key rlk) (htop : ℓ + 1 + r ≤ top)
    (a_a : Negacyclic (ZMod (P.q (ℓ + 1))) (2 ^ m))
    (a_b : Negacyclic (ZMod (P.q (ℓ + 1 + r))) (2 ^ m))
    (msg_a e_a msg_b e_b : Negacyclic ℤ (2 ^ m))
    (a b : Fin (2 ^ m / 2) → ℂ) {M_a M_y E_a E_b : ℝ}
    (hM_a : ∀ j', ‖a j'‖ ≤ M_a) (hM_y : r ≠ 0 → ∀ j', ‖1 - b j'‖ ≤ M_y)
    (hE_a : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (msg_a + e_a) j' -
      (P.Δ (ℓ + 1) : ℂ) * a j'‖ ≤ E_a)
    (hE_b : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (msg_b + e_b) j' -
      (P.Δ (ℓ + 1 + r) : ℂ) * b j'‖ ≤ E_b)
    (hnowrap : P.Δ ℓ * (M_a * ∏ i : Fin r, (1 + M_y ^ (2 ^ i.val))) +
      ckksDivErr P M_a M_y r ℓ E_a E_b < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hb : b j ≠ 0) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksDivDecryptResidues (2 ^ m) r ℓ (leveledKeysResidues P rlk top)
          (List.ofFn s_key.coeffs) (polyResidues a_a.coeffs) (polyResidues a_b.coeffs)
          (List.ofFn msg_a.coeffs) (List.ofFn e_a.coeffs)
          (List.ofFn msg_b.coeffs) (List.ofFn e_b.coeffs)).getD i.val 0) j - a j / b j‖ ≤
      ckksDivErr P M_a M_y r ℓ E_a E_b / P.Δ ℓ + ‖a j‖ * (‖1 - b j‖ ^ (2 ^ r) / ‖b j‖) := by
  rw [decode_ckksDivDecryptResidues_eq_decrypt P rlk (fun _ _ => htop) s_key a_a a_b
    msg_a e_a msg_b e_b]
  exact decrypt_ckksDiv_error_le P hrlk (encrypt (castPoly s_key) a_a msg_a e_a)
    (encrypt (castPoly s_key) a_b msg_b e_b) (msg_a + e_a) (msg_b + e_b) a b hM_a hM_y
    (by rw [phase_encrypt, map_add]) (fun _ => by rw [phase_encrypt, map_add])
    hE_a hE_b hnowrap j hb

/-- End-to-end decoding error bound chaining `ckksSqrtDecryptResidues` to
`CKKS.decrypt_ckksSqrt_error_le`. -/
theorem decode_ckksSqrtDecryptResidues_error_le {m r ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (htop : 2 < P.q ℓ → ℓ + 2 * r ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {M_b E_in : ℝ}
    (hM_b : ∀ j', |x j' - 1| ≤ M_b) (hM_le : M_b ≤ 1)
    (hE : ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j' -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (1 + M_b) + ckksSqrtErr P M_b r ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top) (ckksWilkesConsts P r ℓ)
          (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      (Real.sqrt (x j) : ℂ)‖ ≤
      ckksSqrtErr P M_b r ℓ E_in / P.Δ ℓ + Real.sqrt (x j) * |x j - 1| ^ (2 ^ r) := by
  have ⟨hMb0, hE0⟩ : 0 ≤ M_b ∧ 0 ≤ E_in :=
    ⟨(abs_nonneg _).trans (hM_b j), (norm_nonneg _).trans (hE j)⟩
  have heq := decode_eq_of_low_q_cases (top := top) P r (fun _ => by linarith)
    (fun s hs => hs ▸ one_le_ckksWilkesLoopErr (one_le_of_fin_half j) P s ℓ (M_a := 1 + M_b)
      (M_b := M_b) (E_a := E_in) (E_b := E_in + 1 / 2) (by linarith) hMb0 hE0 (by linarith))
    hnowrap
    (fun h => decode_ckksSqrtDecryptResidues_eq_decrypt P rlk
      (fun hr _ => h.elim htop (fun ⟨h0, hlt⟩ => by
        simpa only [h0, mul_zero, add_zero] using hlt)) s_key a msg e)
    (fun hr hlt h1 => by
      subst hr
      simp only [ckksSqrtErr] at h1
      have hme0 : msg + e = 0 := by
        ext k
        have hk := abs_coeffs_int_le_of_approx (one_le_of_fin_half j) (P.Δ_pos ℓ).le (msg + e)
          (fun j' => (x j' : ℂ)) (M := 1 + M_b) (E := E_in) (fun j' => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith [abs_sub_abs_le_abs_sub (x j') 1, abs_one (α := ℝ), hM_b j'])
          (by simpa only [mul_zero, add_zero] using hE) k
        exact Int.abs_lt_one_iff.mp (by exact_mod_cast (hk.trans_lt h1 :
          |(((msg + e).coeffs k : ℤ) : ℝ)| < 1) : |(msg + e).coeffs k| < 1)
      set P0 := negacyclicMulResidues (2 ^ m) 0 (padResidues (2 ^ m) 0 (polyResidues a.coeffs))
        (padResidues (2 ^ m) 0 ((List.ofFn s_key.coeffs).map fun c => (c % (0 : ℤ)).toNat))
      have hlenP : P0.length = 2 ^ m := by simp [P0, negacyclicMulResidues]
      have hbody : ((List.range (2 ^ m)).map fun i => (((P0.getD i 0 : ℤ) +
          (List.ofFn msg.coeffs).getD i 0 + (List.ofFn e.coeffs).getD i 0) % (0 : ℤ)).toNat)
          = P0 := List.ext_getElem (by simp [hlenP]) fun i hi hiP => by
        have hlt' : i < 2 ^ m := by simpa using hi
        have hc : msg.coeffs ⟨i, hlt'⟩ + e.coeffs ⟨i, hlt'⟩ = 0 := by
          simpa using congrArg (fun p : Negacyclic ℤ (2 ^ m) => p.coeffs ⟨i, hlt'⟩) hme0
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem, hlt', hiP, List.length_ofFn, Option.getD_some,
          List.getElem_ofFn, Int.emod_zero]
        omega
      refine decode_eq_of_centerLift P s_key _ _ ?_
      simp only [show ckksWilkesConsts P 0 ℓ = [] from rfl, ckksSqrtDecryptResidues,
        List.length_nil, mul_zero, add_zero, keys_qs_getD_zero_of_not_le P rlk hlt,
        ckksSqrtResidues, ckksDecryptIntResidues, ckksEncryptResidues, Nat.cast_zero,
        padResidues_zero_of_len (d := 2 ^ m) (xs := padResidues (2 ^ m) 0 _)
          (by simp [padResidues]), ckksSqrt, centerLiftPoly]
      rw [hbody, padResidues_zero_of_len hlenP, subResidues_self_valMinAbs, hlenP]
      change _ = List.ofFn fun i => (((encrypt (castPoly (q := P.q ℓ) s_key) a msg e).phase
        (castPoly (q := P.q ℓ) s_key)).coeffs i).valMinAbs
      rw [phase_encrypt, hme0, map_zero]
      simp)
  rw [heq]
  exact decrypt_ckksSqrt_error_le P hrlk (encrypt (castPoly s_key) a msg e) (msg + e) x
    hM_b hM_le (by rw [phase_encrypt, map_add]) hE hnowrap j

/-- End-to-end decoding error bound chaining `ckksInvSqrtDecryptResidues` to
`CKKS.decrypt_ckksInvSqrt_error_le`. -/
theorem decode_ckksInvSqrtDecryptResidues_error_le {m r ℓ top : ℕ} (P : LeveledParams m)
    (s_key : Negacyclic ℤ (2 ^ m))
    (rlk : (j : ℕ) → KeySwitchKey (2 ^ m) (P.q j) (P.ksLen j))
    (hrlk : r ≠ 0 → P.ValidRelinKeys s_key rlk) (htop : 2 < P.q ℓ → ℓ + 2 * r ≤ top)
    (a : Negacyclic (ZMod (P.q (ℓ + 2 * r))) (2 ^ m)) (msg e : Negacyclic ℤ (2 ^ m))
    (x : Fin (2 ^ m / 2) → ℝ) {c_lo M_b E_in : ℝ}
    (hc_lo : r ≠ 0 → 0 < c_lo) (hx_lo : r ≠ 0 → ∀ j', c_lo ≤ x j')
    (hM_b : r ≠ 0 → ∀ j', |x j' - 1| ≤ M_b) (hM_le : r ≠ 0 → M_b ≤ 1)
    (hE : r ≠ 0 → ∀ j', ‖embedInt (pow_ne_zero m two_ne_zero) (msg + e) j' -
      (P.Δ (ℓ + 2 * r) : ℂ) * (x j' : ℂ)‖ ≤ E_in)
    (hnowrap : P.Δ ℓ * (if r = 0 then 1 else (Real.sqrt c_lo)⁻¹) +
      ckksInvSqrtErr P M_b r ℓ E_in < (P.q ℓ : ℝ) / 2)
    (j : Fin (2 ^ m / 2)) (hx0 : r = 0 → 0 < x j) :
    ‖decode (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (Negacyclic.ofCoeffs fun i =>
        (ckksInvSqrtDecryptResidues (2 ^ m) ℓ (leveledKeysResidues P rlk top)
          (ckksWilkesConsts P r ℓ) (List.ofFn s_key.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn e.coeffs)).getD i.val 0) j -
      ((Real.sqrt (x j))⁻¹ : ℂ)‖ ≤
      ckksInvSqrtErr P M_b r ℓ E_in / P.Δ ℓ + (Real.sqrt (x j))⁻¹ * |x j - 1| ^ (2 ^ r) := by
  have heq := decode_eq_of_low_q_cases (top := top) P r
    (fun hr => by
      simp only [hr, ↓reduceIte]
      exact inv_nonneg.mpr (Real.sqrt_nonneg c_lo))
    (fun s hs => by
      subst hs
      exact one_le_ckksWilkesLoopErr (one_le_of_fin_half j) P s ℓ (M_a := 1) (M_b := M_b)
        (E_a := 1 / 2) (E_b := E_in + 1 / 2) zero_le_one
        ((abs_nonneg _).trans (hM_b s.succ_ne_zero j)) (by norm_num)
        (by linarith [(norm_nonneg _).trans (hE s.succ_ne_zero j)]))
    hnowrap
    (fun h => decode_ckksInvSqrtDecryptResidues_eq_decrypt P rlk
      (fun hr _ => h.elim htop (fun ⟨h0, hlt⟩ => by
        simpa only [h0, mul_zero, add_zero] using hlt)) s_key a msg e)
    (fun hr hlt h1 => by
      subst hr
      simp only [↓reduceIte, mul_one, ckksInvSqrtErr] at h1
      simpa only [ckksInvSqrtDecryptResidues, ckksWilkesConsts, List.length_nil, mul_zero,
        add_zero, ckksInvSqrtResidues, ckksInvSqrt, ckksScalar, mul_one] using
        decode_scalar_q0_eq_zero P rlk s_key hlt (by linarith))
  rw [heq]
  exact decrypt_ckksInvSqrt_error_le P hrlk (encrypt (castPoly s_key) a msg e) (msg + e) x
    hc_lo hx_lo hM_b hM_le (fun _ => by rw [phase_encrypt, map_add]) hE hnowrap j hx0

end Cslib.Crypto.RLWE.CKKS
