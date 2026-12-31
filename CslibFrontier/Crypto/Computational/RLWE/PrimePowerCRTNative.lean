/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.PrimePowerCRT
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Linear
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Prime-Power Negacyclic CRT, Hensel Lifting, and C2S/S2C Diagonal Generation

Full-input polynomial-time native `List ℕ` / `List ℤ` realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the composite
prime-power negacyclic CRT layer in `CslibFrontier/Crypto/Computational/RLWE/PrimePowerCRT.lean`
and the centered Halevi–Shoup `CoeffToSlot` / `SlotToCoeff` BSGS diagonal tables used by
`CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean` and
`CslibFrontier/Crypto/Computational/RLWE/BGV/PackedBootstrap.lean` (background:
[ChenHan2018], [GentryHaleviSmart2012], [HaleviShoup2014], [HaleviShoup2018],
[SmartVercauteren2014]):

1. **All-binary Hensel / Teichmüller root lifting and `2 ^ m` inversion**
   (`henselLiftRootResidue`, `twoPowInvModResidue`): unlike prime-modulus Fermat inversion
   (`powMod q d (q - 2)` in `CslibFrontier/Crypto/Computational/RLWE/SearchToDecision/Native.lean`
   and `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Native.lean`), composite prime powers
   `ZMod (p ^ k)` (`k ≥ 2`) lift roots via `min (k - 1) T.size` iterations of `powMod T x p` and
   invert `d` via `BinaryGcd.modInv (d % T) T`, both in uniform polynomial time with ALL inputs in
   binary (`encNat`). Composite-modulus NTT/INTT using `BinaryGcd.modInv` already exists in
   `CslibFrontier/Crypto/Computational/RLWE/NTT/Native.lean` (`negacyclicNTTResidues_polyResidues`
   and `negacyclicINTTResidues_eq_negacyclicInvEval`); this module does not build on those
   transforms because this module takes unary ring degree `d` (not `m`), provides an
   explicit-`dInv` unconditional `negacyclicInvEvalRing` counterpart (INTT requires `hζ` and
   `hcopN`), and adds Hensel lifting, Vandermonde matrices, and Halevi–Shoup diagonal tables.
2. **Ring-level inverse evaluation, shared slot evaluation, and prime-power CRT**
   (`negacyclicInvEvalRingResidues`, `primePowerEvalSlotResidue`, `primePowerCRTEvalResidues`,
   `primePowerCRTInvEvalResidues`): realizes `negacyclicInvEvalRing` over any positive modulus `T`
   (composite or prime) using `-powMod T ζ (d - 1) mod T` and explicit `dInv`, and composes it
   with `henselLiftRootResidue`, `twoPowInvModResidue`, and the shared linear slot evaluator
   `primePowerEvalSlotResidue` (unlike unexposed `SearchToDecision.crtEvalSlot`, which takes
   unary `j`, indexes via `List.getD`, and proves only prime-modulus `natCast_crtEvalSlot`) to
   realize `primePowerCRTEquiv` and its inverse. These same two functions directly realize
   `primePowerSlotToCoeff` and `primePowerCoeffToSlot` (no duplicate wrapper definitions).
3. **Prime-power `2 × (2 ^ m / 2)` SIMD slot batching** (`primePowerBatchDecodeResidues`,
   `primePowerBatchEncodeResidues`): reuses `primePowerEvalSlotResidue`,
   `SlotBatching.slotIndexNat`, `SlotBatching.slotMatrixResidues`, and
   `SlotBatching.encSlotMatrixResidues` over any positive modulus `T`
   (`SlotBatching.slotDecodeResidues` calls unexposed prime-only `crtEvalSlot`, and
   `SlotBatching.slotEncodeResidues` calls prime-only Fermat `negacyclicInvEvalResidues`), with
   exact two-sided round-trip identities.
4. **Vandermonde matrices and Halevi–Shoup C2S/S2C BSGS diagonal tables**
   (`negacyclicEvalMatResidues`, `negacyclicInvEvalMatResidues`, `primePowerDiagPolyResidues`,
   `primePowerDiagTablesResidues`, `primePowerC2SDiagsResidues`, `primePowerS2CDiagsResidues`):
   generates the exact centered `(dSame, dCross)` tables
   (`List (List (List ℤ)) × List (List (List ℤ))`, encoded with `encDiagTablePair` to plug
   directly into `BSGS.bsgsDiagResidues` and `SlotBatching.fullLinearResidues`) matching
   `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith`.

## Scope

All moduli, exponents, roots, block counts, and diagonal indices (`p, k, T, ζ₀, n₁, n₂, i, j`) are
encoded in binary (`encNat`); `henselLiftRootResidue`, `twoPowInvModResidue`, and
`primePowerEvalSlotResidue` take NO unary parameters at all, and all remaining operations take
ONLY ring degree `d` in unary (`encUnary`).
`henselLiftRootResidue` clamps step count to `min (k - 1) T.size` (equal to `k - 1` whenever
`T = p ^ k` with `2 ≤ p` and `1 ≤ k`, since `2 ^ (k - 1) < p ^ k`), and
`primePowerC2SDiagsResidues` / `primePowerS2CDiagsResidues` clamp loop bounds to `min n₂ d` and
`min n₁ d` (matching `Fin n₂` and `Fin n₁` whenever `n₁ ≤ 2 ^ m` and `n₂ ≤ 2 ^ m`).

`henselLiftRootResidue_eq` and `twoPowInvModResidue_eq` guard `k ≠ 0 → 0 < p` (at `k = 0`,
`ZMod 1` collapses to `0`, and for `0 < T`, `BinaryGcd.modInv` matches `ZMod.inv` via
`Nat.xgcdAux` even for non-coprime moduli such as `p = 2`). `negacyclicInvEvalRingResidues_eq` and
`negacyclicInvEvalMatResidues_eq` hold for every `m : ℕ` and `0 < T` (no primality or root
hypothesis). `primePowerEvalSlotResidue_eq` and `negacyclicEvalMatResidues_eq` guard `m ≠ 0 →
0 < T` (at `m = 0, T = 0`, `powMod 0 _ 0 = 1 = (1 : ZMod 0).val`). `primePowerCRTEvalResidues_eq`
and `primePowerCRTInvEvalResidues_eq` hold for every `m, k : ℕ`, `Odd p`, and `ζ₀ ^ (2 ^ m) = -1`.
`primePowerBatchDecodeResidues_encode` gates `Odd p` and `ζ₀ ^ (2 ^ m) = -1` on `m ≠ 0 →
p ^ k ≠ 1 →`. `primePowerBatchEncodeResidues_decode` requires `1 ≤ m` and gates `Odd p` and
`ζ₀ ^ (2 ^ m) = -1` on `p ^ k ≠ 1 →`. `primePowerBatchDecodeResidues_eq`,
`primePowerBatchEncodeResidues_eq`, and `primePowerDiagPolyResidues_eq` require `1 ≤ m`, `Odd p`,
and `ζ₀ ^ (2 ^ m) = -1`. `primePowerDiagTablesResidues_eq`, `primePowerC2SDiagsResidues_eq`, and
`primePowerS2CDiagsResidues_eq` additionally guard `n₂ ≠ 0 → n₁ ≤ 2 ^ m` and `n₂ ≤ 2 ^ m`. No noise
bound or security reduction is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.henselLiftRootResidue`, `Cslib.Crypto.RLWE.twoPowInvModResidue`: all-binary
  Hensel / Teichmüller root lifting and `2 ^ m` modular inversion over `ZMod (p ^ k)`.
* `Cslib.Crypto.RLWE.negacyclicInvEvalRingResidues`,
  `Cslib.Crypto.RLWE.primePowerEvalSlotResidue`,
  `Cslib.Crypto.RLWE.primePowerCRTEvalResidues`,
  `Cslib.Crypto.RLWE.primePowerCRTInvEvalResidues`: native ring-level inverse evaluation, shared
  linear slot evaluation, and prime-power negacyclic CRT forward/inverse transforms (also realizing
  `primePowerSlotToCoeff` and `primePowerCoeffToSlot`).
* `Cslib.Crypto.RLWE.primePowerBatchDecodeResidues`,
  `Cslib.Crypto.RLWE.primePowerBatchEncodeResidues`: native `2 × (2 ^ m / 2)` SIMD slot decoding
  and encoding over `ZMod (p ^ k)` (reusing `SlotBatching.slotIndexNat` and
  `SlotBatching.slotMatrixResidues`).
* `Cslib.Crypto.RLWE.negacyclicEvalMatResidues`,
  `Cslib.Crypto.RLWE.negacyclicInvEvalMatResidues`: native Vandermonde evaluation and
  inverse-evaluation matrices over any modulus `T`.
* `Cslib.Crypto.RLWE.encDiagTablePair`: binary encoding for a `(dSame, dCross)` pair of BSGS
  integer-polynomial diagonal tables.
* `Cslib.Crypto.RLWE.primePowerDiagPolyResidues`,
  `Cslib.Crypto.RLWE.primePowerDiagTablesResidues`,
  `Cslib.Crypto.RLWE.primePowerC2SDiagsResidues`,
  `Cslib.Crypto.RLWE.primePowerS2CDiagsResidues`: native pre-rotated BSGS diagonal polynomials,
  generic matrix-to-table builder, and centered Halevi–Shoup `CoeffToSlot` / `SlotToCoeff` diagonal
  table generators.

## Main results

* `Cslib.Crypto.RLWE.henselLiftRootResidue_eq`, `Cslib.Crypto.RLWE.twoPowInvModResidue_eq`,
  `Cslib.Crypto.RLWE.negacyclicInvEvalRingResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerEvalSlotResidue_eq`,
  `Cslib.Crypto.RLWE.primePowerCRTEvalResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerCRTInvEvalResidues_eq`: exact semantic agreement for Hensel root
  lifting, `2 ^ m` inversion, ring-level inverse NTT, slot evaluation, and prime-power CRT.
* `Cslib.Crypto.RLWE.primePowerBatchDecodeResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerBatchEncodeResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerBatchDecodeResidues_encode`,
  `Cslib.Crypto.RLWE.primePowerBatchEncodeResidues_decode`: exact SIMD slot batching agreement and
  two-sided round-trip identities over `ZMod (p ^ k)`.
* `Cslib.Crypto.RLWE.negacyclicEvalMatResidues_eq`,
  `Cslib.Crypto.RLWE.negacyclicInvEvalMatResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerDiagPolyResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerDiagTablesResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerC2SDiagsResidues_eq`,
  `Cslib.Crypto.RLWE.primePowerS2CDiagsResidues_eq`: exact matrix, diagonal, and centered C2S/S2C
  BSGS table agreement matching `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith`.
* `Cslib.Crypto.RLWE.computableInPolyTime_henselLiftRootResidue`,
  `Cslib.Crypto.RLWE.computableInPolyTime_twoPowInvModResidue`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicInvEvalRingResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerEvalSlotResidue`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerCRTEvalResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerCRTInvEvalResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerBatchDecodeResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerBatchEncodeResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicEvalMatResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicInvEvalMatResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerDiagPolyResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerDiagTablesResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerC2SDiagsResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_primePowerS2CDiagsResidues`: unconditional uniform
  `@[fun_prop]` polynomial-time Turing machine certificates.

## References

Background references only.

* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], Advances in Cryptology – EUROCRYPT 2018, LNCS 10820, pp. 315–337,
  Springer, 2018.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237,
  pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], Advances in Cryptology – CRYPTO 2018, Part I, LNCS 10991, pp. 93–120,
  Springer, 2018.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.SlotBatching Turing.MultiTapeTM

attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod

/-! ### 1. Native Operations -/

/-- All-binary Hensel / Teichmüller root lift computing `ζ₀ ^ (p ^ (k - 1)) mod T` by iterating
`x ↦ powMod T x p` for `min (k - 1) T.size` steps (returning `0` at `T = 0`). -/
@[expose] def henselLiftRootResidue (p k T ζ₀ : ℕ) : ℕ :=
  if T = 0 then 0
  else
    let steps := min (k - 1) T.size
    (List.range steps).foldl (fun x _ => powMod T x p) ((ζ₀ % p) % T)

/-- All-binary modular inverse `BinaryGcd.modInv (d % T) T`, realizing `twoPowInvMod m p k` for
`d = 2 ^ m`, `T = p ^ k`, and odd `p` without primality assumptions. -/
@[expose] def twoPowInvModResidue (d T : ℕ) : ℕ :=
  BinaryGcd.modInv (d % T) T

/-- Native residue-list realization of `negacyclicInvEvalRing` modulo any positive integer `T`
(composite or prime) using explicit `dInv` and `-powMod T ζ (d - 1) mod T`, returning `[]` at
`T = 0`. -/
@[expose] def negacyclicInvEvalRingResidues (d T ζ dInv : ℕ) (y : List ℕ) : List ℕ :=
  if T = 0 then []
  else
    let negZInv := (T - powMod T ζ (d - 1)) % T
    let zSq := (ζ * ζ) % T
    let yz := y.zip (List.range d)
    (List.range d).map fun i =>
      let negI := if i = 0 then 0 else d - i
      let dftVal := (yz.map fun p => p.1 * powMod T zSq (p.2 * negI) % T).sum % T
      (dInv * powMod T negZInv i % T * dftVal) % T

/-- Linear residue-list slot evaluation at index `j` over `ZMod T`, scanning a zipped
coefficient-index list `az` (shared by `primePowerCRTEvalResidues` and
`primePowerBatchDecodeResidues`; unlike unexposed `SearchToDecision.crtEvalSlot`, which takes
unary `j`, indexes via `List.getD`, and proves only prime-modulus `natCast_crtEvalSlot`, this
evaluates linearly with binary `j` over any positive modulus `T`). -/
@[expose] def primePowerEvalSlotResidue (T ζ j : ℕ) (az : List (ℕ × ℕ)) : ℕ :=
  (az.map fun c => c.1 * powMod T ζ ((2 * j + 1) * c.2) % T).sum % T

/-- Native forward prime-power negacyclic CRT evaluation over `ZMod T`, reusing
`henselLiftRootResidue` and `primePowerEvalSlotResidue` (also realizes
`primePowerSlotToCoeff`). -/
@[expose] def primePowerCRTEvalResidues (d p k T ζ₀ : ℕ) (a : List ℕ) : List ℕ :=
  let ζ := henselLiftRootResidue p k T ζ₀
  let az := a.zip (List.range d)
  (List.range d).map fun j => primePowerEvalSlotResidue T ζ j az

/-- Native inverse prime-power negacyclic CRT evaluation over `ZMod T`, reusing
`henselLiftRootResidue`, `twoPowInvModResidue`, and `negacyclicInvEvalRingResidues` (also
realizes `primePowerCoeffToSlot`). -/
@[expose] def primePowerCRTInvEvalResidues (d p k T ζ₀ : ℕ) (y : List ℕ) : List ℕ :=
  negacyclicInvEvalRingResidues d T (henselLiftRootResidue p k T ζ₀) (twoPowInvModResidue d T) y

/-- Native `2 × (d / 2)` prime-power SIMD slot decoding over `ZMod T`, reusing
`henselLiftRootResidue`, `primePowerEvalSlotResidue`, and `SlotBatching.slotIndexNat`. -/
@[expose] def primePowerBatchDecodeResidues (d p k T ζ₀ : ℕ) (a : List ℕ) : List ℕ × List ℕ :=
  let ζ := henselLiftRootResidue p k T ζ₀
  let half := d / 2
  let az := a.zip (List.range d)
  let evalRow (row : ℕ) : List ℕ :=
    (List.range half).map fun col => primePowerEvalSlotResidue T ζ (slotIndexNat d row col) az
  (evalRow 0, evalRow 1)

/-- Native `2 × (d / 2)` prime-power SIMD slot encoding over `ZMod T`, mapping the two slot rows
via `SlotBatching.slotIndexNat` into CRT evaluation order and calling
`primePowerCRTInvEvalResidues`. -/
@[expose] def primePowerBatchEncodeResidues (d p k T ζ₀ : ℕ)
    (slots : List ℕ × List ℕ) : List ℕ :=
  let half := d / 2
  if half = 0 then []
  else
    let r0 := slots.1.zip (List.range half)
    let r1 := slots.2.zip (List.range half)
    let crtVec := (List.range d).map fun j =>
      ((r0.map fun c => if slotIndexNat d 0 c.2 = j then c.1 % T else 0).sum % T +
       (r1.map fun c => if slotIndexNat d 1 c.2 = j then c.1 % T else 0).sum % T) % T
    primePowerCRTInvEvalResidues d p k T ζ₀ crtVec

/-- Native `d × d` Vandermonde evaluation matrix `negacyclicEvalMat ζ` modulo `T`. -/
@[expose] def negacyclicEvalMatResidues (d T ζ : ℕ) : List (List ℕ) :=
  (List.range d).map fun j =>
    (List.range d).map fun i => powMod T ζ ((2 * j + 1) * i) % T

/-- Native `d × d` inverse Vandermonde evaluation matrix `negacyclicInvEvalMat ζ dInv` modulo `T`
(returning `[]` at `T = 0`). -/
@[expose] def negacyclicInvEvalMatResidues (d T ζ dInv : ℕ) : List (List ℕ) :=
  if T = 0 then []
  else
    let negZInv := (T - powMod T ζ (d - 1)) % T
    let zSq := (ζ * ζ) % T
    (List.range d).map fun i =>
      let negI := if i = 0 then 0 else d - i
      let rowScale := dInv * powMod T negZInv i % T
      (List.range d).map fun j => rowScale * powMod T zSq (j * negI) % T

/-- Native pre-rotated `(i, j)` BSGS diagonal polynomial over `ZMod T` matching
`primePowerDiagPoly`, reading rotated diagonals from two `(d / 2) × (d / 2)` matrices `M0, M1`
via list rotation and encoding with `primePowerBatchEncodeResidues`. -/
@[expose] def primePowerDiagPolyResidues (d p k T ζ₀ n₁ i j : ℕ)
    (M0 M1 : List (List ℕ)) : List ℕ :=
  let half := d / 2
  if half = 0 then []
  else
    let shift := half - (i * n₁) % half
    let diagRow (M : List (List ℕ)) : List ℕ :=
      let mt := M.take half
      let r := shift % mt.length
      let rows := mt.drop r ++ mt.take r
      (rows.zip (List.range half)).map fun c =>
        let row := c.1.take half
        let s := (c.2 + j) % row.length
        (row.drop s ++ row.take s).headD 0 % T
    primePowerBatchEncodeResidues d p k T ζ₀ (diagRow M0, diagRow M1)

/-- Binary encoding for a `(dSame, dCross)` pair of BSGS integer-polynomial diagonal tables,
matching `encList encIntPolyList` inputs of `BSGS.bsgsDiagResidues` and
`SlotBatching.fullLinearResidues`. -/
abbrev encDiagTablePair : (List (List (List ℤ)) × List (List (List ℤ))) ↪ List Bool :=
  encProd (encList encIntPolyList) (encList encIntPolyList)

/-- Builds the centered `(dSame, dCross)` Halevi–Shoup BSGS diagonal tables
(`List (List (List ℤ)) × List (List (List ℤ))`, encoded with `encList encIntPolyList`) from any
`d × d` matrix `A : List (List ℕ)` over `ZMod T`, clamping loop bounds to `min n₂ d` and `min n₁ d`
so `n₁` and `n₂` remain binary. -/
@[expose] def primePowerDiagTablesResidues (d p k T ζ₀ n₁ n₂ : ℕ) (A : List (List ℕ)) :
    List (List (List ℤ)) × List (List (List ℤ)) :=
  let half := d / 2
  let block (row row' : ℕ) : List (List ℕ) :=
    (List.range half).map fun c =>
      let aRow := A.getD (slotIndexNat d row c) []
      (List.range half).map fun c' => aRow.getD (slotIndexNat d row' c') 0
  let mkTable (b0 b1 : List (List ℕ)) : List (List (List ℤ)) :=
    (List.range (min n₂ d)).map fun i =>
      (List.range (min n₁ d)).map fun j =>
        (primePowerDiagPolyResidues d p k T ζ₀ n₁ i j b0 b1).map (valMinAbsResidue T)
  (mkTable (block 0 0) (block 1 1), mkTable (block 0 1) (block 1 0))

/-- Native centered Halevi–Shoup `CoeffToSlot` BSGS diagonal tables `(dSameC2S, dCrossC2S)` over
`ZMod T` (matching `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith`), outputting
`encList encIntPolyList` pairs for `BSGS.bsgsDiagResidues` and `SlotBatching.fullLinearResidues`. -/
@[expose] def primePowerC2SDiagsResidues (d p k T ζ₀ n₁ n₂ : ℕ) :
    List (List (List ℤ)) × List (List (List ℤ)) :=
  primePowerDiagTablesResidues d p k T ζ₀ n₁ n₂
    (negacyclicInvEvalMatResidues d T (henselLiftRootResidue p k T ζ₀) (twoPowInvModResidue d T))

/-- Native centered Halevi–Shoup `SlotToCoeff` BSGS diagonal tables `(dSameS2C, dCrossS2C)` over
`ZMod T` (matching `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith`), outputting
`encList encIntPolyList` pairs for `BSGS.bsgsDiagResidues` and `SlotBatching.fullLinearResidues`. -/
@[expose] def primePowerS2CDiagsResidues (d p k T ζ₀ n₁ n₂ : ℕ) :
    List (List (List ℤ)) × List (List (List ℤ)) :=
  primePowerDiagTablesResidues d p k T ζ₀ n₁ n₂
    (negacyclicEvalMatResidues d T (henselLiftRootResidue p k T ζ₀))

/-! ### 2. Exact Semantic Equivalences -/

private theorem foldl_powMod_eq (T p n init : ℕ) (hT : T ≠ 0) :
    (List.range n).foldl (fun x _ => powMod T x p) (init % T) = init ^ (p ^ n) % T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      powMod_of_ne_zero hT, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

/-- `henselLiftRootResidue p k (p ^ k) ζ₀.val` equals `(henselLiftRoot p k ζ₀).val` whenever
`k ≠ 0 → 0 < p` (at `k = 0`, both vanish in `ZMod 1`). -/
theorem henselLiftRootResidue_eq {p k : ℕ} (hp : k ≠ 0 → 0 < p) (ζ₀ : ZMod p) :
    henselLiftRootResidue p k (p ^ k) ζ₀.val = (henselLiftRoot p k ζ₀).val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · dsimp only [henselLiftRootResidue]
    simp only [pow_zero, one_ne_zero, ↓reduceIte, Nat.zero_sub, Nat.zero_min, List.range_zero,
      List.foldl_nil, Nat.mod_one]
    exact (Nat.lt_one_iff.mp (ZMod.val_lt (henselLiftRoot p 0 ζ₀))).symm
  have hp_pos : 0 < p := hp hk.ne'
  have : NeZero p := ⟨hp_pos.ne'⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp_pos) with hp1 | hp2
  · have hp_eq : p = 1 := hp1.symm
    subst hp_eq
    have hf : ∀ n, (List.range n).foldl (fun x _ => powMod 1 x 1) 0 = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n _ => simp [List.range_succ, powMod, Nat.mod_one]
    have hlhs : henselLiftRootResidue 1 k (1 ^ k) ζ₀.val = 0 := by
      simp only [henselLiftRootResidue, one_pow, one_ne_zero, ↓reduceIte, Nat.mod_one, hf]
    exact hlhs.trans
      (Nat.lt_one_iff.mp ((ZMod.val_lt (henselLiftRoot 1 k ζ₀)).trans_eq (one_pow k))).symm
  have hT_pos : 0 < p ^ k := pow_pos hp_pos k
  have hsteps : min (k - 1) (p ^ k).size = k - 1 := by
    refine Nat.min_eq_left ?_
    have hlt : 2 ^ (k - 1) ≤ p ^ k :=
      (Nat.pow_le_pow_left (by omega : 2 ≤ p) (k - 1)).trans
        (Nat.pow_le_pow_right hp_pos (by omega : k - 1 ≤ k))
    exact (Nat.lt_size.mpr hlt).le
  dsimp only [henselLiftRootResidue]
  rw [ite_eq_right hT_pos.ne', hsteps, Nat.mod_eq_of_lt (ZMod.val_lt ζ₀),
    foldl_powMod_eq (p ^ k) p (k - 1) ζ₀.val hT_pos.ne']
  have : NeZero (p ^ k) := ⟨hT_pos.ne'⟩
  rw [henselLiftRoot, ← Nat.cast_pow, ZMod.val_natCast]

private theorem modInvStep_coeff0_eq_xgcdAux {m : ℕ} (hm : 0 < m) :
    ∀ (n : ℕ) (s : BinaryGcd.ModInvState) (s₁ t₁ s₂ t₂ : ℤ),
      (s.coeff0 : ZMod m) = (s₂ : ZMod m) → (s.coeff1 : ZMod m) = (s₁ : ZMod m) →
      ((BinaryGcd.modInvStep m)^[n] s).rem1 = 0 →
      (((BinaryGcd.modInvStep m)^[n] s).coeff0 : ZMod m) =
        ((Nat.xgcdAux s.rem1 s₁ t₁ s.rem0 s₂ t₂).2.1 : ZMod m)
  | 0, _, _, _, _, _, hs₂, _, hr => by
    simp only [Function.iterate_zero_apply] at hr ⊢
    rw [hr]
    simpa [Nat.xgcdAux, Nat.strongRec_eq] using hs₂
  | n + 1, s, s₁, t₁, s₂, t₂, hs₂, hs₁, hr => by
    rw [Function.iterate_succ_apply] at hr ⊢
    by_cases h0 : s.rem1 = 0
    · have hf : BinaryGcd.modInvStep m s = s := by simp [BinaryGcd.modInvStep, h0]
      rw [hf, Function.iterate_fixed hf n, h0]
      simpa [Nat.xgcdAux, Nat.strongRec_eq] using hs₂
    · have hs : BinaryGcd.modInvStep m s = ⟨s.rem1, s.rem0 % s.rem1, s.coeff1,
          BinaryGcd.modInvNext m (s.rem0 / s.rem1) s.coeff0 s.coeff1⟩ := by
        simp [BinaryGcd.modInvStep, h0]
      have hu : s.rem0 / s.rem1 * s.coeff1 % m ≤ s.coeff0 + m :=
        (Nat.mod_lt _ hm).le.trans (by omega)
      have hn : ((BinaryGcd.modInvNext m (s.rem0 / s.rem1) s.coeff0 s.coeff1 : ℕ) : ZMod m) =
          ((s₂ - (s.rem0 / s.rem1 : ℕ) * s₁ : ℤ) : ZMod m) := by
        simp only [BinaryGcd.modInvNext, ZMod.natCast_mod, Nat.cast_sub hu, Nat.cast_add,
          ZMod.natCast_self, add_zero, Nat.cast_mul, Int.cast_sub, Int.cast_mul,
          Int.cast_natCast, hs₂, hs₁]
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero h0), hs]
      exact modInvStep_coeff0_eq_xgcdAux hm n _ _ _ _ _ hs₁ hn (hs ▸ hr)

/-- `twoPowInvModResidue (2 ^ m) (p ^ k)` equals `(twoPowInvMod m p k).val` whenever
`k ≠ 0 → 0 < p` (matching `ZMod.inv` via `Nat.xgcdAux` even for non-coprime `p = 2`). -/
theorem twoPowInvModResidue_eq (m k : ℕ) {p : ℕ} (hp : k ≠ 0 → 0 < p) :
    twoPowInvModResidue (2 ^ m) (p ^ k) = (twoPowInvMod m p k).val := by
  have hT : 0 < p ^ k := by
    cases k with
    | zero => exact (pow_zero p).symm ▸ zero_lt_one
    | succ k => exact pow_pos (hp (Nat.succ_ne_zero k)) (k + 1)
  have : NeZero (p ^ k) := ⟨hT.ne'⟩
  have hrem := congrArg Prod.snd ((Function.Semiconj.iterate_right
    (f := fun q : BinaryGcd.ModInvState => (q.rem0, q.rem1))
    (ga := BinaryGcd.modInvStep (p ^ k)) (gb := BinaryGcd.gcdStep)
    (fun q => by dsimp only [BinaryGcd.modInvStep, BinaryGcd.gcdStep]
                 split_ifs <;> rfl)
    (BinaryGcd.gcdCount (p ^ k, 2 ^ m % p ^ k))
    (BinaryGcd.modInvInit (2 ^ m % p ^ k) (p ^ k))).trans
    (BinaryGcd.iterate_gcdStep_eq (p ^ k, 2 ^ m % p ^ k)))
  have hinit1 : ((BinaryGcd.modInvInit (2 ^ m % p ^ k) (p ^ k)).coeff1 : ZMod (p ^ k)) =
      ((1 : ℤ) : ZMod (p ^ k)) := by
    dsimp only [BinaryGcd.modInvInit]
    split_ifs with hle
    · exact @Subsingleton.elim _ ((show p ^ k = 1 by omega) ▸ inferInstance) _ _
    · simp
  have hinv : (2 ^ m : ZMod (p ^ k))⁻¹ =
      ((Nat.xgcdAux (2 ^ m % p ^ k) 1 0 (p ^ k) 0 1).2.1 : ZMod (p ^ k)) := by
    cases hpk : p ^ k with
    | zero => exact absurd (hpk ▸ hT) (Nat.lt_irrefl 0)
    | succ n =>
      have h0 : ((2 ^ m : ℕ) : ZMod (n + 1))⁻¹ =
          ((Nat.xgcdAux ((2 ^ m : ℕ) : ZMod (n + 1)).val 1 0 (n + 1) 0 1).2.1 : ZMod (n + 1)) :=
        rfl
      rw [ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat] at h0
      exact h0
  have hcast : (twoPowInvModResidue (2 ^ m) (p ^ k) : ZMod (p ^ k)) = twoPowInvMod m p k := by
    unfold twoPowInvModResidue BinaryGcd.modInv twoPowInvMod
    rw [hinv]
    exact modInvStep_coeff0_eq_xgcdAux hT _ _ 1 0 0 1 (by simp [BinaryGcd.modInvInit]) hinit1 hrem
  rw [← hcast, twoPowInvModResidue, ZMod.val_natCast_of_lt (BinaryGcd.modInv_lt hT)]

private theorem negZInv_cast {T d : ℕ} (hT : 0 < T) (ζ : ZMod T) :
    (((T - powMod T ζ.val (d - 1)) % T : ℕ) : ZMod T) = -ζ ^ (d - 1) := by
  have : NeZero T := ⟨hT.ne'⟩
  have hle : powMod T ζ.val (d - 1) ≤ T := by
    rw [powMod_of_ne_zero hT.ne']
    exact (Nat.mod_lt _ hT).le
  rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub,
    natCast_powMod hT.ne', ZMod.natCast_zmod_val]

/-- `negacyclicInvEvalRingResidues` agrees with `polyResidues (negacyclicInvEvalRing ζ dInv y)`
for every `m : ℕ`, every positive modulus `T` (composite or prime), and all `ζ, dInv : ZMod T`. -/
theorem negacyclicInvEvalRingResidues_eq {m T : ℕ} (hT : 0 < T) (ζ dInv : ZMod T)
    (y : Fin (2 ^ m) → ZMod T) :
    negacyclicInvEvalRingResidues (2 ^ m) T ζ.val dInv.val (List.ofFn fun j => (y j).val) =
      polyResidues (negacyclicInvEvalRing ζ dInv y).coeffs := by
  have : NeZero T := ⟨hT.ne'⟩
  have hyz : (List.ofFn fun j : Fin (2 ^ m) => (y j).val).zip (List.range (2 ^ m)) =
      List.ofFn fun j : Fin (2 ^ m) => ((y j).val, j.val) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have hv : (Vector.ofFn y).get = y := funext fun j => Vector.getElem_ofFn j.isLt
  rw [negacyclicInvEvalRingResidues, ite_eq_right hT.ne', polyResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have hneg : (-i).val = if i.val = 0 then 0 else 2 ^ m - i.val := by
    rw [Fin.val_neg]
    split_ifs <;> simp_all
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hT), ZMod.natCast_mod]
  congr 1
  simp only [negacyclicInvEvalRing, materializePoly_eq, hv, Negacyclic.coeffs_ofCoeffs, hyz,
    List.map_ofFn, List.sum_ofFn, Nat.cast_mul, Nat.cast_sum, ZMod.natCast_mod,
    natCast_powMod hT.ne', negZInv_cast hT ζ, ZMod.natCast_zmod_val, ← hneg, ← sq, dft,
    Function.comp_apply, Nat.cast_pow]

/-- `primePowerEvalSlotResidue` agrees with slot `j` of `negacyclicEval` whenever `m ≠ 0 → 0 < T`
(at `m = 0, T = 0`, `powMod 0 _ 0 = 1 = (1 : ZMod 0).val`). -/
theorem primePowerEvalSlotResidue_eq {m T : ℕ} (hT : m ≠ 0 → 0 < T) (ζ : ZMod T)
    (a : Negacyclic (ZMod T) (2 ^ m)) (j : Fin (2 ^ m)) :
    primePowerEvalSlotResidue T ζ.val j.val ((polyResidues a.coeffs).zip (List.range (2 ^ m))) =
      (∑ i : Fin (2 ^ m), a.coeffs i * (ζ ^ (2 * j.val + 1)) ^ i.val).val := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp (j.isLt.trans_eq (pow_zero 2)))
    subst hj0
    rcases T with _ | _ | t
    · simp [primePowerEvalSlotResidue, polyResidues, powMod]
    · simp [primePowerEvalSlotResidue, polyResidues, powMod, Nat.mod_one,
        Nat.lt_one_iff.mp (ZMod.val_lt _)]
    · simp [primePowerEvalSlotResidue, polyResidues, powMod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hTpos : 0 < T := hT hm.ne'
  have : NeZero T := ⟨hTpos.ne'⟩
  have haz : (polyResidues a.coeffs).zip (List.range (2 ^ m)) =
      List.ofFn fun i : Fin (2 ^ m) => ((a.coeffs i).val, i.val) :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [primePowerEvalSlotResidue, ← ZMod.val_natCast_of_lt (Nat.mod_lt _ hTpos), ZMod.natCast_mod,
    haz, List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
    natCast_powMod hTpos.ne', ← pow_mul]

/-- `primePowerCRTEvalResidues` agrees with `primePowerCRTEquiv` (and hence with
`primePowerSlotToCoeff`) for every odd `p` and all `m, k : ℕ`. -/
theorem primePowerCRTEvalResidues_eq {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerCRTEvalResidues (2 ^ m) p k (p ^ k) ζ₀.val (polyResidues a.coeffs) =
      List.ofFn fun j => (primePowerCRTEquiv hp ζ₀ hζ₀ a j).val := by
  have hT : 0 < p ^ k := pow_pos hp.pos k
  dsimp only [primePowerCRTEvalResidues]
  rw [henselLiftRootResidue_eq (fun _ => hp.pos), List.map_range_eq_ofFn]
  exact congrArg List.ofFn <| funext fun j => by
    rw [primePowerEvalSlotResidue_eq (fun _ => hT) _ a j, primePowerCRTEquiv_apply]

/-- `primePowerCRTInvEvalResidues` agrees with `(primePowerCRTEquiv hp ζ₀ hζ₀).symm` (and hence
with `primePowerCoeffToSlot`) for every odd `p` and all `m, k : ℕ`. -/
theorem primePowerCRTInvEvalResidues_eq {m p k : ℕ} (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (y : Fin (2 ^ m) → ZMod (p ^ k)) :
    primePowerCRTInvEvalResidues (2 ^ m) p k (p ^ k) ζ₀.val (List.ofFn fun j => (y j).val) =
      polyResidues ((primePowerCRTEquiv hp ζ₀ hζ₀).symm y).coeffs := by
  rw [primePowerCRTInvEvalResidues, henselLiftRootResidue_eq (fun _ => hp.pos),
    twoPowInvModResidue_eq m k (fun _ => hp.pos), primePowerCRTEquiv_symm_apply]
  exact negacyclicInvEvalRingResidues_eq (pow_pos hp.pos k) _ _ y

/-- `primePowerBatchDecodeResidues` agrees with `slotMatrixResidues (primePowerBatchEquiv ...)`
for every `1 ≤ m`, odd `p`, and `k : ℕ`. -/
theorem primePowerBatchDecodeResidues_eq {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerBatchDecodeResidues (2 ^ m) p k (p ^ k) ζ₀.val (polyResidues a.coeffs) =
      slotMatrixResidues (primePowerBatchEquiv hm hp ζ₀ hζ₀ a) := by
  have hT : 0 < p ^ k := pow_pos hp.pos k
  have hrow (row : Fin 2) :
      ((List.range (2 ^ m / 2)).map fun col =>
        primePowerEvalSlotResidue (p ^ k) (henselLiftRoot p k ζ₀).val
          (slotIndexNat (2 ^ m) row.val col)
          ((polyResidues a.coeffs).zip (List.range (2 ^ m)))) =
      List.ofFn fun col : Fin (2 ^ m / 2) => (primePowerBatchEquiv hm hp ζ₀ hζ₀ a row col).val := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun col => ?_
    rw [slotIndexNat_eq, primePowerEvalSlotResidue_eq (fun _ => hT) _ a (slotIndex m row col),
      primePowerBatchEquiv_apply, primePowerCRTEquiv_apply]
  dsimp only [primePowerBatchDecodeResidues, slotMatrixResidues]
  rw [henselLiftRootResidue_eq (fun _ => hp.pos)]
  exact Prod.ext (hrow 0) (hrow 1)

private theorem slot_pair_sum_eq {m T : ℕ} (hm : 1 ≤ m) [NeZero T]
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod T) (j : Fin (2 ^ m)) :
    (((List.ofFn fun col : Fin (2 ^ m / 2) => (u 0 col).val).zip (List.range (2 ^ m / 2))).map
        (fun c => if slotIndexNat (2 ^ m) 0 c.2 = j.val then c.1 % T else 0)).sum % T +
      (((List.ofFn fun col : Fin (2 ^ m / 2) => (u 1 col).val).zip (List.range (2 ^ m / 2))).map
        (fun c => if slotIndexNat (2 ^ m) 1 c.2 = j.val then c.1 % T else 0)).sum % T ≡
      (u ((slotIndexEquiv hm).symm j).1 ((slotIndexEquiv hm).symm j).2).val [MOD T] := by
  have hzip (r : Fin 2) :
      (List.ofFn fun col : Fin (2 ^ m / 2) => (u r col).val).zip (List.range (2 ^ m / 2)) =
        List.ofFn fun col : Fin (2 ^ m / 2) => ((u r col).val, col.val) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  set q := (slotIndexEquiv hm).symm j
  have huniq (row : Fin 2) (col : Fin (2 ^ m / 2)) :
      slotIndexNat (2 ^ m) row.val col.val = j.val ↔ row = q.1 ∧ col = q.2 := by
    rw [slotIndexNat_eq, ← Fin.ext_iff, ← slotIndexEquiv_apply hm (row, col),
      show j = slotIndexEquiv hm q from ((slotIndexEquiv hm).apply_symm_apply j).symm,
      (slotIndexEquiv hm).injective.eq_iff, Prod.mk.injEq]
  rw [hzip 0, hzip 1, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  have hsum (r : Fin 2) :
      (∑ col : Fin (2 ^ m / 2),
        if slotIndexNat (2 ^ m) r.val col.val = j.val then (u r col).val % T else 0) =
        if r = q.1 then (u r q.2).val else 0 := by
    rw [Finset.sum_eq_single q.2]
    · by_cases hr : r = q.1
      · simp only [hr, (huniq q.1 q.2).mpr ⟨rfl, rfl⟩, ↓reduceIte,
          Nat.mod_eq_of_lt (ZMod.val_lt _)]
      · simp only [hr, show slotIndexNat (2 ^ m) r.val q.2.val ≠ j.val from fun h =>
          hr ((huniq r q.2).mp h).1, ↓reduceIte]
    · intro col _ hne
      simp [show slotIndexNat (2 ^ m) r.val col.val ≠ j.val from fun h =>
        hne ((huniq r col).mp h).2]
    · intro h
      exact absurd (Finset.mem_univ q.2) h
  change (∑ col : Fin (2 ^ m / 2),
      if slotIndexNat (2 ^ m) (0 : Fin 2).val col.val = j.val then (u 0 col).val % T else 0) % T +
    (∑ col : Fin (2 ^ m / 2),
      if slotIndexNat (2 ^ m) (1 : Fin 2).val col.val = j.val then (u 1 col).val % T else 0) % T ≡
    _ [MOD T]
  rw [hsum 0, hsum 1]
  have hq1_lt := q.1.isLt
  rcases (by omega : q.1.val = 0 ∨ q.1.val = 1) with h0 | h1
  · have hq1 : q.1 = 0 := Fin.ext h0
    simp [hq1, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · have hq1 : q.1 = 1 := Fin.ext h1
    simp [hq1, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- `primePowerBatchEncodeResidues` agrees with `polyResidues ((primePowerBatchEquiv ...).symm u)`
for every `1 ≤ m`, odd `p`, and `k : ℕ`. -/
theorem primePowerBatchEncodeResidues_eq {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k)) :
    primePowerBatchEncodeResidues (2 ^ m) p k (p ^ k) ζ₀.val (slotMatrixResidues u) =
      polyResidues ((primePowerBatchEquiv hm hp ζ₀ hζ₀).symm u).coeffs := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hhalf : 2 ^ m / 2 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  dsimp only [primePowerBatchEncodeResidues]
  rw [ite_eq_right hhalf, slotMatrixResidues,
    primePowerBatchEquiv_symm_apply, ← primePowerCRTEquiv_symm_apply hp ζ₀ hζ₀,
    ← primePowerCRTInvEvalResidues_eq hp ζ₀ hζ₀]
  congr 1
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  have hmod := slot_pair_sum_eq hm u j
  dsimp only [Nat.ModEq] at hmod
  exact hmod.trans (Nat.mod_eq_of_lt (ZMod.val_lt _))

/-- Round-trip identity: decoding a natively encoded prime-power slot matrix recovers the exact
slot residue pair, gating `Odd p` and `ζ₀ ^ (2 ^ m) = -1` on `m ≠ 0 → p ^ k ≠ 1 →`. -/
theorem primePowerBatchDecodeResidues_encode {m p k : ℕ}
    (hp : m ≠ 0 → p ^ k ≠ 1 → Odd p) (ζ₀ : ZMod p)
    (hζ₀ : m ≠ 0 → p ^ k ≠ 1 → ζ₀ ^ (2 ^ m) = -1)
    (u : Fin 2 → Fin (2 ^ m / 2) → ZMod (p ^ k)) :
    primePowerBatchDecodeResidues (2 ^ m) p k (p ^ k) ζ₀.val
        (primePowerBatchEncodeResidues (2 ^ m) p k (p ^ k) ζ₀.val (slotMatrixResidues u)) =
      slotMatrixResidues u := by
  cases m with
  | zero => simp [slotMatrixResidues, primePowerBatchEncodeResidues, primePowerBatchDecodeResidues]
  | succ m =>
    by_cases h1 : p ^ k = 1
    · have : NeZero (p ^ k) := ⟨ne_of_eq_of_ne h1 one_ne_zero⟩
      have hu (r : Fin 2) (c : Fin (2 ^ (m + 1) / 2)) : (u r c).val = 0 :=
        Nat.lt_one_iff.mp ((ZMod.val_lt (u r c)).trans_eq h1)
      have hrow (r : Fin 2) (a : List ℕ) :
          (List.range (2 ^ (m + 1) / 2)).map
            (fun col => primePowerEvalSlotResidue (p ^ k)
              (henselLiftRootResidue p k (p ^ k) ζ₀.val)
              (slotIndexNat (2 ^ (m + 1)) r.val col) (a.zip (List.range (2 ^ (m + 1))))) =
          List.ofFn fun col => (u r col).val := by
        rw [List.map_range_eq_ofFn]
        exact congrArg List.ofFn <| funext fun col => by
          simp [primePowerEvalSlotResidue, h1, Nat.mod_one, hu]
      dsimp only [primePowerBatchDecodeResidues, slotMatrixResidues]
      exact Prod.ext (hrow 0 _) (hrow 1 _)
    · rw [primePowerBatchEncodeResidues_eq (Nat.succ_pos m) (hp (Nat.succ_ne_zero m) h1) ζ₀
          (hζ₀ (Nat.succ_ne_zero m) h1),
        primePowerBatchDecodeResidues_eq (Nat.succ_pos m) (hp (Nat.succ_ne_zero m) h1) ζ₀
          (hζ₀ (Nat.succ_ne_zero m) h1), RingEquiv.apply_symm_apply]

/-- Round-trip identity: encoding a natively decoded polynomial recovers `polyResidues a.coeffs`
for every `1 ≤ m`, gating `Odd p` and `ζ₀ ^ (2 ^ m) = -1` on `p ^ k ≠ 1 →`. -/
theorem primePowerBatchEncodeResidues_decode {m p k : ℕ} (hm : 1 ≤ m)
    (hp : p ^ k ≠ 1 → Odd p) (ζ₀ : ZMod p) (hζ₀ : p ^ k ≠ 1 → ζ₀ ^ (2 ^ m) = -1)
    (a : Negacyclic (ZMod (p ^ k)) (2 ^ m)) :
    primePowerBatchEncodeResidues (2 ^ m) p k (p ^ k) ζ₀.val
        (primePowerBatchDecodeResidues (2 ^ m) p k (p ^ k) ζ₀.val (polyResidues a.coeffs)) =
      polyResidues a.coeffs := by
  by_cases h1 : p ^ k = 1
  · have : NeZero (p ^ k) := ⟨ne_of_eq_of_ne h1 one_ne_zero⟩
    have hhalf : 2 ^ m / 2 ≠ 0 := by
      have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
      omega
    have ha (i : Fin (2 ^ m)) : (a.coeffs i).val = 0 :=
      Nat.lt_one_iff.mp ((ZMod.val_lt (a.coeffs i)).trans_eq h1)
    simp only [primePowerBatchEncodeResidues, ite_eq_right hhalf, primePowerCRTInvEvalResidues,
      negacyclicInvEvalRingResidues, h1, one_ne_zero, ↓reduceIte, Nat.mod_one, polyResidues]
    rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun i => (ha i).symm
  · rw [primePowerBatchDecodeResidues_eq hm (hp h1) ζ₀ (hζ₀ h1),
      primePowerBatchEncodeResidues_eq hm (hp h1) ζ₀ (hζ₀ h1), RingEquiv.symm_apply_apply]

/-- `negacyclicEvalMatResidues` agrees entrywise with `negacyclicEvalMat` for every `m : ℕ` and
`T : ℕ` whenever `m ≠ 0 → 0 < T` (at `m = 0, T = 0`, `powMod 0 _ 0 = 1 = (1 : ZMod 0).val`). -/
theorem negacyclicEvalMatResidues_eq {m T : ℕ} (hT : m ≠ 0 → 0 < T) (ζ : ZMod T) :
    negacyclicEvalMatResidues (2 ^ m) T ζ.val =
      List.ofFn fun j => List.ofFn fun i => (negacyclicEvalMat (m := m) ζ j i).val := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases T with _ | _ | t
    · simp [negacyclicEvalMatResidues, negacyclicEvalMat, powMod]
    · simp only [negacyclicEvalMatResidues, negacyclicEvalMat, powMod, pow_zero, List.range_one,
        List.map_cons, List.map_nil, mul_zero, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
        Matrix.of_apply, List.cons.injEq, and_true]
      exact (Nat.lt_one_iff.mp (ZMod.val_lt _)).symm
    · simp [negacyclicEvalMatResidues, negacyclicEvalMat, powMod,
        ZMod.val_one'' (by omega : t + 2 ≠ 1)]
  have hTpos : 0 < T := hT hm.ne'
  have : NeZero T := ⟨hTpos.ne'⟩
  rw [negacyclicEvalMatResidues, List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hTpos), ZMod.natCast_mod, natCast_powMod hTpos.ne',
    ZMod.natCast_zmod_val, negacyclicEvalMat, Matrix.of_apply, ← pow_mul]

/-- `negacyclicInvEvalMatResidues` agrees entrywise with `negacyclicInvEvalMat` for every `m : ℕ`
and every positive modulus `T`. -/
theorem negacyclicInvEvalMatResidues_eq {m T : ℕ} (hT : 0 < T) (ζ dInv : ZMod T) :
    negacyclicInvEvalMatResidues (2 ^ m) T ζ.val dInv.val =
      List.ofFn fun i => List.ofFn fun j => (negacyclicInvEvalMat (m := m) ζ dInv i j).val := by
  have : NeZero T := ⟨hT.ne'⟩
  rw [negacyclicInvEvalMatResidues, ite_eq_right hT.ne', List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have hneg : (-i).val = if i.val = 0 then 0 else 2 ^ m - i.val := by
    rw [Fin.val_neg]
    split_ifs <;> simp_all
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn <| funext fun j => ?_
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hT), ZMod.natCast_mod]
  congr 1
  simp only [negacyclicInvEvalMat, Matrix.of_apply, Nat.cast_mul, ZMod.natCast_mod,
    natCast_powMod hT.ne', negZInv_cast hT ζ, Nat.cast_pow, ZMod.natCast_zmod_val, ← hneg, ← sq]

private theorem rotate_ofFn_eq {α : Type*} {n : ℕ} (k : ℕ) (f : Fin n → α) :
    (List.ofFn f).drop (k % (List.ofFn f).length) ++
        (List.ofFn f).take (k % (List.ofFn f).length) =
      List.ofFn fun c : Fin n => f ⟨(c.val + k) % n, Nat.mod_lt _ (Fin.pos c)⟩ := by
  rw [← List.rotate_eq_drop_append_take_mod]
  refine List.ext_getElem (by simp) fun c _ _ => ?_
  rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg f <| Fin.ext (by simp)

/-- `primePowerDiagPolyResidues` agrees with `primePowerDiagPoly` for every `1 ≤ m`, odd `p`,
and all `k, n₁, i, j : ℕ`. -/
theorem primePowerDiagPolyResidues_eq {m p k : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (n₁ i j : ℕ)
    (M : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k))) :
    primePowerDiagPolyResidues (2 ^ m) p k (p ^ k) ζ₀.val n₁ i j
        (List.ofFn fun c => List.ofFn fun c' => (M 0 c c').val)
        (List.ofFn fun c => List.ofFn fun c' => (M 1 c c').val) =
      polyResidues (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i j M).coeffs := by
  have hT : 0 < p ^ k := pow_pos hp.pos k
  have hhalf : 2 ^ m / 2 ≠ 0 := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  set shift := 2 ^ m / 2 - (i * n₁) % (2 ^ m / 2)
  have hdiag (r : Fin 2) :
      let mL := List.ofFn fun c : Fin (2 ^ m / 2) =>
        List.ofFn fun c' : Fin (2 ^ m / 2) => (M r c c').val
      let mt := mL.take (2 ^ m / 2)
      let rows := mt.drop (shift % mt.length) ++ mt.take (shift % mt.length)
      ((rows.zip (List.range (2 ^ m / 2))).map fun c =>
        let row := c.1.take (2 ^ m / 2)
        let s := (c.2 + j) % row.length
        (row.drop s ++ row.take s).headD 0 % p ^ k) =
      List.ofFn fun col : Fin (2 ^ m / 2) =>
        (M r (rotCol shift col) (rotCol j col)).val := by
    intro mL mt rows
    have hmt : mt = mL := List.take_of_length_le (by simp [mL])
    have hrows : rows = List.ofFn fun col : Fin (2 ^ m / 2) =>
        List.ofFn fun c' : Fin (2 ^ m / 2) => (M r (rotCol shift col) c').val := by
      have h := rotate_ofFn_eq shift
        (fun col : Fin (2 ^ m / 2) => List.ofFn fun c' : Fin (2 ^ m / 2) => (M r col c').val)
      rw [show rows = mL.drop (shift % mL.length) ++ mL.take (shift % mL.length) from by
        simp [rows, hmt], h]
      exact congrArg List.ofFn <| funext fun col => by
        simp only [show (⟨(col.val + shift) % (2 ^ m / 2), Nat.mod_lt _ (Fin.pos col)⟩ :
          Fin (2 ^ m / 2)) = rotCol shift col from Fin.ext (rotCol_val shift col).symm]
    rw [show rows.zip (List.range (2 ^ m / 2)) = List.ofFn fun col : Fin (2 ^ m / 2) =>
        (List.ofFn fun c' : Fin (2 ^ m / 2) => (M r (rotCol shift col) c').val, col.val) from by
      rw [hrows]
      exact List.ext_getElem (by simp) fun _ _ _ => by simp, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun col => ?_
    have : NeZero (p ^ k) := ⟨hT.ne'⟩
    dsimp only [Function.comp_def]
    rw [List.take_of_length_le (l := List.ofFn fun c' : Fin (2 ^ m / 2) =>
      (M r (rotCol shift col) c').val) (by simp),
      rotate_ofFn_eq (col.val + j) (fun c' => (M r (rotCol shift col) c').val),
      show ∀ (l : List ℕ) (d : ℕ), l.headD d = l.getD 0 d from fun l d => by cases l <;> rfl,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Nat.pos_of_ne_zero hhalf]),
      Option.getD_some, List.getElem_ofFn,
      show (⟨(0 + (col.val + j)) % (2 ^ m / 2), _⟩ : Fin (2 ^ m / 2)) = rotCol j col from
        Fin.ext (by simp [rotCol_val]),
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  dsimp only [primePowerDiagPolyResidues]
  rw [ite_eq_right hhalf, primePowerDiagPoly, ← primePowerBatchEncodeResidues_eq hm hp ζ₀ hζ₀]
  congr 1
  exact Prod.ext (hdiag 0) (hdiag 1)

/-- `primePowerDiagTablesResidues` produces the exact centered `(dSame, dCross)` BSGS diagonal
tables for any `d × d` matrix `A` over `ZMod (p ^ k)` when `1 ≤ m`, `Odd p`, `n₂ ≠ 0 →
n₁ ≤ 2 ^ m`, and `n₂ ≤ 2 ^ m`. -/
theorem primePowerDiagTablesResidues_eq {m p k n₁ n₂ : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hn₁ : n₂ ≠ 0 → n₁ ≤ 2 ^ m) (hn₂ : n₂ ≤ 2 ^ m)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (ZMod (p ^ k))) :
    let M := slotBlockMat hm A
    primePowerDiagTablesResidues (2 ^ m) p k (p ^ k) ζ₀.val n₁ n₂
        (List.ofFn fun r => List.ofFn fun c => (A r c).val) =
      (List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M row row))).coeffs,
       List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
              (fun row => M row row.rev))).coeffs) := by
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂pos
  · simp [primePowerDiagTablesResidues]
  have hn₁' : n₁ ≤ 2 ^ m := hn₁ hn₂pos.ne'
  intro M
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hblk (row row' : ℕ) (hr : row < 2) (hr' : row' < 2) :
      ((List.range (2 ^ m / 2)).map fun c =>
        let aRow := (List.ofFn fun r => List.ofFn fun c0 => (A r c0).val).getD
          (slotIndexNat (2 ^ m) row c) []
        (List.range (2 ^ m / 2)).map fun c' => aRow.getD (slotIndexNat (2 ^ m) row' c') 0) =
      List.ofFn fun c => List.ofFn fun c' => (M ⟨row, hr⟩ ⟨row', hr'⟩ c c').val := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun c => ?_
    dsimp only
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun c' => ?_
    rw [slotIndexNat_eq m ⟨row, hr⟩ c, slotIndexNat_eq m ⟨row', hr'⟩ c', List.getD_ofFn,
      List.getD_ofFn]
    simp only [M, slotBlockMat, Matrix.of_apply, slotIndexEquiv_apply]
  have htab (B : Fin 2 → Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) (ZMod (p ^ k))) :
      ((List.range (min n₂ (2 ^ m))).map fun i =>
        (List.range (min n₁ (2 ^ m))).map fun j =>
          (primePowerDiagPolyResidues (2 ^ m) p k (p ^ k) ζ₀.val n₁ i j
            (List.ofFn fun c => List.ofFn fun c' => (B 0 c c').val)
            (List.ofFn fun c => List.ofFn fun c' => (B 1 c c').val)).map
              (valMinAbsResidue (p ^ k))) =
      List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
        List.ofFn (centerLiftPoly
          (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val B)).coeffs := by
    rw [Nat.min_eq_left hn₂, Nat.min_eq_left hn₁', List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun i => ?_
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn <| funext fun j => ?_
    rw [primePowerDiagPolyResidues_eq hm hp ζ₀ hζ₀ n₁ i.val j.val B, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun idx => valMinAbsResidue_val _
  dsimp only [primePowerDiagTablesResidues]
  refine Prod.ext ?_ ?_
  · rw [hblk 0 0 (by decide) (by decide), hblk 1 1 (by decide) (by decide)]
    exact htab fun row => M row row
  · rw [hblk 0 1 (by decide) (by decide), hblk 1 0 (by decide) (by decide)]
    exact htab fun row => M row row.rev

/-- `primePowerC2SDiagsResidues` generates the exact centered `(dSameC2S, dCrossC2S)` BSGS
diagonal tables used by `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith` whenever
`1 ≤ m`, `Odd p`, `n₂ ≠ 0 → n₁ ≤ 2 ^ m`, and `n₂ ≤ 2 ^ m`. -/
theorem primePowerC2SDiagsResidues_eq {m p k n₁ n₂ : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hn₁ : n₂ ≠ 0 → n₁ ≤ 2 ^ m) (hn₂ : n₂ ≤ 2 ^ m) :
    let M := slotBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p k ζ₀) (twoPowInvMod m p k))
    primePowerC2SDiagsResidues (2 ^ m) p k (p ^ k) ζ₀.val n₁ n₂ =
      (List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M row row))).coeffs,
       List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
              (fun row => M row row.rev))).coeffs) := by
  rw [primePowerC2SDiagsResidues, henselLiftRootResidue_eq (fun _ => hp.pos),
    twoPowInvModResidue_eq m k (fun _ => hp.pos),
    negacyclicInvEvalMatResidues_eq (pow_pos hp.pos k)]
  exact primePowerDiagTablesResidues_eq hm hp ζ₀ hζ₀ hn₁ hn₂ _

/-- `primePowerS2CDiagsResidues` generates the exact centered `(dSameS2C, dCrossS2C)` BSGS
diagonal tables used by `BFV.bfvPackedBootstrapWith` and `BGV.bgvPackedBootstrapWith` whenever
`1 ≤ m`, `Odd p`, `n₂ ≠ 0 → n₁ ≤ 2 ^ m`, and `n₂ ≤ 2 ^ m`. -/
theorem primePowerS2CDiagsResidues_eq {m p k n₁ n₂ : ℕ} (hm : 1 ≤ m) (hp : Odd p)
    (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1) (hn₁ : n₂ ≠ 0 → n₁ ≤ 2 ^ m) (hn₂ : n₂ ≤ 2 ^ m) :
    let M := slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p k ζ₀))
    primePowerS2CDiagsResidues (2 ^ m) p k (p ^ k) ζ₀.val n₁ n₂ =
      (List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val (fun row => M row row))).coeffs,
       List.ofFn fun i : Fin n₂ => List.ofFn fun j : Fin n₁ =>
          List.ofFn (centerLiftPoly
            (primePowerDiagPoly hm hp ζ₀ hζ₀ n₁ i.val j.val
              (fun row => M row row.rev))).coeffs) := by
  rw [primePowerS2CDiagsResidues, henselLiftRootResidue_eq (fun _ => hp.pos),
    negacyclicEvalMatResidues_eq (fun _ => pow_pos hp.pos k)]
  exact primePowerDiagTablesResidues_eq hm hp ζ₀ hζ₀ hn₁ hn₂ _

/-! ### 3. Uniform Polynomial-Time Turing Machine Certificates -/

/-- `henselLiftRootResidue` is computable in uniform polynomial time with ALL four inputs
`(p, k, T, ζ₀)` in binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_henselLiftRootResidue {α : Type} {enc : α ↪ List Bool}
    {p k T ζ₀ : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat) :
    ComputableInPolyTime (fun x => henselLiftRootResidue (p x) (k x) (T x) (ζ₀ x))
      enc encNat := by
  have hsteps : ComputableInPolyTime (fun x => min (k x - 1) (T x).size) enc encUnary := by
    have h := ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.binary_size.comp hT)
      (ComputableInPolyTime.binary_sub' hk (.const 1))
    exact h.of_enc_eq fun x => congrArg encUnary (Nat.min_comm _ _)
  have hfold : ComputableInPolyTime
      (fun x => (List.range (min (k x - 1) (T x).size)).foldl
        (fun acc _ => if T x = 0 then 0 else powMod (T x) acc (p x))
        (if T x = 0 then 0 else (ζ₀ x % p x) % T x)) enc encNat :=
    ComputableInPolyTime.foldlWith_nat_le (encP := encProd encNat encNat)
      (par := fun x => (T x, p x))
      (list := fun x => List.range (min (k x - 1) (T x).size))
      (init := fun x => if T x = 0 then 0 else (ζ₀ x % p x) % T x)
      (bound := fun x => T x)
      (step := fun tp acc _ => if tp.1 = 0 then 0 else powMod tp.1 acc tp.2)
      (hT.prod hp) (ComputableInPolyTime.unary_range' hsteps)
      (by realize_ppt) hT
      (by
        have htp : ComputableInPolyTime
            (fun q : ((ℕ × ℕ) × ℕ) × ℕ => powMod q.1.1.1 q.1.2 q.1.1.2)
            (encProd (encProd (encProd encNat encNat) encNat) encUnary) encNat :=
          computableInPolyTime_powMod
            (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
              (ComputableInPolyTime.fst' .id')))
            (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' .id'))
            (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
              (ComputableInPolyTime.fst' .id')))
        realize_ppt)
      (fun x => if h0 : T x = 0 then by simp [h0]
        else by
          simp only [h0, ↓reduceIte]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
      (fun x _ _ _ hacc => if h0 : T x = 0 then by simp [h0]
        else by
          simp only [h0, ↓reduceIte, powMod_of_ne_zero h0]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le)
  refine (by realize_ppt : ComputableInPolyTime
    (fun x => if T x = 0 then 0 else
      (List.range (min (k x - 1) (T x).size)).foldl
        (fun acc _ => if T x = 0 then 0 else powMod (T x) acc (p x))
        (if T x = 0 then 0 else (ζ₀ x % p x) % T x)) enc encNat).of_enc_eq fun x =>
    congrArg encNat ?_
  by_cases h0 : T x = 0
  · simp [henselLiftRootResidue, h0]
  · simp [henselLiftRootResidue, h0]

/-- `twoPowInvModResidue` is computable in uniform polynomial time with BOTH inputs `(d, T)` in
binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_twoPowInvModResidue {α : Type} {enc : α ↪ List Bool}
    {d T : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat)
    (hT : ComputableInPolyTime T enc encNat) :
    ComputableInPolyTime (fun x => twoPowInvModResidue (d x) (T x)) enc encNat :=
  ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.binary_mod' hd hT) hT

/-- `negacyclicInvEvalRingResidues` is computable in uniform polynomial time with unary `d` and
binary `(T, ζ, dInv, y)`. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicInvEvalRingResidues {α : Type} {enc : α ↪ List Bool}
    {d T ζ dInv : α → ℕ} {y : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hdInv : ComputableInPolyTime dInv enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => negacyclicInvEvalRingResidues (d x) (T x) (ζ x) (dInv x) (y x))
      enc (encList encNat) := by
  realize_ppt [negacyclicInvEvalRingResidues]

/-- `primePowerEvalSlotResidue` is computable in uniform polynomial time with all inputs `(T, ζ, j,
az)` in binary. -/
@[fun_prop]
theorem computableInPolyTime_primePowerEvalSlotResidue {α : Type} {enc : α ↪ List Bool}
    {T ζ j : α → ℕ} {az : α → List (ℕ × ℕ)}
    (hT : ComputableInPolyTime T enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (haz : ComputableInPolyTime az enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun x => primePowerEvalSlotResidue (T x) (ζ x) (j x) (az x))
      enc encNat := by
  realize_ppt [primePowerEvalSlotResidue]

private theorem computableInPolyTime_zipRangeNat {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => (a x).zip (List.range (d x))) enc
      (encList (encProd encNat encNat)) := by
  have hrb : ComputableInPolyTime (fun x => List.range (d x)) enc (encList encNat) := by
    have h := ComputableInPolyTime.mapWith
      (by realize_ppt : ComputableInPolyTime (fun q : α × ℕ => q.2)
        (encProd enc encUnary) encNat)
      .id' (ComputableInPolyTime.unary_range' hd)
    simpa only [List.map_id'] using h
  exact (ComputableInPolyTime.zip encNat encNat).comp (ha.prod hrb)

/-- `primePowerCRTEvalResidues` is computable in uniform polynomial time with unary `d` and binary
`(p, k, T, ζ₀, a)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerCRTEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => primePowerCRTEvalResidues (d x) (p x) (k x) (T x) (ζ₀ x) (a x))
      enc (encList encNat) := by
  have _ := computableInPolyTime_henselLiftRootResidue hp hk hT hζ₀
  have _ := computableInPolyTime_zipRangeNat hd ha
  realize_ppt [primePowerCRTEvalResidues]

/-- `primePowerCRTInvEvalResidues` is computable in uniform polynomial time with unary `d` and
binary `(p, k, T, ζ₀, y)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerCRTInvEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ : α → ℕ} {y : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => primePowerCRTInvEvalResidues (d x) (p x) (k x) (T x) (ζ₀ x) (y x))
      enc (encList encNat) := by
  realize_ppt [primePowerCRTInvEvalResidues]

private theorem computableInPolyTime_slotIndexNat_bin {α : Type} {enc : α ↪ List Bool}
    {d col : α → ℕ} (row : ℕ)
    (hd : ComputableInPolyTime d enc encUnary)
    (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun x => slotIndexNat (d x) row (col x)) enc encNat := by
  realize_ppt [slotIndexNat]

private theorem computableInPolyTime_slotIndexNat_unary {α : Type} {enc : α ↪ List Bool}
    {d col : α → ℕ} (row : ℕ)
    (hd : ComputableInPolyTime d enc encUnary)
    (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun x => slotIndexNat (d x) row (col x)) enc encUnary := by
  refine (ComputableInPolyTime.binary_min_unary' hd
    (computableInPolyTime_slotIndexNat_bin row hd hcol)).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_eq_right ?_).symm
  unfold slotIndexNat
  split_ifs with hd0
  · simp
  · exact Nat.div_le_of_le_mul (Nat.mod_lt _ (by omega : 0 < 2 * d x)).le
  · exact Nat.div_le_of_le_mul (Nat.mod_lt _ (by omega : 0 < 2 * d x)).le

/-- `primePowerBatchDecodeResidues` is computable in uniform polynomial time with unary `d` and
binary `(p, k, T, ζ₀, a)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerBatchDecodeResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ : α → ℕ} {a : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => primePowerBatchDecodeResidues (d x) (p x) (k x) (T x) (ζ₀ x) (a x))
      enc encSlotMatrixResidues := by
  have hζ := computableInPolyTime_henselLiftRootResidue hp hk hT hζ₀
  have haz := computableInPolyTime_zipRangeNat hd ha
  have hrow (row : ℕ) : ComputableInPolyTime
      (fun x => (List.range (d x / 2)).map fun col =>
        primePowerEvalSlotResidue (T x) (henselLiftRootResidue (p x) (k x) (T x) (ζ₀ x))
          (slotIndexNat (d x) row col) ((a x).zip (List.range (d x))))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_primePowerEvalSlotResidue
        (hT.comp (ComputableInPolyTime.fst' .id'))
        (hζ.comp (ComputableInPolyTime.fst' .id'))
        (computableInPolyTime_slotIndexNat_bin row
          (hd.comp (ComputableInPolyTime.fst' .id')) (ComputableInPolyTime.snd' .id'))
        (haz.comp (ComputableInPolyTime.fst' .id')))
      .id' (ComputableInPolyTime.unary_range' (by realize_ppt))
  exact (hrow 0).prod (hrow 1)

/-- `primePowerBatchEncodeResidues` is computable in uniform polynomial time with unary `d` and
binary `(p, k, T, ζ₀, slots)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerBatchEncodeResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ : α → ℕ} {slots : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hslots : ComputableInPolyTime slots enc encSlotMatrixResidues) :
    ComputableInPolyTime
      (fun x => primePowerBatchEncodeResidues (d x) (p x) (k x) (T x) (ζ₀ x) (slots x))
      enc (encList encNat) := by
  realize_ppt [primePowerBatchEncodeResidues, slotIndexNat]

/-- `negacyclicEvalMatResidues` is computable in uniform polynomial time with unary `d` and binary
`(T, ζ)`. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicEvalMatResidues {α : Type} {enc : α ↪ List Bool}
    {d T ζ : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat) :
    ComputableInPolyTime (fun x => negacyclicEvalMatResidues (d x) (T x) (ζ x))
      enc encPolyVecResidues := by
  realize_ppt [negacyclicEvalMatResidues]

/-- `negacyclicInvEvalMatResidues` is computable in uniform polynomial time with unary `d` and
binary `(T, ζ, dInv)`. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicInvEvalMatResidues {α : Type} {enc : α ↪ List Bool}
    {d T ζ dInv : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hdInv : ComputableInPolyTime dInv enc encNat) :
    ComputableInPolyTime (fun x => negacyclicInvEvalMatResidues (d x) (T x) (ζ x) (dInv x))
      enc encPolyVecResidues := by
  realize_ppt [negacyclicInvEvalMatResidues]

private theorem computableInPolyTime_rotTake {α : Type} {enc : α ↪ List Bool}
    {β : Type} {encB : β ↪ List Bool}
    {d k : α → ℕ} {xs : α → List β}
    (hd : ComputableInPolyTime d enc encUnary)
    (hk : ComputableInPolyTime k enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime
      (fun x =>
        let t := (xs x).take (d x)
        let r := k x % t.length
        t.drop r ++ t.take r)
      enc (encList encB) := by
  have ht : ComputableInPolyTime (fun x => (xs x).take (d x)) enc (encList encB) := by
    realize_ppt
  have hr : ComputableInPolyTime
      (fun x => min (k x % ((xs x).take (d x)).length) (d x)) enc encUnary :=
    (ComputableInPolyTime.binary_min_unary' hd (by realize_ppt)).of_enc_eq fun x =>
      congrArg encUnary (Nat.min_comm _ _)
  refine (by realize_ppt : ComputableInPolyTime
    (fun x =>
      let t := (xs x).take (d x)
      let r := min (k x % t.length) (d x)
      t.drop r ++ t.take r) enc (encList encB)).of_enc_eq fun x => ?_
  refine congrArg (encList encB) ?_
  by_cases h0 : ((xs x).take (d x)).length = 0
  · simp [List.eq_nil_of_length_eq_zero h0]
  · have hle : k x % ((xs x).take (d x)).length ≤ d x := by
      refine (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le.trans ?_
      rw [List.length_take]
      exact Nat.min_le_left _ _
    dsimp only
    rw [Nat.min_eq_left hle]

private theorem computableInPolyTime_diagRow {α : Type} {enc : α ↪ List Bool}
    {d T j shift : α → ℕ} {M : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hT : ComputableInPolyTime T enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (hshift : ComputableInPolyTime shift enc encNat)
    (hM : ComputableInPolyTime M enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x =>
        let half := d x / 2
        let mt := (M x).take half
        let r := shift x % mt.length
        let rows := mt.drop r ++ mt.take r
        (rows.zip (List.range half)).map fun c =>
          let row := c.1.take half
          let s := (c.2 + j x) % row.length
          (row.drop s ++ row.take s).headD 0 % T x)
      enc (encList encNat) := by
  have hh : ComputableInPolyTime (fun x => d x / 2) enc encUnary := by realize_ppt
  have hpair := (ComputableInPolyTime.zip (encList encNat) encUnary).comp
    ((computableInPolyTime_rotTake hh hshift hM).prod (ComputableInPolyTime.unary_range' hh))
  have hrot := computableInPolyTime_rotTake
    (enc := encProd enc (encProd (encList encNat) encUnary))
    (hh.comp (ComputableInPolyTime.fst' .id'))
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' .id')))
      (hj.comp (ComputableInPolyTime.fst' .id')))
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' .id'))
  exact ComputableInPolyTime.mapWith
    (ComputableInPolyTime.binary_mod' ((ComputableInPolyTime.headD 0).comp hrot)
      (hT.comp (ComputableInPolyTime.fst' .id')))
    .id' hpair

/-- `primePowerDiagPolyResidues` is computable in uniform polynomial time with unary `d` and binary
`(p, k, T, ζ₀, n₁, i, j, M0, M1)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerDiagPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ n₁ i j : α → ℕ} {M0 M1 : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hn₁ : ComputableInPolyTime n₁ enc encNat)
    (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encNat)
    (hM0 : ComputableInPolyTime M0 enc encPolyVecResidues)
    (hM1 : ComputableInPolyTime M1 enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => primePowerDiagPolyResidues (d x) (p x) (k x) (T x) (ζ₀ x) (n₁ x) (i x) (j x)
        (M0 x) (M1 x))
      enc (encList encNat) := by
  have hsh : ComputableInPolyTime (fun x => d x / 2 - (i x * n₁ x) % (d x / 2)) enc encNat := by
    realize_ppt
  have hr0 := computableInPolyTime_diagRow hd hT hj hsh hM0
  have hr1 := computableInPolyTime_diagRow hd hT hj hsh hM1
  have henc := computableInPolyTime_primePowerBatchEncodeResidues hd hp hk hT hζ₀ (hr0.prod hr1)
  have hhalf : ComputableInPolyTime (fun x => d x / 2) enc encUnary := by realize_ppt
  exact ComputableInPolyTime.ite_decide
    (by realize_ppt : ComputableInPolyTime (fun x => decide (d x / 2 = 0)) enc encBool)
    (.const []) henc

/-- `primePowerDiagTablesResidues` is computable in uniform polynomial time with unary `d` and
binary `(p, k, T, ζ₀, n₁, n₂, A)`. -/
@[fun_prop]
theorem computableInPolyTime_primePowerDiagTablesResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ n₁ n₂ : α → ℕ} {A : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hn₁ : ComputableInPolyTime n₁ enc encNat)
    (hn₂ : ComputableInPolyTime n₂ enc encNat)
    (hA : ComputableInPolyTime A enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => primePowerDiagTablesResidues (d x) (p x) (k x) (T x) (ζ₀ x) (n₁ x) (n₂ x) (A x))
      enc encDiagTablePair := by
  have hh : ComputableInPolyTime (fun x => d x / 2) enc encUnary := by realize_ppt
  have hblk (r r' : ℕ) : ComputableInPolyTime
      (fun x => (List.range (d x / 2)).map fun c =>
        let aRow := (A x).getD (slotIndexNat (d x) r c) []
        (List.range (d x / 2)).map fun c' => aRow.getD (slotIndexNat (d x) r' c') 0)
      enc encPolyVecResidues := by
    have _ := computableInPolyTime_slotIndexNat_unary (enc := encProd (encProd enc (encList encNat))
      encUnary) r' (hd.comp (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' .id')))
      (ComputableInPolyTime.snd' .id')
    have _ := computableInPolyTime_slotIndexNat_unary (enc := encProd enc encUnary) r
      (hd.comp (ComputableInPolyTime.fst' .id')) (ComputableInPolyTime.snd' .id')
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.mapWith (by realize_ppt : ComputableInPolyTime
        (fun q : (α × List ℕ) × ℕ => q.1.2.getD (slotIndexNat (d q.1.1) r' q.2) 0)
        (encProd (encProd enc (encList encNat)) encUnary) encNat)
        ((ComputableInPolyTime.fst' .id').prod (by realize_ppt : ComputableInPolyTime
          (fun q : α × ℕ => (A q.1).getD (slotIndexNat (d q.1) r q.2) [])
          (encProd enc encUnary) (encList encNat)))
        (ComputableInPolyTime.unary_range' (hh.comp (ComputableInPolyTime.fst' .id'))))
      .id' (ComputableInPolyTime.unary_range' hh)
  have hmktab (b0 b1 : α → List (List ℕ))
      (hb0 : ComputableInPolyTime b0 enc encPolyVecResidues)
      (hb1 : ComputableInPolyTime b1 enc encPolyVecResidues) :
      ComputableInPolyTime
        (fun x => (List.range (min (n₂ x) (d x))).map fun i =>
          (List.range (min (n₁ x) (d x))).map fun j =>
            (primePowerDiagPolyResidues (d x) (p x) (k x) (T x) (ζ₀ x) (n₁ x) i j
              (b0 x) (b1 x)).map (valMinAbsResidue (T x)))
        enc (encList encIntPolyList) := by
    have hmu (f : α → ℕ) (hf : ComputableInPolyTime f enc encNat) :=
      (ComputableInPolyTime.binary_min_unary' hd hf).of_enc_eq fun x =>
        congrArg encUnary (Nat.min_comm _ _)
    have pf := ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (encIn := encProd (encProd enc encUnary) encUnary) .id')
    have _ := computableInPolyTime_primePowerDiagPolyResidues (hd.comp pf) (hp.comp pf)
      (hk.comp pf) (hT.comp pf) (hζ₀.comp pf) (hn₁.comp pf)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' .id')))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd' .id'))
      (hb0.comp pf) (hb1.comp pf)
    exact ComputableInPolyTime.mapWith
      (ComputableInPolyTime.mapWith (by realize_ppt : ComputableInPolyTime
        (fun q : (α × ℕ) × ℕ =>
          (primePowerDiagPolyResidues (d q.1.1) (p q.1.1) (k q.1.1) (T q.1.1) (ζ₀ q.1.1)
            (n₁ q.1.1) q.1.2 q.2 (b0 q.1.1) (b1 q.1.1)).map (valMinAbsResidue (T q.1.1)))
        (encProd (encProd enc encUnary) encUnary) (encList encIntBin)) .id'
        (ComputableInPolyTime.unary_range' ((hmu n₁ hn₁).comp (ComputableInPolyTime.fst' .id'))))
      .id' (ComputableInPolyTime.unary_range' (hmu n₂ hn₂))
  exact (hmktab _ _ (hblk 0 0) (hblk 1 1)).prod (hmktab _ _ (hblk 0 1) (hblk 1 0))

/-- `primePowerC2SDiagsResidues` is computable in uniform polynomial time with unary `d` and ALL of
`(p, k, T, ζ₀, n₁, n₂)` in binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_primePowerC2SDiagsResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ n₁ n₂ : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hn₁ : ComputableInPolyTime n₁ enc encNat)
    (hn₂ : ComputableInPolyTime n₂ enc encNat) :
    ComputableInPolyTime
      (fun x => primePowerC2SDiagsResidues (d x) (p x) (k x) (T x) (ζ₀ x) (n₁ x) (n₂ x))
      enc encDiagTablePair :=
  computableInPolyTime_primePowerDiagTablesResidues hd hp hk hT hζ₀ hn₁ hn₂
    (computableInPolyTime_negacyclicInvEvalMatResidues hd hT
      (computableInPolyTime_henselLiftRootResidue hp hk hT hζ₀)
      (computableInPolyTime_twoPowInvModResidue (ComputableInPolyTime.unary_to_binary.comp hd) hT))

/-- `primePowerS2CDiagsResidues` is computable in uniform polynomial time with unary `d` and ALL of
`(p, k, T, ζ₀, n₁, n₂)` in binary (`encNat`). -/
@[fun_prop]
theorem computableInPolyTime_primePowerS2CDiagsResidues {α : Type} {enc : α ↪ List Bool}
    {d p k T ζ₀ n₁ n₂ : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hζ₀ : ComputableInPolyTime ζ₀ enc encNat)
    (hn₁ : ComputableInPolyTime n₁ enc encNat)
    (hn₂ : ComputableInPolyTime n₂ enc encNat) :
    ComputableInPolyTime
      (fun x => primePowerS2CDiagsResidues (d x) (p x) (k x) (T x) (ζ₀ x) (n₁ x) (n₂ x))
      enc encDiagTablePair :=
  computableInPolyTime_primePowerDiagTablesResidues hd hp hk hT hζ₀ hn₁ hn₂
    (computableInPolyTime_negacyclicEvalMatResidues hd hT
      (computableInPolyTime_henselLiftRootResidue hp hk hT hζ₀))

/-! ### 4. Concrete Composite Prime-Power and Boundary Witnesses -/

-- Active composite prime-power witness (`m = 1, d = 2, p = 5, k = 2, T = 25, ζ₀ = 2`):
-- Fermat inversion `2 ^ 23 mod 25` fails, while Hensel lift gives `7` (`7 ^ 2 ≡ -1 mod 25`),
-- `twoPowInvModResidue 2 25 = 13`, and CRT, batching, and Vandermonde ops link via `*_eq`.
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let a : Negacyclic (ZMod (5 ^ 2)) (2 ^ 1) := Negacyclic.ofCoeffs ![1, 3]
    let y : Fin (2 ^ 1) → ZMod (5 ^ 2) := ![22, 5]
    let u : Fin 2 → Fin (2 ^ 1 / 2) → ZMod (5 ^ 2) := ![fun _ => 22, fun _ => 5]
    henselLiftRootResidue 5 2 25 2 = 7 ∧
    henselLiftRootResidue 5 2 25 2 = (henselLiftRoot 5 2 2).val ∧
    twoPowInvModResidue 2 25 = 13 ∧
    twoPowInvModResidue 2 25 = (twoPowInvMod 1 5 2).val ∧
    powMod 25 2 23 ≠ 13 ∧
    primePowerCRTEvalResidues 2 5 2 25 2 [1, 3] = [22, 5] ∧
    primePowerCRTEvalResidues 2 5 2 25 2 [1, 3] =
      List.ofFn (fun j => (primePowerCRTEquiv hp 2 hζ5 a j).val) ∧
    primePowerCRTInvEvalResidues 2 5 2 25 2 [22, 5] = [1, 3] ∧
    primePowerCRTInvEvalResidues 2 5 2 25 2 [22, 5] =
      polyResidues ((primePowerCRTEquiv hp 2 hζ5).symm y).coeffs ∧
    primePowerBatchDecodeResidues 2 5 2 25 2 [1, 3] = ([22], [5]) ∧
    primePowerBatchEncodeResidues 2 5 2 25 2 ([22], [5]) = [1, 3] ∧
    primePowerBatchEncodeResidues 2 5 2 25 2 ([22], [5]) =
      polyResidues ((primePowerBatchEquiv (m := 1) (by decide) hp 2 hζ5).symm u).coeffs ∧
    primePowerBatchDecodeResidues 2 5 2 25 2 [1, 3] =
      slotMatrixResidues (primePowerBatchEquiv (m := 1) (by decide) hp 2 hζ5 a) ∧
    negacyclicEvalMatResidues 2 25 7 = [[1, 7], [1, 18]] ∧
    negacyclicEvalMatResidues 2 25 7 =
      List.ofFn (fun j => List.ofFn fun i => (negacyclicEvalMat (m := 1) (7 : ZMod 25) j i).val) ∧
    negacyclicInvEvalMatResidues 2 25 7 13 = [[13, 13], [9, 16]] ∧
    negacyclicInvEvalMatResidues 2 25 7 13 = List.ofFn (fun i => List.ofFn fun j =>
      (negacyclicInvEvalMat (m := 1) (7 : ZMod 25) (13 : ZMod 25) i j).val) := by
  have hp : Odd 5 := by decide
  have hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
  have h7 : henselLiftRootResidue 5 2 25 2 = 7 := by decide
  have hinv5 : twoPowInvModResidue 2 25 = 13 := by
    rw [show (2 : ℕ) = 2 ^ 1 by decide, show (25 : ℕ) = 5 ^ 2 by decide,
      twoPowInvModResidue_eq 1 2 (by decide), twoPowInvMod,
      show (2 ^ 1 : ZMod (5 ^ 2)) = (2 : ZMod 25) by norm_num,
      ZMod.inv_eq_of_mul_eq_one 25 (2 : ZMod 25) 13 (by decide)]
    decide
  have hdec5 : primePowerBatchDecodeResidues 2 5 2 25 2 [1, 3] = ([22], [5]) := by decide
  have henc5 : primePowerBatchEncodeResidues 2 5 2 25 2 ([22], [5]) = [1, 3] := by
    rw [← hdec5]
    exact primePowerBatchEncodeResidues_decode (m := 1) (p := 5) (k := 2) (by decide) (fun _ => hp)
      2 (fun _ => hζ5) (Negacyclic.ofCoeffs ![1, 3])
  have hcrtInv : primePowerCRTInvEvalResidues 2 5 2 25 2 [22, 5] = [1, 3] := by
    dsimp only [primePowerCRTInvEvalResidues]
    rw [h7, hinv5]
    decide
  have ha_eq : polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1) (![1, 3] : Fin (2 ^ 1) →
      ZMod (5 ^ 2))).coeffs = [1, 3] := by decide
  have hy_eq : List.ofFn (fun j : Fin (2 ^ 1) => ((![22, 5] : Fin (2 ^ 1) → ZMod (5 ^ 2)) j).val) =
      [22, 5] := by decide
  have hu_eq : slotMatrixResidues (m := 1)
      (![fun _ => (22 : ZMod (5 ^ 2)), fun _ => (5 : ZMod (5 ^ 2))]) = ([22], [5]) := by decide
  have hcrtEq := primePowerCRTEvalResidues_eq (m := 1) (p := 5) (k := 2) hp 2 hζ5
    (Negacyclic.ofCoeffs ![1, 3])
  have hcrtInvEq := primePowerCRTInvEvalResidues_eq (m := 1) (p := 5) (k := 2) hp 2 hζ5 ![22, 5]
  have hencEq := primePowerBatchEncodeResidues_eq (m := 1) (p := 5) (k := 2) (by decide) hp 2 hζ5
    ![fun _ => 22, fun _ => 5]
  have hdecEq := primePowerBatchDecodeResidues_eq (m := 1) (p := 5) (k := 2) (by decide) hp 2 hζ5
    (Negacyclic.ofCoeffs ![1, 3])
  rw [ha_eq] at hcrtEq hdecEq
  rw [hy_eq] at hcrtInvEq
  rw [hu_eq] at hencEq
  exact ⟨h7, henselLiftRootResidue_eq (by decide) 2,
    hinv5, twoPowInvModResidue_eq 1 2 (p := 5) (by decide), by decide,
    by decide, hcrtEq, hcrtInv, hcrtInvEq, hdec5, henc5, hencEq, hdecEq,
    by decide, negacyclicEvalMatResidues_eq (m := 1) (T := 25) (by decide) (7 : ZMod 25),
    by decide,
    negacyclicInvEvalMatResidues_eq (m := 1) (T := 25) (by decide) (7 : ZMod 25) (13 : ZMod 25)⟩

-- Active composite prime-power diagonal witness (`m = 1, d = 2, p = 5, k = 2, T = 25, ζ₀ = 2,`
-- `n₁ = n₂ = 1`): pins `diagPoly`, `C2S`, and `S2C` tables and links all three via `*_eq`.
private example :
    let hp : Odd 5 := by decide
    let hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
    let M : Fin 2 → Matrix (Fin (2 ^ 1 / 2)) (Fin (2 ^ 1 / 2)) (ZMod (5 ^ 2)) :=
      ![Matrix.of fun _ _ => 3, Matrix.of fun _ _ => 11]
    let Mc := slotBlockMat (m := 1) (by decide)
      (negacyclicInvEvalMat (henselLiftRoot 5 2 2) (twoPowInvMod 1 5 2))
    let Ms := slotBlockMat (m := 1) (by decide) (negacyclicEvalMat (henselLiftRoot 5 2 2))
    primePowerDiagPolyResidues 2 5 2 25 2 1 0 0 [[3]] [[11]] = [7, 3] ∧
    primePowerDiagPolyResidues 2 5 2 25 2 1 0 0 [[3]] [[11]] =
      polyResidues (primePowerDiagPoly (m := 1) (by decide) hp 2 hζ5 1 0 0 M).coeffs ∧
    primePowerC2SDiagsResidues 2 5 2 25 2 1 1 = ([[[2, -2]]], [[[11, 11]]]) ∧
    primePowerC2SDiagsResidues 2 5 2 25 2 1 1 =
      (List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 => List.ofFn (centerLiftPoly
        (primePowerDiagPoly (m := 1) (by decide) hp 2 hζ5 1 i.val j.val (fun r => Mc r r))).coeffs,
       List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 => List.ofFn (centerLiftPoly
        (primePowerDiagPoly (m := 1) (by decide) hp 2 hζ5 1 i.val j.val
          (fun r => Mc r r.rev))).coeffs) ∧
    primePowerS2CDiagsResidues 2 5 2 25 2 1 1 = ([[[-3, -3]]], [[[4, 4]]]) ∧
    primePowerS2CDiagsResidues 2 5 2 25 2 1 1 =
      (List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 => List.ofFn (centerLiftPoly
        (primePowerDiagPoly (m := 1) (by decide) hp 2 hζ5 1 i.val j.val (fun r => Ms r r))).coeffs,
       List.ofFn fun i : Fin 1 => List.ofFn fun j : Fin 1 => List.ofFn (centerLiftPoly
        (primePowerDiagPoly (m := 1) (by decide) hp 2 hζ5 1 i.val j.val
          (fun r => Ms r r.rev))).coeffs) := by
  have hp : Odd 5 := by decide
  have hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
  have h7 : henselLiftRootResidue 5 2 25 2 = 7 := by decide
  have hinv5 : twoPowInvModResidue 2 25 = 13 := by
    rw [show (2 : ℕ) = 2 ^ 1 by decide, show (25 : ℕ) = 5 ^ 2 by decide,
      twoPowInvModResidue_eq 1 2 (by decide), twoPowInvMod,
      show (2 ^ 1 : ZMod (5 ^ 2)) = (2 : ZMod 25) by norm_num,
      ZMod.inv_eq_of_mul_eq_one 25 (2 : ZMod 25) 13 (by decide)]
    decide
  have hdiagVal : primePowerDiagPolyResidues 2 5 2 25 2 1 0 0 [[3]] [[11]] = [7, 3] := by
    dsimp only [primePowerDiagPolyResidues, primePowerBatchEncodeResidues,
      primePowerCRTInvEvalResidues]
    rw [h7, hinv5]
    decide
  have hc2s : primePowerC2SDiagsResidues 2 5 2 25 2 1 1 = ([[[2, -2]]], [[[11, 11]]]) := by
    dsimp only [primePowerC2SDiagsResidues, primePowerDiagTablesResidues,
      primePowerDiagPolyResidues, primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues]
    rw [h7, hinv5]
    decide
  have hs2c : primePowerS2CDiagsResidues 2 5 2 25 2 1 1 = ([[[-3, -3]]], [[[4, 4]]]) := by
    dsimp only [primePowerS2CDiagsResidues, primePowerDiagTablesResidues,
      primePowerDiagPolyResidues, primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues]
    rw [h7, hinv5]
    decide
  have hdiagEq := primePowerDiagPolyResidues_eq (m := 1) (p := 5) (k := 2) (by decide) hp 2 hζ5
    1 0 0 ![Matrix.of fun _ _ => 3, Matrix.of fun _ _ => 11]
  have hc2sEq := primePowerC2SDiagsResidues_eq (m := 1) (p := 5) (k := 2) (n₁ := 1) (n₂ := 1)
    (by decide) hp 2 hζ5 (by decide) (by decide)
  have hs2cEq := primePowerS2CDiagsResidues_eq (m := 1) (p := 5) (k := 2) (n₁ := 1) (n₂ := 1)
    (by decide) hp 2 hζ5 (by decide) (by decide)
  exact ⟨hdiagVal, hdiagEq, hc2s, hc2sEq, hs2c, hs2cEq⟩

-- Active composite prime-power BSGS witness (`m = 2, d = 4, p = 17, k = 2, T = 289, ζ₀ = 2,`
-- `n₁ = 1, n₂ = 2`): pins concrete computed outputs AND exercises `i = 1` nonzero shift
-- `shift = half - (i * n₁) % half = 1`, linked to `primePowerDiagPoly` via `*_eq`.
private example :
    let hp : Odd 17 := by decide
    let hζ17 : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
    let a : Negacyclic (ZMod (17 ^ 2)) (2 ^ 2) := Negacyclic.ofCoeffs ![1, 2, 3, 5]
    let Mc := slotBlockMat (m := 2) (by decide)
      (negacyclicInvEvalMat (henselLiftRoot 17 2 2) (twoPowInvMod 2 17 2))
    let Ms := slotBlockMat (m := 2) (by decide) (negacyclicEvalMat (henselLiftRoot 17 2 2))
    henselLiftRootResidue 17 2 289 2 = 155 ∧
    twoPowInvModResidue 4 289 = 217 ∧
    primePowerCRTEvalResidues 4 17 2 289 2 [1, 2, 3, 5] = [108, 15, 122, 48] ∧
    primePowerBatchDecodeResidues 4 17 2 289 2 [1, 2, 3, 5] = ([108, 122], [48, 15]) ∧
    primePowerBatchDecodeResidues 4 17 2 289 2 [1, 2, 3, 5] =
      slotMatrixResidues (primePowerBatchEquiv (m := 2) (by decide) hp 2 hζ17 a) ∧
    primePowerBatchEncodeResidues 4 17 2 289 2 ([108, 122], [48, 15]) = [1, 2, 3, 5] ∧
    primePowerC2SDiagsResidues 4 17 2 289 2 1 2 =
      ([[[31, -31, -19, -19]], [[-144, 144, -22, -22]]],
       [[[108, -55, -55, 108]], [[-67, -58, -58, -67]]]) ∧
    primePowerC2SDiagsResidues 4 17 2 289 2 1 2 =
      (List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 1 =>
        List.ofFn (centerLiftPoly
          (primePowerDiagPoly (m := 2) (by decide) hp 2 hζ17 1 i.val j.val
            (fun r => Mc r r))).coeffs,
       List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 1 =>
        List.ofFn (centerLiftPoly
          (primePowerDiagPoly (m := 2) (by decide) hp 2 hζ17 1 i.val j.val
            (fun r => Mc r r.rev))).coeffs) ∧
    primePowerS2CDiagsResidues 4 17 2 289 2 1 2 =
      ([[[143, 69, 69, 143]], [[21, -57, 57, -21]]],
       [[[124, 76, 76, 124]], [[2, -88, 88, -2]]]) ∧
    primePowerS2CDiagsResidues 4 17 2 289 2 1 2 =
      (List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 1 =>
        List.ofFn (centerLiftPoly
          (primePowerDiagPoly (m := 2) (by decide) hp 2 hζ17 1 i.val j.val
            (fun r => Ms r r))).coeffs,
       List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 1 =>
        List.ofFn (centerLiftPoly
          (primePowerDiagPoly (m := 2) (by decide) hp 2 hζ17 1 i.val j.val
            (fun r => Ms r r.rev))).coeffs) := by
  have hp : Odd 17 := by decide
  have hζ17 : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide
  have h155 : henselLiftRootResidue 17 2 289 2 = 155 := by decide
  have h217 : twoPowInvModResidue 4 289 = 217 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, show (289 : ℕ) = 17 ^ 2 by decide,
      twoPowInvModResidue_eq 2 2 (by decide), twoPowInvMod,
      show (2 ^ 2 : ZMod (17 ^ 2)) = (4 : ZMod 289) by norm_num,
      ZMod.inv_eq_of_mul_eq_one 289 (4 : ZMod 289) 217 (by decide)]
    decide
  have hcrt : primePowerCRTEvalResidues 4 17 2 289 2 [1, 2, 3, 5] = [108, 15, 122, 48] := by
    dsimp only [primePowerCRTEvalResidues]
    rw [h155]
    decide
  have hdec : primePowerBatchDecodeResidues 4 17 2 289 2 [1, 2, 3, 5] = ([108, 122], [48, 15]) := by
    dsimp only [primePowerBatchDecodeResidues]
    rw [h155]
    decide
  have henc : primePowerBatchEncodeResidues 4 17 2 289 2 ([108, 122], [48, 15]) = [1, 2, 3, 5] := by
    rw [← hdec]
    exact primePowerBatchEncodeResidues_decode (m := 2) (p := 17) (k := 2) (by decide)
      (fun _ => hp) 2 (fun _ => hζ17) (Negacyclic.ofCoeffs ![1, 2, 3, 5])
  have hc2s : primePowerC2SDiagsResidues 4 17 2 289 2 1 2 =
      ([[[31, -31, -19, -19]], [[-144, 144, -22, -22]]],
       [[[108, -55, -55, 108]], [[-67, -58, -58, -67]]]) := by
    dsimp only [primePowerC2SDiagsResidues, primePowerDiagTablesResidues,
      primePowerDiagPolyResidues, primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues]
    rw [h155, h217]
    decide
  have hs2c : primePowerS2CDiagsResidues 4 17 2 289 2 1 2 =
      ([[[143, 69, 69, 143]], [[21, -57, 57, -21]]],
       [[[124, 76, 76, 124]], [[2, -88, 88, -2]]]) := by
    dsimp only [primePowerS2CDiagsResidues, primePowerDiagTablesResidues,
      primePowerDiagPolyResidues, primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues]
    rw [h155, h217]
    decide
  refine ⟨h155, h217, hcrt, hdec,
    primePowerBatchDecodeResidues_eq (by decide) hp 2 hζ17 (Negacyclic.ofCoeffs ![1, 2, 3, 5]),
    henc, hc2s, primePowerC2SDiagsResidues_eq (by decide) hp 2 hζ17 (by decide) (by decide),
    hs2c, primePowerS2CDiagsResidues_eq (by decide) hp 2 hζ17 (by decide) (by decide)⟩

-- Boundary collapses (`k = 0`, `k = 1`, `p = 1`, non-coprime `p = 2`, `m = 0, T = 0`, `p ^ k = 1`,
-- `d = 0`, `n₁ = 0`, `n₂ = 0`) and concrete `≠` separations for kept guards.
private example :
    henselLiftRootResidue 5 0 1 2 = (henselLiftRoot 5 0 2).val ∧
    henselLiftRootResidue 5 1 5 2 = (henselLiftRoot 5 1 2).val ∧
    henselLiftRootResidue 1 3 1 0 = (henselLiftRoot 1 3 0).val ∧
    twoPowInvModResidue 2 1 = (twoPowInvMod 1 1 3).val ∧
    twoPowInvModResidue 2 4 = (twoPowInvMod 1 2 2).val ∧
    negacyclicEvalMatResidues (2 ^ 0) 0 (0 : ZMod 0).val =
      List.ofFn (fun j => List.ofFn fun i => (negacyclicEvalMat (m := 0) (0 : ZMod 0) j i).val) ∧
    primePowerBatchDecodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
      (primePowerBatchEncodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
        (slotMatrixResidues (m := 1) (fun _ _ => (0 : ZMod (3 ^ 0))))) =
      slotMatrixResidues (m := 1) (fun _ _ => (0 : ZMod (3 ^ 0))) ∧
    primePowerBatchEncodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
      (primePowerBatchDecodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
        (polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1) (fun _ => (0 : ZMod (3 ^ 0)))).coeffs)) =
      polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1) (fun _ => (0 : ZMod (3 ^ 0)))).coeffs ∧
    primePowerC2SDiagsResidues 2 5 2 25 2 0 1 = ([[]], [[]]) ∧
    primePowerC2SDiagsResidues 2 5 2 25 2 3 0 = ([], []) ∧
    primePowerS2CDiagsResidues 2 5 2 25 2 3 0 = ([], []) ∧
    primePowerBatchEncodeResidues 0 5 2 25 2 ([], []) = [] ∧
    negacyclicInvEvalRingResidues 2 0 1 1 [1, 2] = [] := by
  have hp5 : Odd 5 := by decide
  have hζ5 : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide
  have hdec1 : primePowerBatchDecodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
      (primePowerBatchEncodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
        (slotMatrixResidues (m := 1) (fun _ _ => (0 : ZMod (3 ^ 0))))) =
      slotMatrixResidues (m := 1) (fun _ _ => (0 : ZMod (3 ^ 0))) :=
    primePowerBatchDecodeResidues_encode (fun _ h => absurd rfl h) 1 (fun _ h => absurd rfl h) _
  have henc1 : primePowerBatchEncodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
      (primePowerBatchDecodeResidues (2 ^ 1) 3 0 (3 ^ 0) (1 : ZMod 3).val
        (polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1) (fun _ => (0 : ZMod (3 ^ 0)))).coeffs)) =
      polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1) (fun _ => (0 : ZMod (3 ^ 0)))).coeffs :=
    primePowerBatchEncodeResidues_decode (by decide) (fun h => absurd rfl h) 1
      (fun h => absurd rfl h) _
  have hc2s0 : primePowerC2SDiagsResidues 2 5 2 25 2 0 1 = ([[]], [[]]) := by
    change primePowerC2SDiagsResidues (2 ^ 1) 5 2 (5 ^ 2) (2 : ZMod 5).val 0 1 = _
    rw [primePowerC2SDiagsResidues_eq (by decide) hp5 2 hζ5 (by decide) (by decide)]
    simp
  have hc2s_n2 : primePowerC2SDiagsResidues 2 5 2 25 2 3 0 = ([], []) := by
    change primePowerC2SDiagsResidues (2 ^ 1) 5 2 (5 ^ 2) (2 : ZMod 5).val 3 0 = _
    rw [primePowerC2SDiagsResidues_eq (by decide) hp5 2 hζ5 (by decide) (by decide)]
    simp
  have hs2c_n2 : primePowerS2CDiagsResidues 2 5 2 25 2 3 0 = ([], []) := by
    change primePowerS2CDiagsResidues (2 ^ 1) 5 2 (5 ^ 2) (2 : ZMod 5).val 3 0 = _
    rw [primePowerS2CDiagsResidues_eq (by decide) hp5 2 hζ5 (by decide) (by decide)]
    simp
  exact ⟨henselLiftRootResidue_eq (by decide) 2,
    henselLiftRootResidue_eq (by decide) 2,
    henselLiftRootResidue_eq (by decide) 0,
    twoPowInvModResidue_eq 1 3 (p := 1) (by decide),
    twoPowInvModResidue_eq 1 2 (p := 2) (by decide),
    negacyclicEvalMatResidues_eq (by decide) (0 : ZMod 0),
    hdec1, henc1, hc2s0, hc2s_n2, hs2c_n2, by decide, by decide⟩

-- Concrete `≠` separations for every kept guard across all 16 semantic `*_eq` / round-trip lemmas.
private example :
    henselLiftRootResidue 0 1 (0 ^ 1) (1 : ZMod 0).val ≠ (henselLiftRoot 0 1 (1 : ZMod 0)).val ∧
    twoPowInvModResidue (2 ^ 0) (0 ^ 1) ≠ (twoPowInvMod 0 0 1).val ∧
    negacyclicInvEvalRingResidues (2 ^ 0) 0 0 0 [0] ≠
      polyResidues (negacyclicInvEvalRing (m := 0) (0 : ZMod 0) 0 (fun _ => 0)).coeffs ∧
    primePowerEvalSlotResidue 0 (0 : ZMod 0).val (0 : Fin (2 ^ 1)).val
        ((polyResidues (Negacyclic.ofCoeffs (n := 2 ^ 1)
          (![1, 1] : Fin (2 ^ 1) → ZMod 0)).coeffs).zip (List.range (2 ^ 1))) ≠
      (∑ i : Fin (2 ^ 1), (![1, 1] : Fin (2 ^ 1) → ZMod 0) i *
        ((0 : ZMod 0) ^ (2 * (0 : Fin (2 ^ 1)).val + 1)) ^ i.val).val ∧
    negacyclicEvalMatResidues (2 ^ 1) 0 (0 : ZMod 0).val ≠
      List.ofFn (fun j => List.ofFn fun i => (negacyclicEvalMat (m := 1) (0 : ZMod 0) j i).val) ∧
    negacyclicInvEvalMatResidues (2 ^ 0) 0 (0 : ZMod 0).val (0 : ZMod 0).val ≠
      List.ofFn (fun i => List.ofFn fun j =>
        (negacyclicInvEvalMat (m := 0) (0 : ZMod 0) 0 i j).val) ∧
    primePowerBatchDecodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val
      (primePowerBatchEncodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val ([1], [0])) ≠
        ([1], [0]) ∧
    primePowerBatchDecodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val
      (primePowerBatchEncodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val ([1], [0])) ≠
        ([1], [0]) ∧
    primePowerBatchEncodeResidues (2 ^ 0) 5 2 25 2
      (primePowerBatchDecodeResidues (2 ^ 0) 5 2 25 2 [1]) ≠ [1] ∧
    primePowerBatchEncodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val
      (primePowerBatchDecodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val [0, 1]) ≠ [0, 1] ∧
    primePowerBatchEncodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val
      (primePowerBatchDecodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val [0, 1]) ≠ [0, 1] ∧
    ((primePowerC2SDiagsResidues 2 5 2 25 2 3 1).1.headD []).length ≠ 3 ∧
    (primePowerS2CDiagsResidues 2 5 2 25 2 1 3).1.length ≠ 3 := by
  have hsep_p : twoPowInvModResidue (2 ^ 0) (0 ^ 1) ≠ (twoPowInvMod 0 0 1).val := by
    have h0 : twoPowInvModResidue (2 ^ 0) (0 ^ 1) = 0 :=
      Nat.le_zero.mp ((BinaryGcd.modInv_le _ _).trans_eq (by decide))
    rw [h0]
    decide
  have hinv2 : twoPowInvModResidue 2 2 = 0 := by
    rw [show (2 : ℕ) = 2 ^ 1 by decide, twoPowInvModResidue_eq 1 1 (p := 2) (by decide),
      twoPowInvMod, show (2 ^ 1 : ZMod (2 ^ 1)) = 0 by decide, ZMod.inv_zero]
    decide
  have hdec_odd : primePowerBatchDecodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val
      (primePowerBatchEncodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val ([1], [0])) ≠
        ([1], [0]) := by
    dsimp only [primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues,
      primePowerBatchDecodeResidues]
    rw [show twoPowInvModResidue (2 ^ 1) (2 ^ 1) = 0 from hinv2]
    decide
  have henc_odd : primePowerBatchEncodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val
      (primePowerBatchDecodeResidues (2 ^ 1) 2 1 (2 ^ 1) (1 : ZMod 2).val [0, 1]) ≠ [0, 1] := by
    dsimp only [primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues,
      primePowerBatchDecodeResidues]
    rw [show twoPowInvModResidue (2 ^ 1) (2 ^ 1) = 0 from hinv2]
    decide
  have hinv3 : twoPowInvModResidue 2 3 = 2 := by
    rw [show (2 : ℕ) = 2 ^ 1 by decide, show (3 : ℕ) = 3 ^ 1 by decide,
      twoPowInvModResidue_eq 1 1 (by decide), twoPowInvMod,
      show (2 ^ 1 : ZMod (3 ^ 1)) = (2 : ZMod 3) by norm_num,
      ZMod.inv_eq_of_mul_eq_one 3 (2 : ZMod 3) 2 (by decide)]
    decide
  have hdec_z0 : primePowerBatchDecodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val
      (primePowerBatchEncodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val ([1], [0])) ≠
        ([1], [0]) := by
    dsimp only [primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues,
      primePowerBatchDecodeResidues]
    rw [show twoPowInvModResidue (2 ^ 1) (3 ^ 1) = 2 from hinv3]
    decide
  have henc_z0 : primePowerBatchEncodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val
      (primePowerBatchDecodeResidues (2 ^ 1) 3 1 (3 ^ 1) (0 : ZMod 3).val [0, 1]) ≠ [0, 1] := by
    dsimp only [primePowerBatchEncodeResidues, primePowerCRTInvEvalResidues,
      primePowerBatchDecodeResidues]
    rw [show twoPowInvModResidue (2 ^ 1) (3 ^ 1) = 2 from hinv3]
    decide
  exact ⟨by decide, hsep_p, by decide, by decide, by decide, by decide,
    hdec_odd, hdec_z0, by decide, henc_odd, henc_z0,
    by simp [primePowerC2SDiagsResidues, primePowerDiagTablesResidues],
    by simp [primePowerS2CDiagsResidues, primePowerDiagTablesResidues]⟩

end Cslib.Crypto.RLWE
