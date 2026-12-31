/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BSGSLinear
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.OpsNative
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.TotalSums

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key BSGS Linear Maps and Total Sums

Provides full-input polynomial-time native residue-list realizations, semantic equivalences under
zero-collapse guards, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses,
and active/boundary/guard-separation witnesses for the multi-key Galois rotation step, baby-step /
giant-step (BSGS) diagonal linear transform, and log-depth doubling rotate-and-sum operations in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TotalSums.lean` (background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012],
[GentryHaleviSmart2012b], and [SmartVercauteren2014]):

1. **Core multi-key linear and aggregation operations** (`mkRotStepResidues`,
   `mkBsgsDiagResidues`, `mkTotalSumsCtResidues`, `mkTotalSumResidues`): reuses
   `mkAutomorphKeySwitchResidues`, `mkAddResidues`, `mkMulConstResidues`, and `powMod`.
   `mkBsgsDiagResidues` computes the `n₁ = babyKeys.length` baby steps once and accumulates
   componentwise sums via `addResidues` folds; `mkTotalSumsCtResidues` tracks the Galois exponent
   by repeated squaring modulo `2 * d` so every intermediate value stays bounded.
2. **End-to-end linear and total-sums decryption pipelines** (`mkRotStepBGVDecryptResidues`,
   `mkBsgsDiagCombineResidues`, `mkBsgsDiagBFVDecryptResidues`, `mkBsgsDiagBGVDecryptResidues`,
   `mkTotalSumsCombineResidues`, `mkTotalSumBFVDecryptResidues`, `mkTotalSumBGVDecryptResidues`):
   composes the core operations with `mkPartialsZip`, `mkCombineResidues`,
   `mkBFVDecryptResidues`, and `mkBGVDecryptResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`.

## Scope

All native definitions are computable and reuse `MKCtResidues`, `encMKCtResidues`,
`encKeySwitchKeyResidues`, and `encIntPolyList`, and define `encMKRotKeyTable` for key tables.
Only the ring degree `d` uses unary `encUnary`; party counts `n`, step counts `n₁`, `n₂`, and `k`,
and ring exponent `m` are derived from list lengths (no unary `n`, `n₁`, `n₂`, `k`, or `m`), while
all moduli (`t`, `q`), scale `η`, gadget parameters (`b`, `ℓ`), shift `r`, keys, integer diagonals,
ciphertexts, shares, and smudging noise lists use binary encodings (`encNat` / `encIntBin`).
Missing diagonal rows and entries are right-padded with `[]`.

Two semantic equivalences hold unconditionally for all `m, n, n₁, n₂, t, q, b, ℓ` (including
`q = 0`, `t ∈ {0, 1}`, `m = 0`, `n = 0`): `mkBsgsDiagBFVDecryptResidues_eq` and
`mkTotalSumBFVDecryptResidues_eq`. The remaining nine carry zero-collapse `0 < q` guards:
* `mkRotStepResidues_eq`:
  `r ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1)) → 0 < q`.
* `mkBsgsDiagResidues_eq`: `n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.
* `mkTotalSumsCtResidues_eq`: `k ≠ 0 → 0 < q`.
* `mkTotalSumResidues_eq`: `((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ 0 < m) → 0 < q`.
* `mkRotStepBGVDecryptResidues_eq`:
  `t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ r = 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨`
  `(r ≠ 0 ∧ 1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1) ∨ 2 < t) → 0 < q`.
* `mkBsgsDiagCombineResidues_eq`: `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`.
* `mkBsgsDiagBGVDecryptResidues_eq`: `t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q`.
* `mkTotalSumsCombineResidues_eq`: `(k ≠ 0 ∨ n ≠ 0) → 0 < q`.
* `mkTotalSumBGVDecryptResidues_eq`: `t ≠ 1 → (n ≠ 0 ∨ 0 < m ∨ 2 < t) → 0 < q`.

Noise bounds, CRT slot batching correctness, smudging simulation, and computational security
reductions live in `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BSGSLinear.lean` and
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/TotalSums.lean`. Headline theorems are
registered in `CslibFrontierResults.Entries.MultiKeyBSGSLinearNative`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.encMKRotKeyTable`: binary encoding of a table of per-party
  key-switching keys (`encList (encList encKeySwitchKeyResidues)`).
* `Cslib.Crypto.RLWE.MultiKey.mkRotStepResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumResidues`: native residue-list realizations of `mkRotStep`,
  `mkBsgsDiag`, `mkTotalSumsCt`, and `mkTotalSum`.
* `Cslib.Crypto.RLWE.MultiKey.mkRotStepBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBGVDecryptResidues`: end-to-end native multi-key linear
  and total-sums partial-decryption / decryption pipelines.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkRotStepResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCtResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkRotStepBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBsgsDiagBGVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumsCombineResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBFVDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkTotalSumBGVDecryptResidues_eq`: semantic equivalences on canonical
  residue projections under zero-collapse guards.
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRotStepResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBsgsDiagResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTotalSumsCtResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTotalSumResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkRotStepBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBsgsDiagCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBsgsDiagBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBsgsDiagBGVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTotalSumsCombineResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTotalSumBFVDecryptResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkTotalSumBGVDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS vol. 7237,
  pp. 465–482, Springer, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS vol. 7417,
  pp. 850–867, Springer, 2012.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography, 71(1), pp. 57–81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Multi-Key Linear, Total-Sums, and Decrypt Pipeline Operations -/

/-- Binary encoding of a table of per-party key-switching keys, used for baby-step,
giant-step, and doubling rotation key families. -/
abbrev encMKRotKeyTable : List (List (List (List ℕ × List ℕ))) ↪ List Bool :=
  encList (encList encKeySwitchKeyResidues)

/-- Native residue-list realization of `mkRotStep`, returning `ct` unchanged when `r = 0` and
applying `mkAutomorphKeySwitchResidues` at exponent `powMod (2 * d) 5 r` when `r ≠ 0`. -/
@[expose] def mkRotStepResidues (d q b ℓ r : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct : MKCtResidues) : MKCtResidues :=
  if r = 0 then ct
  else mkAutomorphKeySwitchResidues d q b ℓ (powMod (2 * d) 5 r) rotKeys ct

/-- Native residue-list realization of `mkBsgsDiag`. Short-circuits to the zero ciphertext when
`babyKeys = []`; otherwise computes the `n₁ = babyKeys.length` baby steps once, sums modulo-`q`
diagonal products componentwise for each giant step using linear `zip` with `[]` right-padding,
applies giant-step rotation `i * n₁`, and sums the giant-step ciphertexts componentwise. -/
@[expose] def mkBsgsDiagResidues (d q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List (List ℤ))) (ct : MKCtResidues) : MKCtResidues :=
  let n₁ := babyKeys.length
  let n := ct.masks.length
  let zero := List.replicate d 0
  if n₁ = 0 then ⟨List.replicate n zero, zero⟩
  else
    let baby := ((List.range n₁).zip babyKeys).map fun (j, bKey) =>
      mkRotStepResidues d q b ℓ j bKey ct
    let diagRows := diagPts ++ List.replicate (giantKeys.length - diagPts.length) []
    let giants := ((List.range giantKeys.length).zip (giantKeys.zip diagRows)).map
      fun (i, gKey, row) =>
        let rowPad := row ++ List.replicate (n₁ - row.length) []
        let terms := (baby.zip rowPad).map fun (bCt, diag) =>
          let c_ij := diag.map fun c => (c % (q : ℤ)).toNat
          mkMulConstResidues d q c_ij bCt
        let inner : MKCtResidues :=
          ⟨(terms.map MKCtResidues.masks).foldl
              (fun acc r => (acc.zip r).map fun (x, y) => addResidues q x y)
              (List.replicate n zero),
            (terms.map MKCtResidues.body).foldl (addResidues q) zero⟩
        mkRotStepResidues d q b ℓ (i * n₁) gKey inner
    ⟨(giants.map MKCtResidues.masks).foldl
        (fun acc r => (acc.zip r).map fun (x, y) => addResidues q x y)
        (List.replicate n zero),
      (giants.map MKCtResidues.body).foldl (addResidues q) zero⟩

/-- Native residue-list realization of `mkTotalSumsCt`, returning `ct` when `q = 0` and otherwise
folding over `rotKeys` while updating the Galois exponent by repeated squaring modulo `2 * d`
(initialized at `0` when `d = 0`). -/
@[expose] def mkTotalSumsCtResidues (d q b ℓ : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ)))) (ct : MKCtResidues) : MKCtResidues :=
  if q = 0 then ct
  else
    let initExp := if d = 0 then 0 else 5 % (2 * d)
    (rotKeys.foldl (fun (acc : MKCtResidues × ℕ) ksks =>
      let next := mkAddResidues q acc.1 (mkAutomorphKeySwitchResidues d q b ℓ acc.2 ksks acc.1)
      (next, (acc.2 * acc.2) % (2 * d))) (ct, initExp)).1

/-- Native residue-list realization of `mkTotalSum`: runs `mkTotalSumsCtResidues` and adds one
conjugation row-swap `mkAutomorphKeySwitchResidues` at exponent `2 * d - 1`. -/
@[expose] def mkTotalSumResidues (d q b ℓ : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ))))
    (swapKey : List (List (List ℕ × List ℕ))) (ct : MKCtResidues) : MKCtResidues :=
  let rs := mkTotalSumsCtResidues d q b ℓ rotKeys ct
  mkAddResidues q rs (mkAutomorphKeySwitchResidues d q b ℓ (2 * d - 1) swapKey rs)

/-- End-to-end native multi-key BGV rotation-and-decrypt pipeline: `mkRotStepResidues`,
`mkPartialsZip` (`η = t`), and `mkBGVDecryptResidues`. -/
@[expose] def mkRotStepBGVDecryptResidues (d t q b ℓ r : ℕ)
    (rotKeys : List (List (List ℕ × List ℕ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let rot := mkRotStepResidues d q b ℓ r rotKeys ct
  mkBGVDecryptResidues d t q rot (mkPartialsZip d q t rot s e_sm)

/-- End-to-end native multi-key BSGS diagonal transform followed by `η`-scaled partial decryption
and `mkCombineResidues`. -/
@[expose] def mkBsgsDiagCombineResidues (d q η b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let lin := mkBsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct
  mkCombineResidues d q lin (mkPartialsZip d q η lin s e_sm)

/-- End-to-end native multi-key BFV BSGS diagonal transform and distributed decryption. -/
@[expose] def mkBsgsDiagBFVDecryptResidues (d t q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let lin := mkBsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct
  mkBFVDecryptResidues d t q lin (mkPartialsZip d q 1 lin s e_sm)

/-- End-to-end native multi-key BGV BSGS diagonal transform and distributed decryption. -/
@[expose] def mkBsgsDiagBGVDecryptResidues (d t q b ℓ : ℕ)
    (babyKeys giantKeys : List (List (List (List ℕ × List ℕ))))
    (diagPts : List (List (List ℤ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let lin := mkBsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct
  mkBGVDecryptResidues d t q lin (mkPartialsZip d q t lin s e_sm)

/-- End-to-end native multi-key doubling rotate-and-sum followed by `η`-scaled partial decryption
and `mkCombineResidues`. -/
@[expose] def mkTotalSumsCombineResidues (d q η b ℓ : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ)))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let rs := mkTotalSumsCtResidues d q b ℓ rotKeys ct
  mkCombineResidues d q rs (mkPartialsZip d q η rs s e_sm)

/-- End-to-end native multi-key BFV total-sum evaluation and distributed decryption. -/
@[expose] def mkTotalSumBFVDecryptResidues (d t q b ℓ : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ))))
    (swapKey : List (List (List ℕ × List ℕ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let tot := mkTotalSumResidues d q b ℓ rotKeys swapKey ct
  mkBFVDecryptResidues d t q tot (mkPartialsZip d q 1 tot s e_sm)

/-- End-to-end native multi-key BGV total-sum evaluation and distributed decryption. -/
@[expose] def mkTotalSumBGVDecryptResidues (d t q b ℓ : ℕ)
    (rotKeys : List (List (List (List ℕ × List ℕ))))
    (swapKey : List (List (List ℕ × List ℕ))) (ct : MKCtResidues)
    (s : List (List ℕ)) (e_sm : List (List ℤ)) : List ℕ :=
  let tot := mkTotalSumResidues d q b ℓ rotKeys swapKey ct
  mkBGVDecryptResidues d t q tot (mkPartialsZip d q t tot s e_sm)

/-! ### 2. Semantic Equivalences -/

private theorem foldl_zipAdd_ofFn_eq {n d q k : ℕ} [NeZero q]
    (f : Fin k → Fin n → Negacyclic (ZMod q) d) :
    ((List.ofFn fun i => polyVecResidues fun p => (f i p).coeffs).foldl
      (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
      (List.replicate n (List.replicate d 0))) =
      polyVecResidues fun p => (∑ i : Fin k, f i p).coeffs := by
  have hcol (xs : List (Fin n → Negacyclic (ZMod q) d)) (init : Fin n → Negacyclic (ZMod q) d) :
      (xs.map fun r => polyVecResidues fun p => (r p).coeffs).foldl
        (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
        (polyVecResidues fun p => (init p).coeffs) =
      polyVecResidues fun p => (init p + (xs.map (· p)).sum).coeffs := by
    induction xs generalizing init with
    | nil => simp
    | cons r xs ih =>
      simp only [List.map_cons, List.foldl_cons, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def,
        addResidues_polyResidues, ← Negacyclic.coeffs_add]
      simpa only [polyVecResidues, Pi.add_apply, List.sum_cons, add_assoc] using ih (init + r)
  simpa [polyVecResidues, List.map_ofFn, Function.comp_def, polyResidues_zero,
    List.sum_ofFn] using hcol (List.ofFn f) 0

private theorem mkSumCtResidues_ofFn {n d q k : ℕ} [NeZero q]
    (f : Fin k → MKCiphertext n d q) :
    let xs := List.ofFn fun i => mkCtResidues (f i)
    (⟨(xs.map MKCtResidues.masks).foldl
        (fun acc r => (acc.zip r).map fun p => addResidues q p.1 p.2)
        (List.replicate n (List.replicate d 0)),
      (xs.map MKCtResidues.body).foldl (addResidues q) (List.replicate d 0)⟩ : MKCtResidues) =
      mkCtResidues ⟨fun p => ∑ i : Fin k, (f i).masks p, ∑ i : Fin k, (f i).body⟩ := by
  dsimp only
  refine MKCtResidues.ext ?_ ?_
  · simpa [mkCtResidues, List.map_ofFn, Function.comp_def] using
      foldl_zipAdd_ofFn_eq fun i p => (f i).masks p
  · change ((List.ofFn fun i => mkCtResidues (f i)).map MKCtResidues.body).foldl
        (addResidues q) (List.replicate d 0) = polyResidues (∑ i : Fin k, (f i).body).coeffs
    rw [show (List.ofFn fun i => mkCtResidues (f i)).map MKCtResidues.body =
        (List.ofFn fun i => (f i).body).map fun p => polyResidues p.coeffs by
          simp [mkCtResidues, List.map_ofFn, Function.comp_def],
      ← polyResidues_zero (q := q), ← Negacyclic.coeffs_zero,
      foldl_addResidues_eq _ (fun _ _ => NeZero.pos q), zero_add, List.sum_ofFn]

private theorem mkBsgsDiagResidues_zero_of_or {n d q b ℓ : ℕ}
    {babyKeys giantKeys : List (List (List (List ℕ × List ℕ)))}
    (h0 : babyKeys = [] ∨ giantKeys = []) (diagPts : List (List (List ℤ)))
    {ct : MKCtResidues} (hlen : ct.masks.length = n) :
    mkBsgsDiagResidues d q b ℓ babyKeys giantKeys diagPts ct =
      ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ := by
  rcases h0 with rfl | rfl <;> simp [mkBsgsDiagResidues, hlen]

private theorem mkBsgsDiag_zero_of_or {n m q n₁ n₂ : ℕ} (b ℓ : ℕ) (h0 : n₁ = 0 ∨ n₂ = 0)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct = ⟨0, 0⟩ := by
  rcases h0 with rfl | rfl <;>
    exact MKCiphertext.ext (funext fun _ => by simp [mkBsgsDiag, mkRotStep, materializePoly_eq])
      (by simp [mkBsgsDiag, mkRotStep, materializePoly_eq])

private theorem mkBGVDecryptResidues_zero_ct_q0 (n d t : ℕ)
    (s : Fin n → Negacyclic (ZMod 0) d) (e_sm : Fin n → Negacyclic ℤ d) :
    let ct0 : MKCiphertext n d 0 := ⟨0, 0⟩
    mkBGVDecryptResidues d t 0 (mkCtResidues ct0)
        (mkPartialsZip d 0 t (mkCtResidues ct0)
          (polyVecResidues fun i => (s i).coeffs)
          (List.ofFn fun i => List.ofFn (e_sm i).coeffs)) =
      polyResidues (bgvDecrypt t ct0 fun i => mkPartial t ct0 i (s i) (e_sm i)).coeffs := by
  intro ct0
  let shs := mkPartialsZip d 0 t (mkCtResidues ct0) (polyVecResidues fun i => (s i).coeffs)
    (List.ofFn fun i => List.ofFn (e_sm i).coeffs)
  have hpz : padResidues d 0 (List.replicate d 0) = List.replicate d 0 :=
    padResidues_eq_replicate_zero d 0 _ fun _ => List.eq_of_mem_replicate
  have hmz (xs) : negacyclicMulResidues d 0 (List.replicate d 0) xs = List.replicate d 0 :=
    negacyclicMulResidues_zero_of_or d 0 _ xs (.inl fun _ => List.eq_of_mem_replicate)
  have hsh_len : ∀ sh ∈ shs, sh.length = d := fun _ hsh => by
    simp only [shs, mkPartialsZip, mkCtResidues, ct0, polyVecResidues,
      Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, Pi.zero_apply,
      Negacyclic.coeffs_zero, polyResidues_zero] at hsh
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hsh
    simp [mkPartialResidues, ThresholdFHE.partialScaledResidues, addResidues, hpz, hmz]
  have hcomb : ThresholdFHE.combineResidues d 0 ([], (mkCtResidues ct0).body) shs =
      List.replicate d 0 := by
    have hl := length_foldl_addResidues 0 d shs (List.replicate d 0) List.length_replicate hsh_len
    rw [ThresholdFHE.combineResidues, show padResidues d 0 (mkCtResidues ct0).body =
      List.replicate d 0 by simpa [mkCtResidues, ct0, polyResidues_zero] using hpz]
    exact List.ext_getElem (by simp [subResidues, hl]) fun _ _ _ => by simp [subResidues]
  have hrhs : bgvDecrypt t ct0 (fun i => mkPartial t ct0 i (s i) (e_sm i)) = 0 := by
    have hcl0 (p : Negacyclic ℤ d) : centerLiftPoly (castPoly (q := 0) p) = p :=
      Negacyclic.ext <| funext fun _ => (ZMod.valMinAbs_def_zero _).trans Int.cast_id
    rw [bgvDecrypt, mkCombine, BGV.decrypt, Ciphertext.phase, zero_mul, sub_zero,
      show ∑ i : Fin n, mkPartial t ct0 i (s i) (e_sm i) =
        castPoly (q := 0) ((t : ℤ) • ∑ i : Fin n, e_sm i) by
          simp [mkPartial, ct0, ThresholdFHE.partialScaled, map_sum, ← Finset.mul_sum],
      show ct0.body = 0 from rfl, zero_sub, ← map_neg, hcl0, map_neg, castPoly_smul_self, neg_zero]
  rw [hrhs, Negacyclic.coeffs_zero, polyResidues_zero]
  change mkBGVDecryptResidues d t 0 (mkCtResidues ct0) shs = List.replicate d 0
  simp [mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues, BGV.bgvDecryptResidues, hcomb,
    padResidues, show List.map (fun i => (List.replicate d 0)[i]?.getD 0) (List.range d) =
      List.replicate d 0 by simpa [padResidues] using hpz, subResidues, hmz, valMinAbsResidue]

/-- `mkRotStepResidues` agrees with `mkRotStep` on canonical projections whenever
`r ≠ 0 → ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1)) → 0 < q`. -/
theorem mkRotStepResidues_eq {n m q ℓ : ℕ} (b r : ℕ)
    (hq : r ≠ 0 →
      ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ (1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1)) → 0 < q)
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    mkRotStepResidues (2 ^ m) q b ℓ r (List.ofFn fun i => kskResidues (rotKeys i))
        (mkCtResidues ct) =
      mkCtResidues (mkRotStep b ℓ r rotKeys ct) := by
  by_cases hr : r = 0
  · subst hr
    simp [mkRotStepResidues, mkRotStep]
  · have hm : 2 * 2 ^ m ≠ 0 := by positivity
    have hmod : Nat.powMod 5 r (2 * 2 ^ m) % (2 * 2 ^ m) = Nat.powMod 5 r (2 * 2 ^ m) := by
      simp [Nat.powMod_def]
    simp only [mkRotStepResidues, mkRotStep, hr, ↓reduceIte, powMod_of_ne_zero hm, ← Nat.powMod_def]
    exact mkAutomorphKeySwitchResidues_eq
      (fun _ h => hq hr (by simpa only [hmod] using h)) (odd_powMod_five m r) rotKeys ct

/-- `mkBsgsDiagResidues` agrees with `mkBsgsDiag` on canonical projections whenever
`n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (when `n₁ = 0` or `n₂ = 0`, both sides equal the zero ciphertext
even at `q = 0`). -/
theorem mkBsgsDiagResidues_eq {n m q ℓ n₁ n₂ : ℕ} (b : ℕ) (hq : n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q) :
    mkBsgsDiagResidues (2 ^ m) q b ℓ
        (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p))
        (List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (mkCtResidues ct) =
      mkCtResidues (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct) := by
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · rw [mkBsgsDiagResidues_zero_of_or (n := n) (by rcases h0 with rfl | rfl <;> simp) _
        (by simp [mkCtResidues, polyVecResidues]),
      mkBsgsDiag_zero_of_or b ℓ h0 babyKeys giantKeys diagPt ct]
    exact MKCtResidues.ext (by simp [mkCtResidues, polyVecResidues, polyResidues_zero])
      (by simp [mkCtResidues, polyResidues_zero])
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    let : NeZero q := ⟨(hq hn₁ hn₂).ne'⟩
    let babyFn (j : Fin n₁) := mkRotStep b ℓ j.val (babyKeys j) ct
    have hbaby : (((List.range n₁).zip
        (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p))).map fun p =>
        mkRotStepResidues (2 ^ m) q b ℓ p.1 p.2 (mkCtResidues ct)) =
        List.ofFn fun j => mkCtResidues (babyFn j) :=
      List.ext_getElem (by simp) fun j hj _ => by
        have hjn : j < n₁ := by simpa using hj
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn]
        exact mkRotStepResidues_eq b j (fun _ _ => hq hn₁ hn₂) (babyKeys ⟨j, hjn⟩) ct
    let dpL := List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs
    let termsOf (row : List (List ℤ)) :=
      ((List.ofFn fun j => mkCtResidues (babyFn j)).zip
        (row ++ List.replicate (n₁ - row.length) [])).map fun q' =>
        mkMulConstResidues (2 ^ m) q (q'.2.map fun c => (c % (q : ℤ)).toNat) q'.1
    have hterms (i : Fin n₂) : termsOf (List.ofFn fun j => List.ofFn (diagPt i j).coeffs) =
        List.ofFn fun j => mkCtResidues ((babyFn j).mulConst (castPoly (diagPt i j))) :=
      List.ext_getElem (by simp [termsOf]) fun j hj _ => by
        have hjn : j < n₁ := by simpa [termsOf] using hj
        simp only [termsOf, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
          List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil]
        rw [intResidues_castPoly (fun _ => hq hn₁ hn₂), mkMulConstResidues_eq (fun _ => hq hn₁ hn₂)]
    have hgiants : (((List.range n₂).zip
        ((List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p)).zip
          (dpL ++ List.replicate (n₂ - dpL.length) []))).map fun p =>
        mkRotStepResidues (2 ^ m) q b ℓ (p.1 * n₁) p.2.1
          ⟨((termsOf p.2.2).map MKCtResidues.masks).foldl
              (fun acc r => (acc.zip r).map fun x => addResidues q x.1 x.2)
              (List.replicate n (List.replicate (2 ^ m) 0)),
            ((termsOf p.2.2).map MKCtResidues.body).foldl
              (addResidues q) (List.replicate (2 ^ m) 0)⟩) =
        List.ofFn fun i => mkCtResidues (mkRotStep b ℓ (i.val * n₁) (giantKeys i)
          ⟨fun p => ∑ j, ((babyFn j).mulConst (castPoly (diagPt i j))).masks p,
           ∑ j, ((babyFn j).mulConst (castPoly (diagPt i j))).body⟩) :=
      List.ext_getElem (by simp [dpL]) fun i hi _ => by
        have hin : i < n₂ := by simpa [dpL] using hi
        simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn,
          dpL, List.length_ofFn, Nat.sub_self, List.replicate_zero, List.append_nil,
          hterms ⟨i, hin⟩, mkSumCtResidues_ofFn]
        exact mkRotStepResidues_eq b (i * n₁) (fun _ _ => hq hn₁ hn₂) (giantKeys ⟨i, hin⟩) _
    rw [mkBsgsDiagResidues]
    dsimp only
    rw [show (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p)).length = n₁ by simp,
      show (List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p)).length = n₂ by simp,
      show (mkCtResidues ct).masks.length = n by simp [mkCtResidues, polyVecResidues],
      ite_eq_right hn₁, hbaby]
    dsimp only [termsOf, dpL] at hgiants
    rw [hgiants, mkSumCtResidues_ofFn]
    simp [mkBsgsDiag, babyFn, materializePoly_eq, Vector.getElem_ofFn]

private theorem mkTotalSumsCtResidues_foldl_eq {n m q ℓ k : ℕ} [NeZero q] (b : ℕ)
    (rotKeys : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    ((List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p)).foldl
      (fun (acc : MKCtResidues × ℕ) ksks =>
        (mkAddResidues q acc.1 (mkAutomorphKeySwitchResidues (2 ^ m) q b ℓ acc.2 ksks acc.1),
          (acc.2 * acc.2) % (2 * 2 ^ m)))
      (mkCtResidues ct, 5 % (2 * 2 ^ m))) =
      (mkCtResidues (mkTotalSumsCt b ℓ rotKeys ct), Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) := by
  induction k with
  | zero => simp [mkTotalSumsCt, Nat.powMod_def]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih (fun r => rotKeys r.castSucc)]
    have hstep :
        mkAddResidues q (mkCtResidues (mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct))
          (mkAutomorphKeySwitchResidues (2 ^ m) q b ℓ (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m))
            (List.ofFn fun p => kskResidues (rotKeys (Fin.last k) p))
            (mkCtResidues (mkTotalSumsCt b ℓ (fun r => rotKeys r.castSucc) ct))) =
          mkCtResidues (mkTotalSumsCt b ℓ rotKeys ct) := by
      rw [mkAutomorphKeySwitchResidues_eq (fun _ _ => NeZero.pos q) (odd_powMod_five m (2 ^ k)),
        mkAddResidues_eq (fun _ => NeZero.pos q)]
      simp [mkTotalSumsCt, materializePoly_eq, Vector.getElem_ofFn]
    have hexp :
        (Nat.powMod 5 (2 ^ k) (2 * 2 ^ m) * Nat.powMod 5 (2 ^ k) (2 * 2 ^ m)) % (2 * 2 ^ m) =
          Nat.powMod 5 (2 ^ (k + 1)) (2 * 2 ^ m) := by
      simp only [Nat.powMod_def]
      rw [← Nat.mul_mod, ← pow_add, ← mul_two, ← pow_succ]
    exact Prod.ext hstep hexp

/-- `mkTotalSumsCtResidues` agrees with `mkTotalSumsCt` on canonical projections whenever
`k ≠ 0 → 0 < q` (at `k = 0`, both sides return `ct` even when `q = 0`). -/
theorem mkTotalSumsCtResidues_eq {n m q ℓ k : ℕ} (b : ℕ) (hq : k ≠ 0 → 0 < q)
    (rotKeys : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    mkTotalSumsCtResidues (2 ^ m) q b ℓ
        (List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p)) (mkCtResidues ct) =
      mkCtResidues (mkTotalSumsCt b ℓ rotKeys ct) := by
  by_cases hk : k = 0
  · subst hk
    simp [mkTotalSumsCtResidues, mkTotalSumsCt]
  · let : NeZero q := ⟨(hq hk).ne'⟩
    rw [mkTotalSumsCtResidues, ite_eq_right (hq hk).ne']
    dsimp only
    rw [ite_eq_right (Nat.two_pow_pos m).ne']
    exact congrArg Prod.fst (mkTotalSumsCtResidues_foldl_eq b rotKeys ct)

/-- `mkTotalSumResidues` agrees with `mkTotalSum` on canonical projections whenever
`((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ 0 < m) → 0 < q`. -/
theorem mkTotalSumResidues_eq {n m q ℓ : ℕ} (b : ℕ)
    (hq : ((n ≠ 0 ∧ b ≠ 0 ∧ ℓ ≠ 0) ∨ 0 < m) → 0 < q)
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q) :
    mkTotalSumResidues (2 ^ m) q b ℓ
        (List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p))
        (List.ofFn fun p => kskResidues (swapKey p)) (mkCtResidues ct) =
      mkCtResidues (mkTotalSum b ℓ rotKeys swapKey ct) := by
  by_cases hpos : 0 < q
  · rw [mkTotalSumResidues]
    dsimp only
    rw [mkTotalSumsCtResidues_eq b (fun _ => hpos) rotKeys ct,
      mkAutomorphKeySwitchResidues_eq (fun _ _ => hpos) (odd_two_mul_two_pow_sub_one m) swapKey,
      mkAddResidues_eq (fun _ => hpos), mkTotalSum]
  · have hq0 : q = 0 := by omega
    subst hq0
    have hm0 : m = 0 := by
      by_contra hne
      exact hpos (hq (Or.inr (Nat.pos_of_ne_zero hne)))
    have hnbl : n = 0 ∨ b = 0 ∨ ℓ = 0 := by
      by_contra hc
      push Not at hc
      exact hpos (hq (Or.inl hc))
    subst hm0
    rw [mkTotalSumResidues]
    dsimp only
    rw [mkTotalSumsCtResidues_eq b (by simp) rotKeys ct,
      mkAutomorphKeySwitchResidues_eq
        (fun _ h => h.elim (fun hc => by rcases hnbl with rfl | rfl | rfl <;> omega) (by decide))
        (odd_two_mul_two_pow_sub_one 0) swapKey, mkTotalSum]
    have hsw : mkAutomorphKeySwitch b ℓ (2 * 2 ^ 0 - 1) (odd_two_mul_two_pow_sub_one 0)
        swapKey ct = ⟨0, ct.body⟩ := by
      refine MKCiphertext.ext (funext fun p => ?_) ?_
      · rcases hnbl with rfl | hbl
        · exact p.elim0
        · simp [mkAutomorphKeySwitch, materializeCiphertext_eq, keySwitch_zero_of_or hbl]
      · rcases hnbl with rfl | hbl
        · simp [mkAutomorphKeySwitch, galoisAutomorph_one, materializePoly_eq]
        · simp [mkAutomorphKeySwitch, galoisAutomorph_one, materializeCiphertext_eq,
            materializePoly_eq, keySwitch_zero_of_or hbl]
    have hsw_m (p : Fin n) :
        (mkAutomorphKeySwitch b ℓ (2 * 2 ^ 0 - 1) (odd_two_mul_two_pow_sub_one 0)
          swapKey ct).masks p = 0 := congrFun (congrArg MKCiphertext.masks hsw) p
    have hsw_b :
        (mkAutomorphKeySwitch b ℓ (2 * 2 ^ 0 - 1) (odd_two_mul_two_pow_sub_one 0)
          swapKey ct).body = ct.body := by rw [hsw]
    rw [show mkTotalSumsCt b ℓ rotKeys ct = ct from rfl, hsw]
    refine MKCtResidues.ext ?_ ?_
    · simp only [mkAddResidues, mkCtResidues, MKCiphertext.add, polyVecResidues,
        Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, Function.comp_def, Pi.zero_apply,
        Negacyclic.coeffs_zero, polyResidues_zero]
      refine congrArg List.ofFn <| funext fun p => List.ext_getElem
        (by simp [addResidues, polyResidues]) fun _ _ _ => ?_
      rw [hsw_m p, add_zero]
      simp [addResidues, polyResidues]
    · refine List.ext_getElem (by simp [mkAddResidues, mkCtResidues, polyResidues, addResidues])
        fun i hi _ => ?_
      have hi1 : i = 0 := by
        have : i < 1 := by simpa [mkAddResidues, mkCtResidues, polyResidues, addResidues] using hi
        omega
      subst hi1
      simp only [mkAddResidues, mkCtResidues, MKCiphertext.add, addResidues, List.getElem_map,
        List.getElem_zip, polyResidues, List.getElem_ofFn, Negacyclic.coeffs_add, Pi.add_apply,
        Nat.mod_zero, hsw_b]
      change (ct.body.coeffs 0).natAbs + (ct.body.coeffs 0).natAbs =
        (ct.body.coeffs 0 + ct.body.coeffs 0).natAbs
      omega

/-- `mkRotStepBGVDecryptResidues` agrees with
`bgvDecrypt t (mkRotStep ...) (fun i => mkPartial t ...)` whenever
`t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ r = 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨`
`(r ≠ 0 ∧ 1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1) ∨ 2 < t) → 0 < q`. -/
theorem mkRotStepBGVDecryptResidues_eq {n m t q ℓ : ℕ} (b r : ℕ)
    (hq : t ≠ 1 → ((n ≠ 0 ∧ (t ≠ 0 ∨ r = 0 ∨ (b ≠ 0 ∧ ℓ ≠ 0))) ∨
      (r ≠ 0 ∧ 1 < 2 ^ m ∧ Nat.powMod 5 r (2 * 2 ^ m) ≠ 1) ∨ 2 < t) → 0 < q)
    (rotKeys : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkRotStepBGVDecryptResidues (2 ^ m) t q b ℓ r (List.ofFn fun i => kskResidues (rotKeys i))
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t (mkRotStep b ℓ r rotKeys ct)
        fun i => mkPartial t (mkRotStep b ℓ r rotKeys ct) i (s i) (e_sm i)).coeffs := by
  by_cases hr : r = 0
  · subst hr
    by_cases ht1 : t = 1
    · subst ht1
      rw [mkRotStepBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
        BGV.bgvDecryptResidues_t_one]
      exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
    · by_cases hn : n = 0
      · subst hn
        simp only [mkRotStepBGVDecryptResidues, mkRotStepResidues, mkRotStep, ↓reduceIte,
          polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
        exact mkBGVDecryptResidues_eq
          (fun _ h1 h2 => hq h1 (Or.inr (Or.inr (h2.resolve_left (by omega))))) ct Fin.elim0
      · have hpos : 0 < q := hq ht1 (Or.inl ⟨hn, Or.inr (Or.inl rfl)⟩)
        simp only [mkRotStepBGVDecryptResidues, mkRotStepResidues, mkRotStep, ↓reduceIte]
        rw [mkPartialsZip_eq t (fun _ _ _ => hpos), mkBGVDecryptResidues_eq (fun _ _ _ => hpos)]
  · have hm : 2 * 2 ^ m ≠ 0 := by positivity
    have hmod : Nat.powMod 5 r (2 * 2 ^ m) % (2 * 2 ^ m) = Nat.powMod 5 r (2 * 2 ^ m) := by
      simp [Nat.powMod_def]
    simp only [mkRotStepBGVDecryptResidues, mkRotStepResidues, mkRotStep, hr, ↓reduceIte,
      powMod_of_ne_zero hm, ← Nat.powMod_def]
    exact mkBGVAutDecryptResidues_eq
      (fun _ h1 h2 => hq h1 <| by
        rcases h2 with ⟨hn, ht | ⟨hb, hℓ⟩⟩ | hg | h2t
        · exact Or.inl ⟨hn, Or.inl ht⟩
        · exact Or.inl ⟨hn, Or.inr (Or.inr ⟨hb, hℓ⟩)⟩
        · exact Or.inr (Or.inl ⟨hr, by simpa only [hmod] using hg⟩)
        · exact Or.inr (Or.inr h2t))
      (odd_powMod_five m r) rotKeys ct s e_sm

/-- `mkBsgsDiagCombineResidues` agrees with `mkCombine (mkBsgsDiag ...) (fun i => mkPartial η ...)`
whenever `((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q`. -/
theorem mkBsgsDiagCombineResidues_eq {n m q ℓ n₁ n₂ : ℕ} (η b : ℕ)
    (hq : ((n₁ ≠ 0 ∧ n₂ ≠ 0) ∨ (n ≠ 0 ∧ η ≠ 0)) → 0 < q)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkBsgsDiagCombineResidues (2 ^ m) q η b ℓ
        (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p))
        (List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (mkCombine (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
        fun i => mkPartial η (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
          i (s i) (e_sm i)).coeffs := by
  by_cases hpos : 0 < q
  · rw [mkBsgsDiagCombineResidues]
    dsimp only
    rw [mkBsgsDiagResidues_eq b (fun _ _ => hpos), mkPartialsZip_eq η (fun _ _ _ => hpos),
      mkCombineResidues_eq (fun _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    subst hq0
    have h0 : n₁ = 0 ∨ n₂ = 0 := by
      by_contra hc
      push Not at hc
      exact hpos (hq (Or.inl hc))
    have hnη : n = 0 ∨ η = 0 := by
      by_contra hc
      push Not at hc
      exact hpos (hq (Or.inr hc))
    rw [mkBsgsDiagCombineResidues]
    dsimp only
    rw [mkBsgsDiagResidues_zero_of_or (n := n) (by rcases h0 with rfl | rfl <;> simp) _
          (by simp [mkCtResidues, polyVecResidues]),
      mkBsgsDiag_zero_of_or b ℓ h0 babyKeys giantKeys diagPt ct]
    rcases hnη with rfl | rfl
    · have hpadz : List.map (fun i => (List.replicate (2 ^ m) 0)[i]?.getD 0)
          (List.range (2 ^ m)) = List.replicate (2 ^ m) 0 := by
        simpa [padResidues] using padResidues_eq_replicate_zero (2 ^ m) 0
          (List.replicate (2 ^ m) 0) fun _ hx => List.eq_of_mem_replicate hx
      simp [mkCombineResidues, ThresholdFHE.combineResidues, mkCombine, mkPartialsZip,
        polyVecResidues, subResidues, padResidues, hpadz, polyResidues_zero]
    · have hsh0 : mkPartialsZip (2 ^ m) 0 0
          ⟨List.replicate n (List.replicate (2 ^ m) 0), List.replicate (2 ^ m) 0⟩
          (polyVecResidues fun i => (s i).coeffs)
          (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
          List.replicate n (List.replicate (2 ^ m) 0) := by
        rw [mkPartialsZip]
        dsimp only
        rw [show List.replicate n (List.replicate (2 ^ m) 0) =
            List.ofFn (fun _ : Fin n => List.replicate (2 ^ m) 0) from (List.ofFn_const _ _).symm,
          polyVecResidues, Cslib.ForMathlib.List.zip_ofFn,
          Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
        refine List.ext_getElem (by simp only [List.length_ofFn])
          fun i hi _ => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]
        have hpz := padResidues_eq_replicate_zero (2 ^ m) 0 (List.replicate (2 ^ m) 0)
          fun _ hy => List.eq_of_mem_replicate hy
        have hmz (xs : List ℕ) := negacyclicMulResidues_zero_of_or (2 ^ m) 0
          (List.replicate (2 ^ m) 0) xs (Or.inl fun _ hy => List.eq_of_mem_replicate hy)
        refine List.ext_getElem (by simp [mkPartialResidues, ThresholdFHE.partialScaledResidues,
          addResidues, hpz, hmz]) fun _ _ _ => ?_
        simp [mkPartialResidues, ThresholdFHE.partialScaledResidues, addResidues, hpz, hmz]
      rw [hsh0, mkCombineResidues, ThresholdFHE.combineResidues,
        foldl_addResidues_replicate_zero (2 ^ m) 0 _ fun _ hx => List.eq_of_mem_replicate hx,
        padResidues_eq_replicate_zero (2 ^ m) 0 _ fun _ hx => List.eq_of_mem_replicate hx,
        subResidues_replicate_zero]
      simp [mkCombine, mkPartial, ThresholdFHE.partialScaled, polyResidues_zero]

/-- Unconditional agreement between `mkBsgsDiagBFVDecryptResidues` and
`bfvDecrypt t (mkBsgsDiag ...) (fun i => mkPartial 1 ...)` for all
`m, n, n₁, n₂, t, q, b, ℓ : ℕ`. -/
theorem mkBsgsDiagBFVDecryptResidues_eq {n m t q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkBsgsDiagBFVDecryptResidues (2 ^ m) t q b ℓ
        (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p))
        (List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
        fun i => mkPartial 1 (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
          i (s i) (e_sm i)).coeffs := by
  cases q with
  | zero =>
    rw [mkBsgsDiagBFVDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)), bfvDecrypt,
      BFV.decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  | succ q =>
    rw [mkBsgsDiagBFVDecryptResidues]
    dsimp only
    rw [mkBsgsDiagResidues_eq b (fun _ _ => Nat.succ_pos q),
      mkPartialsZip_eq 1 (fun _ _ _ => Nat.succ_pos q), mkBFVDecryptResidues_eq]

/-- `mkBsgsDiagBGVDecryptResidues` agrees with
`bgvDecrypt t (mkBsgsDiag ...) (fun i => mkPartial t ...)` whenever
`t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q` (when `n₁ = 0` or `n₂ = 0`, both sides equal `replicate d 0`
even at `q = 0` for all `t` and `n`). -/
theorem mkBsgsDiagBGVDecryptResidues_eq {n m t q ℓ n₁ n₂ : ℕ} (b : ℕ)
    (hq : t ≠ 1 → n₁ ≠ 0 → n₂ ≠ 0 → 0 < q)
    (babyKeys : Fin n₁ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (giantKeys : Fin n₂ → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin n₂ → Fin n₁ → Negacyclic ℤ (2 ^ m)) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkBsgsDiagBGVDecryptResidues (2 ^ m) t q b ℓ
        (List.ofFn fun j => List.ofFn fun p => kskResidues (babyKeys j p))
        (List.ofFn fun i => List.ofFn fun p => kskResidues (giantKeys i p))
        (List.ofFn fun i => List.ofFn fun j => List.ofFn (diagPt i j).coeffs)
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
        fun i => mkPartial t (mkBsgsDiag b ℓ n₁ n₂ babyKeys giantKeys diagPt ct)
          i (s i) (e_sm i)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [mkBsgsDiagBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues_t_one]
    exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
  by_cases hpos : 0 < q
  · rw [mkBsgsDiagBGVDecryptResidues]
    dsimp only
    rw [mkBsgsDiagResidues_eq b (fun _ _ => hpos), mkPartialsZip_eq t (fun _ _ _ => hpos),
      mkBGVDecryptResidues_eq (fun _ _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    subst hq0
    have h0 : n₁ = 0 ∨ n₂ = 0 := by
      by_contra hc
      push Not at hc
      exact hpos (hq ht1 hc.1 hc.2)
    rw [mkBsgsDiagBGVDecryptResidues]
    dsimp only
    rw [mkBsgsDiagResidues_zero_of_or (n := n) (by rcases h0 with rfl | rfl <;> simp) _
          (by simp [mkCtResidues, polyVecResidues]),
      mkBsgsDiag_zero_of_or b ℓ h0 babyKeys giantKeys diagPt ct]
    simpa [mkCtResidues, polyVecResidues, polyResidues_zero] using
      mkBGVDecryptResidues_zero_ct_q0 n (2 ^ m) t s e_sm

/-- `mkTotalSumsCombineResidues` agrees with `mkCombine (mkTotalSumsCt ...) (fun i => mkPartial η
...)` whenever `(k ≠ 0 ∨ n ≠ 0) → 0 < q`. -/
theorem mkTotalSumsCombineResidues_eq {n m q ℓ k : ℕ} (η b : ℕ)
    (hq : (k ≠ 0 ∨ n ≠ 0) → 0 < q)
    (rotKeys : Fin k → Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkTotalSumsCombineResidues (2 ^ m) q η b ℓ
        (List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p))
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (mkCombine (mkTotalSumsCt b ℓ rotKeys ct)
        fun i => mkPartial η (mkTotalSumsCt b ℓ rotKeys ct) i (s i) (e_sm i)).coeffs := by
  by_cases hpos : 0 < q
  · rw [mkTotalSumsCombineResidues]
    dsimp only
    rw [mkTotalSumsCtResidues_eq b (fun _ => hpos) rotKeys ct,
      mkPartialsZip_eq η (fun _ _ _ => hpos), mkCombineResidues_eq (fun _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    have hk0 : k = 0 := by
      by_contra hne
      exact hpos (hq (Or.inl hne))
    have hn0 : n = 0 := by
      by_contra hne
      exact hpos (hq (Or.inr hne))
    subst hq0 hk0 hn0
    simp only [mkTotalSumsCombineResidues, mkTotalSumsCtResidues, mkTotalSumsCt, ↓reduceIte,
      polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
    exact mkCombineResidues_eq (by simp) ct Fin.elim0

/-- Unconditional agreement between `mkTotalSumBFVDecryptResidues` and
`bfvDecrypt t (mkTotalSum ...) (fun i => mkPartial 1 ...)` for all `m, n, t, q, b, ℓ : ℕ`. -/
theorem mkTotalSumBFVDecryptResidues_eq {n m t q ℓ : ℕ} (b : ℕ)
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkTotalSumBFVDecryptResidues (2 ^ m) t q b ℓ
        (List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p))
        (List.ofFn fun p => kskResidues (swapKey p))
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bfvDecrypt t (mkTotalSum b ℓ rotKeys swapKey ct)
        fun i => mkPartial 1 (mkTotalSum b ℓ rotKeys swapKey ct) i (s i) (e_sm i)).coeffs := by
  cases q with
  | zero =>
    rw [mkTotalSumBFVDecryptResidues, mkBFVDecryptResidues, ThresholdFHE.bfvDecryptResidues,
      BFV.bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)), bfvDecrypt,
      BFV.decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)),
      Negacyclic.coeffs_zero, polyResidues_zero]
  | succ q =>
    rw [mkTotalSumBFVDecryptResidues]
    dsimp only
    rw [mkTotalSumResidues_eq b (fun _ => Nat.succ_pos q) rotKeys swapKey ct,
      mkPartialsZip_eq 1 (fun _ _ _ => Nat.succ_pos q), mkBFVDecryptResidues_eq]

/-- `mkTotalSumBGVDecryptResidues` agrees with
`bgvDecrypt t (mkTotalSum ...) (fun i => mkPartial t ...)` whenever
`t ≠ 1 → (n ≠ 0 ∨ 0 < m ∨ 2 < t) → 0 < q`. -/
theorem mkTotalSumBGVDecryptResidues_eq {n m t q ℓ : ℕ} (b : ℕ)
    (hq : t ≠ 1 → (n ≠ 0 ∨ 0 < m ∨ 2 < t) → 0 < q)
    (rotKeys : Fin (m - 1) → Fin n → KeySwitchKey (2 ^ m) q ℓ)
    (swapKey : Fin n → KeySwitchKey (2 ^ m) q ℓ) (ct : MKCiphertext n (2 ^ m) q)
    (s : Fin n → Negacyclic (ZMod q) (2 ^ m)) (e_sm : Fin n → Negacyclic ℤ (2 ^ m)) :
    mkTotalSumBGVDecryptResidues (2 ^ m) t q b ℓ
        (List.ofFn fun r => List.ofFn fun p => kskResidues (rotKeys r p))
        (List.ofFn fun p => kskResidues (swapKey p))
        (mkCtResidues ct) (polyVecResidues fun i => (s i).coeffs)
        (List.ofFn fun i => List.ofFn (e_sm i).coeffs) =
      polyResidues (bgvDecrypt t (mkTotalSum b ℓ rotKeys swapKey ct)
        fun i => mkPartial t (mkTotalSum b ℓ rotKeys swapKey ct) i (s i) (e_sm i)).coeffs := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [mkTotalSumBGVDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues_t_one]
    exact (List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
      simp [polyResidues, Subsingleton.elim _ (0 : ZMod 1)]).symm
  by_cases hpos : 0 < q
  · rw [mkTotalSumBGVDecryptResidues]
    dsimp only
    rw [mkTotalSumResidues_eq b (fun _ => hpos) rotKeys swapKey ct,
      mkPartialsZip_eq t (fun _ _ _ => hpos), mkBGVDecryptResidues_eq (fun _ _ _ => hpos)]
  · have hq0 : q = 0 := by omega
    subst hq0
    have hn0 : n = 0 := by
      by_contra hne
      exact hpos (hq ht1 (Or.inl hne))
    have hm0 : m = 0 := by
      by_contra hne
      exact hpos (hq ht1 (Or.inr (Or.inl (Nat.pos_of_ne_zero hne))))
    have ht2 : ¬ 2 < t := fun h2 => hpos (hq ht1 (Or.inr (Or.inr h2)))
    subst hn0 hm0
    rw [mkTotalSumBGVDecryptResidues]
    dsimp only
    rw [mkTotalSumResidues_eq b (by simp) rotKeys swapKey ct]
    simp only [polyVecResidues, List.ofFn_zero, List.zip_nil_right, List.map_nil, mkPartialsZip]
    exact mkBGVDecryptResidues_eq (fun _ _ h => absurd (h.resolve_left (by omega)) ht2) _ Fin.elim0

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Turing Machine Witnesses -/

private theorem computableInPolyTime_mkSumCtResidues {α : Type} {enc : α ↪ List Bool}
    {d q n : α → ℕ} {xs : α → List MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encMKCtResidues)) :
    ComputableInPolyTime
      (fun x => (⟨((xs x).map MKCtResidues.masks).foldl
          (fun acc r => (acc.zip r).map fun p => addResidues (q x) p.1 p.2)
          (List.replicate (n x) (List.replicate (d x) 0)),
        ((xs x).map MKCtResidues.body).foldl
          (addResidues (q x)) (List.replicate (d x) 0)⟩ : MKCtResidues))
      enc encMKCtResidues :=
  encMKCtResidues_mk_polyTime
    (computableInPolyTime_foldl_zipAdd hd hq hn (by realize_ppt))
    (computableInPolyTime_foldl_addResidues hd hq (by realize_ppt))

/-- `mkRotStepResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `r`, `rotKeys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkRotStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ r : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkRotStepResidues (d x) (q x) (b x) (ℓ x) (r x) (rotKeys x) (ct x))
      enc encMKCtResidues := by
  have _ : ComputableInPolyTime (fun x => powMod (2 * d x) 5 (r x)) enc encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) hr
  unfold mkRotStepResidues
  realize_ppt

/-- `mkBsgsDiagResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `babyKeys`, `giantKeys`, `diagPts`, and `ct` (no unary `n`, `n₁`, or `n₂`). -/
@[fun_prop]
theorem computableInPolyTime_mkBsgsDiagResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {babyKeys giantKeys : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc encMKRotKeyTable)
    (hgiant : ComputableInPolyTime giantKeys enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkBsgsDiagResidues (d x) (q x) (b x) (ℓ x) (babyKeys x) (giantKeys x)
        (diagPts x) (ct x))
      enc encMKCtResidues := by
  let encT := encProd enc (encList encMKCtResidues)
  let encA := encProd encUnary (encProd (encList encKeySwitchKeyResidues) encIntPolyList)
  let encG := encProd encT encA
  let babyFn (x : α) := ((List.range (babyKeys x).length).zip (babyKeys x)).map fun p =>
    mkRotStepResidues (d x) (q x) (b x) (ℓ x) p.1 p.2 (ct x)
  let termsFn (p : (α × List MKCtResidues) ×
      (ℕ × (List (List (List ℕ × List ℕ)) × List (List ℤ)))) :=
    let rowPad := p.2.2.2 ++ List.replicate ((babyKeys p.1.1).length - p.2.2.2.length) []
    (p.1.2.zip rowPad).map fun q' =>
      mkMulConstResidues (d p.1.1) (q p.1.1) (q'.2.map fun c => (c % (q p.1.1 : ℤ)).toNat) q'.1
  have hdG : ComputableInPolyTime (fun p => d p.1.1) encG encUnary := by realize_ppt
  have hqG : ComputableInPolyTime (fun p => q p.1.1) encG encNat := by realize_ppt
  have hnG : ComputableInPolyTime (fun p => (ct p.1.1).masks.length) encG encUnary := by
    realize_ppt
  have hterms : ComputableInPolyTime termsFn encG (encList encMKCtResidues) := by
    realize_ppt [termsFn]
  have hinner := computableInPolyTime_mkSumCtResidues hdG hqG hnG hterms
  have hstep := computableInPolyTime_mkRotStepResidues hdG hqG
    (by realize_ppt : ComputableInPolyTime (fun p => b p.1.1) encG encNat)
    (by realize_ppt : ComputableInPolyTime (fun p => ℓ p.1.1) encG encNat)
    (by realize_ppt : ComputableInPolyTime (fun p => p.2.1 * (babyKeys p.1.1).length) encG encNat)
    (by realize_ppt : ComputableInPolyTime (fun p => p.2.2.1) encG
      (encList encKeySwitchKeyResidues))
    hinner
  have hgiants := (ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
    (by realize_ppt : ComputableInPolyTime (fun t : α × List MKCtResidues =>
      (List.range (giantKeys t.1).length).zip
        ((giantKeys t.1).zip
          (diagPts t.1 ++ List.replicate ((giantKeys t.1).length - (diagPts t.1).length) [])))
      encT (encList encA))).comp
    (ComputableInPolyTime.id'.prod
      (by realize_ppt [babyFn] : ComputableInPolyTime babyFn enc (encList encMKCtResidues)))
  have hbranch := computableInPolyTime_mkSumCtResidues hd hq
    (by realize_ppt : ComputableInPolyTime (fun x => (ct x).masks.length) enc encUnary) hgiants
  have hzero : ComputableInPolyTime
      (fun x => (⟨List.replicate (ct x).masks.length (List.replicate (d x) 0),
        List.replicate (d x) 0⟩ : MKCtResidues)) enc encMKCtResidues := by realize_ppt
  exact (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((babyKeys x).length = 0)) enc encBool)
    hzero hbranch).of_enc_eq fun x => by
    by_cases h0 : (babyKeys x).length = 0 <;> simp [mkBsgsDiagResidues, h0, babyFn, termsFn]

/-- `mkTotalSumsCtResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, `rotKeys`, and `ct` (no unary `k`, `m`, or `n`). -/
@[fun_prop]
theorem computableInPolyTime_mkTotalSumsCtResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKRotKeyTable)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkTotalSumsCtResidues (d x) (q x) (b x) (ℓ x) (rotKeys x) (ct x))
      enc encMKCtResidues := by
  let qp (x : α) := if q x = 0 then 1 else q x
  let L (x : α) := (encMKCtResidues (ct x)).length
  let C (x : α) := (encNat (qp x)).length + L x
  let step (par : (ℕ × ℕ) × (ℕ × ℕ)) (acc : MKCtResidues × ℕ) (ksks) :=
    (mkAddResidues par.1.2 acc.1 (mkAutomorphKeySwitchResidues par.1.1 par.1.2 par.2.1 par.2.2
      acc.2 ksks acc.1), (acc.2 * acc.2) % (2 * par.1.1))
  have hlen_ct (c : MKCtResidues) : (encMKCtResidues c).length =
      2 * (encPolyVecResidues c.masks).length + 1 + (encList encNat c.body).length := by
    simp only [encMKCtResidues, encMKCtResiduesFields, Function.Embedding.trans_apply,
      encProd_apply, List.length_append, length_delimit]
    rfl
  have hqp : ComputableInPolyTime qp enc encNat := by realize_ppt [qp]
  have hmod_le (x : α) (v : ℕ) : (encNat (v % qp x)).length ≤ C x :=
    (length_encNat_mono (Nat.mod_lt v (if h : q x = 0 then by simp [qp, h]
      else by simp [qp, h, Nat.pos_of_ne_zero h])).le).trans (Nat.le_add_right _ _)
  have hsize : PolyBounded (fun x => (enc x).length) (fun x =>
      2 * (2 * (L x * (2 * (L x * (2 * C x + 1)) + 1)) + 1 + L x * (2 * C x + 1)) + 2 * d x + 2) :=
    by growth_poly [hqp.polyBounded_length, hct.polyBounded_length,
      (by simpa [encUnary_apply] using hd.polyBounded_length : PolyBounded _ d), C, L]
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encB := encProd encMKCtResidues encNat) (encA := encList encKeySwitchKeyResidues)
    (par := fun x => ((d x, qp x), (b x, ℓ x))) (list := rotKeys) (step := step)
    (init := fun x => (ct x, if d x = 0 then 0 else 5 % (2 * d x)))
    ((hd.prod hqp).prod (hb.prod hℓ)) hrot (by realize_ppt) (by realize_ppt [step])
    (fun x acc => acc.1.masks.length ≤ L x ∧ acc.1.body.length ≤ L x ∧
      (∀ m ∈ acc.1.masks, m.length ≤ L x ∧ ∀ v ∈ m, (encNat v).length ≤ C x) ∧
      (∀ v ∈ acc.1.body, (encNat v).length ≤ C x) ∧ acc.2 ≤ 2 * d x)
    (fun x =>
      have hl : L x = _ := hlen_ct (ct x)
      have ⟨hmE, hbE⟩ : (encPolyVecResidues (ct x).masks).length ≤ L x ∧
          (encList encNat (ct x).body).length ≤ L x := by omega
      ⟨(length_le_length_encList _ _).trans hmE, (length_le_length_encList _ _).trans hbE,
        fun m hm => let hm1 := (length_le_encList_of_mem _ hm).trans hmE
          ⟨(length_le_length_encList _ m).trans hm1,
           fun _ hv => ((length_le_encList_of_mem _ hv).trans hm1).trans (Nat.le_add_left _ _)⟩,
        fun _ hv => (length_le_encList_of_mem encNat hv).trans (hbE.trans (Nat.le_add_left _ _)),
        if hd0 : d x = 0 then by simp [hd0]
        else by simpa [hd0] using (Nat.mod_lt 5 (show 0 < 2 * d x by omega)).le⟩)
    (fun x acc _ _ ⟨hml, hbl, hmb, _, hexp⟩ =>
      ⟨by simpa [step, mkAddResidues] using (Nat.min_le_left _ _).trans hml,
       by simpa [step, mkAddResidues, addResidues] using (Nat.min_le_left _ _).trans hbl,
       fun _ hm => (List.mem_map.mp hm).elim fun ⟨p1, _⟩ ⟨hp, he⟩ => he ▸ ⟨by
         simpa [addResidues] using (Nat.min_le_left _ _).trans (hmb p1 (List.of_mem_zip hp).1).1,
         fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he'⟩ => he' ▸ hmod_le x _⟩,
       fun _ hv => (List.mem_map.mp hv).elim fun _ ⟨_, he⟩ => he ▸ hmod_le x _,
       if hd0 : d x = 0 then by simp [step, hd0, show acc.2 = 0 by omega]
       else by simpa [step, hd0] using (Nat.mod_lt _ (show 0 < 2 * d x by omega)).le⟩)
    hsize (fun x acc ⟨hml, hbl, hmb, hbb, hexp⟩ => by
      have h1 : (encPolyVecResidues acc.1.masks).length ≤ _ := length_encList_le_mul _ hml
        fun m hm => length_encList_le_mul encNat (hmb m hm).1 (hmb m hm).2
      have h2 := length_encList_le_mul encNat hbl hbb
      have hE := (length_encNat_le_self acc.2).trans hexp
      simp only [encProd_apply, hlen_ct, List.length_append, length_delimit]
      omega)
  refine (ComputableInPolyTime.ite
    (by realize_ppt : ComputableInPolyTime (fun x => decide (q x = 0)) enc encBool) hct
    ((ComputableInPolyTime.fst encMKCtResidues encNat).comp hfold)).of_enc_eq fun x => by
    by_cases hqz : q x = 0 <;> simp [mkTotalSumsCtResidues, hqz, qp, step]

/-- `mkTotalSumResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `rotKeys`, `swapKey`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_mkTotalSumResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {swapKey : α → List (List (List ℕ × List ℕ))} {ct : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKRotKeyTable)
    (hswap : ComputableInPolyTime swapKey enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkTotalSumResidues (d x) (q x) (b x) (ℓ x) (rotKeys x) (swapKey x) (ct x))
      enc encMKCtResidues := by
  realize_ppt [mkTotalSumResidues]

/-- `mkRotStepBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `r`, `rotKeys`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkRotStepBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ r : α → ℕ} {rotKeys : α → List (List (List ℕ × List ℕ))}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkRotStepBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (r x) (rotKeys x)
        (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hrotCt := computableInPolyTime_mkRotStepResidues hd hq hb hℓ hr hrot hct
  exact computableInPolyTime_mkBGVDecryptResidues hd ht hq hrotCt
    (computableInPolyTime_mkPartialsZip hd hq ht hrotCt hs he)

/-- `mkBsgsDiagCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `η`, `b`, `ℓ`, `babyKeys`, `giantKeys`, `diagPts`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBsgsDiagCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ}
    {babyKeys giantKeys : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc encMKRotKeyTable)
    (hgiant : ComputableInPolyTime giantKeys enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBsgsDiagCombineResidues (d x) (q x) (η x) (b x) (ℓ x)
        (babyKeys x) (giantKeys x) (diagPts x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hlin := computableInPolyTime_mkBsgsDiagResidues hd hq hb hℓ hbaby hgiant hdiag hct
  exact computableInPolyTime_mkCombineResidues hd hq hlin
    (computableInPolyTime_mkPartialsZip hd hq hη hlin hs he)

/-- `mkBsgsDiagBFVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `babyKeys`, `giantKeys`, `diagPts`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBsgsDiagBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ}
    {babyKeys giantKeys : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc encMKRotKeyTable)
    (hgiant : ComputableInPolyTime giantKeys enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBsgsDiagBFVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x)
        (babyKeys x) (giantKeys x) (diagPts x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hlin := computableInPolyTime_mkBsgsDiagResidues hd hq hb hℓ hbaby hgiant hdiag hct
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat := ComputableInPolyTime.const 1
  exact computableInPolyTime_mkBFVDecryptResidues hd ht hq hlin
    (computableInPolyTime_mkPartialsZip hd hq h1 hlin hs he)

/-- `mkBsgsDiagBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `babyKeys`, `giantKeys`, `diagPts`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkBsgsDiagBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ}
    {babyKeys giantKeys : α → List (List (List (List ℕ × List ℕ)))}
    {diagPts : α → List (List (List ℤ))} {ct : α → MKCtResidues}
    {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbaby : ComputableInPolyTime babyKeys enc encMKRotKeyTable)
    (hgiant : ComputableInPolyTime giantKeys enc encMKRotKeyTable)
    (hdiag : ComputableInPolyTime diagPts enc (encList encIntPolyList))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkBsgsDiagBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x)
        (babyKeys x) (giantKeys x) (diagPts x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hlin := computableInPolyTime_mkBsgsDiagResidues hd hq hb hℓ hbaby hgiant hdiag hct
  exact computableInPolyTime_mkBGVDecryptResidues hd ht hq hlin
    (computableInPolyTime_mkPartialsZip hd hq ht hlin hs he)

/-- `mkTotalSumsCombineResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `η`, `b`, `ℓ`, `rotKeys`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkTotalSumsCombineResidues {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKRotKeyTable)
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkTotalSumsCombineResidues (d x) (q x) (η x) (b x) (ℓ x) (rotKeys x)
        (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have hrs := computableInPolyTime_mkTotalSumsCtResidues hd hq hb hℓ hrot hct
  exact computableInPolyTime_mkCombineResidues hd hq hrs
    (computableInPolyTime_mkPartialsZip hd hq hη hrs hs he)

/-- `mkTotalSumBFVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `rotKeys`, `swapKey`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkTotalSumBFVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {swapKey : α → List (List (List ℕ × List ℕ))}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKRotKeyTable)
    (hswap : ComputableInPolyTime swapKey enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkTotalSumBFVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (rotKeys x)
        (swapKey x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have htot := computableInPolyTime_mkTotalSumResidues hd hq hb hℓ hrot hswap hct
  have h1 : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat := ComputableInPolyTime.const 1
  exact computableInPolyTime_mkBFVDecryptResidues hd ht hq htot
    (computableInPolyTime_mkPartialsZip hd hq h1 htot hs he)

/-- `mkTotalSumBGVDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `q`, `b`, `ℓ`, `rotKeys`, `swapKey`, `ct`, `s`, and `e_sm`. -/
@[fun_prop]
theorem computableInPolyTime_mkTotalSumBGVDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t q b ℓ : α → ℕ} {rotKeys : α → List (List (List (List ℕ × List ℕ)))}
    {swapKey : α → List (List (List ℕ × List ℕ))}
    {ct : α → MKCtResidues} {s : α → List (List ℕ)} {e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary) (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotKeys enc encMKRotKeyTable)
    (hswap : ComputableInPolyTime swapKey enc (encList encKeySwitchKeyResidues))
    (hct : ComputableInPolyTime ct enc encMKCtResidues)
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (he : ComputableInPolyTime e_sm enc encIntPolyList) :
    ComputableInPolyTime
      (fun x => mkTotalSumBGVDecryptResidues (d x) (t x) (q x) (b x) (ℓ x) (rotKeys x)
        (swapKey x) (ct x) (s x) (e_sm x))
      enc (encList encNat) := by
  have htot := computableInPolyTime_mkTotalSumResidues hd hq hb hℓ hrot hswap hct
  exact computableInPolyTime_mkBGVDecryptResidues hd ht hq htot
    (computableInPolyTime_mkPartialsZip hd hq ht htot hs he)

/-! ### 4. Active, Boundary, and Guard-Separation Witnesses -/

private def witLinP (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witLinI (a b c e : ℤ) : Negacyclic ℤ (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witLinCt : MKCiphertext 2 (2 ^ 2) 17 where
  masks := ![witLinP 3 5 7 11, witLinP 4 1 8 3]
  body := witLinP 2 13 1 6

private def witLinBabyKeys : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
  ![![⟨![⟨witLinP 1 2 0 3, witLinP 4 1 2 0⟩, ⟨witLinP 5 0 1 2, witLinP 3 6 0 1⟩]⟩,
      ⟨![⟨witLinP 2 1 3 0, witLinP 1 4 0 2⟩, ⟨witLinP 6 3 1 0, witLinP 2 0 4 5⟩]⟩],
    ![⟨![⟨witLinP 2 3 1 0, witLinP 6 2 0 4⟩, ⟨witLinP 1 4 2 3, witLinP 0 5 3 2⟩]⟩,
      ⟨![⟨witLinP 3 0 2 1, witLinP 5 1 4 0⟩, ⟨witLinP 4 2 1 3, witLinP 2 3 0 6⟩]⟩]]

private def witLinGiantKeys : Fin 2 → Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
  ![![⟨![⟨witLinP 3 1 4 2, witLinP 2 5 1 6⟩, ⟨witLinP 0 2 3 1, witLinP 4 0 5 3⟩]⟩,
      ⟨![⟨witLinP 1 5 2 0, witLinP 3 2 6 1⟩, ⟨witLinP 2 0 4 3, witLinP 1 3 2 5⟩]⟩],
    ![⟨![⟨witLinP 4 2 0 1, witLinP 1 3 4 2⟩, ⟨witLinP 2 1 5 0, witLinP 3 2 1 5⟩]⟩,
      ⟨![⟨witLinP 0 4 1 2, witLinP 2 6 3 1⟩, ⟨witLinP 5 1 0 4, witLinP 1 4 3 2⟩]⟩]]

private def witLinSwapKey : Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
  ![⟨![⟨witLinP 2 4 1 3, witLinP 5 0 3 2⟩, ⟨witLinP 1 3 6 0, witLinP 4 2 1 5⟩]⟩,
    ⟨![⟨witLinP 3 2 0 5, witLinP 1 6 2 4⟩, ⟨witLinP 0 5 3 1, witLinP 2 1 4 6⟩]⟩]

private def witLinDiag : Fin 2 → Fin 2 → Negacyclic ℤ (2 ^ 2) :=
  ![![witLinI 1 (-2) 3 0, witLinI 2 1 (-1) 4],
    ![witLinI (-3) 1 0 2, witLinI 4 (-1) 2 (-3)]]

private def witLinS : Fin 2 → Negacyclic (ZMod 17) (2 ^ 2) :=
  ![witLinP 1 0 1 16, witLinP 16 1 0 1]

private def witLinEsm : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
  ![witLinI 1 (-1) 2 0, witLinI 0 1 (-2) 1]

private def witLinRotKeys : Fin 1 → Fin 2 → KeySwitchKey (2 ^ 2) 17 2 :=
  fun _ => witLinBabyKeys 1

-- Active `n = 2, m = 2, d = 4, n₁ = n₂ = 2, k = 1, r = 1, q = 17, b = 2, ℓ = 2` pinned outputs.
private example :
    let ctL := mkCtResidues witLinCt
    let bL := List.ofFn fun j => List.ofFn fun p => kskResidues (witLinBabyKeys j p)
    let gL := List.ofFn fun i => List.ofFn fun p => kskResidues (witLinGiantKeys i p)
    let rL := List.ofFn fun r => List.ofFn fun p => kskResidues (witLinRotKeys r p)
    let swL := List.ofFn fun p => kskResidues (witLinSwapKey p)
    let dL := List.ofFn fun i => List.ofFn fun j => List.ofFn (witLinDiag i j).coeffs
    let rotOut : MKCtResidues := ⟨[[1, 12, 15, 10], [4, 11, 2, 9]], [11, 15, 9, 7]⟩
    let bsgsOut : MKCtResidues := ⟨[[14, 6, 13, 11], [11, 7, 0, 13]], [9, 2, 8, 6]⟩
    let tsOut : MKCtResidues := ⟨[[4, 0, 5, 4], [8, 12, 10, 12]], [13, 11, 10, 13]⟩
    let totOut : MKCtResidues := ⟨[[7, 9, 0, 10], [7, 1, 11, 10]], [14, 13, 5, 13]⟩
    mkRotStepResidues 4 17 2 2 1 (List.ofFn fun p => kskResidues (witLinBabyKeys 1 p)) ctL =
        rotOut ∧
      mkCtResidues (mkRotStep 2 2 1 (witLinBabyKeys 1) witLinCt) = rotOut ∧
      mkBsgsDiagResidues 4 17 2 2 bL gL dL ctL = bsgsOut ∧
      mkCtResidues (mkBsgsDiag 2 2 2 2 witLinBabyKeys witLinGiantKeys witLinDiag witLinCt) =
        bsgsOut ∧
      mkTotalSumsCtResidues 4 17 2 2 rL ctL = tsOut ∧
      mkCtResidues (mkTotalSumsCt 2 2 witLinRotKeys witLinCt) = tsOut ∧
      mkTotalSumResidues 4 17 2 2 rL swL ctL = totOut ∧
      mkCtResidues (mkTotalSum 2 2 witLinRotKeys witLinSwapKey witLinCt) = totOut := by
  intro ctL bL gL rL swL dL rotOut bsgsOut tsOut totOut
  have h1 : mkRotStepResidues 4 17 2 2 1
      (List.ofFn fun p => kskResidues (witLinBabyKeys 1 p)) ctL = rotOut :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  have h2 : mkBsgsDiagResidues 4 17 2 2 bL gL dL ctL = bsgsOut :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  have h3 : mkTotalSumsCtResidues 4 17 2 2 rL ctL = tsOut :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  have h4 : mkTotalSumResidues 4 17 2 2 rL swL ctL = totOut :=
    MKCtResidues.ext (by decide +kernel) (by decide +kernel)
  exact ⟨h1, (mkRotStepResidues_eq 2 1 (fun _ _ => by decide) _ _).symm.trans h1,
    h2, (mkBsgsDiagResidues_eq 2 (fun _ _ => by decide) _ _ _ _).symm.trans h2,
    h3, (mkTotalSumsCtResidues_eq 2 (fun _ => by decide) _ _).symm.trans h3,
    h4, (mkTotalSumResidues_eq 2 (fun _ => by decide) _ _ _).symm.trans h4⟩

-- Active pipeline witnesses (`t = 5, η = 2`) chaining pinned outputs through `*_eq`.
private example :
    let ctL := mkCtResidues witLinCt
    let bL := List.ofFn fun j => List.ofFn fun p => kskResidues (witLinBabyKeys j p)
    let gL := List.ofFn fun i => List.ofFn fun p => kskResidues (witLinGiantKeys i p)
    let rL := List.ofFn fun r => List.ofFn fun p => kskResidues (witLinRotKeys r p)
    let swL := List.ofFn fun p => kskResidues (witLinSwapKey p)
    let dL := List.ofFn fun i => List.ofFn fun j => List.ofFn (witLinDiag i j).coeffs
    let sL := polyVecResidues fun i => (witLinS i).coeffs
    let eL := List.ofFn fun i => List.ofFn (witLinEsm i).coeffs
    let rot1 := mkRotStep 2 2 1 (witLinBabyKeys 1) witLinCt
    let bsgs := mkBsgsDiag 2 2 2 2 witLinBabyKeys witLinGiantKeys witLinDiag witLinCt
    let ts := mkTotalSumsCt 2 2 witLinRotKeys witLinCt
    let tot := mkTotalSum 2 2 witLinRotKeys witLinSwapKey witLinCt
    mkRotStepBGVDecryptResidues 4 5 17 2 2 1 (List.ofFn fun p => kskResidues (witLinBabyKeys 1 p))
        ctL sL eL = [3, 2, 0, 1] ∧
      polyResidues (bgvDecrypt 5 rot1 fun i => mkPartial 5 rot1 i (witLinS i) (witLinEsm i)).coeffs
        = [3, 2, 0, 1] ∧
      mkBsgsDiagCombineResidues 4 17 2 2 2 bL gL dL ctL sL eL = [14, 7, 10, 3] ∧
      polyResidues (mkCombine bsgs fun i => mkPartial 2 bsgs i (witLinS i) (witLinEsm i)).coeffs
        = [14, 7, 10, 3] ∧
      mkBsgsDiagBFVDecryptResidues 4 5 17 2 2 bL gL dL ctL sL eL = [4, 2, 3, 1] ∧
      polyResidues (bfvDecrypt 5 bsgs fun i => mkPartial 1 bsgs i (witLinS i) (witLinEsm i)).coeffs
        = [4, 2, 3, 1] ∧
      mkBsgsDiagBGVDecryptResidues 4 5 17 2 2 bL gL dL ctL sL eL = [4, 2, 3, 0] ∧
      polyResidues (bgvDecrypt 5 bsgs fun i => mkPartial 5 bsgs i (witLinS i) (witLinEsm i)).coeffs
        = [4, 2, 3, 0] ∧
      mkTotalSumsCombineResidues 4 17 2 2 2 rL ctL sL eL = [10, 7, 7, 5] ∧
      polyResidues (mkCombine ts fun i => mkPartial 2 ts i (witLinS i) (witLinEsm i)).coeffs
        = [10, 7, 7, 5] ∧
      mkTotalSumBFVDecryptResidues 4 5 17 2 2 rL swL ctL sL eL = [4, 1, 2, 3] ∧
      polyResidues (bfvDecrypt 5 tot fun i => mkPartial 1 tot i (witLinS i) (witLinEsm i)).coeffs
        = [4, 1, 2, 3] ∧
      mkTotalSumBGVDecryptResidues 4 5 17 2 2 rL swL ctL sL eL = [4, 2, 3, 0] ∧
      polyResidues (bgvDecrypt 5 tot fun i => mkPartial 5 tot i (witLinS i) (witLinEsm i)).coeffs
        = [4, 2, 3, 0] := by
  intro ctL bL gL rL swL dL sL eL rot1 bsgs ts tot
  have h5 : mkRotStepBGVDecryptResidues 4 5 17 2 2 1
      (List.ofFn fun p => kskResidues (witLinBabyKeys 1 p)) ctL sL eL = [3, 2, 0, 1] := by
    decide +kernel
  have h6 : mkBsgsDiagCombineResidues 4 17 2 2 2 bL gL dL ctL sL eL = [14, 7, 10, 3] := by
    decide +kernel
  have h7 : mkBsgsDiagBFVDecryptResidues 4 5 17 2 2 bL gL dL ctL sL eL = [4, 2, 3, 1] := by
    decide +kernel
  have h8 : mkBsgsDiagBGVDecryptResidues 4 5 17 2 2 bL gL dL ctL sL eL = [4, 2, 3, 0] := by
    decide +kernel
  have h9 : mkTotalSumsCombineResidues 4 17 2 2 2 rL ctL sL eL = [10, 7, 7, 5] := by
    decide +kernel
  have h10 : mkTotalSumBFVDecryptResidues 4 5 17 2 2 rL swL ctL sL eL = [4, 1, 2, 3] := by
    decide +kernel
  have h11 : mkTotalSumBGVDecryptResidues 4 5 17 2 2 rL swL ctL sL eL = [4, 2, 3, 0] := by
    decide +kernel
  exact ⟨h5, (mkRotStepBGVDecryptResidues_eq 2 1 (fun _ _ => by decide) _ _ _ _).symm.trans h5,
    h6, (mkBsgsDiagCombineResidues_eq 2 2 (fun _ => by decide) _ _ _ _ _ _).symm.trans h6,
    h7, (mkBsgsDiagBFVDecryptResidues_eq 2 _ _ _ _ _ _).symm.trans h7,
    h8, (mkBsgsDiagBGVDecryptResidues_eq 2 (fun _ _ _ => by decide) _ _ _ _ _ _).symm.trans h8,
    h9, (mkTotalSumsCombineResidues_eq 2 2 (fun _ => by decide) _ _ _ _).symm.trans h9,
    h10, (mkTotalSumBFVDecryptResidues_eq 2 _ _ _ _ _).symm.trans h10,
    h11, (mkTotalSumBGVDecryptResidues_eq 2 (fun _ _ => by decide) _ _ _ _ _).symm.trans h11⟩

-- Boundary witnesses at `q = 0` covering unguarded zero corners (`r = 0`, `m = 1 ∧ n = 0`,
-- `b = 0 ∨ ℓ = 0`, `n₁ = 0 ∨ n₂ = 0`, `k = 0`, `t = 1`, `t = 2`).
private example :
    let ct10 : MKCiphertext 1 (2 ^ 0) 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![1]⟩
    let ct01 : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct02 : MKCiphertext 0 (2 ^ 1) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1, -1]⟩
    let rk11 : Fin 1 → KeySwitchKey (2 ^ 0) 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let rk10 : Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let rk01 : Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := Fin.elim0
    let rk02 : Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := Fin.elim0
    let s1 : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := ![Negacyclic.ofCoeffs ![1]]
    let e1 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![Negacyclic.ofCoeffs ![-1]]
    mkRotStepResidues 1 0 1 1 0 (List.ofFn fun p => kskResidues (rk11 p)) (mkCtResidues ct10) =
        mkCtResidues (mkRotStep 1 1 0 rk11 ct10) ∧
      mkRotStepResidues 2 0 0 0 1 (List.ofFn fun p => kskResidues (rk02 p)) (mkCtResidues ct02) =
        mkCtResidues (mkRotStep 0 0 1 rk02 ct02) ∧
      mkRotStepResidues 1 0 0 1 1 (List.ofFn fun p => kskResidues (rk11 p)) (mkCtResidues ct10) =
        mkCtResidues (mkRotStep 0 1 1 rk11 ct10) ∧
      mkBsgsDiagResidues 1 0 0 0 [] [[]] [[]] (mkCtResidues ct01) =
        mkCtResidues (mkBsgsDiag 0 0 0 1 Fin.elim0 (fun _ => rk01) (fun _ => Fin.elim0) ct01) ∧
      mkBsgsDiagResidues 1 0 0 0 [[]] [] [] (mkCtResidues ct01) =
        mkCtResidues (mkBsgsDiag 0 0 1 0 (fun _ => rk01) Fin.elim0 Fin.elim0 ct01) ∧
      mkTotalSumsCtResidues 2 0 0 0 [] (mkCtResidues ct02) =
        mkCtResidues (mkTotalSumsCt (m := 1) 0 0 (Fin.elim0 : Fin 0 → Fin 0 →
          KeySwitchKey (2 ^ 1) 0 0) ct02) ∧
      mkTotalSumResidues 1 0 0 1 [] (List.ofFn fun p => kskResidues (rk11 p)) (mkCtResidues ct10) =
        mkCtResidues (mkTotalSum (m := 0) 0 1 Fin.elim0 rk11 ct10) ∧
      mkTotalSumResidues 1 0 1 0 [] (List.ofFn fun p => kskResidues (rk10 p)) (mkCtResidues ct10) =
        mkCtResidues (mkTotalSum (m := 0) 1 0 Fin.elim0 rk10 ct10) ∧
      mkBsgsDiagBGVDecryptResidues 1 3 0 0 0 [] [[[]]] [[]] (mkCtResidues ct10)
          (polyVecResidues fun i => (s1 i).coeffs) (List.ofFn fun i => List.ofFn (e1 i).coeffs) =
        polyResidues (bgvDecrypt 3
          (mkBsgsDiag 0 0 0 1 Fin.elim0 (fun _ => rk10) (fun _ => Fin.elim0) ct10)
          fun i => mkPartial 3
            (mkBsgsDiag 0 0 0 1 Fin.elim0 (fun _ => rk10) (fun _ => Fin.elim0) ct10)
            i (s1 i) (e1 i)).coeffs ∧
      mkTotalSumBGVDecryptResidues 1 2 0 0 0 [] [] (mkCtResidues ct01) [] [] =
        polyResidues (bgvDecrypt 2 (mkTotalSum (m := 0) 0 0 Fin.elim0 rk01 ct01)
          Fin.elim0).coeffs ∧
      mkTotalSumBGVDecryptResidues 1 1 0 1 1 [] (List.ofFn fun p => kskResidues (rk11 p))
          (mkCtResidues ct10) (polyVecResidues fun i => (s1 i).coeffs)
          (List.ofFn fun i => List.ofFn (e1 i).coeffs) =
        polyResidues (bgvDecrypt 1 (mkTotalSum (m := 0) 1 1 Fin.elim0 rk11 ct10)
          fun i => mkPartial 1 (mkTotalSum (m := 0) 1 1 Fin.elim0 rk11 ct10)
            i (s1 i) (e1 i)).coeffs := by
  intro ct10 ct01 ct02 rk11 rk10 rk01 rk02 s1 e1
  exact ⟨mkRotStepResidues_eq 1 0 (by simp) rk11 ct10,
    mkRotStepResidues_eq 0 1 (by decide) rk02 ct02,
    mkRotStepResidues_eq 0 1 (by decide) rk11 ct10,
    by simpa [List.ofFn_zero, List.ofFn_succ] using
      mkBsgsDiagResidues_eq (n₁ := 0) (n₂ := 1) 0 (fun h _ => absurd rfl h)
        Fin.elim0 (fun _ => rk01) (fun _ => Fin.elim0) ct01,
    by simpa [List.ofFn_zero, List.ofFn_succ] using
      mkBsgsDiagResidues_eq (n₁ := 1) (n₂ := 0) 0 (fun _ h => absurd rfl h)
        (fun _ => rk01) Fin.elim0 Fin.elim0 ct01,
    by simpa [List.ofFn_zero] using
      mkTotalSumsCtResidues_eq (k := 0) 0 (fun h => absurd rfl h)
        (Fin.elim0 : Fin 0 → Fin 0 → KeySwitchKey (2 ^ 1) 0 0) ct02,
    by simpa [List.ofFn_zero] using
      mkTotalSumResidues_eq (m := 0) 0 (by decide) Fin.elim0 rk11 ct10,
    by simpa [List.ofFn_zero] using
      mkTotalSumResidues_eq (m := 0) 1 (by decide) Fin.elim0 rk10 ct10,
    by
      have h := mkBsgsDiagBGVDecryptResidues_eq (n := 1) (m := 0) (t := 3) (q := 0) (ℓ := 0)
        (n₁ := 0) (n₂ := 1) 0 (fun _ h _ => absurd rfl h)
        Fin.elim0 (fun _ => rk10) (fun _ => Fin.elim0) ct10 s1 e1
      simpa only [pow_zero, List.ofFn_zero, List.ofFn_succ, Fin.isValue,
        show kskResidues (rk10 0) = [] from rfl] using h,
    by
      have h := mkTotalSumBGVDecryptResidues_eq (n := 0) (m := 0) (t := 2) (q := 0) (ℓ := 0) 0
        (fun _ h => by rcases h with h | h | h <;> omega)
        Fin.elim0 rk01 ct01 Fin.elim0 Fin.elim0
      simpa only [pow_zero, List.ofFn_zero, polyVecResidues,
        show (fun i : Fin 0 => mkPartial 2 (mkTotalSum (m := 0) 0 0 Fin.elim0 rk01 ct01)
          i i.elim0 i.elim0) = Fin.elim0 from funext fun i => i.elim0] using h,
    by
      have h := mkTotalSumBGVDecryptResidues_eq (n := 1) (m := 0) (t := 1) (q := 0) (ℓ := 1) 1
        (fun h => absurd rfl h) Fin.elim0 rk11 ct10 s1 e1
      simpa only [pow_zero, List.ofFn_zero] using h⟩

-- Guard-separation witnesses at `q = 0` for core operations (`mkRotStep`, `mkBsgsDiag`,
-- `mkTotalSumsCt`, `mkTotalSum`).
private example :
    let ct1m : MKCiphertext 1 (2 ^ 0) 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![0]⟩
    let ct01 : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let ct02 : MKCiphertext 0 (2 ^ 1) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1]⟩
    let ct04 : MKCiphertext 0 (2 ^ 2) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩
    let rk11 : Fin 1 → KeySwitchKey (2 ^ 0) 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let rk01 : Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := Fin.elim0
    let rk02 : Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := Fin.elim0
    let rk04 : Fin 0 → KeySwitchKey (2 ^ 2) 0 0 := Fin.elim0
    let dNeg : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => Negacyclic.ofCoeffs ![-1]
    mkRotStepResidues 1 0 1 1 1 (List.ofFn fun p => kskResidues (rk11 p)) (mkCtResidues ct1m) ≠
        mkCtResidues (mkRotStep 1 1 1 rk11 ct1m) ∧
      mkRotStepResidues 4 0 0 0 1 (List.ofFn fun p => kskResidues (rk04 p)) (mkCtResidues ct04) ≠
        mkCtResidues (mkRotStep 0 0 1 rk04 ct04) ∧
      mkBsgsDiagResidues 1 0 0 0 [[]] [[]] [[[-1]]] (mkCtResidues ct01) ≠
        mkCtResidues (mkBsgsDiag 0 0 1 1 (fun _ => rk01) (fun _ => rk01) dNeg ct01) ∧
      mkTotalSumsCtResidues 1 0 0 0 [[]] (mkCtResidues ct01) ≠
        mkCtResidues (mkTotalSumsCt 0 0 (fun _ : Fin 1 => rk01) ct01) ∧
      mkTotalSumResidues 1 0 1 1 [] (List.ofFn fun p => kskResidues (rk11 p)) (mkCtResidues ct1m) ≠
        mkCtResidues (mkTotalSum (m := 0) 1 1 Fin.elim0 rk11 ct1m) ∧
      mkTotalSumResidues 2 0 0 0 [] (List.ofFn fun p => kskResidues (rk02 p)) (mkCtResidues ct02) ≠
        mkCtResidues (mkTotalSum (m := 1) 0 0 Fin.elim0 rk02 ct02) :=
  ⟨fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide),
    fun h => absurd (congrArg MKCtResidues.masks h) (by decide),
    fun h => absurd (congrArg MKCtResidues.body h) (by decide)⟩

-- Guard-separation witnesses at `q = 0` for the five guarded decryption/combine pipelines.
private example :
    let ct1m : MKCiphertext 1 (2 ^ 0) 0 := ⟨![Negacyclic.ofCoeffs ![1]], Negacyclic.ofCoeffs ![0]⟩
    let ct1b : MKCiphertext 1 (2 ^ 0) 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![1]⟩
    let ct01 : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![1]⟩
    let ct01n : MKCiphertext 0 (2 ^ 0) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![-1]⟩
    let ct02 : MKCiphertext 0 (2 ^ 1) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1]⟩
    let ct04 : MKCiphertext 0 (2 ^ 2) 0 := ⟨Fin.elim0, Negacyclic.ofCoeffs ![0, 1, 0, 0]⟩
    let ct10 : MKCiphertext 1 (2 ^ 0) 0 := ⟨![Negacyclic.ofCoeffs ![0]], Negacyclic.ofCoeffs ![0]⟩
    let rk11 : Fin 1 → KeySwitchKey (2 ^ 0) 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩]⟩
    let rk10 : Fin 1 → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let rk01 : Fin 0 → KeySwitchKey (2 ^ 0) 0 0 := Fin.elim0
    let rk02 : Fin 0 → KeySwitchKey (2 ^ 1) 0 0 := Fin.elim0
    let rk04 : Fin 0 → KeySwitchKey (2 ^ 2) 0 0 := Fin.elim0
    let s1 : Fin 1 → Negacyclic (ZMod 0) (2 ^ 0) := ![Negacyclic.ofCoeffs ![1]]
    let e0 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![Negacyclic.ofCoeffs ![0]]
    let e1 : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![Negacyclic.ofCoeffs ![-1]]
    let e1p : Fin 1 → Negacyclic ℤ (2 ^ 0) := ![Negacyclic.ofCoeffs ![1]]
    let dNeg : Fin 1 → Fin 1 → Negacyclic ℤ (2 ^ 0) := fun _ _ => Negacyclic.ofCoeffs ![-1]
    mkRotStepBGVDecryptResidues 1 2 0 0 0 1 (List.ofFn fun p => kskResidues (rk10 p))
        (mkCtResidues ct1b) (polyVecResidues fun i => (s1 i).coeffs)
        (List.ofFn fun i => List.ofFn (e1p i).coeffs) ≠
      polyResidues (bgvDecrypt 2 (mkRotStep 0 0 1 rk10 ct1b)
        fun i => mkPartial 2 (mkRotStep 0 0 1 rk10 ct1b) i (s1 i) (e1p i)).coeffs ∧
    mkRotStepBGVDecryptResidues 1 0 0 0 0 0 (List.ofFn fun p => kskResidues (rk10 p))
        (mkCtResidues ct1m) (polyVecResidues fun i => (s1 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      polyResidues (bgvDecrypt 0 (mkRotStep 0 0 0 rk10 ct1m)
        fun i => mkPartial 0 (mkRotStep 0 0 0 rk10 ct1m) i (s1 i) (e0 i)).coeffs ∧
    mkRotStepBGVDecryptResidues 1 0 0 1 1 1 (List.ofFn fun p => kskResidues (rk11 p))
        (mkCtResidues ct1m) (polyVecResidues fun i => (s1 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      polyResidues (bgvDecrypt 0 (mkRotStep 1 1 1 rk11 ct1m)
        fun i => mkPartial 0 (mkRotStep 1 1 1 rk11 ct1m) i (s1 i) (e0 i)).coeffs ∧
    mkRotStepBGVDecryptResidues 4 0 0 0 0 1 (List.ofFn fun p => kskResidues (rk04 p))
        (mkCtResidues ct04) [] [] ≠
      polyResidues (bgvDecrypt 0 (mkRotStep 0 0 1 rk04 ct04) Fin.elim0).coeffs ∧
    mkRotStepBGVDecryptResidues 1 3 0 0 0 0 [] (mkCtResidues ct01n) [] [] ≠
      polyResidues (bgvDecrypt 3 (mkRotStep 0 0 0 rk01 ct01n) Fin.elim0).coeffs ∧
    mkBsgsDiagCombineResidues 1 0 0 0 0 [[]] [[]] [[[-1]]] (mkCtResidues ct01) [] [] ≠
      polyResidues (mkCombine (mkBsgsDiag 0 0 1 1 (fun _ => rk01) (fun _ => rk01) dNeg ct01)
        Fin.elim0).coeffs ∧
    mkBsgsDiagCombineResidues 1 0 1 0 0 [] [] [] (mkCtResidues ct10)
        (polyVecResidues fun i => (s1 i).coeffs) (List.ofFn fun i => List.ofFn (e1 i).coeffs) ≠
      polyResidues (mkCombine (mkBsgsDiag 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 ct10)
        fun i => mkPartial 1 (mkBsgsDiag 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 ct10)
          i (s1 i) (e1 i)).coeffs ∧
    mkBsgsDiagBGVDecryptResidues 1 0 0 0 0 [[]] [[]] [[[-1]]] (mkCtResidues ct01) [] [] ≠
      polyResidues (bgvDecrypt 0 (mkBsgsDiag 0 0 1 1 (fun _ => rk01) (fun _ => rk01) dNeg ct01)
        Fin.elim0).coeffs ∧
    mkTotalSumsCombineResidues 1 0 0 0 0 [[]] (mkCtResidues ct01) [] [] ≠
      polyResidues (mkCombine (mkTotalSumsCt 0 0 (fun _ : Fin 1 => rk01) ct01) Fin.elim0).coeffs ∧
    mkTotalSumsCombineResidues 1 0 0 0 0 [] (mkCtResidues ct1m)
        (polyVecResidues fun i => (s1 i).coeffs) (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      polyResidues (mkCombine (mkTotalSumsCt 0 0 Fin.elim0 ct1m)
        fun i => mkPartial 0 (mkTotalSumsCt 0 0 Fin.elim0 ct1m) i (s1 i) (e0 i)).coeffs ∧
    mkTotalSumBGVDecryptResidues 1 0 0 0 0 [] (List.ofFn fun p => kskResidues (rk10 p))
        (mkCtResidues ct1m) (polyVecResidues fun i => (s1 i).coeffs)
        (List.ofFn fun i => List.ofFn (e0 i).coeffs) ≠
      polyResidues (bgvDecrypt 0 (mkTotalSum (m := 0) 0 0 Fin.elim0 rk10 ct1m)
        fun i => mkPartial 0 (mkTotalSum (m := 0) 0 0 Fin.elim0 rk10 ct1m)
          i (s1 i) (e0 i)).coeffs ∧
    mkTotalSumBGVDecryptResidues 2 0 0 0 0 [] (List.ofFn fun p => kskResidues (rk02 p))
        (mkCtResidues ct02) [] [] ≠
      polyResidues (bgvDecrypt 0 (mkTotalSum (m := 1) 0 0 Fin.elim0 rk02 ct02)
        Fin.elim0).coeffs ∧
    mkTotalSumBGVDecryptResidues 1 3 0 0 0 [] (List.ofFn fun p => kskResidues (rk01 p))
        (mkCtResidues ct01n) [] [] ≠
      polyResidues (bgvDecrypt 3 (mkTotalSum (m := 0) 0 0 Fin.elim0 rk01 ct01n)
        Fin.elim0).coeffs := by
  decide

end Cslib.Crypto.RLWE.MultiKey
