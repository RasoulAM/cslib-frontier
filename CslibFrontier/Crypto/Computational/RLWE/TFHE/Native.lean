/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Programmable Bootstrapping

Provides full-input polynomial-time native `List ℕ` realizations and uniform
`Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the deterministic TFHE programmable
bootstrapping (PBS) pipeline over `Negacyclic (ZMod q) d` and scalar `LWECiphertext n q`:

1. **Framed binary residue representations** (`encLWECtResidues`, `encLWEKSKResidues`,
   `encBKResidues`, `lweCtResidues`, `lweKSKResidues`, `bkResidues`): pair- and list-framed binary
   residue encodings for scalar LWE ciphertexts, LWE key-switching keys, and RGSW bootstrapping
   keys.
2. **Monomial rotation and scalar LWE operations** (`monomialMulResidues`, `ctMonomialMulResidues`,
   `lweAddResidues`, `lweSubResidues`, `lweNegResidues`, `lwePhaseResidues`, `lweLinCombResidues`,
   `sampleExtractAtResidues`, `sampleExtractResidues`, `lweModSwitchResidues`,
   `lweKeySwitchResidues`). Monomial rotation
   reduces `e` modulo `2 * d` (using `0` when `d = 0`) so `e` stays binary (`encNat`), and LWE
   key-switching caps loop bounds at `min d ksk.length` and `min ℓ_ks row.length` so `d`, `q`,
   `b_ks`, and `ℓ_ks` stay binary (`encNat`).
3. **Blind rotation and end-to-end PBS** (`blindRotateAccResidues`, `blindRotateResidues`,
   `pbsResidues`), reusing `rgswCMuxResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. Folding over `bk.zip a` removes
   any separate unary `n` input, and `pbsResidues` derives the output dimension from `ct.1.length`,
   so every scalar parameter except the ring degree `d` is binary (`encNat`) in blind rotation and
PBS.

## Scope

This module provides native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `LWECiphertext` operations, `sampleExtract`, `lweModSwitch`, `lweKeySwitch`,
monomial rotation, `blindRotateAcc`, `blindRotate`, and `pbs`. Its pair- and list-framed
encodings (`encLWECtResidues`, `encLWEKSKResidues`, `encBKResidues`, `lweCtResidues`,
`lweKSKResidues`, `bkResidues`) are distinct from the flat `List ℕ` encodings
(`encBkResidues`, `encKskResidues`) and `ModuleLWE`-backed `encodeLWECt` in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Encoding.lean`. Sampling, Gaussian/sub-Gaussian
noise analysis, and hardness or security claims belong to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encLWECtResidues`, `Cslib.Crypto.RLWE.TFHE.encLWEKSKResidues`,
  `Cslib.Crypto.RLWE.TFHE.encBKResidues`: framed binary residue encodings for scalar LWE
  ciphertexts, LWE key-switching keys, and RGSW bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.lweCtResidues`, `Cslib.Crypto.RLWE.TFHE.lweKSKResidues`,
  `Cslib.Crypto.RLWE.TFHE.bkResidues`: canonical residue projections of the algebraic records.
* `Cslib.Crypto.RLWE.TFHE.monomialMulResidues`, `Cslib.Crypto.RLWE.TFHE.ctMonomialMulResidues`:
  native negacyclic multiplication by `X^e` on polynomials and RLWE ciphertexts.
* `Cslib.Crypto.RLWE.TFHE.lweAddResidues`, `Cslib.Crypto.RLWE.TFHE.lweSubResidues`,
  `Cslib.Crypto.RLWE.TFHE.lweNegResidues`, `Cslib.Crypto.RLWE.TFHE.lwePhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.lweLinCombResidues`, `Cslib.Crypto.RLWE.TFHE.sampleExtractAtResidues`,
  `Cslib.Crypto.RLWE.TFHE.sampleExtractResidues`,
  `Cslib.Crypto.RLWE.TFHE.lweModSwitchResidues`, `Cslib.Crypto.RLWE.TFHE.lweKeySwitchResidues`:
  native scalar LWE arithmetic, phase, linear combination, sample extraction, modulus switching,
  and base-`2^b` key switching.
* `Cslib.Crypto.RLWE.TFHE.blindRotateAccWithResidues`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateAccResidues`, `Cslib.Crypto.RLWE.TFHE.blindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.pbsResidues`: step-parametric and standard native CMux blind rotation
  and end-to-end programmable bootstrapping.

## Main results

* `Cslib.Crypto.RLWE.TFHE.monomialMulResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.ctMonomialMulResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweAddResidues_eq`, `Cslib.Crypto.RLWE.TFHE.lweSubResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweNegResidues_eq`, `Cslib.Crypto.RLWE.TFHE.lwePhaseResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweLinCombResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.sampleExtractAtResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.sampleExtractResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweModSwitchResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.lweKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateAccWithResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateAccResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.blindRotateResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.pbsResidues_eq`:
  exact agreement with the algebraic TFHE operations on canonical residue projections.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_monomialMulResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_ctMonomialMulResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweAddResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweSubResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweNegResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lwePhaseResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweLinCombResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_sampleExtractAtResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_sampleExtractResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweModSwitchResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweKeySwitchResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_blindRotateAccWithResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_blindRotateAccResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_blindRotateResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_pbsResidues`:
  uniform polynomial-time Turing machine witnesses.
* `Cslib.Crypto.RLWE.TFHE.monomialMulResidues_bounds`,
  `Cslib.Crypto.RLWE.TFHE.rgswExternalProductResidues_bounds`,
  `Cslib.Crypto.RLWE.TFHE.encCtResidues_length_le_of_bounds`:
  length and residue-bound invariants for polynomial-time blind-rotation folds.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016],
  ASIACRYPT 2016, LNCS 10031, 3–33, 2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, 75–92, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix

/-! ### 1. Framed Binary Residue Encodings and Projections -/

/-- Encoding of a scalar LWE ciphertext residue pair `(mask, body)`: `encProd` framing a binary
residue list `encList encNat` and a binary body residue `encNat`. -/
abbrev encLWECtResidues : (List ℕ × ℕ) ↪ List Bool :=
  encProd (encList encNat) encNat

/-- Encoding of an LWE key-switching key residue matrix: `encList (encList encLWECtResidues)`
indexed by source coordinate `j` then gadget digit `r`, with every residue in binary. -/
abbrev encLWEKSKResidues : List (List (List ℕ × ℕ)) ↪ List Bool :=
  encList (encList encLWECtResidues)

/-- Encoding of a TFHE bootstrapping key residue list: `encList encRGSWResidues`, with every
residue in binary (`encNat`). -/
abbrev encBKResidues : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ↪ List Bool :=
  encList encRGSWResidues

/-- Canonical residue pair `(mask, body)` of a scalar LWE ciphertext. -/
@[expose] def lweCtResidues {n q : ℕ} (ct : LWECiphertext n q) : List ℕ × ℕ :=
  (polyResidues ct.mask, ct.body.val)

/-- Canonical residue matrix of a base-`2^b_ks` LWE key-switching key, indexed by `(j, r)`. -/
@[expose] def lweKSKResidues {d n q ℓ_ks : ℕ} (ksk : LWEKeySwitchKey d n q ℓ_ks) :
    List (List (List ℕ × ℕ)) :=
  List.ofFn fun j => List.ofFn fun r => lweCtResidues (ksk.entries j r)

/-- Canonical residue list of a TFHE bootstrapping key, indexed by input bit `i`. -/
@[expose] def bkResidues {d q ℓ n : ℕ} (bk : Fin n → RGSWCiphertext d q ℓ) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :=
  List.ofFn fun i => rgswResidues (bk i)

/-! ### 2. Native TFHE Primitives and End-to-End PBS -/

/-- Native negacyclic multiplication by `X^e` modulo `q` on a length-`d` coefficient list. Reduces
`e` modulo `2 * d` (using `0` when `d = 0`), keeping `e` in binary (`encNat`). -/
@[expose] def monomialMulResidues (d q e : ℕ) (p : List ℕ) : List ℕ :=
  let e' := if d = 0 then 0 else e % (2 * d)
  let r := e' % d
  let qbit := e' / d
  (List.range d).map fun i =>
    let idx := if r ≤ i then i - r else d + i - r
    let v := p.getD idx 0 % q
    if (qbit + if r ≤ i then 0 else 1) % 2 = 0 then v else (q - v) % q

/-- Native negacyclic multiplication of an RLWE ciphertext residue pair by `X^e` modulo `q`. -/
@[expose] def ctMonomialMulResidues (d q e : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (monomialMulResidues d q e ct.1, monomialMulResidues d q e ct.2)

/-- Native componentwise scalar LWE ciphertext addition modulo `q`, truncating the mask to the
shorter input list. -/
@[expose] def lweAddResidues (q : ℕ) (ct₁ ct₂ : List ℕ × ℕ) : List ℕ × ℕ :=
  (addResidues q ct₁.1 ct₂.1, (ct₁.2 + ct₂.2) % q)

/-- Native componentwise scalar LWE ciphertext subtraction modulo `q`, truncating the mask to the
shorter input list. -/
@[expose] def lweSubResidues (q : ℕ) (ct₁ ct₂ : List ℕ × ℕ) : List ℕ × ℕ :=
  (subResidues q ct₁.1 ct₂.1, (((ct₁.2 : ℤ) - (ct₂.2 : ℤ)) % (q : ℤ)).toNat)

/-- Native componentwise scalar LWE ciphertext negation modulo `q`. -/
@[expose] def lweNegResidues (q : ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  (ct.1.map fun x => (q - x % q) % q, (q - ct.2 % q) % q)

/-- Native scalar LWE decryption phase `(ct.2 - ct.1 ⬝ᵥ s) % q`, truncating the dot product to the
shorter list. -/
@[expose] def lwePhaseResidues (q : ℕ) (s : List ℕ) (ct : List ℕ × ℕ) : ℕ :=
  let dot := ((ct.1.zip s).map fun x => x.1 * x.2 % q).sum % q
  ((((ct.2 % q : ℕ) : ℤ) - (dot : ℤ)) % (q : ℤ)).toNat

/-- Native integer-weighted linear combination `∑ r, ws[r] • cts[r]` modulo `q`, outputting a
length-`n` mask list and body residue. -/
@[expose] def lweLinCombResidues (n q : ℕ) (ws : List ℤ) (cts : List (List ℕ × ℕ)) :
    List ℕ × ℕ :=
  let terms := ws.zip cts
  let mask := (List.range n).map fun i =>
    (terms.map fun (wi, mask, _) => ((wi * ((mask.getD i 0 % q : ℕ) : ℤ)) % (q : ℤ)).toNat).sum %
      q
  let body := (terms.map fun (wi, _, body) => ((wi * ((body % q : ℕ) : ℤ)) % (q : ℤ)).toNat).sum % q
  (mask, body)

/-- Direct row-`r` native negacyclic sample extraction producing a length-`d` mask list and body
residue modulo `q`, generalizing coefficient-`0` extraction without constructing a `d × d`
negacyclic multiplication matrix. -/
@[expose] def sampleExtractAtResidues (d q r : ℕ) (ct : List ℕ × List ℕ) : List ℕ × ℕ :=
  let mask := (List.range d).map fun j =>
    if j ≤ r then ct.1.getD (r - j) 0 % q else (q - ct.1.getD (d + r - j) 0 % q) % q
  (mask, ct.2.getD r 0 % q)

/-- Native RLWE-to-LWE sample extraction of coefficient `0`, producing a length-`d` mask list and
body residue modulo `q` by specializing `sampleExtractAtResidues` at `r = 0`. -/
@[expose] def sampleExtractResidues (d q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × ℕ :=
  sampleExtractAtResidues d q 0 ct

/-- Native nearest-integer modulus switching of a scalar LWE ciphertext from `q` to `q'` via
`ZMod.modulusSwitchResidue`. -/
@[expose] def lweModSwitchResidues (q q' : ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  (ct.1.map fun (x : ℕ) => ZMod.modulusSwitchResidue q q' (x : ℤ),
   ZMod.modulusSwitchResidue q q' (ct.2 : ℤ))

/-- Native base-`2^b_ks` LWE key-switching producing a length-`n` mask list and body residue
modulo `q`. Caps the source-coordinate and digit loops at `min ksk.length d` and
`min row.length ℓ_ks`, and caps each shift mask at `min v.size b_ks`, so `d`, `q`, `b_ks`, and
`ℓ_ks` remain binary (`encNat`). -/
@[expose] def lweKeySwitchResidues (d n q b_ks ℓ_ks : ℕ)
    (ksk : List (List (List ℕ × ℕ))) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let nRows := min ksk.length d
  let entries := ((List.range nRows).map fun j =>
    let row := ksk.getD j []
    let v := ct.1.getD j 0 % q
    (List.range (min row.length ℓ_ks)).map fun r =>
      (((v >>> (r * b_ks)) % 2 ^ min v.size b_ks) % q, row.getD r ([], 0))).flatten
  let mask := (List.range n).map fun i =>
    (q - (entries.map fun (dig, emask, _) => dig * (emask.getD i 0 % q) % q).sum % q) % q
  let bodySum := (entries.map fun (dig, _, ebody) => dig * (ebody % q) % q).sum % q
  let body := ((((ct.2 % q : ℕ) : ℤ) - (bodySum : ℤ)) % (q : ℤ)).toNat
  (mask, body)

/-- Step-parametric native CMux blind rotation from an encrypted accumulator `acc₀`, folding over
`bk.zip a` via `ctMonomialMulResidues` and `cmux`. Returns `([], [])` when `d = 0` or `q = 0` so
the fold accumulator stays unconditionally bounded for all `d, q : ℕ`. -/
@[expose] def blindRotateAccWithResidues (d q : ℕ)
    (cmux : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) →
      (List ℕ × List ℕ) → (List ℕ × List ℕ) → List ℕ × List ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (acc₀ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d = 0 || q = 0 then ([], [])
  else
    let init := ctMonomialMulResidues d q (2 * d - b % (2 * d)) acc₀
    (bk.zip a).foldl
      (fun acc p => cmux p.1 acc (ctMonomialMulResidues d q p.2 acc))
      init

/-- Native CMux blind rotation from an encrypted accumulator `acc₀`, specializing
`blindRotateAccWithResidues` to `rgswCMuxResidues`. Returns `([], [])` when `d = 0` or `q = 0`. -/
@[expose] def blindRotateAccResidues (d q b_g ℓ : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (acc₀ : List ℕ × List ℕ) : List ℕ × List ℕ :=
  blindRotateAccWithResidues d q (rgswCMuxResidues d q b_g ℓ) bk a b acc₀

/-- Native CMux blind rotation of a test-polynomial residue list `tv`. -/
@[expose] def blindRotateResidues (d q b_g ℓ : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (a : List ℕ) (b : ℕ) (tv : List ℕ) : List ℕ × List ℕ :=
  blindRotateAccResidues d q b_g ℓ bk a b (List.replicate d 0, tv)

/-- Native end-to-end TFHE programmable bootstrapping: `lweModSwitchResidues` to `2 * d`,
`blindRotateResidues` on `lut`, `sampleExtractResidues`, and `lweKeySwitchResidues` to output
dimension `ct.1.length`. -/
@[expose] def pbsResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (lut : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let acc := blindRotateResidues d q b_g ℓ bk ct_ms.1 ct_ms.2 lut
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 3. Exact Semantic Equivalences -/

private theorem negOne_pow_mod_two_mul {q : ℕ} [NeZero q] (k : ℕ) (z : ZMod q) :
    ((-1 : ZMod q) ^ k * z).val = if k % 2 = 0 then z.val else (q - z.val) % q := by
  rw [← Nat.div_add_mod k 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp [hk]
  · simp [hk, ← ZMod.neg_val']

/-- `monomialMulResidues` agrees with `negacyclicMonomial e * p` on canonical residue lists. -/
theorem monomialMulResidues_eq {d q : ℕ} [NeZero q] (e : ℕ) (p : Negacyclic (ZMod q) d) :
    monomialMulResidues d q e (polyResidues p.coeffs) =
      polyResidues (negacyclicMonomial e * p).coeffs := by
  cases d with
  | zero => simp [monomialMulResidues, polyResidues]
  | succ d =>
    have hd : 0 < d + 1 := Nat.succ_pos d
    have hmod : e % (2 * (d + 1)) % (d + 1) = e % (d + 1) :=
      Nat.mod_mod_of_dvd e (dvd_mul_left (d + 1) 2)
    have hqpar : e % (2 * (d + 1)) / (d + 1) % 2 = e / (d + 1) % 2 := by
      have hdiv : e = (e / (2 * (d + 1))) * (2 * (d + 1)) + e % (2 * (d + 1)) :=
        (Nat.div_add_mod' e (2 * (d + 1))).symm
      have he : e / (d + 1) = e / (2 * (d + 1)) * 2 + e % (2 * (d + 1)) / (d + 1) := by
        conv_lhs => rw [hdiv]
        rw [show e / (2 * (d + 1)) * (2 * (d + 1)) = (d + 1) * (e / (2 * (d + 1)) * 2) by ring,
          Nat.mul_add_div hd]
      rw [he]
      omega
    apply List.ext_getElem (by simp [monomialMulResidues, polyResidues]) fun i hi _ => ?_
    have hid : i < d + 1 := by simpa [monomialMulResidues] using hi
    have hidx : (if e % (d + 1) ≤ i then i - e % (d + 1) else d + 1 + i - e % (d + 1)) < d + 1 := by
      have := Nat.mod_lt e hd
      split_ifs <;> omega
    simp only [monomialMulResidues, Nat.succ_ne_zero, ↓reduceIte, hmod, polyResidues,
      List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Negacyclic.coeffs_negacyclicMonomial_mul,
      negOne_pow_mod_two_mul]
    have hpar : (e % (2 * (d + 1)) / (d + 1) + if e % (d + 1) ≤ i then 0 else 1) % 2 =
        (e / (d + 1) + if e % (d + 1) ≤ i then 0 else 1) % 2 := by
      omega
    rw [hpar]

/-- `ctMonomialMulResidues` agrees with `Ciphertext.mulConst (negacyclicMonomial e)` on canonical
residue lists. -/
theorem ctMonomialMulResidues_eq {d q : ℕ} [NeZero q] (e : ℕ) (ct : Ciphertext d q) :
    ctMonomialMulResidues d q e (ctResidues ct) =
      ctResidues (ct.mulConst (negacyclicMonomial e)) := by
  simp only [ctMonomialMulResidues, ctResidues, monomialMulResidues_eq, Ciphertext.mulConst,
    mul_comm]

/-- `lweAddResidues` agrees with `LWECiphertext` addition on canonical residue pairs. -/
theorem lweAddResidues_eq {n q : ℕ} [NeZero q] (ct₁ ct₂ : LWECiphertext n q) :
    lweAddResidues q (lweCtResidues ct₁) (lweCtResidues ct₂) = lweCtResidues (ct₁ + ct₂) := by
  simp only [lweAddResidues, lweCtResidues, addResidues_polyResidues, LWECiphertext.mask_add,
    LWECiphertext.body_add, ZMod.val_add]

/-- `lweSubResidues` agrees with `LWECiphertext` subtraction on canonical residue pairs. -/
theorem lweSubResidues_eq {n q : ℕ} [NeZero q] (ct₁ ct₂ : LWECiphertext n q) :
    lweSubResidues q (lweCtResidues ct₁) (lweCtResidues ct₂) = lweCtResidues (ct₁ - ct₂) := by
  simp [lweSubResidues, lweCtResidues, subResidues_polyResidues, LWECiphertext.mask_sub,
    LWECiphertext.body_sub, ZMod.toNat_emod_eq_val]

/-- `lweNegResidues` agrees with componentwise negation on canonical residue pairs. -/
theorem lweNegResidues_eq {n q : ℕ} [NeZero q] (ct : LWECiphertext n q) :
    lweNegResidues q (lweCtResidues ct) = (polyResidues (-ct.mask), (-ct.body).val) := by
  apply Prod.ext
  · apply List.ext_getElem (by simp [lweNegResidues, lweCtResidues, polyResidues]) fun i hi _ => ?_
    simp [lweNegResidues, lweCtResidues, polyResidues, Nat.mod_eq_of_lt (ZMod.val_lt _),
      ← ZMod.neg_val']
  · simp [lweNegResidues, lweCtResidues, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.neg_val']

/-- `lwePhaseResidues` agrees with `LWECiphertext.phase` on canonical residue pairs. -/
theorem lwePhaseResidues_eq {n q : ℕ} [NeZero q] (s : Fin n → ZMod q) (ct : LWECiphertext n q) :
    lwePhaseResidues q (polyResidues s) (lweCtResidues ct) = (ct.phase s).val := by
  have hdot :
      (((polyResidues ct.mask).zip (polyResidues s)).map fun x => x.1 * x.2 % q).sum % q =
      (ct.mask ⬝ᵥ s).val := by
    have hmap : ((polyResidues ct.mask).zip (polyResidues s)).map (fun x => x.1 * x.2 % q) =
        List.ofFn fun i => (ct.mask i * s i).val :=
      List.ext_getElem (by simp [polyResidues]) fun i _ _ => by
        simp [polyResidues, ZMod.val_mul]
    rw [hmap, List.sum_ofFn, ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)),
      ZMod.natCast_mod, Nat.cast_sum]
    congr 1
    simp [dotProduct]
  rw [lwePhaseResidues, lweCtResidues, hdot, Nat.mod_eq_of_lt (ZMod.val_lt ct.body),
    ZMod.toNat_emod_eq_val]
  simp [LWECiphertext.phase]

/-- `lweLinCombResidues` agrees with `lweLinComb` on canonical residue pairs. -/
theorem lweLinCombResidues_eq {n q k : ℕ} [NeZero q] (w : Fin k → ℤ)
    (cts : Fin k → LWECiphertext n q) :
    lweLinCombResidues n q (List.ofFn w) (List.ofFn fun r => lweCtResidues (cts r)) =
      lweCtResidues (lweLinComb w cts) := by
  have hterm (f : Fin k → ZMod q) :
      ((List.ofFn fun r => (((w r * ((f r).val : ℤ)) % (q : ℤ)).toNat)).sum % q) =
      (∑ r : Fin k, (w r : ZMod q) * f r).val := by
    rw [List.sum_ofFn, ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)),
      ZMod.natCast_mod, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ZMod.toNat_emod_eq_val]
    simp
  apply Prod.ext
  · apply List.ext_getElem
      (by simp [lweLinCombResidues, lweCtResidues, polyResidues]) fun i hi _ => ?_
    have hin : i < n := by simpa [lweLinCombResidues] using hi
    have hmap : ((List.ofFn w).zip (List.ofFn fun r => lweCtResidues (cts r))).map
        (fun (wi, mask, _) => ((wi * ((mask.getD i 0 % q : ℕ) : ℤ)) % (q : ℤ)).toNat) =
        List.ofFn fun r => ((w r * (((cts r).mask ⟨i, hin⟩).val : ℤ)) % (q : ℤ)).toNat := by
      apply List.ext_getElem (by simp) fun r _ _ => ?_
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, lweCtResidues,
        polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hin, ↓reduceDIte,
        Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hlhs : (lweLinCombResidues n q (List.ofFn w)
        (List.ofFn fun r => lweCtResidues (cts r))).1[i] =
        (List.ofFn fun r => ((w r * (((cts r).mask ⟨i, hin⟩).val : ℤ)) % (q : ℤ)).toNat).sum %
          q := by
      simp only [lweLinCombResidues, List.getElem_map, List.getElem_range]
      rw [hmap]
    rw [hlhs]
    simpa [lweCtResidues, polyResidues, lweLinComb] using hterm fun r => (cts r).mask ⟨i, hin⟩
  · have hmap : ((List.ofFn w).zip (List.ofFn fun r => lweCtResidues (cts r))).map
        (fun (wi, _, body) => ((wi * ((body % q : ℕ) : ℤ)) % (q : ℤ)).toNat) =
        List.ofFn fun r => ((w r * (((cts r).body).val : ℤ)) % (q : ℤ)).toNat := by
      apply List.ext_getElem (by simp) fun r _ _ => ?_
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, lweCtResidues,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hlhs : (lweLinCombResidues n q (List.ofFn w)
        (List.ofFn fun r => lweCtResidues (cts r))).2 =
        (List.ofFn fun r => ((w r * (((cts r).body).val : ℤ)) % (q : ℤ)).toNat).sum % q := by
      simp only [lweLinCombResidues]
      rw [hmap]
    rw [hlhs]
    simpa [lweCtResidues, lweLinComb] using hterm fun r => (cts r).body

/-- `sampleExtractAtResidues` agrees with row-`r` negacyclic extraction whenever
`r.val + 1 < d → 0 < q` (when `r.val + 1 = d`, no coefficient is negated and both sides agree even
at `q = 0`). -/
theorem sampleExtractAtResidues_eq {d q : ℕ} (r : Fin d) (hq : r.val + 1 < d → 0 < q)
    (ct : Ciphertext d q) :
    sampleExtractAtResidues d q r.val (ctResidues ct) =
      lweCtResidues ⟨Cslib.rotMatrix ct.mask.coeffs r, ct.body.coeffs r⟩ := by
  have hmod (z : ZMod q) : z.val % q = z.val := by
    cases q with
    | zero => exact Nat.mod_zero z.val
    | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt z)
  apply Prod.ext
  · apply List.ext_getElem (by simp [sampleExtractAtResidues, lweCtResidues, polyResidues])
      fun j hj _ => ?_
    have hjd : j < d := by simpa [sampleExtractAtResidues] using hj
    simp only [sampleExtractAtResidues, List.getElem_map, List.getElem_range, ctResidues,
      lweCtResidues, polyResidues, List.getElem_ofFn, Cslib.rotMatrix, Matrix.of_apply]
    split_ifs with hle
    · have hsub : r.val - j < d := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hsub, ↓reduceDIte,
        Option.getD_some, hmod]
    · have hlt : r.val + 1 < d := by omega
      let : NeZero q := ⟨(hq hlt).ne'⟩
      have hidx : d + r.val - j < d := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
        Option.getD_some, hmod, ZMod.neg_val']
  · simp only [sampleExtractAtResidues, ctResidues, lweCtResidues, polyResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.getD_some, hmod]

/-- `sampleExtractResidues` agrees with `sampleExtract` on canonical residue lists. -/
theorem sampleExtractResidues_eq {d q : ℕ} [NeZero d] [NeZero q] (ct : Ciphertext d q) :
    sampleExtractResidues d q (ctResidues ct) = lweCtResidues (sampleExtract ct) := by
  rw [sampleExtractResidues, sampleExtractAtResidues_eq ⟨0, NeZero.pos d⟩
    (fun _ => NeZero.pos q) ct]
  congr 2
  · funext j
    by_cases hj : j.val = 0
    · simp [Cslib.rotMatrix, sampleExtract_mask, show j = 0 from Fin.ext hj]
    · simp [Cslib.rotMatrix, sampleExtract_mask, hj,
        show j ≠ 0 from fun h => hj (congrArg Fin.val h)]
  · simp [sampleExtract_body]

/-- `lweModSwitchResidues` agrees with `lweModSwitch` on canonical residue pairs for all moduli
`q, q' : ℕ` (including `q = 0` and `q' = 0`). -/
theorem lweModSwitchResidues_eq {n q q' : ℕ} (ct : LWECiphertext n q) :
    lweModSwitchResidues q q' (lweCtResidues ct) = lweCtResidues (lweModSwitch q' ct) := by
  apply Prod.ext
  · simp only [lweModSwitchResidues, lweCtResidues, polyResidues, List.map_ofFn,
      lweModSwitch_mask, Function.comp_def, Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq]
  · rw [lweModSwitchResidues, lweCtResidues, lweCtResidues, lweModSwitch_body]
    exact Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q q' ct.body

private theorem lweKeySwitch_entries_eq {d n q ℓ_ks : ℕ} [NeZero q] (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext d q) :
    ((List.range (min (lweKSKResidues ksk).length d)).map fun j =>
      let row := (lweKSKResidues ksk).getD j []
      let v := (lweCtResidues ct).1.getD j 0 % q
      (List.range (min row.length ℓ_ks)).map fun r =>
        (((v >>> (r * b_ks)) % 2 ^ min v.size b_ks) % q, row.getD r ([], 0))).flatten =
    (List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
      ((Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val,
        lweCtResidues (ksk.entries j r))).flatten := by
  have hlen : (lweKSKResidues ksk).length = d := by simp [lweKSKResidues]
  rw [hlen, Nat.min_self]
  congr 1
  apply List.ext_getElem (by simp) fun j hj _ => ?_
  have hjd : j < d := by simpa using hj
  have hrow : (lweKSKResidues ksk).getD j [] =
      List.ofFn fun r : Fin ℓ_ks => lweCtResidues (ksk.entries ⟨j, hjd⟩ r) := by
    simp [lweKSKResidues, List.getD_eq_getElem?_getD, hjd]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, hrow, List.length_ofFn,
    Nat.min_self]
  apply List.ext_getElem (by simp) fun r hr _ => ?_
  have hrℓ : r < ℓ_ks := by simpa using hr
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, lweCtResidues, polyResidues,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjd, hrℓ, ↓reduceDIte, Option.getD_some,
    Nat.mod_eq_of_lt (ZMod.val_lt _), Radix.digit_mod_min_size, Radix.digit_eq_div_pow_mod,
    ← pow_mul, mul_comm b_ks r, ZMod.val_natCast]

/-- `lweKeySwitchResidues` agrees with `lweKeySwitch` on canonical residue representations. -/
theorem lweKeySwitchResidues_eq {d n q ℓ_ks : ℕ} [NeZero q] (b_ks : ℕ)
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (ct : LWECiphertext d q) :
    lweKeySwitchResidues d n q b_ks ℓ_ks (lweKSKResidues ksk) (lweCtResidues ct) =
      lweCtResidues (lweKeySwitch b_ks ksk ct) := by
  have hsum (f : Fin d → Fin ℓ_ks → ZMod q) :
      ((List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
          (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val *
            (f j r).val % q).flatten).sum % q =
      (∑ j : Fin d, ∑ r : Fin ℓ_ks,
        (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q) * f j r).val := by
    rw [List.sum_flatten, List.map_ofFn, List.sum_ofFn,
      ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [List.sum_ofFn]
  rw [lweKeySwitchResidues]
  dsimp only
  rw [lweKeySwitch_entries_eq]
  apply Prod.ext
  · apply List.ext_getElem
      (by simp [lweCtResidues, polyResidues]) fun i hi _ => ?_
    have hin : i < n := by simpa using hi
    have hmap : ((List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
        ((Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val,
          lweCtResidues (ksk.entries j r))).flatten).map
          (fun (dig, emask, _) => dig * (emask.getD i 0 % q) % q) =
        (List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
          (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val *
            ((ksk.entries j r).mask ⟨i, hin⟩).val % q).flatten := by
      simp [List.map_flatten, List.map_ofFn, Function.comp_def, lweCtResidues, polyResidues,
        List.getD_eq_getElem?_getD, hin]
    have hval := hsum fun j r => (ksk.entries j r).mask ⟨i, hin⟩
    simp only [List.getElem_map, List.getElem_range]
    rw [hmap, hval, ← ZMod.neg_val']
    simp [lweCtResidues, polyResidues, lweKeySwitch_mask]
  · have hmap : ((List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
        ((Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val,
          lweCtResidues (ksk.entries j r))).flatten).map
          (fun (dig, _, ebody) => dig * (ebody % q) % q) =
        (List.ofFn fun j : Fin d => List.ofFn fun r : Fin ℓ_ks =>
          (Radix.digit (2 ^ b_ks) (ct.mask j).val r.val : ZMod q).val *
            ((ksk.entries j r).body).val % q).flatten := by
      simp [List.map_flatten, List.map_ofFn, Function.comp_def, lweCtResidues]
    rw [hmap, hsum fun j r => (ksk.entries j r).body]
    simp [lweCtResidues, lweKeySwitch_body, Nat.mod_eq_of_lt (ZMod.val_lt _),
      ZMod.toNat_emod_eq_val]

/-- `blindRotateAccWithResidues` agrees with `blindRotateAccWith` on canonical residue lists,
guarding `0 < q` on `d ≠ 0 →` (holding unconditionally when `d = 0`). -/
theorem blindRotateAccWithResidues_eq {d q ℓ n : ℕ} (hq : d ≠ 0 → 0 < q)
    (cmuxR : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) →
      (List ℕ × List ℕ) → (List ℕ × List ℕ) → List ℕ × List ℕ)
    (cmux : RGSWCiphertext d q ℓ → Ciphertext d q → Ciphertext d q → Ciphertext d q)
    (hcmux : d ≠ 0 → ∀ C ct₀ ct₁,
      cmuxR (rgswResidues C) (ctResidues ct₀) (ctResidues ct₁) = ctResidues (cmux C ct₀ ct₁))
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    blindRotateAccWithResidues d q cmuxR (bkResidues bk) (polyResidues a) b.val
        (ctResidues acc₀) =
      ctResidues (blindRotateAccWith (fun i => cmux (bk i)) a b acc₀) := by
  cases d with
  | zero => simp [blindRotateAccWithResidues, ctResidues, polyResidues]
  | succ d =>
    have : NeZero q := ⟨(hq (Nat.succ_ne_zero d)).ne'⟩
    have : NeZero (2 * (d + 1)) := ⟨by omega⟩
    have hb : 2 * (d + 1) - b.val % (2 * (d + 1)) = 2 * (d + 1) - b.val := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt b)]
    have hzip : (bkResidues bk).zip (polyResidues a) =
        List.ofFn fun i : Fin n => (rgswResidues (bk i), (a i).val) :=
      List.ext_getElem (by simp [bkResidues, polyResidues]) fun _ _ _ => by
        simp [bkResidues, polyResidues]
    rw [blindRotateAccWithResidues,
      show (d + 1 = 0 || q = 0) = false by simp [NeZero.ne q],
      ite_eq_right Bool.false_ne_true, hb, hzip, ctMonomialMulResidues_eq, blindRotateAccWith_eq]
    have hfold : ∀ (m : ℕ) (bk' : Fin m → RGSWCiphertext (d + 1) q ℓ)
        (a' : Fin m → ZMod (2 * (d + 1))) (init : Ciphertext (d + 1) q),
        (List.ofFn fun i : Fin m => (rgswResidues (bk' i), (a' i).val)).foldl
          (fun acc p => cmuxR p.1 acc (ctMonomialMulResidues (d + 1) q p.2 acc))
          (ctResidues init) =
        ctResidues (Fin.foldl m (fun acc i =>
          cmux (bk' i) acc (acc.mulConst (negacyclicMonomial (a' i).val))) init) := by
      intro m
      induction m with
      | zero =>
        intro _ _ _
        simp
      | succ k ih =>
        intro bk' a' init
        rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
          List.foldl_nil, Fin.foldl_succ_last, ih, ctMonomialMulResidues_eq,
          hcmux (Nat.succ_ne_zero d)]
    exact hfold n bk a (acc₀.mulConst (negacyclicMonomial (2 * (d + 1) - b.val)))

/-- `blindRotateAccResidues` agrees with `blindRotateAcc` on canonical residue lists. -/
theorem blindRotateAccResidues_eq {d q ℓ n : ℕ} [NeZero q] (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (acc₀ : Ciphertext d q) :
    blindRotateAccResidues d q b_g ℓ (bkResidues bk) (polyResidues a) b.val (ctResidues acc₀) =
      ctResidues (blindRotateAcc b_g bk a b acc₀) := by
  rw [blindRotateAccResidues, blindRotateAcc_eq, ← blindRotateAccWith_eq]
  exact blindRotateAccWithResidues_eq (fun _ => NeZero.pos q) (rgswCMuxResidues d q b_g ℓ)
    (rgswCMux b_g ℓ) (fun _ => rgswCMuxResidues_eq b_g) bk a b acc₀

/-- `blindRotateResidues` agrees with `blindRotate` on canonical residue lists. -/
theorem blindRotateResidues_eq {d q ℓ n : ℕ} [NeZero q] (b_g : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    blindRotateResidues d q b_g ℓ (bkResidues bk) (polyResidues a) b.val (polyResidues tv.coeffs) =
      ctResidues (blindRotate b_g bk a b tv) := by
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  rw [blindRotateResidues, hzero]
  change blindRotateAccResidues d q b_g ℓ (bkResidues bk) (polyResidues a) b.val
    (ctResidues ⟨0, tv⟩) = _
  rw [blindRotateAccResidues_eq, blindRotateAcc_eq, blindRotate_eq]
  simp [Ciphertext.mulConst]

/-- `pbsResidues` agrees with `pbs` on canonical residue representations. -/
theorem pbsResidues_eq {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    pbsResidues d q b_g b_ks ℓ ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (polyResidues (testPoly f).coeffs) (lweCtResidues ct) =
      lweCtResidues (pbs b_g b_ks bk ksk f ct) := by
  have hlen : (lweCtResidues ct).1.length = n := by simp [lweCtResidues, polyResidues]
  rw [pbsResidues]
  dsimp only
  rw [lweModSwitchResidues_eq, hlen, lweCtResidues, blindRotateResidues_eq,
    sampleExtractResidues_eq, lweKeySwitchResidues_eq, pbs_eq]

/-! ### 4. Uniform Polynomial-Time Turing Machine Witnesses -/

private theorem blindRotateAcc_step_inv (d q b_g ℓ : ℕ) (hq : q ≠ 0)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (acc rot : List ℕ × List ℕ)
    (hacc : acc.1.length ≤ d ∧ acc.2.length ≤ d ∧
      (∀ r ∈ acc.1, r < q) ∧ (∀ r ∈ acc.2, r < q)) :
    let out := rgswCMuxResidues d q b_g ℓ C acc rot
    out.1.length ≤ d ∧ out.2.length ≤ d ∧
      (∀ r ∈ out.1, r < q) ∧ (∀ r ∈ out.2, r < q) := by
  have hadd (l₁ l₂ : List ℕ) (h₁ : l₁.length ≤ d) :
      (addResidues q l₁ l₂).length ≤ d ∧ ∀ r ∈ addResidues q l₁ l₂, r < q :=
    ⟨by simp only [addResidues, List.length_map, List.length_zip]
        exact (Nat.min_le_left _ _).trans h₁,
     fun r hr => by
       rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
       exact Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩
  have h1 := hadd acc.1 (rgswExternalProductResidues d q b_g ℓ C
    (ctSubResidues q rot acc)).1 hacc.1
  have h2 := hadd acc.2 (rgswExternalProductResidues d q b_g ℓ C
    (ctSubResidues q rot acc)).2 hacc.2.1
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- Every output of `monomialMulResidues` has length at most `d` and every residue strictly below
`q` whenever `d ≠ 0 → q ≠ 0`. -/
theorem monomialMulResidues_bounds (d q e : ℕ) (hq : d ≠ 0 → q ≠ 0) (p : List ℕ) :
    (monomialMulResidues d q e p).length ≤ d ∧
      ∀ r ∈ monomialMulResidues d q e p, r < q := by
  by_cases hd : d = 0
  · subst hd
    simp [monomialMulResidues]
  have hpos : 0 < q := Nat.pos_of_ne_zero (hq hd)
  refine ⟨by simp [monomialMulResidues], ?_⟩
  intro r hr
  simp only [monomialMulResidues, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩
  split_ifs <;> exact Nat.mod_lt _ hpos

/-- Both output coordinate lists of `rgswExternalProductResidues` have length at most `d` and
every residue strictly below `q` whenever `d ≠ 0 → q ≠ 0`. -/
theorem rgswExternalProductResidues_bounds (d q b ℓ : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (acc : List ℕ × List ℕ) :
    (rgswExternalProductResidues d q b ℓ C acc).1.length ≤ d ∧
      (rgswExternalProductResidues d q b ℓ C acc).2.length ≤ d ∧
      (∀ r ∈ (rgswExternalProductResidues d q b ℓ C acc).1, r < q) ∧
      (∀ r ∈ (rgswExternalProductResidues d q b ℓ C acc).2, r < q) := by
  by_cases hd : d = 0
  · subst hd
    simp [rgswExternalProductResidues, addResidues, negacyclicInnerResidues]
  have hadd (u₁ u₂ r₁ r₂ : List (List ℕ)) :
      (addResidues q (negacyclicInnerResidues d q u₁ r₁)
        (negacyclicInnerResidues d q u₂ r₂)).length ≤ d ∧
      ∀ r ∈ addResidues q (negacyclicInnerResidues d q u₁ r₁)
        (negacyclicInnerResidues d q u₂ r₂), r < q :=
    ⟨by simp [addResidues, negacyclicInnerResidues], fun _ hr => by
      rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero (hq hd))⟩
  exact ⟨(hadd _ _ _ _).1, (hadd _ _ _ _).1, (hadd _ _ _ _).2, (hadd _ _ _ _).2⟩

/-- `monomialMulResidues` is computable in polynomial time with unary `d` and binary `q`, `e`. -/
@[fun_prop]
theorem computableInPolyTime_monomialMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q e : α → ℕ} {p : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hp : ComputableInPolyTime p enc (encList encNat)) :
    ComputableInPolyTime (fun x => monomialMulResidues (d x) (q x) (e x) (p x))
      enc (encList encNat) := by
  have he' : ComputableInPolyTime
      (fun x => if d x = 0 then 0 else e x % (2 * d x)) enc encUnary := by
    have hEq : (fun x => if d x = 0 then 0 else e x % (2 * d x)) =
        fun x => min (2 * d x) (e x % (2 * d x)) := funext fun x => by
      by_cases h : d x = 0
      · simp [h]
      · rw [ite_eq_right h]
        exact (Nat.min_eq_right
          (Nat.mod_lt _ (Nat.mul_pos two_pos (Nat.pos_of_ne_zero h))).le).symm
    rw [hEq]
    realize_ppt
  unfold monomialMulResidues
  dsimp only
  realize_ppt

/-- `ctMonomialMulResidues` is computable in polynomial time with unary `d` and binary `q`, `e`. -/
@[fun_prop]
theorem computableInPolyTime_ctMonomialMulResidues {α : Type} {enc : α ↪ List Bool}
    {d q e : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (he : ComputableInPolyTime e enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctMonomialMulResidues (d x) (q x) (e x) (ct x))
      enc encCtResidues := by
  realize_ppt [ctMonomialMulResidues]

/-- `lweAddResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_lweAddResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lweAddResidues (q x) (ct₁ x) (ct₂ x))
      enc encLWECtResidues := by
  realize_ppt [lweAddResidues]

/-- `lweSubResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_lweSubResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct₁ ct₂ : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (h₁ : ComputableInPolyTime ct₁ enc encLWECtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lweSubResidues (q x) (ct₁ x) (ct₂ x))
      enc encLWECtResidues := by
  realize_ppt [lweSubResidues]

/-- `lweNegResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_lweNegResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ct : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lweNegResidues (q x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [lweNegResidues]

/-- `lwePhaseResidues` is computable in polynomial time with binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_lwePhaseResidues {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lwePhaseResidues (q x) (s x) (ct x)) enc encNat := by
  realize_ppt [lwePhaseResidues]

/-- `lweLinCombResidues` is computable in polynomial time with unary `n` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_lweLinCombResidues {α : Type} {enc : α ↪ List Bool}
    {n q : α → ℕ} {ws : α → List ℤ} {cts : α → List (List ℕ × ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hws : ComputableInPolyTime ws enc (encList encIntBin))
    (hcts : ComputableInPolyTime cts enc (encList encLWECtResidues)) :
    ComputableInPolyTime (fun x => lweLinCombResidues (n x) (q x) (ws x) (cts x))
      enc encLWECtResidues := by
  unfold lweLinCombResidues
  realize_ppt

/-- `sampleExtractAtResidues` is computable in polynomial time with unary `d` and binary `q`,
`r`. -/
@[fun_prop]
theorem computableInPolyTime_sampleExtractAtResidues {α : Type} {enc : α ↪ List Bool}
    {d q r : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => sampleExtractAtResidues (d x) (q x) (r x) (ct x))
      enc encLWECtResidues := by
  let r' (x : α) := min (d x + (ct x).1.length + (ct x).2.length) (r x)
  have hr' : ComputableInPolyTime r' enc encUnary :=
    ComputableInPolyTime.binary_min_unary' (by realize_ppt) hr
  have hcomp : ComputableInPolyTime
      (fun x => sampleExtractAtResidues (d x) (q x) (r' x) (ct x)) enc encLWECtResidues := by
    unfold sampleExtractAtResidues
    realize_ppt
  refine hcomp.of_enc_eq fun x => congrArg encLWECtResidues ?_
  have hget (l : List ℕ) {i j : ℕ} (hi : l.length ≤ i) (hj : l.length ≤ j) :
      l.getD i 0 = l.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hi, List.getElem?_eq_none hj]
  by_cases hle : r x ≤ d x + (ct x).1.length + (ct x).2.length
  · simp [r', Nat.min_eq_right hle]
  · apply Prod.ext
    · apply List.ext_getElem (by simp [sampleExtractAtResidues]) fun j hj _ => ?_
      have hjd : j < d x := by simpa [sampleExtractAtResidues] using hj
      simp only [sampleExtractAtResidues, List.getElem_map, List.getElem_range, r',
        Nat.min_eq_left (Nat.le_of_not_ge hle), show j ≤ d x + (ct x).1.length + (ct x).2.length
          by omega, show j ≤ r x by omega, ↓reduceIte]
      exact congrArg (· % q x) (hget (ct x).1 (by omega) (by omega))
    · simp only [sampleExtractAtResidues, r', Nat.min_eq_left (Nat.le_of_not_ge hle)]
      exact congrArg (· % q x) (hget (ct x).2 (by omega) (by omega))

/-- `sampleExtractResidues` is computable in polynomial time with unary `d` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_sampleExtractResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => sampleExtractResidues (d x) (q x) (ct x))
      enc encLWECtResidues :=
  computableInPolyTime_sampleExtractAtResidues hd hq (by realize_ppt) hct

/-- `lweModSwitchResidues` is computable in polynomial time with binary `q`, `q'`. -/
@[fun_prop]
theorem computableInPolyTime_lweModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {q q' : α → ℕ} {ct : α → List ℕ × ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime (fun x => lweModSwitchResidues (q x) (q' x) (ct x))
      enc encLWECtResidues := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [lweModSwitchResidues]

/-- `lweKeySwitchResidues` is computable in polynomial time with unary `n` and binary `d`, `q`,
`b_ks`, `ℓ_ks`. -/
@[fun_prop]
theorem computableInPolyTime_lweKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d n q b_ks ℓ_ks : α → ℕ}
    {ksk : α → List (List (List ℕ × ℕ))} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encNat)
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ_ks enc encNat)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => lweKeySwitchResidues (d x) (n x) (q x) (b_ks x) (ℓ_ks x) (ksk x) (ct x))
      enc encLWECtResidues := by
  unfold lweKeySwitchResidues
  realize_ppt

/-- Encoded-length bound for an RLWE ciphertext accumulator with both coordinate lists of length at
most `d` and every residue strictly below `q` (which forces `acc = ([], [])` when `q = 0`). -/
theorem encCtResidues_length_le_of_bounds (d q : ℕ) (acc : List ℕ × List ℕ)
    (hinv : acc.1.length ≤ d ∧ acc.2.length ≤ d ∧
      (∀ r ∈ acc.1, r < q) ∧ (∀ r ∈ acc.2, r < q)) :
    (encCtResidues acc).length ≤ 3 * (d * (2 * (encNat q).length + 1)) + 1 := by
  have h1 := length_encList_le_mul encNat hinv.1 fun _ hr =>
    length_encNat_mono (hinv.2.2.1 _ hr).le
  have h2 := length_encList_le_mul encNat hinv.2.1 fun _ hr =>
    length_encNat_mono (hinv.2.2.2 _ hr).le
  have hprod : (encCtResidues acc).length ≤
      2 * (encList encNat acc.1).length + 1 + (encList encNat acc.2).length := by
    simp [encCtResidues, encProd_apply, List.length_append, length_delimit]
  linarith

/-- `blindRotateAccWithResidues` is computable in polynomial time with unary `d` and binary `q`,
`b`, given a polynomial-time, bound-preserving CMux step `cmux`. -/
theorem computableInPolyTime_blindRotateAccWithResidues {α : Type} {enc : α ↪ List Bool}
    {d q b : α → ℕ}
    {cmux : α → (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) →
      (List ℕ × List ℕ) → (List ℕ × List ℕ) → List ℕ × List ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a : α → List ℕ} {acc₀ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (hacc₀ : ComputableInPolyTime acc₀ enc encCtResidues)
    (hcmux : ComputableInPolyTime
      (fun t : (α × (List ℕ × List ℕ)) ×
          ((List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ) =>
        if d t.1.1 = 0 || q t.1.1 = 0 then ([], [])
        else cmux t.1.1 t.2.1 t.1.2 (ctMonomialMulResidues (d t.1.1) (q t.1.1) t.2.2 t.1.2))
      (encProd (encProd enc encCtResidues) (encProd encRGSWResidues encNat)) encCtResidues)
    (hcmux_bd : ∀ x C acc rot, d x ≠ 0 → q x ≠ 0 →
      acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧
        (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x) →
      rot.1.length ≤ d x ∧ rot.2.length ≤ d x ∧
        (∀ r ∈ rot.1, r < q x) ∧ (∀ r ∈ rot.2, r < q x) →
      (cmux x C acc rot).1.length ≤ d x ∧ (cmux x C acc rot).2.length ≤ d x ∧
        (∀ r ∈ (cmux x C acc rot).1, r < q x) ∧ (∀ r ∈ (cmux x C acc rot).2, r < q x)) :
    ComputableInPolyTime
      (fun x => blindRotateAccWithResidues (d x) (q x) (cmux x) (bk x) (a x) (b x) (acc₀ x))
      enc encCtResidues := by
  let init (x : α) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then ([], [])
    else ctMonomialMulResidues (d x) (q x) (2 * d x - b x % (2 * d x)) (acc₀ x)
  let step (x : α) (acc : List ℕ × List ℕ)
      (e : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ) : List ℕ × List ℕ :=
    if d x = 0 || q x = 0 then ([], [])
    else cmux x e.1 acc (ctMonomialMulResidues (d x) (q x) e.2 acc)
  let inv (x : α) (acc : List ℕ × List ℕ) : Prop :=
    acc.1.length ≤ d x ∧ acc.2.length ≤ d x ∧ (∀ r ∈ acc.1, r < q x) ∧ (∀ r ∈ acc.2, r < q x)
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB : PolyBounded (fun x => (enc x).length) (fun x => (encNat (q x)).length) :=
    hq.polyBounded_length
  have hfold : ComputableInPolyTime (fun x => ((bk x).zip (a x)).foldl (step x) (init x))
      enc encCtResidues :=
    ComputableInPolyTime.foldlWith_inv
      (encP := enc) (encA := encProd encRGSWResidues encNat)
      (encL := encList (encProd encRGSWResidues encNat)) (encB := encCtResidues)
      ComputableInPolyTime.id' (by realize_ppt)
      (by
        dsimp only [init]
        realize_ppt)
      hcmux inv
      (fun x => by
        by_cases h0 : d x = 0 ∨ q x = 0
        · simp [inv, init, h0]
        · push Not at h0
          have hb0 : (d x = 0 || q x = 0) = false := by simp [h0.1, h0.2]
          simp only [inv, init, hb0, Bool.false_eq_true, ↓reduceIte]
          have h1 := monomialMulResidues_bounds (d x) (q x) (2 * d x - b x % (2 * d x))
            (fun _ => h0.2) (acc₀ x).1
          have h2 := monomialMulResidues_bounds (d x) (q x) (2 * d x - b x % (2 * d x))
            (fun _ => h0.2) (acc₀ x).2
          exact ⟨h1.1, h2.1, h1.2, h2.2⟩)
      (fun x acc entry _ hinv => by
        by_cases h0 : d x = 0 ∨ q x = 0
        · simp [inv, step, h0]
        · push Not at h0
          have hb0 : (d x = 0 || q x = 0) = false := by simp [h0.1, h0.2]
          simp only [inv, step, hb0, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
          have h1 := monomialMulResidues_bounds (d x) (q x) entry.2 (fun _ => h0.2) acc.1
          have h2 := monomialMulResidues_bounds (d x) (q x) entry.2 (fun _ => h0.2) acc.2
          exact hcmux_bd x entry.1 acc _ h0.1 h0.2 hinv ⟨h1.1, h2.1, h1.2, h2.2⟩)
      (size := fun x => 3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
      (by growth_poly) (fun x acc hinv => encCtResidues_length_le_of_bounds (d x) (q x) acc hinv)
  refine ComputableInPolyTime.of_enc_eq hfold fun x => congrArg encCtResidues ?_
  by_cases h0 : d x = 0 ∨ q x = 0
  · have hb0 : (d x = 0 || q x = 0) = true := by rcases h0 with h | h <;> simp [h]
    simp only [blindRotateAccWithResidues, init, step, hb0, ↓reduceIte]
    induction ((bk x).zip (a x)) with
    | nil => rfl
    | cons _ _ ih => exact ih
  · push Not at h0
    have hb0 : (d x = 0 || q x = 0) = false := by simp [h0.1, h0.2]
    simp only [blindRotateAccWithResidues, init, step, hb0, Bool.false_eq_true, ↓reduceIte]

/-- `blindRotateAccResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`ℓ`, `b`. -/
@[fun_prop]
theorem computableInPolyTime_blindRotateAccResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ b : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a : α → List ℕ} {acc₀ : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (hacc₀ : ComputableInPolyTime acc₀ enc encCtResidues) :
    ComputableInPolyTime
      (fun x => blindRotateAccResidues (d x) (q x) (b_g x) (ℓ x) (bk x) (a x) (b x) (acc₀ x))
      enc encCtResidues :=
  computableInPolyTime_blindRotateAccWithResidues hd hq hbk ha hb hacc₀ (by realize_ppt)
    (fun x C acc rot _ hqx hacc _ =>
      blindRotateAcc_step_inv (d x) (q x) (b_g x) (ℓ x) hqx C acc rot hacc)

/-- `blindRotateResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`ℓ`, `b`. -/
@[fun_prop]
theorem computableInPolyTime_blindRotateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g ℓ b : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {a tv : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat)
    (htv : ComputableInPolyTime tv enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => blindRotateResidues (d x) (q x) (b_g x) (ℓ x) (bk x) (a x) (b x) (tv x))
      enc encCtResidues := by
  realize_ppt [blindRotateResidues]

/-- `pbsResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`, `b_ks`,
`ℓ`, `ℓ_ks`. -/
@[fun_prop]
theorem computableInPolyTime_pbsResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {lut : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hlut : ComputableInPolyTime lut enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => pbsResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (bk x) (ksk x) (lut x) (ct x))
      enc encLWECtResidues := by
  realize_ppt [pbsResidues]

/-! ### 5. Concrete Nonzero and Boundary Witnesses -/

private def witNativePoly (a b : ℕ) : Negacyclic (ZMod 13) 2 :=
  Negacyclic.ofCoeffs ![a, b]

private def witNativeCtR : Ciphertext 2 13 := ⟨witNativePoly 11 7, witNativePoly 3 5⟩

private def witNativeBK : Fin 1 → RGSWCiphertext 2 13 2 :=
  ![⟨![⟨witNativePoly 1 4, witNativePoly 2 3⟩, ⟨witNativePoly 5 2, witNativePoly 6 8⟩],
     ![⟨witNativePoly 3 1, witNativePoly 7 2⟩, ⟨witNativePoly 4 6, witNativePoly 9 5⟩]⟩]

private def witNativeLWEKSK : LWEKeySwitchKey 2 1 13 2 :=
  ⟨![![⟨![2], 5⟩, ⟨![7], 3⟩], ![⟨![4], 9⟩, ⟨![1], 6⟩]]⟩

private def witNativeLWECt : LWECiphertext 1 13 := ⟨![9], 6⟩
private def witNativeLWECt2 : LWECiphertext 1 13 := ⟨![4], 11⟩
private def witNativeLWECtD : LWECiphertext 2 13 := ⟨![11, 7], 5⟩
private def witNativeLUT : List ℕ := [1, 3]

private example :
    monomialMulResidues 2 13 3 [11, 7] = [7, 2] ∧
      ctMonomialMulResidues 2 13 5 (ctResidues witNativeCtR) = ([6, 11], [8, 3]) := by
  decide

private example :
    lweAddResidues 13 (lweCtResidues witNativeLWECt) (lweCtResidues witNativeLWECt2) = ([0], 4) ∧
      lweSubResidues 13 (lweCtResidues witNativeLWECt) (lweCtResidues witNativeLWECt2) =
        ([5], 8) ∧
      lweNegResidues 13 (lweCtResidues witNativeLWECt) = ([4], 7) ∧
      lwePhaseResidues 13 [4] (lweCtResidues witNativeLWECt) = 9 ∧
      lweLinCombResidues 1 13 [2, -3]
        [lweCtResidues witNativeLWECt, lweCtResidues witNativeLWECt2] = ([6], 5) := by
  decide

private example :
    sampleExtractResidues 2 13 (ctResidues witNativeCtR) = ([11, 6], 3) ∧
      lweModSwitchResidues 13 4 (lweCtResidues witNativeLWECt) = ([3], 2) ∧
      lweKeySwitchResidues 2 1 13 2 2 (lweKSKResidues witNativeLWEKSK)
        (lweCtResidues witNativeLWECtD) = ([6], 3) := by
  decide

private example :
    blindRotateResidues 2 13 2 2 (bkResidues witNativeBK) [3] 1 witNativeLUT =
        ([9, 4], [12, 11]) ∧
      pbsResidues 2 13 2 2 2 2 (bkResidues witNativeBK) (lweKSKResidues witNativeLWEKSK)
        witNativeLUT (lweCtResidues witNativeLWECt) = ([6], 5) := by
  decide

private example :
    monomialMulResidues 0 13 3 [] = [] ∧
      lweKeySwitchResidues 2 1 13 2 0 [[]] (lweCtResidues witNativeLWECtD) = ([0], 5) ∧
      lweKeySwitchResidues 2 1 13 0 2 (lweKSKResidues witNativeLWEKSK)
        (lweCtResidues witNativeLWECtD) = ([0], 5) ∧
      lweModSwitchResidues 0 4 (lweCtResidues witNativeLWECt) = ([0], 0) ∧
      lweModSwitchResidues 13 0 (lweCtResidues witNativeLWECt) = ([0], 0) ∧
      blindRotateAccResidues 2 0 2 2 [] [3] 1 ([1], [2]) = ([], []) ∧
      blindRotateResidues 2 13 2 2 [] [] 1 witNativeLUT = ([0, 0], [3, 12]) := by
  decide

private example :
    let ctSep : Ciphertext 2 0 := ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![0, 0]⟩
    (∀ ct0 : Ciphertext 2 0,
      sampleExtractAtResidues 2 0 1 (ctResidues ct0) =
        lweCtResidues ⟨Cslib.rotMatrix ct0.mask.coeffs ⟨1, by decide⟩,
          ct0.body.coeffs ⟨1, by decide⟩⟩) ∧
    (∀ ct1 : Ciphertext 1 0,
      sampleExtractAtResidues 1 0 0 (ctResidues ct1) =
        lweCtResidues ⟨Cslib.rotMatrix ct1.mask.coeffs ⟨0, by decide⟩,
          ct1.body.coeffs ⟨0, by decide⟩⟩) ∧
    sampleExtractAtResidues 2 0 0 (ctResidues ctSep) ≠
      lweCtResidues ⟨Cslib.rotMatrix ctSep.mask.coeffs ⟨0, by decide⟩,
        ctSep.body.coeffs ⟨0, by decide⟩⟩ := by
  intro ctSep
  refine ⟨fun ct0 => sampleExtractAtResidues_eq ⟨1, by decide⟩ (fun h => absurd h (by decide)) ct0,
    fun ct1 => sampleExtractAtResidues_eq ⟨0, by decide⟩ (fun h => absurd h (by decide)) ct1,
    fun h => ?_⟩
  have hm := congrArg (fun p => p.1.getD 1 0) h
  simp only [sampleExtractAtResidues, ctResidues, lweCtResidues, polyResidues, ctSep] at hm
  revert hm
  decide

end Cslib.Crypto.RLWE.TFHE
