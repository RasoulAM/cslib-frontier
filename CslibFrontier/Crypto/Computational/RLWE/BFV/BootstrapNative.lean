/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch.Native
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Native
public import CslibFrontier.Crypto.Computational.RLWE.BFV.PackedBootstrap
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.LinearNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Exact BFV Bootstrapping

Full-input uniform polynomial-time native residue-list realizations, semantic agreement theorems
under exact zero-collapse guards, unconditional `@[fun_prop]` `ComputableInPolyTime` witnesses,
and active, boundary, and guard-separation witnesses for Halevi–Shoup and Chen–Han exact BFV
bootstrapping covering `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtractChenHan.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BFV/Bootstrap.lean`,
`CslibFrontier/Crypto/Computational/RLWE/BFV/BootstrapChenHan.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/BFV/PackedBootstrap.lean` (background:
[BeigelTarui1994], [ChenHan2018], [FanVercauteren2012], [Gentry2009], [GentryHaleviSmart2012b],
[HaleviShoup2014], [HaleviShoup2018]):

1. **Named records and `enc_structure` encodings** (`BFVCoeffBootstrapParams`, plus the shared
   `PackedBootstrapKeysResidues` and `PackedBootstrapDiagsResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`): bundle parameters
   `(b, ℓ, qIn, Q, T, h)`, packed bootstrapping keys `(rlk, babyKeys, giantKeys, swapKey, bkS)`
   using `kskFamilyResidues`, and pre-encoded C2S/S2C diagonal tables.
2. **Digit extraction and phase evaluation** (`bfvHornerCtResidues`, `bfvDigitExtractWithResidues`,
   `bfvHomCoeffPhaseResidues`, `bfvPackedHomPhaseResidues`): reverse-Horner polynomial evaluation
   matching `polyEvalCircuit`, unified step-list digit extraction realizing both `bfvDigitExtract`
   and `bfvDigitExtractChenHan`, linear `take`/`drop`/`reverse` coefficientwise phase evaluation,
   and single-key packed phase evaluation.
3. **Coefficient-level, packed SIMD, and decrypt pipelines** (`bfvBootstrapCoeffWithResidues`,
   `bfvBootstrapWithResidues`, `bfvPackedBootstrapWithResidues`, `bfvBootstrapDecryptResidues`,
   `bfvPackedBootstrapDecryptResidues`): reuse `ctModSwitchResidues`, `ctMonomialMulResidues`,
   `SlotBatching.fullLinearResidues`, and `bfvDecryptResidues`.

## Scope

All native residue-list definitions are computable (the specification-level bridge
`bfvDigitExtractSteps` is `noncomputable`) and reuse `bfvTrivialCtResidues`, `bfvMulResidues`,
`bfvDecryptResidues`, `ctModSwitchResidues`, `ctAddResidues`, `ctSubResidues`,
`ctScalarMulResidues`, `ctMulConstResidues`, `ctMonomialMulResidues`, `kskFamilyResidues`,
`encIntPolyList`, `encLiftStepsResidues`, `PackedBootstrapKeysResidues`,
`PackedBootstrapDiagsResidues`, `valMinAbsResidue`, and `SlotBatching.fullLinearResidues`. Only the
ring degree `d` uses unary `encUnary`. Plaintext powers `T = p ^ (e + r)`, shift
`h = (p ^ r - 1) / 2`, output plaintext modulus `t_out = p ^ e`, `qIn`, `Q`, `b`, `ℓ`,
lifting-polynomial step lists `steps`, keys, diagonal tables, and ciphertexts all use binary
encodings (`encNat` / `encIntBin`), keeping `r = steps.length`, `n₁ = babyKeys.length`, and
`n₂ = giantKeys.length` derived from list lengths rather than unary parameters (`e` enters via
binary `T = p ^ (e + r)`, `t_out = p ^ e`, and `steps`). Lifting-polynomial step lists
(`bfvDigitExtractSteps`) and the four `C2S`/`S2C` diagonal tables are precomputed inputs; their
computation from `(p, e, r, ζ₀)` is not realized or proved polynomial-time here, and the
running-time bounds are polynomial in the encoded sizes of those tables rather than in binary
`(p, e, r)`.

All nine `computableInPolyTime_*` theorems are unconditional. Agreement guards:
* `bfvHornerCtResidues_eq`, `bfvDigitExtractWithResidues_eq`, `bfvBootstrapDecryptResidues_eq`,
  `bfvPackedBootstrapDecryptResidues_eq`: unconditional for all parameters (including `d = 0`,
  `Q ∈ {0, 1}`, `T ∈ {0, 1}`, `r = 0`, `n₁ = 0`, `n₂ = 0`, and `t_out ≤ 1`).
* `bfvHomCoeffPhaseResidues_eq`: `Q ≠ 1 → Q ≠ 2 → 0 < T` and `1 < T → 0 < Q` (with
  `T = p ^ (e + r)`).
* `bfvPackedHomPhaseResidues_eq`: `d ≠ 0 → Q ≠ 1 → Q ≠ 2 → 0 < T` and `d ≠ 0 → 1 < T → 0 < Q`
  (with `T = p ^ (e + r)`).
* `bfvBootstrapCoeffWithResidues_eq`: `r = 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q`.
* `bfvBootstrapWithResidues_eq`: `r = 0 → d ≠ 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q`.
* `bfvPackedBootstrapWithResidues_eq`:
  `r = 0 → 1 < q_in → 1 < p ^ (e + r) → n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q`.

Noise bounds, modulus-switching margins, and computational security reductions live in the
referenced BFV bootstrapping modules. All 18 public theorems are registered in
`CslibFrontierResults.Entries.BFVBootstrapNative`.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.BFVCoeffBootstrapParams`,
  `Cslib.Crypto.RLWE.BFV.encBFVCoeffBootstrapParams`: parameter record and binary `enc_structure`
  encoding (reusing `Cslib.Crypto.RLWE.PackedBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.encPackedBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.packedBootstrapKeysResidues`,
  `Cslib.Crypto.RLWE.PackedBootstrapDiagsResidues`,
  `Cslib.Crypto.RLWE.encPackedBootstrapDiagsResidues`,
  `Cslib.Crypto.RLWE.packedBootstrapDiagsResidues`, and `Cslib.Crypto.RLWE.encLiftStepsResidues`
  from `CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean`).
* `Cslib.Crypto.RLWE.BFV.bfvDigitExtractSteps`: `noncomputable` specification-level step list
  `(p ^ (e + j), coeffs (X - liftPoly (e + j)))` for digit extraction.
* `Cslib.Crypto.RLWE.BFV.bfvHornerCtResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvDigitExtractWithResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvHomCoeffPhaseResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedHomPhaseResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeffWithResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapDecryptResidues`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapDecryptResidues`: native BFV bootstrapping evaluators
  and decrypt pipelines.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvHornerCtResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvDigitExtractWithResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvHomCoeffPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedHomPhaseResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeffWithResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapWithResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapWithResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvBootstrapDecryptResidues_eq`,
  `Cslib.Crypto.RLWE.BFV.bfvPackedBootstrapDecryptResidues_eq`: semantic equivalences on canonical
  residue projections.
* `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvHornerCtResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvDigitExtractWithResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvHomCoeffPhaseResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvPackedHomPhaseResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvBootstrapCoeffWithResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvPackedBootstrapWithResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvBootstrapDecryptResidues`,
  `Cslib.Crypto.RLWE.BFV.computableInPolyTime_bfvPackedBootstrapDecryptResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [R. Beigel and J. Tarui, *On ACC*][BeigelTarui1994], Computational Complexity 4(4), pp. 350–366,
  1994.
* [H. Chen and K. Han, *Homomorphic Lower Digits Removal and Improved FHE
  Bootstrapping*][ChenHan2018], EUROCRYPT 2018, LNCS 10820, pp. 315–337, Springer, 2018.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [C. Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*][Gentry2009], STOC 2009,
  pp. 169–178, ACM, 2009.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012, LNCS 7417, pp. 850–867, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], CRYPTO 2014, Part I,
  LNCS 8616, pp. 554–571, Springer, 2014.
* [S. Halevi and V. Shoup, *Faster Homomorphic Linear Transformations in
  HElib*][HaleviShoup2018], CRYPTO 2018, Part I, LNCS 10991, pp. 93–120, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.SlotBatching Cslib.Negacyclic
open Turing.MultiTapeTM

/-! ### 1. Named Records and `enc_structure` Encodings -/

/-- Binary parameter bundle `(b, ℓ, qIn, Q, T, h)` for native BFV bootstrapping with
`T = p ^ (e + r)` and `h = (p ^ r - 1) / 2`. -/
@[ext] structure BFVCoeffBootstrapParams where
  /-- Gadget decomposition bit-width `b`. -/
  b : ℕ
  /-- Gadget length `ℓ`. -/
  ℓ : ℕ
  /-- Input ciphertext modulus `qIn`. -/
  qIn : ℕ
  /-- Target bootstrapping ciphertext modulus `Q`. -/
  Q : ℕ
  /-- Intermediate plaintext modulus `T = p ^ (e + r)`. -/
  T : ℕ
  /-- Centering shift `h = (p ^ r - 1) / 2`. -/
  h : ℕ
  deriving DecidableEq

/-- Binary encoding of `BFVCoeffBootstrapParams` via `enc_structure`. -/
enc_structure encBFVCoeffBootstrapParams : BFVCoeffBootstrapParams where
  b : encNat, ℓ : encNat, qIn : encNat, Q : encNat, T : encNat, h : encNat

/-- Specification-level digit-extraction step list `(p ^ (e + j), coeffs (X - liftPoly (e + j)))`
in execution order `j = r, r - 1, …, 1`. -/
@[expose] noncomputable def bfvDigitExtractSteps (liftPoly : ℕ → Polynomial ℤ) (p e : ℕ) :
    ℕ → List (ℕ × List ℤ)
  | 0 => []
  | r + 1 =>
      let g := Polynomial.X - liftPoly (e + r + 1)
      (p ^ (e + r + 1), (List.range (g.natDegree + 1)).map g.coeff) ::
        bfvDigitExtractSteps liftPoly p e r

/-! ### 2. Native BFV Bootstrapping Operations -/

/-- Native reverse-Horner evaluation of integer polynomial coefficients `cs` on a BFV ciphertext
modulo `(T, Q)`, realizing `polyEvalCircuit` for all `d, T, Q, b, ℓ : ℕ` and `cs : List ℤ`
(collapsing to the zero ciphertext at `Q = 0`). -/
@[expose] def bfvHornerCtResidues (d T Q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (cs : List ℤ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if Q = 0 then zero
  else
    match cs.reverse with
    | [] => zero
    | a :: rest =>
        rest.foldl
          (fun acc c => ctAddResidues Q (bfvTrivialCtResidues d T Q [c % (T : ℤ)])
            (bfvMulResidues d T Q b ℓ rlk ct acc))
          (bfvTrivialCtResidues d T Q [a % (T : ℤ)])

/-- Unified native iterative BFV digit extraction walking a precomputed step list
`steps : List (ℕ × List ℤ)` of `(T_k, cs_k)` pairs, realizing both `bfvDigitExtract` and
`bfvDigitExtractChenHan`. -/
@[expose] def bfvDigitExtractWithResidues (d Q b ℓ : ℕ) (rlk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  steps.foldl (fun acc st => bfvHornerCtResidues d st.1 Q b ℓ rlk st.2 acc) ct

/-- Native homomorphic evaluation of the shifted `i`-th decryption-phase coefficient modulo `(T, Q)`
using linear `take`/`drop`/`reverse` row extraction on `ct_ms.1` (returning zero when
`Q = 0 ∨ d ≤ i`). -/
@[expose] def bfvHomCoeffPhaseResidues (d Q T h : ℕ) (bk : List (List ℕ × List ℕ))
    (ct_ms : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if Q = 0 || d ≤ i then zero
  else
    let a := padResidues d T ct_ms.1
    let row := (a.take (i + 1)).reverse ++
      (a.drop (i + 1)).reverse.map fun v => if T = 0 then v else (T - v) % T
    let b_i := (ct_ms.2.getD i 0 + h) % T
    let triv := bfvTrivialCtResidues d T Q [(b_i : ℤ) % (T : ℤ)]
    let sum := (row.zip bk).foldl
      (fun acc (rj, bkj) => ctAddResidues Q acc (ctScalarMulResidues Q (valMinAbsResidue T rj) bkj))
      zero
    ctSubResidues Q triv sum

/-- Native single-key packed homomorphic phase evaluation realizing `bfvPackedHomPhase` with binary
`T = p ^ (e + r)` and `h = (p ^ r - 1) / 2` (returning zero when `Q = 0 ∨ d = 0`). -/
@[expose] def bfvPackedHomPhaseResidues (d Q T h : ℕ) (bk_s ct_ms : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if Q = 0 || d = 0 then zero
  else
    let b_shifted := (padResidues d T ct_ms.2).map fun v => valMinAbsResidue T ((v + h) % T)
    let a_c := (padResidues d T ct_ms.1).map fun v => (valMinAbsResidue T v % (Q : ℤ)).toNat
    ctSubResidues Q (bfvTrivialCtResidues d T Q b_shifted) (ctMulConstResidues d Q a_c bk_s)

/-- Native single-coefficient BFV bootstrapping composing `ctModSwitchResidues`,
`bfvHomCoeffPhaseResidues`, and `bfvDigitExtractWithResidues`. -/
@[expose] def bfvBootstrapCoeffWithResidues (d : ℕ) (P : BFVCoeffBootstrapParams)
    (rlk : List (List ℕ × List ℕ)) (bk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (ct_in : List ℕ × List ℕ) (i : ℕ) : List ℕ × List ℕ :=
  let ct_ms := ctModSwitchResidues P.qIn P.T ct_in
  bfvDigitExtractWithResidues d P.Q P.b P.ℓ rlk steps
    (bfvHomCoeffPhaseResidues d P.Q P.T P.h bk ct_ms i)

/-- Native full-polynomial BFV bootstrapping repacking all `d` coefficient outputs with
`ctMonomialMulResidues` and `ctAddResidues` (returning zero when `P.Q = 0`). -/
@[expose] def bfvBootstrapWithResidues (d : ℕ) (P : BFVCoeffBootstrapParams)
    (rlk : List (List ℕ × List ℕ)) (bk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let zero := (List.replicate d 0, List.replicate d 0)
  if P.Q = 0 then zero
  else
    let ct_ms := ctModSwitchResidues P.qIn P.T ct_in
    (List.range d).foldl
      (fun acc i => ctAddResidues P.Q acc
        (ctMonomialMulResidues d P.Q i
          (bfvDigitExtractWithResidues d P.Q P.b P.ℓ rlk steps
            (bfvHomCoeffPhaseResidues d P.Q P.T P.h bk ct_ms i))))
      zero

/-- Native packed SIMD BFV bootstrapping composing `ctModSwitchResidues`,
`bfvPackedHomPhaseResidues`, `SlotBatching.fullLinearResidues`, and `bfvDigitExtractWithResidues`,
realizing both `bfvPackedBootstrap` and `bfvPackedBootstrapChenHan`. -/
@[expose] def bfvPackedBootstrapWithResidues (d : ℕ) (P : BFVCoeffBootstrapParams)
    (keys : PackedBootstrapKeysResidues) (diags : PackedBootstrapDiagsResidues)
    (steps : List (ℕ × List ℤ)) (ct_in : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let ct_ms := ctModSwitchResidues P.qIn P.T ct_in
  let ct_z' := bfvPackedHomPhaseResidues d P.Q P.T P.h keys.bkS ct_ms
  let ct_c2s := fullLinearResidues d P.Q P.b P.ℓ keys.babyKeys keys.giantKeys keys.swapKey
    diags.dSameC2S diags.dCrossC2S ct_z'
  let ct_ext := bfvDigitExtractWithResidues d P.Q P.b P.ℓ keys.rlk steps ct_c2s
  fullLinearResidues d P.Q P.b P.ℓ keys.babyKeys keys.giantKeys keys.swapKey
    diags.dSameS2C diags.dCrossS2C ct_ext

/-- End-to-end native full-polynomial BFV bootstrapping followed by `bfvDecryptResidues` at output
plaintext modulus `t_out`. -/
@[expose] def bfvBootstrapDecryptResidues (d t_out : ℕ) (P : BFVCoeffBootstrapParams)
    (rlk : List (List ℕ × List ℕ)) (bk : List (List ℕ × List ℕ))
    (steps : List (ℕ × List ℤ)) (s_out : List ℕ) (ct_in : List ℕ × List ℕ) : List ℕ :=
  bfvDecryptResidues d t_out P.Q s_out (bfvBootstrapWithResidues d P rlk bk steps ct_in)

/-- End-to-end native packed SIMD BFV bootstrapping followed by `bfvDecryptResidues` at output
plaintext modulus `t_out`. -/
@[expose] def bfvPackedBootstrapDecryptResidues (d t_out : ℕ) (P : BFVCoeffBootstrapParams)
    (keys : PackedBootstrapKeysResidues) (diags : PackedBootstrapDiagsResidues)
    (steps : List (ℕ × List ℤ)) (s_out : List ℕ) (ct_in : List ℕ × List ℕ) : List ℕ :=
  bfvDecryptResidues d t_out P.Q s_out
    (bfvPackedBootstrapWithResidues d P keys diags steps ct_in)

/-! ### 3. Private Bounds and Algebraic Helpers -/

private def ctInv (d Q : ℕ) (acc : List ℕ × List ℕ) : Prop :=
  acc.1.length ≤ d ∧ acc.2.length ≤ d ∧ (∀ w ∈ acc.1, w < Q) ∧ (∀ w ∈ acc.2, w < Q)

private theorem ctInv_zero (d Q : ℕ) (hQ : 0 < Q) :
    ctInv d Q (List.replicate d 0, List.replicate d 0) :=
  ⟨by simp, by simp, fun _ hw => List.eq_of_mem_replicate hw ▸ hQ,
    fun _ hw => List.eq_of_mem_replicate hw ▸ hQ⟩

private theorem bfvTrivialCtResidues_bounds (d T Q : ℕ) (hQ : 0 < Q) (W : List ℤ) :
    ctInv d Q (bfvTrivialCtResidues d T Q W) := by
  refine ⟨by simp [bfvTrivialCtResidues], by simp [bfvTrivialCtResidues],
    fun _ hw => List.eq_of_mem_replicate (by simpa [bfvTrivialCtResidues] using hw) ▸ hQ, ?_⟩
  intro w hw
  simp only [bfvTrivialCtResidues, List.mem_map] at hw
  rcases hw with ⟨_, _, rfl⟩
  have hqZ : (0 : ℤ) < Q := Int.natCast_pos.mpr hQ
  exact (Int.toNat_lt (Int.emod_nonneg _ hqZ.ne')).mpr (Int.emod_lt_of_pos _ hqZ)

private theorem bfvTrivialConst_eq {d T Q : ℕ} (a : ℤ) :
    bfvTrivialCtResidues d T Q [a % (T : ℤ)] =
      ctResidues (materializeCiphertext (trivialCt T (q := Q)
        (plainLift (a : Negacyclic (ZMod T) d)))) := by
  rw [materializeCiphertext_eq]
  cases d with
  | zero => simp [bfvTrivialCtResidues, ctResidues, polyResidues]
  | succ d =>
    cases T with
    | zero =>
      refine Prod.ext (by simp [bfvTrivialCtResidues, trivialCt, ctResidues, polyResidues,
        List.replicate_succ]) (by simp [bfvTrivialCtResidues, trivialCt, delta, ctResidues,
        polyResidues, List.map_const', List.replicate_succ])
    | succ T =>
      have hpl : List.ofFn (plainLift (a : Negacyclic (ZMod (T + 1)) (d + 1))).coeffs =
          (a % ((T + 1 : ℕ) : ℤ)) :: List.replicate d (0 : ℤ) := by
        refine List.ext_getElem (by simp) fun i _ _ => ?_
        cases i with
        | zero =>
          simp only [List.getElem_ofFn, coeffs_plainLift, List.getElem_cons_zero]
          change (((a : Negacyclic (ZMod (T + 1)) (d + 1)).coeffs 0).val : ℤ) =
            a % ((T + 1 : ℕ) : ℤ)
          rw [Negacyclic.coeffs_intCast]
          simp only [Fin.val_zero, ↓reduceIte, ZMod.val_intCast]
        | succ i =>
          simp [coeffs_plainLift]
      rw [← bfvTrivialCtResidues_eq, hpl]
      refine Prod.ext rfl (List.ext_getElem (by simp [bfvTrivialCtResidues]) fun i _ _ => ?_)
      cases i with
      | zero => simp [bfvTrivialCtResidues]
      | succ i =>
        simp only [bfvTrivialCtResidues, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_none]
        by_cases hi : i < d <;> simp [hi]

private theorem trivialCt_intCast_zero_q0 {d T : ℕ} (a : ℤ) :
    materializeCiphertext (trivialCt T (q := 0) (plainLift (a : Negacyclic (ZMod T) d))) = 0 := by
  rw [materializeCiphertext_eq]
  ext i <;> simp [trivialCt, delta]

private theorem foldl_horner_zero_q0 {d T b ℓ : ℕ} (rlk : KeySwitchKey d 0 ℓ)
    (ct : Ciphertext d 0) (l : List ℤ) :
    l.foldl (fun acc (c : ℤ) => materializeCiphertext
      (materializeCiphertext (trivialCt T (q := 0) (plainLift (c : Negacyclic (ZMod T) d))) +
        materializeCiphertext (BFV.mul T b ℓ rlk ct acc))) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.foldl_cons]
    have h2 : materializeCiphertext (BFV.mul T b ℓ rlk ct 0) = 0 := by
      rw [materializeCiphertext_eq, bfvMul_zero_q0]
    have h3 : materializeCiphertext ((0 : Ciphertext d 0) + 0) = 0 := by
      rw [materializeCiphertext_eq]
      exact Ciphertext.ext (add_zero 0) (add_zero 0)
    rw [trivialCt_intCast_zero_q0 c, h2, h3]
    exact ih

private theorem bfvDigitExtractWith_zero_q0 (liftPoly : ℕ → Polynomial ℤ) {d p e : ℕ} :
    ∀ (r : ℕ) (P : LeveledParams 0) (rlk : KeySwitchKey d 0 P.ksLen) (ct : Ciphertext d 0),
      (r ≠ 0 ∨ ct = 0) → bfvDigitExtractWith liftPoly d 0 p e r P rlk ct = 0
  | 0, _, _, ct, h => by
      rw [bfvDigitExtractWith_zero]
      exact h.resolve_left (by simp)
  | r + 1, P, rlk, ct, _ => by
      have hstep : (polyEvalCircuit d (p ^ (e + r + 1)) (Polynomial.X - liftPoly (e + r + 1))).eval
          (ctInterpretation P Fin.elim0 rlk Fin.elim0) ![ct] 0 = 0 := by
        rw [eval_polyEvalCircuit_ct]
        cases ((List.range ((Polynomial.X - liftPoly (e + r + 1)).natDegree + 1)).map
            (Polynomial.X - liftPoly (e + r + 1)).coeff).reverse with
        | nil => exact trivialCt_intCast_zero_q0 0
        | cons a rest =>
          dsimp only
          rw [trivialCt_intCast_zero_q0 a]
          exact foldl_horner_zero_q0 (T := p ^ (e + r + 1)) (b := P.b) rlk ct rest
      rw [bfvDigitExtractWith_succ, hstep]
      exact bfvDigitExtractWith_zero_q0 liftPoly r P rlk 0 (Or.inr rfl)

private theorem bfvHornerCtResidues_bounds (d T Q b ℓ : ℕ) (hQ : 0 < Q)
    (rlk : List (List ℕ × List ℕ)) (cs : List ℤ) (ct : List ℕ × List ℕ) :
    ctInv d Q (bfvHornerCtResidues d T Q b ℓ rlk cs ct) := by
  simp only [bfvHornerCtResidues, hQ.ne', ↓reduceIte]
  cases cs.reverse with
  | nil => exact ctInv_zero d Q hQ
  | cons a rest =>
    dsimp only
    have hfold (l : List ℤ) (acc : List ℕ × List ℕ) (hacc : ctInv d Q acc) :
        ctInv d Q (l.foldl (fun r c => ctAddResidues Q (bfvTrivialCtResidues d T Q [c % (T : ℤ)])
          (bfvMulResidues d T Q b ℓ rlk ct r)) acc) := by
      induction l generalizing acc with
      | nil => exact hacc
      | cons c l ih =>
        exact ih _ (ctAddResidues_bounds d Q (fun _ => hQ.ne') _ _
          ⟨(bfvTrivialCtResidues_bounds d T Q hQ _).1,
            (bfvTrivialCtResidues_bounds d T Q hQ _).2.1⟩)
    exact hfold rest _ (bfvTrivialCtResidues_bounds d T Q hQ _)

private theorem foldl_ctAddResidues_eq {α : Type} {d Q : ℕ} [NeZero Q]
    (l : List α) (f : α → List ℕ × List ℕ) (g : α → Ciphertext d Q)
    (hf : ∀ x ∈ l, f x = ctResidues (g x)) (acc : Ciphertext d Q) :
    l.foldl (fun a x => ctAddResidues Q a (f x)) (ctResidues acc) =
      ctResidues ⟨acc.mask + (l.map fun x => (g x).mask).sum,
        acc.body + (l.map fun x => (g x).body).sum⟩ := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons,
      hf x (List.mem_cons_self ..), ctAddResidues_eq]
    rw [ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]
    congr 1
    ext j <;> simp [add_assoc]

/-! ### 4. Semantic Equivalences -/

/-- `bfvHornerCtResidues` agrees unconditionally with `polyEvalCircuit` evaluated under
`ctInterpretation` for all `d, T, Q, b, ℓ : ℕ`, `f : Polynomial ℤ`, `rlk`, and `ct` (including
`d = 0`, `T ∈ {0, 1}`, and `Q ∈ {0, 1}`). -/
theorem bfvHornerCtResidues_eq {d T Q : ℕ} (P : LeveledParams Q)
    (rlk : KeySwitchKey d Q P.ksLen) (f : Polynomial ℤ) (ct : Ciphertext d Q) :
    bfvHornerCtResidues d T Q P.b P.ksLen (kskResidues rlk)
        ((List.range (f.natDegree + 1)).map f.coeff) (ctResidues ct) =
      ctResidues ((polyEvalCircuit d T f).eval
        (ctInterpretation P Fin.elim0 rlk Fin.elim0) ![ct] 0) := by
  rw [eval_polyEvalCircuit_ct]
  cases Q with
  | zero =>
    simp only [bfvHornerCtResidues, ↓reduceIte]
    cases ((List.range (f.natDegree + 1)).map f.coeff).reverse with
    | nil =>
      dsimp only
      rw [trivialCt_intCast_zero_q0 0, ctResidues_zero]
    | cons a rest =>
      dsimp only
      rw [trivialCt_intCast_zero_q0 a]
      exact (congrArg ctResidues (foldl_horner_zero_q0 (T := T) (b := P.b) rlk ct rest)).symm ▸
        ctResidues_zero.symm
  | succ Q =>
    have : NeZero (Q + 1) := ⟨Nat.succ_ne_zero Q⟩
    dsimp only [bfvHornerCtResidues]
    rw [ite_eq_right (Nat.succ_ne_zero Q)]
    cases ((List.range (f.natDegree + 1)).map f.coeff).reverse with
    | nil =>
      rw [show materializeCiphertext (trivialCt T (q := Q + 1)
          (plainLift ((0 : ℤ) : Negacyclic (ZMod T) d))) = 0 by
        rw [materializeCiphertext_eq]
        ext i <;> simp [trivialCt, delta], ctResidues_zero]
    | cons a rest =>
      have hfold (l : List ℤ) (acc : Ciphertext d (Q + 1)) :
          l.foldl (fun r (c : ℤ) => ctAddResidues (Q + 1)
              (bfvTrivialCtResidues d T (Q + 1) [c % (T : ℤ)])
              (bfvMulResidues d T (Q + 1) P.b P.ksLen (kskResidues rlk) (ctResidues ct) r))
              (ctResidues acc) =
            ctResidues (l.foldl (fun r (c : ℤ) => materializeCiphertext
              (materializeCiphertext (trivialCt T (q := Q + 1)
                (plainLift (c : Negacyclic (ZMod T) d))) +
                materializeCiphertext (BFV.mul T P.b P.ksLen rlk ct r))) acc) := by
        induction l generalizing acc with
        | nil => rfl
        | cons c l ih =>
          simp only [List.foldl_cons]
          rw [bfvTrivialConst_eq, bfvMulResidues_eq, ctAddResidues_eq]
          simpa only [materializeCiphertext_eq] using ih _
      dsimp only
      rw [bfvTrivialConst_eq]
      exact hfold rest (materializeCiphertext (trivialCt T (q := Q + 1)
        (plainLift (a : Negacyclic (ZMod T) d))))

/-- `bfvDigitExtractWithResidues` on `bfvDigitExtractSteps` agrees unconditionally with
`bfvDigitExtractWith` for every lifting-polynomial family `liftPoly` (covering both
`bfvDigitExtract` and `bfvDigitExtractChenHan`). -/
theorem bfvDigitExtractWithResidues_eq (liftPoly : ℕ → Polynomial ℤ) {d Q p e : ℕ} :
    ∀ (r : ℕ) (P : LeveledParams Q) (rlk : KeySwitchKey d Q P.ksLen) (ct : Ciphertext d Q),
      bfvDigitExtractWithResidues d Q P.b P.ksLen (kskResidues rlk)
          (bfvDigitExtractSteps liftPoly p e r) (ctResidues ct) =
        ctResidues (bfvDigitExtractWith liftPoly d Q p e r P rlk ct)
  | 0, _, _, _ => by simp [bfvDigitExtractWithResidues, bfvDigitExtractSteps]
  | r + 1, P, rlk, ct => by
      simp only [bfvDigitExtractWithResidues, bfvDigitExtractSteps, List.foldl_cons,
        bfvDigitExtractWith_succ, bfvHornerCtResidues_eq]
      exact bfvDigitExtractWithResidues_eq liftPoly r P rlk _

private theorem foldl_ctScalarMul_zero_q (d Q T : ℕ)
    (l : List (ℕ × (List ℕ × List ℕ)))
    (hl : ∀ x ∈ l, (Q = 1 ∨ x.1 = 0) ∧ x.2.1.length = d ∧ x.2.2.length = d) :
    l.foldl (fun acc (rj, bkj) =>
      ctAddResidues Q acc (ctScalarMulResidues Q (valMinAbsResidue T rj) bkj))
      (List.replicate d 0, List.replicate d 0) = (List.replicate d 0, List.replicate d 0) := by
  have hmap0 (m : List ℕ) (hm : m.length = d) : (m.map fun _ => 0) = List.replicate d 0 := by
    simp [List.map_const', hm]
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx0, hl1, hl2⟩ := hl x (List.mem_cons_self ..)
    have hsmul : ctScalarMulResidues Q (valMinAbsResidue T x.1) x.2 =
        (List.replicate d 0, List.replicate d 0) := by
      rcases hx0 with rfl | hx0
      · simp [ctScalarMulResidues, hmap0 x.2.1 hl1, hmap0 x.2.2 hl2]
      · have hmul0 : valMinAbsResidue T x.1 = 0 := by
          rw [hx0]
          by_cases hT0 : T = 0 <;> simp [valMinAbsResidue, hT0]
        simp [ctScalarMulResidues, hmul0, hmap0 x.2.1 hl1, hmap0 x.2.2 hl2]
    simp only [List.foldl_cons, hsmul, ctAddResidues, addResidues_replicate_zero]
    exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)

private theorem ctSubResidues_one_eq_zero (d : ℕ) (a b : List ℕ × List ℕ)
    (ha : a.1.length = d ∧ a.2.length = d) (hb : b.1.length = d ∧ b.2.length = d) :
    ctSubResidues 1 a b = (List.replicate d 0, List.replicate d 0) :=
  Prod.ext (List.ext_getElem (by simp [ctSubResidues, subResidues, ha.1, hb.1])
    fun _ _ _ => by simp [ctSubResidues, subResidues])
    (List.ext_getElem (by simp [ctSubResidues, subResidues, ha.2, hb.2])
    fun _ _ _ => by simp [ctSubResidues, subResidues])

private theorem ct_eq_zero_of_T_eq_one {d T : ℕ} (hT1 : T = 1) (ct : Ciphertext d T) :
    ct = 0 := by
  have : Subsingleton (ZMod T) := hT1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
  ext k <;> exact Subsingleton.elim _ 0

private theorem ctModSwitch_zero_of_le_one {d q_in T : ℕ} (h : q_in ≤ 1 ∨ T ≤ 1)
    (ct_in : Ciphertext d q_in) : ciphertextModSwitch T ct_in = 0 :=
  Ciphertext.ext (polyModSwitch_eq_zero_of_le_one h _) (polyModSwitch_eq_zero_of_le_one h _)

private theorem valMinAbsResidue_cast_eq {T Q : ℕ} (h : T = 0 → Q = 2) (z : ZMod T) :
    (valMinAbsResidue T z.val : ZMod Q) = (z.valMinAbs : ZMod Q) := by
  by_cases h0 : T = 0
  · subst h0
    rw [h rfl]
    have hv : z.val = z.valMinAbs.natAbs := by
      rw [ZMod.valMinAbs_def_zero]
      rfl
    have hmod : (z.val : ℤ) % 2 = z.valMinAbs % 2 := by
      rw [hv]
      rcases Int.natAbs_eq z.valMinAbs with he | he <;> omega
    simp only [valMinAbsResidue, ↓reduceIte]
    apply ZMod.val_injective 2
    apply Nat.cast_injective (R := ℤ)
    rw [ZMod.val_intCast, ZMod.val_intCast]
    exact hmod
  · have : NeZero T := ⟨h0⟩
    rw [valMinAbsResidue_val]

private theorem bfvTrivialCtResidues_eq_all {d T Q : ℕ}
    (m : Negacyclic ℤ d) (W : List ℤ)
    (hW : NeZero T → bfvTrivialCtResidues d T Q W = ctResidues (trivialCt T (q := Q) m)) :
    bfvTrivialCtResidues d T Q W = ctResidues (trivialCt T (q := Q) m) := by
  by_cases h0 : T = 0
  · subst h0
    simp [bfvTrivialCtResidues, List.map_const', trivialCt, delta,
      show (⟨0, 0⟩ : Ciphertext d Q) = 0 from rfl, ctResidues_zero]
  · exact hW ⟨h0⟩

private theorem bfvHomCoeffPhase_zero_of_r_zero {d Q p e : ℕ}
    (bk : Fin d → Ciphertext d Q) (i : Fin d) :
    bfvHomCoeffPhase p e 0 bk (0 : Ciphertext d (p ^ (e + 0))) i = 0 := by
  ext k <;> simp [bfvHomCoeffPhase, rotMatrix, trivialCt]

private theorem bfvHomCoeffPhase_eq_zero_of_T_le_one {d Q p e r : ℕ}
    (hT : p ^ (e + r) ≤ 1) (bk : Fin d → Ciphertext d Q)
    (ct_ms : Ciphertext d (p ^ (e + r))) (hct0 : p ^ (e + r) = 0 → ct_ms = 0) (i : Fin d) :
    bfvHomCoeffPhase p e r bk ct_ms i = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with hT0 | hT1
  · have hh0 : (p ^ r - 1) / 2 = 0 := by cases r <;> simp [eq_zero_of_pow_eq_zero hT0]
    rw [hct0 hT0]
    unfold bfvHomCoeffPhase
    simp only [hT0, hh0, trivialCt, delta, rotMatrix, Nat.div_zero]
    ext k <;> simp
  · have : Subsingleton (ZMod (p ^ (e + r))) := hT1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
    have hrot0 (j : Fin d) : (rotMatrix ct_ms.mask.coeffs i j).valMinAbs = 0 := by
      rw [Subsingleton.elim (rotMatrix ct_ms.mask.coeffs i j) 0, ZMod.valMinAbs_zero]
    have hb0 : ct_ms.body.coeffs i + (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r))) = 0 :=
      Subsingleton.elim _ 0
    unfold bfvHomCoeffPhase
    simp only [hT1, hrot0, hb0, trivialCt, delta, Nat.div_one]
    exact Ciphertext.ext (Negacyclic.ext <| funext fun _ => by simp)
      (Negacyclic.ext <| funext fun _ => by simp [castPoly])

private theorem rotRowResidues_eq {d T : ℕ} (a : Negacyclic (ZMod T) d) (i : Fin d) :
    ((padResidues d T (polyResidues a.coeffs)).take (i.val + 1)).reverse ++
      ((padResidues d T (polyResidues a.coeffs)).drop (i.val + 1)).reverse.map
        (fun v => if T = 0 then v else (T - v) % T) =
      List.ofFn fun j : Fin d => (rotMatrix a.coeffs i j).val := by
  rw [padResidues_polyResidues]
  refine List.ext_getElem (by simp [polyResidues, Nat.add_sub_of_le i.isLt]) fun j hj _ => ?_
  have hjd : j < d := by simpa [polyResidues, Nat.add_sub_of_le i.isLt] using hj
  by_cases hji : j ≤ i.val
  · rw [List.getElem_append_left (by simp [polyResidues, Nat.lt_succ_of_le hji])]
    simp only [List.getElem_reverse, List.getElem_take, polyResidues, List.getElem_ofFn,
      rotMatrix, Matrix.of_apply, hji, ↓reduceDIte]
    exact congrArg (fun k => (a.coeffs k).val) (Fin.ext (by simp))
  · rw [List.getElem_append_right (by simpa [polyResidues, i.isLt] using Nat.lt_of_not_ge hji)]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_drop, polyResidues,
      List.getElem_ofFn, List.length_drop, List.length_ofFn, List.length_reverse, List.length_take,
      Nat.min_eq_left (Nat.succ_le_of_lt i.isLt), rotMatrix, Matrix.of_apply, hji, ↓reduceDIte]
    rw [show (⟨i.val + 1 + (d - (i.val + 1) - 1 - (j - (i.val + 1))), by omega⟩ : Fin d) =
        ⟨d + i.val - j, by omega⟩ from
      Fin.ext (show i.val + 1 + (d - (i.val + 1) - 1 - (j - (i.val + 1))) = d + i.val - j by omega)]
    rcases eq_or_ne T 0 with rfl | h0
    · exact (Int.natAbs_neg _).symm
    · have : NeZero T := ⟨h0⟩
      simp only [h0, ↓reduceIte, ZMod.neg_val']

private theorem bfvHomCoeffPhaseResidues_zero_of_T_le_one {d Q T h : ℕ}
    (hT : T ≤ 1) (bk : Fin d → Ciphertext d Q) (i : Fin d) :
    bfvHomCoeffPhaseResidues d Q T h (List.ofFn fun j => ctResidues (bk j))
        (List.replicate d 0, List.replicate d 0) i.val =
      (List.replicate d 0, List.replicate d 0) := by
  by_cases hQ0 : Q = 0
  · simp [bfvHomCoeffPhaseResidues, hQ0]
  · have hrow := rotRowResidues_eq (0 : Negacyclic (ZMod T) d) i
    rw [Negacyclic.coeffs_zero, polyResidues_zero] at hrow
    simp only [bfvHomCoeffPhaseResidues, hQ0, not_le.mpr i.isLt, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hrow]
    rw [foldl_ctScalarMul_zero_q d Q T _ fun x hx => by
      obtain ⟨hx1, hx2⟩ := List.of_mem_zip hx
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hx1
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp hx2
      rw [← hj, ← hk]
      exact ⟨Or.inr (by simp [rotMatrix]), by simp [ctResidues, polyResidues],
        by simp [ctResidues, polyResidues]⟩]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with rfl | rfl <;>
      simp [bfvTrivialCtResidues, ctSubResidues, subResidues_replicate_zero]

/-- `bfvHomCoeffPhaseResidues` agrees with `bfvHomCoeffPhase` whenever
`Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r)` and `1 < p ^ (e + r) → 0 < Q`. -/
theorem bfvHomCoeffPhaseResidues_eq {d Q p e r : ℕ}
    (hT : Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r)) (hQ : 1 < p ^ (e + r) → 0 < Q)
    (bk : Fin d → Ciphertext d Q) (ct_ms : Ciphertext d (p ^ (e + r))) (i : Fin d) :
    bfvHomCoeffPhaseResidues d Q (p ^ (e + r)) ((p ^ r - 1) / 2)
        (List.ofFn fun j => ctResidues (bk j)) (ctResidues ct_ms) i.val =
      ctResidues (bfvHomCoeffPhase p e r bk ct_ms i) := by
  by_cases hQ1 : Q = 1
  · subst hQ1
    rw [ct_eq_zero_of_T_eq_one rfl (bfvHomCoeffPhase p e r bk ct_ms i), ctResidues_zero]
    simp only [bfvHomCoeffPhaseResidues, Nat.one_ne_zero, not_le.mpr i.isLt, decide_false,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_ctScalarMul_zero_q d 1 _ _ fun x hx =>
      let ⟨_, hj⟩ := List.mem_ofFn.mp (List.of_mem_zip hx).2
      hj ▸ ⟨Or.inl rfl, by simp [ctResidues, polyResidues]⟩]
    exact ctSubResidues_one_eq_zero d _ _ (by simp [bfvTrivialCtResidues]) (by simp)
  have hQ2 : p ^ (e + r) = 0 → Q = 2 := fun h0 => by_contra fun h2 => (hT hQ1 h2).ne' h0
  by_cases hT1 : p ^ (e + r) = 1
  · rw [ct_eq_zero_of_T_eq_one hT1 ct_ms,
      bfvHomCoeffPhase_eq_zero_of_T_le_one (by omega) bk 0 (fun _ => by omega) i, ctResidues_zero]
    exact (bfvHomCoeffPhaseResidues_zero_of_T_le_one (by omega) bk i).trans ctResidues_zero.symm
  have : NeZero Q := ⟨(if h0 : p ^ (e + r) = 0 then hQ2 h0 ▸ Nat.two_pos else hQ (by omega)).ne'⟩
  have hzip : (List.ofFn fun j : Fin d => (rotMatrix ct_ms.mask.coeffs i j).val).zip
      (List.ofFn fun j : Fin d => ctResidues (bk j)) = (List.ofFn fun j : Fin d =>
        ((rotMatrix ct_ms.mask.coeffs i j).val, bk j)).map fun x => (x.1, ctResidues x.2) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have htriv := bfvTrivialCtResidues_eq_all (T := p ^ (e + r)) (Q := Q)
    (plainLift (((ct_ms.body.coeffs i + (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))).val : ℤ) :
      Negacyclic (ZMod (p ^ (e + r))) d))
    [((((polyResidues ct_ms.body.coeffs).getD i.val 0 + (p ^ r - 1) / 2) % (p ^ (e + r)) : ℕ) :
      ℤ) % ((p ^ (e + r) : ℕ) : ℤ)] fun _ => by
      rw [show ((polyResidues ct_ms.body.coeffs).getD i.val 0 + (p ^ r - 1) / 2) % (p ^ (e + r)) =
        (ct_ms.body.coeffs i + (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))).val by
          simp [polyResidues, List.getD_eq_getElem?_getD, i.isLt, ZMod.val_add, ZMod.val_natCast],
        bfvTrivialConst_eq, materializeCiphertext_eq]
  rw [bfvHomCoeffPhaseResidues, ite_eq_right (by simp [NeZero.ne Q, not_le.mpr i.isLt])]
  dsimp only
  rw [show (ctResidues ct_ms).1 = polyResidues ct_ms.mask.coeffs from rfl,
    show (ctResidues ct_ms).2 = polyResidues ct_ms.body.coeffs from rfl,
    rotRowResidues_eq, hzip, List.foldl_map, (@ctResidues_zero d Q).symm,
    foldl_ctAddResidues_eq (α := ℕ × Ciphertext d Q) _ _ _
      (fun _ _ => ctScalarMulResidues_eq ..) 0, htriv, ctSubResidues_eq]
  refine congrArg ctResidues (Ciphertext.ext (by simp [bfvHomCoeffPhase, trivialCt,
    Function.comp_def, List.sum_ofFn, valMinAbsResidue_cast_eq hQ2]) ?_)
  simp only [bfvHomCoeffPhase, Ciphertext.mask_zero, Ciphertext.body_zero, zero_add, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, valMinAbsResidue_cast_eq hQ2, Ciphertext.body_sub, trivialCt]
  congr 3
  ext k
  rw [coeffs_plainLift, Negacyclic.coeffs_intCast, Negacyclic.coeffs_smul, Pi.smul_apply,
    Negacyclic.coeffs_one, smul_eq_mul]
  split_ifs
  · exact (Nat.eq_zero_or_pos (p ^ (e + r))).elim (fun h0 => by simp [h0]) fun h0 =>
      have : NeZero (p ^ (e + r)) := ⟨h0.ne'⟩
      by rw [mul_one, ZMod.val_intCast, ← Int.natCast_emod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  · simp

private theorem bfvPackedHomPhase_eq_zero_of_T_eq_one {d Q p e r : ℕ}
    (bk_s : Ciphertext d Q) (ct_ms : Ciphertext d (p ^ (e + r)))
    (h : p ^ (e + r) = 1 ∨ r = 0 ∧ ct_ms = 0) :
    bfvPackedHomPhase p e r bk_s ct_ms = 0 := by
  have hz_ms : ct_ms = 0 := h.elim (fun h1 => ct_eq_zero_of_T_eq_one h1 ct_ms) And.right
  have hb0 : (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r))) = 0 := by
    rcases h with h1 | ⟨rfl, _⟩
    · have : Subsingleton (ZMod (p ^ (e + r))) := h1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
      exact Subsingleton.elim _ 0
    · simp
  unfold bfvPackedHomPhase
  simp only [hz_ms, materializeCiphertext_eq, trivialCt, delta, centerLiftPoly]
  exact Ciphertext.ext (Negacyclic.ext <| funext fun _ => by simp [Ciphertext.mulConst, castPoly,
      mapPoly, show ({ coeffs := fun _ => (0 : ℤ) } : Negacyclic ℤ d) = 0 from rfl])
    (Negacyclic.ext <| funext fun _ => by simp [Ciphertext.mulConst, castPoly, hb0, mapPoly,
      show (fun _ : Fin d => (0 : ℤ)) = 0 from rfl,
      show (Int.cast ∘ (0 : Fin d → ℤ)) = (0 : Fin d → ZMod Q) from funext fun _ => by simp])

/-- `bfvPackedHomPhaseResidues` agrees with `bfvPackedHomPhase` whenever
`d ≠ 0 → Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r)` and `d ≠ 0 → 1 < p ^ (e + r) → 0 < Q`. -/
theorem bfvPackedHomPhaseResidues_eq {d Q p e r : ℕ}
    (hT : d ≠ 0 → Q ≠ 1 → Q ≠ 2 → 0 < p ^ (e + r)) (hQ : d ≠ 0 → 1 < p ^ (e + r) → 0 < Q)
    (bk_s : Ciphertext d Q) (ct_ms : Ciphertext d (p ^ (e + r))) :
    bfvPackedHomPhaseResidues d Q (p ^ (e + r)) ((p ^ r - 1) / 2)
        (ctResidues bk_s) (ctResidues ct_ms) =
      ctResidues (bfvPackedHomPhase p e r bk_s ct_ms) := by
  cases d with
  | zero => simp [bfvPackedHomPhaseResidues, ctResidues, polyResidues]
  | succ d =>
    by_cases hQ1 : Q = 1
    · subst hQ1
      rw [ct_eq_zero_of_T_eq_one rfl (bfvPackedHomPhase p e r bk_s ct_ms), ctResidues_zero]
      simp only [bfvPackedHomPhaseResidues, Nat.succ_ne_zero, decide_false, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
      exact ctSubResidues_one_eq_zero (d + 1) _ _ (by simp [bfvTrivialCtResidues])
        (by simp [ctMulConstResidues, negacyclicMulResidues])
    have hQ2 : p ^ (e + r) = 0 → Q = 2 :=
      fun h0 => by_contra fun h2 => (hT (Nat.succ_ne_zero d) hQ1 h2).ne' h0
    by_cases hT1 : p ^ (e + r) = 1
    · have hz_ms : ct_ms = 0 := ct_eq_zero_of_T_eq_one hT1 ct_ms
      rw [bfvPackedHomPhase_eq_zero_of_T_eq_one bk_s ct_ms (Or.inl hT1), ctResidues_zero]
      by_cases hQ0 : Q = 0
      · simp [bfvPackedHomPhaseResidues, hQ0]
      · let : NeZero Q := ⟨hQ0⟩
        simp only [bfvPackedHomPhaseResidues, hQ0, Nat.succ_ne_zero, hz_ms, ctResidues_zero, hT1,
          padResidues_eq_replicate_zero _ _ _ fun _ hm => List.eq_of_mem_replicate hm,
          decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.map_replicate,
          Nat.mod_one, valMinAbsResidue, Nat.zero_le, Int.natCast_zero, Int.zero_emod,
          Int.toNat_zero, show ctMulConstResidues (d + 1) Q (List.replicate (d + 1) 0)
            (ctResidues bk_s) = (List.replicate (d + 1) 0, List.replicate (d + 1) 0) by
              simpa [ctResidues, polyResidues_zero, Ciphertext.mulConst] using
                ctMulConstResidues_eq (0 : Negacyclic (ZMod Q) (d + 1)) bk_s,
          show bfvTrivialCtResidues (d + 1) 1 Q (List.replicate (d + 1) 0) =
            (List.replicate (d + 1) 0, List.replicate (d + 1) 0) by
              simp [bfvTrivialCtResidues, List.map_const'], ctSubResidues]
        simp [subResidues_replicate_zero]
    have : NeZero Q := ⟨(if h0 : p ^ (e + r) = 0 then hQ2 h0 ▸ Nat.two_pos
      else hQ (Nat.succ_ne_zero d) (by omega)).ne'⟩
    have ha : (padResidues (d + 1) (p ^ (e + r)) (polyResidues ct_ms.mask.coeffs)).map
        (fun v => (valMinAbsResidue (p ^ (e + r)) v % (Q : ℤ)).toNat) =
        polyResidues (castPoly (q := Q) (centerLiftPoly ct_ms.mask)).coeffs := by
      rw [padResidues_polyResidues, polyResidues, List.map_ofFn, polyResidues]
      refine congrArg List.ofFn <| funext fun i => ?_
      simp only [Function.comp_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
        coeffs_centerLiftPoly, ← ZMod.val_intCast, valMinAbsResidue_cast_eq hQ2, Int.toNat_natCast]
    have htriv := bfvTrivialCtResidues_eq_all (T := p ^ (e + r)) (Q := Q)
      (centerLiftPoly (ct_ms.body + Negacyclic.ofCoeffs fun _ =>
        (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))))
      ((padResidues (d + 1) (p ^ (e + r)) (polyResidues ct_ms.body.coeffs)).map
        fun v => valMinAbsResidue (p ^ (e + r)) ((v + (p ^ r - 1) / 2) % (p ^ (e + r)))) fun _ => by
        rw [show (padResidues (d + 1) (p ^ (e + r)) (polyResidues ct_ms.body.coeffs)).map
            (fun v => valMinAbsResidue (p ^ (e + r)) ((v + (p ^ r - 1) / 2) % (p ^ (e + r)))) =
            List.ofFn (centerLiftPoly (ct_ms.body + Negacyclic.ofCoeffs fun _ =>
              (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r))))).coeffs by
          rw [padResidues_polyResidues, polyResidues, List.map_ofFn]
          exact congrArg List.ofFn <| funext fun i => by
            simp only [Function.comp_apply, coeffs_centerLiftPoly, Negacyclic.coeffs_add,
              Pi.add_apply]
            rw [← valMinAbsResidue_val (ct_ms.body.coeffs i +
              (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))), ZMod.val_add, ZMod.val_natCast,
              Nat.add_mod_mod], bfvTrivialCtResidues_eq]
    dsimp only [bfvPackedHomPhaseResidues, bfvPackedHomPhase]
    rw [ite_eq_right (by simp [NeZero.ne Q]),
      show (ctResidues ct_ms).1 = polyResidues ct_ms.mask.coeffs from rfl,
      show (ctResidues ct_ms).2 = polyResidues ct_ms.body.coeffs from rfl,
      htriv, ha, ctMulConstResidues_eq, ctSubResidues_eq, materializeCiphertext_eq]

private theorem bfvHomCoeffPhase_zero_T {d Q p e r : ℕ} (hT0 : p ^ (e + r) = 0)
    (bk : Fin d → Ciphertext d Q) (i : Fin d) :
    bfvHomCoeffPhaseResidues d Q (p ^ (e + r)) ((p ^ r - 1) / 2)
        (List.ofFn fun j => ctResidues (bk j))
        (ctResidues (0 : Ciphertext d (p ^ (e + r)))) i.val =
      ctResidues (bfvHomCoeffPhase p e r bk 0 i) := by
  rw [bfvHomCoeffPhase_eq_zero_of_T_le_one (by omega) bk 0 (fun _ => rfl) i, ctResidues_zero]
  exact (bfvHomCoeffPhaseResidues_zero_of_T_le_one (T := p ^ (e + r)) (by omega) bk i).trans
    ctResidues_zero.symm

/-- `bfvBootstrapCoeffWithResidues` agrees with `bfvBootstrapCoeffWith` whenever
`r = 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q` (realizing both Halevi–Shoup and Chen–Han
coefficient-level BFV bootstrapping). -/
theorem bfvBootstrapCoeffWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d q_in Q p e r : ℕ} (hQ : r = 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q)
    (P : LeveledParams Q) (rlk : KeySwitchKey d Q P.ksLen)
    (bk : Fin d → Ciphertext d Q) (ct_in : Ciphertext d q_in) (i : Fin d) :
    bfvBootstrapCoeffWithResidues d
        ⟨P.b, P.ksLen, q_in, Q, p ^ (e + r), (p ^ r - 1) / 2⟩
        (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
        (bfvDigitExtractSteps liftPoly p e r) (ctResidues ct_in) i.val =
      ctResidues (bfvBootstrapCoeffWith liftPoly p e r P rlk bk ct_in i) := by
  dsimp only [bfvBootstrapCoeffWithResidues, bfvBootstrapCoeffWith]
  rw [ctModSwitchResidues_eq]
  by_cases hT0 : p ^ (e + r) = 0
  · rw [ctModSwitch_zero_of_le_one (Or.inr (by omega)), bfvHomCoeffPhase_zero_T hT0,
      bfvDigitExtractWithResidues_eq]
  · by_cases hQ0 : Q = 0
    · subst hQ0
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hqin : q_in ≤ 1
        · rw [ctModSwitch_zero_of_le_one (Or.inl hqin), bfvHomCoeffPhase_zero_of_r_zero,
            show bfvHomCoeffPhaseResidues d 0 _ _ _ _ i.val =
              ctResidues (0 : Ciphertext d 0) by simp [bfvHomCoeffPhaseResidues, ctResidues_zero],
            bfvDigitExtractWithResidues_eq]
        · have hT1 : p ^ (e + 0) = 1 := by_contra fun hne => (hQ rfl (by omega) (by omega)).ne' rfl
          rw [bfvHomCoeffPhaseResidues_eq (fun _ _ => by omega) (fun h => by omega),
            bfvDigitExtractWithResidues_eq]
      · rw [show bfvHomCoeffPhaseResidues d 0 (p ^ (e + r)) ((p ^ r - 1) / 2) _ _ i.val =
            ctResidues (0 : Ciphertext d 0) by simp [bfvHomCoeffPhaseResidues, ctResidues_zero],
          bfvDigitExtractWithResidues_eq,
          bfvDigitExtractWith_zero_q0 liftPoly r P rlk _ (Or.inl hr0),
          bfvDigitExtractWith_zero_q0 liftPoly r P rlk _ (Or.inl hr0)]
    · rw [bfvHomCoeffPhaseResidues_eq (fun _ _ => Nat.pos_of_ne_zero hT0)
        (fun _ => Nat.pos_of_ne_zero hQ0), bfvDigitExtractWithResidues_eq]

/-- `bfvBootstrapWithResidues` agrees with `bfvBootstrapWith` whenever
`r = 0 → d ≠ 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q` (realizing both Halevi–Shoup and Chen–Han
full-polynomial BFV bootstrapping). -/
theorem bfvBootstrapWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d q_in Q p e r : ℕ} (hQ : r = 0 → d ≠ 0 → 1 < q_in → 1 < p ^ (e + r) → 0 < Q)
    (P : LeveledParams Q) (rlk : KeySwitchKey d Q P.ksLen)
    (bk : Fin d → Ciphertext d Q) (ct_in : Ciphertext d q_in) :
    bfvBootstrapWithResidues d
        ⟨P.b, P.ksLen, q_in, Q, p ^ (e + r), (p ^ r - 1) / 2⟩
        (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
        (bfvDigitExtractSteps liftPoly p e r) (ctResidues ct_in) =
      ctResidues (bfvBootstrapWith liftPoly p e r P rlk bk ct_in) := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp only [bfvBootstrapWithResidues, ↓reduceIte,
      show (List.replicate d 0, List.replicate d 0) = ctResidues (0 : Ciphertext d 0) from
        ctResidues_zero.symm]
    refine congrArg ctResidues ?_
    have hterm (i : Fin d) : bfvBootstrapCoeffWith liftPoly p e r P rlk bk ct_in i = 0 := by
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hqin : q_in ≤ 1
        · simp [bfvBootstrapCoeffWith, bfvDigitExtractWith_zero,
            ctModSwitch_zero_of_le_one (Or.inl hqin), bfvHomCoeffPhase_zero_of_r_zero]
        · have hTle1 : p ^ (e + 0) ≤ 1 := by_contra fun hgt =>
            (hQ rfl (Nat.ne_of_gt i.pos) (by omega) (by omega)).ne' rfl
          simpa [bfvBootstrapCoeffWith, bfvDigitExtractWith_zero] using
            bfvHomCoeffPhase_eq_zero_of_T_le_one hTle1 bk (ciphertextModSwitch (p ^ (e + 0)) ct_in)
              (fun hT0 => ctModSwitch_zero_of_le_one (Or.inr (by omega)) _) i
      · exact bfvDigitExtractWith_zero_q0 liftPoly r P rlk _ (Or.inl hr0)
    ext k <;> simp [bfvBootstrapWith, hterm, Ciphertext.mulConst]
  · have : NeZero Q := ⟨hQ0⟩
    dsimp only [bfvBootstrapWithResidues]
    rw [ite_eq_right hQ0, (@ctResidues_zero d Q).symm,
      foldl_ctAddResidues_eq (List.range d)
        (fun k => ctMonomialMulResidues d Q k
          (bfvDigitExtractWithResidues d Q P.b P.ksLen (kskResidues rlk)
            (bfvDigitExtractSteps liftPoly p e r)
            (bfvHomCoeffPhaseResidues d Q (p ^ (e + r)) ((p ^ r - 1) / 2)
              (List.ofFn fun j => ctResidues (bk j))
              (ctModSwitchResidues q_in (p ^ (e + r)) (ctResidues ct_in)) k)))
        (fun k => if hk : k < d then
          Ciphertext.mulConst (negacyclicMonomial k)
            (bfvBootstrapCoeffWith liftPoly p e r P rlk bk ct_in ⟨k, hk⟩) else 0)
        (fun k hk => by
          have hk' : k < d := List.mem_range.mp hk
          have hcoeff := bfvBootstrapCoeffWithResidues_eq liftPoly
            (fun hr hqi ht => hQ hr (Nat.ne_of_gt (by omega)) hqi ht) P rlk bk ct_in ⟨k, hk'⟩
          dsimp only [bfvBootstrapCoeffWithResidues] at hcoeff
          simp only [hk', ↓reduceDIte, hcoeff, ctMonomialMulResidues_eq])
        (0 : Ciphertext d Q)]
    have hsum_eq (f : Fin d → Negacyclic (ZMod Q) d) :
        ((List.range d).map fun k => if hk : k < d then f ⟨k, hk⟩ else 0).sum = ∑ i, f i := by
      rw [show ((List.range d).map fun k => if hk : k < d then f ⟨k, hk⟩ else 0) = List.ofFn f from
        List.ext_getElem (by simp) fun k hk _ => by simp [show k < d by simpa using hk],
        List.sum_ofFn]
    let f (i : Fin d) := Ciphertext.mulConst (negacyclicMonomial i.val)
      (bfvBootstrapCoeffWith liftPoly p e r P rlk bk ct_in i)
    refine congrArg ctResidues (Ciphertext.ext
      (by simpa only [bfvBootstrapWith, Ciphertext.mask_zero, zero_add,
        apply_dite Ciphertext.mask] using hsum_eq fun i => (f i).mask)
      (by simpa only [bfvBootstrapWith, Ciphertext.body_zero, zero_add,
        apply_dite Ciphertext.body] using hsum_eq fun i => (f i).body))

/-- `bfvPackedBootstrapWithResidues` agrees with `bfvPackedBootstrapWith` whenever
`r = 0 → 1 < q_in → 1 < p ^ (e + r) → n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q` (realizing both Halevi–Shoup
`bfvPackedBootstrap` and Chen–Han `bfvPackedBootstrapChenHan`). -/
theorem bfvPackedBootstrapWithResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (hq : r = 0 → 1 < q_in → 1 < p ^ (e + r) → n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q)
    (P : LeveledParams Q) (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q) (ct_in : Ciphertext (2 ^ m) q_in) :
    let M_c2s := SlotBatching.slotBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p (e + r) ζ₀) (twoPowInvMod m p (e + r)))
    let M_s2c := SlotBatching.slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p e ζ₀))
    let diags := packedBootstrapDiagsResidues (n₁ := n₁) (n₂ := n₂)
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_c2s row row)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_c2s row row.rev)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_s2c row row)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_s2c row row.rev)))
    bfvPackedBootstrapWithResidues (2 ^ m)
        ⟨P.b, P.ksLen, q_in, Q, p ^ (e + r), (p ^ r - 1) / 2⟩
        (packedBootstrapKeysResidues rlk babyKeys giantKeys swapKey bk_s)
        diags (bfvDigitExtractSteps liftPoly p e r) (ctResidues ct_in) =
      ctResidues (bfvPackedBootstrapWith liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in) := by
  intro M_c2s M_s2c diags
  by_cases h0 : n₁ = 0 ∨ n₂ = 0
  · have hlin : bfvPackedBootstrapWith liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂ P
        rlk babyKeys giantKeys swapKey bk_s ct_in = 0 := by
      rcases h0 with rfl | rfl <;>
        exact Ciphertext.ext (by simp [bfvPackedBootstrapWith_def, fullLinear, bsgsDiag])
          (by simp [bfvPackedBootstrapWith_def, fullLinear, bsgsDiag])
    dsimp only [bfvPackedBootstrapWithResidues]
    rw [fullLinearResidues_zero (by rcases h0 with rfl | rfl <;>
        simp [packedBootstrapKeysResidues, kskFamilyResidues]), hlin, ctResidues_zero]
  · obtain ⟨hn₁, hn₂⟩ := not_or.mp h0
    by_cases hQ0 : Q = 0
    · subst hQ0
      cases r with
      | zero =>
        have hph : p ^ (e + 0) = 1 ∨ 0 = 0 ∧ ciphertextModSwitch (p ^ (e + 0)) ct_in = 0 :=
          if hqin : q_in ≤ 1 then Or.inr ⟨rfl, ctModSwitch_zero_of_le_one (Or.inl hqin) _⟩
          else Or.inl <| by_contra fun hne =>
            (hq rfl (by omega) (Nat.lt_of_le_of_ne (pow_pos hpo.pos _) (Ne.symm hne)) hn₁ hn₂).ne'
              rfl
        dsimp only [bfvPackedBootstrapWithResidues]
        simp only [show bfvPackedHomPhaseResidues (2 ^ m) 0 (p ^ (e + 0)) ((p ^ 0 - 1) / 2) _ _ =
            (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) by
              simp [bfvPackedHomPhaseResidues],
          bfvDigitExtractWithResidues, bfvDigitExtractSteps, List.foldl_nil,
          fullLinearResidues_zero_ct, bfvPackedBootstrapWith_def,
          bfvPackedHomPhase_eq_zero_of_T_eq_one bk_s _ hph, bfvDigitExtractWith_zero]
        rw [show (0 : Ciphertext (2 ^ m) 0) = ⟨0, 0⟩ from rfl, fullLinear_zero_ct,
          fullLinear_zero_ct]
        exact ctResidues_zero.symm
      | succ r' =>
        have hde (ct : List ℕ × List ℕ) : bfvDigitExtractWithResidues (2 ^ m) 0 P.b P.ksLen
            (kskResidues rlk) (bfvDigitExtractSteps liftPoly p e (r' + 1)) ct =
            (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
          dsimp only [bfvDigitExtractWithResidues, bfvDigitExtractSteps]
          rw [List.foldl_cons, show bfvHornerCtResidues (2 ^ m) _ 0 P.b P.ksLen _ _ ct =
            (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) by simp [bfvHornerCtResidues]]
          generalize bfvDigitExtractSteps liftPoly p e r' = rest
          induction rest with
          | nil => rfl
          | cons _ _ ih => simpa only [List.foldl_cons, bfvHornerCtResidues, ↓reduceIte] using ih
        dsimp only [bfvPackedBootstrapWithResidues, packedBootstrapKeysResidues]
        rw [hde, fullLinearResidues_zero_ct, bfvPackedBootstrapWith_def,
          bfvDigitExtractWith_zero_q0 liftPoly (r' + 1) P rlk _ (Or.inl (Nat.succ_ne_zero r')),
          show (0 : Ciphertext (2 ^ m) 0) = ⟨0, 0⟩ from rfl, fullLinear_zero_ct]
        exact ctResidues_zero.symm
    · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
      dsimp only [bfvPackedBootstrapWithResidues, packedBootstrapKeysResidues,
        packedBootstrapDiagsResidues, diags]
      rw [bfvPackedBootstrapWith_def, ctModSwitchResidues_eq,
        bfvPackedHomPhaseResidues_eq (fun _ _ _ => pow_pos hpo.pos _) (fun _ _ => hQpos),
        fullLinearResidues_eq P.b (fun _ _ => hQpos), bfvDigitExtractWithResidues_eq,
        fullLinearResidues_eq P.b (fun _ _ => hQpos)]

/-- `bfvBootstrapDecryptResidues` agrees unconditionally with `BFV.decrypt (p ^ e)` applied to
`bfvBootstrapWith` for all parameters (including `d = 0`, `Q ∈ {0, 1}`, `T ∈ {0, 1}`, `r = 0`,
and `p ^ e ≤ 1`). -/
theorem bfvBootstrapDecryptResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {d q_in Q p e r : ℕ} (P : LeveledParams Q) (rlk : KeySwitchKey d Q P.ksLen)
    (bk : Fin d → Ciphertext d Q) (s_out : Negacyclic (ZMod Q) d) (ct_in : Ciphertext d q_in) :
    bfvBootstrapDecryptResidues d (p ^ e)
        ⟨P.b, P.ksLen, q_in, Q, p ^ (e + r), (p ^ r - 1) / 2⟩
        (kskResidues rlk) (List.ofFn fun j => ctResidues (bk j))
        (bfvDigitExtractSteps liftPoly p e r) (polyResidues s_out.coeffs) (ctResidues ct_in) =
      polyResidues (decrypt (p ^ e) s_out
        (bfvBootstrapWith liftPoly p e r P rlk bk ct_in)).coeffs := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [bfvBootstrapDecryptResidues,
      bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)),
      decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)), Negacyclic.coeffs_zero,
      polyResidues_zero]
  · rw [bfvBootstrapDecryptResidues,
      bfvBootstrapWithResidues_eq liftPoly (fun _ _ _ _ => Nat.pos_of_ne_zero hQ0),
      bfvDecryptResidues_eq]

/-- `bfvPackedBootstrapDecryptResidues` agrees unconditionally with `BFV.decrypt (p ^ e)` applied
to `bfvPackedBootstrapWith` for all parameters (including `Q ∈ {0, 1}`, `r = 0`, `n₁ = 0`,
`n₂ = 0`, and `p ^ e ≤ 1`). -/
theorem bfvPackedBootstrapDecryptResidues_eq (liftPoly : ℕ → Polynomial ℤ)
    {m p q_in Q : ℕ} (hm : 1 ≤ m) (hpo : Odd p) (ζ₀ : ZMod p) (hζ₀ : ζ₀ ^ (2 ^ m) = -1)
    (e r n₁ n₂ : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey (2 ^ m) Q P.ksLen)
    (babyKeys : Fin n₁ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (giantKeys : Fin n₂ → KeySwitchKey (2 ^ m) Q P.ksLen)
    (swapKey : KeySwitchKey (2 ^ m) Q P.ksLen)
    (bk_s : Ciphertext (2 ^ m) Q) (s_out : Negacyclic (ZMod Q) (2 ^ m))
    (ct_in : Ciphertext (2 ^ m) q_in) :
    let M_c2s := SlotBatching.slotBlockMat hm
      (negacyclicInvEvalMat (henselLiftRoot p (e + r) ζ₀) (twoPowInvMod m p (e + r)))
    let M_s2c := SlotBatching.slotBlockMat hm (negacyclicEvalMat (henselLiftRoot p e ζ₀))
    let diags := packedBootstrapDiagsResidues (n₁ := n₁) (n₂ := n₂)
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_c2s row row)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_c2s row row.rev)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_s2c row row)))
      (fun i j => centerLiftPoly (primePowerDiagPoly hm hpo ζ₀ hζ₀ n₁ i.val j.val
        (fun row => M_s2c row row.rev)))
    bfvPackedBootstrapDecryptResidues (2 ^ m) (p ^ e)
        ⟨P.b, P.ksLen, q_in, Q, p ^ (e + r), (p ^ r - 1) / 2⟩
        (packedBootstrapKeysResidues rlk babyKeys giantKeys swapKey bk_s)
        diags (bfvDigitExtractSteps liftPoly p e r)
        (polyResidues s_out.coeffs) (ctResidues ct_in) =
      polyResidues (decrypt (p ^ e) s_out
        (bfvPackedBootstrapWith liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂ P
          rlk babyKeys giantKeys swapKey bk_s ct_in)).coeffs := by
  intro M_c2s M_s2c diags
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [bfvPackedBootstrapDecryptResidues,
      bfvDecryptResidues_eq_replicate_zero (Or.inl (Nat.zero_le 1)),
      decrypt_eq_zero_of_le_one (Or.inl (Nat.zero_le 1)), Negacyclic.coeffs_zero,
      polyResidues_zero]
  · rw [bfvPackedBootstrapDecryptResidues,
      bfvPackedBootstrapWithResidues_eq liftPoly hm hpo ζ₀ hζ₀ e r n₁ n₂
        (fun _ _ _ _ _ => Nat.pos_of_ne_zero hQ0),
      bfvDecryptResidues_eq]

/-! ### 5. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem ctInv_enc_le (d Q : ℕ) (acc : List ℕ × List ℕ) (h : ctInv d Q acc) :
    (encCtResidues acc).length ≤ 3 * (d * (2 * (encNat Q).length + 1)) + 1 :=
  encCtResidues_length_le_of_bounds d Q acc h

/-- `bfvHornerCtResidues` is computable in uniform polynomial time with unary `d` and binary `T`,
`Q`, `b`, `ℓ`, `rlk`, `cs`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvHornerCtResidues {α : Type} {enc : α ↪ List Bool}
    {d T Q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {cs : α → List ℤ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hT : ComputableInPolyTime T enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hcs : ComputableInPolyTime cs enc (encList encIntBin))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvHornerCtResidues (d x) (T x) (Q x) (b x) (ℓ x) (rlk x) (cs x) (ct x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.listReverse encIntBin
  have hQm : ComputableInPolyTime (fun x => if Q x = 0 then 1 else Q x) enc encNat := by
    realize_ppt
  let par (x : α) := ((d x, T x), (if Q x = 0 then 1 else Q x, ((b x, ℓ x), (rlk x, ct x))))
  let encP := encProd (encProd encUnary encNat)
    (encProd encNat (encProd (encProd encNat encNat)
      (encProd encKeySwitchKeyResidues encCtResidues)))
  let step : ((ℕ × ℕ) × (ℕ × ((ℕ × ℕ) × (List (List ℕ × List ℕ) × (List ℕ × List ℕ))))) →
      (Bool × (List ℕ × List ℕ)) → ℤ → Bool × (List ℕ × List ℕ)
    | ((dq, tq), (qq, ((bq, lq), (rlkq, ctq)))), (first, acc), c =>
      let tv := bfvTrivialCtResidues dq tq qq [c % (tq : ℤ)]
      (false, if first then tv else
        ctAddResidues qq tv (bfvMulResidues dq tq qq bq lq rlkq ctq acc))
  have hfold : ComputableInPolyTime (fun x => ((cs x).reverse.foldl (step (par x))
      (true, (List.replicate (d x) 0, List.replicate (d x) 0))).2) enc encCtResidues := by
    have hfl := ComputableInPolyTime.foldlWith_inv (encIn := enc) (encA := encIntBin)
      (encB := encProd encBool encCtResidues) (encP := encP) (par := par)
      (list := fun x => (cs x).reverse)
      (init := fun x => (true, (List.replicate (d x) 0, List.replicate (d x) 0))) (step := step)
      (by realize_ppt [par]) (by realize_ppt) (by realize_ppt) (by realize_ppt [step])
      (fun x acc => ctInv (d x) (if Q x = 0 then 1 else Q x) acc.2)
      (fun x => ctInv_zero _ _ (by split_ifs <;> omega))
      (fun x acc _ _ _ => by
        have hpos : 0 < if Q x = 0 then 1 else Q x := by split_ifs <;> omega
        dsimp only [step, par]
        cases acc.1
        · exact ctAddResidues_bounds _ _ (fun _ => hpos.ne') _ _
            ⟨(bfvTrivialCtResidues_bounds _ _ _ hpos _).1,
              (bfvTrivialCtResidues_bounds _ _ _ hpos _).2.1⟩
        · exact bfvTrivialCtResidues_bounds _ _ _ hpos _)
      (size := fun x => 3 * (d x * (2 * (encNat (if Q x = 0 then 1 else Q x)).length + 1)) + 4)
      (by
        have hdB : PolyBounded (fun x => (enc x).length) d := by
          simpa [encUnary_apply] using hd.polyBounded_length
        growth_poly [hdB, hQm.polyBounded_length])
      (fun x acc h => by
        rw [encProd_apply, List.length_append, length_delimit, encBool_apply, List.length_singleton]
        linarith [ctInv_enc_le _ _ _ h])
    realize_ppt
  have heq : (fun x => bfvHornerCtResidues (d x) (T x) (Q x) (b x) (ℓ x) (rlk x) (cs x) (ct x)) =
      fun x => if Q x = 0 then (List.replicate (d x) 0, List.replicate (d x) 0)
        else ((cs x).reverse.foldl (step (par x))
          (true, (List.replicate (d x) 0, List.replicate (d x) 0))).2 := funext fun x => by
    by_cases hQ0 : Q x = 0
    · simp [bfvHornerCtResidues, hQ0]
    · simp only [bfvHornerCtResidues, hQ0, ↓reduceIte]
      cases (cs x).reverse with
      | nil => rfl
      | cons a rest =>
        have hstep (l : List ℤ) (acc : List ℕ × List ℕ) :
            (l.foldl (step (par x)) (false, acc)).2 = l.foldl (fun r c => ctAddResidues (Q x)
              (bfvTrivialCtResidues (d x) (T x) (Q x) [c % (T x : ℤ)])
              (bfvMulResidues (d x) (T x) (Q x) (b x) (ℓ x) (rlk x) (ct x) r)) acc := by
          induction l generalizing acc with
          | nil => rfl
          | cons c l ih => simpa [step, par, hQ0] using ih _
        simpa [step, par, hQ0] using (hstep rest _).symm
  rw [heq]
  realize_ppt

/-- `bfvDigitExtractWithResidues` is computable in uniform polynomial time with unary `d` and
binary `Q`, `b`, `ℓ`, `rlk`, `steps`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_bfvDigitExtractWithResidues {α : Type} {enc : α ↪ List Bool}
    {d Q b ℓ : α → ℕ} {rlk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvDigitExtractWithResidues (d x) (Q x) (b x) (ℓ x) (rlk x) (steps x) (ct x))
      enc encCtResidues := by
  have hQm : ComputableInPolyTime (fun x => if Q x = 0 then 1 else Q x) enc encNat := by
    realize_ppt
  let par (x : α) := ((d x, Q x), ((b x, ℓ x), rlk x))
  let encP := encProd (encProd encUnary encNat)
    (encProd (encProd encNat encNat) encKeySwitchKeyResidues)
  let step (q : (ℕ × ℕ) × ((ℕ × ℕ) × List (List ℕ × List ℕ)))
      (acc : List ℕ × List ℕ) (st : ℕ × List ℤ) :=
    bfvHornerCtResidues q.1.1 st.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2 st.2 acc
  exact ComputableInPolyTime.foldlWith_inv (encIn := enc)
    (encA := encProd encNat (encList encIntBin)) (encB := encCtResidues) (encP := encP)
    (par := par) (list := steps) (init := ct) (step := step)
    (by realize_ppt [par]) hsteps hct (by realize_ppt [step])
    (fun x acc => acc = ct x ∨ ctInv (d x) (if Q x = 0 then 1 else Q x) acc)
    (fun _ => Or.inl rfl)
    (fun x acc st _ _ => by
      by_cases hQ0 : Q x = 0
      · exact Or.inr (by
          simp only [step, par, bfvHornerCtResidues, hQ0, ↓reduceIte]
          exact ctInv_zero _ _ Nat.one_pos)
      · exact Or.inr (by
          simpa only [hQ0, ↓reduceIte] using
            bfvHornerCtResidues_bounds (d x) st.1 (Q x) (b x) (ℓ x)
              (Nat.pos_of_ne_zero hQ0) (rlk x) st.2 acc))
    (size := fun x => (encCtResidues (ct x)).length +
      (3 * (d x * (2 * (encNat (if Q x = 0 then 1 else Q x)).length + 1)) + 1))
    (by
      have hdB : PolyBounded (fun x => (enc x).length) d := by
        simpa [encUnary_apply] using hd.polyBounded_length
      growth_poly [hct.polyBounded_length, hdB, hQm.polyBounded_length])
    (fun x acc h => h.elim (fun he => he ▸ Nat.le_add_right _ _)
      (fun hi => (ctInv_enc_le _ _ _ hi).trans (Nat.le_add_left _ _)))

/-- `bfvHomCoeffPhaseResidues` is computable in uniform polynomial time with unary `d` and binary
`Q`, `T`, `h`, `bk`, `ct_ms`, and `i`. -/
@[fun_prop]
theorem computableInPolyTime_bfvHomCoeffPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d Q T h : α → ℕ} {bk : α → List (List ℕ × List ℕ)}
    {ct_ms : α → List ℕ × List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hh : ComputableInPolyTime h enc encNat)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct_ms enc encCtResidues)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime
      (fun x => bfvHomCoeffPhaseResidues (d x) (Q x) (T x) (h x) (bk x) (ct_ms x) (i x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.listReverse (encProd encNat encCtResidues)
  have hQm : ComputableInPolyTime (fun x => if Q x = 0 then 1 else Q x) enc encNat := by
    realize_ppt
  let γ := α × List (ℕ × (List ℕ × List ℕ))
  let encγ : γ ↪ List Bool := encProd enc (encList (encProd encNat encCtResidues))
  let step (q : ℕ × ℕ) (acc : List ℕ × List ℕ) (pair : ℕ × (List ℕ × List ℕ)) :=
    ctAddResidues q.1 acc (ctScalarMulResidues q.1 (valMinAbsResidue q.2 pair.1) pair.2)
  have hfst : ComputableInPolyTime (fun p : γ => p.1) encγ enc :=
    ComputableInPolyTime.fst enc (encList (encProd encNat encCtResidues))
  have hfold : ComputableInPolyTime
      (fun p : γ => p.2.foldl (step (if Q p.1 = 0 then 1 else Q p.1, T p.1))
        (List.replicate (d p.1) 0, List.replicate (d p.1) 0)) encγ encCtResidues :=
    ComputableInPolyTime.foldlWith_inv (encIn := encγ) (encA := encProd encNat encCtResidues)
      (encB := encCtResidues) (encP := encProd encNat encNat)
      (par := fun p => (if Q p.1 = 0 then 1 else Q p.1, T p.1)) (list := fun p => p.2)
      (init := fun p => (List.replicate (d p.1) 0, List.replicate (d p.1) 0)) (step := step)
      (by realize_ppt) (ComputableInPolyTime.snd enc (encList (encProd encNat encCtResidues)))
      (by realize_ppt) (by realize_ppt [step])
      (fun p acc => ctInv (d p.1) (if Q p.1 = 0 then 1 else Q p.1) acc)
      (fun _ => ctInv_zero _ _ (by split_ifs <;> omega))
      (fun _ _ _ _ hi => ctAddResidues_bounds _ _ (fun _ => by split_ifs <;> omega) _ _
        ⟨hi.1, hi.2.1⟩)
      (size := fun p =>
        3 * (d p.1 * (2 * (encNat (if Q p.1 = 0 then 1 else Q p.1)).length + 1)) + 1)
      (by
        have hdB : PolyBounded (fun p : γ => (encγ p).length) (fun p => d p.1) := by
          simpa [encUnary_apply] using (hd.comp hfst).polyBounded_length
        growth_poly [hdB, (hQm.comp hfst).polyBounded_length])
      (fun _ _ hi => ctInv_enc_le _ _ _ hi)
  have heq : (fun x => bfvHomCoeffPhaseResidues (d x) (Q x) (T x) (h x) (bk x) (ct_ms x) (i x)) =
      fun x => if Q x = 0 || d x ≤ i x then (List.replicate (d x) 0, List.replicate (d x) 0)
        else
          let idx := if d x = 0 then 0 else i x % d x
          let a := padResidues (d x) (T x) (ct_ms x).1
          let row := (a.take (idx + 1)).reverse ++
            (a.drop (idx + 1)).reverse.map fun v => if T x = 0 then v else (T x - v) % T x
          ctSubResidues (Q x)
            (bfvTrivialCtResidues (d x) (T x) (Q x) [((((ct_ms x).2.getD idx 0 + h x) % T x) : ℤ) %
              (T x : ℤ)])
            ((row.zip (bk x)).foldl (step (if Q x = 0 then 1 else Q x, T x))
              (List.replicate (d x) 0, List.replicate (d x) 0)) := funext fun x => by
    by_cases hc : Q x = 0 || d x ≤ i x
    · simp [bfvHomCoeffPhaseResidues, hc]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hc
      have hd0 : d x ≠ 0 := by omega
      simp [bfvHomCoeffPhaseResidues, hc.1, hd0, not_le.mpr hc.2, Nat.mod_eq_of_lt hc.2, step]
  have hidx : ComputableInPolyTime (fun x => if d x = 0 then 0 else i x % d x) enc encUnary := by
    rw [show (fun x => if d x = 0 then 0 else i x % d x) = fun x => min (d x) (i x % d x) from
      funext fun x => by
        by_cases hd0 : d x = 0
        · simp [hd0]
        · rw [ite_eq_right hd0]
          exact (Nat.min_eq_right (Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)).le).symm]
    realize_ppt
  rw [heq]
  realize_ppt

/-- `bfvPackedHomPhaseResidues` is computable in uniform polynomial time with unary `d` and binary
`Q`, `T`, `h`, `bk_s`, and `ct_ms`. -/
@[fun_prop]
theorem computableInPolyTime_bfvPackedHomPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d Q T h : α → ℕ} {bk_s ct_ms : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hT : ComputableInPolyTime T enc encNat)
    (hh : ComputableInPolyTime h enc encNat)
    (hbk : ComputableInPolyTime bk_s enc encCtResidues)
    (hct : ComputableInPolyTime ct_ms enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvPackedHomPhaseResidues (d x) (Q x) (T x) (h x) (bk_s x) (ct_ms x))
      enc encCtResidues := by
  realize_ppt [bfvPackedHomPhaseResidues]

/-- `bfvBootstrapCoeffWithResidues` is computable in uniform polynomial time with unary `d` and
binary `P`, `rlk`, `bk`, `steps`, `ct_in`, and `i`. -/
@[fun_prop]
theorem computableInPolyTime_bfvBootstrapCoeffWithResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {P : α → BFVCoeffBootstrapParams}
    {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {ct_in : α → List ℕ × List ℕ} {i : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hP : ComputableInPolyTime P enc encBFVCoeffBootstrapParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hct : ComputableInPolyTime ct_in enc encCtResidues)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime
      (fun x => bfvBootstrapCoeffWithResidues (d x) (P x) (rlk x) (bk x) (steps x)
        (ct_in x) (i x))
      enc encCtResidues := by
  realize_ppt [bfvBootstrapCoeffWithResidues]

/-- `bfvBootstrapWithResidues` is computable in uniform polynomial time with unary `d` and binary
`P`, `rlk`, `bk`, `steps`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_bfvBootstrapWithResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {P : α → BFVCoeffBootstrapParams}
    {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hP : ComputableInPolyTime P enc encBFVCoeffBootstrapParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvBootstrapWithResidues (d x) (P x) (rlk x) (bk x) (steps x) (ct_in x))
      enc encCtResidues := by
  have hQm : ComputableInPolyTime (fun x => if (P x).Q = 0 then 1 else (P x).Q) enc encNat := by
    realize_ppt
  let par (x : α) := ((d x, (P x).b, (P x).ℓ, (P x).qIn, if (P x).Q = 0 then 1 else (P x).Q,
    (P x).T, (P x).h), (rlk x, bk x, steps x, ct_in x))
  let encP := encProd (encProd encUnary (encProd encNat (encProd encNat (encProd encNat
    (encProd encNat (encProd encNat encNat))))))
    (encProd encKeySwitchKeyResidues (encProd encKeySwitchKeyResidues
      (encProd encLiftStepsResidues encCtResidues)))
  let step (q : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
      (List (List ℕ × List ℕ) × List (List ℕ × List ℕ) ×
        List (ℕ × List ℤ) × (List ℕ × List ℕ)))
      (acc : List ℕ × List ℕ) (i : ℕ) :=
    let (d', b', ℓ', qin', Q', T', h') := q.1
    let (rlk', bk', steps', ctin') := q.2
    ctAddResidues Q' acc (ctMonomialMulResidues d' Q' i
      (bfvDigitExtractWithResidues d' Q' b' ℓ' rlk' steps'
        (bfvHomCoeffPhaseResidues d' Q' T' h' bk' (ctModSwitchResidues qin' T' ctin') i)))
  have hfold : ComputableInPolyTime
      (fun x => (List.range (d x)).foldl (step (par x))
        (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues :=
    ComputableInPolyTime.foldlWith_inv (encIn := enc) (encA := encNat) (encB := encCtResidues)
      (encP := encP) (par := par) (list := fun x => List.range (d x))
      (init := fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) (step := step)
      (by realize_ppt [par]) (ComputableInPolyTime.range_binary.comp hd) (by realize_ppt)
      (by realize_ppt [step])
      (fun x acc => ctInv (d x) (if (P x).Q = 0 then 1 else (P x).Q) acc)
      (fun _ => ctInv_zero _ _ (by split_ifs <;> omega))
      (fun _ _ _ _ hi => ctAddResidues_bounds _ _ (fun _ => by split_ifs <;> omega) _ _
        ⟨hi.1, hi.2.1⟩)
      (size := fun x =>
        3 * (d x * (2 * (encNat (if (P x).Q = 0 then 1 else (P x).Q)).length + 1)) + 1)
      (by
        have hdB : PolyBounded (fun x => (enc x).length) d := by
          simpa [encUnary_apply] using hd.polyBounded_length
        growth_poly [hdB, hQm.polyBounded_length])
      (fun _ _ hi => ctInv_enc_le _ _ _ hi)
  have heq : (fun x => bfvBootstrapWithResidues (d x) (P x) (rlk x) (bk x) (steps x) (ct_in x)) =
      fun x =>
        if (P x).Q = 0 then (List.replicate (d x) 0, List.replicate (d x) 0)
        else (List.range (d x)).foldl (step (par x))
          (List.replicate (d x) 0, List.replicate (d x) 0) :=
    funext fun x => by
      by_cases hQ0 : (P x).Q = 0
      · simp [bfvBootstrapWithResidues, hQ0]
      · simp [bfvBootstrapWithResidues, hQ0, step, par]
  rw [heq]
  realize_ppt

/-- `bfvPackedBootstrapWithResidues` is computable in uniform polynomial time with unary `d` and
binary `P`, `keys`, `diags`, `steps`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_bfvPackedBootstrapWithResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {P : α → BFVCoeffBootstrapParams}
    {keys : α → PackedBootstrapKeysResidues}
    {diags : α → PackedBootstrapDiagsResidues}
    {steps : α → List (ℕ × List ℤ)} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hP : ComputableInPolyTime P enc encBFVCoeffBootstrapParams)
    (hkeys : ComputableInPolyTime keys enc encPackedBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encPackedBootstrapDiagsResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hct : ComputableInPolyTime ct_in enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvPackedBootstrapWithResidues (d x) (P x) (keys x) (diags x) (steps x) (ct_in x))
      enc encCtResidues := by
  realize_ppt [bfvPackedBootstrapWithResidues]

/-- `bfvBootstrapDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t_out`, `P`, `rlk`, `bk`, `steps`, `s_out`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_bfvBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t_out : α → ℕ} {P : α → BFVCoeffBootstrapParams}
    {rlk bk : α → List (List ℕ × List ℕ)}
    {steps : α → List (ℕ × List ℤ)} {s_out : α → List ℕ} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t_out enc encNat)
    (hP : ComputableInPolyTime P enc encBFVCoeffBootstrapParams)
    (hrlk : ComputableInPolyTime rlk enc encKeySwitchKeyResidues)
    (hbk : ComputableInPolyTime bk enc encKeySwitchKeyResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hs : ComputableInPolyTime s_out enc (encList encNat))
    (hct : ComputableInPolyTime ct_in enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvBootstrapDecryptResidues (d x) (t_out x) (P x) (rlk x) (bk x) (steps x)
        (s_out x) (ct_in x))
      enc (encList encNat) := by
  realize_ppt [bfvBootstrapDecryptResidues]

/-- `bfvPackedBootstrapDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t_out`, `P`, `keys`, `diags`, `steps`, `s_out`, and `ct_in`. -/
@[fun_prop]
theorem computableInPolyTime_bfvPackedBootstrapDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t_out : α → ℕ} {P : α → BFVCoeffBootstrapParams}
    {keys : α → PackedBootstrapKeysResidues}
    {diags : α → PackedBootstrapDiagsResidues}
    {steps : α → List (ℕ × List ℤ)} {s_out : α → List ℕ} {ct_in : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t_out enc encNat)
    (hP : ComputableInPolyTime P enc encBFVCoeffBootstrapParams)
    (hkeys : ComputableInPolyTime keys enc encPackedBootstrapKeysResidues)
    (hdiags : ComputableInPolyTime diags enc encPackedBootstrapDiagsResidues)
    (hsteps : ComputableInPolyTime steps enc encLiftStepsResidues)
    (hs : ComputableInPolyTime s_out enc (encList encNat))
    (hct : ComputableInPolyTime ct_in enc encCtResidues) :
    ComputableInPolyTime
      (fun x => bfvPackedBootstrapDecryptResidues (d x) (t_out x) (P x) (keys x) (diags x)
        (steps x) (s_out x) (ct_in x))
      enc (encList encNat) := by
  realize_ppt [bfvPackedBootstrapDecryptResidues]

/-! ### 6. Active, Boundary, and Guard-Separation Witnesses -/

private theorem testHζ : (2 : ZMod 5) ^ (2 ^ 1) = -1 := by decide

private abbrev testP0 : LeveledParams 0 := ⟨3, 2, 1, 1, by decide⟩
private abbrev testP1 : LeveledParams 1 := ⟨3, 2, 1, 1, by decide⟩
private abbrev testP17 : LeveledParams 17 := ⟨3, 2, 1, 1, by decide⟩
private abbrev testZKey (Q : ℕ) : KeySwitchKey 2 Q 2 := ⟨fun _ => ⟨0, 0⟩⟩
private abbrev testBk17 : Fin 2 → Ciphertext 2 17 := fun j =>
  if j.val = 0 then ⟨.ofCoeffs ![1, 1], .ofCoeffs ![2, 3]⟩
  else ⟨.ofCoeffs ![2, 0], .ofCoeffs ![1, 4]⟩
private def testBkS17 : Ciphertext 2 17 := ⟨.ofCoeffs ![1, 2], .ofCoeffs ![3, 5]⟩
private def testCt23 : Ciphertext 2 17 := ⟨.ofCoeffs ![2, 3], .ofCoeffs ![4, 5]⟩
private def testCt12 : Ciphertext 2 17 := ⟨.ofCoeffs ![1, 2], .ofCoeffs ![3, 4]⟩

private def testRlk17 : KeySwitchKey 2 17 2 := ⟨fun j =>
  if j.val = 0 then ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩
  else ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![5, 6]⟩⟩

private def testZeroKeys (Q : ℕ) : PackedBootstrapKeysResidues :=
  let k : KeySwitchKey 2 Q 2 := ⟨fun _ => ⟨0, 0⟩⟩
  packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) k (fun _ => k) (fun _ => k) k 0

private def testPackedDiags (e r n₁ n₂ : ℕ) : PackedBootstrapDiagsResidues :=
  let M_c2s := SlotBatching.slotBlockMat (by omega : 1 ≤ 1)
    (negacyclicInvEvalMat (henselLiftRoot 5 (e + r) (2 : ZMod 5)) (twoPowInvMod 1 5 (e + r)))
  let M_s2c := SlotBatching.slotBlockMat (by omega : 1 ≤ 1)
    (negacyclicEvalMat (henselLiftRoot 5 e (2 : ZMod 5)))
  packedBootstrapDiagsResidues (n₁ := n₁) (n₂ := n₂)
    (fun i j => centerLiftPoly (primePowerDiagPoly (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) testHζ n₁ i.val j.val (fun row => M_c2s row row)))
    (fun i j => centerLiftPoly (primePowerDiagPoly (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) testHζ n₁ i.val j.val (fun row => M_c2s row row.rev)))
    (fun i j => centerLiftPoly (primePowerDiagPoly (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) testHζ n₁ i.val j.val (fun row => M_s2c row row)))
    (fun i j => centerLiftPoly (primePowerDiagPoly (by omega : 1 ≤ 1) (by decide : Odd 5)
      (2 : ZMod 5) testHζ n₁ i.val j.val (fun row => M_s2c row row.rev)))

private theorem testSlotIndex :
    (∀ p : Fin 2 × Fin (2 ^ 1 / 2),
      SlotBatching.slotIndexEquiv (by omega : 1 ≤ 1) p = if p.1 = 0 then 0 else 1) ∧
    (∀ j : Fin 2, (SlotBatching.slotIndexEquiv (by omega : 1 ≤ 1)).symm j =
      if j = 0 then (0, ⟨0, by omega⟩) else (1, ⟨0, by omega⟩)) := by
  have hsif : ∀ p : Fin 2 × Fin (2 ^ 1 / 2),
      SlotBatching.slotIndexEquiv (by omega : 1 ≤ 1) p = if p.1 = 0 then 0 else 1 := by
    rintro ⟨r, c⟩
    obtain rfl : c = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [SlotBatching.slotIndexEquiv_apply]
    fin_cases r <;> apply Fin.ext <;> simp [SlotBatching.slotIndex_val]
  refine ⟨hsif, fun j => (Equiv.symm_apply_eq _).mpr ?_⟩
  rw [hsif]
  fin_cases j <;> rfl

-- W1a: active `d = 2, Q = 17, T = 9, p = 3, e = 1, r = 1, qIn = 17, b = 3, ℓ = 2` with nonzero
-- mask, nonzero `rlk`, nonzero `bk`, nontrivial `cs = [1, 2, -1]` (`length = 3`), and
-- `steps = [(9, [1, 2, -1])]` (`length = 1`), pinning exact outputs of all seven unpacked ops.
private example :
    let P : BFVCoeffBootstrapParams := ⟨3, 2, 17, 17, 9, 1⟩
    let rlk : List (List ℕ × List ℕ) := [([1, 2], [3, 4]), ([2, 1], [5, 6])]
    let bk : List (List ℕ × List ℕ) := [([1, 1], [2, 3]), ([2, 0], [1, 4])]
    let bkS : List ℕ × List ℕ := ([1, 2], [3, 5])
    let ctIn : List ℕ × List ℕ := ([2, 3], [4, 5])
    let steps : List (ℕ × List ℤ) := [(9, [1, 2, -1])]
    let sOut : List ℕ := [1, 0]
    bfvHornerCtResidues 2 9 17 3 2 rlk [1, 2, -1] ctIn = ([14, 3], [15, 2]) ∧
      bfvDigitExtractWithResidues 2 17 3 2 rlk steps ctIn = ([14, 3], [15, 2]) ∧
      bfvHomCoeffPhaseResidues 2 17 9 1 bk ctIn 0 = ([4, 15], [4, 6]) ∧
      bfvPackedHomPhaseResidues 2 17 9 1 bkS ctIn = ([4, 10], [5, 12]) ∧
      bfvBootstrapCoeffWithResidues 2 P rlk bk steps ctIn 0 = ([12, 0], [3, 14]) ∧
      bfvBootstrapWithResidues 2 P rlk bk steps ctIn = ([11, 16], [15, 5]) ∧
      bfvBootstrapDecryptResidues 2 3 P rlk bk steps sOut ctIn = [1, 1] := by
  decide +kernel

-- W1b: canonical `*_eq` linkage of all seven W1a operations on the exact same inputs
-- (`f = 1 + 2 * X - X ^ 2`, `liftPoly := fun _ => X - f`).
private example :
    let Pb : BFVCoeffBootstrapParams := ⟨3, 2, 17, 17, 3 ^ (1 + 1), (3 ^ 1 - 1) / 2⟩
    let ct9 : Ciphertext 2 (3 ^ (1 + 1)) := ⟨.ofCoeffs ![2, 3], .ofCoeffs ![4, 5]⟩
    let sOut : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![1, 0]
    let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 2
    let liftPoly : ℕ → Polynomial ℤ := fun _ => Polynomial.X - f
    let steps := bfvDigitExtractSteps liftPoly 3 1 1
    let r17 := kskResidues testRlk17
    let b17 := List.ofFn fun j => ctResidues (testBk17 j)
    r17 = [([1, 2], [3, 4]), ([2, 1], [5, 6])] ∧ b17 = [([1, 1], [2, 3]), ([2, 0], [1, 4])] ∧
      ctResidues testBkS17 = ([1, 2], [3, 5]) ∧ ctResidues testCt23 = ([2, 3], [4, 5]) ∧
      ctResidues ct9 = ([2, 3], [4, 5]) ∧ polyResidues sOut.coeffs = [1, 0] ∧
      steps = [(9, [1, 2, -1])] ∧
      bfvHornerCtResidues 2 9 17 3 2 r17 [1, 2, -1] (ctResidues testCt23) =
        ctResidues ((polyEvalCircuit 2 9 f).eval
          (ctInterpretation testP17 Fin.elim0 testRlk17 Fin.elim0) ![testCt23] 0) ∧
      bfvDigitExtractWithResidues 2 17 3 2 r17 steps (ctResidues testCt23) =
        ctResidues (bfvDigitExtractWith liftPoly 2 17 3 1 1 testP17 testRlk17 testCt23) ∧
      bfvHomCoeffPhaseResidues 2 17 (3 ^ (1 + 1)) ((3 ^ 1 - 1) / 2) b17 (ctResidues ct9) 0 =
        ctResidues (bfvHomCoeffPhase 3 1 1 testBk17 ct9 ⟨0, by omega⟩) ∧
      bfvPackedHomPhaseResidues 2 17 (3 ^ (1 + 1)) ((3 ^ 1 - 1) / 2)
          (ctResidues testBkS17) (ctResidues ct9) =
        ctResidues (bfvPackedHomPhase 3 1 1 testBkS17 ct9) ∧
      bfvBootstrapCoeffWithResidues 2 Pb r17 b17 steps (ctResidues testCt23) 0 =
        ctResidues (bfvBootstrapCoeffWith liftPoly 3 1 1 testP17 testRlk17 testBk17 testCt23
          ⟨0, by omega⟩) ∧
      bfvBootstrapWithResidues 2 Pb r17 b17 steps (ctResidues testCt23) =
        ctResidues (bfvBootstrapWith liftPoly 3 1 1 testP17 testRlk17 testBk17 testCt23) ∧
      bfvBootstrapDecryptResidues 2 (3 ^ 1) Pb r17 b17 steps (polyResidues sOut.coeffs)
          (ctResidues testCt23) =
        polyResidues (decrypt (3 ^ 1) sOut
          (bfvBootstrapWith liftPoly 3 1 1 testP17 testRlk17 testBk17 testCt23)).coeffs := by
  intro Pb ct9 sOut f liftPoly steps r17 b17
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_sub_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp)))
    (by simp [f, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow])
  have hfcs : (List.range (f.natDegree + 1)).map f.coeff = [1, 2, -1] := by
    rw [hdeg]
    simp [f, List.range_succ, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hst : steps = [(9, [1, 2, -1])] := by simp [steps, bfvDigitExtractSteps, liftPoly, hfcs]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hst, ?_,
    bfvDigitExtractWithResidues_eq liftPoly 1 testP17 testRlk17 testCt23,
    bfvHomCoeffPhaseResidues_eq (fun _ _ => by decide) (fun _ => by omega) testBk17 ct9
      ⟨0, by omega⟩,
    bfvPackedHomPhaseResidues_eq (fun _ _ _ => by decide) (fun _ _ => by omega) testBkS17 ct9,
    bfvBootstrapCoeffWithResidues_eq liftPoly (fun _ _ _ => by omega) testP17 testRlk17 testBk17
      testCt23 ⟨0, by omega⟩,
    bfvBootstrapWithResidues_eq liftPoly (fun _ _ _ _ => by omega) testP17 testRlk17 testBk17
      testCt23,
    bfvBootstrapDecryptResidues_eq liftPoly testP17 testRlk17 testBk17 sOut testCt23⟩
  rw [← hfcs]
  exact bfvHornerCtResidues_eq testP17 testRlk17 f testCt23

-- W2: active packed SIMD bootstrap + decrypt (`m = 1, d = 2, p = 5, ζ₀ = 2, e = 1, r = 0, T = 5,
-- h = 0, t_out = 5, Q = 17, qIn = 17, b = 3, ℓ = 2, n₁ = 1, n₂ = 1`) pinning exact nonzero outputs
-- and linking via `bfvPackedBootstrapWithResidues_eq` and `bfvPackedBootstrapDecryptResidues_eq`.
private example :
    let Pb : BFVCoeffBootstrapParams := ⟨3, 2, 17, 17, 5, 0⟩
    let sOut : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![1, 2]
    let keys := packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) testRlk17 (fun _ => testRlk17)
      (fun _ => testRlk17) testRlk17 testBkS17
    let diags : PackedBootstrapDiagsResidues :=
      ⟨[[[2, -2]]], [[[1, 1]]], [[[2, 2]]], [[[-1, -1]]]⟩
    testPackedDiags 1 0 1 1 = diags ∧
      bfvPackedBootstrapWithResidues 2 Pb keys diags [] (ctResidues testCt23) = ([2, 15], [13, 4]) ∧
      bfvPackedBootstrapDecryptResidues 2 5 Pb keys diags [] (polyResidues sOut.coeffs)
        (ctResidues testCt23) = [2, 1] ∧
      ([2, 15], [13, 4]) = ctResidues (bfvPackedBootstrapWith (digitLiftPoly 5) (by omega : 1 ≤ 1)
        (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 testP17 testRlk17 (fun _ => testRlk17)
        (fun _ => testRlk17) testRlk17 testBkS17 testCt23) ∧
      [2, 1] = polyResidues (decrypt 5 sOut (bfvPackedBootstrapWith (digitLiftPoly 5)
        (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 testP17 testRlk17
        (fun _ => testRlk17) (fun _ => testRlk17) testRlk17 testBkS17 testCt23)).coeffs := by
  intro Pb sOut keys diags
  obtain ⟨hsif, hsi⟩ := testSlotIndex
  have hdiags : testPackedDiags 1 0 1 1 = diags := by
    simp only [testPackedDiags, packedBootstrapDiagsResidues, primePowerDiagPoly,
      primePowerBatchEquiv_symm_apply, SlotBatching.slotBlockMat, Matrix.of_apply, hsif, hsi,
      diags, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true,
      PackedBootstrapDiagsResidues.mk.injEq, henselLiftRoot, twoPowInvMod, negacyclicInvEvalRing,
      negacyclicInvEvalMat, negacyclicEvalMat, centerLiftPoly]
    decide +kernel
  have hkeys : keys = ⟨[([1, 2], [3, 4]), ([2, 1], [5, 6])],
      [[([1, 2], [3, 4]), ([2, 1], [5, 6])]], [[([1, 2], [3, 4]), ([2, 1], [5, 6])]],
      [([1, 2], [3, 4]), ([2, 1], [5, 6])], ([1, 2], [3, 5])⟩ := by
    simp only [keys, packedBootstrapKeysResidues, kskFamilyResidues, kskResidues, ctResidues,
      polyResidues, testRlk17, testBkS17, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
      Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_succ,
      PackedBootstrapKeysResidues.mk.injEq]
    decide +kernel
  have hct : ctResidues testCt23 = ([2, 3], [4, 5]) := by decide +kernel
  have hs : polyResidues sOut.coeffs = [1, 2] := by decide +kernel
  have hpb : bfvPackedBootstrapWithResidues 2 Pb keys diags [] (ctResidues testCt23) =
      ([2, 15], [13, 4]) := by
    rw [hkeys, hct]
    decide +kernel
  have hdec : bfvPackedBootstrapDecryptResidues 2 5 Pb keys diags [] (polyResidues sOut.coeffs)
      (ctResidues testCt23) = [2, 1] := by
    rw [hkeys, hct, hs]
    decide +kernel
  refine ⟨hdiags, hpb, hdec, ?_, ?_⟩
  · rw [← hpb, ← hdiags]
    exact bfvPackedBootstrapWithResidues_eq (digitLiftPoly 5) (by omega : 1 ≤ 1)
      (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 (fun _ _ _ _ _ => by omega) testP17
      testRlk17 (fun _ => testRlk17) (fun _ => testRlk17) testRlk17 testBkS17 testCt23
  · rw [← hdec, ← hdiags]
    exact bfvPackedBootstrapDecryptResidues_eq (digitLiftPoly 5) (by omega : 1 ≤ 1)
      (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 testP17 testRlk17 (fun _ => testRlk17)
      (fun _ => testRlk17) testRlk17 testBkS17 sOut testCt23

-- W2b: active packed SIMD bootstrap + decrypt with nonempty `steps = [(9, [1, 2])]` pinning exact
-- nonzero numerical outputs (synthetic diagonals; canonical `primePowerDiagPoly` is linked in W2).
private example :
    let P : BFVCoeffBootstrapParams := ⟨3, 2, 17, 17, 9, 1⟩
    let rlk : List (List ℕ × List ℕ) := [([1, 2], [3, 4]), ([2, 1], [5, 6])]
    let keys : PackedBootstrapKeysResidues := ⟨rlk, [rlk], [rlk], rlk, ([1, 2], [3, 5])⟩
    let diags : PackedBootstrapDiagsResidues :=
      ⟨[[[1, 0]]], [[[0, 1]]], [[[2, 1]]], [[[-1, 1]]]⟩
    let steps : List (ℕ × List ℤ) := [(9, [1, 2])]
    let ctIn : List ℕ × List ℕ := ([2, 3], [4, 5])
    bfvPackedBootstrapWithResidues 2 P keys diags steps ctIn = ([11, 8], [4, 12]) ∧
      bfvPackedBootstrapDecryptResidues 2 3 P keys diags steps [1, 2] ctIn = [2, 0] := by
  decide +kernel

-- W3: semantic `*_eq` linkage reusing W1's canonical `rlk`/`bk`/`bkS`/`ct`/`sOut` for nonzero
-- pinned `bfvHornerCtResidues` (`f = 1 + 2 * X`), `digitLiftPoly 3`, `chenHanLiftPoly 3`, and
-- packed `chenHanLiftPoly 5` (`m = 1, p = 5, ζ₀ = 2, e = 1, r = 1, n₁ = 1, n₂ = 1`).
private example :
    let f : Polynomial ℤ := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
    let sOut : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ch := Cslib.ForMathlib.Polynomial.chenHanLiftPoly
    let diags := testPackedDiags 1 1 1 1
    let keys := packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) testRlk17 (fun _ => testRlk17)
      (fun _ => testRlk17) testRlk17 testBkS17
    bfvHornerCtResidues 2 9 17 3 2 (kskResidues testRlk17)
        ((List.range (f.natDegree + 1)).map f.coeff) (ctResidues testCt23) = ([2, 3], [5, 5]) ∧
      ([2, 3], [5, 5]) = ctResidues ((polyEvalCircuit 2 9 f).eval
        (ctInterpretation testP17 Fin.elim0 testRlk17 Fin.elim0) ![testCt23] 0) ∧
      bfvDigitExtractWithResidues 2 17 3 2 (kskResidues testRlk17)
          (bfvDigitExtractSteps (digitLiftPoly 3) 3 1 1) (ctResidues testCt23) =
        ctResidues (bfvDigitExtractWith (digitLiftPoly 3) 2 17 3 1 1 testP17 testRlk17 testCt23) ∧
      bfvBootstrapDecryptResidues 2 (3 ^ 1) ⟨3, 2, 17, 17, 3 ^ (1 + 1), (3 ^ 1 - 1) / 2⟩
          (kskResidues testRlk17) (List.ofFn fun j => ctResidues (testBk17 j))
          (bfvDigitExtractSteps (ch 3) 3 1 1) (polyResidues sOut.coeffs) (ctResidues testCt23) =
        polyResidues (decrypt (3 ^ 1) sOut
          (bfvBootstrapWith (ch 3) 3 1 1 testP17 testRlk17 testBk17 testCt23)).coeffs ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 17, 5 ^ (1 + 1), (5 ^ 1 - 1) / 2⟩ keys diags
          (bfvDigitExtractSteps (ch 5) 5 1 1) (ctResidues testCt23) =
        ctResidues (bfvPackedBootstrapWith (ch 5) (by omega : 1 ≤ 1) (by decide : Odd 5)
          (2 : ZMod 5) testHζ 1 1 1 1 testP17 testRlk17 (fun _ => testRlk17) (fun _ => testRlk17)
          testRlk17 testBkS17 testCt23) ∧
      bfvPackedBootstrapDecryptResidues 2 (5 ^ 1) ⟨3, 2, 17, 17, 5 ^ (1 + 1), (5 ^ 1 - 1) / 2⟩
          keys diags (bfvDigitExtractSteps (ch 5) 5 1 1) (polyResidues sOut.coeffs)
          (ctResidues testCt23) =
        polyResidues (decrypt (5 ^ 1) sOut (bfvPackedBootstrapWith (ch 5) (by omega : 1 ≤ 1)
          (by decide : Odd 5) (2 : ZMod 5) testHζ 1 1 1 1 testP17 testRlk17 (fun _ => testRlk17)
          (fun _ => testRlk17) testRlk17 testBkS17 testCt23)).coeffs := by
  intro f sOut ch diags keys
  have hdeg : f.natDegree = 1 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
    (by simp [f, Polynomial.coeff_one, Polynomial.coeff_X])
  have hfcs : (List.range (f.natDegree + 1)).map f.coeff = [1, 2] := by
    rw [hdeg]
    simp [f, List.range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
  have hpin : bfvHornerCtResidues 2 9 17 3 2 (kskResidues testRlk17)
      ((List.range (f.natDegree + 1)).map f.coeff) (ctResidues testCt23) = ([2, 3], [5, 5]) := by
    rw [hfcs, show kskResidues testRlk17 = [([1, 2], [3, 4]), ([2, 1], [5, 6])] by decide +kernel,
      show ctResidues testCt23 = ([2, 3], [4, 5]) by decide +kernel]
    decide +kernel
  exact ⟨hpin, hpin.symm.trans (bfvHornerCtResidues_eq testP17 testRlk17 f testCt23),
    bfvDigitExtractWithResidues_eq (digitLiftPoly 3) 1 testP17 testRlk17 testCt23,
    bfvBootstrapDecryptResidues_eq (ch 3) testP17 testRlk17 testBk17 sOut testCt23,
    bfvPackedBootstrapWithResidues_eq (ch 5) (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5)
      testHζ 1 1 1 1 (fun _ _ _ _ _ => by omega) testP17 testRlk17 (fun _ => testRlk17)
      (fun _ => testRlk17) testRlk17 testBkS17 testCt23,
    bfvPackedBootstrapDecryptResidues_eq (ch 5) (by omega : 1 ≤ 1) (by decide : Odd 5) (2 : ZMod 5)
      testHζ 1 1 1 1 testP17 testRlk17 (fun _ => testRlk17) (fun _ => testRlk17) testRlk17 testBkS17
      sOut testCt23⟩

-- W4a: unpacked boundary witnesses (`d = 0`, `cs = []`, `cs = [2]`, `steps = []`, `Q = 0`,
-- `Q = 1`, `Q = 1 ∧ p = 0`, `Q = 2 ∧ p = 0`, `T = 0`, `T = 1`, `t_out = 0`, `t_out = 1`).
private example :
    let bkZ (Q : ℕ) : Fin 2 → Ciphertext 2 Q := fun _ => 0
    let bkr {Q : ℕ} (bk : Fin 2 → Ciphertext 2 Q) := List.ofFn fun j => ctResidues (bk j)
    let zk (Q : ℕ) := kskResidues (testZKey Q)
    let lp : ℕ → Polynomial ℤ := fun _ => Polynomial.X - Polynomial.C 1
    let z : Negacyclic (ZMod 17) 2 := 0
    bfvHornerCtResidues 0 9 17 3 2 (kskResidues (⟨fun _ => ⟨0, 0⟩⟩ : KeySwitchKey 0 17 2)) []
        (ctResidues (0 : Ciphertext 0 17)) = ctResidues ((polyEvalCircuit 0 9 0).eval
          (ctInterpretation testP17 Fin.elim0 ⟨fun _ => ⟨0, 0⟩⟩ Fin.elim0) ![0] 0) ∧
      bfvHornerCtResidues 2 9 17 3 2 (zk 17) [] (ctResidues testCt12) = ([0, 0], [0, 0]) ∧
      bfvHornerCtResidues 2 9 17 3 2 (zk 17) [2] (ctResidues testCt12) =
        ctResidues ((polyEvalCircuit 2 9 (Polynomial.C 2)).eval
          (ctInterpretation testP17 Fin.elim0 (testZKey 17) Fin.elim0) ![testCt12] 0) ∧
      bfvHornerCtResidues 2 9 0 3 2 (zk 0) [1, 2] (ctResidues (0 : Ciphertext 2 0)) =
        ctResidues ((polyEvalCircuit 2 9 (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X)).eval
          (ctInterpretation testP0 Fin.elim0 (testZKey 0) Fin.elim0) ![0] 0) ∧
      bfvDigitExtractWithResidues 2 17 3 2 (zk 17) [] (ctResidues testCt12) =
        ctResidues (bfvDigitExtractWith lp 2 17 3 1 0 testP17 (testZKey 17) testCt12) ∧
      bfvBootstrapWithResidues 2 ⟨3, 2, 17, 0, 9, 1⟩ (zk 0) (bkr (bkZ 0))
          (bfvDigitExtractSteps lp 3 1 1) (ctResidues testCt12) =
        ctResidues (bfvBootstrapWith lp 3 1 1 testP0 (testZKey 0) (bkZ 0) testCt12) ∧
      bfvBootstrapWithResidues 2 ⟨3, 2, 17, 1, 9, 1⟩ (zk 1) (bkr (bkZ 1))
          (bfvDigitExtractSteps lp 3 1 1) (ctResidues testCt12) =
        ctResidues (bfvBootstrapWith lp 3 1 1 testP1 (testZKey 1) (bkZ 1) testCt12) ∧
      bfvBootstrapWithResidues 2 ⟨3, 2, 17, 17, 0 ^ (1 + 0), (0 ^ 0 - 1) / 2⟩ (zk 17)
          (bkr (bkZ 17)) [] (ctResidues testCt12) =
        ctResidues (bfvBootstrapWith lp 0 1 0 testP17 (testZKey 17) (bkZ 17) testCt12) ∧
      bfvBootstrapWithResidues 2 ⟨3, 2, 17, 17, 1 ^ (1 + 0), (1 ^ 0 - 1) / 2⟩ (zk 17)
          (bkr (bkZ 17)) [] (ctResidues testCt12) =
        ctResidues (bfvBootstrapWith lp 1 1 0 testP17 (testZKey 17) (bkZ 17) testCt12) ∧
      bfvBootstrapDecryptResidues 2 (0 ^ 1) ⟨3, 2, 17, 17, 0 ^ (1 + 0), (0 ^ 0 - 1) / 2⟩
          (zk 17) (bkr (bkZ 17)) [] (polyResidues z.coeffs) (ctResidues testCt12) =
        polyResidues (decrypt (0 ^ 1) z
          (bfvBootstrapWith lp 0 1 0 testP17 (testZKey 17) (bkZ 17) testCt12)).coeffs := by
  intro bkZ bkr zk lp z
  have hz0 : bfvHornerCtResidues 2 9 17 3 2 (zk 17) [] (ctResidues testCt12) =
      ([0, 0], [0, 0]) := by
    rw [show zk 17 = [([0, 0], [0, 0]), ([0, 0], [0, 0])] by decide +kernel,
      show ctResidues testCt12 = ([1, 2], [3, 4]) by decide +kernel]
    decide +kernel
  have h1 : (List.range ((Polynomial.C 1 + Polynomial.C 2 * Polynomial.X : Polynomial ℤ).natDegree
      + 1)).map (Polynomial.C 1 + Polynomial.C 2 * Polynomial.X : Polynomial ℤ).coeff = [1, 2] := by
    rw [Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (n := 1)
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
      (by simp [Polynomial.coeff_one, Polynomial.coeff_X])]
    simp [List.range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
  refine ⟨by simp [bfvHornerCtResidues, ctResidues, polyResidues], hz0,
    by rw [← show (List.range ((Polynomial.C (2 : ℤ)).natDegree + 1)).map
      (Polynomial.C (2 : ℤ)).coeff = [2] by simp]
       exact bfvHornerCtResidues_eq testP17 (testZKey 17) (Polynomial.C 2) testCt12,
    by rw [← h1]
       exact bfvHornerCtResidues_eq testP0 (testZKey 0) _ 0,
    bfvDigitExtractWithResidues_eq lp 0 testP17 (testZKey 17) testCt12,
    bfvBootstrapWithResidues_eq lp (fun h => by omega) testP0 (testZKey 0) (bkZ 0) testCt12,
    bfvBootstrapWithResidues_eq lp (fun _ _ _ _ => by omega) testP1 (testZKey 1) (bkZ 1) testCt12,
    bfvBootstrapWithResidues_eq lp (fun _ _ _ h => by omega) testP17 (testZKey 17) (bkZ 17)
      testCt12,
    bfvBootstrapWithResidues_eq lp (fun _ _ _ h => by omega) testP17 (testZKey 17) (bkZ 17)
      testCt12,
    bfvBootstrapDecryptResidues_eq lp testP17 (testZKey 17) (bkZ 17) z testCt12⟩

private example :
    let lp : ℕ → Polynomial ℤ := fun _ => Polynomial.X - Polynomial.C 1
    let bkZ (Q : ℕ) : Fin 2 → Ciphertext 2 Q := fun _ => 0
    let bk2 : Fin 2 → Ciphertext 2 2 := fun _ => ⟨.ofCoeffs ![1, 0], 0⟩
    let ct02 : Ciphertext 2 (0 ^ (1 + 0)) := ⟨.ofCoeffs ![-1, -3], 0⟩
    bfvBootstrapWithResidues 2 ⟨3, 2, 1, 0, 3 ^ (1 + 0), (3 ^ 0 - 1) / 2⟩
        (kskResidues (testZKey 0)) (List.ofFn fun j => ctResidues (bkZ 0 j)) []
        (ctResidues (0 : Ciphertext 2 1)) =
        ctResidues (bfvBootstrapWith lp 3 1 0 testP0 (testZKey 0) (bkZ 0) (0 : Ciphertext 2 1)) ∧
      bfvBootstrapDecryptResidues 2 (3 ^ 0) ⟨3, 2, 17, 17, 3 ^ (0 + 0), (3 ^ 0 - 1) / 2⟩
        (kskResidues (testZKey 17)) (List.ofFn fun j => ctResidues (bkZ 17 j)) []
        (polyResidues (0 : Negacyclic (ZMod 17) 2).coeffs) (ctResidues testCt12) =
        polyResidues (decrypt (3 ^ 0) 0
          (bfvBootstrapWith lp 3 0 0 testP17 (testZKey 17) (bkZ 17) testCt12)).coeffs ∧
      bfvHomCoeffPhaseResidues 2 1 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (List.ofFn fun j => ctResidues (bkZ 1 j))
        (ctResidues (0 : Ciphertext 2 (0 ^ (1 + 0)))) 0 =
        ctResidues (bfvHomCoeffPhase 0 1 0 (bkZ 1) 0 ⟨0, by omega⟩) ∧
      bfvHomCoeffPhaseResidues 2 2 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (List.ofFn fun j => ctResidues (bk2 j)) (ctResidues ct02) 0 =
        ctResidues (bfvHomCoeffPhase 0 1 0 bk2 ct02 ⟨0, by omega⟩) ∧
      bfvPackedHomPhaseResidues 2 1 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (ctResidues (0 : Ciphertext 2 1)) (ctResidues (0 : Ciphertext 2 (0 ^ (1 + 0)))) =
        ctResidues (bfvPackedHomPhase 0 1 0 (0 : Ciphertext 2 1) 0) ∧
      bfvPackedHomPhaseResidues 2 2 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (ctResidues (bk2 0)) (ctResidues ct02) =
        ctResidues (bfvPackedHomPhase 0 1 0 (bk2 0) ct02) := by
  intro lp bkZ bk2 ct02
  exact ⟨bfvBootstrapWithResidues_eq lp (fun _ _ h => by omega) testP0 (testZKey 0) (bkZ 0) 0,
    bfvBootstrapDecryptResidues_eq lp testP17 (testZKey 17) (bkZ 17) 0 testCt12,
    bfvHomCoeffPhaseResidues_eq (fun h => absurd rfl h) (fun _ => Nat.one_pos) (bkZ 1) 0
      ⟨0, by omega⟩,
    bfvHomCoeffPhaseResidues_eq (fun _ h => absurd rfl h) (fun _ => by omega) bk2 ct02
      ⟨0, by omega⟩,
    bfvPackedHomPhaseResidues_eq (fun _ h => absurd rfl h) (fun _ _ => Nat.one_pos) 0 0,
    bfvPackedHomPhaseResidues_eq (fun _ _ h => absurd rfl h) (fun _ _ => by omega) (bk2 0) ct02⟩

-- W4b: packed boundary witnesses on canonical zero keys, separating `n₁ = 0`, `n₂ = 0`, `Q = 0`
-- (including `Q = 0, r = 1`), `Q = 1`, `t_out = 0`, and `t_out = 1`, linked via `*_eq`.
private example :
    let lp := digitLiftPoly 5
    let o5 : Odd 5 := by decide
    let kf (Q : ℕ) : Fin 1 → KeySwitchKey 2 Q 2 := fun _ => testZKey Q
    let z17 := testZKey 17
    let keys01 := packedBootstrapKeysResidues (n₁ := 0) (n₂ := 1) z17 Fin.elim0 (kf 17) z17 0
    let keys10 := packedBootstrapKeysResidues (n₁ := 1) (n₂ := 0) z17 (kf 17) Fin.elim0 z17 0
    let keys0Z : PackedBootstrapKeysResidues :=
      let k := [([0, 0], [0, 0]), ([0, 0], [0, 0])]
      ⟨k, [k], [k], k, ([0, 0], [0, 0])⟩
    bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 17, 5, 0⟩ keys01 (testPackedDiags 1 0 0 1) []
        (ctResidues testCt12) = ctResidues (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ
          1 0 0 1 testP17 z17 Fin.elim0 (kf 17) z17 0 testCt12) ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 17, 5, 0⟩ keys10 (testPackedDiags 1 0 1 0) []
        (ctResidues testCt12) = ctResidues (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ
          1 0 1 0 testP17 z17 (kf 17) Fin.elim0 z17 0 testCt12) ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 0, 5, 0⟩ keys0Z ⟨[], [], [], []⟩ []
        ([1, 2], [3, 4]) = ([0, 0], [0, 0]) ∧
      bfvPackedBootstrapDecryptResidues 2 (5 ^ 1) ⟨3, 2, 17, 0, 5, 0⟩ (testZeroKeys 0)
        (testPackedDiags 1 0 1 1) [] (polyResidues (0 : Negacyclic (ZMod 0) 2).coeffs)
        (ctResidues testCt12) = polyResidues (decrypt (5 ^ 1) 0 (bfvPackedBootstrapWith lp
          (le_refl 1) o5 2 testHζ 1 0 1 1 testP0 (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0
          testCt12)).coeffs ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 1, 0, 5, 0⟩ (testZeroKeys 0)
        (testPackedDiags 1 0 1 1) [] (ctResidues (0 : Ciphertext 2 1)) =
        ctResidues (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ 1 0 1 1 testP0
          (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0 (0 : Ciphertext 2 1)) ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 0, 5 ^ (1 + 1), (5 ^ 1 - 1) / 2⟩ (testZeroKeys 0)
        (testPackedDiags 1 1 1 1) (bfvDigitExtractSteps lp 5 1 1) (ctResidues testCt12) =
        ctResidues (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ 1 1 1 1 testP0
          (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0 testCt12) ∧
      bfvPackedBootstrapWithResidues 2 ⟨3, 2, 17, 1, 5, 0⟩ (testZeroKeys 1)
        (testPackedDiags 1 0 1 1) [] (ctResidues testCt12) =
        ctResidues (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ 1 0 1 1 testP1
          (testZKey 1) (kf 1) (kf 1) (testZKey 1) 0 testCt12) ∧
      bfvPackedBootstrapDecryptResidues 2 0 ⟨3, 2, 17, 17, 5, 0⟩ keys0Z ⟨[], [], [], []⟩ []
        [0, 0] ([1, 2], [3, 4]) = [0, 0] ∧
      bfvPackedBootstrapDecryptResidues 2 (5 ^ 0) ⟨3, 2, 17, 17, 5 ^ (0 + 0), (5 ^ 0 - 1) / 2⟩
        (testZeroKeys 17) (testPackedDiags 0 0 1 1) []
        (polyResidues (0 : Negacyclic (ZMod 17) 2).coeffs) (ctResidues testCt12) =
        polyResidues (decrypt (5 ^ 0) 0 (bfvPackedBootstrapWith lp (le_refl 1) o5 2 testHζ
          0 0 1 1 testP17 z17 (kf 17) (kf 17) z17 0 testCt12)).coeffs := by
  intro lp o5 kf z17 keys01 keys10 keys0Z
  exact ⟨bfvPackedBootstrapWithResidues_eq lp (le_refl 1) o5 2 testHζ 1 0 0 1
      (fun _ _ _ h => absurd rfl h) testP17 z17 Fin.elim0 (kf 17) z17 0 testCt12,
    bfvPackedBootstrapWithResidues_eq lp (le_refl 1) o5 2 testHζ 1 0 1 0
      (fun _ _ _ _ h => absurd rfl h) testP17 z17 (kf 17) Fin.elim0 z17 0 testCt12,
    by decide +kernel,
    bfvPackedBootstrapDecryptResidues_eq lp (le_refl 1) o5 2 testHζ 1 0 1 1 testP0
      (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0 0 testCt12,
    bfvPackedBootstrapWithResidues_eq lp (le_refl 1) o5 2 testHζ 1 0 1 1
      (fun _ h => by omega) testP0 (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0 (0 : Ciphertext 2 1),
    bfvPackedBootstrapWithResidues_eq lp (le_refl 1) o5 2 testHζ 1 1 1 1
      (fun h => absurd h (Nat.succ_ne_zero 0)) testP0 (testZKey 0) (kf 0) (kf 0) (testZKey 0) 0
      testCt12,
    bfvPackedBootstrapWithResidues_eq lp (le_refl 1) o5 2 testHζ 1 0 1 1
      (fun _ _ _ _ _ => by omega) testP1 (testZKey 1) (kf 1) (kf 1) (testZKey 1) 0 testCt12,
    by decide +kernel,
    bfvPackedBootstrapDecryptResidues_eq lp (le_refl 1) o5 2 testHζ 0 0 1 1 testP17
      z17 (kf 17) (kf 17) z17 0 0 testCt12⟩

-- W5: isolated `≠` separation for `hT` (`Q = 3 ≠ 1`, `d = 1, p = 0, e = 1, r = 0`) in
-- `bfvHomCoeffPhaseResidues_eq` and `bfvPackedHomPhaseResidues_eq`.
private example :
    let bk : Fin 1 → Ciphertext 1 3 := fun _ => ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let bk_s : Ciphertext 1 3 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct_ms : Ciphertext 1 (0 ^ (1 + 0)) :=
      ⟨Negacyclic.ofCoeffs ![-1], Negacyclic.ofCoeffs ![0]⟩
    bfvHomCoeffPhaseResidues 1 3 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (List.ofFn fun j => ctResidues (bk j)) (ctResidues ct_ms) 0 ≠
      ctResidues (bfvHomCoeffPhase 0 1 0 bk ct_ms ⟨0, Nat.one_pos⟩) ∧
    bfvPackedHomPhaseResidues 1 3 (0 ^ (1 + 0)) ((0 ^ 0 - 1) / 2)
        (ctResidues bk_s) (ctResidues ct_ms) ≠
      ctResidues (bfvPackedHomPhase 0 1 0 bk_s ct_ms) := by
  intro bk bk_s ct_ms
  constructor <;> intro h
  · have h1 := congrArg (fun p => p.1.headD 0) h
    have hlhs : (bfvHomCoeffPhaseResidues 1 3 0 0
        (List.ofFn fun j => ctResidues (bk j)) (ctResidues ct_ms) 0).1.headD 0 = 2 := by
      simp only [bfvHomCoeffPhaseResidues, ctResidues, polyResidues, bk, ct_ms, padResidues,
        valMinAbsResidue, bfvTrivialCtResidues, ctAddResidues, ctScalarMulResidues, ctSubResidues,
        addResidues, subResidues]
      decide
    have hrhs : (ctResidues (bfvHomCoeffPhase 0 1 0 bk ct_ms ⟨0, Nat.one_pos⟩)).1.headD 0 = 1 := by
      simp only [bfvHomCoeffPhase, ctResidues, polyResidues, bk, ct_ms, rotMatrix,
        trivialCt, delta]
      decide
    simp only [Nat.add_zero, pow_one, pow_zero, Nat.sub_self, Nat.zero_div] at h1
    omega
  · have h1 := congrArg (fun p => p.1.headD 0) h
    have hlhs : (bfvPackedHomPhaseResidues 1 3 0 0
        (ctResidues bk_s) (ctResidues ct_ms)).1.headD 0 = 2 := by
      simp only [bfvPackedHomPhaseResidues, ctResidues, polyResidues, bk_s, ct_ms, padResidues,
        valMinAbsResidue, bfvTrivialCtResidues, ctMulConstResidues, ctSubResidues,
        negacyclicMulResidues, subResidues]
      decide
    have hrhs : (ctResidues (bfvPackedHomPhase 0 1 0 bk_s ct_ms)).1.headD 0 = 1 := by
      simp only [bfvPackedHomPhase, ctResidues, polyResidues, bk_s, ct_ms, materializeCiphertext_eq,
        trivialCt, delta, centerLiftPoly, castPoly, Ciphertext.mulConst]
      decide
    simp only [Nat.add_zero, pow_one, pow_zero, Nat.sub_self, Nat.zero_div] at h1
    omega

-- W6: isolated `≠` separation for `hQ` in `bfvHomCoeffPhaseResidues_eq`,
-- `bfvPackedHomPhaseResidues_eq`, `bfvBootstrapCoeffWithResidues_eq`, and
-- `bfvBootstrapWithResidues_eq` (`Q = 0, r = 0`; `bfvPackedBootstrapWithResidues_eq` is in W7).
private example :
    let P : LeveledParams 0 := ⟨1, 0, 1, 1, by decide⟩
    let bk : Fin 1 → Ciphertext 1 0 := fun _ => ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct_ms : Ciphertext 1 (2 ^ (1 + 0)) :=
      ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let ct_in : Ciphertext 1 4 := ⟨Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![0]⟩
    bfvHomCoeffPhaseResidues 1 0 (2 ^ (1 + 0)) ((2 ^ 0 - 1) / 2)
        (List.ofFn fun j => ctResidues (bk j)) (ctResidues ct_ms) 0 ≠
      ctResidues (bfvHomCoeffPhase 2 1 0 bk ct_ms ⟨0, Nat.one_pos⟩) ∧
    bfvPackedHomPhaseResidues 1 0 (2 ^ (1 + 0)) ((2 ^ 0 - 1) / 2)
        (ctResidues (bk 0)) (ctResidues ct_ms) ≠
      ctResidues (bfvPackedHomPhase 2 1 0 (bk 0) ct_ms) ∧
    bfvBootstrapCoeffWithResidues 1 ⟨1, 0, 4, 0, 2, 0⟩ []
        (List.ofFn fun j => ctResidues (bk j)) [] (ctResidues ct_in) 0 ≠
      ctResidues (bfvBootstrapCoeffWith (digitLiftPoly 2) 2 1 0 P ⟨Fin.elim0⟩ bk ct_in
        ⟨0, Nat.one_pos⟩) ∧
    bfvBootstrapWithResidues 1 ⟨1, 0, 4, 0, 2, 0⟩ []
        (List.ofFn fun j => ctResidues (bk j)) [] (ctResidues ct_in) ≠
      ctResidues (bfvBootstrapWith (digitLiftPoly 2) 2 1 0 P ⟨Fin.elim0⟩ bk ct_in) := by
  intro P bk ct_ms ct_in
  have hms : ciphertextModSwitch (2 ^ (1 + 0)) ct_in = ct_ms := by
    ext k
    · fin_cases k
      simp only [Fin.zero_eta, ciphertextModSwitch_mask, polyModSwitch_coeffs, ct_in, ct_ms,
        ZMod.modulusSwitch, Matrix.cons_val_zero]
      have hv : ((2 : ZMod 4).valMinAbs) = 2 := by decide
      rw [hv]
      norm_num
    · fin_cases k
      simp [ciphertextModSwitch_body, polyModSwitch_coeffs, ct_in, ct_ms, ZMod.modulusSwitch]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun p => p.1.headD 0) h
    simp only [bfvHomCoeffPhaseResidues, bfvHomCoeffPhase, ctResidues, polyResidues, bk, ct_ms,
      rotMatrix, trivialCt, delta, List.ofFn_succ, List.ofFn_zero, List.headD_cons] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun p => p.1.headD 0) h
    simp only [bfvPackedHomPhaseResidues, bfvPackedHomPhase, ctResidues, polyResidues, bk, ct_ms,
      materializeCiphertext_eq, trivialCt, delta, centerLiftPoly, castPoly,
      List.ofFn_succ, List.ofFn_zero, List.headD_cons] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun p => p.1.headD 0) h
    simp only [bfvBootstrapCoeffWithResidues, bfvBootstrapCoeffWith, hms,
      bfvDigitExtractWithResidues, bfvDigitExtractWith_zero, bfvHomCoeffPhaseResidues,
      bfvHomCoeffPhase, ctResidues, polyResidues, bk, ct_ms, rotMatrix, trivialCt, delta,
      List.ofFn_succ, List.ofFn_zero, List.headD_cons, List.foldl_nil, decide_true,
      Bool.true_or, ↓reduceIte, List.replicate_succ, List.replicate_zero, Fin.sum_univ_one,
      Fin.zero_eta, Nat.zero_div] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg (fun p => p.1.headD 0) h
    simp only [bfvBootstrapWithResidues, bfvBootstrapWith, bfvBootstrapCoeffWith, hms,
      bfvDigitExtractWith_zero, bfvHomCoeffPhase, ctResidues, polyResidues, bk, ct_ms,
      rotMatrix, trivialCt, delta, Ciphertext.mulConst, List.ofFn_succ, List.ofFn_zero,
      List.headD_cons, Fin.sum_univ_one, ↓reduceIte, List.replicate_succ,
      List.replicate_zero, Fin.val_zero, Nat.zero_div, negacyclicMonomial_zero, one_mul] at h1
    exact absurd h1 (by decide)

-- W7: isolated `≠` separation for `r = 0 → 1 < p ^ (e + r) → n₁ ≠ 0 → n₂ ≠ 0 → 0 < Q` in
-- `bfvPackedBootstrapWithResidues_eq` (`m = 1, p = 5, ζ₀ = 2, e = 1, r = 0, n₁ = n₂ = 1, Q = 0`).
private example :
    let P : LeveledParams 0 := ⟨1, 0, 1, 1, by decide⟩
    let k0 : KeySwitchKey 2 0 0 := ⟨Fin.elim0⟩
    let bk_s : Ciphertext 2 0 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let ct_in : Ciphertext 2 10 := ⟨Negacyclic.ofCoeffs ![2, 0], Negacyclic.ofCoeffs ![0, 0]⟩
    let diags := testPackedDiags 1 0 1 1
    bfvPackedBootstrapWithResidues 2 ⟨1, 0, 10, 0, 5, 0⟩
        (packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) k0 (fun _ => k0) (fun _ => k0) k0 bk_s)
        diags [] (ctResidues ct_in) ≠
      ctResidues (bfvPackedBootstrapWith (digitLiftPoly 5) (by omega : 1 ≤ 1)
        (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 P k0 (fun _ => k0) (fun _ => k0) k0 bk_s
        ct_in) := by
  intro P k0 bk_s ct_in diags h
  have h1 := congrArg (fun p => p.1.headD 0) h
  have hzero : (bfvPackedBootstrapWithResidues 2 ⟨1, 0, 10, 0, 5, 0⟩
      (packedBootstrapKeysResidues (n₁ := 1) (n₂ := 1) k0 (fun _ => k0) (fun _ => k0) k0 bk_s)
      diags [] (ctResidues ct_in)).1.headD 0 = 0 := by
    simp only [bfvPackedBootstrapWithResidues, bfvPackedHomPhaseResidues, fullLinearResidues,
      bsgsDiagResidues, rotStepResidues, ctAddResidues, addResidues,
      packedBootstrapKeysResidues, kskFamilyResidues, kskResidues, ctResidues, polyResidues,
      List.ofFn_succ, List.ofFn_zero, List.range_succ, List.range_zero, List.replicate_succ,
      List.replicate_zero, List.length_cons, List.length_nil]
    decide
  rw [hzero] at h1
  have hms : ciphertextModSwitch (5 ^ (1 + 0)) ct_in =
      ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 0]⟩ := by
    ext k
    · fin_cases k
      · simp only [Fin.zero_eta, ciphertextModSwitch_mask, polyModSwitch_coeffs, ct_in,
          ZMod.modulusSwitch, Matrix.cons_val_zero]
        have hv : ((2 : ZMod 10).valMinAbs) = 2 := by decide
        rw [hv]
        norm_num
      · simp [ciphertextModSwitch_mask, polyModSwitch_coeffs, ct_in, ZMod.modulusSwitch]
    · fin_cases k <;>
        simp [ciphertextModSwitch_body, polyModSwitch_coeffs, ct_in, ZMod.modulusSwitch]
  have hnz : (ctResidues (bfvPackedBootstrapWith (digitLiftPoly 5) (by omega : 1 ≤ 1)
      (by decide : Odd 5) (2 : ZMod 5) testHζ 1 0 1 1 P k0 (fun _ => k0) (fun _ => k0) k0 bk_s
      ct_in)).1.headD 0 ≠ 0 := by
    obtain ⟨hsif, hsi⟩ := testSlotIndex
    have hrc : ∀ r (c : Fin (2 ^ 1 / 2)), SlotBatching.rotCol r c = ⟨0, by omega⟩ :=
      fun _ _ => Fin.ext (by omega)
    have hksw : ∀ (ct' : Ciphertext 2 0), keySwitch P.b P.ksLen k0 ct' = ⟨0, ct'.body⟩ :=
      fun ct' => Ciphertext.ext
        (by simp [keySwitch, keySwitchWith, P]) (by simp [keySwitch, keySwitchWith, P])
    simp only [bfvPackedBootstrapWith_def, bfvPackedHomPhase, bfvDigitExtractWith_zero, hms,
      fullLinear, bsgsDiag, rotStep, automorphKeySwitch, hksw, primePowerDiagPoly,
      primePowerBatchEquiv_symm_apply, SlotBatching.slotBlockMat, Matrix.of_apply, hsif, hsi, hrc,
      ctResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, List.headD_cons, Fin.sum_univ_one,
      Fin.val_zero, ↓reduceIte, zero_mul, add_zero, materializeCiphertext_eq, trivialCt, delta,
      Nat.zero_div, Ciphertext.mulConst, Ciphertext.mask_add, Negacyclic.coeffs_add,
      Negacyclic.coeffs_mul]
    decide +kernel
  exact hnz h1.symm

end Cslib.Crypto.RLWE.BFV
