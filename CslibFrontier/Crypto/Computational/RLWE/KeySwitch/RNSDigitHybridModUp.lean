/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.Automorphism
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Hybrid
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybrid
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Init

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-RNS `ModUp` Base Extension for `dnum`-Partitioned Hybrid Key-Switching

Supplies the pure-RNS `ModUp` base-extension step omitted from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybrid.lean`, extending each centered
digit block `j : Fin dnum` of an `RNSBasis k` `B` onto limbs over `B` and an auxiliary RNS basis
`B_aux : RNSBasis k_aux` (`P := B_aux.Q`, `Nat.Coprime B.Q B_aux.Q`) without big-integer
reconstruction modulo `B.Q * B_aux.Q` in the runtime `ModUp` path (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [CheonHanKimKimSong2018],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [GentryHaleviSmart2012b],
[HaleviPolyakovShoup2019], [ShenoyKumaresan1989]):

1. **Limb-local block digit extraction and `ModDown` bridge (`rnsBlockDigitLimb`,
   `rnsBlockDigitLimb_eq_rnsPolyEquiv`, `rnsModDownFromAux`, `rnsModDownFromAux_eq_modDownPoly`):**
   computes each residue of the `j`-th centered block digit directly from its own limb via local
   modular multiplication by `B_j.cofactorNat l * B.invZMod i` (zero `rnsRingEquiv.symm` calls),
   and connects `bgvRNSModDownPoly` onto `B` with `modDownPoly` via `rnsPolyEquiv_modDownPoly`.
2. **Exact Shenoy–Kumaresan pure-RNS `ModUp` (`rnsBlockModUpExact`, `rnsBlockModUpExact_eq`,
   `rnsBlockHybridModUpExactKeySwitch`, `rnsBlockHybridModUpExactKeySwitch_eq`,
   `phase_rnsBlockHybridModUpExactKeySwitch_noise_le`):** shifts each centered digit
   `u_j ∈ (-Q_j / 2, Q_j / 2]` by `(Q_j - 1) / 2` into `[0, Q_j)` so unsigned
   `behzExactBconvSKPoly` applies uniformly to both even and odd block moduli `Q_j`, proving exact
   limbwise agreement with `rnsBlockHybridKeySwitch` (`P = B_aux.Q`) and inheriting
   `rnsHybridKSNoiseBound (π.toBlockBasis B)`.
3. **Fast centered pure-RNS `ModUp` and `α`-overflow noise bound (`rnsBlockModUpFast`,
   `rnsBlockModUpFast_overflow`, `rnsBlockModUpFast_eq_digit_of_assign`,
   `rnsBlockFastModUpKSNoiseBound`, `rnsBlockFastModUpKSNoiseBound_fine`,
   `rnsBlockHybridModUpFastKeySwitch`, `rnsBlockHybridModUpFastKeySwitch_fine`,
   `phase_rnsBlockHybridModUpFastKeySwitch_noise_le`, `rnsBlockHybridModUpFastRelin`,
   `phase_rnsBlockHybridModUpFastRelin_noise_le`, `rnsBlockHybridModUpFastAutomorphKeySwitch`,
   `phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le`):** calls `fastBconvCentered`
   directly with no redundant `m_sk` modulus, proves the overflow bound `2 * |α_j| ≤ ℓ_j`
   (and exact agreement on limbs inside block `j`), and derives the exact phase identity and
   extra `α`-overflow noise bound (which vanishes identically at `π = fine k`).

## Scope

* All definitions are `100%` computable (`0` `noncomputable` definitions) and `@[expose]`d so
  ordinary `module` clients can evaluate concrete parameters.
* Outer negated `Finset.sum` outputs in `rnsBlockHybridModUpKeySwitchWith` and the final
  component/output polynomials of `rnsBlockDigitLimb`, `rnsModDownFromAux`, `rnsBlockModUpExact`,
  `rnsBlockModUpFast`, `rnsBlockHybridModUpFastRelin`, and
  `rnsBlockHybridModUpFastAutomorphKeySwitch` are materialized into flat `Vector` buffers via
  `materializePoly` / `materializeCiphertext`. Intermediate products/sums inside
  `rnsBlockHybridModUpKeySwitchWith`, `castPoly shP`, and `⟨-(qct_B i).c1, 0⟩` remain
  unmaterialized, and `behzExactBconvSKPoly` / `Negacyclic.ofCoeffs` invoke limb-indexed closures
  inside per-coefficient loops (re-materializing a length-`d` `Vector` per `r : Fin d`). Because
  limb-indexed outputs use bare dependent `∀ i : Fin k, ...` function types (matching
  `bgvRNSModDownCt`), Lean 4 LCNF arity-lifts the limb index `i`, recomputing auxiliary-basis
  `ModDown` / `ext` per limb and separately for `.mask` and `.body`; no asymptotic runtime
  certificate is claimed.
* `rnsBlockModUpExact` takes the caller-supplied redundant digit residue `u_sk j : Negacyclic
  (ZMod m_sk) d` because `u_j` is reduced modulo `Q_j` (so `a mod m_sk` alone does not determine
  `u_j mod m_sk`). Using the shift `(Q_j - 1) / 2` avoids restricting block moduli to be odd.
* `rnsModDownFromAux` computes the `B`-limbs via `bgvRNSModDownPoly` and uses
  `(rnsPolyEquiv B_aux d).symm` solely over the auxiliary basis `B_aux` (never over
  `B.Q * B_aux.Q`) to match `modDownPoly t B_aux.Q B.Q` identically. Iterated
  limb-by-limb `ModDown` across `B_aux`, probabilistic noise bounds, and computational security
  reductions are out of scope.
* Every `t`-scaled pure-RNS `ModUp` key-switching driver and phase/noise theorem requires
  `Nat.Coprime t B.Q` alongside `Nat.Coprime t B_aux.Q` (failing closed to `0` when
  `¬ Nat.Coprime t B.Q`, matching `rnsBlockHybridKeySwitch` and `rnsHybridKeySwitch`, so
  `rnsBlockHybridModUpExactKeySwitch_eq` and `rnsBlockHybridModUpFastKeySwitch_fine` hold without a
  separate `Nat.Coprime t B.Q` premise); setting `t = 1` specializes all phase/noise theorems to
  unscaled BFV/CKKS keys via `Nat.coprime_one_left B_aux.Q` and `Nat.coprime_one_left B.Q`. For
  `rnsBlockHybridModUpFastAutomorphKeySwitch`, `Odd g` suffices for the substitution endomorphism
  `X ↦ X ^ g`; an automorphism / slot rotation additionally requires `Nat.Coprime g d` (automatic
  for power-of-two `d`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsBlockDigitLimb`: limb-local residue extraction of each block digit.
* `Cslib.Crypto.RLWE.rnsModDownFromAux`: `bgvRNSModDownPoly` bridge from `(B, B_aux)` limbs to `B`.
* `Cslib.Crypto.RLWE.rnsBlockModUpExact`, `Cslib.Crypto.RLWE.rnsBlockModUpFast`: exact
  Shenoy–Kumaresan and fast centered pure-RNS `ModUp` base extension for block `j`.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpKeySwitchWith`: shared pure-RNS `dnum`-entry accumulator
  and `rnsModDownFromAux` driver.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpExactKeySwitch`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastKeySwitch`: `dnum`-entry hybrid key-switching using
  pure-RNS `ModUp` and limbwise accumulation lowered via `rnsModDownFromAux` (reconstructing mod
  `B_aux.Q`).
* `Cslib.Crypto.RLWE.rnsBlockFastModUpKSNoiseBound`: floor-divided worst-case `ℓ_∞` noise bound
  including the `fastBconvCentered` overflow bound `ℓ_j / 2 * Q_j`.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastRelin`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastAutomorphKeySwitch`: fast-`ModUp` relinearization and
  odd Galois substitution key-switching.

## Main results

* `Cslib.Crypto.RLWE.rnsBlockDigitLimb_eq_rnsPolyEquiv`: exact agreement of limb-local digit
  extraction with `rnsDigitDecomp (π.toBlockBasis B)`.
* `Cslib.Crypto.RLWE.rnsModDownFromAux_eq_modDownPoly`: exact agreement with `modDownPoly`.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpKeySwitchWith_eq`: exact limbwise equality between
  `rnsBlockHybridModUpKeySwitchWith` and `hybridKeySwitchWith`.
* `Cslib.Crypto.RLWE.rnsBlockModUpExact_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpExactKeySwitch_eq`,
  `Cslib.Crypto.RLWE.phase_rnsBlockHybridModUpExactKeySwitch_noise_le`: zero-error SK `ModUp`
  agreement with `rnsBlockHybridKeySwitch` and inherited `rnsHybridKSNoiseBound`.
* `Cslib.Crypto.RLWE.rnsBlockModUpFast_overflow`,
  `Cslib.Crypto.RLWE.rnsBlockModUpFast_eq_digit_of_assign`: centered `fastBconvCentered` overflow
  characterization `|α_j| ≤ ℓ_j / 2` and exactness inside block `j`.
* `Cslib.Crypto.RLWE.phase_rnsBlockHybridModUpFastKeySwitch_noise_le`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastKeySwitch_fine`,
  `Cslib.Crypto.RLWE.phase_rnsBlockHybridModUpFastRelin_noise_le`,
  `Cslib.Crypto.RLWE.phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le`: fast-`ModUp` phase
  identities, noise bounds, and zero-overflow collapse at `π = fine k`.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, LNCS, Springer, 2017, pp. 423–442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360–384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, LNCS, Springer, 2019,
  pp. 83–105.
* [A. P. Shenoy and R. Kumaresan, *Fast base extension using a redundant modulus in
  RNS*][ShenoyKumaresan1989], IEEE Trans. Computers 38(2), 1989, pp. 292–297.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset

/-! ### 1. Limb-Local Block Digit Extraction and `ModDown` Bridge -/

private theorem cofactorNat_eq_block_mul_sub {k dnum : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (j : Fin dnum) (l : Fin (π.blockList j).length) :
    B.cofactorNat (π.blockList j)[l] =
      (π.toBlockBasis B).cofactorNat j * (π.blockSubBasis B j).cofactorNat l := by
  let i := (π.blockList j)[l]
  have hQ1 : B.q i * B.cofactorNat i = B.Q := B.q_mul_cofactorNat i
  have hQ2 : (π.toBlockBasis B).q j * (π.toBlockBasis B).cofactorNat j = B.Q :=
    ((π.toBlockBasis B).q_mul_cofactorNat j).trans (π.toBlockBasis_Q B)
  have hQ3 : (π.blockSubBasis B j).q l * (π.blockSubBasis B j).cofactorNat l =
      (π.toBlockBasis B).q j :=
    ((π.blockSubBasis B j).q_mul_cofactorNat l).trans (π.blockSubBasis_Q B j)
  apply Nat.eq_of_mul_eq_mul_left (B.q_pos i)
  rw [hQ1, ← hQ2, ← hQ3]
  change (π.blockSubBasis B j).q l * (π.blockSubBasis B j).cofactorNat l *
      (π.toBlockBasis B).cofactorNat j =
    (π.blockSubBasis B j).q l * ((π.toBlockBasis B).cofactorNat j *
      (π.blockSubBasis B j).cofactorNat l)
  ring

private theorem blockDigit_cast_inv {k dnum : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (j : Fin dnum) (l : Fin (π.blockList j).length) :
    let i := (π.blockList j)[l]
    let hdvd : B.q i ∣ (π.toBlockBasis B).q j := by
      change B.q i ∣ π.blockMod B j
      rw [← π.blockSubBasis_Q B j]
      exact (π.blockSubBasis B j).q_dvd_Q l
    ((π.blockSubBasis B j).cofactorNat l : ZMod (B.q i)) * B.invZMod i =
      ZMod.castHom hdvd (ZMod (B.q i)) ((π.toBlockBasis B).invZMod j) := by
  intro i hdvd
  let B' := π.toBlockBasis B
  let c : ZMod (B.q i) := (B'.cofactorNat j : ZMod (B.q i))
  have h1 : c * (((π.blockSubBasis B j).cofactorNat l : ZMod (B.q i)) * B.invZMod i) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← cofactorNat_eq_block_mul_sub π B j l]
    exact B.cofactorNat_mul_invZMod i
  have h2 : c * ZMod.castHom hdvd (ZMod (B.q i)) (B'.invZMod j) = 1 := by
    have hmul := congrArg (ZMod.castHom hdvd (ZMod (B.q i))) (B'.cofactorNat_mul_invZMod j)
    simpa only [c, map_mul, map_natCast, map_one] using hmul
  linear_combination ZMod.castHom hdvd (ZMod (B.q i)) (B'.invZMod j) * h1 -
    (((π.blockSubBasis B j).cofactorNat l : ZMod (B.q i)) * B.invZMod i) * h2

private abbrev blockDigitInt {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (a : Negacyclic (ZMod B.Q) d) (j : Fin dnum) : Negacyclic ℤ d :=
  rnsDigitDecomp (π.toBlockBasis B)
    (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j

private theorem blockDigitInt_mem_Ioc {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (a : Negacyclic (ZMod B.Q) d) (j : Fin dnum) (r : Fin d) :
    -(π.blockMod B j : ℤ) < 2 * (blockDigitInt π B a j).coeffs r ∧
      2 * (blockDigitInt π B a j).coeffs r ≤ (π.blockMod B j : ℤ) := by
  have : NeZero ((π.toBlockBasis B).q j) := ⟨(π.toBlockBasis B).q_ne_zero j⟩
  have h := ZMod.valMinAbs_mem_Ioc
    (rnsRingEquiv (π.toBlockBasis B)
      (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q) (a.coeffs r)) j *
      (π.toBlockBasis B).invZMod j)
  have h1 : -((π.toBlockBasis B).q j : ℤ) <
      2 * (blockDigitInt π B a j).coeffs r ∧
      2 * (blockDigitInt π B a j).coeffs r ≤ ((π.toBlockBasis B).q j : ℤ) := by
    have heq : (blockDigitInt π B a j).coeffs r =
        (rnsRingEquiv (π.toBlockBasis B)
          (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q) (a.coeffs r)) j *
          (π.toBlockBasis B).invZMod j).valMinAbs := rfl
    rw [heq]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact h1

/-- Limb-local extraction of the residues of centered digit block `j` in its sub-basis
`π.blockSubBasis B j` directly from the `k` RNS limbs of `a`, multiplying each limb `i` in block
`j` by `B_j.cofactorNat l * B.invZMod i` with zero CRT reconstruction. -/
@[expose] def rnsBlockDigitLimb {k dnum d : ℕ} (π : RNSBlockPartition k dnum) (B : RNSBasis k)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin dnum) :
    ∀ l : Fin (π.blockList j).length, Negacyclic (ZMod ((π.blockSubBasis B j).q l)) d :=
  fun l =>
    let i := (π.blockList j)[l]
    let scale := ((π.blockSubBasis B j).cofactorNat l : ZMod (B.q i)) * B.invZMod i
    materializePoly (Negacyclic.ofCoeffs fun r => (limbs i).coeffs r * scale)

/-- `rnsBlockDigitLimb` agrees identically with reducing the `j`-th centered block digit of
`rnsDigitDecomp (π.toBlockBasis B)` onto the sub-basis `π.blockSubBasis B j`. -/
theorem rnsBlockDigitLimb_eq_rnsPolyEquiv {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (a : Negacyclic (ZMod B.Q) d) (j : Fin dnum) :
    rnsBlockDigitLimb π B (rnsPolyEquiv B d a) j =
      rnsPolyEquiv (π.blockSubBasis B j) d
        (castPoly (rnsDigitDecomp (π.toBlockBasis B)
          (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j)) := by
  funext l
  ext r
  let i := (π.blockList j)[l]
  let B' := π.toBlockBasis B
  have hQ : B'.Q = B.Q := π.toBlockBasis_Q B
  have hdvd : B.q i ∣ B'.q j := by
    have hsub : B.q i ∣ (π.blockSubBasis B j).Q := (π.blockSubBasis B j).q_dvd_Q l
    change B.q i ∣ π.blockMod B j
    rwa [← π.blockSubBasis_Q B j]
  simp only [rnsBlockDigitLimb, materializePoly_eq, Negacyclic.coeffs_ofCoeffs, rnsPolyEquiv_coeffs,
    castPoly, coeffs_mapPoly, Int.coe_castRingHom]
  rw [blockDigit_cast_inv π B j l, rnsRingEquiv_apply, rnsRingEquiv_intCast,
    coeffs_rnsDigitDecomp, rnsCoeffCentered, coeffs_mapPoly]
  have hrhs : ZMod.castHom hdvd (ZMod (B.q i))
      (((rnsRingEquiv B' (ZMod.castHom hQ.dvd (ZMod B'.Q) (a.coeffs r)) j *
        B'.invZMod j).valMinAbs : ℤ) : ZMod (B'.q j)) =
      ((rnsRingEquiv B' (ZMod.castHom hQ.dvd (ZMod B'.Q) (a.coeffs r)) j *
        B'.invZMod j).valMinAbs : ZMod (B.q i)) :=
    map_intCast (ZMod.castHom hdvd (ZMod (B.q i))) _
  refine (Eq.trans ?_ hrhs)
  rw [ZMod.coe_valMinAbs, map_mul, rnsRingEquiv_apply, ← RingHom.comp_apply,
    ZMod.castHom_comp hdvd (B'.q_dvd_Q j), ← RingHom.comp_apply,
    ZMod.castHom_comp (hdvd.trans (B'.q_dvd_Q j)) hQ.dvd]

/-- `bgvRNSModDownPoly` bridge from `(B, B_aux)` RNS limbs down to `B` limbs, reconstructing only
over the auxiliary basis `B_aux` (never over `B.Q * B_aux.Q`). -/
@[expose] def rnsModDownFromAux {k k_aux d : ℕ} (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (p_B : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (p_aux : ∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d) :
    ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d :=
  let p_aux_big := materializePoly ((rnsPolyEquiv B_aux d).symm p_aux)
  fun i => materializePoly (bgvRNSModDownPoly B t B_aux.Q p_B p_aux_big i)

/-- Exact agreement between `rnsModDownFromAux` and `modDownPoly t B_aux.Q B.Q` whenever
`Nat.Coprime B.Q B_aux.Q` and `Nat.Coprime t B_aux.Q`. -/
theorem rnsModDownFromAux_eq_modDownPoly {k k_aux d : ℕ} (B : RNSBasis k) (B_aux : RNSBasis k_aux)
    (t : ℕ) (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (p : Negacyclic (ZMod (B.Q * B_aux.Q)) d) :
    rnsModDownFromAux B B_aux t
      (rnsPolyEquiv B d (mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q)) p))
      (rnsPolyEquiv B_aux d
        (mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q)) p)) =
      rnsPolyEquiv B d (modDownPoly t B_aux.Q B.Q p) := by
  have hcast (q : ℕ) (hd : q ∣ B.Q * B_aux.Q) :
      mapPoly (ZMod.castHom hd (ZMod q)) p = castPoly (q := q) (centerLiftPoly p) := by
    ext r
    simp only [coeffs_mapPoly, castPoly, Int.coe_castRingHom]
    rw [← map_intCast (ZMod.castHom hd (ZMod q))]
    exact congrArg (ZMod.castHom hd (ZMod q)) (ZMod.coe_valMinAbs (p.coeffs r)).symm
  have hB :
      rnsPolyEquiv B d (mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q)) p) =
        fun i => castPoly (q := B.q i) (centerLiftPoly p) := by
    funext i
    rw [← hcast (B.q i) ((B.q_dvd_Q i).trans (dvd_mul_right B.Q B_aux.Q))]
    ext r
    simp only [rnsPolyEquiv_coeffs, rnsRingEquiv_apply, coeffs_mapPoly, ← RingHom.comp_apply,
      ZMod.castHom_comp (B.q_dvd_Q i) _]
  rw [rnsPolyEquiv_modDownPoly B t B_aux.Q hcop_BP hcop_tP p]
  simp only [rnsModDownFromAux, materializePoly_eq, RingEquiv.symm_apply_apply]
  rw [hB, hcast B_aux.Q (dvd_mul_left B_aux.Q B.Q)]

/-! ### 2. Exact Shenoy–Kumaresan Pure-RNS `ModUp` and Key-Switching -/

/-- Exact Shenoy–Kumaresan pure-RNS `ModUp` of block digit `j` onto limbs over `B` and `B_aux`,
shifting by `(π.blockMod B j - 1) / 2` into `[0, π.blockMod B j)` so unsigned
`behzExactBconvSKPoly` applies uniformly to both even and odd block moduli. `u_sk` is a
caller-supplied residue of each centered digit `u_j` modulo `m_sk` (not derived from `limbs`). -/
@[expose] def rnsBlockModUpExact {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk : ℕ)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) (j : Fin dnum) :
    (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) ×
      (∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d) :=
  let B_j := π.blockSubBasis B j
  let sh : ℕ := (π.blockMod B j - 1) / 2
  let shP : Negacyclic ℤ d := materializePoly (Negacyclic.ofCoeffs fun _ => (sh : ℤ))
  let u_limbs := rnsBlockDigitLimb π B limbs j
  let extAt (p : ℕ) : Negacyclic (ZMod p) d :=
    materializePoly (behzExactBconvSKPoly B_j m_sk
      (fun l => materializePoly (u_limbs l + castPoly shP))
      (materializePoly (u_sk j + castPoly shP)) p - castPoly shP)
  (fun i => extAt (B.q i), fun r => extAt (B_aux.q r))

/-- Exactness of `rnsBlockModUpExact`: under `Nat.Coprime (π.blockMod B j) m_sk`,
`(π.blockList j).length ≤ m_sk`, and matching redundant residue `u_sk j = castPoly u_j`, the
extended limbs over `B` and `B_aux` match `castPoly u_j` identically. -/
theorem rnsBlockModUpExact_eq {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk : ℕ)
    (a : Negacyclic (ZMod B.Q) d) (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) (j : Fin dnum)
    (hcop_sk : Nat.Coprime (π.blockMod B j) m_sk) (hms : (π.blockList j).length ≤ m_sk)
    (hsk : u_sk j = castPoly (rnsDigitDecomp (π.toBlockBasis B)
      (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j)) :
    rnsBlockModUpExact π B B_aux m_sk (rnsPolyEquiv B d a) u_sk j =
      (rnsPolyEquiv B d (castPoly (rnsDigitDecomp (π.toBlockBasis B)
          (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j)),
        rnsPolyEquiv B_aux d (castPoly (rnsDigitDecomp (π.toBlockBasis B)
          (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j))) := by
  let B_j := π.blockSubBasis B j
  let sh : ℕ := (π.blockMod B j - 1) / 2
  let shP : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (sh : ℤ)
  let u_j := blockDigitInt π B a j
  let f : Negacyclic ℤ d := u_j + shP
  have hQ_j : B_j.Q = π.blockMod B j := π.blockSubBasis_Q B j
  have hQ_gt : 1 < π.blockMod B j := π.one_lt_blockMod B j
  have hsh_lo : (π.blockMod B j : ℤ) ≤ 2 * (sh : ℤ) + 2 := by
    have : π.blockMod B j ≤ 2 * sh + 2 := by
      dsimp only [sh]
      omega
    exact_mod_cast this
  have hsh_hi : 2 * (sh : ℤ) + 1 ≤ (π.blockMod B j : ℤ) := by
    have : 2 * sh + 1 ≤ π.blockMod B j := by
      dsimp only [sh]
      omega
    exact_mod_cast this
  have hsh : shP.coeffs = fun _ => (sh : ℤ) := rfl
  have h0 (r : Fin d) : 0 ≤ f.coeffs r := by
    have hmem := blockDigitInt_mem_Ioc π B a j r
    simp only [f, u_j, Negacyclic.coeffs_add, Pi.add_apply, hsh]
    omega
  have hlt (r : Fin d) : f.coeffs r < (B_j.Q : ℤ) := by
    have hmem := blockDigitInt_mem_Ioc π B a j r
    rw [hQ_j]
    simp only [f, u_j, Negacyclic.coeffs_add, Pi.add_apply, hsh]
    omega
  have hext (p : ℕ) :
      behzExactBconvSKPoly B_j m_sk
        (fun l => rnsBlockDigitLimb π B (rnsPolyEquiv B d a) j l + castPoly shP)
        (u_sk j + castPoly shP) p - castPoly shP = castPoly (q := p) u_j := by
    have hl : (fun l => rnsBlockDigitLimb π B (rnsPolyEquiv B d a) j l + castPoly shP) =
        fun l => castPoly (q := B_j.q l) f := by
      funext l
      rw [rnsBlockDigitLimb_eq_rnsPolyEquiv, rnsPolyEquiv_castPoly, ← map_add]
    rw [hl, hsk, ← map_add,
      behz_exactBconvSKPoly_eq B_j m_sk (hQ_j ▸ hcop_sk) hms f h0 hlt p]
    simp only [f, map_add, add_sub_cancel_right]
  refine Prod.ext (funext fun i => ?_) (funext fun r => ?_)
  · simpa only [rnsBlockModUpExact, materializePoly_eq, rnsPolyEquiv_castPoly] using hext (B.q i)
  · simpa only [rnsBlockModUpExact, materializePoly_eq, rnsPolyEquiv_castPoly] using
      hext (B_aux.q r)

/-- Shared `dnum`-entry hybrid key-switching driver parameterized by a digit base-extension map
`ext`: when `Nat.Coprime t B.Q`, accumulates `-∑ j, ext j * ksk_j` limbwise in `B` and `B_aux`,
lowers via `rnsModDownFromAux` (which CRT-reconstructs mod `B_aux.Q`), and adds `ct_B.body`; fails
closed to `0` otherwise. -/
@[expose] def rnsBlockHybridModUpKeySwitchWith {k k_aux dnum d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (ext : Fin dnum → (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) ×
      (∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d))
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  if Nat.Coprime t B.Q then
    let m_B := rnsModDownFromAux B B_aux t
      (fun i => materializePoly (-∑ j : Fin dnum, (ext j).1 i * (ksk_B j i).mask))
      (fun r => materializePoly (-∑ j : Fin dnum, (ext j).2 r * (ksk_aux j r).mask))
    let b_B := rnsModDownFromAux B B_aux t
      (fun i => materializePoly (-∑ j : Fin dnum, (ext j).1 i * (ksk_B j i).body))
      (fun r => materializePoly (-∑ j : Fin dnum, (ext j).2 r * (ksk_aux j r).body))
    fun i => materializeCiphertext ⟨m_B i, (ct_B i).body + b_B i⟩
  else fun _ => 0

/-- Exact limbwise equality between `rnsBlockHybridModUpKeySwitchWith` and
`hybridKeySwitchWith t B_aux.Q u ksk ct` whenever `Nat.Coprime B.Q B_aux.Q`,
`Nat.Coprime t B_aux.Q`, `Nat.Coprime t B.Q`, and `ext j` represents `castPoly (u j)` over `B`
and `B_aux`. -/
theorem rnsBlockHybridModUpKeySwitchWith_eq {k k_aux dnum d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q)
    (u : Fin dnum → Negacyclic ℤ d)
    (ext : Fin dnum → (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) ×
      (∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d))
    (hext : ∀ j, ext j = (rnsPolyEquiv B d (castPoly (u j)), rnsPolyEquiv B_aux d (castPoly (u j))))
    (ksk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (ct : Ciphertext d B.Q) :
    rnsBlockHybridModUpKeySwitchWith B B_aux t ext
      (fun j i =>
        let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
        ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i, rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
      (fun j r =>
        let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
        ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
          rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
      (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) =
      fun i => ⟨rnsPolyEquiv B d (hybridKeySwitchWith t B_aux.Q u ksk ct).mask i,
        rnsPolyEquiv B d (hybridKeySwitchWith t B_aux.Q u ksk ct).body i⟩ := by
  let acc := keySwitchWith ksk u 0
  have hcomp (sel : Ciphertext d (B.Q * B_aux.Q) → Negacyclic (ZMod (B.Q * B_aux.Q)) d)
      (hsel : sel acc = -∑ j : Fin dnum, castPoly (u j) * sel (ksk.entries j)) :
      rnsModDownFromAux B B_aux t
        (fun i => -∑ j : Fin dnum, (ext j).1 i *
          rnsPolyEquiv B d (mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
            (sel (ksk.entries j))) i)
        (fun r => -∑ j : Fin dnum, (ext j).2 r *
          rnsPolyEquiv B_aux d (mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
            (sel (ksk.entries j))) r) =
      rnsPolyEquiv B d (modDownPoly t B_aux.Q B.Q (sel acc)) := by
    have hmap {m : ℕ} (B' : RNSBasis m) (hd : B'.Q ∣ B.Q * B_aux.Q) :
        (fun i => -∑ j : Fin dnum, rnsPolyEquiv B' d (castPoly (u j)) i *
          rnsPolyEquiv B' d (mapPoly (ZMod.castHom hd (ZMod B'.Q)) (sel (ksk.entries j))) i) =
        rnsPolyEquiv B' d (mapPoly (ZMod.castHom hd (ZMod B'.Q)) (sel acc)) := by
      funext i
      rw [hsel]
      simp only [map_neg, map_sum, Pi.neg_apply, Finset.sum_apply]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, rnsPolyEquiv_castPoly]
      congr 1
      ext r
      simp [castPoly]
    have h1 : (fun i => -∑ j, (ext j).1 i *
        rnsPolyEquiv B d (mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
          (sel (ksk.entries j))) i) =
      rnsPolyEquiv B d (mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q)) (sel acc)) :=
      by simpa only [hext] using hmap B (dvd_mul_right B.Q B_aux.Q)
    have h2 : (fun r => -∑ j, (ext j).2 r *
        rnsPolyEquiv B_aux d (mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
          (sel (ksk.entries j))) r) =
      rnsPolyEquiv B_aux d (mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
        (sel acc)) :=
      by simpa only [hext] using hmap B_aux (dvd_mul_left B_aux.Q B.Q)
    rw [h1, h2]
    exact rnsModDownFromAux_eq_modDownPoly B B_aux t hcop_BP hcop_tP (sel acc)
  have hm := hcomp Ciphertext.mask (by simp [acc, keySwitchWith])
  have hb := hcomp Ciphertext.body (by simp [acc, keySwitchWith])
  funext i
  dsimp only [rnsBlockHybridModUpKeySwitchWith, hybridKeySwitchWith]
  simp only [ite_eq_left hcop_tQ, materializePoly_eq, materializeCiphertext_eq]
  refine Ciphertext.ext (congrFun hm i) ?_
  rw [congrFun hb i]
  exact (congrFun (map_add (rnsPolyEquiv B d) ct.body
    (modDownPoly t B_aux.Q B.Q acc.body)) i).symm

/-- Exact `dnum`-entry hybrid key-switching using pure-RNS `rnsBlockModUpExact` and limbwise
accumulation lowered via `rnsModDownFromAux` (reconstructing mod `B_aux.Q`). `u_sk` is a
caller-supplied residue of each centered digit `u_j` modulo `m_sk` (not derived from `ct_B`). -/
@[expose] def rnsBlockHybridModUpExactKeySwitch {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk t : ℕ)
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i))
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  rnsBlockHybridModUpKeySwitchWith B B_aux t
    (rnsBlockModUpExact π B B_aux m_sk (fun i => (ct_B i).mask) u_sk) ksk_B ksk_aux ct_B

/-- Exact limbwise equality between `rnsBlockHybridModUpExactKeySwitch` and
`rnsBlockHybridKeySwitch` (`P = B_aux.Q`), given caller-supplied redundant digit residues `u_sk`
matching each centered digit modulo `m_sk`. -/
theorem rnsBlockHybridModUpExactKeySwitch_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk t : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_sk : ∀ j : Fin dnum, Nat.Coprime (π.blockMod B j) m_sk)
    (hms : ∀ j : Fin dnum, (π.blockList j).length ≤ m_sk)
    (ksk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (ct : Ciphertext d B.Q)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d)
    (hsk : ∀ j : Fin dnum, u_sk j = castPoly (rnsDigitDecomp (π.toBlockBasis B)
      (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) ct.mask) j)) :
    rnsBlockHybridModUpExactKeySwitch π B B_aux m_sk t
      (fun j i =>
        let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
        ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i, rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
      (fun j r =>
        let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
        ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
          rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
      (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) u_sk =
      fun i => ⟨rnsPolyEquiv B d (rnsBlockHybridKeySwitch π B t B_aux.Q ksk ct).mask i,
        rnsPolyEquiv B d (rnsBlockHybridKeySwitch π B t B_aux.Q ksk ct).body i⟩ := by
  by_cases hcop_tQ : Nat.Coprime t B.Q
  · rw [rnsBlockHybridKeySwitch_eq_castHom π B t B_aux.Q hcop_tQ]
    exact rnsBlockHybridModUpKeySwitchWith_eq B B_aux t hcop_BP hcop_tP hcop_tQ
      (blockDigitInt π B ct.mask) _
      (fun j => rnsBlockModUpExact_eq π B B_aux m_sk ct.mask u_sk j (hcop_sk j) (hms j) (hsk j))
      ksk ct
  · funext i
    simp [rnsBlockHybridModUpExactKeySwitch, rnsBlockHybridModUpKeySwitchWith,
      rnsBlockHybridKeySwitch, ite_eq_right hcop_tQ]
    rfl

private theorem rnsPolyEquiv_sub_smul_cast {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (p : Negacyclic (ZMod B.Q) d) (q_err : Negacyclic ℤ d) (i : Fin k) :
    rnsPolyEquiv B d (p - (t : ZMod B.Q) • castPoly q_err) i =
      rnsPolyEquiv B d p i - (t : ZMod (B.q i)) • castPoly q_err := by
  ext r
  simp only [rnsPolyEquiv_coeffs, rnsRingEquiv_apply, Negacyclic.coeffs_sub,
    Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, map_sub, map_mul, map_natCast, map_intCast]

/-- Phase identity and `rnsHybridKSNoiseBound (π.toBlockBasis B)` bound for
`rnsBlockHybridModUpExactKeySwitch`, given `Nat.Coprime t B.Q` and caller-supplied redundant digit
residues `u_sk` matching each centered digit modulo `m_sk` (`t = 1` specializes to unscaled
BFV/CKKS via `Nat.coprime_one_left B_aux.Q` and `Nat.coprime_one_left B.Q`). -/
theorem phase_rnsBlockHybridModUpExactKeySwitch_noise_le {k k_aux dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk t : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q)
    (hcop_sk : ∀ j : Fin dnum, Nat.Coprime (π.blockMod B j) m_sk)
    (hms : ∀ j : Fin dnum, (π.blockList j).length ≤ m_sk)
    (ksk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (ct : Ciphertext d B.Q)
    (s₁ s₂ : Negacyclic ℤ d) (e_ksk : Fin dnum → Negacyclic ℤ d)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d)
    (hsk : ∀ j : Fin dnum, u_sk j = castPoly (rnsDigitDecomp (π.toBlockBasis B)
      (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) ct.mask) j))
    (hksk : IsRNSBlockHybridKSK π B t B_aux.Q s₁ s₂ ksk e_ksk)
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (∀ i : Fin k,
        (rnsBlockHybridModUpExactKeySwitch π B B_aux m_sk t
          (fun j i =>
            let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
            ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i,
              rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
          (fun j r =>
            let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
            ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
              rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
          (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) u_sk i).phase
            (castPoly s₂) =
          rnsPolyEquiv B d (ct.phase (castPoly s₁)) i - (t : ZMod (B.q i)) • castPoly q_err) ∧
      ∀ r : Fin d, |q_err.coeffs r| ≤
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d B_aux.Q B_ksk
          (∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridKeySwitch_noise_le π B t B_aux.Q B_aux.Q_pos
    hcop_tP hcop_tQ ksk ct s₁ s₂ e_ksk hksk he_bd
  refine ⟨q_err, fun i => ?_, hbd⟩
  have heq := congrFun (rnsBlockHybridModUpExactKeySwitch_eq π B B_aux m_sk t hcop_BP hcop_tP
    hcop_sk hms ksk ct u_sk hsk) i
  rw [heq, ← rnsPolyEquiv_castPoly B s₂ i, ← rnsPolyEquiv_phase, hph,
    rnsPolyEquiv_sub_smul_cast]

/-! ### 3. Fast Centered Pure-RNS `ModUp` and `α`-Overflow Phase Bound -/

/-- Fast centered pure-RNS `ModUp` of block digit `j` onto limbs over `B` and `B_aux`, invoking
`fastBconvCentered` directly on `rnsBlockDigitLimb` with no redundant `m_sk` modulus. -/
@[expose] def rnsBlockModUpFast {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin dnum) :
    (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) ×
      (∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d) :=
  let u_limbs := rnsBlockDigitLimb π B limbs j
  let B_j := π.blockSubBasis B j
  (fun i => materializePoly (Negacyclic.ofCoeffs fun r =>
      fastBconvCentered B_j (fun l => (u_limbs l).coeffs r) (B.q i)),
    fun s => materializePoly (Negacyclic.ofCoeffs fun r =>
      fastBconvCentered B_j (fun l => (u_limbs l).coeffs r) (B_aux.q s)))

/-- Exact `fastBconvCentered` overflow characterization for `rnsBlockModUpFast`: there exists an
integer overflow polynomial `α_j` with `2 * |α_j.coeffs r| ≤ (π.blockList j).length` (equivalently
`|α_j.coeffs r| ≤ (π.blockList j).length / 2`) such that `rnsBlockModUpFast` computes
`castPoly (u_j + π.blockMod B j • α_j)` on every limb of `B` and `B_aux`. -/
theorem rnsBlockModUpFast_overflow {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (a : Negacyclic (ZMod B.Q) d) (j : Fin dnum) :
    let u_j := rnsDigitDecomp (π.toBlockBasis B)
      (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j
    ∃ α_j : Negacyclic ℤ d,
      (∀ r : Fin d, 2 * |α_j.coeffs r| ≤ ((π.blockList j).length : ℤ) ∧
        |α_j.coeffs r| ≤ ((π.blockList j).length / 2 : ℕ)) ∧
      rnsBlockModUpFast π B B_aux (rnsPolyEquiv B d a) j =
        (rnsPolyEquiv B d (castPoly (u_j + (π.blockMod B j : ℤ) • α_j)),
          rnsPolyEquiv B_aux d (castPoly (u_j + (π.blockMod B j : ℤ) • α_j))) := by
  intro u_j
  let B_j := π.blockSubBasis B j
  have hQ_j : B_j.Q = π.blockMod B j := π.blockSubBasis_Q B j
  have hcoeff (r : Fin d) : ∃ α : ℤ,
      2 * |α| ≤ ((π.blockList j).length : ℤ) ∧ |α| ≤ ((π.blockList j).length / 2 : ℕ) ∧
      ∀ p : ℕ, fastBconvCentered B_j
          (fun l => (rnsBlockDigitLimb π B (rnsPolyEquiv B d a) j l).coeffs r) p =
        ((u_j.coeffs r + (π.blockMod B j : ℤ) * α : ℤ) : ZMod p) := by
    let x : ZMod B_j.Q := (u_j.coeffs r : ZMod B_j.Q)
    have hxvma : x.valMinAbs = u_j.coeffs r := by
      have : NeZero B_j.Q := ⟨B_j.Q_ne_zero⟩
      have hmem : -(B_j.Q : ℤ) < 2 * u_j.coeffs r ∧ 2 * u_j.coeffs r ≤ (B_j.Q : ℤ) := by
        rw [hQ_j]
        exact blockDigitInt_mem_Ioc π B a j r
      refine (ZMod.valMinAbs_spec x (u_j.coeffs r)).mpr ⟨rfl, ?_⟩
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    obtain ⟨α, hα, h2, hdiv⟩ := fastBconv_overflow_centered B_j x
    refine ⟨α, h2, hdiv, fun p => ?_⟩
    have hres : (fun l => (rnsBlockDigitLimb π B (rnsPolyEquiv B d a) j l).coeffs r) =
        rnsRingEquiv B_j x := by
      funext l
      rw [rnsBlockDigitLimb_eq_rnsPolyEquiv, rnsPolyEquiv_coeffs, castPoly, coeffs_mapPoly,
        Int.coe_castRingHom]
    rw [hres, fastBconvCentered, show (∑ l : Fin (π.blockList j).length,
          (rnsCoeffCentered B_j (rnsRingEquiv B_j x) l : ZMod p) * (B_j.cofactorNat l : ZMod p)) =
        ((∑ l : Fin (π.blockList j).length,
          rnsCoeffCentered B_j (rnsRingEquiv B_j x) l * B_j.cofactor l : ℤ) : ZMod p) by
      simp [RNSBasis.cofactor_eq_natCast], hα, hxvma, hQ_j]
    push_cast
    ring
  choose α hα_2 hα_div hα_eq using hcoeff
  refine ⟨Negacyclic.ofCoeffs α, fun r => ⟨hα_2 r, hα_div r⟩,
    Prod.ext (funext fun i => Negacyclic.ext (funext fun r => ?_))
      (funext fun s => Negacyclic.ext (funext fun r => ?_))⟩
  · simpa only [rnsBlockModUpFast, materializePoly_eq, Negacyclic.coeffs_ofCoeffs,
      rnsPolyEquiv_castPoly, castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hα_eq r (B.q i)
  · simpa only [rnsBlockModUpFast, materializePoly_eq, Negacyclic.coeffs_ofCoeffs,
      rnsPolyEquiv_castPoly, castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hα_eq r (B_aux.q s)

/-- On every limb `i` belonging to block `j` (`π.assign i = j`), `rnsBlockModUpFast` has zero
observable overflow and equals the exact digit residue `castPoly u_j`. -/
theorem rnsBlockModUpFast_eq_digit_of_assign {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (a : Negacyclic (ZMod B.Q) d) (j : Fin dnum)
    (i : Fin k) (hi : π.assign i = j) :
    (rnsBlockModUpFast π B B_aux (rnsPolyEquiv B d a) j).1 i =
      rnsPolyEquiv B d (castPoly (rnsDigitDecomp (π.toBlockBasis B)
        (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod (π.toBlockBasis B).Q)) a) j)) i := by
  obtain ⟨α_j, -, hfast⟩ := rnsBlockModUpFast_overflow π B B_aux a j
  rw [congrFun (congrArg Prod.fst hfast) i]
  have hdvd : B.q i ∣ π.blockMod B j :=
    dvd_prod_of_mem B.q (mem_filter.mpr ⟨mem_univ i, hi⟩)
  obtain ⟨c, hc⟩ := hdvd
  simp only [rnsPolyEquiv_castPoly]
  rw [map_add, show (π.blockMod B j : ℤ) • α_j = (B.q i : ℤ) • ((c : ℤ) • α_j) by
    rw [hc, Nat.cast_mul, mul_smul], castPoly_smul_self, add_zero]

/-- Worst-case per-coefficient `ℓ_∞` noise bound on `q_err` for
`rnsBlockHybridModUpFastKeySwitch`, adding the `fastBconvCentered` overflow bound
`((π.blockList j).length / 2) * π.blockMod B j` to each block digit bound `π.blockMod B j / 2`. -/
@[expose] def rnsBlockFastModUpKSNoiseBound {k dnum : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (d P B_ksk sNorm : ℕ) : ℕ :=
  (d * (∑ j : Fin dnum, (π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j)) *
      B_ksk + (P / 2) * (1 + sNorm)) / P

private theorem blockList_length_fine {k : ℕ} (j : Fin k) :
    ((RNSBlockPartition.fine k).blockList j).length = 1 := by
  have hnd : ((RNSBlockPartition.fine k).blockList j).Nodup :=
    (List.nodup_finRange k).filter _
  have hto : ((RNSBlockPartition.fine k).blockList j).toFinset = {j} := by
    ext i
    simp [RNSBlockPartition.blockList, RNSBlockPartition.fine, eq_comm]
  rw [← List.toFinset_card_of_nodup hnd, hto, card_singleton]

/-- At `π = RNSBlockPartition.fine k` (every block has length `1`, so `ℓ_j / 2 = 0`),
`rnsBlockFastModUpKSNoiseBound` collapses identically to `rnsHybridKSNoiseBound B`. -/
@[simp] theorem rnsBlockFastModUpKSNoiseBound_fine {k : ℕ} (B : RNSBasis k)
    (d P B_ksk sNorm : ℕ) :
    rnsBlockFastModUpKSNoiseBound (RNSBlockPartition.fine k) B d P B_ksk sNorm =
      rnsHybridKSNoiseBound B d P B_ksk sNorm := by
  simp only [rnsBlockFastModUpKSNoiseBound, rnsHybridKSNoiseBound, blockList_length_fine,
    RNSBlockPartition.blockMod_fine]
  norm_num

/-- Fast centered `dnum`-entry hybrid key-switching using pure-RNS `rnsBlockModUpFast` (no `m_sk`
modulus, no redundant digit residue `u_sk`) and limbwise accumulation lowered via
`rnsModDownFromAux` (reconstructing mod `B_aux.Q`). -/
@[expose] def rnsBlockHybridModUpFastKeySwitch {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  rnsBlockHybridModUpKeySwitchWith B B_aux t
    (rnsBlockModUpFast π B B_aux (fun i => (ct_B i).mask)) ksk_B ksk_aux ct_B

/-- At `π = RNSBlockPartition.fine k`, `rnsBlockHybridModUpFastKeySwitch` has zero `fastBconv`
overflow and equals `rnsHybridKeySwitch B t B_aux.Q` identically on every limb of `B` (both fail
closed to `0` when `¬ Nat.Coprime t B.Q`). -/
theorem rnsBlockHybridModUpFastKeySwitch_fine {k k_aux d : ℕ} (B : RNSBasis k)
    (B_aux : RNSBasis k_aux) (t : ℕ) (hcop_BP : Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : Nat.Coprime t B_aux.Q)
    (ksk : KeySwitchKey d (B.Q * B_aux.Q) k) (ct : Ciphertext d B.Q) :
    rnsBlockHybridModUpFastKeySwitch (RNSBlockPartition.fine k) B B_aux t
      (fun j i =>
        let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
        ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i, rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
      (fun j r =>
        let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
        ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
          rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
      (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) =
      fun i => ⟨rnsPolyEquiv B d (rnsHybridKeySwitch B t B_aux.Q ksk ct).mask i,
        rnsPolyEquiv B d (rnsHybridKeySwitch B t B_aux.Q ksk ct).body i⟩ := by
  by_cases hcop_tQ : Nat.Coprime t B.Q
  · rw [← rnsBlockHybridKeySwitch_fine B t B_aux.Q ksk ct,
      rnsBlockHybridKeySwitch_eq_castHom _ B t B_aux.Q hcop_tQ]
    refine rnsBlockHybridModUpKeySwitchWith_eq B B_aux t hcop_BP hcop_tP hcop_tQ
      (blockDigitInt (RNSBlockPartition.fine k) B ct.mask) _ (fun j => ?_) ksk ct
    obtain ⟨α_j, hα, hfast⟩ := rnsBlockModUpFast_overflow (RNSBlockPartition.fine k) B B_aux
      ct.mask j
    have h0 : α_j = 0 := Negacyclic.ext (funext fun r =>
      abs_nonpos_iff.mp (by
        simpa only [blockList_length_fine, show (1 : ℕ) / 2 = 0 from rfl, Nat.cast_zero] using
          (hα r).2))
    simpa only [h0, smul_zero, add_zero] using hfast
  · funext i
    simp [rnsBlockHybridModUpFastKeySwitch, rnsBlockHybridModUpKeySwitchWith, rnsHybridKeySwitch,
      ite_eq_right hcop_tQ]
    rfl

private theorem rnsBlockModUpFast_recompose {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (ct_mask : Negacyclic (ZMod B.Q) d)
    (α : Fin dnum → Negacyclic ℤ d) :
    (∑ j : Fin dnum, ((π.toBlockBasis B).cofactorNat j : ZMod B.Q) •
      castPoly (blockDigitInt π B ct_mask j + (π.blockMod B j : ℤ) • α j)) = ct_mask := by
  let B' := π.toBlockBasis B
  have hQ : B'.Q = B.Q := π.toBlockBasis_Q B
  have hbase := rnsDigitDecomp_recompose B' (mapPoly (ZMod.castHom hQ.dvd (ZMod B'.Q)) ct_mask)
  have hsum_eq : (∑ j : Fin dnum, (B'.cofactorNat j : ZMod B.Q) •
        castPoly (blockDigitInt π B ct_mask j)) = ct_mask := by
    rw [show (∑ j : Fin dnum, (B'.cofactorNat j : ZMod B.Q) •
          castPoly (blockDigitInt π B ct_mask j)) =
        mapPoly (ZMod.castHom hQ.symm.dvd (ZMod B.Q))
          (∑ j : Fin dnum, (B'.cofactorNat j : ZMod B'.Q) •
            castPoly (blockDigitInt π B ct_mask j)) by
        ext r
        simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
          smul_eq_mul, castPoly, coeffs_mapPoly, Int.coe_castRingHom, map_sum, map_mul,
          map_natCast, map_intCast], hbase]
    ext r
    simp [mapPoly]
  refine (sum_congr rfl fun j _ => ?_).trans hsum_eq
  rw [map_add, smul_add, show (B'.cofactorNat j : ZMod B.Q) •
      castPoly ((π.blockMod B j : ℤ) • α j) = 0 by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod B.Q), smul_smul,
      show (B'.cofactorNat j : ZMod B.Q) * ((π.blockMod B j : ℤ) : ZMod B.Q) = (B.Q : ZMod B.Q) by
      rw [Int.cast_natCast, ← Nat.cast_mul, mul_comm]
      exact congrArg (Nat.cast : ℕ → ZMod B.Q) ((B'.q_mul_cofactorNat j).trans hQ),
      ZMod.natCast_self, zero_smul], add_zero]

private theorem rnsBlockModUpFast_dot_le {k dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (ct_mask : Negacyclic (ZMod B.Q) d)
    (α e_ksk : Fin dnum → Negacyclic ℤ d)
    (hα : ∀ j r, |(α j).coeffs r| ≤ ((π.blockList j).length / 2 : ℕ))
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) (r : Fin d) :
    |((fun j => blockDigitInt π B ct_mask j + (π.blockMod B j : ℤ) • α j) ⬝ᵥ e_ksk).coeffs r| ≤
      (d * (∑ j : Fin dnum,
        (π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j)) * B_ksk : ℕ) := by
  rw [dotProduct, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have huj (l : Fin d) :
      |(blockDigitInt π B ct_mask j + (π.blockMod B j : ℤ) • α j).coeffs l| ≤
        ((π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j : ℕ) : ℤ) := by
    have h1 : |(blockDigitInt π B ct_mask j).coeffs l| ≤ (π.blockMod B j / 2 : ℕ) :=
      abs_rnsDigitDecomp_le (π.toBlockBasis B) _ j l
    have hmul : |(π.blockMod B j : ℤ) * (α j).coeffs l| ≤
        ((π.blockList j).length / 2 * π.blockMod B j : ℕ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hα j l) (Int.natCast_nonneg _)
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, Nat.cast_add]
    linarith [abs_add_le ((blockDigitInt π B ct_mask j).coeffs l)
      ((π.blockMod B j : ℤ) * (α j).coeffs l)]
  have h := abs_negacyclicMul_le huj (he_bd j) r
  rw [← Negacyclic.coeffs_mul] at h
  linarith

/-- Exact limbwise phase identity and `rnsBlockFastModUpKSNoiseBound` noise bound for
`rnsBlockHybridModUpFastKeySwitch` under `Nat.Coprime t B.Q`: the
`α_j * Q_j * (B.Q / Q_j) * B_aux.Q • s₁` overflow term vanishes identically modulo
`B.Q * B_aux.Q`, leaving only the `α_j * Q_j * e_ksk j` error term (`t = 1` specializes to unscaled
BFV/CKKS via `Nat.coprime_one_left B_aux.Q` and `Nat.coprime_one_left B.Q`). -/
theorem phase_rnsBlockHybridModUpFastKeySwitch_noise_le {k k_aux dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q)
    (ksk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (ct : Ciphertext d B.Q)
    (s₁ s₂ : Negacyclic ℤ d) (e_ksk : Fin dnum → Negacyclic ℤ d)
    (hksk : IsRNSBlockHybridKSK π B t B_aux.Q s₁ s₂ ksk e_ksk)
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (∀ i : Fin k,
        (rnsBlockHybridModUpFastKeySwitch π B B_aux t
          (fun j i =>
            let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
            ⟨rnsPolyEquiv B d (p (ksk.entries j).mask) i,
              rnsPolyEquiv B d (p (ksk.entries j).body) i⟩)
          (fun j r =>
            let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
            ⟨rnsPolyEquiv B_aux d (p (ksk.entries j).mask) r,
              rnsPolyEquiv B_aux d (p (ksk.entries j).body) r⟩)
          (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) i).phase
            (castPoly s₂) =
          rnsPolyEquiv B d (ct.phase (castPoly s₁)) i - (t : ZMod (B.q i)) • castPoly q_err) ∧
      ∀ r : Fin d, |q_err.coeffs r| ≤
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk
          (∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ) := by
  let B' := π.toBlockBasis B
  have hQ : B'.Q = B.Q := π.toBlockBasis_Q B
  choose α hα_bd hα_eq using fun j => rnsBlockModUpFast_overflow π B B_aux ct.mask j
  let û : Fin dnum → Negacyclic ℤ d := fun j =>
    blockDigitInt π B ct.mask j + (π.blockMod B j : ℤ) • α j
  have hkey (j : Fin dnum) : (ksk.entries j).phase (castPoly s₂) =
      ((B_aux.Q * B'.cofactorNat j : ℕ) : ZMod (B.Q * B_aux.Q)) • castPoly s₁ +
        (t : ZMod (B.Q * B_aux.Q)) • castPoly (e_ksk j) :=
    hQ.rec (motive := fun q hq => ∀ (k' : KeySwitchKey d (q * B_aux.Q) dnum),
      IsRNSHybridKSK B' t B_aux.Q s₁ s₂ (congrArg (· * B_aux.Q) hq.symm ▸ k') e_ksk →
      (k'.entries j).phase (castPoly s₂) =
        ((B_aux.Q * B'.cofactorNat j : ℕ) : ZMod (q * B_aux.Q)) • castPoly s₁ +
          (t : ZMod (q * B_aux.Q)) • castPoly (e_ksk j))
      (fun _ hk => hk j) ksk hksk
  obtain ⟨q_err, hph, hbd⟩ := phase_hybridKeySwitchWith_of_dot_le
    (B_dot := d * (∑ j : Fin dnum,
      (π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j)) * B_ksk)
    t B_aux.Q B_aux.Q_pos hcop_tP û ksk ct s₁ s₂ B'.cofactorNat e_ksk
    (rnsBlockModUpFast_recompose π B ct.mask α) hkey
    (rnsBlockModUpFast_dot_le π B ct.mask α e_ksk (fun j r => (hα_bd j r).2) he_bd)
  have hfast_eq := rnsBlockHybridModUpKeySwitchWith_eq B B_aux t hcop_BP hcop_tP hcop_tQ û _ hα_eq
    ksk ct
  refine ⟨q_err, fun i => ?_, fun r => ?_⟩
  · dsimp only [rnsBlockHybridModUpFastKeySwitch]
    rw [congrFun hfast_eq i, ← rnsPolyEquiv_castPoly B s₂ i, ← rnsPolyEquiv_phase, hph,
      rnsPolyEquiv_sub_smul_cast]
  · rw [← Int.natCast_natAbs, rnsBlockFastModUpKSNoiseBound]
    refine Int.ofNat_le.mpr ((Nat.le_div_iff_mul_le B_aux.Q_pos).mpr ?_)
    have hr : (((q_err.coeffs r).natAbs * B_aux.Q : ℕ) : ℤ) ≤
        ((d * (∑ j : Fin dnum,
          (π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j)) * B_ksk +
          (B_aux.Q / 2) * (1 + ∑ l : Fin d, (s₂.coeffs l).natAbs) : ℕ) : ℤ) := by
      simpa only [← Int.natCast_natAbs, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_one,
        mul_comm] using hbd r
    exact_mod_cast hr

/-- Fast centered `dnum`-entry hybrid relinearization of a limbwise `QuadCiphertext`, using
pure-RNS `ModUp` and limbwise accumulation lowered via `rnsModDownFromAux` (reconstructing mod
`B_aux.Q`); fails closed to `0` unless `Nat.Coprime t B.Q`. -/
@[expose] def rnsBlockHybridModUpFastRelin {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (rlk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (rlk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (qct_B : ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  if Nat.Coprime t B.Q then
    let sw := rnsBlockHybridModUpFastKeySwitch π B B_aux t rlk_B rlk_aux
      fun i => materializeCiphertext ⟨-(qct_B i).c2, (qct_B i).c0⟩
    fun i => materializeCiphertext (⟨-(qct_B i).c1, 0⟩ + sw i)
  else fun _ => 0

/-- Exact limbwise phase identity and `rnsBlockFastModUpKSNoiseBound` bound for
`rnsBlockHybridModUpFastRelin` under `Nat.Coprime t B.Q`. -/
theorem phase_rnsBlockHybridModUpFastRelin_noise_le {k k_aux dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q)
    (rlk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (qct : QuadCiphertext (ZMod B.Q) d)
    (s : Negacyclic ℤ d) (e_rlk : Fin dnum → Negacyclic ℤ d)
    (hrlk : IsRNSBlockHybridKSK π B t B_aux.Q (s ^ 2) s rlk e_rlk)
    (he_bd : ∀ j i, |(e_rlk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (∀ i : Fin k,
        (rnsBlockHybridModUpFastRelin π B B_aux t
          (fun j i =>
            let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
            ⟨rnsPolyEquiv B d (p (rlk.entries j).mask) i,
              rnsPolyEquiv B d (p (rlk.entries j).body) i⟩)
          (fun j r =>
            let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
            ⟨rnsPolyEquiv B_aux d (p (rlk.entries j).mask) r,
              rnsPolyEquiv B_aux d (p (rlk.entries j).body) r⟩)
          (fun i => ⟨rnsPolyEquiv B d qct.c0 i, rnsPolyEquiv B d qct.c1 i,
            rnsPolyEquiv B d qct.c2 i⟩) i).phase (castPoly s) =
          rnsPolyEquiv B d (qct.phase (castPoly s)) i - (t : ZMod (B.q i)) • castPoly q_err) ∧
      ∀ r : Fin d, |q_err.coeffs r| ≤
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk
          (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux t hcop_BP
    hcop_tP hcop_tQ rlk ⟨-qct.c2, qct.c0⟩ (s ^ 2) s e_rlk hrlk he_bd
  refine ⟨q_err, fun i => ?_, hbd⟩
  have hpi := hph i
  have hneg : (fun l => (⟨-(rnsPolyEquiv B d qct.c2 l),
      rnsPolyEquiv B d qct.c0 l⟩ : Ciphertext d (B.q l))) =
      fun l => ⟨rnsPolyEquiv B d (-qct.c2) l, rnsPolyEquiv B d qct.c0 l⟩ :=
    funext fun l => by simp [map_neg]
  dsimp only [rnsBlockHybridModUpFastRelin]
  simp only [ite_eq_left hcop_tQ, materializeCiphertext_eq]
  rw [Ciphertext.phase_add, hneg, hpi]
  rw [show castPoly (q := B.Q) (s ^ 2) = castPoly s ^ 2 from map_pow _ _ _]
  simp only [Ciphertext.phase, QuadCiphertext.phase, rnsPolyEquiv_apply, map_add, map_sub, map_neg,
    map_mul, map_pow]
  rw [show mapPoly (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) (castPoly s) = castPoly s from
    rnsPolyEquiv_castPoly B s i]
  ring

/-- Fast centered `dnum`-entry hybrid Galois substitution key-switching (`τ_g` followed by switching
`τ_g(s) → s`; an automorphism / rotation when `Nat.Coprime g d`), using pure-RNS `ModUp` and
limbwise accumulation lowered via `rnsModDownFromAux` (reconstructing mod `B_aux.Q`). -/
@[expose] def rnsBlockHybridModUpFastAutomorphKeySwitch {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ) (hg : Odd g)
    (autk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (autk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  rnsBlockHybridModUpFastKeySwitch π B B_aux t autk_B autk_aux
    fun i => materializeCiphertext ((ct_B i).mapAut g hg)

/-- Exact limbwise phase identity and `rnsBlockFastModUpKSNoiseBound` bound for
`rnsBlockHybridModUpFastAutomorphKeySwitch` under `Nat.Coprime t B.Q`. -/
theorem phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le {k k_aux dnum d B_ksk : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ)
    (hcop_BP : Nat.Coprime B.Q B_aux.Q) (hcop_tP : Nat.Coprime t B_aux.Q)
    (hcop_tQ : Nat.Coprime t B.Q) (hg : Odd g)
    (autk : KeySwitchKey d (B.Q * B_aux.Q) dnum) (ct : Ciphertext d B.Q)
    (s : Negacyclic ℤ d) (e_autk : Fin dnum → Negacyclic ℤ d)
    (hautk : IsRNSBlockHybridKSK π B t B_aux.Q (galoisAutomorph g hg s) s autk e_autk)
    (he_bd : ∀ j i, |(e_autk j).coeffs i| ≤ (B_ksk : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (∀ i : Fin k,
        (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux t g hg
          (fun j i =>
            let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
            ⟨rnsPolyEquiv B d (p (autk.entries j).mask) i,
              rnsPolyEquiv B d (p (autk.entries j).body) i⟩)
          (fun j r =>
            let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
            ⟨rnsPolyEquiv B_aux d (p (autk.entries j).mask) r,
              rnsPolyEquiv B_aux d (p (autk.entries j).body) r⟩)
          (fun i => ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩) i).phase
            (castPoly s) =
          galoisAutomorph g hg (rnsPolyEquiv B d (ct.phase (castPoly s)) i) -
            (t : ZMod (B.q i)) • castPoly q_err) ∧
      ∀ r : Fin d, |q_err.coeffs r| ≤
        (rnsBlockFastModUpKSNoiseBound π B d B_aux.Q B_ksk
          (∑ l : Fin d, (s.coeffs l).natAbs) : ℕ) := by
  obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux t hcop_BP
    hcop_tP hcop_tQ autk (ct.mapAut g hg) (galoisAutomorph g hg s) s e_autk hautk he_bd
  refine ⟨q_err, fun i => ?_, hbd⟩
  have hpi := hph i
  have hmap : (fun l => ((⟨rnsPolyEquiv B d ct.mask l, rnsPolyEquiv B d ct.body l⟩ :
      Ciphertext d (B.q l)).mapAut g hg)) =
      fun l => ⟨rnsPolyEquiv B d (ct.mapAut g hg).mask l,
        rnsPolyEquiv B d (ct.mapAut g hg).body l⟩ := by
    funext l
    simp only [Ciphertext.mapAut, rnsPolyEquiv_apply, mapPoly_galoisAutomorph]
  dsimp only [rnsBlockHybridModUpFastAutomorphKeySwitch]
  simp only [materializeCiphertext_eq]
  have hrew := congrArg (fun x => (rnsBlockHybridModUpFastKeySwitch π B B_aux t
    (fun j i =>
      let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
      ⟨rnsPolyEquiv B d (p (autk.entries j).mask) i,
        rnsPolyEquiv B d (p (autk.entries j).body) i⟩)
    (fun j r =>
      let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
      ⟨rnsPolyEquiv B_aux d (p (autk.entries j).mask) r,
        rnsPolyEquiv B_aux d (p (autk.entries j).body) r⟩) x i).phase (castPoly s)) hmap
  rw [hrew, hpi, castPoly, mapPoly_galoisAutomorph, ← castPoly, Ciphertext.phase_mapAut,
    rnsPolyEquiv_apply, mapPoly_galoisAutomorph]
  rfl

/-! ### 4. Concrete Non-Degenerate (`α ≠ 0`) and Boundary Witnesses -/

private def witModUpB : RNSBasis 3 where
  q := ![3, 5, 7]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witModUpAux : RNSBasis 2 where
  q := ![11, 13]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witModUpPart : RNSBlockPartition 3 2 where
  assign := ![0, 0, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

-- Concrete `α ≠ 0` separation witness (`k = 3`, `dnum = 2 < 3`, `B = [3, 5, 7]`,
-- `B_aux = [11, 13]`, `m_sk = 2`, `a = ![4, 0]`): centered digit `u_0[0] = 7` lifts to
-- `-8 = 7 - 15` (`α = -1 ≠ 0`), so fast yields `3 : ZMod 11` while exact yields `7 : ZMod 11`.
private example :
    let B := witModUpB
    let B_aux := witModUpAux
    let π := witModUpPart
    let B' := π.toBlockBasis B
    let a_ov : Negacyclic (ZMod B.Q) 2 := Negacyclic.ofCoeffs ![4, 0]
    B.Q = 105 ∧ B_aux.Q = 143 ∧
      ((rnsBlockModUpFast π B B_aux (rnsPolyEquiv B 2 a_ov) 0).2 0).coeffs 0 = (3 : ZMod 11) ∧
      ((rnsBlockModUpExact π B B_aux 2 (rnsPolyEquiv B 2 a_ov)
        (fun j => castPoly (rnsDigitDecomp B'
          (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod B'.Q)) a_ov) j)) 0).2 0).coeffs 0 =
        (7 : ZMod 11) := by
  intro B B_aux π B' a_ov
  have hu0 : (blockDigitInt π B a_ov 0).coeffs 0 = 7 := by
    change (ZMod.castHom (by decide : 15 ∣ 105) (ZMod 15) (4 : ZMod 105) *
      (B'.cofactorNat 0 : ZMod 15)⁻¹).valMinAbs = 7
    rw [map_ofNat, show B'.cofactorNat 0 = 7 by decide,
      ZMod.inv_eq_of_mul_eq_one 15 _ (13 : ZMod 15) (by decide)]
    decide
  have hL : π.blockList 0 = [0, 1] := by decide
  have hlen : (π.blockList 0).length = 2 := congrArg List.length hL
  let l0 : Fin (π.blockList 0).length := ⟨0, by simp [hlen]⟩
  let l1 : Fin (π.blockList 0).length := ⟨1, by simp [hlen]⟩
  have huniv : (univ : Finset (Fin (π.blockList 0).length)) = {l0, l1} := by
    ext ⟨v, hv⟩
    simp only [mem_univ, mem_insert, mem_singleton, Fin.ext_iff, true_iff]
    exact show v = 0 ∨ v = 1 by omega
  have hne01 : l0 ≠ l1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hq0 : (π.blockSubBasis B 0).q l0 = 3 := by
    simp [RNSBlockPartition.blockSubBasis, l0, hL, B, witModUpB]
  have hq1 : (π.blockSubBasis B 0).q l1 = 5 := by
    simp [RNSBlockPartition.blockSubBasis, l1, hL, B, witModUpB]
  have hc0 : (π.blockSubBasis B 0).cofactorNat l0 = 5 := by
    rw [RNSBasis.cofactorNat, show univ.erase l0 = {l1} by
      rw [huniv, erase_insert (by simp [hne01])], prod_singleton, hq1]
  have hc1 : (π.blockSubBasis B 0).cofactorNat l1 = 3 := by
    rw [RNSBasis.cofactorNat, show univ.erase l1 = {l0} by
      rw [huniv, pair_comm, erase_insert (by simp [hne01.symm])], prod_singleton, hq0]
  have hterm (l : Fin (π.blockList 0).length) (qm cm im : ℕ) (hq : (π.blockSubBasis B 0).q l = qm)
      (hc : (π.blockSubBasis B 0).cofactorNat l = cm)
      (hmul : (cm : ZMod qm) * (im : ZMod qm) = 1) :
      (rnsCoeffCentered (π.blockSubBasis B 0)
        (fun l' => (rnsBlockDigitLimb π B (rnsPolyEquiv B 2 a_ov) 0 l').coeffs 0) l : ZMod 11) *
        ((π.blockSubBasis B 0).cofactorNat l : ZMod 11) =
        (((7 : ZMod qm) * (im : ZMod qm)).valMinAbs : ZMod 11) * (cm : ZMod 11) := by
    rw [rnsBlockDigitLimb_eq_rnsPolyEquiv, rnsCoeffCentered, rnsPolyEquiv_coeffs, castPoly,
      coeffs_mapPoly, Int.coe_castRingHom, rnsRingEquiv_intCast, RNSBasis.invZMod, hc, hu0,
      show (((7 : ℤ) : ZMod ((π.blockSubBasis B 0).q l)) *
          ((cm : ℕ) : ZMod ((π.blockSubBasis B 0).q l))⁻¹).valMinAbs =
        ((7 : ZMod qm) * (im : ZMod qm)).valMinAbs by
        rw [hq, ZMod.inv_eq_of_mul_eq_one qm _ (im : ZMod qm) hmul]
        simp only [Int.cast_ofNat]]
  exact ⟨by decide, by decide, by
    change (materializePoly (Negacyclic.ofCoeffs _ : Negacyclic (ZMod 11) 2)).coeffs 0 = 3
    rw [materializePoly_eq, Negacyclic.coeffs_ofCoeffs]
    change fastBconvCentered _ _ 11 = (3 : ZMod 11)
    rw [fastBconvCentered, huniv, sum_pair hne01,
      hterm l0 3 5 2 hq0 hc0 (by decide),
      hterm l1 5 3 2 hq1 hc1 (by decide)]
    decide, by
    rw [congrFun (congrArg Prod.snd (rnsBlockModUpExact_eq π B B_aux 2 a_ov
      (fun j => castPoly (rnsDigitDecomp B'
        (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod B'.Q)) a_ov) j)) 0
      (by decide) (by decide) rfl)) 0, rnsPolyEquiv_coeffs, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, rnsRingEquiv_intCast]
    change ((blockDigitInt π B a_ov 0).coeffs 0 : ZMod 11) = (7 : ZMod 11)
    rw [hu0]
    decide⟩

-- Concrete `k = 3`, `dnum = 2 < 3` (`B = [3, 5, 7]`, `Q = 105`, `blocks = [15, 7]`, `ℓ = [2, 1]`),
-- `B_aux = [11, 13]` (`P = 143`), `m_sk = 2`, `d = 2`, `B_ksk = 3`, distinct ternary secrets
-- `s₁ = ![1, -1]`, `s₂ = ![1, 1]` (`‖s₂‖₁ = 2`): verifies `1`, `2`, and `2 < B.Q / 2 (= 52)`,
-- exact SK `ModUp` agreement with `rnsBlockHybridKeySwitch`, fast `ModUp` key-switching (`t = 2`
-- and `t = 1`), relinearization, and Galois rotation (`g = 3`, `τ_3(s₂) ≠ s₂`).
private example :
    let B := witModUpB
    let B_aux := witModUpAux
    let π := witModUpPart
    let B' := π.toBlockBasis B
    let hg : Odd 3 := by decide
    let s₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let s₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let e : Fin 2 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![2, -3]
    let ak : Fin 2 → Negacyclic (ZMod (B.Q * B_aux.Q)) 2 :=
      ![Negacyclic.ofCoeffs ![3, 7], Negacyclic.ofCoeffs ![5, 11]]
    let mkKSK (t : ℕ) (s_in : Negacyclic ℤ 2) : KeySwitchKey 2 (B.Q * B_aux.Q) 2 :=
      rnsBlockHybridKSKEncrypt π B t B_aux.Q s_in s₂ ak e
    let ct₁ : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![4, 19], Negacyclic.ofCoeffs ![11, 23]⟩
    let ct₂ : Ciphertext 2 B.Q := ⟨Negacyclic.ofCoeffs ![5, 13], Negacyclic.ofCoeffs ![7, 17]⟩
    let u_sk : Fin 2 → Negacyclic (ZMod 2) 2 := fun j =>
      castPoly (rnsDigitDecomp B' (mapPoly (ZMod.castHom (π.toBlockBasis_Q B).dvd (ZMod B'.Q))
        ct₁.mask) j)
    let toB (k : KeySwitchKey 2 (B.Q * B_aux.Q) 2) j i : Ciphertext 2 (B.q i) :=
      let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
      ⟨rnsPolyEquiv B 2 (p (k.entries j).mask) i, rnsPolyEquiv B 2 (p (k.entries j).body) i⟩
    let toA (k : KeySwitchKey 2 (B.Q * B_aux.Q) 2) j r : Ciphertext 2 (B_aux.q r) :=
      let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
      ⟨rnsPolyEquiv B_aux 2 (p (k.entries j).mask) r, rnsPolyEquiv B_aux 2 (p (k.entries j).body) r⟩
    let ctB i : Ciphertext 2 (B.q i) := ⟨rnsPolyEquiv B 2 ct₁.mask i, rnsPolyEquiv B 2 ct₁.body i⟩
    rnsHybridKSNoiseBound B' 2 B_aux.Q 3 2 = 1 ∧
      rnsBlockFastModUpKSNoiseBound π B 2 B_aux.Q 3 2 = 2 ∧
      2 < B.Q / 2 ∧
      rnsBlockHybridModUpExactKeySwitch π B B_aux 2 2 (toB (mkKSK 2 s₁)) (toA (mkKSK 2 s₁)) ctB
          u_sk =
        (fun i => ⟨rnsPolyEquiv B 2 (rnsBlockHybridKeySwitch π B 2 B_aux.Q (mkKSK 2 s₁) ct₁).mask i,
          rnsPolyEquiv B 2 (rnsBlockHybridKeySwitch π B 2 B_aux.Q (mkKSK 2 s₁) ct₁).body i⟩) ∧
      (∃ q_err : Negacyclic ℤ 2,
        (∀ i : Fin 3, (rnsBlockHybridModUpExactKeySwitch π B B_aux 2 2 (toB (mkKSK 2 s₁))
          (toA (mkKSK 2 s₁)) ctB u_sk i).phase (castPoly s₂) =
            rnsPolyEquiv B 2 (ct₁.phase (castPoly s₁)) i - (2 : ZMod (B.q i)) • castPoly q_err) ∧
        ∀ r : Fin 2, |q_err.coeffs r| ≤ 1) ∧
      (∃ q_err : Negacyclic ℤ 2,
        (∀ i : Fin 3, (rnsBlockHybridModUpFastKeySwitch π B B_aux 2 (toB (mkKSK 2 s₁))
          (toA (mkKSK 2 s₁)) ctB i).phase (castPoly s₂) =
            rnsPolyEquiv B 2 (ct₁.phase (castPoly s₁)) i - (2 : ZMod (B.q i)) • castPoly q_err) ∧
        ∀ r : Fin 2, |q_err.coeffs r| ≤ 2) ∧
      (∃ q_err : Negacyclic ℤ 2,
        (∀ i : Fin 3, (rnsBlockHybridModUpFastKeySwitch π B B_aux 1 (toB (mkKSK 1 s₁))
          (toA (mkKSK 1 s₁)) ctB i).phase (castPoly s₂) =
            rnsPolyEquiv B 2 (ct₁.phase (castPoly s₁)) i - castPoly q_err) ∧
        ∀ r : Fin 2, |q_err.coeffs r| ≤ 2) ∧
      (∃ q_err : Negacyclic ℤ 2,
        (∀ i : Fin 3, (rnsBlockHybridModUpFastRelin π B B_aux 2 (toB (mkKSK 2 (s₂ ^ 2)))
          (toA (mkKSK 2 (s₂ ^ 2))) (fun l =>
            let qct := tensorMul ct₁ ct₂
            ⟨rnsPolyEquiv B 2 qct.c0 l, rnsPolyEquiv B 2 qct.c1 l,
              rnsPolyEquiv B 2 qct.c2 l⟩) i).phase (castPoly s₂) =
            rnsPolyEquiv B 2 ((tensorMul ct₁ ct₂).phase (castPoly s₂)) i -
              (2 : ZMod (B.q i)) • castPoly q_err) ∧
        ∀ r : Fin 2, |q_err.coeffs r| ≤ 2) ∧
      galoisAutomorph 3 hg s₂ ≠ s₂ ∧
      (∃ q_err : Negacyclic ℤ 2,
        (∀ i : Fin 3, (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux 2 3 hg
          (toB (mkKSK 2 (galoisAutomorph 3 hg s₂))) (toA (mkKSK 2 (galoisAutomorph 3 hg s₂)))
          ctB i).phase (castPoly s₂) =
            galoisAutomorph 3 hg (rnsPolyEquiv B 2 (ct₁.phase (castPoly s₂)) i) -
              (2 : ZMod (B.q i)) • castPoly q_err) ∧
        ∀ r : Fin 2, |q_err.coeffs r| ≤ 2) := by
  intro B B_aux π B' hg s₁ s₂ e ak mkKSK ct₁ ct₂ u_sk toB toA ctB
  have hP : B_aux.Q = 143 := by decide
  have hBP : Nat.Coprime B.Q B_aux.Q := by decide
  have htP : Nat.Coprime 2 B_aux.Q := by decide
  have htQ : Nat.Coprime 2 B.Q := by decide
  have hsk_cop : ∀ j : Fin 2, Nat.Coprime (π.blockMod B j) 2 := fun j => by fin_cases j <;> decide
  have hms : ∀ j : Fin 2, (π.blockList j).length ≤ 2 := fun j => by fin_cases j <;> decide
  have hsn : (∑ l : Fin 2, (s₂.coeffs l).natAbs) = 2 := by decide
  have he : ∀ j i, |(e j).coeffs i| ≤ (3 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hksk (t : ℕ) (htB : Nat.Coprime t B.Q) (s_in : Negacyclic ℤ 2) :=
    isRNSBlockHybridKSK_rnsBlockHybridKSKEncrypt π B t B_aux.Q htB s_in s₂ ak e
  have hbd_ex : rnsHybridKSNoiseBound B' 2 B_aux.Q 3 2 = 1 := by
    have : (∑ j : Fin 2, B'.q j / 2) = 10 := by decide
    simp only [rnsHybridKSNoiseBound, this, hP]
  have hbd_fa : rnsBlockFastModUpKSNoiseBound π B 2 B_aux.Q 3 2 = 2 := by
    have : (∑ j : Fin 2, (π.blockMod B j / 2 + (π.blockList j).length / 2 * π.blockMod B j)) =
        25 := by decide
    simp only [rnsBlockFastModUpKSNoiseBound, this, hP]
  have hne : galoisAutomorph 3 hg s₂ ≠ s₂ := fun h => by
    have h1 := congrArg (fun p : Negacyclic ℤ 2 => p.coeffs 1) h
    have hv : (galoisAutomorph 3 hg s₂).coeffs 1 = -1 := by decide
    have hs1 : s₂.coeffs 1 = 1 := by decide
    omega
  refine ⟨hbd_ex, hbd_fa, by decide,
    rnsBlockHybridModUpExactKeySwitch_eq π B B_aux 2 2 hBP htP hsk_cop hms _ ct₁ u_sk
      (fun _ => rfl), ?_, ?_, ?_, ?_, hne, ?_⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpExactKeySwitch_noise_le π B B_aux 2 2
      hBP htP htQ hsk_cop hms (mkKSK 2 s₁) ct₁ s₁ s₂ e u_sk (fun _ => rfl) (hksk 2 htQ s₁) he
    exact ⟨q_err, fun i => by simpa only [Nat.cast_ofNat] using hph i, fun r => by
      have hr := hbd r
      rw [hsn, hbd_ex] at hr
      exact hr⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux 2
      hBP htP htQ (mkKSK 2 s₁) ct₁ s₁ s₂ e (hksk 2 htQ s₁) he
    exact ⟨q_err, fun i => by simpa only [Nat.cast_ofNat] using hph i,
      fun r => by simpa only [hsn, hbd_fa, Nat.cast_ofNat] using hbd r⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastKeySwitch_noise_le π B B_aux 1
      hBP (Nat.coprime_one_left B_aux.Q) (Nat.coprime_one_left B.Q) (mkKSK 1 s₁) ct₁ s₁ s₂ e
      (hksk 1 (Nat.coprime_one_left B.Q) s₁) he
    exact ⟨q_err, fun i => by simpa only [Nat.cast_one, one_smul] using hph i,
      fun r => by simpa only [hsn, hbd_fa, Nat.cast_ofNat] using hbd r⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastRelin_noise_le π B B_aux 2
      hBP htP htQ (mkKSK 2 (s₂ ^ 2)) (tensorMul ct₁ ct₂) s₂ e (hksk 2 htQ (s₂ ^ 2)) he
    exact ⟨q_err, fun i => by simpa only [Nat.cast_ofNat] using hph i,
      fun r => by simpa only [hsn, hbd_fa, Nat.cast_ofNat] using hbd r⟩
  · obtain ⟨q_err, hph, hbd⟩ := phase_rnsBlockHybridModUpFastAutomorphKeySwitch_noise_le π B B_aux
      2 3 hBP htP htQ hg (mkKSK 2 (galoisAutomorph 3 hg s₂)) ct₁ s₂ e
      (hksk 2 htQ (galoisAutomorph 3 hg s₂)) he
    exact ⟨q_err, fun i => by simpa only [Nat.cast_ofNat] using hph i,
      fun r => by simpa only [hsn, hbd_fa, Nat.cast_ofNat] using hbd r⟩

-- Empty (`k = 0`, `dnum = 0`), empty-auxiliary (`k_aux = 0`, `P = 1`), and single-limb
-- (`k = 1`, `fine 1`) boundary witnesses verifying zero-overflow collapse.
private example (B₀ : RNSBasis 0) (B_aux0 : RNSBasis 0) :
    let B₁ : RNSBasis 1 := ⟨![7], fun i => by
        rw [Fin.eq_zero i]
        decide,
      fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩
    B_aux0.Q = 1 ∧
      rnsBlockFastModUpKSNoiseBound (RNSBlockPartition.fine 0) B₀ 4 1 1 3 = 0 ∧
      rnsBlockFastModUpKSNoiseBound (RNSBlockPartition.fine 1) B₁ 2 1 1 1 = 6 ∧
      ∀ (ksk : KeySwitchKey 2 (B₁.Q * B_aux0.Q) 1) (ct : Ciphertext 2 B₁.Q),
        rnsBlockHybridModUpFastKeySwitch (RNSBlockPartition.fine 1) B₁ B_aux0 1
          (fun j i =>
            let p := mapPoly (ZMod.castHom (dvd_mul_right B₁.Q B_aux0.Q) (ZMod B₁.Q))
            ⟨rnsPolyEquiv B₁ 2 (p (ksk.entries j).mask) i,
              rnsPolyEquiv B₁ 2 (p (ksk.entries j).body) i⟩)
          (fun j r =>
            let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux0.Q B₁.Q) (ZMod B_aux0.Q))
            ⟨rnsPolyEquiv B_aux0 2 (p (ksk.entries j).mask) r,
              rnsPolyEquiv B_aux0 2 (p (ksk.entries j).body) r⟩)
          (fun i => ⟨rnsPolyEquiv B₁ 2 ct.mask i, rnsPolyEquiv B₁ 2 ct.body i⟩) =
        fun i => ⟨rnsPolyEquiv B₁ 2 (rnsHybridKeySwitch B₁ 1 B_aux0.Q ksk ct).mask i,
          rnsPolyEquiv B₁ 2 (rnsHybridKeySwitch B₁ 1 B_aux0.Q ksk ct).body i⟩ := by
  intro B₁
  have hQ0 : B_aux0.Q = 1 := by simp [RNSBasis.Q]
  refine ⟨hQ0, by simp [rnsBlockFastModUpKSNoiseBound_fine, rnsHybridKSNoiseBound],
    by
      rw [rnsBlockFastModUpKSNoiseBound_fine, rnsHybridKSNoiseBound_one]
      decide,
    fun ksk ct => rnsBlockHybridModUpFastKeySwitch_fine B₁ B_aux0 1
      (by simp [hQ0]) (by simp [hQ0]) ksk ct⟩

-- Non-droppability of `hcop_tQ : Nat.Coprime t B.Q` on `ModUp` key-switching theorems at
-- `B = [3, 5, 7]` (`Q = 105`), `B_aux = [11, 13]` (`P = 143`), `t = 5 ∣ B.Q`, `d = 2` (with
-- `qct1 = ⟨0, 1, 0⟩`, `c1 ≠ 0`, and `s = 1` so dropping the outer guard on
-- `rnsBlockHybridModUpFastRelin` flips the phase proposition semantically).
private example :
    let B := witModUpB
    let B_aux := witModUpAux
    let π := RNSBlockPartition.fine 3
    let hg : Odd 3 := by decide
    let ksk0 : KeySwitchKey 2 (B.Q * B_aux.Q) 3 := ⟨fun _ => 0⟩
    let toB (k : KeySwitchKey 2 (B.Q * B_aux.Q) 3) j i : Ciphertext 2 (B.q i) :=
      let p := mapPoly (ZMod.castHom (dvd_mul_right B.Q B_aux.Q) (ZMod B.Q))
      ⟨rnsPolyEquiv B 2 (p (k.entries j).mask) i, rnsPolyEquiv B 2 (p (k.entries j).body) i⟩
    let toA (k : KeySwitchKey 2 (B.Q * B_aux.Q) 3) j r : Ciphertext 2 (B_aux.q r) :=
      let p := mapPoly (ZMod.castHom (dvd_mul_left B_aux.Q B.Q) (ZMod B_aux.Q))
      ⟨rnsPolyEquiv B_aux 2 (p (k.entries j).mask) r, rnsPolyEquiv B_aux 2 (p (k.entries j).body) r⟩
    let ct1 : Ciphertext 2 B.Q := ⟨0, 1⟩
    let qct1 : QuadCiphertext (ZMod B.Q) 2 := ⟨0, 1, 0⟩
    let ctB i : Ciphertext 2 (B.q i) := ⟨rnsPolyEquiv B 2 ct1.mask i, rnsPolyEquiv B 2 ct1.body i⟩
    let qctB i : QuadCiphertext (ZMod (B.q i)) 2 :=
      ⟨rnsPolyEquiv B 2 qct1.c0 i, rnsPolyEquiv B 2 qct1.c1 i, rnsPolyEquiv B 2 qct1.c2 i⟩
    Nat.Coprime B.Q B_aux.Q ∧ Nat.Coprime 5 B_aux.Q ∧ 5 ∣ B.Q ∧ ¬ Nat.Coprime 5 B.Q ∧
      IsRNSBlockHybridKSK π B 5 B_aux.Q 0 0 ksk0 0 ∧
      (¬ ∃ q_err : Negacyclic ℤ 2,
        ∀ i : Fin 3,
          (rnsBlockHybridModUpFastKeySwitch π B B_aux 5 (fun _ _ => 0) (fun _ _ => 0) ctB i).phase
            (castPoly 0) =
            rnsPolyEquiv B 2 (ct1.phase (castPoly 0)) i - (5 : ZMod (B.q i)) • castPoly q_err) ∧
      (∃ rlk1 : KeySwitchKey 2 (B.Q * B_aux.Q) 3,
        IsRNSBlockHybridKSK π B 5 B_aux.Q (1 ^ 2) 1 rlk1 0 ∧
        ¬ ∃ q_err : Negacyclic ℤ 2,
          ∀ i : Fin 3,
            (rnsBlockHybridModUpFastRelin π B B_aux 5 (toB rlk1) (toA rlk1) qctB i).phase
              (castPoly 1) =
              rnsPolyEquiv B 2 (qct1.phase (castPoly 1)) i -
                (5 : ZMod (B.q i)) • castPoly (q := B.q i) q_err) ∧
      (¬ ∃ q_err : Negacyclic ℤ 2,
        ∀ i : Fin 3,
          (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux 5 3 hg (fun _ _ => 0)
            (fun _ _ => 0) ctB i).phase (castPoly 0) =
            galoisAutomorph 3 hg (rnsPolyEquiv B 2 (ct1.phase (castPoly 0)) i) -
              (5 : ZMod (B.q i)) • castPoly q_err) := by
  intro B B_aux π hg ksk0 toB toA ct1 qct1 ctB qctB
  have hnc : ¬ Nat.Coprime 5 B.Q := by decide
  have hksk0 : ∀ (π' : RNSBlockPartition 3 3) (B' : RNSBasis 3) (t P : ℕ),
      IsRNSBlockHybridKSK π' B' t P 0 0 ⟨fun _ => 0⟩ 0 := fun π' B' t P =>
    (π'.toBlockBasis_Q B').rec
      (motive := fun q h =>
        IsRNSHybridKSK (π'.toBlockBasis B') t P 0 0
          (congrArg (· * P) h.symm ▸ (⟨fun _ => 0⟩ : KeySwitchKey 2 (q * P) 3)) 0)
      fun _ => by
        simp only [Ciphertext.phase, Ciphertext.body_zero, Ciphertext.mask_zero, zero_mul,
          sub_zero, Pi.zero_apply, map_zero, smul_zero, add_zero]
  have hrlk1_ex : ∀ (π' : RNSBlockPartition 3 3) (B' : RNSBasis 3) (t P : ℕ)
      (s₁ s₂ : Negacyclic ℤ 2) (e : Fin 3 → Negacyclic ℤ 2),
      ∃ rlk1 : KeySwitchKey 2 (B'.Q * P) 3,
        IsRNSBlockHybridKSK π' B' t P s₁ s₂ rlk1 e := fun π' B' t P s₁ s₂ e =>
    let B'' := π'.toBlockBasis B'
    let ksk : KeySwitchKey 2 (B''.Q * P) 3 :=
      ⟨fun j => ⟨0, ((P * B''.cofactorNat j : ℕ) : ZMod (B''.Q * P)) • castPoly s₁ +
        (t : ZMod (B''.Q * P)) • castPoly (e j)⟩⟩
    ⟨congrArg (· * P) (π'.toBlockBasis_Q B') ▸ ksk,
      (π'.toBlockBasis_Q B').rec
        (motive := fun q h =>
          IsRNSHybridKSK B'' t P s₁ s₂
            (congrArg (· * P) h.symm ▸ (congrArg (· * P) h ▸ ksk : KeySwitchKey 2 (q * P) 3)) e)
        (fun _ => by
          simp only [ksk, Ciphertext.phase, zero_mul, sub_zero]
          rfl)⟩
  have hno : ¬ ∃ q_err : Negacyclic ℤ 2,
      (0 : Negacyclic (ZMod (B.q 1)) 2) = 1 - (5 : ZMod (B.q 1)) • castPoly q_err := by
    rintro ⟨q_err, h⟩
    have h0 := congrArg (fun p => p.coeffs 0) h
    have h5 : (5 : ZMod (B.q 1)) = 0 := ZMod.natCast_self 5
    have : Fact (1 < B.q 1) := ⟨B.hq 1⟩
    simp only [Negacyclic.coeffs_zero, Pi.zero_apply, Negacyclic.coeffs_sub, Pi.sub_apply,
      Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, h5, zero_mul, sub_zero] at h0
    exact zero_ne_one h0
  refine ⟨by decide, by decide, by decide, hnc, hksk0 π B 5 B_aux.Q, ?_, ?_, ?_⟩
  · rintro ⟨q_err, h⟩
    exact hno ⟨q_err, by
      simpa [rnsBlockHybridModUpFastKeySwitch, rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc,
        ct1, Ciphertext.phase, castPoly] using h 1⟩
  · obtain ⟨rlk1, hrlk1⟩ := hrlk1_ex π B 5 B_aux.Q (1 ^ 2) 1 0
    refine ⟨rlk1, hrlk1, ?_⟩
    rintro ⟨q_err, h⟩
    have h1 := h 1
    rw [rnsBlockHybridModUpFastRelin, ite_eq_right hnc] at h1
    exact hno ⟨q_err, by
      simpa [qct1, Ciphertext.phase, QuadCiphertext.phase, castPoly] using h1⟩
  · rintro ⟨q_err, h⟩
    exact hno ⟨q_err, by
      simpa [rnsBlockHybridModUpFastAutomorphKeySwitch, rnsBlockHybridModUpFastKeySwitch,
        rnsBlockHybridModUpKeySwitchWith, ite_eq_right hnc, ct1, Ciphertext.phase, castPoly] using
        h 1⟩

end Cslib.Crypto.RLWE
