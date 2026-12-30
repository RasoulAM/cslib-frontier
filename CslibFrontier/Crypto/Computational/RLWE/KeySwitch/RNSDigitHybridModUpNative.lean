/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybridModUp
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybridNative
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.CiphertextNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases

/-!
# Native Residue Arithmetic for Pure-RNS `ModUp` Hybrid Key-Switching

Provides full-input polynomial-time native residue-table realizations, exact algebraic agreement
theorems, and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the pure-RNS
`ModUp` base-extension and `dnum`-partitioned hybrid key-switching operations in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridModUp.lean`, reusing
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridNative.lean` directly:

1. **Limb-local block digit extraction and auxiliary-basis `ModDown`**
   (`rnsBlockDigitLimbResidues`, `rnsModDownFromAuxResidues`): extracts each centered block digit
   residue directly from its own limb via local modular multiplication (zero CRT reconstruction),
   and bridges `(B, B_aux)` residue tables down to `B` via `rnsDecodePoly` over `qs_aux` followed
   by `bgvRNSModDownPolyResidues`.
2. **Exact Shenoy–Kumaresan and fast centered pure-RNS `ModUp`** (`rnsBlockModUpExactResidues`,
   `rnsBlockModUpFastResidues`): shifts each centered block digit by `(Q_j - 1) / 2` and performs
   unsigned Shenoy–Kumaresan base conversion directly via `fastBconvResidues` (with caller-supplied
   redundant residue `u_sk_j` modulo `m_sk`), and performs fast centered base conversion directly
   via `fastBconvCenteredResidues` with no redundant modulus.
3. **Pure-RNS `ModUp` hybrid key-switching, relinearization, and rotation**
   (`rnsBlockHybridModUpExactKeySwitchResidues`, `rnsBlockHybridModUpFastKeySwitchResidues`,
   `rnsBlockHybridModUpFastRelinResidues`, `rnsBlockHybridModUpFastAutomorphKeySwitchResidues`):
   accumulates limbwise products via `negacyclicInnerResidues` and `rnsPolyNegResidues`, lowers via
   `rnsModDownFromAuxResidues`, matches the fail-closed `¬ Nat.Coprime t B.Q` zero branch, and
   reduces the Galois exponent `g` modulo `2 * d` via `galoisAutomorphResidues`.

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridModUp.lean`.
All limb moduli `qs`, auxiliary moduli `qs_aux`, block assignments `assign`, redundant modulus
`m_sk`, plaintext modulus `t`, Galois exponent `g`, block index `j`, keys, ciphertexts, and
residues use binary `encNat` (with `encPolyVecResidues`, `encRNSCtResidues`, and
`encList encRNSCtResidues`); only the ring degree `d` uses unary `encUnary` in the operations
indexed by `d` (`rnsBlockDigitLimbResidues` requires no `d` parameter). Noise bounds, sampling
laws, and security claims live in the companion algebraic and noise modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsBlockDigitLimbResidues`: limb-local residue extraction for digit block `j`.
* `Cslib.Crypto.RLWE.rnsModDownFromAuxResidues`: native `bgvRNSModDownPolyResidues` bridge from
  `(qs, qs_aux)` limbs down to `qs`.
* `Cslib.Crypto.RLWE.rnsBlockModUpExactResidues`, `Cslib.Crypto.RLWE.rnsBlockModUpFastResidues`:
  native shifted unsigned Shenoy–Kumaresan and fast centered pure-RNS `ModUp` base extensions.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpKeySwitchWithResidues`: shared limbwise `dnum`-entry
  accumulator and `rnsModDownFromAuxResidues` driver.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpExactKeySwitchResidues`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastKeySwitchResidues`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastRelinResidues`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastAutomorphKeySwitchResidues`: native `dnum`-entry
  pure-RNS `ModUp` hybrid key-switching, quadratic relinearization, and odd Galois substitution.

## Main results

* `Cslib.Crypto.RLWE.rnsBlockDigitLimbResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockModUpFastResidues_eq`: unconditional agreement theorems on canonical
  residue tables.
* `Cslib.Crypto.RLWE.rnsModDownFromAuxResidues_eq`: exact equivalence under
  `d ≠ 0 → Nat.Coprime B.Q B_aux.Q` and `d ≠ 0 → ¬ B.Q ∣ t → Nat.Coprime t B_aux.Q`.
* `Cslib.Crypto.RLWE.rnsBlockModUpExactResidues_eq`: exact equivalence under
  `d ≠ 0 → (1 < dnum ∨ ¬ B_aux.Q ∣ π.blockMod B j) → Nat.Coprime (π.blockMod B j) m_sk`.
* `Cslib.Crypto.RLWE.rnsBlockHybridModUpKeySwitchWithResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpExactKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastRelinResidues_eq`,
  `Cslib.Crypto.RLWE.rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq`: exact equivalences
  including the fail-closed `¬ Nat.Coprime t B.Q` zero branch, under
  `hcop_BP : d ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q`,
  `hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q` (both additionally guarded
  by `dnum ≠ 0 →` on `rnsBlockHybridModUpKeySwitchWithResidues_eq`), and (for `Exact`)
  `hcop_sk : d ≠ 0 → Nat.Coprime t B.Q → (1 < dnum ∨ 0 < k_aux) →`
  `∀ j, Nat.Coprime (π.blockMod B j) m_sk`.
* `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockDigitLimbResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsModDownFromAuxResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockModUpExactResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockModUpFastResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridModUpKeySwitchWithResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridModUpExactKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridModUpFastKeySwitchResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridModUpFastRelinResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_rnsBlockHybridModUpFastAutomorphKeySwitchResidues`:
  uniform `@[fun_prop]` polynomial-time Turing machine certificates with unary `d` only.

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

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Native Pure-RNS `ModUp` and Hybrid Key-Switching Definitions -/

/-- Native limb-local extraction of the residues of centered digit block `j` directly from the RNS
limbs of `a`, multiplying each limb in block `j` by `B_j.cofactorNat l * B.invZMod i` with zero
CRT reconstruction. -/
@[expose] def rnsBlockDigitLimbResidues (qs assign : List ℕ) (limbs : List (List ℕ)) (j : ℕ) :
    List (List ℕ) :=
  let Q := qs.prod
  let subPairs := (qs.zip (limbs.zip assign)).filter fun (_, _, blk) => blk == j
  let B_j := (subPairs.map Prod.fst).prod
  subPairs.map fun (q, limb, _) =>
    let cof_j := B_j / q
    let cof_Q := Q / q
    let scale := cof_j * BinaryGcd.modInv cof_Q q % q
    limb.map fun x => x * scale % q

/-- Native `bgvRNSModDownPolyResidues` bridge from `(qs, qs_aux)` residue tables down to `qs`,
reconstructing via `rnsDecodePoly` solely over the auxiliary basis `qs_aux`. -/
@[expose] def rnsModDownFromAuxResidues (d : ℕ) (qs qs_aux : List ℕ) (t : ℕ)
    (p_B p_aux : List (List ℕ)) : List (List ℕ) :=
  bgvRNSModDownPolyResidues qs p_B t qs_aux.prod (rnsDecodePoly d qs_aux p_aux)

/-- Native exact Shenoy–Kumaresan pure-RNS `ModUp` of block digit `j` onto residue tables over
`qs` and `qs_aux`, shifting by `(Q_j - 1) / 2` and applying unsigned Shenoy–Kumaresan base
conversion directly via `fastBconvResidues`. `u_sk_j` is the caller-supplied residue of digit `j`
modulo `m_sk`. -/
@[expose] def rnsBlockModUpExactResidues (d : ℕ) (qs qs_aux assign : List ℕ) (m_sk : ℕ)
    (limbs : List (List ℕ)) (u_sk_j : List ℕ) (j : ℕ) :
    List (List ℕ) × List (List ℕ) :=
  let subQs := rnsBlockSubModsResidues qs assign j
  let Q_j := subQs.prod
  let sh := (Q_j - 1) / 2
  let u_limbs := rnsBlockDigitLimbResidues qs assign limbs j
  let u_sh := (subQs.zip u_limbs).map fun (q, limb) => limb.map fun x => (x + sh) % q
  let r_sh := u_sk_j.map fun x => (x + sh) % m_sk
  let qj_inv := BinaryGcd.modInv Q_j m_sk
  let cols_α := (List.range d).map fun r =>
    let col := u_sh.map fun limb => limb.getD r 0
    let b_sk := fastBconvResidues subQs col m_sk
    let diff := (b_sk + m_sk - r_sh.getD r 0) % m_sk
    (col, diff * qj_inv % m_sk)
  let extAt (p : ℕ) : List ℕ :=
    cols_α.map fun (col, α_sk) =>
      let b_p := fastBconvResidues subQs col p
      let sub := α_sk * (Q_j % p) % p
      let corr := (b_p + p - sub) % p
      (corr + p - sh % p) % p
  (qs.map extAt, qs_aux.map extAt)

/-- Native fast centered pure-RNS `ModUp` of block digit `j` onto residue tables over `qs` and
`qs_aux`, invoking `fastBconvCenteredResidues` directly on `rnsBlockDigitLimbResidues` with no
redundant `m_sk` modulus. -/
@[expose] def rnsBlockModUpFastResidues (d : ℕ) (qs qs_aux assign : List ℕ)
    (limbs : List (List ℕ)) (j : ℕ) : List (List ℕ) × List (List ℕ) :=
  let subQs := rnsBlockSubModsResidues qs assign j
  let u_limbs := rnsBlockDigitLimbResidues qs assign limbs j
  let extAt (p : ℕ) : List ℕ :=
    (List.range d).map fun r =>
      fastBconvCenteredResidues subQs (u_limbs.map fun limb => limb.getD r 0) p
  (qs.map extAt, qs_aux.map extAt)

/-- Shared native `dnum`-entry hybrid key-switching driver parameterized by extended limb lists
`ext_B` (over `qs`) and `ext_aux` (over `qs_aux`): when `Nat.gcd t qs.prod = 1`, accumulates
`-∑ j, ext_j * ksk_j` limbwise via `negacyclicInnerResidues` and `rnsPolyNegResidues`, lowers via
`rnsModDownFromAuxResidues`, and adds `ct_B.2`; fails closed to zero otherwise. -/
@[expose] def rnsBlockHybridModUpKeySwitchWithResidues (d : ℕ) (qs qs_aux : List ℕ) (t : ℕ)
    (ext_B ext_aux : List (List (List ℕ)))
    (ksk_B ksk_aux : List (List (List ℕ) × List (List ℕ)))
    (ct_B : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  if Nat.gcd t qs.prod == 1 then
    let accum (ms : List ℕ) (es ps : List (List (List ℕ))) :=
      rnsPolyNegResidues ms <|
        (List.range ms.length).map fun i =>
          negacyclicInnerResidues d (ms.getD i 0)
            (es.map fun e => e.getD i [])
            (ps.map fun p => p.getD i [])
    let m_B := rnsModDownFromAuxResidues d qs qs_aux t
      (accum qs ext_B (ksk_B.map Prod.fst))
      (accum qs_aux ext_aux (ksk_aux.map Prod.fst))
    let b_B := rnsModDownFromAuxResidues d qs qs_aux t
      (accum qs ext_B (ksk_B.map Prod.snd))
      (accum qs_aux ext_aux (ksk_aux.map Prod.snd))
    (m_B, rnsPolyAddResidues qs ct_B.2 b_B)
  else
    let z := qs.map fun _ => List.replicate d 0
    (z, z)

/-- Native exact `dnum`-entry hybrid key-switching using pure-RNS `rnsBlockModUpExactResidues` and
limbwise accumulation lowered via `rnsModDownFromAuxResidues`; fails closed to zero when
`Nat.gcd t qs.prod ≠ 1`. `u_sk` supplies the redundant digit residues modulo `m_sk`. -/
@[expose] def rnsBlockHybridModUpExactKeySwitchResidues (d : ℕ) (qs qs_aux assign : List ℕ)
    (m_sk t : ℕ) (ksk_B ksk_aux : List (List (List ℕ) × List (List ℕ)))
    (ct_B : List (List ℕ) × List (List ℕ)) (u_sk : List (List ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let dnum := (rnsBlockModsResidues qs assign).length
  let ext := (List.range dnum).map fun j =>
    rnsBlockModUpExactResidues d qs qs_aux assign m_sk ct_B.1 (u_sk.getD j []) j
  rnsBlockHybridModUpKeySwitchWithResidues d qs qs_aux t (ext.map Prod.fst) (ext.map Prod.snd)
    ksk_B ksk_aux ct_B

/-- Native fast centered `dnum`-entry hybrid key-switching using pure-RNS
`rnsBlockModUpFastResidues` and limbwise accumulation lowered via `rnsModDownFromAuxResidues`;
fails closed to zero when `Nat.gcd t qs.prod ≠ 1`. -/
@[expose] def rnsBlockHybridModUpFastKeySwitchResidues (d : ℕ) (qs qs_aux assign : List ℕ)
    (t : ℕ) (ksk_B ksk_aux : List (List (List ℕ) × List (List ℕ)))
    (ct_B : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let dnum := (rnsBlockModsResidues qs assign).length
  let ext := (List.range dnum).map fun j =>
    rnsBlockModUpFastResidues d qs qs_aux assign ct_B.1 j
  rnsBlockHybridModUpKeySwitchWithResidues d qs qs_aux t (ext.map Prod.fst) (ext.map Prod.snd)
    ksk_B ksk_aux ct_B

/-- Native fast centered `dnum`-entry hybrid relinearization of a limbwise quadratic ciphertext
given by its three residue tables `(c0, c1, c2)`, reusing
`rnsBlockHybridModUpFastKeySwitchResidues`; fails closed to zero when `Nat.gcd t qs.prod ≠ 1`. -/
@[expose] def rnsBlockHybridModUpFastRelinResidues (d : ℕ) (qs qs_aux assign : List ℕ) (t : ℕ)
    (rlk_B rlk_aux : List (List (List ℕ) × List (List ℕ)))
    (c0 c1 c2 : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  if Nat.gcd t qs.prod == 1 then
    let sw := rnsBlockHybridModUpFastKeySwitchResidues d qs qs_aux assign t rlk_B rlk_aux
      (rnsPolyNegResidues qs c2, c0)
    rnsCtAddResidues qs (rnsPolyNegResidues qs c1, qs.map fun _ => List.replicate d 0) sw
  else
    let z := qs.map fun _ => List.replicate d 0
    (z, z)

/-- Native fast centered `dnum`-entry hybrid Galois substitution key-switching, reducing `g`
modulo `2 * d` (using `0` at `d = 0`) and delegating directly to
`rnsBlockHybridModUpFastKeySwitchResidues` (inheriting its `Nat.gcd t qs.prod ≠ 1` fail-closed
zero guard). -/
@[expose] def rnsBlockHybridModUpFastAutomorphKeySwitchResidues (d : ℕ)
    (qs qs_aux assign : List ℕ) (t g : ℕ)
    (autk_B autk_aux : List (List (List ℕ) × List (List ℕ)))
    (ct_B : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  let g' := if d = 0 then 0 else g % (2 * d)
  let autCt :=
    ((qs.zip ct_B.1).map fun (q, p) => galoisAutomorphResidues d q g' p,
     (qs.zip ct_B.2).map fun (q, p) => galoisAutomorphResidues d q g' p)
  rnsBlockHybridModUpFastKeySwitchResidues d qs qs_aux assign t autk_B autk_aux autCt

/-! ### 2. Exact Semantic Equivalences -/

/-- `rnsBlockDigitLimbResidues` agrees unconditionally with `rnsBlockDigitLimb` on canonical
residue tables for all `k, dnum, d : ℕ`. -/
theorem rnsBlockDigitLimbResidues_eq {k dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin dnum) :
    rnsBlockDigitLimbResidues (List.ofFn B.q) (rnsBlockAssignResidues π)
        (rnsPolyResidues B limbs) j.val =
      rnsPolyResidues (π.blockSubBasis B j) (rnsBlockDigitLimb π B limbs j) := by
  dsimp only [rnsBlockDigitLimbResidues]
  rw [rnsPolyResidues, filter_blockSubPairs_ofFn_eq π B (fun i => polyResidues (limbs i).coeffs) j,
    List.prod_ofFn, List.map_map, List.map_map, rnsPolyResidues]
  have hsubQs :
      ((π.blockList j).map (Prod.fst ∘ fun i =>
          (B.q i, polyResidues (limbs i).coeffs, (π.assign i).val))) =
        List.ofFn (π.blockSubBasis B j).q :=
    List.ext_getElem (by simp) fun l _ _ => by
      simp [RNSBlockPartition.blockSubBasis, Function.comp_def]
  rw [hsubQs, List.prod_ofFn]
  refine List.ext_getElem (by simp) fun l hl _ => ?_
  let lf : Fin (π.blockList j).length := ⟨l, by simpa using hl⟩
  let i := (π.blockList j)[lf]
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hq : (π.blockSubBasis B j).q lf = B.q i := rfl
  have hcof_j : (π.blockSubBasis B j).Q / B.q i = (π.blockSubBasis B j).cofactorNat lf := by
    simpa only [hq] using (π.blockSubBasis B j).Q_div_q lf
  have hinv : BinaryGcd.modInv (B.cofactorNat i) (B.q i) = (B.invZMod i).val := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val (B.q_pos i) (B.coprime_cofactorNat i)]
    rfl
  simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, rnsBlockDigitLimb,
    materializePoly_eq, Negacyclic.coeffs_ofCoeffs, polyResidues, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun r => ?_
  dsimp only [Function.comp_apply]
  change ((limbs i).coeffs r).val *
      ((π.blockSubBasis B j).Q / B.q i * BinaryGcd.modInv (B.Q / B.q i) (B.q i) % B.q i) %
      B.q i =
    ((limbs i).coeffs r * (((π.blockSubBasis B j).cofactorNat lf : ZMod (B.q i)) *
      B.invZMod i)).val
  rw [B.Q_div_q i, hcof_j, hinv, ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast,
    Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- `rnsModDownFromAuxResidues` agrees with `rnsModDownFromAux` on canonical residue tables under
`d ≠ 0 → Nat.Coprime B.Q B_aux.Q` and `d ≠ 0 → ¬ B.Q ∣ t → Nat.Coprime t B_aux.Q`. -/
theorem rnsModDownFromAuxResidues_eq {k k_aux d : ℕ} (B : RNSBasis k) (B_aux : RNSBasis k_aux)
    (t : ℕ) (hcop_BP : d ≠ 0 → Nat.Coprime B.Q B_aux.Q)
    (hcop_t : d ≠ 0 → ¬ B.Q ∣ t → Nat.Coprime t B_aux.Q)
    (p_B : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (p_aux : ∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d) :
    rnsModDownFromAuxResidues d (List.ofFn B.q) (List.ofFn B_aux.q) t
        (rnsPolyResidues B p_B) (rnsPolyResidues B_aux p_aux) =
      rnsPolyResidues B (rnsModDownFromAux B B_aux t p_B p_aux) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [rnsModDownFromAuxResidues, rnsDecodePoly, List.range_zero, List.map_nil,
      bgvRNSModDownPolyResidues, rnsPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
      List.zip_nil_right, rnsModDownFromAux, polyResidues, List.ofFn_zero]
    exact congrArg List.ofFn (funext fun _ => rfl)
  · rw [rnsModDownFromAuxResidues, rnsPolyResidues, rnsPolyResidues,
      rnsDecodePoly_eq B_aux p_aux, List.prod_ofFn, ← RNSBasis.Q,
      bgvRNSModDownPolyResidues_eq B (hcop_BP hd0) (fun _ => hcop_t hd0) p_B _]
    simp [rnsModDownFromAux, rnsPolyResidues, materializePoly_eq]

private theorem rnsBlockModUpExact_alpha_mul {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (m_sk : ℕ)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) (j : Fin dnum)
    (p : ℕ) (hcop_p : d ≠ 0 → ¬ p ∣ π.blockMod B j → Nat.Coprime (π.blockMod B j) m_sk)
    (r : Fin d)
    (hcol : (List.ofFn fun l => polyResidues (rnsBlockDigitLimb π B limbs j l +
        castPoly (q := (π.blockSubBasis B j).q l)
          (Negacyclic.ofCoeffs fun _ => (((π.blockSubBasis B j).Q - 1) / 2 : ℕ))).coeffs).map
        (fun limb => limb.getD r.val 0) =
      List.ofFn fun l => ((rnsBlockDigitLimb π B limbs j l).coeffs r +
        ((((π.blockSubBasis B j).Q - 1) / 2 : ℕ) : ZMod ((π.blockSubBasis B j).q l))).val) :
    let B_j := π.blockSubBasis B j
    let Q_j := B_j.Q
    let sh := (Q_j - 1) / 2
    let u_limbs := rnsBlockDigitLimb π B limbs j
    let u_sh := List.ofFn fun l => polyResidues (u_limbs l + castPoly (q := B_j.q l)
      (Negacyclic.ofCoeffs fun _ => (sh : ℤ))).coeffs
    let r_sh := (polyResidues (u_sk j).coeffs).map fun x => (x + sh) % m_sk
    let qj_inv := BinaryGcd.modInv Q_j m_sk
    let col := u_sh.map fun limb => limb.getD r.val 0
    let α_sk := ((fastBconvResidues (List.ofFn B_j.q) col m_sk + m_sk - r_sh.getD r.val 0) %
      m_sk) * qj_inv % m_sk
    (α_sk : ZMod p) * (Q_j : ZMod p) =
      ((((fastBconv B_j (fun l => (u_limbs l).coeffs r + (sh : ZMod (B_j.q l))) m_sk -
        ((u_sk j).coeffs r + (sh : ZMod m_sk))) * (Q_j : ZMod m_sk)⁻¹).val : ZMod p)) *
        (Q_j : ZMod p) := by
  intro B_j Q_j sh u_limbs u_sh r_sh qj_inv col α_sk
  have hQ_j : Q_j = π.blockMod B j := π.blockSubBasis_Q B j
  by_cases hdvd : p ∣ Q_j
  · simp only [(ZMod.natCast_eq_zero_iff Q_j p).mpr hdvd, mul_zero]
  · have hcop := hQ_j ▸ hcop_p (Nat.ne_of_gt r.pos) (hQ_j ▸ hdvd)
    have hms_pos : 0 < m_sk := Nat.pos_of_ne_zero fun h0 =>
      (hQ_j ▸ π.one_lt_blockMod B j).ne' (by simpa [Nat.Coprime, h0] using hcop)
    have : NeZero m_sk := ⟨hms_pos.ne'⟩
    have hrsk : r_sh.getD r.val 0 = ((u_sk j).coeffs r + (sh : ZMod m_sk)).val := by
      simp only [r_sh, polyResidues, List.map_ofFn, List.getD_ofFn_of_lt _ r.isLt 0,
        Function.comp_apply, Fin.eta]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    dsimp only [α_sk, col, qj_inv]
    rw [hcol, fastBconvResidues_eq B_j _ m_sk, hrsk, ← ZMod.val_sub_eq_mod,
      BinaryGcd.modInv_eq_zmod_inv_val hms_pos hcop, ← ZMod.val_mul]

private theorem rnsBlockModUpExact_extAt_eq {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (m_sk : ℕ)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) (j : Fin dnum) (p : ℕ) [NeZero p]
    (hcop_p : d ≠ 0 → ¬ p ∣ π.blockMod B j → Nat.Coprime (π.blockMod B j) m_sk) :
    let B_j := π.blockSubBasis B j
    let Q_j := B_j.Q
    let sh := (Q_j - 1) / 2
    let u_limbs := rnsBlockDigitLimb π B limbs j
    let u_sh := List.ofFn fun l => polyResidues (u_limbs l + castPoly (q := B_j.q l)
      (Negacyclic.ofCoeffs fun _ => (sh : ℤ))).coeffs
    let r_sh := (polyResidues (u_sk j).coeffs).map fun x => (x + sh) % m_sk
    let qj_inv := BinaryGcd.modInv Q_j m_sk
    ((List.range d).map fun r =>
        let col := u_sh.map fun limb => limb.getD r 0
        let α_sk := ((fastBconvResidues (List.ofFn B_j.q) col m_sk + m_sk - r_sh.getD r 0) %
          m_sk) * qj_inv % m_sk
        let corr := (fastBconvResidues (List.ofFn B_j.q) col p + p - α_sk * (Q_j % p) % p) % p
        (corr + p - sh % p) % p) =
      polyResidues
        (behzExactBconvSKPoly B_j m_sk
          (fun l => u_limbs l + castPoly (Negacyclic.ofCoeffs fun _ => (sh : ℤ)))
          (u_sk j + castPoly (Negacyclic.ofCoeffs fun _ => (sh : ℤ))) p -
          castPoly (Negacyclic.ofCoeffs fun _ => (sh : ℤ))).coeffs := by
  intro B_j Q_j sh u_limbs u_sh r_sh qj_inv
  have hsub_mod (a b : ℕ) (ha : a < p) (hb : b < p) :
      (a + p - b) % p = ((a : ZMod p) - (b : ZMod p)).val := by
    have heq := ZMod.val_sub_eq_mod (a : ZMod p) (b : ZMod p)
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at heq
    exact heq.symm
  rw [List.map_range_eq_ofFn, polyResidues]
  refine congrArg List.ofFn <| funext fun r => ?_
  have hcol : u_sh.map (fun limb => limb.getD r.val 0) =
      List.ofFn fun l => ((u_limbs l).coeffs r + (sh : ZMod (B_j.q l))).val := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun l => by simp [polyResidues, castPoly]
  have hα_mul := rnsBlockModUpExact_alpha_mul π B m_sk limbs u_sk j p hcop_p r hcol
  dsimp only at hα_mul ⊢
  rw [show fastBconvResidues (List.ofFn B_j.q) (u_sh.map fun limb => limb.getD r.val 0) p =
        (fastBconv B_j (fun l => (u_limbs l).coeffs r + (sh : ZMod (B_j.q l))) p).val by
      rw [hcol, fastBconvResidues_eq B_j _ p],
    show ∀ α : ℕ, α * (Q_j % p) % p = ((α : ZMod p) * (Q_j : ZMod p)).val from fun α => by
      rw [ZMod.val_mul, ZMod.val_natCast p α, ZMod.val_natCast p Q_j, Nat.mod_mul_mod],
    hsub_mod _ _ (ZMod.val_lt _) (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ← ZMod.val_natCast p sh, hsub_mod _ _ (ZMod.val_lt _) (ZMod.val_lt _),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hα_mul]
  dsimp only [behzExactBconvSKPoly, behzExactBconvSK, castPoly, B_j, Q_j, sh, u_limbs]
  simp only [Negacyclic.coeffs_sub, Pi.sub_apply, coeffs_mapPoly,
    Int.coe_castRingHom, Int.cast_natCast, Negacyclic.coeffs_add, Pi.add_apply]

/-- `rnsBlockModUpExactResidues` agrees with `rnsBlockModUpExact` on canonical residue tables
under `d ≠ 0 → (1 < dnum ∨ ¬ B_aux.Q ∣ π.blockMod B j) → Nat.Coprime (π.blockMod B j) m_sk`. -/
theorem rnsBlockModUpExactResidues_eq {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk : ℕ)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) (j : Fin dnum)
    (hcop_sk : d ≠ 0 → (1 < dnum ∨ ¬ B_aux.Q ∣ π.blockMod B j) →
      Nat.Coprime (π.blockMod B j) m_sk) :
    rnsBlockModUpExactResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) m_sk (rnsPolyResidues B limbs)
        (polyResidues (u_sk j).coeffs) j.val =
      (rnsPolyResidues B (rnsBlockModUpExact π B B_aux m_sk limbs u_sk j).1,
       rnsPolyResidues B_aux (rnsBlockModUpExact π B B_aux m_sk limbs u_sk j).2) := by
  let B_j := π.blockSubBasis B j
  let Q_j := B_j.Q
  let sh := (Q_j - 1) / 2
  let shP : Negacyclic ℤ d := Negacyclic.ofCoeffs fun _ => (sh : ℤ)
  have hQ_j : Q_j = π.blockMod B j := π.blockSubBasis_Q B j
  have hu_sh :
      (((List.ofFn B_j.q).zip (rnsPolyResidues B_j (rnsBlockDigitLimb π B limbs j))).map
          fun (q, limb) => limb.map fun x => (x + sh) % q) =
        List.ofFn fun l => polyResidues
          (rnsBlockDigitLimb π B limbs j l + castPoly (q := B_j.q l) shP).coeffs := by
    rw [rnsPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    refine congrArg List.ofFn <| funext fun l => ?_
    have : NeZero (B_j.q l) := ⟨B_j.q_ne_zero l⟩
    dsimp only [Function.comp_apply, polyResidues]
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun r => by
      dsimp only [Function.comp_apply, Negacyclic.coeffs_add, Pi.add_apply, castPoly,
        coeffs_mapPoly, Int.coe_castRingHom, shP, Negacyclic.coeffs_ofCoeffs, Int.cast_natCast]
      rw [ZMod.val_add, Int.cast_natCast, ZMod.val_natCast, Nat.add_mod_mod]
  have hdvd_B (i : Fin k) (hd : d ≠ 0) (hnd : ¬ B.q i ∣ π.blockMod B j) :
      Nat.Coprime (π.blockMod B j) m_sk := by
    refine hcop_sk hd (Or.inl ?_)
    by_contra hle
    have hpos : 0 < dnum := j.pos
    have hmem : i ∈ π.blockList j := by
      simp [RNSBlockPartition.blockList, Fin.ext (show (π.assign i).val = j.val by omega)]
    obtain ⟨l, hlt, hl⟩ := List.getElem_of_mem hmem
    have hq_eq : B_j.q ⟨l, hlt⟩ = B.q i := by
      change B.q (π.blockList j)[l] = B.q i
      rw [hl]
    exact hnd (hQ_j ▸ hq_eq ▸ B_j.q_dvd_Q ⟨l, hlt⟩)
  have hext {m : ℕ} (C : RNSBasis m)
      (hp : ∀ i : Fin m, d ≠ 0 → ¬ C.q i ∣ π.blockMod B j → Nat.Coprime (π.blockMod B j) m_sk) :
      (List.ofFn C.q).map (fun p => (List.range d).map fun r =>
        let col := (List.ofFn fun l => polyResidues
          (rnsBlockDigitLimb π B limbs j l + castPoly (q := B_j.q l) shP).coeffs).map
          fun limb => limb.getD r 0
        let α_sk := ((fastBconvResidues (List.ofFn B_j.q) col m_sk + m_sk -
          ((polyResidues (u_sk j).coeffs).map fun x => (x + sh) % m_sk).getD r 0) % m_sk) *
          BinaryGcd.modInv Q_j m_sk % m_sk
        let corr := (fastBconvResidues (List.ofFn B_j.q) col p + p - α_sk * (Q_j % p) % p) % p
        (corr + p - sh % p) % p) =
      rnsPolyResidues C fun i =>
        behzExactBconvSKPoly B_j m_sk (fun l => rnsBlockDigitLimb π B limbs j l + castPoly shP)
          (u_sk j + castPoly shP) (C.q i) - castPoly shP := by
    rw [rnsPolyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i =>
      @rnsBlockModUpExact_extAt_eq k dnum d π B m_sk limbs u_sk j (C.q i)
        ⟨C.q_ne_zero i⟩ (hp i)
  dsimp only [rnsBlockModUpExactResidues, rnsBlockModUpExact]
  rw [rnsBlockSubModsResidues_eq π B j, List.prod_ofFn, show (∏ i, B_j.q i) = Q_j from rfl,
    rnsBlockDigitLimbResidues_eq π B limbs j, hu_sh]
  simp only [← hQ_j, materializePoly_eq, List.map_map, Function.comp_def]
  exact Prod.ext (hext B hdvd_B)
    (hext B_aux fun r hd hnd =>
      hcop_sk hd (Or.inr fun hdvd => hnd (dvd_trans (B_aux.q_dvd_Q r) hdvd)))

/-- `rnsBlockModUpFastResidues` agrees unconditionally with `rnsBlockModUpFast` on canonical
residue tables for all `k, k_aux, dnum, d : ℕ`. -/
theorem rnsBlockModUpFastResidues_eq {k k_aux dnum d : ℕ} (π : RNSBlockPartition k dnum)
    (B : RNSBasis k) (B_aux : RNSBasis k_aux)
    (limbs : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin dnum) :
    rnsBlockModUpFastResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) (rnsPolyResidues B limbs) j.val =
      (rnsPolyResidues B (rnsBlockModUpFast π B B_aux limbs j).1,
       rnsPolyResidues B_aux (rnsBlockModUpFast π B B_aux limbs j).2) := by
  let B_j := π.blockSubBasis B j
  let u_limbs := rnsBlockDigitLimb π B limbs j
  have hext (p : ℕ) [NeZero p] :
      ((List.range d).map fun r =>
          fastBconvCenteredResidues (List.ofFn B_j.q)
            ((rnsPolyResidues B_j u_limbs).map fun limb => limb.getD r 0) p) =
        polyResidues
          (materializePoly (Negacyclic.ofCoeffs fun r =>
            fastBconvCentered B_j (fun l => (u_limbs l).coeffs r) p)).coeffs := by
    rw [List.map_range_eq_ofFn, polyResidues]
    refine congrArg List.ofFn <| funext fun r => ?_
    have hcol : ((rnsPolyResidues B_j u_limbs).map fun limb => limb.getD r.val 0) =
        List.ofFn fun l => ((u_limbs l).coeffs r).val := by
      rw [rnsPolyResidues, List.map_ofFn]
      exact congrArg List.ofFn <| funext fun l =>
        List.getD_ofFn_of_lt (fun s : Fin d => ((u_limbs l).coeffs s).val) r.isLt 0
    rw [hcol, fastBconvCenteredResidues_eq B_j, materializePoly_eq, Negacyclic.coeffs_ofCoeffs]
  dsimp only [rnsBlockModUpFastResidues]
  rw [rnsBlockSubModsResidues_eq π B j, rnsBlockDigitLimbResidues_eq π B limbs j]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [rnsPolyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i =>
      @hext (B.q i) ⟨B.q_ne_zero i⟩
  · dsimp only
    rw [rnsPolyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun s =>
      @hext (B_aux.q s) ⟨B_aux.q_ne_zero s⟩

private theorem rnsAccumNegInner_eq {m dnum d : ℕ} (M : RNSBasis m)
    (es : Fin dnum → ∀ i : Fin m, Negacyclic (ZMod (M.q i)) d)
    (ps : Fin dnum → ∀ i : Fin m, Negacyclic (ZMod (M.q i)) d) :
    rnsPolyNegResidues (List.ofFn M.q)
        ((List.range (List.ofFn M.q).length).map fun i =>
          negacyclicInnerResidues d ((List.ofFn M.q).getD i 0)
            (List.ofFn fun j => (rnsPolyResidues M (es j)).getD i [])
            (List.ofFn fun j => (rnsPolyResidues M (ps j)).getD i [])) =
      rnsPolyResidues M fun i => materializePoly (-∑ j : Fin dnum, es j i * ps j i) := by
  have hinner :
      ((List.range (List.ofFn M.q).length).map fun i =>
          negacyclicInnerResidues d ((List.ofFn M.q).getD i 0)
            (List.ofFn fun j => (rnsPolyResidues M (es j)).getD i [])
            (List.ofFn fun j => (rnsPolyResidues M (ps j)).getD i [])) =
        rnsPolyResidues M fun i => ∑ j : Fin dnum, es j i * ps j i := by
    rw [List.length_ofFn, List.map_range_eq_ofFn, rnsPolyResidues]
    refine congrArg List.ofFn <| funext fun i => ?_
    have : NeZero (M.q i) := ⟨M.q_ne_zero i⟩
    have he : (List.ofFn fun j => (rnsPolyResidues M (es j)).getD i.val []) =
        polyVecResidues fun j => (es j i).coeffs := by
      rw [polyVecResidues]
      exact congrArg List.ofFn <| funext fun j =>
        List.getD_ofFn_of_lt (fun l => polyResidues (es j l).coeffs) i.isLt []
    have hp : (List.ofFn fun j => (rnsPolyResidues M (ps j)).getD i.val []) =
        polyVecResidues fun j => (ps j i).coeffs := by
      rw [polyVecResidues]
      exact congrArg List.ofFn <| funext fun j =>
        List.getD_ofFn_of_lt (fun l => polyResidues (ps j l).coeffs) i.isLt []
    rw [List.getD_ofFn_of_lt M.q i.isLt 0, he, hp, negacyclicInnerResidues_polyVecResidues]
    have hsum := congrArg Negacyclic.coeffs
      (Negacyclic.ofCoeffs_innerPoly (fun j => (es j i).coeffs) (fun j => (ps j i).coeffs))
    rw [show innerPoly (fun j => (es j i).coeffs) (fun j => (ps j i).coeffs) =
        (∑ j : Fin dnum, es j i * ps j i).coeffs by
      simpa only [Negacyclic.coeffs_ofCoeffs, dotProduct, Function.comp_apply,
        Negacyclic.ofCoeffs_coeffs] using hsum]
  rw [hinner, rnsPolyNegResidues_eq M]
  simp only [materializePoly_eq]

private theorem rnsBasis_gcd_beq_false {k : ℕ} (B : RNSBasis k) (t : ℕ)
    (hcop : ¬ Nat.Coprime t B.Q) :
    (Nat.gcd t (List.ofFn B.q).prod == 1) = false := by
  rw [List.prod_ofFn]
  exact beq_false_of_ne hcop

private theorem rnsPolyResidues_zero_map {k : ℕ} (B : RNSBasis k) (d : ℕ) :
    ((List.ofFn B.q).map fun _ => List.replicate d 0) =
      rnsPolyResidues B (fun _ => (0 : Negacyclic (ZMod _) d)) := by
  rw [List.map_ofFn, rnsPolyResidues]
  exact congrArg List.ofFn <| funext fun _ => polyResidues_zero.symm

private theorem rnsModDownFromAuxResidues_zero {k k_aux d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ) :
    rnsModDownFromAuxResidues d (List.ofFn B.q) (List.ofFn B_aux.q) t
        (rnsPolyResidues (d := d) B (fun _ => 0))
        (rnsPolyResidues (d := d) B_aux (fun _ => 0)) =
      rnsPolyResidues (d := d) B (rnsModDownFromAux B B_aux t (fun _ => 0) (fun _ => 0)) := by
  have : NeZero B_aux.Q := ⟨B_aux.Q_ne_zero⟩
  have hδ0 : valMinAbsResidue B_aux.Q 0 = 0 := by
    simpa only [ZMod.val_zero, ZMod.valMinAbs_zero] using valMinAbsResidue_val (0 : ZMod B_aux.Q)
  have hzeroL : ∀ n, (List.replicate n 0).zip (List.replicate n 0) = List.replicate n (0, 0) :=
    fun n => by induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
  have h0 : (rnsPolyEquiv B_aux d).symm (fun _ => 0) = 0 := map_zero _
  rw [rnsModDownFromAuxResidues, rnsPolyResidues, rnsPolyResidues,
    rnsDecodePoly_eq B_aux (fun _ => 0), List.prod_ofFn, ← RNSBasis.Q]
  simp only [bgvRNSModDownPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn,
    rnsModDownFromAux, materializePoly_eq, bgvRNSModDownPoly, bgvRNSModDown, bgvRNSModDownDelta,
    h0, Negacyclic.coeffs_zero, Pi.zero_apply, neg_zero, zero_mul, ZMod.valMinAbs_zero,
    Int.cast_zero, mul_zero, add_zero, rnsPolyResidues, polyResidues_zero]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp only [Function.comp_apply, hzeroL, List.map_replicate, Nat.zero_mod, Nat.sub_zero,
    Nat.mod_self, Nat.zero_mul, hδ0, mul_zero, add_zero, Nat.cast_zero, Int.zero_emod,
    Int.toNat_zero]
  exact polyResidues_zero.symm

/-- `rnsBlockHybridModUpKeySwitchWithResidues` agrees with `rnsBlockHybridModUpKeySwitchWith` on
canonical residue tables, including the fail-closed `¬ Nat.Coprime t B.Q` zero branch and the
unconditional `dnum = 0` case (`hcop_BP` and `hcop_tP` gated on `dnum ≠ 0 →`). -/
theorem rnsBlockHybridModUpKeySwitchWithResidues_eq {k k_aux dnum d : ℕ}
    (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : d ≠ 0 → dnum ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → dnum ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q)
    (ext : Fin dnum → (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) ×
      (∀ r : Fin k_aux, Negacyclic (ZMod (B_aux.q r)) d))
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsBlockHybridModUpKeySwitchWithResidues d (List.ofFn B.q) (List.ofFn B_aux.q) t
        (List.ofFn fun j => rnsPolyResidues B (ext j).1)
        (List.ofFn fun j => rnsPolyResidues B_aux (ext j).2)
        (List.ofFn fun j => rnsCtResidues B (ksk_B j))
        (List.ofFn fun j => rnsCtResidues B_aux (ksk_aux j))
        (rnsCtResidues B ct_B) =
      rnsCtResidues B (rnsBlockHybridModUpKeySwitchWith B B_aux t ext ksk_B ksk_aux ct_B) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [rnsBlockHybridModUpKeySwitchWithResidues, rnsModDownFromAuxResidues,
      bgvRNSModDownPolyResidues, rnsPolyNegResidues, rnsPolyAddResidues, rnsCtResidues,
      rnsPolyResidues]
  by_cases hcop : Nat.Coprime t B.Q
  · have hgcd : (Nat.gcd t (List.ofFn B.q).prod == 1) = true := by
      rw [List.prod_ofFn]
      exact beq_iff_eq.mpr hcop
    have hm_B := rnsAccumNegInner_eq B (fun j => (ext j).1) (fun j i => (ksk_B j i).mask)
    have hm_A := rnsAccumNegInner_eq B_aux (fun j => (ext j).2) (fun j r => (ksk_aux j r).mask)
    have hb_B := rnsAccumNegInner_eq B (fun j => (ext j).1) (fun j i => (ksk_B j i).body)
    have hb_A := rnsAccumNegInner_eq B_aux (fun j => (ext j).2) (fun j r => (ksk_aux j r).body)
    dsimp only [rnsBlockHybridModUpKeySwitchWithResidues, rnsBlockHybridModUpKeySwitchWith]
    rw [hgcd, ite_eq_left hcop]
    simp only [↓reduceIte, List.map_ofFn, Function.comp_def, rnsCtResidues]
    rw [hm_B, hm_A, hb_B, hb_A]
    by_cases hdnum0 : dnum = 0
    · subst hdnum0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, materializePoly_eq]
      rw [rnsModDownFromAuxResidues_zero B B_aux t]
      simp only [rnsPolyResidues]
      rw [rnsPolyAddResidues_eq B]
      simp [materializeCiphertext_eq]
    · have hcop_t' : d ≠ 0 → ¬ B.Q ∣ t → Nat.Coprime t B_aux.Q :=
        fun hd _ => hcop_tP hd hk0 hdnum0 hcop
      rw [rnsModDownFromAuxResidues_eq B B_aux t (fun hd => hcop_BP hd hdnum0 hcop) hcop_t',
        rnsModDownFromAuxResidues_eq B B_aux t (fun hd => hcop_BP hd hdnum0 hcop) hcop_t']
      simp only [rnsPolyResidues]
      rw [rnsPolyAddResidues_eq B]
      simp [materializeCiphertext_eq]
  · dsimp only [rnsBlockHybridModUpKeySwitchWithResidues, rnsBlockHybridModUpKeySwitchWith]
    rw [rnsBasis_gcd_beq_false B t hcop, ite_eq_right hcop]
    simp only [Bool.false_eq_true, ↓reduceIte, rnsPolyResidues_zero_map B d, rnsCtResidues,
      Ciphertext.mask_zero, Ciphertext.body_zero]

/-- `rnsBlockHybridModUpExactKeySwitchResidues` agrees with `rnsBlockHybridModUpExactKeySwitch`
on canonical residue tables, including the fail-closed `¬ Nat.Coprime t B.Q` zero branch. -/
theorem rnsBlockHybridModUpExactKeySwitchResidues_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (m_sk t : ℕ)
    (hcop_BP : d ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q)
    (hcop_sk : d ≠ 0 → Nat.Coprime t B.Q → (1 < dnum ∨ 0 < k_aux) →
      ∀ j : Fin dnum, Nat.Coprime (π.blockMod B j) m_sk)
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i))
    (u_sk : Fin dnum → Negacyclic (ZMod m_sk) d) :
    rnsBlockHybridModUpExactKeySwitchResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) m_sk t
        (List.ofFn fun j => rnsCtResidues B (ksk_B j))
        (List.ofFn fun j => rnsCtResidues B_aux (ksk_aux j))
        (rnsCtResidues B ct_B)
        (List.ofFn fun j => polyResidues (u_sk j).coeffs) =
      rnsCtResidues B
        (rnsBlockHybridModUpExactKeySwitch π B B_aux m_sk t ksk_B ksk_aux ct_B u_sk) := by
  by_cases hcop : Nat.Coprime t B.Q
  · have hext :
        ((List.range (rnsBlockModsResidues (List.ofFn B.q) (rnsBlockAssignResidues π)).length).map
          fun j => rnsBlockModUpExactResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
            (rnsBlockAssignResidues π) m_sk (rnsCtResidues B ct_B).1
            ((List.ofFn fun j => polyResidues (u_sk j).coeffs).getD j []) j) =
          List.ofFn fun j =>
            (rnsPolyResidues B (rnsBlockModUpExact π B B_aux m_sk (fun i => (ct_B i).mask)
                u_sk j).1,
             rnsPolyResidues B_aux (rnsBlockModUpExact π B B_aux m_sk (fun i => (ct_B i).mask)
                u_sk j).2) := by
      rw [rnsBlockModsResidues_eq π B, List.length_ofFn, List.map_range_eq_ofFn]
      refine congrArg List.ofFn <| funext fun j => ?_
      rw [List.getD_ofFn_of_lt (fun l => polyResidues (u_sk l).coeffs) j.isLt []]
      exact rnsBlockModUpExactResidues_eq π B B_aux m_sk (fun i => (ct_B i).mask) u_sk j
        (fun hd hcond => hcop_sk hd hcop (hcond.imp id fun hnd =>
          Nat.pos_of_ne_zero fun hk0 => hnd (by subst hk0; simp [RNSBasis.Q])) j)
    dsimp only [rnsBlockHybridModUpExactKeySwitchResidues, rnsBlockHybridModUpExactKeySwitch]
    rw [hext, List.map_ofFn, List.map_ofFn]
    exact rnsBlockHybridModUpKeySwitchWithResidues_eq B B_aux t
      (fun hd _ => hcop_BP hd) (fun hd hk _ => hcop_tP hd hk) _ ksk_B ksk_aux ct_B
  · dsimp only [rnsBlockHybridModUpExactKeySwitchResidues, rnsBlockHybridModUpKeySwitchWithResidues,
      rnsBlockHybridModUpExactKeySwitch, rnsBlockHybridModUpKeySwitchWith]
    rw [rnsBasis_gcd_beq_false B t hcop, ite_eq_right hcop]
    simp only [Bool.false_eq_true, ↓reduceIte, rnsPolyResidues_zero_map B d, rnsCtResidues,
      Ciphertext.mask_zero, Ciphertext.body_zero]

/-- `rnsBlockHybridModUpFastKeySwitchResidues` agrees with `rnsBlockHybridModUpFastKeySwitch` on
canonical residue tables, including the fail-closed `¬ Nat.Coprime t B.Q` zero branch. -/
theorem rnsBlockHybridModUpFastKeySwitchResidues_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : d ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q)
    (ksk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (ksk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsBlockHybridModUpFastKeySwitchResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) t
        (List.ofFn fun j => rnsCtResidues B (ksk_B j))
        (List.ofFn fun j => rnsCtResidues B_aux (ksk_aux j))
        (rnsCtResidues B ct_B) =
      rnsCtResidues B (rnsBlockHybridModUpFastKeySwitch π B B_aux t ksk_B ksk_aux ct_B) := by
  have hext :
      ((List.range (rnsBlockModsResidues (List.ofFn B.q) (rnsBlockAssignResidues π)).length).map
        fun j => rnsBlockModUpFastResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) (rnsCtResidues B ct_B).1 j) =
        List.ofFn fun j =>
          (rnsPolyResidues B (rnsBlockModUpFast π B B_aux (fun i => (ct_B i).mask) j).1,
           rnsPolyResidues B_aux (rnsBlockModUpFast π B B_aux (fun i => (ct_B i).mask) j).2) := by
    rw [rnsBlockModsResidues_eq π B, List.length_ofFn, List.map_range_eq_ofFn]
    exact congrArg List.ofFn <| funext fun j =>
      rnsBlockModUpFastResidues_eq π B B_aux (fun i => (ct_B i).mask) j
  dsimp only [rnsBlockHybridModUpFastKeySwitchResidues, rnsBlockHybridModUpFastKeySwitch]
  rw [hext, List.map_ofFn, List.map_ofFn]
  exact rnsBlockHybridModUpKeySwitchWithResidues_eq B B_aux t
    (fun hd _ => hcop_BP hd) (fun hd hk _ => hcop_tP hd hk) _ ksk_B ksk_aux ct_B

/-- `rnsBlockHybridModUpFastRelinResidues` agrees with `rnsBlockHybridModUpFastRelin` on canonical
residue tables, including the fail-closed `¬ Nat.Coprime t B.Q` zero branch. -/
theorem rnsBlockHybridModUpFastRelinResidues_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t : ℕ)
    (hcop_BP : d ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q)
    (rlk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (rlk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (qct_B : ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d) :
    rnsBlockHybridModUpFastRelinResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) t
        (List.ofFn fun j => rnsCtResidues B (rlk_B j))
        (List.ofFn fun j => rnsCtResidues B_aux (rlk_aux j))
        (rnsPolyResidues B fun i => (qct_B i).c0)
        (rnsPolyResidues B fun i => (qct_B i).c1)
        (rnsPolyResidues B fun i => (qct_B i).c2) =
      rnsCtResidues B (rnsBlockHybridModUpFastRelin π B B_aux t rlk_B rlk_aux qct_B) := by
  by_cases hcop : Nat.Coprime t B.Q
  · have hgcd : (Nat.gcd t (List.ofFn B.q).prod == 1) = true := by
      rw [List.prod_ofFn]
      exact beq_iff_eq.mpr hcop
    let ctIn : ∀ i : Fin k, Ciphertext d (B.q i) :=
      fun i => materializeCiphertext ⟨-(qct_B i).c2, (qct_B i).c0⟩
    let ctBase : ∀ i : Fin k, Ciphertext d (B.q i) := fun i => ⟨-(qct_B i).c1, 0⟩
    dsimp only [rnsBlockHybridModUpFastRelinResidues, rnsBlockHybridModUpFastRelin]
    rw [hgcd, ite_eq_left hcop]
    simp only [↓reduceIte, rnsPolyNegResidues_eq B, rnsPolyResidues_zero_map B d]
    rw [show (rnsPolyResidues B fun i => -(qct_B i).c2,
          rnsPolyResidues B fun i => (qct_B i).c0) = rnsCtResidues B ctIn by
        simp [rnsCtResidues, ctIn, materializeCiphertext_eq],
      show (rnsPolyResidues B fun i => -(qct_B i).c1,
          rnsPolyResidues B fun i => (0 : Negacyclic (ZMod (B.q i)) d)) = rnsCtResidues B ctBase
        from rfl,
      rnsBlockHybridModUpFastKeySwitchResidues_eq π B B_aux t hcop_BP hcop_tP rlk_B rlk_aux ctIn,
      rnsCtAddResidues_eq B ctBase]
    simp [rnsCtResidues, ctIn, ctBase, materializeCiphertext_eq]
  · dsimp only [rnsBlockHybridModUpFastRelinResidues, rnsBlockHybridModUpFastRelin]
    rw [rnsBasis_gcd_beq_false B t hcop, ite_eq_right hcop]
    simp only [Bool.false_eq_true, ↓reduceIte, rnsPolyResidues_zero_map B d, rnsCtResidues,
      Ciphertext.mask_zero, Ciphertext.body_zero]

/-- `rnsBlockHybridModUpFastAutomorphKeySwitchResidues` agrees with
`rnsBlockHybridModUpFastAutomorphKeySwitch` on canonical residue tables, including the fail-closed
`¬ Nat.Coprime t B.Q` zero branch. -/
theorem rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (B_aux : RNSBasis k_aux) (t g : ℕ)
    (hg : Odd g)
    (hcop_BP : d ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime B.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.Q → Nat.Coprime t B_aux.Q)
    (autk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.q i))
    (autk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r))
    (ct_B : ∀ i : Fin k, Ciphertext d (B.q i)) :
    rnsBlockHybridModUpFastAutomorphKeySwitchResidues d (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) t g
        (List.ofFn fun j => rnsCtResidues B (autk_B j))
        (List.ofFn fun j => rnsCtResidues B_aux (autk_aux j))
        (rnsCtResidues B ct_B) =
      rnsCtResidues B
        (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux t g hg autk_B autk_aux ct_B) := by
  have haut (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
      ((List.ofFn B.q).zip (rnsPolyResidues B f)).map
          (fun (q, p) => galoisAutomorphResidues d q (if d = 0 then 0 else g % (2 * d)) p) =
        rnsPolyResidues B fun i => galoisAutomorph g hg (f i) := by
    rw [rnsPolyResidues, Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn, rnsPolyResidues]
    refine congrArg List.ofFn <| funext fun i => ?_
    cases d with
    | zero => simp [galoisAutomorphResidues, polyResidues]
    | succ d =>
      simpa only [Nat.add_one_ne_zero, ↓reduceIte, Function.comp_apply] using
        galoisAutomorphResidues_mod_polyResidues (fun _ => B.q_ne_zero i) g hg (f i)
  dsimp only [rnsBlockHybridModUpFastAutomorphKeySwitchResidues,
    rnsBlockHybridModUpFastAutomorphKeySwitch]
  rw [show (((List.ofFn B.q).zip (rnsCtResidues B ct_B).1).map
          fun (q, p) => galoisAutomorphResidues d q (if d = 0 then 0 else g % (2 * d)) p,
        ((List.ofFn B.q).zip (rnsCtResidues B ct_B).2).map
          fun (q, p) => galoisAutomorphResidues d q (if d = 0 then 0 else g % (2 * d)) p) =
      rnsCtResidues B fun i => materializeCiphertext ((ct_B i).mapAut g hg) by
    rw [rnsCtResidues, haut, haut]
    simp [rnsCtResidues, materializeCiphertext_eq, Ciphertext.mapAut]]
  exact rnsBlockHybridModUpFastKeySwitchResidues_eq π B B_aux t hcop_BP hcop_tP autk_B autk_aux _

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `rnsBlockDigitLimbResidues` is computable in uniform polynomial time with binary `qs`,
`assign`, `limbs`, and `j` (no degree parameter `d`). -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockDigitLimbResidues {α : Type} {enc : α ↪ List Bool}
    {qs assign : α → List ℕ} {limbs : α → List (List ℕ)} {j : α → ℕ}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun x => rnsBlockDigitLimbResidues (qs x) (assign x) (limbs x) (j x))
      enc encPolyVecResidues := by
  have hsub : ComputableInPolyTime
      (fun x => ((qs x).zip ((limbs x).zip (assign x))).filter fun (_, _, blk) => blk == j x)
      enc (encList (encProd encNat (encProd (encList encNat) encNat))) :=
    ComputableInPolyTime.filterWithInput (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun x => ((((qs x).zip ((limbs x).zip (assign x))).filter
        fun (_, _, blk) => blk == j x).map Prod.fst).prod) enc encNat := by realize_ppt
  have _ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
    ComputableInPolyTime.binary_prod.comp hqs
  unfold rnsBlockDigitLimbResidues
  dsimp only
  refine ComputableInPolyTime.mapWithInput hsub ?_
  realize_ppt

/-- `rnsModDownFromAuxResidues` is computable in uniform polynomial time with unary `d` and binary
`qs`, `qs_aux`, `t`, `p_B`, and `p_aux`. -/
@[fun_prop]
theorem computableInPolyTime_rnsModDownFromAuxResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {qs qs_aux : α → List ℕ} {p_B p_aux : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hp_B : ComputableInPolyTime p_B enc encPolyVecResidues)
    (hp_aux : ComputableInPolyTime p_aux enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rnsModDownFromAuxResidues (d x) (qs x) (qs_aux x) (t x) (p_B x) (p_aux x))
      enc encPolyVecResidues := by
  realize_ppt [rnsModDownFromAuxResidues]

/-- `rnsBlockModUpExactResidues` is computable in uniform polynomial time with unary `d` and binary
`qs`, `qs_aux`, `assign`, `m_sk`, `limbs`, `u_sk_j`, and `j`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockModUpExactResidues {α : Type} {enc : α ↪ List Bool}
    {d m_sk j : α → ℕ} {qs qs_aux assign u_sk_j : α → List ℕ} {limbs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hms : ComputableInPolyTime m_sk enc encNat)
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues)
    (husk : ComputableInPolyTime u_sk_j enc (encList encNat))
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime
      (fun x => rnsBlockModUpExactResidues (d x) (qs x) (qs_aux x) (assign x) (m_sk x)
        (limbs x) (u_sk_j x) (j x))
      enc (encProd encPolyVecResidues encPolyVecResidues) := by
  have hcols_α : ComputableInPolyTime (fun x =>
      let subQs := rnsBlockSubModsResidues (qs x) (assign x) (j x)
      let Q_j := subQs.prod
      let sh := (Q_j - 1) / 2
      let u_limbs := rnsBlockDigitLimbResidues (qs x) (assign x) (limbs x) (j x)
      let u_sh := (subQs.zip u_limbs).map fun (q, limb) => limb.map fun y => (y + sh) % q
      let r_sh := (u_sk_j x).map fun y => (y + sh) % m_sk x
      let qj_inv := BinaryGcd.modInv Q_j (m_sk x)
      (List.range (d x)).map fun r =>
        let col := u_sh.map fun limb => limb.getD r 0
        let b_sk := fastBconvResidues subQs col (m_sk x)
        let diff := (b_sk + m_sk x - r_sh.getD r 0) % m_sk x
        (col, diff * qj_inv % m_sk x))
      enc (encList (encProd (encList encNat) encNat)) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    realize_ppt
  have hmap (subQs : α → List ℕ) (cols : α → List (List ℕ × ℕ)) (ms : α → List ℕ)
      (hsq : ComputableInPolyTime subQs enc (encList encNat))
      (hc : ComputableInPolyTime cols enc (encList (encProd (encList encNat) encNat)))
      (hm : ComputableInPolyTime ms enc (encList encNat)) :
      ComputableInPolyTime (fun x =>
        let Q_j := (subQs x).prod
        let sh := (Q_j - 1) / 2
        (ms x).map fun p => (cols x).map fun (col, α_sk) =>
          let b_p := fastBconvResidues (subQs x) col p
          let corr := (b_p + p - α_sk * (Q_j % p) % p) % p
          (corr + p - sh % p) % p) enc encPolyVecResidues := by realize_ppt
  unfold rnsBlockModUpExactResidues
  exact ComputableInPolyTime.pair (hmap _ _ qs (by fun_prop) hcols_α hqs)
    (hmap _ _ qs_aux (by fun_prop) hcols_α hqs_aux)

/-- `rnsBlockModUpFastResidues` is computable in uniform polynomial time with unary `d` and binary
`qs`, `qs_aux`, `assign`, `limbs`, and `j`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockModUpFastResidues {α : Type} {enc : α ↪ List Bool}
    {d j : α → ℕ} {qs qs_aux assign : α → List ℕ} {limbs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hlimbs : ComputableInPolyTime limbs enc encPolyVecResidues)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime
      (fun x => rnsBlockModUpFastResidues (d x) (qs x) (qs_aux x) (assign x) (limbs x) (j x))
      enc (encProd encPolyVecResidues encPolyVecResidues) := by
  unfold rnsBlockModUpFastResidues
  realize_ppt

private theorem computableInPolyTime_rnsAccumNegInner {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {ms : α → List ℕ} {es ps : α → List (List (List ℕ))}
    (hd : ComputableInPolyTime d enc encUnary)
    (hms : ComputableInPolyTime ms enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encPolyVecResidues))
    (hps : ComputableInPolyTime ps enc (encList encPolyVecResidues)) :
    ComputableInPolyTime
      (fun x => rnsPolyNegResidues (ms x) <|
        (List.range (ms x).length).map fun i =>
          negacyclicInnerResidues (d x) ((ms x).getD i 0)
            ((es x).map fun e => e.getD i [])
            ((ps x).map fun p => p.getD i []))
      enc encPolyVecResidues := by
  have _ : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
  have _ : ComputableInPolyTime
      (fun x => (List.range (ms x).length).map fun i =>
        negacyclicInnerResidues (d x) ((ms x).getD i 0)
          ((es x).map fun e => e.getD i [])
          ((ps x).map fun p => p.getD i []))
      enc encPolyVecResidues := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    realize_ppt
  realize_ppt

/-- `rnsBlockHybridModUpKeySwitchWithResidues` is computable in uniform polynomial time with unary
`d` and binary `qs`, `qs_aux`, `t`, `ext_B`, `ext_aux`, `ksk_B`, `ksk_aux`, and `ct_B`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridModUpKeySwitchWithResidues {α : Type}
    {enc : α ↪ List Bool} {d t : α → ℕ} {qs qs_aux : α → List ℕ}
    {ext_B ext_aux : α → List (List (List ℕ))}
    {ksk_B ksk_aux : α → List (List (List ℕ) × List (List ℕ))}
    {ct_B : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hext_B : ComputableInPolyTime ext_B enc (encList encPolyVecResidues))
    (hext_aux : ComputableInPolyTime ext_aux enc (encList encPolyVecResidues))
    (hksk_B : ComputableInPolyTime ksk_B enc (encList encRNSCtResidues))
    (hksk_aux : ComputableInPolyTime ksk_aux enc (encList encRNSCtResidues))
    (hct_B : ComputableInPolyTime ct_B enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridModUpKeySwitchWithResidues (d x) (qs x) (qs_aux x) (t x)
        (ext_B x) (ext_aux x) (ksk_B x) (ksk_aux x) (ct_B x))
      enc encRNSCtResidues := by
  have hkBf : ComputableInPolyTime (fun x => (ksk_B x).map Prod.fst)
      enc (encList encPolyVecResidues) := by realize_ppt
  have hkBs : ComputableInPolyTime (fun x => (ksk_B x).map Prod.snd)
      enc (encList encPolyVecResidues) := by realize_ppt
  have hkAf : ComputableInPolyTime (fun x => (ksk_aux x).map Prod.fst)
      enc (encList encPolyVecResidues) := by realize_ppt
  have hkAs : ComputableInPolyTime (fun x => (ksk_aux x).map Prod.snd)
      enc (encList encPolyVecResidues) := by realize_ppt
  have _ := computableInPolyTime_rnsAccumNegInner hd hqs hext_B hkBf
  have _ := computableInPolyTime_rnsAccumNegInner hd hqs_aux hext_aux hkAf
  have _ := computableInPolyTime_rnsAccumNegInner hd hqs hext_B hkBs
  have _ := computableInPolyTime_rnsAccumNegInner hd hqs_aux hext_aux hkAs
  have hgcd : ComputableInPolyTime (fun x => Nat.gcd (t x) (qs x).prod == 1) enc encBool := by
    have _ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
      ComputableInPolyTime.binary_prod.comp hqs
    realize_ppt
  unfold rnsBlockHybridModUpKeySwitchWithResidues
  dsimp only
  refine ComputableInPolyTime.ite hgcd ?_ ?_
  · realize_ppt
  · realize_ppt

/-- `rnsBlockHybridModUpExactKeySwitchResidues` is computable in uniform polynomial time with
unary `d` and binary `qs`, `qs_aux`, `assign`, `m_sk`, `t`, `ksk_B`, `ksk_aux`, `ct_B`, and
`u_sk`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridModUpExactKeySwitchResidues {α : Type}
    {enc : α ↪ List Bool} {d m_sk t : α → ℕ} {qs qs_aux assign : α → List ℕ}
    {ksk_B ksk_aux : α → List (List (List ℕ) × List (List ℕ))}
    {ct_B : α → List (List ℕ) × List (List ℕ)} {u_sk : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hms : ComputableInPolyTime m_sk enc encNat)
    (ht : ComputableInPolyTime t enc encNat)
    (hksk_B : ComputableInPolyTime ksk_B enc (encList encRNSCtResidues))
    (hksk_aux : ComputableInPolyTime ksk_aux enc (encList encRNSCtResidues))
    (hct_B : ComputableInPolyTime ct_B enc encRNSCtResidues)
    (husk : ComputableInPolyTime u_sk enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridModUpExactKeySwitchResidues (d x) (qs x) (qs_aux x) (assign x)
        (m_sk x) (t x) (ksk_B x) (ksk_aux x) (ct_B x) (u_sk x))
      enc encRNSCtResidues := by
  have hext : ComputableInPolyTime
      (fun x => (List.range (rnsBlockModsResidues (qs x) (assign x)).length).map fun j =>
        rnsBlockModUpExactResidues (d x) (qs x) (qs_aux x) (assign x) (m_sk x) (ct_B x).1
          ((u_sk x).getD j []) j)
      enc (encList encRNSCtResidues) := by
    have _ : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    exact computableInPolyTime_rnsBlockModUpExactResidues (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt) (by fun_prop)
  unfold rnsBlockHybridModUpExactKeySwitchResidues
  exact computableInPolyTime_rnsBlockHybridModUpKeySwitchWithResidues hd hqs hqs_aux ht
    (by realize_ppt) (by realize_ppt) hksk_B hksk_aux hct_B

/-- `rnsBlockHybridModUpFastKeySwitchResidues` is computable in uniform polynomial time with unary
`d` and binary `qs`, `qs_aux`, `assign`, `t`, `ksk_B`, `ksk_aux`, and `ct_B`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridModUpFastKeySwitchResidues {α : Type}
    {enc : α ↪ List Bool} {d t : α → ℕ} {qs qs_aux assign : α → List ℕ}
    {ksk_B ksk_aux : α → List (List (List ℕ) × List (List ℕ))}
    {ct_B : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hksk_B : ComputableInPolyTime ksk_B enc (encList encRNSCtResidues))
    (hksk_aux : ComputableInPolyTime ksk_aux enc (encList encRNSCtResidues))
    (hct_B : ComputableInPolyTime ct_B enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridModUpFastKeySwitchResidues (d x) (qs x) (qs_aux x) (assign x)
        (t x) (ksk_B x) (ksk_aux x) (ct_B x))
      enc encRNSCtResidues := by
  have hext : ComputableInPolyTime
      (fun x => (List.range (rnsBlockModsResidues (qs x) (assign x)).length).map fun j =>
        rnsBlockModUpFastResidues (d x) (qs x) (qs_aux x) (assign x) (ct_B x).1 j)
      enc (encList encRNSCtResidues) := by
    have _ : ComputableInPolyTime (fun p : α × ℕ => p.2) (encProd enc encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd enc encUnary)
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    exact computableInPolyTime_rnsBlockModUpFastResidues (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  unfold rnsBlockHybridModUpFastKeySwitchResidues
  exact computableInPolyTime_rnsBlockHybridModUpKeySwitchWithResidues hd hqs hqs_aux ht
    (by realize_ppt) (by realize_ppt) hksk_B hksk_aux hct_B

/-- `rnsBlockHybridModUpFastRelinResidues` is computable in uniform polynomial time with unary `d`
and binary `qs`, `qs_aux`, `assign`, `t`, `rlk_B`, `rlk_aux`, `c0`, `c1`, and `c2`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridModUpFastRelinResidues {α : Type}
    {enc : α ↪ List Bool} {d t : α → ℕ} {qs qs_aux assign : α → List ℕ}
    {rlk_B rlk_aux : α → List (List (List ℕ) × List (List ℕ))}
    {c0 c1 c2 : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hrlk_B : ComputableInPolyTime rlk_B enc (encList encRNSCtResidues))
    (hrlk_aux : ComputableInPolyTime rlk_aux enc (encList encRNSCtResidues))
    (hc0 : ComputableInPolyTime c0 enc encPolyVecResidues)
    (hc1 : ComputableInPolyTime c1 enc encPolyVecResidues)
    (hc2 : ComputableInPolyTime c2 enc encPolyVecResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridModUpFastRelinResidues (d x) (qs x) (qs_aux x) (assign x)
        (t x) (rlk_B x) (rlk_aux x) (c0 x) (c1 x) (c2 x))
      enc encRNSCtResidues := by
  have hgcd : ComputableInPolyTime (fun x => Nat.gcd (t x) (qs x).prod == 1) enc encBool := by
    have _ : ComputableInPolyTime (fun x => (qs x).prod) enc encNat :=
      ComputableInPolyTime.binary_prod.comp hqs
    realize_ppt
  unfold rnsBlockHybridModUpFastRelinResidues
  dsimp only
  refine ComputableInPolyTime.ite hgcd ?_ ?_
  · realize_ppt
  · realize_ppt

/-- `rnsBlockHybridModUpFastAutomorphKeySwitchResidues` is computable in uniform polynomial time
with unary `d` and binary `qs`, `qs_aux`, `assign`, `t`, `g`, `autk_B`, `autk_aux`, and `ct_B`. -/
@[fun_prop]
theorem computableInPolyTime_rnsBlockHybridModUpFastAutomorphKeySwitchResidues {α : Type}
    {enc : α ↪ List Bool} {d t g : α → ℕ} {qs qs_aux assign : α → List ℕ}
    {autk_B autk_aux : α → List (List (List ℕ) × List (List ℕ))}
    {ct_B : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (ht : ComputableInPolyTime t enc encNat)
    (hg : ComputableInPolyTime g enc encNat)
    (hautk_B : ComputableInPolyTime autk_B enc (encList encRNSCtResidues))
    (hautk_aux : ComputableInPolyTime autk_aux enc (encList encRNSCtResidues))
    (hct_B : ComputableInPolyTime ct_B enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => rnsBlockHybridModUpFastAutomorphKeySwitchResidues (d x) (qs x) (qs_aux x)
        (assign x) (t x) (g x) (autk_B x) (autk_aux x) (ct_B x))
      enc encRNSCtResidues := by
  have hg' : ComputableInPolyTime
      (fun x => if d x = 0 then 0 else g x % (2 * d x)) enc encUnary := by
    have hmin : (fun x => if d x = 0 then 0 else g x % (2 * d x)) =
        fun x => min (2 * d x) (g x % (2 * d x)) := by
      funext x
      by_cases h : d x = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact (Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ (by omega)))).symm
    rw [hmin]
    exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (by realize_ppt)
  have hmap (f : α → List (List ℕ)) (hf : ComputableInPolyTime f enc encPolyVecResidues) :
      ComputableInPolyTime
        (fun x => ((qs x).zip (f x)).map fun (q, p) =>
          galoisAutomorphResidues (d x) q (if d x = 0 then 0 else g x % (2 * d x)) p)
        enc encPolyVecResidues := by
    refine ComputableInPolyTime.mapWithInput (by realize_ppt) ?_
    realize_ppt
  have _ := hmap (fun x => (ct_B x).1) (by fun_prop)
  have _ := hmap (fun x => (ct_B x).2) (by fun_prop)
  unfold rnsBlockHybridModUpFastAutomorphKeySwitchResidues
  realize_ppt

/-! ### 4. Concrete Non-Degenerate, Boundary, and Separation Witnesses -/

private def witModUpNatB : RNSBasis 3 where
  q := ![3, 5, 7]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witModUpNatAux : RNSBasis 2 where
  q := ![11, 13]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witModUpNatPart : RNSBlockPartition 3 2 where
  assign := ![0, 0, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

private noncomputable def witModUpNatLimbs : ∀ i : Fin 3, Negacyclic (ZMod (witModUpNatB.q i)) 2
  | 0 => Negacyclic.ofCoeffs ![1, 2]
  | 1 => Negacyclic.ofCoeffs ![4, 1]
  | 2 => Negacyclic.ofCoeffs ![4, 3]

private noncomputable def witModUpNatCt : ∀ i : Fin 3, Ciphertext 2 (witModUpNatB.q i) :=
  fun i => ⟨witModUpNatLimbs i, Negacyclic.ofCoeffs ![1, 1]⟩

private noncomputable def witModUpNatKskB : Fin 2 → ∀ i : Fin 3, Ciphertext 2 (witModUpNatB.q i)
  | 0, _ => ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩
  | 1, _ => ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]⟩

private noncomputable def witModUpNatKskAux : Fin 2 → ∀ r : Fin 2, Ciphertext 2 (witModUpNatAux.q r)
  | 0, _ => ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 3]⟩
  | 1, _ => ⟨Negacyclic.ofCoeffs ![1, 4], Negacyclic.ofCoeffs ![3, 2]⟩

private def witModUpNatKskBLit : List (List (List ℕ) × List (List ℕ)) :=
  [([[1, 0], [1, 0], [1, 0]], [[0, 1], [0, 1], [0, 1]]),
   ([[0, 1], [0, 1], [0, 1]], [[1, 0], [1, 0], [1, 0]])]

private def witModUpNatKskAuxLit : List (List (List ℕ) × List (List ℕ)) :=
  [([[2, 1], [2, 1]], [[1, 3], [1, 3]]),
   ([[1, 4], [1, 4]], [[3, 2], [3, 2]])]

-- Active multi-block witness part 1 (`k = 3`, `dnum = 2`, `Q = 105`, `P = 143`, `d = 2`,
-- `m_sk = 2`): pinned `decide +kernel` outputs for `DigitLimb`, `ModDown`, `ModUpExact`,
-- `ModUpFast`, and the `α ≠ 0` fast-vs-exact discrepancy (`3` vs `7` modulo `11`).
private example :
    let B := witModUpNatB
    let B_aux := witModUpNatAux
    let π := witModUpNatPart
    let p_aux : ∀ r : Fin 2, Negacyclic (ZMod (B_aux.q r)) 2 := fun _ =>
      Negacyclic.ofCoeffs ![3, 5]
    rnsBlockDigitLimbResidues [3, 5, 7] [0, 0, 1] [[1, 2], [4, 1], [4, 3]] 0 =
        [[1, 2], [2, 3]] ∧
      rnsBlockDigitLimbResidues (List.ofFn B.q) (rnsBlockAssignResidues π)
          (rnsPolyResidues B witModUpNatLimbs) 0 =
        rnsPolyResidues (π.blockSubBasis B 0) (rnsBlockDigitLimb π B witModUpNatLimbs 0) ∧
      rnsModDownFromAuxResidues 2 [3, 5, 7] [11, 13] 2 [[1, 2], [4, 1], [4, 3]] [[3, 5], [3, 5]] =
        [[0, 1], [3, 3], [6, 5]] ∧
      rnsModDownFromAuxResidues 2 (List.ofFn B.q) (List.ofFn B_aux.q) 2
          (rnsPolyResidues B witModUpNatLimbs) (rnsPolyResidues B_aux p_aux) =
        rnsPolyResidues B (rnsModDownFromAux B B_aux 2 witModUpNatLimbs p_aux) ∧
      rnsBlockModUpExactResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2
          [[1, 2], [4, 1], [4, 3]] [1, 0] 0 = ([[1, 2], [2, 3], [0, 6]], [[7, 0], [7, 4]]) ∧
      rnsBlockModUpFastResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] [[1, 2], [4, 1], [4, 3]] 0 =
        ([[1, 2], [2, 3], [6, 1]], [[3, 8], [5, 8]]) ∧
      rnsBlockModUpExactResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2
          [[1, 0], [4, 0], [4, 0]] [1, 0] 0 = ([[1, 0], [2, 0], [0, 0]], [[7, 0], [7, 0]]) ∧
      rnsBlockModUpFastResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] [[1, 0], [4, 0], [4, 0]] 0 =
        ([[1, 0], [2, 0], [6, 0]], [[3, 0], [5, 0]]) := by
  intro B B_aux π p_aux
  exact ⟨by decide +kernel,
    rnsBlockDigitLimbResidues_eq π B witModUpNatLimbs 0,
    by decide +kernel,
    rnsModDownFromAuxResidues_eq B B_aux 2 (fun _ => by decide) (fun _ _ => by decide)
      witModUpNatLimbs p_aux,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Active multi-block witness part 2: pinned outputs and `*_eq` agreements for `ExactKS`, `FastKS`,
-- `FastRelin`, and `FastAutomorph`.
private example :
    let B := witModUpNatB
    let B_aux := witModUpNatAux
    let π := witModUpNatPart
    let qs := List.ofFn B.q
    let qs_aux := List.ofFn B_aux.q
    let assign := rnsBlockAssignResidues π
    let hg : Odd 3 := by decide
    let u_sk : Fin 2 → Negacyclic (ZMod 2) 2
      | 0 => Negacyclic.ofCoeffs ![1, 0]
      | 1 => Negacyclic.ofCoeffs ![0, 1]
    let qct_B : ∀ i : Fin 3, QuadCiphertext (ZMod (B.q i)) 2 := fun i =>
      ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1], witModUpNatLimbs i⟩
    let kBR := List.ofFn fun j => rnsCtResidues B (witModUpNatKskB j)
    let kAR := List.ofFn fun j => rnsCtResidues B_aux (witModUpNatKskAux j)
    rnsBlockHybridModUpExactKeySwitchResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2 2
          witModUpNatKskBLit witModUpNatKskAuxLit
          ([[1, 2], [4, 1], [4, 3]], [[1, 1], [1, 1], [1, 1]]) [[1, 0], [0, 1]] =
        ([[2, 0], [0, 1], [1, 0]], [[2, 2], [0, 2], [6, 3]]) ∧
      rnsBlockHybridModUpExactKeySwitchResidues 2 qs qs_aux assign 2 2 kBR kAR
          (rnsCtResidues B witModUpNatCt) (List.ofFn fun j => polyResidues (u_sk j).coeffs) =
        rnsCtResidues B (rnsBlockHybridModUpExactKeySwitch π B B_aux 2 2
          witModUpNatKskB witModUpNatKskAux witModUpNatCt u_sk) ∧
      rnsBlockHybridModUpFastKeySwitchResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2
          witModUpNatKskBLit witModUpNatKskAuxLit
          ([[1, 2], [4, 1], [4, 3]], [[1, 1], [1, 1], [1, 1]]) =
        ([[2, 1], [0, 4], [1, 6]], [[2, 1], [0, 1], [4, 4]]) ∧
      rnsBlockHybridModUpFastKeySwitchResidues 2 qs qs_aux assign 1 kBR kAR
          (rnsCtResidues B witModUpNatCt) =
        rnsCtResidues B (rnsBlockHybridModUpFastKeySwitch π B B_aux 1
          witModUpNatKskB witModUpNatKskAux witModUpNatCt) ∧
      rnsBlockHybridModUpFastRelinResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2
          witModUpNatKskBLit witModUpNatKskAuxLit
          [[1, 0], [1, 0], [1, 0]] [[0, 1], [0, 1], [0, 1]] [[1, 2], [4, 1], [4, 3]] =
        ([[1, 1], [0, 0], [6, 0]], [[0, 0], [2, 0], [5, 4]]) ∧
      rnsBlockHybridModUpFastRelinResidues 2 qs qs_aux assign 2 kBR kAR
          (rnsPolyResidues B fun i => (qct_B i).c0)
          (rnsPolyResidues B fun i => (qct_B i).c1)
          (rnsPolyResidues B fun i => (qct_B i).c2) =
        rnsCtResidues B (rnsBlockHybridModUpFastRelin π B B_aux 2
          witModUpNatKskB witModUpNatKskAux qct_B) ∧
      rnsBlockHybridModUpFastAutomorphKeySwitchResidues 2 [3, 5, 7] [11, 13] [0, 0, 1] 2 3
          witModUpNatKskBLit witModUpNatKskAuxLit
          ([[1, 2], [4, 1], [4, 3]], [[1, 1], [1, 1], [1, 1]]) =
        ([[2, 2], [1, 0], [1, 1]], [[1, 0], [1, 3], [5, 2]]) ∧
      rnsBlockHybridModUpFastAutomorphKeySwitchResidues 2 qs qs_aux assign 2 3 kBR kAR
          (rnsCtResidues B witModUpNatCt) =
        rnsCtResidues B (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux 2 3 hg
          witModUpNatKskB witModUpNatKskAux witModUpNatCt) := by
  intro B B_aux π qs qs_aux assign hg u_sk qct_B kBR kAR
  exact ⟨by decide +kernel,
    rnsBlockHybridModUpExactKeySwitchResidues_eq π B B_aux 2 2
      (fun _ _ => by decide) (fun _ _ _ => by decide)
      (fun _ _ _ j => by
        fin_cases j
        · decide
        · decide)
      witModUpNatKskB witModUpNatKskAux witModUpNatCt u_sk,
    by decide +kernel,
    rnsBlockHybridModUpFastKeySwitchResidues_eq π B B_aux 1
      (fun _ _ => by decide) (fun _ _ _ => Nat.coprime_one_left _)
      witModUpNatKskB witModUpNatKskAux witModUpNatCt,
    by decide +kernel,
    rnsBlockHybridModUpFastRelinResidues_eq π B B_aux 2
      (fun _ _ => by decide) (fun _ _ _ => by decide)
      witModUpNatKskB witModUpNatKskAux qct_B,
    by decide +kernel,
    rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq π B B_aux 2 3 hg
      (fun _ _ => by decide) (fun _ _ _ => by decide)
      witModUpNatKskB witModUpNatKskAux witModUpNatCt⟩

-- Boundary witnesses: `d = 0`, `k = 0`/`dnum = 0`, `k_aux = 0`, `dnum = 1 ∧ k_aux = 0 ∧ m_sk = 0`,
-- and `t = 1`.
private example :
    let B := witModUpNatB
    let B_aux := witModUpNatAux
    let π := witModUpNatPart
    let B0 : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let π0 : RNSBlockPartition 0 0 := RNSBlockPartition.fine 0
    let B1 : RNSBasis 1 := ⟨![3], fun i => by
        rw [Fin.eq_zero i]
        decide,
      fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩
    let π1 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let z0 := rnsCtResidues (d := 0) B (fun _ => 0)
    let zK0 := rnsCtResidues (d := 2) B0 (fun i => i.elim0)
    let z1 := rnsPolyResidues (d := 1) B1 (fun _ => 1)
    rnsBlockDigitLimbResidues [3, 5, 7] [0, 0, 1] [[], [], []] 0 = [[], []] ∧
      rnsModDownFromAuxResidues 0 (List.ofFn B.q) (List.ofFn B_aux.q) 3
          (rnsPolyResidues (d := 0) B (fun _ => 0)) (rnsPolyResidues (d := 0) B_aux (fun _ => 0)) =
        rnsPolyResidues (d := 0) B (rnsModDownFromAux B B_aux 3 (fun _ => 0) (fun _ => 0)) ∧
      rnsBlockModUpExactResidues 1 (List.ofFn B1.q) [] (rnsBlockAssignResidues π1) 0 z1 [0] 0 =
        (rnsPolyResidues (d := 1) B1 (rnsBlockModUpExact π1 B1 B0 0 (fun _ => 1) (fun _ => 0) 0).1,
         rnsPolyResidues (d := 1) B0
           (rnsBlockModUpExact π1 B1 B0 0 (fun _ => 1) (fun _ => 0) 0).2) ∧
      rnsBlockHybridModUpExactKeySwitchResidues 2 [] (List.ofFn B_aux.q) [] 0 11 [] [] zK0 [] =
        rnsCtResidues (d := 2) B0 (rnsBlockHybridModUpExactKeySwitch π0 B0 B_aux 0 11
          Fin.elim0 Fin.elim0 (fun i => i.elim0) Fin.elim0) ∧
      rnsBlockHybridModUpFastKeySwitchResidues 2 (List.ofFn B.q) [] (rnsBlockAssignResidues π) 1
          (List.ofFn fun j => rnsCtResidues B (witModUpNatKskB j)) [([], []), ([], [])]
          (rnsCtResidues B witModUpNatCt) =
        rnsCtResidues (d := 2) B (rnsBlockHybridModUpFastKeySwitch π B B0 1
          witModUpNatKskB (fun _ r => r.elim0) witModUpNatCt) ∧
      rnsBlockHybridModUpExactKeySwitchResidues 0 (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) 0 3
          [([[], [], []], [[], [], []]), ([[], [], []], [[], [], []])]
          [([[], []], [[], []]), ([[], []], [[], []])] z0 [[], []] =
        rnsCtResidues (d := 0) B (rnsBlockHybridModUpExactKeySwitch π B B_aux 0 3
          (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)) := by
  intro B B_aux π B0 π0 B1 π1 z0 zK0 z1
  refine ⟨by decide,
    rnsModDownFromAuxResidues_eq B B_aux 3 (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun _ => 0) (fun _ => 0),
    ?_, ?_, ?_, ?_⟩
  · have h := rnsBlockModUpExactResidues_eq (d := 1) π1 B1 B0 0 (fun _ => 1) (fun _ => 0) 0
      (fun _ h => by
        rcases h with h1 | h2
        · exact absurd h1 (by decide)
        · exact absurd (by simp [B0, RNSBasis.Q]) h2)
    rw [show polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs = [0] from rfl,
      show List.ofFn B0.q = [] from rfl,
      show ((0 : Fin 1).val) = 0 from rfl,
      show rnsPolyResidues (d := 1) B1 (fun _ => 1) = z1 from rfl] at h
    exact h
  · have h := rnsBlockHybridModUpExactKeySwitchResidues_eq (d := 2) π0 B0 B_aux 0 11
      (fun _ _ => by simp [B0, RNSBasis.Q]) (fun _ hk => absurd rfl hk)
      (fun _ _ _ j => j.elim0) Fin.elim0 Fin.elim0 (fun i => i.elim0) Fin.elim0
    simpa only [List.ofFn_zero, rnsBlockAssignResidues] using h
  · have h := rnsBlockHybridModUpFastKeySwitchResidues_eq π B B0 1
      (fun _ _ => by simp [B0, RNSBasis.Q]) (fun _ _ _ => Nat.coprime_one_left _)
      witModUpNatKskB (fun _ r => r.elim0) witModUpNatCt
    rw [show (List.ofFn fun _ : Fin 2 => rnsCtResidues B0 (fun r => r.elim0)) =
        [([], []), ([], [])] from rfl,
      show List.ofFn B0.q = [] from rfl] at h
    exact h
  · have h := rnsBlockHybridModUpExactKeySwitchResidues_eq π B B_aux 0 3
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
    rw [show (List.ofFn fun _ : Fin 2 => rnsCtResidues B (fun _ => (0 : Ciphertext 0 _))) =
        [([[], [], []], [[], [], []]), ([[], [], []], [[], [], []])] from rfl,
      show (List.ofFn fun _ : Fin 2 => rnsCtResidues B_aux (fun _ => (0 : Ciphertext 0 _))) =
        [([[], []], [[], []]), ([[], []], [[], []])] from rfl,
      show (List.ofFn fun _ : Fin 2 => polyResidues (0 : Negacyclic (ZMod 0) 0).coeffs) =
        [[], []] from rfl] at h
    exact h

-- Boundary witnesses: `¬ Nat.Coprime t B.Q` fail-closed zero branch across all four ops.
private example :
    let B := witModUpNatB
    let B_aux := witModUpNatAux
    let π := witModUpNatPart
    let hg : Odd 3 := by decide
    let kBR := List.ofFn fun j => rnsCtResidues B (witModUpNatKskB j)
    let kAR := List.ofFn fun j => rnsCtResidues B_aux (witModUpNatKskAux j)
    let qctNC : ∀ i : Fin 3, QuadCiphertext (ZMod (B.q i)) 2 := fun _ => ⟨1, 1, 1⟩
    rnsBlockHybridModUpExactKeySwitchResidues 2 (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) 2 3 kBR kAR (rnsCtResidues B witModUpNatCt) [[0, 0], [0, 0]] =
        rnsCtResidues B (rnsBlockHybridModUpExactKeySwitch π B B_aux 2 3
          witModUpNatKskB witModUpNatKskAux witModUpNatCt (fun _ => 0)) ∧
      rnsBlockHybridModUpFastKeySwitchResidues 2 (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) 3 kBR kAR (rnsCtResidues B witModUpNatCt) =
        rnsCtResidues B (rnsBlockHybridModUpFastKeySwitch π B B_aux 3
          witModUpNatKskB witModUpNatKskAux witModUpNatCt) ∧
      rnsBlockHybridModUpFastRelinResidues 2 (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) 3 kBR kAR
          (rnsPolyResidues B fun i => (qctNC i).c0)
          (rnsPolyResidues B fun i => (qctNC i).c1)
          (rnsPolyResidues B fun i => (qctNC i).c2) =
        rnsCtResidues B (rnsBlockHybridModUpFastRelin π B B_aux 3
          witModUpNatKskB witModUpNatKskAux qctNC) ∧
      rnsBlockHybridModUpFastAutomorphKeySwitchResidues 2 (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) 3 3 kBR kAR (rnsCtResidues B witModUpNatCt) =
        rnsCtResidues B (rnsBlockHybridModUpFastAutomorphKeySwitch π B B_aux 3 3 hg
          witModUpNatKskB witModUpNatKskAux witModUpNatCt) := by
  intro B B_aux π hg kBR kAR qctNC
  have hnc : ¬ Nat.Coprime 3 B.Q := by decide
  refine ⟨?_,
    rnsBlockHybridModUpFastKeySwitchResidues_eq π B B_aux 3
      (fun _ h => absurd h hnc) (fun _ _ h => absurd h hnc)
      witModUpNatKskB witModUpNatKskAux witModUpNatCt,
    rnsBlockHybridModUpFastRelinResidues_eq π B B_aux 3
      (fun _ h => absurd h hnc) (fun _ _ h => absurd h hnc)
      witModUpNatKskB witModUpNatKskAux qctNC,
    rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq π B B_aux 3 3 hg
      (fun _ h => absurd h hnc) (fun _ _ h => absurd h hnc)
      witModUpNatKskB witModUpNatKskAux witModUpNatCt⟩
  have h := rnsBlockHybridModUpExactKeySwitchResidues_eq π B B_aux 2 3
    (fun _ h => absurd h hnc) (fun _ _ h => absurd h hnc) (fun _ h => absurd h hnc)
    witModUpNatKskB witModUpNatKskAux witModUpNatCt (fun _ => 0)
  rw [show (List.ofFn fun _ : Fin 2 => polyResidues (0 : Negacyclic (ZMod 2) 2).coeffs) =
      [[0, 0], [0, 0]] by decide] at h
  exact h

private def witB3 : RNSBasis 1 :=
  ⟨![3], fun i => by
      rw [Fin.eq_zero i]
      decide,
    fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩

private def witB2 : RNSBasis 1 :=
  ⟨![2], fun i => by
      rw [Fin.eq_zero i]
      decide,
    fun i j h => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) h⟩

private def witB35 : RNSBasis 2 :=
  ⟨![3, 5], fun i => by
      fin_cases i
      · decide
      · decide,
    fun i j h => by
      fin_cases i
      · fin_cases j
        · exact absurd rfl h
        · decide
      · fin_cases j
        · decide
        · exact absurd rfl h⟩

private noncomputable def witLimbs35 : ∀ i : Fin 2, Negacyclic (ZMod (witB35.q i)) 1
  | 0 => 1
  | 1 => 0

private theorem wit_bf0_B35 :
    let π1 : RNSBlockPartition 2 2 := RNSBlockPartition.fine 2
    fastBconv (π1.blockSubBasis witB35 0)
      (fun l => (rnsBlockDigitLimb π1 witB35 witLimbs35 0 l).coeffs 0 + (1 : ℕ)) (witB35.q 1) =
      (0 : ZMod (witB35.q 1)) := by
  intro π1
  have hL : π1.blockList 0 = [0] := by decide
  have hlen : (π1.blockList 0).length = 1 := congrArg List.length hL
  have huniv : (Finset.univ : Finset (Fin (π1.blockList 0).length)) = {⟨0, by omega⟩} := by
    ext ⟨v, hv⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]
    omega
  have hq0 : (π1.blockSubBasis witB35 0).q ⟨0, by omega⟩ = 3 := by
    simp [RNSBlockPartition.blockSubBasis, hL, witB35]
  have hc0 : (π1.blockSubBasis witB35 0).cofactorNat ⟨0, by omega⟩ = 1 := by
    simp [RNSBasis.cofactorNat, huniv]
  have hi0 : (π1.blockSubBasis witB35 0).invZMod ⟨0, by omega⟩ = 1 := by
    simp [RNSBasis.invZMod, hc0]
  have hlim : (rnsBlockDigitLimb π1 witB35 witLimbs35 0 ⟨0, by omega⟩).coeffs 0 = (2 : ZMod 3) := by
    have hidx : (π1.blockList 0)[0]'(by omega) = (0 : Fin 2) := by simp [hL]
    have hbc : witB35.cofactorNat 0 = 5 := by decide
    have hinv53 : ((5 : ℕ) : ZMod 3)⁻¹ = 2 := ZMod.inv_eq_of_mul_eq_one 3 5 2 (by decide)
    have hval : ∀ i : Fin 2, i = 0 →
        (witLimbs35 i).coeffs 0 *
          ((1 : ZMod (witB35.q i)) * (witB35.cofactorNat i : ZMod (witB35.q i))⁻¹) =
          (2 : ZMod (witB35.q i)) := by
      rintro i rfl
      rw [hbc]
      change (1 : ZMod 3) * (1 * ((5 : ℕ) : ZMod 3)⁻¹) = (2 : ZMod 3)
      rw [hinv53]
      decide
    dsimp only [rnsBlockDigitLimb]
    rw [materializePoly_eq, Negacyclic.coeffs_ofCoeffs, hc0]
    have hcast : ∀ i : Fin 2, (witLimbs35 i).coeffs 0 * ((1 : ℕ) * witB35.invZMod i) =
        (witLimbs35 i).coeffs 0 *
          ((1 : ZMod (witB35.q i)) * (witB35.cofactorNat i : ZMod (witB35.q i))⁻¹) := by
      intro i
      simp [RNSBasis.invZMod]
    rw [hcast]
    exact hval _ hidx
  rw [fastBconv, huniv, Finset.sum_singleton, rnsCoeffUnsignedOfRes, hc0, hi0, hlim]
  change ((2 : ZMod 3) + (1 : ZMod 3) * 1).val * (1 : ZMod 5) = 0
  decide

-- Concrete `≠` separations for `rnsModDownFromAuxResidues_eq` (`hcop_BP`, `hcop_t`) and
-- `rnsBlockModUpExactResidues_eq` (`hcop_sk`: native `3 ≠` algebraic `4` at limb 1).
private example :
    let B3 := witB3
    let B2 := witB2
    let B35 := witB35
    let B0 : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let π1 : RNSBlockPartition 2 2 := RNSBlockPartition.fine 2
    rnsModDownFromAuxResidues 1 (List.ofFn B3.q) (List.ofFn B3.q) 1
        (rnsPolyResidues B3 (fun _ => (1 : Negacyclic (ZMod _) 1)))
        (rnsPolyResidues B3 (fun _ => (0 : Negacyclic (ZMod _) 1))) ≠
      rnsPolyResidues B3
        (rnsModDownFromAux B3 B3 1 (fun _ => (1 : Negacyclic (ZMod _) 1)) (fun _ => 0)) ∧
    rnsModDownFromAuxResidues 1 (List.ofFn B3.q) (List.ofFn B2.q) 2
        (rnsPolyResidues B3 (fun _ => (0 : Negacyclic (ZMod _) 1)))
        (rnsPolyResidues B2 (fun _ => (1 : Negacyclic (ZMod _) 1))) ≠
      rnsPolyResidues B3
        (rnsModDownFromAux B3 B2 2 (fun _ => (0 : Negacyclic (ZMod _) 1)) (fun _ => 1)) ∧
    rnsBlockModUpExactResidues 1 (List.ofFn B35.q) [] (rnsBlockAssignResidues π1) 3
        (rnsPolyResidues B35 witLimbs35) (polyResidues (0 : Negacyclic (ZMod 3) 1).coeffs) 0 ≠
      (rnsPolyResidues B35 (rnsBlockModUpExact π1 B35 B0 3 witLimbs35 (fun _ => 0) 0).1,
       rnsPolyResidues B0 (rnsBlockModUpExact π1 B35 B0 3 witLimbs35 (fun _ => 0) 0).2) := by
  intro B3 B2 B35 B0 π1
  have hQ3 : B3.Q = 3 := by decide
  have hQ2 : B2.Q = 2 := by decide
  have hinv33 : ((3 : ℕ) : ZMod 3)⁻¹ = 0 := by rw [ZMod.natCast_self, ZMod.inv_zero]
  have hr1 : ((rnsModDownFromAux B3 B3 1 (fun _ => (1 : Negacyclic (ZMod _) 1))
      (fun _ => 0) 0).coeffs 0).val = 0 := by
    simp [rnsModDownFromAux, materializePoly_eq, bgvRNSModDownPoly, bgvRNSModDown, hQ3,
      show (3 : ZMod (B3.q 0))⁻¹ = 0 from hinv33]
  have hr2 : ((rnsModDownFromAux B3 B2 2 (fun _ => (0 : Negacyclic (ZMod _) 1))
      (fun _ => 1) 0).coeffs 0).val = 0 := by
    have hinv22 : ((2 : ℕ) : ZMod B2.Q)⁻¹ = 0 := by
      rw [hQ2, ZMod.natCast_self, ZMod.inv_zero]
    simp only [rnsModDownFromAux, materializePoly_eq, bgvRNSModDownPoly, bgvRNSModDown,
      bgvRNSModDownDelta, hinv22, mul_zero, ZMod.valMinAbs_zero, Int.cast_zero, zero_mul,
      Negacyclic.coeffs_zero, Pi.zero_apply, add_zero, ZMod.val_zero]
  have hr3 : ((rnsBlockModUpExact π1 B35 B0 3 witLimbs35 (fun _ => 0) 0).1 1).coeffs 0 =
      (4 : ZMod 5) := by
    simp only [rnsBlockModUpExact, behzExactBconvSKPoly, behzExactBconvSK, materializePoly_eq,
      castPoly, show π1.blockMod B35 0 = 3 by decide, show (π1.blockSubBasis B35 0).Q = 3 by decide,
      Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly,
      Int.coe_castRingHom, Int.cast_natCast, hinv33, mul_zero, zero_add]
    rw [show (3 - 1) / 2 = 1 from rfl, wit_bf0_B35]
    change (0 - (1 : ZMod 5)) = 4
    decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun l => (l.getD 0 []).getD 0 0) h
    rw [show List.ofFn B3.q = [3] by decide,
      show rnsPolyResidues B3 (fun _ => (1 : Negacyclic (ZMod _) 1)) = [[1]] by decide,
      show rnsPolyResidues B3 (fun _ => (0 : Negacyclic (ZMod _) 1)) = [[0]] by decide,
      show rnsModDownFromAuxResidues 1 [3] [3] 1 [[1]] [[0]] = [[1]] by decide +kernel] at h0
    simp [rnsPolyResidues, polyResidues, hr1] at h0
  · have h0 := congrArg (fun l => (l.getD 0 []).getD 0 0) h
    rw [show List.ofFn B3.q = [3] by decide, show List.ofFn B2.q = [2] by decide,
      show rnsPolyResidues B3 (fun _ => (0 : Negacyclic (ZMod _) 1)) = [[0]] by decide,
      show rnsPolyResidues B2 (fun _ => (1 : Negacyclic (ZMod _) 1)) = [[1]] by decide,
      show rnsModDownFromAuxResidues 1 [3] [2] 2 [[0]] [[1]] = [[1]] by decide +kernel] at h0
    simp [rnsPolyResidues, polyResidues, hr2] at h0
  · have h0 := congrArg (fun p => (p.1.getD 1 []).getD 0 0) h
    rw [show List.ofFn B35.q = [3, 5] by decide, show rnsBlockAssignResidues π1 = [0, 1] by decide,
      show rnsPolyResidues B35 witLimbs35 = [[1], [0]] by decide,
      show polyResidues (0 : Negacyclic (ZMod 3) 1).coeffs = [0] by decide,
      show rnsBlockModUpExactResidues 1 [3, 5] [] [0, 1] 3 [[1], [0]] [0] 0 =
        ([[2], [3]], []) by decide +kernel] at h0
    have hR : ((rnsPolyResidues B35 (rnsBlockModUpExact π1 B35 B0 3 witLimbs35 (fun _ => 0) 0).1,
        rnsPolyResidues B0 (rnsBlockModUpExact π1 B35 B0 3 witLimbs35 (fun _ => 0) 0).2).1.getD
        1 []).getD 0 0 = 4 := by
      simp only [rnsPolyResidues, polyResidues, List.ofFn_succ, List.ofFn_zero,
        List.getD_cons_succ, List.getD_cons_zero, Fin.succ_zero_eq_one, hr3]
      rfl
    rw [hR] at h0
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h0
    omega

private theorem wit_ks_sep_B3_bp (ext : Fin 1 → (∀ i : Fin 1, Negacyclic (ZMod (witB3.q i)) 1) ×
      (∀ r : Fin 1, Negacyclic (ZMod (witB3.q r)) 1))
    (ksk_B ksk_aux : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (witB3.q i))
    (ct_B : ∀ i : Fin 1, Ciphertext 1 (witB3.q i)) :
    ((rnsBlockHybridModUpKeySwitchWith witB3 witB3 1 ext ksk_B ksk_aux ct_B 0).mask.coeffs 0).val =
      0 := by
  have hQ3 : witB3.Q = 3 := by decide
  have hinv33 : ((3 : ℕ) : ZMod (witB3.q 0))⁻¹ = 0 := by
    change ((3 : ℕ) : ZMod 3)⁻¹ = 0
    rw [ZMod.natCast_self, ZMod.inv_zero]
  rw [rnsBlockHybridModUpKeySwitchWith, ite_eq_left (by decide)]
  simp only [materializeCiphertext_eq, rnsModDownFromAux, materializePoly_eq,
    bgvRNSModDownPoly, bgvRNSModDown, hQ3, hinv33, mul_zero, ZMod.val_zero]

private theorem wit_ks_sep_B2_tp (ext : Fin 1 → (∀ i : Fin 1, Negacyclic (ZMod (witB3.q i)) 1) ×
      (∀ r : Fin 1, Negacyclic (ZMod (witB2.q r)) 1))
    (he0 : ((ext 0).1 0).coeffs 0 = 1)
    (ksk_B : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (witB3.q i))
    (hk0 : (ksk_B 0 0).mask.coeffs 0 = 1)
    (ksk_aux : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (witB2.q r))
    (ct_B : ∀ i : Fin 1, Ciphertext 1 (witB3.q i)) :
    ((rnsBlockHybridModUpKeySwitchWith witB3 witB2 2 ext ksk_B ksk_aux ct_B 0).mask.coeffs 0).val =
      1 := by
  have hQ2 : witB2.Q = 2 := by decide
  have hinv22 : ((2 : ℕ) : ZMod witB2.Q)⁻¹ = 0 := by
    rw [hQ2, ZMod.natCast_self, ZMod.inv_zero]
  have hinv23 : ((2 : ℕ) : ZMod (witB3.q 0))⁻¹ = 2 :=
    ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)
  rw [rnsBlockHybridModUpKeySwitchWith, ite_eq_left (by decide)]
  simp only [materializeCiphertext_eq, rnsModDownFromAux, materializePoly_eq,
    bgvRNSModDownPoly, bgvRNSModDown, bgvRNSModDownDelta, Fin.sum_univ_one, hinv22,
    mul_zero, ZMod.valMinAbs_zero, Int.cast_zero, add_zero, hQ2, hinv23, Negacyclic.coeffs_neg,
    Pi.neg_apply, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix,
    Matrix.of_apply, Fin.val_zero, le_refl, ↓reduceDIte, Nat.sub_self, Fin.zero_eta, he0, hk0]
  change (-(1 : ZMod 3) * (2 : ZMod 3)).val = 1
  decide

private theorem wit_he1_B3_ex :
    let π0 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (witB3.q i) := fun _ => ⟨1, 0⟩
    let u1 : Fin 1 → Negacyclic (ZMod 2) 1 := fun _ => 1
    ((rnsBlockModUpExact π0 witB3 witB2 2 (fun i => (ct1 i).mask) u1 0).1 0).coeffs 0 = 1 := by
  intro π0 ct1 u1
  have heq := congrArg (fun p => (p.1.getD 0 []).getD 0 0)
    (rnsBlockModUpExactResidues_eq π0 witB3 witB2 2 (fun i => (ct1 i).mask) u1 0
      (fun _ _ => by decide))
  rw [show List.ofFn witB3.q = [3] by decide, show List.ofFn witB2.q = [2] by decide,
    show rnsBlockAssignResidues π0 = [0] by decide,
    show rnsPolyResidues witB3 (fun i => (ct1 i).mask) = [[1]] by decide,
    show polyResidues (u1 0).coeffs = [1] by decide, Fin.val_zero,
    show rnsBlockModUpExactResidues 1 [3] [2] [0] 2 [[1]] [1] 0 = ([[1]], [[1]])
      by decide +kernel] at heq
  change 1 = (((rnsBlockModUpExact π0 witB3 witB2 2 (fun i => (ct1 i).mask) u1 0).1 0).coeffs 0).val
    at heq
  have : NeZero (witB3.q 0) := ⟨witB3.q_ne_zero 0⟩
  have hv := congrArg (fun n : ℕ => (n : ZMod (witB3.q 0))) heq.symm
  simpa only [ZMod.natCast_zmod_val, Nat.cast_one] using hv

private theorem wit_hf1_B3_fast :
    let π0 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (witB3.q i) := fun _ => ⟨1, 0⟩
    ((rnsBlockModUpFast π0 witB3 witB2 (fun i => (ct1 i).mask) 0).1 0).coeffs 0 = 1 := by
  intro π0 ct1
  have heq := congrArg (fun p => (p.1.getD 0 []).getD 0 0)
    (rnsBlockModUpFastResidues_eq π0 witB3 witB2 (fun i => (ct1 i).mask) 0)
  rw [show List.ofFn witB3.q = [3] by decide, show List.ofFn witB2.q = [2] by decide,
    show rnsBlockAssignResidues π0 = [0] by decide,
    show rnsPolyResidues witB3 (fun i => (ct1 i).mask) = [[1]] by decide, Fin.val_zero,
    show rnsBlockModUpFastResidues 1 [3] [2] [0] [[1]] 0 = ([[1]], [[1]])
      by decide +kernel] at heq
  change 1 = (((rnsBlockModUpFast π0 witB3 witB2 (fun i => (ct1 i).mask) 0).1 0).coeffs 0).val
    at heq
  have : NeZero (witB3.q 0) := ⟨witB3.q_ne_zero 0⟩
  have hv := congrArg (fun n : ℕ => (n : ZMod (witB3.q 0))) heq.symm
  simpa only [ZMod.natCast_zmod_val, Nat.cast_one] using hv

-- Concrete `≠` separations for `hcop_BP` and `hcop_tP` on `With` and `ExactKS`.
private example :
    let B3 := witB3
    let B2 := witB2
    let π0 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ => ⟨1, 0⟩
    let kB1 : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ _ => ⟨1, 0⟩
    let kA0 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B3.q r) := fun _ _ => ⟨0, 0⟩
    let kA1 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B2.q r) := fun _ _ => ⟨1, 0⟩
    let u1 : Fin 1 → Negacyclic (ZMod 2) 1 := fun _ => 1
    let eB1 : Fin 1 → ∀ i : Fin 1, Negacyclic (ZMod (B3.q i)) 1 := fun _ _ => 1
    let eA0 : Fin 1 → ∀ r : Fin 1, Negacyclic (ZMod (B3.q r)) 1 := fun _ _ => 0
    rnsBlockHybridModUpKeySwitchWithResidues 1 (List.ofFn B3.q) (List.ofFn B3.q) 1
        (List.ofFn fun j => rnsPolyResidues B3 (eB1 j))
        (List.ofFn fun j => rnsPolyResidues B3 (eA0 j))
        (List.ofFn fun j => rnsCtResidues B3 (kB1 j))
        (List.ofFn fun j => rnsCtResidues B3 (kA0 j)) (rnsCtResidues B3 ct1) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpKeySwitchWith B3 B3 1
        (fun j => (eB1 j, eA0 j)) kB1 kA0 ct1) ∧
    rnsBlockHybridModUpExactKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B3.q)
        (rnsBlockAssignResidues π0) 2 1 (List.ofFn fun j => rnsCtResidues B3 (kB1 j))
        (List.ofFn fun j => rnsCtResidues B3 (kA0 j)) (rnsCtResidues B3 ct1)
        (List.ofFn fun j => polyResidues (u1 j).coeffs) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpExactKeySwitch π0 B3 B3 2 1 kB1 kA0 ct1 u1) ∧
    rnsBlockHybridModUpExactKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B2.q)
        (rnsBlockAssignResidues π0) 2 2 (List.ofFn fun j => rnsCtResidues B3 (kB1 j))
        (List.ofFn fun j => rnsCtResidues B2 (kA1 j)) (rnsCtResidues B3 ct1)
        (List.ofFn fun j => polyResidues (u1 j).coeffs) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpExactKeySwitch π0 B3 B2 2 2 kB1 kA1 ct1 u1) := by
  intro B3 B2 π0 ct1 kB1 kA0 kA1 u1 eB1 eA0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [show List.ofFn B3.q = [3] by decide,
      show (List.ofFn fun j => rnsPolyResidues B3 (eB1 j)) = [[[1]]] by decide,
      show (List.ofFn fun j => rnsPolyResidues B3 (eA0 j)) = [[[0]]] by decide,
      show (List.ofFn fun j => rnsCtResidues B3 (kB1 j)) = [([[1]], [[0]])] by decide,
      show (List.ofFn fun j => rnsCtResidues B3 (kA0 j)) = [([[0]], [[0]])] by decide,
      show rnsCtResidues B3 ct1 = ([[1]], [[0]]) by decide,
      show rnsBlockHybridModUpKeySwitchWithResidues 1 [3] [3] 1 [[[1]]] [[[0]]]
        [([[1]], [[0]])] [([[0]], [[0]])] ([[1]], [[0]]) = ([[2]], [[0]]) by decide +kernel] at h0
    change 2 = ((rnsBlockHybridModUpKeySwitchWith B3 B3 1
      (fun j => (eB1 j, eA0 j)) kB1 kA0 ct1 0).mask.coeffs 0).val at h0
    rw [wit_ks_sep_B3_bp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [show List.ofFn B3.q = [3] by decide, show rnsBlockAssignResidues π0 = [0] by decide,
      show (List.ofFn fun j => rnsCtResidues B3 (kB1 j)) = [([[1]], [[0]])] by decide,
      show (List.ofFn fun j => rnsCtResidues B3 (kA0 j)) = [([[0]], [[0]])] by decide,
      show rnsCtResidues B3 ct1 = ([[1]], [[0]]) by decide,
      show (List.ofFn fun j => polyResidues (u1 j).coeffs) = [[1]] by decide,
      show rnsBlockHybridModUpExactKeySwitchResidues 1 [3] [3] [0] 2 1
        [([[1]], [[0]])] [([[0]], [[0]])] ([[1]], [[0]]) [[1]] =
        ([[2]], [[0]]) by decide +kernel] at h0
    change 2 = ((rnsBlockHybridModUpKeySwitchWith B3 B3 1 _ kB1 kA0 ct1 0).mask.coeffs 0).val at h0
    rw [wit_ks_sep_B3_bp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [show List.ofFn B3.q = [3] by decide, show List.ofFn B2.q = [2] by decide,
      show rnsBlockAssignResidues π0 = [0] by decide,
      show (List.ofFn fun j => rnsCtResidues B3 (kB1 j)) = [([[1]], [[0]])] by decide,
      show (List.ofFn fun j => rnsCtResidues B2 (kA1 j)) = [([[1]], [[0]])] by decide,
      show rnsCtResidues B3 ct1 = ([[1]], [[0]]) by decide,
      show (List.ofFn fun j => polyResidues (u1 j).coeffs) = [[1]] by decide,
      show rnsBlockHybridModUpExactKeySwitchResidues 1 [3] [2] [0] 2 2
        [([[1]], [[0]])] [([[1]], [[0]])] ([[1]], [[0]]) [[1]] =
        ([[2]], [[0]]) by decide +kernel] at h0
    change 2 = ((rnsBlockHybridModUpKeySwitchWith B3 B2 2 _ kB1 kA1 ct1 0).mask.coeffs 0).val at h0
    rw [wit_ks_sep_B2_tp _ wit_he1_B3_ex kB1 rfl kA1 ct1] at h0
    omega

-- Concrete `≠` separation for `hcop_sk` on `ExactKS` (native `2 ≠` algebraic `1` at limb 1).
private example :
    let B35 := witB35
    let B0 : RNSBasis 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    let π1 : RNSBlockPartition 2 2 := RNSBlockPartition.fine 2
    let ct35 : ∀ i : Fin 2, Ciphertext 1 (B35.q i) := fun i => ⟨witLimbs35 i, 0⟩
    let k35 : Fin 2 → ∀ i : Fin 2, Ciphertext 1 (B35.q i)
      | 0, _ => ⟨1, 0⟩
      | 1, _ => ⟨0, 0⟩
    rnsBlockHybridModUpExactKeySwitchResidues 1 (List.ofFn B35.q) []
        (rnsBlockAssignResidues π1) 3 1
        (List.ofFn fun j => rnsCtResidues B35 (k35 j)) [([], []), ([], [])]
        (rnsCtResidues B35 ct35) [[0], [0]] ≠
      rnsCtResidues B35 (rnsBlockHybridModUpExactKeySwitch π1 B35 B0 3 1 k35
        (fun _ r => r.elim0) ct35 (fun _ => 0)) := by
  intro B35 B0 π1 ct35 k35 h
  have hinv33 : ((3 : ℕ) : ZMod 3)⁻¹ = 0 := by rw [ZMod.natCast_self, ZMod.inv_zero]
  have hR_sk_ex : ((rnsBlockHybridModUpExactKeySwitch π1 B35 B0 3 1 k35
      (fun _ r => r.elim0) ct35 (fun _ => 0) 1).mask.coeffs 0).val = 1 := by
    rw [rnsBlockHybridModUpExactKeySwitch, rnsBlockHybridModUpKeySwitchWith,
      ite_eq_left (by decide)]
    have hB0Q : B0.Q = 1 := by simp [B0, RNSBasis.Q]
    have hmod1 : ∀ z : ZMod B0.Q, z.valMinAbs = 0 := fun z => by
      have : Subsingleton (ZMod B0.Q) := hB0Q ▸ inferInstanceAs (Subsingleton (ZMod 1))
      rw [Subsingleton.elim z 0]
      exact ZMod.valMinAbs_zero B0.Q
    simp only [rnsModDownFromAux, materializePoly_eq, materializeCiphertext_eq, bgvRNSModDownPoly,
      bgvRNSModDown, bgvRNSModDownDelta, hmod1, Int.cast_zero, hB0Q, Nat.cast_one,
      Fin.sum_univ_two, k35, rnsBlockModUpExact, behzExactBconvSKPoly, behzExactBconvSK, castPoly,
      show π1.blockMod B35 0 = 3 by decide, show (π1.blockSubBasis B35 0).Q = 3 by decide,
      Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_mapPoly, Int.coe_castRingHom,
      Int.cast_natCast, hinv33, mul_zero, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero,
      zero_add, add_zero, ct35]
    rw [show (1 : ZMod (B35.q 1))⁻¹ = 1 from ZMod.inv_eq_of_mul_eq_one (B35.q 1) 1 1 (by decide),
      mul_one, mul_one, Negacyclic.coeffs_sub, Pi.sub_apply, show (3 - 1) / 2 = 1 from rfl]
    change (-(fastBconv (π1.blockSubBasis witB35 0)
      (fun l => (rnsBlockDigitLimb π1 witB35 witLimbs35 0 l).coeffs 0 + (1 : ℕ)) (witB35.q 1) -
        (1 : ZMod (witB35.q 1)))).val = 1
    rw [wit_bf0_B35]
    decide
  have h0 := congrArg (fun p => (p.1.getD 1 []).getD 0 0) h
  rw [show List.ofFn B35.q = [3, 5] by decide, show rnsBlockAssignResidues π1 = [0, 1] by decide,
    show rnsCtResidues B35 ct35 = ([[1], [0]], [[0], [0]]) by decide,
    show (List.ofFn fun j => rnsCtResidues B35 (k35 j)) =
      [([[1], [1]], [[0], [0]]), ([[0], [0]], [[0], [0]])] by decide,
    show rnsBlockHybridModUpExactKeySwitchResidues 1 [3, 5] [] [0, 1] 3 1
      [([[1], [1]], [[0], [0]]), ([[0], [0]], [[0], [0]])] [([], []), ([], [])]
      ([[1], [0]], [[0], [0]]) [[0], [0]] = ([[1], [2]], [[0], [0]]) by decide +kernel] at h0
  simp [rnsCtResidues, rnsPolyResidues, polyResidues, hR_sk_ex] at h0

private theorem wit_fast_relin_eq_ks (B_aux : RNSBasis 1) (t : ℕ)
    (kB : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (witB3.q i))
    (kA : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B_aux.q r))
    (hcop : Nat.Coprime t witB3.Q) :
    rnsBlockHybridModUpFastRelin (RNSBlockPartition.fine 1) witB3 B_aux t kB kA
        (fun _ => ⟨0, 0, -1⟩) =
      rnsBlockHybridModUpFastKeySwitch (RNSBlockPartition.fine 1) witB3 B_aux t kB kA
        (fun _ => ⟨1, 0⟩) := by
  rw [rnsBlockHybridModUpFastRelin, ite_eq_left hcop]
  funext i
  ext r
  · simp [materializeCiphertext_eq]
  · simp [materializeCiphertext_eq]

private theorem wit_fast_aut_eq_ks (B_aux : RNSBasis 1) (t : ℕ)
    (kB : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (witB3.q i))
    (kA : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B_aux.q r)) :
    let hg : Odd 3 := by decide
    rnsBlockHybridModUpFastAutomorphKeySwitch (RNSBlockPartition.fine 1) witB3 B_aux t 3 hg kB kA
        (fun _ => ⟨1, 0⟩) =
      rnsBlockHybridModUpFastKeySwitch (RNSBlockPartition.fine 1) witB3 B_aux t kB kA
        (fun _ => ⟨1, 0⟩) := by
  intro hg
  have hmap : (fun i : Fin 1 =>
      materializeCiphertext ((⟨1, 0⟩ : Ciphertext 1 (witB3.q i)).mapAut 3 hg)) =
      fun _ => ⟨1, 0⟩ := by
    funext i
    ext r
    · simp [materializeCiphertext_eq, Ciphertext.mapAut, galoisAutomorph]
    · simp [materializeCiphertext_eq, Ciphertext.mapAut, galoisAutomorph]
  simp [rnsBlockHybridModUpFastAutomorphKeySwitch, hmap]

-- Concrete `≠` separations for `hcop_BP` and `hcop_tP` on `FastKS` and `FastRelin`.
private example :
    let B3 := witB3
    let B2 := witB2
    let π0 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ => ⟨1, 0⟩
    let qct1 : ∀ i : Fin 1, QuadCiphertext (ZMod (B3.q i)) 1 := fun _ => ⟨0, 0, -1⟩
    let kB1 : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ _ => ⟨1, 0⟩
    let kA0 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B3.q r) := fun _ _ => ⟨0, 0⟩
    let kA1 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B2.q r) := fun _ _ => ⟨1, 0⟩
    let kBR := List.ofFn fun j => rnsCtResidues B3 (kB1 j)
    let kA0R := List.ofFn fun j => rnsCtResidues B3 (kA0 j)
    let kA1R := List.ofFn fun j => rnsCtResidues B2 (kA1 j)
    rnsBlockHybridModUpFastKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B3.q)
        (rnsBlockAssignResidues π0) 1 kBR kA0R (rnsCtResidues B3 ct1) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastKeySwitch π0 B3 B3 1 kB1 kA0 ct1) ∧
    rnsBlockHybridModUpFastKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B2.q)
        (rnsBlockAssignResidues π0) 2 kBR kA1R (rnsCtResidues B3 ct1) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastKeySwitch π0 B3 B2 2 kB1 kA1 ct1) ∧
    rnsBlockHybridModUpFastRelinResidues 1 (List.ofFn B3.q) (List.ofFn B3.q)
        (rnsBlockAssignResidues π0) 1 kBR kA0R
        (rnsPolyResidues B3 fun i => (qct1 i).c0) (rnsPolyResidues B3 fun i => (qct1 i).c1)
        (rnsPolyResidues B3 fun i => (qct1 i).c2) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastRelin π0 B3 B3 1 kB1 kA0 qct1) ∧
    rnsBlockHybridModUpFastRelinResidues 1 (List.ofFn B3.q) (List.ofFn B2.q)
        (rnsBlockAssignResidues π0) 2 kBR kA1R
        (rnsPolyResidues B3 fun i => (qct1 i).c0) (rnsPolyResidues B3 fun i => (qct1 i).c1)
        (rnsPolyResidues B3 fun i => (qct1 i).c2) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastRelin π0 B3 B2 2 kB1 kA1 qct1) := by
  intro B3 B2 π0 ct1 qct1 kB1 kA0 kA1 kBR kA0R kA1R
  have hbp := wit_ks_sep_B3_bp (rnsBlockModUpFast π0 B3 B3 fun i => (ct1 i).mask) kB1 kA0 ct1
  have htp := wit_ks_sep_B2_tp (rnsBlockModUpFast π0 B3 B2 fun i => (ct1 i).mask)
    wit_hf1_B3_fast kB1 rfl kA1 ct1
  dsimp only [B3, B2, ct1] at hbp htp
  have hq3 : List.ofFn B3.q = [3] := by decide
  have hq2 : List.ofFn B2.q = [2] := by decide
  have ha0 : rnsBlockAssignResidues π0 = [0] := by decide
  have hc0 : rnsPolyResidues B3 (fun i => (qct1 i).c0) = [[0]] := by decide
  have hc2 : rnsPolyResidues B3 (fun i => (qct1 i).c2) = [[2]] := by decide
  have hct : rnsCtResidues B3 ct1 = ([[1]], [[0]]) := by decide
  have hkB : kBR = [([[1]], [[0]])] := by decide
  have hk0 : kA0R = [([[0]], [[0]])] := by decide
  have hk1 : kA1R = [([[1]], [[0]])] := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, ha0, hkB, hk0, hct, rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastKeySwitchResidues 1 [3] [3] [0] 1
        [([[1]], [[0]])] [([[0]], [[0]])] ([[1]], [[0]]) = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta] at h0
    change 2 = ((rnsBlockHybridModUpKeySwitchWith B3 B3 1 _ kB1 kA0 ct1 0).mask.coeffs 0).val at h0
    rw [hbp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, hq2, ha0, hkB, hk1, hct, rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastKeySwitchResidues 1 [3] [2] [0] 2
        [([[1]], [[0]])] [([[1]], [[0]])] ([[1]], [[0]]) = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta] at h0
    change 2 = ((rnsBlockHybridModUpKeySwitchWith B3 B2 2 _ kB1 kA1 ct1 0).mask.coeffs 0).val at h0
    rw [htp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, ha0, hkB, hk0, hc0, hc2, wit_fast_relin_eq_ks B3 1 kB1 kA0 (by decide),
      rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastRelinResidues 1 [3] [3] [0] 1 [([[1]], [[0]])] [([[0]], [[0]])]
        [[0]] [[0]] [[2]] = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta, List.getD_cons_zero] at h0
    rw [hbp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, hq2, ha0, hkB, hk1, hc0, hc2, wit_fast_relin_eq_ks B2 2 kB1 kA1 (by decide),
      rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastRelinResidues 1 [3] [2] [0] 2 [([[1]], [[0]])] [([[1]], [[0]])]
        [[0]] [[0]] [[2]] = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta, List.getD_cons_zero] at h0
    rw [htp] at h0
    omega

-- Concrete `≠` separations for `hcop_BP` and `hcop_tP` on `FastAutomorph`.
private example :
    let B3 := witB3
    let B2 := witB2
    let π0 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let hg : Odd 3 := by decide
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ => ⟨1, 0⟩
    let kB1 : Fin 1 → ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ _ => ⟨1, 0⟩
    let kA0 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B3.q r) := fun _ _ => ⟨0, 0⟩
    let kA1 : Fin 1 → ∀ r : Fin 1, Ciphertext 1 (B2.q r) := fun _ _ => ⟨1, 0⟩
    let kBR := List.ofFn fun j => rnsCtResidues B3 (kB1 j)
    let kA0R := List.ofFn fun j => rnsCtResidues B3 (kA0 j)
    let kA1R := List.ofFn fun j => rnsCtResidues B2 (kA1 j)
    rnsBlockHybridModUpFastAutomorphKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B3.q)
        (rnsBlockAssignResidues π0) 1 3 kBR kA0R (rnsCtResidues B3 ct1) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastAutomorphKeySwitch π0 B3 B3 1 3 hg kB1 kA0 ct1) ∧
    rnsBlockHybridModUpFastAutomorphKeySwitchResidues 1 (List.ofFn B3.q) (List.ofFn B2.q)
        (rnsBlockAssignResidues π0) 2 3 kBR kA1R (rnsCtResidues B3 ct1) ≠
      rnsCtResidues B3 (rnsBlockHybridModUpFastAutomorphKeySwitch π0 B3 B2 2 3 hg kB1 kA1 ct1) := by
  intro B3 B2 π0 hg ct1 kB1 kA0 kA1 kBR kA0R kA1R
  have hbp := wit_ks_sep_B3_bp (rnsBlockModUpFast π0 B3 B3 fun i => (ct1 i).mask) kB1 kA0 ct1
  have htp := wit_ks_sep_B2_tp (rnsBlockModUpFast π0 B3 B2 fun i => (ct1 i).mask)
    wit_hf1_B3_fast kB1 rfl kA1 ct1
  dsimp only [B3, B2, ct1] at hbp htp
  have hq3 : List.ofFn B3.q = [3] := by decide
  have hq2 : List.ofFn B2.q = [2] := by decide
  have ha0 : rnsBlockAssignResidues π0 = [0] := by decide
  have hct : rnsCtResidues B3 ct1 = ([[1]], [[0]]) := by decide
  have hkB : kBR = [([[1]], [[0]])] := by decide
  have hk0 : kA0R = [([[0]], [[0]])] := by decide
  have hk1 : kA1R = [([[1]], [[0]])] := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, ha0, hkB, hk0, hct, wit_fast_aut_eq_ks B3 1 kB1 kA0,
      rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastAutomorphKeySwitchResidues 1 [3] [3] [0] 1 3 [([[1]], [[0]])]
        [([[0]], [[0]])] ([[1]], [[0]]) = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta, List.getD_cons_zero] at h0
    rw [hbp] at h0
    omega
  · have h0 := congrArg (fun p => (p.1.getD 0 []).getD 0 0) h
    rw [hq3, hq2, ha0, hkB, hk1, hct, wit_fast_aut_eq_ks B2 2 kB1 kA1,
      rnsBlockHybridModUpFastKeySwitch,
      show rnsBlockHybridModUpFastAutomorphKeySwitchResidues 1 [3] [2] [0] 2 3 [([[1]], [[0]])]
        [([[1]], [[0]])] ([[1]], [[0]]) = ([[2]], [[0]]) by decide +kernel] at h0
    simp only [rnsCtResidues, rnsPolyResidues, polyResidues, List.getD_ofFn_of_lt _ Nat.one_pos,
      Fin.zero_eta, List.getD_cons_zero] at h0
    rw [htp] at h0
    omega

-- Boundary witnesses: `dnum = 0` on `With` (without `hcop_BP`/`hcop_tP`) and `dnum = 1`,
-- `B = B_aux = witB3`, `m_sk = 0` on `ModUpExact`.
private example :
    let B3 := witB3
    let B2 := witB2
    let π1 : RNSBlockPartition 1 1 := RNSBlockPartition.fine 1
    let ct1 : ∀ i : Fin 1, Ciphertext 1 (B3.q i) := fun _ => ⟨1, 0⟩
    let z1 := rnsPolyResidues (d := 1) B3 (fun _ => 1)
    rnsBlockHybridModUpKeySwitchWithResidues 1 (List.ofFn B3.q) (List.ofFn B3.q) 1
        [] [] [] [] (rnsCtResidues B3 ct1) =
      rnsCtResidues B3 (rnsBlockHybridModUpKeySwitchWith B3 B3 1
        Fin.elim0 Fin.elim0 Fin.elim0 ct1) ∧
    rnsBlockHybridModUpKeySwitchWithResidues 1 (List.ofFn B3.q) (List.ofFn B2.q) 2
        [] [] [] [] (rnsCtResidues B3 ct1) =
      rnsCtResidues B3 (rnsBlockHybridModUpKeySwitchWith B3 B2 2
        Fin.elim0 Fin.elim0 Fin.elim0 ct1) ∧
    rnsBlockModUpExactResidues 1 (List.ofFn B3.q) (List.ofFn B3.q)
        (rnsBlockAssignResidues π1) 0 z1 [0] 0 =
      (rnsPolyResidues (d := 1) B3 (rnsBlockModUpExact π1 B3 B3 0 (fun _ => 1) (fun _ => 0) 0).1,
       rnsPolyResidues (d := 1) B3
         (rnsBlockModUpExact π1 B3 B3 0 (fun _ => 1) (fun _ => 0) 0).2) := by
  intro B3 B2 π1 ct1 z1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.ofFn_zero] using
      rnsBlockHybridModUpKeySwitchWithResidues_eq (dnum := 0) B3 B3 1
        (fun _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
        Fin.elim0 Fin.elim0 Fin.elim0 ct1
  · simpa only [List.ofFn_zero] using
      rnsBlockHybridModUpKeySwitchWithResidues_eq (dnum := 0) B3 B2 2
        (fun _ h => absurd rfl h) (fun _ _ h => absurd rfl h)
        Fin.elim0 Fin.elim0 Fin.elim0 ct1
  · have h := rnsBlockModUpExactResidues_eq (d := 1) π1 B3 B3 0 (fun _ => 1) (fun _ => 0) 0
      (fun _ hc => by
        rcases hc with h1 | h2
        · exact absurd h1 (by decide)
        · exact absurd (show B3.Q ∣ π1.blockMod B3 0 by decide) h2)
    rw [show polyResidues (0 : Negacyclic (ZMod 0) 1).coeffs = [0] from rfl,
      show ((0 : Fin 1).val) = 0 from rfl,
      show rnsPolyResidues (d := 1) B3 (fun _ => 1) = z1 from rfl] at h
    exact h

end Cslib.Crypto.RLWE
