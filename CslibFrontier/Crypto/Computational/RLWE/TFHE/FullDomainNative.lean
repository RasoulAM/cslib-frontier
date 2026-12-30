/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.FullDomain
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Native Residue Arithmetic for TFHE Private Functional Key Switching and Full-Domain PBS

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic TFHE
private functional key switching (`PFKS`), circuit bootstrapping (`LWE → RGSW`), and full-domain
programmable bootstrapping (`fullDomainPBS`) over `Negacyclic (ZMod q) d` and `LWECiphertext n q`:

1. **Framed binary encodings and projections** (`encPrivFuncKSKResidues`,
   `encCircuitBootKeyResidues`, `privFuncKSKResidues`, `circuitBootKeyResidues`, `lutResidues`):
   pair- and list-framed binary (`encNat`) encodings matching `TFHE.Native` and `KeySwitch.Native`.
2. **Private functional key switching** (`privFuncKeySwitchResidues`): caps the mask loop via
   `ksk.1.zip ct.1`, each digit loop at `min row.length ℓ`, and each shift mask at `min v.size b`,
   reusing `Cslib.Crypto.subResidues`, keeping `q`, `b`, and `ℓ` binary (`encNat`) and only `d`
   unary (`encUnary`).
3. **Circuit bootstrapping** (`circuitBootstrapResidues`): computes the output gadget scaling
   `((q + 1) / 2 * powMod q 2 (j * b_out)) % q` via `Turing.MultiTapeTM.powMod` (avoiding direct
   `2 ^ (j * b_out) % q`), keeping `q`, `b_br`, `b_pf`, `b_out`, `ℓ_br`, and `ℓ_pf` binary
   (`encNat`) and only `d` and `ℓ_out` unary (`encUnary`).
4. **Full-domain PBS** (`fullDomainPBSResidues`): constructs the lower and upper negacyclic test
   polynomials directly from `lutResidues` and composes `lweModSwitchResidues`,
   `blindRotateResidues`, `sampleExtractResidues`, `lweKeySwitchResidues`,
   `circuitBootstrapResidues`, `rgswCMuxResidues`, and `blindRotateAccResidues`. Only `d` and
   `ℓ_out` use unary `encUnary`; every other scalar parameter is binary (`encNat`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.privFuncKeySwitch`, `TFHE.circuitBootstrap`, and `TFHE.fullDomainPBS`. Only
output dimension `d` (in all three operations) and `ℓ_out` (the output RGSW gadget length in
`circuitBootstrapResidues` and intermediate RGSW gadget length in `fullDomainPBSResidues`) use
unary `encUnary`; moduli, decomposition bases, other gadget lengths, and residues use binary
`encNat`. `CMuxTree` operations, noise sampling, sub-Gaussian
analysis, and security or hardness claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encPrivFuncKSKResidues`,
  `Cslib.Crypto.RLWE.TFHE.encCircuitBootKeyResidues`: framed binary residue encodings for private
  functional key-switching keys and circuit-bootstrapping keys.
* `Cslib.Crypto.RLWE.TFHE.privFuncKSKResidues`,
  `Cslib.Crypto.RLWE.TFHE.circuitBootKeyResidues`, `Cslib.Crypto.RLWE.TFHE.lutResidues`:
  canonical residue projections of `PrivFuncKSKey`, `CircuitBootKey`, and `ZMod (2 * d) → ZMod q`
  lookup tables.
* `Cslib.Crypto.RLWE.TFHE.privFuncKeySwitchResidues`: native base-`2^b` LWE-to-RLWE private
  functional key switching.
* `Cslib.Crypto.RLWE.TFHE.circuitBootstrapResidues`: native `LWE → RGSW` circuit bootstrapping.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBSResidues`: native full-domain programmable bootstrapping for
  arbitrary lookup tables.

## Main results

* `Cslib.Crypto.RLWE.TFHE.privFuncKeySwitchResidues_eq_zero`: `privFuncKeySwitchResidues` returns
  `(List.replicate d 0, List.replicate d 0)` whenever `d = 0`, `ℓ = 0`, or `b = 0`.
* `Cslib.Crypto.RLWE.TFHE.privFuncKeySwitch_eq_zero`: `privFuncKeySwitch` returns `⟨0, 0⟩` whenever
  `d = 0`, `ℓ = 0`, or `b = 0`.
* `Cslib.Crypto.RLWE.TFHE.circuitBootstrap_eq_zero`: `circuitBootstrap` returns the identically
  zero RGSW ciphertext whenever `ℓ_pf = 0` or `b_pf = 0`.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBS_zero_lut`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainPBSResidues_zero_lut`: `fullDomainPBS` and
  `fullDomainPBSResidues` map identically zero lookup tables to zero ciphertexts.
* `Cslib.Crypto.RLWE.TFHE.fullDomainPBSResidues_mask_length`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainPBSResidues_enc_le`: mask-length preservation and
  `encLWECtResidues` encoded-size bound for `fullDomainPBSResidues`.
* `Cslib.Crypto.RLWE.TFHE.privFuncKeySwitchResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.circuitBootstrapResidues_eq`,
  `Cslib.Crypto.RLWE.TFHE.fullDomainPBSResidues_eq`: exact semantic agreement with
  `TFHE.privFuncKeySwitch`, `TFHE.circuitBootstrap`, and `TFHE.fullDomainPBS` under zero-collapse
  guards (`d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q`, `ℓ_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`, and
  `ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q`).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_privFuncKeySwitchResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_circuitBootstrapResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_fullDomainPBSResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Framed Binary Residue Encodings and Projections -/

/-- Encoding of a private functional key-switching key residue pair `(maskKeys, bodyKey)`:
`encProd` framing `encList encKeySwitchKeyResidues` (indexed by input LWE coordinate `i` then
gadget digit `j`) and `encKeySwitchKeyResidues` (indexed by gadget digit `j`), with every residue
in binary (`encNat`). -/
abbrev encPrivFuncKSKResidues :
    (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ↪ List Bool :=
  encProd (encList encKeySwitchKeyResidues) encKeySwitchKeyResidues

/-- Encoding of a circuit-bootstrapping key residue triple `(bk, pfksMask, pfksBody)`:
`encProd` framing `encBKResidues` and a nested `encProd` of two `encPrivFuncKSKResidues`, with
every residue in binary (`encNat`). -/
abbrev encCircuitBootKeyResidues :
    (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))) ↪ List Bool :=
  encProd encBKResidues (encProd encPrivFuncKSKResidues encPrivFuncKSKResidues)

/-- Canonical residue pair `(maskKeys, bodyKey)` of a `PrivFuncKSKey`. -/
@[expose] def privFuncKSKResidues {n d q ℓ : ℕ} (ksk : PrivFuncKSKey n d q ℓ) :
    List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ) :=
  (List.ofFn fun i => kskResidues (ksk.maskKeys i), kskResidues ksk.bodyKey)

/-- Canonical residue triple `(bk, pfksMask, pfksBody)` of a `CircuitBootKey`. -/
@[expose] def circuitBootKeyResidues {n d q ℓ_br ℓ_pf : ℕ} (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) :
    List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) :=
  (bkResidues cbk.bk, privFuncKSKResidues cbk.pfksMask, privFuncKSKResidues cbk.pfksBody)

/-- Canonical length-`2 * d` residue list of a lookup table `f : ZMod (2 * d) → ZMod q`. -/
@[expose] def lutResidues {d q : ℕ} (f : ZMod (2 * d) → ZMod q) : List ℕ :=
  List.ofFn fun i : Fin (2 * d) => (f (i.val : ZMod (2 * d))).val

/-! ### 2. Native PFKS, Circuit Bootstrapping, and Full-Domain PBS -/

/-- Native base-`2^b` LWE-to-RLWE private functional key switching realizing
`TFHE.privFuncKeySwitch`. Caps the mask loop via `ksk.1.zip ct.1`, each digit loop at
`min row.length ℓ`, and each shift mask at `min v.size b`, reusing `Cslib.Crypto.subResidues`,
keeping `q`, `b`, and `ℓ` binary (`encNat`) and only `d` unary (`encUnary`). -/
@[expose] def privFuncKeySwitchResidues (d q b ℓ : ℕ)
    (ksk : List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))
    (ct : List ℕ × ℕ) : List ℕ × List ℕ :=
  let sumPart (row : List (List ℕ × List ℕ)) (raw : ℕ) (isMask : Bool) : List ℕ :=
    let v := raw % q
    (List.range d).map fun c =>
      ((List.range (min row.length ℓ)).map fun r =>
        let dig := ((v >>> (r * b)) % 2 ^ min v.size b) % q
        let e := row.getD r ([], [])
        dig * ((if isMask then e.1 else e.2).getD c 0 % q) % q).sum % q
  let sumMasks (isMask : Bool) : List ℕ :=
    let rows := (ksk.1.zip ct.1).map fun (row, raw) => sumPart row raw isMask
    (List.range d).map fun c => (rows.map fun l => l.getD c 0).sum % q
  (subResidues q (sumPart ksk.2 ct.2 true) (sumMasks true),
   subResidues q (sumPart ksk.2 ct.2 false) (sumMasks false))

/-- Native `LWE → RGSW` circuit bootstrapping realizing `TFHE.circuitBootstrap`. Uses
`Turing.MultiTapeTM.powMod` for the output gadget scale `2⁻¹ * 2 ^ (j * b_out)` modulo `q`,
keeping `q`, `b_br`, `b_pf`, `b_out`, `ℓ_br`, and `ℓ_pf` binary (`encNat`) and only `d` and
`ℓ_out` unary (`encUnary`). -/
@[expose] def circuitBootstrapResidues (d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ct : List ℕ × ℕ) : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  let (bk, pfksMask, pfksBody) := cbk
  let ct' := lweModSwitchResidues q (2 * d) ct
  let row (j : ℕ) : List ℕ × ℕ :=
    let half := ((q + 1) / 2 * powMod q 2 (j * b_out)) % q
    let lwe := sampleExtractResidues d q
      (blindRotateResidues d q b_br ℓ_br bk ct'.1 ct'.2 (List.replicate d half))
    (lwe.1, (lwe.2 + half) % q)
  ((List.range ℓ_out).map fun j => privFuncKeySwitchResidues d q b_pf ℓ_pf pfksMask (row j),
   (List.range ℓ_out).map fun j => privFuncKeySwitchResidues d q b_pf ℓ_pf pfksBody (row j))

/-- Native full-domain TFHE programmable bootstrapping realizing `TFHE.fullDomainPBS`. Builds the
lower and upper negacyclic test polynomials from `f : List ℕ` and reuses `lweModSwitchResidues`,
`blindRotateResidues`, `sampleExtractResidues`, `lweKeySwitchResidues`,
`circuitBootstrapResidues`, `rgswCMuxResidues`, and `blindRotateAccResidues`. Only `d` and
`ℓ_out` use unary `encUnary`; every other scalar parameter is binary (`encNat`). -/
@[expose] def fullDomainPBSResidues (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (f : List ℕ) (ct : List ℕ × ℕ) : List ℕ × ℕ :=
  let ct_ms := lweModSwitchResidues q (2 * d) ct
  let tvSign := List.replicate d (q / 4 % q)
  let ct_sgn := lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk
    (sampleExtractResidues d q (blindRotateResidues d q b_br ℓ_br cbk.1 ct_ms.1 ct_ms.2 tvSign))
  let c_bit := circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out cbk ct_sgn
  let tvHi := (List.range d).map fun j => (q - f.getD (j + d) 0 % q) % q
  let tvLo := (List.range d).map fun j => f.getD j 0 % q
  let acc₀ := rgswCMuxResidues d q b_out ℓ_out c_bit
    (List.replicate d 0, tvHi) (List.replicate d 0, tvLo)
  let acc := blindRotateAccResidues d q b_br ℓ_br cbk.1 ct_ms.1 ct_ms.2 acc₀
  lweKeySwitchResidues d ct.1.length q b_ks ℓ_ks ksk (sampleExtractResidues d q acc)

/-! ### 3. Exact Semantic Equivalences -/

private theorem pfksSumPart_eq {d q ℓ : ℕ} [NeZero q] (b : ℕ)
    (ksk : KeySwitchKey d q ℓ) (x : ZMod q) (isMask : Bool) :
    ((List.range d).map fun c =>
      ((List.range (min (kskResidues ksk).length ℓ)).map fun r =>
        let v := x.val % q
        let dig := ((v >>> (r * b)) % 2 ^ min v.size b) % q
        let e := (kskResidues ksk).getD r ([], [])
        dig * ((if isMask then e.1 else e.2).getD c 0 % q) % q).sum % q) =
      polyResidues (∑ j : Fin ℓ, (Radix.digit (2 ^ b) x.val j.val : ZMod q) •
        if isMask then (ksk.entries j).mask else (ksk.entries j).body).coeffs := by
  have hlen : (kskResidues ksk).length = ℓ := by simp [kskResidues]
  rw [hlen, Nat.min_self]
  apply List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
  have hcd : c < d := by simpa using hc
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod,
    List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  cases isMask <;>
    simp [kskResidues, ctResidues, polyResidues, List.getD_eq_getElem?_getD, hcd,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Radix.digit_mod_min_size, Radix.digit_eq_div_pow_mod,
      ← pow_mul, mul_comm b j.val]

/-- `privFuncKeySwitchResidues` returns `(List.replicate d 0, List.replicate d 0)` whenever
`d = 0`, `ℓ = 0`, or `b = 0`. -/
theorem privFuncKeySwitchResidues_eq_zero {d q b ℓ : ℕ}
    (h : d = 0 ∨ ℓ = 0 ∨ b = 0)
    (ksk : List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) (ct : List ℕ × ℕ) :
    privFuncKeySwitchResidues d q b ℓ ksk ct = (List.replicate d 0, List.replicate d 0) := by
  rcases h with rfl | rfl | rfl
  · simp [privFuncKeySwitchResidues, subResidues]
  · unfold privFuncKeySwitchResidues
    simp only [Nat.min_zero, List.range_zero, List.map_nil, List.sum_nil, Nat.zero_mod,
      List.map_const', List.length_range, subResidues, Prod.mk.injEq, and_self]
    exact List.ext_getElem (by simp) fun _ _ _ => by simp
  · unfold privFuncKeySwitchResidues
    apply Prod.ext <;>
      exact List.ext_getElem (by simp [subResidues]) fun _ _ _ => by
        simp [subResidues, Nat.mod_one]

/-- `privFuncKeySwitch` returns `⟨0, 0⟩` whenever `d = 0`, `ℓ = 0`, or `b = 0`. -/
theorem privFuncKeySwitch_eq_zero {n d q b ℓ : ℕ} (h : d = 0 ∨ ℓ = 0 ∨ b = 0)
    (ksk : PrivFuncKSKey n d q ℓ) (ct : LWECiphertext n q) :
    privFuncKeySwitch b ksk ct = ⟨0, 0⟩ := by
  rcases h with rfl | rfl | rfl
  · ext i <;> exact Fin.elim0 i
  · simp [privFuncKeySwitch]
  · have hdig : ∀ x j, Radix.digit 1 x j = 0 := fun x j => by
      simp [Radix.digit_eq_div_pow_mod, Nat.mod_one]
    simp [privFuncKeySwitch, hdig]

/-- `circuitBootstrap` returns the identically zero RGSW ciphertext whenever `ℓ_pf = 0` or
`b_pf = 0`. -/
theorem circuitBootstrap_eq_zero {n d q ℓ_br ℓ_pf : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out : ℕ) (hpf : ℓ_pf = 0 ∨ b_pf = 0)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ct : LWECiphertext n q) :
    circuitBootstrap b_br b_pf b_out ℓ_out cbk ct =
      ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩ := by
  have hz : ∀ (f : Fin ℓ_out → LWECiphertext d q),
      (⟨fun j => privFuncKeySwitch b_pf cbk.pfksMask (f j),
        fun j => privFuncKeySwitch b_pf cbk.pfksBody (f j)⟩ : RGSWCiphertext d q ℓ_out) =
      ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩ := fun f => by
    rw [show (fun j => privFuncKeySwitch b_pf cbk.pfksMask (f j)) = _ from
          funext fun j => privFuncKeySwitch_eq_zero (Or.inr hpf) _ (f j),
        show (fun j => privFuncKeySwitch b_pf cbk.pfksBody (f j)) = _ from
          funext fun j => privFuncKeySwitch_eq_zero (Or.inr hpf) _ (f j)]
  exact hz _

/-- `privFuncKeySwitchResidues` agrees with `TFHE.privFuncKeySwitch` whenever
`d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q` (holding unconditionally when `d = 0`, `ℓ = 0`, or `b = 0` at
every `q : ℕ`, including `q = 0`). -/
theorem privFuncKeySwitchResidues_eq {n d q ℓ : ℕ} (b : ℕ)
    (hq : d ≠ 0 → ℓ ≠ 0 → b ≠ 0 → 0 < q)
    (ksk : PrivFuncKSKey n d q ℓ) (ct : LWECiphertext n q) :
    privFuncKeySwitchResidues d q b ℓ (privFuncKSKResidues ksk) (lweCtResidues ct) =
      ctResidues (privFuncKeySwitch b ksk ct) := by
  by_cases hz : d = 0 ∨ ℓ = 0 ∨ b = 0
  · rw [privFuncKeySwitchResidues_eq_zero hz, privFuncKeySwitch_eq_zero hz]
    simp [ctResidues, polyResidues, List.ofFn_const]
  · push Not at hz
    have : NeZero q := ⟨(hq hz.1 hz.2.1 hz.2.2).ne'⟩
    have hcomp (isMask : Bool) :
        let pB := ∑ j : Fin ℓ, (Radix.digit (2 ^ b) ct.body.val j.val : ZMod q) •
          if isMask then (ksk.bodyKey.entries j).mask else (ksk.bodyKey.entries j).body
        let pM := ∑ i : Fin n, ∑ j : Fin ℓ, (Radix.digit (2 ^ b) (ct.mask i).val j.val : ZMod q) •
          if isMask then ((ksk.maskKeys i).entries j).mask else ((ksk.maskKeys i).entries j).body
        subResidues q
          ((List.range d).map fun c =>
            ((List.range (min (kskResidues ksk.bodyKey).length ℓ)).map fun r =>
              let v := ct.body.val % q
              let dig := ((v >>> (r * b)) % 2 ^ min v.size b) % q
              let e := (kskResidues ksk.bodyKey).getD r ([], [])
              dig * ((if isMask then e.1 else e.2).getD c 0 % q) % q).sum % q)
          ((List.range d).map fun c =>
            (((privFuncKSKResidues ksk).1.zip (lweCtResidues ct).1 |>.map fun (row, raw) =>
              (List.range d).map fun c' =>
                ((List.range (min row.length ℓ)).map fun r =>
                  let v := raw % q
                  let dig := ((v >>> (r * b)) % 2 ^ min v.size b) % q
                  let e := row.getD r ([], [])
                  dig * ((if isMask then e.1 else e.2).getD c' 0 % q) % q).sum % q).map
              fun l => l.getD c 0).sum % q) =
        polyResidues (pB - pM).coeffs := by
      intro pB pM
      rw [pfksSumPart_eq b ksk.bodyKey ct.body isMask]
      have hms : ((List.range d).map fun c =>
          (((privFuncKSKResidues ksk).1.zip (lweCtResidues ct).1 |>.map fun (row, raw) =>
            (List.range d).map fun c' =>
              ((List.range (min row.length ℓ)).map fun r =>
                let v := raw % q
                let dig := ((v >>> (r * b)) % 2 ^ min v.size b) % q
                let e := row.getD r ([], [])
                dig * ((if isMask then e.1 else e.2).getD c' 0 % q) % q).sum % q).map
            fun l => l.getD c 0).sum % q) = polyResidues pM.coeffs := by
        rw [privFuncKSKResidues, lweCtResidues, polyResidues,
          Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
        apply List.ext_getElem (by simp [polyResidues]) fun c hc _ => ?_
        have hcd : c < d := by simpa using hc
        simp only [List.getElem_map, List.getElem_range, List.map_ofFn, List.sum_ofFn,
          polyResidues, List.getElem_ofFn, pM, Negacyclic.coeffs_sum, Finset.sum_apply,
          Function.comp_apply]
        simp_rw [pfksSumPart_eq b _ _ isMask]
        simp only [polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hcd,
          reduceDIte, Option.getD_some]
        rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod,
          Nat.cast_sum]
        refine congrArg (ZMod.val (n := q)) (Finset.sum_congr rfl fun i _ => ?_)
        simp only [ZMod.natCast_zmod_val, Negacyclic.coeffs_sum, Finset.sum_apply]
      rw [hms, subResidues_polyResidues]
      rfl
    exact Prod.ext (hcomp true) (hcomp false)

private theorem half_gadget_eq {q : ℕ} (hq_odd : Odd q) (e : ℕ) :
    ((q + 1) / 2 * powMod q 2 e) % q = ((2 : ZMod q)⁻¹ * (2 ^ e : ZMod q)).val := by
  have : NeZero q := ⟨hq_odd.pos.ne'⟩
  have hinv : (((q + 1) / 2 : ℕ) : ZMod q) = (2 : ZMod q)⁻¹ := by
    have hmul : (2 : ZMod q) * (((q + 1) / 2 : ℕ) : ZMod q) = 1 := by
      obtain ⟨m, rfl⟩ := hq_odd
      have h : 2 * ((2 * m + 1 + 1) / 2) = 2 * m + 1 + 1 := by omega
      have hcast : ((2 * ((2 * m + 1 + 1) / 2) : ℕ) : ZMod (2 * m + 1)) = 1 := by
        rw [h]
        simp
      exact_mod_cast hcast
    exact (ZMod.inv_eq_of_mul_eq_one q 2 _ hmul).symm
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ hq_odd.pos), ZMod.natCast_mod, Nat.cast_mul, hinv,
    natCast_powMod hq_odd.pos.ne' 2 e]
  simp

/-- `circuitBootstrapResidues` agrees with `TFHE.circuitBootstrap` whenever
`ℓ_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q` (holding unconditionally when `ℓ_out = 0`, `ℓ_pf = 0`,
or `b_pf = 0` for every `q : ℕ`, including `q = 0` and even `q`). -/
theorem circuitBootstrapResidues_eq {n d q ℓ_br ℓ_pf : ℕ} [NeZero d]
    (b_br b_pf b_out ℓ_out : ℕ) (hq_odd : ℓ_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ct : LWECiphertext n q) :
    circuitBootstrapResidues d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweCtResidues ct) =
      rgswResidues (circuitBootstrap b_br b_pf b_out ℓ_out cbk ct) := by
  by_cases hz : ℓ_out = 0 ∨ ℓ_pf = 0 ∨ b_pf = 0
  · rcases hz with rfl | hpf
    · simp [circuitBootstrapResidues, rgswResidues]
    · rw [circuitBootstrap_eq_zero b_br b_pf b_out ℓ_out hpf]
      unfold circuitBootstrapResidues
      apply Prod.ext <;>
        exact List.ext_getElem (by simp [rgswResidues]) fun _ _ _ => by
          simp [privFuncKeySwitchResidues_eq_zero (Or.inr hpf), rgswResidues, ctResidues,
            polyResidues, List.ofFn_const]
  · push Not at hz
    have hodd := hq_odd hz.1 hz.2.1 hz.2.2
    have : NeZero q := ⟨hodd.pos.ne'⟩
    have : NeZero (2 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
    have hrow (j : Fin ℓ_out) :
        let ct' := lweModSwitch (2 * d) ct
        let half : ZMod q := (2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)
        let h := ((q + 1) / 2 * powMod q 2 (j.val * b_out)) % q
        let lwe := sampleExtractResidues d q
          (blindRotateResidues d q b_br ℓ_br (bkResidues cbk.bk)
            (polyResidues ct'.mask) ct'.body.val (List.replicate d h))
        (lwe.1, (lwe.2 + h) % q) =
          lweCtResidues
            (let ext := sampleExtract (blindRotate b_br cbk.bk ct'.mask ct'.body
              (testPoly (constSignLUT d q half)))
             ⟨ext.mask, ext.body + half⟩) := by
      dsimp only
      have htv : List.replicate d ((2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)).val =
          polyResidues (testPoly (constSignLUT d q
            ((2 : ZMod q)⁻¹ * (2 ^ (j.val * b_out) : ZMod q)))).coeffs := by
        apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
        have hid : i < d := by simpa using hi
        simp [polyResidues, coeffs_testPoly, constSignLUT,
          Nat.mod_eq_of_lt (show i < 2 * d by omega), hid]
      rw [half_gadget_eq hodd (j.val * b_out), htv, blindRotateResidues_eq,
        sampleExtractResidues_eq]
      simp [lweCtResidues, ZMod.val_add]
    unfold circuitBootstrapResidues circuitBootstrap
    dsimp only [circuitBootKeyResidues, rgswResidues]
    rw [lweModSwitchResidues_eq]
    dsimp only [lweCtResidues]
    apply Prod.ext
    · apply List.ext_getElem (by simp) fun j hj _ => ?_
      have hjℓ : j < ℓ_out := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hrow ⟨j, hjℓ⟩]
      exact privFuncKeySwitchResidues_eq b_pf (fun _ _ _ => hodd.pos) cbk.pfksMask _
    · apply List.ext_getElem (by simp) fun j hj _ => ?_
      have hjℓ : j < ℓ_out := by simpa using hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hrow ⟨j, hjℓ⟩]
      exact privFuncKeySwitchResidues_eq b_pf (fun _ _ _ => hodd.pos) cbk.pfksBody _

private theorem negacyclicMulResidues_replicate_zero (d q : ℕ) (b : List ℕ) :
    negacyclicMulResidues d q (List.replicate d 0) b = List.replicate d 0 :=
  have hz : Polynomial.ofCoeffList (List.replicate d (0 : ℤ)) = 0 :=
    AddMonoidAlgebra.ext (Finsupp.ext fun k => (Polynomial.coeff_ofCoeffList _ k).trans (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl))
  have hm (k : ℕ) (hk : k < 2 * d) :
      (mulZJet (2 * d) (List.replicate d (0 : ℤ)) ((b.take d).map Int.ofNat)).getD k 0 = 0 := by
    rw [← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet hk, hz, zero_mul]
    exact Polynomial.coeff_zero k
  List.ext_getElem (by simp [negacyclicMulResidues]) fun i hi _ => by
    have hid : i < d := by simpa [negacyclicMulResidues] using hi
    simp only [negacyclicMulResidues, List.take_replicate, Nat.min_self, List.map_replicate,
      List.getElem_map, List.getElem_range, List.getElem_replicate,
      show Int.ofNat 0 = (0 : ℤ) from rfl, hm i (by omega), hm (d + i) (by omega), sub_self]
    simp

private theorem negacyclicInnerResidues_replicate_zero (d q m : ℕ) (r : List (List ℕ)) :
    negacyclicInnerResidues d q (List.replicate m (List.replicate d 0)) r = List.replicate d 0 :=
  List.ext_getElem (by simp [negacyclicInnerResidues]) fun i hi _ => by
    have hid : i < d := by simpa [negacyclicInnerResidues] using hi
    simp only [negacyclicInnerResidues, List.getElem_map, List.getElem_range, List.map_map,
      Function.comp_def]
    rw [List.map_congr_left (g := fun _ => 0) fun x hx => by
      simp [List.eq_of_mem_replicate (List.of_mem_zip hx).1, negacyclicMulResidues_replicate_zero,
        hid]]
    simp

private theorem rgswCMuxResidues_b_zero_eq {d q ℓ : ℕ} [NeZero q]
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (C' : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q)
    (h0 : List.replicate d 0 = polyResidues (0 : Fin d → ZMod q)) :
    rgswCMuxResidues d q 0 ℓ C (ctResidues ct₀) (ctResidues ct₁) =
      ctResidues (rgswCMux 0 ℓ C' ct₀ ct₁) := by
  have hdec (m : ℕ) (p : List ℕ) :
      polyDecompResidues d q 0 m p = List.replicate m (List.replicate d 0) :=
    List.ext_getElem (by simp [polyDecompResidues]) fun _ _ _ => by
      simp [polyDecompResidues, List.map_const', Nat.mod_one]
  have hrgsw : rgswExternalProduct 0 ℓ C' (ct₁ - ct₀) = 0 := by
    ext i <;> simp [rgswExternalProduct_eq, show ∀ (a : Negacyclic (ZMod q) d) j,
      polyDecomp 0 ℓ a j = 0 from fun _ _ => Negacyclic.ext (funext fun _ => by simp [polyDecomp])]
  rw [rgswCMux_eq, hrgsw, show ct₀ + 0 = ct₀ from by ext i <;> simp]
  simp only [rgswCMuxResidues, rgswExternalProductResidues, ctAddResidues, hdec,
    negacyclicInnerResidues_replicate_zero]
  simp only [h0, addResidues_polyResidues, add_zero, ctResidues]

private theorem rgswCMuxResidues_zero_ct (d q b ℓ : ℕ)
    (C : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :
    let z := (List.replicate d 0, List.replicate d 0)
    rgswCMuxResidues d q b ℓ C z z = z := by
  have hsub : subResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [subResidues]) fun _ _ _ => by simp [subResidues]
  have hadd : addResidues q (List.replicate d 0) (List.replicate d 0) = List.replicate d 0 :=
    List.ext_getElem (by simp [addResidues]) fun _ _ _ => by simp [addResidues]
  have hdec (m : ℕ) : polyDecompResidues d q b m (List.replicate d 0) =
      List.replicate m (List.replicate d 0) :=
    List.ext_getElem (by simp [polyDecompResidues]) fun _ _ _ => by
      simp [polyDecompResidues]
  simp only [rgswCMuxResidues, ctSubResidues, ctAddResidues, rgswExternalProductResidues,
    hsub, hdec, negacyclicInnerResidues_replicate_zero, hadd]

/-- `fullDomainPBSResidues` agrees with `TFHE.fullDomainPBS` whenever
`ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q` (requiring only `[NeZero d]` and `[NeZero q]`
when `ℓ_out = 0`, `b_out = 0`, `ℓ_pf = 0`, or `b_pf = 0`). -/
theorem fullDomainPBSResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d] [NeZero q]
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd : ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (lutResidues f) (lweCtResidues ct) =
      lweCtResidues (fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk f ct) := by
  have hd : 0 < d := NeZero.pos d
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne d)⟩
  have hzero : List.replicate d 0 = polyResidues (0 : Negacyclic (ZMod q) d).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by simp [polyResidues]
  have htvSign : List.replicate d (q / 4 % q) =
      polyResidues (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q))).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
      simp [polyResidues, coeffs_testPoly, constSignLUT, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show i < 2 * d from Nat.lt_of_lt_of_le (by simpa using hi)
          (Nat.le_mul_of_pos_left d Nat.zero_lt_two)), show i < d by simpa using hi]
  have htvLo : ((List.range d).map fun j => (lutResidues f).getD j 0 % q) =
      polyResidues (testPoly (negacyclicLo d q f)).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
      have hjd : j < d := by simpa using hj
      simp [lutResidues, polyResidues, coeffs_testPoly, negacyclicLo, List.getD_eq_getElem?_getD,
        show j < 2 * d by omega, Nat.mod_eq_of_lt (show j < 2 * d by omega), hjd,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have htvHi : ((List.range d).map fun j => (q - (lutResidues f).getD (j + d) 0 % q) % q) =
      polyResidues (testPoly (negacyclicHi d q f)).coeffs :=
    List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
      have hjd : j < d := by simpa using hj
      simp [lutResidues, polyResidues, coeffs_testPoly, negacyclicHi, List.getD_eq_getElem?_getD,
        show j + d < 2 * d by omega, Nat.mod_eq_of_lt (show j < 2 * d by omega), hjd,
        Nat.mod_eq_of_lt (ZMod.val_lt _), ← Nat.cast_add, ZMod.neg_val']
  let ct_ms := lweModSwitch (2 * d) ct
  let ct_sgn := lweKeySwitch b_ks ksk (sampleExtract (blindRotate b_br cbk.bk
    ct_ms.mask ct_ms.body (testPoly (constSignLUT d q ((q / 4 : ℕ) : ZMod q)))))
  have hsgn : lweKeySwitchResidues d (lweCtResidues ct).1.length q b_ks ℓ_ks (lweKSKResidues ksk)
      (sampleExtractResidues d q (blindRotateResidues d q b_br ℓ_br
        (circuitBootKeyResidues cbk).1 (lweCtResidues ct_ms).1 (lweCtResidues ct_ms).2
        (List.replicate d (q / 4 % q)))) = lweCtResidues ct_sgn := by
    rw [show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues], htvSign,
      lweCtResidues]
    change lweKeySwitchResidues d n q b_ks ℓ_ks (lweKSKResidues ksk) (sampleExtractResidues d q
      (blindRotateResidues d q b_br ℓ_br (bkResidues cbk.bk) _ _ _)) = _
    rw [blindRotateResidues_eq, sampleExtractResidues_eq, lweKeySwitchResidues_eq]
  unfold fullDomainPBSResidues fullDomainPBS
  dsimp only
  rw [lweModSwitchResidues_eq ct, hsgn, hzero, htvHi, htvLo,
    show (lweCtResidues ct).1.length = n by simp [lweCtResidues, polyResidues]]
  change lweKeySwitchResidues d n q b_ks ℓ_ks _ (sampleExtractResidues d q
    (blindRotateAccResidues d q b_br ℓ_br (bkResidues cbk.bk) (polyResidues ct_ms.mask)
      ct_ms.body.val (rgswCMuxResidues d q b_out ℓ_out _
        (ctResidues ⟨0, testPoly (negacyclicHi d q f)⟩)
        (ctResidues ⟨0, testPoly (negacyclicLo d q f)⟩)))) = _
  by_cases hb : b_out = 0
  · subst hb
    rw [rgswCMuxResidues_b_zero_eq _ (circuitBootstrap b_br b_pf 0 ℓ_out cbk ct_sgn) _ _ hzero,
      blindRotateAccResidues_eq, sampleExtractResidues_eq, lweKeySwitchResidues_eq]
  · rw [circuitBootstrapResidues_eq b_br b_pf b_out ℓ_out
      (fun hℓ hpf hbpf => hq_odd hℓ hb hpf hbpf) cbk ct_sgn, rgswCMuxResidues_eq,
      blindRotateAccResidues_eq, sampleExtractResidues_eq, lweKeySwitchResidues_eq]

/-- `fullDomainPBS` maps the identically zero lookup table to `⟨0, 0⟩` for arbitrary keys,
parameters, ciphertext, and modulus `q`. -/
theorem fullDomainPBS_zero_lut {n d q ℓ_br ℓ_ks ℓ_pf : ℕ} [NeZero d]
    (b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (ct : LWECiphertext n q) :
    fullDomainPBS b_br b_ks b_pf b_out ℓ_out cbk ksk (fun _ => 0) ct = ⟨0, 0⟩ := by
  have hlo : testPoly (negacyclicLo d q (fun _ => 0)) = 0 :=
    Negacyclic.ext (funext fun i => by simp [coeffs_testPoly, negacyclicLo])
  have hhi : testPoly (negacyclicHi d q (fun _ => 0)) = 0 :=
    Negacyclic.ext (funext fun i => by simp [coeffs_testPoly, negacyclicHi])
  have hcmux : ∀ (b ℓ : ℕ) (C : RGSWCiphertext d q ℓ),
      rgswCMux b ℓ C (0 : Ciphertext d q) 0 = 0 := fun _ _ _ => by
    ext i <;> simp [rgswCMux_eq, rgswExternalProduct_eq]
  have hzero_ct : (⟨0, 0⟩ : Ciphertext d q) = 0 := by ext i <;> rfl
  simp only [fullDomainPBS, hlo, hhi, hzero_ct, hcmux]
  rw [← hzero_ct, blindRotateAcc_zero]
  ext i <;> simp [sampleExtract_mask, sampleExtract_body, lweKeySwitch_mask, lweKeySwitch_body,
    Radix.digit_eq_div_pow_mod]

/-- `fullDomainPBSResidues` maps the identically zero lookup table `List.replicate (2 * d) 0` to
`(List.replicate ct.1.length 0, 0)` for arbitrary keys, parameters, ciphertext, and modulus `q`. -/
theorem fullDomainPBSResidues_zero_lut (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (ct : List ℕ × ℕ) :
    fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out
        cbk ksk (List.replicate (2 * d) 0) ct = (List.replicate ct.1.length 0, 0) := by
  have hse (p : List ℕ × List ℕ) (h1 : ∀ i, p.1.getD i 0 = 0) (h2 : ∀ i, p.2.getD i 0 = 0) :
      sampleExtractResidues d q p = (List.replicate d 0, 0) := Prod.ext
    (List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues]) fun _ _ _ => by
      simp [sampleExtractResidues, sampleExtractAtResidues, -List.getD_eq_getElem?_getD, h1])
    (by simp [sampleExtractResidues, sampleExtractAtResidues, -List.getD_eq_getElem?_getD, h2])
  have hrot (a : ℕ) : ctMonomialMulResidues d q a (List.replicate d 0, List.replicate d 0) =
      (List.replicate d 0, List.replicate d 0) := Prod.ext
    (List.ext_getElem (by simp [ctMonomialMulResidues, monomialMulResidues]) fun _ _ _ => by
      simp [ctMonomialMulResidues, monomialMulResidues])
    (List.ext_getElem (by simp [ctMonomialMulResidues, monomialMulResidues]) fun _ _ _ => by
      simp [ctMonomialMulResidues, monomialMulResidues])
  have hacc (m body) : sampleExtractResidues d q (blindRotateAccResidues d q b_br ℓ_br cbk.1 m
      body (List.replicate d 0, List.replicate d 0)) = (List.replicate d 0, 0) := by
    by_cases hz : d = 0 ∨ q = 0
    · unfold blindRotateAccResidues blindRotateAccWithResidues
      rw [ite_eq_left (by rcases hz with rfl | rfl <;> simp)]
      exact hse ([], []) (by simp) (by simp)
    · push Not at hz
      have hfold (l : List ((List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ)) :
          l.foldl (fun acc p => rgswCMuxResidues d q b_br ℓ_br p.1 acc
            (ctMonomialMulResidues d q p.2 acc)) (List.replicate d 0, List.replicate d 0) =
            (List.replicate d 0, List.replicate d 0) := by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp only [List.foldl_cons, hrot, rgswCMuxResidues_zero_ct, ih]
      unfold blindRotateAccResidues blindRotateAccWithResidues
      rw [ite_eq_right (by simp [hz.1, hz.2]), hrot, hfold]
      exact hse (List.replicate d 0, List.replicate d 0) (fun _ => by simp) (fun _ => by simp)
  have htvHi : ((List.range d).map fun j =>
      (q - (List.replicate (2 * d) 0).getD (j + d) 0 % q) % q) = List.replicate d 0 :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have htvLo : ((List.range d).map fun j =>
      (List.replicate (2 * d) 0).getD j 0 % q) = List.replicate d 0 :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  simp only [fullDomainPBSResidues, htvHi, htvLo, rgswCMuxResidues_zero_ct, hacc,
    lweKeySwitchResidues_zero_ct]

/-- Output mask length of `fullDomainPBSResidues` equals the input ciphertext mask length. -/
theorem fullDomainPBSResidues_mask_length
    (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : ℕ)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (f : List ℕ) (ct : List ℕ × ℕ) :
    (fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct).1.length =
      ct.1.length := by
  simp [fullDomainPBSResidues, lweKeySwitchResidues]

/-- Mask-length and `encLWECtResidues` encoded-size bound for `fullDomainPBSResidues`: if
`ct.1.length ≤ n` and `2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ B`, then the
output mask has length `≤ n` and its encoding has length `≤ B`. -/
theorem fullDomainPBSResidues_enc_le
    (d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out n B : ℕ)
    (hB : 2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length ≤ B)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (f : List ℕ) (ct : List ℕ × ℕ) (hct : ct.1.length ≤ n) :
    let out := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct
    out.1.length ≤ n ∧ (encLWECtResidues out).length ≤ B := by
  let out := fullDomainPBSResidues d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out cbk ksk f ct
  have hle : out.1.length ≤ n :=
    (fullDomainPBSResidues_mask_length ..).le.trans hct
  have hmem : ∀ v ∈ out.1, v ≤ q := fun v hv => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by
      simpa only [out, fullDomainPBSResidues, lweKeySwitchResidues] using hv)
    cases q with
    | zero => simp
    | succ q => exact (Nat.mod_lt _ (Nat.succ_pos q)).le
  have hbody : out.2 ≤ q := by
    cases q with
    | zero =>
      have hse0 : sampleExtractResidues d 0 ([], []) = (List.replicate d 0, 0) := Prod.ext
        (List.ext_getElem (by simp [sampleExtractResidues, sampleExtractAtResidues])
          fun _ _ _ => by simp [sampleExtractResidues, sampleExtractAtResidues])
        (by simp [sampleExtractResidues, sampleExtractAtResidues])
      have hba0 (m b a) : blindRotateAccResidues d 0 b_br ℓ_br cbk.1 m b a = ([], []) := by
        simp [blindRotateAccResidues, blindRotateAccWithResidues]
      simp [out, fullDomainPBSResidues, hba0, hse0, lweKeySwitchResidues_zero_ct]
    | succ q =>
      have hpos : (0 : ℤ) < ((q + 1 : ℕ) : ℤ) := by omega
      unfold out fullDomainPBSResidues lweKeySwitchResidues
      exact ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr (Int.emod_lt_of_pos _ hpos)).le
  have h1 := Nat.mul_le_mul_left 2
    (length_encList_le_mul encNat hle fun v hv => length_encNat_mono (hmem v hv))
  have h2 := length_encNat_mono hbody
  have h3 : (encLWECtResidues out).length ≤
      2 * (encList encNat out.1).length + 1 + (encNat out.2).length := by
    enc_len [encLWECtResidues]
  exact ⟨hle, (h3.trans (Nat.add_le_add (Nat.add_le_add_right h1 1) h2)).trans hB⟩

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `privFuncKeySwitchResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_privFuncKeySwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {ksk : α → List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)}
    {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hksk : ComputableInPolyTime ksk enc encPrivFuncKSKResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => privFuncKeySwitchResidues (d x) (q x) (b x) (ℓ x) (ksk x) (ct x))
      enc encCtResidues := by
  unfold privFuncKeySwitchResidues
  realize_ppt

/-- `circuitBootstrapResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`
and binary `q`, `b_br`, `b_pf`, `b_out`, `ℓ_br`, `ℓ_pf`, key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_circuitBootstrapResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_br b_pf b_out ℓ_br ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => circuitBootstrapResidues (d x) (q x) (b_br x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_pf x) (ℓ_out x) (cbk x) (ct x))
      enc encRGSWResidues := by
  have hfst := ComputableInPolyTime.fst enc encNat
  have hct' : ComputableInPolyTime (fun x => lweModSwitchResidues (q x) (2 * d x) (ct x))
      enc encLWECtResidues := by realize_ppt
  have hpow : ComputableInPolyTime
      (fun p : α × ℕ => powMod (q p.1) 2 (p.2 * b_out p.1))
      (encProd enc encNat) encNat :=
    computableInPolyTime_powMod (hq.comp hfst) (by realize_ppt) (by realize_ppt)
  have hhalf : ComputableInPolyTime
      (fun p : α × ℕ => ((q p.1 + 1) / 2 * powMod (q p.1) 2 (p.2 * b_out p.1)) % q p.1)
      (encProd enc encNat) encNat := by realize_ppt
  have hrow : ComputableInPolyTime
      (fun p : α × ℕ =>
        let ct' := lweModSwitchResidues (q p.1) (2 * d p.1) (ct p.1)
        let h := ((q p.1 + 1) / 2 * powMod (q p.1) 2 (p.2 * b_out p.1)) % q p.1
        let lwe := sampleExtractResidues (d p.1) (q p.1)
          (blindRotateResidues (d p.1) (q p.1) (b_br p.1) (ℓ_br p.1) (cbk p.1).1 ct'.1 ct'.2
            (List.replicate (d p.1) h))
        (lwe.1, (lwe.2 + h) % q p.1))
      (encProd enc encNat) encLWECtResidues := by
    have hrep : ComputableInPolyTime
        (fun p : α × ℕ =>
          List.replicate (d p.1)
            (((q p.1 + 1) / 2 * powMod (q p.1) 2 (p.2 * b_out p.1)) % q p.1))
        (encProd enc encNat) (encList encNat) := by realize_ppt
    have hbr := computableInPolyTime_blindRotateResidues (hd.comp hfst) (hq.comp hfst)
      (hb_br.comp hfst) (hℓ_br.comp hfst) (((ComputableInPolyTime.fst _ _).comp hcbk).comp hfst)
      (((ComputableInPolyTime.fst _ _).comp hct').comp hfst)
      (((ComputableInPolyTime.snd _ _).comp hct').comp hfst) hrep
    have hse := computableInPolyTime_sampleExtractResidues (hd.comp hfst) (hq.comp hfst) hbr
    realize_ppt
  have hrange : ComputableInPolyTime (fun x => List.range (ℓ_out x)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hℓ_out
  have hpart (sel : (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
        (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
        (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))) →
        List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))
      (hsel : ComputableInPolyTime (fun x => sel (cbk x)) enc encPrivFuncKSKResidues) :
      ComputableInPolyTime
        (fun x => (List.range (ℓ_out x)).map fun j =>
          privFuncKeySwitchResidues (d x) (q x) (b_pf x) (ℓ_pf x) (sel (cbk x))
            (let ct' := lweModSwitchResidues (q x) (2 * d x) (ct x)
             let h := ((q x + 1) / 2 * powMod (q x) 2 (j * b_out x)) % q x
             let lwe := sampleExtractResidues (d x) (q x)
               (blindRotateResidues (d x) (q x) (b_br x) (ℓ_br x) (cbk x).1 ct'.1 ct'.2
                 (List.replicate (d x) h))
             (lwe.1, (lwe.2 + h) % q x)))
        enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_privFuncKeySwitchResidues (hd.comp hfst) (hq.comp hfst)
        (hb_pf.comp hfst) (hℓ_pf.comp hfst) (hsel.comp hfst) hrow)
      ComputableInPolyTime.id' hrange
  have hm := hpart (fun c => c.2.1)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hcbk))
  have hb := hpart (fun c => c.2.2)
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hcbk))
  exact hm.prod hb

/-- `fullDomainPBSResidues` is computable in uniform polynomial time with unary `d` and `ℓ_out`
and binary `q`, `b_br`, `b_ks`, `b_pf`, `b_out`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, lookup table, and
ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_fullDomainPBSResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_br b_ks b_pf b_out ℓ_br ℓ_ks ℓ_pf ℓ_out : α → ℕ}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {f : α → List ℕ} {ct : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_br : ComputableInPolyTime b_br enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hb_pf : ComputableInPolyTime b_pf enc encNat)
    (hb_out : ComputableInPolyTime b_out enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hℓ_pf : ComputableInPolyTime ℓ_pf enc encNat)
    (hℓ_out : ComputableInPolyTime ℓ_out enc encUnary)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => fullDomainPBSResidues (d x) (q x) (b_br x) (b_ks x) (b_pf x) (b_out x)
        (ℓ_br x) (ℓ_ks x) (ℓ_pf x) (ℓ_out x) (cbk x) (ksk x) (f x) (ct x))
      enc encLWECtResidues := by
  have hdn : ComputableInPolyTime d enc encNat := by realize_ppt
  have hℓ_nat : ComputableInPolyTime ℓ_out enc encNat := by realize_ppt
  have hctlen : ComputableInPolyTime (fun x => (ct x).1.length) enc encUnary := by realize_ppt
  have hct_ms : ComputableInPolyTime (fun x => lweModSwitchResidues (q x) (2 * d x) (ct x))
      enc encLWECtResidues := by realize_ppt
  have htvSign : ComputableInPolyTime (fun x => List.replicate (d x) (q x / 4 % q x))
      enc (encList encNat) := by realize_ppt
  have hct_sgn : ComputableInPolyTime
      (fun x =>
        let m := lweModSwitchResidues (q x) (2 * d x) (ct x)
        lweKeySwitchResidues (d x) (ct x).1.length (q x) (b_ks x) (ℓ_ks x) (ksk x)
          (sampleExtractResidues (d x) (q x)
            (blindRotateResidues (d x) (q x) (b_br x) (ℓ_br x) (cbk x).1 m.1 m.2
              (List.replicate (d x) (q x / 4 % q x)))))
      enc encLWECtResidues := by
    have hbr := computableInPolyTime_blindRotateResidues hd hq hb_br hℓ_br
      ((ComputableInPolyTime.fst _ _).comp hcbk)
      ((ComputableInPolyTime.fst _ _).comp hct_ms)
      ((ComputableInPolyTime.snd _ _).comp hct_ms) htvSign
    have hse := computableInPolyTime_sampleExtractResidues hd hq hbr
    exact computableInPolyTime_lweKeySwitchResidues hdn hctlen hq hb_ks hℓ_ks hksk hse
  have hc_bit := computableInPolyTime_circuitBootstrapResidues hd hq hb_br hb_pf hb_out
    hℓ_br hℓ_pf hℓ_out hcbk hct_sgn
  have hpairHi : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0,
        (List.range (d x)).map fun j => (q x - (f x).getD (j + d x) 0 % q x) % q x))
      enc encCtResidues := by realize_ppt
  have hpairLo : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0,
        (List.range (d x)).map fun j => (f x).getD j 0 % q x))
      enc encCtResidues := by realize_ppt
  have hacc₀ := computableInPolyTime_rgswCMuxResidues hd hq hb_out hℓ_nat hc_bit hpairHi hpairLo
  have hacc := computableInPolyTime_blindRotateAccResidues hd hq hb_br hℓ_br
    ((ComputableInPolyTime.fst _ _).comp hcbk)
    ((ComputableInPolyTime.fst _ _).comp hct_ms)
    ((ComputableInPolyTime.snd _ _).comp hct_ms) hacc₀
  have hse := computableInPolyTime_sampleExtractResidues hd hq hacc
  exact computableInPolyTime_lweKeySwitchResidues hdn hctlen hq hb_ks hℓ_ks hksk hse

/-! ### 5. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `Odd q = 524287`, `d = 4`, `n = 1`, `ℓ_out = 19`, non-negacyclic `f`
-- (`¬ IsNegacyclicLUT 4 524287 f`), verifying `fullDomainPBSResidues` agrees with
-- `lweCtResidues (fullDomainPBS ...)` and composes with `fullDomainPBS_decode_correct` to recover
-- `outMsg = 2 : ZMod 3`.
private example :
    let f : ZMod (2 * 4) → ZMod 524287 :=
      fun x => if x.val < 4 then 0 else ((2 * (524287 / 3) : ℕ) : ZMod 524287)
    let S : Negacyclic (ZMod 524287) 4 := 1
    let e : Negacyclic ℤ 4 := 1
    let mkPFKS (out : Negacyclic (ZMod 524287) 4) : PrivFuncKSKey 4 4 524287 19 :=
      { maskKeys := fun i => ⟨fun j =>
          ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • (S.coeffs i • out) + castPoly e⟩⟩
        bodyKey := ⟨fun j => ⟨0, (2 ^ (j.val * 1) : ZMod 524287) • out + castPoly e⟩⟩ }
    let cbk : CircuitBootKey 1 4 524287 19 19 :=
      { bk := fun i => rgswEncrypt 1 S (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0
          (fun _ => e) (fun _ => e)
        pfksMask := mkPFKS (-S)
        pfksBody := mkPFKS 1 }
    let ksk : LWEKeySwitchKey 4 1 524287 19 :=
      ⟨fun j r => ⟨0, (2 ^ (r.val * 1) : ZMod 524287) * S.coeffs j + (1 : ℤ)⟩⟩
    let ct : LWECiphertext 1 524287 := ⟨0, ((-131072 : ℤ) : ZMod 524287)⟩
    ¬ IsNegacyclicLUT 4 524287 f ∧
      fullDomainPBSResidues 4 524287 1 1 1 1 19 19 19 19
          (circuitBootKeyResidues cbk) (lweKSKResidues ksk) (lutResidues f) (lweCtResidues ct) =
        lweCtResidues (fullDomainPBS 1 1 1 1 19 cbk ksk f ct) ∧
      ZMod.modulusSwitch 3
        ((fullDomainPBS 1 1 1 1 19 cbk ksk f ct).phase (binarySecret 524287 ![true])) =
        (2 : ZMod 3) := by
  intro f S e mkPFKS cbk ksk ct
  have hnot : ¬ IsNegacyclicLUT 4 524287 f := fun h => by
    have h1 := h 1
    revert h1
    decide
  have hodd : Odd 524287 := ⟨262143, by decide⟩
  have hcov : 524287 ≤ 2 ^ (19 * 1) := by decide
  have h1 : ∀ r : Fin 4, |(1 : Negacyclic ℤ 4).coeffs r| ≤ (1 : ℕ) := fun r => by
    rw [Negacyclic.coeffs_one]
    split_ifs <;> decide
  have hbk : ∀ i, IsRGSW 1 (castPoly (q := 524287) (1 : Negacyclic ℤ 4))
      (if (![true] : Fin 1 → Bool) i then 1 else 0) (cbk.bk i) (fun _ => 1) (fun _ => 1) := by
    intro i
    simpa only [cbk, S, e, map_one] using isRGSW_rgswEncrypt 1
      (1 : Negacyclic (ZMod 524287) 4) (if (![true] : Fin 1 → Bool) i then 1 else 0) 0 0
      (fun _ => 1) (fun _ => 1)
  have hpb : IsPrivFuncKSK 1 (castPoly (q := 524287) (1 : Negacyclic ℤ 4))
      (castPoly (q := 524287) (1 : Negacyclic ℤ 4)).coeffs 1 cbk.pfksBody
      (fun _ _ => 1) (fun _ => 1) :=
    ⟨fun _ _ => by simp [cbk, mkPFKS, S, e, Ciphertext.phase, map_one],
     fun _ => by simp [cbk, mkPFKS, e, Ciphertext.phase]⟩
  have hksk : IsLWEKeySwitchKey 1 (binarySecret 524287 ![true])
      (castPoly (q := 524287) (1 : Negacyclic ℤ 4)).coeffs ksk (fun _ _ => 1) :=
    fun _ _ => by simp [ksk, S, LWECiphertext.phase]
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) +
      (1 + (BitString.weight (![true] : Fin 1 → Bool) : ℚ)) / 2 →
      f (6 + (δ : ZMod (2 * 4))) = f 6 := fun δ hδ => by
    rw [show BitString.weight (![true] : Fin 1 → Bool) = 1 by decide] at hδ
    have ⟨hlo, hhi⟩ := abs_le.mp hδ
    have hlo' : (-2 : ℤ) < δ := by exact_mod_cast (show (-2 : ℚ) < δ by linarith)
    have hhi' : δ < 2 := by exact_mod_cast (show (δ : ℚ) < 2 by linarith)
    have hfin : ∀ k : Fin 3, f (6 + (((k.val : ℤ) - 1 : ℤ) : ZMod 8)) = f 6 := by decide
    have hk := hfin ⟨(δ + 1).toNat, by omega⟩
    dsimp only at hk
    rwa [show ((δ + 1).toNat : ℤ) - 1 = δ by omega] at hk
  refine ⟨hnot, fullDomainPBSResidues_eq 1 1 1 1 19 (fun _ _ _ _ => hodd) cbk ksk f ct, ?_⟩
  exact fullDomainPBS_decode_correct 1 1 1 1 19 1 1 1 hodd hcov hcov hcov hcov ![true] 1
    cbk _ _ _ _ hbk (fun _ _ => h1) (fun _ _ => h1) hpb (fun _ _ _ => h1) (fun _ => h1)
    ksk _ hksk (fun _ _ => by decide) f ct 6 (-131072) (1 / 2) 2
    (by simp [ct, LWECiphertext.phase])
    ⟨-1, by norm_num [show (6 : ZMod (2 * 4)).val = 6 by decide]⟩
    hflat (by decide) (by decide) (by decide)

-- W2: degenerate and zero-collapse boundaries (`d = 0`, `q = 0`, `q = 1`, `n = 0`, `ℓ_out = 0`,
-- `ℓ = 0`/`b = 0` at `d = 1, q = 0`, `ℓ_pf = 0`/`b_pf = 0` and `b_out = 0` at `ℓ_out = 1, q = 4`).
private example :
    let zcbk (q ℓ_pf : ℕ) : CircuitBootKey 0 1 q 0 ℓ_pf :=
      ⟨Fin.elim0, ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩,
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩⟩
    let cbk2 : CircuitBootKey 0 2 2 1 0 :=
      ⟨Fin.elim0, ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩,
        ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩⟩
    let zksk : LWEKeySwitchKey 1 0 4 0 := ⟨fun _ => Fin.elim0⟩
    privFuncKeySwitchResidues 0 0 2 2 ([], []) ([], 5) = ([], []) ∧
      circuitBootstrapResidues 2 0 1 1 1 1 1 0 ([], ([], []), ([], [])) ([], 0) = ([], []) ∧
      circuitBootstrapResidues 2 1 1 1 1 1 0 1 ([], ([[], []], []), ([[], []], [])) ([], 0) =
        ([([0, 0], [0, 0])], [([0, 0], [0, 0])]) ∧
      fullDomainPBSResidues 2 2 1 1 1 1 1 0 0 0 ([], ([[], []], []), ([[], []], [])) [[], []]
          [0, 1, 0, 1] ([], 1) =
        lweCtResidues (fullDomainPBS (n := 0) (d := 2) (q := 2) (ℓ_br := 1) (ℓ_ks := 0) (ℓ_pf := 0)
          1 1 1 1 0 cbk2 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
          (fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0) ⟨Fin.elim0, 1⟩) ∧
      fullDomainPBSResidues 2 1 1 1 1 1 1 0 0 1 ([], ([[], []], []), ([[], []], [])) [[], []]
          [0, 0, 0, 0] ([], 0) = ([], 0) ∧
      privFuncKeySwitchResidues 1 0 1 0 ([], []) ([], 0) = ([0], [0]) ∧
      privFuncKeySwitchResidues 1 0 0 1 ([], [([0], [0])]) ([], 0) = ([0], [0]) ∧
      circuitBootstrapResidues 1 4 0 0 0 0 0 1 (circuitBootKeyResidues (zcbk 4 0)) ([], 0) =
        rgswResidues (circuitBootstrap 0 0 0 1 (zcbk 4 0) ⟨Fin.elim0, 0⟩) ∧
      circuitBootstrapResidues 1 4 0 0 0 0 1 1 (circuitBootKeyResidues (zcbk 4 1)) ([], 0) =
        rgswResidues (circuitBootstrap 0 0 0 1 (zcbk 4 1) ⟨Fin.elim0, 0⟩) ∧
      fullDomainPBSResidues 1 4 0 0 1 0 0 0 1 1 (circuitBootKeyResidues (zcbk 4 1))
          (lweKSKResidues zksk) (lutResidues (d := 1) (q := 4) (fun _ => 0)) ([], 0) =
        lweCtResidues (fullDomainPBS 0 0 1 0 1 (zcbk 4 1) zksk (fun _ => 0) ⟨Fin.elim0, 0⟩) := by
  intro zcbk cbk2 zksk
  let cbk1 : CircuitBootKey 0 2 1 1 0 :=
    ⟨Fin.elim0, ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩, ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩⟩
  have hcb1 : circuitBootstrapResidues 2 1 1 1 1 1 0 1
      ([], ([[], []], []), ([[], []], [])) ([], 0) =
      ([([0, 0], [0, 0])], [([0, 0], [0, 0])]) := by
    have h := circuitBootstrapResidues_eq (n := 0) (d := 2) (q := 1) 1 1 1 1
      (fun _ _ _ => ⟨0, by decide⟩) cbk1 ⟨Fin.elim0, 0⟩
    simp only [circuitBootKeyResidues, bkResidues, privFuncKSKResidues, kskResidues,
      lweCtResidues, polyResidues, List.ofFn_zero, cbk1, rgswResidues, ctResidues,
      Subsingleton.elim _ (0 : ZMod 1)] at h ⊢
    exact h
  have hfd1 : fullDomainPBSResidues 2 1 1 1 1 1 1 0 0 1
      ([], ([[], []], []), ([[], []], [])) [[], []] [0, 0, 0, 0] ([], 0) = ([], 0) := by
    let ksk1 : LWEKeySwitchKey 2 0 1 0 := ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
    have h := fullDomainPBSResidues_eq (n := 0) (d := 2) (q := 1) 1 1 1 1 1
      (fun _ _ _ _ => ⟨0, by decide⟩) cbk1 ksk1 (fun _ => 0) ⟨Fin.elim0, 0⟩
    simp only [circuitBootKeyResidues, bkResidues, privFuncKSKResidues, kskResidues,
      lweKSKResidues, lweCtResidues, polyResidues, List.ofFn_zero, cbk1, ksk1,
      show lutResidues (d := 2) (q := 1) (fun _ => 0) = [0, 0, 0, 0] by decide,
      Subsingleton.elim _ (0 : ZMod 1)] at h ⊢
    exact h
  have hfd2 : fullDomainPBSResidues 2 2 1 1 1 1 1 0 0 0 ([], ([[], []], []), ([[], []], []))
      [[], []] [0, 1, 0, 1] ([], 1) =
      lweCtResidues (fullDomainPBS (n := 0) (d := 2) (q := 2) (ℓ_br := 1) (ℓ_ks := 0) (ℓ_pf := 0)
        1 1 1 1 0 cbk2 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
        (fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0) ⟨Fin.elim0, 1⟩) := by
    have h := fullDomainPBSResidues_eq (n := 0) (d := 2) (q := 2) (ℓ_ks := 0) 1 1 1 1 0
      (fun h => absurd rfl h) cbk2 ⟨fun _ _ => ⟨Fin.elim0, 0⟩⟩
      (fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0) ⟨Fin.elim0, 1⟩
    simp only [circuitBootKeyResidues, bkResidues, privFuncKSKResidues, kskResidues,
      lweKSKResidues, lweCtResidues, polyResidues, List.ofFn_succ, List.ofFn_zero, cbk2,
      show lutResidues (d := 2) (q := 2) (fun i => if i.val = 1 ∨ i.val = 3 then 1 else 0) =
        [0, 1, 0, 1] by decide] at h ⊢
    simpa only [show ((1 : ZMod 2).val) = 1 by decide] using h
  refine ⟨by decide, by decide, hcb1, hfd2, hfd1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [privFuncKSKResidues, kskResidues, lweCtResidues, polyResidues, ctResidues,
      privFuncKeySwitch] using privFuncKeySwitchResidues_eq (n := 0) (d := 1) (q := 0) (ℓ := 0) 1
        (fun _ h => absurd rfl h) ⟨fun _ => ⟨Fin.elim0⟩, ⟨Fin.elim0⟩⟩ ⟨Fin.elim0, 0⟩
  · simpa [privFuncKSKResidues, kskResidues, lweCtResidues, polyResidues, ctResidues,
      privFuncKeySwitch, Radix.digit] using privFuncKeySwitchResidues_eq (n := 0) (d := 1)
        (q := 0) (ℓ := 1) 0 (fun _ _ h => absurd rfl h)
        ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩ ⟨Fin.elim0, 0⟩
  · exact circuitBootstrapResidues_eq 0 0 0 1 (fun _ h => absurd rfl h) (zcbk 4 0) ⟨Fin.elim0, 0⟩
  · exact circuitBootstrapResidues_eq 0 0 0 1 (fun _ _ h => absurd rfl h) (zcbk 4 1) ⟨Fin.elim0, 0⟩
  · exact fullDomainPBSResidues_eq 0 0 1 0 1 (fun _ h => absurd rfl h) (zcbk 4 1) zksk
      (fun _ => 0) ⟨Fin.elim0, 0⟩

end Cslib.Crypto.RLWE.TFHE
