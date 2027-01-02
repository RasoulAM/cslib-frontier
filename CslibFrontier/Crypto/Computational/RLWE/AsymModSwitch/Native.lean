/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for RLWE Ciphertext Modulus Switching

Full-input native residue-list realization, exact algebraic agreement theorem, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificate for scheme-generic coefficientwise RLWE
ciphertext modulus switching (`RLWE.ciphertextModSwitch`) over `Negacyclic (ZMod q) d`, reusing
`ZMod.modulusSwitchResidue`, `Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq`, and
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`:

1. **Modulus switching** (`ctModSwitchResidues`): applies `ZMod.modulusSwitchResidue q q'`
   coefficientwise to both mask and body residue lists without taking a degree parameter `d`.
2. **Exact agreement and polynomial-time certificate** (`ctModSwitchResidues_eq`,
   `computableInPolyTime_ctModSwitchResidues`): unconditional agreement for all `d, q, q' : ℕ`
   (including `d = 0`, `q = 0`, and `q' = 0`) and uniform binary-encoding polynomial-time
   realization, plus closed nonzero and boundary witnesses.

## Scope

This module supplies native word-level arithmetic and a uniform efficiency certificate for
`RLWE.ciphertextModSwitch` from `CslibFrontier/Crypto/Computational/RLWE/AsymModSwitch.lean`,
shared across RLWE schemes. It makes no security claim, hardness assumption, or noise-bound claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ctModSwitchResidues`: native coefficientwise RLWE ciphertext modulus switch
  via `ZMod.modulusSwitchResidue` (independent of degree `d`).

## Main results

* `Cslib.Crypto.RLWE.ctModSwitchResidues_eq`: exact algebraic agreement with
  `RLWE.ciphertextModSwitch` for all `d, q, q' : ℕ` (including `d = 0`, `q = 0`, and `q' = 0`).
* `Cslib.Crypto.RLWE.ctModSwitchResidues_zero_collapse`: collapse of `ctModSwitchResidues` to
  `(List.replicate d 0, List.replicate d 0)` on length-`d` inputs when `q = 0 ∨ q' ≤ 1`.
* `Cslib.Crypto.RLWE.computableInPolyTime_ctModSwitchResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificate with binary `q`, `q'`, and ciphertext residues.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  pp. 1–36, 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Native RLWE Ciphertext Modulus Switching -/

/-- Native coefficientwise RLWE ciphertext modulus switch realizing `RLWE.ciphertextModSwitch`
via `ZMod.modulusSwitchResidue` (independent of degree `d`). -/
@[expose] def ctModSwitchResidues (q q' : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (ct.1.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ),
    ct.2.map fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ))

/-- `ctModSwitchResidues` computes `ctResidues (ciphertextModSwitch q' ct)` for all `d, q, q' : ℕ`
(including `d = 0`, `q = 0`, and `q' = 0`). -/
theorem ctModSwitchResidues_eq {d q q' : ℕ} (ct : Ciphertext d q) :
    ctModSwitchResidues q q' (ctResidues ct) = ctResidues (ciphertextModSwitch q' ct) := by
  have hmap (p : Negacyclic (ZMod q) d) :
      (polyResidues p.coeffs).map (fun (r : ℕ) => ZMod.modulusSwitchResidue q q' (r : ℤ)) =
        polyResidues (polyModSwitch q' p).coeffs := by
    rw [polyResidues, polyResidues, List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i => by
      simpa only [Function.comp_apply, polyModSwitch_coeffs] using
        Cslib.ForMathlib.ZMod.modulusSwitchResidue_val_eq q q' (p.coeffs i)
  exact Prod.ext (hmap ct.mask) (hmap ct.body)

/-- `ctModSwitchResidues q q' p` collapses to `(List.replicate d 0, List.replicate d 0)` on
length-`d` residue pairs whenever `q = 0 ∨ q' ≤ 1`. -/
theorem ctModSwitchResidues_zero_collapse {d q q' : ℕ} (p : List ℕ × List ℕ)
    (hp1 : p.1.length = d) (hp2 : p.2.length = d) (hdeg : q = 0 ∨ q' ≤ 1) :
    ctModSwitchResidues q q' p = (List.replicate d 0, List.replicate d 0) := by
  have hval (x : ℤ) : ZMod.modulusSwitchResidue q q' x = 0 := by
    rcases hdeg with rfl | hq'
    · simp [ZMod.modulusSwitchResidue]
    · interval_cases q'
      · have hd : (q : ℤ) / (2 * (q : ℤ)) = 0 :=
          if hq : q = 0 then by simp [hq] else Int.ediv_eq_zero_of_lt (by omega) (by omega)
        simp [ZMod.modulusSwitchResidue, hd]
      · simp [ZMod.modulusSwitchResidue]
  exact Prod.ext
    (by simp [ctModSwitchResidues, List.map_congr_left (g := fun _ => 0) fun _ _ => hval _, hp1])
    (by simp [ctModSwitchResidues, List.map_congr_left (g := fun _ => 0) fun _ _ => hval _, hp2])

/-! ### 2. Uniform `@[fun_prop]` Polynomial-Time Certificate -/

/-- `ctModSwitchResidues` is computable in uniform polynomial time with binary `q`, `q'`, and
ciphertext residues (no degree parameter needed). -/
@[fun_prop]
theorem computableInPolyTime_ctModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {q q' : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ctModSwitchResidues (q x) (q' x) (ct x))
      enc encCtResidues := by
  have _ := ComputableInPolyTime.modulusSwitchResidue
  realize_ppt [ctModSwitchResidues]

/-! ### 3. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: nonzero `d = 2, q = 257, q' = 65` ciphertext switching agreeing with `ciphertextModSwitch`.
private example :
    let ct : Ciphertext 2 257 := ⟨Negacyclic.ofCoeffs ![3, 4], Negacyclic.ofCoeffs ![51, 102]⟩
    ctModSwitchResidues 257 65 (ctResidues ct) = ctResidues (ciphertextModSwitch 65 ct) ∧
      ctModSwitchResidues 257 65 ([3, 4], [51, 102]) = ([1, 1], [13, 26]) := by
  intro ct
  exact ⟨ctModSwitchResidues_eq ct, by decide⟩

-- W2: closed boundary evaluations (`d = 0`, `q = 0`, `q' = 0`).
private example :
    ctModSwitchResidues 257 65 ([], []) = ([], []) ∧
      ctModSwitchResidues 0 65 ([3, 4], [5, 6]) = ([0, 0], [0, 0]) ∧
      ctModSwitchResidues 257 0 ([3, 4], [5, 6]) = ([0, 0], [0, 0]) := by
  decide

end Cslib.Crypto.RLWE
