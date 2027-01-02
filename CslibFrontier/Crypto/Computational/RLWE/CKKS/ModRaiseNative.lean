/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for CKKS Modulus Raising and `CoeffToSlot` / `SlotToCoeff`

Full-input native residue-list realizations, exact algebraic agreement theorems, and uniform
`@[fun_prop]` `ComputableInPolyTime` certificates for the deterministic ciphertext-level stages of
CKKS bootstrapping in `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean`, reusing
`CslibFrontier/Crypto/Computational/SIS/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`:

1. **Modulus raising** (`modRaiseResidues`): lifts both ciphertext components via
   `padResidues d q₀` and `valMinAbsResidue q₀`, then reduces modulo `Q` with `(· % (Q : ℤ)).toNat`.
   `modRaiseResidues_eq` requires `d ≠ 0 → 2 < Q → q₀ ≠ 0` and `d ≠ 0 → 2 < q₀ → Q ≠ 0` (holding
   unconditionally at `d = 0`, at `q₀ = 0` with `Q ∈ {0, 1, 2}`, and at `Q = 0` with
   `q₀ ∈ {0, 1, 2}`).
2. **Slotwise complex conjugation** (`conjugateResidues`): delegates directly to
   `RLWE.automorphKeySwitchResidues d q b ℓ (2 * d - 1)`. `conjugateResidues_eq` requires `d ≠ 0`
   (matching `CKKS.conjugate`) and `q ≠ 0` (matching `automorphKeySwitchResidues_eq`).
3. **Homomorphic `CoeffToSlot` (one half)** (`coeffToSlotHalfResidues`): short-circuits to
   `(List.replicate d 0, List.replicate d 0)` when `d ≤ 1`, and otherwise applies
   `ckksDiagLinearResidues` and adds its `conjugateResidues` via `ctAddResidues`.
   `coeffToSlotHalfResidues_eq` requires `m ≠ 0 → q ≠ 0` (holding unconditionally at `m = 0`,
   including `q = 0`).
4. **Homomorphic `SlotToCoeff`** (`slotToCoeffResidues`): sums two `ckksDiagLinearResidues`
   evaluations via `ctAddResidues`. `slotToCoeffResidues_eq` requires `m ≠ 0 → q ≠ 0` (holding
   unconditionally at `m = 0`, including `q = 0`).
5. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli `q₀, Q, q`, gadget parameters `b, ℓ`, keys, diagonals, and
   residues in binary `encNat` / `encIntBin` (only polynomial degree `d` uses unary `encUnary`),
   plus closed non-degenerate and boundary `private example` witnesses.

## Scope

This module supplies native word-level arithmetic and uniform efficiency certificates for
`CKKS.modRaise`, `CKKS.conjugate`, `CKKS.coeffToSlotHalf`, and `CKKS.slotToCoeff`. Polynomial
`EvalMod`, post-transform rescaling, baby-step giant-step hoisting, sampling, noise bounds, and
security claims remain out of scope for this module.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.modRaiseResidues`: native residue-list realization of `CKKS.modRaise`.
* `Cslib.Crypto.RLWE.CKKS.conjugateResidues`: native residue-list realization of `CKKS.conjugate`.
* `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfResidues`: native residue-list realization of
  `CKKS.coeffToSlotHalf`.
* `Cslib.Crypto.RLWE.CKKS.slotToCoeffResidues`: native residue-list realization of
  `CKKS.slotToCoeff`.

## Main results

* `Cslib.Crypto.RLWE.CKKS.modRaiseResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.modRaiseResidues_q1`,
  `Cslib.Crypto.RLWE.CKKS.conjugateResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.coeffToSlotHalfResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeffResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeff_one_eq`,
  `Cslib.Crypto.RLWE.CKKS.slotToCoeff_zero_of_le_one`: exact algebraic agreement theorems on
  canonical residue projections and degenerate-regime collapse lemmas.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_modRaiseResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_conjugateResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_coeffToSlotHalfResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_slotToCoeffResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates (only `d` is unary `encUnary`).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360–384, Springer International Publishing, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in
  Computer Science, vol. 10624, pp. 409–437, Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Bootstrapping Linear-Stage Operations -/

/-- Native residue-list realization of `CKKS.modRaise`: pads both ciphertext components to length
`d` modulo `q₀`, centers each residue with `valMinAbsResidue q₀`, and reduces modulo `Q`. -/
@[expose] def modRaiseResidues (d q₀ Q : ℕ) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let lift (l : List ℕ) :=
    (padResidues d q₀ l).map fun r => (valMinAbsResidue q₀ r % (Q : ℤ)).toNat
  (lift ct.1, lift ct.2)

/-- Native residue-list realization of `CKKS.conjugate` (`τ_{2d - 1}`), delegating directly to
`RLWE.automorphKeySwitchResidues`. -/
@[expose] def conjugateResidues (d q b ℓ : ℕ) (ck : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  automorphKeySwitchResidues d q b ℓ (2 * d - 1) ck ct

/-- Native residue-list realization of `CKKS.coeffToSlotHalf`: returns
`(List.replicate d 0, List.replicate d 0)` when `d ≤ 1`, and otherwise applies
`ckksDiagLinearResidues` and adds its `conjugateResidues` modulo `q`. -/
@[expose] def coeffToSlotHalfResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagPts : List (List ℤ)) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if d ≤ 1 then (List.replicate d 0, List.replicate d 0)
  else
    let u := ckksDiagLinearResidues d q b ℓ rotPows diagPts ct
    ctAddResidues q u (conjugateResidues d q b ℓ ck u)

/-- Native residue-list realization of `CKKS.slotToCoeff`: sums the `ckksDiagLinearResidues`
evaluations for `diagLo` on `ctLo` and `diagHi` on `ctHi` modulo `q`. -/
@[expose] def slotToCoeffResidues (d q b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (diagLo diagHi : List (List ℤ))
    (ctLo ctHi : List ℕ × List ℕ) : List ℕ × List ℕ :=
  ctAddResidues q
    (ckksDiagLinearResidues d q b ℓ rotPows diagLo ctLo)
    (ckksDiagLinearResidues d q b ℓ rotPows diagHi ctHi)

/-! ### 2. Exact Semantic Equivalences -/

/-- `modRaiseResidues` computes `ctResidues (CKKS.modRaise q₀ Q ct)` for all `d, q₀, Q : ℕ` with
`d ≠ 0 → 2 < Q → q₀ ≠ 0` and `d ≠ 0 → 2 < q₀ → Q ≠ 0` (holding unconditionally at `d = 0`, at
`q₀ = 0` with `Q ∈ {0, 1, 2}`, and at `Q = 0` with `q₀ ∈ {0, 1, 2}`). -/
theorem modRaiseResidues_eq {d q₀ Q : ℕ} (hq₀ : d ≠ 0 → 2 < Q → q₀ ≠ 0)
    (hQ : d ≠ 0 → 2 < q₀ → Q ≠ 0) (ct : Ciphertext d q₀) :
    modRaiseResidues d q₀ Q (ctResidues ct) = ctResidues (modRaise q₀ Q ct) := by
  by_cases hd : d = 0
  · subst hd
    simp [modRaiseResidues, ctResidues, padResidues, polyResidues]
  · have hlift (p : Negacyclic (ZMod q₀) d) :
        (padResidues d q₀ (polyResidues p.coeffs)).map
            (fun r => (valMinAbsResidue q₀ r % (Q : ℤ)).toNat) =
          polyResidues (castPoly (q := Q) (centerLiftPoly p)).coeffs := by
      by_cases hq0 : q₀ = 0
      · subst hq0
        have hQle : Q ≤ 2 := by
          by_contra h
          exact hq₀ hd (by omega) rfl
        refine List.ext_getElem (by simp [padResidues, polyResidues]) fun i hi _ => ?_
        have hid : i < d := by simpa [padResidues] using hi
        simp only [List.getElem_map, padResidues, List.getElem_range, polyResidues,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, hid, ↓reduceDIte, Option.getD_some,
          Nat.mod_zero, valMinAbsResidue, ↓reduceIte, List.getElem_ofFn, castPoly,
          coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
        let z : ℤ := p.coeffs ⟨i, hid⟩
        change ((z.natAbs : ℤ) % (Q : ℤ)).toNat = ((z : ZMod Q).val)
        interval_cases Q
        · rw [Int.natCast_zero, Int.emod_zero, Int.toNat_natCast]
          rfl
        · simp [Subsingleton.elim (α := ZMod 1) _ 0]
        · have : ((z : ZMod 2).val : ℤ) = z % 2 := ZMod.val_intCast z
          omega
      · have : NeZero q₀ := ⟨hq0⟩
        rw [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
          Negacyclic.ofCoeffs_coeffs]
        simp only [polyResidues, List.map_ofFn, Function.comp_def, valMinAbsResidue_val]
        refine congrArg List.ofFn <| funext fun i => ?_
        simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, coeffs_centerLiftPoly]
        by_cases hQ0 : Q = 0
        · subst hQ0
          have hle : q₀ ≤ 2 := by
            by_contra h
            exact hQ hd (by omega) rfl
          have hnn : 0 ≤ (p.coeffs i).valMinAbs := by
            interval_cases q₀
            · exact absurd rfl hq0
            · simp [Subsingleton.elim (p.coeffs i) 0]
            · rw [ZMod.valMinAbs_def_pos]
              have := (p.coeffs i).val_lt
              split_ifs <;> omega
          rw [Int.natCast_zero, Int.emod_zero]
          change (p.coeffs i).valMinAbs.toNat = (p.coeffs i).valMinAbs.natAbs
          omega
        · have : NeZero Q := ⟨hQ0⟩
          rw [← ZMod.val_intCast, Int.toNat_natCast]
    exact Prod.ext (hlift ct.mask) (hlift ct.body)

/-- `modRaiseResidues` collapses to all-zero length-`d` lists at raised modulus `Q = 1` for all
input moduli `q₀` and inputs `l`. -/
theorem modRaiseResidues_q1 (d q₀ : ℕ) (l : List ℕ × List ℕ) :
    modRaiseResidues d q₀ 1 l = (List.replicate d 0, List.replicate d 0) :=
  Prod.ext (by simp [modRaiseResidues, padResidues, Function.comp_def])
    (by simp [modRaiseResidues, padResidues, Function.comp_def])

/-- `conjugateResidues` computes `ctResidues (CKKS.conjugate hd b ℓ ck ct)` for all `d, q, b, ℓ`
with `d ≠ 0` and `q ≠ 0`. -/
theorem conjugateResidues_eq {d q ℓ : ℕ} (hd : d ≠ 0) (hq : q ≠ 0) (b : ℕ)
    (ck : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    conjugateResidues d q b ℓ (kskResidues ck) (ctResidues ct) =
      ctResidues (conjugate hd b ℓ ck ct) := by
  have : NeZero q := ⟨hq⟩
  exact automorphKeySwitchResidues_eq b (2 * d - 1) (odd_two_mul_sub_one hd) ck ct

private theorem diagLinear_zero_eq {q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) q ℓ)
    (dpt : Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0)) (ct : Ciphertext (2 ^ 0) q) :
    diagLinear b rotPow dpt ct = 0 := by
  have hm0 := sparseDiagLinear_mask b Finset.univ rotPow dpt ct
  have hb0 := sparseDiagLinear_body b Finset.univ rotPow dpt ct
  cases h : diagLinear b rotPow dpt ct with
  | mk mask body =>
    have hmask : mask = 0 := by
      have : (sparseDiagLinear b Finset.univ rotPow dpt ct).mask = mask := by
        rw [← diagLinear, h]
      simpa using this.symm.trans hm0
    have hbody : body = 0 := by
      have : (sparseDiagLinear b Finset.univ rotPow dpt ct).body = body := by
        rw [← diagLinear, h]
      simpa using this.symm.trans hb0
    rw [hmask, hbody]
    rfl

/-- `coeffToSlotHalfResidues` computes `ctResidues (CKKS.coeffToSlotHalf b rotPow ck diagPt ct)`
for all `m, q, b, ℓ` with `m ≠ 0 → q ≠ 0` (holding unconditionally at `m = 0`, including
`q = 0`). -/
theorem coeffToSlotHalfResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → q ≠ 0) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (ck : KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) :
    coeffToSlotHalfResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotPow)
        (kskResidues ck)
        (List.ofFn fun j => List.ofFn (diagPt j).coeffs) (ctResidues ct) =
      ctResidues (coeffToSlotHalf b rotPow ck diagPt ct) := by
  by_cases hm : m = 0
  · subst hm
    rw [coeffToSlotHalfResidues, ite_eq_left (by decide), coeffToSlotHalf]
    dsimp only
    rw [diagLinear_zero_eq]
    simp [conjugate, automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut,
      ctResidues, polyResidues]
  · have : NeZero q := ⟨hq hm⟩
    have hd2 : ¬ 2 ^ m ≤ 1 := by
      have := Nat.one_lt_two_pow_iff.mpr hm
      omega
    rw [coeffToSlotHalfResidues, ite_eq_right hd2, coeffToSlotHalf]
    dsimp only
    rw [ckksDiagLinearResidues_eq hq b rotPow diagPt ct,
      conjugateResidues_eq (pow_ne_zero m two_ne_zero) (hq hm) b ck,
      ctAddResidues_eq]

/-- `slotToCoeffResidues` computes `ctResidues (CKKS.slotToCoeff b rotPow diagLo diagHi ctLo ctHi)`
for all `m, q, b, ℓ` with `m ≠ 0 → q ≠ 0` (holding unconditionally at `m = 0`, including
`q = 0`). -/
theorem slotToCoeffResidues_eq {m q ℓ : ℕ} (hq : m ≠ 0 → q ≠ 0) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    slotToCoeffResidues (2 ^ m) q b ℓ
        (kskFamilyResidues rotPow)
        (List.ofFn fun j => List.ofFn (diagLo j).coeffs)
        (List.ofFn fun j => List.ofFn (diagHi j).coeffs)
        (ctResidues ctLo) (ctResidues ctHi) =
      ctResidues (slotToCoeff b rotPow diagLo diagHi ctLo ctHi) := by
  by_cases hm : m = 0
  · subst hm
    have hdiag (dpt : Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0)) (ct : Ciphertext (2 ^ 0) q) :
        ckksDiagLinearResidues (2 ^ 0) q b ℓ
          (kskFamilyResidues rotPow)
          (List.ofFn fun j => List.ofFn (dpt j).coeffs) (ctResidues ct) = ([0], [0]) := by
      simp [ckksDiagLinearResidues, ckksSparseDiagLinearResidues]
    rw [slotToCoeffResidues, hdiag, hdiag, slotToCoeff, diagLinear_zero_eq, diagLinear_zero_eq]
    simp [ctAddResidues, addResidues, ctResidues, polyResidues]
  · have : NeZero q := ⟨hq hm⟩
    rw [slotToCoeffResidues, slotToCoeff,
      ckksDiagLinearResidues_eq hq b rotPow diagLo ctLo,
      ckksDiagLinearResidues_eq hq b rotPow diagHi ctHi,
      ctAddResidues_eq]

/-- `slotToCoeffResidues` collapses to `([0], [0])` at ring degree `d = 1`. -/
theorem slotToCoeff_one_eq (q b ℓ : ℕ) (rot : List (List (List ℕ × List ℕ)))
    (dLo dHi : List (List ℤ)) (cLo cHi : List ℕ × List ℕ) :
    slotToCoeffResidues 1 q b ℓ rot dLo dHi cLo cHi = ([0], [0]) := by
  simp [slotToCoeffResidues, ckksDiagLinearResidues, ckksSparseDiagLinearResidues, ctAddResidues,
    addResidues]

private theorem diagLinear_zero_of_le_one (d q b ℓ : ℕ) (hq : q ≤ 1)
    (rot : List (List (List ℕ × List ℕ))) (diag : List (List ℤ))
    (ct : List ℕ × List ℕ) (hc : q = 0 → ∀ x ∈ ct.2, x = 0) :
    ckksDiagLinearResidues d q b ℓ rot diag ct = (List.replicate d 0, List.replicate d 0) := by
  have hrep {i : ℕ} : (List.replicate d 0).getD i 0 = 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  let term (k : ℕ) := ctMulConstResidues d q
    ((List.range d).map fun j => (((diag.getD k []).getD j 0) % (q : ℤ)).toNat)
    (automorphKeySwitchResidues d q b ℓ (powMod (2 * d) 5 k) (rot.getD k []) ct)
  have hterm (k i : ℕ) : (term k).1.getD i 0 = 0 ∧ (term k).2.getD i 0 = 0 := by
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · have hz {x : ℕ} (hx : x ∈ List.replicate d 0) : x = 0 := List.eq_of_mem_replicate hx
      have hpad := padResidues_eq_replicate_zero d 0 _
        (galoisAutomorphResidues_zero d 0 (if d = 0 then 0 else powMod (2 * d) 5 k % (2 * d))
          ct.2 (hc rfl))
      have hks : automorphKeySwitchResidues d 0 b ℓ (powMod (2 * d) 5 k) (rot.getD k [])
          ct = (List.replicate d 0, List.replicate d 0) := by
        dsimp only [automorphKeySwitchResidues, keySwitchResidues]
        exact keySwitchWithResidues_zero_q0 d _ _ _ hpad
      have hm {c} := (congrArg (·.getD i 0) (negacyclicMulResidues_zero_of_or d 0 c
        (List.replicate d 0) (Or.inr fun _ h => hz h))).trans hrep
      exact (congrArg (fun p => p.1.getD i 0 = 0 ∧ p.2.getD i 0 = 0)
        (congrArg (ctMulConstResidues d 0 _) hks)).mpr ⟨hm, hm⟩
    · by_cases h : i < d <;> simp [term, ctMulConstResidues, negacyclicMulResidues, h]
  have hcomp (sel : List ℕ × List ℕ → List ℕ) (hs : ∀ k i, (sel (term k)).getD i 0 = 0) :
      (List.range d).map (fun i =>
        (((List.range (d / 2)).map term).map fun t => (sel t).getD i 0).sum % q) =
      List.replicate d 0 := List.eq_replicate_iff.mpr ⟨by simp, fun _ hx =>
    (List.mem_map.mp hx).elim fun i ⟨_, he⟩ => he ▸ Nat.zero_mod q ▸ congrArg (· % q)
      (List.sum_eq_zero fun _ hy => (List.mem_map.mp hy).elim fun _ ⟨ht, he'⟩ =>
        (List.mem_map.mp ht).elim fun k ⟨_, ht'⟩ => he' ▸ ht' ▸ hs k i)⟩
  exact Prod.ext (hcomp Prod.fst (hterm · · |>.1)) (hcomp Prod.snd (hterm · · |>.2))

/-- At `q ≤ 1`, `slotToCoeffResidues` collapses to `(List.replicate d 0, List.replicate d 0)` on
any input pair whose body polynomials contain only zeros when `q = 0` (unconditional at `q = 1`). -/
theorem slotToCoeff_zero_of_le_one (d q b ℓ : ℕ) (hq : q ≤ 1)
    (rot : List (List (List ℕ × List ℕ))) (dLo dHi : List (List ℤ))
    (ctLo ctHi : List ℕ × List ℕ)
    (hLo : q = 0 → ∀ x ∈ ctLo.2, x = 0) (hHi : q = 0 → ∀ x ∈ ctHi.2, x = 0) :
    slotToCoeffResidues d q b ℓ rot dLo dHi ctLo ctHi =
      (List.replicate d 0, List.replicate d 0) := by
  simp only [slotToCoeffResidues, diagLinear_zero_of_le_one d q b ℓ hq _ _ _ hLo,
    diagLinear_zero_of_le_one d q b ℓ hq _ _ _ hHi, ctAddResidues, addResidues]
  exact Prod.ext (by simp [List.zip_replicate]) (by simp [List.zip_replicate])

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `modRaiseResidues` is computable in uniform polynomial time with unary `d` and binary `q₀`,
`Q`, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_modRaiseResidues {α : Type} {enc : α ↪ List Bool}
    {d q₀ Q : α → ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => modRaiseResidues (d x) (q₀ x) (Q x) (ct x))
      enc encCtResidues := by
  have hstep : ComputableInPolyTime
      (fun p : α × ℕ => (valMinAbsResidue (q₀ p.1) p.2 % (Q p.1 : ℤ)).toNat)
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.intBin_emodNat'
      (ComputableInPolyTime.valMinAbsResidue (by polytime) (by polytime)) (by polytime)
  have hlift {l : α → List ℕ} (hl : ComputableInPolyTime l enc (encList encNat)) :
      ComputableInPolyTime
        (fun x => (padResidues (d x) (q₀ x) (l x)).map fun r =>
          (valMinAbsResidue (q₀ x) r % (Q x : ℤ)).toNat)
        enc (encList encNat) :=
    ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id'
      (ComputableInPolyTime.padResidues hd hq₀ hl)
  exact (hlift (by polytime)).prod (hlift (by polytime))

/-- `conjugateResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, conjugation key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_conjugateResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {ck : α → List (List ℕ × List ℕ)} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => conjugateResidues (d x) (q x) (b x) (ℓ x) (ck x) (ct x))
      enc encCtResidues := by
  have h2d1 : ComputableInPolyTime (fun x => 2 * d x - 1) enc encNat := by realize_ppt
  exact computableInPolyTime_automorphKeySwitchResidues hd hq hb hℓ h2d1 hck hct

/-- `coeffToSlotHalfResidues` is computable in uniform polynomial time with unary `d` and binary
`q`, `b`, `ℓ`, rotation keys, conjugation key, signed diagonal polynomials, and ciphertext
residues. -/
@[fun_prop]
theorem computableInPolyTime_coeffToSlotHalfResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {ck : α → List (List ℕ × List ℕ)} {diagPts : α → List (List ℤ)}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hck : ComputableInPolyTime ck enc encKeySwitchKeyResidues)
    (hdiag : ComputableInPolyTime diagPts enc (encList (encList encIntBin)))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => coeffToSlotHalfResidues (d x) (q x) (b x) (ℓ x) (rotPows x) (ck x)
        (diagPts x) (ct x))
      enc encCtResidues := by
  have hcond : ComputableInPolyTime (fun x => decide (d x ≤ 1)) enc encBool := by realize_ppt
  have hzero : ComputableInPolyTime
      (fun x => (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues := by
    realize_ppt
  have hu := computableInPolyTime_ckksDiagLinearResidues hd hq hb hℓ hrot hdiag hct
  have hbody := computableInPolyTime_ctAddResidues hq hu
    (computableInPolyTime_conjugateResidues hd hq hb hℓ hck hu)
  have hdef :
      (fun x => coeffToSlotHalfResidues (d x) (q x) (b x) (ℓ x) (rotPows x) (ck x)
        (diagPts x) (ct x)) =
      fun x =>
        if decide (d x ≤ 1) then (List.replicate (d x) 0, List.replicate (d x) 0)
        else
          let u := ckksDiagLinearResidues (d x) (q x) (b x) (ℓ x) (rotPows x) (diagPts x) (ct x)
          ctAddResidues (q x) u (conjugateResidues (d x) (q x) (b x) (ℓ x) (ck x) u) := by
    funext x
    by_cases hx : d x ≤ 1 <;> simp [coeffToSlotHalfResidues, hx]
  rw [hdef]
  exact ComputableInPolyTime.ite hcond hzero hbody

/-- `slotToCoeffResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, rotation keys, signed diagonal polynomials, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_slotToCoeffResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotPows : α → List (List (List ℕ × List ℕ))}
    {diagLo diagHi : α → List (List ℤ)} {ctLo ctHi : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrot : ComputableInPolyTime rotPows enc (encList encKeySwitchKeyResidues))
    (hdiagLo : ComputableInPolyTime diagLo enc (encList (encList encIntBin)))
    (hdiagHi : ComputableInPolyTime diagHi enc (encList (encList encIntBin)))
    (hctLo : ComputableInPolyTime ctLo enc encCtResidues)
    (hctHi : ComputableInPolyTime ctHi enc encCtResidues) :
    ComputableInPolyTime
      (fun x => slotToCoeffResidues (d x) (q x) (b x) (ℓ x) (rotPows x)
        (diagLo x) (diagHi x) (ctLo x) (ctHi x))
      enc encCtResidues :=
  computableInPolyTime_ctAddResidues hq
    (computableInPolyTime_ckksDiagLinearResidues hd hq hb hℓ hrot hdiagLo hctLo)
    (computableInPolyTime_ckksDiagLinearResidues hd hq hb hℓ hrot hdiagHi hctHi)

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

-- Non-degenerate `m = 2` (`d = 4`), `q₀ = 17`, `Q = 97`, `b = 3`, `ℓ = 2` witness exercising all
-- four operations (including negative centered lifts such as `15 mod 17 → 95 mod 97` and nonzero
-- keys, diagonals, and ciphertexts), proving all four agreement theorems and pinning outputs.
private example :
    let ct0 : Ciphertext 4 17 :=
      ⟨Negacyclic.ofCoeffs ![15, 2, 16, 0], Negacyclic.ofCoeffs ![1, 14, 8, 9]⟩
    let ct1 : Ciphertext (2 ^ 2) 97 :=
      ⟨Negacyclic.ofCoeffs ![11, 25, 3, 19], Negacyclic.ofCoeffs ![7, 13, 30, 5]⟩
    let ct2 : Ciphertext (2 ^ 2) 97 :=
      ⟨Negacyclic.ofCoeffs ![4, 18, 9, 27], Negacyclic.ofCoeffs ![12, 2, 15, 21]⟩
    let ck : KeySwitchKey (2 ^ 2) 97 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![2, 5, 1, 3], Negacyclic.ofCoeffs ![6, 4, 2, 1]⟩,
         ⟨Negacyclic.ofCoeffs ![3, 1, 4, 2], Negacyclic.ofCoeffs ![5, 7, 3, 2]⟩]⟩
    let rot0 : KeySwitchKey (2 ^ 2) 97 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 3, 2, 4], Negacyclic.ofCoeffs ![4, 2, 5, 1]⟩,
         ⟨Negacyclic.ofCoeffs ![2, 1, 3, 1], Negacyclic.ofCoeffs ![3, 4, 1, 2]⟩]⟩
    let rot1 : KeySwitchKey (2 ^ 2) 97 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![3, 2, 1, 2], Negacyclic.ofCoeffs ![1, 5, 2, 3]⟩,
         ⟨Negacyclic.ofCoeffs ![4, 1, 2, 1], Negacyclic.ofCoeffs ![2, 3, 4, 1]⟩]⟩
    let rotPow : Fin (2 ^ 2 / 2) → KeySwitchKey (2 ^ 2) 97 2 := ![rot0, rot1]
    let diagLo : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![2, -1, 3, 0], Negacyclic.ofCoeffs ![1, 2, -1, 1]]
    let diagHi : Fin (2 ^ 2 / 2) → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![-1, 2, 0, 1], Negacyclic.ofCoeffs ![3, -2, 1, 2]]
    let ckr := kskResidues ck
    let rotr := kskFamilyResidues rotPow
    let diagLor := List.ofFn fun j => List.ofFn (diagLo j).coeffs
    let diagHir := List.ofFn fun j => List.ofFn (diagHi j).coeffs
    let c0 := ctResidues ct0
    let c1 := ctResidues ct1
    let c2 := ctResidues ct2
    modRaiseResidues 4 17 97 c0 = ctResidues (modRaise 17 97 ct0) ∧
      modRaiseResidues 4 17 97 c0 = ([95, 2, 96, 0], [1, 94, 8, 89]) ∧
      conjugateResidues 4 97 3 2 ckr c1 = ctResidues (conjugate (by decide) 3 2 ck ct1) ∧
      conjugateResidues 4 97 3 2 ckr c1 = ([30, 94, 40, 40], [20, 47, 75, 14]) ∧
      coeffToSlotHalfResidues 4 97 3 2 rotr ckr diagLor c1 =
        ctResidues (coeffToSlotHalf 3 rotPow ck diagLo ct1) ∧
      coeffToSlotHalfResidues 4 97 3 2 rotr ckr diagLor c1 =
        ([41, 67, 38, 43], [43, 76, 20, 62]) ∧
      slotToCoeffResidues 4 97 3 2 rotr diagLor diagHir c1 c2 =
        ctResidues (slotToCoeff 3 rotPow diagLo diagHi ct1 ct2) ∧
      slotToCoeffResidues 4 97 3 2 rotr diagLor diagHir c1 c2 =
        ([79, 0, 32, 79], [46, 75, 7, 17]) := by
  intro ct0 ct1 ct2 ck rot0 rot1 rotPow diagLo diagHi ckr rotr diagLor diagHir c0 c1 c2
  have hgal (k : ℕ) (hk : Odd k) (p : Negacyclic (ZMod 97) 4) :
      galoisAutomorphResidues 4 97 k (polyResidues p.coeffs) =
        List.ofFn fun i : Fin 4 =>
          (∑ j : Fin 4,
            if (j.val * k) % 4 = i.val then
              ((-1 : ZMod 97) ^ (j.val * k / 4)) * p.coeffs j
            else 0).val := by
    rw [galoisAutomorphResidues_polyResidues k hk p, polyResidues]
    exact congrArg List.ofFn <| funext fun i =>
      congrArg ZMod.val (coeffs_galoisAutomorph_eq_sum k hk p i)
  have hrange2 : List.range (4 / 2) = [0, 1] := by decide
  refine ⟨modRaiseResidues_eq (fun _ => by decide) (fun _ _ => by decide) ct0,
    by decide +kernel,
    conjugateResidues_eq (by decide) (by decide) 3 ck ct1,
    ?_,
    coeffToSlotHalfResidues_eq (fun _ => by decide) 3 rotPow ck diagLo ct1,
    ?_,
    slotToCoeffResidues_eq (fun _ => by decide) 3 rotPow diagLo diagHi ct1 ct2,
    ?_⟩
  · simp only [conjugateResidues, automorphKeySwitchResidues, c1, ctResidues,
      show (if (4 : ℕ) = 0 then 0 else (2 * 4 - 1) % (2 * 4)) = 7 by decide,
      hgal 7 (by decide)]
    decide +kernel
  · have hu : ckksDiagLinearResidues 4 97 3 2 rotr diagLor c1 =
        ([83, 91, 79, 2], [12, 89, 81, 45]) := by
      simp only [ckksDiagLinearResidues, ckksSparseDiagLinearResidues, hrange2,
        List.map_cons, List.map_nil, automorphKeySwitchResidues, c1, ctResidues,
        show (if (4 : ℕ) = 0 then 0 else powMod (2 * 4) 5 0 % (2 * 4)) = 1 by decide,
        show (if (4 : ℕ) = 0 then 0 else powMod (2 * 4) 5 1 % (2 * 4)) = 5 by decide,
        hgal 1 (by decide), hgal 5 (by decide)]
      decide +kernel
    rw [coeffToSlotHalfResidues, ite_eq_right (by decide),
      show ckksDiagLinearResidues 4 97 3 2 rotr diagLor c1 = _ from hu]
    simp only [conjugateResidues, automorphKeySwitchResidues,
      show (if (4 : ℕ) = 0 then 0 else (2 * 4 - 1) % (2 * 4)) = 7 by decide]
    rw [show ([83, 91, 79, 2] : List ℕ) =
          polyResidues (Negacyclic.ofCoeffs ![83, 91, 79, 2] : Negacyclic (ZMod 97) 4).coeffs by
            decide,
        show ([12, 89, 81, 45] : List ℕ) =
          polyResidues (Negacyclic.ofCoeffs ![12, 89, 81, 45] : Negacyclic (ZMod 97) 4).coeffs by
            decide,
        hgal 7 (by decide), hgal 7 (by decide)]
    decide +kernel
  · simp only [slotToCoeffResidues, ckksDiagLinearResidues, ckksSparseDiagLinearResidues,
      hrange2, List.map_cons, List.map_nil, automorphKeySwitchResidues, c1, c2, ctResidues,
      show (if (4 : ℕ) = 0 then 0 else powMod (2 * 4) 5 0 % (2 * 4)) = 1 by decide,
      show (if (4 : ℕ) = 0 then 0 else powMod (2 * 4) 5 1 % (2 * 4)) = 5 by decide,
      hgal 1 (by decide), hgal 5 (by decide)]
    decide +kernel

-- Boundary witnesses (`d = 0`, `m = 0` at `q = 0`, `q₀ = 0` with `Q ∈ {0, 1, 2}`,
-- `q₀ ∈ {1, 2}` at `Q = 0`, `q = 1`, `b = 0`, `ℓ = 0`) and `modRaiseResidues` separations backing
-- `hq₀` and `hQ`.
private example :
    let ct1_0 : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![-1], Negacyclic.ofCoeffs ![0]⟩
    let ct1_3 : Ciphertext 1 3 := ⟨Negacyclic.ofCoeffs ![2], Negacyclic.ofCoeffs ![0]⟩
    let ct1_1 : Ciphertext 1 1 := ⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![0]⟩
    let ct1_2 : Ciphertext 1 2 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]⟩
    let rot0 : Fin (2 ^ 0 / 2) → KeySwitchKey (2 ^ 0) 0 0 := fun _ => ⟨Fin.elim0⟩
    let diag0 : Fin (2 ^ 0 / 2) → Negacyclic ℤ (2 ^ 0) := fun _ => 0
    let ck0_0 : KeySwitchKey (2 ^ 0) 0 0 := ⟨Fin.elim0⟩
    let ck1_1 : KeySwitchKey 2 1 0 := ⟨Fin.elim0⟩
    let z2_1 : Ciphertext 2 1 := ⟨0, 0⟩
    modRaiseResidues 0 0 0 ([], []) = ([], []) ∧
      modRaiseResidues 1 0 0 (ctResidues ct1_0) = ctResidues (modRaise 0 0 ct1_0) ∧
      modRaiseResidues 1 0 1 (ctResidues ct1_0) = ctResidues (modRaise 0 1 ct1_0) ∧
      modRaiseResidues 1 0 2 (ctResidues ct1_0) = ctResidues (modRaise 0 2 ct1_0) ∧
      modRaiseResidues 1 1 0 (ctResidues ct1_1) = ctResidues (modRaise 1 0 ct1_1) ∧
      modRaiseResidues 1 2 0 (ctResidues ct1_2) = ctResidues (modRaise 2 0 ct1_2) ∧
      modRaiseResidues 1 0 3 (ctResidues ct1_0) ≠ ctResidues (modRaise 0 3 ct1_0) ∧
      modRaiseResidues 1 3 0 (ctResidues ct1_3) ≠ ctResidues (modRaise 3 0 ct1_3) ∧
      slotToCoeffResidues (2 ^ 0) 0 3 0 [] [] [] (ctResidues ct1_0) (ctResidues ct1_0) =
        ctResidues (slotToCoeff 3 rot0 diag0 diag0 ct1_0 ct1_0) ∧
      coeffToSlotHalfResidues (2 ^ 0) 0 3 0
          (kskFamilyResidues rot0) (kskResidues ck0_0)
          (List.ofFn fun j => List.ofFn (diag0 j).coeffs) (ctResidues ct1_0) =
        ctResidues (coeffToSlotHalf 3 rot0 ck0_0 diag0 ct1_0) ∧
      conjugateResidues 2 1 0 0 [] (ctResidues z2_1) =
        ctResidues (conjugate (by decide) 0 0 ck1_1 z2_1) := by
  intro ct1_0 ct1_3 ct1_1 ct1_2 rot0 diag0 ck0_0 ck1_1 z2_1
  exact ⟨by decide +kernel,
    modRaiseResidues_eq (fun _ h => by omega) (fun _ h => by omega) ct1_0,
    modRaiseResidues_eq (fun _ h => by omega) (fun _ h => by omega) ct1_0,
    modRaiseResidues_eq (fun _ h => by omega) (fun _ h => by omega) ct1_0,
    modRaiseResidues_eq (fun _ _ => by decide) (fun _ h => by omega) ct1_1,
    modRaiseResidues_eq (fun _ _ => by decide) (fun _ h => by omega) ct1_2,
    by decide +kernel,
    by decide +kernel,
    slotToCoeffResidues_eq (fun h => absurd rfl h) 3 rot0 diag0 diag0 ct1_0 ct1_0,
    coeffToSlotHalfResidues_eq (fun h => absurd rfl h) 3 rot0 ck0_0 diag0 ct1_0,
    conjugateResidues_eq (by decide) (by decide) 0 ck1_1 z2_1⟩

-- Concrete `q = 0` separations backing `hq` on `conjugateResidues_eq`,
-- `coeffToSlotHalfResidues_eq`, and `slotToCoeffResidues_eq`. Because `ctResidues` identifies
-- `1` and `-1` in `ZMod 0`, each separation follows without inspecting `galoisAutomorphResidues`
-- or key-switching internals.
private example :
    let ck1_0 : KeySwitchKey 1 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]⟩]⟩
    ∃ ct : Ciphertext 1 0,
      conjugateResidues 1 0 1 1 (kskResidues ck1_0) (ctResidues ct) ≠
        ctResidues (conjugate (by decide) 1 1 ck1_0 ct) := by
  intro ck1_0
  let ct1_0p : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![1]⟩
  let ct1_0m : Ciphertext 1 0 := ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![-1]⟩
  by_contra h
  push Not at h
  have heq : ctResidues ct1_0p = ctResidues ct1_0m := by decide +kernel
  have hsep : ctResidues (conjugate (by decide) 1 1 ck1_0 ct1_0p) ≠
      ctResidues (conjugate (by decide) 1 1 ck1_0 ct1_0m) := by
    intro hc
    have hb := congrArg (fun x => x.2.getD 0 0) hc
    simp only [ctResidues, conjugate, automorphKeySwitch, keySwitch, keySwitchWith,
      Ciphertext.mapAut, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Negacyclic.coeffs_sub, Pi.sub_apply,
      coeffs_galoisAutomorph_eq_sum, Fin.sum_univ_one, castPoly] at hb
    norm_num [ct1_0p, ct1_0m, ck1_0] at hb
    change ((0 : ℤ).natAbs = (2 : ℤ).natAbs) at hb
    omega
  exact hsep ((h ct1_0p).symm.trans ((congrArg _ heq).trans (h ct1_0m)))

private example :
    let rot1_1 : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 0 1 := fun _ =>
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩]⟩
    let ck2_0_1 : KeySwitchKey (2 ^ 1) 0 1 :=
      ⟨![⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![0, 0]⟩]⟩
    let diag1_1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![Negacyclic.ofCoeffs ![1, 0]]
    ∃ ct : Ciphertext (2 ^ 1) 0,
      coeffToSlotHalfResidues (2 ^ 1) 0 1 1
          (kskFamilyResidues rot1_1) (kskResidues ck2_0_1)
          (List.ofFn fun j => List.ofFn (diag1_1 j).coeffs) (ctResidues ct) ≠
        ctResidues (coeffToSlotHalf 1 rot1_1 ck2_0_1 diag1_1 ct) := by
  intro rot1_1 ck2_0_1 diag1_1
  let ct2_0p : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![1, 0]⟩
  let ct2_0m : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![-1, 0]⟩
  by_contra h
  push Not at h
  have heq : ctResidues ct2_0p = ctResidues ct2_0m := by decide +kernel
  have hsep : ctResidues (coeffToSlotHalf 1 rot1_1 ck2_0_1 diag1_1 ct2_0p) ≠
      ctResidues (coeffToSlotHalf 1 rot1_1 ck2_0_1 diag1_1 ct2_0m) := by
    intro hc
    have hb := congrArg (fun x => x.2.getD 0 0) hc
    simp only [ctResidues, coeffToSlotHalf, diagLinear, sparseDiagLinear_body, conjugate,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
      Ciphertext.body_add, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show (0 : ℕ) < 2 ^ 1 by decide, ↓reduceDIte, Option.getD_some, Negacyclic.coeffs_add,
      Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, Negacyclic.coeffs_sum, Pi.add_apply,
      Pi.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      coeffs_galoisAutomorph_eq_sum, negacyclicMul, castPoly] at hb
    norm_num [ct2_0p, ct2_0m, rot1_1, ck2_0_1, diag1_1] at hb
    change ((0 : ℤ).natAbs = (4 : ℤ).natAbs) at hb
    omega
  exact hsep ((h ct2_0p).symm.trans ((congrArg _ heq).trans (h ct2_0m)))

private example :
    let rot1_0 : Fin (2 ^ 1 / 2) → KeySwitchKey (2 ^ 1) 0 0 := fun _ => ⟨Fin.elim0⟩
    let diag1_1 : Fin (2 ^ 1 / 2) → Negacyclic ℤ (2 ^ 1) := ![Negacyclic.ofCoeffs ![1, 0]]
    ∃ ctLo ctHi : Ciphertext (2 ^ 1) 0,
      slotToCoeffResidues (2 ^ 1) 0 0 0
          (kskFamilyResidues rot1_0)
          (List.ofFn fun j => List.ofFn (diag1_1 j).coeffs)
          (List.ofFn fun j => List.ofFn (diag1_1 j).coeffs)
          (ctResidues ctLo) (ctResidues ctHi) ≠
        ctResidues (slotToCoeff 0 rot1_0 diag1_1 diag1_1 ctLo ctHi) := by
  intro rot1_0 diag1_1
  let ct2_s0p : Ciphertext (2 ^ 1) 0 := ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![1, 0]⟩
  let ct2_s0m : Ciphertext (2 ^ 1) 0 :=
    ⟨Negacyclic.ofCoeffs ![0, 0], Negacyclic.ofCoeffs ![-1, 0]⟩
  by_contra h
  push Not at h
  have heq : ctResidues ct2_s0p = ctResidues ct2_s0m := by decide +kernel
  have hsep : ctResidues (slotToCoeff 0 rot1_0 diag1_1 diag1_1 ct2_s0p ct2_s0p) ≠
      ctResidues (slotToCoeff 0 rot1_0 diag1_1 diag1_1 ct2_s0p ct2_s0m) := by
    intro hc
    have hb := congrArg (fun x => x.2.getD 0 0) hc
    simp only [ctResidues, slotToCoeff, diagLinear, sparseDiagLinear_body,
      automorphKeySwitch, keySwitch, keySwitchWith, Ciphertext.mapAut, Ciphertext.mulConst,
      Ciphertext.body_add, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show (0 : ℕ) < 2 ^ 1 by decide, ↓reduceDIte, Option.getD_some, Negacyclic.coeffs_add,
      Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, Negacyclic.coeffs_sum, Pi.add_apply,
      negacyclicMul, castPoly] at hb
    norm_num [ct2_s0p, ct2_s0m, rot1_0, diag1_1] at hb
    change ((2 : ℤ).natAbs = (0 : ℤ).natAbs) at hb
    omega
  exact hsep ((h ct2_s0p ct2_s0p).symm.trans ((congrArg _ heq).trans (h ct2_s0p ct2_s0m)))

end Cslib.Crypto.RLWE.CKKS
