/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.PBSmanyLUT

import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Multi-LUT Programmable Bootstrapping

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences,
and uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for deterministic
multi-LUT programmable bootstrapping (`PBSmanyLUT`) in
`CslibFrontier/Crypto/Computational/RLWE/TFHE/PBSmanyLUT.lean` over `Negacyclic (ZMod q) d` and
scalar `LWECiphertext n q` (background: [ChillottiGamaGeorgievaIzabachene2016],
[ChillottiLigierOrfilaTap2021], [GentrySahaiWaters2013]):

1. **Multi-LUT table projection and test polynomial** (`manyLUTTablesResidues`,
   `manyLUTTestPolyResidues`, `manyLUTTestPolyResidues_eq`): interleaves `κ = fs.length` lookup
   tables on `ZMod (2 * (d / κ))` into a length-`d` coefficient list, zero-padding trailing
   indices `j ≥ κ * (d / κ)`.
2. **Direct row-`r` sample extraction** (`sampleExtractAtResidues`, `sampleExtractAtResidues_eq`):
   computes row `r` of the negacyclic multiplication matrix directly in length `d`, generalizing
   `sampleExtractResidues` at `r = 0` without forming the `d × d` matrix from
   `rotMatrixResidues`.
3. **Single-blind-rotation multi-LUT PBS** (`pbsManyLUTResidues`, `pbsManyLUTResidues_eq`):
   derives `κ = fs.length` and `n = ct_in.1.length`, composes `lweModSwitchResidues`, exponent
   lifting modulo `2 * d`, one `blindRotateResidues` call, `κ` `sampleExtractAtResidues` calls,
   and `κ` `lweKeySwitchResidues` calls when `0 < κ ∧ κ ≤ d ∧ d % κ = 0`, and returns
   `List.replicate κ (List.replicate n 0, 0)` otherwise.

## Scope

All operations reuse `encBKResidues`, `encLWEKSKResidues`, and `encLWECtResidues` from
`CslibFrontier/Crypto/Computational/RLWE/TFHE/Native.lean`, `encCtResidues` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`, and `encPolyVecResidues` and
`scaleResidues` from `CslibFrontier/Crypto/Computational/SIS/Native.lean`. Only the ring degree `d`
uses unary `encUnary`; `q`, `b_g`, `b_ks`, `ℓ`, `ℓ_ks`, and `r` use binary `encNat`, while `κ` and
`n` are derived from `fs.length` and `ct_in.1.length`. No asymptotic runtime claim is proved.

On the degenerate modulus `q = 0`:
* `manyLUTTestPolyResidues_eq` holds unconditionally for all `d`, `q`, and `κ`.
* `sampleExtractAtResidues_eq` holds under `r.val + 1 < d → 0 < q` (when `r.val + 1 = d`, no
  coefficient is negated, so both sides agree at `q = 0`) and can fail otherwise (see the
  boundary examples below for a separating instance).
* `pbsManyLUTResidues_eq` holds under `0 < κ → κ ≤ d → κ ∣ d → 0 < q` (when
  `¬ (0 < κ ∧ κ ≤ d ∧ κ ∣ d)`, both sides return `κ` zero ciphertexts even at `q = 0`) and can
  fail otherwise (see the boundary examples below for a separating instance).

Probabilistic error games, sub-Gaussian noise tails, and computational security reductions belong
to separate modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.manyLUTTablesResidues`: canonical `List (List ℕ)` projection of `κ`
  lookup tables on `ZMod (2 * (d / κ))`.
* `Cslib.Crypto.RLWE.TFHE.manyLUTTestPolyResidues`: native residue-list realization of
  `manyLUTTestPoly`, deriving `κ = fs.length`.
* `Cslib.Crypto.RLWE.TFHE.sampleExtractAtResidues`: direct row-`r` native negacyclic sample
  extraction generalizing `sampleExtractResidues`.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUTResidues`: native single-blind-rotation multi-LUT PBS
  deriving `κ = fs.length` and `n = ct_in.1.length`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.manyLUTTestPolyResidues_eq`: unconditional agreement with
  `manyLUTTestPoly` on canonical residue projections.
* `Cslib.Crypto.RLWE.TFHE.sampleExtractAtResidues_eq`: exact agreement with
  `⟨Cslib.rotMatrix ct.mask.coeffs r, ct.body.coeffs r⟩` under `r.val + 1 < d → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.pbsManyLUTResidues_eq`: exact agreement with `pbsManyLUT` under
  `0 < κ → κ ≤ d → κ ∣ d → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_manyLUTTestPolyResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_sampleExtractAtResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_pbsManyLUTResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses with `encUnary` restricted to `d`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, LNCS 10031, pp. 3–33, Springer, 2016.
* [I. Chillotti, D. Ligier, J.-B. Orfila, and S. Tap, *Improved Programmable Bootstrapping with
  Larger Precision and Efficient Arithmetic Circuits for TFHE*][ChillottiLigierOrfilaTap2021],
  Advances in Cryptology – ASIACRYPT 2021, Part III, LNCS 13092, pp. 670–699, Springer, 2021.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, LNCS 8042, pp. 75–92, Springer, 2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Residue Projection and Native Multi-LUT Operations -/

/-- Canonical `List (List ℕ)` projection of `κ` lookup tables on `ZMod (2 * (d / κ))`, storing
`(fs r (t.val : ZMod (2 * (d / κ)))).val` for `r : Fin κ` and `t : Fin (d / κ)`. -/
@[expose] def manyLUTTablesResidues {d q κ : ℕ}
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) : List (List ℕ) :=
  List.ofFn fun r : Fin κ =>
    List.ofFn fun t : Fin (d / κ) => (fs r (t.val : ZMod (2 * (d / κ)))).val

/-- Native residue-list realization of `manyLUTTestPoly`, deriving `κ := fs.length` and
zero-padding indices `j ≥ κ * (d / κ)`. -/
@[expose] def manyLUTTestPolyResidues (d : ℕ) (fs : List (List ℕ)) : List ℕ :=
  let κ := fs.length
  (List.range d).map fun j =>
    if 0 < κ ∧ j < κ * (d / κ) then (fs.getD (j % κ) []).getD (j / κ) 0 else 0

/-- Direct row-`r` native negacyclic sample extraction producing a length-`d` mask list and body
residue modulo `q`, generalizing `sampleExtractResidues` at `r = 0` without constructing the
`d × d` matrix from `rotMatrixResidues`. -/
@[expose] def sampleExtractAtResidues (d q r : ℕ) (ct : List ℕ × List ℕ) : List ℕ × ℕ :=
  let mask := (List.range d).map fun j =>
    if j ≤ r then ct.1.getD (r - j) 0 % q else (q - ct.1.getD (d + r - j) 0 % q) % q
  (mask, ct.2.getD r 0 % q)

/-- Native single-blind-rotation multi-LUT PBS deriving `κ := fs.length` and `n := ct_in.1.length`.
When `0 < κ ∧ κ ≤ d ∧ d % κ = 0`, composes `lweModSwitchResidues`, exponent lifting modulo
`2 * d`, `blindRotateResidues`, `κ` `sampleExtractAtResidues` calls, and `κ`
`lweKeySwitchResidues` calls; otherwise returns `List.replicate κ (List.replicate n 0, 0)`. -/
@[expose] def pbsManyLUTResidues (d q b_g b_ks ℓ ℓ_ks : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ))) (fs : List (List ℕ)) (ct_in : List ℕ × ℕ) :
    List (List ℕ × ℕ) :=
  let κ := fs.length
  let n := ct_in.1.length
  if 0 < κ ∧ κ ≤ d ∧ d % κ = 0 then
    let ct_ms := lweModSwitchResidues q (2 * (d / κ)) ct_in
    let a_lift := scaleResidues (2 * d) κ ct_ms.1
    let b_lift := (κ * ct_ms.2) % (2 * d)
    let acc := blindRotateResidues d q b_g ℓ bk a_lift b_lift (manyLUTTestPolyResidues d fs)
    (List.range κ).map fun r =>
      lweKeySwitchResidues d n q b_ks ℓ_ks ksk (sampleExtractAtResidues d q r acc)
  else
    List.replicate κ (List.replicate n 0, 0)

/-! ### 2. Exact Semantic Equivalences -/

/-- `manyLUTTestPolyResidues` agrees unconditionally with `manyLUTTestPoly` on canonical residue
projections for all `d`, `q`, and `κ`. -/
theorem manyLUTTestPolyResidues_eq {d q κ : ℕ}
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) :
    manyLUTTestPolyResidues d (manyLUTTablesResidues fs) =
      polyResidues (manyLUTTestPoly κ fs).coeffs := by
  apply List.ext_getElem (by simp [manyLUTTestPolyResidues, manyLUTTablesResidues, polyResidues])
    fun j hj _ => ?_
  have hjd : j < d := by simpa [manyLUTTestPolyResidues] using hj
  simp only [manyLUTTestPolyResidues, manyLUTTablesResidues, List.length_ofFn, List.getElem_map,
    List.getElem_range, polyResidues, List.getElem_ofFn, manyLUTTestPoly, materializePoly_eq,
    Negacyclic.coeffs_ofCoeffs]
  split_ifs with h
  · have hm : j % κ < κ := Nat.mod_lt _ h.1
    have hd : j / κ < d / κ := Nat.div_lt_of_lt_mul h.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hm, hd, ↓reduceDIte,
      Option.getD_some]
  · simp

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

/-- `pbsManyLUTResidues` agrees with `pbsManyLUT` on canonical residue projections whenever
`0 < κ → κ ≤ d → κ ∣ d → 0 < q` (outside `0 < κ ∧ κ ≤ d ∧ κ ∣ d`, both sides return `κ` zero
ciphertexts even at `q = 0`). -/
theorem pbsManyLUTResidues_eq {d q ℓ ℓ_ks n κ : ℕ} (b_g b_ks : ℕ)
    (hq : 0 < κ → κ ≤ d → κ ∣ d → 0 < q)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (fs : Fin κ → ZMod (2 * (d / κ)) → ZMod q) (ct_in : LWECiphertext n q) :
    pbsManyLUTResidues d q b_g b_ks ℓ ℓ_ks (bkResidues bk) (lweKSKResidues ksk)
        (manyLUTTablesResidues fs) (lweCtResidues ct_in) =
      (pbsManyLUT b_g b_ks κ bk ksk fs ct_in).toList.map lweCtResidues := by
  by_cases h : 0 < κ ∧ κ ≤ d ∧ κ ∣ d
  · have hmod0 : d % κ = 0 := Nat.dvd_iff_mod_eq_zero.mp h.2.2
    let : NeZero q := ⟨(hq h.1 h.2.1 h.2.2).ne'⟩
    have hd'_pos : 0 < d / κ := Nat.div_pos h.2.1 h.1
    have hd_eq : κ * (d / κ) = d := Nat.mul_div_cancel' h.2.2
    let : NeZero (2 * (d / κ)) := ⟨by omega⟩
    have hval (x : ZMod (2 * (d / κ))) :
        (κ * x.val) % (2 * d) = ((κ * x.val : ℕ) : ZMod (2 * d)).val := by
      have hlt : κ * x.val < 2 * d := by nlinarith [ZMod.val_lt x]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hlen : (lweCtResidues ct_in).1.length = n := by simp [lweCtResidues, polyResidues]
    rw [pbsManyLUTResidues]
    dsimp only
    rw [show (manyLUTTablesResidues fs).length = κ by simp [manyLUTTablesResidues]]
    simp only [h.1, h.2.1, hmod0, and_self, ↓reduceIte, hlen]
    rw [lweModSwitchResidues_eq, manyLUTTestPolyResidues_eq]
    have ha : scaleResidues (2 * d) κ (lweCtResidues (lweModSwitch (2 * (d / κ)) ct_in)).1 =
        polyResidues (fun i : Fin n =>
          ((κ * ((lweModSwitch (2 * (d / κ)) ct_in).mask i).val : ℕ) : ZMod (2 * d))) :=
      List.ext_getElem (by simp [scaleResidues, lweCtResidues, polyResidues]) fun i hi _ => by
        simp [scaleResidues, lweCtResidues, polyResidues, hval]
    have hb : (κ * (lweCtResidues (lweModSwitch (2 * (d / κ)) ct_in)).2) % (2 * d) =
        (((κ * (lweModSwitch (2 * (d / κ)) ct_in).body.val : ℕ) : ZMod (2 * d))).val := by
      simp [lweCtResidues, hval]
    rw [ha, hb, blindRotateResidues_eq, pbsManyLUT, dite_eq_left h]
    apply List.ext_getElem (by simp [Vector.toList_ofFn]) fun r hr _ => ?_
    have hrκ : r < κ := by simpa using hr
    simp only [List.getElem_map, List.getElem_range, Vector.toList_ofFn, List.getElem_ofFn,
      materializeLWECt_eq, materializeCiphertext_eq]
    rw [sampleExtractAtResidues_eq ⟨r, lt_of_lt_of_le hrκ h.2.1⟩ (fun _ => hq h.1 h.2.1 h.2.2),
      lweKeySwitchResidues_eq]
  · have hcond : ¬ (0 < κ ∧ κ ≤ d ∧ d % κ = 0) := fun ⟨h1, h2, h3⟩ =>
      h ⟨h1, h2, Nat.dvd_iff_mod_eq_zero.mpr h3⟩
    rw [pbsManyLUTResidues]
    dsimp only
    simp only [manyLUTTablesResidues, List.length_ofFn, hcond, ↓reduceIte, pbsManyLUT, h]
    exact List.ext_getElem (by simp) fun _ _ _ => by
      simp [lweCtResidues, polyResidues]

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- `manyLUTTestPolyResidues` is computable in polynomial time with unary `d` and framed binary
table list `fs : encPolyVecResidues`. -/
@[fun_prop]
theorem computableInPolyTime_manyLUTTestPolyResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {fs : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues) :
    ComputableInPolyTime (fun x => manyLUTTestPolyResidues (d x) (fs x))
      enc (encList encNat) := by
  unfold manyLUTTestPolyResidues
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

/-- `pbsManyLUTResidues` is computable in polynomial time with unary `d` and binary `q`, `b_g`,
`b_ks`, `ℓ`, `ℓ_ks`, deriving `κ = fs.length` and `n = ct_in.1.length`. -/
@[fun_prop]
theorem computableInPolyTime_pbsManyLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ ℓ_ks : α → ℕ}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {fs : α → List (List ℕ)} {ct_in : α → List ℕ × ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hfs : ComputableInPolyTime fs enc encPolyVecResidues)
    (hct : ComputableInPolyTime ct_in enc encLWECtResidues) :
    ComputableInPolyTime
      (fun x => pbsManyLUTResidues (d x) (q x) (b_g x) (b_ks x) (ℓ x) (ℓ_ks x)
        (bk x) (ksk x) (fs x) (ct_in x))
      enc (encList encLWECtResidues) := by
  let encT := encProd enc encCtResidues
  let encU := encProd encT encUnary
  let κ (x : α) := (fs x).length
  let n (x : α) := (ct_in x).1.length
  let ctMs (x : α) := lweModSwitchResidues (q x) (2 * (d x / κ x)) (ct_in x)
  let accFn (x : α) :=
    blindRotateResidues (d x) (q x) (b_g x) (ℓ x) (bk x)
      (scaleResidues (2 * d x) (κ x) (ctMs x).1) ((κ x * (ctMs x).2) % (2 * d x))
      (manyLUTTestPolyResidues (d x) (fs x))
  have hκ : ComputableInPolyTime κ enc encUnary := by
    realize_ppt [κ]
  have hκB : ComputableInPolyTime κ enc encNat := by
    realize_ppt [κ]
  have hn : ComputableInPolyTime n enc encUnary := by
    realize_ppt [n]
  have hms : ComputableInPolyTime ctMs enc encLWECtResidues := by
    realize_ppt [ctMs]
  have hacc : ComputableInPolyTime accFn enc encCtResidues := by
    realize_ppt [accFn]
  have hstep : ComputableInPolyTime
      (fun p : (α × (List ℕ × List ℕ)) × ℕ =>
        lweKeySwitchResidues (d p.1.1) (n p.1.1) (q p.1.1) (b_ks p.1.1) (ℓ_ks p.1.1) (ksk p.1.1)
          (sampleExtractAtResidues (d p.1.1) (q p.1.1) p.2 p.1.2))
      encU encLWECtResidues := by
    realize_ppt
  have hmain : ComputableInPolyTime
      (fun x => (List.range (κ x)).map fun r =>
        lweKeySwitchResidues (d x) (n x) (q x) (b_ks x) (ℓ_ks x) (ksk x)
          (sampleExtractAtResidues (d x) (q x) r (accFn x)))
      enc (encList encLWECtResidues) :=
    (ComputableInPolyTime.mapWith hstep
      (by realize_ppt : ComputableInPolyTime (fun t => t) encT encT)
      (by realize_ppt : ComputableInPolyTime (fun t : α × (List ℕ × List ℕ) => List.range (κ t.1))
        encT (encList encUnary))).comp
      ((by realize_ppt : ComputableInPolyTime (fun x => x) enc enc).prod hacc)
  have hfallback : ComputableInPolyTime
      (fun x => List.replicate (κ x) (List.replicate (n x) 0, 0))
      enc (encList encLWECtResidues) := by
    realize_ppt
  have hcond : ComputableInPolyTime
      (fun x => decide (0 < κ x ∧ κ x ≤ d x ∧ d x % κ x = 0)) enc encBool := by
    realize_ppt
  exact (ComputableInPolyTime.ite hcond hmain hfallback).of_enc_eq fun x => by
    by_cases hc : 0 < κ x ∧ κ x ≤ d x ∧ d x % κ x = 0 <;>
      simp [pbsManyLUTResidues, hc, κ, n, ctMs, accFn]

/-! ### 4. Concrete Nonzero and Boundary Witnesses -/

private def witMLNFs : Fin 2 → ZMod (2 * (4 / 2)) → ZMod 17
  | 0 => fun x => if x = 0 then 1 else if x = 1 then 3 else if x = 2 then 16 else 14
  | 1 => fun x => if x = 0 then 5 else if x = 1 then 7 else if x = 2 then 12 else 10

private def witMLNPoly (a b c e : ℕ) : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witMLNBK : Fin 1 → RGSWCiphertext 4 17 3 :=
  ![⟨![⟨witMLNPoly 3 5 2 4, witMLNPoly 2 0 11 4⟩,
       ⟨witMLNPoly 3 5 2 4, witMLNPoly 16 3 11 1⟩,
       ⟨witMLNPoly 3 5 2 4, witMLNPoly 4 15 11 6⟩],
     ![⟨witMLNPoly 3 5 2 4, witMLNPoly 4 16 11 5⟩,
       ⟨witMLNPoly 3 5 2 4, witMLNPoly 7 16 11 5⟩,
       ⟨witMLNPoly 3 5 2 4, witMLNPoly 2 16 11 5⟩]⟩]

private def witMLNKSK : LWEKeySwitchKey 4 1 17 3 :=
  ⟨![![⟨![7], 9⟩, ⟨![7], 12⟩, ⟨![7], 7⟩],
     ![⟨![7], 7⟩, ⟨![7], 4⟩, ⟨![7], 9⟩],
     ![⟨![7], 8⟩, ⟨![7], 8⟩, ⟨![7], 8⟩],
     ![⟨![7], 9⟩, ⟨![7], 12⟩, ⟨![7], 7⟩]]⟩

private def witMLNCt : LWECiphertext 1 17 := ⟨![5], 9⟩

-- Witness W1: non-degenerate multi-LUT PBS (`d = 4, κ = 2, n = 1, q = 17, b_g = b_ks = 2`,
-- `ℓ = ℓ_ks = 3`, distinct nonzero negacyclic LUTs `witMLNFs 0 ≠ witMLNFs 1`, nonzero BK/KSK/ct),
-- verifying `pbsManyLUTResidues_eq` and pinning distinct nonzero outputs via `decide +kernel`.
private example :
    witMLNFs 0 ≠ witMLNFs 1 ∧
    (∀ r : Fin 2, IsNegacyclicLUT (4 / 2) 17 (witMLNFs r)) ∧
    pbsManyLUTResidues 4 17 2 2 3 3 (bkResidues witMLNBK) (lweKSKResidues witMLNKSK)
        (manyLUTTablesResidues witMLNFs) (lweCtResidues witMLNCt) =
      (pbsManyLUT 2 2 2 witMLNBK witMLNKSK witMLNFs witMLNCt).toList.map lweCtResidues ∧
    pbsManyLUTResidues 4 17 2 2 3 3 (bkResidues witMLNBK) (lweKSKResidues witMLNKSK)
        (manyLUTTablesResidues witMLNFs) (lweCtResidues witMLNCt) = [([14], 3), ([8], 4)] := by
  refine ⟨fun h => absurd (congrFun h 0) (by decide),
    fun r k => by fin_cases r <;> fin_cases k <;> decide,
    pbsManyLUTResidues_eq 2 2 (fun _ _ _ => by decide) witMLNBK witMLNKSK witMLNFs witMLNCt,
    by decide +kernel⟩

-- Witness W2: boundary cases (`κ = 0`, `d = 0`, `¬ (κ ∣ d)` at `q = 0` and `q = 17`, `κ > d` at
-- `q = 0`, `n = 0` at `q = 17`, `q = 1`, `sampleExtractAtResidues_eq` at `r = d - 1, q = 0`,
-- `manyLUTTestPolyResidues_eq` at `q = 0`) and concrete `≠` separations at `q = 0` for
-- `sampleExtractAtResidues_eq` (`r.val + 1 < d`) and `pbsManyLUTResidues_eq`.
private example :
    let ctSep : Ciphertext 2 0 := ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![0, 0]⟩
    let fs1 : Fin 1 → ZMod (2 * (1 / 1)) → ZMod 0 := fun _ _ => 1
    let bk0 : Fin 0 → RGSWCiphertext 1 0 0 := Fin.elim0
    let ksk0 : LWEKeySwitchKey 1 0 0 0 := ⟨fun _ r => r.elim0⟩
    let ctIn0 : LWECiphertext 0 0 := ⟨Fin.elim0, 0⟩
    let bk17 : Fin 0 → RGSWCiphertext 4 17 0 := Fin.elim0
    let ksk17 : LWEKeySwitchKey 4 0 17 0 := ⟨fun _ r => r.elim0⟩
    let fs17 : Fin 2 → ZMod (2 * (4 / 2)) → ZMod 17 := fun _ _ => 1
    let bk3 : Fin 0 → RGSWCiphertext 4 0 0 := Fin.elim0
    let ksk3 : LWEKeySwitchKey 4 0 0 0 := ⟨fun _ r => r.elim0⟩
    let fs3 : Fin 3 → ZMod (2 * (4 / 3)) → ZMod 0 := fun _ _ => 1
    let fs3_17 : Fin 3 → ZMod (2 * (4 / 3)) → ZMod 17 := fun _ _ => 1
    let bk1 : Fin 0 → RGSWCiphertext 1 1 0 := Fin.elim0
    let ksk1 : LWEKeySwitchKey 1 0 1 0 := ⟨fun _ r => r.elim0⟩
    let fs_1 : Fin 1 → ZMod (2 * (1 / 1)) → ZMod 1 := fun _ _ => 0
    let ctIn1 : LWECiphertext 0 1 := ⟨Fin.elim0, 0⟩
    pbsManyLUTResidues 4 0 0 0 0 0 [] [] [] ([], 0) =
      (pbsManyLUT 0 0 0 (Fin.elim0 : Fin 0 → RGSWCiphertext 4 0 0)
        ⟨fun _ r => r.elim0⟩ (fun r => r.elim0) ⟨Fin.elim0, 0⟩).toList.map lweCtResidues ∧
    pbsManyLUTResidues 0 0 0 0 0 0 [] [] [[]] ([], 0) =
      (pbsManyLUT 0 0 1 (Fin.elim0 : Fin 0 → RGSWCiphertext 0 0 0)
        ⟨fun _ r => r.elim0⟩ (fun _ _ => 0) ⟨Fin.elim0, 0⟩).toList.map lweCtResidues ∧
    pbsManyLUTResidues 4 0 0 0 0 0 (bkResidues bk3) (lweKSKResidues ksk3)
        (manyLUTTablesResidues fs3) (lweCtResidues ctIn0) =
      (pbsManyLUT 0 0 3 bk3 ksk3 fs3 ctIn0).toList.map lweCtResidues ∧
    pbsManyLUTResidues 4 17 0 0 0 0 (bkResidues bk17) (lweKSKResidues ksk17)
        (manyLUTTablesResidues fs3_17) (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 17)) =
      (pbsManyLUT 0 0 3 bk17 ksk17 fs3_17 ⟨Fin.elim0, 0⟩).toList.map lweCtResidues ∧
    pbsManyLUTResidues 4 17 0 0 0 0 (bkResidues bk17) (lweKSKResidues ksk17)
        (manyLUTTablesResidues fs17) (lweCtResidues (⟨Fin.elim0, 0⟩ : LWECiphertext 0 17)) =
      (pbsManyLUT 0 0 2 bk17 ksk17 fs17 ⟨Fin.elim0, 0⟩).toList.map lweCtResidues ∧
    pbsManyLUTResidues 1 1 0 0 0 0 (bkResidues bk1) (lweKSKResidues ksk1)
        (manyLUTTablesResidues fs_1) (lweCtResidues ctIn1) =
      (pbsManyLUT 0 0 1 bk1 ksk1 fs_1 ctIn1).toList.map lweCtResidues ∧
    (∀ ct0 : Ciphertext 2 0,
      sampleExtractAtResidues 2 0 1 (ctResidues ct0) =
        lweCtResidues ⟨Cslib.rotMatrix ct0.mask.coeffs ⟨1, by decide⟩,
          ct0.body.coeffs ⟨1, by decide⟩⟩) ∧
    (∀ ct1 : Ciphertext 1 0,
      sampleExtractAtResidues 1 0 0 (ctResidues ct1) =
        lweCtResidues ⟨Cslib.rotMatrix ct1.mask.coeffs ⟨0, by decide⟩,
          ct1.body.coeffs ⟨0, by decide⟩⟩) ∧
    manyLUTTestPolyResidues 1 (manyLUTTablesResidues fs1) =
      polyResidues (manyLUTTestPoly 1 fs1).coeffs ∧
    sampleExtractAtResidues 2 0 0 (ctResidues ctSep) ≠
      lweCtResidues ⟨Cslib.rotMatrix ctSep.mask.coeffs ⟨0, by decide⟩,
        ctSep.body.coeffs ⟨0, by decide⟩⟩ ∧
    pbsManyLUTResidues 1 0 0 0 0 0 (bkResidues bk0) (lweKSKResidues ksk0)
        (manyLUTTablesResidues fs1) (lweCtResidues ctIn0) ≠
      (pbsManyLUT 0 0 1 bk0 ksk0 fs1 ctIn0).toList.map lweCtResidues := by
  intro ctSep fs1 bk0 ksk0 ctIn0 bk17 ksk17 fs17 bk3 ksk3 fs3 fs3_17 bk1 ksk1 fs_1 ctIn1
  refine ⟨pbsManyLUTResidues_eq 0 0 (fun h => absurd h (by decide))
      (Fin.elim0 : Fin 0 → RGSWCiphertext 4 0 0) ⟨fun _ r => r.elim0⟩ (fun r => r.elim0)
      ⟨Fin.elim0, 0⟩,
    pbsManyLUTResidues_eq (κ := 1) 0 0 (fun _ h => by omega)
      (Fin.elim0 : Fin 0 → RGSWCiphertext 0 0 0) ⟨fun _ r => r.elim0⟩ (fun _ _ => 0)
      ⟨Fin.elim0, 0⟩,
    pbsManyLUTResidues_eq 0 0 (fun _ _ h => absurd h (by decide)) bk3 ksk3 fs3 ctIn0,
    pbsManyLUTResidues_eq 0 0 (fun _ _ _ => by decide) bk17 ksk17 fs3_17 ⟨Fin.elim0, 0⟩,
    pbsManyLUTResidues_eq 0 0 (fun _ _ _ => by decide) bk17 ksk17 fs17 ⟨Fin.elim0, 0⟩,
    pbsManyLUTResidues_eq 0 0 (fun _ _ _ => by decide) bk1 ksk1 fs_1 ctIn1,
    fun ct0 => sampleExtractAtResidues_eq ⟨1, by decide⟩ (fun h => absurd h (by decide)) ct0,
    fun ct1 => sampleExtractAtResidues_eq ⟨0, by decide⟩ (fun h => absurd h (by decide)) ct1,
    manyLUTTestPolyResidues_eq fs1, ?_, ?_⟩
  · intro h
    have hm := congrArg (fun p => p.1.getD 1 0) h
    simp only [sampleExtractAtResidues, ctResidues, lweCtResidues, polyResidues, ctSep] at hm
    revert hm
    decide
  · intro h
    have hb := congrArg (fun l => (l.getD 0 ([], 0)).2) h
    have hlhs : ((pbsManyLUTResidues 1 0 0 0 0 0 (bkResidues bk0) (lweKSKResidues ksk0)
        (manyLUTTablesResidues fs1) (lweCtResidues ctIn0)).getD 0 ([], 0)).2 = 0 := by
      simp [pbsManyLUTResidues, blindRotateResidues, blindRotateAccResidues,
        sampleExtractAtResidues, lweKeySwitchResidues, manyLUTTablesResidues]
    have hrhs : (((pbsManyLUT 0 0 1 bk0 ksk0 fs1 ctIn0).toList.map lweCtResidues).getD 0
        ([], 0)).2 = 1 := by
      rw [pbsManyLUT, dite_eq_left (by decide)]
      simp only [Vector.toList_ofFn, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        Nat.one_pos, ↓reduceDIte, Option.getD_some, Function.comp_def, materializeLWECt_eq,
        materializeCiphertext_eq, lweCtResidues, lweKeySwitch_body, Finset.univ_eq_empty,
        Finset.sum_empty, blindRotate_eq, Fin.foldl_zero, Ciphertext.mulConst,
        manyLUTTestPoly, materializePoly_eq, fs1, lweModSwitch_body, ctIn0,
        Nat.div_self Nat.one_pos, mul_one,
        show ZMod.modulusSwitch 2 (0 : ZMod 0) = 0 by
          simp [ZMod.modulusSwitch]]
      decide
    rw [hlhs, hrhs] at hb
    exact absurd hb (by decide)

end Cslib.Crypto.RLWE.TFHE
