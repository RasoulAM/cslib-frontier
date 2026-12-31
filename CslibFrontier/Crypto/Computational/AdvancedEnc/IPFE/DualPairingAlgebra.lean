/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.DualBasisSample
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# `k = 1` Dual Pairing Vector Space Algebra, Validated Pairing, and Ideal Views

Provides the `k = 1` dual pairing vector space (DPVS) elementary shears (`orthoShear`),
slot-swap involution (`slotSwapGL`), validated word-level componentwise pairing (`dpvsPairWord`),
and ideal DPVS views (`dpvsIdealView`, `dpvsIdealEnsemble`) with information-theoretic basis-change
and left/right swap invariance, built on `DualBasisSample.lean`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.encElemVec`, `Cslib.Crypto.AdvancedEnc.IPFE.encElemMat`:
  framed binary encodings of encoded group-element vectors and lists of vectors.
* `Cslib.Crypto.AdvancedEnc.IPFE.orthoShear`, `Cslib.Crypto.AdvancedEnc.IPFE.slotSwapPerm`,
  `Cslib.Crypto.AdvancedEnc.IPFE.slotSwapGL`: elementary orthogonal-shift shear and
  `(2 * ℓ + 2)`-dimensional slot-swap involution.
* `Cslib.Crypto.AdvancedEnc.IPFE.dpvsPair`, `Cslib.Crypto.AdvancedEnc.IPFE.dpvsPairWord`:
  exact componentwise pairing in `GT` and validated polynomial-time word-level pairing over
  `BiDecodablePairingGroupFamily`.
* `Cslib.Crypto.AdvancedEnc.IPFE.DPVSView`, `Cslib.Crypto.AdvancedEnc.IPFE.encDPVSView`,
  `Cslib.Crypto.AdvancedEnc.IPFE.asCompanionOf`, `Cslib.Crypto.AdvancedEnc.IPFE.DPVSView.swap`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealView`, `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealEnsemble`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsWordWidth`: ideal DPVS encoded views and word-width bounds.
* `Cslib.Crypto.AdvancedEnc.IPFE.padZero`, `Cslib.Crypto.AdvancedEnc.IPFE.slotVec`,
  `Cslib.Crypto.AdvancedEnc.IPFE.negVec`, `Cslib.Crypto.AdvancedEnc.IPFE.innerProdMatrix`,
  `Cslib.Crypto.AdvancedEnc.IPFE.reduceCoeffs`,
  `Cslib.Crypto.AdvancedEnc.IPFE.factorInnerProdMatrix`: zero-padding, two-slot `(2 * ℓ + 2)`
  vector embedding, inner-product matrix, and polynomial-time rank-`≤ ℓ` matrix factorization over
  `ZMod q`.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.orthoShear_mulVec`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dualMat_orthoShear_mulVec_of_orthog`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsPair_dualBasis`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsPairWord_eq_some_iff`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsPairWord_dualBasis`:
  shear invariants, dual-basis pairing invariance, and validated word-level pairing correctness.
* `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_dpvsPairWord`,
  `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_dpvsView_swap`,
  `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_padZero`,
  `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_reduceCoeffs`,
  `Cslib.Crypto.AdvancedEnc.IPFE.computableInPolyTime_factorInnerProdMatrix`:
  uniform polynomial-time certificates.
* `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealView_basis_change`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealView_swap`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealEnsemble_length_le`,
  `Cslib.Crypto.AdvancedEnc.IPFE.dpvsIdealEnsemble_slotSwap`,
  `Cslib.Crypto.AdvancedEnc.IPFE.reduceCoeffs_spec`,
  `Cslib.Crypto.AdvancedEnc.IPFE.factorInnerProdMatrix_spec`:
  information-theoretic basis-change/swap invariance, ensemble word-width/slot-swap invariants,
  and exact rank-`≤ ℓ` factorization.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; dual pairing vector space and function-hiding IPFE
  background).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Builds on in-repo `cslib-frontier` foundations
  (https://github.com/cslib-community/cslib-frontier, commit
  `47ccf9fecd6cfcb98b4370e710808b3d66ef0280`, Apache-2.0), directly importing modules authored by
  Christian Reitwiessner (`CslibFrontier.Tactic.EncLen`), Erik Demaine
  (`CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`),
  and Phillipp Schoppmann (`CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable`,
  `CslibFrontier.Crypto.Computational.Pairing.Decodable`), and reusing
  `Cslib.Complexity.ZModLinAlg` (Edward Lockhart) including `finrank_spanOfBasis` relocated from
  `CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg` (Phillipp Schoppmann).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

/-! ### Named compound encodings -/

/-- Framed binary encoding of a vector of encoded group elements (`List (List Bool)`). -/
abbrev encElemVec : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Framed binary encoding of a list of encoded group-element vectors
(`List (List (List Bool))`). -/
abbrev encElemMat : List (List (List Bool)) ↪ List Bool :=
  encList encElemVec

/-! ### Elementary orthogonal shears and slot-swap involution -/

private theorem orthoShear_mul_neg {q N : ℕ} (δ : Fin N → ZMod q) (sIdx : Fin N)
    (hδ : δ sIdx = 0) (β : ZMod q) :
    ((1 : Matrix (Fin N) (Fin N) (ZMod q)) +
        Matrix.of fun i j => if j = sIdx then β * δ i else 0) *
      ((1 : Matrix (Fin N) (Fin N) (ZMod q)) +
        Matrix.of fun i j => if j = sIdx then (-β) * δ i else 0) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, neg_mul]
  have hsq : ∑ k : Fin N, (if k = sIdx then β * δ i else 0) *
      (if j = sIdx then -(β * δ k) else 0) = 0 := by
    rw [Finset.sum_eq_single sIdx]
    · simp [hδ]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ sIdx) h
  rw [hsq, add_zero]
  by_cases hj : j = sIdx <;> simp [hj]

/-- Elementary orthogonal-shift shear `I + β · δ ⊗ e_{sIdx} ∈ GL (Fin N) (ZMod q)` for any vector
`δ` vanishing at `sIdx`. -/
def orthoShear {q N : ℕ} (δ : Fin N → ZMod q) (sIdx : Fin N) (hδ : δ sIdx = 0)
    (β : ZMod q) : GL (Fin N) (ZMod q) where
  val := (1 : Matrix (Fin N) (Fin N) (ZMod q)) +
    Matrix.of fun i j => if j = sIdx then β * δ i else 0
  inv := (1 : Matrix (Fin N) (Fin N) (ZMod q)) +
    Matrix.of fun i j => if j = sIdx then (-β) * δ i else 0
  val_inv := orthoShear_mul_neg δ sIdx hδ β
  inv_val := by simpa only [neg_neg] using orthoShear_mul_neg δ sIdx hδ (-β)

/-- Action of `orthoShear δ sIdx hδ β` on a column vector `v`: adds `(β * v sIdx) • δ`. -/
theorem orthoShear_mulVec {q N : ℕ} (δ : Fin N → ZMod q) (sIdx : Fin N) (hδ : δ sIdx = 0)
    (β : ZMod q) (v : Fin N → ZMod q) (i : Fin N) :
    ((orthoShear δ sIdx hδ β).val *ᵥ v) i = v i + β * v sIdx * δ i := by
  have hm : (orthoShear δ sIdx hδ β).val *ᵥ v =
      v + (Matrix.of fun i j => if j = sIdx then β * δ i else 0) *ᵥ v := by
    change ((1 : Matrix (Fin N) (Fin N) (ZMod q)) + _) *ᵥ v = _
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hm, Pi.add_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single sIdx]
  · simp only [↓reduceIte]; ring
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ sIdx) h

/-- Dual action of `orthoShear δ sIdx hδ β`: subtracts `β * ⟨u, δ⟩` at coordinate `sIdx`. -/
theorem dualMat_orthoShear_mulVec {q N : ℕ} (δ : Fin N → ZMod q) (sIdx : Fin N) (hδ : δ sIdx = 0)
    (β : ZMod q) (u : Fin N → ZMod q) (i : Fin N) :
    (dualMat (orthoShear δ sIdx hδ β) *ᵥ u) i =
      u i - if i = sIdx then β * dotProduct u δ else 0 := by
  have hm : dualMat (orthoShear δ sIdx hδ β) *ᵥ u =
      u + (Matrix.of fun i j => if j = sIdx then (-β) * δ i else 0)ᵀ *ᵥ u := by
    change (((1 : Matrix (Fin N) (Fin N) (ZMod q)) + _)ᵀ) *ᵥ u = _
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hm, Pi.add_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.transpose_apply, Matrix.of_apply, neg_mul]
  by_cases hi : i = sIdx
  · subst hi
    simp only [↓reduceIte, sub_eq_add_neg, dotProduct]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [hi]

/-- Whenever `⟨u, δ⟩ = 0`, the dual shear `dualMat (orthoShear δ sIdx hδ β)` fixes `u`. -/
theorem dualMat_orthoShear_mulVec_of_orthog {q N : ℕ} (δ : Fin N → ZMod q) (sIdx : Fin N)
    (hδ : δ sIdx = 0) (β : ZMod q) {u : Fin N → ZMod q} (horth : dotProduct u δ = 0) :
    dualMat (orthoShear δ sIdx hδ β) *ᵥ u = u := by
  funext i
  rw [dualMat_orthoShear_mulVec, horth, mul_zero, ite_self, sub_zero]

/-- Involution on `Fin (2 * ℓ + 2)` swapping the first `ℓ` slots with the next `ℓ` slots and
fixing the final two randomness coordinates `2 * ℓ` and `2 * ℓ + 1`. -/
@[expose] def slotSwapPerm (ℓ : ℕ) : Equiv.Perm (Fin (2 * ℓ + 2)) where
  toFun i :=
    if h1 : i.val < ℓ then ⟨i.val + ℓ, by omega⟩
    else if h2 : i.val < 2 * ℓ then ⟨i.val - ℓ, by omega⟩
    else i
  invFun i :=
    if h1 : i.val < ℓ then ⟨i.val + ℓ, by omega⟩
    else if h2 : i.val < 2 * ℓ then ⟨i.val - ℓ, by omega⟩
    else i
  left_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < ℓ
    · simp only [h1, ↓reduceDIte, show ¬ i.val + ℓ < ℓ by omega, show i.val + ℓ < 2 * ℓ by omega]
      omega
    · by_cases h2 : i.val < 2 * ℓ
      · simp only [h1, h2, ↓reduceDIte, show i.val - ℓ < ℓ by omega]; omega
      · simp only [h1, h2, ↓reduceDIte]
  right_inv i := by
    ext; dsimp only
    by_cases h1 : i.val < ℓ
    · simp only [h1, ↓reduceDIte, show ¬ i.val + ℓ < ℓ by omega, show i.val + ℓ < 2 * ℓ by omega]
      omega
    · by_cases h2 : i.val < 2 * ℓ
      · simp only [h1, h2, ↓reduceDIte, show i.val - ℓ < ℓ by omega]; omega
      · simp only [h1, h2, ↓reduceDIte]

/-- Orthogonal permutation matrix swapping the two `ℓ`-dimensional slots in `Fin (2 * ℓ + 2)`. -/
@[expose] def slotSwapGL (q ℓ : ℕ) : GL (Fin (2 * ℓ + 2)) (ZMod q) where
  val := Matrix.of fun i j => if j = slotSwapPerm ℓ i then 1 else 0
  inv := Matrix.of fun i j => if j = slotSwapPerm ℓ i then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (slotSwapPerm ℓ i)]
    · have hinv : slotSwapPerm ℓ (slotSwapPerm ℓ i) = i := (slotSwapPerm ℓ).left_inv i
      simp only [↓reduceIte, one_mul, hinv, eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (slotSwapPerm ℓ i)]
    · have hinv : slotSwapPerm ℓ (slotSwapPerm ℓ i) = i := (slotSwapPerm ℓ).left_inv i
      simp only [↓reduceIte, one_mul, hinv, eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `slotSwapGL` is self-dual: `dualMat (slotSwapGL q ℓ) = (slotSwapGL q ℓ).val`. -/
@[simp, scoped grind =]
theorem dualMat_slotSwapGL (q ℓ : ℕ) :
    dualMat (slotSwapGL q ℓ) = (slotSwapGL q ℓ).val := by
  ext i j
  simp only [dualMat, slotSwapGL, Units.inv_mk, Matrix.transpose_apply, Matrix.of_apply]
  have hiff : i = slotSwapPerm ℓ j ↔ j = slotSwapPerm ℓ i := by
    constructor <;> rintro rfl <;> exact ((slotSwapPerm ℓ).left_inv _).symm
  simp only [hiff]

/-- Applying `slotSwapGL` permutes vector coordinates by `slotSwapPerm ℓ`. -/
@[simp, scoped grind =]
theorem slotSwapGL_mulVec (q ℓ : ℕ) (v : Fin (2 * ℓ + 2) → ZMod q) (i : Fin (2 * ℓ + 2)) :
    ((slotSwapGL q ℓ).val *ᵥ v) i = v (slotSwapPerm ℓ i) := by
  simp only [slotSwapGL, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (slotSwapPerm ℓ i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem slotSwapGL_mulVec_update_fixed (q ℓ : ℕ) (v : Fin (2 * ℓ + 2) → ZMod q)
    {idx : Fin (2 * ℓ + 2)} (hfix : slotSwapPerm ℓ idx = idx) (a : ZMod q) :
    (slotSwapGL q ℓ).val *ᵥ Function.update v idx a =
      Function.update ((slotSwapGL q ℓ).val *ᵥ v) idx a := by
  funext i
  rw [slotSwapGL_mulVec]
  by_cases hi : i = idx
  · subst hi; simp [hfix]
  · have hne : slotSwapPerm ℓ i ≠ idx := fun h => by
      have hinv : slotSwapPerm ℓ (slotSwapPerm ℓ i) = i := (slotSwapPerm ℓ).left_inv i
      rw [h, hfix] at hinv
      exact hi hinv.symm
    simp [hi, hne]

/-! ### Componentwise pairing invariance and validated word-level pairing -/

/-- Exact componentwise pairing `∑ i, e(u_i, v_i)` in `P.GT`. -/
@[expose] def dpvsPair (P : PairingGroupFamily) (d : P.G₀.Desc) {N : ℕ}
    (u : Fin N → P.G₀.Carrier d) (v : Fin N → P.G₁.Carrier d) : P.GT.Carrier d :=
  ∑ i : Fin N, P.pair d (u i) (v i)

/-- **Dual-basis pairing invariance**: pairing `[B *ᵥ u]₀` with `[B* *ᵥ v]₁` yields
`⟨u, v⟩ • gT`. -/
theorem dpvsPair_dualBasis (P : PairingGroupFamily) (d : P.G₀.Desc) {N : ℕ}
    (B : GL (Fin N) (ZMod (P.G₀.order d))) (u v : Fin N → ZMod (P.G₀.order d)) :
    dpvsPair P d (fun i => (B.val *ᵥ u) i • P.G₀.generator d)
      (fun i => (dualMat B *ᵥ v) i • P.G₁.generator d) =
      dotProduct u v • P.GT.generator d := by
  simp only [dpvsPair, P.pair_smul_generator_smul_generator, ← Finset.sum_smul]
  exact congrArg (· • P.GT.generator d) (dotProduct_mulVec_dualMat B u v)

/-- Validated word-level componentwise pairing over a `BiDecodablePairingGroupFamily`: verifies
that both vectors have exact length `N` and consist of canonical `G₀` / `G₁` encodings, returning
`none` on malformed input and `some (GT.encode d (∑ e(u_i, v_i)))` on valid vectors. -/
@[expose] noncomputable def dpvsPairWord (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (N : ℕ) (uWords vWords : List (List Bool)) : Option (List Bool) :=
  if uWords.length == N && vWords.length == N &&
      uWords.all (fun w => P.isElem₀ (d, w)) &&
      vWords.all (fun w => P.isElem₁ (d, w)) then
    let terms := (uWords.zip vWords).map fun p => P.pairEncoded (d, p.1, p.2)
    some (P.GT.toFamily.cappedAddFold (P.GT.toFamily.elemLenBound d) d (P.GT.encode d 0) terms)
  else
    none

/-- `dpvsPairWord` is uniformly computable in polynomial time (unary `N`). -/
@[fun_prop] theorem computableInPolyTime_dpvsPairWord (P : BiDecodablePairingGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {N : α → ℕ} {uWords vWords : α → List (List Bool)}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hN : ComputableInPolyTime N encIn encUnary)
    (hu : ComputableInPolyTime uWords encIn encElemVec)
    (hv : ComputableInPolyTime vWords encIn encElemVec) :
    ComputableInPolyTime (fun a => dpvsPairWord P (d a) (N a) (uWords a) (vWords a))
      encIn (encSilentOption encBits) := by
  have hlu : ComputableInPolyTime (fun a => (uWords a).length == N a) encIn encBool :=
    ((ComputableInPolyTime.length_list' (encA := encBits) hu).decide_eq' hN).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hlv : ComputableInPolyTime (fun a => (vWords a).length == N a) encIn encBool :=
    ((ComputableInPolyTime.length_list' (encA := encBits) hv).decide_eq' hN).of_enc_eq fun _ =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hall₀ : ComputableInPolyTime (fun a => (uWords a).all fun w => P.isElem₀ (d a, w))
      encIn encBool :=
    ComputableInPolyTime.allWith P.toDecodableG₀.computableInPolyTime_isElem hd hu
  have hall₁ : ComputableInPolyTime (fun a => (vWords a).all fun w => P.isElem₁ (d a, w))
      encIn encBool :=
    ComputableInPolyTime.allWith P.G₁Dec.computableInPolyTime_isElem hd hv
  have hcond := ((hlu.bool_and' hlv).bool_and' hall₀).bool_and' hall₁
  have hstep : ComputableInPolyTime
      (fun p : P.G₀.Desc × (List Bool × List Bool) => P.pairEncoded (p.1, p.2.1, p.2.2))
      (encProd P.G₀.encDesc (encProd encBits encBits)) encBits :=
    P.computableInPolyTime_pairEncoded
  have hzip : ComputableInPolyTime (fun a => (uWords a).zip (vWords a)) encIn
      (encList (encProd encBits encBits)) := by realize_ppt
  have hterms := ComputableInPolyTime.mapWith hstep hd hzip
  have hacc := P.GT.toFamily.computableInPolyTime_cappedAddFold
    (P.GT.toFamily.computableInPolyTime_elemLenBound hd) hd
    (P.GT.computableInPolyTime_encode_zero hd) hterms
  unfold dpvsPairWord
  exact ComputableInPolyTime.ite hcond
    ((ComputableInPolyTime.optionSome encBits).comp hacc) (.const none)

private theorem dpvsPairWord_calc (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) {N : ℕ}
    (u : Fin N → P.G₀.Carrier d) (v : Fin N → P.G₁.Carrier d) :
    P.GT.toFamily.cappedAddFold (P.GT.toFamily.elemLenBound d) d (P.GT.encode d 0)
        (((List.ofFn fun i => P.G₀.encode d (u i)).zip
          (List.ofFn fun i => P.G₁.encode d (v i))).map fun p => P.pairEncoded (d, p.1, p.2)) =
      P.GT.encode d (dpvsPair P.toPairingGroupFamily d u v) := by
  have hterms :
      (((List.ofFn fun i => P.G₀.encode d (u i)).zip
          (List.ofFn fun i => P.G₁.encode d (v i))).map fun p => P.pairEncoded (d, p.1, p.2)) =
        (List.ofFn fun i => P.pair d (u i) (v i)).map (P.GT.encode d) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
    simp [P.pairEncoded_encode]
  rw [hterms, P.GT.toFamily.cappedAddFold_eq_encode (P.GT.toFamily.elemLenBound d) d
    (P.GT.toFamily.length_encode_le_elemLenBound d) 0, zero_add, List.sum_ofFn, dpvsPair]

/-- Exact acceptance characterization of `dpvsPairWord`: returns `some out` iff both inputs have
length `N` and are canonical `G₀`/`G₁` encodings of `Fin N` vectors whose componentwise pairing
encodes to `out`. -/
theorem dpvsPairWord_eq_some_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (N : ℕ)
    (uWords vWords : List (List Bool)) (out : List Bool) :
    dpvsPairWord P d N uWords vWords = some out ↔
      ∃ (u : Fin N → P.G₀.Carrier d) (v : Fin N → P.G₁.Carrier d),
        uWords = List.ofFn (fun i => P.G₀.encode d (u i)) ∧
        vWords = List.ofFn (fun i => P.G₁.encode d (v i)) ∧
        out = P.GT.encode d (dpvsPair P.toPairingGroupFamily d u v) := by
  unfold dpvsPairWord
  constructor
  · intro h
    split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨⟨hlu, hlv⟩, hall₀⟩, hall₁⟩
    let u : Fin N → P.G₀.Carrier d := fun i => (P.decode₀ d (uWords.getD i.val [])).getD 0
    let v : Fin N → P.G₁.Carrier d := fun i => (P.decode₁ d (vWords.getD i.val [])).getD 0
    have hu : uWords = List.ofFn fun i => P.G₀.encode d (u i) := by
      refine List.ext_getElem (by simp [hlu]) fun i hi _ => ?_
      have hm : uWords[i] ∈ uWords := List.getElem_mem hi
      simp only [u, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
      have henc := P.toDecodableG₀.encode_decode_getD d uWords[i] (0 : P.G₀.Carrier d)
      change P.G₀.encode d ((P.decode₀ d uWords[i]).getD 0) =
        if P.isElem₀ (d, uWords[i]) then uWords[i] else P.G₀.encode d 0 at henc
      simp only [hall₀ _ hm, ↓reduceIte] at henc
      exact henc.symm
    have hv : vWords = List.ofFn fun i => P.G₁.encode d (v i) := by
      refine List.ext_getElem (by simp [hlv]) fun i hi _ => ?_
      have hm : vWords[i] ∈ vWords := List.getElem_mem hi
      simp only [v, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
      have henc := P.G₁Dec.encode_decode_getD d vWords[i] (0 : P.G₁.Carrier d)
      change P.G₁.encode d ((P.decode₁ d vWords[i]).getD 0) =
        if P.isElem₁ (d, vWords[i]) then vWords[i] else P.G₁.encode d 0 at henc
      simp only [hall₁ _ hm, ↓reduceIte] at henc
      exact henc.symm
    refine ⟨u, v, hu, hv, ?_⟩
    rw [← h, hu, hv, dpvsPairWord_calc]
  · rintro ⟨u, v, rfl, rfl, rfl⟩
    have hcond : ((List.ofFn fun i => P.G₀.encode d (u i)).length == N &&
        (List.ofFn fun i => P.G₁.encode d (v i)).length == N &&
        (List.ofFn fun i => P.G₀.encode d (u i)).all (fun w => P.isElem₀ (d, w)) &&
        (List.ofFn fun i => P.G₁.encode d (v i)).all (fun w => P.isElem₁ (d, w))) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_ofFn, List.all_eq_true, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, true_and]
      exact ⟨fun i => P.toDecodableG₀.isElem_encode d (u i),
        fun i => P.G₁Dec.isElem_encode d (v i)⟩
    simp only [hcond, ↓reduceIte, Option.some.injEq]
    exact dpvsPairWord_calc P d u v

/-- Exact word-level pairing correctness on dual-basis encoded vectors. -/
theorem dpvsPairWord_dualBasis (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) {N : ℕ}
    (B : GL (Fin N) (ZMod (P.G₀.order d))) (u v : Fin N → ZMod (P.G₀.order d)) :
    dpvsPairWord P d N
        (List.ofFn fun i => P.G₀.encode d ((B.val *ᵥ u) i • P.G₀.generator d))
        (List.ofFn fun i => P.G₁.encode d ((dualMat B *ᵥ v) i • P.G₁.generator d)) =
      some (P.GT.encode d (dotProduct u v • P.GT.generator d)) := by
  rw [dpvsPairWord_eq_some_iff]
  exact ⟨_, _, rfl, rfl,
    congrArg (P.GT.encode d) (dpvsPair_dualBasis P.toPairingGroupFamily d B u v).symm⟩

/-! ### DPVS ideal views, word widths, and swap symmetry -/

/-- Encoded DPVS view consisting of group parameters `desc`, a list of left-group encoded vectors,
and a list of right-group encoded vectors. -/
structure DPVSView (F : PrimeOrderGroupFamily) where
  /-- Public group description. -/
  desc : F.Desc
  /-- Encoded left-group vectors `[u_0, ..., u_{Q_u - 1}]`. -/
  leftWords : List (List (List Bool))
  /-- Encoded right-group vectors `[v_0, ..., v_{Q_v - 1}]`. -/
  rightWords : List (List (List Bool))

/-- Framed binary encoding of `DPVSView F`. -/
enc_structure encDPVSView (F : PrimeOrderGroupFamily) : DPVSView F where
  desc : F.encDesc,
  leftWords : encElemMat,
  rightWords : encElemMat

/-- Swap a `F.Companion` and its parent `F` so `F` acts as a companion of `C.toFamily`. -/
abbrev asCompanionOf (F : PrimeOrderGroupFamily) (C : F.Companion) :
    C.toFamily.Companion where
  Carrier := F.Carrier
  addCommGroup := F.addCommGroup
  module := F.module
  generator := F.generator
  card_carrier := F.card_carrier
  generator_ne_zero := F.generator_ne_zero
  encode := F.encode
  encode_injective := F.encode_injective
  add := F.add
  add_encode := F.add_encode
  smul := F.smul
  smul_encode := F.smul_encode
  computableInPolyTime_generator := F.computableInPolyTime_generator
  computableInPolyTime_add := F.computableInPolyTime_add
  computableInPolyTime_smul := F.computableInPolyTime_smul

/-- Swap left and right vector lists in a `DPVSView` across a family/companion swap. -/
@[expose] def DPVSView.swap {F : PrimeOrderGroupFamily} {C : F.Companion}
    (v : DPVSView F) : DPVSView C.toFamily :=
  ⟨v.desc, v.rightWords, v.leftWords⟩

/-- `DPVSView.swap` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_dpvsView_swap (F : PrimeOrderGroupFamily)
    (C : F.Companion) :
    ComputableInPolyTime (DPVSView.swap (F := F) (C := C))
      (encDPVSView F) (encDPVSView C.toFamily) :=
  encDPVSView_mk_polyTime C.toFamily
    (encDPVSView_desc_polyTime F (by realize_ppt))
    (encDPVSView_rightWords_polyTime F (by realize_ppt))
    (encDPVSView_leftWords_polyTime F (by realize_ppt))

/-- Ideal encoded DPVS view for fixed group parameters `d`, basis dimension `N`, randomness slots
`rIdx, sIdx : Fin N`, left vectors `U`, and right vectors `V`: samples exact `B ← Uniform(GL_N)`
and independent uniform `r_i, s_j ∈ ZMod q`, filling coordinate `rIdx` of each `U[i]` with `r_i`
and coordinate `sIdx` of each `V[j]` with `s_j`. -/
@[expose] noncomputable def dpvsIdealView (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) {N : ℕ} (rIdx sIdx : Fin N)
    (U V : List (Fin N → ZMod (F.order d))) : PMF (List Bool) :=
  (PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).bind fun B =>
    (PMF.uniformOfFintype (Fin U.length → ZMod (F.order d))).bind fun r =>
      (PMF.uniformOfFintype (Fin V.length → ZMod (F.order d))).map fun s =>
        encDPVSView F ⟨d,
          List.ofFn fun i : Fin U.length => List.ofFn fun k : Fin N =>
            F.encode d ((B.val *ᵥ Function.update U[i] rIdx (r i)) k • F.generator d),
          List.ofFn fun j : Fin V.length => List.ofFn fun k : Fin N =>
            C.encode d ((dualMat B *ᵥ Function.update V[j] sIdx (s j)) k • C.generator d)⟩

/-- Uniform polynomial bit-width upper bound for `encDPVSView` given description-length bound
`descLen`, basis dimension `N`, and vector counts `qU, qV`. -/
noncomputable def dpvsWordWidth (F : PrimeOrderGroupFamily) (C : F.Companion)
    (descLen N qU qV : ℕ → ℕ) (κ : ℕ) : ℕ :=
  let b₀ := F.exists_length_encode_le.choose *
    (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose
  let b₁ := C.toFamily.exists_length_encode_le.choose *
    (descLen κ + 1) ^ C.toFamily.exists_length_encode_le.choose_spec.choose
  2 * descLen κ + 2 * (qU κ * (2 * (N κ * (2 * b₀ + 1)) + 1)) +
    qV κ * (2 * (N κ * (2 * b₁ + 1)) + 1) + 2

/-- `dpvsWordWidth` is polynomially bounded whenever `descLen`, `N`, `qU`, and `qV` are. -/
theorem polynomiallyBounded_dpvsWordWidth (F : PrimeOrderGroupFamily) (C : F.Companion)
    {descLen N qU qV : ℕ → ℕ}
    (hdesc : PolynomiallyBounded descLen) (hN : PolynomiallyBounded N)
    (hqU : PolynomiallyBounded qU) (hqV : PolynomiallyBounded qV) :
    PolynomiallyBounded (dpvsWordWidth F C descLen N qU qV) := by
  unfold dpvsWordWidth; dsimp only; fun_prop

/-- Bit-length bound on any `DPVSView` whose group words are canonical encodings in `F` and `C`. -/
theorem length_encDPVSView_le (F : PrimeOrderGroupFamily) (C : F.Companion)
    {descLen N qU qV : ℕ → ℕ} {κ : ℕ} (v : DPVSView F)
    (hdesc : (F.encDesc v.desc).length ≤ descLen κ)
    (hLlen : v.leftWords.length ≤ qU κ) (hRlen : v.rightWords.length ≤ qV κ)
    (hLvec : ∀ row ∈ v.leftWords, row.length ≤ N κ ∧ ∀ w ∈ row, w ∈ Set.range (F.encode v.desc))
    (hRvec : ∀ row ∈ v.rightWords, row.length ≤ N κ ∧ ∀ w ∈ row, w ∈ Set.range (C.encode v.desc)) :
    (encDPVSView F v).length ≤ dpvsWordWidth F C descLen N qU qV κ := by
  unfold dpvsWordWidth; dsimp only
  set b₀ := F.exists_length_encode_le.choose *
    (descLen κ + 1) ^ F.exists_length_encode_le.choose_spec.choose
  set b₁ := C.toFamily.exists_length_encode_le.choose *
    (descLen κ + 1) ^ C.toFamily.exists_length_encode_le.choose_spec.choose
  have hle₀ : ∀ g : F.Carrier v.desc, (F.encode v.desc g).length ≤ b₀ := fun g =>
    (F.exists_length_encode_le.choose_spec.choose_spec v.desc g).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdesc 1) _))
  have hle₁ : ∀ g : C.Carrier v.desc, (C.encode v.desc g).length ≤ b₁ := fun g =>
    (C.toFamily.exists_length_encode_le.choose_spec.choose_spec v.desc g).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hdesc 1) _))
  have hL : (encElemMat v.leftWords).length ≤ qU κ * (2 * (N κ * (2 * b₀ + 1)) + 1) :=
    (length_encList_le encElemVec v.leftWords (b := N κ * (2 * b₀ + 1)) fun row hrow => by
      obtain ⟨hrl, hrm⟩ := hLvec row hrow
      exact (length_encList_le encBits row (b := b₀) fun w hw => by
        obtain ⟨g, rfl⟩ := hrm w hw; exact hle₀ g).trans (Nat.mul_le_mul_right _ hrl)).trans
      (Nat.mul_le_mul_right _ hLlen)
  have hR : (encElemMat v.rightWords).length ≤ qV κ * (2 * (N κ * (2 * b₁ + 1)) + 1) :=
    (length_encList_le encElemVec v.rightWords (b := N κ * (2 * b₁ + 1)) fun row hrow => by
      obtain ⟨hrl, hrm⟩ := hRvec row hrow
      exact (length_encList_le encBits row (b := b₁) fun w hw => by
        obtain ⟨g, rfl⟩ := hrm w hw; exact hle₁ g).trans (Nat.mul_le_mul_right _ hrl)).trans
      (Nat.mul_le_mul_right _ hRlen)
  have htot : (encDPVSView F v).length =
      2 * (F.encDesc v.desc).length + 2 * (encElemMat v.leftWords).length +
        (encElemMat v.rightWords).length + 2 := by
    rw [encDPVSView_apply]; enc_len
  omega

/-- Every word in the support of `dpvsIdealView` respects `dpvsWordWidth`. -/
theorem dpvsIdealView_support_le (F : PrimeOrderGroupFamily) (C : F.Companion)
    {descLen N qU qV : ℕ → ℕ} {κ : ℕ} {d : F.Desc}
    (hdesc : (F.encDesc d).length ≤ descLen κ)
    {rIdx sIdx : Fin (N κ)}
    {U V : List (Fin (N κ) → ZMod (F.order d))}
    (hU : U.length ≤ qU κ) (hV : V.length ≤ qV κ) :
    ∀ bs ∈ (dpvsIdealView F C d rIdx sIdx U V).support,
      bs.length ≤ dpvsWordWidth F C descLen N qU qV κ := by
  intro bs hbs
  supp_cases hbs [dpvsIdealView] with ⟨B, r, s, rfl⟩
  refine length_encDPVSView_le F C _ hdesc (by simpa using hU) (by simpa using hV) ?_ ?_
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by simp, fun w hw => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw; exact ⟨_, rfl⟩
  · intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by simp, fun w hw => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw; exact ⟨_, rfl⟩

/-- **Information-theoretic basis-change invariance**: applying an invertible matrix `T` on the
left vectors and `dualMat T` on the right vectors preserves `dpvsIdealView` whenever `T` fixes the
randomness coordinates `rIdx` and `sIdx` on the vectors in `U` and `V`. -/
theorem dpvsIdealView_basis_change (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) {N : ℕ} (rIdx sIdx : Fin N) (T : GL (Fin N) (ZMod (F.order d)))
    (U V : List (Fin N → ZMod (F.order d)))
    (hTr : ∀ u ∈ U, ∀ (a : ZMod (F.order d)),
      T.val *ᵥ Function.update u rIdx a = Function.update (T.val *ᵥ u) rIdx a)
    (hTs : ∀ v ∈ V, ∀ (b : ZMod (F.order d)),
      dualMat T *ᵥ Function.update v sIdx b = Function.update (dualMat T *ᵥ v) sIdx b) :
    dpvsIdealView F C d rIdx sIdx (U.map (T.val *ᵥ ·)) (V.map (dualMat T *ᵥ ·)) =
      dpvsIdealView F C d rIdx sIdx U V := by
  unfold dpvsIdealView
  relabel_uniform (Equiv.mulRight T)
  relabel_uniform (Equiv.arrowCongr (finCongr (List.length_map _)) (Equiv.refl _))
  relabel_uniform (Equiv.arrowCongr (finCongr (List.length_map _)) (Equiv.refl _))
  congr 1; congr 1
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_ofFn, List.length_map] at hi
    simp only [List.getElem_ofFn]
    refine List.ofFn_inj.mpr (funext fun k => ?_)
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, finCongr_symm, finCongr_apply,
      Equiv.refl_apply, Equiv.coe_mulRight, Units.val_mul, ← Matrix.mulVec_mulVec,
      Fin.getElem_fin, List.getElem_map, Fin.cast_mk, hTr U[i] (List.getElem_mem hi)]
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_ofFn, List.length_map] at hj
    simp only [List.getElem_ofFn]
    refine List.ofFn_inj.mpr (funext fun k => ?_)
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, finCongr_symm, finCongr_apply,
      Equiv.refl_apply, Equiv.coe_mulRight, dualMat_mul, ← Matrix.mulVec_mulVec,
      Fin.getElem_fin, List.getElem_map, Fin.cast_mk, hTs V[j] (List.getElem_mem hj)]

/-- Swapping left and right groups relates `dpvsIdealView F C` to `dpvsIdealView C.toFamily` via
`DPVSView.swap` (relabeling `B ↦ dualGL B`). -/
theorem dpvsIdealView_swap (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) {N : ℕ} (rIdx sIdx : Fin N)
    (U V : List (Fin N → ZMod (F.order d))) :
    dpvsIdealView F C d rIdx sIdx U V =
      ((PMF.uniformOfFintype (GL (Fin N) (ZMod (F.order d)))).bind fun B =>
        (PMF.uniformOfFintype (Fin V.length → ZMod (F.order d))).bind fun s =>
          (PMF.uniformOfFintype (Fin U.length → ZMod (F.order d))).map fun r =>
            (⟨d,
              List.ofFn fun j : Fin V.length => List.ofFn fun k : Fin N =>
                C.encode d ((B.val *ᵥ Function.update V[j] sIdx (s j)) k • C.generator d),
              List.ofFn fun i : Fin U.length => List.ofFn fun k : Fin N =>
                F.encode d ((dualMat B *ᵥ Function.update U[i] rIdx (r i)) k • F.generator d)⟩ :
              DPVSView C.toFamily)).map
        fun v => encDPVSView F (DPVSView.swap (F := C.toFamily) (C := asCompanionOf F C) v) := by
  unfold dpvsIdealView
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, DPVSView.swap]
  relabel_uniform ← (dualGLEquiv (F.order d) N)
  simp only [PMF.map]
  rw [PMF.bind_comm]
  simp only [Function.comp_def, dualGLEquiv, Equiv.coe_fn_mk, dualGL_val, dualMat_dualGL]


/-- Setup-averaged ideal DPVS word ensemble for canonical `List ℕ` vectors `U` and `V`. -/
@[expose] noncomputable def dpvsIdealEnsemble (F : PrimeOrderGroupFamily) (C : F.Companion)
    (setup : ℕ → PMF F.Desc) (κ : ℕ) {N : ℕ} (rIdx sIdx : Fin N)
    (U V : List (List ℕ)) : PMF (List Bool) :=
  (setup κ).bind fun d =>
    dpvsIdealView F C d rIdx sIdx
      (U.map (toZModVec (F.order d) N)) (V.map (toZModVec (F.order d) N))

/-- Every word in the support of `dpvsIdealEnsemble` respects `dpvsWordWidth` whenever every
group description in the support of `setup κ` respects `descLen κ`. -/
theorem dpvsIdealEnsemble_length_le (F : PrimeOrderGroupFamily) (C : F.Companion)
    (setup : ℕ → PMF F.Desc) {descLen N qU qV : ℕ → ℕ} {κ : ℕ}
    (hdesc : ∀ d ∈ (setup κ).support, (F.encDesc d).length ≤ descLen κ)
    {rIdx sIdx : Fin (N κ)} {U V : List (List ℕ)}
    (hU : U.length ≤ qU κ) (hV : V.length ≤ qV κ) :
    ∀ bs ∈ (dpvsIdealEnsemble F C setup κ rIdx sIdx U V).support,
      bs.length ≤ dpvsWordWidth F C descLen N qU qV κ := by
  intro bs hbs
  supp_cases hbs [dpvsIdealEnsemble] with ⟨d, hd, hbs'⟩
  exact dpvsIdealView_support_le F C (hdesc d hd) (by simpa using hU) (by simpa using hV) bs hbs'

/-! ### Zero-padding and polynomial-time rank-`≤ ℓ` matrix factorization over `ZMod q` -/

/-- Truncate or zero-pad a `List ℕ` to exact length `n`. -/
@[expose] def padZero (n : ℕ) (v : List ℕ) : List ℕ :=
  (List.range n).map fun i => v.getD i 0

/-- Length of `padZero n v`. -/
@[simp, scoped grind =]
theorem length_padZero (n : ℕ) (v : List ℕ) : (padZero n v).length = n := by
  simp [padZero]

/-- Entry access for `padZero n v` at `i < n`. -/
theorem getElem_padZero {n i : ℕ} (v : List ℕ) (hi : i < (padZero n v).length) :
    (padZero n v)[i] = v.getD i 0 := by
  simp [padZero]

/-- `padZero n` preserves `toZModVec q n`. -/
@[simp, scoped grind =]
theorem toZModVec_padZero (q n : ℕ) (v : List ℕ) :
    toZModVec q n (padZero n v) = toZModVec q n v := by
  funext i
  simp [toZModVec_apply, padZero, List.getD_eq_getElem?_getD, i.isLt]

/-- `padZero` is uniformly computable in polynomial time (unary `n`). -/
@[fun_prop] theorem computableInPolyTime_padZero {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {v : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hv : ComputableInPolyTime v encIn (encList encNat)) :
    ComputableInPolyTime (fun a => padZero (n a) (v a)) encIn (encList encNat) :=
  ComputableInPolyTime.mapWith
    (by realize_ppt : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encProd (encList encNat) encUnary) encNat)
    hv (ComputableInPolyTime.unary_range' hn)

/-- Canonical reduced-residue `(2 * ℓ + 2)`-dimensional two-slot vector `(a mod q, b mod q, 0, 0)`.
-/
@[expose] def slotVec (q ℓ : ℕ) (a b : List ℕ) : List ℕ :=
  (padZero ℓ a).map (· % q) ++ (padZero ℓ b).map (· % q) ++ [0, 0]

/-- Entrywise modular negation of a zero-padded `ℓ`-dimensional vector modulo `q`. -/
@[expose] def negVec (q ℓ : ℕ) (a : List ℕ) : List ℕ :=
  (padZero ℓ a).map (negModNat q)

/-- Length of `slotVec q ℓ a b` is `2 * ℓ + 2`. -/
@[simp, scoped grind =]
theorem length_slotVec (q ℓ : ℕ) (a b : List ℕ) : (slotVec q ℓ a b).length = 2 * ℓ + 2 := by
  simp [slotVec]; omega

/-- For `0 < q`, every entry of `slotVec q ℓ a b` is strictly less than `q`. -/
theorem slotVec_mem_lt {q : ℕ} (hq : 0 < q) (ℓ : ℕ) (a b : List ℕ) :
    ∀ x ∈ slotVec q ℓ a b, x < q := by
  intro x hx
  simp only [slotVec, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl)
  · exact Nat.mod_lt _ hq
  · exact Nat.mod_lt _ hq
  · exact hq
  · exact hq

private theorem getD_slotVec (q ℓ : ℕ) (a b : List ℕ) (i : ℕ) :
    (slotVec q ℓ a b).getD i 0 =
      if i < ℓ then a.getD i 0 % q
      else if i < 2 * ℓ then b.getD (i - ℓ) 0 % q
      else 0 := by
  simp only [slotVec, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_append, List.length_map, length_padZero]
  by_cases h1 : i < ℓ
  · have hlt : i < ℓ + ℓ := by omega
    simp [h1, hlt, padZero]
  · by_cases h2 : i < 2 * ℓ
    · have hlt : i < ℓ + ℓ := by omega
      have hsub : i - ℓ < ℓ := by omega
      simp [h1, h2, hlt, padZero, hsub]
    · have hge : ¬ i < ℓ + ℓ := by omega
      by_cases h0 : i - (ℓ + ℓ) = 0
      · simp [h1, h2, hge, h0]
      · by_cases h1' : i - (ℓ + ℓ) = 1
        · simp [h1, h2, hge, h1']
        · have hge2 : ([0, 0] : List ℕ).length ≤ i - (ℓ + ℓ) := by simp; omega
          simp [h1, h2, hge, List.getElem?_eq_none hge2]

/-- Coordinatewise semantics of `toZModVec q (2 * ℓ + 2) (slotVec q ℓ a b)`. -/
theorem toZModVec_slotVec_apply (q ℓ : ℕ) (a b : List ℕ) (i : Fin (2 * ℓ + 2)) :
    toZModVec q (2 * ℓ + 2) (slotVec q ℓ a b) i =
      if i.val < ℓ then (a.getD i.val 0 : ZMod q)
      else if i.val < 2 * ℓ then (b.getD (i.val - ℓ) 0 : ZMod q)
      else 0 := by
  rw [toZModVec_apply, getD_slotVec]
  split_ifs <;> simp

/-- `negVec q ℓ a` represents `-toZModVec q ℓ a` in `ZMod q`. -/
theorem toZModVec_negVec {q : ℕ} [NeZero q] (ℓ : ℕ) (a : List ℕ) :
    toZModVec q ℓ (negVec q ℓ a) = -toZModVec q ℓ a := by
  funext i
  simp only [Pi.neg_apply, toZModVec_apply, negVec, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [i.isLt] : i.val < (padZero ℓ a).length),
    Option.map_some, Option.getD_some, getElem_padZero, negModNat_natCast]

/-- Slot `2 * ℓ` of any two-slot vector `slotVec q ℓ a b` vanishes in `ZMod q`. -/
theorem toZModVec_slotVec_last_left (q ℓ : ℕ) (a b : List ℕ) :
    toZModVec q (2 * ℓ + 2) (slotVec q ℓ a b) ⟨2 * ℓ, by omega⟩ = 0 := by
  rw [toZModVec_slotVec_apply]; simp [show ¬ 2 * ℓ < ℓ by omega]

/-- Slot `2 * ℓ + 1` of any two-slot vector `slotVec q ℓ a b` vanishes in `ZMod q`. -/
theorem toZModVec_slotVec_last_right (q ℓ : ℕ) (a b : List ℕ) :
    toZModVec q (2 * ℓ + 2) (slotVec q ℓ a b) ⟨2 * ℓ + 1, by omega⟩ = 0 := by
  rw [toZModVec_slotVec_apply]
  simp [show ¬ 2 * ℓ + 1 < ℓ by omega, show ¬ 2 * ℓ + 1 < 2 * ℓ by omega]

/-- Encoding a modular matrix-vector product `matVecMulMod (F.order d) (ofZModMat M) v` in the
exponent of `F.generator d` matches `M *ᵥ toZModVec (F.order d) N v`. -/
theorem encode_matVecMulMod_ofZModMat {F : PrimeOrderGroupFamily} (d : F.Desc) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) (ZMod (F.order d))) (v : List ℕ) :
    (matVecMulMod (F.order d) (ofZModMat M) v).map
        (fun c => F.smul (d, c, F.encode d (F.generator d))) =
      List.ofFn fun i : Fin N =>
        F.encode d ((M *ᵥ toZModVec (F.order d) N v) i • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [matVecMulMod_ofZModMat M v, zmodVecToNatList, List.map_ofFn]
  exact List.ofFn_inj.mpr (funext fun i => by simp [F.smul_encode])

/-- Row-wise hybrid prefix-suffix splice `B.take k ++ A.drop k` for step-by-step DPVS shift
hybrids. -/
@[expose] def dpvsMixRows (A B : List (List ℕ)) (k : ℕ) : List (List ℕ) :=
  B.take k ++ A.drop k

/-- Length preservation of `dpvsMixRows`. -/
theorem length_dpvsMixRows {m k : ℕ} {A B : List (List ℕ)}
    (hA : A.length = m) (hB : B.length = m) : (dpvsMixRows A B k).length = m := by
  simp only [dpvsMixRows, List.length_append, List.length_take, List.length_drop, hA, hB]
  omega

/-- Every row of `dpvsMixRows A B k` belongs to `A` or `B`. -/
theorem mem_dpvsMixRows {A B : List (List ℕ)} {k : ℕ} {x : List ℕ} (hx : x ∈ dpvsMixRows A B k) :
    x ∈ A ∨ x ∈ B := by
  rcases List.mem_append.mp hx with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl (List.mem_of_mem_drop h)

/-- Single-step coordinate transition of `dpvsMixRows`: advancing `k` to `k + 1` shifts only row
`k` by `δ` in `ZMod q`. -/
theorem toZModVec_dpvsMixRows_step {q N m k : ℕ} {A B : List (List ℕ)} {δ : List ℕ}
    (hB : k < B.length) (hk : k < m)
    (hshift : toZModVec q N (B.getD k []) = toZModVec q N (A.getD k []) + toZModVec q N δ) :
    ∀ i : Fin m,
      toZModVec q N ((dpvsMixRows A B (k + 1)).getD i.val []) =
        toZModVec q N ((dpvsMixRows A B k).getD i.val []) +
          if i = ⟨k, hk⟩ then toZModVec q N δ else 0 := by
  intro i
  have hget (t : ℕ) (ht : t ≤ B.length) (j : ℕ) :
      (dpvsMixRows A B t).getD j [] = if j < t then B.getD j [] else A.getD j [] := by
    simp only [dpvsMixRows, List.getD_eq_getElem?_getD]
    by_cases hjt : j < t
    · rw [List.getElem?_append_left (by simp [Nat.min_eq_left ht, hjt]),
        List.getElem?_take_of_lt hjt, ite_eq_left hjt]
    · rw [List.getElem?_append_right (by simp [Nat.min_eq_left ht]; omega),
        List.length_take, Nat.min_eq_left ht, List.getElem?_drop,
        Nat.add_sub_of_le (Nat.le_of_not_lt hjt), ite_eq_right hjt]
  rw [hget (k + 1) hB i.val, hget k hB.le i.val]
  by_cases hik : i = ⟨k, hk⟩
  · subst hik
    rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]
    exact hshift
  · have hne : i.val ≠ k := fun h => hik (Fin.ext h)
    by_cases hlt : i.val < k
    · simp [hik, hlt, show i.val < k + 1 by omega]
    · simp [hik, hlt, show ¬ i.val < k + 1 by omega]

/-- Inner product of two two-slot vectors splits as the sum of the two `ℓ`-dimensional inner
products. -/
theorem dotProduct_slotVec (q ℓ : ℕ) (a₁ b₁ a₂ b₂ : List ℕ) :
    dotProduct (toZModVec q (2 * ℓ + 2) (slotVec q ℓ a₁ b₁))
        (toZModVec q (2 * ℓ + 2) (slotVec q ℓ a₂ b₂)) =
      dotProduct (toZModVec q ℓ a₁) (toZModVec q ℓ a₂) +
        dotProduct (toZModVec q ℓ b₁) (toZModVec q ℓ b₂) := by
  have hterm (i : Fin (2 * ℓ + 2)) :
      toZModVec q (2 * ℓ + 2) (slotVec q ℓ a₁ b₁) i *
        toZModVec q (2 * ℓ + 2) (slotVec q ℓ a₂ b₂) i =
      (if i.val < ℓ then (a₁.getD i.val 0 : ZMod q) * (a₂.getD i.val 0 : ZMod q) else 0) +
      (if ℓ ≤ i.val ∧ i.val < 2 * ℓ then
        (b₁.getD (i.val - ℓ) 0 : ZMod q) * (b₂.getD (i.val - ℓ) 0 : ZMod q) else 0) := by
    rw [toZModVec_slotVec_apply, toZModVec_slotVec_apply]
    by_cases h1 : i.val < ℓ
    · simp [h1, show ¬ (ℓ ≤ i.val ∧ i.val < 2 * ℓ) by omega]
    · by_cases h2 : i.val < 2 * ℓ
      · simp [h1, h2, show ℓ ≤ i.val ∧ i.val < 2 * ℓ by omega]
      · simp [h1, h2]
  simp only [dotProduct, hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · symm
    refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨j.val, by omega⟩ : Fin (2 * ℓ + 2)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ => by simp [toZModVec_apply]
  · symm
    refine Finset.sum_bij (fun (j : Fin ℓ) _ => (⟨j.val + ℓ, by omega⟩ : Fin (2 * ℓ + 2)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun i hi => ⟨⟨i.val - ℓ, by have h := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have h := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
      fun j _ => by simp [toZModVec_apply]

/-- Swapping the two `ℓ`-dimensional slots of `slotVec` preserves `dpvsIdealView` identically via
the orthogonal involution `slotSwapGL`. -/
theorem dpvsIdealView_slotSwap (F : PrimeOrderGroupFamily) (C : F.Companion)
    (d : F.Desc) (q ℓ : ℕ) (X Y : List (List ℕ)) :
    dpvsIdealView F C d ⟨2 * ℓ, by omega⟩ ⟨2 * ℓ + 1, by omega⟩
        ((X.map fun x => slotVec q ℓ [] x).map (toZModVec (F.order d) (2 * ℓ + 2)))
        ((Y.map fun y => slotVec q ℓ [] y).map (toZModVec (F.order d) (2 * ℓ + 2))) =
      dpvsIdealView F C d ⟨2 * ℓ, by omega⟩ ⟨2 * ℓ + 1, by omega⟩
        ((X.map fun x => slotVec q ℓ x []).map (toZModVec (F.order d) (2 * ℓ + 2)))
        ((Y.map fun y => slotVec q ℓ y []).map (toZModVec (F.order d) (2 * ℓ + 2))) := by
  have hfixR : slotSwapPerm ℓ ⟨2 * ℓ, by omega⟩ = ⟨2 * ℓ, by omega⟩ := by
    ext; dsimp [slotSwapPerm]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hfixS : slotSwapPerm ℓ ⟨2 * ℓ + 1, by omega⟩ = ⟨2 * ℓ + 1, by omega⟩ := by
    ext; dsimp [slotSwapPerm]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hmap (Z : List (List ℕ)) :
      (Z.map fun z => slotVec q ℓ [] z).map (toZModVec (F.order d) (2 * ℓ + 2)) =
      ((Z.map fun z => slotVec q ℓ z []).map (toZModVec (F.order d) (2 * ℓ + 2))).map
        ((slotSwapGL (F.order d) ℓ).val *ᵥ ·) := by
    simp only [List.map_map]
    refine List.map_congr_left fun z _ => funext fun i => ?_
    simp only [Function.comp_apply, slotSwapGL_mulVec, toZModVec_apply, getD_slotVec,
      slotSwapPerm, Equiv.coe_fn_mk]
    by_cases h1 : i.val < ℓ
    · simp [h1, show ¬ i.val + ℓ < ℓ by omega, show i.val + ℓ < 2 * ℓ by omega]
    · by_cases h2 : i.val < 2 * ℓ
      · simp [h1, h2, show i.val - ℓ < ℓ by omega]
      · simp [h1, h2]
  rw [hmap X, hmap Y]
  simpa only [dualMat_slotSwapGL] using
    dpvsIdealView_basis_change F C d ⟨2 * ℓ, by omega⟩ ⟨2 * ℓ + 1, by omega⟩
      (slotSwapGL (F.order d) ℓ) _ _
      (fun u _ a => slotSwapGL_mulVec_update_fixed _ ℓ u hfixR a)
      (fun v _ b => by rw [dualMat_slotSwapGL]; exact slotSwapGL_mulVec_update_fixed _ ℓ v hfixS b)

/-- Swapping the two `ℓ`-dimensional slots of `slotVec` preserves `dpvsIdealEnsemble`
identically. -/
theorem dpvsIdealEnsemble_slotSwap (F : PrimeOrderGroupFamily) (C : F.Companion)
    (setup : ℕ → PMF F.Desc) {κ q ℓ : ℕ} (X Y : List (List ℕ)) :
    dpvsIdealEnsemble F C setup κ
        (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 2)) ⟨2 * ℓ + 1, by omega⟩
        (X.map fun x => slotVec q ℓ [] x) (Y.map fun y => slotVec q ℓ [] y) =
      dpvsIdealEnsemble F C setup κ
        (⟨2 * ℓ, by omega⟩ : Fin (2 * ℓ + 2)) ⟨2 * ℓ + 1, by omega⟩
        (X.map fun x => slotVec q ℓ x []) (Y.map fun y => slotVec q ℓ y []) := by
  ext bs
  simp only [dpvsIdealEnsemble, PMF.bind_apply]
  exact tsum_congr fun d => by rw [dpvsIdealView_slotSwap]

/-- Exact `X.length × Y.length` inner-product matrix `M[i][j] = ⟨X[i], Y[j]⟩ mod q` in dimension
`ℓ`. -/
@[expose] def innerProdMatrix (q ℓ : ℕ) (X Y : List (List ℕ)) : List (List ℕ) :=
  X.map fun x => Y.map fun y => dotProductNat q (padZero ℓ x) (padZero ℓ y)

/-- Record the pivot-reduction coefficients of `v` against a `PivotBasis` `B` modulo `q`. -/
@[expose] def reduceCoeffs (q : ℕ) (B : PivotBasis) (v : List ℕ) : List ℕ :=
  (B.foldl (fun state pr =>
    let c := state.1.getD pr.index 0
    (subScaledMod q c state.1 pr.row, state.2 ++ [c])) (modVec q v, [])).2

/-- Executable polynomial-time rank-`≤ ℓ` matrix factorization over `ZMod q`: given a `qK × qC`
matrix `M`, builds a pivot basis `B` of the row space of `M` and outputs `(X', Y')` of dimensions
`qK × ℓ` and `qC × ℓ` such that `⟨X'[i], Y'[j]⟩ = M[i][j]` whenever `rank(M) ≤ ℓ`. -/
@[expose] def factorInnerProdMatrix (q ℓ qC : ℕ) (M : List (List ℕ)) :
    List (List ℕ) × List (List ℕ) :=
  let B := vecListInsert q [] M
  let X' := M.map fun r => padZero ℓ (reduceCoeffs q B r)
  let Y' := (List.range qC).map fun j => padZero ℓ (B.map fun pr => pr.row.getD j 0)
  (X', Y')

private theorem dotProductNat_padZero (q ℓ : ℕ) (x y : List ℕ) :
    (dotProductNat q (padZero ℓ x) (padZero ℓ y) : ZMod q) =
      dotProduct (toZModVec q ℓ x) (toZModVec q ℓ y) := by
  rw [dotProductNat_cast]
  have hzip : (padZero ℓ x).zip (padZero ℓ y) =
      List.ofFn fun t : Fin ℓ => (x.getD t.val 0, y.getD t.val 0) :=
    List.ext_getElem (by simp) fun t ht _ => by
      simp only [List.length_zip, length_padZero, min_self] at ht
      simp [getElem_padZero]
  rw [hzip, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun t _ => by simp [toZModVec_apply]

private theorem foldl_reduceCoeffs_spec {q N : ℕ} (hq : 0 < q) (B : PivotBasis)
    (hB : ∀ pr ∈ B, pr.row.length = N) (cur cs : List ℕ) (hcur : cur.length = N) :
    let res := B.foldl (fun state pr =>
      let c := state.1.getD pr.index 0
      (subScaledMod q c state.1 pr.row, state.2 ++ [c])) (cur, cs)
    res.1 = B.foldl (fun c pr => subScaledMod q (c.getD pr.index 0) c pr.row) cur ∧
    res.2.length = cs.length + B.length ∧
    (∀ k < cs.length, res.2.getD k 0 = cs.getD k 0) ∧
    toZModVec q N res.1 + ∑ t : Fin B.length,
      (res.2.getD (cs.length + t.val) 0 : ZMod q) • toZModVec q N B[t].row =
      toZModVec q N cur := by
  induction B generalizing cur cs with
  | nil => exact ⟨rfl, by simp, fun _ _ => rfl, by simp⟩
  | cons pr B ih =>
    let step : List ℕ × List ℕ → PivotRow → List ℕ × List ℕ := fun state pr =>
      let c := state.1.getD pr.index 0
      (subScaledMod q c state.1 pr.row, state.2 ++ [c])
    have hprLen : pr.row.length = N := hB pr (List.mem_cons_self ..)
    let c₀ := cur.getD pr.index 0
    have hcur₁ : (subScaledMod q c₀ cur pr.row).length = N := by
      rw [subScaledMod_length, hcur, hprLen, min_self]
    have hstep := ih (fun r hr => hB r (List.mem_cons_of_mem _ hr))
      (subScaledMod q c₀ cur pr.row) (cs ++ [c₀]) hcur₁
    refine ⟨hstep.1, by rw [List.foldl_cons, hstep.2.1, List.length_append, List.length_singleton,
      List.length_cons]; omega, fun k hk => ?_, ?_⟩
    · have hk' : k < (cs ++ [c₀]).length := by simp; omega
      rw [List.foldl_cons, hstep.2.2.1 k hk']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
    · change toZModVec q N _ + ∑ t : Fin (B.length + 1), _ = _
      rw [List.foldl_cons, Fin.sum_univ_succ]
      have h0 : (B.foldl step (subScaledMod q c₀ cur pr.row, cs ++ [c₀])).2.getD cs.length 0 =
          c₀ := by
        rw [hstep.2.2.1 cs.length (by simp)]
        simp [List.getD_eq_getElem?_getD]
      have htail : ∑ t : Fin B.length,
          ((B.foldl step (subScaledMod q c₀ cur pr.row, cs ++ [c₀])).2.getD
            (cs.length + t.succ.val) 0 : ZMod q) • toZModVec q N (pr :: B)[t.succ].row =
          ∑ t : Fin B.length,
            ((B.foldl step (subScaledMod q c₀ cur pr.row, cs ++ [c₀])).2.getD
              ((cs ++ [c₀]).length + t.val) 0 : ZMod q) • toZModVec q N B[t].row :=
        Finset.sum_congr rfl fun t _ => by
          have hidx : cs.length + t.succ.val = (cs ++ [c₀]).length + t.val := by simp; omega
          simp only [hidx]; rfl
      change toZModVec q N (B.foldl step _).1 +
          (((B.foldl step _).2.getD (cs.length + (0 : Fin (B.length + 1)).val) 0 : ZMod q) •
            toZModVec q N pr.row + _) = _
      rw [Fin.val_zero, add_zero, h0, htail, add_left_comm, hstep.2.2.2,
        toZModVec_subScaledMod hq c₀ hcur hprLen, add_sub_cancel]

/-- Whenever `v` has length at least `N` and lies in `spanOfBasis q N B`, `reduceCoeffs q B v`
gives exact coordinates of `toZModVec q N v` in the pivot basis `B`. -/
theorem reduceCoeffs_spec {q N : ℕ} {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis q N B) (hv : N ≤ v.length)
    (hmem : toZModVec q N v ∈ spanOfBasis q N B) :
    (reduceCoeffs q B v).length = B.length ∧
      ∑ t : Fin B.length, ((reduceCoeffs q B v).getD t.val 0 : ZMod q) • toZModVec q N B[t].row =
        toZModVec q N v := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · cases B with
    | nil =>
      rw [spanOfBasis_nil, Submodule.mem_bot] at hmem
      simp [reduceCoeffs, hmem]
    | cons pr B' =>
      obtain ⟨hidx, hlen, hlt, _⟩ := hB.1 pr (List.mem_cons_self ..)
      exact absurd (hlt _ (List.getElem_mem (hlen.symm ▸ hidx))) (Nat.not_lt_zero _)
  · have hBlen : ∀ pr ∈ B, pr.row.length = N := fun pr hpr => (hB.1 pr hpr).2.1
    have htakeVec : toZModVec q N (v.take N) = toZModVec q N v := funext fun i => by
      simp [toZModVec_apply, List.getD_eq_getElem?_getD, i.isLt]
    have hrcEq : reduceCoeffs q B v = reduceCoeffs q B (v.take N) := by
      cases B with
      | nil => rfl
      | cons pr B' =>
        obtain ⟨hidx, hlen, _, _⟩ := hB.1 pr (List.mem_cons_self ..)
        have hc : (modVec q v).getD pr.index 0 = (modVec q (v.take N)).getD pr.index 0 := by
          rw [modVec_getD, modVec_getD]
          simp [List.getD_eq_getElem?_getD, hidx]
        have hzip : (modVec q v).zip pr.row = (modVec q (v.take N)).zip pr.row := by
          refine List.ext_getElem (by simp [modVec_length, hlen, hv]) fun i hi _ => ?_
          simp only [List.length_zip, modVec_length, hlen, Nat.min_eq_right hv] at hi
          simp [modVec]
        simp only [reduceCoeffs, List.foldl_cons, hc, subScaledMod, hzip]
    have hvTake : (v.take N).length = N := by simp [hv]
    rw [hrcEq, ← htakeVec]
    have hsp := foldl_reduceCoeffs_spec hq B hBlen (modVec q (v.take N)) []
      (by rw [modVec_length, hvTake])
    have hin : inSpanBool q B (v.take N) = true :=
      (inSpanBool_eq_true_iff hq hB hvTake).mpr (htakeVec.symm ▸ hmem)
    have hall : ∀ x ∈ reduceVec q B (v.take N), x = 0 :=
      (firstNonzero_eq_none_iff _).mp (Option.isNone_iff_eq_none.mp hin)
    have hrem0 : toZModVec q N (reduceVec q B (v.take N)) = 0 := funext fun i => by
      have hi : i.val < (reduceVec q B (v.take N)).length := by
        rw [reduceVec_length (p := q) hBlen hvTake]; exact i.isLt
      rw [toZModVec_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, hall _ (List.getElem_mem _), Nat.cast_zero, Pi.zero_apply]
    refine ⟨by simpa [reduceCoeffs] using hsp.2.1, ?_⟩
    have hsum := hsp.2.2.2
    rw [hsp.1] at hsum
    change toZModVec q N (reduceVec q B (v.take N)) +
        ∑ t : Fin B.length, ((reduceCoeffs q B (v.take N)).getD (0 + t.val) 0 : ZMod q) •
          toZModVec q N B[t].row = toZModVec q N (modVec q (v.take N)) at hsum
    simpa only [hrem0, zero_add, toZModVec_modVec] using hsum

private theorem innerProdMatrix_basis_length_le {q ℓ : ℕ} [Fact q.Prime] (X Y : List (List ℕ)) :
    let M := innerProdMatrix q ℓ X Y
    let B := vecListInsert q [] M
    IsPivotBasis q Y.length B ∧
      spanOfBasis q Y.length B =
        Submodule.span (ZMod q) { w | ∃ r ∈ M, w = toZModVec q Y.length r } ∧
      B.length ≤ ℓ := by
  intro M B
  have hq : q.Prime := Fact.out
  have hMrow : ∀ r ∈ M, r.length = Y.length := fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; simp
  have hB : IsPivotBasis q Y.length B :=
    isPivotBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩ hMrow
  have hSpan : spanOfBasis q Y.length B =
      Submodule.span (ZMod q) { w | ∃ r ∈ M, w = toZModVec q Y.length r } := by
    simpa [B, spanOfBasis_nil] using
      spanOfBasis_vecListInsert hq ⟨by simp, List.Pairwise.nil⟩ hMrow
  let T : (Fin ℓ → ZMod q) →ₗ[ZMod q] (Fin Y.length → ZMod q) :=
    { toFun := fun u j => dotProduct u (toZModVec q ℓ (Y.getD j.val []))
      map_add' := fun u v => funext fun j => add_dotProduct u v _
      map_smul' := fun c u => funext fun j => smul_dotProduct c u _ }
  have hle : spanOfBasis q Y.length B ≤ LinearMap.range T := by
    rw [hSpan, Submodule.span_le]
    rintro w ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    refine ⟨toZModVec q ℓ x, funext fun j => ?_⟩
    simp [T, toZModVec_apply, List.getD_eq_getElem?_getD, dotProductNat_padZero]
  have hBlen : B.length ≤ ℓ := by
    calc B.length = Module.finrank (ZMod q) (spanOfBasis q Y.length B) :=
          (finrank_spanOfBasis hB).symm
      _ ≤ Module.finrank (ZMod q) (LinearMap.range T) := Submodule.finrank_mono hle
      _ ≤ Module.finrank (ZMod q) (Fin ℓ → ZMod q) := LinearMap.finrank_range_le T
      _ = ℓ := by simp
  exact ⟨hB, hSpan, hBlen⟩

/-- **Exact rank-`≤ ℓ` factorization theorem**: for any prime `q` and inner-product matrix
`M = innerProdMatrix q ℓ X Y` of `ℓ`-dimensional vectors `X, Y`, `factorInnerProdMatrix`
produces `(X', Y')` of exact counts `(X.length, Y.length)` realizing the exact same inner products
modulo `q`. -/
theorem factorInnerProdMatrix_spec {q ℓ : ℕ} [Fact q.Prime] (X Y : List (List ℕ)) :
    let M := innerProdMatrix q ℓ X Y
    let p := factorInnerProdMatrix q ℓ Y.length M
    p.1.length = X.length ∧ p.2.length = Y.length ∧
      (∀ i : Fin X.length, ∀ j : Fin Y.length,
        dotProduct (toZModVec q ℓ (p.1.getD i.val [])) (toZModVec q ℓ (p.2.getD j.val [])) =
          dotProduct (toZModVec q ℓ (X.getD i.val [])) (toZModVec q ℓ (Y.getD j.val []))) := by
  intro M p
  have hMlen : M.length = X.length := by simp [M, innerProdMatrix]
  have hMrow : ∀ r ∈ M, r.length = Y.length := fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩; simp
  set B := vecListInsert q [] M
  obtain ⟨hB, hSpan, hBlenLe⟩ := innerProdMatrix_basis_length_le (q := q) (ℓ := ℓ) X Y
  change B.length ≤ ℓ at hBlenLe
  refine ⟨by simp [p, factorInnerProdMatrix, hMlen], by simp [p, factorInnerProdMatrix],
    fun i j => ?_⟩
  have hiM : i.val < M.length := hMlen.symm ▸ i.isLt
  have hMiMem : M[i.val]'hiM ∈ M := List.getElem_mem hiM
  have hrc := reduceCoeffs_spec hB (hMrow _ hMiMem).ge
    (hSpan.symm ▸ Submodule.subset_span ⟨_, hMiMem, rfl⟩)
  have hp1 : p.1.getD i.val [] = padZero ℓ (reduceCoeffs q B (M[i.val]'hiM)) := by
    simp [p, factorInnerProdMatrix, B, List.getD_eq_getElem?_getD, hiM]
  have hp2 : p.2.getD j.val [] = padZero ℓ (B.map fun pr => pr.row.getD j.val 0) := by
    simp [p, factorInnerProdMatrix, B, List.getD_eq_getElem?_getD, j.isLt]
  have hterm (t : Fin ℓ) :
      toZModVec q ℓ (p.1.getD i.val []) t * toZModVec q ℓ (p.2.getD j.val []) t =
      if t.val < B.length then
        ((reduceCoeffs q B (M[i.val]'hiM)).getD t.val 0 : ZMod q) *
          (((B.getD t.val default).row.getD j.val 0 : ℕ) : ZMod q)
      else 0 := by
    rw [hp1, hp2, toZModVec_padZero, toZModVec_padZero, toZModVec_apply, toZModVec_apply]
    by_cases ht : t.val < B.length
    · simp [ht, List.getD_eq_getElem?_getD]
    · have hge : (B.map fun pr => pr.row.getD j.val 0).length ≤ t.val := by
        simp only [List.length_map]; omega
      rw [ite_eq_right ht, List.getD_eq_getElem?_getD (l := B.map _), List.getElem?_eq_none hge,
        Option.getD_none, Nat.cast_zero, mul_zero]
  simp only [dotProduct, hterm, ← Finset.sum_filter]
  have hsum : (∑ t : Fin B.length,
      ((reduceCoeffs q B (M[i.val]'hiM)).getD t.val 0 : ZMod q) •
        toZModVec q Y.length B[t].row) j =
      ∑ t ∈ Finset.univ.filter (fun t : Fin ℓ => t.val < B.length),
        ((reduceCoeffs q B (M[i.val]'hiM)).getD t.val 0 : ZMod q) *
          (((B.getD t.val default).row.getD j.val 0 : ℕ) : ZMod q) := by
    rw [Finset.sum_apply]
    refine Finset.sum_bij (fun (k : Fin B.length) _ => (⟨k.val, by omega⟩ : Fin ℓ))
      (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t ht => ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun k _ => by simp [toZModVec_apply, List.getD_eq_getElem?_getD]
  rw [← hsum, hrc.2]
  simp [M, innerProdMatrix, dotProduct, toZModVec_apply, List.getD_eq_getElem?_getD,
    List.getElem_map, dotProductNat_padZero]

private theorem reduceCoeffs_fold_bound (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    ∀ (cur cs : List ℕ), cur.length ≤ v.length →
      (∀ a ∈ cur, (0 < p ∧ a < p) ∨ a ∈ v) →
      (∀ a ∈ cs, (0 < p ∧ a < p) ∨ a ∈ v ∨ a = 0) →
      let s := B.foldl (fun state pr =>
        let c := state.1.getD pr.index 0
        (subScaledMod p c state.1 pr.row, state.2 ++ [c])) (cur, cs)
      s.1.length ≤ v.length ∧ s.2.length = cs.length + B.length ∧
      (∀ a ∈ s.1, (0 < p ∧ a < p) ∨ a ∈ v) ∧
      (∀ a ∈ s.2, (0 < p ∧ a < p) ∨ a ∈ v ∨ a = 0) := by
  induction B with
  | nil => intro cur cs hlen h1 h2; exact ⟨hlen, by simp, h1, h2⟩
  | cons pr B ih =>
    intro cur cs hlen h1 h2
    have hlen' : (subScaledMod p (cur.getD pr.index 0) cur pr.row).length ≤ v.length :=
      (subScaledMod_length ..).le.trans ((min_le_left _ _).trans hlen)
    have h1' : ∀ a ∈ subScaledMod p (cur.getD pr.index 0) cur pr.row, (0 < p ∧ a < p) ∨ a ∈ v := by
      intro a ha
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact h1 a (subScaledMod_zero_mem _ _ _ ha)
      · exact Or.inl ⟨hp, subScaledMod_mem_lt hp _ _ _ ha⟩
    have h2' : ∀ a ∈ cs ++ [cur.getD pr.index 0], (0 < p ∧ a < p) ∨ a ∈ v ∨ a = 0 := by
      intro a ha
      rcases List.mem_append.mp ha with hcs | hsing
      · exact h2 a hcs
      · rcases List.mem_singleton.mp hsing with rfl
        rw [List.getD_eq_getElem?_getD]
        by_cases hi : pr.index < cur.length
        · rw [List.getElem?_eq_getElem hi, Option.getD_some]
          exact (h1 _ (List.getElem_mem hi)).imp id Or.inl
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
          exact Or.inr (Or.inr rfl)
    have hrec := ih _ _ hlen' h1' h2'
    exact ⟨hrec.1, by rw [List.foldl_cons, hrec.2.1, List.length_append, List.length_singleton,
      List.length_cons]; omega, hrec.2.2.1, hrec.2.2.2⟩

/-- `reduceCoeffs` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_reduceCoeffs :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => reduceCoeffs x.1.1 x.1.2 x.2)
      encPivotBasisVec encZModVec := by
  have hfold : ComputableInPolyTime
      (fun x : (ℕ × PivotBasis) × List ℕ =>
        x.1.2.foldl (fun state pr =>
          let c := state.1.getD pr.index 0
          (subScaledMod x.1.1 c state.1 pr.row, state.2 ++ [c])) (modVec x.1.1 x.2, []))
      encPivotBasisVec (encProd encZModVec encZModVec) := by
    refine ComputableInPolyTime.foldlWith (encIn := encPivotBasisVec) (encA := encPivotRow)
      (encB := encProd encZModVec encZModVec) (encL := encPivotBasis) (encP := encNat)
      (par := fun x => x.1.1) (list := fun x => x.1.2) (init := fun x => (modVec x.1.1 x.2, []))
      (step := fun p state pr =>
        let c := state.1.getD pr.index 0
        (subScaledMod p c state.1 pr.row, state.2 ++ [c]))
      (by polytime) (by polytime) (by polytime)
      ((computableInPolyTime_subScaledMod.comp
        (g := fun q : (ℕ × (List ℕ × List ℕ)) × PivotRow =>
          (((q.1.1, q.1.2.1.getD q.2.index 0), q.1.2.1), q.2.row)) (by polytime)).prod
        (by polytime))
      (B := fun x => 3 * ((encPivotBasisVec x).length * (2 * (encPivotBasisVec x).length + 1)) + 1)
      (by growth_poly) fun ⟨⟨p, B⟩, v⟩ i _ => ?_
    set L := (encPivotBasisVec ((p, B), v)).length
    have hbd := reduceCoeffs_fold_bound p (B.take i) v (modVec p v) [] (modVec_length p v).le
      (fun a ha => by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · exact Or.inr (modVec_zero v ▸ ha)
        · exact Or.inl ⟨hp, modVec_mem_lt hp v ha⟩) (by simp)
    have haLe (a : ℕ) (ha : (0 < p ∧ a < p) ∨ a ∈ v ∨ a = 0) : (encNat a).length ≤ L := by
      rcases ha with ⟨_, hlt⟩ | hav | rfl
      · exact (show (encNat a).length ≤ (encNat p).length by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hlt.le).trans
          ((length_le_encProd_left encNat encPivotBasis (p, B)).trans
            (length_le_encProd_left (encProd encNat encPivotBasis) encZModVec ((p, B), v)))
      · exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encZModVec) v a hav).trans
          (length_le_encProd_right (encProd encNat encPivotBasis) encZModVec ((p, B), v))
      · simp [encNat_apply]
    have hvL : v.length ≤ L := (SizedListEncoding.length_le (encA := encNat) v).trans
      (length_le_encProd_right (encProd encNat encPivotBasis) encZModVec ((p, B), v))
    have htake : (B.take i).length ≤ B.length := by
      rw [List.length_take]; exact Nat.min_le_right i B.length
    have hBL : (B.take i).length ≤ L := htake.trans <|
      (SizedListEncoding.length_le (encA := encPivotRow) B).trans <|
        (length_le_encProd_right encNat encPivotBasis (p, B)).trans
          (length_le_encProd_left (encProd encNat encPivotBasis) encZModVec ((p, B), v))
    have h1 : (encZModVec _).length ≤ L * (2 * L + 1) :=
      (length_encList_le encNat _ fun a ha => haLe a ((hbd.2.2.1 a ha).imp id Or.inl)).trans
        (Nat.mul_le_mul_right _ (hbd.1.trans hvL))
    have h2 : (encZModVec _).length ≤ L * (2 * L + 1) :=
      (length_encList_le encNat _ fun a ha => haLe a (hbd.2.2.2 a ha)).trans
        (Nat.mul_le_mul_right _ (by rw [hbd.2.1, List.length_nil, zero_add]; exact hBL))
    dsimp only at h1 h2
    rw [encProd_apply]; enc_len
  exact (ComputableInPolyTime.snd encZModVec encZModVec).comp hfold

/-- `factorInnerProdMatrix` is uniformly computable in polynomial time (binary `q`, unary
`ℓ, qC`). -/
@[fun_prop] theorem computableInPolyTime_factorInnerProdMatrix {α : Type} {encIn : α ↪ List Bool}
    {q ℓ qC : α → ℕ} {M : α → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hqC : ComputableInPolyTime qC encIn encUnary) (hM : ComputableInPolyTime M encIn encMatNat) :
    ComputableInPolyTime (fun a => factorInnerProdMatrix (q a) (ℓ a) (qC a) (M a))
      encIn (encProd encMatNat encMatNat) := by
  have hB : ComputableInPolyTime (fun a => vecListInsert (q a) [] (M a)) encIn encPivotBasis :=
    computableInPolyTime_vecListInsert.comp ((hq.prod (.const [])).prod hM)
  have hXstep : ComputableInPolyTime
      (fun ⟨⟨⟨q, ℓ⟩, B⟩, row⟩ => padZero ℓ (reduceCoeffs q B row))
      (encProd (encProd (encProd encNat encUnary) encPivotBasis) encZModVec) encZModVec := by
    have _ : ComputableInPolyTime
        (fun ⟨⟨⟨q, _⟩, B⟩, row⟩ => reduceCoeffs q B row)
        (encProd (encProd (encProd encNat encUnary) encPivotBasis) encZModVec) encZModVec :=
      computableInPolyTime_reduceCoeffs.comp
        (g := fun (⟨⟨⟨q, _⟩, B⟩, row⟩ : ((ℕ × ℕ) × PivotBasis) × List ℕ) => ((q, B), row))
        (by polytime)
    polytime
  have hX := ComputableInPolyTime.mapWith hXstep ((hq.prod hℓ).prod hB) hM
  have hYstep : ComputableInPolyTime
      (fun p : (ℕ × PivotBasis) × ℕ => padZero p.1.1 (p.1.2.map fun pr => pr.row.getD p.2 0))
      (encProd (encProd encUnary encPivotBasis) encUnary) encZModVec :=
    computableInPolyTime_padZero (by polytime) <|
      ComputableInPolyTime.mapWith
        (by polytime : ComputableInPolyTime (fun p : ℕ × PivotRow => p.2.row.getD p.1 0)
          (encProd encUnary encPivotRow) encNat)
        (by polytime) (by polytime)
  have hY := ComputableInPolyTime.mapWith hYstep (hℓ.prod hB)
    (ComputableInPolyTime.unary_range' hqC)
  exact hX.prod hY

end Cslib.Crypto.AdvancedEnc.IPFE
