/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.BootstrapFFTNative
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ConjugateInvariantNative
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RNSNative
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybridModUpNative
public import CslibFrontier.Crypto.Computational.RLWE.NTT.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-End Native CKKS Evaluation Pipelines

Composes the per-module native residue-list CKKS, RNS hybrid `ModUp`, conjugate-invariant, and
radix-2 NTT primitives into four registered CKKS workflows (six `@[expose]` native definitions:
three combined evaluation pipelines, `Std → CI`, and separate NTT encrypt/decrypt) with exact
semantic equivalences, uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime`
certificates, named `@[ext]` key bundles via `enc_structure`, and concrete witnesses (background:
[CheonKimKimSong2017], [CheonHanKimKimSong2018]):

1. **Standard CKKS bootstrap-linear pipeline** (`ckksBootstrapLinearPipelineResidues`): composes
   `ckksEncryptResidues` (×2), `ckksMulRescaleResidues`, `modRaiseResidues`,
   `slotToCoeffFFTResidues`, `coeffToSlotHalfFFTResidues`, and `ckksDecryptIntResidues` across
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean`,
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaiseNative.lean`, and
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/BootstrapFFTNative.lean`, matching the exact
   semantic pipeline whenever `1 < q → 1 < q₀ → Q ≠ 0` (collapsing identically to zero when
   `q ≤ 1` or `q₀ ≤ 1`).
2. **Full-RNS hybrid `ModUp` pipeline** (`ckksRNSHybridPipelineResidues`): composes
   `ckksRNSEncryptResidues` (×2), `ckksRNSMulRescaleResidues`,
   `rnsBlockHybridModUpFastAutomorphKeySwitchResidues`, and `rnsPhaseIntResidues` across
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/RNSNative.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybridModUpNative.lean`, with a
   decode corollary linking directly to `CKKS.rnsDecrypt`.
3. **Conjugate-invariant and `Std → CI` pipelines** (`ckksConjugateInvariantPipelineResidues`,
   `ckksStdToCIPipelineResidues`): compose `ciEncryptResidues`, `ckksEncryptResidues`,
   `stdToCIHalfResidues`, `ciMulRescaleResidues`, `ciRotateResidues`, `ciToRLWEResidues`, and
   `ckksDecryptIntResidues` from
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/ConjugateInvariantNative.lean` and
   `CslibFrontier/Crypto/Computational/RLWE/CKKS/Native.lean` (unconditional for
   `ckksConjugateInvariantPipelineResidues_eq`; `Odd q` for `ckksStdToCIPipelineResidues_eq`).
4. **NTT-accelerated encrypt and decrypt** (`ckksNTTEncryptResidues`,
   `ckksNTTDecryptIntResidues`): separately encrypt and decrypt via `negacyclicNTTMulResidues`
   from `CslibFrontier/Crypto/Computational/RLWE/NTT/Native.lean` using linear right-padded
   `List.zip`, matching `CKKS.encrypt` and `centerLiftPoly (ct.phase s)` under
   `(ψ : ZMod q) ^ (2 ^ m) = -1` and `Nat.Coprime (2 ^ m) q`, and cross-pairing
   `ckksNTTEncryptResidues` with schoolbook `ckksDecryptIntResidues` in
   `ckksNTTEncryptDecryptResidues_recover` to recover `List.ofFn (msg + err).coeffs` under
   `2 * |msg.coeffs i + err.coeffs i| < q`.

## Scope

All definitions are computable compositions of existing native residue operations, with three named
`@[ext]` key bundles encoded via `enc_structure` (`CKKSBootstrapFFTKeysResidues`,
`CKKSRNSHybridKeysResidues`, `CKKSCIKeysResidues`). Only the ring-dimension parameter (`d`, `n`,
or `2 ^ m`) uses unary `encUnary`; all moduli, gadget parameters, rotation steps, roots, keys,
diagonals, messages, errors, and ciphertexts use binary encodings. Noise bounds, parameter
selection, and security reductions remain in separate modules.

All four CKKS workflows (six native definitions) are registered as original entries in the
`CKKSEndToEndNative` result registry module.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.CKKSBootstrapFFTKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSBootstrapFFTKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.CKKSRNSHybridKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSRNSHybridKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.CKKSCIKeysResidues`,
  `Cslib.Crypto.RLWE.CKKS.encCKKSCIKeysResidues`: named key bundles and their `enc_structure`
  binary encodings.
* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapLinearPipelineResidues`: standard CKKS
  encrypt–multiply–rescale–modRaise–FFT–decrypt pipeline.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSHybridPipelineResidues`: full-RNS CKKS
  encrypt–multiply–rescale–hybrid-`ModUp`-automorphism–phase pipeline.
* `Cslib.Crypto.RLWE.CKKS.ckksConjugateInvariantPipelineResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksStdToCIPipelineResidues`: conjugate-invariant and `Std → CI`
  encrypt–eval–lift–decrypt pipelines.
* `Cslib.Crypto.RLWE.CKKS.ckksNTTEncryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.ckksNTTDecryptIntResidues`: radix-2 NTT CKKS encryption and centered
  decryption phase.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksBootstrapLinearPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksRNSHybridPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.decode_ckksRNSHybridPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksConjugateInvariantPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksStdToCIPipelineResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksNTTEncryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksNTTDecryptIntResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksNTTEncryptDecryptResidues_recover`: exact semantic agreement, RNS
  decode bridge, and cross-paired centered NTT plaintext recovery.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksBootstrapLinearPipelineResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRNSHybridPipelineResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksConjugateInvariantPipelineResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksStdToCIPipelineResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksNTTEncryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksNTTDecryptIntResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine witnesses.

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, Part I,
  LNCS 10820, pp. 360–384, Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Part I, LNCS 10624,
  pp. 409–437, Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Named Native Key Bundles -/

/-- Native residue key bundle for `ckksBootstrapLinearPipelineResidues`. -/
@[ext] structure CKKSBootstrapFFTKeysResidues where
  /-- Relinearization key at modulus `q`. -/
  rlk : List (List ℕ × List ℕ)
  /-- Rotation key table at modulus `Q` (indexed by `j < d / 2`). -/
  rotPows : List (List (List ℕ × List ℕ))
  /-- Conjugation key at modulus `Q`. -/
  ck : List (List ℕ × List ℕ)
  /-- Stage-indexed signed diagonal polynomials for `SlotToCoeff` FFT. -/
  diagS2C : List (List (List ℤ))
  /-- Stage-indexed signed diagonal polynomials for `CoeffToSlot` FFT. -/
  diagC2S : List (List (List ℤ))
  deriving DecidableEq

/-- Binary encoding of `CKKSBootstrapFFTKeysResidues` via `enc_structure`. -/
enc_structure encCKKSBootstrapFFTKeysResidues : CKKSBootstrapFFTKeysResidues where
  rlk : encKeySwitchKeyResidues,
  rotPows : (encList encKeySwitchKeyResidues),
  ck : encKeySwitchKeyResidues,
  diagS2C : encFFTStageDiags,
  diagC2S : encFFTStageDiags

/-- Native residue key bundle for `ckksRNSHybridPipelineResidues`. -/
@[ext] structure CKKSRNSHybridKeysResidues where
  /-- Pure-RNS relinearization key over the full basis `qs`. -/
  rlk : List (List (List ℕ) × List (List ℕ))
  /-- Main-basis automorphism key components over `qs.dropLast`. -/
  autkB : List (List (List ℕ) × List (List ℕ))
  /-- Auxiliary-basis automorphism key components over `qs_aux`. -/
  autkAux : List (List (List ℕ) × List (List ℕ))
  deriving DecidableEq

/-- Binary encoding of `CKKSRNSHybridKeysResidues` via `enc_structure`. -/
enc_structure encCKKSRNSHybridKeysResidues : CKKSRNSHybridKeysResidues where
  rlk : encRNSRelinKeyResidues,
  autkB : (encList encRNSCtResidues),
  autkAux : (encList encRNSCtResidues)

/-- Native residue key bundle for `ckksConjugateInvariantPipelineResidues`. -/
@[ext] structure CKKSCIKeysResidues where
  /-- Relinearization key at modulus `q`. -/
  rlk : List (List ℕ × List ℕ)
  /-- Rotation key at modulus `q'`. -/
  rk : List (List ℕ × List ℕ)
  deriving DecidableEq

/-- Binary encoding of `CKKSCIKeysResidues` via `enc_structure`. -/
enc_structure encCKKSCIKeysResidues : CKKSCIKeysResidues where
  rlk : encKeySwitchKeyResidues, rk : encKeySwitchKeyResidues

/-! ### 2. End-to-End Native Pipelines -/

/-- Standard CKKS pipeline composing `ckksEncryptResidues` (×2), `ckksMulRescaleResidues`,
`modRaiseResidues`, `slotToCoeffFFTResidues`, `coeffToSlotHalfFFTResidues`, and
`ckksDecryptIntResidues`. -/
@[expose] def ckksBootstrapLinearPipelineResidues (hi : Bool) (d q q₀ Q b ℓ : ℕ)
    (s s' a₁ a₂ : List ℕ) (m₁ e₁ m₂ e₂ : List ℤ)
    (keys : CKKSBootstrapFFTKeysResidues) : List ℤ :=
  let ct₁ := ckksEncryptResidues d q s a₁ m₁ e₁
  let ct₂ := ckksEncryptResidues d q s a₂ m₂ e₂
  let ctMul := ckksMulRescaleResidues d q q₀ b ℓ keys.rlk ct₁ ct₂
  let ctUp := modRaiseResidues d q₀ Q ctMul
  let ctS2C := slotToCoeffFFTResidues d Q b ℓ keys.rotPows keys.diagS2C ctUp ctUp
  let ctC2S := coeffToSlotHalfFFTResidues hi d Q b ℓ keys.rotPows keys.ck keys.diagC2S ctS2C
  ckksDecryptIntResidues d Q s' ctC2S

/-- Full-RNS CKKS pipeline composing `ckksRNSEncryptResidues` (×2), `ckksRNSMulRescaleResidues`,
`rnsBlockHybridModUpFastAutomorphKeySwitchResidues`, and `rnsPhaseIntResidues`. -/
@[expose] def ckksRNSHybridPipelineResidues (d t g : ℕ) (qs qs_aux assign : List ℕ)
    (s s' a₁ a₂ : List (List ℕ)) (m₁ e₁ m₂ e₂ : List ℤ)
    (keys : CKKSRNSHybridKeysResidues) : List ℤ :=
  let ct₁ := ckksRNSEncryptResidues d qs s a₁ m₁ e₁
  let ct₂ := ckksRNSEncryptResidues d qs s a₂ m₂ e₂
  let ctMul := ckksRNSMulRescaleResidues d qs keys.rlk ct₁ ct₂
  let qsInit := qs.dropLast
  let ctAut := rnsBlockHybridModUpFastAutomorphKeySwitchResidues d qsInit qs_aux assign t g
    keys.autkB keys.autkAux ctMul
  rnsPhaseIntResidues d qsInit s' ctAut

/-- Conjugate-invariant CKKS pipeline composing `ciEncryptResidues` (×2), `ciMulRescaleResidues`,
`ciRotateResidues`, `ciToRLWEResidues`, and `ckksDecryptIntResidues`. -/
@[expose] def ckksConjugateInvariantPipelineResidues (n q q' b ℓ r : ℕ)
    (s : List ℤ) (a₁ a₂ : List ℕ) (m₁ e₁ m₂ e₂ : List ℤ) (s' : List ℕ)
    (keys : CKKSCIKeysResidues) : List ℤ :=
  let ct₁ := ciEncryptResidues n q s a₁ m₁ e₁
  let ct₂ := ciEncryptResidues n q s a₂ m₂ e₂
  let ctMul := ciMulRescaleResidues n q q' b ℓ keys.rlk ct₁ ct₂
  let ctRot := ciRotateResidues n q' b ℓ r keys.rk ctMul
  ckksDecryptIntResidues (n * 2) q' s' (ciToRLWEResidues n q' ctRot)

/-- Standard-to-conjugate-invariant CKKS pipeline composing `ckksEncryptResidues`,
`stdToCIHalfResidues`, `ciRotateResidues`, `ciToRLWEResidues`, and `ckksDecryptIntResidues`. -/
@[expose] def ckksStdToCIPipelineResidues (n q b ℓ r : ℕ)
    (s a : List ℕ) (m e : List ℤ) (s' : List ℕ) (rk : List (List ℕ × List ℕ)) : List ℤ :=
  let ct := ckksEncryptResidues (n * 2) q s a m e
  let ctCI := stdToCIHalfResidues n q ct
  let ctRot := ciRotateResidues n q b ℓ r rk ctCI
  ckksDecryptIntResidues (n * 2) q s' (ciToRLWEResidues n q ctRot)

/-- NTT-accelerated CKKS encryption using `negacyclicNTTMulResidues` and linear right-padded
`List.zip`, returning `(mask, body)` residues modulo `q`. -/
@[expose] def ckksNTTEncryptResidues (m q ψ : ℕ) (s a : List ℕ)
    (msg err : List ℤ) : List ℕ × List ℕ :=
  let d := 2 ^ m
  let ps := padResidues d q s
  let pa := padResidues d q a
  let as := negacyclicNTTMulResidues m q ψ pa ps
  let mp := msg.take d ++ List.replicate (d - msg.length) 0
  let ep := err.take d ++ List.replicate (d - err.length) 0
  let body := ((as.zip mp).zip ep).map fun ((ai, mi), ei) =>
    (((ai : ℤ) + mi + ei) % (q : ℤ)).toNat
  (pa, body)

/-- NTT-accelerated centered integer CKKS decryption phase using `negacyclicNTTMulResidues` and
`valMinAbsResidue`, realizing `centerLiftPoly (ct.phase s)`. -/
@[expose] def ckksNTTDecryptIntResidues (m q ψ : ℕ) (s : List ℕ)
    (ct : List ℕ × List ℕ) : List ℤ :=
  let d := 2 ^ m
  let ph := subResidues q (padResidues d q ct.2)
    (negacyclicNTTMulResidues m q ψ (padResidues d q ct.1) (padResidues d q s))
  ph.map (valMinAbsResidue q)

/-! ### 3. Exact Semantic Equivalences and Recovery -/

private abbrev AllZero (l : List ℕ) : Prop := ∀ x ∈ l, x = 0

private theorem getD_eq_zero_of_mem_zero {l : List ℕ} (hl : AllZero l) (i : ℕ) :
    l[i]?.getD 0 = 0 := by
  cases h : l[i]? with
  | none => simp
  | some x => simp [hl x (List.mem_of_getElem? h)]

private theorem keySwitchWith_zero_u {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ)
    (u : Fin ℓ → Negacyclic ℤ d) (hu : ∀ j, u j = 0) (ct : Ciphertext d q) (hm : ct.mask = 0) :
    keySwitchWith ksk u ct = ct := by
  have hc : ∀ j, castPoly (q := q) (u j) = 0 := fun j => by
    rw [hu j]
    exact map_zero _
  ext i <;> simp [keySwitchWith, hc, hm]

private theorem automorphKeySwitch_zero_mask {d q ℓ : ℕ} (b k : ℕ) (hk : Odd k)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) (hm : ct.mask = 0) :
    automorphKeySwitch b ℓ k hk ksk ct = ct.mapAut k hk := by
  have hma : (ct.mapAut k hk).mask = 0 := by
    rw [Ciphertext.mapAut, hm]
    exact map_zero _
  exact keySwitchWith_zero_u ksk _ (fun j => by
    rw [hma, polyDecomp_zero]
    rfl) _ hma

private theorem negacyclicMulResidues_zero_left (d q : ℕ) (a b : List ℕ) (ha : AllZero a) :
    negacyclicMulResidues d q a b = List.replicate d 0 := by
  have hzero_poly : Polynomial.ofCoeffList ((a.take d).map Int.ofNat) = 0 := by
    ext k
    rw [Polynomial.coeff_zero, Polynomial.coeff_ofCoeffList]
    cases h : ((a.take d).map Int.ofNat)[k]? with
    | none =>
      rw [List.getD_eq_getElem?_getD, h]
      rfl
    | some z =>
      have hm : z ∈ (a.take d).map Int.ofNat := List.mem_of_getElem? h
      simp only [List.mem_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      rw [List.getD_eq_getElem?_getD, h]
      simp [ha x (List.mem_of_mem_take hx)]
  simp only [negacyclicMulResidues, List.eq_replicate_iff, List.length_map, List.length_range,
    true_and]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega), hzero_poly]
  simp

private theorem padResidues_eq_replicate_zero (d q : ℕ) (l : List ℕ) (hl : AllZero l) :
    padResidues d q l = List.replicate d 0 := by
  simp only [padResidues, List.eq_replicate_iff, List.length_map, List.length_range, true_and]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rw [List.getD_eq_getElem?_getD, getD_eq_zero_of_mem_zero hl i, Nat.zero_mod]

private theorem ckksDecryptIntResidues_zero_ct (d Q : ℕ) (s' : List ℕ) (ct : List ℕ × List ℕ)
    (h1 : AllZero ct.1) (h2 : AllZero ct.2) :
    ckksDecryptIntResidues d Q s' ct = List.replicate d 0 := by
  have hp1 := padResidues_eq_replicate_zero d Q ct.1 h1
  have hp2 := padResidues_eq_replicate_zero d Q ct.2 h2
  have hmul : negacyclicMulResidues d Q (List.replicate d 0) (padResidues d Q s') =
      List.replicate d 0 :=
    negacyclicMulResidues_zero_left d Q _ _ fun _ hx => List.eq_of_mem_replicate hx
  simp [ckksDecryptIntResidues, hp1, hp2, hmul, subResidues, valMinAbsResidue]

private theorem modulusSwitch_zero_of_le_one {q q' : ℕ} (h : q ≤ 1 ∨ q' ≤ 1) (x : ZMod q) :
    ZMod.modulusSwitch q' x = 0 := by
  rcases h with hq | hq'
  · interval_cases q
    · simp [ZMod.modulusSwitch]
    · simp [Subsingleton.elim x 0, ZMod.modulusSwitch]
  · interval_cases q'
    · simp [ZMod.modulusSwitch]
    · exact Subsingleton.elim _ 0

private theorem rescale_eq_zero_of_le_one {d q q' : ℕ} (h : q ≤ 1 ∨ q' ≤ 1)
    (ct : Ciphertext d q) : rescale q q' ct = ⟨0, 0⟩ := by
  ext i <;> simp [modulusSwitch_zero_of_le_one h]

private theorem negacyclicInnerResidues_zero_left (d q : ℕ) (u r : List (List ℕ))
    (hu : ∀ p ∈ u, AllZero p) : AllZero (negacyclicInnerResidues d q u r) := by
  intro x hx
  simp only [negacyclicInnerResidues, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have hsum : ∀ (l : List (List ℕ)), (∀ p ∈ l, AllZero p) →
      (l.map fun p => p[i]?.getD 0).sum = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, getD_eq_zero_of_mem_zero (hl p (by simp)) i,
        ih fun s hs => hl s (List.mem_cons_of_mem _ hs), zero_add]
  have hz : ∀ p ∈ (u.zip r).map fun x => negacyclicMulResidues d q x.1 x.2,
      AllZero p := fun p hp => by
    simp only [List.mem_map] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    rw [negacyclicMulResidues_zero_left d q t.1 t.2 (hu t.1 (List.of_mem_zip ht).1)]
    exact fun _ hy => List.eq_of_mem_replicate hy
  change (List.map (fun p => p[i]?.getD 0)
    ((u.zip r).map fun x => negacyclicMulResidues d q x.1 x.2)).sum % q = 0
  rw [hsum _ hz, Nat.zero_mod]

private theorem subResidues_zero_Q0 (d : ℕ) (a : List ℕ) (u r : List (List ℕ))
    (ha : AllZero a) (hu : ∀ p ∈ u, AllZero p) :
    AllZero (subResidues 0 a (negacyclicInnerResidues d 0 u r)) := by
  intro x hx
  simp only [subResidues, List.mem_map] at hx
  obtain ⟨⟨y, z⟩, hm, rfl⟩ := hx
  rw [ha y (List.of_mem_zip hm).1, negacyclicInnerResidues_zero_left d 0 u r hu z
    (List.of_mem_zip hm).2]
  rfl

private theorem monomialMulResidues_zero_Q0 (d e : ℕ) (p : List ℕ) (hp : AllZero p) :
    AllZero (monomialMulResidues d 0 e p) := by
  intro x hx
  simp only [monomialMulResidues, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  simp [List.getD_eq_getElem?_getD, getD_eq_zero_of_mem_zero hp]

private theorem galoisAutomorphResidues_zero_Q0 (d k : ℕ) (l : List ℕ) (hl : AllZero l) :
    AllZero (galoisAutomorphResidues d 0 k l) := by
  intro x hx
  simp only [galoisAutomorphResidues, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have h0 : ∀ j, l[j]?.getD 0 = 0 := getD_eq_zero_of_mem_zero hl
  have hs : ∀ tl : List ℕ, (tl.map fun j =>
      if j * k % d = i then if j * k / d % 2 = 0 then l[j]?.getD 0 % 0
        else (0 - l[j]?.getD 0 % 0) % 0 else 0).sum = 0 := fun tl => by
    induction tl with
    | nil => rfl
    | cons j tl ih =>
      rw [List.map_cons, List.sum_cons, ih, add_zero, h0 j]
      simp
  simpa only [List.getD_eq_getElem?_getD, Nat.mod_zero] using hs (List.range d)

private theorem polyDecompResidues_zero_Q0 (d b ℓ : ℕ) (l : List ℕ) (hl : AllZero l) :
    ∀ p ∈ polyDecompResidues d 0 b ℓ l, AllZero p := by
  intro p hp x hx
  simp only [polyDecompResidues, List.mem_map, List.mem_range] at hp
  obtain ⟨j, _, rfl⟩ := hp
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  simp only [List.getD_eq_getElem?_getD, getD_eq_zero_of_mem_zero hl i, Nat.mod_zero,
    Nat.zero_shiftRight, Nat.zero_mod]

private theorem ctAddResidues_zero_Q0 (u v : List ℕ × List ℕ)
    (hu1 : AllZero u.1) (hu2 : AllZero u.2) (hv1 : AllZero v.1) (hv2 : AllZero v.2) :
    AllZero (ctAddResidues 0 u v).1 ∧ AllZero (ctAddResidues 0 u v).2 := by
  constructor <;> intro x hx <;> simp only [ctAddResidues, addResidues, List.mem_map] at hx <;>
    obtain ⟨⟨a, c⟩, hm, rfl⟩ := hx
  · simp [hu1 a (List.of_mem_zip hm).1, hv1 c (List.of_mem_zip hm).2]
  · simp [hu2 a (List.of_mem_zip hm).1, hv2 c (List.of_mem_zip hm).2]

private theorem conjugateResidues_zero_Q0 (d b ℓ : ℕ) (ck : List (List ℕ × List ℕ))
    (u : List ℕ × List ℕ) (hu1 : AllZero u.1) (hu2 : AllZero u.2) :
    AllZero (conjugateResidues d 0 b ℓ ck u).1 ∧ AllZero (conjugateResidues d 0 b ℓ ck u).2 := by
  set k' := if d = 0 then 0 else (2 * d - 1) % (2 * d)
  have h0 : AllZero (List.replicate d 0) := fun _ hx => List.eq_of_mem_replicate hx
  have hdec := polyDecompResidues_zero_Q0 d b (min ck.length ℓ) _
    (galoisAutomorphResidues_zero_Q0 d k' u.1 hu1)
  refine ⟨subResidues_zero_Q0 d _ _ _ h0 hdec, ?_⟩
  change AllZero (subResidues 0 (padResidues d 0 (galoisAutomorphResidues d 0 k' u.2)) _)
  rw [padResidues_eq_replicate_zero d 0 _ (galoisAutomorphResidues_zero_Q0 d k' u.2 hu2)]
  exact subResidues_zero_Q0 d _ _ _ h0 hdec

private theorem ckksBootstrap_zero_Q0_mem (hi : Bool) (d b ℓ : ℕ)
    (rotPows : List (List (List ℕ × List ℕ))) (ck : List (List ℕ × List ℕ))
    (diagS2C diagC2S : List (List (List ℤ))) (ct : List ℕ × List ℕ)
    (h1 : AllZero ct.1) (h2 : AllZero ct.2) :
    let ctS2C := slotToCoeffFFTResidues d 0 b ℓ rotPows diagS2C ct ct
    let ctC2S := coeffToSlotHalfFFTResidues hi d 0 b ℓ rotPows ck diagC2S ctS2C
    AllZero ctC2S.1 ∧ AllZero ctC2S.2 := by
  have hfft : ∀ st ds u, AllZero u.1 ∧ AllZero u.2 →
      AllZero (fftStageEvalResidues d 0 b ℓ rotPows st ds u).1 ∧
      AllZero (fftStageEvalResidues d 0 b ℓ rotPows st ds u).2 := fun st ds u hu => by
    by_cases hst : st.isEmpty = true
    · simpa [fftStageEvalResidues, hst] using hu
    · simp [fftStageEvalResidues, hst, AllZero]
  have hadd (u v : List ℕ × List ℕ) (hu : AllZero u.1 ∧ AllZero u.2)
      (hv : AllZero v.1 ∧ AllZero v.2) := ctAddResidues_zero_Q0 u v hu.1 hu.2 hv.1 hv.2
  have hconj (u : List ℕ × List ℕ) (hu : AllZero u.1 ∧ AllZero u.2) :=
    hadd u _ hu (conjugateResidues_zero_Q0 d b ℓ ck u hu.1 hu.2)
  have hmon (e : ℕ) (u : List ℕ × List ℕ) (hu : AllZero u.1 ∧ AllZero u.2) :
      AllZero (ctMonomialMulResidues d 0 e u).1 ∧ AllZero (ctMonomialMulResidues d 0 e u).2 :=
    ⟨monomialMulResidues_zero_Q0 d e u.1 hu.1, monomialMulResidues_zero_Q0 d e u.2 hu.2⟩
  have hfb := hfft (List.range (d.size - 2)).reverse diagS2C ct ⟨h1, h2⟩
  have hu0 := hfft (List.range (d.size - 2)) diagC2S _ (hadd _ _ hfb (hmon (d / 2) _ hfb))
  cases hi
  · exact hconj _ hu0
  · exact hconj _ (hmon (d / 2 + d) _ hu0)

private theorem fftStageEval_zero_Q0 {m ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) 0 ℓ)
    (st : List (Fin (m - 1))) (ds : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    fftStageEval b rotPow st ds (0 : Ciphertext (2 ^ m) 0) = 0 := by
  induction st with
  | nil => rfl
  | cons s tl ih =>
    rw [fftStageEval, List.foldl_cons, show sparseDiagLinear b (fftStageDiags m s) rotPow (ds s)
        (0 : Ciphertext (2 ^ m) 0) = 0 from by
      ext i <;> simp [sparseDiagLinear_mask, sparseDiagLinear_body,
        automorphKeySwitch_zero_mask _ _ _ _ (0 : Ciphertext (2 ^ m) 0) rfl,
        Ciphertext.mapAut, Ciphertext.mulConst], materializeCiphertext_eq]
    exact ih

private theorem ckksBootstrap_spec_zero_Q0 {m ℓ : ℕ} (hi : Bool) (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) 0 ℓ) (ck : KeySwitchKey (2 ^ m) 0 ℓ)
    (diagS2C diagC2S : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    slotToCoeffFFT b rotPow diagS2C (0 : Ciphertext (2 ^ m) 0) 0 = 0 ∧
      coeffToSlotHalfFFT hi b rotPow ck diagC2S (0 : Ciphertext (2 ^ m) 0) = 0 := by
  have hmc : ∀ p : Negacyclic (ZMod 0) (2 ^ m),
      Ciphertext.mulConst p (0 : Ciphertext (2 ^ m) 0) = 0 :=
    fun _ => by ext r <;> simp [Ciphertext.mulConst]
  have h0 : (0 : Ciphertext (2 ^ m) 0) + 0 = 0 := by ext r <;> simp
  have hck : conjugate (pow_ne_zero m two_ne_zero) b ℓ ck (0 : Ciphertext (2 ^ m) 0) = 0 := by
    rw [conjugate, automorphKeySwitch_zero_mask _ _ _ _ _ rfl]
    ext r <;> simp [Ciphertext.mapAut]
  constructor
  · simp [slotToCoeffFFT, fftStageEval_zero_Q0, hmc, h0, materializeCiphertext_eq]
  · cases hi <;> simp [coeffToSlotHalfFFT, fftStageEval_zero_Q0, hmc, hck, h0,
      materializeCiphertext_eq]

/-- Exact agreement for `ckksBootstrapLinearPipelineResidues` whenever `1 < q → 1 < q₀ → Q ≠ 0`
(collapsing identically to zero when `q ≤ 1` or `q₀ ≤ 1`). -/
theorem ckksBootstrapLinearPipelineResidues_eq {m q q₀ Q ℓ : ℕ} (hi : Bool) (b : ℕ)
    (hQ : 1 < q → 1 < q₀ → Q ≠ 0)
    (s a₁ a₂ : Negacyclic (ZMod q) (2 ^ m)) (s' : Negacyclic (ZMod Q) (2 ^ m))
    (m₁ e₁ m₂ e₂ : Negacyclic ℤ (2 ^ m)) (rlk : KeySwitchKey (2 ^ m) q ℓ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) Q ℓ) (ck : KeySwitchKey (2 ^ m) Q ℓ)
    (diagS2C diagC2S : Fin (m - 1) → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) :
    let keys : CKKSBootstrapFFTKeysResidues :=
      ⟨kskResidues rlk, List.ofFn fun j => kskResidues (rotPow j), kskResidues ck,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diagS2C st j).coeffs,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diagC2S st j).coeffs⟩
    ckksBootstrapLinearPipelineResidues hi (2 ^ m) q q₀ Q b ℓ
        (polyResidues s.coeffs) (polyResidues s'.coeffs)
        (polyResidues a₁.coeffs) (polyResidues a₂.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys =
      let ctMul := rescale q q₀ (mulRelin b ℓ rlk (encrypt s a₁ m₁ e₁) (encrypt s a₂ m₂ e₂))
      let ctUp := modRaise q₀ Q ctMul
      let ctS2C := slotToCoeffFFT b rotPow diagS2C ctUp ctUp
      let ctC2S := coeffToSlotHalfFFT hi b rotPow ck diagC2S ctS2C
      List.ofFn (centerLiftPoly (ctC2S.phase s')).coeffs := by
  intro keys
  by_cases hcol : q ≤ 1 ∨ q₀ ≤ 1
  · dsimp only [ckksBootstrapLinearPipelineResidues]
    rw [rescale_eq_zero_of_le_one hcol,
      show modRaise q₀ Q ({ mask := 0, body := 0 } : Ciphertext (2 ^ m) q₀) = 0 from by
        ext i <;> simp [modRaise]]
    have hmul : ckksMulRescaleResidues (2 ^ m) q q₀ b ℓ keys.rlk
        (ckksEncryptResidues (2 ^ m) q (polyResidues s.coeffs) (polyResidues a₁.coeffs)
          (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs))
        (ckksEncryptResidues (2 ^ m) q (polyResidues s.coeffs) (polyResidues a₂.coeffs)
          (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs)) =
        ctResidues (0 : Ciphertext (2 ^ m) q₀) := by
      by_cases hq : q = 0
      · subst hq
        rw [ckksMulRescaleResidues_zero_q, ctResidues]
        exact Prod.ext polyResidues_zero.symm polyResidues_zero.symm
      · rw [ckksEncryptResidues_eq (fun _ => hq), ckksEncryptResidues_eq (fun _ => hq),
          ckksMulRescaleResidues_eq, rescale_eq_zero_of_le_one hcol]
        rfl
    rw [hmul, show modRaiseResidues (2 ^ m) q₀ Q (ctResidues (0 : Ciphertext (2 ^ m) q₀)) =
        ctResidues (0 : Ciphertext (2 ^ m) Q) from by
      simp [modRaiseResidues, ctResidues, polyResidues_zero, valMinAbsResidue,
        padResidues_eq_replicate_zero (2 ^ m) q₀ _ fun _ hx => List.eq_of_mem_replicate hx]]
    by_cases hQ0 : Q = 0
    · subst hQ0
      have hspec := ckksBootstrap_spec_zero_Q0 hi b rotPow ck diagS2C diagC2S
      have hmem : AllZero (polyResidues (0 : Negacyclic (ZMod 0) (2 ^ m)).coeffs) :=
        fun _ hx => by simpa [polyResidues_zero] using hx
      have hrep := ckksBootstrap_zero_Q0_mem hi (2 ^ m) b ℓ keys.rotPows keys.ck
        keys.diagS2C keys.diagC2S (ctResidues (0 : Ciphertext (2 ^ m) 0)) hmem hmem
      rw [hspec.1, hspec.2, ckksDecryptIntResidues_zero_ct _ _ _ _ hrep.1 hrep.2,
        Ciphertext.phase_zero]
      exact (List.ofFn_const _ _).symm
    · rw [slotToCoeffFFTResidues_eq hQ0, coeffToSlotHalfFFTResidues_eq hQ0,
        ckksDecryptIntResidues_eq (fun _ => hQ0)]
  · push Not at hcol
    have hQ' : Q ≠ 0 := hQ hcol.1 hcol.2
    dsimp only [ckksBootstrapLinearPipelineResidues]
    rw [ckksEncryptResidues_eq (fun _ => by omega), ckksEncryptResidues_eq (fun _ => by omega),
      ckksMulRescaleResidues_eq, modRaiseResidues_eq (fun _ _ => by omega) (fun _ _ => hQ'),
      slotToCoeffFFTResidues_eq hQ', coeffToSlotHalfFFTResidues_eq hQ',
      ckksDecryptIntResidues_eq (fun _ => hQ')]

private theorem ofFn_init_q {k : ℕ} (B : RNSBasis (k + 1)) :
    (List.ofFn B.q).dropLast = List.ofFn B.init.q := by
  rw [List.dropLast_eq_take]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_take, List.getElem_ofFn, RNSBasis.init]
  rfl

/-- Exact agreement for `ckksRNSHybridPipelineResidues` with the centered CRT-lifted integer
phase over `B.init` under `Odd g` and the hybrid `ModUp` coprimality hypotheses. -/
theorem ckksRNSHybridPipelineResidues_eq {k k_aux dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis (k + 1)) (B_aux : RNSBasis k_aux) (t g : ℕ)
    (hg : Odd g)
    (hcop_BP : d ≠ 0 → Nat.Coprime t B.init.Q → Nat.Coprime B.init.Q B_aux.Q)
    (hcop_tP : d ≠ 0 → k ≠ 0 → Nat.Coprime t B.init.Q → Nat.Coprime t B_aux.Q)
    (s a₁ a₂ : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)
    (s' : ∀ i : Fin k, Negacyclic (ZMod (B.init.q i)) d) (m₁ e₁ m₂ e₂ : Negacyclic ℤ d)
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (autk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.init.q i))
    (autk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r)) :
    let keys : CKKSRNSHybridKeysResidues :=
      ⟨rnsRelinKeyResidues B rlk,
        List.ofFn fun j => rnsCtResidues B.init (autk_B j),
        List.ofFn fun j => rnsCtResidues B_aux (autk_aux j)⟩
    ckksRNSHybridPipelineResidues d t g (List.ofFn B.q) (List.ofFn B_aux.q)
        (rnsBlockAssignResidues π) (rnsPolyResidues B s) (rnsPolyResidues B.init s')
        (rnsPolyResidues B a₁) (rnsPolyResidues B a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys =
      let ctMul := rnsMulRescale B rlk (rnsEncrypt B s a₁ m₁ e₁) (rnsEncrypt B s a₂ m₂ e₂)
      let ctAut := rnsBlockHybridModUpFastAutomorphKeySwitch π B.init B_aux t g hg
        autk_B autk_aux ctMul
      List.ofFn (centerLiftPoly ((rnsPolyEquiv B.init d).symm fun i =>
        (ctAut i).phase (s' i))).coeffs := by
  dsimp only [ckksRNSHybridPipelineResidues]
  rw [ckksRNSEncryptResidues_eq, ckksRNSEncryptResidues_eq, ckksRNSMulRescaleResidues_eq,
    ofFn_init_q B, rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq π B.init B_aux t g hg
      hcop_BP hcop_tP, rnsPhaseIntResidues_eq]

/-- Decoding the output of `ckksRNSHybridPipelineResidues` recovers `CKKS.rnsDecrypt` over
`B.init` directly via `ckksRNSPhaseIntResidues_decode_eq`. -/
theorem decode_ckksRNSHybridPipelineResidues_eq {k k_aux dnum d : ℕ} (hd : d ≠ 0) (Δ : ℝ)
    (π : RNSBlockPartition k dnum) (B : RNSBasis (k + 1)) (B_aux : RNSBasis k_aux) (t g : ℕ)
    (hg : Odd g)
    (hcop_BP : 2 ≤ d → Δ ≠ 0 → Nat.Coprime t B.init.Q → Nat.Coprime B.init.Q B_aux.Q)
    (hcop_tP : 2 ≤ d → Δ ≠ 0 → k ≠ 0 → Nat.Coprime t B.init.Q → Nat.Coprime t B_aux.Q)
    (s a₁ a₂ : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d)
    (s' : ∀ i : Fin k, Negacyclic (ZMod (B.init.q i)) d) (m₁ e₁ m₂ e₂ : Negacyclic ℤ d)
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (autk_B : Fin dnum → ∀ i : Fin k, Ciphertext d (B.init.q i))
    (autk_aux : Fin dnum → ∀ r : Fin k_aux, Ciphertext d (B_aux.q r)) :
    let keys : CKKSRNSHybridKeysResidues :=
      ⟨rnsRelinKeyResidues B rlk,
        List.ofFn fun j => rnsCtResidues B.init (autk_B j),
        List.ofFn fun j => rnsCtResidues B_aux (autk_aux j)⟩
    decode hd Δ (Negacyclic.ofCoeffs fun j : Fin d =>
        (ckksRNSHybridPipelineResidues d t g (List.ofFn B.q) (List.ofFn B_aux.q)
          (rnsBlockAssignResidues π) (rnsPolyResidues B s) (rnsPolyResidues B.init s')
          (rnsPolyResidues B a₁) (rnsPolyResidues B a₂)
          (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
          (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys).getD j.val 0) =
      let ctMul := rnsMulRescale B rlk (rnsEncrypt B s a₁ m₁ e₁) (rnsEncrypt B s a₂ m₂ e₂)
      let ctAut := rnsBlockHybridModUpFastAutomorphKeySwitch π B.init B_aux t g hg
        autk_B autk_aux ctMul
      rnsDecrypt hd B.init Δ s' ctAut := by
  by_cases hd2 : 2 ≤ d
  · by_cases hΔ : Δ = 0
    · subst hΔ
      funext j
      simp [rnsDecrypt_eq, decode_apply]
    · dsimp only [ckksRNSHybridPipelineResidues]
      rw [ckksRNSEncryptResidues_eq, ckksRNSEncryptResidues_eq, ckksRNSMulRescaleResidues_eq,
        ofFn_init_q B, rnsBlockHybridModUpFastAutomorphKeySwitchResidues_eq π B.init B_aux t g hg
          (fun _ => hcop_BP hd2 hΔ) (fun _ => hcop_tP hd2 hΔ)]
      exact ckksRNSPhaseIntResidues_decode_eq hd B.init Δ s' _
  · funext j
    have hlt : d / 2 = 0 := by omega
    exact Fin.elim0 (hlt ▸ j)

private theorem ciPack_zero {R : Type*} [Ring R] (n : ℕ) : ciPack n (0 : Fin n → R) = 0 := by
  ext k
  rw [ciPack_coeffs]
  split_ifs <;> simp

private theorem ciToRLWE_zero {m q' : ℕ} : ciToRLWE (⟨0, 0⟩ : CICiphertext m q') = 0 := by
  ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ m * 2) => p.coeffs i)
    (ciPack_zero (R := ZMod q') (2 ^ m))

private theorem ciPackResidues_zero_q0 (n : ℕ) (l : List ℕ) (hl : AllZero l) :
    AllZero (ciPackResidues n 0 l) := by
  intro x hx
  simp only [ciPackResidues, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  simp [List.getD_eq_getElem?_getD, getD_eq_zero_of_mem_zero hl]

private theorem ciRotateResidues_zero_q0 (n b ℓ r : ℕ) (rk : List (List ℕ × List ℕ))
    (ct : List ℕ × List ℕ) (h1 : AllZero ct.1) (h2 : AllZero ct.2) :
    AllZero (ciRotateResidues n 0 b ℓ r rk ct).1 ∧
    AllZero (ciRotateResidues n 0 b ℓ r rk ct).2 := by
  set k := powMod (2 * (n * 2)) 5 r
  have hg1 := galoisAutomorphResidues_zero_Q0 (n * 2) k _ (ciPackResidues_zero_q0 n _ h1)
  have hg2 := galoisAutomorphResidues_zero_Q0 (n * 2) k _ (ciPackResidues_zero_q0 n _ h2)
  have hdec : ∀ p ∈ ciDecompResidues n 0 b (min rk.length ℓ)
      ((galoisAutomorphResidues (n * 2) 0 k (ciPackResidues n 0 ct.1)).take n), AllZero p := by
    intro p hp
    simp only [ciDecompResidues, List.mem_map] at hp
    obtain ⟨q0, hq0, rfl⟩ := hp
    exact ciPackResidues_zero_q0 n _ (polyDecompResidues_zero_Q0 n b (min rk.length ℓ) _
      (fun x hx => hg1 x (List.mem_of_mem_take hx)) q0 hq0)
  have hp2 := padResidues_eq_replicate_zero (n * 2) 0 _ hg2
  exact ⟨fun _ hx => subResidues_zero_Q0 (n * 2) _ _ _ (fun _ hy => List.eq_of_mem_replicate hy)
      hdec _ (List.mem_of_mem_take hx),
    fun _ hx => (hp2 ▸ subResidues_zero_Q0 (n * 2) _ _ _
      (fun _ hy => List.eq_of_mem_replicate hy) hdec) _ (List.mem_of_mem_take hx)⟩

private theorem ciRotate_zero_spec {m q' ℓ : ℕ} (b r : ℕ)
    (rk : KeySwitchKey (2 ^ (m + 1)) q' ℓ) :
    ciRotate b ℓ r rk (⟨0, 0⟩ : CICiphertext m q') = ⟨0, 0⟩ := by
  have hcd : ∀ j, ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j = 0 := fun j => by
    rw [ciDecomp_apply]
    ext k
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.zero_div, Nat.zero_mod, Nat.cast_zero,
      Negacyclic.coeffs_zero]
    exact congrArg (fun p : Negacyclic ℤ (2 ^ m * 2) => p.coeffs ⟨k.val, by omega⟩)
      (ciPack_zero (R := ℤ) (2 ^ m))
  have haut : (ciToRLWE (⟨0, 0⟩ : CICiphertext m q')).mapAut
      (Nat.powMod 5 r (2 * 2 ^ (m + 1))) (odd_powMod_five (m + 1) r) = 0 := by
    rw [ciToRLWE_zero]
    ext i <;> exact congrArg (fun p : Negacyclic (ZMod q') (2 ^ (m + 1)) => p.coeffs i)
      (map_zero _)
  have hunp0 : ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ (m + 1))) = 0 := by
    funext i
    change ciUnpack (2 ^ m) (0 : Negacyclic (ZMod q') (2 ^ m * 2)) i = 0
    rw [ciUnpack_apply]
    rfl
  dsimp only [ciRotate]
  rw [haut, show (Vector.ofFn (ciDecomp b ℓ
      (ciUnpack (2 ^ m) (0 : Ciphertext (2 ^ (m + 1)) q').mask))).get =
      fun j => ciDecomp b ℓ (0 : Fin (2 ^ m) → ZMod q') j from by
    funext j
    change (Vector.ofFn (ciDecomp b ℓ _))[j.val] = _
    rw [Vector.getElem_ofFn]
    exact congrArg (fun x => ciDecomp b ℓ x j) hunp0,
    keySwitchWith_zero_u rk _ hcd 0 rfl, materializeCiphertext_eq]
  ext i <;> exact congrArg (fun f : Fin (2 ^ m) → ZMod q' => f i) hunp0

/-- Exact unconditional agreement for `ckksConjugateInvariantPipelineResidues` for all
`m, q, q', b, ℓ, r : ℕ` (collapsing identically to zero when `q ≤ 1` or `q' ≤ 1`). -/
theorem ckksConjugateInvariantPipelineResidues_eq {m q q' ℓ : ℕ} (b r : ℕ)
    (s : Fin (2 ^ m) → ℤ) (a₁ a₂ : Fin (2 ^ m) → ZMod q)
    (m₁ e₁ m₂ e₂ : Negacyclic ℤ (2 ^ (m + 1))) (s' : Negacyclic (ZMod q') (2 ^ (m + 1)))
    (rlk : KeySwitchKey (2 ^ (m + 1)) q ℓ) (rk : KeySwitchKey (2 ^ (m + 1)) q' ℓ) :
    let keys : CKKSCIKeysResidues := ⟨kskResidues rlk, kskResidues rk⟩
    ckksConjugateInvariantPipelineResidues (2 ^ m) q q' b ℓ r
        (List.ofFn s) (polyResidues a₁) (polyResidues a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) (polyResidues s'.coeffs) keys =
      let ctMul := ciMulRescale q q' b ℓ rlk (ciEncrypt s a₁ m₁ e₁) (ciEncrypt s a₂ m₂ e₂)
      let ctRot := ciRotate b ℓ r rk ctMul
      List.ofFn (centerLiftPoly ((ciToRLWE ctRot).phase s')).coeffs := by
  by_cases hcol : q = 0 ∨ q' = 0
  · have hcol' : q ≤ 1 ∨ q' ≤ 1 := hcol.imp (fun h => by omega) (fun h => by omega)
    have hspec_zero : ciMulRescale q q' b ℓ rlk (ciEncrypt s a₁ m₁ e₁) (ciEncrypt s a₂ m₂ e₂) =
        ⟨0, 0⟩ := by
      dsimp only [ciMulRescale, ciRescale]
      ext i
      · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
        simp [modulusSwitch_zero_of_le_one hcol']
      · change (Vector.ofFn fun j => ZMod.modulusSwitch q' _)[i.val] = 0
        simp [modulusSwitch_zero_of_le_one hcol']
    have hmul_lhs : ciMulRescaleResidues (2 ^ m) q q' b ℓ (kskResidues rlk)
        (ciEncryptResidues (2 ^ m) q (List.ofFn s) (polyResidues a₁)
          (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs))
        (ciEncryptResidues (2 ^ m) q (List.ofFn s) (polyResidues a₂)
          (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs)) =
        (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) := by
      by_cases hq : q = 0
      · subst hq
        exact ciMulRescaleResidues_zero_q _ _ _ _ _ _ _
      · rw [ciEncryptResidues_eq hq, ciEncryptResidues_eq hq, ciMulRescaleResidues_eq, hspec_zero]
        exact Prod.ext polyResidues_zero polyResidues_zero
    have hrot_spec := ciRotate_zero_spec b r rk
    dsimp only [ckksConjugateInvariantPipelineResidues]
    rw [hmul_lhs, hspec_zero, hrot_spec, ciToRLWE_zero]
    by_cases hq'0 : q' = 0
    · subst hq'0
      have hrz := ciRotateResidues_zero_q0 (2 ^ m) b ℓ r (kskResidues rk)
        (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0)
        (fun _ hx => List.eq_of_mem_replicate hx) (fun _ hx => List.eq_of_mem_replicate hx)
      rw [ckksDecryptIntResidues_zero_ct _ _ _ _
        (ciPackResidues_zero_q0 _ _ hrz.1) (ciPackResidues_zero_q0 _ _ hrz.2)]
      simp only [Ciphertext.phase_zero]
      exact (List.ofFn_const _ _).symm
    · have hct0 : (List.replicate (2 ^ m) 0, List.replicate (2 ^ m) 0) =
          ciCtResidues (⟨0, 0⟩ : CICiphertext m q') :=
        Prod.ext polyResidues_zero.symm polyResidues_zero.symm
      rw [hct0, ciRotateResidues_eq b r (fun _ => hq'0), ciToRLWEResidues_eq (fun _ => hq'0),
        show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm,
        ckksDecryptIntResidues_eq (fun _ => hq'0), hrot_spec, ciToRLWE_zero]
  · push Not at hcol
    have hq : q ≠ 0 := by omega
    have hq' : q' ≠ 0 := by omega
    dsimp only [ckksConjugateInvariantPipelineResidues]
    rw [ciEncryptResidues_eq hq, ciEncryptResidues_eq hq, ciMulRescaleResidues_eq,
      ciRotateResidues_eq b r (fun _ => hq'), ciToRLWEResidues_eq (fun _ => hq'),
      show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm,
      ckksDecryptIntResidues_eq (fun _ => hq')]

/-- Exact agreement for `ckksStdToCIPipelineResidues` whenever `Odd q`. -/
theorem ckksStdToCIPipelineResidues_eq {m q ℓ : ℕ} (b r : ℕ) (hodd : Odd q)
    (s a : Negacyclic (ZMod q) (2 ^ (m + 1))) (msg err : Negacyclic ℤ (2 ^ (m + 1)))
    (s' : Negacyclic (ZMod q) (2 ^ (m + 1))) (rk : KeySwitchKey (2 ^ (m + 1)) q ℓ) :
    ckksStdToCIPipelineResidues (2 ^ m) q b ℓ r (polyResidues s.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn err.coeffs) (polyResidues s'.coeffs)
        (kskResidues rk) =
      let ctCI := stdToCIHalf (encrypt s a msg err)
      let ctRot := ciRotate b ℓ r rk ctCI
      List.ofFn (centerLiftPoly ((ciToRLWE ctRot).phase s')).coeffs := by
  have hq : q ≠ 0 := fun h => by simp [h] at hodd
  dsimp only [ckksStdToCIPipelineResidues]
  rw [show 2 ^ m * 2 = 2 ^ (m + 1) from (pow_succ 2 m).symm,
    ckksEncryptResidues_eq (fun _ => hq), stdToCIHalfResidues_eq hodd,
    ciRotateResidues_eq b r (fun _ => hq), ciToRLWEResidues_eq (fun _ => hq),
    ckksDecryptIntResidues_eq (fun _ => hq)]

/-- Exact agreement between `ckksNTTEncryptResidues` and `ctResidues (CKKS.encrypt s a msg err)`
under `(ψ : ZMod q) ^ (2 ^ m) = -1` and `Nat.Coprime (2 ^ m) q`. -/
theorem ckksNTTEncryptResidues_eq {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (s a : Negacyclic (ZMod q) (2 ^ m)) (msg err : Negacyclic ℤ (2 ^ m)) :
    ckksNTTEncryptResidues m q ψ (polyResidues s.coeffs) (polyResidues a.coeffs)
        (List.ofFn msg.coeffs) (List.ofFn err.coeffs) =
      ctResidues (encrypt s a msg err) := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  have has : negacyclicNTTMulResidues m q ψ (polyResidues a.coeffs) (polyResidues s.coeffs) =
      polyResidues (a * s).coeffs := by
    rw [negacyclicNTTMulResidues_eq_negacyclicMulResidues hζ hcopN]
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs s.coeffs
  dsimp only [ckksNTTEncryptResidues, ctResidues]
  rw [encrypt_eq]
  simp only [padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    Negacyclic.ofCoeffs_coeffs, has, List.length_ofFn, Nat.sub_self, List.replicate_zero,
    List.append_nil]
  refine Prod.ext rfl (List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_)
  have hid : i < 2 ^ m := by simpa [polyResidues] using hi
  simp only [List.getElem_map, List.getElem_zip, polyResidues, List.getElem_ofFn,
    Negacyclic.coeffs_add, Pi.add_apply, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp [add_assoc]

/-- Exact agreement between `ckksNTTDecryptIntResidues` and `List.ofFn (centerLiftPoly (ct.phase
s)).coeffs` under `(ψ : ZMod q) ^ (2 ^ m) = -1` and `Nat.Coprime (2 ^ m) q`. -/
theorem ckksNTTDecryptIntResidues_eq {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (s : Negacyclic (ZMod q) (2 ^ m)) (ct : Ciphertext (2 ^ m) q) :
    ckksNTTDecryptIntResidues m q ψ (polyResidues s.coeffs) (ctResidues ct) =
      List.ofFn (centerLiftPoly (ct.phase s)).coeffs := by
  dsimp only [ckksNTTDecryptIntResidues]
  rw [negacyclicNTTMulResidues_eq_negacyclicMulResidues hζ hcopN]
  exact ckksDecryptIntResidues_eq (fun _ => (neZero_of_natCast_pow_eq_neg_one hζ).out) s ct

/-- Exact centered integer plaintext recovery when cross-pairing `ckksNTTEncryptResidues` with
schoolbook `ckksDecryptIntResidues` under `(ψ : ZMod q) ^ (2 ^ m) = -1`,
`Nat.Coprime (2 ^ m) q`, and `2 * |msg.coeffs i + err.coeffs i| < q`. -/
theorem ckksNTTEncryptDecryptResidues_recover {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (s a : Negacyclic (ZMod q) (2 ^ m)) (msg err : Negacyclic ℤ (2 ^ m))
    (hb : ∀ i : Fin (2 ^ m), 2 * |msg.coeffs i + err.coeffs i| < (q : ℤ)) :
    ckksDecryptIntResidues (2 ^ m) q (polyResidues s.coeffs)
        (ckksNTTEncryptResidues m q ψ (polyResidues s.coeffs) (polyResidues a.coeffs)
          (List.ofFn msg.coeffs) (List.ofFn err.coeffs)) =
      List.ofFn (msg + err).coeffs := by
  rw [ckksNTTEncryptResidues_eq hζ hcopN,
    ckksDecryptIntResidues_eq (fun _ => (neZero_of_natCast_pow_eq_neg_one hζ).out)]
  refine congrArg List.ofFn <| funext fun i => ?_
  have hph : ((encrypt s a msg err).phase s).coeffs i =
      ((msg.coeffs i + err.coeffs i : ℤ) : ZMod q) := by
    simp [Ciphertext.phase, encrypt_eq, castPoly, coeffs_mapPoly]
    ring
  rw [coeffs_centerLiftPoly, hph, Negacyclic.coeffs_add, Pi.add_apply]
  exact Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt (hb i)

/-! ### 4. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `ckksBootstrapLinearPipelineResidues` is computable in uniform polynomial time with unary `d`
and all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksBootstrapLinearPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {hi : α → Bool} {d q q₀ Q b ℓ : α → ℕ} {s s' a₁ a₂ : α → List ℕ}
    {m₁ e₁ m₂ e₂ : α → List ℤ} {keys : α → CKKSBootstrapFFTKeysResidues}
    (hhi : ComputableInPolyTime hi enc encBool)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hQ : ComputableInPolyTime Q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (ha₁ : ComputableInPolyTime a₁ enc (encList encNat))
    (ha₂ : ComputableInPolyTime a₂ enc (encList encNat))
    (hm₁ : ComputableInPolyTime m₁ enc (encList encIntBin))
    (he₁ : ComputableInPolyTime e₁ enc (encList encIntBin))
    (hm₂ : ComputableInPolyTime m₂ enc (encList encIntBin))
    (he₂ : ComputableInPolyTime e₂ enc (encList encIntBin))
    (hkeys : ComputableInPolyTime keys enc encCKKSBootstrapFFTKeysResidues) :
    ComputableInPolyTime (fun x => ckksBootstrapLinearPipelineResidues (hi x) (d x) (q x) (q₀ x)
      (Q x) (b x) (ℓ x) (s x) (s' x) (a₁ x) (a₂ x) (m₁ x) (e₁ x) (m₂ x) (e₂ x) (keys x))
      enc (encList encIntBin) := by
  unfold ckksBootstrapLinearPipelineResidues
  realize_ppt

/-- `ckksRNSHybridPipelineResidues` is computable in uniform polynomial time with unary `d` and all
other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksRNSHybridPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {d t g : α → ℕ} {qs qs_aux assign : α → List ℕ} {s s' a₁ a₂ : α → List (List ℕ)}
    {m₁ e₁ m₂ e₂ : α → List ℤ} {keys : α → CKKSRNSHybridKeysResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat) (hg : ComputableInPolyTime g enc encNat)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hqs_aux : ComputableInPolyTime qs_aux enc (encList encNat))
    (hassign : ComputableInPolyTime assign enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (hs' : ComputableInPolyTime s' enc encPolyVecResidues)
    (ha₁ : ComputableInPolyTime a₁ enc encPolyVecResidues)
    (ha₂ : ComputableInPolyTime a₂ enc encPolyVecResidues)
    (hm₁ : ComputableInPolyTime m₁ enc (encList encIntBin))
    (he₁ : ComputableInPolyTime e₁ enc (encList encIntBin))
    (hm₂ : ComputableInPolyTime m₂ enc (encList encIntBin))
    (he₂ : ComputableInPolyTime e₂ enc (encList encIntBin))
    (hkeys : ComputableInPolyTime keys enc encCKKSRNSHybridKeysResidues) :
    ComputableInPolyTime (fun x => ckksRNSHybridPipelineResidues (d x) (t x) (g x) (qs x)
      (qs_aux x) (assign x) (s x) (s' x) (a₁ x) (a₂ x) (m₁ x) (e₁ x) (m₂ x) (e₂ x) (keys x))
      enc (encList encIntBin) := by
  unfold ckksRNSHybridPipelineResidues
  realize_ppt

/-- `ckksConjugateInvariantPipelineResidues` is computable in uniform polynomial time with unary
`n` and all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksConjugateInvariantPipelineResidues {α : Type}
    {enc : α ↪ List Bool} {n q q' b ℓ r : α → ℕ} {s m₁ e₁ m₂ e₂ : α → List ℤ}
    {a₁ a₂ s' : α → List ℕ} {keys : α → CKKSCIKeysResidues}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hr : ComputableInPolyTime r enc encNat)
    (hs : ComputableInPolyTime s enc (encList encIntBin))
    (ha₁ : ComputableInPolyTime a₁ enc (encList encNat))
    (ha₂ : ComputableInPolyTime a₂ enc (encList encNat))
    (hm₁ : ComputableInPolyTime m₁ enc (encList encIntBin))
    (he₁ : ComputableInPolyTime e₁ enc (encList encIntBin))
    (hm₂ : ComputableInPolyTime m₂ enc (encList encIntBin))
    (he₂ : ComputableInPolyTime e₂ enc (encList encIntBin))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hkeys : ComputableInPolyTime keys enc encCKKSCIKeysResidues) :
    ComputableInPolyTime (fun x => ckksConjugateInvariantPipelineResidues (n x) (q x) (q' x)
      (b x) (ℓ x) (r x) (s x) (a₁ x) (a₂ x) (m₁ x) (e₁ x) (m₂ x) (e₂ x) (s' x) (keys x))
      enc (encList encIntBin) := by
  have hn2 : ComputableInPolyTime (fun x => n x * 2) enc encUnary := by realize_ppt
  unfold ckksConjugateInvariantPipelineResidues
  realize_ppt

/-- `ckksStdToCIPipelineResidues` is computable in uniform polynomial time with unary `n` and all
other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksStdToCIPipelineResidues {α : Type} {enc : α ↪ List Bool}
    {n q b ℓ r : α → ℕ} {s a s' : α → List ℕ} {m e : α → List ℤ}
    {rk : α → List (List ℕ × List ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin))
    (hs' : ComputableInPolyTime s' enc (encList encNat))
    (hrk : ComputableInPolyTime rk enc encKeySwitchKeyResidues) :
    ComputableInPolyTime (fun x => ckksStdToCIPipelineResidues (n x) (q x) (b x) (ℓ x) (r x)
      (s x) (a x) (m x) (e x) (s' x) (rk x)) enc (encList encIntBin) := by
  have hn2 : ComputableInPolyTime (fun x => n x * 2) enc encUnary := by realize_ppt
  unfold ckksStdToCIPipelineResidues
  realize_ppt

/-- `ckksNTTEncryptResidues` is computable in uniform polynomial time with unary `2 ^ m` and all
other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksNTTEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {m q ψ : α → ℕ} {s a : α → List ℕ} {msg err : α → List ℤ}
    (hd : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hψ : ComputableInPolyTime ψ enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hmsg : ComputableInPolyTime msg enc (encList encIntBin))
    (herr : ComputableInPolyTime err enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => ckksNTTEncryptResidues (m x) (q x) (ψ x) (s x) (a x)
      (msg x) (err x)) enc encCtResidues := by
  have hpa : ComputableInPolyTime (fun x => padResidues (2 ^ m x) (q x) (a x))
      enc (encList encNat) := by realize_ppt
  have hps : ComputableInPolyTime (fun x => padResidues (2 ^ m x) (q x) (s x))
      enc (encList encNat) := by realize_ppt
  have has := computableInPolyTime_negacyclicNTTMulResidues hd hq hψ hpa hps
  have hmp : ComputableInPolyTime
      (fun x => (msg x).take (2 ^ m x) ++ List.replicate (2 ^ m x - (msg x).length) 0)
      enc (encList encIntBin) := by realize_ppt
  have hep : ComputableInPolyTime
      (fun x => (err x).take (2 ^ m x) ++ List.replicate (2 ^ m x - (err x).length) 0)
      enc (encList encIntBin) := by realize_ppt
  have hstep : ComputableInPolyTime
      (fun p : ℕ × ((ℕ × ℤ) × ℤ) => (((p.2.1.1 : ℤ) + p.2.1.2 + p.2.2) % (p.1 : ℤ)).toNat)
      (encProd encNat (encProd (encProd encNat encIntBin) encIntBin)) encNat := by
    have hq' := ComputableInPolyTime.fst encNat (encProd (encProd encNat encIntBin) encIntBin)
    have hr := ComputableInPolyTime.snd encNat (encProd (encProd encNat encIntBin) encIntBin)
    have hsum := ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add'
        (ComputableInPolyTime.intBin_natCast.comp hr.fst'.fst') hr.fst'.snd') hr.snd'
    exact ComputableInPolyTime.intBin_emodNat' hsum hq'
  have hbody := ComputableInPolyTime.mapWith hstep hq (by realize_ppt : ComputableInPolyTime
    (fun x => ((negacyclicNTTMulResidues (m x) (q x) (ψ x)
      (padResidues (2 ^ m x) (q x) (a x)) (padResidues (2 ^ m x) (q x) (s x))).zip
      ((msg x).take (2 ^ m x) ++ List.replicate (2 ^ m x - (msg x).length) 0)).zip
      ((err x).take (2 ^ m x) ++ List.replicate (2 ^ m x - (err x).length) 0))
    enc (encList (encProd (encProd encNat encIntBin) encIntBin)))
  exact hpa.prod hbody

/-- `ckksNTTDecryptIntResidues` is computable in uniform polynomial time with unary `2 ^ m` and
all other inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksNTTDecryptIntResidues {α : Type} {enc : α ↪ List Bool}
    {m q ψ : α → ℕ} {s : α → List ℕ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hψ : ComputableInPolyTime ψ enc encNat)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime (fun x => ckksNTTDecryptIntResidues (m x) (q x) (ψ x) (s x) (ct x))
      enc (encList encIntBin) := by
  have hpc1 : ComputableInPolyTime (fun x => padResidues (2 ^ m x) (q x) (ct x).1)
      enc (encList encNat) := by realize_ppt
  have hps : ComputableInPolyTime (fun x => padResidues (2 ^ m x) (q x) (s x))
      enc (encList encNat) := by realize_ppt
  have hmul := computableInPolyTime_negacyclicNTTMulResidues hd hq hψ hpc1 hps
  unfold ckksNTTDecryptIntResidues
  dsimp only
  realize_ppt

/-! ### 5. Concrete Active, Boundary, and Guard-Separation Witnesses -/

-- Witness 1: Active cross-paired NTT exact plaintext recovery (`m = 2, d = 4, q = 17, ψ = 2`),
-- active `ckksBootstrapLinearPipelineResidues` (`m = 2, d = 4, q = 17, q₀ = 7, Q = 19, b = 3,
-- ℓ = 2`), active `ckksRNSHybridPipelineResidues` (`qs = [17, 19], qs_aux = [23], d = 2`), and
-- active `ckksConjugateInvariantPipelineResidues` / `ckksStdToCIPipelineResidues` (`m = 1, n = 2,
-- q = 17, q' = 7, b = 3, ℓ = 2, r = 1`).
private example :
    let p17 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let s : Negacyclic (ZMod 17) 4 := p17 1 16 0 1
    let a : Negacyclic (ZMod 17) 4 := p17 3 5 2 4
    let msg : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -3, 1, -4]
    let err : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 2]
    let ct := ckksNTTEncryptResidues 2 17 2 (polyResidues s.coeffs) (polyResidues a.coeffs)
      (List.ofFn msg.coeffs) (List.ofFn err.coeffs)
    (2 : ZMod 17) ^ 4 = -1 ∧
    ckksDecryptIntResidues 4 17 (polyResidues s.coeffs) ct = [3, -3, 0, -2] ∧
    ckksNTTDecryptIntResidues 2 17 2 (polyResidues s.coeffs) ct = [3, -3, 0, -2] ∧
    ckksDecryptIntResidues 4 17 (polyResidues s.coeffs) ct = List.ofFn (msg + err).coeffs ∧
    -- Concrete `≠` separation for `hζ` (`ψ = 1`, `(1 : ZMod 17) ^ 4 ≠ -1`) and `hcopN` (`q = 2`).
    ckksDecryptIntResidues 4 17 (polyResidues (p17 0 1 0 0).coeffs)
      (ckksNTTEncryptResidues 2 17 1 (polyResidues (p17 0 1 0 0).coeffs)
        (polyResidues (p17 0 0 0 1).coeffs) [0, 0, 0, 0] [0, 0, 0, 0]) ≠
      [0, 0, 0, 0] ∧
    ckksDecryptIntResidues 2 2
      (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
      (ckksNTTEncryptResidues 1 2 1
        (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
        (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
        [0, 0] [0, 0]) ≠
      [0, 0] := by
  intro p17 s a msg err ct
  have hζ : (2 : ZMod 17) ^ 4 = -1 := by decide
  have hcop : Nat.Coprime (2 ^ 2) 17 := by decide
  have hb : ∀ i : Fin 4, 2 * |msg.coeffs i + err.coeffs i| < (17 : ℤ) := by decide
  have hpin1 : ckksDecryptIntResidues 4 17 (polyResidues s.coeffs) ct = [3, -3, 0, -2] := by
    have : Fact (1 < 17) := ⟨by decide⟩
    dsimp only [ct, ckksNTTEncryptResidues, negacyclicNTTMulResidues, negacyclicINTTResidues]
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 : ℕ) : ZMod 17) 9 (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 ^ 2 : ℕ) : ZMod 17) 13 (by decide)]
    decide +kernel
  have hpin2 : ckksNTTDecryptIntResidues 2 17 2 (polyResidues s.coeffs) ct = [3, -3, 0, -2] := by
    have : Fact (1 < 17) := ⟨by decide⟩
    dsimp only [ct, ckksNTTEncryptResidues, ckksNTTDecryptIntResidues,
      negacyclicNTTMulResidues, negacyclicINTTResidues]
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 : ℕ) : ZMod 17) 9 (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 ^ 2 : ℕ) : ZMod 17) 13 (by decide)]
    decide +kernel
  have hsep1 : ckksDecryptIntResidues 4 17 (polyResidues (p17 0 1 0 0).coeffs)
      (ckksNTTEncryptResidues 2 17 1 (polyResidues (p17 0 1 0 0).coeffs)
        (polyResidues (p17 0 0 0 1).coeffs) [0, 0, 0, 0] [0, 0, 0, 0]) ≠
      [0, 0, 0, 0] := by
    have : Fact (1 < 17) := ⟨by decide⟩
    dsimp only [ckksNTTEncryptResidues, negacyclicNTTMulResidues, negacyclicINTTResidues]
    rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((1 : ℕ) : ZMod 17) 1 (by decide),
      ZMod.inv_eq_of_mul_eq_one 17 ((2 ^ 2 : ℕ) : ZMod 17) 13 (by decide)]
    decide +kernel
  have hsep2 : ckksDecryptIntResidues 2 2
      (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
      (ckksNTTEncryptResidues 1 2 1
        (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
        (polyResidues (Negacyclic.ofCoeffs ![0, 1] : Negacyclic (ZMod 2) 2).coeffs)
        [0, 0] [0, 0]) ≠
      [0, 0] := by
    have hinv2 : BinaryGcd.modInv 2 2 = 1 := by
      unfold BinaryGcd.modInv
      decide
    have hinv1 : BinaryGcd.modInv 1 2 = 1 := by
      unfold BinaryGcd.modInv
      decide
    dsimp only [ckksNTTEncryptResidues, negacyclicNTTMulResidues, negacyclicINTTResidues]
    rw [show (2 ^ 1 : ℕ) = 2 from rfl, hinv1, hinv2]
    decide +kernel
  exact ⟨hζ, hpin1, hpin2, ckksNTTEncryptDecryptResidues_recover hζ hcop s a msg err hb,
    hsep1, hsep2⟩

private example :
    let p17 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let p19 (a b c d : ℕ) : Negacyclic (ZMod 19) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let ksk17 : KeySwitchKey 4 17 2 :=
      ⟨![⟨p17 1 2 0 1, p17 2 1 3 0⟩, ⟨p17 0 1 2 1, p17 1 0 1 2⟩]⟩
    let ksk19 : KeySwitchKey 4 19 2 :=
      ⟨![⟨p19 1 0 2 1, p19 2 1 0 3⟩, ⟨p19 0 2 1 1, p19 1 1 2 0⟩]⟩
    let s : Negacyclic (ZMod 17) 4 := p17 1 16 0 1
    let s' : Negacyclic (ZMod 19) 4 := p19 1 0 18 1
    let a₁ : Negacyclic (ZMod 17) 4 := p17 3 5 2 4
    let a₂ : Negacyclic (ZMod 17) 4 := p17 2 1 4 3
    let m₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, 0]
    let m₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let e₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let rotPow : Fin 2 → KeySwitchKey 4 19 2 := fun _ => ksk19
    let diagS2C : Fin 1 → Fin 2 → Negacyclic ℤ 4 :=
      fun _ j => if j.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0]
        else Negacyclic.ofCoeffs ![0, 1, 0, 0]
    let diagC2S : Fin 1 → Fin 2 → Negacyclic ℤ 4 :=
      fun _ j => if j.val = 0 then Negacyclic.ofCoeffs ![1, 1, 0, 0]
        else Negacyclic.ofCoeffs ![0, 0, 1, 0]
    let keys : CKKSBootstrapFFTKeysResidues :=
      ⟨kskResidues ksk17, List.ofFn fun j => kskResidues (rotPow j),
        kskResidues ksk19,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diagS2C st j).coeffs,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diagC2S st j).coeffs⟩
    (ckksBootstrapLinearPipelineResidues true 4 17 7 19 3 2
        (polyResidues s.coeffs) (polyResidues s'.coeffs)
        (polyResidues a₁.coeffs) (polyResidues a₂.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys = [1, 6, 8, 9]) ∧
    (ckksBootstrapLinearPipelineResidues true 4 17 7 19 3 2
        (polyResidues s.coeffs) (polyResidues s'.coeffs)
        (polyResidues a₁.coeffs) (polyResidues a₂.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys =
      let ctMul := rescale 17 7 (mulRelin 3 2 ksk17 (encrypt s a₁ m₁ e₁)
        (encrypt s a₂ m₂ e₂))
      let ctUp := modRaise 7 19 ctMul
      let ctS2C := slotToCoeffFFT (m := 2) 3 rotPow diagS2C ctUp ctUp
      let ctC2S := coeffToSlotHalfFFT (m := 2) true 3 rotPow ksk19 diagC2S ctS2C
      List.ofFn (centerLiftPoly (ctC2S.phase s')).coeffs) := by
  intro p17 p19 ksk17 ksk19 s s' a₁ a₂ m₁ m₂ e₁ e₂ rotPow diagS2C diagC2S keys
  exact ⟨by decide +kernel,
    ckksBootstrapLinearPipelineResidues_eq (m := 2) (q := 17) (q₀ := 7) (Q := 19) (ℓ := 2)
      true 3 (fun _ _ => by decide) s a₁ a₂ s' m₁ e₁ m₂ e₂ ksk17 rotPow ksk19
      diagS2C diagC2S⟩

private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let Baux : RNSBasis 1 :=
      { q := ![23]
        hq := fun i => by
          fin_cases i
          decide
        hcop := fun i j h => absurd (Subsingleton.elim i j) h }
    let π : RNSBlockPartition 1 1 :=
      { assign := fun _ => 0, hsurj := fun y => ⟨0, Subsingleton.elim _ y⟩ }
    let s : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let s' : ∀ i : Fin 1, Negacyclic (ZMod (B.init.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let a₁ : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let a₂ : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![5, 2]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let m₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 3]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let rlk : Fin 2 → ∀ j : Fin 2, Ciphertext 2 (B.q j) :=
      fun _ _ => ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![1, 4]⟩
    let autkB : Fin 1 → ∀ i : Fin 1, Ciphertext 2 (B.init.q i) :=
      fun _ _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 1]⟩
    let autkAux : Fin 1 → ∀ r : Fin 1, Ciphertext 2 (Baux.q r) :=
      fun _ _ => ⟨Negacyclic.ofCoeffs ![2, 1], Negacyclic.ofCoeffs ![1, 2]⟩
    let keys : CKKSRNSHybridKeysResidues :=
      ⟨rnsRelinKeyResidues B rlk, List.ofFn fun j => rnsCtResidues B.init (autkB j),
        List.ofFn fun j => rnsCtResidues Baux (autkAux j)⟩
    (ckksRNSHybridPipelineResidues 2 2 3 (List.ofFn B.q) (List.ofFn Baux.q)
        (rnsBlockAssignResidues π) (rnsPolyResidues B s) (rnsPolyResidues B.init s')
        (rnsPolyResidues B a₁) (rnsPolyResidues B a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys = [8, 1]) ∧
    (ckksRNSHybridPipelineResidues 2 2 3 (List.ofFn B.q) (List.ofFn Baux.q)
        (rnsBlockAssignResidues π) (rnsPolyResidues B s) (rnsPolyResidues B.init s')
        (rnsPolyResidues B a₁) (rnsPolyResidues B a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys =
      let ctMul := rnsMulRescale B rlk (rnsEncrypt B s a₁ m₁ e₁) (rnsEncrypt B s a₂ m₂ e₂)
      let ctAut := rnsBlockHybridModUpFastAutomorphKeySwitch π B.init Baux 2 3 (by decide)
        autkB autkAux ctMul
      List.ofFn (centerLiftPoly ((rnsPolyEquiv B.init 2).symm fun i =>
        (ctAut i).phase (s' i))).coeffs) := by
  intro B Baux π
  exact ⟨by decide +kernel,
    ckksRNSHybridPipelineResidues_eq π B Baux 2 3 (by decide)
      (fun _ _ => by decide) (fun _ _ _ => by decide) _ _ _ _ _ _ _ _ _ _ _⟩

private example :
    let p17 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let ksk17 : KeySwitchKey 4 17 2 :=
      ⟨![⟨p17 1 2 0 1, p17 2 1 3 0⟩, ⟨p17 0 1 2 1, p17 1 0 1 2⟩]⟩
    let s : Fin 2 → ℤ := ![1, -1]
    let a₁ : Fin 2 → ZMod 17 := ![3, 5]
    let a₂ : Fin 2 → ZMod 17 := ![1, 4]
    let m₁ : Negacyclic ℤ 4 := ciPack 2 ![2, -1]
    let m₂ : Negacyclic ℤ 4 := ciPack 2 ![1, 2]
    let e₁ : Negacyclic ℤ 4 := ciPack 2 ![1, 0]
    let e₂ : Negacyclic ℤ 4 := ciPack 2 ![0, -1]
    let s7 : Negacyclic (ZMod 7) 4 := Negacyclic.ofCoeffs ![1, 6, 0, 1]
    let s17 : Negacyclic (ZMod 17) 4 := p17 1 16 0 1
    let a17 : Negacyclic (ZMod 17) 4 := p17 3 5 2 4
    let rk7 : KeySwitchKey 4 7 2 :=
      ⟨![⟨Negacyclic.ofCoeffs ![1, 2, 0, 1], Negacyclic.ofCoeffs ![2, 0, 1, 3]⟩,
         ⟨Negacyclic.ofCoeffs ![0, 1, 2, 1], Negacyclic.ofCoeffs ![1, 2, 0, 1]⟩]⟩
    let keys : CKKSCIKeysResidues := ⟨kskResidues ksk17, kskResidues rk7⟩
    (ckksConjugateInvariantPipelineResidues 2 17 7 3 2 1
        (List.ofFn s) (polyResidues a₁) (polyResidues a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) (polyResidues s7.coeffs) keys =
      [-3, -2, 0, 2]) ∧
    (ckksConjugateInvariantPipelineResidues 2 17 7 3 2 1
        (List.ofFn s) (polyResidues a₁) (polyResidues a₂)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) (polyResidues s7.coeffs) keys =
      let ctMul := ciMulRescale 17 7 3 2 ksk17 (ciEncrypt s a₁ m₁ e₁) (ciEncrypt s a₂ m₂ e₂)
      List.ofFn (centerLiftPoly ((ciToRLWE (ciRotate (m := 1) 3 2 1 rk7 ctMul)).phase s7)).coeffs) ∧
    (ckksStdToCIPipelineResidues 2 17 3 2 1 (polyResidues s17.coeffs) (polyResidues a17.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs) (polyResidues s17.coeffs) (kskResidues ksk17) =
      [5, -5, 0, 5]) ∧
    (ckksStdToCIPipelineResidues 2 17 3 2 1 (polyResidues s17.coeffs) (polyResidues a17.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs) (polyResidues s17.coeffs) (kskResidues ksk17) =
      List.ofFn (centerLiftPoly
        ((ciToRLWE (ciRotate (m := 1) 3 2 1 ksk17
          (stdToCIHalf (encrypt s17 a17 m₁ e₁)))).phase s17)).coeffs) := by
  intro p17 ksk17 s a₁ a₂ m₁ m₂ e₁ e₂ s7 s17 a17 rk7 keys
  exact ⟨by decide +kernel,
    ckksConjugateInvariantPipelineResidues_eq (m := 1) (q := 17) (q' := 7) (ℓ := 2) 3 1
      s a₁ a₂ m₁ e₁ m₂ e₂ s7 ksk17 rk7,
    by decide +kernel,
    ckksStdToCIPipelineResidues_eq (m := 1) (q := 17) (ℓ := 2) 3 1 (by decide)
      s17 a17 m₁ e₁ s17 ksk17⟩

-- Witness 2: Boundary (`Q = 2, q₀ = 0` and `q = 0` on `ckksBootstrapLinearPipelineResidues`) and
-- concrete `≠` separations for `hQ` (`q = 2, q₀ = 2, Q = 0`) and `Odd q` (`q = 2`).
private example :
    let p17 (a b c d : ℕ) : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let ksk17 : KeySwitchKey 4 17 2 :=
      ⟨![⟨p17 1 2 0 1, p17 2 1 3 0⟩, ⟨p17 0 1 2 1, p17 1 0 1 2⟩]⟩
    let s : Negacyclic (ZMod 17) 4 := p17 1 16 0 1
    let s2 : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 0, 1, 0]
    let a₁ : Negacyclic (ZMod 17) 4 := p17 3 5 2 4
    let a₂ : Negacyclic (ZMod 17) 4 := p17 2 1 4 3
    let m₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, 0]
    let m₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 2, 0, -1]
    let e₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let e₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let p2 (a b c d : ℕ) : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![a, b, c, d]
    let ksk2 : KeySwitchKey 4 2 2 := ⟨![⟨p2 1 0 1 0, p2 0 1 0 1⟩, ⟨p2 1 1 0 0, p2 0 0 1 1⟩]⟩
    let rotPow2 : Fin 2 → KeySwitchKey 4 2 2 := fun _ => ksk2
    let diag : Fin 1 → Fin 2 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, 0, 0, 0]
    let keys2 : CKKSBootstrapFFTKeysResidues :=
      ⟨kskResidues ksk17, List.ofFn fun j => kskResidues (rotPow2 j), kskResidues ksk2,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diag st j).coeffs,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (diag st j).coeffs⟩
    ckksBootstrapLinearPipelineResidues false 4 17 0 2 3 2
        (polyResidues s.coeffs) (polyResidues s2.coeffs)
        (polyResidues a₁.coeffs) (polyResidues a₂.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₂.coeffs) (List.ofFn e₂.coeffs) keys2 =
      let ctMul := rescale 17 0 (mulRelin 3 2 ksk17 (encrypt s a₁ m₁ e₁)
        (encrypt s a₂ m₂ e₂))
      let ctUp := modRaise 0 2 ctMul
      let ctS2C := slotToCoeffFFT (m := 2) 3 rotPow2 diag ctUp ctUp
      let ctC2S := coeffToSlotHalfFFT (m := 2) false 3 rotPow2 ksk2 diag ctS2C
      List.ofFn (centerLiftPoly (ctC2S.phase s2)).coeffs := by
  intro p17 ksk17 s s2 a₁ a₂ m₁ m₂ e₁ e₂ p2 ksk2 rotPow2 diag keys2
  exact ckksBootstrapLinearPipelineResidues_eq (m := 2) (q := 17) (q₀ := 0) (Q := 2) (ℓ := 2)
    false 3 (fun _ _ => by decide) s a₁ a₂ s2 m₁ e₁ m₂ e₂ ksk17 rotPow2 ksk2 diag diag

-- Boundary check: `q = 0, q₀ = 7, Q = 19` on `ckksBootstrapLinearPipelineResidues` collapses to
-- `[0, 0, 0, 0]`.
private example :
    let s : Negacyclic (ZMod 0) 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let s' : Negacyclic (ZMod 19) 4 := Negacyclic.ofCoeffs ![1, 0, 18, 1]
    let a : Negacyclic (ZMod 0) 4 := Negacyclic.ofCoeffs ![2, 3, 1, 0]
    let m₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![2, -1, 1, 0]
    let e₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let rlk0 : KeySwitchKey 4 0 1 := ⟨![⟨0, 0⟩]⟩
    let rp : Fin 2 → KeySwitchKey 4 19 1 := fun _ => ⟨![⟨0, 0⟩]⟩
    let d0 : Fin 1 → Fin 2 → Negacyclic ℤ 4 := fun _ _ => 0
    let keys0 : CKKSBootstrapFFTKeysResidues :=
      ⟨kskResidues rlk0, List.ofFn fun j => kskResidues (rp j), kskResidues (rp 0),
        List.ofFn fun st => List.ofFn fun j => List.ofFn (d0 st j).coeffs,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (d0 st j).coeffs⟩
    ckksBootstrapLinearPipelineResidues false 4 0 7 19 1 1
        (polyResidues s.coeffs) (polyResidues s'.coeffs)
        (polyResidues a.coeffs) (polyResidues a.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs) keys0 = [0, 0, 0, 0] := by
  decide +kernel

-- Concrete `≠` separation for `hQ : 1 < q → 1 < q₀ → Q ≠ 0` on
-- `ckksBootstrapLinearPipelineResidues` (`m = 2, d = 4, q = 2, q₀ = 2, Q = 0`: native
-- `[0, 0, 0, 0]` vs spec `[2, 0, 0, 0]`).
private theorem bootQ0Sep_fftStage_eq (rp : Fin 2 → KeySwitchKey 4 0 1)
    (d1 : Fin 1 → Fin 2 → Negacyclic ℤ 4)
    (hd1 : ∀ s j, d1 s j = if j.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else 0)
    (st : List (Fin 1)) (ct : Ciphertext 4 0) (hst : st = [0]) (hm : ct.mask = 0) :
    fftStageEval (m := 2) 1 rp st d1 ct = ct := by
  subst hst
  have hdiag : fftStageDiags 2 0 = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide +kernel
  have hks : ∀ (c : Fin 2) (hk : Odd (5 ^ c.val)),
      automorphKeySwitch 1 1 (5 ^ c.val) hk (rp c) ct = ct.mapAut (5 ^ c.val) hk :=
    fun c hk => automorphKeySwitch_zero_mask 1 (5 ^ c.val) hk (rp c) ct hm
  have h0 : castPoly (q := 0) (d1 0 ⟨0, by decide⟩) = 1 := by
    ext r
    fin_cases r <;> simp [hd1, castPoly]
  have h1 : castPoly (q := 0) (d1 0 ⟨1, by decide⟩) = 0 := by
    ext r
    fin_cases r <;> simp [hd1, castPoly]
  have hsd : sparseDiagLinear (m := 2) 1 (fftStageDiags 2 0) rp (d1 0) ct = ct := by
    ext i
    · rw [sparseDiagLinear_mask, hdiag, Finset.sum_pair (by decide), hks, hks, h0, h1]
      simp [Ciphertext.mulConst, Ciphertext.mapAut, hm]
    · rw [sparseDiagLinear_body, hdiag, Finset.sum_pair (by decide), hks, hks, h0, h1]
      simp [Ciphertext.mulConst, Ciphertext.mapAut]
  rw [fftStageEval, List.foldl_cons, List.foldl_nil, hsd, materializeCiphertext_eq]

private example :
    let s : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let a : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let m₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, 0, 0]
    let e₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let rlk : KeySwitchKey 4 2 1 := ⟨![⟨0, 0⟩]⟩
    let rp : Fin 2 → KeySwitchKey 4 0 1 := fun _ => ⟨![⟨0, 0⟩]⟩
    let d1 : Fin 1 → Fin 2 → Negacyclic ℤ 4 :=
      fun _ j => if j.val = 0 then Negacyclic.ofCoeffs ![1, 0, 0, 0] else 0
    let keys : CKKSBootstrapFFTKeysResidues :=
      ⟨kskResidues rlk, List.ofFn fun j => kskResidues (rp j), kskResidues (rp 0),
        List.ofFn fun st => List.ofFn fun j => List.ofFn (d1 st j).coeffs,
        List.ofFn fun st => List.ofFn fun j => List.ofFn (d1 st j).coeffs⟩
    ckksBootstrapLinearPipelineResidues false 4 2 2 0 1 1
        (polyResidues s.coeffs) (polyResidues (0 : Negacyclic (ZMod 0) 4).coeffs)
        (polyResidues a.coeffs) (polyResidues a.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
        (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs) keys ≠
      let ctMul := rescale 2 2 (mulRelin 1 1 rlk (encrypt s a m₁ e₁) (encrypt s a m₁ e₁))
      let ctUp := modRaise 2 0 ctMul
      let ctS2C := slotToCoeffFFT (m := 2) 1 rp d1 ctUp ctUp
      let ctC2S := coeffToSlotHalfFFT (m := 2) false 1 rp (rp 0) d1 ctS2C
      List.ofFn (centerLiftPoly (ctC2S.phase 0)).coeffs := by
  intro s a m₁ e₁ rlk rp d1 keys
  have hlhs : ckksBootstrapLinearPipelineResidues false 4 2 2 0 1 1
      (polyResidues s.coeffs) (polyResidues (0 : Negacyclic (ZMod 0) 4).coeffs)
      (polyResidues a.coeffs) (polyResidues a.coeffs)
      (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs)
      (List.ofFn m₁.coeffs) (List.ofFn e₁.coeffs) keys = [0, 0, 0, 0] := by decide +kernel
  have hup : modRaise 2 0 (rescale 2 2 (mulRelin 1 1 rlk (encrypt s a m₁ e₁)
      (encrypt s a m₁ e₁))) = ⟨0, 1⟩ := by
    have he : encrypt s a m₁ e₁ = ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ := by
      rw [encrypt_eq]
      ext i <;> fin_cases i <;> decide +kernel
    have hmul : mulRelin 1 1 rlk (encrypt s a m₁ e₁) (encrypt s a m₁ e₁) =
        ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ := by
      rw [he]
      have hmr : mulRelin 1 1 rlk (⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ : Ciphertext 4 2)
          ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ =
          ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0] * Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ := by
        ext i <;> simp [mulRelin, relin, tensorMul, keySwitch, keySwitchWith, polyDecomp_zero, rlk]
      rw [hmr]
      ext i
      · rfl
      · fin_cases i <;> decide +kernel
    have hr : rescale 2 2 (⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ : Ciphertext 4 2) =
        ⟨0, Negacyclic.ofCoeffs ![1, 0, 0, 0]⟩ := by
      have hms1 : ZMod.modulusSwitch 2 (1 : ZMod 2) = 1 := by decide +kernel
      have hms0 : ZMod.modulusSwitch 2 (0 : ZMod 2) = 0 := by decide +kernel
      ext i <;> fin_cases i <;> simp [rescale_mask_coeffs, rescale_body_coeffs, hms0, hms1]
    have hv1 : ((1 : ZMod 2).valMinAbs : ZMod 0) = 1 := by decide +kernel
    have hv0 : ((0 : ZMod 2).valMinAbs : ZMod 0) = 0 := by decide +kernel
    rw [hmul, hr]
    ext i <;> fin_cases i <;> simp [modRaise, hv0, hv1]
  have hfe := bootQ0Sep_fftStage_eq rp d1 (fun _ _ => rfl)
  have hfr : List.finRange (2 - 1) = [0] := by decide
  have hconj := automorphKeySwitch_zero_mask 1 (2 * 2 ^ 2 - 1) (by decide) (rp 0)
    (⟨0, 1 + Negacyclic.negacyclicMonomial 2⟩ : Ciphertext 4 0) rfl
  have hs2c : materializeCiphertext (⟨0, 1⟩ +
      Ciphertext.mulConst (Negacyclic.negacyclicMonomial (2 ^ 2 / 2))
        (⟨0, 1⟩ : Ciphertext 4 0)) = ⟨0, 1 + Negacyclic.negacyclicMonomial 2⟩ := by
    rw [materializeCiphertext_eq]
    ext r <;> simp [Ciphertext.mulConst]
  have hph : ((⟨0, 1 + Negacyclic.negacyclicMonomial 2⟩ +
      (⟨0, 1 + Negacyclic.negacyclicMonomial 2⟩ : Ciphertext 4 0).mapAut
        (2 * 2 ^ 2 - 1) (by decide)).phase 0) = Negacyclic.ofCoeffs ![2, 0, 0, 0] := by
    ext i
    simp only [Ciphertext.phase, Ciphertext.mapAut, mul_zero, sub_zero, map_add]
    fin_cases i <;> decide +kernel
  rw [hlhs]
  dsimp only [slotToCoeffFFT, coeffToSlotHalfFFT]
  rw [hup, hfe (List.finRange 1).reverse ⟨0, 1⟩ (by decide) rfl, hs2c, hfr, hfe [0] _ rfl rfl]
  simp only [Bool.false_eq_true, ↓reduceIte, conjugate]
  rw [hconj, materializeCiphertext_eq, hph]
  decide +kernel

-- Concrete `≠` separation for `Odd q` on `ckksStdToCIPipelineResidues` (`m = 1, n = 2, q = 2`:
-- `BinaryGcd.modInv 2 2 = 1` vs `(2 : ZMod 2)⁻¹ = 0`).
private example :
    let s2 : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let a2 : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let m2 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 1, 0, 0]
    let e2 : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![0, 0, 0, 0]
    let rk2 : KeySwitchKey 4 2 1 := ⟨![⟨0, 0⟩]⟩
    ckksStdToCIPipelineResidues 2 2 1 1 0 (polyResidues s2.coeffs) (polyResidues a2.coeffs)
        (List.ofFn m2.coeffs) (List.ofFn e2.coeffs) (polyResidues s2.coeffs) (kskResidues rk2) ≠
      List.ofFn (centerLiftPoly
        ((ciToRLWE (ciRotate (m := 1) 1 1 0 rk2
          (stdToCIHalf (encrypt s2 a2 m2 e2)))).phase s2)).coeffs := by
  intro s2 a2 m2 e2 rk2
  have hmod2 : BinaryGcd.modInv 2 2 = 1 := by
    unfold BinaryGcd.modInv
    decide
  have hlhs : ckksStdToCIPipelineResidues 2 2 1 1 0 (polyResidues s2.coeffs)
      (polyResidues a2.coeffs) (List.ofFn m2.coeffs) (List.ofFn e2.coeffs)
      (polyResidues s2.coeffs) (kskResidues rk2) = [0, 1, 0, 1] := by
    rw [ckksStdToCIPipelineResidues]
    dsimp only
    rw [stdToCIHalfResidues]
    dsimp only
    rw [hmod2]
    decide +kernel
  have hinv2 : ((2 : ZMod 2)⁻¹) = 0 := by decide +kernel
  have hrhs : List.ofFn (centerLiftPoly
      ((ciToRLWE (ciRotate (m := 1) 1 1 0 rk2
        (stdToCIHalf (encrypt s2 a2 m2 e2)))).phase s2)).coeffs =
      [0, 0, 0, 0] := by
    simp only [encrypt_eq, stdToCIHalf, ciRotate, ciToRLWE, Ciphertext.phase, hinv2,
      s2, a2, m2, e2, rk2]
    decide +kernel
  rw [hlhs, hrhs]
  decide

end Cslib.Crypto.RLWE.CKKS
