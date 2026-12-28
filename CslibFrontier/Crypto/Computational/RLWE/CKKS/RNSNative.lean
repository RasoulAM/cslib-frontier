/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.RNS
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic.CiphertextNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Full-RNS CKKS

Thin CKKS-specific layer over
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean` providing native
residue-table realizations, exact algebraic agreement theorems, and uniform `@[fun_prop]`
`ComputableInPolyTime` certificates for pure-RNS CKKS symmetric encryption, prime-dropping
rescaling, combined multiplication-relinearization-rescaling, and the centered-integer phase bridge
to `CKKS.rnsDecrypt` over `RNSBasis k`:

1. **Symmetric encryption** (`ckksRNSEncryptResidues`): computes `(a_i, a_i * s_i + m + e mod q_i)`
   limbwise from signed binary integer polynomials `m, e` and residue tables `s, a`, agreeing
   unconditionally with `CKKS.rnsEncrypt`.
2. **Prime-dropping rescaling and multiply-rescale** (`ckksRNSRescaleResidues`,
   `ckksRNSMulRescaleResidues`): delegates to `RLWE.bgvRNSModDownCtResidues qs 1` and composes with
   `RLWE.rnsMulRelinResidues`, agreeing unconditionally with `CKKS.rnsRescale` and
   `CKKS.rnsMulRescale` (no coprimality hypothesis at `t = 1`).
3. **Decryption phase bridge** (`ckksRNSPhaseIntResidues_decode_eq`): proves that calling
   `CKKS.decode` on `RLWE.rnsPhaseIntResidues` agrees unconditionally with `CKKS.rnsDecrypt` for all
   `k, d : ℕ` (`hd : d ≠ 0`) and `Δ : ℝ` (including `k = 0` and even-`B.Q` midpoints).
4. **Uniform polynomial-time certificates and witnesses**: `@[fun_prop]` `ComputableInPolyTime`
   certificates keeping all moduli, signed integer message/error coefficients, and residues in
   binary `encNat`/`encIntBin` (only polynomial degree `d` uses unary `encUnary`;
   `ckksRNSRescaleResidues` is all-binary), plus closed non-vacuity and boundary witnesses.

## Scope

This module supplies only the CKKS-specific native realizations matching `CKKS.rnsEncrypt`,
`CKKS.rnsRescale`, `CKKS.rnsMulRescale`, and `CKKS.rnsDecrypt` in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/RNS.lean`. Scheme-generic RNS encodings, projections,
limbwise arithmetic, relinearization, phase extraction, and prime-dropping modulus switching live
in `CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/CiphertextNative.lean`. Complex
canonical-embedding `CKKS.decode` itself is noncomputable and stays outside the polynomial-time
native layer. This module makes no security claim, hardness assumption, or NTT optimization claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.ckksRNSEncryptResidues`: native limbwise pure-RNS CKKS symmetric
  encryption from signed integer message and error coefficients.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSRescaleResidues`: native pure-RNS CKKS prime-dropping rescaling.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSMulRescaleResidues`: native pure-RNS CKKS multiplication,
  relinearization, and prime-dropping rescaling.

## Main results

* `Cslib.Crypto.RLWE.CKKS.ckksRNSEncryptResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksRNSRescaleResidues_eq`,
  `Cslib.Crypto.RLWE.CKKS.ckksRNSMulRescaleResidues_eq`: unconditional exact agreement with
  `CKKS.rnsEncrypt`, `CKKS.rnsRescale`, and `CKKS.rnsMulRescale`.
* `Cslib.Crypto.RLWE.CKKS.ckksRNSPhaseIntResidues_decode_eq`: unconditional bridge from
  `RLWE.rnsPhaseIntResidues` through `CKKS.decode` to `CKKS.rnsDecrypt`.
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRNSEncryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRNSRescaleResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRNSMulRescaleResidues`: uniform `@[fun_prop]`
  polynomial-time certificates.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, Lecture Notes in Computer Science, pp. 423–442, Springer, 2017.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, Lecture Notes in Computer
  Science, vol. 10624, pp. 409–437, Springer, 2017.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, Lecture Notes in Computer
  Science, pp. 83–105, Springer, 2019.
* [J.-W. Lee, E. Lee, Y. Lee, Y.-S. Kim, and J.-S. No, *High-Precision Bootstrapping of RNS-CKKS
  Homomorphic Encryption Using Optimal Minimax Polynomial Approximation and Inverse Sine
  Function*][LeeLeeLeeKimNo2021], Advances in Cryptology – EUROCRYPT 2021, Lecture Notes in Computer
  Science, pp. 618–647, Springer International Publishing, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Pure-RNS CKKS Operations -/

/-- Native pure-RNS symmetric CKKS encryption realizing `CKKS.rnsEncrypt`: computes
`(a_i, a_i * s_i + m + e mod q_i)` limbwise directly from signed integer coefficients `m, e` and
residue tables `s, a`. -/
@[expose] def ckksRNSEncryptResidues (d : ℕ) (qs : List ℕ) (s a : List (List ℕ))
    (m e : List ℤ) : List (List ℕ) × List (List ℕ) :=
  let body := (qs.zip (s.zip a)).map fun (q, s_i, a_i) =>
    let mr := m.map fun (z : ℤ) => (z % (q : ℤ)).toNat
    let er := e.map fun (z : ℤ) => (z % (q : ℤ)).toNat
    addResidues q (addResidues q (negacyclicMulResidues d q a_i s_i) mr) er
  (a, body)

/-- Native pure-RNS CKKS prime-dropping rescaling realizing `CKKS.rnsRescale`, delegating to
`RLWE.bgvRNSModDownCtResidues qs 1`. -/
@[expose] def ckksRNSRescaleResidues (qs : List ℕ)
    (rct : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  bgvRNSModDownCtResidues qs 1 rct

/-- Native pure-RNS CKKS multiplication, relinearization, and prime-dropping rescaling realizing
`CKKS.rnsMulRescale`. -/
@[expose] def ckksRNSMulRescaleResidues (d : ℕ) (qs : List ℕ)
    (rlk : List (List (List ℕ) × List (List ℕ)))
    (ct₁ ct₂ : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  ckksRNSRescaleResidues qs (rnsMulRelinResidues d qs rlk ct₁ ct₂)

/-! ### 2. Exact Semantic Agreement and Decryption Phase Bridge -/

/-- `ckksRNSEncryptResidues` agrees unconditionally with `rnsCtResidues B (CKKS.rnsEncrypt ...)`
for all `k, d : ℕ` (including `k = 0` and `d = 0`). -/
theorem ckksRNSEncryptResidues_eq {k d : ℕ} (B : RNSBasis k)
    (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (m e : Negacyclic ℤ d) :
    ckksRNSEncryptResidues d (List.ofFn B.q) (rnsPolyResidues B s) (rnsPolyResidues B a)
        (List.ofFn m.coeffs) (List.ofFn e.coeffs) =
      rnsCtResidues B (rnsEncrypt B s a m e) := by
  refine Prod.ext rfl ?_
  simp only [ckksRNSEncryptResidues, rnsPolyResidues, rnsCtResidues, rnsEncrypt,
    Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
  refine congrArg List.ofFn <| funext fun i => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hcast (p : Negacyclic ℤ d) :
      List.ofFn ((fun z : ℤ => (z % (B.q i : ℤ)).toNat) ∘ p.coeffs) =
        polyResidues (castPoly (q := B.q i) p).coeffs := by
    rw [polyResidues]
    refine congrArg List.ofFn <| funext fun r => ?_
    rw [Function.comp_apply, ← ZMod.val_intCast, Int.toNat_natCast]
    rfl
  have hmul : negacyclicMulResidues d (B.q i) (polyResidues (a i).coeffs)
      (polyResidues (s i).coeffs) = polyResidues (a i * s i).coeffs := by
    simpa only [polyResidues, Negacyclic.coeffs_mul] using
      negacyclicMulResidues_ofFn (B.q_pos i) (a i).coeffs (s i).coeffs
  rw [Function.comp_apply, hcast m, hcast e, hmul, addResidues_polyResidues,
    addResidues_polyResidues]
  rfl

/-- `ckksRNSRescaleResidues` agrees unconditionally with `rnsCtResidues B.init (CKKS.rnsRescale
...)` for all `k, d : ℕ` (no coprimality assumption is needed at `t = 1`). -/
theorem ckksRNSRescaleResidues_eq {k d : ℕ} (B : RNSBasis (k + 1))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ckksRNSRescaleResidues (List.ofFn B.q) (rnsCtResidues B rct) =
      rnsCtResidues B.init (rnsRescale B rct) :=
  bgvRNSModDownCtResidues_eq B (fun _ _ => Nat.coprime_one_left _) rct

/-- `ckksRNSMulRescaleResidues` agrees unconditionally with
`rnsCtResidues B.init (CKKS.rnsMulRescale ...)` for all `k, d : ℕ`. -/
theorem ckksRNSMulRescaleResidues_eq {k d : ℕ} (B : RNSBasis (k + 1))
    (rlk : Fin (k + 1) → ∀ j : Fin (k + 1), Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ckksRNSMulRescaleResidues d (List.ofFn B.q) (rnsRelinKeyResidues B rlk)
        (rnsCtResidues B rct₁) (rnsCtResidues B rct₂) =
      rnsCtResidues B.init (rnsMulRescale B rlk rct₁ rct₂) := by
  rw [ckksRNSMulRescaleResidues, rnsMulRelinResidues_eq, ckksRNSRescaleResidues_eq]
  rfl

/-- Decoding the centered-integer residue list returned by `RLWE.rnsPhaseIntResidues` agrees
unconditionally with `CKKS.rnsDecrypt` for all `k, d : ℕ` (`hd : d ≠ 0`) and `Δ : ℝ` (including
`k = 0` and even-`B.Q` midpoints). -/
theorem ckksRNSPhaseIntResidues_decode_eq {k d : ℕ} (hd : d ≠ 0) (B : RNSBasis k) (Δ : ℝ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    decode hd Δ (Negacyclic.ofCoeffs fun j : Fin d =>
        (rnsPhaseIntResidues d (List.ofFn B.q) (rnsPolyResidues B s)
          (rnsCtResidues B rct)).getD j.val 0) =
      rnsDecrypt hd B Δ s rct := by
  rw [rnsPhaseIntResidues_eq, rnsDecrypt_eq]
  congr 1
  ext j
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksRNSEncryptResidues` is computable in uniform polynomial time with unary `d`, binary moduli
and residue tables, and signed binary integer message and error coefficients. -/
@[fun_prop]
theorem computableInPolyTime_ckksRNSEncryptResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ} {s a : α → List (List ℕ)} {m e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hs : ComputableInPolyTime s enc encPolyVecResidues)
    (ha : ComputableInPolyTime a enc encPolyVecResidues)
    (hm : ComputableInPolyTime m enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime (fun x => ckksRNSEncryptResidues (d x) (qs x) (s x) (a x) (m x) (e x))
      enc encRNSCtResidues := by
  realize_ppt [ckksRNSEncryptResidues]

/-- `ckksRNSRescaleResidues` is computable in uniform polynomial time with all inputs (moduli and
ciphertext residues) in binary encoding. -/
@[fun_prop]
theorem computableInPolyTime_ckksRNSRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {qs : α → List ℕ} {rct : α → List (List ℕ) × List (List ℕ)}
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrct : ComputableInPolyTime rct enc encRNSCtResidues) :
    ComputableInPolyTime (fun x => ckksRNSRescaleResidues (qs x) (rct x))
      enc encRNSCtResidues := by
  realize_ppt [ckksRNSRescaleResidues]

/-- `ckksRNSMulRescaleResidues` is computable in uniform polynomial time with unary `d` and binary
moduli, relinearization key, and ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_ckksRNSMulRescaleResidues {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {qs : α → List ℕ}
    {rlk : α → List (List (List ℕ) × List (List ℕ))}
    {ct₁ ct₂ : α → List (List ℕ) × List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hqs : ComputableInPolyTime qs enc (encList encNat))
    (hrlk : ComputableInPolyTime rlk enc encRNSRelinKeyResidues)
    (h1 : ComputableInPolyTime ct₁ enc encRNSCtResidues)
    (h2 : ComputableInPolyTime ct₂ enc encRNSCtResidues) :
    ComputableInPolyTime
      (fun x => ckksRNSMulRescaleResidues (d x) (qs x) (rlk x) (ct₁ x) (ct₂ x))
      enc encRNSCtResidues := by
  realize_ppt [ckksRNSMulRescaleResidues]

/-! ### 4. Closed Non-Vacuity and Boundary Witnesses -/

-- W1: pairwise-coprime `RNSBasis 2` (`[17, 19]`, `Q = 323`), `d = 2`, nonzero secret `![1, -1]`,
-- masks, messages, and error exercising encrypt, rescale, multiply-rescale, and the decode bridge
-- to `CKKS.rnsDecrypt`.
private example :
    let B : RNSBasis 2 :=
      { q := ![17, 19]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let s : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![1, -1]
    let a₁ : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![3, 4]
    let a₂ : ∀ i : Fin 2, Negacyclic (ZMod (B.q i)) 2 := fun _ => Negacyclic.ofCoeffs ![5, 2]
    let m₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![5, -3]
    let m₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, 4]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let rct₁ := rnsEncrypt B s a₁ m₁ e
    let rct₂ := rnsEncrypt B s a₂ m₂ e
    let rlk : Fin 2 → ∀ j : Fin 2, Ciphertext 2 (B.q j) :=
      fun _ _ => ⟨Negacyclic.ofCoeffs ![2, 3], Negacyclic.ofCoeffs ![1, 4]⟩
    let qs := List.ofFn B.q
    let sr := rnsPolyResidues B s
    let c1 := rnsCtResidues B rct₁
    let c2 := rnsCtResidues B rct₂
    let rlkr := rnsRelinKeyResidues B rlk
    ckksRNSEncryptResidues 2 qs sr (rnsPolyResidues B a₁)
        (List.ofFn m₁.coeffs) (List.ofFn e.coeffs) = c1 ∧
      ckksRNSRescaleResidues qs c1 = rnsCtResidues B.init (rnsRescale B rct₁) ∧
      ckksRNSMulRescaleResidues 2 qs rlkr c1 c2 =
        rnsCtResidues B.init (rnsMulRescale B rlk rct₁ rct₂) ∧
      decode two_ne_zero 10 (Negacyclic.ofCoeffs fun j : Fin 2 =>
          (rnsPhaseIntResidues 2 qs sr c1).getD j.val 0) =
        rnsDecrypt two_ne_zero B 10 s rct₁ ∧
      rnsPhaseIntResidues 2 qs sr c1 = [6, -4] := by
  intro B s a₁ a₂ m₁ m₂ e rct₁ rct₂ rlk qs sr c1 c2 rlkr
  have hph : rnsPhaseIntResidues 2 qs sr c1 = [6, -4] := by
    rw [rnsPhaseIntResidues_eq,
      rnsPolyEquiv_symm_eq_castPoly B _ (m₁ + e) (rnsEncrypt_phase B s a₁ m₁ e)]
    decide
  exact ⟨ckksRNSEncryptResidues_eq B s a₁ m₁ e, ckksRNSRescaleResidues_eq B rct₁,
    ckksRNSMulRescaleResidues_eq B rlk rct₁ rct₂,
    ckksRNSPhaseIntResidues_decode_eq two_ne_zero B 10 s rct₁, hph⟩

-- W2: closed concrete evaluations and boundary cases (`d = 0`, `k = 0`, and even-`B.Q` midpoint
-- `B = ![2, 3]`, `Q = 6`, phase `[3, 3]`).
private example :
    let B0 : RNSBasis 0 :=
      { q := Fin.elim0, hq := fun i => i.elim0, hcop := fun i => i.elim0 }
    let Beven : RNSBasis 2 :=
      { q := ![2, 3]
        hq := fun i => by fin_cases i <;> decide
        hcop := fun i j h => by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide }
    let sEven : ∀ i : Fin 2, Negacyclic (ZMod (Beven.q i)) 2 := fun _ => 0
    let rctEven : ∀ i : Fin 2, Ciphertext 2 (Beven.q i) :=
      fun _ => ⟨0, Negacyclic.ofCoeffs ![3, 3]⟩
    ckksRNSEncryptResidues 0 [17, 19] [[], []] [[], []] [] [] = ([[], []], [[], []]) ∧
      ckksRNSRescaleResidues [17, 19] ([[], []], [[], []]) = ([[]], [[]]) ∧
      rnsPhaseIntResidues 0 [17, 19] [[], []] ([[], []], [[], []]) = [] ∧
      rnsPhaseIntResidues 2 [] [] ([], []) = [0, 0] ∧
      ckksRNSEncryptResidues 2 (List.ofFn B0.q)
          (rnsPolyResidues (d := 2) B0 fun i => i.elim0)
          (rnsPolyResidues (d := 2) B0 fun i => i.elim0) [5, -3] [1, -1] =
        rnsCtResidues (d := 2) B0
          (rnsEncrypt B0 (fun i => i.elim0) (fun i => i.elim0)
            (Negacyclic.ofCoeffs ![5, -3]) (Negacyclic.ofCoeffs ![1, -1])) ∧
      rnsPhaseIntResidues 2 [2, 3] [[0, 0], [0, 0]] ([[0, 0], [0, 0]], [[1, 1], [0, 0]]) =
        [3, 3] ∧
      decode two_ne_zero 1 (Negacyclic.ofCoeffs fun j : Fin 2 =>
          (rnsPhaseIntResidues 2 (List.ofFn Beven.q) (rnsPolyResidues Beven sEven)
            (rnsCtResidues Beven rctEven)).getD j.val 0) =
        rnsDecrypt two_ne_zero Beven 1 sEven rctEven ∧
      ckksRNSEncryptResidues 2 [17] [[1, 16]] [[3, 4]] [5, -3] [1, -1] =
        ([[3, 4]], [[13, 14]]) := by
  intro B0 Beven sEven rctEven
  have hmid : rnsPhaseIntResidues 2 [2, 3] [[0, 0], [0, 0]]
      ([[0, 0], [0, 0]], [[1, 1], [0, 0]]) = [3, 3] := by
    let m : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![3, 3]
    have hph (i : Fin 2) : (rctEven i).phase (sEven i) = castPoly (q := Beven.q i) m :=
      Negacyclic.ext <| funext fun r => by fin_cases i <;> fin_cases r <;> decide
    have h := rnsPhaseIntResidues_eq Beven sEven rctEven
    rw [show List.ofFn Beven.q = [2, 3] by decide,
      show rnsPolyResidues Beven sEven = [[0, 0], [0, 0]] by decide,
      show rnsCtResidues Beven rctEven = ([[0, 0], [0, 0]], [[1, 1], [0, 0]]) by decide] at h
    rw [h, rnsPolyEquiv_symm_eq_castPoly Beven _ m hph]
    decide
  exact ⟨by decide, by decide, by decide, by decide,
    ckksRNSEncryptResidues_eq B0 (fun i => i.elim0) (fun i => i.elim0)
      (Negacyclic.ofCoeffs ![5, -3]) (Negacyclic.ofCoeffs ![1, -1]),
    hmid, ckksRNSPhaseIntResidues_decode_eq two_ne_zero Beven 1 sEven rctEven, by decide⟩

end Cslib.Crypto.RLWE.CKKS
