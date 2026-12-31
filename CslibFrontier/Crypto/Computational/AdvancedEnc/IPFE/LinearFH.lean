/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Hybrids
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Time
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Sub-Exponential Function-Hiding Security for Linear-`msk` FH-IPFE

Proves multi-key, multi-ciphertext sub-exponential selective IND and SIM function-hiding security
for the linear-`msk`, strictly linear-encryption-time nested `ALS16`-in-`ALS16` function-hiding
IPFE construction from `SubExpSXDH` (following Agrawal, Libert, and Stehle, CRYPTO 2016, and Lin,
CRYPTO 2017).

The proof runs a 5-stage double-slot hybrid:
`((X₀, 0), (Y₀, 0)) → ((X₀, X₁), (Y₀, 0)) → ((X₀, X₁), (0, Y₁)) → ((X₁, X₁), (0, Y₁)) →`
`((X₁, X₁), (Y₁, 0)) → ((X₁, 0), (Y₁, 0))`,
alternating `G₀`-DDH key stages and `G₁`-DDH ciphertext stages factored through one generic DDH
stage theorem (`linFH_subExp_ddhStage`), followed by exact rank-`≤ ℓ` factorization
(`factorInnerProdMatrix`) for simulation security (`linFH_simSecure_of_subExpSXDH`).

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.LinFHSimInput`, `encLinFHSimInput`, `linFHSimComp`,
  `linFHSimEnsemble`: uniform strict-PPT function-hiding simulator taking only the inner-product
  leakage matrix.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_linFHSimComp`: uniform strict-PPT certificate for the
  function-hiding simulator.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFH_functionHiding_of_subExpSXDH`: sub-exponential multi-key,
  multi-ciphertext selective IND function-hiding security with a universal reciprocal exponent
  `d > 0` from `SubExpSXDH`.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFH_simSecure_of_subExpSXDH`: sub-exponential multi-key,
  multi-ciphertext selective SIM function-hiding security with a universal reciprocal exponent
  `d > 0` from `SubExpSXDH`.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix B).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Nested `ALS16`-in-`ALS16` linear-`msk` FH-IPFE follows S. Agrawal, B. Libert, D. Stehle
  (CRYPTO 2016) and H. Lin (CRYPTO 2017).
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `428361c2f6a65f4b3eb9917c542a9a2bba5d3a1e`), including `Hybrids.lean`,
  `Time.lean`, `CloseToHybrid.lean`, `Hybrid.lean`, `Reduction.lean`, `Norm.lean`,
  `PolyTime.lean`, `RealizePPT.lean`, and `SuppCases.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib Cslib.Crypto Cslib.Complexity.ZModLinAlg Cslib.Probability
open Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal

/-! ### 1. Generic sub-exponential DDH stage combinator -/

private theorem circuitIndistinguishableAt_ddh_redStep {F P0 : PrimeOrderGroupFamily}
    {setupF : ℕ → PMF F.Desc} {red : LinFHSwitchMeta → F.DDHInput → ProbComp (DPVSView P0)}
    {pRed : ℕ → ℕ}
    (hpRed : ∀ {wIn wOut sizeBound : ℕ} {err : ℝ≥0}
      {X Y : PMF (LinFHSwitchMeta × F.DDHInput)},
      (∀ a ∈ X.support, ∀ b ∈ (ProbComp.eval (red a.1 a.2)).support,
        (encDPVSView P0 b).length ≤ wOut) →
      (∀ a ∈ Y.support, ∀ b ∈ (ProbComp.eval (red a.1 a.2)).support,
        (encDPVSView P0 b).length ≤ wOut) →
      CircuitIndistinguishableAt wIn (sizeBound + pRed (wIn + wOut)) err
        (X.map (encProd encLinFHSwitchMeta F.encDDHInput))
        (Y.map (encProd encLinFHSwitchMeta F.encDDHInput)) →
      CircuitIndistinguishableAt wOut sizeBound err
        (X.bind fun a => (ProbComp.eval (red a.1 a.2)).map (encDPVSView P0))
        (Y.bind fun a => (ProbComp.eval (red a.1 a.2)).map (encDPVSView P0)))
    {κ wDDH wOut metaLen sizeBound : ℕ} {err : ℝ≥0} (m : LinFHSwitchMeta)
    (hmLen : (encLinFHSwitchMeta m).length ≤ metaLen)
    (hddh : CircuitIndistinguishableAt wDDH
      (sizeBound + (pRed (2 * metaLen + 1 + wDDH + wOut) + 2)) err
      (F.ddhRealWordEnsemble setupF κ) (F.ddhRandomWordEnsemble setupF κ))
    (hOut : ∀ d ∈ (setupF κ).support, ∀ t : F.Carrier d × F.Carrier d × F.Carrier d,
      ∀ v ∈ (ProbComp.eval (red m ⟨⟨κ, d, t.1, t.2.1⟩, t.2.2⟩)).support,
        (encDPVSView P0 v).length ≤ wOut) :
    CircuitIndistinguishableAt wOut sizeBound err
      ((setupF κ).bind fun d => (F.ddhRealTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (red m ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P0))
      ((setupF κ).bind fun d => (F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (red m ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P0)) := by
  let X := (setupF κ).bind fun d => (F.ddhRealTupleLaw d).map fun (u, v, w) =>
    (m, (⟨⟨κ, d, u, v⟩, w⟩ : F.DDHInput))
  let Y := (setupF κ).bind fun d => (F.ddhRandomTupleLaw d).map fun (u, v, w) =>
    (m, (⟨⟨κ, d, u, v⟩, w⟩ : F.DDHInput))
  have hXmap : X.map (encProd encLinFHSwitchMeta F.encDDHInput) =
      (F.ddhRealWordEnsemble setupF κ).map fun bs =>
        Cslib.Encoding.delimit (encLinFHSwitchMeta m) ++ bs := by
    simp [X, PrimeOrderGroupFamily.ddhRealWordEnsemble, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encProd_apply]
  have hYmap : Y.map (encProd encLinFHSwitchMeta F.encDDHInput) =
      (F.ddhRandomWordEnsemble setupF κ).map fun bs =>
        Cslib.Encoding.delimit (encLinFHSwitchMeta m) ++ bs := by
    simp [Y, PrimeOrderGroupFamily.ddhRandomWordEnsemble, PMF.map_bind, PMF.map_comp,
      Function.comp_def, encProd_apply]
  have hpre : CircuitIndistinguishableAt (2 * metaLen + 1 + wDDH)
      (sizeBound + pRed (2 * metaLen + 1 + wDDH + wOut)) err
      ((F.ddhRealWordEnsemble setupF κ).map (Cslib.Encoding.delimit (encLinFHSwitchMeta m) ++ ·))
      ((F.ddhRandomWordEnsemble setupF κ).map
        (Cslib.Encoding.delimit (encLinFHSwitchMeta m) ++ ·)) := by
    simpa only [PMF.pure_bind] using CircuitIndistinguishableAt.bind_map_append (PMF.pure ())
      (fun _ => Cslib.Encoding.delimit (encLinFHSwitchMeta m))
      (fun _ => F.ddhRealWordEnsemble setupF κ) (fun _ => F.ddhRandomWordEnsemble setupF κ)
      (fun _ _ => by
        simp only [Cslib.Encoding.length_delimit]
        omega)
      (fun _ _ => hddh.mono (by omega) le_rfl)
  rw [← hXmap, ← hYmap] at hpre
  have hbound := hpRed (X := X) (Y := Y) (wOut := wOut) (sizeBound := sizeBound)
    (fun a ha v hv => by
      supp_cases ha [X] with ⟨d, hd, t, _, rfl⟩
      exact hOut d hd t v hv)
    (fun a ha v hv => by
      supp_cases ha [Y] with ⟨d, hd, t, _, rfl⟩
      exact hOut d hd t v hv) hpre
  simpa only [X, Y, PMF.bind_bind, PMF.bind_map, Function.comp_def] using hbound

private theorem linFH_subExp_ddhStage {F P0 : PrimeOrderGroupFamily}
    {setupF : ℕ → PMF F.Desc} {wDDH wOut metaLen sampPoly hops : ℕ → ℕ} {d₀ : ℕ}
    {red : LinFHSwitchMeta → F.DDHInput → ProbComp (DPVSView P0)}
    (hredPPT : IsPPTOn (encProd encLinFHSwitchMeta F.encDDHInput) (encDPVSView P0)
      (fun p => red p.1 p.2))
    (hwDDH : PolynomiallyBounded wDDH) (hwOut : PolynomiallyBounded wOut)
    (hMetaPoly : PolynomiallyBounded metaLen) (hsampPoly : PolynomiallyBounded sampPoly)
    (hHopsPoly : PolynomiallyBounded hops)
    (hDDH : SubExpCircuitIndistinguishableWithExp d₀ wDDH
      (F.ddhRealWordEnsemble setupF) (F.ddhRandomWordEnsemble setupF))
    (hInv : ∀ᶠ κ in atTop,
      F.expectedInvOrder setupF κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    (H : ℕ → ℕ → PMF (List Bool))
    (meta0 meta1 : ℕ → ℕ → LinFHSwitchMeta)
    (rand0 rand1 : ℕ → ℕ → PMF (List Bool))
    (hMeta0 : ∀ κ k, k < hops κ → (encLinFHSwitchMeta (meta0 κ k)).length ≤ metaLen κ)
    (hMeta1 : ∀ κ k, k < hops κ → (encLinFHSwitchMeta (meta1 κ k)).length ≤ metaLen κ)
    (hSuppH : ∀ κ k, k ≤ hops κ → ∀ bs ∈ (H κ k).support, bs.length ≤ wOut κ)
    (hSuppRand : ∀ κ k, k < hops κ →
      (∀ bs ∈ (rand0 κ k).support, bs.length ≤ wOut κ) ∧
      (∀ bs ∈ (rand1 κ k).support, bs.length ≤ wOut κ))
    (hSuppRed : ∀ κ k, k < hops κ →
      (∀ d ∈ (setupF κ).support, ∀ t : F.Carrier d × F.Carrier d × F.Carrier d,
        ∀ v ∈ (ProbComp.eval (red (meta0 κ k) ⟨⟨κ, d, t.1, t.2.1⟩, t.2.2⟩)).support,
          (encDPVSView P0 v).length ≤ wOut κ) ∧
      (∀ d ∈ (setupF κ).support, ∀ t : F.Carrier d × F.Carrier d × F.Carrier d,
        ∀ v ∈ (ProbComp.eval (red (meta1 κ k) ⟨⟨κ, d, t.1, t.2.1⟩, t.2.2⟩)).support,
          (encDPVSView P0 v).length ≤ wOut κ))
    (hHop : ∀ κ k, k < hops κ →
      let realRed (m : LinFHSwitchMeta) := (setupF κ).bind fun d =>
        (F.ddhRealTupleLaw d).bind fun (u, v, w) =>
          (ProbComp.eval (red m ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P0)
      let randRed (m : LinFHSwitchMeta) := (setupF κ).bind fun d =>
        (F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
          (ProbComp.eval (red m ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P0)
      let εS : ℝ≥0∞ := (((sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞)
      CloseTo (H κ k) (realRed (meta0 κ k)) εS ∧
      CloseTo (rand0 κ k) (randRed (meta0 κ k)) εS ∧
      CloseTo (rand0 κ k) (rand1 κ k) (F.expectedInvOrder setupF κ) ∧
      CloseTo (rand1 κ k) (randRed (meta1 κ k)) εS ∧
      CloseTo (H κ (k + 1)) (realRed (meta1 κ k)) εS) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1) wOut
      (fun κ => H κ 0) (fun κ => H κ (hops κ)) := by
  obtain ⟨pRed, hpRedPoly, _, hpRed⟩ := circuitIndistinguishableAt_bind_isPPTOn hredPPT
  refine subExp_of_concrete_poly_reduction hDDH
    (fun κ => hSuppH κ 0 (Nat.zero_le _)) (fun κ => hSuppH κ (hops κ) le_rfl)
    (show PolynomiallyBounded
      (fun κ => pRed (2 * metaLen κ + 1 + wDDH κ + wOut κ) + 2) by
      fun_prop)
    (show PolynomiallyBounded (fun κ => 2 * hops κ) by fun_prop)
    (show PolynomiallyBounded (fun κ => 2 * hops κ) by fun_prop)
    (show PolynomiallyBounded (fun κ => 4 * hops κ * sampPoly κ) by fun_prop) ?_
  filter_upwards [hInv] with κ hκInv sizeBound err hddh
  have hhyb := CircuitIndistinguishableAt.hybrid (H κ) (hops κ)
    (2 * err + F.expectedInvOrder setupF κ + 4 * ((sampPoly κ : ℝ≥0) / (2 : ℝ≥0) ^ κ))
    (hSuppH κ 0 (Nat.zero_le _)) fun k hk => by
      obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hHop κ k hk
      obtain ⟨hR0, hR1⟩ := hSuppRed κ k hk
      obtain ⟨hr0s, hr1s⟩ := hSuppRand κ k hk
      have h0 := circuitIndistinguishableAt_ddh_redStep hpRed (meta0 κ k) (hMeta0 κ k hk)
        hddh hR0
      have h1 := circuitIndistinguishableAt_ddh_redStep hpRed (meta1 κ k) (hMeta1 κ k hk)
        hddh hR1
      have ha := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound)
        (hSuppH κ k hk.le) h0.1 hc0
      have hb := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound)
        hr0s h0.2.1 hc1
      have hc := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound)
        hr0s hr1s hc2
      have hd := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound)
        hr1s h1.2.1 hc3
      have he := SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound)
        (hSuppH κ (k + 1) hk) h1.1 hc4
      refine (((((ha.trans h0).trans hb.symm).trans hc).trans hd).trans h1.symm).trans he.symm
        |>.mono le_rfl (le_of_eq (by ring))
  refine hhyb.mono le_rfl (le_trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hκInv) le_rfl) zero_le)
    (le_of_eq ?_))
  push_cast
  ring

/-! ### 2. Row mixing, key/ciphertext stages, and 5-stage IND function hiding -/

private theorem dpvsMixRows_set_succ {A B : List (List ℕ)} (h : A.length = B.length) {k : ℕ}
    (hk : k < A.length) :
    (dpvsMixRows A B k).set k (B[k]'(h ▸ hk)) = dpvsMixRows A B (k + 1) := by
  have hkB : k < B.length := h ▸ hk
  have htake : (B.take k).length = k := List.length_take_of_le hkB.le
  have htake1 : (B.take (k + 1)).length = k + 1 := List.length_take_of_le hkB
  refine List.ext_getElem (by simp [length_dpvsMixRows rfl h.symm]) fun i hi _ => ?_
  rw [List.length_set, length_dpvsMixRows rfl h.symm] at hi
  by_cases hik : i = k
  · subst hik
    simp only [List.getElem_set_self, dpvsMixRows]
    rw [List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_set_ne (Ne.symm hik)]
    simp only [dpvsMixRows]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_take, List.getElem_take]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_drop, List.getElem_drop]
      congr 1
      omega

private theorem dpvsMixRows_getElem_self {A B : List (List ℕ)} (h : A.length = B.length) {k : ℕ}
    (hk : k < A.length) :
    (dpvsMixRows A B k)[k]'(length_dpvsMixRows rfl h.symm ▸ hk) = A[k] := by
  simp only [dpvsMixRows]
  rw [List.getElem_append_right (by rw [List.length_take_of_le (by omega)]), List.getElem_drop]
  congr 1
  rw [List.length_take_of_le (by omega)]
  omega

private def linFHMetaLen (S : PrimePairingSetup) (ℓ qK qC : ℕ → ℕ) (κ : ℕ) : ℕ :=
  2 * (2 * ℓ κ) + 2 * (qK κ + qC κ) +
    2 * (qK κ * (2 * (2 * ℓ κ * (2 * (encNat (S.primeOrder κ)).length + 1)) + 1)) +
    qC κ * (2 * (2 * ℓ κ * (2 * (encNat (S.primeOrder κ)).length + 1)) + 1) + 3

private theorem polynomiallyBounded_linFHMetaLen (S : PrimePairingSetup) {ℓ qK qC : ℕ → ℕ}
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC) :
    PolynomiallyBounded (linFHMetaLen S ℓ qK qC) := by
  obtain ⟨c, d, hq⟩ := S.primeOrder_poly.polyBounded_length.exists_le
  have hqEnc : PolynomiallyBounded (fun κ => (encNat (S.primeOrder κ)).length) :=
    polynomiallyBounded_iff_le.mpr ⟨c, d, fun κ => by simpa [encUnary_apply] using hq κ⟩
  unfold linFHMetaLen
  fun_prop

private theorem dotProduct_sub_zmod_congr_left {q₁ q₂ L : ℕ} (hq : q₁ = q₂) (x y z : List ℕ) :
    dotProduct (toZModVec q₁ L x - toZModVec q₁ L y) (toZModVec q₁ L z) = 0 ↔
    dotProduct (toZModVec q₂ L x - toZModVec q₂ L y) (toZModVec q₂ L z) = 0 := by
  subst hq
  rfl

private theorem dotProduct_sub_zmod_congr_right {q₁ q₂ L : ℕ} (hq : q₁ = q₂) (x y z : List ℕ) :
    dotProduct (toZModVec q₁ L x) (toZModVec q₁ L y - toZModVec q₁ L z) = 0 ↔
    dotProduct (toZModVec q₂ L x) (toZModVec q₂ L y - toZModVec q₂ L z) = 0 := by
  subst hq
  rfl

private theorem dpvsMixRows_eq_right {A B : List (List ℕ)} {n : ℕ}
    (hA : A.length = n) (hB : B.length = n) : dpvsMixRows A B n = B := by
  simp [dpvsMixRows, List.take_of_length_le hB.le, List.drop_of_length_le hA.le]

private theorem dpvsMixRows_map_set_succ (q L : ℕ) {A B : List (List ℕ)}
    (hLen : A.length = B.length) {k : ℕ} (hk : k < A.length) :
    (dpvsMixRows A B (k + 1)).map (toZModVec q L) =
      ((dpvsMixRows A B k).map (toZModVec q L)).set k (toZModVec q L (B[k]'(hLen ▸ hk))) := by
  rw [← dpvsMixRows_set_succ hLen hk, List.map_set]

private theorem linFH_subExp_stage_core {S : PrimePairingSetup} {F : PrimeOrderGroupFamily}
    {wF : ℕ → ℕ} {dF : ℕ}
    (setupF : ℕ → PMF F.Desc)
    {red : LinFHSwitchMeta → F.DDHInput → ProbComp (DPVSView S.P.G₀)}
    (hredPPT : IsPPTOn (encProd encLinFHSwitchMeta F.encDDHInput) (encDPVSView S.P.G₀)
      (fun p => red p.1 p.2))
    (hwF : PolynomiallyBounded wF)
    (hsubF : SubExpCircuitIndistinguishableWithExp dF wF
      (F.ddhRealWordEnsemble setupF) (F.ddhRandomWordEnsemble setupF))
    (hinvF : ∀ᶠ κ in atTop,
      F.expectedInvOrder setupF κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot dF κ)⁻¹)
    {ℓ qK qC hops : ℕ → ℕ}
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hhops : PolynomiallyBounded hops)
    (Hgiven : ℕ → ℕ → F.Desc → PMF (List Bool)) (mAt : ℕ → ℕ → ℕ → LinFHSwitchMeta)
    (Rgiven : ℕ → ℕ → ℕ → F.Desc → PMF (List Bool))
    (hmLen : ∀ κ k j, k < hops κ → j ≤ hops κ →
      (encLinFHSwitchMeta (mAt κ k j)).length ≤ linFHMetaLen S ℓ qK qC κ)
    (hSuppH : ∀ κ k, k ≤ hops κ →
      ∀ d ∈ (setupF κ).support, ∀ bs ∈ (Hgiven κ k d).support,
        bs.length ≤ dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC κ)
    (hSuppR : ∀ κ k j, k < hops κ → j ≤ hops κ →
      ∀ d ∈ (setupF κ).support, ∀ bs ∈ (Rgiven κ k j d).support,
        bs.length ≤ dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC κ)
    (hSuppRed : ∀ κ k j, k < hops κ → j ≤ hops κ →
      ∀ d ∈ (setupF κ).support, ∀ t : F.Carrier d × F.Carrier d × F.Carrier d,
        ∀ v ∈ (ProbComp.eval (red (mAt κ k j) ⟨⟨κ, d, t.1, t.2.1⟩, t.2.2⟩)).support,
          (encDPVSView S.P.G₀ v).length ≤
            dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC κ)
    (hRealRand : ∀ κ k j, k < hops κ → j ≤ hops κ → ∀ d ∈ (setupF κ).support,
      CloseTo (Hgiven κ j d)
        ((F.ddhRealTupleLaw d).bind fun (u, v, w) =>
          (ProbComp.eval (red (mAt κ k j) ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView S.P.G₀))
        ((((4 * (2 * ℓ κ) + qK κ + qC κ + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) ∧
      CloseTo (Rgiven κ k j d)
        ((F.ddhRandomTupleLaw d).bind fun (u, v, w) =>
          (ProbComp.eval (red (mAt κ k j) ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView S.P.G₀))
        ((((4 * (2 * ℓ κ) + qK κ + qC κ + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞))
    (hShift : ∀ κ k, k < hops κ → ∀ d ∈ (setupF κ).support,
      CloseTo (Rgiven κ k k d) (Rgiven κ k (k + 1) d) (F.expectedInvOrder setupF κ)) :
    SubExpCircuitIndistinguishableWithExp (dF + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
      (fun κ => (setupF κ).bind (Hgiven κ 0))
      (fun κ => (setupF κ).bind (Hgiven κ (hops κ))) := by
  exact linFH_subExp_ddhStage hredPPT hwF
    (polynomiallyBounded_dpvsWordWidth S.P.G₀ S.P.G₁ S.polynomiallyBounded_descLenBound
      (by fun_prop) hqK hqC)
    (polynomiallyBounded_linFHMetaLen S hℓ hqK hqC)
    (show PolynomiallyBounded (fun κ => 4 * (2 * ℓ κ) + qK κ + qC κ + 5) by fun_prop)
    hhops hsubF hinvF (fun κ j => (setupF κ).bind (Hgiven κ j))
    (fun κ k => mAt κ k k) (fun κ k => mAt κ k (k + 1))
    (fun κ k => (setupF κ).bind (Rgiven κ k k)) (fun κ k => (setupF κ).bind (Rgiven κ k (k + 1)))
    (fun κ k hk => hmLen κ k k hk hk.le) (fun κ k hk => hmLen κ k (k + 1) hk hk)
    (fun κ k hk bs hbs => by
      supp_cases hbs with ⟨d, hd, hview⟩
      exact hSuppH κ k hk d hd bs hview)
    (fun κ k hk =>
      ⟨fun bs hbs => by
          supp_cases hbs with ⟨d, hd, hview⟩
          exact hSuppR κ k k hk hk.le d hd bs hview,
       fun bs hbs => by
          supp_cases hbs with ⟨d, hd, hview⟩
          exact hSuppR κ k (k + 1) hk hk d hd bs hview⟩)
    (fun κ k hk => ⟨hSuppRed κ k k hk hk.le, hSuppRed κ k (k + 1) hk hk⟩)
    (fun κ k hk =>
      let bnd {P Q : F.Desc → PMF (List Bool)} {ε : ℝ≥0∞}
          (h : ∀ d ∈ (setupF κ).support, CloseTo (P d) (Q d) ε) :=
        CloseTo.bind_right (setupF κ) h
      ⟨bnd fun d hd => (hRealRand κ k k hk hk.le d hd).1,
       bnd fun d hd => (hRealRand κ k k hk hk.le d hd).2,
       bnd fun d hd => hShift κ k hk d hd,
       bnd fun d hd => (hRealRand κ k (k + 1) hk hk d hd).2,
       bnd fun d hd => (hRealRand κ k (k + 1) hk hk d hd).1⟩)

private theorem dpvsMixRows_bound {A B : List (List ℕ)} {L q j : ℕ}
    (hA : ∀ x ∈ A, x.length = L ∧ ∀ a ∈ x, a < q)
    (hB : ∀ x ∈ B, x.length = L ∧ ∀ a ∈ x, a < q) :
    ∀ x ∈ dpvsMixRows A B j, x.length = L ∧ ∀ a ∈ x, a < q := fun x hx =>
  (mem_dpvsMixRows hx).elim (hA x) (hB x)

private theorem linFH_subExp_keyStage {S : PrimePairingSetup} {w₀ : ℕ → ℕ} {d₀ : ℕ}
    (hw₀ : PolynomiallyBounded w₀)
    (hsub₀ : SubExpCircuitIndistinguishableWithExp d₀ w₀
      (S.P.G₀.ddhRealWordEnsemble S.setupLaw) (S.P.G₀.ddhRandomWordEnsemble S.setupLaw))
    (hinv₀ : ∀ᶠ κ in atTop,
      S.P.G₀.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (U0 U1 V : ℕ → List (List ℕ))
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hU0len : ∀ κ, (U0 κ).length = qK κ) (hU1len : ∀ κ, (U1 κ).length = qK κ)
    (hVlen : ∀ κ, (V κ).length = qC κ)
    (hU0b : ∀ κ, ∀ x ∈ U0 κ, x.length = 2 * ℓ κ ∧ ∀ a ∈ x, a < S.primeOrder κ)
    (hU1b : ∀ κ, ∀ x ∈ U1 κ, x.length = 2 * ℓ κ ∧ ∀ a ∈ x, a < S.primeOrder κ)
    (hVb : ∀ κ, ∀ y ∈ V κ, y.length = 2 * ℓ κ ∧ ∀ a ∈ y, a < S.primeOrder κ)
    (horth : ∀ κ (k : ℕ) (hk : k < qK κ) (y : List ℕ), y ∈ V κ →
      dotProduct
        (toZModVec (S.primeOrder κ) (2 * ℓ κ) ((U1 κ)[k]'(hU1len κ ▸ hk)) -
          toZModVec (S.primeOrder κ) (2 * ℓ κ) ((U0 κ)[k]'(hU0len κ ▸ hk)))
        (toZModVec (S.primeOrder κ) (2 * ℓ κ) y) = 0) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U0 κ) (V κ))
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U1 κ) (V κ)) := by
  let N (κ : ℕ) := 2 * ℓ κ + 4
  let Hgiven (κ j : ℕ) (d : S.P.G₀.Desc) := linFHIdealView S.P d
    ((dpvsMixRows (U0 κ) (U1 κ) j).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
    ((V κ).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
  let mAt (κ k j : ℕ) : LinFHSwitchMeta := ⟨2 * ℓ κ, k, dpvsMixRows (U0 κ) (U1 κ) j, V κ⟩
  let Rgiven (κ k j : ℕ) (d : S.P.G₀.Desc) : PMF (List Bool) :=
    letI : NeZero (S.P.G₀.order d) := ⟨(S.P.G₀.prime_order d).ne_zero⟩
    (PMF.uniformOfFintype (ZMod (S.P.G₀.order d))).bind
      (linFHKeyHybridView S.P d k
        ((dpvsMixRows (U0 κ) (U1 κ) j).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
        ((V κ).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ))))
  have hmixB (κ j : ℕ) := dpvsMixRows_bound (j := j) (hU0b κ) (hU1b κ)
  have hmixLen (κ j : ℕ) := length_dpvsMixRows (k := j) (hU0len κ) (hU1len κ)
  have hst := linFH_subExp_stage_core (S := S) (F := S.P.G₀) S.setupLaw
    (isPPTOn_linFHKeySwitchRed S.P) hw₀ hsub₀ hinv₀ hℓ hqK hqC hqK Hgiven mAt Rgiven
    (fun κ k j hk _ => length_encLinFHSwitchMeta_le (by omega) (hmixLen κ j).le (hVlen κ).le
      (fun x hx => ⟨(hmixB κ j x hx).1.le, fun a ha => ((hmixB κ j x hx).2 a ha).le⟩)
      (fun y hy => ⟨(hVb κ y hy).1.le, fun a ha => ((hVb κ y hy).2 a ha).le⟩))
    (fun κ k _ d hd bs hbs => linFHIdealView_support_le S.P (N := N)
      (S.length_encDesc_le_descLenBound hd) le_rfl (by simp [hmixLen κ k]) (by simp [hVlen κ])
      bs hbs)
    (fun κ k j _ _ d hd bs hbs => by
      supp_cases hbs [Rgiven] with ⟨δ, hview⟩
      exact linFHKeyHybridView_support_le S.P (N := N) (S.length_encDesc_le_descLenBound hd) le_rfl
        (by simp [hmixLen κ j]) (by simp [hVlen κ]) δ bs hview)
    (fun κ k j _ _ d hd _ v hv => linFHKeySwitchRed_support_le S.P (N := N)
      (S.length_encDesc_le_descLenBound hd) le_rfl (hmixLen κ j).le (hVlen κ).le v hv)
    (fun κ k j _ _ d _ => by
      simpa only [Hgiven, Rgiven, mAt, hmixLen κ j, hVlen κ] using
        closeTo_linFHKeySwitch_real_rand S.P κ d (mAt κ k j)
          (fun x hx => (hmixB κ j x hx).1.ge) (fun y hy => (hVb κ y hy).1.ge))
    (fun κ k hk d hd => by
      have hord := S.order_eq_primeOrder hd
      have hLen := (hU0len κ).trans (hU1len κ).symm
      dsimp only [Rgiven]
      rw [dpvsMixRows_map_set_succ (S.P.G₀.order d) (2 * ℓ κ) hLen (hU0len κ ▸ hk),
        S.expected_inv_order_eq κ, ← one_div, ← hord]
      refine linFHKeyRandView_closeTo_shift S.P d
        (by simpa only [List.length_map, hmixLen κ k] using hk) _ fun y hy => ?_
      rcases List.mem_map.mp hy with ⟨yRaw, hyRaw, rfl⟩
      simp only [List.getElem_map, dpvsMixRows_getElem_self hLen (hU0len κ ▸ hk)]
      exact (dotProduct_sub_zmod_congr_left hord ..).mpr (horth κ k hk yRaw hyRaw))
  have hH0 : (fun κ => (S.setupLaw κ).bind (Hgiven κ 0)) =
      fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U0 κ) (V κ) :=
    funext fun κ => by simp [Hgiven, linFHIdealEnsemble, dpvsMixRows]
  have hHn : (fun κ => (S.setupLaw κ).bind (Hgiven κ (qK κ))) =
      fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U1 κ) (V κ) :=
    funext fun κ => by
      simp [Hgiven, linFHIdealEnsemble, dpvsMixRows_eq_right (hU0len κ) (hU1len κ)]
  rwa [hH0, hHn] at hst

private theorem linFH_subExp_ctStage {S : PrimePairingSetup} {w₁ : ℕ → ℕ} {d₁ : ℕ}
    (hw₁ : PolynomiallyBounded w₁)
    (hsub₁ : SubExpCircuitIndistinguishableWithExp d₁ w₁
      (S.P.G₁.toFamily.ddhRealWordEnsemble S.setupLaw)
      (S.P.G₁.toFamily.ddhRandomWordEnsemble S.setupLaw))
    (hinv₁ : ∀ᶠ κ in atTop,
      S.P.G₁.toFamily.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₁ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (U V0 V1 : ℕ → List (List ℕ))
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hUlen : ∀ κ, (U κ).length = qK κ) (hV0len : ∀ κ, (V0 κ).length = qC κ)
    (hV1len : ∀ κ, (V1 κ).length = qC κ)
    (hUb : ∀ κ, ∀ x ∈ U κ, x.length = 2 * ℓ κ ∧ ∀ a ∈ x, a < S.primeOrder κ)
    (hV0b : ∀ κ, ∀ y ∈ V0 κ, y.length = 2 * ℓ κ ∧ ∀ a ∈ y, a < S.primeOrder κ)
    (hV1b : ∀ κ, ∀ y ∈ V1 κ, y.length = 2 * ℓ κ ∧ ∀ a ∈ y, a < S.primeOrder κ)
    (horth : ∀ κ (k : ℕ) (hk : k < qC κ) (x : List ℕ), x ∈ U κ →
      dotProduct (toZModVec (S.primeOrder κ) (2 * ℓ κ) x)
        (toZModVec (S.primeOrder κ) (2 * ℓ κ) ((V1 κ)[k]'(hV1len κ ▸ hk)) -
          toZModVec (S.primeOrder κ) (2 * ℓ κ) ((V0 κ)[k]'(hV0len κ ▸ hk))) = 0) :
    SubExpCircuitIndistinguishableWithExp (d₁ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U κ) (V0 κ))
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U κ) (V1 κ)) := by
  let N (κ : ℕ) := 2 * ℓ κ + 4
  let Hgiven (κ j : ℕ) (d : S.P.G₀.Desc) := linFHIdealView S.P d
    ((U κ).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
    ((dpvsMixRows (V0 κ) (V1 κ) j).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
  let mAt (κ k j : ℕ) : LinFHSwitchMeta := ⟨2 * ℓ κ, k, U κ, dpvsMixRows (V0 κ) (V1 κ) j⟩
  let Rgiven (κ k j : ℕ) (d : S.P.G₀.Desc) : PMF (List Bool) :=
    letI : NeZero (S.P.G₀.order d) := ⟨(S.P.G₀.prime_order d).ne_zero⟩
    (PMF.uniformOfFintype (ZMod (S.P.G₀.order d))).bind
      (linFHCtHybridView S.P d k
        ((U κ).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ)))
        ((dpvsMixRows (V0 κ) (V1 κ) j).map (toZModVec (S.P.G₀.order d) (2 * ℓ κ))))
  have hmixB (κ j : ℕ) := dpvsMixRows_bound (j := j) (hV0b κ) (hV1b κ)
  have hmixLen (κ j : ℕ) := length_dpvsMixRows (k := j) (hV0len κ) (hV1len κ)
  have hst := linFH_subExp_stage_core (S := S) (F := S.P.G₁.toFamily) S.setupLaw
    (isPPTOn_linFHCtSwitchRed S.P) hw₁ hsub₁ hinv₁ hℓ hqK hqC hqC Hgiven mAt Rgiven
    (fun κ k j hk _ => length_encLinFHSwitchMeta_le (by omega) (hUlen κ).le (hmixLen κ j).le
      (fun x hx => ⟨(hUb κ x hx).1.le, fun a ha => ((hUb κ x hx).2 a ha).le⟩)
      (fun y hy => ⟨(hmixB κ j y hy).1.le, fun a ha => ((hmixB κ j y hy).2 a ha).le⟩))
    (fun κ k _ d hd bs hbs => linFHIdealView_support_le S.P (N := N)
      (S.length_encDesc_le_descLenBound hd) le_rfl (by simp [hUlen κ]) (by simp [hmixLen κ k])
      bs hbs)
    (fun κ k j _ _ d hd bs hbs => by
      supp_cases hbs [Rgiven] with ⟨δ, hview⟩
      exact linFHCtHybridView_support_le S.P (N := N) (S.length_encDesc_le_descLenBound hd) le_rfl
        (by simp [hUlen κ]) (by simp [hmixLen κ j]) δ bs hview)
    (fun κ k j _ _ d hd _ v hv => linFHCtSwitchRed_support_le S.P (N := N)
      (S.length_encDesc_le_descLenBound hd) le_rfl (hUlen κ).le (hmixLen κ j).le v hv)
    (fun κ k j _ _ d _ => by
      simpa only [Hgiven, Rgiven, mAt, hUlen κ, hmixLen κ j] using
        closeTo_linFHCtSwitch_real_rand S.P κ d (mAt κ k j)
          (fun x hx => (hUb κ x hx).1.ge) (fun y hy => (hmixB κ j y hy).1.ge))
    (fun κ k hk d hd => by
      have hord := S.order_eq_primeOrder hd
      have hLen := (hV0len κ).trans (hV1len κ).symm
      have hinvEq : S.P.G₁.toFamily.expectedInvOrder S.setupLaw κ = (S.primeOrder κ : ℝ≥0)⁻¹ :=
        S.expected_inv_order_eq κ
      dsimp only [Rgiven]
      rw [dpvsMixRows_map_set_succ (S.P.G₀.order d) (2 * ℓ κ) hLen (hV0len κ ▸ hk),
        hinvEq, ← one_div, ← hord]
      refine linFHCtRandView_closeTo_shift S.P d
        (by simpa only [List.length_map, hmixLen κ k] using hk) _ fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨xRaw, hxRaw, rfl⟩
      simp only [List.getElem_map, dpvsMixRows_getElem_self hLen (hV0len κ ▸ hk)]
      exact (dotProduct_sub_zmod_congr_right hord ..).mpr (horth κ k hk xRaw hxRaw))
  have hH0 : (fun κ => (S.setupLaw κ).bind (Hgiven κ 0)) =
      fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U κ) (V0 κ) :=
    funext fun κ => by simp [Hgiven, linFHIdealEnsemble, dpvsMixRows]
  have hHn : (fun κ => (S.setupLaw κ).bind (Hgiven κ (qC κ))) =
      fun κ => linFHIdealEnsemble S κ (2 * ℓ κ) (U κ) (V1 κ) :=
    funext fun κ => by
      simp [Hgiven, linFHIdealEnsemble, dpvsMixRows_eq_right (hV0len κ) (hV1len κ)]
  rwa [hH0, hHn] at hst

private theorem closeTo_linFHView_ideal_ensemble (S : PrimePairingSetup) (κ ℓ : ℕ)
    (X Y : List (List ℕ)) :
    CloseTo (linFHViewEnsemble S κ ℓ X Y)
      (linFHIdealEnsemble S κ (2 * ℓ)
        (X.map fun x => twoSlotMod (S.primeOrder κ) ℓ x [])
        (Y.map fun y => twoSlotMod (S.primeOrder κ) ℓ y []))
      ((((8 * ℓ + 6 + X.length + Y.length : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) := by
  rw [linFHViewEnsemble, linFHIdealEnsemble]
  refine CloseTo.bind_right _ fun d hd => ?_
  have hord : S.P.G₀.order d = S.primeOrder κ := S.order_eq_primeOrder hd
  have hcl := (closeTo_linFHView_ideal S.P κ ℓ d X Y).symm
  have hmapEq (Z : List (List ℕ)) :
      (Z.map (leftSlot ℓ)).map (toZModVec (S.P.G₀.order d) (2 * ℓ)) =
      (Z.map fun z => twoSlotMod (S.primeOrder κ) ℓ z []).map
        (toZModVec (S.P.G₀.order d) (2 * ℓ)) := by
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun z _ => ?_
    rw [hord, toZModVec_twoSlotMod]
    rfl
  simpa only [hmapEq X, hmapEq Y] using hcl

private theorem linFH_subExp_real_ideal {S : PrimePairingSetup} {w₀ : ℕ → ℕ} {d₀ : ℕ}
    (hsub₀ : SubExpCircuitIndistinguishableWithExp d₀ w₀
      (S.P.G₀.ddhRealWordEnsemble S.setupLaw) (S.P.G₀.ddhRandomWordEnsemble S.setupLaw))
    {ℓ qK qC : ℕ → ℕ} (X Y : ℕ → List (List ℕ))
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hX : ∀ κ, (X κ).length = qK κ) (hY : ∀ κ, (Y κ).length = qC κ) :
    SubExpCircuitIndistinguishableWithExp (d₀ + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
      (fun κ => linFHViewEnsemble S κ (ℓ κ) (X κ) (Y κ))
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ)
        ((X κ).map fun x => twoSlotMod (S.primeOrder κ) (ℓ κ) x [])
        ((Y κ).map fun y => twoSlotMod (S.primeOrder κ) (ℓ κ) y [])) := by
  let N (κ : ℕ) := 2 * ℓ κ + 4
  let wOut := dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound N qK qC
  have hRealSupp (κ : ℕ) :
      ∀ bs ∈ (linFHViewEnsemble S κ (ℓ κ) (X κ) (Y κ)).support, bs.length ≤ wOut κ := by
    intro bs hbs
    supp_cases hbs [linFHViewEnsemble] with ⟨d, hd, hview⟩
    exact linFHViewComp_support_le S.P (N := N) (S.length_encDesc_le_descLenBound hd) le_rfl
      (hX κ).le (hY κ).le bs ((PMF.mem_support_map_iff ..).mpr hview)
  have hIdSupp (κ : ℕ) :
      ∀ bs ∈ (linFHIdealEnsemble S κ (2 * ℓ κ)
        ((X κ).map fun x => twoSlotMod (S.primeOrder κ) (ℓ κ) x [])
        ((Y κ).map fun y => twoSlotMod (S.primeOrder κ) (ℓ κ) y [])).support,
        bs.length ≤ wOut κ := by
    intro bs hbs
    supp_cases hbs [linFHIdealEnsemble] with ⟨d, hd, hview⟩
    exact linFHIdealView_support_le S.P (N := N) (S.length_encDesc_le_descLenBound hd) le_rfl
      (by simp [hX κ]) (by simp [hY κ]) bs hview
  refine subExp_of_concrete_poly_reduction hsub₀ hRealSupp hIdSupp
    (show PolynomiallyBounded (fun _ => 0) by fun_prop)
    (show PolynomiallyBounded (fun _ => 0) by fun_prop)
    (show PolynomiallyBounded (fun _ => 0) by fun_prop)
    (show PolynomiallyBounded (fun κ => 8 * ℓ κ + 6 + qK κ + qC κ) by fun_prop)
    (Filter.Eventually.of_forall fun κ sizeBound _ _ => by
      have hcl := closeTo_linFHView_ideal_ensemble S κ (ℓ κ) (X κ) (Y κ)
      rw [hX κ, hY κ] at hcl
      exact (SubExp.circuitIndistinguishableAt_of_closeTo (sizeBound := sizeBound) (hRealSupp κ)
        (hIdSupp κ) hcl).mono le_rfl (le_of_eq (by simp)))

private theorem toZModVec_nil (q ℓ : ℕ) : toZModVec q ℓ [] = 0 := by
  funext i
  simp [toZModVec_apply]

private theorem map_twoSlotMod_bounds {β : Type} {q ℓ : ℕ} (hq : 0 < q) (Z : List β)
    (f g : β → List ℕ) :
    ∀ w ∈ Z.map fun z => twoSlotMod q ℓ (f z) (g z), w.length = 2 * ℓ ∧ ∀ a ∈ w, a < q := by
  intro w hw
  rcases List.mem_map.mp hw with ⟨z, _, rfl⟩
  exact ⟨length_twoSlotMod q ℓ (f z) (g z), twoSlotMod_mem_lt hq ℓ (f z) (g z)⟩

private theorem linFH_ideal_five_stage {S : PrimePairingSetup} {w₀ w₁ : ℕ → ℕ} {d₀ d₁ : ℕ}
    (hw₀ : PolynomiallyBounded w₀) (hw₁ : PolynomiallyBounded w₁)
    (hsub₀ : SubExpCircuitIndistinguishableWithExp d₀ w₀
      (S.P.G₀.ddhRealWordEnsemble S.setupLaw) (S.P.G₀.ddhRandomWordEnsemble S.setupLaw))
    (hsub₁ : SubExpCircuitIndistinguishableWithExp d₁ w₁
      (S.P.G₁.toFamily.ddhRealWordEnsemble S.setupLaw)
      (S.P.G₁.toFamily.ddhRandomWordEnsemble S.setupLaw))
    (hinv₀ : ∀ᶠ κ in atTop,
      S.P.G₀.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₀ κ)⁻¹)
    (hinv₁ : ∀ᶠ κ in atTop,
      S.P.G₁.toFamily.expectedInvOrder S.setupLaw κ ≤ 2 * ((2 : ℝ≥0) ^ Nat.nthRoot d₁ κ)⁻¹)
    {ℓ qK qC : ℕ → ℕ} (X₀ Y₀ X₁ Y₁ : ℕ → List (List ℕ))
    (hℓ : PolynomiallyBounded ℓ) (hqK : PolynomiallyBounded qK) (hqC : PolynomiallyBounded qC)
    (hX₀ : ∀ κ, (X₀ κ).length = qK κ) (hX₁ : ∀ κ, (X₁ κ).length = qK κ)
    (hY₀ : ∀ κ, (Y₀ κ).length = qC κ) (hY₁ : ∀ κ, (Y₁ κ).length = qC κ)
    (hIP : ∀ κ (i : Fin (qK κ)) (j : Fin (qC κ)),
      dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₀ κ).getD i.val []))
        (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₀ κ).getD j.val [])) =
      dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₁ κ).getD i.val []))
        (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₁ κ).getD j.val []))) :
    SubExpCircuitIndistinguishableWithExp
      (max (max (max (max (d₀ + 1) (d₁ + 1) + 1) (d₀ + 1) + 1) (d₁ + 1) + 1) (d₀ + 1) + 1)
      (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ)
        ((X₀ κ).map fun x => twoSlotMod (S.primeOrder κ) (ℓ κ) x [])
        ((Y₀ κ).map fun y => twoSlotMod (S.primeOrder κ) (ℓ κ) y []))
      (fun κ => linFHIdealEnsemble S κ (2 * ℓ κ)
        ((X₁ κ).map fun x => twoSlotMod (S.primeOrder κ) (ℓ κ) x [])
        ((Y₁ κ).map fun y => twoSlotMod (S.primeOrder κ) (ℓ κ) y [])) := by
  let q := S.primeOrder
  have hqp (κ : ℕ) : 0 < q κ := (S.primeOrder_prime κ).out.pos
  have (κ : ℕ) : NeZero (q κ) := ⟨(hqp κ).ne'⟩
  let U0 (κ : ℕ) := (X₀ κ).map fun x => twoSlotMod (q κ) (ℓ κ) x []
  let U1 (κ : ℕ) := ((X₀ κ).zip (X₁ κ)).map fun p => twoSlotMod (q κ) (ℓ κ) p.1 p.2
  let U2 (κ : ℕ) := (X₁ κ).map fun x => twoSlotMod (q κ) (ℓ κ) x x
  let U3 (κ : ℕ) := (X₁ κ).map fun x => twoSlotMod (q κ) (ℓ κ) x []
  let V0 (κ : ℕ) := (Y₀ κ).map fun y => twoSlotMod (q κ) (ℓ κ) y []
  let V1 (κ : ℕ) := (Y₁ κ).map fun y => twoSlotMod (q κ) (ℓ κ) [] y
  let V2 (κ : ℕ) := (Y₁ κ).map fun y => twoSlotMod (q κ) (ℓ κ) y []
  have hS1 := linFH_subExp_keyStage hw₀ hsub₀ hinv₀ U0 U1 V0 hℓ hqK hqC
    (fun κ => by simp [U0, hX₀ κ]) (fun κ => by simp [U1, hX₀ κ, hX₁ κ])
    (fun κ => by simp [V0, hY₀ κ])
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _)
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) fun κ k hk y hy => by
      rcases List.mem_map.mp hy with ⟨y0, _, rfl⟩
      simp only [U0, U1, q, List.getElem_map, List.getElem_zip, sub_dotProduct,
        toZModVec_twoSlotMod, dotProduct_twoSlot, toZModVec_nil, dotProduct_zero, add_zero,
        sub_self]
  have hS2 := linFH_subExp_ctStage hw₁ hsub₁ hinv₁ U1 V0 V1 hℓ hqK hqC
    (fun κ => by simp [U1, hX₀ κ, hX₁ κ]) (fun κ => by simp [V0, hY₀ κ])
    (fun κ => by simp [V1, hY₁ κ])
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _)
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) fun κ k hk x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [U1, List.length_map, List.length_zip, hX₀ κ, hX₁ κ, min_self] at hi
      have hip := hIP κ ⟨i, hi⟩ ⟨k, hk⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hX₀ κ ▸ hi),
        List.getElem?_eq_getElem (hX₁ κ ▸ hi), List.getElem?_eq_getElem (hY₀ κ ▸ hk),
        List.getElem?_eq_getElem (hY₁ κ ▸ hk), Option.getD_some] at hip
      simp only [U1, V0, V1, q, List.getElem_map, List.getElem_zip, dotProduct_sub,
        toZModVec_twoSlotMod, dotProduct_twoSlot, toZModVec_nil, dotProduct_zero, zero_add,
        add_zero, hip, sub_self]
  have hS3 := linFH_subExp_keyStage hw₀ hsub₀ hinv₀ U1 U2 V1 hℓ hqK hqC
    (fun κ => by simp [U1, hX₀ κ, hX₁ κ]) (fun κ => by simp [U2, hX₁ κ])
    (fun κ => by simp [V1, hY₁ κ])
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _)
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) fun κ k hk y hy => by
      rcases List.mem_map.mp hy with ⟨y1, _, rfl⟩
      simp only [U1, U2, q, List.getElem_map, List.getElem_zip, sub_dotProduct,
        toZModVec_twoSlotMod, dotProduct_twoSlot, toZModVec_nil, dotProduct_zero, zero_add,
        sub_self]
  have hS4 := linFH_subExp_ctStage hw₁ hsub₁ hinv₁ U2 V1 V2 hℓ hqK hqC
    (fun κ => by simp [U2, hX₁ κ]) (fun κ => by simp [V1, hY₁ κ]) (fun κ => by simp [V2, hY₁ κ])
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _)
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) fun κ k hk x hx => by
      rcases List.mem_map.mp hx with ⟨x1, _, rfl⟩
      simp only [V1, V2, q, List.getElem_map, dotProduct_sub, toZModVec_twoSlotMod,
        dotProduct_twoSlot, toZModVec_nil, dotProduct_zero, zero_add, add_zero, sub_self]
  have hS5 := linFH_subExp_keyStage hw₀ hsub₀ hinv₀ U2 U3 V2 hℓ hqK hqC
    (fun κ => by simp [U2, hX₁ κ]) (fun κ => by simp [U3, hX₁ κ]) (fun κ => by simp [V2, hY₁ κ])
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _)
    (fun κ => map_twoSlotMod_bounds (hqp κ) _ _ _) fun κ k hk y hy => by
      rcases List.mem_map.mp hy with ⟨y1, _, rfl⟩
      simp only [U2, U3, q, List.getElem_map, sub_dotProduct, toZModVec_twoSlotMod,
        dotProduct_twoSlot, toZModVec_nil, dotProduct_zero, add_zero, sub_self]
  exact (((hS1.trans hS2).trans hS3).trans hS4).trans hS5

/-- **Sub-exponential multi-key, multi-ciphertext selective IND function-hiding security for
linear-`msk` FH-IPFE from `SubExpSXDH`**: universal reciprocal exponent `d > 0` depending only
on `hSXDH`. -/
theorem linFH_functionHiding_of_subExpSXDH {S : PrimePairingSetup} (hSXDH : SubExpSXDH S) :
    ∃ d : ℕ, 0 < d ∧
      ∀ {ℓ qK qC : ℕ → ℕ} (X₀ Y₀ X₁ Y₁ : ℕ → List (List ℕ)),
        PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
        (∀ κ, (X₀ κ).length = qK κ) → (∀ κ, (X₁ κ).length = qK κ) →
        (∀ κ, (Y₀ κ).length = qC κ) → (∀ κ, (Y₁ κ).length = qC κ) →
        (∀ κ (i : Fin (qK κ)) (j : Fin (qC κ)),
          dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₀ κ).getD i.val []))
            (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₀ κ).getD j.val [])) =
          dotProduct (toZModVec (S.primeOrder κ) (ℓ κ) ((X₁ κ).getD i.val []))
            (toZModVec (S.primeOrder κ) (ℓ κ) ((Y₁ κ).getD j.val []))) →
        SubExpCircuitIndistinguishableWithExp d
          (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
          (fun κ => linFHViewEnsemble S κ (ℓ κ) (X₀ κ) (Y₀ κ))
          (fun κ => linFHViewEnsemble S κ (ℓ κ) (X₁ κ) (Y₁ κ)) := by
  obtain ⟨w₀, hw₀, d₀, hsub₀, hinv₀⟩ := hSXDH.left.exists_width_exp_and_expected_inv_order_le
  obtain ⟨w₁, hw₁, d₁, hsub₁, hinv₁⟩ := hSXDH.right.exists_width_exp_and_expected_inv_order_le
  let dMid := max (max (max (max (d₀ + 1) (d₁ + 1) + 1) (d₀ + 1) + 1) (d₁ + 1) + 1) (d₀ + 1) + 1
  refine ⟨max (max (d₀ + 1) dMid + 1) (d₀ + 1) + 1, Nat.succ_pos _,
    fun {ℓ qK qC} X₀ Y₀ X₁ Y₁ hℓ hqK hqC hX₀ hX₁ hY₀ hY₁ hIP => ?_⟩
  have h5 := linFH_ideal_five_stage hw₀ hw₁ hsub₀ hsub₁ hinv₀ hinv₁ X₀ Y₀ X₁ Y₁ hℓ hqK hqC
    hX₀ hX₁ hY₀ hY₁ hIP
  exact ((linFH_subExp_real_ideal hsub₀ X₀ Y₀ hℓ hqK hqC hX₀ hY₀).trans h5).trans
    (linFH_subExp_real_ideal hsub₀ X₁ Y₁ hℓ hqK hqC hX₁ hY₁).symm

/-! ### 3. Strict-PPT function-hiding simulator and SIM security -/

/-- Input record for the linear-`msk` FH-IPFE function-hiding simulator. -/
structure LinFHSimInput where
  /-- Security parameter (unary). -/ secParam : ℕ
  /-- Inner-product dimension `ℓ` (unary). -/ dim : ℕ
  /-- Ciphertext query count `qC` (unary). -/ qC : ℕ
  /-- Leakage matrix `M_{i,j} = ⟨X_i, Y_j⟩ mod q`. -/ ipMat : List (List ℕ)

/-- Framed binary encoding of `LinFHSimInput`. -/
enc_structure encLinFHSimInput : LinFHSimInput where
  secParam : encUnary, dim : encUnary, qC : encUnary, ipMat : encMatNat

/-- Strict-PPT linear-`msk` FH-IPFE simulator taking only `(κ, ℓ, qC, M)`. -/
@[expose] noncomputable def linFHSimComp (S : PrimePairingSetup) (κ ℓ qC : ℕ)
    (M : List (List ℕ)) : ProbComp (DPVSView S.P.G₀) := do
  let d ← S.setup κ
  let p := factorInnerProdMatrix (S.primeOrder κ) ℓ qC M
  linFHViewComp S.P κ ℓ d p.1 p.2

/-- Encoded word ensemble produced by `linFHSimComp`. -/
@[expose] noncomputable def linFHSimEnsemble (S : PrimePairingSetup) (ℓ qC : ℕ → ℕ)
    (M : ℕ → List (List ℕ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (linFHSimComp S κ (ℓ κ) (qC κ) (M κ))).map (encDPVSView S.P.G₀)

/-- `linFHSimComp` is uniform strict PPT. -/
theorem isPPTOn_linFHSimComp (S : PrimePairingSetup) :
    IsPPTOn encLinFHSimInput (encDPVSView S.P.G₀)
      (fun x => linFHSimComp S x.secParam x.dim x.qC x.ipMat) := by
  have hsetup : IsPPTOn encLinFHSimInput (encProd encLinFHSimInput S.P.G₀.encDesc)
      (fun x => do
        let d ← S.setup x.secParam
        pure (x, d)) := by
    have _ := S.setup_ppt
    realize_ppt
  have hq : ComputableInPolyTime
      (fun p : LinFHSimInput × S.P.G₀.Desc => S.primeOrder p.1.secParam)
      (encProd encLinFHSimInput S.P.G₀.encDesc) encNat :=
    S.primeOrder_poly.comp (by polytime)
  have _ := computableInPolyTime_factorInnerProdMatrix hq (by polytime) (by polytime) (by polytime)
  have hview := (isPPTOn_linFHViewComp S.P).preprocess
    (prepare := fun p : LinFHSimInput × S.P.G₀.Desc =>
      let xy := factorInnerProdMatrix (S.primeOrder p.1.secParam) p.1.dim p.1.qC p.1.ipMat
      (⟨p.1.secParam, p.1.dim, p.2, xy.1, xy.2⟩ : LinFHViewInput S.P))
    (by polytime)
  exact (hsetup.bind hview).congr fun x => by
    simp [linFHSimComp, ProbComp.eval_bind]

/-- **Sub-exponential multi-key, multi-ciphertext selective SIM function-hiding security for
linear-`msk` FH-IPFE from `SubExpSXDH`**: universal reciprocal exponent `d > 0`. -/
theorem linFH_simSecure_of_subExpSXDH {S : PrimePairingSetup} (hSXDH : SubExpSXDH S) :
    ∃ d : ℕ, 0 < d ∧
      ∀ {ℓ qK qC : ℕ → ℕ} (X Y : ℕ → List (List ℕ)),
        PolynomiallyBounded ℓ → PolynomiallyBounded qK → PolynomiallyBounded qC →
        (∀ κ, (X κ).length = qK κ) → (∀ κ, (Y κ).length = qC κ) →
        SubExpCircuitIndistinguishableWithExp d
          (dpvsWordWidth S.P.G₀ S.P.G₁ S.descLenBound (fun κ => 2 * ℓ κ + 4) qK qC)
          (fun κ => linFHViewEnsemble S κ (ℓ κ) (X κ) (Y κ))
          (linFHSimEnsemble S ℓ qC
            (fun κ => innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ))) := by
  obtain ⟨d, hd, hInd⟩ := linFH_functionHiding_of_subExpSXDH hSXDH
  refine ⟨d, hd, fun {ℓ qK qC} X Y hℓ hqK hqC hX hY => ?_⟩
  let xy (κ : ℕ) := factorInnerProdMatrix (S.primeOrder κ) (ℓ κ) (qC κ)
    (innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ))
  have hSimEq :
      (fun κ => linFHViewEnsemble S κ (ℓ κ) (xy κ).1 (xy κ).2) =
      linFHSimEnsemble S ℓ qC
        (fun κ => innerProdMatrix (S.primeOrder κ) (ℓ κ) (X κ) (Y κ)) := funext fun κ => by
    simp [linFHViewEnsemble, linFHSimEnsemble, linFHSimComp, PrimePairingSetup.setupLaw,
      ProbComp.eval_bind, PMF.map_bind, xy]
  rw [← hSimEq]
  refine hInd X Y (fun κ => (xy κ).1) (fun κ => (xy κ).2) hℓ hqK hqC hX
    (fun κ => ?_) hY (fun κ => ?_) (fun κ i j => ?_)
  · have hspec := factorInnerProdMatrix_spec (q := S.primeOrder κ) (ℓ := ℓ κ) (X κ) (Y κ)
    simpa only [xy, hY κ] using hspec.1.trans (hX κ)
  · have hspec := factorInnerProdMatrix_spec (q := S.primeOrder κ) (ℓ := ℓ κ) (X κ) (Y κ)
    simpa only [xy, hY κ] using hspec.2.1
  · have hspec := factorInnerProdMatrix_spec (q := S.primeOrder κ) (ℓ := ℓ κ) (X κ) (Y κ)
    have hij := hspec.2.2 ⟨i.val, (hX κ).symm ▸ i.isLt⟩ ⟨j.val, (hY κ).symm ▸ j.isLt⟩
    simpa only [xy, ← hY κ] using hij.symm

end Cslib.Crypto.AdvancedEnc.IPFE
