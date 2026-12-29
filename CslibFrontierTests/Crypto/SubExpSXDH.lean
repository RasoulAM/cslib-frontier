/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.Pairing.SXDH
public import CslibFrontier.Crypto.Computational.Pairing.SubExpMDDH
public import CslibFrontierTests.Crypto.Pairing
import CslibFrontier.Crypto.Computational.Pairing.BoundedDLog
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Sub-exponential SXDH, Multi-DDH/MDDH, and bounded `GT` discrete-log tests

Genuine non-vacuity refutations, inhabitation checks, and boundary witnesses for:

1. **`PrimePairingSetup` inhabitation and `SubExpDDH` / `SubExpSXDH` refutations**:
   - Concrete `PrimePairingSetup` inhabitant `constPrimePairingSetup` over `biDecodablePrimePairing`
     at `d7` (proving `PrimePairingSetup` is non-empty and inhabitable).
   - Fixed-group refutations for `PrimeOrderGroupFamily.SubExpDDH`, `PairingGroupFamily.SubExpSXDH`,
     and `SubExpSXDH` (`not_subExpDDH_const`, `not_subExpSXDH_pairing_const`,
     `not_subExpSXDH_constPrimePairingSetup`).
   - Symmetric-pairing refutations for `PairingGroupFamily.SubExpSXDH` and `SubExpSXDH`
     (`not_subExpSXDH_pairing_symmetric`, `not_subExpSXDH_symmetric_setup`), matching Boneh-Shoup
     (15.8) and showing that `SubExpSXDH` strictly requires asymmetric bilinear groups.
2. **Non-vacuity refutations for `SubExpSingleSecretMultiDDH`, `SubExpMultiDDH`, and `SubExpMDDH`**:
   - Concrete fixed-group (`d7`) refutations showing each multi-instance circuit assumption fails on
     a constant setup (`not_subExpSingleSecretMultiDDH_const`, `not_subExpMultiDDH_const`,
     `not_subExpMDDH_const`).
3. **Concrete `BoundedDLog` / `boundedDLogGT` boundary witnesses** on `biDecodablePrimePairing` at
   `d7` (prime order 7, unique window `2 * B < 7` for `B ≤ 3`):
   - `B = 0` identity vs non-identity witnesses;
   - negative exponents (`-2`, `-3`) and positive exponents (`2`, `3`);
   - pairing-product discrete-log recovery via `pairEncoded` (`2 * (-1) = -2`, `1 * 3 = 3`);
   - out-of-range `none` witnesses (`B = 1`, exponents `3` and `-3`);
   - malformed / non-canonical bit-string `none` witness (`[false]`).
-/

public section

namespace CslibFrontierTests.Crypto.SubExpSXDH

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.Pairing CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped ENNReal NNReal

/-! ### Concrete `PrimePairingSetup` inhabitant and `SubExpDDH` / `SubExpSXDH` non-vacuity -/

/-- Concrete `PrimePairingSetup` inhabitant using `biDecodablePrimePairing` and constant descriptor
`d7` (`ZMod 7`, prime order 7). Demonstrates that `PrimePairingSetup` is non-empty and
inhabitable without requiring a deterministic poly-time `κ`-bit prime generator. -/
noncomputable def constPrimePairingSetup : PrimePairingSetup where
  P := biDecodablePrimePairing
  setup _ := pure d7
  setup_ppt := by realize_ppt
  primeOrder _ := 7
  setup_order_eq _ d hd := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
    subst hd
    rfl

/-- Concrete fixed-group non-vacuity refutation of `PrimeOrderGroupFamily.SubExpDDH` on
`primeFields` at `d7`. -/
theorem not_subExpDDH_const :
    ¬ primeFields.SubExpDDH (fun _ => PMF.pure d7) :=
  primeFields.not_subExpDDH_const d7

/-- Concrete fixed-group non-vacuity refutation of `PairingGroupFamily.SubExpSXDH` on
`biDecodablePrimePairing` at `d7`. -/
theorem not_subExpSXDH_pairing_const :
    ¬ biDecodablePrimePairing.toPairingGroupFamily.SubExpSXDH (fun _ => PMF.pure d7) :=
  biDecodablePrimePairing.toPairingGroupFamily.not_subExpSXDH_const d7

/-- Concrete symmetric-pairing non-vacuity refutation of `PairingGroupFamily.SubExpSXDH` on
`biDecodablePrimePairing` for every setup law `setup`. -/
theorem not_subExpSXDH_pairing_symmetric (setup : ℕ → PMF PrimeDesc) :
    ¬ biDecodablePrimePairing.toPairingGroupFamily.SubExpSXDH setup :=
  biDecodablePrimePairing.toPairingGroupFamily.not_subExpSXDH_of_symmetric rfl setup

/-- Concrete non-vacuity refutation of `SubExpSXDH` on `constPrimePairingSetup`. -/
theorem not_subExpSXDH_constPrimePairingSetup :
    ¬ SubExpSXDH constPrimePairingSetup :=
  SubExpSXDH.not_of_const constPrimePairingSetup d7 fun _ => ProbComp.eval_pure d7

/-- Symmetric-pairing non-vacuity refutation of `SubExpSXDH` on any symmetric `PrimePairingSetup`
(including `constPrimePairingSetup`). -/
theorem not_subExpSXDH_symmetric_setup (S : PrimePairingSetup) (hsym : S.P.G₁ = S.P.G₀.self) :
    ¬ SubExpSXDH S :=
  SubExpSXDH.not_of_symmetric S hsym

/-! ### Non-vacuity refutations for `SubExpSingleSecretMultiDDH`, `SubExpMultiDDH`, `SubExpMDDH` -/

private theorem not_subExp_of_fixed_tail_gap {X Y : ℕ → PMF (List Bool)}
    (tail : List Bool) {δ : ℝ≥0} (hδ : δ ≠ 0)
    (hgap : ∀ κ, δ ≤ Game.advantage
      ((X κ).map fun bs => decide (bs = Cslib.Encoding.delimit (encUnary κ) ++ tail))
      ((Y κ).map fun bs => decide (bs = Cslib.Encoding.delimit (encUnary κ) ++ tail))) :
    ¬ ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧ SubExpCircuitIndistinguishable width X Y := by
  rintro ⟨width, hwPoly, hsub⟩
  have hci := hsub.computationallyIndistinguishable hwPoly
  let pred : ℕ × List Bool → Bool :=
    fun p => decide (p.2 = Cslib.Encoding.delimit (encUnary p.1) ++ tail)
  have hpred : ComputableInPolyTime pred (encProd encUnary encBits) encBool := by
    have h1 := ComputableInPolyTime.snd encUnary encBits
    have h2 : ComputableInPolyTime
        (fun p : ℕ × List Bool => Cslib.Encoding.delimit (encUnary p.1) ++ tail)
        (encProd encUnary encBits) encBits :=
      (((ComputableInPolyTime.fst encUnary encBits).prod
        (ComputableInPolyTime.const (encOut := encBits) tail)).encoding_comp).of_enc_eq fun _ => by
          simp [encProd_apply, encBits_apply]
    exact (h1.beq h2).of_enc_eq fun p => by
      dsimp only [pred]
      cases h : (p.2 == Cslib.Encoding.delimit (encUnary p.1) ++ tail) <;>
        simp_all [beq_iff_eq]
  have htest : IsPPTOn (encProd encUnary encBits) encBool fun p => pure (pred p) := by
    realize_ppt
  have hneg := hci (fun κ bs => pure (pred (κ, bs))) htest
  have hle : Negligible (fun _ => δ) := negligible_of_le hneg fun κ => by
    simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def] using hgap κ
  exact not_negligible_const hδ hle

private theorem advantage_decide_eq_of_pointMass {X Y : PMF (List Bool)} (w : List Bool) :
    (Game.advantage (X.map fun bs => decide (bs = w))
      (Y.map fun bs => decide (bs = w)) : ℝ) = |(X w).toReal - (Y w).toReal| := by
  classical
  have hprob (P : PMF (List Bool)) : (P.map fun bs => decide (bs = w)) true = P w := by
    rw [PMF.map_apply]
    refine (tsum_congr fun a => by by_cases h : a = w <;> simp [h]).trans (tsum_ite_eq w _)
  rw [Game.coe_advantage, Game.succProbability, Game.succProbability, hprob, hprob]
  rfl

private theorem inv_seven_mul_inv_seven :
    (7 : ℝ≥0∞)⁻¹ * (7 : ℝ≥0∞)⁻¹ = (49 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private theorem inv_seven_mul_inv_fortyNine :
    (7 : ℝ≥0∞)⁻¹ * ((7 * 7 : ℕ) : ℝ≥0∞)⁻¹ = (343 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private theorem singleSecretMultiDDHReal_d7_zero (κ : ℕ) :
    primeFields.singleSecretMultiDDHRealWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) κ
      (primeFields.encSingleSecretMultiDDHInput ⟨κ, d7, 0, [(0, 0)]⟩) = (49 : ℝ≥0∞)⁻¹ := by
  unfold singleSecretMultiDDHRealWordEnsemble multiDDHRealTupleLaw
  simp only [PMF.pure_bind, PMF.bind_apply, PMF.map_comp, Function.comp_def, PMF.map_apply]
  rw [tsum_eq_single (0 : ZMod 7)]
  · rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod 7))]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
        zero_smul, zero_mul, List.ofFn_succ, List.ofFn_zero, ↓reduceIte]
      exact inv_seven_mul_inv_seven
    · intro B hB
      rw [ite_eq_right]
      intro h
      simp only [primeFields.encSingleSecretMultiDDHInput.injective.eq_iff,
        SingleSecretMultiDDHInput.mk.injEq, heq_eq_eq, true_and, List.ofFn_succ, List.ofFn_zero,
        List.cons.injEq, Prod.mk.injEq, and_true] at h
      exact hB (by funext i; fin_cases i; simpa using h.2.1.symm)
  · intro α hα
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro B
    rw [ite_eq_right]
    intro h
    simp only [primeFields.encSingleSecretMultiDDHInput.injective.eq_iff,
      SingleSecretMultiDDHInput.mk.injEq, heq_eq_eq, true_and] at h
    exact hα (by simpa using h.1.symm)

private theorem singleSecretMultiDDHRandom_d7_zero (κ : ℕ) :
    primeFields.singleSecretMultiDDHRandomWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) κ
      (primeFields.encSingleSecretMultiDDHInput ⟨κ, d7, 0, [(0, 0)]⟩) = (343 : ℝ≥0∞)⁻¹ := by
  unfold singleSecretMultiDDHRandomWordEnsemble multiDDHRandomTupleLaw
  simp only [PMF.pure_bind, PMF.bind_apply, PMF.map_comp, Function.comp_def, PMF.map_apply]
  rw [tsum_eq_single (0 : ZMod 7)]
  · rw [tsum_eq_single (fun _ : Fin 1 => ((0 : ZMod 7), (0 : ZMod 7)))]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        ZMod.card, pow_one, zero_smul, List.ofFn_succ, List.ofFn_zero, ↓reduceIte]
      exact inv_seven_mul_inv_fortyNine
    · intro B hB
      rw [ite_eq_right]
      intro h
      simp only [primeFields.encSingleSecretMultiDDHInput.injective.eq_iff,
        SingleSecretMultiDDHInput.mk.injEq, heq_eq_eq, true_and, List.ofFn_succ, List.ofFn_zero,
        List.cons.injEq, Prod.mk.injEq, and_true] at h
      apply hB
      funext i; fin_cases i
      exact Prod.ext (by simpa using h.2.1.symm) (by simpa using h.2.2.symm)
  · intro α hα
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro B
    rw [ite_eq_right]
    intro h
    simp only [primeFields.encSingleSecretMultiDDHInput.injective.eq_iff,
      SingleSecretMultiDDHInput.mk.injEq, heq_eq_eq, true_and] at h
    exact hα (by simpa using h.1.symm)

/-- Concrete fixed-group non-vacuity refutation of `SubExpSingleSecretMultiDDH` on `primeFields` at
`d7` with `count = fun _ => 1`. -/
theorem not_subExpSingleSecretMultiDDH_const :
    ¬ primeFields.SubExpSingleSecretMultiDDH (fun _ => PMF.pure d7) (fun _ => 1) := by
  let tail := Cslib.Encoding.delimit (primeFields.encDesc d7) ++
    (Cslib.Encoding.delimit (primeFields.encode d7 0) ++
      encList (primeFields.encCarrierPair d7) [(0, 0)])
  refine not_subExp_of_fixed_tail_gap tail (δ := (6 : ℝ≥0) / 343) (by positivity) fun κ => ?_
  set w := Cslib.Encoding.delimit (encUnary κ) ++ tail
  have hw : w = primeFields.encSingleSecretMultiDDHInput ⟨κ, d7, 0, [(0, 0)]⟩ := by
    simp [w, tail, primeFields.encSingleSecretMultiDDHInput_apply, encProd_apply]
  rw [← NNReal.coe_le_coe, advantage_decide_eq_of_pointMass w, hw,
    singleSecretMultiDDHReal_d7_zero, singleSecretMultiDDHRandom_d7_zero]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  norm_num

private theorem iid_one_map_multiDDH_zero (κ : ℕ) (μ : PMF (ZMod 7 × List (ZMod 7 × ZMod 7))) :
    (PMF.iid μ 1).map (fun blks => primeFields.encMultiDDHInput ⟨κ, d7, List.ofFn blks⟩)
      (primeFields.encMultiDDHInput ⟨κ, d7, [(0, [(0, 0)])]⟩) =
    μ (0, [(0, 0)]) := by
  rw [PMF.map_apply, tsum_eq_single (fun _ : Fin 1 => ((0 : ZMod 7), [(0, 0)]))]
  · simp only [List.ofFn_succ, List.ofFn_zero, ↓reduceIte, PMF.iid_apply, Fin.prod_univ_one]
  · intro blks hblks
    rw [ite_eq_right]
    intro h
    simp only [primeFields.encMultiDDHInput.injective.eq_iff, MultiDDHInput.mk.injEq, heq_eq_eq,
      true_and, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
    exact hblks (by funext i; fin_cases i; exact h.symm)

private theorem multiDDHReal_d7_zero (κ : ℕ) :
    primeFields.multiDDHRealWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) κ
      (primeFields.encMultiDDHInput ⟨κ, d7, [(0, [(0, 0)])]⟩) = (49 : ℝ≥0∞)⁻¹ := by
  unfold multiDDHRealWordEnsemble
  rw [PMF.pure_bind, iid_one_map_multiDDH_zero]
  unfold multiDDHRealBlockLaw multiDDHRealTupleLaw
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
    PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single (0 : ZMod 7)]
  · rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod 7))]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
        zero_smul, zero_mul, List.ofFn_succ, List.ofFn_zero, ↓reduceIte, mul_one]
      exact inv_seven_mul_inv_seven
    · intro B hB
      rw [ite_eq_right, mul_zero]
      intro h
      simp only [Prod.mk.injEq, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
      exact hB (by funext i; fin_cases i; simpa using h.2.1.symm)
  · intro α hα
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro B
    rw [ite_eq_right, mul_zero]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hα (by simpa using h.1.symm)

private theorem multiDDHRandom_d7_zero (κ : ℕ) :
    primeFields.multiDDHRandomWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) κ
      (primeFields.encMultiDDHInput ⟨κ, d7, [(0, [(0, 0)])]⟩) = (343 : ℝ≥0∞)⁻¹ := by
  unfold multiDDHRandomWordEnsemble
  rw [PMF.pure_bind, iid_one_map_multiDDH_zero]
  unfold multiDDHRandomBlockLaw multiDDHRandomTupleLaw
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
    PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single (0 : ZMod 7)]
  · rw [tsum_eq_single (fun _ : Fin 1 => ((0 : ZMod 7), (0 : ZMod 7)))]
    · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        ZMod.card, pow_one, zero_smul, List.ofFn_succ, List.ofFn_zero, ↓reduceIte, mul_one]
      exact inv_seven_mul_inv_fortyNine
    · intro B hB
      rw [ite_eq_right, mul_zero]
      intro h
      simp only [Prod.mk.injEq, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
      apply hB
      funext i; fin_cases i
      exact Prod.ext (by simpa using h.2.1.symm) (by simpa using h.2.2.symm)
  · intro α hα
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro B
    rw [ite_eq_right, mul_zero]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hα (by simpa using h.1.symm)

/-- Concrete fixed-group non-vacuity refutation of `SubExpMultiDDH` on `primeFields` at `d7` with
`secretCount = pairCount = fun _ => 1`. -/
theorem not_subExpMultiDDH_const :
    ¬ primeFields.SubExpMultiDDH (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) := by
  let tail := Cslib.Encoding.delimit (primeFields.encDesc d7) ++
    encList (primeFields.encMultiDDHBlock d7) [(0, [(0, 0)])]
  refine not_subExp_of_fixed_tail_gap tail (δ := (6 : ℝ≥0) / 343) (by positivity) fun κ => ?_
  set w := Cslib.Encoding.delimit (encUnary κ) ++ tail
  have hw : w = primeFields.encMultiDDHInput ⟨κ, d7, [(0, [(0, 0)])]⟩ := by
    simp [w, tail, primeFields.encMultiDDHInput_apply, encProd_apply]
  rw [← NNReal.coe_le_coe, advantage_decide_eq_of_pointMass w, hw,
    multiDDHReal_d7_zero, multiDDHRandom_d7_zero]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  norm_num

private theorem mddhReal_d7_zero (κ : ℕ) :
    primeFields.mddhRealWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) κ
      (primeFields.encMDDHInput ⟨κ, d7, [0], [[0]]⟩) = (7 : ℝ≥0∞)⁻¹ := by
  unfold mddhRealWordEnsemble mddhHybridWordEnsemble mddhHybridColsLaw mddhRealColLaw
  simp only [PMF.pure_bind, Nat.sub_zero, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod 7))]
  · rw [tsum_eq_single (Fin.elim0 : Fin 0 → List (ZMod 7))]
    · rw [tsum_eq_single (fun _ : Fin 1 => ([0] : List (ZMod 7)))]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          pow_one, zero_smul, List.ofFn_succ, List.ofFn_zero, List.nil_append, ↓reduceIte,
          PMF.iid_apply, Fin.prod_univ_zero, Fin.prod_univ_one, PMF.map_apply, mul_zero, one_mul,
          tsum_fintype, Finset.sum_const, Finset.card_univ]
        rw [nsmul_eq_mul, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          mul_one]
      · intro suff hsuff
        rw [ite_eq_right]
        intro h
        simp only [primeFields.encMDDHInput.injective.eq_iff, MDDHInput.mk.injEq, heq_eq_eq,
          true_and, List.ofFn_succ, List.ofFn_zero, List.nil_append, List.cons.injEq,
          and_true] at h
        exact hsuff (by funext i; fin_cases i; exact h.2.symm)
    · intro pref hpref
      exact absurd (Subsingleton.elim pref Fin.elim0) hpref
  · intro a ha
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro pref
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro suff
    rw [ite_eq_right]
    intro h
    simp only [primeFields.encMDDHInput.injective.eq_iff, MDDHInput.mk.injEq, heq_eq_eq,
      true_and, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
    exact ha (by funext i; fin_cases i; simpa using h.1.symm)

private theorem mddhRandom_d7_zero (κ : ℕ) :
    primeFields.mddhRandomWordEnsemble (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) κ
      (primeFields.encMDDHInput ⟨κ, d7, [0], [[0]]⟩) = (49 : ℝ≥0∞)⁻¹ := by
  unfold mddhRandomWordEnsemble mddhHybridWordEnsemble mddhHybridColsLaw mddhUniformColLaw
  simp only [PMF.pure_bind, Nat.sub_self, PMF.map_bind, PMF.map_comp, Function.comp_def,
    PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod 7))]
  · rw [tsum_eq_single (fun _ : Fin 1 => ([0] : List (ZMod 7)))]
    · rw [tsum_eq_single (Fin.elim0 : Fin 0 → List (ZMod 7))]
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          pow_one, zero_smul, List.ofFn_succ, List.ofFn_zero, List.append_nil, ↓reduceIte,
          PMF.iid_apply, Fin.prod_univ_one, PMF.map_apply]
        rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod 7))]
        · simp only [zero_smul, ↓reduceIte, Nat.cast_ofNat]
          rw [Fin.prod_univ_zero, mul_one]
          exact inv_seven_mul_inv_seven
        · intro u hu
          rw [ite_eq_right]
          intro h
          simp only [List.cons.injEq, and_true] at h
          exact hu (by funext i; fin_cases i; simpa using h.symm)
      · intro suff hsuff
        exact absurd (Subsingleton.elim suff Fin.elim0) hsuff
    · intro pref hpref
      rw [tsum_eq_zero_iff.mpr, mul_zero]
      intro suff
      rw [ite_eq_right]
      intro h
      simp only [primeFields.encMDDHInput.injective.eq_iff, MDDHInput.mk.injEq, heq_eq_eq,
        true_and, List.ofFn_succ, List.ofFn_zero, List.append_nil, List.cons.injEq, and_true] at h
      exact hpref (by funext i; fin_cases i; exact h.2.symm)
  · intro a ha
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro pref
    rw [tsum_eq_zero_iff.mpr, mul_zero]
    intro suff
    rw [ite_eq_right]
    intro h
    simp only [primeFields.encMDDHInput.injective.eq_iff, MDDHInput.mk.injEq, heq_eq_eq,
      true_and, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at h
    exact ha (by funext i; fin_cases i; simpa using h.1.symm)

/-- Concrete fixed-group non-vacuity refutation of `SubExpMDDH` on `primeFields` at `d7` with
`rows = cols = fun _ => 1`. -/
theorem not_subExpMDDH_const :
    ¬ primeFields.SubExpMDDH (fun _ => PMF.pure d7) (fun _ => 1) (fun _ => 1) := by
  let tail := Cslib.Encoding.delimit (primeFields.encDesc d7) ++
    (Cslib.Encoding.delimit (encList (primeFields.encodeEmbedding d7) [0]) ++
      encList (encList (primeFields.encodeEmbedding d7)) [[0]])
  refine not_subExp_of_fixed_tail_gap tail (δ := (6 : ℝ≥0) / 49) (by positivity) fun κ => ?_
  set w := Cslib.Encoding.delimit (encUnary κ) ++ tail
  have hw : w = primeFields.encMDDHInput ⟨κ, d7, [0], [[0]]⟩ := by
    simp [w, tail, primeFields.encMDDHInput_apply, encProd_apply]
  rw [← NNReal.coe_le_coe, advantage_decide_eq_of_pointMass w, hw,
    mddhReal_d7_zero, mddhRandom_d7_zero]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  norm_num

/-! ### Concrete `BoundedDLog` / `boundedDLogGT` boundary witnesses -/

/-- `B = 0` recovers `some 0` on the identity element `0 ∈ ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 0
      (biDecodablePrimePairing.GT.encode d7 0) = some 0 := by
  rw [PairingGroupFamily.boundedDLogGT_zero]
  simp

/-- `B = 0` rejects any non-identity element (`1 ∈ ZMod 7`) with `none`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 0
      (biDecodablePrimePairing.GT.encode d7 1) = none := by
  rw [PairingGroupFamily.boundedDLogGT_zero]
  decide

/-- Negative exponent `-2` recovered by `boundedDLogGT` over `[-3, 3]` in `ZMod 7` (`2 * 3 < 7`). -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 3
      (biDecodablePrimePairing.GT.encode d7 (((-2 : ℤ) : ZMod 7) • (1 : ZMod 7))) = some (-2) :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_encode_smul
    (d := d7) (B := 3) (by decide) (z := -2) (by norm_num)

/-- Boundary negative exponent `-3` recovered by `boundedDLogGT` over `[-3, 3]` in `ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 3
      (biDecodablePrimePairing.GT.encode d7 (((-3 : ℤ) : ZMod 7) • (1 : ZMod 7))) = some (-3) :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_encode_smul
    (d := d7) (B := 3) (by decide) (z := -3) (by norm_num)

/-- Pairing-product recovery for a negative product `2 * (-1) = -2` in `ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 3
      (biDecodablePrimePairing.pairEncoded
        (d7, biDecodablePrimePairing.G₀.encode d7 ((2 : ZMod 7) • 1),
          biDecodablePrimePairing.G₁.encode d7 (((-1 : ℤ) : ZMod 7) • 1))) = some (-2) :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_pairEncoded_smul
    (d := d7) (B := 3) (by decide) (z := -2) (by norm_num) (by decide)

/-- Pairing-product recovery for a positive boundary product `1 * 3 = 3` in `ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 3
      (biDecodablePrimePairing.pairEncoded
        (d7, biDecodablePrimePairing.G₀.encode d7 ((1 : ZMod 7) • 1),
          biDecodablePrimePairing.G₁.encode d7 ((3 : ZMod 7) • 1))) = some 3 :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_pairEncoded_smul
    (d := d7) (B := 3) (by decide) (z := 3) (by norm_num) (by decide)

/-- Out-of-range positive exponent `3` returns `none` when `B = 1` in `ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 1
      (biDecodablePrimePairing.GT.encode d7 (((3 : ℤ) : ZMod 7) • (1 : ZMod 7))) = none :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_eq_none_of_gt
    (d := d7) (B := 1) (z := 3) (by norm_num) (by decide)

/-- Out-of-range negative exponent `-3` returns `none` when `B = 1` in `ZMod 7`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 1
      (biDecodablePrimePairing.GT.encode d7 (((-3 : ℤ) : ZMod 7) • (1 : ZMod 7))) = none :=
  biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_eq_none_of_gt
    (d := d7) (B := 1) (z := -3) (by norm_num) (by decide)

/-- Non-canonical / malformed bit string `[false]` returns `none` from `boundedDLogGT`. -/
example :
    biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT d7 3 [false] = none := by
  refine biDecodablePrimePairing.toPairingGroupFamily.boundedDLogGT_eq_none_of_not_mem_range ?_
  rintro ⟨x, hx⟩
  have hdec := congrArg (primeDecode d7) hx
  rw [primeDecode_encode] at hdec
  have hnone : primeDecode d7 [false] = none := by decide
  rw [hnone] at hdec
  cases hdec

/-! ### Client ergonomics across `module` boundaries -/

example (S : PrimePairingSetup) (h : SubExpSXDH S) :
    S.P.G₀.DDH S.setupLaw ∧ S.P.G₁.toFamily.DDH S.setupLaw :=
  ⟨h.ddh_left, h.ddh_right⟩

example (S : PrimePairingSetup) (h : SubExpSXDH S) {rows cols : ℕ → ℕ}
    (hrows : PolynomiallyBounded rows)
    (hcols : PolynomiallyBounded cols) :
    S.P.G₀.SubExpMDDH S.setupLaw rows cols ∧
      S.P.G₁.toFamily.SubExpMDDH S.setupLaw rows cols :=
  ⟨h.subExpMDDH_left hrows hcols, h.subExpMDDH_right hrows hcols⟩

example (S : PrimePairingSetup) (κ : ℕ) :
    Fact (Nat.Prime (S.primeOrder κ)) ∧ ComputableInPolyTime S.primeOrder encUnary encNat :=
  ⟨inferInstance, S.primeOrder_poly⟩

example (S : PrimePairingSetup) (h : SubExpSXDH S) :
    S.P.G₀.SubExpMDDH S.setupLaw S.descLenBound S.descLenBound :=
  h.subExpMDDH_left S.polynomiallyBounded_descLenBound S.polynomiallyBounded_descLenBound

end CslibFrontierTests.Crypto.SubExpSXDH
