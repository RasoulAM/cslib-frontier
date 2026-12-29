/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CollectiveEvalKeys
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.CollectiveRKG
import CslibFrontier.Crypto.Computational.RLWE.PublicKey.ThresholdFHE
import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Witnesses for RLWE Galois Automorphisms, Key-Switching, and Search-to-Decision

External-module computable checks and multi-premise non-vacuity witnesses for
`CslibFrontier.Crypto.Computational.RLWE.Automorphism`,
`CslibFrontier.Crypto.Computational.RLWE.KeySwitch`,
`CslibFrontier.Crypto.Computational.RLWE.CRT`, and
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision`:

1. **Direct computable evaluations** (proved by `decide` without theorem rewriting):
   factored Galois trace at the sharp `m = 1` (`d = 2`) boundary, `galoisAutomorph`, half-trace,
   full Galois trace, and base-`2^2` `polyDecomp` at `d = 4, q = 17`.
2. **Automorphism key-switching witness at `d = 4, q = 17, b = 2, ℓ = 3`**: exercises
   `phase_automorphKeySwitch_noise_le` with manifestly nonzero key-switching noise bounded by
   `3 * 4 * 3 * 1 = 36`.
3. **BGV-style `t`-scaled KSK witness at `d = 4, q = 17, t = 2, b = 1, ℓ = 5`**: exercises
   `phase_keySwitch` and `abs_dotProduct_le` with nonzero `2`-scaled KSK noise bounded by
   `5 * 4 * 1 * 1 = 20`.
4. **Negacyclic CRT, Galois orbit, and `rlwe_searchToDecision_concrete` witness (`d = 4, q = 17,
   ζ = 2`) + negative boundaries**: verifies CRT root evaluation, concrete `slotPerm` `decide`
   checks, Galois invariance of ternary noise `{-1, 0, 1}`, non-vacuous `< 1` failure bound of
   `rlweS2DSolver` at `N = 10 ^ 16`, asymmetric noise breaking `IsGaloisInvariant`, and `q = 2`
   failing prime splitting.
5. **Collective `AutKey` and `RKG` protocol witnesses**: joint non-degenerate growing-family
   instantiation (`d κ = 2 ^ Nat.size (κ + 1) ≥ 2`, `q κ = 288 * (d κ) ^ 3 + 1`, `η = 3`,
   `m κ = κ + 1`, `ℓ = 1`, `b = 1`, `k = 3`) for `isPPTOn_passiveCollectiveKeyGenWith{Aut,RKG}` and
   both conditional `INDCPAOf` composition steps (`hkey_ind` and `henc` remain open hypotheses),
   plus concrete `d = 2, q = 17, η = 1, m = 1, ℓ = 1, b = 1, k = 3` nonzero-mask, nonzero-secret
   support witnesses for `passiveCollectiveKeyGenWithAut`, `passiveCollectiveKeyGenWithRKG`, and
   `idealRKGView` (matching the real RKG view inside `idealRKGView`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto.RLWE Cslib.Negacyclic
open scoped Matrix

/-- Direct computable evaluation at the sharp `m = 1` (`d = 2`) boundary: the factored Galois trace
of `![3, 7]` over `ZMod 17` computes to `![6, 0]`. -/
example :
    (∑ s : Fin 2, ∑ e : Fin (2 ^ 1 / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ 1 - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow 1 e.val s.val)
          (Negacyclic.ofCoeffs ![3, 7] : Negacyclic (ZMod 17) (2 ^ 1))) =
      Negacyclic.ofCoeffs ![6, 0] := by
  decide

/-- Direct computable evaluations at `d = 4`, `q = 17`: `galoisAutomorph 5`, half-trace at `r = 0`,
full Galois trace, and base-4 `polyDecomp` on concrete polynomials. -/
example :
    let msg : Negacyclic (ZMod 17) (2 ^ 2) := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let a : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    galoisAutomorph 5 ⟨2, rfl⟩ msg = Negacyclic.ofCoeffs ![2, -5, 1, -3] ∧
      msg + galoisAutomorph (2 ^ 2 / 2 ^ 0 + 1) (odd_two_pow_div_add_one (by decide)) msg =
        Negacyclic.ofCoeffs ![4, 0, 2, 0] ∧
      (∑ j : Fin (2 ^ 2), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ msg) =
        Negacyclic.ofCoeffs ![8, 0, 0, 0] ∧
      polyDecomp 2 3 a =
        ![Negacyclic.ofCoeffs ![3, 2, 1, 3],
          Negacyclic.ofCoeffs ![0, 3, 1, 2],
          Negacyclic.ofCoeffs ![0, 0, 0, 0]] := by
  decide

/-- Concrete multi-premise non-vacuity witness for `phase_automorphKeySwitch_noise_le` at
`d = 4 = 2^2`, odd NTT prime `q = 17`, base `2^2 = 4`, length `ℓ = 3` (`17 ≤ 64`): verifies exact
phase preservation with nonzero key-switching noise bounded by `3 * 4 * 3 * 1 = 36`. -/
example :
    let d : ℕ := 2 ^ 2
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![3, 14, 5, 11]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![2, 5, 1, 3]
    let ct : Ciphertext d 17 := ⟨a, a * s + msg⟩
    let e_int : Fin 3 → Negacyclic ℤ d :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 0],
        Negacyclic.ofCoeffs ![0, -1, 0, 1],
        Negacyclic.ofCoeffs ![1, -1, 1, 0]]
    let kskA : Fin 3 → Negacyclic (ZMod 17) d :=
      ![Negacyclic.ofCoeffs ![2, 3, 5, 7],
        Negacyclic.ofCoeffs ![11, 1, 4, 6],
        Negacyclic.ofCoeffs ![8, 9, 2, 13]]
    let ksk : KeySwitchKey d 17 3 :=
      ⟨fun j => ⟨kskA j, kskA j * s + (2 ^ (j.val * 2) : ZMod 17) •
        galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j)⟩⟩
    let e_ks := polyDecomp 2 3 (galoisAutomorph 5 ⟨2, rfl⟩ ct.mask) ⬝ᵥ e_int
    (automorphKeySwitch 2 3 5 ⟨2, rfl⟩ ksk ct).phase s =
        galoisAutomorph 5 ⟨2, rfl⟩ msg - castPoly e_ks ∧
      (∀ i : Fin d, |e_ks.coeffs i| ≤ 36) ∧
      e_ks ≠ 0 := by
  intro d s a msg ct e_int kskA ksk e_ks
  have hksk : ∀ j : Fin 3,
      (ksk.entries j).phase s =
        (2 ^ (j.val * 2) : ZMod 17) • galoisAutomorph 5 ⟨2, rfl⟩ s + castPoly (e_int j) := by
    intro j
    simp only [Ciphertext.phase, ksk]
    ring
  have he : ∀ (j : Fin 3) (i : Fin d), |(e_int j).coeffs i| ≤ (1 : ℕ) := by
    intro j i
    fin_cases j <;> fin_cases i <;> decide
  have hres := phase_automorphKeySwitch_noise_le (d := d) (q := 17) 2 3 1 (by decide)
    5 ⟨2, rfl⟩ s ksk e_int hksk he ct
  have hphase : ct.phase s = msg := by
    simp only [Ciphertext.phase, ct]
    ring
  refine ⟨?_, ?_, by decide⟩
  · simpa only [hphase] using hres.1
  · intro i
    simpa [d, e_ks] using hres.2 i

/-- BGV-style `t`-scaled KSK witness at `d = 4`, `q = 17`, `t = 2`, binary gadget `b = 1`, `ℓ = 5`
(`17 ≤ 32`): switching from `s_in = s * s` back to `s` with `2`-scaled KSK errors preserves the
phase up to `2 • castPoly e_ks` with nonzero `e_ks` and `‖e_ks‖_∞ ≤ 5 * 4 * 1 * 1 = 20`. -/
example :
    let d : ℕ := 4
    let s : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 1, 0, -1]
    let s_in : Negacyclic (ZMod 17) d := s * s
    let a : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![5, 2, 13, 4]
    let msg : Negacyclic (ZMod 17) d := Negacyclic.ofCoeffs ![1, 0, 1, 1]
    let ct : Ciphertext d 17 := ⟨a, a * s_in + msg⟩
    let e_int : Fin 5 → Negacyclic ℤ d := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let ksk : KeySwitchKey d 17 5 :=
      ⟨fun j => ⟨a, a * s + (2 ^ (j.val * 1) : ZMod 17) • s_in +
        (2 : ZMod 17) • castPoly (e_int j)⟩⟩
    let e_ks := polyDecomp 1 5 ct.mask ⬝ᵥ e_int
    (keySwitch 1 5 ksk ct).phase s = msg - (2 : ZMod 17) • castPoly e_ks ∧
      (∀ i : Fin d, |e_ks.coeffs i| ≤ 20) ∧
      e_ks ≠ 0 := by
  intro d s s_in a msg ct e_int ksk e_ks
  have hksk : ∀ j : Fin 5, (ksk.entries j).phase s =
      (2 ^ (j.val * 1) : ZMod 17) • s_in + (2 : ZMod 17) • castPoly (e_int j) := by
    intro j
    simp only [Ciphertext.phase, ksk]
    ring
  have hphase : ct.phase s_in = msg := by
    simp only [Ciphertext.phase, ct]
    ring
  have hks := phase_keySwitch (d := d) (q := 17) 1 5 (by decide) s s_in ksk
    (fun j => (2 : ZMod 17) • castPoly (e_int j)) hksk ct
  refine ⟨?_, ?_, by decide⟩
  · rw [hks, hphase]
    congr 1
    simp only [e_ks, dotProduct, map_sum, map_mul, Finset.smul_sum, mul_smul_comm]
  · intro i
    have he : ∀ (j : Fin 5) (r : Fin d), |(e_int j).coeffs r| ≤ (1 : ℕ) := fun _ r => by
      fin_cases r <;> decide
    simpa [d, e_ks] using abs_dotProduct_le (abs_polyDecomp_le 1 5 ct.mask) he i

section SearchToDecision

open Cslib.Crypto Cslib.Probability
open scoped NNReal

private def witnessTernarySet : Finset (ZMod 17) := {-1, 0, 1}

private noncomputable def witnessTernaryPMF : PMF (ZMod 17) :=
  PMF.uniformOfFinset witnessTernarySet (by decide)

private theorem witnessTernaryPMF_symm (x : ZMod 17) :
    witnessTernaryPMF (-x) = witnessTernaryPMF x := by
  have hmem : (-x ∈ witnessTernarySet) ↔ (x ∈ witnessTernarySet) := by
    simp only [witnessTernarySet, Finset.mem_insert, Finset.mem_singleton,
      neg_eq_iff_eq_neg, neg_neg, neg_zero]
    tauto
  rw [witnessTernaryPMF, PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ witnessTernarySet <;> simp [hmem, hx]

private def witnessDistPred (ct : Ciphertext (2 ^ 2) 17) : Bool :=
  decide (ct.mask = 0 ∧ ct.body.coeffs 0 ∈ witnessTernarySet)

private def witnessDist (B : Fin 1 → Ciphertext (2 ^ 2) 17) : ProbComp Bool :=
  pure (witnessDistPred (B 0))

private theorem witnessDist_real_prob :
    (((rlweRealBatchLaw 1 (iidPolyLaw 2 witnessTernaryPMF)).bind
        fun B => ProbComp.eval (witnessDist B)) true).toReal = 1 / (17 : ℝ) ^ 4 := by
  have h1 : (rlweRealBatchLaw 1 (iidPolyLaw 2 witnessTernaryPMF)).bind
        (fun B => ProbComp.eval (witnessDist B)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).bind fun s =>
        (rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s).map witnessDistPred := by
    simp only [rlweRealBatchLaw, witnessDist, ProbComp.eval_pure, PMF.bind_bind]
    refine congrArg _ (funext fun s => ?_)
    have heval := PMF.pi_map_eval (fun _ : Fin 1 =>
      rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s) 0
    conv_rhs => rw [← heval]
    rw [rlweBatchLaw, PMF.map_comp]
    rfl
  have hsample (s : Negacyclic (ZMod 17) (2 ^ 2)) :
      (rlweSampleLaw (iidPolyLaw 2 witnessTernaryPMF) s).map witnessDistPred =
        (PMF.uniformOfFintype (Negacyclic (ZMod 17) (2 ^ 2))).map fun a => decide (a = 0) := by
    simp only [rlweSampleLaw, pmf_norm, PMF.map]
    refine congrArg _ (funext fun a => ?_)
    have hsupp : ∀ e ∈ (iidPolyLaw 2 witnessTernaryPMF).support,
        PMF.pure (witnessDistPred ⟨a, a * s + e⟩) = PMF.pure (decide (a = 0)) := by
      intro e he
      rw [iidPolyLaw] at he
      supp_cases he with ⟨v, hv, rfl⟩
      have hv0 : v 0 ∈ witnessTernarySet := by
        simpa only [witnessTernaryPMF, PMF.mem_support_uniformOfFinset_iff] using
          (PMF.mem_support_pi_iff _ v).mp hv 0
      congr 1
      by_cases ha : a = 0
      · subst ha
        simp [witnessDistPred, hv0]
      · simp [witnessDistPred, ha]
    rw [PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]
  rw [h1]
  simp_rw [hsample]
  rw [PMF.bind_const, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have heq : (fun a : Negacyclic (ZMod 17) (2 ^ 2) => decide (a = 0)) ⁻¹' {true} =
      {(0 : Negacyclic (ZMod 17) (2 ^ 2))} := by
    ext a
    simp
  rw [heq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  norm_num

private theorem witnessDist_unif_prob :
    (((rlweUniformBatchLaw (d := 2 ^ 2) (q := 17) 1).bind
        fun B => ProbComp.eval (witnessDist B)) true).toReal = 3 / (17 : ℝ) ^ 5 := by
  let R := Negacyclic (ZMod 17) (2 ^ 2)
  let T := witnessTernarySet
  have h1 : (rlweUniformBatchLaw (d := 2 ^ 2) (q := 17) 1).bind
        (fun B => ProbComp.eval (witnessDist B)) =
      (uniformCiphertext (2 ^ 2) 17).map witnessDistPred := by
    have heval := PMF.pi_map_eval (fun _ : Fin 1 => uniformCiphertext (2 ^ 2) 17) 0
    conv_rhs => rw [← heval]
    rw [rlweUniformBatchLaw, PMF.map_comp]
    simp only [witnessDist, ProbComp.eval_pure, PMF.map]
    rfl
  have hce : (PMF.uniformOfFintype R).map (fun b => b.coeffs 0) =
      PMF.uniformOfFintype (ZMod 17) := by
    calc (PMF.uniformOfFintype R).map (fun b => b.coeffs 0)
        = ((PMF.uniformOfFintype R).map Negacyclic.coeffsEquiv).map (fun v => v 0) := by
            rw [PMF.map_comp]
            rfl
      _ = (PMF.pi fun _ : Fin (2 ^ 2) => PMF.uniformOfFintype (ZMod 17)).map (fun v => v 0) := by
          rw [PMF.uniformOfFintype_map_equiv, PMF.pi_uniformOfFintype]
      _ = PMF.uniformOfFintype (ZMod 17) := PMF.pi_map_eval _ 0
  have hprod : ((uniformCiphertext (2 ^ 2) 17).map witnessDistPred) true =
      ((PMF.uniformOfFintype R) 0) *
        ((PMF.uniformOfFintype (ZMod 17)).map (fun x => decide (x ∈ T))) true := by
    rw [uniformCiphertext, PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind,
      PMF.bind_apply, tsum_eq_single (0 : R)]
    · rw [PMF.map_comp, ← hce, PMF.map_comp]
      rfl
    · intro a ha
      have hzero :
          ((PMF.uniformOfFintype R).map (fun b => (⟨a, b⟩ : Ciphertext (2 ^ 2) 17))).map
              witnessDistPred true = 0 := by
        rw [PMF.map_comp, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨b, _, hb⟩
        simp [witnessDistPred, ha] at hb
      rw [PMF.map_comp] at hzero ⊢
      exact mul_eq_zero_of_right ((PMF.uniformOfFintype R) a) hzero
  rw [h1, hprod, ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
    Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, ZMod.card]
  have heq : (Finset.univ.filter fun x : ZMod 17 =>
      x ∈ (fun x => decide (x ∈ T)) ⁻¹' {true}) = T := by
    ext x
    simp
  have hcard : T.card = 3 := by decide
  rw [heq, hcard]
  norm_num

private theorem witnessDist_advantage_ge :
    (1 / 120000 : ℝ) ≤
      (rlweDecisionAdvantage 1 (iidPolyLaw 2 witnessTernaryPMF) witnessDist : ℝ) := by
  rw [rlweDecisionAdvantage, Cslib.Crypto.Game.coe_advantage,
    Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.coe_succProbability,
    witnessDist_real_prob, witnessDist_unif_prob]
  norm_num

private theorem witness_two_pow_eq_neg_one : (2 : ZMod 17) ^ (2 ^ 2) = -1 := by decide

/-- Concrete non-vacuity witness at `d = 4` (`m = 2`), prime splitting modulus `q = 17`, and
primitive `8`-th root `ζ = 2` (CRT roots `![2, 8, 15, 9]`), exercising `rlweS2DSolver` at
`N = 10 ^ 16` with failure bound strictly below `1`. -/
example :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) witness_two_pow_eq_neg_one
    ((2 * 4 ∣ 17 - 1) ∧ (2 : ZMod 17) ^ (2 ^ 2) = -1 ∧
      (fun j : Fin 4 => (2 : ZMod 17) ^ (2 * j.val + 1)) = ![2, 8, 15, 9]) ∧
    (slotPerm 4 1 0 = 0 ∧ slotPerm 4 3 0 = 1 ∧
      slotPerm 4 5 0 = 2 ∧ slotPerm 4 7 0 = 3) ∧
    IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) ∧
    (∃ (i₀ : Fin (2 ^ 2)) (flip : Bool),
      2 * (2 ^ 2 : ℝ) * 17 *
          Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2) < 1 ∧
      ∀ s : Negacyclic (ZMod 17) (2 ^ 2),
        (((rlweBatchLaw (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1)
            (iidPolyLaw 2 witnessTernaryPMF) s).bind fun P =>
            ProbComp.eval (rlweS2DSolver (N := 10 ^ 16) (2 : ZMod 17) hprim
              (orientDistinguisher flip witnessDist) i₀ P)).toOuterMeasure
          {s' | s' ≠ s}).toReal ≤
          2 * (2 ^ 2 : ℝ) * 17 *
            Real.exp (-((10 ^ 16 : ℕ) : ℝ) *
              ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2)) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
    negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) witness_two_pow_eq_neg_one
  have hχ : IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) :=
    isGaloisInvariant_of_iid_symm witnessTernaryPMF witnessTernaryPMF_symm
  refine ⟨⟨by decide, witness_two_pow_eq_neg_one, ?_⟩,
    ⟨by decide, by decide, by decide, by decide⟩, hχ, ?_⟩
  · funext j
    fin_cases j <;> decide
  · obtain ⟨i₀, flip, hsolver⟩ := rlwe_searchToDecision_concrete (2 : ZMod 17) hprim
      (iidPolyLaw 2 witnessTernaryPMF) hχ witnessDist (ε := 1 / 120000) (by norm_num)
      witnessDist_advantage_ge
    refine ⟨i₀, flip, ?_, hsolver (10 ^ 16)⟩
    have hexp_arg :
        -(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2 ≤ -(5000 : ℝ) := by
      norm_num
    have hexp : Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2) ≤
        1 / 5001 := by
      calc Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2)
          ≤ Real.exp (-(5000 : ℝ)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp 5000)⁻¹ := Real.exp_neg 5000
        _ ≤ (5001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (5000 : ℝ)])
        _ = 1 / 5001 := (one_div _).symm
    nlinarith

/-- Negative boundary: asymmetric point-mass noise supported on `X` is NOT Galois-invariant, since
`τ_3(X) = X^3 ≠ X`. -/
example :
    ¬ IsGaloisInvariant (PMF.pure (negacyclicX (R := ZMod 17) (d := 2 ^ 2))) := by
  intro hinv
  have hmap := hinv 3 ⟨1, rfl⟩
  simp only [pmf_norm] at hmap
  have heq : galoisAutomorph (R := ZMod 17) (d := 2 ^ 2) 3 ⟨1, rfl⟩ negacyclicX = negacyclicX := by
    have hv := congrFun (congrArg DFunLike.coe hmap) negacyclicX
    simpa [PMF.pure_apply, eq_comm] using hv
  have hne : galoisAutomorph (R := ZMod 17) (d := 2 ^ 2) 3 ⟨1, rfl⟩ negacyclicX ≠ negacyclicX := by
    decide
  exact hne heq

/-- Negative boundary: `q = 2` fails the prime splitting condition `2 * 2^1 ∣ q - 1` and admits no
primitive `4`-th root of unity in `ZMod 2`. -/
example :
    ¬ (2 * 2 ^ 1 ∣ 2 - 1) ∧ ¬ ∃ ζ : ZMod 2, IsPrimitiveRoot ζ (2 * 2 ^ 1) := by
  refine ⟨by decide, fun ⟨ζ, hζ⟩ => ?_⟩
  have hpow := hζ.pow_eq_one
  have hne := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num : 2 < 2 * 2 ^ 1)
  have hbad : ∀ x : ZMod 2, x ^ (2 * 2 ^ 1) = 1 → x ^ 2 = 1 := by decide
  exact hne (hbad ζ hpow)

/-- Direct computable checks for native RLWE residue encodings, root/exponent search, and
block indexing at `d = 4, q = 17`. -/
example :
    let B : Fin 1 → Ciphertext 4 17 :=
      fun _ => ⟨Negacyclic.ofCoeffs ![1, 2, 3, 4], Negacyclic.ofCoeffs ![5, 6, 7, 8]⟩
    decodeRLWEBatchResidues 1 4 (encodeRLWEBatch B) =
      ([[1, 2, 3, 4]], [[5, 6, 7, 8]]) ∧
    findNegacyclicRoot 4 17 = 2 ∧
    findGaloisK 4 0 1 = 3 ∧
    (rlweBlockEquiv 4 17 2 1 (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)).val =
      45 := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rw [decodeRLWEBatchResidues_encodeRLWEBatch]
    decide
  · rw [rlweBlockEquiv_val]
    decide

/-- Non-vacuous concrete witness for `rlwe_searchToDecision_word_concrete` at `d = 4` (`m = 2`),
`q = 17`, `n_samp = 1`, `N = 10 ^ 16`, `width = 128`: the advice-free word-level solver achieves a
strictly positive (`≥ 1 / 16`) search success probability against `witnessDist`. -/
example :
    let adv : List Bool → ProbComp Bool := fun w =>
      let p := decodeRLWEBatchResidues 1 (2 ^ 2) w
      pure (decide (p.1.headD [] = [0, 0, 0, 0] ∧
        ((p.2.headD []).headD 0 : ZMod 17) ∈ witnessTernarySet))
    (1 / 16 : ℝ) ≤
      (Game.succProbability
        (rlweSearchGame (2 ^ 2) (rlweS2DSamples (2 ^ 2) 17 (10 ^ 16) 1) 17
          (iidPolyLaw 2 witnessTernaryPMF)
          (reduceRLWESearchToDecisionWord (2 ^ 2) 17 1 (10 ^ 16) 128 adv)) : ℝ) := by
  intro adv
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hχ : IsGaloisInvariant (iidPolyLaw 2 witnessTernaryPMF) :=
    isGaloisInvariant_of_iid_symm witnessTernaryPMF witnessTernaryPMF_symm
  have hD : ∀ B : Fin 1 → Ciphertext (2 ^ 2) 17,
      (witnessDist B).eval = (adv (encodeRLWEBatch B)).eval := by
    intro B
    have hdec := decodeRLWEBatchResidues_encodeRLWEBatch B
    have hmask : (polyResidues (B 0).mask.coeffs = [0, 0, 0, 0]) ↔ (B 0).mask = 0 := by
      constructor
      · intro h
        ext i
        have hi := congrArg (fun l => l.getD i.val 0) h
        have hv : ((B 0).mask.coeffs i).val = 0 := by
          fin_cases i <;> simpa [polyResidues] using hi
        exact ZMod.val_injective 17 (by simpa using hv)
      · intro h
        simp [h, polyResidues]
    have hbody : (((polyResidues (B 0).body.coeffs).headD 0 : ℕ) : ZMod 17) =
        (B 0).body.coeffs 0 := by
      simp [polyResidues]
    simp only [adv, hdec, witnessDist, witnessDistPred, ProbComp.eval_pure]
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.headD_cons]
    simp only [hmask, hbody]
  have hconc := rlwe_searchToDecision_word_concrete (m := 2) (q := 17) (n_samp := 1)
    (by decide) (iidPolyLaw 2 witnessTernaryPMF) hχ witnessDist adv hD
    (ε := 1 / 120000) (by norm_num) witnessDist_advantage_ge (10 ^ 16) 128
  have hexp : Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2) ≤
      1 / 5001 := by
    calc Real.exp (-(10 ^ 16 : ℝ) * ((1 / 120000 : ℝ) / (2 ^ 2 : ℝ)) ^ 2 / 2)
        ≤ Real.exp (-(5000 : ℝ)) := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 5000)⁻¹ := Real.exp_neg 5000
      _ ≤ (5001 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (5000 : ℝ)])
      _ = 1 / 5001 := (one_div _).symm
  have htw : (1 : ℝ) / 2 ^ 128 ≤ 1 / 10 ^ 30 := by
    norm_num
  nlinarith

/-- Nonvacuity witness for `SearchRLWE`: at constant `(d = 1, n_samp = 1, q = 2)` with zero noise
`PMF.pure 0`, a constant zero-secret PPT word solver succeeds with probability at least `1 / 2` in
`rlweSearchGame`, refuting `SearchRLWE`. -/
private theorem not_searchRLWE_const :
    ¬ SearchRLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hsearch
  let target : List Bool := PrimeLWE.encZModVec 1 2 (0 : Fin 1 → ZMod 2)
  let adv : ℕ → List Bool → ProbComp (List Bool) := fun _ _ => pure target
  have hadvDet : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ × List Bool => target)
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.const target
  have hnegl := hsearch adv hadvDet.isPPTOn.isPPT
  have hle : ∀ κ : ℕ, (2⁻¹ : ℝ≥0) ≤
      Game.succProbability (rlweSearchGame 1 1 2 (PMF.pure 0) (adv κ)) := by
    intro κ
    have hcard : Fintype.card (Negacyclic (ZMod 2) 1) = 2 := by
      rw [Fintype.card_congr (Negacyclic.coeffsEquiv (R := ZMod 2) (n := 1))]
      simp
    have hzero : (rlweBatchLaw (d := 1) (q := 2) 1 (PMF.pure 0) 0).bind (fun P =>
        (ProbComp.eval (adv κ (encodeRLWEBatch P))).bind fun guessWord =>
          PMF.pure (decide (guessWord = PrimeLWE.encZModVec 1 2
            (0 : Negacyclic (ZMod 2) 1).coeffs))) true = 1 := by
      simp [adv, target]
    have hmem : (2⁻¹ : ENNReal) ≤ rlweSearchGame 1 1 2 (PMF.pure 0) (adv κ) true := by
      rw [rlweSearchGame]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      rw [PMF.bind_apply]
      refine le_trans ?_ (le_tsum _ (0 : Negacyclic (ZMod 2) 1))
      rw [hzero, mul_one, PMF.uniformOfFintype_apply, hcard]
      norm_num
    rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at hmem
    exact ENNReal.coe_le_coe.mp (by simpa [Game.succProbability] using hmem)
  exact Cslib.Crypto.not_negligible_of_eventually_ge (by positivity : (2⁻¹ : ℝ≥0) ≠ 0)
    (Filter.Eventually.of_forall hle) hnegl

end SearchToDecision

section CollectiveEvalKeyWitnesses

open Cslib.Crypto Cslib.Crypto.RLWE.PublicKey Cslib.Probability Turing.MultiTapeTM

private def detFamily : Family :=
  { d := fun _ => 2
    q := fun _ => 17
    η := fun _ => 1
    sampleS := fun _ => pure [1, 0]
    sampleEPk := fun _ => pure [0, 0]
    sampleU := fun _ => pure [1, 0]
    sampleE0 := fun _ => pure [0, 0]
    sampleE1 := fun _ => pure [0, 0] }

private def detRoundCoins : RKGRoundCoins := ⟨[[1, 0]], [[0, 0]], [[0, 0]]⟩
private def detCoins : RKGCoins := ⟨detRoundCoins, detRoundCoins⟩

private theorem mem_support_sampleMod17 (v : ℕ) (hv : v < 17) :
    v ∈ (ProbComp.eval (ProbComp.sampleModNat (2 + Nat.size 17) 17)).support := by
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff]
  exact ⟨⟨v, lt_trans hv (by decide)⟩, by simp, Nat.mod_eq_of_lt hv⟩

private theorem mem_support_pairMod17 (x y : ℕ) (hx : x < 17) (hy : y < 17) :
    [x, y] ∈ (ProbComp.eval (OracleComp.replicate 2
      (ProbComp.sampleModNat (2 + Nat.size 17) 17))).support := by
  simp only [ProbComp.mem_support_replicate_iff, List.length_cons, List.length_nil,
    Nat.reduceAdd, true_and, List.forall_mem_cons]
  exact ⟨mem_support_sampleMod17 x hx, mem_support_sampleMod17 y hy, fun _ h => nomatch h⟩

private theorem decode_det_pair (a b : ℕ) :
    decodePolyResidues 2 17 [a, b] = ofCoeffs ![(a : ZMod 17), (b : ZMod 17)] := by
  ext i
  fin_cases i <;> simp [decodePolyResidues]

private theorem mem_support_replicate_one {α : Type} (p : ProbComp α) (x : α)
    (hx : x ∈ (ProbComp.eval p).support) :
    [x] ∈ (ProbComp.eval (OracleComp.replicate 1 p)).support := by
  rw [ProbComp.mem_support_replicate_iff]
  exact ⟨rfl, fun v hv => by rwa [List.mem_singleton.mp hv]⟩

private theorem mem_support_uniform {α : Type} [Fintype α] [Nonempty α] (x : α) :
    x ∈ (PMF.uniformOfFintype α).support := by
  rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  exact ne_of_gt (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))

private theorem mem_support_uniformKSK (k : KeySwitchKey 2 17 1) :
    k ∈ (uniformKSK 2 17 1).support := by
  unfold uniformKSK
  rw [PMF.mem_support_map_iff]
  exact ⟨fun j => ((k.entries j).mask, (k.entries j).body), mem_support_uniform _, rfl⟩

private theorem mem_support_uniformPK (ct : Ciphertext 2 17) :
    encodeCiphertext ct ∈
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) detFamily.d detFamily.q 0).support := by
  rw [uniformEnsemble_one, PMF.mem_support_map_iff]
  exact ⟨(ct.mask, ct.body), mem_support_uniform _, rfl⟩

private theorem mem_support_detCoins :
    detCoins ∈ (ProbComp.eval (do
      let u ← OracleComp.replicate 1 (pure [1, 0] : ProbComp (List ℕ))
      let e₀ ← OracleComp.replicate 1 (pure [0, 0] : ProbComp (List ℕ))
      let e₁ ← OracleComp.replicate 1 (pure [0, 0] : ProbComp (List ℕ))
      let r ← OracleComp.replicate 1 (pure [1, 0] : ProbComp (List ℕ))
      let e₂ ← OracleComp.replicate 1 (pure [0, 0] : ProbComp (List ℕ))
      let e₃ ← OracleComp.replicate 1 (pure [0, 0] : ProbComp (List ℕ))
      return (⟨⟨u, e₀, e₁⟩, ⟨r, e₂, e₃⟩⟩ : RKGCoins))).support := by
  have h1 := mem_support_replicate_one (pure [1, 0] : ProbComp (List ℕ)) [1, 0]
    (by simp [pmf_norm])
  have h0 := mem_support_replicate_one (pure [0, 0] : ProbComp (List ℕ)) [0, 0]
    (by simp [pmf_norm])
  simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨[[1, 0]], h1, [[0, 0]], h0, [[0, 0]], h0, [[1, 0]], h1, [[0, 0]], h0, [[0, 0]], h0, rfl⟩

private def detS1 : Negacyclic ℤ 2 := ofCoeffs ![1, 0]

private theorem decode_det_s1 : decodePolyResidues 2 17 [1, 0] = castPoly detS1 := by
  rw [decode_det_pair 1 0]
  ext i
  fin_cases i <;> decide

private theorem decode_det_zero :
    decodePolyResidues 2 17 [0, 0] = (0 : Negacyclic (ZMod 17) 2) := by
  rw [decode_det_pair 0 0]
  ext i
  fin_cases i <;> decide

-- Joint non-degenerate growing-family witness for both `AutKey` and `RKG` protocols (`hkey_ind`
-- and `henc` remain assumed open hypotheses, not discharged here).
example :
    let F : Family :=
      { d := fun κ => 2 ^ Nat.size (κ + 1)
        q := fun κ => 288 * (2 ^ Nat.size (κ + 1)) ^ 3 + 1
        η := fun _ => 3
        sampleS := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleEPk := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleU := fun κ => OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE0 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2)
        sampleE1 := fun κ =>
          OracleComp.replicate (2 ^ Nat.size (κ + 1)) (ProbComp.sampleModNat 1 2) }
    (∀ κ, 2 ≤ F.d κ) ∧
      IsPPTOn encUnary (encProd encBits encBits)
        (passiveCollectiveKeyGenWithAut F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)
          (fun _ => 3)) ∧
      IsPPTOn encUnary (encProd encBits encBits)
        (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)) ∧
      (ComputationallyIndistinguishable
          (fun κ => (ProbComp.eval
            (honestAutAndPK F (fun _ => 1) (fun _ => 1) (fun _ => 3) κ)).map Prod.fst)
          (fun κ => (uniformKSK (F.d κ) (F.q κ) 1).bind fun autk_u =>
            (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk_u =>
              encProd encBits encBits (encKeySwitchKeyResidues (kskResidues autk_u), pk_u)) →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw →
        Encryption.INDCPAOf encBits
          (passiveCollectiveKeyGenWithAut F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)
            (fun _ => 3))
          (encryptWithAuxKey F)) ∧
      (ComputationallyIndistinguishable
          (fun κ => (ProbComp.eval
            (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1) κ)).map
            Prod.fst)
          (idealRKGView F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1)) →
        DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw →
        Encryption.INDCPAOf encBits
          (passiveCollectiveKeyGenWithRKG F (fun κ => κ + 1) (fun _ => 1) (fun _ => 1))
          (encryptWithAuxKey F)) := by
  intro F
  have hdeg (κ : ℕ) : 2 ≤ F.d κ ∧ F.d κ ≤ 2 * (κ + 1) := by
    have hpos : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
    have hhalf := Nat.lt_size.mp (Nat.sub_lt hpos Nat.zero_lt_one)
    exact ⟨Nat.le_self_pow (Nat.ne_of_gt hpos) 2, by
      dsimp only [F]
      rw [show 2 ^ Nat.size (κ + 1) = 2 * 2 ^ (Nat.size (κ + 1) - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hpos]]
      exact Nat.mul_le_mul_left 2 hhalf⟩
  have hd_bin : ComputableInPolyTime F.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp
        (by realize_ppt)))
  have hd : ComputableInPolyTime F.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (hdeg κ).2).symm
  have hq : ComputableInPolyTime F.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288)
        ((ComputableInPolyTime.binary_mul' hd_bin
          (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
          fun κ => congrArg encNat (by ring)))
      (ComputableInPolyTime.const 1)
  have hm : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by realize_ppt
  have _ : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have _ : ComputableInPolyTime (fun κ : ℕ => 2 ^ Nat.size (κ + 1)) encUnary encUnary := hd
  have hS : IsPPTOn encUnary (encList encNat) F.sampleS := by realize_ppt [F]
  have hcop3 : ∀ κ, Nat.Coprime (F.η κ) (F.q κ) := fun κ =>
    Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd => by
      have : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left (by decide) _)).mp hdvd
      omega
  exact ⟨fun κ => (hdeg κ).1,
    isPPTOn_passiveCollectiveKeyGenWithAut hd hq (ComputableInPolyTime.const 3) hm
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 3) hS hS,
    isPPTOn_passiveCollectiveKeyGenWithRKG hd hq (ComputableInPolyTime.const 3) hm
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 1) hS hS hS hS hS,
    fun hkey henc => passiveCollectiveWithAut_indCPAOf_of_keyIndistinguishable
      hd hq (ComputableInPolyTime.const 3) hm (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 3) (fun _ => by decide)
      hS hS hS hS hS hcop3 hkey henc,
    fun hkey henc => passiveCollectiveWithRKG_indCPAOf_of_keyIndistinguishable
      hd hq (ComputableInPolyTime.const 3) hm (ComputableInPolyTime.const 1)
      hS hS hS hS hS hcop3 hkey henc⟩

-- Concrete non-degenerate `d = 2, q = 17, η = 1, m = 1, ℓ = 1, b = 1, k = 3` support witness for
-- `passiveCollectiveKeyGenWithAut` with nonzero `aP`, `aAut`, and secret shares (`skAgg = [2, 0]`).
example :
    let aP : Negacyclic (ZMod 17) 2 := ofCoeffs ![5, 7]
    let aAut : Fin 1 → Negacyclic (ZMod 17) 2 := ![ofCoeffs ![3, 11]]
    let s1 : Negacyclic ℤ 2 := detS1
    let pkShares : Fin 2 → Ciphertext 2 17 :=
      ![keyGenDet 1 (castPoly s1) aP 0, keyGenDet 1 (castPoly s1) aP 0]
    let autShares : Fin 2 → KeySwitchKey 2 17 1 :=
      ![ThresholdFHE.collectiveAutKeyShare 1 1 3 (by decide) aAut (castPoly s1) 0,
        ThresholdFHE.collectiveAutKeyShare 1 1 3 (by decide) aAut (castPoly s1) 0]
    let corrPK : List (List ℕ × List ℕ) := [([1, 0], [0, 0])]
    let corrAutE : List (List (List ℕ)) := [[[0, 0]]]
    let aux := encProd encBits encBits
      (encCorruptAutView (corrPK, corrAutE),
        encKeySwitchKeyResidues (kskResidues (ThresholdFHE.collectiveAutKey aAut autShares)))
    let view := encProd encBits encBits
      (aux, encodeCiphertext (ThresholdFHE.collectivePK aP pkShares))
    (view, encList encNat [2, 0]) ∈
      (ProbComp.eval (passiveCollectiveKeyGenWithAut detFamily (fun _ => 1) (fun _ => 1)
        (fun _ => 1) (fun _ => 3) 0)).support := by
  intro aP aAut s1 pkShares autShares corrPK corrAutE aux view
  rw [eval_passiveCollectiveKeyGenWithAut detFamily (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 3) 0 (by decide)]
  have hrep0 := mem_support_replicate_one (pure [0, 0] : ProbComp (List ℕ)) [0, 0]
    (by simp [pmf_norm])
  have hrepPK := mem_support_replicate_one (pure ([1, 0], [0, 0]) : ProbComp (List ℕ × List ℕ))
    ([1, 0], [0, 0]) (by simp [pmf_norm])
  have hrepAut := mem_support_replicate_one
    (OracleComp.replicate 1 (pure [0, 0] : ProbComp (List ℕ))) [[0, 0]] hrep0
  simp only [detFamily, zero_add, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  refine ⟨[5, 7], mem_support_pairMod17 5 7 (by decide) (by decide),
    [3, 11], mem_support_pairMod17 3 11 (by decide) (by decide),
    [[0, 0]], hrep0, corrPK, hrepPK, corrAutE, hrepAut, ?_⟩
  refine Prod.ext ?_ (congrArg (encList encNat) (by decide))
  have haP : decodePolyResidues 2 17 [5, 7] = aP := decode_det_pair 5 7
  have haAut : (fun j : Fin 1 => decodePolyResidues 2 17 (([3, 11].drop (j.val * 2)).take 2)) =
      aAut := funext fun j => by
    fin_cases j
    exact decode_det_pair 3 11
  have hs1 : decodePolyResidues 2 17 [1, 0] = castPoly s1 := decode_det_s1
  have h0 : decodePolyResidues 2 17 [0, 0] = (0 : Negacyclic (ZMod 17) 2) := decode_det_zero
  have hpkS : Fin.cons (keyGenDet 1 (decodePolyResidues 2 17 [1, 0]) aP
      (decodePolyResidues 2 17 [0, 0]))
      (fun i : Fin 1 =>
        let p := corrPK.getD i.val ([], [])
        keyGenDet 1 (decodePolyResidues 2 17 p.1) aP (decodePolyResidues 2 17 p.2)) = pkShares :=
    funext fun i => by fin_cases i <;> simp [pkShares, corrPK, hs1, h0]
  have hautS : Fin.cons
      (ThresholdFHE.collectiveAutKeyShare (ℓ := 1) 1 1 3 (by decide) aAut
        (decodePolyResidues 2 17 [1, 0])
        (fun j => decodePolyResidues 2 17 ([[0, 0]].getD j.val [])))
      (fun i : Fin 1 => ThresholdFHE.collectiveAutKeyShare (ℓ := 1) 1 1 3 (by decide) aAut
        (decodePolyResidues 2 17 (corrPK.getD i.val ([], [])).1)
        (fun j => decodePolyResidues 2 17 ((corrAutE.getD i.val []).getD j.val []))) = autShares :=
    funext fun i => by
      fin_cases i <;> simp [autShares, corrPK, corrAutE, hs1, h0, show (fun _ : Fin 1 =>
        (0 : Negacyclic (ZMod 17) 2)) = 0 from rfl]
  simp only [aux, view, corrPK, corrAutE, haP, haAut, hpkS, hautS]

-- Concrete non-degenerate `d = 2, q = 17, η = 1, m = 1, ℓ = 1, b = 1` support witness for both
-- `passiveCollectiveKeyGenWithRKG` and `idealRKGView`: the exact same nonzero-share view lies in
-- both supports.
example :
    let aP : Negacyclic (ZMod 17) 2 := ofCoeffs ![5, 7]
    let s1 : Negacyclic ℤ 2 := detS1
    let pkShares : Fin 2 → Ciphertext 2 17 :=
      ![keyGenDet 1 (castPoly s1) aP 0, keyGenDet 1 (castPoly s1) aP 0]
    let pkAgg := ThresholdFHE.collectivePK aP pkShares
    let corrPK : List (List ℕ × List ℕ) := [([1, 0], [0, 0])]
    let corrCoins : List RKGCoins := [detCoins]
    let h0 := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 2 =>
      ThresholdFHE.rkgRound1Share (ℓ := 1) 1 1 pkAgg (castPoly s1) ![castPoly s1] 0 0
    let rlk := ThresholdFHE.sumKeySwitchKeys fun _ : Fin 2 =>
      ThresholdFHE.rkgRound2Share (ℓ := 1) 1 pkAgg h0 (castPoly s1) ![castPoly s1] 0 0
    let aux := encProd encBits encBits
      (encProd encBits encBits
        (encCorruptRKGView ⟨corrPK, corrCoins⟩, encKeySwitchKeyResidues (kskResidues h0)),
        encKeySwitchKeyResidues (kskResidues rlk))
    let view := encProd encBits encBits (aux, encodeCiphertext pkAgg)
    (view, encList encNat [2, 0]) ∈
        (ProbComp.eval (passiveCollectiveKeyGenWithRKG detFamily (fun _ => 1) (fun _ => 1)
          (fun _ => 1) 0)).support ∧
      view ∈ (idealRKGView detFamily (fun _ => 1) (fun _ => 1) (fun _ => 1) 0).support := by
  intro aP s1 pkShares pkAgg corrPK corrCoins h0 rlk aux view
  have hrepPK := mem_support_replicate_one (pure ([1, 0], [0, 0]) : ProbComp (List ℕ × List ℕ))
    ([1, 0], [0, 0]) (by simp [pmf_norm])
  have hrepC := mem_support_replicate_one _ detCoins mem_support_detCoins
  have hreal : (view, encList encNat [2, 0]) ∈
      (ProbComp.eval (passiveCollectiveKeyGenWithRKG detFamily (fun _ => 1) (fun _ => 1)
        (fun _ => 1) 0)).support := by
    rw [eval_passiveCollectiveKeyGenWithRKG]
    have h1 := mem_support_replicate_one (pure [1, 0] : ProbComp (List ℕ)) [1, 0]
      (by simp [pmf_norm])
    have h0r := mem_support_replicate_one (pure [0, 0] : ProbComp (List ℕ)) [0, 0]
      (by simp [pmf_norm])
    simp only [detFamily, zero_add, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨[5, 7], mem_support_pairMod17 5 7 (by decide) (by decide), corrPK, hrepPK, corrCoins,
      hrepC, [[1, 0]], h1, [[0, 0]], h0r, [[0, 0]], h0r, [[1, 0]], h1, [[0, 0]], h0r,
      [[0, 0]], h0r, ?_⟩
    have haP : decodePolyResidues 2 17 [5, 7] = aP := decode_det_pair 5 7
    have hpkS : Fin.cons (keyGenDet 1 (decodePolyResidues 2 17 [1, 0]) aP
        (decodePolyResidues 2 17 [0, 0]))
        (fun i : Fin 1 =>
          let p := corrPK.getD i.val ([], [])
          keyGenDet 1 (decodePolyResidues 2 17 p.1) aP (decodePolyResidues 2 17 p.2)) = pkShares :=
      funext fun i => by fin_cases i <;> simp [pkShares, corrPK, decode_det_s1, decode_det_zero, s1]
    have hsk : polyResidues (∑ i : Fin 2, Fin.cons (decodePolyResidues 2 17 [1, 0])
        (fun j : Fin 1 => decodePolyResidues 2 17 (corrPK.getD j.val ([], [])).1) i).coeffs =
        [2, 0] := by
      rw [Fin.sum_univ_two]
      simp only [Fin.cons_zero, Fin.cons_one, corrPK, decode_det_s1]
      decide
    have hvec1 : (fun j : Fin 1 => decodePolyResidues 2 17 ([[1, 0]].getD j.val [])) =
        ![castPoly s1] := funext fun j => by
      fin_cases j
      exact decode_det_s1
    have hvec0 : (fun j : Fin 1 => decodePolyResidues 2 17 ([[0, 0]].getD j.val [])) = 0 :=
      funext fun j => by
        fin_cases j
        exact decode_det_zero
    have hcoins : (Fin.cons (⟨⟨[[1, 0]], [[0, 0]], [[0, 0]]⟩,
        ⟨[[1, 0]], [[0, 0]], [[0, 0]]⟩⟩ : RKGCoins)
        (fun i : Fin 1 => corrCoins.getD i.val ⟨⟨[], [], []⟩, ⟨[], [], []⟩⟩)) =
        fun _ : Fin 2 => detCoins :=
      funext fun i => by fin_cases i <;> rfl
    have hsS : (Fin.cons (decodePolyResidues 2 17 [1, 0])
        (fun i : Fin 1 => decodePolyResidues 2 17 (corrPK.getD i.val ([], [])).1)) =
        fun _ : Fin 2 => castPoly s1 :=
      funext fun i => by fin_cases i <;> simp [corrPK, decode_det_s1, s1]
    refine Prod.ext ?_ (congrArg (encList encNat) hsk)
    simp only [aux, view, haP, hpkS, hsS, hcoins]
    simp only [corrPK, corrCoins, detCoins, detRoundCoins, hvec1, hvec0, pkAgg, h0, rlk]
  have hideal : view ∈
      (idealRKGView detFamily (fun _ => 1) (fun _ => 1) (fun _ => 1) 0).support := by
    rw [idealRKGView_eq_lift]
    simp only [eval_sampleCorruptShares, detFamily, pmf_norm, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff]
    exact ⟨corrPK, hrepPK, corrCoins, hrepC, h0, mem_support_uniformKSK h0,
      rlk, mem_support_uniformKSK rlk, encodeCiphertext pkAgg, mem_support_uniformPK pkAgg, rfl⟩
  exact ⟨hreal, hideal⟩

end CollectiveEvalKeyWitnesses
