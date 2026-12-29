/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.DiscreteGaussian
public import CslibFrontier.Crypto.Computational.LWE.SubExp
public import CslibFrontier.Crypto.Computational.LWE.BV11
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FinCases

/-!
# Non-vacuity and concrete witnesses for `SubExpPrimeDecisionLWE`, smudging, and `BV11`

Exercises `Cslib.Crypto.PrimeLWE.SubExpPrimeDecisionLWE`, `BoundedPrimeNoise`, statistical
smudging, and `Cslib.Crypto.BV11` on negative (non-vacuity) and concrete positive instances:

1. **Zero-noise non-vacuity (`not_subExpPrimeDecisionLWE_zeroNoise`)**: refutes
   `SubExpPrimeDecisionLWE` for prime modulus `q = 2`, dimension `k = 1`, `ε = 1 / 2`, and
   point-mass zero noise with declared bound `1` (so the parameter constraints `0 < ε < 1` and
   `q ≤ bound * 2 ^ (k ^ ε)` hold non-vacuously while hardness fails with advantage `1 / 4`).
2. **Constant-parameter nonzero-noise non-vacuity (`not_subExpPrimeDecisionLWE_const`)**: refutes
   `SubExpPrimeDecisionLWE` for constant prime modulus `q = 5`, constant dimension `k = 9`,
   `ε = 1 / 2`, and nonzero symmetric box noise `uniformBoxPrimeNoise` over `{-1, 0, 1}` (where
   `5 ≤ 1 * 2 ^ (9 ^ (1 / 2)) = 8` holds), achieving constant distinguishing advantage `2 / 5 ^ 10`.
3. **Concrete `BV11` degree-2 evaluation and decryption**: verifies `BV11.dec_evalCt`,
   `BV11.dec_evalCtAtDegree`, `BV11.natEvalExpr`, and `BV11.natDec` on `x₀ * x₁ + x₂` over
   `ZMod 101` with plaintext modulus `t = 2` and dimension `k = 2`.
4. **Concrete smudging boundary witnesses**: exercises `smudging_uniformBox1D_closeTo` and
   `BV11.smudgeCt_closeTo` on concrete bounds.
-/

public section

namespace CslibFrontierTests.Crypto.SubExpPrimeLWE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeLWE Cslib.Crypto.BV11
open Turing.MultiTapeTM
open scoped NNReal ENNReal Matrix

/-! ### Zero-row support distinguisher for `PrimeDecisionLWE` non-vacuity -/

private def memWords : List (List Bool) → List Bool → Bool
  | [], _ => false
  | w :: ws, bits => decide (bits = w) || memWords ws bits

private theorem memWords_eq_true (ws : List (List Bool)) (bits : List Bool) :
    memWords ws bits = true ↔ bits ∈ ws := by
  induction ws with
  | nil => simp [memWords]
  | cons w ws ih => simp [memWords, ih]

private theorem computableInPolyTime_memWords (ws : List (List Bool)) :
    ComputableInPolyTime (fun p : ℕ × List Bool => memWords ws p.2)
      (encProd encUnary encBits) encBool := by
  induction ws with
  | nil =>
    exact (ComputableInPolyTime.const false).of_enc_eq fun _ => rfl
  | cons w ws ih =>
    exact ComputableInPolyTime.bool_or'
      ((ComputableInPolyTime.snd encUnary encBits).decide_eq'
        (ComputableInPolyTime.const w)) ih

/-- Zero-row matrix `[b | 0]` over `ZMod q`. -/
private def zeroRowMat (k q : ℕ) (b : ZMod q) : Matrix (Fin 1) (Fin (k + 1)) (ZMod q) :=
  LWE.augmentedMatrix (0 : Matrix (Fin 1) (Fin k) (ZMod q)) (fun _ => b)

private theorem zeroRowMat_injective (k q : ℕ) : Function.Injective (zeroRowMat k q) := by
  intro b₁ b₂ h
  have h0 := congrFun (congrFun h 0) 0
  simpa [zeroRowMat, LWE.augmentedMatrix] using h0

private theorem augmentedMatrix_eq_zeroRowMat_iff {k q : ℕ}
    (A : Matrix (Fin 1) (Fin k) (ZMod q)) (v : Fin 1 → ZMod q) (b : ZMod q) :
    LWE.augmentedMatrix A v = zeroRowMat k q b ↔ A = 0 ∧ v 0 = b := by
  constructor
  · intro h
    refine ⟨Matrix.ext fun i j => ?_, ?_⟩
    · have hij := congrFun (congrFun h i) j.succ
      simpa [zeroRowMat, LWE.augmentedMatrix, Fin.cons_succ] using hij
    · have h0 := congrFun (congrFun h 0) 0
      simpa [zeroRowMat, LWE.augmentedMatrix] using h0
  · rintro ⟨rfl, hb⟩
    refine Matrix.ext fun i col => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine Fin.cases ?_ (fun j => ?_) col
    · simpa [zeroRowMat, LWE.augmentedMatrix] using hb
    · simp [zeroRowMat, LWE.augmentedMatrix, Fin.cons_succ]

/-- Distinguisher accepting encoded `1 × (k + 1)` matrices of the form `[b | 0]` with `b ∈ S`. -/
private def zeroRowDistinguisher (k q : ℕ) (S : List (ZMod q)) (bits : List Bool) :
    ProbComp Bool :=
  pure (memWords (S.map fun b => encMatrix 1 (k + 1) q (zeroRowMat k q b)) bits)

private theorem zeroRowDistinguisher_encMatrix {k q : ℕ}
    (S : List (ZMod q)) (M : Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) :
    zeroRowDistinguisher k q S (encMatrix 1 (k + 1) q M) =
      pure (decide (∃ b ∈ S, M = zeroRowMat k q b)) := by
  unfold zeroRowDistinguisher
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [memWords_eq_true, decide_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨b, hb, heq⟩
    exact ⟨b, hb, ((encMatrix 1 (k + 1) q).injective heq).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

private theorem zeroRowDistinguisher_real_accept {k q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (S : List (ZMod q))
    (hsupp : ∀ e ∈ noise.support, e ∈ S) :
    (Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) (fun _ => noise) 0)
      (zeroRowDistinguisher k q S)) : ℝ) = ((q : ℝ) ^ k)⁻¹ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, realEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((LWE.publicMatrixLaw k 1 noise).bind fun M =>
    ProbComp.eval (zeroRowDistinguisher k q S (encMatrix 1 (k + 1) q M))) true).toReal =
      ((q : ℝ) ^ k)⁻¹
  simp only [zeroRowDistinguisher_encMatrix, ProbComp.eval_pure, LWE.publicMatrixLaw,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  have hinner (s : Fin k → ZMod q) :
      ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin k) (ZMod q))).bind fun A =>
        (PMF.pi fun _ : Fin 1 => noise).bind fun e =>
          PMF.pure (decide (∃ b ∈ S, LWE.publicMatrix A s e = zeroRowMat k q b))) true =
      ((q : ℝ≥0∞) ^ k)⁻¹ := by
    rw [PMF.bind_apply, tsum_eq_single (0 : Matrix (Fin 1) (Fin k) (ZMod q))]
    · have hone :
          ((PMF.pi fun _ : Fin 1 => noise).bind fun e =>
            PMF.pure (decide (∃ b ∈ S,
              LWE.publicMatrix (0 : Matrix (Fin 1) (Fin k) (ZMod q)) s e =
                zeroRowMat k q b))) = PMF.pure true := by
        have hcongr :
            ((PMF.pi fun _ : Fin 1 => noise).bind fun e =>
              PMF.pure (decide (∃ b ∈ S,
                LWE.publicMatrix (0 : Matrix (Fin 1) (Fin k) (ZMod q)) s e =
                  zeroRowMat k q b))) =
            ((PMF.pi fun _ : Fin 1 => noise).bind fun _ => PMF.pure true) := by
          refine PMF.bind_congr_on_support _ _ _ fun e he => ?_
          have he0 : e 0 ∈ noise.support := by
            rw [PMF.mem_support_iff] at he ⊢
            intro hzero
            apply he
            simp [PMF.pi_apply, hzero]
          have hex : ∃ b ∈ S,
              LWE.publicMatrix (0 : Matrix (Fin 1) (Fin k) (ZMod q)) s e = zeroRowMat k q b :=
            ⟨e 0, hsupp (e 0) he0, by
              change LWE.augmentedMatrix (0 : Matrix (Fin 1) (Fin k) (ZMod q)) _ = zeroRowMat k q _
              rw [augmentedMatrix_eq_zeroRowMat_iff]
              simp⟩
          simp [hex]
        rw [hcongr, PMF.bind_const]
      rw [hone, PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply]
      have hcard : Fintype.card (Matrix (Fin 1) (Fin k) (ZMod q)) = q ^ k := by
        change Fintype.card (Fin 1 → Fin k → ZMod q) = q ^ k
        simp [ZMod.card]
      rw [hcard, Nat.cast_pow]
    · intro A hA
      have hzero :
          ((PMF.pi fun _ : Fin 1 => noise).bind fun e =>
            PMF.pure (decide (∃ b ∈ S, LWE.publicMatrix A s e = zeroRowMat k q b))) true = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun e => ?_
        have hno : ¬ ∃ b ∈ S, LWE.publicMatrix A s e = zeroRowMat k q b := by
          rintro ⟨b, _, hb⟩
          change LWE.augmentedMatrix A (A *ᵥ s + e) = zeroRowMat k q b at hb
          rw [augmentedMatrix_eq_zeroRowMat_iff] at hb
          exact hA hb.1
        simp [hno]
      rw [hzero, mul_zero]
  simp only [PMF.bind_apply, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

open scoped Classical in
private theorem zeroRowDistinguisher_uniform_accept {k q : ℕ} [Fact (Nat.Prime q)]
    (S : List (ZMod q)) (hnd : S.Nodup) :
    (Game.succProbability (distinguishingGame
      (uniformEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) 0)
      (zeroRowDistinguisher k q S)) : ℝ) = (S.length : ℝ) / ((q : ℝ) ^ (k + 1)) := by
  rw [Game.coe_succProbability, distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin (k + 1)) (ZMod q))).bind fun M =>
    ProbComp.eval (zeroRowDistinguisher k q S (encMatrix 1 (k + 1) q M))) true).toReal =
      (S.length : ℝ) / ((q : ℝ) ^ (k + 1))
  simp only [zeroRowDistinguisher_encMatrix, ProbComp.eval_pure, PMF.bind_apply,
    PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype]
  let T : Finset (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) :=
    S.toFinset.image (zeroRowMat k q)
  have hmem (M : Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) :
      (∃ b ∈ S, M = zeroRowMat k q b) ↔ M ∈ T := by
    simp [T, eq_comm]
  have hterm :
      ∀ M : Matrix (Fin 1) (Fin (k + 1)) (ZMod q),
        (Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) : ℝ≥0∞)⁻¹ *
          (if true = decide (∃ b ∈ S, M = zeroRowMat k q b) then 1 else 0) =
        if M ∈ T then (Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) : ℝ≥0∞)⁻¹
        else 0 := fun M => by
    by_cases hM : M ∈ T
    · have hex : ∃ b ∈ S, M = zeroRowMat k q b := (hmem M).mpr hM
      simp [hM, hex]
    · have hno : ¬ ∃ b ∈ S, M = zeroRowMat k q b := fun h => hM ((hmem M).mp h)
      simp [hM, hno]
  have hsum :
      (∑ M : Matrix (Fin 1) (Fin (k + 1)) (ZMod q),
        (Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) : ℝ≥0∞)⁻¹ *
          if true = decide (∃ b ∈ S, M = zeroRowMat k q b) then 1 else 0) =
      (T.card : ℝ≥0∞) * (Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_congr rfl fun M _ => hterm M]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcardMat : Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) = q ^ (k + 1) := by
    change Fintype.card (Fin 1 → Fin (k + 1) → ZMod q) = q ^ (k + 1)
    simp [ZMod.card]
  have hcardT : T.card = S.length := by
    rw [Finset.card_image_of_injective _ (zeroRowMat_injective k q),
      List.toFinset_card_of_nodup hnd]
  have hval :
      (∑ M : Matrix (Fin 1) (Fin (k + 1)) (ZMod q),
        (Fintype.card (Matrix (Fin 1) (Fin (k + 1)) (ZMod q)) : ℝ≥0∞)⁻¹ *
          if true = decide (∃ b ∈ S, M = zeroRowMat k q b) then 1 else 0).toReal =
      (S.length : ℝ) / ((q : ℝ) ^ (k + 1)) := by
    rw [hsum, hcardT, hcardMat, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [← hval]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by split_ifs <;> rfl

/-- General constant-parameter refutation of `PrimeDecisionLWE` whenever the noise support fits
inside a proper subset `S` (`S.length < q`) of `ZMod q`. -/
private theorem not_primeDecisionLWE_of_support_subset {k q : ℕ} [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (S : List (ZMod q)) (hnd : S.Nodup) (hlt : S.length < q)
    (hsupp : ∀ e ∈ noise.support, e ∈ S) :
    ¬ PrimeDecisionLWE (fun _ => k) (fun _ => 1) (fun _ => q) (fun _ => noise) := by
  intro hdec
  have hD : IsPPT encBool (fun _ => zeroRowDistinguisher k q S) :=
    (computableInPolyTime_memWords
      (S.map fun b => encMatrix 1 (k + 1) q (zeroRowMat k q b))).isPPTOn
  have hneg := hdec (fun _ => zeroRowDistinguisher k q S) hD
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  let c : ℝ≥0 := ⟨((q : ℝ) - (S.length : ℝ)) / ((q : ℝ) ^ (k + 1)), by
    have hltR : (S.length : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
    positivity⟩
  have hc_pos : 0 < c := by
    change (0 : ℝ) < ((q : ℝ) - (S.length : ℝ)) / ((q : ℝ) ^ (k + 1))
    have hltR : (S.length : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
    positivity
  have hadv (κ : ℕ) :
      Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) (fun _ => noise) κ)
          (zeroRowDistinguisher k q S))
        (distinguishingGame
          (uniformEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) κ)
          (zeroRowDistinguisher k q S)) = c := by
    apply NNReal.coe_injective
    change (Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) (fun _ => noise) 0)
        (zeroRowDistinguisher k q S))
      (distinguishingGame
        (uniformEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) 0)
        (zeroRowDistinguisher k q S)) : ℝ) = ((q : ℝ) - (S.length : ℝ)) / ((q : ℝ) ^ (k + 1))
    rw [Game.coe_advantage, zeroRowDistinguisher_real_accept noise S hsupp,
      zeroRowDistinguisher_uniform_accept S hnd]
    have hltR : (S.length : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
    have hsub : ((q : ℝ) ^ k)⁻¹ - (S.length : ℝ) / (q : ℝ) ^ (k + 1) =
        ((q : ℝ) - (S.length : ℝ)) / (q : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      field_simp
    rw [hsub, abs_of_pos (by positivity)]
  have heq : (fun κ => Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) (fun _ => noise) κ)
        (zeroRowDistinguisher k q S))
      (distinguishingGame
        (uniformEnsemble (fun _ => k) (fun _ => 1) (fun _ => q) κ)
        (zeroRowDistinguisher k q S))) = fun _ => c := funext hadv
  rw [heq] at hneg
  exact not_negligible_const hc_pos.ne' hneg

/-! ### Non-vacuity witnesses for `SubExpPrimeDecisionLWE` -/

/-- Primality fact for `q = 5`. -/
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Primality fact for `q = 101`. -/
instance instFactPrimeOneHundredOne : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- Point-mass zero noise with an arbitrary polynomially bounded cap `B`, kept private to the
non-vacuity tests. -/
private noncomputable def zeroLawPrimeNoise (q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (B : ℕ → ℕ) (hB : PolynomiallyBounded B) : BoundedPrimeNoise q where
  law _ := PMF.pure 0
  sample _ := pure 0
  sample_ppt := by
    have hconst : ComputableInPolyTime (fun _ : ℕ => ([false] : List Bool)) encUnary encBits :=
      ComputableInPolyTime.const [false]
    refine hconst.isPPTOn.congr fun κ => ?_
    have hz : encZMod (q κ) (0 : ZMod (q κ)) = [false] := by
      simp [encZMod]
    simp [hz]
  bound := B
  bound_poly := hB
  support_bounded κ x hx := by
    rw [PMF.mem_support_pure_iff] at hx
    subst hx
    simp
  sample_support_bounded κ x hx := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    simp
  tvErr _ := 0
  tvErr_negligible := negligible_zero
  sample_closeTo _ := by
    rw [ProbComp.eval_pure]
    exact CloseTo.refl _

/-- **Non-vacuity witness (zero noise)**: there exists a `BoundedPrimeNoise` over `q = 2` with
point-mass zero law and declared bound `1` (so `0 < ε < 1` and `2 ≤ 1 * 2 ^ (1 ^ (1 / 2)) = 2` hold
non-vacuously at `k = 1`, `ε = 1 / 2`) for which `SubExpPrimeDecisionLWE` fails. -/
theorem not_subExpPrimeDecisionLWE_zeroNoise :
    ∃ noise : BoundedPrimeNoise (fun _ => 2),
      (∀ κ, noise.law κ = PMF.pure 0) ∧
      (∀ κ, noise.bound κ = 1) ∧
      ¬ SubExpPrimeDecisionLWE (fun _ => 2) (fun _ => 1) noise (1 / 2) := by
  refine ⟨zeroLawPrimeNoise (fun _ => 2) (fun _ => 1) (by fun_prop),
    fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  have hdec := h.toPrimeDecisionLWE (m := fun _ => 1) (by fun_prop)
  change PrimeDecisionLWE (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) at hdec
  exact not_primeDecisionLWE_of_support_subset (PMF.pure (0 : ZMod 2)) [0] (by decide)
    (by decide) (fun e he => by
      rw [PMF.mem_support_pure_iff] at he
      simp [he]) hdec

/-- **Non-vacuity witness (constant parameters, nonzero symmetric noise)**: `SubExpPrimeDecisionLWE`
fails for constant `q = 5`, constant `k = 9`, `ε = 1 / 2`, and nonzero uniform box noise over
`{-1, 0, 1} ⊆ ZMod 5` (where `5 ≤ 1 * 2 ^ (9 ^ (1 / 2)) = 8` holds non-vacuously), via the
zero-row distinguisher with constant advantage `2 / 5 ^ 10`. -/
theorem not_subExpPrimeDecisionLWE_const :
    ¬ SubExpPrimeDecisionLWE (fun _ => 5) (fun _ => 9)
      (uniformBoxPrimeNoise (fun _ => 5) (fun _ => 1)
        (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 1) (by fun_prop))
      (1 / 2) := by
  intro h
  have hdec := h.toPrimeDecisionLWE (m := fun _ => 1) (by fun_prop)
  have hlaw : (uniformBoxPrimeNoise (fun _ => 5) (fun _ => 1)
      (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 1) (by fun_prop)).law =
      fun _ => (uniformBox1D 1).map (Int.cast : ℤ → ZMod 5) :=
    funext fun κ => uniformBoxPrimeNoise_law (fun _ => 5) (fun _ => 1)
      (ComputableInPolyTime.const 5) (ComputableInPolyTime.const 1) (by fun_prop) κ
  rw [hlaw] at hdec
  refine not_primeDecisionLWE_of_support_subset
    ((uniformBox1D 1).map (Int.cast : ℤ → ZMod 5)) [0, 1, 4] (by decide) (by decide) ?_ hdec
  intro e he
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  have hrange : (-1 : ℤ) ≤ z ∧ z ≤ 1 := by simpa [uniformBox1D] using hz
  have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

/-! ### Concrete `BV11` degree-2 homomorphic evaluation and decryption witnesses -/

/-- Concrete degree-2 arithmetic expression `x₀ * x₁ + x₂`. -/
@[expose] def toyExpr : ArithExpr 3 :=
  .add (.mul (.var 0) (.var 1)) (.var 2)

/-- Concrete secret key over `ZMod 101`. -/
@[expose] def toyS : Fin 2 → ZMod 101 := ![7, 13]

/-- Concrete public mask vectors over `ZMod 101`. -/
@[expose] def toyA : Fin 3 → Fin 2 → ZMod 101 := ![ ![3, 5], ![11, 17], ![19, 23] ]

/-- Concrete plaintext vector `(1, 1, 0)`. -/
@[expose] def toyX : Fin 3 → ℤ := ![1, 1, 0]

/-- Concrete bounded noise vector `(1, -1, 1)`. -/
@[expose] def toyR : Fin 3 → ℤ := ![1, -1, 1]

/-- Concrete fresh `BV11` ciphertexts encrypting `toyX` under `toyS` with plaintext modulus `2`. -/
@[expose] def toyCts : Fin 3 → List (ZMod 101) :=
  fun i => freshCt 2 toyS (toyA i) (toyX i) (toyR i)

example : toyExpr.degree = 2 := rfl

example : toyExpr.phaseBound (1 + 2 * 1) = 12 := rfl

/-- Concrete degree-2 `BV11` homomorphic evaluation and exact decryption on `x₀ * x₁ + x₂`
evaluated at `(1, 1, 0)` modulo `t = 2` inside `ZMod 101`. -/
theorem bv11_toy_dec_evalCt :
    BV11.dec 2 toyS toyExpr.degree (BV11.evalCt 2 toyExpr toyCts) = (1 : ZMod 2) := by
  have hdec := BV11.dec_evalCt (M := 1) (B := 1) (t := 2) toyS toyExpr
    (cts := toyCts) (x := toyX) (r := toyR)
    (fun i => by simp [toyCts, length_freshCt])
    (fun i => by simp [toyCts, phase_freshCt])
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide)
  simpa [toyExpr, toyX, ArithExpr.evalZMod] using hdec

/-- Concrete fixed-degree padded decryption witness lifting `toyExpr` (degree `2`) to degree `3`. -/
theorem bv11_toy_dec_evalCtAtDegree :
    BV11.dec 2 toyS 3 (BV11.evalCtAtDegree 2 3 toyExpr toyCts) = (1 : ZMod 2) := by
  have hdec := BV11.dec_evalCtAtDegree (M := 1) (B := 1) (t := 2) (D := 3) toyS toyExpr
    (by decide)
    (cts := toyCts) (x := toyX) (r := toyR)
    (fun i => by simp [toyCts, length_freshCt])
    (fun i => by simp [toyCts, phase_freshCt])
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    (by decide)
  simpa [toyExpr, toyX, ArithExpr.evalZMod] using hdec

/-- Concrete executable `natEvalExpr` + `natDec` witness matching `bv11_toy_dec_evalCt`. -/
theorem bv11_toy_natDec_natEvalExpr :
    BV11.natDec 101 2 2 [7, 13]
      (BV11.natEvalExpr 2 101 toyExpr
        (List.ofFn fun i => (toyCts i).map ZMod.val)) = 1 := by
  decide

/-! ### Concrete statistical smudging boundary witnesses -/

/-- Concrete 1-D integer smudging witness: shift `β = -7` (`|β| ≤ 12`) into `[-1000, 1000]`
incurs statistical distance at most `12 / (2 * 1000 + 1)`. -/
theorem smudging_toy_1d :
    CloseTo ((uniformBox1D 1000).map (· + (-7 : ℤ))) (uniformBox1D 1000)
      ((12 : ℝ≥0) / (2 * 1000 + 1 : ℝ≥0) : ℝ≥0) :=
  smudging_uniformBox1D_closeTo 1000 12 (-7) (by decide)

/-- Concrete `BV11.smudgeCt_closeTo` witness on the evaluated degree-2 ciphertext `toyCts`. -/
theorem bv11_toy_smudgeCt :
    CloseTo
      ((uniformBox1D 1000).map fun (z : ℤ) =>
        smudgeCt (BV11.evalCt 2 toyExpr toyCts) ((2 : ZMod 101) * ((z + (-5) : ℤ) : ZMod 101)))
      ((uniformBox1D 1000).map fun (z : ℤ) =>
        smudgeCt (BV11.evalCt 2 toyExpr toyCts) ((2 : ZMod 101) * (z : ZMod 101)))
      ((12 : ℝ≥0) / (2 * 1000 + 1 : ℝ≥0) : ℝ≥0) :=
  BV11.smudgeCt_closeTo (BV11.evalCt 2 toyExpr toyCts) (-5) (by decide)

end CslibFrontierTests.Crypto.SubExpPrimeLWE

end
