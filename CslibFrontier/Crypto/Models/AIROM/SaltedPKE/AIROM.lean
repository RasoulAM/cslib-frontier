/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.BFROM
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` IND-CPA Bounds for Salted Random-Oracle PKE

This module lifts the concrete `(P, T)`-`BF-ROM` IND-CPA bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedPKE.BFROM` to `(S, T)`-`AI-ROM` adversaries via
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`, proving:

* General `(P, slack)` bounds valid for every `1 <= P` and `0 < slack` (for real-vs-ideal,
  real-vs-uniform on bijections, and left-vs-right IND-CPA, in both seed-hitting and one-wayness
  preimage-extraction forms).
* Asymptotic `Negligible` lifts via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow` over the
  polynomial-factor bit-fixing budget family
  `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)`, keeping `P_d` polynomially
  bounded whenever `S` and `T` are polynomially bounded (and `O(S n * poly(n))` in general).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedPKERealIdeal_le`,
  `Cslib.Crypto.AIROM.airom_saltedPKERealIdeal_le_invert`,
  `Cslib.Crypto.AIROM.airom_saltedPKERealUniform_le`: concrete `AI-ROM` real-vs-ideal and
  IND$-CPA bounds.
* `Cslib.Crypto.AIROM.airom_saltedPKELR_le`,
  `Cslib.Crypto.AIROM.airom_saltedPKELR_le_invert`: concrete `AI-ROM` left-vs-right IND-CPA bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedPKERealIdeal`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedPKERealIdeal_of_invert`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedPKELR`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedPKELR_of_invert`: asymptotic `AI-ROM` IND-CPA
  security.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` IND-CPA Bounds -/

section ConcreteAIROM

variable {Salt PK R C State : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype R] [Nonempty R] [DecidableEq R]

/-- **AI-ROM Salted PKE Real-vs-Ideal IND-CPA Bound** (seed-hitting form). -/
public theorem airom_saltedPKERealIdeal_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedPKERealGame pkGen f A) (saltedPKEIdealGame pkGen f A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedPKERealExperiment pkGen f)
    (saltedPKEIdealExperiment pkGen f)
    (fun _ hB => isQueryBounded_saltedPKERealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedPKEIdealExperiment pkGen f hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedPKERealIdeal_le O pkGen f (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- **AI-ROM Salted PKE Real-vs-Ideal IND-CPA Bound** (one-wayness inversion form). -/
public theorem airom_saltedPKERealIdeal_le_invert [DecidableEq C] {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedPKEInvertExperiment pkGen f) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedPKERealGame pkGen f A) (saltedPKEIdealGame pkGen f A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedPKERealIdeal_le pkGen f A hA hP hslack fun O σ =>
    (NNReal.coe_le_coe.mpr (succProbability_saltedPKEHit_le_invert O pkGen f _)).trans (hOW O σ)

/-- **AI-ROM Salted PKE IND$-CPA Bound** (real vs. uniformly random ciphertext) for bijective `f`.
-/
public theorem airom_saltedPKERealUniform_le [Fintype C] [Nonempty C] {S T P : ℕ}
    (pkGen : ProbComp PK) {f : PK → R → C}
    (hbij : ∀ pk ∈ (ProbComp.eval pkGen).support, Function.Bijective (f pk))
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedPKERealGame pkGen f A) (saltedPKEUniformGame pkGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedPKERealExperiment pkGen f)
    (saltedPKEUniformExperiment pkGen)
    (fun _ hB => isQueryBounded_saltedPKERealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedPKEUniformExperiment pkGen hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedPKERealUniform_le O pkGen hbij (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- **AI-ROM Salted PKE Left-vs-Right IND-CPA Bound** (seed-hitting form). -/
public theorem airom_saltedPKELR_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedPKEHitExperiment pkGen f) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedPKELRGame pkGen f false A) (saltedPKELRGame pkGen f true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedPKELRExperiment pkGen f false)
    (saltedPKELRExperiment pkGen f true)
    (fun _ hB => isQueryBounded_saltedPKELRExperiment pkGen f false hB)
    (fun _ hB => isQueryBounded_saltedPKELRExperiment pkGen f true hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedPKELR_le O pkGen f (A.online σ)).trans <|
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHit O σ) zero_le_two)

/-- **AI-ROM Salted PKE Left-vs-Right IND-CPA Bound** (one-wayness inversion form). -/
public theorem airom_saltedPKELR_le_invert [DecidableEq C] {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen × BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedPKEDomain Salt PK R) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedPKEInvertExperiment pkGen f) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedPKELRGame pkGen f false A) (saltedPKELRGame pkGen f true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedPKELR_le pkGen f A hA hP hslack fun O σ =>
    (NNReal.coe_le_coe.mpr (succProbability_saltedPKEHit_le_invert O pkGen f _)).trans (hOW O σ)

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` IND-CPA Security -/

private theorem empty_toPMF_eq_uniform {D M : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ} (v₀ : D → M) :
    (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF = uniformOracle D M := by
  ext H
  have h1 := (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF_cylinder_toReal
    (Finset.disjoint_empty_right Finset.univ) H
  have hsing : {H' : D → M | ∀ x ∈ (Finset.univ : Finset D), H' x = H x} = {H} := by
    ext H'
    simp [funext_iff]
  rw [hsing, PMF.toOuterMeasure_apply_singleton] at h1
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  simpa [uniformOracle, PMF.uniformOfFintype_apply, one_div] using h1

private theorem bfromGame_empty_eq_airomGame {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) (v₀ : D → M) :
    bfromGame (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P) exp
      (A.online (fun _ => false)) = airomGame exp A := by
  simp only [bfromGame, evalAgainstOracle, airomGame, empty_toPMF_eq_uniform]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [Subsingleton.elim (A.preprocess H) (fun _ => false)]

private theorem negligible_of_airom_pke_poly
    {S T saltCard rCard : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} {c : ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n => (S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (rCard n : ℝ≥0)))
    (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 → (adv n : ℝ) ≤ (c : ℝ) * (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)
      (adv n : ℝ) ≤ (P : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ)) + (c : ℝ) * (ε d n : ℝ) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * (2 * T n + 1)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / ((saltCard n : ℝ≥0) * (rCard n : ℝ≥0))) +
      c * ε k n + ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have hk := hε k
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      (((hSR.polynomiallyBounded_mul hpoly).add (by negligible)).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hc_le : (c : ℝ) * (ε k n : ℝ) ≤ (rem n : ℝ) := by
      simpa only [NNReal.coe_mul] using NNReal.coe_le_coe.mpr
        (le_trans (le_add_of_nonneg_left zero_le) (le_add_of_nonneg_right zero_le) :
          c * ε k n ≤ rem n)
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    dsimp only at hbd
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * (2 * T n + 1)
    have ht1 : (P : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ)) ≤
        (poly n : ℝ) * ((S n : ℝ) / ((saltCard n : ℝ) * (rCard n : ℝ))) := by
      have hP_le : (P : ℝ) ≤ (poly n : ℝ) * (S n : ℝ) := by
        dsimp only [P, poly]
        push_cast
        have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
        have h1 : (S n : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * (2 * (T n : ℝ) + 1) by positivity]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hcancel : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((2 * T n + 1 : ℕ) : ℝ) / (P : ℝ) = 2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      dsimp only [P]
      push_cast
      field_simp [show ((S n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity,
        show (2 * (T n : ℝ) + 1) ≠ 0 by positivity]
      ring
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 1 : ℕ) : ℝ) /
        (P : ℝ) ≤ (1 / 2) * (1 / (n : ℝ) ^ k) :=
      hcancel.le.trans <|
        (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
          linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
    linarith

section Asymptotic

variable {Salt PK R C State : ℕ → Type} {mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]

/-- **Asymptotic `AI-ROM` Real-vs-Ideal IND-CPA Security** (seed-hitting form). -/
public theorem negligible_airom_saltedPKERealIdeal
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → R n → C n)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n) (BitString (mLen n))
      (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedPKEHitExperiment (pkGen n) (f n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedPKERealGame (pkGen n) (f n) (A n))
        (saltedPKEIdealGame (pkGen n) (f n) (A n)) := by
  refine negligible_of_airom_pke_poly (c := 1) hT hSR hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n) (BitString (mLen n))
          (mLen n) s)
        (hH : ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * (2 * T n + 1))) (σ : BitString s),
          Game.succProbability (bfromGame O (saltedPKEHitExperiment (pkGen n) (f n))
            (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedPKERealGame (pkGen n) (f n) An)
          (saltedPKEIdealGame (pkGen n) (f n) An) : ℝ) ≤ (1 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      let v₀ : SaltedPKEDomain (Salt n) (PK n) (R n) → BitString (mLen n) := fun _ _ => false
      let O₀ : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n)) 0 :=
        ⟨∅, le_rfl, v₀⟩
      have hb := bfrom_saltedPKERealIdeal_le O₀ (pkGen n) (f n) (An.online fun _ => false)
      rw [saltedPKERealGame, saltedPKEIdealGame, ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0),
        ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0)]
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
      simp only [O₀, bfromGame, evalAgainstOracle, empty_toPMF_eq_uniform, Nat.cast_zero,
        zero_div, zero_add] at hb hh ⊢
      simpa only [NNReal.coe_one, one_mul] using hb.trans hh
    exact hstep hS0 (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul] using
      airom_saltedPKERealIdeal_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- **Asymptotic `AI-ROM` Real-vs-Ideal IND-CPA Security** (one-wayness inversion form). -/
public theorem negligible_airom_saltedPKERealIdeal_of_invert [∀ n, DecidableEq (C n)]
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → R n → C n)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n) (BitString (mLen n))
      (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedPKEInvertExperiment (pkGen n) (f n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedPKERealGame (pkGen n) (f n) (A n))
        (saltedPKEIdealGame (pkGen n) (f n) (A n)) :=
  negligible_airom_saltedPKERealIdeal pkGen f hT hSR hε A hA fun d =>
    (hOW d).mono fun _ hO O σ => (succProbability_saltedPKEHit_le_invert O _ _ _).trans (hO O σ)

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security** (seed-hitting form). -/
public theorem negligible_airom_saltedPKELR
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → R n → C n)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedPKEHitExperiment (pkGen n) (f n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedPKELRGame (pkGen n) (f n) false (A n))
        (saltedPKELRGame (pkGen n) (f n) true (A n)) := by
  refine negligible_of_airom_pke_poly (c := 2) hT hSR hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n)
          (BitString (mLen n) × BitString (mLen n)) (mLen n) s)
        (hH : ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * (2 * T n + 1))) (σ : BitString s),
          Game.succProbability (bfromGame O (saltedPKEHitExperiment (pkGen n) (f n))
            (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedPKELRGame (pkGen n) (f n) false An)
          (saltedPKELRGame (pkGen n) (f n) true An) : ℝ) ≤ (2 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      let v₀ : SaltedPKEDomain (Salt n) (PK n) (R n) → BitString (mLen n) := fun _ _ => false
      let O₀ : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n)) 0 :=
        ⟨∅, le_rfl, v₀⟩
      have hb := bfrom_saltedPKELR_le O₀ (pkGen n) (f n) (An.online fun _ => false)
      rw [saltedPKELRGame, saltedPKELRGame, ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0),
        ← bfromGame_empty_eq_airomGame _ An v₀ (P := 0)]
      have hh := NNReal.coe_le_coe.mpr (hH ⟨∅, Nat.zero_le _, v₀⟩ fun _ => false)
      simp only [O₀, bfromGame, evalAgainstOracle, empty_toPMF_eq_uniform, Nat.cast_zero,
        zero_div, zero_add] at hb hh ⊢
      simpa only [NNReal.coe_ofNat] using hb.trans (mul_le_mul_of_nonneg_left hh zero_le_two)
    exact hstep hS0 (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_ofNat] using
      airom_saltedPKELR_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security** (one-wayness inversion form). -/
public theorem negligible_airom_saltedPKELR_of_invert [∀ n, DecidableEq (C n)]
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → R n → C n)
    (hT : PolynomiallyBounded T)
    (hSR : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (R n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedPKEAdversary (Salt n) (PK n) (R n) (C n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPKEDomain (Salt n) (PK n) (R n)) (BitString (mLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedPKEInvertExperiment (pkGen n) (f n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedPKELRGame (pkGen n) (f n) false (A n))
        (saltedPKELRGame (pkGen n) (f n) true (A n)) :=
  negligible_airom_saltedPKELR pkGen f hT hSR hε A hA fun d =>
    (hOW d).mono fun _ hO O σ => (succProbability_saltedPKEHit_le_invert O _ _ _).trans (hO O σ)

end Asymptotic

end Cslib.Crypto.AIROM
