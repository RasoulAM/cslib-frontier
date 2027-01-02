/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedPKE.BFROM
import CslibFrontier.Tactic.Negligible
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
  refine negligible_of_airom_poly (T_exp := fun n => 2 * T n + 1) (c := 1) (by fun_prop)
    (fun _ => Nat.succ_pos _) hSR hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedPKERealIdeal_le O (pkGen n) (f n) B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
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
  refine negligible_of_airom_poly (T_exp := fun n => 2 * T n + 1) (c := 2) (by fun_prop)
    (fun _ => Nat.succ_pos _) hSR hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedPKELR_le O (pkGen n) (f n) B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_ofNat, NNReal.coe_mul, NNReal.coe_natCast] using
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
