/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CPA
import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCA
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Concrete, Pure-ROM, and Asymptotic `AI-ROM` Reduction Steps for Salted Random-Oracle KEM

This module lifts the concrete `(P, T)`-`BF-ROM` IND-CPA, IND$-CPA, IND-CCA, and IND$-CCA bounds
of `CslibFrontier.Crypto.Models.AIROM.SaltedKEM.{CPA,CCA}` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` to `(S, T)`-`AI-ROM` adversaries:

* Concrete `(P, slack)` reduction steps valid for every `1 <= P` and `0 < slack`, conditioned on a
  per-adversary uniform `(O, σ)` upper bound `ε` on the forward-only trapdoor-free OWF extraction
  experiment (`saltedKEMCPAOWFExperiment` or `saltedKEMCCAOWFExperiment`).
* Junk-free pure-ROM (`S = 0`) corollaries with no `P` or `slack` parameters.
* Asymptotic `Negligible` reduction steps via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow`
  over polynomial-factor bit-fixing budgets `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n`.

These conditional `AI-ROM` and asymptotic theorems are reduction steps rather than standalone
computational OWF security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, with no adversary efficiency class or PPT / `IsOraclePPT` inverter efficiency witness), and
each theorem assumes a uniform `(O, σ)` upper bound directly on the proof-built OWF extraction
experiment (`saltedKEMCPAOWFExperiment` or `saltedKEMCCAOWFExperiment`). Standalone computational
OWF security for salted KEM in `AI-ROM` remains open. Moreover, for `T >= 1`, a non-trivial `hOW`
premise requires `P < |X|` (when `P >= |X|` and `PK = Unit`, a bit-fixing oracle can encode
`(f ()).symm` on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_le_of_owf_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_le_of_owf_le`: concrete `AI-ROM` IND-CPA and
  IND$-CPA reduction steps.
* `Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_le_of_owf_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_le_of_owf_le`: concrete `AI-ROM` explicit-
  rejection IND$-CCA and IND-CCA reduction steps.
* `Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_zero_advice_le`: pure-ROM (`S = 0`) bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealIdeal_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealUniform_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealUniform_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealIdeal_of_owf_le`: asymptotic `AI-ROM`
  reduction lifts.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `(S, T)`-`AI-ROM` Bounds -/

section ConcreteAIROM

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **AI-ROM Salted KEM IND-CPA Reduction Step** (conditioned on a uniform `BF-ROM` OWF bound `ε`
for `saltedKEMCPAOWFExperiment`). Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedKEMCPARealIdeal_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAIdealGame pkGen f A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCPARealExperiment pkGen f)
    (saltedKEMCPAIdealExperiment pkGen f)
    (fun _ hB => isQueryBounded_saltedKEMCPARealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedKEMCPAIdealExperiment pkGen f hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCPARealIdeal_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM IND$-CPA Reduction Step** (real vs. uniform `(ct, K)`). -/
public theorem airom_saltedKEMCPARealUniform_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAUniformGame pkGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCPARealExperiment pkGen f)
    (saltedKEMCPAUniformExperiment pkGen)
    (fun _ hB => isQueryBounded_saltedKEMCPARealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedKEMCPAUniformExperiment pkGen hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCPARealUniform_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM Explicit-Rejection IND$-CCA Reduction Step** (conditioned on a uniform
`BF-ROM` OWF bound `ε` for `saltedKEMCCAOWFExperiment`). Valid for all `1 <= P`, `0 < slack`. -/
public theorem airom_saltedKEMCCARealUniform_le_of_owf_le {S q T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAUniformGame pkGen f q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCCARealExperiment pkGen f q)
    (saltedKEMCCAUniformExperiment pkGen f q)
    (fun _ hB => isQueryBounded_saltedKEMCCARealExperiment pkGen f hB)
    (fun _ hB => isQueryBounded_saltedKEMCCAUniformExperiment pkGen f hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCCARealUniform_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM Explicit-Rejection IND-CCA Reduction Step** (real vs. ideal key). -/
public theorem airom_saltedKEMCCARealIdeal_le_of_owf_le {S q T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAIdealGame pkGen f q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCCARealExperiment pkGen f q)
    (saltedKEMCCAIdealExperiment pkGen f q)
    (fun _ hB => isQueryBounded_saltedKEMCCARealExperiment pkGen f hB)
    (fun _ hB => isQueryBounded_saltedKEMCCAIdealExperiment pkGen f hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCCARealIdeal_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hOW O σ) zero_le_two))

end ConcreteAIROM

/-! ### Pure-ROM (`S = 0`) Corollaries -/

section PureROM

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **Pure-ROM (`S = 0`) Salted KEM IND-CPA Bound** (no `P` or `slack` terms). -/
public theorem airom_saltedKEMCPARealIdeal_zero_advice_le
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen 0) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAIdealGame pkGen f A) : ℝ) ≤
      (Game.succProbability
        (airomGame (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCPARealIdeal_le_owf (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCPARealGame, saltedKEMCPAIdealGame,
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM IND$-CPA Bound** (no `P` or `slack` terms). -/
public theorem airom_saltedKEMCPARealUniform_zero_advice_le
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen 0) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAUniformGame pkGen A) : ℝ) ≤
      (Game.succProbability
        (airomGame (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCPARealUniform_le_owf (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCPARealGame, saltedKEMCPAUniformGame,
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM Explicit-Rejection IND$-CCA Bound** (no `P` or `slack`). -/
public theorem airom_saltedKEMCCARealUniform_zero_advice_le {q : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen 0) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAUniformGame pkGen f q A) : ℝ) ≤
      2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (airomGame (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCCARealUniform_le_owf (q := q) (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCCARealGame, saltedKEMCCAUniformGame,
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM Explicit-Rejection IND-CCA Bound** (no `P` or `slack`). -/
public theorem airom_saltedKEMCCARealIdeal_zero_advice_le {q : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen 0) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAIdealGame pkGen f q A) : ℝ) ≤
      2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        2 * (Game.succProbability
          (airomGame (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCCARealIdeal_le_owf (q := q) (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCCARealGame, saltedKEMCCAIdealGame,
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    Nat.cast_zero, zero_div, zero_add] using h

end PureROM

/-! ### Asymptotic `AI-ROM` Security Lifts -/

section Asymptotic

variable {Salt PK X State : ℕ → Type} {kLen S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]

private theorem zero_advice_owf_le {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) (v₀ : D → M) {e : ℝ≥0}
    (h : ∀ (O : BitFixingOracle D M P) (σ : BitString 0),
      Game.succProbability (bfromGame O exp (A.online σ)) ≤ e) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ (e : ℝ) := by
  rw [airomGame_zero_advice_eq_bfromGame (P := P) exp A v₀ (fun _ => false)]
  exact NNReal.coe_le_coe.mpr (h ⟨∅, Nat.zero_le P, v₀⟩ fun _ => false)

/-- **Asymptotic `AI-ROM` IND-CPA Reduction Lift** over the polynomial-factor bit-fixing budget
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`. -/
public theorem negligible_airom_saltedKEMCPARealIdeal_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hT : PolynomiallyBounded T)
    (hSX : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCPAAdversary (Salt n) (PK n) (X n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment (pkGen n) (fun pk => f n pk))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCPARealGame (pkGen n) (f n) (A n))
        (saltedKEMCPAIdealGame (pkGen n) (f n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => T n + 1) (c := 1)
    (by fun_prop) (fun _ => Nat.succ_pos _) hSX hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedKEMCPARealIdeal_le_owf O (pkGen n) (f n) B) (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      airom_saltedKEMCPARealIdeal_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)

/-- **Asymptotic `AI-ROM` IND$-CPA Reduction Lift** (real vs. uniform `(ct, K)`). -/
public theorem negligible_airom_saltedKEMCPARealUniform_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hT : PolynomiallyBounded T)
    (hSX : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCPAAdversary (Salt n) (PK n) (X n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment (pkGen n) (fun pk => f n pk))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCPARealGame (pkGen n) (f n) (A n))
        (saltedKEMCPAUniformGame (pkGen n) (A n)) := by
  simp_rw [← saltedKEMCPAIdealGame_eq_uniformGame (pkGen _) (f _)]
  exact negligible_airom_saltedKEMCPARealIdeal_of_owf_le pkGen f hT hSX hε A hA hOW

/-- **Asymptotic `AI-ROM` Explicit-Rejection IND$-CCA Reduction Lift** over the polynomial-factor
bit-fixing budget `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))`. -/
public theorem negligible_airom_saltedKEMCCARealUniform_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hkLen : Negligible fun n => ((2 : ℝ≥0) ^ kLen n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) (A n))
        (saltedKEMCCAUniformGame (pkGen n) (f n) (q n) (A n)) := by
  have hextra : Negligible fun n => 2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n := by
    have h2q : PolynomiallyBounded fun n => 2 * q n := (PolynomiallyBounded.const 2).mul hq
    simpa only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv] using
      hkLen.polynomiallyBounded_mul h2q
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 1) * (T n + 2))
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0))
    (ε := fun d n => 2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n + ε d n) (c := 1)
    (by fun_prop) (fun n => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    hSaltS (fun d => hextra.add (hε d)) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) s)
        (hO : ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 1) * (T n + 2)))) (σ : BitString s),
          Game.succProbability
            (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
              (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) An)
          (saltedKEMCCAUniformGame (pkGen n) (f n) (q n) An) : ℝ) ≤
          (1 : ℝ≥0) * ((2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n + ε d n : ℝ≥0) : ℝ) := by
      subst hs
      simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_one, one_mul] using
        (airom_saltedKEMCCARealUniform_zero_advice_le (pkGen n) (f n) An).trans
          (add_le_add le_rfl (zero_advice_owf_le _ An (fun _ _ => false) hO))
    exact hstep hS0 (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2)) :=
      Nat.succ_le_of_lt (by positivity)
    have hbd := airom_saltedKEMCCARealUniform_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)
    simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_one, one_mul, add_assoc] using hbd

/-- **Asymptotic `AI-ROM` Explicit-Rejection IND-CCA Reduction Lift** (real vs. ideal key). -/
public theorem negligible_airom_saltedKEMCCARealIdeal_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hkLen : Negligible fun n => ((2 : ℝ≥0) ^ kLen n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) (A n))
        (saltedKEMCCAIdealGame (pkGen n) (f n) (q n) (A n)) := by
  have hextra : Negligible fun n => (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n := by
    simpa only [div_eq_mul_inv] using hkLen.polynomiallyBounded_mul hq
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 1) * (T n + 2))
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0))
    (ε := fun d n => (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n + ε d n) (c := 2)
    (by fun_prop) (fun n => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    hSaltS (fun d => hextra.add (hε d)) (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) s)
        (hO : ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 1) * (T n + 2)))) (σ : BitString s),
          Game.succProbability
            (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
              (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) An)
          (saltedKEMCCAIdealGame (pkGen n) (f n) (q n) An) : ℝ) ≤
          (2 : ℝ≥0) * (((q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n + ε d n : ℝ≥0) : ℝ) := by
      subst hs
      simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast, NNReal.coe_pow, mul_add, mul_div_assoc] using
        (airom_saltedKEMCCARealIdeal_zero_advice_le (pkGen n) (f n) An).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (zero_advice_owf_le _ An (fun _ _ => false) hO) zero_le_two))
    exact hstep hS0 (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2)) :=
      Nat.succ_le_of_lt (by positivity)
    have hbd := airom_saltedKEMCCARealIdeal_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)
    simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast, NNReal.coe_pow, mul_add, mul_div_assoc, add_assoc] using hbd

end Asymptotic

end Cslib.Crypto.AIROM
