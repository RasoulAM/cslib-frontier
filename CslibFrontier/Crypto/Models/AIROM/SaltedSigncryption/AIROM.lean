/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Experiments
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Insider
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Outsider
import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pure-ROM (`S = 0`), Concrete `AI-ROM` Reduction Steps, and Unconditional `T = 0` Bounds

This module lifts the concrete `(P, T)`-`BF-ROM` outsider and insider bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Outsider` and
`CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Insider` to:

* **Junk-free Pure-ROM (`S = 0`) corollaries** with zero presampling parameters (`P`/`slack`):
  `rom_signcrypt_intCtxt_le_hit`, `rom_signcrypt_intCtxt_le_cdh`, `rom_signcrypt_indCpa_le_hit`,
  `rom_signcrypt_indCpa_le_cdh`, `rom_signcrypt_indCca_le_hit`, `rom_signcrypt_indCca_le_cdh`,
  `rom_signcrypt_insiderRealIdeal_le_hit`, `rom_signcrypt_insiderRealIdeal_le_cdh`,
  `rom_signcrypt_insiderLR_le_hit`, `rom_signcrypt_insiderLR_le_cdh`.
* **Concrete `AI-ROM` presampling reduction steps** (valid for every `1 <= P` and `0 < slack`):
  `airom_signcrypt_intCtxt_le_of_hit_le`, `airom_signcrypt_intCtxt_le_of_cdh_le`,
  `airom_signcrypt_indCpa_le_of_hit_le`, `airom_signcrypt_indCpa_le_of_cdh_le`,
  `airom_signcrypt_indCca_le_of_hit_le`, `airom_signcrypt_indCca_le_of_cdh_le`,
  `airom_signcrypt_insiderRealIdeal_le_of_hit_le`,
  `airom_signcrypt_insiderRealIdeal_le_of_cdh_le`, `airom_signcrypt_insiderLR_le_of_hit_le`,
  `airom_signcrypt_insiderLR_le_of_cdh_le`.
* **Unconditional `T = 0` balanced square-root `AI-ROM` bounds** reusing
  `SaltedSlice.airom_sqrt_of_two_mul_le` and `SaltedSlice.airom_sqrt_of_exp_le` (no CDH assumption):
  `airom_signcrypt_intCtxt_zeroQuery_le`, `airom_signcrypt_indCca_zeroQuery_le`,
  `airom_signcrypt_insiderLR_zeroQuery_le`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Junk-Free Pure-ROM (`S = 0`) Corollaries -/

section PureROM

variable {Salt G State : Type} {q n qOps T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **Pure-ROM (`S = 0`) Outsider `INT-CTXT` Bound** (hitting form, free of `P`/`slack`). -/
public theorem rom_signcrypt_intCtxt_le_hit
    {g : G} (A : SigncryptAdversary Salt G State n 0) :
    (Game.succProbability (signcryptIntCtxtGame q g qOps A) : ℝ) ≤
      (Game.succProbability (airomGame (signcryptIntCtxtHitExperiment q g qOps) A) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptIntCtxtGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  exact bfrom_signcrypt_intCtxt_le_hit_zero (qOps := qOps) O₀ g (A.online fun _ => false)

/-- **Pure-ROM (`S = 0`) Outsider `INT-CTXT` Bound** (single-guess CDH form). -/
public theorem rom_signcrypt_intCtxt_le_cdh
    {g : G} (A : SigncryptAdversary Salt G State n 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (signcryptIntCtxtGame q g qOps A) : ℝ) ≤
      ((qOps * T : ℕ) : ℝ) *
          (Game.succProbability (airomGame (signcryptIntCtxtCdhExperiment q g qOps T) A) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  have h1 := rom_signcrypt_intCtxt_le_hit (q := q) (qOps := qOps) (g := g) A
  have h2 := succProbability_signcryptIntCtxtHit_le_cdh (q := q) (qOps := qOps) O₀ g
    (hA.online_bounded fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)] at h2
  linarith

/-- **Pure-ROM (`S = 0`) Outsider `IND$-CPA` Bound** (hitting form). -/
public theorem rom_signcrypt_indCpa_le_hit
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) 0
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool)) :
    (Game.advantage (signcryptCpaRealGame q g qOps A) (signcryptCpaIdealGame q g qOps A) : ℝ) ≤
      (Game.succProbability (airomGame (signcryptCpaHitExperiment q g qOps) A) : ℝ) +
        ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptCpaRealGame, signcryptCpaIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  simpa only [O₀, Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_indCpa_le_hit (qOps := qOps) O₀ hgen (A.online fun _ => false)

/-- **Pure-ROM (`S = 0`) Outsider `IND$-CPA` Bound** (single-guess CDH form). -/
public theorem rom_signcrypt_indCpa_le_cdh
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) 0
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) :
    (Game.advantage (signcryptCpaRealGame q g qOps A) (signcryptCpaIdealGame q g qOps A) : ℝ) ≤
      (((qOps + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (airomGame (signcryptCpaCdhExperiment q g qOps T) A) : ℝ) +
        ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptCpaRealGame, signcryptCpaIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  simpa only [O₀, Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_indCpa_le_cdh (qOps := qOps) O₀ hgen (hA.online_bounded fun _ => false)

/-- **Pure-ROM (`S = 0`) Outsider `IND-CCA` Bound** (hitting form). -/
public theorem rom_signcrypt_indCca_le_hit
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n 0) :
    (Game.advantage (signcryptCcaRealGame q g qOps A) (signcryptCcaIdealGame q g qOps A) : ℝ) ≤
      (Game.succProbability (airomGame (signcryptCcaHitExperiment q g qOps) A) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptCcaRealGame, signcryptCcaIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  simpa only [O₀, Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_indCca_le_hit (qOps := qOps) O₀ hgen (A.online fun _ => false)

/-- **Pure-ROM (`S = 0`) Outsider `IND-CCA` Bound** (single-guess CDH form). -/
public theorem rom_signcrypt_indCca_le_cdh
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (signcryptCcaRealGame q g qOps A) (signcryptCcaIdealGame q g qOps A) : ℝ) ≤
      (((qOps + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (airomGame (signcryptCcaCdhExperiment q g qOps T) A) : ℝ) +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptCcaRealGame, signcryptCcaIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  simpa only [O₀, Nat.cast_zero, zero_div, zero_add] using
    bfrom_signcrypt_indCca_le_cdh (qOps := qOps) O₀ hgen (hA.online_bounded fun _ => false)

/-- **Pure-ROM (`S = 0`) Insider-Sender Real-vs-Ideal Bound** (hitting form). -/
public theorem rom_signcrypt_insiderRealIdeal_le_hit
    {g : G} (A : SigncryptInsiderAdversary Salt G State (BitString n) q n 0) :
    (Game.advantage (signcryptInsiderRealGame q g A) (signcryptInsiderIdealGame q g A) : ℝ) ≤
      (Game.succProbability (airomGame (signcryptInsiderHitExperiment q g) A) : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptInsiderRealGame, signcryptInsiderIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  exact bfrom_signcrypt_insiderRealIdeal_le_hit_zero O₀ g (A.online fun _ => false)

/-- **Pure-ROM (`S = 0`) Insider-Sender Real-vs-Ideal Bound** (single-guess CDH form). -/
public theorem rom_signcrypt_insiderRealIdeal_le_cdh
    {g : G} (A : SigncryptInsiderAdversary Salt G State (BitString n) q n 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (signcryptInsiderRealGame q g A) (signcryptInsiderIdealGame q g A) : ℝ) ≤
      ((2 * T : ℕ) : ℝ) *
        (Game.succProbability (airomGame (signcryptInsiderCdhExperiment q g T) A) : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  have h1 := rom_signcrypt_insiderRealIdeal_le_hit (q := q) (g := g) A
  have h2 := succProbability_signcryptInsiderHit_le_cdh (q := q) O₀ g
    (hA.online_bounded fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)] at h2
  linarith

/-- **Pure-ROM (`S = 0`) Insider-Sender Left-vs-Right `IND-CPA` Bound** (hitting form). -/
public theorem rom_signcrypt_insiderLR_le_hit
    {g : G} (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n 0) :
    (Game.advantage (signcryptInsiderLRGame q g false A)
      (signcryptInsiderLRGame q g true A) : ℝ) ≤
      2 * (Game.succProbability (airomGame (signcryptInsiderHitExperiment q g) A) : ℝ) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  rw [signcryptInsiderLRGame, signcryptInsiderLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)]
  exact bfrom_signcrypt_insiderLR_le_hit_zero O₀ g (A.online fun _ => false)

/-- **Pure-ROM (`S = 0`) Insider-Sender Left-vs-Right `IND-CPA` Bound** (single-guess CDH form). -/
public theorem rom_signcrypt_insiderLR_le_cdh
    {g : G} (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n 0)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (signcryptInsiderLRGame q g false A)
      (signcryptInsiderLRGame q g true A) : ℝ) ≤
      2 * (((2 * T : ℕ) : ℝ) *
        (Game.succProbability (airomGame (signcryptInsiderCdhExperiment q g T) A) : ℝ)) := by
  let v₀ : SigncryptDomain Salt G n → BitString n := fun _ _ => false
  let O₀ : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) 0 := ⟨∅, le_rfl, v₀⟩
  have h1 := rom_signcrypt_insiderLR_le_hit (q := q) (g := g) A
  have h2 := succProbability_signcryptInsiderHit_le_cdh (q := q) O₀ g
    (hA.online_bounded fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)] at h2
  linarith

end PureROM

/-! ### Concrete `AI-ROM` Presampling Reduction Steps -/

section ConcreteAIROM

variable {Salt G State : Type} {q n S qOps T P : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
blind static-DH hitting bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `INT-CTXT` bound. -/
public theorem airom_signcrypt_intCtxt_le_of_hit_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptIntCtxtHitExperiment q g qOps) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.succProbability (signcryptIntCtxtGame q g qOps A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((qOps * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε + (qOps : ℝ) / (2 ^ n : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (signcryptIntCtxtExperiment q g qOps)
    (fun _ hB => isQueryBounded_signcryptIntCtxtExperiment g hB)
    A hA hP hslack fun O σ => by
      have h1 := bfrom_signcrypt_intCtxt_le_hit (qOps := qOps) O hgen (A.online σ)
      have h2 := hHit O σ
      rw [Game.coe_succProbability] at h1
      linarith

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
single-guess CDH bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `INT-CTXT` bound. -/
public theorem airom_signcrypt_intCtxt_le_of_cdh_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptIntCtxtCdhExperiment q g qOps T) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.succProbability (signcryptIntCtxtGame q g qOps A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((qOps * (T + 2) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
            ((qOps * T : ℕ) : ℝ) * ε + (qOps : ℝ) / (2 ^ n : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_signcrypt_intCtxt_le_of_hit_le hgen A hA hP hslack fun O σ =>
    (succProbability_signcryptIntCtxtHit_le_cdh (q := q) (qOps := qOps) O g
      (hA.online_bounded σ)).trans (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
blind static-DH hitting bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `IND$-CPA` bound. -/
public theorem airom_signcrypt_indCpa_le_of_hit_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptCpaHitExperiment q g qOps) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.advantage (signcryptCpaRealGame q g qOps A) (signcryptCpaIdealGame q g qOps A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε +
        ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qOps + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (signcryptCpaRealExperiment q g qOps)
    (signcryptCpaIdealExperiment q g qOps)
    (fun _ hB =>
      isQueryBounded_signcryptCcaRealExperiment g (isQueryBounded_embedSigncryptCpaOnline hB))
    (fun _ hB =>
      isQueryBounded_signcryptCcaIdealExperiment g (isQueryBounded_embedSigncryptCpaOnline hB))
    A hA hP hslack fun O σ => by
      have h1 := bfrom_signcrypt_indCpa_le_hit (qOps := qOps) O hgen (A.online σ)
      have h2 := hHit O σ
      linarith

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
single-guess CDH bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `IND$-CPA` bound. -/
public theorem airom_signcrypt_indCpa_le_of_cdh_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptCpaCdhExperiment q g qOps T) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.advantage (signcryptCpaRealGame q g qOps A) (signcryptCpaIdealGame q g qOps A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (((qOps + 1) * T : ℕ) : ℝ) * ε + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qOps + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_signcrypt_indCpa_le_of_hit_le hgen A hA hP hslack fun O σ =>
    (succProbability_signcryptCpaHit_le_cdh (q := q) (qOps := qOps) O g
      (hA.online_bounded σ)).trans (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
blind static-DH hitting bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `IND-CCA` bound. -/
public theorem airom_signcrypt_indCca_le_of_hit_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptCcaHitExperiment q g qOps) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.advantage (signcryptCcaRealGame q g qOps A) (signcryptCcaIdealGame q g qOps A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qOps + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (signcryptCcaRealExperiment q g qOps)
    (signcryptCcaIdealExperiment q g qOps)
    (fun _ hB => isQueryBounded_signcryptCcaRealExperiment g hB)
    (fun _ hB => isQueryBounded_signcryptCcaIdealExperiment g hB)
    A hA hP hslack fun O σ => by
      have h1 := bfrom_signcrypt_indCca_le_hit (qOps := qOps) O hgen (A.online σ)
      have h2 := hHit O σ
      linarith

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
single-guess CDH bound `eps` to a concrete `(S, T)`-`AI-ROM` outsider `IND-CCA` bound. -/
public theorem airom_signcrypt_indCca_le_of_cdh_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptCcaCdhExperiment q g qOps T) (A.online σ)) :
        ℝ) ≤ ε) :
    (Game.advantage (signcryptCcaRealGame q g qOps A) (signcryptCcaIdealGame q g qOps A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        (((qOps + 1) * T : ℕ) : ℝ) * ε +
        (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((qOps + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_signcrypt_indCca_le_of_hit_le hgen A hA hP hslack fun O σ =>
    (succProbability_signcryptCcaHit_le_cdh (q := q) (qOps := qOps) O g
      (hA.online_bounded σ)).trans (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
blind ephemeral-DH hitting bound `eps` to a concrete `(S, T)`-`AI-ROM` insider-sender real-vs-ideal
bound. -/
public theorem airom_signcrypt_insiderRealIdeal_le_of_hit_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptInsiderAdversary Salt G State (BitString n) q n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (signcryptInsiderRealGame q g A) (signcryptInsiderIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (signcryptInsiderRealExperiment q g)
    (signcryptInsiderIdealExperiment q g)
    (fun _ hB => isQueryBounded_signcryptInsiderRealSelExperiment g id hB)
    (fun _ hB => (isQueryBounded_signcryptInsiderIdealExperiment g hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_signcrypt_insiderRealIdeal_le_hit O hgen (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
single-guess ephemeral-CDH bound `eps` to a concrete `(S, T)`-`AI-ROM` insider-sender real-vs-ideal
bound. -/
public theorem airom_signcrypt_insiderRealIdeal_le_of_cdh_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptInsiderAdversary Salt G State (BitString n) q n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptInsiderCdhExperiment q g T) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (signcryptInsiderRealGame q g A) (signcryptInsiderIdealGame q g A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        ((2 * T : ℕ) : ℝ) * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_signcrypt_insiderRealIdeal_le_of_hit_le hgen A hA hP hslack fun O σ =>
    (succProbability_signcryptInsiderHit_le_cdh (q := q) O g (hA.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
blind ephemeral-DH hitting bound `eps` to a concrete `(S, T)`-`AI-ROM` insider-sender left-vs-right
`IND-CPA` bound. -/
public theorem airom_signcrypt_insiderLR_le_of_hit_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptInsiderHitExperiment q g) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (signcryptInsiderLRGame q g false A)
      (signcryptInsiderLRGame q g true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (signcryptInsiderLRExperiment q g false)
    (signcryptInsiderLRExperiment q g true)
    (fun _ hB => isQueryBounded_signcryptInsiderRealSelExperiment g _ hB)
    (fun _ hB => isQueryBounded_signcryptInsiderRealSelExperiment g _ hB)
    A hA hP hslack fun O σ =>
      (bfrom_signcrypt_insiderLR_le_hit O hgen (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHit O σ) zero_le_two))

/-- Reduction step (not a standalone computational security theorem): lifts a uniform `BF-ROM`
single-guess ephemeral-CDH bound `eps` to a concrete `(S, T)`-`AI-ROM` insider-sender left-vs-right
`IND-CPA` bound. -/
public theorem airom_signcrypt_insiderLR_le_of_cdh_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SigncryptDomain Salt G n) (BitString n) P) (σ : BitString S),
      (Game.succProbability (bfromGame O (signcryptInsiderCdhExperiment q g T) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (signcryptInsiderLRGame q g false A)
      (signcryptInsiderLRGame q g true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (((2 * T : ℕ) : ℝ) * ε) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_signcrypt_insiderLR_le_of_hit_le hgen A hA hP hslack fun O σ =>
    (succProbability_signcryptInsiderHit_le_cdh (q := q) O g (hA.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

end ConcreteAIROM

/-! ### Unconditional Zero-Query (`T = 0`) Balanced Square-Root `AI-ROM` Bounds -/

section ZeroQueryUnconditional

variable {Salt G State : Type} {q n S qOps : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- **Unconditional Zero-Query `AI-ROM` Outsider `INT-CTXT` Bound.** Reuses
`SaltedSlice.airom_sqrt_of_two_mul_le` (no CDH assumption). -/
public theorem airom_signcrypt_intCtxt_zeroQuery_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (signcryptIntCtxtGame q g qOps A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * ((2 * qOps : ℕ) : ℝ) /
            ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)) +
          1 / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + (qOps : ℝ) / (2 ^ n : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hSpos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by
    have : 0 < Fintype.card Salt := Fintype.card_pos
    have : 0 < q := NeZero.pos q
    positivity
  refine airom_sqrt_of_two_mul_le hSpos (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity) fun P hP hreg => ?_
  have hstep := airom_signcrypt_intCtxt_le_of_hit_le (qOps := qOps) (P := P) (ε := 0)
    hgen A hA hP hslack fun O σ => by
      simp [succProbability_signcryptIntCtxtHit_eq_zero_of_zero_queries (q := q) (qOps := qOps)
        O g (hA.online_bounded σ)]
  have hexp : Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((qOps * (0 + 2) : ℕ) : ℝ) / (P : ℝ)) ≤
      2 := by
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
    refine (Real.exp_le_exp.mpr ((div_le_iff₀ hPpos).mpr ?_)).trans_eq (Real.exp_log two_pos)
    have hmul : ((S : ℝ) + slack) * ((qOps * (0 + 2) : ℕ) : ℝ) ≤ (P : ℝ) := by
      simpa [Nat.mul_comm] using hreg
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hnn : 0 ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + (qOps : ℝ) / (2 ^ n : ℝ) := by
    positivity
  rw [add_zero] at hstep
  nlinarith

/-- **Unconditional Zero-Query `AI-ROM` Outsider `IND-CCA` Bound.** Reuses
`SaltedSlice.airom_sqrt_of_exp_le` (no CDH assumption). -/
public theorem airom_signcrypt_indCca_zeroQuery_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptAdversary Salt G State n S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (signcryptCcaRealGame q g qOps A) (signcryptCcaIdealGame q g qOps A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((2 * (qOps + 1) : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)) +
        1 / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        ((qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hSpos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by
    have : 0 < Fintype.card Salt := Fintype.card_pos
    have : 0 < q := NeZero.pos q
    positivity
  refine airom_sqrt_of_exp_le hSpos (by positivity) fun P hP => ?_
  have h1 := airom_to_bfrom_distinguish_exp_of_le (signcryptCcaRealExperiment q g qOps)
    (signcryptCcaIdealExperiment q g qOps)
    (fun _ hB => isQueryBounded_signcryptCcaRealExperiment g hB)
    (fun _ hB => isQueryBounded_signcryptCcaIdealExperiment g hB)
    A hA hP hslack
    (ε := (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      ((qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ))) fun O σ => by
        have hb := bfrom_signcrypt_indCca_le_hit (qOps := qOps) O hgen (A.online σ)
        rw [succProbability_signcryptCcaHit_eq_zero_of_zero_queries (q := q) (qOps := qOps)
          O g (hA.online_bounded σ)] at hb
        simp only [NNReal.coe_zero, add_zero] at hb
        linarith
  have harg : Real.log 2 * ((S : ℝ) + slack) * (((qOps + 1) * (0 + 2) : ℕ) : ℝ) / (P : ℝ) =
      Real.log 2 * (((S : ℝ) + slack) * ((2 * (qOps + 1) : ℕ) : ℝ)) / (P : ℝ) := by
    push_cast
    ring
  rw [harg] at h1
  exact h1

/-- **Unconditional Zero-Query `AI-ROM` Insider-Sender Left-vs-Right Bound.** Reuses
`SaltedSlice.airom_sqrt_of_exp_le` (no CDH assumption). -/
public theorem airom_signcrypt_insiderLR_zeroQuery_le
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (signcryptInsiderLRGame q g false A)
      (signcryptInsiderLRGame q g true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * 2 /
          ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)) +
        1 / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) + (2 : ℝ) ^ (-slack) := by
  have hSpos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by
    have : 0 < Fintype.card Salt := Fintype.card_pos
    have : 0 < q := NeZero.pos q
    positivity
  unfold signcryptInsiderLRGame
  simpa only [add_zero] using airom_sqrt_of_exp_le (rest := 0) hSpos (by positivity) fun P hP => by
    have h1 := airom_to_bfrom_distinguish_exp_of_le (signcryptInsiderLRExperiment q g false)
      (signcryptInsiderLRExperiment q g true)
      (fun _ hB => isQueryBounded_signcryptInsiderRealSelExperiment g _ hB)
      (fun _ hB => isQueryBounded_signcryptInsiderRealSelExperiment g _ hB)
      A hA hP hslack (ε := (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)) fun O σ => by
        have hb := bfrom_signcrypt_insiderLR_le_hit O hgen (A.online σ)
        rw [succProbability_signcryptInsiderHit_eq_zero_of_zero_queries (q := q)
          O g (hA.online_bounded σ)] at hb
        simpa only [NNReal.coe_zero, mul_zero, add_zero] using hb
    have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * 0 + 2 : ℕ) : ℝ) / (P : ℝ) =
        Real.log 2 * (((S : ℝ) + slack) * 2) / (P : ℝ) := by
      push_cast
      ring
    rw [harg] at h1
    simpa only [add_zero] using h1

end ZeroQueryUnconditional

end Cslib.Crypto.AIROM
