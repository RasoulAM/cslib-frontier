/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Reduction
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Presampling Reduction Steps for Salted Threshold Signatures

Lifts the `(P, T)`-`BF-ROM` zero-loss threshold reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Reduction` through the bit-fixing presampling
engine (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM` bounds,
junk-free `S = 0` pure-ROM corollaries (via `airomGame_zero_advice_eq_bfromGame`), and sharp
asymptotic `Filter.Eventually` `Negligible` reduction steps for adaptive `EUF-CMA` and key-only
`EUF-KOA` salted `t`-out-of-`n` threshold signatures against any static corrupt coalition `I` of
`< t` signers (`I subseteq J`, `J.card = params.threshold`).

**Scope disclosure (intermediate reduction steps):** These theorems fall short of standalone
computational co-CDH EUF-CMA/EUF-KOA security. Every theorem assumes a bound (`hCdh` /
`hCdhBound`) directly on the proof-built Bellare-Rogaway threshold co-CDH target game
(`saltedThreshCDHGame` / `saltedThreshKoaCDHGame`), which embeds `saltedThreshSimLoop` and
`saltedThreshPlantOracle` for a computationally unbounded `AIROMAdversary` without an adversary
efficiency class or reduction efficiency certificate; standalone computational co-CDH security of
salted threshold BLS remains open. Moreover, for `T >= 1`, `hCdhBound` requires `P n < |G0 n|` (at
`P n >= |G0 n|`, a bit-fixing oracle can embed precomputed discrete-log / co-CDH tables on an
auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThresh_zero_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM adaptive threshold `EUF-CMA` reduction steps.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.airom_saltedThreshKoa_zero_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM key-only (`EUF-KOA`) reduction steps.
* `Cslib.Crypto.AIROM.SaltedThresholdSig.negligible_airom_saltedThresh_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdSig.negligible_airom_saltedThreshKoa_of_cdh_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` reduction steps (requiring only polynomially bounded
  `q`, `T`, negligible `S n / |Salt n|`, eventually `2 ^ n <= |Salt n|`, eventually
  `2 ^ n <= |G0 n|`, and negligible `eps_cdh`, with no size assumptions on `Party n`, `G1 n`,
  `Gt n`, or `M n`).
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdSig

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Threshold Reduction Steps -/

section ConcreteAIROM

variable {F Party G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_saltedThresh_le`, lifts the `(P, T)`-`BF-ROM` adaptive threshold `EUF-CMA` reduction
through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hCdh` directly on the
proof-built `saltedThreshCDHGame` (no adversary efficiency class or reduction efficiency
certificate). Computational co-CDH threshold EUF-CMA security remains open; for `T >= 1`, `hCdh`
requires `P < |G0|`. -/
public theorem airom_saltedThresh_le_of_cdh_le {S q T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshAdversary F Party G₁ Salt M G₀ State params I S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedThreshCDHGame params I J hIJ g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedThreshGame params I pair g₁ q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card G₀ : ℝ) +
            (((q + 1) * (2 * T) : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedThreshExp params I pair g₁ q)
    (fun _ hB => isQueryBounded_saltedThreshExp params I pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedThresh_le params I J hIJ hJ g₀ hg₀ pair g₁ hpair O (A.online σ)
          (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_saltedThresh_le_of_cdh_le` to `(S + slack) * (q + 1) * (T + 1) <= P`, assuming `hCdh`
directly on `saltedThreshCDHGame`. Computational co-CDH threshold EUF-CMA security remains open;
for `T >= 1`, `hCdh` requires `P < |G0|`. -/
public theorem airom_saltedThresh_le_two_of_cdh_le {S q T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshAdversary F Party G₁ Salt M G₀ State params I S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedThreshCDHGame params I J hIJ g₀ g₁ q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedThreshGame params I pair g₁ q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            1 / (Fintype.card G₀ : ℝ) +
            (((q + 1) * (2 * T) : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T))
    hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedThresh_le_of_cdh_le params I J hIJ hJ g₀ hg₀ pair g₁ hpair A hA hP hslack
      hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Intermediate reduction step (not a standalone computational security theorem): pure-ROM
(`S = 0`) salted threshold `EUF-CMA` specialization with no presampling budget `P` or failure
`slack`, routed directly through `airomGame_zero_advice_eq_bfromGame` and
`BitFixingOracle.toPMF_empty_eq_uniformOracle`, conditioned directly on `saltedThreshCDHGame`
against the empty bit-fixing oracle. -/
public theorem airom_saltedThresh_zero_le_of_cdh_le {q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshAdversary F Party G₁ Salt M G₀ State params I 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedThreshCDHGame params I J hIJ g₀ g₁ q T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedThreshGame params I pair g₁ q A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (((q + 1) * (2 * T) : ℕ) : ℝ) * eps_cdh := by
  rw [saltedThreshGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedThresh_le (P := 0) (q := q) params I J hIJ hJ g₀ hg₀ pair g₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hnn : (0 : ℝ) ≤ (((q + 1) * (2 * T) : ℕ) : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hCdh hnn
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

/-- Intermediate reduction step (not a standalone computational security theorem): after
`bfrom_saltedThreshKoa_le`, lifts the `(P, T)`-`BF-ROM` key-only (`EUF-KOA`) threshold reduction
through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hCdh` directly on
`saltedThreshKoaCDHGame`. Computational co-CDH threshold EUF-KOA security remains open; for
`T >= 1`, `hCdh` requires `P < |G0|`. -/
public theorem airom_saltedThreshKoa_le_of_cdh_le {S T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshKoaAdversary F Party G₁ Salt M G₀ params I S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedThreshKoaGame params I pair g₁ A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedThreshKoaExp params I pair g₁)
    (fun _ hB => isQueryBounded_saltedThreshKoaExp params I pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedThreshKoa_le params I J hIJ hJ g₀ hg₀ pair g₁ hpair O (A.online σ)
          (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem): specializes
`airom_saltedThreshKoa_le_of_cdh_le` to `(S + slack) * (T + 1) <= P`, assuming `hCdh` directly on
`saltedThreshKoaCDHGame`. Computational co-CDH threshold EUF-KOA security remains open; for
`T >= 1`, `hCdh` requires `P < |G0|`. -/
public theorem airom_saltedThreshKoa_le_two_of_cdh_le {S T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshKoaAdversary F Party G₁ Salt M G₀ params I S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedThreshKoaGame params I pair g₁ A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedThreshKoa_le_of_cdh_le params I J hIJ hJ g₀ hg₀ pair g₁ hpair A hA hP hslack
      hCdh).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Intermediate reduction step (not a standalone computational security theorem): pure-ROM
(`S = 0`) salted threshold `EUF-KOA` specialization with no presampling budget `P` or failure
`slack`, conditioned directly on `saltedThreshKoaCDHGame` against the empty bit-fixing oracle. -/
public theorem airom_saltedThreshKoa_zero_le_of_cdh_le {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (A : SaltedThreshKoaAdversary F Party G₁ Salt M G₀ params I 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedThreshKoaCDHGame params I J hIJ g₀ g₁ T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedThreshKoaGame params I pair g₁ A) : ℝ) ≤
      1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh := by
  rw [saltedThreshKoaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedThreshKoa_le (P := 0) params I J hIJ hJ g₀ hg₀ pair g₁ hpair
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hCdh (by positivity : (0 : ℝ) ≤ (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F Party G₀ G₁ Gₜ Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
  [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Intermediate reduction step (not a standalone computational security theorem): after
`airom_saltedThresh_le_two_of_cdh_le`, deduces negligible adaptive threshold `EUF-CMA` forgery
probability from a negligible `Filter.Eventually` upper bound `hCdhBound` assumed directly on
`saltedThreshCDHGame` at `P n = (S n + n + 1) * (q n + 1) * (T n + 1)` (no adversary efficiency
class or reduction efficiency witness; computational co-CDH threshold security remains open).

Exact positive sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, eventually `2 ^ n <= |Salt n|`, eventually `2 ^ n <= |G0 n|`,
`Negligible eps_cdh`, and eventually `hCdhBound` (no size bounds needed on `Party n`, `G1 n`,
`Gt n`, or `M n`). For `T n >= 1`, `hCdhBound` requires `P n < |G0 n|`. -/
public theorem negligible_airom_saltedThresh_of_cdh_le {S q T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, SaltedThreshAdversary (F n) (Party n) (G₁ n) (Salt n) (M n) (G₀ n) (State n)
      (params n) (I n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (G₀ n) ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedThreshCDHGame (params n) (I n) (J n) (hIJ n) (g₀ n) (g₁ n)
          (q n) (T n) O ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedThreshGame (params n) (I n) (pair n) (g₁ n) (q n) (A n))) := by
  have hCdh2 : Negligible (fun n => 2 * eps_cdh n) := by
    have hle : ∀ n, 2 * eps_cdh n ≤ 2 * eps_cdh n := fun _ => le_rfl
    negligible using hle
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := G₀) (S := S)
    (polyQ := fun n => (q n + 1) * (T n + 1)) ((hq.add (.const 1)).mul (hT.add (.const 1)))
    hSaltS hSalt hG₀ hCdh2 ?_
  filter_upwards [hCdhBound] with n hCdhn
  have hb := airom_saltedThresh_le_two_of_cdh_le (params n) (I n) (J n) (hIJ n) (hJ n) (g₀ n)
    (hg₀ n) (pair n) (g₁ n) (hpair n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ)) hCdhn
  have ht3 : (((q n + 1) * (2 * T n) : ℕ) : ℝ) * (eps_cdh n : ℝ) ≤
      (((q n + 1) * (T n + 1) : ℕ) : ℝ) * ((2 * eps_cdh n : ℝ≥0) : ℝ) := by
    have hnat : (q n + 1) * (2 * T n) ≤ 2 * ((q n + 1) * (T n + 1)) := by
      calc (q n + 1) * (2 * T n) = 2 * ((q n + 1) * T n) := by ring
        _ ≤ 2 * ((q n + 1) * (T n + 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q n + 1) (Nat.le_succ _))
    have hcast : (((q n + 1) * (2 * T n) : ℕ) : ℝ) ≤ (2 * ((q n + 1) * (T n + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hcast (NNReal.coe_nonneg (eps_cdh n))
    push_cast at hmul ⊢
    linarith
  linarith

/-- Intermediate reduction step (not a standalone computational security theorem): after
`airom_saltedThreshKoa_le_two_of_cdh_le`, deduces negligible key-only (`EUF-KOA`) threshold
forgery probability from a negligible `Filter.Eventually` upper bound `hCdhBound` on
`saltedThreshKoaCDHGame` at `P n = (S n + n + 1) * (T n + 1)`.

Exact positive sufficient hypotheses: `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`,
eventually `2 ^ n <= |Salt n|`, eventually `2 ^ n <= |G0 n|`, `Negligible eps_cdh`, and eventually
`hCdhBound`. For `T n >= 1`, `hCdhBound` requires `P n < |G0 n|`. -/
public theorem negligible_airom_saltedThreshKoa_of_cdh_le {S T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (A : ∀ n, SaltedThreshKoaAdversary (F n) (Party n) (G₁ n) (Salt n) (M n) (G₀ n)
      (params n) (I n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × M n) (G₀ n) ((S n + (n + 1)) * (T n + 1)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedThreshKoaCDHGame (params n) (I n) (J n) (hIJ n) (g₀ n) (g₁ n)
          (T n) O ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedThreshKoaGame (params n) (I n) (pair n) (g₁ n) (A n))) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := G₀) (S := S)
    (polyQ := fun n => T n + 1) (hT.add (.const 1)) hSaltS hSalt hG₀ hCdh ?_
  filter_upwards [hCdhBound] with n hCdhn
  have hb := airom_saltedThreshKoa_le_two_of_cdh_le (params n) (I n) (J n) (hIJ n) (hJ n) (g₀ n)
    (hg₀ n) (pair n) (g₁ n) (hpair n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ)) hCdhn
  have ht3 : (T n : ℝ) * (eps_cdh n : ℝ) ≤ ((T n + 1 : ℕ) : ℝ) * (eps_cdh n : ℝ) := by
    gcongr
    exact Nat.le_succ _
  linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private theorem injective_mul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Injective fun σ : ZMod p => LinearMap.mul (ZMod p) (ZMod p) σ 1 := by
  intro x y h
  simpa using h

/-- Closed `T = 1` concrete `BF-ROM` witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`, `P = 4`,
`q = 1`, `T = 1`, `Salt = BitString 8`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (BitString 8 × Unit) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedThreshOnline (ZMod 257) (Fin 3) (ZMod 257) (BitString 8) Unit (ZMod 257) Unit
        params I :=
      fun _ => pure (.forge () ⟨fun _ => false, 0⟩)
    (Game.succProbability (bfromGame O
      (saltedThreshExp params I (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 1) B) : ℝ) <
      1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I O B
  have h := bfrom_saltedThresh_le (P := 4) (q := 1) (T := 1) params I I (Finset.Subset.refl I) rfl
    (1 : ZMod 257) (bijective_smul_one_zmod 257) (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) (injective_mul_one_zmod 257) O B fun _ => .pure _ 1
  rw [succProbability_saltedThreshCDHGame_const Nat.one_pos] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  rw [hSalt, hZ] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`, `S = 4`,
`q = 1`, `T = 1`, `P = 32 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedThreshAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 16) Unit (ZMod 257) Unit
        params I 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () ⟨fun _ => false, 0⟩) }
    (Game.succProbability
      (saltedThreshGame params I (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 1 A) : ℝ) <
      1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I A
  have h := airom_saltedThresh_le_two_of_cdh_le (S := 4) (q := 1) (T := 1) (P := 32)
    (slack := 4) (eps_cdh := 1 / 257) params I I (Finset.Subset.refl I) rfl (1 : ZMod 257)
    (bijective_smul_one_zmod 257) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257)
    (injective_mul_one_zmod 257) A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_saltedThreshCDHGame_const Nat.one_pos params I I
        (Finset.Subset.refl I) (1 : ZMod 257) (1 : ZMod 257) O () (fun _ => false) 0).le.trans_eq ?_
      rw [ZMod.card 257]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, h2pow] at h
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`, `q = 1`,
`T = 1`, proving `<= 5 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedThreshAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 8) Unit (ZMod 257) Unit
        params I 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (.forge () ⟨fun _ => false, 0⟩) }
    (Game.succProbability
      (saltedThreshGame params I (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 1 A) : ℝ) ≤
      5 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I A
  have h := airom_saltedThresh_zero_le_of_cdh_le (q := 1) (T := 1) (eps_cdh := 1 / 257)
    params I I (Finset.Subset.refl I) rfl (1 : ZMod 257) (bijective_smul_one_zmod 257)
    (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) (injective_mul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) <|
      (succProbability_saltedThreshCDHGame_const Nat.one_pos params I I (Finset.Subset.refl I)
        (1 : ZMod 257) (1 : ZMod 257) ⟨∅, le_rfl, fun _ => 0⟩ () (fun _ => false) 0).le.trans_eq (by
        rw [ZMod.card 257]
        norm_num)
  rw [ZMod.card 257] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedThresh_of_cdh_le` on a 2-out-of-3 prime-order family `ZMod (p n)` with
`max 4 (2 ^ n) <= p n`, `Salt n = BitString n`, `S n = n`, `q n = n`, `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let params : ∀ n, Shamir.Params (ZMod (p n)) (Fin 3) := fun n =>
      Shamir.zmodShamirParams (t := 1) (k := 3) (p := p n) (by decide)
        (lt_of_lt_of_le (by decide : 3 < 4)
          ((le_max_left 4 (2 ^ n)).trans
            (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1))
    let I : Finset (Fin 3) := {0}
    let A (n : ℕ) : SaltedThreshAdversary (ZMod (p n)) (Fin 3) (ZMod (p n)) (BitString n) Unit
        (ZMod (p n)) Unit (params n) I n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure (.forge () ⟨fun _ => false, 0⟩) }
    Negligible (fun n => Game.succProbability
      (saltedThreshGame (params n) I (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
        (1 : ZMod (p n)) n (A n))) := by
  intro p params I A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedThresh_of_cdh_le
    (eps_cdh := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => (ZMod.card (p n)).symm ▸ hpGe n) hCdh params
    (fun _ => I) (fun _ => I) (fun _ => Finset.Subset.refl I) (fun _ => rfl)
    (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n))
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun _ => (1 : ZMod _))
    (fun n => injective_mul_one_zmod (p n)) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => by
      refine (succProbability_saltedThreshCDHGame_const Nat.one_pos (params n) I I
        (Finset.Subset.refl I) (1 : ZMod (p n)) (1 : ZMod (p n)) O ()
        (fun _ => false) 0).le.trans ?_
      rw [ZMod.card (p n)]
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      push_cast
      gcongr)

end Cslib.Crypto.AIROM.SaltedThresholdSig
