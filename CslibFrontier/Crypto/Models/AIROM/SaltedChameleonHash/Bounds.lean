/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Random-Oracle Chameleon Hash

Lifts the `(P, T)`-`BF-ROM` reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Reduction` through the bit-fixing
presampling engine (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le` and
`Cslib.Crypto.AIROM.airom_sqrt_of_two_mul_le`) to:

1. **Unconditional RO-collision bounds** (`airom_chRoColl_le`, `airom_chRoColl_le_two`,
   `airom_chRoColl_balanced_le`, `airom_chRoColl_zero_le`, `negligible_airom_chRoColl`) with no
   discrete-log assumption.
2. **Unconditional zero-RO-query (`T = 0`) full collision bounds** (`airom_chColl_zero_queries_le`,
   `airom_chColl_zero_queries_le_two`, `airom_chColl_zero_queries_balanced_le`), giving
   `P / |Salt| + 1 / q` in the `BF-ROM` with no DL term.
3. **Conditional full collision-resistance reduction steps** (`airom_chColl_le_of_dlog_le`,
   `airom_chColl_le_two_of_dlog_le`, `airom_chColl_balanced_of_dlog_le`,
   `airom_chColl_zero_le_of_dlog_le`, `negligible_airom_chColl_of_dlog_le`).

**Scope disclosure (intermediate reduction steps):** The `*_of_dlog_le` theorems fall short of
standalone computational DL security. Every such theorem assumes a bound (`hDlog` / `hDlogBound`)
directly on the proof-built trapdoor-free game `chDLGame` without an adversary efficiency class or
reduction efficiency certificate; standalone computational discrete-log collision resistance
remains open. Moreover, for `T >= 1`, `hDlogBound` requires `P n < q n - 1` (at `P n >= q n - 1`,
a bit-fixing oracle can embed a discrete-log lookup table indexed by `pk` on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_le_two`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_balanced_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chRoColl_zero_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.negligible_airom_chRoColl`: unconditional salted
  RO-collision bounds in `AI-ROM` and pure ROM (`S = 0`).
* `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_le_two`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_queries_balanced_le`: unconditional
  `T = 0` full collision-resistance bounds in `AI-ROM`.
* `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_le_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_le_two_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_balanced_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.airom_chColl_zero_le_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedChameleonHash.negligible_airom_chColl_of_dlog_le`: concrete (`1 <= P`,
  factor-2, balanced square-root, junk-free `S = 0` pure-ROM) and sharp `Filter.Eventually`
  `Negligible` reduction steps conditioned on `chDLGame`.
-/

namespace Cslib.Crypto.AIROM.SaltedChameleonHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Helper for Factor-2 Regime -/

private theorem exp_ch_le_two {S T P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {G Salt M : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  [Fact q.Prime]
  [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **Unconditional `AI-ROM` Salted RO-Collision Bound (`1 <= P`, `0 < slack`).** -/
public theorem airom_chRoColl_le {S T P : ℕ} (g : G) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (chRoCollGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (chRoCollExp g) (fun _ hB => isQueryBounded_chRoCollExp g hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_chRoColl_le g O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional `AI-ROM` Salted RO-Collision Bound (factor-2 regime).** -/
public theorem airom_chRoColl_le_two {S T P : ℕ} (g : G) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (chRoCollGame g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_ch_le_two hslack hregime
  exact (airom_chRoColl_le g A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Unconditional `AI-ROM` Salted RO-Collision Bound (balanced square-root regime).**
Optimizes the presampling budget via `Cslib.Crypto.AIROM.airom_sqrt_of_two_mul_le`. -/
public theorem airom_chRoColl_balanced_le {S T : ℕ} (g : G) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (chRoCollGame g A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (Fintype.card Salt : ℝ)) +
            1 / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_two_mul_le (by exact_mod_cast (Fintype.card_pos (α := Salt))) (by positivity)
    (by exact_mod_cast Game.succProbability_le_one _) (by positivity) fun P _ hnum =>
      airom_chRoColl_le_two g A hA hslack hnum

/-- **Unconditional Pure-ROM (`S = 0`) Salted RO-Collision Bound.** No `P` or `slack`. -/
public theorem airom_chRoColl_zero_le {T : ℕ} (g : G) (A : ChAdversary G Salt M q 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (chRoCollGame g A) : ℝ) ≤ ((T + 1 : ℝ) ^ 2) / (q : ℝ) := by
  rw [chRoCollGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_chRoColl_le (P := 0) g ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

/-- **Unconditional `T = 0` `AI-ROM` Full Collision Bound (`1 <= P`, `0 < slack`).** -/
public theorem airom_chColl_zero_queries_le {S P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * 2 / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold chCollGame
  simpa only [Nat.zero_add, Nat.cast_ofNat] using
    airom_to_bfrom_search_of_le (chCollExp g) (fun _ hB => isQueryBounded_chCollExp g hB)
      A hA hP hslack fun O σ => by
        rw [← Game.coe_succProbability]
        exact bfrom_chColl_zero_le g hg O (A.online σ) (hA.online_bounded σ)

/-- **Unconditional `T = 0` `AI-ROM` Full Collision Bound (factor-2 regime).** -/
public theorem airom_chColl_zero_queries_le_two {S P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * 2 ≤ (P : ℝ)) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ)) + (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_ch_le_two (S := S) (T := 0) (P := P) hslack (by simpa using hregime)
  exact (airom_chColl_zero_queries_le g hg A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by simpa using hexp) (by positivity)) le_rfl)

/-- **Unconditional `T = 0` `AI-ROM` Full Collision Bound (balanced square-root regime).** -/
public theorem airom_chColl_zero_queries_balanced_le {S : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * 2 / (Fintype.card Salt : ℝ)) +
            1 / (Fintype.card Salt : ℝ) + 1 / (q : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_two_mul_le (by exact_mod_cast (Fintype.card_pos (α := Salt))) (by positivity)
    (by exact_mod_cast Game.succProbability_le_one _) (by positivity) fun P _ hnum =>
      airom_chColl_zero_queries_le_two g hg A hA hslack hnum

/-- Intermediate reduction step (not a standalone computational DL security theorem): lifts
`bfrom_chColl_le_of_dlog_le` through bit-fixing presampling for any `1 <= P` and `0 < slack`,
assuming `hDlog` directly on the proof-built game `chDLGame`. Computational DL collision resistance
remains open; for `T >= 1`, `hDlog` requires `P < q - 1`. -/
public theorem airom_chColl_le_of_dlog_le {S T P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hDlog : ∀ (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P) (σ : BitString S),
      (Game.succProbability (chDLGame g O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (chCollExp g) (fun _ hB => isQueryBounded_chCollExp g hB)
    A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_chColl_le_of_dlog_le g hg O (A.online σ) (hA.online_bounded σ) (hDlog O σ)

/-- Intermediate reduction step (not a standalone computational DL security theorem): specializes
`airom_chColl_le_of_dlog_le` to `(S + slack) * (T + 2) <= P` (factor-2 regime). For `T >= 1`,
`hDlog` requires `P < q - 1`. -/
public theorem airom_chColl_le_two_of_dlog_le {S T P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ))
    (hDlog : ∀ (O : BitFixingOracle (Salt × (G × M)) (ZMod q) P) (σ : BitString S),
      (Game.succProbability (chDLGame g O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_ch_le_two hslack hregime
  have hε : 0 ≤ eps_dlog := le_trans (NNReal.coe_nonneg _)
    (hDlog ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_chColl_le_of_dlog_le g hg A hA hP hslack hDlog).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- Intermediate reduction step (not a standalone computational DL security theorem): balanced
square-root `AI-ROM` regime requiring `hDlog` only at the single balanced budget
`P = max 1 (ceil (sqrt ((S + slack) * (T + 2) * |Salt|)))` (never universally over all `P`). -/
public theorem airom_chColl_balanced_of_dlog_le {S T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q S)
    (hA : A.IsQueryBounded T) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hDlog : ∀ (O : BitFixingOracle (Salt × (G × M)) (ZMod q)
        (max 1 (Nat.ceil (Real.sqrt
          (((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) * (Fintype.card Salt : ℝ))))))
      (σ : BitString S),
      (Game.succProbability (chDLGame g O (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      2 * (Real.sqrt (((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (Fintype.card Salt : ℝ)) +
            1 / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog) +
        (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ eps_dlog := le_trans (NNReal.coe_nonneg _)
    (hDlog ⟨∅, Nat.zero_le _, fun _ => 0⟩ (fun _ => false))
  set num : ℝ := ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ)
  set SK : ℝ := (Fintype.card Salt : ℝ)
  have hSK : 0 < SK := Nat.cast_pos.mpr (Fintype.card_pos (α := Salt))
  have hnum : 0 ≤ num := by positivity
  by_cases hbig : SK ≤ num
  · have h1 : (1 : ℝ) ≤ Real.sqrt (num / SK) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      exact (one_le_div hSK).mpr hbig
    have hle1 : (Game.succProbability (chCollGame g A) : ℝ) ≤ 1 := by
      exact_mod_cast Game.succProbability_le_one _
    have hnn : 0 ≤ 1 / SK + ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog := by positivity
    linarith [Real.rpow_nonneg zero_le_two (-slack)]
  · push Not at hbig
    set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
    have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
      rw [show (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) by simp [P]]
      exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
        (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
      refine (div_le_div_of_nonneg_right hP_le hSK.le).trans_eq ?_
      rw [add_div, Real.sqrt_div hnum, Real.sqrt_mul hnum]
      field_simp [(Real.sqrt_pos.mpr hSK).ne', hSK.ne']
      rw [mul_add, mul_left_comm, Real.mul_self_sqrt hSK.le, mul_one]
    have hregime : num ≤ (P : ℝ) :=
      ((Real.le_sqrt hnum (by positivity)).mpr (by nlinarith)).trans hP_ge
    linarith [airom_chColl_le_two_of_dlog_le g hg A hA hslack hregime hDlog]

/-- Intermediate reduction step (not a standalone computational DL security theorem): junk-free
pure-ROM (`S = 0`) specialization with no presampling budget `P` or failure `slack`, conditioned
directly on `chDLGame` against the empty bit-fixing oracle. -/
public theorem airom_chColl_zero_le_of_dlog_le {T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (A : ChAdversary G Salt M q 0)
    (hA : A.IsQueryBounded T) {eps_dlog : ℝ}
    (hDlog : (Game.succProbability
      (chDLGame g ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (chCollGame g A) : ℝ) ≤
      ((T + 1 : ℝ) ^ 2) / (q : ℝ) + eps_dlog := by
  rw [chCollGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_chColl_le_of_dlog_le (P := 0) g hg ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0) hDlog
  simpa only [Nat.cast_zero, zero_div, zero_add] using h

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {G Salt M : ℕ → Type} {q : ℕ → ℕ}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  [∀ n, Fact (q n).Prime]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Unconditional Asymptotic `AI-ROM` Salted RO-Collision Resistance.**
Exact positive sufficient hypotheses: `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`,
eventually `2 ^ n <= |Salt n|`, and eventually `2 ^ n <= q n` (no size assumptions on `G n` or
`M n`). -/
public theorem negligible_airom_chRoColl {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (g : ∀ n, G n)
    (A : ∀ n, ChAdversary (G n) (Salt n) (M n) (q n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (chRoCollGame (g n) (A n))) := by
  let polyQ : ℕ → ℕ := fun n => (T n + 1) * (T n + 1)
  let polyE : ℕ → ℕ := fun n => (n + 1) * (T n + 2) + polyQ n
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hpolyE : PolynomiallyBounded polyE := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (chRoCollGame (g n) (A n)) : ℝ) ≤
        2 * (((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyE n : ℝ) / (2 : ℝ) ^ n) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hq] with n hSaltn hqn
    set P : ℕ := (S n + (n + 1)) * (T n + 2)
    have hb := airom_chRoColl_le_two (P := P) (g n) (A n) (hA n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      (le_of_eq (by
        simp only [P]
        push_cast
        ring))
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hq' : (2 : ℝ) ^ n ≤ (q n : ℝ) := by exact_mod_cast hqn
    have hPsplit : (P : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      calc (P : ℝ) / (Fintype.card (Salt n) : ℝ)
          = ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
              (((n + 1) * (T n + 2) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
            simp only [P]
            push_cast
            ring
        _ ≤ _ := by gcongr
    have hQsplit : ((T n + 1 : ℝ) ^ 2) / (q n : ℝ) ≤ (polyQ n : ℝ) / (2 : ℝ) ^ n := by
      have hsq : ((T n + 1 : ℝ) ^ 2) = (polyQ n : ℝ) := by
        simp only [polyQ]
        push_cast
        ring
      rw [hsq]
      gcongr
    have hEeq : (((n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n + (polyQ n : ℝ) / (2 : ℝ) ^ n =
        (polyE n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyE, Nat.cast_add]
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

/-- Intermediate reduction step (not a standalone computational DL security theorem): deduces
negligible salted chameleon-hash collision probability from a negligible `Filter.Eventually` upper
bound `hDlogBound` assumed directly on `chDLGame` at `P n = (S n + n + 1) * (T n + 2)`.

Exact positive sufficient hypotheses: `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`,
eventually `2 ^ n <= |Salt n|`, eventually `2 ^ n <= q n`, `Negligible eps_dlog`, and eventually
`hDlogBound` (no size bounds needed on `G n` or `M n`). For `T n >= 1`, `hDlogBound` requires
`P n < q n - 1`. -/
public theorem negligible_airom_chColl_of_dlog_le {S T : ℕ → ℕ} {eps_dlog : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hq : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ q n)
    (hDlog : Negligible eps_dlog)
    (g : ∀ n, G n) (hg : ∀ n, Function.Injective fun k : ZMod (q n) => k • g n)
    (A : ∀ n, ChAdversary (G n) (Salt n) (M n) (q n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDlogBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × (G n × M n)) (ZMod (q n)) ((S n + (n + 1)) * (T n + 2)))
        (σ : BitString (S n)),
        (Game.succProbability (chDLGame (g n) O ((A n).online σ)) : ℝ) ≤ (eps_dlog n : ℝ)) :
    Negligible (fun n => Game.succProbability (chCollGame (g n) (A n))) := by
  let polyQ : ℕ → ℕ := fun n => (T n + 1) * (T n + 1)
  let polyE : ℕ → ℕ := fun n => (n + 1) * (T n + 2) + polyQ n
  have hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  have hpolyE : PolynomiallyBounded polyE := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (chCollGame (g n) (A n)) : ℝ) ≤
        2 * (((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyE n : ℝ) / (2 : ℝ) ^ n + (eps_dlog n : ℝ)) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hq, hDlogBound] with n hSaltn hqn hDlogn
    set P : ℕ := (S n + (n + 1)) * (T n + 2)
    have hb := airom_chColl_le_two_of_dlog_le (P := P) (g n) (hg n) (A n) (hA n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      (le_of_eq (by
        simp only [P]
        push_cast
        ring)) hDlogn
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hq' : (2 : ℝ) ^ n ≤ (q n : ℝ) := by exact_mod_cast hqn
    have hPsplit : (P : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      calc (P : ℝ) / (Fintype.card (Salt n) : ℝ)
          = ((T n + 2 : ℕ) : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
              (((n + 1) * (T n + 2) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
            simp only [P]
            push_cast
            ring
        _ ≤ _ := by gcongr
    have hQsplit : ((T n + 1 : ℝ) ^ 2) / (q n : ℝ) ≤ (polyQ n : ℝ) / (2 : ℝ) ^ n := by
      have hsq : ((T n + 1 : ℝ) ^ 2) = (polyQ n : ℝ) := by
        simp only [polyQ]
        push_cast
        ring
      rw [hsq]
      gcongr
    have hEeq : (((n + 1) * (T n + 2) : ℕ) : ℝ) / (2 : ℝ) ^ n + (polyQ n : ℝ) / (2 : ℝ) ^ n =
        (polyE n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyE, Nat.cast_add]
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    linarith
  negligible eventually hle

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem injective_smul_one_zmod (p : ℕ) :
    Function.Injective fun k : ZMod p => k • (1 : ZMod p) := by
  intro x y h
  simpa [smul_eq_mul] using h

/-- Closed `T = 1` concrete `BF-ROM` witness on `ZMod 257` (`P = 4`, `Salt = BitString 8`,
`M = Bool`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × (ZMod 257 × Bool)) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : ChOnline (ZMod 257) (BitString 8) Bool 257 :=
      fun _ => pure ⟨false, true, 0, 0⟩
    (Game.succProbability (bfromGame O (chCollExp (1 : ZMod 257)) B) : ℝ) < 1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  have h := bfrom_chColl_le_of_dlog_le (P := 4) (T := 1) (1 : ZMod 257)
    (injective_smul_one_zmod 257) O B (fun _ => .pure _ 1) (eps_dlog := 0)
    (by
      dsimp only [B]
      rw [succProbability_chDLGame_const_zero]
      simp)
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hSalt] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` factor-2 witness on `ZMod 257` (`S = 4`, `T = 1`,
`P = 24 < 256`, `slack = 4`, `Salt = BitString 16`, `M = Bool`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ChAdversary (ZMod 257) (BitString 16) Bool 257 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure ⟨false, true, 0, 0⟩ }
    (Game.succProbability (chCollGame (1 : ZMod 257) A) : ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_chColl_le_two_of_dlog_le (S := 4) (T := 1) (P := 24)
    (slack := 4) (eps_dlog := 0) (1 : ZMod 257) (injective_smul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) (by norm_num) fun O σ => by
      dsimp only [A]
      rw [succProbability_chDLGame_const_zero]
      simp
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` balanced square-root witness on `ZMod 257` (`S = 4`,
`T = 1`, `slack = 4`, `Salt = BitString 16`, `M = Bool`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ChAdversary (ZMod 257) (BitString 16) Bool 257 4 :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure ⟨false, true, 0, 0⟩ }
    (Game.succProbability (chCollGame (1 : ZMod 257) A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_chColl_balanced_of_dlog_le (S := 4) (T := 1) (slack := 4) (eps_dlog := 0)
    (1 : ZMod 257) (injective_smul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by norm_num) fun O σ => by
      dsimp only [A]
      rw [succProbability_chDLGame_const_zero]
      simp
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hsqrt : Real.sqrt (((4 : ℝ) + 4) * ((1 + 2 : ℕ) : ℝ) / (2 ^ 16 : ℝ)) ≤ 1 / 32 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · norm_num
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, h2pow] at h
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on `ZMod 257` (`Salt = BitString 8`, `M = Bool`,
proving `<= 4 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : ChAdversary (ZMod 257) (BitString 8) Bool 257 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure ⟨false, true, 0, 0⟩ }
    (Game.succProbability (chCollGame (1 : ZMod 257) A) : ℝ) ≤ 4 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_chColl_zero_le_of_dlog_le (T := 1) (eps_dlog := 0) (1 : ZMod 257)
    (injective_smul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (by
      dsimp only [A]
      rw [succProbability_chDLGame_const_zero]
      simp)
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness on a prime-order family `ZMod (p n)`
with `max 4 (2 ^ n) <= p n`, `Salt n = BitString n`, `M n = Bool`, `S n = n`, `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let A (n : ℕ) : ChAdversary (ZMod (p n)) (BitString n) Bool (p n) n :=
      { preprocess := fun _ _ => false
        online := fun _ _ => pure ⟨false, true, 0, 0⟩ }
    Negligible (fun n => Game.succProbability (chCollGame (1 : ZMod (p n)) (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  refine negligible_airom_chColl_of_dlog_le (eps_dlog := fun _ => 0)
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall hpGe) (by simp)
    (fun _ => (1 : ZMod _)) (fun n => injective_smul_one_zmod (p n)) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O σ => by
      dsimp only [A]
      rw [succProbability_chDLGame_const_zero])

end Cslib.Crypto.AIROM.SaltedChameleonHash
