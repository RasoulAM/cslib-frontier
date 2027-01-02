/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedWOTS.Bounds
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.NormNum

/-!
# Unsalted Preprocessing Forgery Attack and Salted Separation for WOTS

Without a per-key public salt (`Salt = Unit`), an offline preprocessing adversary knowing the
random oracle `H` can store a single preimage lookup table `X -> X` (via `tableEmb` from
`SaltedSlice`) inverting `H ((), 1, 0, .)` for the 1-bit Winternitz checksummed scheme
(`l1 = 1, l2 = 1, w = 2`, so `L = 2`). Online, receiving `pk = (pk 0, pk 1)`, it outputs the
forgery `(m* = 1, sig* = (pk 0, H((), 1, 0, .)^{-1}(pk 1)))` with zero random-oracle queries
(`T = 0`) and zero signing queries, succeeding with exact probability `1`.

In contrast, with a public salt `a <- BitString 12`, every `(384, 0)`-`AI-ROM` adversary against
salted WOTS on `X = BitString 6` achieves EUF-1-CMA forgery probability strictly below `1 / 4`.
-/

namespace Cslib.Crypto.AIROM.SaltedWOTS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- Parameter witness `l1 * (w - 1) < w ^ l2` for 1-bit Winternitz WOTS
(`l1 = 1, l2 = 1, w = 2`). -/
public theorem wots_1_1_2_hl : 1 * (2 - 1) < 2 ^ 1 := by decide

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) 1-bit Winternitz WOTS
(`l1 = 1, l2 = 1, w = 2`, `L = 2`): stores a preimage table `X -> X` for `H ((), 1, 0, .)` using
`tableEmb`, and forges on message `fun _ => 1` (encoding `(1, 0)`) with `(pk 0, preimg (pk 1))`. -/
public noncomputable def unsaltedWotsForgeAdversary {X State : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ}
    (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    AIROMAdversary (WotsDom Unit X 2 2) X S (WotsChallenge Unit X State 2)
      (WotsQuery (Fin 1 → Fin 2) X State 2) where
  preprocess H :=
    tableEmb hS fun y =>
      open scoped Classical in
      if h : ∃ x : X, H ((), (1 : Fin 2), (0 : Fin 2), x) = y then Classical.choose h
      else Classical.arbitrary X
  online σ c :=
    pure (.forge (fun _ => 1) fun i =>
      if i = 0 then c.pk 0 else Function.invFun (tableEmb hS) σ (c.pk 1))

/-- `unsaltedWotsForgeAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedWotsForgeAdversary {X State : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ}
    (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    (unsaltedWotsForgeAdversary (State := State) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted WOTS Forgery Break.** Without salt (`Salt = Unit`), whenever `|X -> X| <= 2 ^ S`,
`unsaltedWotsForgeAdversary` forges on `wotsEnc wots_1_1_2_hl` with exact probability `1` using
zero online random-oracle queries. -/
public theorem succProbability_unsaltedWotsForgeAdversary_eq_one {X State : Type}
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ}
    (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    Game.succProbability (wots1CmaGame (Salt := Unit) (State := State) (wotsEnc wots_1_1_2_hl)
      (unsaltedWotsForgeAdversary hS)) = 1 := by
  have hver (H : WotsDom Unit X 2 2 → X) (sk : Fin 2 → X) :
      wotsVerify (wotsEnc wots_1_1_2_hl) H () (wotsPk H () sk) (fun _ => 1)
        (fun i => if i = 0 then wotsPk H () sk 0
          else Function.invFun (tableEmb hS)
            (unsaltedWotsForgeAdversary (State := State) hS |>.preprocess H)
            (wotsPk H () sk 1)) = true := by
    simp only [wotsVerify, decide_eq_true_eq]
    intro i
    fin_cases i
    · have h0 : wotsEnc wots_1_1_2_hl (fun _ => 1) 0 = 1 := by decide
      simp [h0]
    · have h1 : wotsEnc wots_1_1_2_hl (fun _ => 1) 1 = 0 := by decide
      change wotsChain H () 1 (wotsEnc wots_1_1_2_hl (fun _ => 1) 1).val
        (2 - 1 - (wotsEnc wots_1_1_2_hl (fun _ => 1) 1).val)
        (if (1 : Fin 2) = 0 then wotsPk H () sk 0
          else Function.invFun (tableEmb hS)
            (unsaltedWotsForgeAdversary (State := State) hS |>.preprocess H)
            (wotsPk H () sk 1)) = wotsPk H () sk 1
      rw [h1]
      change H ((), 1, 0, Function.invFun (tableEmb hS) (tableEmb hS _) (wotsPk H () sk 1)) = _
      rw [Function.leftInverse_invFun (tableEmb hS).injective]
      have hex : ∃ x : X, H ((), (1 : Fin 2), (0 : Fin 2), x) = wotsPk H () sk 1 :=
        ⟨sk 1, by simp [wotsPk, wotsChain]⟩
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
  have hgame : wots1CmaGame (Salt := Unit) (State := State) (wotsEnc wots_1_1_2_hl)
      (unsaltedWotsForgeAdversary hS) = PMF.pure true := by
    unfold wots1CmaGame airomGame wots1CmaExp wots1CmaExpAux
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [unsaltedWotsForgeAdversary, run_wotsPkM, run_pure, pure_bind, ProbComp.eval_pure,
      PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, run_wotsVerifyM]
    exact congrArg PMF.pure (hver H sk)
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted WOTS Separation Witness.** For 1-bit Winternitz WOTS
(`l1 = 1, l2 = 1, w = 2, L = 2`) over `X = BitString 6` with advice `S = 384` and `T = 0` online
random-oracle queries: unsalted (`Salt = Unit`) WOTS is forged with probability `1` (hence
`>= 1 / 2`), whereas every `(384, 0)`-`AI-ROM` adversary against salted WOTS with
`Salt = BitString 12` achieves forgery probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_wots_separation :
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedWotsForgeAdversary (X := BitString 6) (State := Unit) hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (wots1CmaGame (Salt := Unit) (State := Unit) (wotsEnc wots_1_1_2_hl)
          (unsaltedWotsForgeAdversary hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (WotsDom (BitString 12) (BitString 6) 2 2) (BitString 6) 384
        (WotsChallenge (BitString 12) (BitString 6) State 2)
        (WotsQuery (Fin 1 → Fin 2) (BitString 6) State 2)),
      A.IsQueryBounded 0 →
      (Game.succProbability (wots1CmaGame (wotsEnc wots_1_1_2_hl) A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul, show 6 * 2 ^ 6 = 384 by decide]
    refine ⟨hS, isQueryBounded_unsaltedWotsForgeAdversary hS, ?_⟩
    rw [succProbability_unsaltedWotsForgeAdversary_eq_one hS]
    norm_num
  · intro State A hA
    have : Nontrivial (Fin 1 → Fin 2) := wotsMsg_nontrivial (by decide) (by decide)
    have h := airom_saltedWots_le_two (wotsEnc wots_1_1_2_hl)
      (fun _ _ hne => wotsEnc_incomparable wots_1_1_2_hl hne)
      (P := 2328) (slack := 4) A hA (by norm_num) (by norm_num)
    have hSalt : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hX : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, hX, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedWOTS
