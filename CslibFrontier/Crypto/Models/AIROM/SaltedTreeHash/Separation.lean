/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Preimage
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Tree-Hash Preprocessing Breaks, Separations, and Non-Vacuity Witnesses

This module constructs zero-oracle-query preprocessing adversaries against the unsalted
(`K = Unit`) depth-`d` domain-separated salted binary tree hash for both collision resistance
(for `1 <= d`, `1 < |X|`, `|X|^4 <= 2 ^ S`, probability `1`) and random-target preimage
resistance (for `d = 0`, `|X -> X| <= 2 ^ S`, probability at least
`1 - (1 - 1 / |X|) ^ |X| >= 1 / 2`).

Combining these lower bounds with `airom_saltedTreeColl_le_two` and
`airom_saltedTreePreimg_le_two`, we prove concrete salted-vs-unsalted separation witnesses
(`>= 1 / 2` unsalted vs `< 1 / 4` salted), together with closed non-vacuity and boundary
examples strictly below `1` exercising `T >= 1`, `P = 0`, `T = 0`, and `d = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTreeHash.unsaltedTreeCollAdversary`: zero-query preprocessing
  collision adversary against the unsalted (`K = Unit`) depth-`d` tree hash.
* `Cslib.Crypto.AIROM.SaltedTreeHash.unsaltedTreePreimgAdversary`: zero-query preprocessing
  preimage adversary against the unsalted (`K = Unit`) depth-`0` tree hash.

## Main results

* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_unsaltedTreeCollAdversary`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.succProbability_unsaltedTreeColl_eq_one`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.salted_vs_unsalted_treeColl_separation`: exact
  probability-`1` unsalted collision break and concrete separation (`= 1` vs `< 1 / 4` at
  `d = 1`, `X = BitString 9`, `K = BitString 12`, `S = 36`, `T = 0`).
* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_unsaltedTreePreimgAdversary`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.succProbability_unsaltedTreePreimg_ge`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.salted_vs_unsalted_treePreimg_separation`: unsalted
  preimage lower bound and concrete separation (`>= 1 / 2` vs `< 1 / 4` at `d = 0`,
  `X = BitString 6`, `K = BitString 12`, `S = 384`, `T = 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedTreeHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Collision-Resistance Separation -/

section UnsaltedCollision

variable {X : Type}

private noncomputable def unsaltedCollEmb [Fintype X] {S : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    ((X × X) × (X × X)) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedNodeColl [Nonempty X] (H : Unit × TreeInput X → X) :
    (X × X) × (X × X) :=
  open scoped Classical in
  if h : ∃ p : (X × X) × (X × X), p.1 ≠ p.2 ∧
      H ((), .node p.1.1 p.1.2) = H ((), .node p.2.1 p.2.2) then
    Classical.choose h
  else Classical.arbitrary _

private def mkCollMsg {d : ℕ} (x₀ : X) (p : X × X) : Fin (2 ^ d) → X :=
  fun i => if i.val = 0 then p.1 else if i.val = 1 then p.2 else x₀

private def mkCollOutput {d : ℕ} (x₀ : X) (p : (X × X) × (X × X)) : TreeCollOutput d X where
  msg₁ := mkCollMsg x₀ p.1
  msg₂ := mkCollMsg x₀ p.2

private theorem treeHash_mkCollMsg_eq {d : ℕ} (hd : 1 ≤ d) (H : Unit × TreeInput X → X)
    (x₀ : X) {p : (X × X) × (X × X)}
    (hcol : H ((), .node p.1.1 p.1.2) = H ((), .node p.2.1 p.2.2)) :
    treeHash H () (mkCollMsg (d := d) x₀ p.1) = treeHash H () (mkCollMsg (d := d) x₀ p.2) := by
  have hnode (level pos : ℕ) (h1 : 1 ≤ level) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
      merkleNode d (nodeCombine H ()) (mkCollMsg x₀ p.1) level pos hle hpos =
        merkleNode d (nodeCombine H ()) (mkCollMsg x₀ p.2) level pos hle hpos := by
    induction level generalizing pos with
    | zero => omega
    | succ l ih =>
      by_cases hl : l = 0
      · subst hl
        by_cases hp : pos = 0
        · subst hp
          simpa [merkleNode, nodeCombine, mkCollMsg] using hcol
        · have hne0 : 2 * pos ≠ 0 := by omega
          have hne1 : 2 * pos ≠ 1 := by omega
          simp [merkleNode, nodeCombine, mkCollMsg, hne0, hne1]
      · have hL : 2 * pos < 2 ^ (d - l) := by
          have := two_mul_lt_pow_sub hle hpos
          omega
        have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
        simp only [merkleNode, nodeCombine]
        rw [ih (2 * pos) (by omega) (by omega) hL, ih (2 * pos + 1) (by omega) (by omega) hR]
  unfold treeHash merkleTreeRoot
  exact congrArg (fun r => H ((), .root r)) (hnode d 0 hd (Nat.le_refl d) (by simp))

/-- Zero-query preprocessing adversary against unsalted (`K = Unit`) depth-`d` tree-hash collision
resistance: stores a colliding pair of internal-node inputs `(u, v)` and outputs the two
corresponding `2 ^ d`-block messages padded with a fixed block. -/
public noncomputable def unsaltedTreeCollAdversary [Fintype X] [Nonempty X] {S d : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    AIROMAdversary (Unit × TreeInput X) X S Unit (TreeCollOutput d X) where
  preprocess H := unsaltedCollEmb hS (unsaltedNodeColl H)
  online σ _ := pure (mkCollOutput (Classical.arbitrary X) (Function.invFun (unsaltedCollEmb hS) σ))

/-- `unsaltedTreeCollAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedTreeCollAdversary [Fintype X] [Nonempty X] {S d : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    (unsaltedTreeCollAdversary (d := d) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted tree-hash collision break.** Without salt (`K = Unit`), whenever `1 <= d`,
`1 < |X|`, and `|(X x X) x (X x X)| <= 2 ^ S`, the zero-query `unsaltedTreeCollAdversary` finds
a tree-hash collision with probability `1`. -/
public theorem succProbability_unsaltedTreeColl_eq_one [Fintype X] [Nonempty X] [DecidableEq X]
    {S d : ℕ} (hd : 1 ≤ d) (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S)
    (hX : 1 < Fintype.card X) :
    Game.succProbability (saltedTreeCollGame d (unsaltedTreeCollAdversary hS)) = 1 := by
  classical
  have hlt : Fintype.card X < Fintype.card (X × X) := by
    rw [Fintype.card_prod]
    nlinarith
  have hgame : saltedTreeCollGame d (unsaltedTreeCollAdversary hS) = PMF.pure true := by
    unfold saltedTreeCollGame airomGame saltedTreeCollExp unsaltedTreeCollAdversary
    simp only [run_bind, run_sample, run_treeHashEvalM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    obtain ⟨p₁, p₂, hpne, hH⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun p : X × X => H ((), .node p.1 p.2)) hlt
    have hex : ∃ p : (X × X) × (X × X), p.1 ≠ p.2 ∧
        H ((), .node p.1.1 p.1.2) = H ((), .node p.2.1 p.2.2) := ⟨(p₁, p₂), hpne, hH⟩
    have hprop : (unsaltedNodeColl H).1 ≠ (unsaltedNodeColl H).2 ∧
        H ((), .node (unsaltedNodeColl H).1.1 (unsaltedNodeColl H).1.2) =
          H ((), .node (unsaltedNodeColl H).2.1 (unsaltedNodeColl H).2.2) := by
      unfold unsaltedNodeColl
      rw [dite_eq_left hex]
      exact Classical.choose_spec hex
    rw [Function.leftInverse_invFun (unsaltedCollEmb hS).injective]
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hmsg : mkCollMsg (d := d) (Classical.arbitrary X) (unsaltedNodeColl H).1 ≠
        mkCollMsg (d := d) (Classical.arbitrary X) (unsaltedNodeColl H).2 := fun heq => by
      have h0 : (unsaltedNodeColl H).1.1 = (unsaltedNodeColl H).2.1 := by
        simpa [mkCollMsg] using congrFun heq ⟨0, by omega⟩
      have h1 : (unsaltedNodeColl H).1.2 = (unsaltedNodeColl H).2.2 := by
        simpa [mkCollMsg] using congrFun heq ⟨1, by omega⟩
      exact hprop.1 (Prod.ext h0 h1)
    have hhash := treeHash_mkCollMsg_eq hd H (Classical.arbitrary X) hprop.2
    simp only [mkCollOutput, hmsg, ne_eq, not_false_eq_true, true_and]
    exact congrArg PMF.pure (decide_eq_true hhash)
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Tree-Hash Collision Separation.** At depth `d = 1`, `X = BitString 9`,
`S = 36`, and `T = 0` online oracle queries: the unsalted (`K = Unit`) zero-query adversary finds
a collision with probability `1` (`>= 1 / 2`), whereas every `(36, 0)`-`AI-ROM` adversary against
the salted tree hash with `K = BitString 12` succeeds with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_treeColl_separation :
    (∃ (hS : Fintype.card ((BitString 9 × BitString 9) × (BitString 9 × BitString 9)) ≤ 2 ^ 36),
      (unsaltedTreeCollAdversary (d := 1) hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedTreeCollGame 1 (unsaltedTreeCollAdversary hS)) = 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedTreeCollGame 1 (unsaltedTreeCollAdversary hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × TreeInput (BitString 9)) (BitString 9) 36
        (BitString 12) (TreeCollOutput 1 (BitString 9))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTreeCollGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS :
        Fintype.card ((BitString 9 × BitString 9) × (BitString 9 × BitString 9)) ≤ 2 ^ 36 := by
      simp [BitString]
    have hX : 1 < Fintype.card (BitString 9) := by simp [BitString]
    have h1 := succProbability_unsaltedTreeColl_eq_one (d := 1) (le_refl 1) hS hX
    exact ⟨hS, isQueryBounded_unsaltedTreeCollAdversary hS, h1, by
      rw [h1]
      norm_num⟩
  · intro A hA
    have h := airom_saltedTreeColl_le_two (T := 0) (d := 1) (P := 160) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hK_card : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hX_card : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, hX_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end UnsaltedCollision

/-! ### Unsalted Preimage-Resistance Separation -/

section UnsaltedPreimage

variable {X : Type}

private noncomputable def unsaltedPreimgEmb [Fintype X] [DecidableEq X] {S : ℕ}
    (hS : Fintype.card (X → X) ≤ 2 ^ S) : (X → X) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedPreimgTable [Nonempty X] (H : Unit × TreeInput X → X) : X → X :=
  open scoped Classical in
  fun y =>
    if h : ∃ x : X, H ((), .root x) = y then Classical.choose h else Classical.arbitrary X

/-- Zero-query preprocessing adversary against unsalted (`K = Unit`) depth-`0` tree-hash preimage
resistance: stores a lookup table mapping each target `y : X` to a preimage under
`x |-> H ((), .root x)` whenever one exists. -/
public noncomputable def unsaltedTreePreimgAdversary [Fintype X] [Nonempty X] [DecidableEq X]
    {S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × TreeInput X) X S (Unit × X) (Fin (2 ^ 0) → X) where
  preprocess H := unsaltedPreimgEmb hS (unsaltedPreimgTable H)
  online σ c := pure (fun _ => Function.invFun (unsaltedPreimgEmb hS) σ c.2)

/-- `unsaltedTreePreimgAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedTreePreimgAdversary [Fintype X] [Nonempty X] [DecidableEq X]
    {S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    (unsaltedTreePreimgAdversary hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted tree-hash preimage break.** Without salt (`K = Unit`), at depth `d = 0`, whenever
`|X -> X| <= 2 ^ S`, the zero-query `unsaltedTreePreimgAdversary` inverts a uniform target with
probability at least `1 - (1 - 1 / |X|) ^ |X|`. -/
public theorem succProbability_unsaltedTreePreimg_ge [Fintype X] [Nonempty X] [DecidableEq X]
    {S : ℕ} (hS : Fintype.card (X → X) ≤ 2 ^ S) :
    1 - (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X ≤
      (Game.succProbability (saltedTreePreimgGame 0 (unsaltedTreePreimgAdversary hS)) : ℝ) := by
  classical
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let e : X ↪ Unit × TreeInput X :=
    ⟨fun x => ((), .root x), fun _ _ h => TreeInput.root.inj (Prod.mk.inj h).2⟩
  have hinner (H : Unit × TreeInput X → X) :
      (Fintype.card X : ℝ)⁻¹ * ∑ y : X, (if ∃ x : X, H (e x) = y then (1 : ℝ) else 0) ≤
        Pr[(saltedTreePreimgExp 0 ((unsaltedTreePreimgAdversary hS).online
          ((unsaltedTreePreimgAdversary hS).preprocess H))).run fun x => pure (H x)] := by
    simp only [saltedTreePreimgExp, unsaltedTreePreimgAdversary, run_bind, run_sample,
      run_treeHashEvalM, run_pure, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      treeHash_zero]
    rw [Function.leftInverse_invFun (unsaltedPreimgEmb hS).injective, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases h : ∃ x : X, H (e x) = y
    · have h' : ∃ x : X, H ((), .root x) = y := h
      have hspec := Classical.choose_spec h'
      simp [unsaltedPreimgTable, h, h', hspec]
    · simp only [ite_eq_right h, PMF.pure_apply]
      exact ENNReal.toReal_nonneg
  have hsum :
      ∑ H : Unit × TreeInput X → X, (uniformOracle (Unit × TreeInput X) X H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ y : X, (if ∃ x : X, H (e x) = y then (1 : ℝ) else 0)) =
        1 - (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpull (y : X) :
        ∑ H : Unit × TreeInput X → X, (uniformOracle (Unit × TreeInput X) X H).toReal *
            ((Fintype.card X : ℝ)⁻¹ * (if ∃ x : X, H (e x) = y then (1 : ℝ) else 0)) =
          (Fintype.card X : ℝ)⁻¹ *
            (1 - (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X) := by
      rw [← prob_uniformOracle_exists_eq e y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun H _ => by ring
    simp_rw [hpull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hX.ne', one_mul]
  rw [← hsum, Game.coe_succProbability, saltedTreePreimgGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hinner H) ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Tree-Hash Preimage Separation.** At depth `d = 0`, `X = BitString 6`,
`S = 384`, and `T = 0` online oracle queries: the unsalted (`K = Unit`) zero-query adversary finds
a preimage with probability at least `1 / 2`, whereas every `(384, 0)`-`AI-ROM` adversary against
the salted tree hash with `K = BitString 12` succeeds with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_treePreimg_separation :
    (∃ (hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384),
      (unsaltedTreePreimgAdversary hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedTreePreimgGame 0 (unsaltedTreePreimgAdversary hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × TreeInput (BitString 6)) (BitString 6) 384
        (BitString 12 × BitString 6) (Fin (2 ^ 0) → BitString 6)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedTreePreimgGame 0 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 6 → BitString 6) ≤ 2 ^ 384 := by
      rw [Fintype.card_fun, show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString], ← pow_mul,
        show 6 * 2 ^ 6 = 384 by norm_num]
    refine ⟨hS, isQueryBounded_unsaltedTreePreimgAdversary hS, ?_⟩
    have hpre := succProbability_unsaltedTreePreimg_ge hS
    have hpow : (1 - 1 / (Fintype.card (BitString 6) : ℝ)) ^ Fintype.card (BitString 6) ≤
        1 / 2 := by
      refine one_sub_pow_le_half ?_ (by simp [BitString])
      rw [show Fintype.card (BitString 6) = 2 ^ 6 by simp [BitString]]
      norm_num
    linarith
  · intro A hA
    have h := airom_saltedTreePreimg_le_two (T := 0) (d := 0) (P := 388) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hK_card : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hX_card : Fintype.card (BitString 6) = 2 ^ 6 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, hX_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end UnsaltedPreimage

/-! ### Non-Vacuity and Boundary Witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 1 × TreeInput (Fin 4)) (Fin 4) 0)
      (saltedTreeCollExp 0)
      fun _ => pure ⟨fun _ => 0, fun _ => 1⟩) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedTreeColl_le _ _ fun _ => .pure _ 0).trans_eq (by
    simp only [Nat.cast_zero, zero_div, zero_add, Fintype.card_fin, Nat.cast_ofNat, pow_zero]
    norm_num)

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 1 × TreeInput (Fin 4)) (Fin 4) 0)
      (saltedTreePreimgExp 0)
      fun _ => pure fun _ => 0) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedTreePreimg_le _ _ fun _ => .pure _ 0).trans_eq (by simp)

private example
    (A : AIROMAdversary (BitString 12 × TreeInput (BitString 9)) (BitString 9) 4
      (BitString 12) (TreeCollOutput 1 (BitString 9)))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedTreeCollGame 1 A) : ℝ) < 1 := by
  have h := airom_saltedTreeColl_le_two (T := 1) (d := 1) (P := 40) (slack := 4)
    A hA (by norm_num) (by norm_num)
  have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hX : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hK, hX, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

private example
    (A : AIROMAdversary (BitString 12 × TreeInput (BitString 9)) (BitString 9) 4
      (BitString 12 × BitString 9) (Fin (2 ^ 1) → BitString 9))
    (hA : A.IsQueryBounded 1) :
    (Game.succProbability (saltedTreePreimgGame 1 A) : ℝ) < 1 := by
  have h := airom_saltedTreePreimg_le_two (T := 1) (d := 1) (P := 24) (slack := 4)
    A hA (by norm_num) (by norm_num)
  have hK : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
  have hX : Fintype.card (BitString 9) = 2 ^ 9 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hK, hX, h2pow] at h
  exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM.SaltedTreeHash
