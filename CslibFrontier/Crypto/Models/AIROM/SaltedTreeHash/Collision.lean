/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Tree-Hash Collision Resistance in the `BF-ROM` and `AI-ROM`

This module constructs a deterministic recursive collision extractor for the depth-`d`
domain-separated salted binary tree hash `treeHash` that makes at most `2 * (2 ^ d - 1)` oracle
queries and extracts a salt-`a` collision of `H : K x TreeInput X -> X` from any pair of
distinct `2 ^ d`-block messages with equal digest.

Reducing privately to `SaltedCollision.bfrom_saltedRoCollision_le`, we prove concrete
`(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision-resistance bounds valid at all boundaries
(`P = 0`, `T = 0`, `d = 0`), together with a sharp asymptotic `Negligible` corollary assuming
`Filter.Eventually` `2 ^ n <= |X n|` and `Negligible (S n / |K n|)` (with no redundant
`2 ^ n <= |K n|` assumption, handling `S n = 0` via the exact `P = 0` `BF-ROM` bound).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTreeHash.extractTreeCollision`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.extractTreeCollisionM`: pure and
  `2 * (2 ^ d - 1)`-query deterministic collision extractors.

## Main results

* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_extractTreeCollisionM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.run_extractTreeCollisionM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.extractTreeCollision_spec`: query bound, fixed-oracle
  agreement, and correctness of the deterministic collision extractor.
* `Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedTreeColl_le`: concrete `(P, T)`-`BF-ROM`
  collision bound `P / |K| + (T + 2 * 2 ^ d - 1)^2 / |X|`.
* `Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreeColl_le`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreeColl_le_two`: concrete `(S, T)`-`AI-ROM`
  bounds via bit-fixing presampling.
* `Cslib.Crypto.AIROM.SaltedTreeHash.negligible_airom_saltedTreeColl`: asymptotic `Negligible`
  collision resistance without a redundant `2 ^ n <= |K n|` hypothesis.
-/

namespace Cslib.Crypto.AIROM.SaltedTreeHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {K X : Type}

/-! ### Deterministic Recursive Tree Collision Extractor -/

private def extractNodeAux [DecidableEq X] {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) :
    (level pos : ℕ) → level ≤ d → pos < 2 ^ (d - level) →
      X × X × Option (TreeInput X × TreeInput X)
  | 0, pos, _, hpos => (m₁ ⟨pos, by simpa using hpos⟩, m₂ ⟨pos, by simpa using hpos⟩, none)
  | l + 1, pos, hle, hpos =>
    let hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    let hL : 2 * pos < 2 ^ (d - l) := Nat.lt_of_succ_lt hR
    let (l₁, l₂, fL) := extractNodeAux H a m₁ m₂ l (2 * pos) (by omega) hL
    let (r₁, r₂, fR) := extractNodeAux H a m₁ m₂ l (2 * pos + 1) (by omega) hR
    let y₁ := H (a, .node l₁ r₁)
    let y₂ := H (a, .node l₂ r₂)
    let found := match fL, fR with
      | some p, _ => some p
      | none, some p => some p
      | none, none =>
        if (l₁, r₁) ≠ (l₂, r₂) ∧ y₁ = y₂ then some (.node l₁ r₁, .node l₂ r₂) else none
    (y₁, y₂, found)

private noncomputable def extractNodeAuxM [DecidableEq X] {d : ℕ} (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) :
    (level pos : ℕ) → level ≤ d → pos < 2 ^ (d - level) →
      ProbOracleComp (fun _ : K × TreeInput X => X) (X × X × Option (TreeInput X × TreeInput X))
  | 0, pos, _, hpos => pure (m₁ ⟨pos, by simpa using hpos⟩, m₂ ⟨pos, by simpa using hpos⟩, none)
  | l + 1, pos, hle, hpos => do
    let hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    let hL : 2 * pos < 2 ^ (d - l) := Nat.lt_of_succ_lt hR
    let (l₁, l₂, fL) ← extractNodeAuxM a m₁ m₂ l (2 * pos) (by omega) hL
    let (r₁, r₂, fR) ← extractNodeAuxM a m₁ m₂ l (2 * pos + 1) (by omega) hR
    let y₁ ← ProbOracleComp.query (a, .node l₁ r₁)
    let y₂ ← ProbOracleComp.query (a, .node l₂ r₂)
    let found := match fL, fR with
      | some p, _ => some p
      | none, some p => some p
      | none, none =>
        if (l₁, r₁) ≠ (l₂, r₂) ∧ y₁ = y₂ then some (.node l₁ r₁, .node l₂ r₂) else none
    return (y₁, y₂, found)

private theorem isQueryBounded_extractNodeAuxM [DecidableEq X] {d : ℕ} (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) (level pos : ℕ) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
    (extractNodeAuxM a m₁ m₂ level pos hle hpos).IsQueryBounded (2 * (2 ^ level - 1)) := by
  induction level generalizing pos with
  | zero => exact .pure _ 0
  | succ l ih =>
    unfold extractNodeAuxM
    have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    have hL : 2 * pos < 2 ^ (d - l) := Nat.lt_of_succ_lt hR
    have hpow : 1 ≤ 2 ^ l := Nat.two_pow_pos l
    refine ((ih (2 * pos) (by omega) hL).bind fun pL =>
      (ih (2 * pos + 1) (by omega) hR).bind fun pR =>
        (IsQueryBounded.query (a, TreeInput.node pL.1 pR.1)).bind fun _ =>
          (IsQueryBounded.query (a, TreeInput.node pL.2.1 pR.2.1)).bind fun _ => .pure _ 0).mono ?_
    rw [Nat.pow_succ]
    omega

private theorem run_extractNodeAuxM [DecidableEq X] {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) (level pos : ℕ) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
    (extractNodeAuxM a m₁ m₂ level pos hle hpos).run (fun x => pure (H x)) =
      pure (extractNodeAux H a m₁ m₂ level pos hle hpos) := by
  induction level generalizing pos with
  | zero => simp [extractNodeAuxM, extractNodeAux]
  | succ l ih =>
    have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    have hL : 2 * pos < 2 ^ (d - l) := Nat.lt_of_succ_lt hR
    simp [extractNodeAuxM, extractNodeAux, ih (2 * pos) (by omega) hL,
      ih (2 * pos + 1) (by omega) hR]

private theorem extractNodeAux_spec [DecidableEq X] {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) (level pos : ℕ) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
    let st := extractNodeAux H a m₁ m₂ level pos hle hpos
    (st.1 = merkleNode d (nodeCombine H a) m₁ level pos hle hpos ∧
        st.2.1 = merkleNode d (nodeCombine H a) m₂ level pos hle hpos) ∧
      (∀ u v, st.2.2 = some (u, v) → u ≠ v ∧ H (a, u) = H (a, v)) ∧
      ((∃ i : Fin (2 ^ d),
          pos * 2 ^ level ≤ i.val ∧ i.val < (pos + 1) * 2 ^ level ∧ m₁ i ≠ m₂ i) →
        st.1 = st.2.1 → st.2.2.isSome) := by
  induction level generalizing pos with
  | zero =>
    refine ⟨by simp [extractNodeAux, merkleNode], fun _ _ h => by simp [extractNodeAux] at h,
      fun ⟨i, hlo, hhi, hne⟩ hsame => ?_⟩
    have hi : i = ⟨pos, by simpa using hpos⟩ := by
      ext
      dsimp only
      simp at hlo hhi
      omega
    exact absurd (by simpa [extractNodeAux, hi] using hsame) hne
  | succ l ih =>
    have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    have hL : 2 * pos < 2 ^ (d - l) := Nat.lt_of_succ_lt hR
    obtain ⟨⟨hl1, hl2⟩, hvl, hdl⟩ := ih (2 * pos) (by omega) hL
    obtain ⟨⟨hr1, hr2⟩, hvr, hdr⟩ := ih (2 * pos + 1) (by omega) hR
    dsimp only [extractNodeAux]
    set stL := extractNodeAux H a m₁ m₂ l (2 * pos) (by omega) hL
    set stR := extractNodeAux H a m₁ m₂ l (2 * pos + 1) (by omega) hR
    refine ⟨by simp [merkleNode, nodeCombine, hl1, hl2, hr1, hr2], ?_, ?_⟩
    · intro u v h
      rcases hfL : stL.2.2 with _ | p
      · rcases hfR : stR.2.2 with _ | p
        · simp only [hfL, hfR] at h
          split_ifs at h with hcond
          cases h
          exact ⟨fun he => hcond.1 (Prod.ext (TreeInput.node.inj he).1 (TreeInput.node.inj he).2),
            hcond.2⟩
        · simp only [hfL, hfR, Option.some.injEq] at h
          exact hvr u v (h ▸ hfR)
      · simp only [hfL, Option.some.injEq] at h
        exact hvl u v (h ▸ hfL)
    · intro ⟨i, hlo, hhi, hne⟩ hsame
      cases hfL : stL.2.2 with
      | some _ => rfl
      | none =>
        cases hfR : stR.2.2 with
        | some _ => rfl
        | none =>
          by_cases hpair : (stL.1, stR.1) = (stL.2.1, stR.2.1)
          · obtain ⟨hl, hr⟩ := Prod.mk.inj hpair
            have hstep : 2 ^ (l + 1) = 2 * 2 ^ l := Nat.pow_succ'
            by_cases hil : i.val < (2 * pos + 1) * 2 ^ l
            · exact absurd (hfL ▸ hdl ⟨i, by nlinarith, hil, hne⟩ hl) (by simp)
            · exact absurd (hfR ▸ hdr ⟨i, by omega, by nlinarith, hne⟩ hr) (by simp)
          · simp [hpair, hsame]

/-- Deterministic bottom-up collision extractor for two depth-`d` salted binary tree-hash
inputs `m₁, m₂ : Fin (2 ^ d) -> X`. -/
public def extractTreeCollision [DecidableEq X] {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) : Option (TreeInput X × TreeInput X) :=
  let (r₁, r₂, found) := extractNodeAux H a m₁ m₂ d 0 (Nat.le_refl d) (by simp)
  match found with
  | some p => some p
  | none => if r₁ ≠ r₂ then some (.root r₁, .root r₂) else none

/-- Oracle-program version of `extractTreeCollision`, making at most `2 * (2 ^ d - 1)` queries. -/
public noncomputable def extractTreeCollisionM [DecidableEq X] {d : ℕ} (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) :
    ProbOracleComp (fun _ : K × TreeInput X => X) (Option (TreeInput X × TreeInput X)) :=
  (fun (r₁, r₂, found) =>
    match found with
    | some p => some p
    | none => if r₁ ≠ r₂ then some (.root r₁, .root r₂) else none) <$>
      extractNodeAuxM a m₁ m₂ d 0 (Nat.le_refl d) (by simp)

/-- `extractTreeCollisionM` makes at most `2 * (2 ^ d - 1)` oracle queries. -/
public theorem isQueryBounded_extractTreeCollisionM [DecidableEq X] {d : ℕ} (a : K)
    (m₁ m₂ : Fin (2 ^ d) → X) :
    (extractTreeCollisionM a m₁ m₂).IsQueryBounded (2 * (2 ^ d - 1)) := by
  unfold extractTreeCollisionM
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_extractNodeAuxM a m₁ m₂ d 0 (Nat.le_refl d) (by simp))

/-- Running `extractTreeCollisionM` against a fixed oracle `H` deterministically returns
`extractTreeCollision`. -/
@[simp] public theorem run_extractTreeCollisionM [DecidableEq X] {d : ℕ}
    (H : K × TreeInput X → X) (a : K) (m₁ m₂ : Fin (2 ^ d) → X) :
    (extractTreeCollisionM a m₁ m₂).run (fun x => pure (H x)) =
      pure (extractTreeCollision H a m₁ m₂) := by
  simp [extractTreeCollisionM, extractTreeCollision, run_extractNodeAuxM]

/-- **Deterministic extractor correctness.** Any two distinct `2 ^ d`-block messages `m₁ != m₂`
with equal salted tree-hash digest yield a salt-`a` collision `u != v` with
`H (a, u) = H (a, v)`. -/
public theorem extractTreeCollision_spec [DecidableEq X] {d : ℕ} (H : K × TreeInput X → X)
    (a : K) {m₁ m₂ : Fin (2 ^ d) → X} (hne : m₁ ≠ m₂)
    (hhash : treeHash H a m₁ = treeHash H a m₂) :
    ∃ u v : TreeInput X,
      extractTreeCollision H a m₁ m₂ = some (u, v) ∧ u ≠ v ∧ H (a, u) = H (a, v) := by
  obtain ⟨⟨hr1, hr2⟩, hval, hdiff⟩ := extractNodeAux_spec H a m₁ m₂ d 0 (Nat.le_refl d) (by simp)
  set st := extractNodeAux H a m₁ m₂ d 0 (Nat.le_refl d) (by simp)
  unfold extractTreeCollision
  dsimp only
  cases hf : st.2.2 with
  | some p => exact ⟨p.1, p.2, by simp, hval p.1 p.2 hf⟩
  | none =>
    by_cases hreq : st.1 = st.2.1
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hs := hdiff ⟨i, by simp, by simp, hi⟩ hreq
      simp [st, hf] at hs
    · refine ⟨.root st.1, .root st.2.1, by simp [st, hreq],
        fun heq => hreq (TreeInput.root.inj heq), ?_⟩
      dsimp only [treeHash, merkleTreeRoot] at hhash
      rwa [← hr1, ← hr2] at hhash

/-! ### `BF-ROM`, `AI-ROM`, and Asymptotic Collision-Resistance Bounds -/

section Bounds

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]

private noncomputable def treeCollToRo (d : ℕ)
    (B : K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X)) :
    K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeInput X × TreeInput X) := fun a => do
  let o ← B a
  let found ← extractTreeCollisionM a o.msg₁ o.msg₂
  let x₀ : X := Classical.arbitrary X
  return found.getD (.root x₀, .root x₀)

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] in
private theorem isQueryBounded_treeCollToRo {d T : ℕ}
    {B : K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    ∀ a, (treeCollToRo d B a).IsQueryBounded (T + 2 * (2 ^ d - 1)) := fun a => by
  unfold treeCollToRo
  refine ((hB a).bind fun o =>
    (isQueryBounded_extractTreeCollisionM a o.msg₁ o.msg₂).bind fun _ => .pure _ 0).mono
      (by omega)

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] in
private theorem prob_treeColl_le_collCheck {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (p : ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X)) :
    Pr[(do
      let o ← p
      let h₁ ← treeHashEvalM a o.msg₁
      let h₂ ← treeHashEvalM a o.msg₂
      return decide (o.msg₁ ≠ o.msg₂ ∧ h₁ = h₂)).run fun x => pure (H x)] ≤
      Pr[(SaltedCollision.collCheck a (do
        let o ← p
        let found ← extractTreeCollisionM a o.msg₁ o.msg₂
        let x₀ : X := Classical.arbitrary X
        return found.getD (.root x₀, .root x₀))).run fun x => pure (H x)] := by
  simp only [SaltedCollision.collCheck, run_bind, run_treeHashEvalM, run_extractTreeCollisionM,
    run_query, run_pure, pure_bind, bind_assoc]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun o _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_apply]
  by_cases h : o.msg₁ ≠ o.msg₂ ∧ treeHash H a o.msg₁ = treeHash H a o.msg₂
  · obtain ⟨u, v, huv, hne, heq⟩ := extractTreeCollision_spec H a h.1 h.2
    simp [h, huv, hne, heq]
  · simp only [not_and_or, not_not] at h
    rcases h with hmsg | hdig
    · simp [hmsg]
    · simp [hdig]

/-- **BF-ROM Salted Tree-Hash Collision Bound.** Against any `P`-bit-fixing oracle `O`, every
`T`-query algorithm given a uniform salt `a <- K` finds a depth-`d` tree-hash collision with
probability at most `P / |K| + (T + 2 * 2 ^ d - 1)^2 / |X|`. Valid for all `P, T, d : Nat`. -/
public theorem bfrom_saltedTreeColl_le {P T d : ℕ} (O : BitFixingOracle (K × TreeInput X) X P)
    (B : K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedTreeCollExp d) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T : ℝ) + 2 * (2 : ℝ) ^ d - 1) ^ 2 / (Fintype.card X : ℝ) := by
  have hle : (Game.succProbability (bfromGame O (saltedTreeCollExp d) B) : ℝ) ≤
      (Game.succProbability
        (bfromGame O SaltedCollision.saltedRoCollisionExp (treeCollToRo d B)) : ℝ) := by
    simp only [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold saltedTreeCollExp SaltedCollision.saltedRoCollisionExp
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_treeColl_le_collCheck H a (B a)
  have hcoll := SaltedCollision.bfrom_saltedRoCollision_le O (treeCollToRo d B)
    (isQueryBounded_treeCollToRo hB)
  have hpow : (1 : ℕ) ≤ 2 ^ d := Nat.two_pow_pos d
  have hnum : ((T + 2 * (2 ^ d - 1) : ℕ) : ℝ) + 1 = (T : ℝ) + 2 * (2 : ℝ) ^ d - 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpow]
    push_cast
    ring
  rw [hnum] at hcoll
  exact hle.trans hcoll

/-- **AI-ROM Salted Tree-Hash Collision Bound.** Every `(S, T)`-`AI-ROM` adversary breaks
depth-`d` salted tree-hash collision resistance with probability at most
`exp(log 2 * (S + slack) * (T + 2 * 2 ^ d) / P) * (P / |K| + (T + 2 * 2 ^ d - 1)^2 / |X|) +
2 ^ (-slack)`. -/
public theorem airom_saltedTreeColl_le {S T d P : ℕ}
    (A : AIROMAdversary (K × TreeInput X) X S K (TreeCollOutput d X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedTreeCollGame d A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * 2 ^ d : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T : ℝ) + 2 * (2 : ℝ) ^ d - 1) ^ 2 / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedTreeCollGame
  exact airom_to_bfrom_search_of_le (saltedTreeCollExp d)
    (fun _ hB => isQueryBounded_saltedTreeCollExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedTreeColl_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Tree-Hash Collision Bound in the Standard Regime
`(S + slack) * (T + 2 * 2 ^ d) <= P`.** -/
public theorem airom_saltedTreeColl_le_two {S T d P : ℕ}
    (A : AIROMAdversary (K × TreeInput X) X S K (TreeCollOutput d X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * 2 ^ d : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedTreeCollGame d A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T : ℝ) + 2 * (2 : ℝ) ^ d - 1) ^ 2 / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hpow : (1 : ℕ) ≤ 2 ^ d := Nat.two_pow_pos d
  let M : ℕ := T + 2 * (2 ^ d - 1) + 1
  have hM : (M : ℝ) = (T : ℝ) + 2 * (2 : ℝ) ^ d - 1 := by
    dsimp only [M]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpow]
    push_cast
    ring
  have hbf : (bfromMaxSucc (K × TreeInput X) X P T (saltedTreeCollExp d) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + (M : ℝ) ^ 2 / (Fintype.card X : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
      (M : ℝ≥0) ^ 2 / (Fintype.card X : ℝ≥0)
    have hle : bfromMaxSucc (K × TreeInput X) X P T (saltedTreeCollExp d) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound, hM] using bfrom_saltedTreeColl_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  rw [← hM]
  unfold saltedTreeCollGame
  exact (airom_to_bfrom_search_two (saltedTreeCollExp d)
    (fun _ hB => isQueryBounded_saltedTreeCollExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

private theorem airom_saltedTreeColl_le_of_advice_zero {S T d : ℕ} (hS : S = 0)
    (A : AIROMAdversary (K × TreeInput X) X S K (TreeCollOutput d X))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedTreeCollGame d A) : ℝ) ≤
      ((T : ℝ) + 2 * (2 : ℝ) ^ d - 1) ^ 2 / (Fintype.card X : ℝ) := by
  subst hS
  let σ₀ : BitString 0 := fun i => Fin.elim0 i
  let O₀ : BitFixingOracle (K × TreeInput X) X 0 :=
    { fixed := ∅, card_le := by simp, vals := fun _ => Classical.arbitrary X }
  have hO₀ : O₀.toPMF = uniformOracle (K × TreeInput X) X := by
    ext H
    have hcyl := O₀.toPMF_cylinder_toReal (Finset.disjoint_empty_right Finset.univ) H
    have hset : {f : K × TreeInput X → X |
        ∀ x ∈ (Finset.univ : Finset (K × TreeInput X)), f x = H x} = {H} :=
      Set.ext fun f => by simp [funext_iff]
    rw [hset, PMF.toOuterMeasure_apply_singleton] at hcyl
    have hto : (O₀.toPMF H).toReal = (uniformOracle (K × TreeInput X) X H).toReal := by
      rw [hcyl]
      simp [uniformOracle]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hto
  have hgame : saltedTreeCollGame d A = bfromGame O₀ (saltedTreeCollExp d) (A.online σ₀) := by
    unfold saltedTreeCollGame airomGame bfromGame evalAgainstOracle
    rw [hO₀]
    refine congrArg ((uniformOracle (K × TreeInput X) X).bind ·) (funext fun H => ?_)
    have hσ : A.preprocess H = σ₀ := funext fun i => Fin.elim0 i
    rw [hσ]
  rw [hgame]
  simpa using bfrom_saltedTreeColl_le O₀ (A.online σ₀) (hA.online_bounded σ₀)

end Bounds

/-- **Asymptotic `AI-ROM` Salted Tree-Hash Collision Resistance.** For polynomially bounded
online query budget `T` and tree size `2 ^ d`, arbitrary advice schedule `S` with
`Negligible (S n / |K n|)`, and eventually `2 ^ n <= |X n|`, every `(S n, T n)`-`AI-ROM`
adversary family has negligible collision probability. No separate `2 ^ n <= |K n|` assumption
is needed: at `S n = 0` the bound reduces directly to the exact `P = 0` `BF-ROM` bound, and
at `1 <= S n` the slack is absorbed into `(n + 2) * S n`. -/
public theorem negligible_airom_saltedTreeColl {K X : ℕ → Type} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    {S T d : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hTwoPow : PolynomiallyBounded (fun n => 2 ^ d n))
    (hSK : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)))
    (hX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × TreeInput (X n)) (X n) (S n) (K n)
      (TreeCollOutput (d n) (X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedTreeCollGame (d n) (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 2 * 2 ^ d n)
  let polyX : ℕ → ℕ := fun n => 2 * (T n + 2 * 2 ^ d n) * (T n + 2 * 2 ^ d n)
  have hTexp : PolynomiallyBounded (fun n => T n + 2 * 2 ^ d n) :=
    hT.add ((PolynomiallyBounded.const 2).mul hTwoPow)
  have hpolyS : PolynomiallyBounded polyS :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hpolyX : PolynomiallyBounded polyX :=
    ((PolynomiallyBounded.const 2).mul hTexp).mul hTexp
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (K n) : ℝ≥0)) +
        (polyX n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSK.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hX] with n hXn
  have hXn' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
  have hsq : ((T n : ℝ) + 2 * (2 : ℝ) ^ d n - 1) ^ 2 ≤ ((T n : ℝ) + 2 * (2 : ℝ) ^ d n) ^ 2 := by
    have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ d n := by exact_mod_cast Nat.two_pow_pos (d n)
    have hTnn : (0 : ℝ) ≤ (T n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hXterm : ((T n : ℝ) + 2 * (2 : ℝ) ^ d n - 1) ^ 2 / (Fintype.card (X n) : ℝ) ≤
      ((T n : ℝ) + 2 * (2 : ℝ) ^ d n) ^ 2 / (2 : ℝ) ^ n :=
    (div_le_div_of_nonneg_right hsq (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hXn')
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  by_cases hS0 : S n = 0
  · have hb := airom_saltedTreeColl_le_of_advice_zero hS0 (A n) (hA n)
    have hX2 : ((T n : ℝ) + 2 * (2 : ℝ) ^ d n) ^ 2 / (2 : ℝ) ^ n ≤
        (polyX n : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [polyX, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      nlinarith [sq_nonneg ((T n : ℝ) + 2 * (2 : ℝ) ^ d n)]
    linarith [show (0 : ℝ) ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (K n) : ℝ)) by positivity,
      show (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ by positivity]
  · have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hb := airom_saltedTreeColl_le_two (A n) (hA n)
      (P := (S n + (n + 1)) * (T n + 2 * 2 ^ d n)) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (le_of_eq (by
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hKterm : 2 * ((((S n + (n + 1)) * (T n + 2 * 2 ^ d n) : ℕ) : ℝ) /
        (Fintype.card (K n) : ℝ)) ≤
        (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (K n) : ℝ)) := by
      have hSne : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
      have hrew : (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (K n) : ℝ)) =
          2 * ((((n : ℝ) + 2) * (S n : ℝ)) * ((T n : ℝ) + 2 * (2 : ℝ) ^ d n) /
            (Fintype.card (K n) : ℝ)) := by
        simp only [polyS, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hrew]
      push_cast
      gcongr
    have hX2 : 2 * (((T n : ℝ) + 2 * (2 : ℝ) ^ d n) ^ 2 / (2 : ℝ) ^ n) =
        (polyX n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyX, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      ring
    linarith

end Cslib.Crypto.AIROM.SaltedTreeHash
