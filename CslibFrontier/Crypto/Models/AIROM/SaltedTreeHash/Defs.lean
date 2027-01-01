/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Primitives.MerkleIndex

/-!
# Salted Domain-Separated Binary Tree Hash Definitions

This module defines a fixed-depth (`d`) domain-separated salted binary Merkle tree hash over
`2 ^ d` message blocks `m : Fin (2 ^ d) -> X`, using a salted compression oracle
`H : K x TreeInput X -> X` whose domain tag separates internal compression calls (`node l r`)
from the final root call (`root digest`). Reusing `merkleNode` and `merkleTreeRoot` from
`CslibFrontier.Crypto.Primitives.MerkleIndex`, we define pure evaluation (`treeHash`),
oracle-program evaluation (`merkleNodeM`, `merkleTreeRootM`, `treeHashEvalM`), the collision
and random-target preimage experiments and `AI-ROM` games, and exact query bounds valid at
all depths including `d = 0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTreeHash.TreeInput`: domain-separated compression input separating
  internal two-child nodes from the single-digest root finalization step.
* `Cslib.Crypto.AIROM.SaltedTreeHash.nodeCombine`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.treeHash`: internal combine function and pure depth-`d`
  salted tree-hash evaluation.
* `Cslib.Crypto.AIROM.SaltedTreeHash.merkleNodeM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.merkleTreeRootM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.treeHashEvalM`: oracle-query evaluators matching
  `merkleNode`, `merkleTreeRoot`, and `treeHash`.
* `Cslib.Crypto.AIROM.SaltedTreeHash.TreeCollOutput`: output record holding two `2 ^ d`-block
  messages.
* `Cslib.Crypto.AIROM.SaltedTreeHash.saltedTreeCollExp`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.saltedTreeCollGame`: collision-resistance experiment and
  `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedTreeHash.saltedTreePreimgExp`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.saltedTreePreimgGame`: random-target preimage-resistance
  experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_merkleNodeM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.run_merkleNodeM`: `merkleNodeM` makes at most
  `2 ^ level - 1` oracle queries and agrees with `merkleNode` on every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_treeHashEvalM`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.run_treeHashEvalM`: `treeHashEvalM` makes at most
  `2 ^ d` oracle queries and agrees with `treeHash` on every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_saltedTreeCollExp`,
  `Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_saltedTreePreimgExp`: experiment query
  bounds `T + 2 * 2 ^ d` (collision) and `T + 2 ^ d` (preimage).
* `Cslib.Crypto.AIROM.SaltedTreeHash.treeHash_zero`: at depth `d = 0`, `treeHash` hashes the
  single block through the root domain tag.
-/

namespace Cslib.Crypto.AIROM.SaltedTreeHash

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {K X : Type}

/-! ### Domain-Separated Compression Input and Tree-Hash Evaluation -/

/-- Domain-separated compression oracle input for the salted binary tree hash: `node left right`
compresses two child digests internally, while `root digest` finalizes the tree root. -/
public inductive TreeInput (X : Type) where
  /-- Internal binary compression of left and right child digests. -/
  | node (left right : X)
  /-- Root finalization step separating the output hash from internal nodes. -/
  | root (digest : X)
  deriving DecidableEq

/-- `Fintype` instance on `TreeInput X` via equivalence with `(X x X) + X`. -/
public instance instFintypeTreeInput [Fintype X] : Fintype (TreeInput X) :=
  Fintype.ofEquiv ((X × X) ⊕ X)
    { toFun := fun
        | Sum.inl (l, r) => .node l r
        | Sum.inr x => .root x
      invFun := fun
        | .node l r => Sum.inl (l, r)
        | .root x => Sum.inr x
      left_inv := fun
        | Sum.inl (_, _) => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | .node _ _ => rfl
        | .root _ => rfl }

/-- Internal level- and position-independent combine function for `merkleTreeRoot`. -/
@[expose] public def nodeCombine {d : ℕ} (H : K × TreeInput X → X) (a : K) :
    (l pos : ℕ) → l + 1 ≤ d → pos < 2 ^ (d - (l + 1)) → X → X → X :=
  fun _ _ _ _ l r => H (a, .node l r)

/-- Pure evaluation of the depth-`d` domain-separated salted binary tree hash on `2 ^ d` blocks
under compression oracle `H` and salt `a`. -/
@[expose] public def treeHash {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m : Fin (2 ^ d) → X) : X :=
  H (a, .root (merkleTreeRoot d (nodeCombine H a) m))

/-- At depth `0`, `treeHash` applies the root-tagged compression call to the single block. -/
@[simp] public theorem treeHash_zero (H : K × TreeInput X → X) (a : K) (m : Fin (2 ^ 0) → X) :
    treeHash H a m = H (a, .root (m ⟨0, by decide⟩)) :=
  rfl

/-- Oracle-program evaluation of the node at height `level` and index `pos` in a depth-`d`
salted binary tree over message blocks `m`. -/
@[expose] public noncomputable def merkleNodeM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X) :
    (level pos : ℕ) → level ≤ d → pos < 2 ^ (d - level) →
      ProbOracleComp (fun _ : K × TreeInput X => X) X
  | 0, pos, _, hpos => pure (m ⟨pos, by simpa using hpos⟩)
  | l + 1, pos, hle, hpos => do
    let left ← merkleNodeM a m l (2 * pos) (by omega)
      (by
        have := two_mul_lt_pow_sub hle hpos
        omega)
    let right ← merkleNodeM a m l (2 * pos + 1) (by omega)
      (two_mul_lt_pow_sub hle hpos)
    ProbOracleComp.query (a, .node left right)

/-- Oracle-program evaluation of the unfinalized root of a depth-`d` salted binary tree. -/
@[expose] public noncomputable def merkleTreeRootM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X) :
    ProbOracleComp (fun _ : K × TreeInput X => X) X :=
  merkleNodeM a m d 0 (Nat.le_refl d) (by simp)

/-- Oracle-program evaluation of the full depth-`d` domain-separated salted tree hash. -/
@[expose] public noncomputable def treeHashEvalM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X) :
    ProbOracleComp (fun _ : K × TreeInput X => X) X := do
  let r ← merkleTreeRootM a m
  ProbOracleComp.query (a, .root r)

/-- `merkleNodeM` makes at most `2 ^ level - 1` oracle queries at height `level`. -/
public theorem isQueryBounded_merkleNodeM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X)
    (level pos : ℕ) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
    (merkleNodeM a m level pos hle hpos).IsQueryBounded (2 ^ level - 1) := by
  induction level generalizing pos with
  | zero => exact .pure _ 0
  | succ l ih =>
    unfold merkleNodeM
    have hL : 2 * pos < 2 ^ (d - l) := by
      have := two_mul_lt_pow_sub hle hpos
      omega
    have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    have hpow : 1 ≤ 2 ^ l := Nat.two_pow_pos l
    refine ((ih (2 * pos) (by omega) hL).bind fun left =>
      (ih (2 * pos + 1) (by omega) hR).bind fun right =>
        IsQueryBounded.query (a, TreeInput.node left right)).mono ?_
    rw [Nat.pow_succ]
    omega

/-- Running `merkleNodeM` against a fixed oracle `H` deterministically returns `merkleNode`. -/
@[simp] public theorem run_merkleNodeM {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m : Fin (2 ^ d) → X) (level pos : ℕ) (hle : level ≤ d) (hpos : pos < 2 ^ (d - level)) :
    (merkleNodeM a m level pos hle hpos).run (fun x => pure (H x)) =
      pure (merkleNode d (nodeCombine H a) m level pos hle hpos) := by
  induction level generalizing pos with
  | zero => simp [merkleNodeM, merkleNode]
  | succ l ih =>
    have hL : 2 * pos < 2 ^ (d - l) := by
      have := two_mul_lt_pow_sub hle hpos
      omega
    have hR : 2 * pos + 1 < 2 ^ (d - l) := two_mul_lt_pow_sub hle hpos
    simp [merkleNodeM, merkleNode, nodeCombine, ih (2 * pos) (by omega) hL,
      ih (2 * pos + 1) (by omega) hR]

/-- `merkleTreeRootM` makes at most `2 ^ d - 1` oracle queries. -/
public theorem isQueryBounded_merkleTreeRootM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X) :
    (merkleTreeRootM a m).IsQueryBounded (2 ^ d - 1) :=
  isQueryBounded_merkleNodeM a m d 0 (Nat.le_refl d) (by simp)

/-- Running `merkleTreeRootM` against `H` deterministically returns `merkleTreeRoot`. -/
@[simp] public theorem run_merkleTreeRootM {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m : Fin (2 ^ d) → X) :
    (merkleTreeRootM a m).run (fun x => pure (H x)) =
      pure (merkleTreeRoot d (nodeCombine H a) m) :=
  run_merkleNodeM H a m d 0 (Nat.le_refl d) (by simp)

/-- `treeHashEvalM` makes at most `2 ^ d` oracle queries. -/
public theorem isQueryBounded_treeHashEvalM {d : ℕ} (a : K) (m : Fin (2 ^ d) → X) :
    (treeHashEvalM a m).IsQueryBounded (2 ^ d) := by
  unfold treeHashEvalM
  have hpow : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  exact ((isQueryBounded_merkleTreeRootM a m).bind fun r =>
    IsQueryBounded.query (a, TreeInput.root r)).mono (by omega)

/-- Running `treeHashEvalM` against a fixed oracle `H` deterministically returns `treeHash`. -/
@[simp] public theorem run_treeHashEvalM {d : ℕ} (H : K × TreeInput X → X) (a : K)
    (m : Fin (2 ^ d) → X) :
    (treeHashEvalM a m).run (fun x => pure (H x)) = pure (treeHash H a m) := by
  simp [treeHashEvalM, treeHash]

/-! ### Collision and Preimage Experiments and `AI-ROM` Games -/

/-- Output of a salted tree-hash collision adversary: two depth-`d` message vectors of
`2 ^ d` blocks each. -/
public structure TreeCollOutput (d : ℕ) (X : Type) where
  /-- First message vector. -/
  msg₁ : Fin (2 ^ d) → X
  /-- Second message vector. -/
  msg₂ : Fin (2 ^ d) → X

/-- Salted tree-hash collision experiment: sample a uniform salt `a <- K`, run `B a`, evaluate
`treeHash` on both messages (`2 * 2 ^ d` oracle queries), and accept iff the two messages differ
and yield the same digest. -/
@[expose] public noncomputable def saltedTreeCollExp [Fintype K] [Nonempty K] [DecidableEq X]
    (d : ℕ) (B : K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X)) :
    ProbOracleComp (fun _ : K × TreeInput X => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let o ← B a
  let h₁ ← treeHashEvalM a o.msg₁
  let h₂ ← treeHashEvalM a o.msg₂
  return decide (o.msg₁ ≠ o.msg₂ ∧ h₁ = h₂)

/-- The `AI-ROM` salted tree-hash collision game. -/
@[expose] public noncomputable def saltedTreeCollGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ} (d : ℕ)
    (A : AIROMAdversary (K × TreeInput X) X S K (TreeCollOutput d X)) : Game :=
  airomGame (saltedTreeCollExp d) A

/-- `saltedTreeCollExp d` turns a `T`-query adversary into a `(T + 2 * 2 ^ d)`-query program. -/
public theorem isQueryBounded_saltedTreeCollExp [Fintype K] [Nonempty K] [DecidableEq X]
    {d T : ℕ} {B : K → ProbOracleComp (fun _ : K × TreeInput X => X) (TreeCollOutput d X)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedTreeCollExp d B).IsQueryBounded (T + 2 * 2 ^ d) := by
  unfold saltedTreeCollExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (hB a).bind fun o =>
      (isQueryBounded_treeHashEvalM a o.msg₁).bind fun _ =>
        (isQueryBounded_treeHashEvalM a o.msg₂).bind fun _ => .pure _ 0).mono (by omega)

/-- Salted tree-hash random-target preimage experiment: sample a uniform salt `a <- K` and a
uniform target `y <- X`, run `B (a, y)`, evaluate `treeHash` on the output message (`2 ^ d`
oracle queries), and accept iff its digest equals `y`. -/
@[expose] public noncomputable def saltedTreePreimgExp [Fintype K] [Nonempty K] [Fintype X]
    [Nonempty X] [DecidableEq X] (d : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (Fin (2 ^ d) → X)) :
    ProbOracleComp (fun _ : K × TreeInput X => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let y ← ProbOracleComp.sample ($ᵗ X)
  let m ← B (a, y)
  let h ← treeHashEvalM a m
  return decide (h = y)

/-- The `AI-ROM` salted tree-hash random-target preimage game. -/
@[expose] public noncomputable def saltedTreePreimgGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ} (d : ℕ)
    (A : AIROMAdversary (K × TreeInput X) X S (K × X) (Fin (2 ^ d) → X)) : Game :=
  airomGame (saltedTreePreimgExp d) A

/-- `saltedTreePreimgExp d` turns a `T`-query adversary into a `(T + 2 ^ d)`-query program. -/
public theorem isQueryBounded_saltedTreePreimgExp [Fintype K] [Nonempty K] [Fintype X]
    [Nonempty X] [DecidableEq X] {d T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × TreeInput X => X) (Fin (2 ^ d) → X)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTreePreimgExp d B).IsQueryBounded (T + 2 ^ d) := by
  unfold saltedTreePreimgExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun y =>
      (hB (a, y)).bind fun m =>
        (isQueryBounded_treeHashEvalM a m).bind fun _ => .pure _ 0).mono (by omega)

end Cslib.Crypto.AIROM.SaltedTreeHash
