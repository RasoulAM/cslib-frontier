/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Primitives.MerkleIndex
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Merkle-Tree Position Binding in the `BF-ROM` and `AI-ROM`

A depth-`d` binary Merkle tree uses a salted compression oracle `H : K x (X x X) -> X`, reusing
the fixed-height tree, authentication path, and climbing primitives from
`CslibFrontier.Crypto.Primitives.MerkleIndex`. Given a uniformly random public salt `a <- K`, the
position-binding adversary must output a leaf index `idx : Fin (2 ^ d)` and two distinct openings
`(leaf1, path1) != (leaf2, path2)` that climb to the same root under `H (a, _)`.

We also record the weaker leaf-binding variant (requiring `leaf1 != leaf2`), prove that a
deterministic bottom-up extractor finds a salt-`a` collision of `H` in `2 * d` oracle queries,
reduce position-binding to `SaltedCollision`, lift through the bit-fixing presampling theorems
in `CslibFrontier.Crypto.Models.AIROM.Core`, and prove an unsalted (`K = Unit`) separation.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedMerkle.saltedCombine`,
  `Cslib.Crypto.AIROM.SaltedMerkle.merkleEval`,
  `Cslib.Crypto.AIROM.SaltedMerkle.merkleEvalM`: salted Merkle compression step, pure root
  evaluation, and oracle-query root evaluation.
* `Cslib.Crypto.AIROM.SaltedMerkle.MerkleBindOutput`: challenge response holding an index and two
  depth-`d` openings at that index.
* `Cslib.Crypto.AIROM.SaltedMerkle.extractMerkleCollision`,
  `Cslib.Crypto.AIROM.SaltedMerkle.extractMerkleCollisionM`: pure and `2 * d`-query deterministic
  collision extractors.
* `Cslib.Crypto.AIROM.SaltedMerkle.saltedMerkleBindExp`,
  `Cslib.Crypto.AIROM.SaltedMerkle.saltedMerkleBindGame`: opening-binding experiment and `AI-ROM`
  game.
* `Cslib.Crypto.AIROM.SaltedMerkle.saltedMerkleLeafBindExp`,
  `Cslib.Crypto.AIROM.SaltedMerkle.saltedMerkleLeafBindGame`: leaf-binding variant requiring
  `leaf1 != leaf2`.
* `Cslib.Crypto.AIROM.SaltedMerkle.unsaltedMerkleBindAdversary`: zero-RO-query preprocessing
  adversary attacking unsalted (`K = Unit`) depth-`d` Merkle trees (`d >= 1`).

## Main results

* `Cslib.Crypto.AIROM.SaltedMerkle.isQueryBounded_extractMerkleCollisionM`,
  `Cslib.Crypto.AIROM.SaltedMerkle.run_extractMerkleCollisionM`,
  `Cslib.Crypto.AIROM.SaltedMerkle.extractMerkleCollision_spec`: the deterministic extractor uses
  at most `2 * d` oracle queries, reduces to `extractMerkleCollision` against any fixed oracle `H`,
  and recovers a salt-`a` collision from any two distinct colliding openings at the same index.
* `Cslib.Crypto.AIROM.SaltedMerkle.isQueryBounded_saltedMerkleBindExp`: the binding experiment
  adds `2 * d` oracle queries.
* `Cslib.Crypto.AIROM.SaltedMerkle.bfrom_saltedMerkleBind_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / |K| + (T + 2 * d + 1)^2 / |X|`.
* `Cslib.Crypto.AIROM.SaltedMerkle.airom_saltedMerkleBind_le`,
  `Cslib.Crypto.AIROM.SaltedMerkle.airom_saltedMerkleBind_le_two`: concrete `(S, T)`-`AI-ROM`
  bounds via bit-fixing presampling.
* `Cslib.Crypto.AIROM.SaltedMerkle.negligible_airom_saltedMerkleBind`: asymptotic `Negligible`
  position-binding for polynomially bounded `(S, T, d)` with `2 ^ n <= |K n|` and `2 ^ n <= |X n|`.
* `Cslib.Crypto.AIROM.SaltedMerkle.succProbability_saltedMerkleLeafBind_le_bind`: leaf-binding
  probability is at most opening-binding probability (for any `AI-ROM` adversary).
* `Cslib.Crypto.AIROM.SaltedMerkle.succProbability_unsaltedMerkleBind_eq_one`,
  `Cslib.Crypto.AIROM.SaltedMerkle.succProbability_unsaltedMerkleLeafBind_ge`: unsalted zero-query
  opening-binding break with probability `1` and leaf-binding break with probability at least
  `1 - (1 - 1 / |X|) ^ |X| >= 1 / 2` for `1 < |X|` and `1 <= d`.
* `Cslib.Crypto.AIROM.SaltedMerkle.salted_vs_unsalted_merkle_separation`: concrete separation at
  `d = 1`, `X = BitString 8`, `K = BitString 12`, `S = 32`, `T = 0` (`= 1` unsalted opening-bind
  and `>= 1 / 2` unsalted leaf-bind vs `< 1 / 4` salted).

## Implementation notes

The `BF-ROM` bound reduces privately to `SaltedCollision.bfrom_saltedRoCollision_le` via
`extractMerkleCollisionM`, so no public theorem exposes `saltedRoCollisionExp`. Opening-binding
(`(leaf1, path1) != (leaf2, path2)`) is strictly stronger than leaf-binding (`leaf1 != leaf2`);
every function `X x X -> X` with `1 < |X|` has a collision by pigeonhole, giving an exact
probability-`1` unsalted opening-binding break, while a direct product-sum computation gives a
`1 - (1 - 1 / |X|) ^ |X|` lower bound for unsalted leaf-binding.

## References

* [R. C. Merkle, *A Certified Digital Signature*][Merkle1989], Section 6.
* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (bit-fixing presampling and salted collision
  resistance).
-/

namespace Cslib.Crypto.AIROM.SaltedMerkle

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {K X : Type}

/-! ### Salted Merkle Evaluation -/

/-- The level- and position-independent combine function induced by a salted compression oracle
`H : K x (X x X) -> X` at salt `a`. -/
@[expose] public def saltedCombine {d : ℕ} (H : K × (X × X) → X) (a : K) :
    (l pos : ℕ) → l + 1 ≤ d → pos < 2 ^ (d - (l + 1)) → X → X → X :=
  fun _ _ _ _ x y => H (a, (x, y))

/-- Evaluate a depth-`d` salted Merkle opening `(leaf, path)` at index `idx` under oracle `H` and
salt `a`. -/
@[expose] public def merkleEval {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf : X) (path : Fin d → X) : X :=
  merkleClimb d (saltedCombine H a) idx leaf path d (Nat.le_refl d)

/-- Oracle-program evaluation of the first `k` levels of a depth-`d` salted Merkle opening. -/
@[expose] public noncomputable def merkleEvalM {d : ℕ} (a : K) (idx : Fin (2 ^ d)) (leaf : X)
    (path : Fin d → X) : (k : ℕ) → k ≤ d → ProbOracleComp (fun _ : K × (X × X) => X) X
  | 0, _ => pure leaf
  | l + 1, hle => do
    let cur ← merkleEvalM a idx leaf path l (by omega)
    let sib := path ⟨l, by omega⟩
    if (idx.val / 2 ^ l) % 2 = 0 then
      ProbOracleComp.query (a, (cur, sib))
    else
      ProbOracleComp.query (a, (sib, cur))

/-- `merkleEvalM` makes at most `k` oracle queries when climbing `k` levels. -/
public theorem isQueryBounded_merkleEvalM {d : ℕ} (a : K) (idx : Fin (2 ^ d)) (leaf : X)
    (path : Fin d → X) (k : ℕ) (hk : k ≤ d) :
    (merkleEvalM a idx leaf path k hk).IsQueryBounded k := by
  induction k with
  | zero => exact .pure leaf 0
  | succ l ih =>
    unfold merkleEvalM
    refine (ih (by omega)).bind fun cur => ?_
    split_ifs <;> exact IsQueryBounded.query _

/-- Running `merkleEvalM` against a fixed oracle `H` deterministically returns `merkleClimb`. -/
@[simp]
public theorem run_merkleEvalM {d : ℕ} (H : K × (X × X) → X) (a : K) (idx : Fin (2 ^ d)) (leaf : X)
    (path : Fin d → X) (k : ℕ) (hk : k ≤ d) :
    (merkleEvalM a idx leaf path k hk).run (fun x => pure (H x)) =
      pure (merkleClimb d (saltedCombine H a) idx leaf path k hk) := by
  induction k with
  | zero => simp [merkleEvalM, merkleClimb]
  | succ l ih =>
    simp only [merkleEvalM, merkleClimb, saltedCombine, run_bind, ih (by omega), pure_bind]
    split_ifs <;> simp

/-- Order a node and its sibling according to the parity of `idx / 2 ^ l`. -/
private def orderPair {d : ℕ} (idx : Fin (2 ^ d)) (l : ℕ) (cur sib : X) : X × X :=
  if (idx.val / 2 ^ l) % 2 = 0 then (cur, sib) else (sib, cur)

private theorem orderPair_ne_of_left_ne {d : ℕ} (idx : Fin (2 ^ d)) (l : ℕ) {c₁ c₂ : X}
    (s₁ s₂ : X) (h : c₁ ≠ c₂) : orderPair idx l c₁ s₁ ≠ orderPair idx l c₂ s₂ := by
  unfold orderPair
  split_ifs <;> intro heq <;> exact h (by
    cases heq
    rfl)

private theorem orderPair_ne_of_right_ne {d : ℕ} (idx : Fin (2 ^ d)) (l : ℕ) (c₁ c₂ : X)
    {s₁ s₂ : X} (h : s₁ ≠ s₂) : orderPair idx l c₁ s₁ ≠ orderPair idx l c₂ s₂ := by
  unfold orderPair
  split_ifs <;> intro heq <;> exact h (by
    cases heq
    rfl)

/-! ### Deterministic Collision Extractor -/

/-- Bottom-up single-pass state `(node1, node2, optCollision)` after climbing `k` levels of two
openings at the same index `idx`. -/
private def extractAux [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) :
    (k : ℕ) → k ≤ d → X × X × Option ((X × X) × (X × X))
  | 0, _ => (leaf₁, leaf₂, none)
  | l + 1, hle =>
    let (c₁, c₂, found) := extractAux H a idx leaf₁ path₁ leaf₂ path₂ l (by omega)
    let u := orderPair idx l c₁ (path₁ ⟨l, by omega⟩)
    let v := orderPair idx l c₂ (path₂ ⟨l, by omega⟩)
    let y₁ := H (a, u)
    let y₂ := H (a, v)
    let found' := match found with
      | some p => some p
      | none => if u ≠ v ∧ y₁ = y₂ then some (u, v) else none
    (y₁, y₂, found')

/-- Single-pass `2 * k`-query oracle program matching `extractAux`. -/
private noncomputable def extractAuxM [DecidableEq X] {d : ℕ} (a : K) (idx : Fin (2 ^ d))
    (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) :
    (k : ℕ) → k ≤ d →
      ProbOracleComp (fun _ : K × (X × X) => X) (X × X × Option ((X × X) × (X × X)))
  | 0, _ => pure (leaf₁, leaf₂, none)
  | l + 1, hle => do
    let (c₁, c₂, found) ← extractAuxM a idx leaf₁ path₁ leaf₂ path₂ l (by omega)
    let u := orderPair idx l c₁ (path₁ ⟨l, by omega⟩)
    let v := orderPair idx l c₂ (path₂ ⟨l, by omega⟩)
    let y₁ ← ProbOracleComp.query (a, u)
    let y₂ ← ProbOracleComp.query (a, v)
    let found' := match found with
      | some p => some p
      | none => if u ≠ v ∧ y₁ = y₂ then some (u, v) else none
    return (y₁, y₂, found')

private theorem isQueryBounded_extractAuxM [DecidableEq X] {d : ℕ} (a : K) (idx : Fin (2 ^ d))
    (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) (k : ℕ) (hk : k ≤ d) :
    (extractAuxM a idx leaf₁ path₁ leaf₂ path₂ k hk).IsQueryBounded (2 * k) := by
  induction k with
  | zero => exact .pure _ 0
  | succ l ih =>
    unfold extractAuxM
    refine ((ih (by omega)).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono (by omega)

private theorem run_extractAuxM [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X)
    (k : ℕ) (hk : k ≤ d) :
    (extractAuxM a idx leaf₁ path₁ leaf₂ path₂ k hk).run (fun x => pure (H x)) =
      pure (extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk) := by
  induction k with
  | zero => simp [extractAuxM, extractAux]
  | succ l ih =>
    simp [extractAuxM, extractAux, ih (by omega)]

private theorem extractAux_nodes [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X)
    (k : ℕ) (hk : k ≤ d) :
    let st := extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk
    st.1 = merkleClimb d (saltedCombine H a) idx leaf₁ path₁ k hk ∧
      st.2.1 = merkleClimb d (saltedCombine H a) idx leaf₂ path₂ k hk := by
  induction k with
  | zero => simp [extractAux, merkleClimb]
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [extractAux, merkleClimb, saltedCombine, orderPair, h1, h2]
    split_ifs <;> exact ⟨rfl, rfl⟩

private theorem extractAux_found_valid [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X)
    (k : ℕ) (hk : k ≤ d) {u v : X × X}
    (h : (extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk).2.2 = some (u, v)) :
    u ≠ v ∧ H (a, u) = H (a, v) := by
  induction k with
  | zero => simp [extractAux] at h
  | succ l ih =>
    simp only [extractAux] at h
    cases hf : (extractAux H a idx leaf₁ path₁ leaf₂ path₂ l (by omega)).2.2 with
    | some p =>
      rw [hf] at h
      cases h
      exact ih (by omega) hf
    | none =>
      rw [hf] at h
      split_ifs at h with hcond
      cases h
      exact hcond

private theorem extractAux_isSome_of_diff [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X)
    (k : ℕ) (hk : k ≤ d)
    (hdiff : leaf₁ ≠ leaf₂ ∨ ∃ l : Fin d, l.val < k ∧ path₁ l ≠ path₂ l)
    (hsame : (extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk).1 =
      (extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk).2.1) :
    (extractAux H a idx leaf₁ path₁ leaf₂ path₂ k hk).2.2.isSome := by
  induction k with
  | zero =>
    simp only [extractAux] at hsame
    rcases hdiff with h | ⟨l, hl, _⟩
    · exact absurd hsame h
    · omega
  | succ l ih =>
    simp only [extractAux] at hsame ⊢
    set st := extractAux H a idx leaf₁ path₁ leaf₂ path₂ l (by omega)
    cases hf : st.2.2 with
    | some p => rfl
    | none =>
      set u := orderPair idx l st.1 (path₁ ⟨l, by omega⟩)
      set v := orderPair idx l st.2.1 (path₂ ⟨l, by omega⟩)
      have huv : u ≠ v := by
        by_contra heq
        have hnode : st.1 = st.2.1 := by
          by_contra hc
          exact orderPair_ne_of_left_ne idx l _ _ hc heq
        have hsib : path₁ ⟨l, by omega⟩ = path₂ ⟨l, by omega⟩ := by
          by_contra hs
          exact orderPair_ne_of_right_ne idx l _ _ hs heq
        have hdiff' : leaf₁ ≠ leaf₂ ∨ ∃ j : Fin d, j.val < l ∧ path₁ j ≠ path₂ j := by
          rcases hdiff with h | ⟨j, hj, hne⟩
          · exact Or.inl h
          · by_cases hjl : j.val = l
            · have hjeq : j = ⟨l, by omega⟩ := Fin.ext hjl
              exact absurd (hjeq ▸ hsib) hne
            · exact Or.inr ⟨j, by omega, hne⟩
        have hsome := ih (by omega) hdiff' hnode
        simp [st, hf] at hsome
      simp [huv, hsame]

/-- Deterministic bottom-up collision extractor for two depth-`d` salted Merkle openings at the
same index `idx`. -/
public def extractMerkleCollision [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) :
    Option ((X × X) × (X × X)) :=
  let (_, _, found) := extractAux H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d)
  found

/-- Oracle-program version of `extractMerkleCollision`, making at most `2 * d` oracle queries. -/
public noncomputable def extractMerkleCollisionM [DecidableEq X] {d : ℕ} (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) :
    ProbOracleComp (fun _ : K × (X × X) => X) (Option ((X × X) × (X × X))) :=
  (fun (_, _, found) => found) <$> extractAuxM a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d)

/-- `extractMerkleCollisionM` makes at most `2 * d` oracle queries. -/
public theorem isQueryBounded_extractMerkleCollisionM [DecidableEq X] {d : ℕ} (a : K)
    (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X) (path₂ : Fin d → X) :
    (extractMerkleCollisionM a idx leaf₁ path₁ leaf₂ path₂).IsQueryBounded (2 * d) := by
  unfold extractMerkleCollisionM
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (isQueryBounded_extractAuxM a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d))

/-- Running `extractMerkleCollisionM` against a fixed oracle `H` deterministically returns
`extractMerkleCollision`. -/
@[simp]
public theorem run_extractMerkleCollisionM [DecidableEq X] {d : ℕ} (H : K × (X × X) → X)
    (a : K) (idx : Fin (2 ^ d)) (leaf₁ : X) (path₁ : Fin d → X) (leaf₂ : X)
    (path₂ : Fin d → X) :
    (extractMerkleCollisionM a idx leaf₁ path₁ leaf₂ path₂).run (fun x => pure (H x)) =
      pure (extractMerkleCollision H a idx leaf₁ path₁ leaf₂ path₂) := by
  simp [extractMerkleCollisionM, extractMerkleCollision, run_extractAuxM]

/-- **Deterministic extractor correctness.** Any two distinct openings `(leaf1, path1) !=
(leaf2, path2)` at the same index `idx` with equal salted Merkle root yield a colliding pair of
node pairs `u != v` with `H (a, u) = H (a, v)`. -/
public theorem extractMerkleCollision_spec [DecidableEq X] {d : ℕ} (H : K × (X × X) → X) (a : K)
    (idx : Fin (2 ^ d)) {leaf₁ leaf₂ : X} {path₁ path₂ : Fin d → X}
    (hne : (leaf₁, path₁) ≠ (leaf₂, path₂))
    (hroot : merkleEval H a idx leaf₁ path₁ = merkleEval H a idx leaf₂ path₂) :
    ∃ u v : X × X,
      extractMerkleCollision H a idx leaf₁ path₁ leaf₂ path₂ = some (u, v) ∧
        u ≠ v ∧ H (a, u) = H (a, v) := by
  have hdiff : leaf₁ ≠ leaf₂ ∨ ∃ l : Fin d, l.val < d ∧ path₁ l ≠ path₂ l := by
    by_cases hl : leaf₁ = leaf₂
    · right
      have hp : path₁ ≠ path₂ := fun h => hne (by rw [hl, h])
      by_contra hnot
      push Not at hnot
      exact hp (funext fun l => hnot l l.isLt)
    · exact Or.inl hl
  obtain ⟨hn1, hn2⟩ := extractAux_nodes H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d)
  have hsame : (extractAux H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d)).1 =
      (extractAux H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d)).2.1 :=
    hn1.trans (hroot.trans hn2.symm)
  have hsome := extractAux_isSome_of_diff H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d) hdiff
    hsame
  obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp hsome
  unfold extractMerkleCollision
  exact ⟨u, v, huv, extractAux_found_valid H a idx leaf₁ path₁ leaf₂ path₂ d (Nat.le_refl d) huv⟩

/-! ### Position-Binding Experiments and `BF-ROM` / `AI-ROM` Bounds -/

/-- Output of a Merkle position-binding adversary: one leaf index `idx` and two depth-`d`
openings `(leaf1, path1)` and `(leaf2, path2)`. -/
public structure MerkleBindOutput (d : ℕ) (X : Type) where
  /-- Claimed leaf position. -/
  idx : Fin (2 ^ d)
  /-- First leaf value. -/
  leaf₁ : X
  /-- First authentication path. -/
  path₁ : Fin d → X
  /-- Second leaf value. -/
  leaf₂ : X
  /-- Second authentication path. -/
  path₂ : Fin d → X

/-- Salted Merkle opening-binding experiment: sample a uniform salt `a <- K`, run `B a`, evaluate
both openings (`2 * d` oracle queries), and accept iff the two openings differ and yield the same
root. -/
@[expose] public noncomputable def saltedMerkleBindExp [Fintype K] [Nonempty K] [DecidableEq X]
    (d : ℕ) (B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)) :
    ProbOracleComp (fun _ : K × (X × X) => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let o ← B a
  let r₁ ← merkleEvalM a o.idx o.leaf₁ o.path₁ d (Nat.le_refl d)
  let r₂ ← merkleEvalM a o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)
  return decide ((o.leaf₁, o.path₁) ≠ (o.leaf₂, o.path₂) ∧ r₁ = r₂)

/-- The `AI-ROM` salted Merkle opening-binding game. -/
@[expose] public noncomputable def saltedMerkleBindGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ} (d : ℕ)
    (A : AIROMAdversary (K × (X × X)) X S K (MerkleBindOutput d X)) : Game :=
  airomGame (saltedMerkleBindExp d) A

/-- Salted Merkle leaf-binding experiment: identical to `saltedMerkleBindExp`, except it accepts
only when `o.leaf1 != o.leaf2`. -/
@[expose] public noncomputable def saltedMerkleLeafBindExp [Fintype K] [Nonempty K] [DecidableEq X]
    (d : ℕ) (B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)) :
    ProbOracleComp (fun _ : K × (X × X) => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let o ← B a
  let r₁ ← merkleEvalM a o.idx o.leaf₁ o.path₁ d (Nat.le_refl d)
  let r₂ ← merkleEvalM a o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)
  return decide (o.leaf₁ ≠ o.leaf₂ ∧ r₁ = r₂)

/-- The `AI-ROM` salted Merkle leaf-binding game. -/
@[expose] public noncomputable def saltedMerkleLeafBindGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [Nonempty X] [DecidableEq X] {S : ℕ} (d : ℕ)
    (A : AIROMAdversary (K × (X × X)) X S K (MerkleBindOutput d X)) : Game :=
  airomGame (saltedMerkleLeafBindExp d) A

/-- `saltedMerkleBindExp d` turns a `T`-query adversary into a `(T + 2 * d)`-query experiment. -/
public theorem isQueryBounded_saltedMerkleBindExp [Fintype K] [Nonempty K] [DecidableEq X]
    {d T : ℕ} {B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedMerkleBindExp d B).IsQueryBounded (T + 2 * d) := by
  unfold saltedMerkleBindExp
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (hB a).bind fun o =>
      (isQueryBounded_merkleEvalM a o.idx o.leaf₁ o.path₁ d (Nat.le_refl d)).bind fun _ =>
        (isQueryBounded_merkleEvalM a o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)).bind fun _ =>
          .pure _ 0).mono (by omega)

/-- Leaf-binding probability never exceeds opening-binding probability for the same adversary. -/
public theorem succProbability_saltedMerkleLeafBind_le_bind [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X] {S d : ℕ}
    (A : AIROMAdversary (K × (X × X)) X S K (MerkleBindOutput d X)) :
    (Game.succProbability (saltedMerkleLeafBindGame d A) : ℝ) ≤
      (Game.succProbability (saltedMerkleBindGame d A) : ℝ) := by
  simp only [Game.coe_succProbability, saltedMerkleLeafBindGame, saltedMerkleBindGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [saltedMerkleLeafBindExp, saltedMerkleBindExp, run_bind, run_sample,
    ProbComp.probability_bind]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp only [run_merkleEvalM, run_pure, pure_bind]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun o _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_apply]
  by_cases h : o.leaf₁ ≠ o.leaf₂ ∧
      merkleClimb d (saltedCombine H a) o.idx o.leaf₁ o.path₁ d (Nat.le_refl d) =
        merkleClimb d (saltedCombine H a) o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)
  · have h' : (o.leaf₁, o.path₁) ≠ (o.leaf₂, o.path₂) ∧
        merkleClimb d (saltedCombine H a) o.idx o.leaf₁ o.path₁ d (Nat.le_refl d) =
          merkleClimb d (saltedCombine H a) o.idx o.leaf₂ o.path₂ d (Nat.le_refl d) :=
      ⟨fun heq => h.1 (Prod.mk.inj heq).1, h.2⟩
    simp [h, h']
  · simp [h]

section Reduction

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [Nonempty X] [DecidableEq X]

/-- Reduce a Merkle opening-binding adversary to a salted collision adversary by running the
`2 * d`-query deterministic extractor on its output. -/
private noncomputable def merkleToColl (d : ℕ)
    (B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)) :
    K → ProbOracleComp (fun _ : K × (X × X) => X) ((X × X) × (X × X)) := fun a => do
  let o ← B a
  let found ← extractMerkleCollisionM a o.idx o.leaf₁ o.path₁ o.leaf₂ o.path₂
  let x₀ : X := Classical.arbitrary X
  return found.getD ((x₀, x₀), (x₀, x₀))

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] in
private theorem isQueryBounded_merkleToColl {d T : ℕ}
    {B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    ∀ a, (merkleToColl d B a).IsQueryBounded (T + 2 * d) := fun a => by
  unfold merkleToColl
  refine ((hB a).bind fun o =>
    (isQueryBounded_extractMerkleCollisionM a o.idx o.leaf₁ o.path₁ o.leaf₂ o.path₂).bind
      fun _ => .pure _ 0).mono (by omega)

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] in
private theorem prob_merkleBind_le_collCheck {d : ℕ} (H : K × (X × X) → X) (a : K)
    (p : ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X)) :
    Pr[(do
      let o ← p
      let r₁ ← merkleEvalM a o.idx o.leaf₁ o.path₁ d (Nat.le_refl d)
      let r₂ ← merkleEvalM a o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)
      return decide ((o.leaf₁, o.path₁) ≠ (o.leaf₂, o.path₂) ∧ r₁ = r₂)).run
        fun x => pure (H x)] ≤
      Pr[(SaltedCollision.collCheck a (do
        let o ← p
        let found ← extractMerkleCollisionM a o.idx o.leaf₁ o.path₁ o.leaf₂ o.path₂
        let x₀ : X := Classical.arbitrary X
        return found.getD ((x₀, x₀), (x₀, x₀)))).run fun x => pure (H x)] := by
  simp only [SaltedCollision.collCheck, run_bind, run_merkleEvalM, run_extractMerkleCollisionM,
    run_query, run_pure, pure_bind, bind_assoc]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun o _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_apply]
  by_cases h : (o.leaf₁, o.path₁) ≠ (o.leaf₂, o.path₂) ∧
      merkleClimb d (saltedCombine H a) o.idx o.leaf₁ o.path₁ d (Nat.le_refl d) =
        merkleClimb d (saltedCombine H a) o.idx o.leaf₂ o.path₂ d (Nat.le_refl d)
  · obtain ⟨u, v, huv, hne, heq⟩ := extractMerkleCollision_spec H a o.idx h.1 h.2
    simp [h, huv, hne, heq]
  · simp only [not_and_or, not_not, Prod.mk.injEq] at h
    rcases h with ⟨hl, hp⟩ | hr
    · simp [hl, hp]
    · simp [hr]

/-- **BF-ROM Salted Merkle Position-Binding Bound.** Against any `P`-bit-fixing oracle `O`, every
`T`-query adversary given a uniform salt `a <- K` finds two distinct depth-`d` openings at the same
index with equal root with probability at most `P / |K| + (T + 2 * d + 1)^2 / |X|`. -/
public theorem bfrom_saltedMerkleBind_le {P T d : ℕ} (O : BitFixingOracle (K × (X × X)) X P)
    (B : K → ProbOracleComp (fun _ : K × (X × X) => X) (MerkleBindOutput d X))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMerkleBindExp d) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 2 * d + 1 : ℝ) ^ 2) / (Fintype.card X : ℝ) := by
  have hle : (Game.succProbability (bfromGame O (saltedMerkleBindExp d) B) : ℝ) ≤
      (Game.succProbability
        (bfromGame O SaltedCollision.saltedRoCollisionExp (merkleToColl d B)) : ℝ) := by
    simp only [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold saltedMerkleBindExp SaltedCollision.saltedRoCollisionExp
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_merkleBind_le_collCheck H a (B a)
  have hcoll := SaltedCollision.bfrom_saltedRoCollision_le O (merkleToColl d B)
    (isQueryBounded_merkleToColl hB)
  exact hle.trans (by simpa [add_assoc] using hcoll)

/-- **AI-ROM Salted Merkle Position-Binding Bound.** Every `(S, T)`-`AI-ROM` adversary breaks
depth-`d` salted Merkle opening-binding with probability at most
`exp(log 2 * (S + slack) * (T + 2 * d) / P) * (P / |K| + (T + 2 * d + 1)^2 / |X|) + 2 ^ (-slack)`.
-/
public theorem airom_saltedMerkleBind_le {S T d P : ℕ}
    (A : AIROMAdversary (K × (X × X)) X S K (MerkleBindOutput d X))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMerkleBindGame d A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * d : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 2 * d + 1 : ℝ) ^ 2) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedMerkleBindGame
  exact airom_to_bfrom_search_of_le (saltedMerkleBindExp d)
    (fun _ hB => isQueryBounded_saltedMerkleBindExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMerkleBind_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Merkle Position-Binding Bound in the Standard Regime
`(S + slack) * (T + 2 * d) <= P`.** -/
public theorem airom_saltedMerkleBind_le_two {S T d P : ℕ}
    (A : AIROMAdversary (K × (X × X)) X S K (MerkleBindOutput d X))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * d : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMerkleBindGame d A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) + ((T + 2 * d + 1 : ℝ) ^ 2) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (K × (X × X)) X P T (saltedMerkleBindExp d) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) + ((T + 2 * d + 1 : ℝ) ^ 2) / (Fintype.card X : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
      ((T + 2 * d + 1 : ℝ≥0) ^ 2) / (Fintype.card X : ℝ≥0)
    have hle : bfromMaxSucc (K × (X × X)) X P T (saltedMerkleBindExp d) ≤ bound :=
      bfromMaxSucc_le fun O B hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound] using bfrom_saltedMerkleBind_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedMerkleBindGame
  exact (airom_to_bfrom_search_two (saltedMerkleBindExp d)
    (fun _ hB => isQueryBounded_saltedMerkleBindExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

end Reduction

/-- **Asymptotic `AI-ROM` Salted Merkle Position Binding.** Any family of `(S n, T n)`-`AI-ROM`
adversaries against depth-`d n` salted Merkle trees with polynomially bounded `(S, T, d)` has
negligible opening-binding advantage whenever `2 ^ n <= |K n|` and `2 ^ n <= |X n|`. -/
public theorem negligible_airom_saltedMerkleBind {K X : ℕ → Type} [∀ n, Fintype (K n)]
    [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)] [∀ n, Fintype (X n)]
    [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    {S T d : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hd : PolynomiallyBounded d)
    (hcardK : ∀ n, 2 ^ n ≤ Fintype.card (K n)) (hcardX : ∀ n, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × (X n × X n)) (X n) (S n) (K n) (MerkleBindOutput (d n) (X n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMerkleBindGame (d n) (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + 2 * d n)
  let M : ℕ → ℕ := fun n => T n + 2 * d n + 1
  let Q : ℕ → ℕ := fun n => P n + M n * M n
  have hM : PolynomiallyBounded M := (hT.add ((PolynomiallyBounded.const 2).mul hd)).add (.const 1)
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul
      (hT.add ((PolynomiallyBounded.const 2).mul hd))).add (hM.mul hM)
  have hle : ∀ n, Game.succProbability (saltedMerkleBindGame (d n) (A n)) ≤
      (2 : ℝ≥0) * (((Q n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n)) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    have hb := airom_saltedMerkleBind_le_two (A n) (hA n) (P := P n)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      (le_of_eq (by
        simp only [P]
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hcardK n
    have hX : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hcardX n
    have hsum : (P n : ℝ) / (Fintype.card (K n) : ℝ) +
        ((T n + 2 * d n + 1 : ℝ) ^ 2) / (Fintype.card (X n) : ℝ) ≤
        ((Q n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      calc _ ≤ (P n : ℝ) / (2 : ℝ) ^ n + ((T n + 2 * d n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
            gcongr
        _ = _ := by
            rw [← add_div]
            simp only [Q, M]
            push_cast
            ring
    rw [← NNReal.coe_le_coe]
    refine hb.trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left hsum zero_le_two) le_rfl).trans_eq ?_
    simp [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow]
  negligible using hle

/-! ### Unsalted Separation -/

private noncomputable def unsaltedEmb [Fintype X] {S : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    ((X × X) × (X × X)) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))

private noncomputable def unsaltedColl [Nonempty X] (H : Unit × (X × X) → X) :
    (X × X) × (X × X) :=
  open scoped Classical in
  if h : ∃ p : (X × X) × (X × X), p.1.1 ≠ p.2.1 ∧ H ((), p.1) = H ((), p.2) then
    Classical.choose h
  else if h' : ∃ p : (X × X) × (X × X), p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) then
    Classical.choose h'
  else Classical.arbitrary _

private def mkDepthOutput {d : ℕ} (p : (X × X) × (X × X)) : MerkleBindOutput d X where
  idx := ⟨0, Nat.two_pow_pos d⟩
  leaf₁ := p.1.1
  path₁ := fun l => if l.val = 0 then p.1.2 else p.1.1
  leaf₂ := p.2.1
  path₂ := fun l => if l.val = 0 then p.2.2 else p.1.1

private theorem merkleEval_mkDepthOutput_eq {d : ℕ} (hd : 1 ≤ d) (H : Unit × (X × X) → X)
    {p : (X × X) × (X × X)} (hcol : H ((), p.1) = H ((), p.2)) :
    let o := mkDepthOutput (d := d) p
    merkleEval H () o.idx o.leaf₁ o.path₁ = merkleEval H () o.idx o.leaf₂ o.path₂ := by
  intro o
  have hclimb (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
      merkleClimb d (saltedCombine H ()) o.idx o.leaf₁ o.path₁ k hkd =
        merkleClimb d (saltedCombine H ()) o.idx o.leaf₂ o.path₂ k hkd := by
    induction k with
    | zero => omega
    | succ l ih =>
      by_cases hl : l = 0
      · subst hl
        simpa [merkleClimb, saltedCombine, o, mkDepthOutput] using hcol
      · simp only [merkleClimb, saltedCombine]
        rw [ih (by omega) (by omega)]
        simp [o, mkDepthOutput, hl]
  exact hclimb d hd (Nat.le_refl d)

/-- Zero-RO-query adversary against an unsalted (`K = Unit`) depth-`d` Merkle tree.
Preprocessing stores a colliding input pair `(u, v)` (preferring `u.1 != v.1` when one exists),
and the online stage outputs the corresponding two openings at index `0` without querying `H`. -/
public noncomputable def unsaltedMerkleBindAdversary [Fintype X] [Nonempty X] {S d : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    AIROMAdversary (Unit × (X × X)) X S Unit (MerkleBindOutput d X) where
  preprocess H := unsaltedEmb hS (unsaltedColl H)
  online σ _ := pure (mkDepthOutput (Function.invFun (unsaltedEmb hS) σ))

/-- `unsaltedMerkleBindAdversary` makes zero oracle queries. -/
public theorem isQueryBounded_unsaltedMerkleBindAdversary [Fintype X] [Nonempty X] {S d : ℕ}
    (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S) :
    (unsaltedMerkleBindAdversary (d := d) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted opening-binding break.** Without salt (`K = Unit`), whenever `1 < |X|`, `1 <= d`,
and `|(X x X) x (X x X)| <= 2 ^ S`, the zero-query `unsaltedMerkleBindAdversary` wins the
opening-binding game with probability `1`. -/
public theorem succProbability_unsaltedMerkleBind_eq_one [Fintype X] [Nonempty X] [DecidableEq X]
    {S d : ℕ} (hd : 1 ≤ d) (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S)
    (hX : 1 < Fintype.card X) :
    Game.succProbability (saltedMerkleBindGame d (unsaltedMerkleBindAdversary hS)) = 1 := by
  classical
  have hlt : Fintype.card X < Fintype.card (X × X) := by
    rw [Fintype.card_prod]
    nlinarith
  have hgame : saltedMerkleBindGame d (unsaltedMerkleBindAdversary hS) = PMF.pure true := by
    unfold saltedMerkleBindGame airomGame saltedMerkleBindExp unsaltedMerkleBindAdversary
    simp only [run_bind, run_sample, run_merkleEvalM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
      (PMF.bind_const _ _)
    cases u
    obtain ⟨u, v, huv, hH⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun q => H ((), q)) hlt
    have hex' : ∃ p : (X × X) × (X × X), p.1 ≠ p.2 ∧ H ((), p.1) = H ((), p.2) := ⟨(u, v), huv, hH⟩
    have hprop : (unsaltedColl H).1 ≠ (unsaltedColl H).2 ∧
        H ((), (unsaltedColl H).1) = H ((), (unsaltedColl H).2) := by
      unfold unsaltedColl
      by_cases h1 : ∃ p : (X × X) × (X × X), p.1.1 ≠ p.2.1 ∧ H ((), p.1) = H ((), p.2)
      · obtain ⟨hl, he⟩ := Classical.choose_spec h1
        rw [dite_eq_left h1]
        exact ⟨fun heq => hl (congrArg Prod.fst heq), he⟩
      · rw [dite_eq_right h1, dite_eq_left hex']
        exact Classical.choose_spec hex'
    rw [Function.leftInverse_invFun (unsaltedEmb hS).injective]
    set o := mkDepthOutput (d := d) (unsaltedColl H)
    have hopen : (o.leaf₁, o.path₁) ≠ (o.leaf₂, o.path₂) :=
      fun heq => hprop.1 (Prod.ext (Prod.mk.inj heq).1
        (by simpa [o, mkDepthOutput] using congrFun (Prod.mk.inj heq).2 ⟨0, by omega⟩))
    have hroot : merkleEval H () o.idx o.leaf₁ o.path₁ =
        merkleEval H () o.idx o.leaf₂ o.path₂ :=
      merkleEval_mkDepthOutput_eq hd H hprop.2
    simp only [hopen, ne_eq, not_false_eq_true, true_and]
    exact congrArg PMF.pure (decide_eq_true hroot)
  rw [hgame]
  simp [Game.succProbability]

open scoped ENNReal in
private theorem prob_avoid_leaf_coll_eq [Fintype X] [DecidableEq X] [Nonempty X]
    {l₁ l₂ : X} (hne : l₁ ≠ l₂) (s₀ : X) :
    Pr[uniformOracle (Unit × (X × X)) X,
      {H | ∀ s : X, H ((), (l₁, s₀)) ≠ H ((), (l₂, s))}] =
      (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X := by
  let n := Fintype.card X
  let g : Fin (n + 1) → Unit × (X × X) :=
    Fin.cons ((), (l₁, s₀)) fun i => ((), (l₂, (Fintype.equivFin X).symm i))
  have hg : Function.Injective g := fun i j hij => by
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact absurd (congrArg (·.2.1) hij) hne
    · exact absurd (congrArg (·.2.1) hij).symm hne
    · exact congrArg Fin.succ ((Fintype.equivFin X).symm.injective (by simpa [g] using hij))
  let e : Fin (n + 1) ↪ Unit × (X × X) := ⟨g, hg⟩
  have hpre : {H : Unit × (X × X) → X | ∀ s : X, H ((), (l₁, s₀)) ≠ H ((), (l₂, s))} =
      (fun H i => H (e i)) ⁻¹' {w : Fin (n + 1) → X | ∀ i : Fin n, w i.succ ≠ w 0} :=
    Set.ext fun H => ⟨fun h i => (h _).symm,
      fun h s => by simpa [e, g] using (h (Fintype.equivFin X s)).symm⟩
  have hpt (y : X) :
      ((Probability.PMF.iid (PMF.uniformOfFintype X) n).map (Fin.cons y)).toOuterMeasure
          {w : Fin (n + 1) → X | ∀ i : Fin n, w i.succ ≠ w 0} =
        ((PMF.uniformOfFintype X).toOuterMeasure {x | x ≠ y}) ^ n := by
    rw [PMF.toOuterMeasure_map_apply]
    simpa [Fin.cons_zero, Fin.cons_succ] using
      Probability.PMF.toOuterMeasure_iid_forall (PMF.uniformOfFintype X) {x | x ≠ y} n
  have hcompl (y : X) :
      (PMF.uniformOfFintype X).toOuterMeasure {x | x ≠ y} = 1 - (n : ℝ≥0∞)⁻¹ := by
    have h := Probability.PMF.toOuterMeasure_add_compl_ennreal
      (PMF.uniformOfFintype X) ({y} : Set X)
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply] at h
    rw [← Set.compl_singleton_eq y]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero))
      (by rwa [add_comm] at h)
  have he : (uniformOracle (Unit × (X × X)) X).toOuterMeasure
      {H | ∀ s : X, H ((), (l₁, s₀)) ≠ H ((), (l₂, s))} = (1 - (n : ℝ≥0∞)⁻¹) ^ n := by
    rw [hpre, ← PMF.toOuterMeasure_map_apply, uniformOracle,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding e,
      ← Probability.PMF.iid_uniformOfFintype, ← Probability.PMF.piFin_const, Probability.PMF.piFin,
      Probability.PMF.piFin_const, PMF.toOuterMeasure_bind_apply]
    simp_rw [hpt, hcompl, ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]
  have hle : (n : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Fintype.card_pos (α := X))
  rw [one_div]
  ennreal_to_real using he

/-- **Unsalted leaf-binding break.** Even under the stronger winning condition `leaf1 != leaf2`
(leaf-binding), when `1 < |X|`, `1 <= d`, and `|(X x X) x (X x X)| <= 2 ^ S`, the zero-query
`unsaltedMerkleBindAdversary` succeeds with probability at least `1 - (1 - 1 / |X|) ^ |X|`. -/
public theorem succProbability_unsaltedMerkleLeafBind_ge [Fintype X] [Nonempty X] [DecidableEq X]
    {S d : ℕ} (hd : 1 ≤ d) (hS : Fintype.card ((X × X) × (X × X)) ≤ 2 ^ S)
    (hX : 1 < Fintype.card X) :
    1 - (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X ≤
      (Game.succProbability
        (saltedMerkleLeafBindGame d (unsaltedMerkleBindAdversary hS)) : ℝ) := by
  classical
  obtain ⟨l₁, l₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hX
  let s₀ : X := Classical.arbitrary X
  let ev : Set (Unit × (X × X) → X) := {H | ∀ s : X, H ((), (l₁, s₀)) ≠ H ((), (l₂, s))}
  have hwin (H : Unit × (X × X) → X) :
      (if H ∈ evᶜ then (1 : ℝ) else 0) ≤
        Pr[(saltedMerkleLeafBindExp d ((unsaltedMerkleBindAdversary hS).online
          ((unsaltedMerkleBindAdversary (d := d) hS).preprocess H))).run fun x => pure (H x)] := by
    by_cases h : H ∈ evᶜ
    · have hex : ∃ s : X, H ((), (l₁, s₀)) = H ((), (l₂, s)) := by
        simpa [ev] using h
      obtain ⟨s, hs⟩ := hex
      have h1 : ∃ p : (X × X) × (X × X), p.1.1 ≠ p.2.1 ∧ H ((), p.1) = H ((), p.2) :=
        ⟨((l₁, s₀), (l₂, s)), hne, hs⟩
      obtain ⟨hleaf, hcol⟩ := Classical.choose_spec h1
      have hroot := merkleEval_mkDepthOutput_eq hd H hcol
      simp only [saltedMerkleLeafBindExp, unsaltedMerkleBindAdversary,
        run_bind, run_sample, run_merkleEvalM, run_pure, pure_bind, ProbComp.probability_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply_toReal,
        Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Function.leftInverse_invFun (unsaltedEmb hS).injective,
        show unsaltedColl H = Classical.choose h1 by
          unfold unsaltedColl
          rw [dite_eq_left h1]]
      simp only [mkDepthOutput, hleaf, ne_eq, not_false_eq_true, true_and, h, ite_true]
      dsimp only [merkleEval, mkDepthOutput] at hroot
      rw [decide_eq_true hroot]
      simp
    · simp only [ite_eq_right h]
      exact ENNReal.toReal_nonneg
  have hcomp : Pr[uniformOracle (Unit × (X × X)) X, evᶜ] =
      1 - (1 - 1 / (Fintype.card X : ℝ)) ^ Fintype.card X := by
    linarith [Probability.PMF.toOuterMeasure_toReal_add_compl (uniformOracle (Unit × (X × X)) X) ev,
      prob_avoid_leaf_coll_eq hne s₀]
  rw [← hcomp, Probability.PMF.toOuterMeasure_apply_toReal, Game.coe_succProbability,
    saltedMerkleLeafBindGame, airomGame, Probability.PMF.bind_apply_toReal]
  exact Finset.sum_le_sum fun H _ => by
    simpa [mul_ite, mul_one, mul_zero] using
      mul_le_mul_of_nonneg_left (hwin H) ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Merkle Separation Witness.** At depth `d = 1`, `X = BitString 8`,
`S = 32`, and `T = 0` online random-oracle queries: the unsalted (`K = Unit`) zero-query adversary
breaks opening-binding with probability `1` and leaf-binding with probability at least `1 / 2`,
whereas every `(32, 0)`-`AI-ROM` adversary against the salted tree with `K = BitString 12` breaks
opening-binding (and hence leaf-binding) with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_merkle_separation :
    (∃ (hS : Fintype.card ((BitString 8 × BitString 8) × (BitString 8 × BitString 8)) ≤ 2 ^ 32),
      (unsaltedMerkleBindAdversary (d := 1) hS).IsQueryBounded 0 ∧
      Game.succProbability
        (saltedMerkleBindGame 1 (unsaltedMerkleBindAdversary hS)) = 1 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability
        (saltedMerkleLeafBindGame 1 (unsaltedMerkleBindAdversary hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × (BitString 8 × BitString 8)) (BitString 8) 32
        (BitString 12) (MerkleBindOutput 1 (BitString 8))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMerkleBindGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card ((BitString 8 × BitString 8) × (BitString 8 × BitString 8)) ≤ 2 ^ 32 :=
      by simp [BitString]
    have hX : 1 < Fintype.card (BitString 8) := by simp [BitString]
    refine ⟨hS, isQueryBounded_unsaltedMerkleBindAdversary hS,
      succProbability_unsaltedMerkleBind_eq_one (le_refl 1) hS hX, ?_⟩
    have hleaf := succProbability_unsaltedMerkleLeafBind_ge (d := 1) (le_refl 1) hS hX
    have hpow :
        (1 - 1 / (Fintype.card (BitString 8) : ℝ)) ^ Fintype.card (BitString 8) ≤ 1 / 2 := by
      refine one_sub_pow_le_half ?_ (by simp [BitString])
      rw [show Fintype.card (BitString 8) = 2 ^ 8 by simp [BitString]]
      norm_num
    linarith
  · intro A hA
    have h := airom_saltedMerkleBind_le_two (T := 0) (d := 1) (P := 72) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hK_card : Fintype.card (BitString 12) = 2 ^ 12 := by simp [BitString]
    have hX_card : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, hX_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 8 × (Fin 16 × Fin 16)) (Fin 16) 2)
      (saltedMerkleBindExp 1)
      fun _ => pure ⟨0, 0, fun _ => 0, 1, fun _ => 0⟩) : ℝ) ≤ 13 / 16 :=
  (bfrom_saltedMerkleBind_le _ _ fun _ => .pure _ 0).trans_eq (by
    simp
    norm_num)

private example :
    Game.succProbability (saltedMerkleBindGame 1
      (unsaltedMerkleBindAdversary (X := Fin 2) (S := 4) (d := 1) (by decide))) = 1 :=
  succProbability_unsaltedMerkleBind_eq_one (le_refl 1) _ (by decide)

end Cslib.Crypto.AIROM.SaltedMerkle
