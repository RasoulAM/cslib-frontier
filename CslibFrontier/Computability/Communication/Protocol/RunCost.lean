/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rectangle
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reached communication cost and truncation

`Protocol.runBitCount` counts the bits sent on one input pair. `Protocol.reachedCostOn` takes
the supremum of this count over a set of input pairs, ignoring branches not reached on that set.
Unlike tree depth, this cost can be smaller if some branches are unreachable.
Sending an `n`-bit message before a fixed continuation increases the reached cost by `n`
on any nonempty input set.

`Protocol.exists_truncation` cuts the tree at a bit budget. On every input pair whose original
run fits the budget, it preserves the output and bit count, and its reached leaf identifies
the original leaf via a single injective re-encoding.
-/

public section

namespace Cslib.Communication.Protocol

variable {X Y Z : Type*}

/-- The number of bits sent on the run with inputs `x` and `y`. -/
@[expose] def runBitCount : Protocol X Y Z → X → Y → ℕ
  | output _, _, _ => 0
  | alice send p₀ p₁, x, y => (cond (send x) (p₁.runBitCount x y) (p₀.runBitCount x y)) + 1
  | bob send p₀ p₁, x, y => (cond (send y) (p₁.runBitCount x y) (p₀.runBitCount x y)) + 1

/-- The worst-case number of bits actually sent on input pairs in `S`, or zero if `S` is empty.
Use `Set.univ` to measure over all input pairs. -/
noncomputable def reachedCostOn (p : Protocol X Y Z) (S : Set (X × Y)) : ℕ∞ :=
  ⨆ xy ∈ S, (p.runBitCount xy.1 xy.2 : ℕ∞)

/-- A run sends at most one bit per level of the protocol tree. -/
theorem runBitCount_le_depth (p : Protocol X Y Z) (x : X) (y : Y) :
    p.runBitCount x y ≤ p.depth := by
  induction p with
  | output z => exact le_rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    simp only [runBitCount, depth, Bool.cond_eq_ite]
    apply Nat.succ_le_succ
    split
    · exact ih₁.trans (le_max_right _ _)
    · exact ih₀.trans (le_max_left _ _)

/-- The reached cost fits a budget exactly when every input pair in the set fits it. -/
theorem reachedCostOn_le_iff {p : Protocol X Y Z} {S : Set (X × Y)} {k : ℕ} :
    p.reachedCostOn S ≤ k ↔ ∀ x y, (x, y) ∈ S → p.runBitCount x y ≤ k := by
  simp only [reachedCostOn, iSup₂_le_iff, ENat.natCast_le_natCast]
  exact ⟨fun h x y hxy => h (x, y) hxy, fun h xy hxy => h xy.1 xy.2 hxy⟩

/-- The count on any admitted input pair lower-bounds the worst-case reached cost. -/
theorem runBitCount_le_reachedCostOn {p : Protocol X Y Z} {S : Set (X × Y)} {x : X} {y : Y}
    (hxy : (x, y) ∈ S) : (p.runBitCount x y : ℕ∞) ≤ p.reachedCostOn S :=
  le_iSup_of_le (x, y) (le_iSup_of_le hxy le_rfl)

/-- The reached cost never exceeds the structural depth, even on an infinite set. -/
theorem reachedCostOn_le_depth (p : Protocol X Y Z) (S : Set (X × Y)) :
    p.reachedCostOn S ≤ p.depth :=
  reachedCostOn_le_iff.mpr fun x y _ => p.runBitCount_le_depth x y

/-- Sending `n` bits before a fixed continuation adds `n` to the reached cost on a nonempty
set of input pairs. -/
theorem reachedCostOn_aliceSend_const (n : ℕ) (msg : X → BitString n) (p : Protocol X Y Z)
    {S : Set (X × Y)} (hS : S.Nonempty) :
    (aliceSend n msg fun _ => p).reachedCostOn S = p.reachedCostOn S + n := by
  have hcount (x : X) (y : Y) :
      (aliceSend n msg fun _ => p).runBitCount x y = p.runBitCount x y + n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases h : msg x 0 <;>
        simp only [aliceSend, runBitCount, h, Bool.cond_false, Bool.cond_true, ih, Nat.add_assoc]
  unfold reachedCostOn
  rw [ENat.biSup_add hS]
  simp only [hcount, Nat.cast_add]

/-- Truncating at `k` bits gives a tree of depth at most `k`. Any run that sends at most `k`
bits in the original tree keeps its output, bit count, and leaf up to an injective re-encoding. -/
theorem exists_truncation (p : Protocol X Y Z) (k : ℕ) :
    ∃ (q : Protocol X Y Z) (e : Fin q.leafCount ↪ Fin p.leafCount), q.depth ≤ k ∧
      ∀ x y, p.runBitCount x y ≤ k →
        q.run x y = p.run x y ∧ q.runBitCount x y = p.runBitCount x y ∧
          e (q.leaf x y) = p.leaf x y := by
  induction p generalizing k with
  | output z =>
    exact ⟨output z, Function.Embedding.refl _, Nat.zero_le _, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | alice send p₀ p₁ ih₀ ih₁ | bob send p₀ p₁ ih₀ ih₁ =>
    cases k with
    | zero =>
      let i : Fin p₀.leafCount := ⟨0, p₀.leafCount_pos⟩
      exact ⟨output (p₀.leafOutput i),
        ⟨fun _ => Fin.castAdd p₁.leafCount i,
          fun j j' _ => (Fin.eq_zero j).trans (Fin.eq_zero j').symm⟩,
        le_rfl, fun _ _ h => (Nat.not_succ_le_zero _ h).elim⟩
    | succ k =>
      obtain ⟨q₀, e₀, hd₀, h₀⟩ := ih₀ k
      obtain ⟨q₁, e₁, hd₁, h₁⟩ := ih₁ k
      let e : Fin (q₀.leafCount + q₁.leafCount) ↪ Fin (p₀.leafCount + p₁.leafCount) :=
        finSumFinEquiv.symm.toEmbedding.trans ((e₀.sumMap e₁).trans finSumFinEquiv.toEmbedding)
      first
      | refine ⟨alice send q₀ q₁, e, Nat.succ_le_succ (max_le hd₀ hd₁), ?_⟩
      | refine ⟨bob send q₀ q₁, e, Nat.succ_le_succ (max_le hd₀ hd₁), ?_⟩
      intro x y h
      simp only [runBitCount, Bool.cond_eq_ite] at h
      simp only [run, runBitCount, leaf, Bool.cond_eq_ite]
      split at h <;> rename_i hsend
      · obtain ⟨hrun, hcost, hleaf⟩ := h₁ x y (Nat.succ_le_succ_iff.mp h)
        refine ⟨by simpa only [ite_eq_left hsend] using hrun,
          by simp only [ite_eq_left hsend, hcost], ?_⟩
        rw [hsend]
        change e (Fin.natAdd q₀.leafCount (q₁.leaf x y)) =
          Fin.natAdd p₀.leafCount (p₁.leaf x y)
        simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          finSumFinEquiv_symm_apply_natAdd, Function.Embedding.coe_sumMap, Sum.map_inr,
          finSumFinEquiv_apply_right, hleaf]
      · obtain ⟨hrun, hcost, hleaf⟩ := h₀ x y (Nat.succ_le_succ_iff.mp h)
        refine ⟨by simpa only [ite_eq_right hsend] using hrun,
          by simp only [ite_eq_right hsend, hcost], ?_⟩
        rw [Bool.eq_false_iff.2 hsend]
        change e (Fin.castAdd q₁.leafCount (q₀.leaf x y)) =
          Fin.castAdd p₁.leafCount (p₀.leaf x y)
        simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          finSumFinEquiv_symm_apply_castAdd, Function.Embedding.coe_sumMap, Sum.map_inl,
          finSumFinEquiv_apply_left, hleaf]

private example :
    let p : Protocol Bool Bool Bool :=
      .alice (fun _ => false) (.output true) (.bob id (.output false) (.output true))
    p.reachedCostOn Set.univ = 1 ∧ p.depth = 2 := by
  intro p
  refine ⟨le_antisymm ?_ ?_, rfl⟩
  · exact (reachedCostOn_le_iff (k := 1)).mpr (fun _ _ _ => le_rfl)
  · exact p.runBitCount_le_reachedCostOn (x := false) (y := false) (Set.mem_univ _)

end Cslib.Communication.Protocol
