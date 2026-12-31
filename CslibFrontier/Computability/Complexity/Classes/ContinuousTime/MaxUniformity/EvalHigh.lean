/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow

/-!
# Upper-layer evaluation (`evalL_8` to `evalL_18`)

Proves gate-level correctness of layers `8` to `18` of `maxTC`, symmetric with `EvalLow` (`evalL_0`
to `evalL_7`).
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem evalGate_ite_or_range {l : ℕ} (L : GateLayer l) {N a b c d : ℕ} (x : BitString N)
    (q : MaxTCQuery) (hget : getLayer q l = ⟨l, L⟩) (P : Prop) [Decidable P] (v : Bool)
    (f : ℕ → Bool) (heval : evalL q l N x a b c d = if P then v else false)
    (hop : L.opCode N a b c d = if P then opOr N else opOr 0)
    (hv : P → v = decide (∃ k < N, f k = true))
    (hwire : P → ∀ k < N, maxVal q N x (L.wire N a b c d k) = f k) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) :=
  evalGate_ite L x q hget P v (opOr N) heval hop fun hp ho =>
    (hv hp).trans (evalGate_or_exists L x q N ho f (hwire hp))

private theorem evalGate_or_top {l : ℕ} (L : GateLayer l) {N a b c d : ℕ} (x : BitString N)
    (q : MaxTCQuery) (hget : getLayer q l = ⟨l, L⟩) (f : ℕ → Bool)
    (heval : evalL q l N x a b c d = decide (∃ k < N, f k = true))
    (hop : L.opCode N a b c d = opOr N)
    (hwire : ∀ k < N, maxVal q N x (L.wire N a b c d k) = f k) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rw [hget, heval]
  exact evalGate_or_exists L x q N hop f hwire

private theorem evalGate_ite_and2_w {l : ℕ} (L : GateLayer l) {N a b c d : ℕ} (x : BitString N)
    (q : MaxTCQuery) (hget : getLayer q l = ⟨l, L⟩) (P : Prop) [Decidable P] (v : Bool)
    (heval : evalL q l N x a b c d = if P then v else false)
    (hop : L.opCode N a b c d = if P then opAnd 2 else opOr 0)
    (hbody : P → v = (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1))) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) :=
  evalGate_ite L x q hget P v (opAnd 2) heval hop fun hp ho =>
    (hbody hp).trans (evalGate_and2 L x q ho)

private theorem evalGate_ite_and3_w {l : ℕ} (L : GateLayer l) {N a b c d : ℕ} (x : BitString N)
    (q : MaxTCQuery) (hget : getLayer q l = ⟨l, L⟩) (P : Prop) [Decidable P] (v : Bool)
    (heval : evalL q l N x a b c d = if P then v else false)
    (hop : L.opCode N a b c d = if P then opAnd 3 else opOr 0)
    (hbody : P → v = (maxVal q N x (L.wire N a b c d 0) && maxVal q N x (L.wire N a b c d 1) &&
      maxVal q N x (L.wire N a b c d 2))) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) :=
  evalGate_ite L x q hget P v (opAnd 3) heval hop fun hp ho =>
    (hbody hp).trans (evalGate_and3 L x q ho)

private theorem evalGate_false_get {l : ℕ} (L : GateLayer l) {N a b c d : ℕ} (x : BitString N)
    (q : MaxTCQuery) (hget : getLayer q l = ⟨l, L⟩)
    (he : evalL q l N x a b c d = false) (ho : L.opCode N a b c d = opOr 0) :
    evalL q l N x a b c d = Unbounded.extInterpretation majority ((getLayer q l).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q l).2.wire N a b c d j.val)) := by
  rw [hget]
  exact evalGate_false L x q he ho

/-- Gate-level evaluation of layer `8` of `maxTC`. -/
theorem evalL_8 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 8 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 8).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 8).2.wire N a b c d j.val)) :=
  evalL_cases3 layer8 q x (getLayer_8 q)
    (evalGate_false_get layer8 x q (getLayer_8 q) (by simp [evalL]) (by simp [layer8]))
    (evalGate_ite layer8 x q (getLayer_8 q) (b ≤ N) (!pLenGe q.isVec x b) opNot
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer8, decide_eq_true_eq, Nat.lt_succ_iff, ↓reduceIte]) fun hb hop => by
        rw [← evalGate_not layer8 x q hop]
        simp only [layer8, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, true_and, hb, ↓reduceIte])
    (evalGate_ite layer8 x q (getLayer_8 q) (1 ≤ b ∧ b < c ∧ c < N)
      (pAllSameLenBeats q.isVec x b c) (opAnd N)
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer8, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq,
        Nat.pos_iff_ne_zero, ← Nat.one_le_iff_ne_zero, and_assoc, ↓reduceIte])
      fun ⟨hb0, hbc, hcN⟩ hop => by
        rw [← evalGate_and_forall layer8 x q N hop (fun s' => pBeatsOrNotFrame q.isVec x s' b c)
          fun s' hs' => by
            simp only [layer8, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
            rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
            simp only [evalL, Nat.reduceEqDiff, false_and, hs', hb0, hbc, hcN, and_self,
              ↓reduceIte]]
        simp only [pAllSameLenBeats, hb0, hbc, hcN, and_self, decide_true, Bool.true_and])
    (fun _ h1 h2 => by simp only [evalL, h1, h2, false_and, ↓reduceIte])
    (fun _ h1 h2 => by simp [layer8, h1, h2])

/-- Gate-level evaluation of layer `9` of `maxTC`. -/
theorem evalL_9 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 9 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 9).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 9).2.wire N a b c d j.val)) :=
  evalGate_ite_and3_w layer9 x q (getLayer_9 q) (a = 1 ∧ 1 ≤ b ∧ b < c ∧ c < N)
    (pStrictMax q.isVec x b c) (by simp only [evalL])
    (by simp only [layer9, Bool.and_eq_true, decide_eq_true_eq, Nat.pos_iff_ne_zero,
      ← Nat.one_le_iff_ne_zero, and_assoc]) fun ⟨_, hb0, hbc, hcN⟩ => by
      simp only [layer9, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, hb0, hbc, hcN, show c - b + 1 ≤ N by omega,
        and_self, ↓reduceIte, pStrictMax, decide_true, Bool.true_and]

/-- Gate-level evaluation of layer `10` of `maxTC`. -/
theorem evalL_10 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 10 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 10).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 10).2.wire N a b c d j.val)) :=
  evalGate_ite_or_range layer10 x q (getLayer_10 q) (a = 2 ∧ b < N) (pMaxTerm q.isVec x b)
    (fun s => pStrictMax q.isVec x s b) (by simp only [evalL])
    (by simp only [layer10, Bool.and_eq_true, decide_eq_true_eq])
    (fun ⟨_, hbN⟩ => by simp only [pMaxTerm, hbN, decide_true, Bool.true_and])
    fun ⟨_, hbN⟩ s hs => by
      dsimp only [layer10]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
      simp only [evalL, true_and, pStrictMax, Bool.ite_false_right_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto

/-- Gate-level evaluation of layer `11` of `maxTC`. -/
theorem evalL_11 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 11 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 11).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 11).2.wire N a b c d j.val)) :=
  evalGate_ite_and2_w layer11 x q (getLayer_11 q) (a = 2 ∧ b < N ∧ c < N)
    (pMaxTermCountEq q.isVec x b c) (by simp only [evalL])
    (by simp only [layer11, Bool.and_eq_true, decide_eq_true_eq, and_assoc])
    fun ⟨_, hbN, hcN⟩ => by
      simp only [layer11, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hbN.le, hcN, and_self, ↓reduceIte,
        pMaxTermCountEq, decide_true, Bool.true_and]

/-- Gate-level evaluation of layer `12` of `maxTC`. -/
theorem evalL_12 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 12 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 12).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 12).2.wire N a b c d j.val)) :=
  evalGate_ite_or_range layer12 x q (getLayer_12 q) (a = 2 ∧ b < N) (pIndicatorMaxHit q.isVec x b)
    (fun p => pMaxTermCountEq q.isVec x p b) (by simp only [evalL])
    (by simp only [layer12, Bool.and_eq_true, decide_eq_true_eq])
    (fun ⟨_, hbN⟩ => by simp only [pIndicatorMaxHit, hbN, decide_true, Bool.true_and])
    fun ⟨_, hbN⟩ p hp => by
      dsimp only [layer12]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, hp, hbN, and_self, ↓reduceIte]

/-- Gate-level evaluation of layer `13` of `maxTC`. -/
theorem evalL_13 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 13 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 13).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 13).2.wire N a b c d j.val)) :=
  evalGate_ite (layer13 q.isBit) x q (getLayer_13 q)
    (2 * a + 2 * b + 1 < N ∧ 2 * a + 2 * b + 1 < c ∧ c < d ∧ d < N ∧ b < d - c + 2)
    (pParamCell q.isVec q.isBit x a b c d) (opAnd 5)
    (by
      rw [Bool.eq_iff_iff]
      simp only [evalL, pParamCell, Bool.ite_false_right_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]
      tauto)
    (by simp only [layer13, Bool.and_eq_true, decide_eq_true_eq, and_assoc])
    fun ⟨h1, h2, h3, h4, h5⟩ hop => by
      rw [← evalGate_and5 (layer13 q.isBit) x q hop]
      have hpar : (2 * a + 2 * b + 1 - 2 * a) % 2 = 1 := by omega
      simp only [layer13, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
        maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, show 2 * a < N by omega, show 2 * a < 2 * a + 2 * b + 1 by omega,
        h1, hpar, show 1 ≤ c by omega, h3, h4, show c ≤ N by omega, show a + 1 < N by omega,
        and_self, ↓reduceIte, pParamCell, h2, h5, decide_true, Bool.true_and]
      cases q.isBit
      · simp [maxVal_constTrue]
      · by_cases hj : b < d - c + 1
        · simp [hj, maxVal_lt (by omega : c + b < N)]
        · simp [hj, maxVal_constTrue]

private theorem evalL_14_a1_wire3 (q : MaxTCQuery) {N b c d : ℕ} (x : BitString N)
    (h1 : 2 * b + 2 * c + 1 < N) :
    maxVal q N x ((layer14 q.isBit).wire N 1 b c d 3) =
      if !q.isBit then true
      else if c = 3 then pIndicatorMaxHit q.isVec x (b + 1)
      else decide (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 7) := by
  simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
  cases q.isBit
  · simp [maxVal_constTrue]
  · by_cases hc3 : c = 3
    · simp only [hc3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      simp only [evalL, show b + 1 < N by omega, and_self, ↓reduceIte]
    · simp only [hc3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
        decide_eq_true_eq, or_assoc]
      by_cases hpat : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 7 <;>
        simp [hpat, maxVal_constTrue, maxVal_constFalse]

/-- Gate-level evaluation of layer `14` of `maxTC`. -/
theorem evalL_14 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 14 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 14).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 14).2.wire N a b c d j.val)) :=
  evalL_cases4 (layer14 q.isBit) q x (getLayer_14 q)
    (evalGate_ite_and2_w (layer14 q.isBit) x q (getLayer_14 q) (2 * b + 1 < N) (pShapeQ x b)
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer14, decide_eq_true_eq, ↓reduceIte]) fun hb2 => by
        simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, show 2 * b < N by omega, le_rfl,
          show b + 1 ≤ N by omega, and_self, ↓reduceIte, pShapeQ, hb2, decide_true, Bool.true_and])
    (evalGate_ite (layer14 q.isBit) x q (getLayer_14 q) (2 * b + 2 * c + 1 < N ∧ c < 8)
      (pIndicatorCell q.isVec q.isBit x b c) (opAnd 4)
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer14, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte])
      fun ⟨h1, h8⟩ hop => by
        rw [← evalGate_and4 (layer14 q.isBit) x q hop, evalL_14_a1_wire3 q x h1]
        have hpar : (2 * b + 2 * c + 1 - 2 * b) % 2 = 1 := by omega
        simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, show 2 * b < N by omega,
          show 2 * b < 2 * b + 2 * c + 1 by omega, h1, hpar, le_rfl, show b + 2 ≤ N by omega,
          and_self, ↓reduceIte, pIndicatorCell, h8, decide_true, Bool.true_and])
    (evalGate_ite_and3_w (layer14 q.isBit) x q (getLayer_14 q)
      (2 * b + 2 * c + 1 < N ∧ 0 < d ∧ d + 1 < N ∧ b < d ∧ c < 5 + d.size ∧
        (!q.isBit || rawInvRatBit d c) = true) (pInitCell q.isBit x b c d)
      (by
        rw [Bool.eq_iff_iff]
        simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte, pInitCell,
          Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        tauto)
      (by simp only [layer14, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
        ↓reduceIte]) fun ⟨h1, h2, h3, h4, h5, h6⟩ => by
        have hpar : (2 * b + 2 * c + 1 - 2 * b) % 2 = 1 := by omega
        simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, show 2 * b < N by omega,
          show 2 * b < 2 * b + 2 * c + 1 by omega, h1, hpar, le_rfl, h3, and_self, ↓reduceIte,
          pInitCell, h2, h4, h5, h6, decide_true, Bool.true_and])
    (evalGate_ite_or_range (layer14 q.isBit) x q (getLayer_14 q) (b < N ∧ c < N ∧ d < N)
      (decide (∃ p < N, pParamCell q.isVec q.isBit x b c d p = true))
      (fun p => pParamCell q.isVec q.isBit x b c d p)
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer14, Nat.reduceEqDiff, Bool.and_eq_true, decide_eq_true_eq, true_and,
        and_assoc, ↓reduceIte]) (fun _ => rfl) fun ⟨hbN, hcN, hdN⟩ p hp => by
        simp only [layer14, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        rfl)
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer14, h0, h1, h2, h3])

private theorem evalL_15_a23 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 2 ∨ a = 3) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) :=
  evalGate_ite_or_range layer15 x q (getLayer_15 q) (b < N ∧ c < N)
    (if a = 2 then decide (∃ m < N, pInitCell q.isBit x b c m = true)
     else decide (∃ s < N, decide (∃ p < N, pParamCell q.isVec q.isBit x b c s p = true) = true))
    (fun k => if a = 2 then pInitCell q.isBit x b c k
      else decide (∃ p < N, pParamCell q.isVec q.isBit x b c k p = true))
    (by rcases ha with rfl | rfl <;>
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by rcases ha with rfl | rfl <;>
      simp only [layer15, Nat.reduceEqDiff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        true_or, or_true, true_and, and_assoc, ↓reduceIte])
    (fun _ => by rcases ha with rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte])
    fun ⟨hbN, hcN⟩ k hk => by
      rcases ha with rfl | rfl
      · simp only [layer15, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, ↓reduceIte]
      · simp only [layer15, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hcN, hk, and_self, ↓reduceIte]

/-- Gate-level evaluation of layer `15` of `maxTC`. -/
theorem evalL_15 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 15 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 15).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 15).2.wire N a b c d j.val)) :=
  evalL_cases4 layer15 q x (getLayer_15 q)
    (evalGate_or_top layer15 x q (getLayer_15 q) (fun i => pShapeQ x i)
      (by simp only [evalL, ↓reduceIte]) (by simp [layer15]) fun i hi => by
        dsimp only [layer15]
        rw [ite_eq_left (by decide), maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega),
          Bool.eq_iff_iff]
        simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pShapeQ,
          Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        tauto)
    (evalGate_ite_or_range layer15 x q (getLayer_15 q) (b < N)
      (decide (∃ j < N, pIndicatorCell q.isVec q.isBit x b j = true))
      (fun j => pIndicatorCell q.isVec q.isBit x b j)
      (by simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
      (by simp only [layer15, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte])
      (fun _ => rfl) fun hbN j hj => by
        simp only [layer15, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega), Bool.eq_iff_iff]
        simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte, pIndicatorCell,
          Bool.ite_false_right_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        tauto)
    (evalL_15_a23 q x (.inl rfl)) (evalL_15_a23 q x (.inr rfl))
    (fun h0 h1 h2 h3 => by simp only [evalL, h0, h1, h2, h3, false_and, ↓reduceIte])
    (fun h0 h1 h2 h3 => by simp [layer15, h0, h1, h2, h3])

private theorem evalL_16_a23 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N)
    (ha : a = 2 ∨ a = 3) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) :=
  evalGate_ite_or_range layer16 x q (getLayer_16 q) (b < N)
    (if a = 2 then decide (∃ j < N, decide (∃ m < N, pInitCell q.isBit x b j m = true) = true)
     else decide (∃ j < N, decide (∃ s < N,
       decide (∃ p < N, pParamCell q.isVec q.isBit x b j s p = true) = true) = true))
    (fun j => if a = 2 then decide (∃ m < N, pInitCell q.isBit x b j m = true)
      else decide (∃ s < N, decide (∃ p < N, pParamCell q.isVec q.isBit x b j s p = true) = true))
    (by rcases ha with rfl | rfl <;>
      simp only [evalL, Nat.reduceEqDiff, false_and, true_and, ↓reduceIte])
    (by rcases ha with rfl | rfl <;>
      simp only [layer16, Nat.reduceEqDiff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        true_or, or_true, true_and, ↓reduceIte])
    (fun _ => by rcases ha with rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte])
    fun hbN j hj => by
      rcases ha with rfl | rfl
      · simp only [layer16, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hj, and_self, ↓reduceIte]
      · simp only [layer16, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hbN, hj, and_self, ↓reduceIte,
          decide_eq_true_eq]

/-- Gate-level evaluation of layer `16` of `maxTC`. -/
theorem evalL_16 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 16 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 16).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 16).2.wire N a b c d j.val)) :=
  evalL_cases4 layer16 q x (getLayer_16 q)
    (evalGate_false_get layer16 x q (getLayer_16 q) (by simp [evalL]) (by simp [layer16]))
    (evalGate_or_top layer16 x q (getLayer_16 q)
      (fun i => decide (∃ j < N, pIndicatorCell q.isVec q.isBit x i j = true))
      (by simp only [evalL, ↓reduceIte]) (by simp [layer16]) fun i hi => by
        simp only [layer16, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, true_and, hi, ↓reduceIte])
    (evalL_16_a23 q x (.inl rfl)) (evalL_16_a23 q x (.inr rfl))
    (fun _ h1 h2 h3 => by simp only [evalL, h1, h2, h3, false_and, ↓reduceIte])
    (fun _ h1 h2 h3 => by simp [layer16, h1, h2, h3])

/-- Gate-level evaluation of layer `17` of `maxTC`. -/
theorem evalL_17 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 17 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 17).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 17).2.wire N a b c d j.val)) :=
  evalGate_ite_or_range layer17 x q (getLayer_17 q) (a = 2 ∨ a = 3)
    (if a = 2 then
      decide (∃ i < N, decide (∃ j < N,
        decide (∃ m < N, pInitCell q.isBit x i j m = true) = true) = true)
     else
      decide (∃ i < N, decide (∃ j < N, decide (∃ s < N,
        decide (∃ p < N, pParamCell q.isVec q.isBit x i j s p = true) = true) = true) = true))
    (fun i => if a = 2 then
      decide (∃ j < N, decide (∃ m < N, pInitCell q.isBit x i j m = true) = true)
     else decide (∃ j < N, decide (∃ s < N,
       decide (∃ p < N, pParamCell q.isVec q.isBit x i j s p = true) = true) = true))
    (by
      rcases eq_or_ne a 2 with rfl | h2
      · simp only [evalL, Nat.reduceEqDiff, true_or, ↓reduceIte, decide_eq_true_eq]
      rcases eq_or_ne a 3 with rfl | h3
      · simp only [evalL, Nat.reduceEqDiff, or_true, ↓reduceIte, decide_eq_true_eq]
      simp only [evalL, h2, h3, or_self, ↓reduceIte])
    (by simp only [layer17, Bool.or_eq_true, decide_eq_true_eq])
    (fun ha => by rcases ha with rfl | rfl <;> simp only [Nat.reduceEqDiff, ↓reduceIte])
    fun ha i hi => by
      rcases ha with rfl | rfl
      · simp only [layer17, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, hi, and_self, ↓reduceIte, decide_eq_true_eq]
      · simp only [layer17, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte]
        rw [maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
        simp only [evalL, Nat.reduceEqDiff, false_and, hi, and_self, ↓reduceIte, decide_eq_true_eq]

/-- Gate-level evaluation of layer `18` of `maxTC`. -/
theorem evalL_18 (q : MaxTCQuery) {N a b c d : ℕ} (x : BitString N) :
    evalL q 18 N x a b c d = Unbounded.extInterpretation majority ((getLayer q 18).2.op N a b c d)
      (fun j => maxVal q N x ((getLayer q 18).2.wire N a b c d j.val)) :=
  evalGate_ite_and2_w (layer18 q) x q (getLayer_18 q) (a = 0) (evalL q 18 N x 0 b c d)
    (by by_cases h : a = 0 <;> simp only [evalL, h, ↓reduceIte])
    (by simp only [layer18, decide_eq_true_eq]) fun ha0 => by
      subst ha0
      cases q <;>
        (simp only [layer18, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte, maxVal_constTrue,
          Bool.true_and]
         rw [maxVal_wire4 _ x (by omega) (by omega) (by omega) (by omega)]
         simp [evalL])

end Cslib.Complexity.ContinuousTime
