/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Comparison.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.ParallelCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Append
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Constructive binary-window step combinator for uniform PTM circuits

Provides the constructive five-stage binary-window doubling step (`simStepAux`, `simStepCode`)
used to compile a `MultiTapePTM` into an `O(T log² T)`-gate circuit in `UniformPTM`.

Disjoint-input parallel composition reuses `Cslib.Circuits.Circuit.parallel` (`Parallel`) and
`Cslib.Circuits.Boolean.parallelCode` (`ParallelCode`), the cyclic barrel shifter reuses
`Cslib.Circuits.Boolean.muxCircuit` (`Comparison`), the offset adder reuses
`Cslib.Circuits.Boolean.carryLookahead` (`CarryLookahead`), and binary shift/offset words reuse
`Cslib.BitString.equivFin`.

## Main definitions

* `Cslib.Circuits.Boolean.rotShift`, `Cslib.Circuits.Boolean.rotWin`,
  `Cslib.Circuits.Boolean.midSlice`, `Cslib.Circuits.Boolean.spliceWin`: tape-window rotation and
  center-window splicing operations.
* `Cslib.Circuits.Boolean.simStepAux`, `Cslib.Circuits.Boolean.simStepCode`: constructive
  five-stage binary-window doubling step and its serialized circuit-code transformer.

## Main results

* `Cslib.Circuits.Boolean.rotShift_fwd_mod`, `Cslib.Circuits.Boolean.rotShift_fwd_add_bwd`:
  cyclic barrel-shift modular arithmetic identities.
* `Cslib.Circuits.Boolean.size_simStepAux_le`, `Cslib.Circuits.Boolean.eval_simStepAux`,
  `Cslib.Circuits.Boolean.code_simStepAux`,
  `Cslib.Circuits.Boolean.computableInPolyTime_simStepCode`: gate-count recurrence, semantic
  correctness, and uniform polynomial-time code generation for `simStepAux`.

## References

* [N. Pippenger, M. J. Fischer, *Relations Among Complexity Measures*, JACM
  26(2):361-381][PippengerFischer1979].
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Encoding
open Turing Turing.MultiTapeTM

/-! ### Private helper combinators -/

private theorem fin_mul_add_le {a b w : ℕ} (ha : a < b) : w * a + w ≤ b * w :=
  calc w * a + w = (a + 1) * w := by ring
    _ ≤ b * w := Nat.mul_le_mul_right w ha

private theorem eval_replicate_blocks {A B H : ℕ} (c : Circuit signature A B)
    (f : Fin H → BitString A) :
    (c.replicate H).eval interpretation (BitString.blocksEquiv.symm f) =
      BitString.blocksEquiv.symm (fun t => c.eval interpretation (f t)) := by
  apply BitString.blocksEquiv.injective
  funext t i
  change BitString.block ((c.replicate H).eval interpretation (BitString.blocksEquiv.symm f)) t i =
    BitString.block (BitString.blocksEquiv.symm (fun t => c.eval interpretation (f t))) t i
  rw [BitString.block_blocksEquiv_symm, BitString.block_apply, Circuit.eval_replicate_apply,
    BitString.block_blocksEquiv_symm]

private theorem withFinUnary_fst {α : Type} {enc : α ↪ List Bool} (B : α → ℕ) :
    ComputableInPolyTime (fun q : Σ a, Fin (B a) => q.1) (Circuit.encWithFinUnary enc B) enc :=
  Circuit.computableInPolyTime_withFinUnary_fst
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc B))

private theorem withFinUnary_val_bin {α : Type} {enc : α ↪ List Bool} (B : α → ℕ) :
    ComputableInPolyTime (fun q : Σ a, Fin (B a) => q.2.val)
      (Circuit.encWithFinUnary enc B) encNat :=
  Circuit.computableInPolyTime_withFinUnary_val_binary
    (ComputableInPolyTime.id' (encIn := Circuit.encWithFinUnary enc B))

private def composeChain {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) : Circuit signature W_in W :=
  steps.foldl (fun acc s => s.comp acc) init

@[local simp]
private theorem size_composeChain {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) :
    (composeChain init steps).size = init.size + (steps.map Circuit.size).sum := by
  induction steps generalizing init with
  | nil => simp [composeChain]
  | cons s ss ih =>
    simp only [composeChain, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [← composeChain, ih, Circuit.size_comp]
    omega

private theorem eval_composeChain {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) (x : BitString W_in) :
    (composeChain init steps).eval interpretation x =
      steps.foldl (fun v s => s.eval interpretation v) (init.eval interpretation x) := by
  induction steps generalizing init with
  | nil => rfl
  | cons s ss ih =>
    simp only [composeChain, List.foldl_cons]
    rw [← composeChain, ih, Circuit.eval_comp]

private theorem code_composeChain {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) :
    (composeChain init steps).code =
      (steps.map Circuit.code).foldl (fun acc sc => Circuit.compCode W_in sc acc) init.code := by
  induction steps generalizing init with
  | nil => rfl
  | cons s ss ih =>
    simp only [composeChain, List.foldl_cons, List.map_cons]
    rw [← composeChain, ih, Circuit.code_comp]

private theorem computableInPolyTime_code_composeChain {α : Type} {enc : α ↪ List Bool}
    {W_in W : α → ℕ}
    {init : (a : α) → Circuit signature (W_in a) (W a)}
    {steps : (a : α) → List (Circuit signature (W a) (W a))}
    (hWin : ComputableInPolyTime W_in enc encNat)
    (hinit : ComputableInPolyTime (fun a => (init a).code) enc encCode)
    (hsteps : ComputableInPolyTime (fun a => (steps a).map Circuit.code) enc (encList encCode))
    {M : α → ℕ} (hM : PolyBounded (fun a => (enc a).length) M)
    (hbound : ∀ a, W_in a + W a + (init a).size + ((steps a).map Circuit.size).sum ≤ M a) :
    ComputableInPolyTime (fun a => (composeChain (init a) (steps a)).code) enc encCode :=
  (ComputableInPolyTime.foldlWith (step := fun w acc sc => Circuit.compCode w sc acc)
    hWin hsteps hinit (by polytime) (polyBounded_encCode_bound hM) fun a i _ => by
      rw [← List.map_take, ← code_composeChain]
      have h1 := congrArg List.sum (List.take_append_drop i ((steps a).map Circuit.size))
      rw [List.sum_append, ← List.map_take] at h1
      have := hbound a
      have hlen := length_encCode_le (composeChain (init a) ((steps a).take i))
      rw [size_composeChain] at hlen
      exact hlen.trans (by gcongr <;> omega)).of_enc_eq fun a =>
    congrArg encCode (code_composeChain (init a) (steps a))

/-! ### Private structural-wiring combinators -/

private theorem eval_parallel_append {A₁ B₁ A₂ B₂ : ℕ} (c₁ : Circuit signature A₁ B₁)
    (c₂ : Circuit signature A₂ B₂) (x : BitString A₁) (y : BitString A₂) :
    (c₁.parallel c₂).eval interpretation (Fin.append x y) =
      Fin.append (c₁.eval interpretation x) (c₂.eval interpretation y) := by
  rw [Circuit.eval_parallel,
    show Fin.append x y ∘ Fin.castAdd A₂ = x from funext (Fin.append_left x y),
    show Fin.append x y ∘ Fin.natAdd A₁ = y from funext (Fin.append_right x y)]

private theorem computableCircuitCode_parallel {α : Type} {enc : α ↪ List Bool}
    {A₁ B₁ A₂ B₂ : α → ℕ} {c₁ : (a : α) → Circuit signature (A₁ a) (B₁ a)}
    {c₂ : (a : α) → Circuit signature (A₂ a) (B₂ a)}
    (hA₁ : ComputableInPolyTime A₁ enc encUnary) (hA₂ : ComputableInPolyTime A₂ enc encUnary)
    (hc₁ : Circuit.ComputableCircuitCode c₁ enc encOp)
    (hc₂ : Circuit.ComputableCircuitCode c₂ enc encOp) :
    Circuit.ComputableCircuitCode (fun a => (c₁ a).parallel (c₂ a)) enc encOp := by
  have := hc₁.computableInPolyTime
  have := hc₂.computableInPolyTime
  exact Circuit.computableCircuitCode_of_computableInPolyTime <|
    (by polytime : ComputableInPolyTime
      (fun a => parallelCode (A₁ a) (A₂ a) (c₁ a).code (c₂ a).code) enc encCode).of_enc_eq
      fun a => congrArg encCode (parallelCode_code (c₁ a) (c₂ a)).symm

private def swapCirc (A B : ℕ) : Circuit signature (A + B) (B + A) :=
  Circuit.wiring signature fun i =>
    if h : i.val < B then Fin.natAdd A ⟨i.val, h⟩
    else Fin.castAdd B ⟨i.val - B, by have := i.isLt; omega⟩

private theorem eval_swapCirc {A B : ℕ} (x : BitString A) (y : BitString B) :
    (swapCirc A B).eval interpretation (Fin.append x y) = Fin.append y x := by
  funext i
  simp only [swapCirc, Circuit.eval_wiring, Function.comp_apply]
  by_cases h : i.val < B
  · rw [dite_eq_left h, Fin.append_right, BitString.append_apply_lt y x i h]
  · rw [dite_eq_right h, Fin.append_left, BitString.append_apply_ge y x i h]

private def assocLCirc (A B C : ℕ) : Circuit signature (A + (B + C)) ((A + B) + C) :=
  Circuit.wiring signature (Fin.cast (by omega))

private def assocRCirc (A B C : ℕ) : Circuit signature ((A + B) + C) (A + (B + C)) :=
  Circuit.wiring signature (Fin.cast (by omega))

private theorem eval_assocLCirc {A B C : ℕ} (x : BitString A) (y : BitString B) (z : BitString C) :
    (assocLCirc A B C).eval interpretation (Fin.append x (Fin.append y z)) =
      Fin.append (Fin.append x y) z := by
  funext i
  simp only [assocLCirc, Circuit.eval_wiring, Function.comp_apply]
  by_cases h1 : i.val < A
  · rw [BitString.append_apply_lt x _ _ (by simpa using h1),
      BitString.append_apply_lt _ z i (by omega), BitString.append_apply_lt x y _ h1]
    rfl
  · rw [BitString.append_apply_ge x _ _ (by simpa using h1)]
    by_cases h2 : i.val < A + B
    · rw [BitString.append_apply_lt y z _ (by dsimp; omega),
        BitString.append_apply_lt _ z i h2, BitString.append_apply_ge x y _ h1]
      rfl
    · rw [BitString.append_apply_ge y z _ (by dsimp; omega),
        BitString.append_apply_ge _ z i h2]
      exact congrArg z (Fin.ext (by dsimp; omega))

private theorem eval_assocRCirc {A B C : ℕ} (x : BitString A) (y : BitString B) (z : BitString C) :
    (assocRCirc A B C).eval interpretation (Fin.append (Fin.append x y) z) =
      Fin.append x (Fin.append y z) := by
  funext i
  simp only [assocRCirc, Circuit.eval_wiring, Function.comp_apply]
  by_cases h1 : i.val < A
  · rw [BitString.append_apply_lt _ z _ (by dsimp; omega),
      BitString.append_apply_lt x y _ (by dsimp; omega), BitString.append_apply_lt x _ i h1]
    rfl
  · rw [BitString.append_apply_ge x _ i h1]
    by_cases h2 : i.val < A + B
    · rw [BitString.append_apply_lt _ z _ (by dsimp; omega),
        BitString.append_apply_ge x y _ (by dsimp; omega),
        BitString.append_apply_lt y z _ (by dsimp; omega)]
      rfl
    · rw [BitString.append_apply_ge _ z _ (by dsimp; omega),
        BitString.append_apply_ge y z _ (by dsimp; omega)]
      exact congrArg z (Fin.ext (by dsimp; omega))

private def perm4Circ (A B C D : ℕ) : Circuit signature ((A + B) + (C + D)) ((A + C) + (B + D)) :=
  Circuit.wiring signature fun i =>
    if h1 : i.val < A then ⟨i.val, by omega⟩
    else if h2 : i.val < A + C then ⟨A + B + (i.val - A), by omega⟩
    else if h3 : i.val < A + C + B then ⟨A + (i.val - (A + C)), by omega⟩
    else ⟨A + B + C + (i.val - (A + C + B)), by have := i.isLt; omega⟩

private theorem eval_perm4Circ {A B C D : ℕ} (a : BitString A) (b : BitString B)
    (c : BitString C) (d : BitString D) :
    (perm4Circ A B C D).eval interpretation (Fin.append (Fin.append a b) (Fin.append c d)) =
      Fin.append (Fin.append a c) (Fin.append b d) := by
  funext i
  simp only [perm4Circ, Circuit.eval_wiring, Function.comp_apply]
  by_cases h1 : i.val < A
  · rw [dite_eq_left h1, BitString.append_apply_lt _ _ _ (by dsimp; omega),
      BitString.append_apply_lt a b _ h1, BitString.append_apply_lt _ _ i (by omega),
      BitString.append_apply_lt a c _ h1]
  · by_cases h2 : i.val < A + C
    · rw [dite_eq_right h1, dite_eq_left h2, BitString.append_apply_ge _ _ _ (by dsimp; omega),
        BitString.append_apply_lt c d _ (by dsimp; omega), BitString.append_apply_lt _ _ i h2,
        BitString.append_apply_ge a c _ h1]
      exact congrArg c (Fin.ext (by dsimp; omega))
    · by_cases h3 : i.val < A + C + B
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3,
          BitString.append_apply_lt _ _ _ (by dsimp; omega),
          BitString.append_apply_ge a b _ (by dsimp; omega),
          BitString.append_apply_ge _ _ i h2, BitString.append_apply_lt b d _ (by dsimp; omega)]
        exact congrArg b (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3,
          BitString.append_apply_ge _ _ _ (by dsimp; omega),
          BitString.append_apply_ge c d _ (by dsimp; omega),
          BitString.append_apply_ge _ _ i h2, BitString.append_apply_ge b d _ (by dsimp; omega)]
        exact congrArg d (Fin.ext (by dsimp; omega))

private def zipBlocksCirc (H A B : ℕ) : Circuit signature (H * A + H * B) (H * (A + B)) :=
  Circuit.wiring signature fun idx =>
    if hAB : 0 < A + B then
      let t := idx.val / (A + B); let r := idx.val % (A + B)
      have ht : t < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H (A + B) ▸ idx.isLt)
      have hr : r < A + B := Nat.mod_lt idx.val hAB
      if hA : r < A then
        Fin.castAdd (H * B) ⟨r + A * t, by have := fin_mul_add_le (w := A) ht; omega⟩
      else
        Fin.natAdd (H * A) ⟨(r - A) + B * t, by have := fin_mul_add_le (w := B) ht; omega⟩
    else ⟨0, by have := idx.isLt; simp [Nat.eq_zero_of_not_pos hAB] at this⟩

private theorem eval_zipBlocksCirc {H A B : ℕ} (f : Fin H → BitString A) (g : Fin H → BitString B) :
    (zipBlocksCirc H A B).eval interpretation
      (Fin.append (BitString.blocksEquiv.symm f) (BitString.blocksEquiv.symm g)) =
      BitString.blocksEquiv.symm (fun t => Fin.append (f t) (g t)) := by
  apply BitString.blocksEquiv.injective
  funext t r
  rw [Equiv.apply_symm_apply]
  change ((zipBlocksCirc H A B).eval interpretation
    (Fin.append (BitString.blocksEquiv.symm f) (BitString.blocksEquiv.symm g)))
    (finProdFinEquiv (t, r)) = Fin.append (f t) (g t) r
  have hAB : 0 < A + B := by have := r.isLt; omega
  have hdiv : (r.val + (A + B) * t.val) / (A + B) = t.val := by
    rw [Nat.add_mul_div_left _ _ hAB, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (r.val + (A + B) * t.val) % (A + B) = r.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  simp only [zipBlocksCirc, Circuit.eval_wiring, Function.comp_apply,
    show (finProdFinEquiv (t, r)).val = r.val + (A + B) * t.val from rfl, hAB, ↓reduceDIte,
    hdiv, hmod]
  by_cases hA : r.val < A
  · rw [dite_eq_left hA, Fin.append_left, BitString.append_apply_lt (f t) (g t) r hA]
    exact congrFun (congrFun (BitString.block_blocksEquiv_symm f) t) ⟨r.val, hA⟩
  · rw [dite_eq_right hA, Fin.append_right, BitString.append_apply_ge (f t) (g t) r hA]
    exact congrFun (congrFun (BitString.block_blocksEquiv_symm g) t)
      ⟨r.val - A, by have := r.isLt; omega⟩

private def unzipBlocksCirc (H A B : ℕ) : Circuit signature (H * (A + B)) (H * A + H * B) :=
  Circuit.wiring signature fun i =>
    if h1 : i.val < H * A then
      if hA : 0 < A then
        have ht : i.val / A < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H A ▸ h1)
        have hr : i.val % A < A := Nat.mod_lt i.val hA
        ⟨i.val % A + (A + B) * (i.val / A), by have := fin_mul_add_le (w := A + B) ht; omega⟩
      else ⟨0, by simp [Nat.eq_zero_of_not_pos hA] at h1⟩
    else
      if hB : 0 < B then
        let q := i.val - H * A
        have ht : q / B < H :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm H B ▸ by have := i.isLt; omega)
        have hr : q % B < B := Nat.mod_lt q hB
        ⟨(A + q % B) + (A + B) * (q / B), by have := fin_mul_add_le (w := A + B) ht; omega⟩
      else ⟨0, by have := i.isLt; simp [Nat.eq_zero_of_not_pos hB] at this; omega⟩

private theorem eval_unzipBlocksCirc {H A B : ℕ} (f : Fin H → BitString A)
    (g : Fin H → BitString B) :
    (unzipBlocksCirc H A B).eval interpretation
      (BitString.blocksEquiv.symm (fun t => Fin.append (f t) (g t))) =
      Fin.append (BitString.blocksEquiv.symm f) (BitString.blocksEquiv.symm g) := by
  funext i
  simp only [unzipBlocksCirc, Circuit.eval_wiring, Function.comp_apply]
  by_cases h1 : i.val < H * A
  · have hA : 0 < A := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
    have ht : i.val / A < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H A ▸ h1)
    rw [dite_eq_left h1, dite_eq_left hA, BitString.append_apply_lt _ _ i h1,
      BitString.blocksEquiv_symm_val f]
    have hidx : (⟨i.val % A + (A + B) * (i.val / A), by
        have := fin_mul_add_le (w := A + B) ht
        have := Nat.mod_lt i.val hA
        omega⟩ :
        Fin (H * (A + B))) =
        finProdFinEquiv (⟨i.val / A, ht⟩, Fin.castAdd B ⟨i.val % A, Nat.mod_lt i.val hA⟩) :=
      Fin.ext rfl
    rw [hidx]
    exact (congrFun (congrFun (BitString.block_blocksEquiv_symm _) _) _).trans (Fin.append_left ..)
  · have hB : 0 < B := Nat.pos_of_ne_zero fun h0 => by have := i.isLt; simp [h0] at this; omega
    set q := i.val - H * A
    have hqlt : q < H * B := by have := i.isLt; omega
    have ht : q / B < H := Nat.div_lt_of_lt_mul (Nat.mul_comm H B ▸ hqlt)
    rw [dite_eq_right h1, dite_eq_left hB, BitString.append_apply_ge _ _ i h1,
      BitString.blocksEquiv_symm_val g]
    have hidx : (⟨(A + q % B) + (A + B) * (q / B), by
        have := fin_mul_add_le (w := A + B) ht
        have := Nat.mod_lt q hB
        omega⟩ :
        Fin (H * (A + B))) =
        finProdFinEquiv (⟨q / B, ht⟩, Fin.natAdd A ⟨q % B, Nat.mod_lt q hB⟩) :=
      Fin.ext rfl
    rw [hidx]
    exact (congrFun (congrFun (BitString.block_blocksEquiv_symm _) _) _).trans (Fin.append_right ..)

/-! ### Constructive barrel shifter (`muxCircuit`) and adder (`carryLookahead`) -/

/-- Cumulative cyclic rotation offset applied by the `L`-layer barrel shifter on shift value `u`. -/
@[expose] def rotShift (N L : ℕ) (fwd : Bool) (u : ℕ) : ℕ :=
  ∑ b ∈ Finset.range L, if u.testBit b then
    (if fwd then 2 ^ b % N else (N - 2 ^ b % N) % N) else 0

/-- Cyclic cell-level rotation of a `2 * N`-bit (`N`-cell) tape window by `sh` cells. -/
@[expose] def rotWin {N : ℕ} (win : BitString (2 * N)) (sh : ℕ) : BitString (2 * N) :=
  fun i => win ⟨2 * ((i.val / 2 + sh) % N) + i.val % 2, by
    have hN : 0 < N := by
      have := i.isLt
      omega
    have := Nat.mod_lt (i.val / 2 + sh) hN
    omega⟩

private theorem rotWin_comp {N : ℕ} (win : BitString (2 * N)) (s₁ s₂ : ℕ) :
    rotWin (rotWin win s₁) s₂ = rotWin win (s₁ + s₂) := by
  funext i
  simp only [rotWin]
  apply congrArg win
  apply Fin.ext
  dsimp only
  rw [show (2 * ((i.val / 2 + s₂) % N) + i.val % 2) / 2 = (i.val / 2 + s₂) % N by omega,
    show (2 * ((i.val / 2 + s₂) % N) + i.val % 2) % 2 = i.val % 2 by omega,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show i.val / 2 + s₂ + s₁ = i.val / 2 + (s₁ + s₂) by omega]

private theorem mod_two_pow_succ (n m : ℕ) :
    n % 2 ^ (m + 1) = n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m := by
  have h1 := Nat.div_add_mod n (2 ^ m)
  have h2 := Nat.div_add_mod (n / 2 ^ m) 2
  have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hr := Nat.mod_lt n (by positivity : 0 < 2 ^ m)
  have hlt : n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m < 2 ^ (m + 1) := by
    have : ((n / 2 ^ m) % 2) * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hq : n = (n % 2 ^ m + ((n / 2 ^ m) % 2) * 2 ^ m) + 2 ^ (m + 1) * (n / 2 ^ m / 2) := by
    calc n = 2 ^ m * (2 * (n / 2 ^ m / 2) + n / 2 ^ m % 2) + n % 2 ^ m := by rw [h2]; exact h1.symm
      _ = _ := by rw [h3]; ring
  conv_lhs => rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Forward barrel-shift total equals `u % 2 ^ L` modulo `N`. -/
theorem rotShift_fwd_mod (N L u : ℕ) : rotShift N L true u % N = (u % 2 ^ L) % N := by
  induction L with
  | zero => simp [rotShift, Nat.mod_one, Nat.zero_mod]
  | succ L ih =>
    rw [rotShift, Finset.sum_range_succ, ← rotShift, Nat.add_mod, ih, mod_two_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ L) with h | h <;> simp [h, Nat.add_mod]

/-- Forward and backward barrel shifts cancel exactly modulo `N`. -/
theorem rotShift_fwd_add_bwd (N L u : ℕ) (hN : 0 < N) :
    (rotShift N L true u + rotShift N L false u) % N = 0 := by
  induction L with
  | zero => simp [rotShift]
  | succ L ih =>
    rw [rotShift, rotShift, Finset.sum_range_succ, Finset.sum_range_succ, ← rotShift, ← rotShift]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hpair (b : ℕ) : (2 ^ b % N + (N - 2 ^ b % N) % N) % N = 0 := by
      have hlt : 2 ^ b % N < N := Nat.mod_lt _ hN
      by_cases hz : 2 ^ b % N = 0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega : N - 2 ^ b % N < N), Nat.add_sub_of_le hlt.le, Nat.mod_self]
    have hrearr : rotShift N L true u + (if u.testBit L then 2 ^ L % N else 0) +
        (rotShift N L false u + (if u.testBit L then (N - 2 ^ L % N) % N else 0)) =
        (rotShift N L true u + rotShift N L false u) +
        (if u.testBit L then 2 ^ L % N + (N - 2 ^ L % N) % N else 0) := by
      split_ifs <;> omega
    rw [hrearr, Nat.add_mod, ih, Nat.zero_add, Nat.mod_mod]
    split_ifs <;> [exact hpair L; exact Nat.zero_mod N]

private def shift1Win (N cShift : ℕ) : Circuit signature (2 * N) (2 * N) :=
  Circuit.wiring signature fun i =>
    if hN : 0 < N then ⟨2 * ((i.val / 2 + cShift) % N) + i.val % 2, by
      have := Nat.mod_lt (i.val / 2 + cShift) hN; omega⟩
    else ⟨0, by have := i.isLt; simp [Nat.eq_zero_of_not_pos hN] at this⟩

private def rot1Layer (N L b sh : ℕ) : Circuit signature (2 * N + L) (2 * N + L) :=
  if hb : b < L then
    let ctrl : Circuit signature (2 * N + L) 1 :=
      Circuit.wiring signature fun _ => Fin.natAdd (2 * N) ⟨b, hb⟩
    let winIn : Circuit signature (2 * N + L) (2 * N) :=
      Circuit.wiring signature (Fin.castAdd L)
    ((muxCircuit (2 * N)).comp (ctrl.append (((shift1Win N sh).comp winIn).append winIn))).append
      (Circuit.wiring signature (Fin.natAdd (2 * N)))
  else
    Circuit.id signature (2 * N + L)

private theorem size_rot1Layer (N L b sh : ℕ) (hb : b < L) :
    (rot1Layer N L b sh).size = 3 * (2 * N) + 1 := by
  simp [rot1Layer, hb, shift1Win]

private theorem eval_rot1Layer {N L b sh : ℕ} (hb : b < L)
    (win : BitString (2 * N)) (ctrl : BitString L) :
    (rot1Layer N L b sh).eval interpretation (Fin.append win ctrl) =
      Fin.append (if ctrl ⟨b, hb⟩ then rotWin win sh else win) ctrl := by
  have hsh : (shift1Win N sh).eval interpretation win = rotWin win sh :=
    funext fun r => by
      have hN : 0 < N := by
        have := r.isLt
        omega
      simp [shift1Win, hN, rotWin]
  have hL : Fin.append win ctrl ∘ Fin.castAdd L = win := funext fun j => Fin.append_left win ctrl j
  have hR : Fin.append win ctrl ∘ Fin.natAdd (2 * N) = ctrl :=
    funext fun j => Fin.append_right win ctrl j
  simp only [rot1Layer, hb, ↓reduceDIte, Circuit.eval_append, Circuit.eval_comp,
    Circuit.eval_wiring, hL, hR, hsh, Function.comp_def, Fin.append_right, eval_muxCircuit]

private def rot1Circ (N L : ℕ) (fwd : Bool) : Circuit signature (2 * N + L) (2 * N) :=
  (Circuit.wiring signature (Fin.castAdd L)).comp
    (composeChain (Circuit.id signature (2 * N + L))
      ((List.range L).map fun b =>
        rot1Layer N L b (if fwd then 2 ^ b % N else (N - 2 ^ b % N) % N)))

private theorem size_rot1Circ (N L : ℕ) (fwd : Bool) :
    (rot1Circ N L fwd).size = L * (3 * (2 * N) + 1) := by
  have hmap : (((List.range L).map fun b =>
      rot1Layer N L b (if fwd then 2 ^ b % N else (N - 2 ^ b % N) % N)).map Circuit.size) =
      List.replicate L (3 * (2 * N) + 1) := by
    refine List.ext_getElem (by simp) fun b hb _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact size_rot1Layer N L b _ (by simpa using hb)
  simp [rot1Circ, hmap]

private theorem eval_rot1Circ {N L : ℕ} (fwd : Bool)
    (win : BitString (2 * N)) (ctrl : BitString L) :
    (rot1Circ N L fwd).eval interpretation (Fin.append win ctrl) =
      rotWin win (rotShift N L fwd (BitString.equivFin L ctrl)) := by
  have hpref : ∀ m ≤ L,
      ((List.range m).map fun b =>
        rot1Layer N L b (if fwd then 2 ^ b % N else (N - 2 ^ b % N) % N)).foldl
        (fun v c => c.eval interpretation v) (Fin.append win ctrl) =
      Fin.append (rotWin win (rotShift N m fwd (BitString.equivFin L ctrl))) ctrl := by
    intro m hm
    induction m with
    | zero =>
      refine congrArg₂ Fin.append (funext fun i => ?_) rfl
      have hi : i.val / 2 < N := by have := i.isLt; omega
      simp only [rotWin, rotShift, Finset.range_zero, Finset.sum_empty, Nat.add_zero,
        Nat.mod_eq_of_lt hi]
      exact congrArg win (Fin.ext (by dsimp; omega))
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        eval_rot1Layer (by omega : m < L)]
      refine congrArg₂ Fin.append ?_ rfl
      have hbit : ctrl ⟨m, by omega⟩ = (BitString.equivFin L ctrl : ℕ).testBit m :=
        (BitString.testBit_equivFin ctrl ⟨m, by omega⟩).symm
      rw [hbit]
      conv_rhs => rw [rotShift, Finset.sum_range_succ, ← rotShift]
      cases (BitString.equivFin L ctrl : ℕ).testBit m <;> simp [rotWin_comp]
  funext i
  simp only [rot1Circ, Circuit.eval_comp, Circuit.eval_wiring, eval_composeChain,
    Function.comp_apply, Function.comp_id, hpref L le_rfl, Fin.append_left]

private def add1Circ (L : ℕ) : Circuit signature (L + L) (L + 1) :=
  (carryLookahead L).comp
    ((Circuit.id signature (L + L)).append
      (Circuit.oneGate (σ := signature) (.const false) Fin.elim0))

private theorem size_add1Circ_le (L : ℕ) : (add1Circ L).size ≤ 21 * (L + 1) ^ 2 := by
  have h1 := size_carryLookahead_le L
  have h2 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos L)
  simp only [add1Circ, Circuit.size_comp, Circuit.size_append, Circuit.id, Circuit.size_wiring,
    Circuit.size_oneGate, zero_add]
  omega

private theorem eval_add1Circ {L : ℕ} (a b : BitString L) :
    (add1Circ L).eval interpretation (Fin.append a b) =
      (BitString.equivFin (L + 1)).symm
        ⟨(BitString.equivFin L a : ℕ) + (BitString.equivFin L b : ℕ), by
          have := (BitString.equivFin L a).isLt
          have := (BitString.equivFin L b).isLt
          rw [pow_succ']
          omega⟩ := by
  apply (BitString.equivFin (L + 1)).injective
  apply Fin.ext
  rw [Equiv.apply_symm_apply]
  have hf : (Circuit.oneGate (σ := signature) (n := L + L) (.const false) Fin.elim0).eval
      interpretation (Fin.append a b) = fun _ => false := funext fun _ => rfl
  simpa [add1Circ, Circuit.eval_comp, Circuit.eval_append, Circuit.id, Circuit.eval_wiring, hf]
    using val_eval_carryLookahead a b false

/-! ### Multi-tape binary-window step combinator (`simStepAux` / `simStepCode`) -/

/-- Extract the center `2 * (2 * P - 1)` bits from a `2 * (4 * P - 1)`-bit window. -/
@[expose] def midSlice {P : ℕ} (w : BitString (2 * (4 * P - 1))) :
    BitString (2 * (2 * P - 1)) := fun i => w ⟨2 * P + i.val, by have := i.isLt; omega⟩

private def outerSlice {P : ℕ} (w : BitString (2 * (4 * P - 1))) :
    BitString (4 * P) := fun i =>
  if i.val < 2 * P then w ⟨i.val, by have := i.isLt; omega⟩
  else w ⟨2 * (2 * P - 1) + i.val, by have := i.isLt; omega⟩

/-- Splice updated center bits `mid` back into a `2 * (4 * P - 1)`-bit window `w`. -/
@[expose] def spliceWin {P : ℕ} (mid : BitString (2 * (2 * P - 1)))
    (w : BitString (2 * (4 * P - 1))) : BitString (2 * (4 * P - 1)) := fun i =>
  if h : 2 * P ≤ i.val ∧ i.val < 2 * P + 2 * (2 * P - 1) then mid ⟨i.val - 2 * P, by omega⟩
  else w i

private def split1Win (P : ℕ) :
    Circuit signature (2 * (4 * P - 1)) (2 * (2 * P - 1) + 4 * P) :=
  Circuit.wiring signature fun i =>
    if hP : 0 < P then
      if h1 : i.val < 2 * (2 * P - 1) then ⟨2 * P + i.val, by omega⟩
      else if h2 : i.val < 2 * (2 * P - 1) + 2 * P then ⟨i.val - 2 * (2 * P - 1), by omega⟩
      else ⟨2 * P + 2 * (2 * P - 1) + (i.val - (2 * (2 * P - 1) + 2 * P)), by have := i.isLt; omega⟩
    else ⟨0, by have := i.isLt; simp [Nat.eq_zero_of_not_pos hP] at this⟩

private def join1Win (P : ℕ) :
    Circuit signature (2 * (2 * P - 1) + 4 * P) (2 * (4 * P - 1)) :=
  Circuit.wiring signature fun i =>
    if hP : 0 < P then
      if h1 : i.val < 2 * P then ⟨2 * (2 * P - 1) + i.val, by omega⟩
      else if h2 : i.val < 2 * P + 2 * (2 * P - 1) then ⟨i.val - 2 * P, by omega⟩
      else ⟨2 * (2 * P - 1) + 2 * P + (i.val - (2 * P + 2 * (2 * P - 1))), by have := i.isLt; omega⟩
    else ⟨0, by have := i.isLt; simp [Nat.eq_zero_of_not_pos hP] at this⟩

private theorem eval_split1Win {P : ℕ} (w : BitString (2 * (4 * P - 1))) :
    (split1Win P).eval interpretation w = Fin.append (midSlice w) (outerSlice w) := by
  funext i
  have hP : 0 < P := by have := i.isLt; omega
  simp only [split1Win, Circuit.eval_wiring, Function.comp_apply, hP, ↓reduceDIte]
  by_cases h1 : i.val < 2 * (2 * P - 1)
  · rw [dite_eq_left h1, BitString.append_apply_lt _ _ i h1]; rfl
  · rw [dite_eq_right h1, BitString.append_apply_ge _ _ i h1]
    by_cases h2 : i.val < 2 * (2 * P - 1) + 2 * P
    · simp [h2, outerSlice, show i.val - 2 * (2 * P - 1) < 2 * P by omega]
    · simp only [h2, ↓reduceDIte, outerSlice, show ¬ (i.val - 2 * (2 * P - 1) < 2 * P) by omega,
        ↓reduceIte]
      exact congrArg w (Fin.ext (by dsimp; omega))

private theorem eval_join1Win {P : ℕ} (mid : BitString (2 * (2 * P - 1)))
    (w : BitString (2 * (4 * P - 1))) :
    (join1Win P).eval interpretation (Fin.append mid (outerSlice w)) = spliceWin mid w := by
  funext i
  have hP : 0 < P := by have := i.isLt; omega
  simp only [join1Win, Circuit.eval_wiring, Function.comp_apply, hP, ↓reduceDIte, spliceWin]
  by_cases h1 : i.val < 2 * P
  · rw [dite_eq_left h1, BitString.append_apply_ge mid _ _ (by dsimp; omega)]
    simp [h1, outerSlice]
  · by_cases h2 : i.val < 2 * P + 2 * (2 * P - 1)
    · rw [dite_eq_right h1, dite_eq_left h2, BitString.append_apply_lt mid _ _ (by dsimp; omega)]
      simp [show 2 * P ≤ i.val ∧ i.val < 2 * P + 2 * (2 * P - 1) by omega]
    · rw [dite_eq_right h1, dite_eq_right h2, BitString.append_apply_ge mid _ _ (by dsimp; omega)]
      simp only [show ¬ (2 * P ≤ i.val ∧ i.val < 2 * P + 2 * (2 * P - 1)) by omega, ↓reduceDIte,
        outerSlice, show ¬ (2 * (2 * P - 1) + 2 * P + (i.val - (2 * P + 2 * (2 * P - 1))) -
          2 * (2 * P - 1) < 2 * P) by omega, ↓reduceIte]
      exact congrArg w (Fin.ext (by dsimp; omega))

private def epochPre (S H P E : ℕ) :
    Circuit signature ((S + H * (2 * (4 * P - 1))) + (P * 2 + E))
      (((S + H * (2 * (2 * P - 1))) + P * 2) + (H * (4 * P) + E)) :=
  let Nd := 2 * P - 1
  (perm4Circ (S + H * (2 * Nd)) (H * (4 * P)) (P * 2) E).comp
    (((assocLCirc S (H * (2 * Nd)) (H * (4 * P))).comp
      ((Circuit.id signature S).parallel
        ((unzipBlocksCirc H (2 * Nd) (4 * P)).comp ((split1Win P).replicate H)))).parallel
      (Circuit.id signature (P * 2 + E)))

private def epochPost (S H P L E : ℕ) :
    Circuit signature (((S + H * (2 * (2 * P - 1))) + H * L) + (H * (4 * P) + E))
      ((S + H * (2 * (4 * P - 1))) + (H * L + E)) :=
  let Nd := 2 * P - 1
  (((((Circuit.id signature S).parallel
    (((join1Win P).replicate H).comp (zipBlocksCirc H (2 * Nd) (4 * P)))).comp
      (assocRCirc S (H * (2 * Nd)) (H * (4 * P))))).parallel
    (Circuit.id signature (H * L + E))).comp
    (perm4Circ (S + H * (2 * Nd)) (H * L) (H * (4 * P)) E)

private def runEpoch (S H P L E : ℕ)
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L)) :
    Circuit signature ((S + H * (2 * (4 * P - 1))) + (P * 2 + E))
      ((S + H * (2 * (4 * P - 1))) + (H * L + E)) :=
  (epochPost S H P L E).comp
    ((prev.parallel (Circuit.id signature (H * (4 * P) + E))).comp (epochPre S H P E))

private theorem size_runEpoch (S H P L E : ℕ)
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L)) :
    (runEpoch S H P L E prev).size = prev.size := by
  simp [runEpoch, epochPre, epochPost, perm4Circ, assocLCirc, assocRCirc, split1Win,
    join1Win, zipBlocksCirc, unzipBlocksCirc]

private theorem eval_runEpoch {S H P L E : ℕ}
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L))
    (st st' : BitString S) (w : Fin H → BitString (2 * (4 * P - 1)))
    (mid' : Fin H → BitString (2 * (2 * P - 1))) (s : BitString (P * 2))
    (u : BitString (H * L)) (extra : BitString E)
    (hprev : prev.eval interpretation
        (Fin.append (Fin.append st (BitString.blocksEquiv.symm (fun t => midSlice (w t)))) s) =
      Fin.append (Fin.append st' (BitString.blocksEquiv.symm mid')) u) :
    (runEpoch S H P L E prev).eval interpretation
      (Fin.append (Fin.append st (BitString.blocksEquiv.symm w)) (Fin.append s extra)) =
      Fin.append (Fin.append st' (BitString.blocksEquiv.symm fun t => spliceWin (mid' t) (w t)))
        (Fin.append u extra) := by
  simp only [runEpoch, epochPre, epochPost, Circuit.eval_comp, eval_parallel_append,
    Circuit.eval_wiring, Function.comp_id, eval_replicate_blocks, eval_split1Win,
    eval_unzipBlocksCirc, eval_assocLCirc, eval_perm4Circ, hprev, eval_assocRCirc,
    eval_zipBlocksCirc, eval_join1Win]

private def rotWinH (S H N L E cShift : ℕ) (fwd : Bool) :
    Circuit signature ((S + H * (2 * N)) + (H * L + E)) ((S + H * (2 * N)) + (H * L + E)) :=
  let rotCore : Circuit signature (H * (2 * N) + H * L) (H * (2 * N)) :=
    ((rot1Circ N L fwd).replicate H).comp
      ((zipBlocksCirc H (2 * N) L).comp
        (((shift1Win N cShift).replicate H).parallel (Circuit.id signature (H * L))))
  let dupU : Circuit signature (H * (2 * N) + H * L) (H * (2 * N) + H * L) :=
    rotCore.append (Circuit.wiring signature (Fin.natAdd (H * (2 * N))))
  (assocLCirc S (H * (2 * N)) (H * L + E)).comp
    (((Circuit.id signature S).parallel
      ((assocRCirc (H * (2 * N)) (H * L) E).comp
        ((dupU.parallel (Circuit.id signature E)).comp
          (assocLCirc (H * (2 * N)) (H * L) E)))).comp
      (assocRCirc S (H * (2 * N)) (H * L + E)))

private theorem size_rotWinH (S H N L E cShift : ℕ) (fwd : Bool) :
    (rotWinH S H N L E cShift fwd).size = H * (L * (3 * (2 * N) + 1)) := by
  simp [rotWinH, size_rot1Circ, shift1Win, zipBlocksCirc, assocLCirc, assocRCirc]

private theorem eval_rotWinH {S H N L E cShift : ℕ} (fwd : Bool)
    (st : BitString S) (w : Fin H → BitString (2 * N)) (u : Fin H → Fin (2 ^ L))
    (extra : BitString E) :
    (rotWinH S H N L E cShift fwd).eval interpretation
      (Fin.append (Fin.append st (BitString.blocksEquiv.symm w))
        (Fin.append (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t))
          extra)) =
      Fin.append (Fin.append st (BitString.blocksEquiv.symm fun t =>
        rotWin (w t) (cShift + rotShift N L fwd (u t).val)))
        (Fin.append (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t))
          extra) := by
  have hsh (t : Fin H) :
      (shift1Win N cShift).eval interpretation (w t) = rotWin (w t) cShift :=
    funext fun r => by
      have hN : 0 < N := by
        have := r.isLt
        omega
      simp [shift1Win, hN, rotWin]
  have hdup : ((((rot1Circ N L fwd).replicate H).comp ((zipBlocksCirc H (2 * N) L).comp
      (((shift1Win N cShift).replicate H).parallel (Circuit.id signature (H * L))))).append
      (Circuit.wiring signature (Fin.natAdd (H * (2 * N))))).eval interpretation
      (Fin.append (BitString.blocksEquiv.symm w)
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t))) =
      Fin.append (BitString.blocksEquiv.symm fun t =>
        rotWin (w t) (cShift + rotShift N L fwd (u t).val))
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t)) := by
    rw [Circuit.eval_append, Circuit.eval_wiring]
    have hr : Fin.append (BitString.blocksEquiv.symm w)
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t)) ∘
        Fin.natAdd (H * (2 * N)) =
        BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u t) :=
      funext fun j => Fin.append_right _ _ j
    rw [hr]
    simp only [Circuit.eval_comp, eval_parallel_append, Circuit.eval_wiring, Function.comp_id,
      eval_replicate_blocks, hsh, eval_zipBlocksCirc, eval_rot1Circ fwd,
      Equiv.apply_symm_apply, rotWin_comp]
  simp only [rotWinH, Circuit.eval_comp, eval_assocRCirc, eval_parallel_append,
    Circuit.eval_wiring, Function.comp_id, eval_assocLCirc, hdup]

private def addWinH (S H N L : ℕ) :
    Circuit signature ((S + H * (2 * N)) + (H * L + H * L))
      ((S + H * (2 * N)) + H * (L + 1)) :=
  (Circuit.id signature (S + H * (2 * N))).parallel
    (((add1Circ L).replicate H).comp (zipBlocksCirc H L L))

private theorem eval_addWinH {S H N L : ℕ} (p : BitString (S + H * (2 * N)))
    (u₀ u₁ : Fin H → Fin (2 ^ L)) :
    (addWinH S H N L).eval interpretation
      (Fin.append p (Fin.append
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u₀ t))
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u₁ t)))) =
      Fin.append p (BitString.blocksEquiv.symm fun t =>
        (BitString.equivFin (L + 1)).symm ⟨(u₀ t).val + (u₁ t).val, by
          linarith [(u₀ t).isLt, (u₁ t).isLt, pow_succ' 2 L]⟩) := by
  simp only [addWinH, eval_parallel_append, Circuit.eval_wiring, Function.comp_id,
    Circuit.eval_comp, eval_zipBlocksCirc, eval_replicate_blocks, eval_add1Circ,
    Equiv.apply_symm_apply]

/-- Constructive five-stage binary-window doubling step: lifts a `P`-step simulator on
`(2 * P - 1)`-cell windows to a `2 * P`-step simulator on `(4 * P - 1)`-cell windows. -/
def simStepAux (S H P L : ℕ)
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L)) :
    Circuit signature ((S + H * (2 * (4 * P - 1))) + (P * 2 + P * 2))
      ((S + H * (2 * (4 * P - 1))) + H * (L + 1)) :=
  let N := 4 * P - 1
  let s1 := runEpoch S H P L (P * 2) prev
  let s2 := rotWinH S H N L (P * 2) (N - P) true
  let s2b := (Circuit.id signature (S + H * (2 * N))).parallel (swapCirc (H * L) (P * 2))
  let s3 := runEpoch S H P L (H * L) prev
  let s3b := (Circuit.id signature (S + H * (2 * N))).parallel (swapCirc (H * L) (H * L))
  let s4 := rotWinH S H N L (H * L) P false
  (addWinH S H N L).comp (s4.comp (s3b.comp (s3.comp (s2b.comp (s2.comp s1)))))

/-- Explicit gate-count recurrence for `simStepAux`. -/
theorem size_simStepAux_le (S H P L : ℕ)
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L)) :
    (simStepAux S H P L prev).size ≤
      2 * prev.size + 48 * H * L * P + 23 * H * (L + 1) ^ 2 := by
  have hsz : (simStepAux S H P L prev).size =
      2 * prev.size + 2 * (H * (L * (3 * (2 * (4 * P - 1)) + 1))) + H * (add1Circ L).size := by
    simp [simStepAux, size_runEpoch, size_rotWinH, addWinH, zipBlocksCirc, swapCirc]
    ring
  rw [hsz]
  have hrot : 2 * (H * (L * (3 * (2 * (4 * P - 1)) + 1))) ≤
      48 * H * L * P + 2 * H * (L + 1) ^ 2 := by
    have h4 : 3 * (2 * (4 * P - 1)) + 1 ≤ 24 * P + 1 := by omega
    have hL : L ≤ (L + 1) ^ 2 := by nlinarith
    have h1 := Nat.mul_le_mul_left (2 * H * L) h4
    have h2 : 2 * H * L * 1 ≤ 2 * H * (L + 1) ^ 2 := by
      rw [Nat.mul_one]
      exact Nat.mul_le_mul_left (2 * H) hL
    nlinarith
  have hadd : H * (add1Circ L).size ≤ 21 * H * (L + 1) ^ 2 := by
    have := Nat.mul_le_mul_left H (size_add1Circ_le L)
    linarith
  linarith

/-- Exact semantic evaluation of `simStepAux` across all five stages. -/
theorem eval_simStepAux {S H P L : ℕ}
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L))
    (st₀ st₁ st₂ : BitString S) (w₀ : Fin H → BitString (2 * (4 * P - 1)))
    (mid₁ mid₂ : Fin H → BitString (2 * (2 * P - 1))) (s₀ s₁ : BitString (P * 2))
    (u₀ u₁ : Fin H → Fin (2 ^ L))
    (hprev₀ : prev.eval interpretation
        (Fin.append (Fin.append st₀ (BitString.blocksEquiv.symm fun t => midSlice (w₀ t))) s₀) =
      Fin.append (Fin.append st₁ (BitString.blocksEquiv.symm mid₁))
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u₀ t)))
    (hprev₁ : prev.eval interpretation
        (Fin.append (Fin.append st₁ (BitString.blocksEquiv.symm fun t =>
          midSlice (rotWin (spliceWin (mid₁ t) (w₀ t))
            (4 * P - 1 - P + rotShift (4 * P - 1) L true (u₀ t).val)))) s₁) =
      Fin.append (Fin.append st₂ (BitString.blocksEquiv.symm mid₂))
        (BitString.blocksEquiv.symm fun t => (BitString.equivFin L).symm (u₁ t))) :
    (simStepAux S H P L prev).eval interpretation
      (Fin.append (Fin.append st₀ (BitString.blocksEquiv.symm w₀)) (Fin.append s₀ s₁)) =
      Fin.append (Fin.append st₂ (BitString.blocksEquiv.symm fun t =>
        rotWin
          (spliceWin (mid₂ t) (rotWin (spliceWin (mid₁ t) (w₀ t))
            (4 * P - 1 - P + rotShift (4 * P - 1) L true (u₀ t).val)))
          (P + rotShift (4 * P - 1) L false (u₀ t).val)))
        (BitString.blocksEquiv.symm fun t =>
          (BitString.equivFin (L + 1)).symm ⟨(u₀ t).val + (u₁ t).val, by
            linarith [(u₀ t).isLt, (u₁ t).isLt, pow_succ' 2 L]⟩) := by
  unfold simStepAux
  simp only [Circuit.eval_comp]
  rw [eval_runEpoch prev st₀ st₁ w₀ mid₁ s₀ _ s₁ hprev₀,
    eval_rotWinH true st₁ _ u₀ s₁, eval_parallel_append, Circuit.eval_wiring, Function.comp_id,
    eval_swapCirc, eval_runEpoch prev st₁ st₂ _ mid₂ s₁ _ _ hprev₁, eval_parallel_append,
    Circuit.eval_wiring, Function.comp_id, eval_swapCirc, eval_rotWinH false st₂ _ u₀ _,
    eval_addWinH _ u₀ u₁]

/-! ### Uniform polynomial-time code generation for `simStepAux` -/

private theorem computableCircuitCode_swapCirc {α : Type} {enc : α ↪ List Bool} {A B : α → ℕ}
    (hA : ComputableInPolyTime A enc encUnary) (hB : ComputableInPolyTime B enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => swapCirc (A a) (B a)) enc encOp := by
  unfold swapCirc
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => B a + A a)
  have hi := withFinUnary_val_bin (enc := enc) (fun a => B a + A a)
  have hAb := ComputableInPolyTime.unary_to_binary.comp (hA.comp hq)
  have hBb := ComputableInPolyTime.unary_to_binary.comp (hB.comp hq)
  polytime

private theorem computableCircuitCode_assocL {α : Type} {enc : α ↪ List Bool} {A B C : α → ℕ}
    (hA : ComputableInPolyTime A enc encUnary) (hB : ComputableInPolyTime B enc encUnary)
    (hC : ComputableInPolyTime C enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => assocLCirc (A a) (B a) (C a)) enc encOp :=
  Circuit.computableCircuitCode_wiring (by polytime)
    (withFinUnary_val_bin (enc := enc) (fun a => A a + B a + C a))

private theorem computableCircuitCode_assocR {α : Type} {enc : α ↪ List Bool} {A B C : α → ℕ}
    (hA : ComputableInPolyTime A enc encUnary) (hB : ComputableInPolyTime B enc encUnary)
    (hC : ComputableInPolyTime C enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => assocRCirc (A a) (B a) (C a)) enc encOp :=
  Circuit.computableCircuitCode_wiring (by polytime)
    (withFinUnary_val_bin (enc := enc) (fun a => A a + (B a + C a)))

private theorem computableCircuitCode_perm4 {α : Type} {enc : α ↪ List Bool} {A B C D : α → ℕ}
    (hA : ComputableInPolyTime A enc encUnary) (hB : ComputableInPolyTime B enc encUnary)
    (hC : ComputableInPolyTime C enc encUnary) (hD : ComputableInPolyTime D enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => perm4Circ (A a) (B a) (C a) (D a)) enc encOp := by
  unfold perm4Circ
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => A a + C a + (B a + D a))
  have hi := withFinUnary_val_bin (enc := enc) (fun a => A a + C a + (B a + D a))
  have hAb := ComputableInPolyTime.unary_to_binary.comp (hA.comp hq)
  have hBb := ComputableInPolyTime.unary_to_binary.comp (hB.comp hq)
  have hCb := ComputableInPolyTime.unary_to_binary.comp (hC.comp hq)
  polytime

private theorem computableCircuitCode_zipBlocks {α : Type} {enc : α ↪ List Bool} (H : ℕ)
    {A B : α → ℕ} (hA : ComputableInPolyTime A enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => zipBlocksCirc H (A a) (B a)) enc encOp := by
  unfold zipBlocksCirc
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val, Fin.val_castAdd, Fin.val_natAdd]
  have hq := withFinUnary_fst (enc := enc) (fun a => H * (A a + B a))
  have hi := withFinUnary_val_bin (enc := enc) (fun a => H * (A a + B a))
  have hAb := ComputableInPolyTime.unary_to_binary.comp (hA.comp hq)
  have hBb := ComputableInPolyTime.unary_to_binary.comp (hB.comp hq)
  polytime

private theorem computableCircuitCode_unzipBlocks {α : Type} {enc : α ↪ List Bool} (H : ℕ)
    {A B : α → ℕ} (hA : ComputableInPolyTime A enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => unzipBlocksCirc H (A a) (B a)) enc encOp := by
  unfold unzipBlocksCirc
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => H * A a + H * B a)
  have hi := withFinUnary_val_bin (enc := enc) (fun a => H * A a + H * B a)
  have hAb := ComputableInPolyTime.unary_to_binary.comp (hA.comp hq)
  have hBb := ComputableInPolyTime.unary_to_binary.comp (hB.comp hq)
  polytime

private theorem computableCircuitCode_shift1Win {α : Type} {enc : α ↪ List Bool}
    {N cShift : α → ℕ} (hN : ComputableInPolyTime N enc encUnary)
    (hc : ComputableInPolyTime cShift enc encNat) :
    Circuit.ComputableCircuitCode (fun a => shift1Win (N a) (cShift a)) enc encOp := by
  unfold shift1Win
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => 2 * N a)
  have hi := withFinUnary_val_bin (enc := enc) (fun a => 2 * N a)
  have hNb := ComputableInPolyTime.unary_to_binary.comp (hN.comp hq)
  have hcb := hc.comp hq
  polytime

private theorem computableCircuitCode_natAdd {α : Type} {enc : α ↪ List Bool}
    {A B : α → ℕ} (hA : ComputableInPolyTime A enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary) :
    Circuit.ComputableCircuitCode (σ := signature)
      (fun a => Circuit.wiring signature (Fin.natAdd (A a) : Fin (B a) → Fin (A a + B a)))
      enc encOp :=
  Circuit.computableCircuitCode_wiring hB (by
    simp only [Fin.val_natAdd]
    have hq := withFinUnary_fst (enc := enc) B
    have hi := withFinUnary_val_bin (enc := enc) B
    have hAb := ComputableInPolyTime.unary_to_binary.comp (hA.comp hq)
    polytime)

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_rot1Layer_code (fwd : Bool) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ =>
      (rot1Layer q.1.1 q.1.2 q.2
        (if fwd then 2 ^ q.2 % q.1.1 else (q.1.1 - 2 ^ q.2 % q.1.1) % q.1.1)).code)
      (encProd (encProd encUnary encUnary) encUnary) encCode := by
  let encQ := encProd (encProd encUnary encUnary) encUnary
  let Q := (ℕ × ℕ) × ℕ
  have hN : ComputableInPolyTime (fun q : Q => q.1.1) encQ encUnary := by polytime
  have h2N : ComputableInPolyTime (fun q : Q => 2 * q.1.1) encQ encUnary := by polytime
  have hL : ComputableInPolyTime (fun q : Q => q.1.2) encQ encUnary := by polytime
  have hb : ComputableInPolyTime (fun q : Q => q.2) encQ encUnary := by polytime
  have hNb := unary_to_binary.comp hN
  have h2b := binary_two_pow.comp hb
  have hWB := unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun q : Q => 2 * q.1.1 + q.1.2) encQ encUnary)
  have hsh : ComputableInPolyTime (fun q : Q =>
      if fwd then 2 ^ q.2 % q.1.1 else (q.1.1 - 2 ^ q.2 % q.1.1) % q.1.1) encQ encNat := by
    polytime
  have hwinIn : ComputableCircuitCode (σ := signature)
      (fun q : Q => wiring signature (Fin.castAdd q.1.2 : Fin (2 * q.1.1) → _)) encQ encOp :=
    computableCircuitCode_wiring h2N (withFinUnary_val_bin (enc := encQ) (fun q : Q => 2 * q.1.1))
  have hrotIn := computableCircuitCode_comp hWB (computableCircuitCode_shift1Win hN hsh) hwinIn
  have hbody := computableInPolyTime_compCode hWB
    (computableCircuitCode_muxCircuit h2N).computableInPolyTime
    (computableInPolyTime_appendCode hWB (by polytime : ComputableInPolyTime
      (fun q : Q => (([], [2 * q.1.1 + q.2]) : List (Op × List ℕ) × List ℕ)) encQ encCode)
      (computableCircuitCode_append hWB hrotIn hwinIn).computableInPolyTime)
  have hthen := computableInPolyTime_appendCode hWB hbody
    (computableCircuitCode_natAdd h2N hL).computableInPolyTime
  refine ((by polytime : ComputableInPolyTime (fun q : Q => decide (q.2 < q.1.2)) encQ encBool).ite
    hthen (computableCircuitCode_id (σ := signature) (n := fun q : Q => 2 * q.1.1 + q.1.2)
      (by polytime)).computableInPolyTime).of_enc_eq fun q => congrArg encCode <| by
      unfold rot1Layer
      by_cases hlt : q.2 < q.1.2
      · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, code_append, code_comp, code_wiring,
          List.ofFn_succ, List.ofFn_zero, Fin.val_natAdd, Function.comp_apply]
      · simp [hlt]

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_rot1Circ_code (fwd : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (rot1Circ p.1 p.2 fwd).code)
      (encProd encUnary encUnary) encCode := by
  let encNL := encProd encUnary encUnary
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.1 + p.2) encNL encUnary := by polytime
  have hWB := unary_to_binary.comp hW
  have hsteps := mapWithInput (f := fun (p : ℕ × ℕ) (b : ℕ) =>
      (rot1Layer p.1 p.2 b (if fwd then 2 ^ b % p.1 else (p.1 - 2 ^ b % p.1) % p.1)).code)
    (range.comp (snd _ _)) (computableInPolyTime_rot1Layer_code fwd)
  have hbody := computableInPolyTime_code_composeChain
    (steps := fun p : ℕ × ℕ => (List.range p.2).map fun b =>
      rot1Layer p.1 p.2 b (if fwd then 2 ^ b % p.1 else (p.1 - 2 ^ b % p.1) % p.1))
    hWB (computableCircuitCode_id hW).computableInPolyTime
    (hsteps.of_enc_eq fun p => congrArg (encList encCode) (by simp))
    (M := fun p => 2 * (2 * p.1 + p.2) + p.2 * (3 * (2 * p.1) + 1) + 1)
    (PolyBounded.of_forall_le 16 2 fun p => by
      simp only [encNL, Turing.MultiTapeTM.encProd_apply, encUnary_apply, List.length_append,
        length_delimit, List.length_replicate]; nlinarith)
    fun p => by
      have hsz := size_rot1Circ p.1 p.2 fwd
      simp only [rot1Circ, size_comp, size_wiring, size_composeChain, zero_add, add_zero] at hsz
      simp only [Circuit.id, size_wiring, Function.comp_apply]
      rw [hsz]; omega
  exact computableInPolyTime_code_comp hWB
    (computableCircuitCode_wiring (by polytime)
      (withFinUnary_val_bin (enc := encNL) (fun p : ℕ × ℕ => 2 * p.1))).computableInPolyTime hbody

open Circuit ComputableInPolyTime in
private theorem computableCircuitCode_rotWinH {α : Type} {enc : α ↪ List Bool} (S H : ℕ)
    (fwd : Bool) {N L E cShift : α → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hE : ComputableInPolyTime E enc encUnary) (hc : ComputableInPolyTime cShift enc encNat) :
    ComputableCircuitCode
      (fun a => rotWinH S H (N a) (L a) (E a) (cShift a) fwd) enc encOp := by
  unfold rotWinH
  have hA : ComputableInPolyTime (fun a => H * (2 * N a) + H * L a) enc encUnary := by polytime
  have hAB := unary_to_binary.comp hA
  have hWB := unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun a => (S + H * (2 * N a)) + (H * L a + E a)) enc encUnary)
  have hdup := computableCircuitCode_append hAB
    (computableCircuitCode_comp hAB
      (computableCircuitCode_replicate (by polytime) (.const H)
        (computableCircuitCode_of_computableInPolyTime
          ((computableInPolyTime_rot1Circ_code fwd).comp (hN.prod hL))))
      (computableCircuitCode_comp hAB (computableCircuitCode_zipBlocks H (by polytime) hL)
        (computableCircuitCode_parallel (by polytime) (by polytime)
          (computableCircuitCode_replicate (by polytime) (.const H)
            (computableCircuitCode_shift1Win hN hc)) (computableCircuitCode_id (by polytime)))))
    (computableCircuitCode_natAdd (by polytime) (by polytime))
  have hMidB := unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun a => H * (2 * N a) + (H * L a + E a)) enc encUnary)
  exact computableCircuitCode_comp hWB
    (computableCircuitCode_assocL (.const S) (by polytime) (by polytime))
    (computableCircuitCode_comp hWB (computableCircuitCode_parallel (.const S) (by polytime)
        (computableCircuitCode_id (.const S))
        (computableCircuitCode_comp hMidB
          (computableCircuitCode_assocR (by polytime) (by polytime) hE)
          (computableCircuitCode_comp hMidB
            (computableCircuitCode_parallel hA hE hdup (computableCircuitCode_id hE))
            (computableCircuitCode_assocL (by polytime) (by polytime) hE))))
      (computableCircuitCode_assocR (.const S) (by polytime) (by polytime)))

private theorem computableCircuitCode_add1Circ {α : Type} {enc : α ↪ List Bool} {L : α → ℕ}
    (hL : ComputableInPolyTime L enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => add1Circ (L a)) enc encOp := by
  unfold add1Circ
  have h2L : ComputableInPolyTime (fun a => L a + L a) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  have hz : Circuit.ComputableCircuitCode (σ := signature)
      (fun a => Circuit.oneGate (σ := signature) (n := L a + L a) (.const false) Fin.elim0)
      enc encOp :=
    Circuit.computableCircuitCode_of_computableInPolyTime <|
      ((ComputableInPolyTime.const (encOut := encList encGate) [(Op.const false, [])]).prod
        (h2L.cons' (.const []))).of_enc_eq fun _ => rfl
  exact Circuit.computableCircuitCode_comp h2L (computableCircuitCode_carryLookahead hL)
    (Circuit.computableCircuitCode_append h2L (Circuit.computableCircuitCode_id (by polytime)) hz)

private def runEpochCode (S H P L E : ℕ)
    (prevCode : List (Op × List ℕ) × List ℕ) : List (Op × List ℕ) × List ℕ :=
  let Nd := 2 * P - 1
  let wIn := (S + H * (2 * (4 * P - 1))) + (P * 2 + E)
  let parMid := parallelCode ((S + H * (2 * Nd)) + P * 2) (H * (4 * P) + E)
    prevCode (Circuit.id signature (H * (4 * P) + E)).code
  Circuit.compCode wIn (epochPost S H P L E).code
    (Circuit.compCode wIn parMid (epochPre S H P E).code)

private theorem computableCircuitCode_split1Win {α : Type} {enc : α ↪ List Bool} {P : α → ℕ}
    (hP : ComputableInPolyTime P enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => split1Win (P a)) enc encOp := by
  unfold split1Win
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => 2 * (2 * P a - 1) + 4 * P a)
  have hi := withFinUnary_val_bin (enc := enc) (fun a => 2 * (2 * P a - 1) + 4 * P a)
  have hPb := ComputableInPolyTime.unary_to_binary.comp (hP.comp hq)
  polytime

private theorem computableCircuitCode_join1Win {α : Type} {enc : α ↪ List Bool} {P : α → ℕ}
    (hP : ComputableInPolyTime P enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => join1Win (P a)) enc encOp := by
  unfold join1Win
  refine Circuit.computableCircuitCode_wiring (by polytime) ?_
  simp only [apply_dite Fin.val]
  have hq := withFinUnary_fst (enc := enc) (fun a => 2 * (4 * P a - 1))
  have hi := withFinUnary_val_bin (enc := enc) (fun a => 2 * (4 * P a - 1))
  have hPb := ComputableInPolyTime.unary_to_binary.comp (hP.comp hq)
  polytime

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_epochPre {α : Type} {enc : α ↪ List Bool} (S H : ℕ)
    {P E : α → ℕ} (hP : ComputableInPolyTime P enc encUnary)
    (hE : ComputableInPolyTime E enc encUnary) :
    ComputableInPolyTime (fun a => (epochPre S H (P a) (E a)).code) enc encCode :=
  (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
    (computableCircuitCode_perm4 (by polytime) (by polytime) (by polytime) hE)
    (computableCircuitCode_parallel (by polytime) (by polytime)
      (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
        (computableCircuitCode_assocL (.const S) (by polytime) (by polytime))
        (computableCircuitCode_parallel (.const S) (by polytime)
          (computableCircuitCode_id (.const S))
          (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
            (computableCircuitCode_unzipBlocks H (by polytime) (by polytime))
            (computableCircuitCode_replicate (by polytime) (.const H)
              (computableCircuitCode_split1Win hP)))))
      (computableCircuitCode_id (by polytime)))).computableInPolyTime

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_epochPost {α : Type} {enc : α ↪ List Bool} (S H : ℕ)
    {P L E : α → ℕ} (hP : ComputableInPolyTime P enc encUnary)
    (hL : ComputableInPolyTime L enc encUnary) (hE : ComputableInPolyTime E enc encUnary) :
    ComputableInPolyTime (fun a => (epochPost S H (P a) (L a) (E a)).code) enc encCode :=
  (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
    (computableCircuitCode_parallel (by polytime) (by polytime)
      (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
        (computableCircuitCode_parallel (.const S) (by polytime)
          (computableCircuitCode_id (.const S))
          (computableCircuitCode_comp (unary_to_binary.comp (by polytime))
            (computableCircuitCode_replicate (by polytime) (.const H)
              (computableCircuitCode_join1Win hP))
            (computableCircuitCode_zipBlocks H (by polytime) (by polytime))))
        (computableCircuitCode_assocR (.const S) (by polytime) (by polytime)))
      (computableCircuitCode_id (by polytime)))
    (computableCircuitCode_perm4 (by polytime) (by polytime) (by polytime) hE)).computableInPolyTime

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_runEpochCode {α : Type} {enc : α ↪ List Bool} (S H : ℕ)
    {P L E : α → ℕ} {pc : α → List (Op × List ℕ) × List ℕ}
    (hP : ComputableInPolyTime P enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hE : ComputableInPolyTime E enc encUnary) (hpc : ComputableInPolyTime pc enc encCode) :
    ComputableInPolyTime (fun a => runEpochCode S H (P a) (L a) (E a) (pc a)) enc encCode := by
  unfold runEpochCode
  have hWinB := unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun a => (S + H * (2 * (4 * P a - 1))) + (P a * 2 + E a)) enc encUnary)
  have hparMid := computableInPolyTime_parallelCode
    (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun a => (S + H * (2 * (2 * P a - 1))) + P a * 2) enc encUnary))
    (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun a => H * (4 * P a) + E a) enc encUnary))
    hpc
    (computableCircuitCode_id (σ := signature) (encOp := encOp)
      (n := fun a => H * (4 * P a) + E a) (by polytime)).computableInPolyTime
  exact computableInPolyTime_compCode hWinB (computableInPolyTime_epochPost S H hP hL hE)
    (computableInPolyTime_compCode hWinB hparMid (computableInPolyTime_epochPre S H hP hE))

/-- Constructive serialized circuit-code transformer matching `simStepAux`. -/
def simStepCode (S H P L : ℕ) (prevCode : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  let N := 4 * P - 1
  let wIn := (S + H * (2 * N)) + (P * 2 + P * 2)
  let s1 := runEpochCode S H P L (P * 2) prevCode
  let s2 := (rotWinH S H N L (P * 2) (N - P) true).code
  let s2b := ((Circuit.id signature (S + H * (2 * N))).parallel (swapCirc (H * L) (P * 2))).code
  let s3 := runEpochCode S H P L (H * L) prevCode
  let s3b := ((Circuit.id signature (S + H * (2 * N))).parallel (swapCirc (H * L) (H * L))).code
  let s4 := (rotWinH S H N L (H * L) P false).code
  Circuit.compCode wIn (addWinH S H N L).code (Circuit.compCode wIn s4 (Circuit.compCode wIn s3b
    (Circuit.compCode wIn s3 (Circuit.compCode wIn s2b (Circuit.compCode wIn s2 s1)))))

/-- Exact serialization identity for `simStepAux`. -/
theorem code_simStepAux (S H P L : ℕ)
    (prev : Circuit signature ((S + H * (2 * (2 * P - 1))) + P * 2)
      ((S + H * (2 * (2 * P - 1))) + H * L)) :
    (simStepAux S H P L prev).code = simStepCode S H P L prev.code := by
  simp only [simStepAux, simStepCode, runEpoch, runEpochCode, Circuit.code_comp, parallelCode_code]

/-- Uniform polynomial-time code generation for `simStepCode`. -/
theorem computableInPolyTime_simStepCode (S H : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) => simStepCode S H q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encCode) encCode := by
  let encQ := encProd (encProd encUnary encUnary) encCode
  have hP : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => q.1.1) encQ encUnary := by polytime
  have hL : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => q.1.2) encQ encUnary := by polytime
  have hC : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => q.2) encQ encCode :=
    ComputableInPolyTime.snd _ _
  have hNu : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => 4 * q.1.1 - 1) encQ encUnary := by
    polytime
  have hWinB := ComputableInPolyTime.unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × _ =>
      (S + H * (2 * (4 * q.1.1 - 1))) + (q.1.1 * 2 + q.1.1 * 2)) encQ encUnary)
  have hP2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => q.1.1 * 2) encQ encUnary := by polytime
  have hHL : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => H * q.1.2) encQ encUnary := by polytime
  have hSW : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => S + H * (2 * (4 * q.1.1 - 1)))
      encQ encUnary := by polytime
  let c {f g} := Circuit.computableInPolyTime_compCode (encOp := encOp) (c := f) (d := g) hWinB
  have hs5 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) =>
      (addWinH S H (4 * q.1.1 - 1) q.1.2).code) encQ encCode :=
    (computableCircuitCode_parallel hSW (by polytime) (Circuit.computableCircuitCode_id hSW)
      (Circuit.computableCircuitCode_comp (ComputableInPolyTime.unary_to_binary.comp (by polytime))
        (Circuit.computableCircuitCode_replicate (by polytime) (.const H)
          (computableCircuitCode_add1Circ hL))
        (computableCircuitCode_zipBlocks H hL hL))).computableInPolyTime
  exact c hs5 (c (computableCircuitCode_rotWinH S H false hNu hL hHL
      (ComputableInPolyTime.unary_to_binary.comp hP)).computableInPolyTime
    (c (computableCircuitCode_parallel hSW (by polytime) (Circuit.computableCircuitCode_id hSW)
        (computableCircuitCode_swapCirc hHL hHL)).computableInPolyTime
      (c (computableInPolyTime_runEpochCode S H hP hL hHL hC)
        (c (computableCircuitCode_parallel hSW (by polytime) (Circuit.computableCircuitCode_id hSW)
            (computableCircuitCode_swapCirc hHL hP2)).computableInPolyTime
          (c (computableCircuitCode_rotWinH S H true hNu hL hP2
              (ComputableInPolyTime.unary_to_binary.comp (by polytime :
                ComputableInPolyTime (fun q : (ℕ × ℕ) × _ => 4 * q.1.1 - 1 - q.1.1)
                  encQ encUnary))).computableInPolyTime
            (computableInPolyTime_runEpochCode S H hP hL hP2 hC))))))

end Cslib.Circuits.Boolean
