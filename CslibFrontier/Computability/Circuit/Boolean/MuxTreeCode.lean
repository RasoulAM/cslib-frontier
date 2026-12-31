/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Data.List.GetD

/-!
# A uniform AND/OR multiplexer tree

The selector bits and their complements are supplied separately so that each internal
node uses two AND gates and one OR gate. The generator enumerates the internal nodes of
a binary heap in reverse order, ensuring that the two children are always available first.

## Main definitions

* `Cslib.Circuits.Boolean.muxTreeCode`: code selecting one of `2^k` data wires.

## Main results

* `Cslib.Circuits.Boolean.isSome_muxTreeCode`: the generated code is well formed.
* `Cslib.Circuits.Boolean.eval_muxTreeCode`: the output is the data bit at the selector index.
* `Cslib.Circuits.Boolean.computableInPolyTime_muxTreeCode`: uniform generation in polynomial
  time when the number of data wires is given in unary.

## References

This is an original code generator for the standard binary multiplexer tree.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

private def muxTreeOffset (k h : ℕ) : ℕ := 3 * (2 ^ k - 1 - h)

private def muxTreeWire (k h : ℕ) : ℕ :=
  let p := 2 ^ k
  if h < p then p + k + k + muxTreeOffset k h + 2 else h - p

private def muxTreeGate (k i : ℕ) : Op × List ℕ :=
  let p := 2 ^ k
  let h := p - 1 - i / 3
  let r := k - h.size
  let base := p + k + k + muxTreeOffset k h
  if i % 3 = 0 then (.and, [muxTreeWire k (2 * h), p + k + r])
  else if i % 3 = 1 then (.and, [muxTreeWire k (2 * h + 1), p + r])
  else (.or, [base, base + 1])

/-- Select among `2^k` payload wires, followed by the little-endian selector and its negation.
Heap nodes are serialized from leaves toward the root. -/
def muxTreeCode (k : ℕ) : List (Op × List ℕ) × List ℕ :=
  ((List.range (3 * (2 ^ k - 1))).map (muxTreeGate k), [muxTreeWire k 1])

/-- Each internal node contributes exactly three gates. -/
theorem length_muxTreeCode (k : ℕ) :
    (muxTreeCode k).1.length = 3 * (2 ^ k - 1) := by
  simp [muxTreeCode]

/-- The generator writes only AND and OR gates; the complements are inputs. -/
theorem muxTreeCode_gate {k : ℕ} {g : Op × List ℕ} (hg : g ∈ (muxTreeCode k).1) :
    g.1 = .and ∨ g.1 = .or := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  unfold muxTreeGate
  split_ifs <;> simp

/-- A nontrivial selector's only output is a gate, not an input. -/
theorem muxTreeCode_gateOutput {k : ℕ} (hk : 0 < k) :
    ∃ w, (muxTreeCode k).2 = [w] ∧ 2 ^ k + k + k ≤ w := by
  refine ⟨muxTreeWire k 1, rfl, ?_⟩
  have hp : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [muxTreeWire, ite_eq_left (by omega : 1 < 2 ^ k)]
  omega

private theorem muxTreeWire_lt_node {k h u : ℕ} (hhu : h < u) (hu : u < 2 * 2 ^ k) :
    muxTreeWire k u < 2 ^ k + k + k + muxTreeOffset k h := by
  simp only [muxTreeWire, muxTreeOffset]
  split_ifs <;> omega

private theorem isCodeFrom_muxTreeCode (k : ℕ) :
    Program.IsCodeFrom signature (2 ^ k + k + k) 0 (muxTreeCode k).1 := by
  apply Program.isCodeFrom_of_getElem
  intro i hi
  have hi' : i < 3 * (2 ^ k - 1) := by simpa only [length_muxTreeCode] using hi
  simp only [muxTreeCode, List.getElem_map, List.getElem_range]
  let h := 2 ^ k - 1 - i / 3
  have hh : 0 < h ∧ h < 2 ^ k := by dsimp [h]; omega
  have hr : k - h.size < k := by
    have hs := Nat.size_le.mpr hh.2
    have hp := Nat.size_pos.mpr hh.1
    omega
  have hoff : muxTreeOffset k h + i % 3 = i := by
    simp only [muxTreeOffset, h]
    omega
  have hleft := muxTreeWire_lt_node (k := k) (h := h) (u := 2 * h) (by omega) (by omega)
  have hright := muxTreeWire_lt_node (k := k) (h := h) (u := 2 * h + 1) (by omega) (by omega)
  dsimp only [h] at hr hoff hleft hright
  dsimp only [muxTreeGate]
  split_ifs <;> refine ⟨rfl, ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
    rintro w (rfl | rfl) <;> omega

/-- The generated code is accepted by the circuit parser at its specified arities. -/
theorem isSome_muxTreeCode (k : ℕ) :
    (Circuit.ofCode (σ := signature) (2 ^ k + k + k) 1 (muxTreeCode k)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_muxTreeCode k, rfl, ?_⟩
  rw [length_muxTreeCode]
  simp only [muxTreeCode, List.mem_singleton]
  rintro _ rfl
  have hp := Nat.two_pow_pos k
  simp only [muxTreeWire, muxTreeOffset]
  split_ifs <;> omega

private theorem getElem?_muxTreeCode {k h : ℕ} (hpos : 0 < h) (hh : h < 2 ^ k)
    {j : ℕ} (hj : j < 3) :
    (muxTreeCode k).1[muxTreeOffset k h + j]? =
      some (muxTreeGate k (muxTreeOffset k h + j)) := by
  have hi : muxTreeOffset k h + j < 3 * (2 ^ k - 1) := by unfold muxTreeOffset; omega
  simp only [muxTreeCode, List.getElem?_map, List.getElem?_range hi, Option.map_some]

private theorem muxTreeGate_at_node {k h j : ℕ} (hh : h < 2 ^ k) (hj : j < 3) :
    muxTreeGate k (muxTreeOffset k h + j) =
      if j = 0 then (.and, [muxTreeWire k (2 * h), 2 ^ k + k + (k - h.size)])
      else if j = 1 then (.and, [muxTreeWire k (2 * h + 1), 2 ^ k + (k - h.size)])
      else (.or, [2 ^ k + k + k + muxTreeOffset k h, 2 ^ k + k + k + muxTreeOffset k h + 1]) := by
  have hdiv : 2 ^ k - 1 - (muxTreeOffset k h + j) / 3 = h := by unfold muxTreeOffset; omega
  have hmod : (muxTreeOffset k h + j) % 3 = j := by unfold muxTreeOffset; omega
  simp only [muxTreeGate, hdiv, hmod]

private theorem muxHeap_select {α : Type*} {k f : ℕ} (hf : f < 2 ^ k) (value : ℕ → α)
    (hstep : ∀ h, 0 < h → h < 2 ^ k →
      value h = if f.testBit (k - h.size) then value (2 * h + 1) else value (2 * h)) :
    value 1 = value (2 ^ k + f) := by
  let s := 2 ^ k + f
  have hpath (r : ℕ) (hr : r ≤ k) : value (s / 2 ^ r) = value s := by
    induction r with
    | zero => simp
    | succ r ih =>
      let h := s / 2 ^ (r + 1)
      have hlow : 2 ^ (k - (r + 1)) ≤ h :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
          rw [← pow_add, Nat.sub_add_cancel hr]
          exact Nat.le_add_right _ _)
      have hu : h < 2 ^ (k - r) :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
          rw [← pow_add, show k - r + (r + 1) = k + 1 by omega, pow_succ]
          dsimp [s]
          omega)
      have hs : h.size = k - r := by
        have h₂ := Nat.lt_size.mpr hlow
        have h₃ := Nat.size_le.mpr hu
        omega
      have hdiv : s / 2 ^ r / 2 = h := by rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hbit : s.testBit r = f.testBit r := by
        simpa [s, Nat.add_comm, show r < k by omega] using
          (Nat.testBit_add_two_pow_mul (b := 1) hf r)
      have hchild : s / 2 ^ r = 2 * h + (f.testBit r).toNat := by
        have hm : (s / 2 ^ r) % 2 = (f.testBit r).toNat := by rw [← Nat.toNat_testBit, hbit]
        omega
      have hh : h < 2 ^ k := hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      change value h = value s
      rw [hstep h ((Nat.two_pow_pos _).trans_le hlow) hh, show k - h.size = r by omega,
        ← ih (by omega), hchild]
      cases f.testBit r <;> rfl
  have hroot : s / 2 ^ k = 1 := by
    apply Nat.div_eq_of_lt_le <;> dsimp [s] <;> omega
  simpa only [hroot] using hpath k le_rfl

private theorem eval_muxTreeNode {k : ℕ} (input : List Bool) (hx : input.length = 2 ^ k + k + k)
    {h : ℕ} (hpos : 0 < h) (hh : h < 2 ^ k) :
    let value (w : ℕ) := (evalCode interpretation false input (muxTreeCode k).1).getD w false
    let r := k - h.size
    value (muxTreeWire k h) =
      ((value (muxTreeWire k (2 * h)) && value (2 ^ k + k + r)) ||
        (value (muxTreeWire k (2 * h + 1)) && value (2 ^ k + r))) := by
  intro value r
  have hg := isCodeFrom_muxTreeCode k
  rw [← hx] at hg
  have hg0 := getD_evalCode interpretation false input hg
    (getElem?_muxTreeCode hpos hh (j := 0) (by decide))
  have hg1 := getD_evalCode interpretation false input hg
    (getElem?_muxTreeCode hpos hh (j := 1) (by decide))
  have hg2 := getD_evalCode interpretation false input hg
    (getElem?_muxTreeCode hpos hh (j := 2) (by decide))
  rw [muxTreeGate_at_node hh (by decide : 0 < 3)] at hg0
  rw [muxTreeGate_at_node hh (by decide : 1 < 3)] at hg1
  rw [muxTreeGate_at_node hh (by decide : 2 < 3)] at hg2
  let base := 2 ^ k + k + k + muxTreeOffset k h
  have hleft : value base = (value (muxTreeWire k (2 * h)) && value (2 ^ k + k + r)) := by
    simpa [interpretation, hx, value, r, base] using hg0
  have hright : value (base + 1) =
      (value (muxTreeWire k (2 * h + 1)) && value (2 ^ k + r)) := by
    simpa [interpretation, hx, value, r, base, Nat.add_assoc] using hg1
  have hout : value (base + 2) = (value base || value (base + 1)) := by
    simpa [interpretation, hx, value, base, Nat.add_assoc] using hg2
  change value (muxTreeWire k h) = _
  rw [muxTreeWire, ite_eq_left hh, show 2 ^ k + k + k + muxTreeOffset k h + 2 = base + 2 by rfl,
    hout, hleft, hright]

private theorem getD_eval_muxTreeCode {k f : ℕ} (input : List Bool)
    (hx : input.length = 2 ^ k + k + k) (hf : f < 2 ^ k)
    (hbit : ∀ r < k, input.getD (2 ^ k + r) false = f.testBit r)
    (hneg : ∀ r < k, input.getD (2 ^ k + k + r) false = !(f.testBit r)) :
    (evalCode interpretation false input (muxTreeCode k).1).getD (muxTreeWire k 1) false =
      input.getD f false := by
  let value := ((evalCode interpretation false input (muxTreeCode k).1).getD · false)
  have hread (i : ℕ) (hi : i < input.length) : value i = input.getD i false :=
    getD_evalCode_of_lt _ _ _ _ hi
  have hpath := muxHeap_select hf (fun h => value (muxTreeWire k h)) (by
    intro h hpos hh
    let r := k - h.size
    have hr : r < k := by
      have hs := Nat.size_le.mpr hh
      have hp := Nat.size_pos.mpr hpos
      dsimp [r]
      omega
    have he := eval_muxTreeNode input hx hpos hh
    change value (muxTreeWire k h) =
      ((value (muxTreeWire k (2 * h)) && value (2 ^ k + k + r)) ||
        (value (muxTreeWire k (2 * h + 1)) && value (2 ^ k + r))) at he
    rw [he, hread (2 ^ k + k + r) (by rw [hx]; omega), hread (2 ^ k + r) (by rw [hx]; omega),
      hbit r hr, hneg r hr]
    cases f.testBit r <;> simp)
  have hleaf : muxTreeWire k (2 ^ k + f) = f := by
    simp [muxTreeWire, Nat.not_lt_of_ge (Nat.le_add_right (2 ^ k) f)]
  rw [hleaf, hread f (by rw [hx]; omega)] at hpath
  exact hpath

/-- With the selector bits of `f` and their negations, the circuit returns payload bit `f`. -/
theorem eval_muxTreeCode {k f : ℕ} (C : Circuit signature (2 ^ k + k + k) 1)
    (hC : C.code = muxTreeCode k) (x : Fin (2 ^ k + k + k) → Bool) (hf : f < 2 ^ k)
    (hbit : ∀ r < k, (List.ofFn x).getD (2 ^ k + r) false = f.testBit r)
    (hneg : ∀ r < k, (List.ofFn x).getD (2 ^ k + k + r) false = !(f.testBit r)) :
    C.eval interpretation x 0 = (List.ofFn x).getD f false := by
  have ho : (C.outputs 0).toNat = muxTreeWire k 1 := by
    have h := congrArg (fun c : List (Op × List ℕ) × List ℕ => c.2.getD 0 0) hC
    simpa [Circuit.code, muxTreeCode, List.getD_eq_getElem?_getD] using h
  rw [C.eval_eq_getD interpretation false _, hC, ho]
  exact getD_eval_muxTreeCode _ List.length_ofFn hf hbit hneg

section Cost

open ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_muxTreeOffset {k h : α → ℕ}
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hh : ComputableInPolyTime h enc encNat) :
    ComputableInPolyTime (fun x => muxTreeOffset (k x) (h x)) enc encNat :=
  binary_mul' (const 3) (binary_sub' (binary_sub' hp (const 1)) hh)

private theorem computableInPolyTime_muxTreeWire {k h : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hh : ComputableInPolyTime h enc encNat) :
    ComputableInPolyTime (fun x => muxTreeWire (k x) (h x)) enc encNat :=
  ite_decide (binary_lt' hh hp)
    (binary_add' (binary_add' (binary_add' (binary_add' hp hk) hk)
      (computableInPolyTime_muxTreeOffset hp hh)) (const 2)) (binary_sub' hh hp)

private theorem computableInPolyTime_muxTreeGate {k i : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encNat)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => muxTreeGate (k x) (i x)) enc encGate := by
  have node := binary_sub' (binary_sub' hp (const 1)) (binary_div' hi (const 3))
  have slot := binary_sub' hk (unary_to_binary.comp (binary_size.comp node))
  have base := binary_add' (binary_add' (binary_add' hp hk) hk)
    (computableInPolyTime_muxTreeOffset hp node)
  have left := computableInPolyTime_muxTreeWire hk hp (binary_mul' (const 2) node)
  have right := computableInPolyTime_muxTreeWire hk hp
    (binary_add' (binary_mul' (const 2) node) (const 1))
  have hg₀ := (const (encOut := encOp) Op.and).prod
    (left.cons' ((binary_add' (binary_add' hp hk) slot).cons' (const [])))
  have hg₁ := (const (encOut := encOp) Op.and).prod
    (right.cons' ((binary_add' hp slot).cons' (const [])))
  have hg₂ := (const (encOut := encOp) Op.or).prod
    (base.cons' ((binary_add' base (const 1)).cons' (const [])))
  have op := binary_mod' hi (const 3)
  exact ite_decide (decide_eq' op (const 0)) hg₀
    (ite_decide (decide_eq' op (const 1)) hg₁ hg₂)

/-- Generate the selector in polynomial time given its payload count in unary. -/
theorem computableInPolyTime_muxTreeCode {k : α → ℕ}
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encUnary) :
    ComputableInPolyTime (fun x => muxTreeCode (k x)) enc encCode := by
  have hk : ComputableInPolyTime k enc encUnary := by
    simpa only [Function.comp_def, Nat.clog_pow _ _ Nat.one_lt_two] using
      (unary_clog_const 2).comp hp
  have count := unary_mul' (const 3) (unary_sub' hp (const 1))
  have kb := unary_to_binary.comp hk
  have pb := unary_to_binary.comp hp
  exact (mapWithInput (f := fun x => muxTreeGate (k x)) (range_binary' count)
    (computableInPolyTime_muxTreeGate
    (kb.comp (fst enc encNat)) (pb.comp (fst enc encNat)) (snd enc encNat))).prod
      ((computableInPolyTime_muxTreeWire kb pb (const 1)).cons' (const []))

end Cost

private example :
    let code := muxTreeCode 1
    code.2.map (fun w => (evalCode interpretation false [false, true, true, false] code.1).getD
      w false) = [true] := by decide

end Cslib.Circuits.Boolean
