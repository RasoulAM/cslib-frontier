/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRG.NextBit
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
public import Mathlib.Algebra.LinearRecurrence
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringRegister

/-!
# Linear feedback shift registers are predictable

An `n`-bit linear feedback shift register (LFSR) with a set of tap positions in `{0, …, n - 1}`
holds a state `(b_{n-1}, …, b_0)`. Each clock cycle outputs `b_0`, computes the feedback bit, the
exclusive or of the bits at the tap positions, and shifts the register to
`(b, b_{n-1}, …, b_1)` [Boneh and Shoup, Section 3.8, p. 75][BonehShoup2023].

Here the register is a list of bits starting with `b_0`, and the tap set is a tap mask: a list
`taps` in which position `v` is a tap when `taps[v] = true`. Mask bits beyond the register length
are ignored. The feedback bit is the inner product `Cslib.BitString.listDot taps state`.

Any `n` consecutive output bits are the state of the register at the time the first of them was
output, so they determine all later output bits. In particular output bit `i ≥ n` is the feedback
bit of the `n` bits before it, and the predictor that computes it wins Attack Game 3.2 at every
position `i ≥ n` with probability `1`. The statements hold for every seed, including the
all-zero seed that [BonehShoup2023] excludes.

## Main definitions

* `Cslib.Crypto.PRG.LFSR.step`: one clock cycle.
* `Cslib.Crypto.PRG.LFSR.output`: the first `ℓ` output bits.
* `Cslib.Crypto.PRG.LFSR.outputImpl`: ring-buffer compiler implementation of `output`.
* `Cslib.Crypto.PRG.LFSR.generator`: the register as a generator from `n` bits to `ℓ` bits.
* `Cslib.Crypto.PRG.LFSR.predictor`: the predictor for output bit `i`.
* `Cslib.Crypto.PRG.LFSR.bit`: output bit `i` of the register, for every `i`.
* `Cslib.Crypto.PRG.LFSR.recurrence`: the recurrence of an `n`-bit register over `𝔽₂`.

## Main results

* `Cslib.Crypto.PRG.LFSR.output_eq_outputImpl`: proved `@[csimp]` compiler replacement of
  `output` by `outputImpl`.
* `Cslib.Crypto.PRG.LFSR.drop_output_eq_output_take_drop`: `n` consecutive output bits determine
  all later output bits.
* `Cslib.Crypto.PRG.LFSR.getD_output_add`: the linear recurrence of the output.
* `Cslib.Crypto.PRG.LFSR.listDot_drop_take_generator`: for every seed, output bit `i ≥ n` is the
  feedback bit of the `n` bits before it.
* `Cslib.Crypto.PRG.LFSR.predictionExperiment_predictor`: the predictor is always right.
* `Cslib.Crypto.PRG.LFSR.advantage_predictionTest_predictor`: the test built from the predictor
  has advantage `1 / 2` in Attack Game 3.1.
* `Cslib.Crypto.PRG.LFSR.mkSol_eq_bit`: read in `𝔽₂` through `Cslib.BitString.bitEquiv`, the
  register is the solution of a linear recurrence (Mathlib's `LinearRecurrence`), so the results
  of `Cslib.LinearRecurringSeq` apply to it.
* `Cslib.Crypto.PRG.LFSR.periodic_bit`: when the tap of the oldest bit is set, the output has a
  period of at most `2^n − 1`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 3.8 (pp. 74-77; LFSR definition and Figure 3.10 on p. 75).
-/

public section

namespace Cslib.Crypto.PRG.LFSR

open Probability
open Cslib.BitString (listDot)

/-- One clock cycle of a linear feedback shift register
[Boneh and Shoup, Section 3.8, p. 75][BonehShoup2023]. The register is listed from the bit `b_0`
that is output next, and position `v` is a tap when `taps[v] = true`. The feedback bit
`listDot taps state` enters at the high end and `b_0` leaves. -/
@[expose] def step (taps state : List Bool) : List Bool :=
  (state ++ [listDot taps state]).tail

/-- The first `ℓ` output bits of the register started in `state`: each clock cycle outputs `b_0`
and then applies `step`. An empty register outputs `false`. -/
@[expose] def output (taps : List Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | ℓ + 1, state => state.headD false :: output taps ℓ (step taps state)

@[simp] theorem output_zero (taps state : List Bool) : output taps 0 state = [] := rfl

theorem output_succ (taps : List Bool) (ℓ : ℕ) (state : List Bool) :
    output taps (ℓ + 1) state = state.headD false :: output taps ℓ (step taps state) := rfl

private theorem step_cons (taps : List Bool) (b : Bool) (state : List Bool) :
    step taps (b :: state) = state ++ [listDot taps (b :: state)] := rfl

/-- A clock cycle preserves the register length. -/
@[simp] theorem length_step (taps state : List Bool) :
    (step taps state).length = state.length := by
  simp [step]

/-! ### Ring-buffer compiled implementation for `@[csimp]` -/

section Compiled

private def collectTapsAux (n : ℕ) : List Bool → ℕ → Array ℕ → Array ℕ
  | [], _, acc => acc
  | b :: bs, i, acc =>
    if i < n then
      collectTapsAux n bs (i + 1) (if b then acc.push i else acc)
    else
      acc

private theorem collectTapsAux_lt (n : ℕ) (taps : List Bool) (i : ℕ) (acc : Array ℕ)
    (hacc : ∀ idx ∈ acc.toList, idx < n) :
    ∀ idx ∈ (collectTapsAux n taps i acc).toList, idx < n := by
  induction taps generalizing i acc with
  | nil => exact hacc
  | cons b bs ih =>
    by_cases hi : i < n
    · cases b
      · rw [collectTapsAux, ite_eq_left hi, ite_eq_right Bool.false_ne_true]
        exact ih (i + 1) acc hacc
      · rw [collectTapsAux, ite_eq_left hi, ite_eq_left rfl]
        exact ih (i + 1) (acc.push i) fun idx hidx => by
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hidx
          exact hidx.elim (hacc idx) (· ▸ hi)
    · rw [collectTapsAux, ite_eq_right hi]
      exact hacc

private theorem foldl_xor_collectTapsAux (taps state : List Bool) (f : ℕ → Bool)
    (hf : ∀ j < state.length, f j = state[j]?.getD false) (i : ℕ) (acc : Array ℕ) (init : Bool) :
    (collectTapsAux state.length taps i acc).toList.foldl (fun a k => a ^^ f k) init =
      ((acc.toList.foldl (fun a k => a ^^ f k) init) ^^ listDot taps (state.drop i)) := by
  induction taps generalizing i acc with
  | nil => simp [collectTapsAux]
  | cons b bs ih =>
    by_cases hi : i < state.length
    · rw [collectTapsAux, ite_eq_left hi, ih, List.drop_eq_getElem_cons hi,
        Cslib.BitString.listDot_cons, Bool.add_eq_xor, Bool.mul_eq_and]
      cases b
      · rw [ite_eq_right Bool.false_ne_true]
        simp only [Bool.false_and, Bool.false_xor]
      · rw [ite_eq_left rfl]
        simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
          hf i hi, List.getElem?_eq_getElem hi, Option.getD_some, Bool.true_and, Bool.xor_assoc]
    · rw [collectTapsAux, ite_eq_right hi, List.drop_of_length_le (Nat.le_of_not_lt hi),
        Cslib.BitString.listDot_nil_right, Bool.xor_false]

private def xorTapsAux (tapIdxs : Array ℕ) (buf : Array Bool) (head i : ℕ) (acc : Bool) : Bool :=
  if hi : i < tapIdxs.size then
    let idx := tapIdxs[i]
    let raw := head + idx
    let pos := if raw < buf.size then raw else raw - buf.size
    xorTapsAux tapIdxs buf head (i + 1) (acc ^^ buf.getD pos false)
  else
    acc
termination_by tapIdxs.size - i

private theorem xorTapsAux_eq_foldl (tapIdxs : Array ℕ) (buf : Array Bool) (head i : ℕ)
    (acc : Bool) (hhead : head < buf.size) (htaps : ∀ idx ∈ tapIdxs.toList, idx < buf.size) :
    xorTapsAux tapIdxs buf head i acc =
      (tapIdxs.toList.drop i).foldl
        (fun a idx => a ^^ buf.getD ((head + idx) % buf.size) false) acc := by
  unfold xorTapsAux
  by_cases hi : i < tapIdxs.size
  · have hidx : tapIdxs[i] < buf.size := htaps _ (by simp)
    have hpos : (if head + tapIdxs[i] < buf.size then head + tapIdxs[i]
        else head + tapIdxs[i] - buf.size) = (head + tapIdxs[i]) % buf.size := by
      by_cases hlt : head + tapIdxs[i] < buf.size
      · rw [ite_eq_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [ite_eq_right hlt, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [dite_eq_left hi]
    rw [xorTapsAux_eq_foldl tapIdxs buf head (i + 1) _ hhead htaps, hpos,
      List.drop_eq_getElem_cons (i := i) (by simpa using hi)]
    simp only [Array.getElem_toList, List.foldl_cons]
  · rw [dite_eq_right hi, List.drop_of_length_le (by simpa using Nat.le_of_not_lt hi),
      List.foldl_nil]
termination_by tapIdxs.size - i

private def RingRep (state : List Bool) (buf : Array Bool) (head : ℕ) : Prop :=
  buf.size = state.length ∧ head < buf.size ∧
    ∀ j < state.length, buf[(head + j) % buf.size]? = state[j]?

private theorem ringRep_step (taps : List Bool) {state : List Bool} {buf : Array Bool} {head : ℕ}
    (hrep : RingRep state buf head) :
    RingRep (step taps state) (buf.setIfInBounds head (listDot taps state))
      (if head + 1 < buf.size then head + 1 else 0) := by
  obtain ⟨hsz, hhead, hget⟩ := hrep
  cases state with
  | nil => simp [hsz] at hhead
  | cons b bs =>
    have hhead' : (if head + 1 < buf.size then head + 1 else 0) = (head + 1) % buf.size := by
      split_ifs with hlt
      · exact (Nat.mod_eq_of_lt hlt).symm
      · rw [show head + 1 = buf.size by omega, Nat.mod_self]
    refine ⟨by rw [Array.size_setIfInBounds, hsz, length_step],
      by rw [Array.size_setIfInBounds, hhead']; exact Nat.mod_lt _ (Nat.zero_lt_of_lt hhead),
      fun j hj => ?_⟩
    rw [Array.size_setIfInBounds, hhead', Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j,
      step_cons]
    rw [length_step] at hj
    by_cases hlast : j + 1 < (b :: bs).length
    · have hne : head ≠ (head + (j + 1)) % buf.size := by
        by_cases hlt : head + (j + 1) < buf.size
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [Array.getElem?_setIfInBounds_ne hne, hget (j + 1) hlast,
        List.getElem?_append_left (by rw [List.length_cons] at hlast; omega),
        List.getElem?_cons_succ]
    · rw [show (head + (j + 1)) % buf.size = head by
            rw [show j + 1 = buf.size by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hhead],
        Array.getElem?_setIfInBounds_self_of_lt hhead,
        show j = bs.length by rw [List.length_cons] at hj hlast; omega,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]

private def outputLoop (tapIdxs : Array ℕ) :
    ℕ → Array Bool → ℕ → Array Bool → Array Bool
  | 0, _, _, out => out
  | ℓ + 1, buf, head, out =>
    let n := buf.size
    let b0 := buf.getD head false
    let fb := xorTapsAux tapIdxs buf head 0 false
    let buf' := buf.setIfInBounds head fb
    let head' := if head + 1 < n then head + 1 else 0
    outputLoop tapIdxs ℓ buf' head' (out.push b0)

private theorem outputLoop_eq (taps : List Bool) (n : ℕ) (tapIdxs : Array ℕ)
    (hspec : ∀ (buf : Array Bool) (head : ℕ) (state : List Bool),
      state.length = n → RingRep state buf head →
        xorTapsAux tapIdxs buf head 0 false = listDot taps state)
    (ℓ : ℕ) (state : List Bool) (buf : Array Bool) (head : ℕ) (out : Array Bool)
    (hlen : state.length = n) (hrep : RingRep state buf head) :
    (outputLoop tapIdxs ℓ buf head out).toList = out.toList ++ output taps ℓ state := by
  induction ℓ generalizing state buf head out with
  | zero => simp [outputLoop]
  | succ ℓ ih =>
    have hb0 : buf.getD head false = state.headD false := by
      simpa only [Nat.add_zero, Nat.mod_eq_of_lt hrep.2.1, Array.getD_eq_getD_getElem?,
        List.headD_eq_head?_getD, List.head?_eq_getElem?] using
        congrArg (Option.getD · false) (hrep.2.2 0 (hrep.1 ▸ Nat.zero_lt_of_lt hrep.2.1))
    simp only [outputLoop, hspec buf head state hlen hrep, hb0]
    rw [ih (step taps state) _ _ _ (by rw [length_step, hlen]) (ringRep_step taps hrep),
      Array.toList_push, List.append_assoc, List.singleton_append, output_succ]

/-- Circular ring-buffer compiler implementation of `output`: stores the register in a flat
`Array Bool`, pre-collects active in-range tap offsets in an `Array ℕ`, and accumulates output bits
tail-recursively into a pre-sized `Array Bool`. -/
def outputImpl (taps : List Bool) (ℓ : ℕ) (state : List Bool) : List Bool :=
  let n := state.length
  if n = 0 then
    List.replicate ℓ false
  else
    let tapIdxs := collectTapsAux n taps 0 #[]
    (outputLoop tapIdxs ℓ state.toArray 0 (Array.emptyWithCapacity ℓ)).toList

/-- Proved compiler replacement of `output` by `outputImpl`. -/
@[csimp] theorem output_eq_outputImpl : @output = @outputImpl := by
  funext taps ℓ state
  cases state with
  | nil =>
    simp only [outputImpl, List.length_nil]
    induction ℓ with
    | zero => rfl
    | succ ℓ ih => simp [output_succ, step, List.replicate_succ, ih]
  | cons b bs =>
    simp only [outputImpl]
    have htaps := collectTapsAux_lt (b :: bs).length taps 0 #[] (by simp)
    rw [outputLoop_eq taps (b :: bs).length _ (fun buf head st hlen hrep => ?_) ℓ (b :: bs)
      (b :: bs).toArray 0 _ rfl
      ⟨List.size_toArray, by simp, fun j hj => by
        rw [Nat.zero_add, List.size_toArray, Nat.mod_eq_of_lt hj, List.getElem?_toArray]⟩]
    · simp
    · rw [xorTapsAux_eq_foldl _ _ _ _ _ hrep.2.1
            (fun idx hidx => (hrep.1.trans hlen).symm ▸ htaps idx hidx),
        List.drop_zero, ← hlen]
      simpa only [Array.toList_empty, List.foldl_nil, Bool.false_xor, List.drop_zero] using
        foldl_xor_collectTapsAux taps st (fun j => buf.getD ((head + j) % buf.size) false)
          (fun j hj => by rw [Array.getD_eq_getD_getElem?, hrep.2.2 j hj]) 0 #[] false

end Compiled

/-! ### Output stream properties -/

/-- Clock cycles preserve the register length. -/
@[simp] theorem length_iterate_step (taps : List Bool) (t : ℕ) (state : List Bool) :
    ((step taps)^[t] state).length = state.length :=
  congrFun (Function.iterate_invariant (funext (length_step taps)) t) state

/-- The register outputs exactly `ℓ` bits. -/
@[simp] theorem length_output (taps : List Bool) (ℓ : ℕ) (state : List Bool) :
    (output taps ℓ state).length = ℓ := by
  induction ℓ generalizing state with
  | zero => rfl
  | succ ℓ ih => simp [output_succ, ih]

/-- The first output bits are the low bits of the seed. -/
theorem take_output (taps : List Bool) {k ℓ : ℕ} {state : List Bool}
    (hk : k ≤ state.length) (hℓ : k ≤ ℓ) : (output taps ℓ state).take k = state.take k := by
  induction k generalizing ℓ state with
  | zero => simp
  | succ k ih =>
    obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : ℓ ≠ 0)
    rcases state with _ | ⟨b, state⟩
    · simp at hk
    · rw [List.length_cons] at hk
      rw [output_succ, step_cons, List.take_succ_cons, List.take_succ_cons,
        ih (by rw [List.length_append]; omega) (by omega),
        List.take_append_of_le_length (by omega), List.headD_cons]

/-- The first `n` output bits of an `n`-bit register are its seed. -/
theorem take_length_output (taps : List Bool) {ℓ : ℕ} {state : List Bool}
    (hℓ : state.length ≤ ℓ) : (output taps ℓ state).take state.length = state := by
  rw [take_output taps le_rfl hℓ, List.take_length]

/-- An `n`-bit register clocked `n` times outputs its seed. -/
theorem output_length (taps state : List Bool) : output taps state.length state = state := by
  have h := take_length_output taps (ℓ := state.length) (state := state) le_rfl
  rwa [List.take_of_length_le (by rw [length_output])] at h

/-- The output after the first `t` bits is the output of the register after `t` clock cycles. -/
theorem drop_output (taps : List Bool) (t ℓ : ℕ) (state : List Bool) :
    (output taps ℓ state).drop t = output taps (ℓ - t) ((step taps)^[t] state) := by
  induction t generalizing ℓ state with
  | zero => rfl
  | succ t ih =>
    cases ℓ with
    | zero => simp
    | succ ℓ =>
      rw [output_succ, List.drop_succ_cons, ih, Function.iterate_succ_apply, Nat.add_sub_add_right]

/-- Any `n` consecutive output bits of an `n`-bit register are its state at the time the first of
them was output. -/
theorem take_drop_output (taps : List Bool) {t ℓ : ℕ} {state : List Bool}
    (h : t + state.length ≤ ℓ) :
    ((output taps ℓ state).drop t).take state.length = (step taps)^[t] state := by
  have := take_length_output taps (ℓ := ℓ - t) (state := (step taps)^[t] state)
    (by rw [length_iterate_step]; omega)
  rwa [length_iterate_step, ← drop_output] at this

/-- **A single LFSR is predictable** [Boneh and Shoup, Section 3.8, p. 75][BonehShoup2023]: any
`n` consecutive output bits of an `n`-bit register determine all later output bits, which are the
output of the register started on those `n` bits. When fewer than `n` bits remain after position
`t`, the statement says only that a register clocked as often as it is long outputs its state. -/
theorem drop_output_eq_output_take_drop (taps : List Bool) (t ℓ : ℕ) (state : List Bool) :
    (output taps ℓ state).drop t =
      output taps (ℓ - t) (((output taps ℓ state).drop t).take state.length) := by
  by_cases h : t + state.length ≤ ℓ
  · rw [take_drop_output taps h, drop_output]
  · have hlen : ((output taps ℓ state).drop t).length = ℓ - t := by
      rw [List.length_drop, length_output]
    rw [List.take_of_length_le (by omega), ← hlen, output_length]

/-- The output bit that follows the seed is the feedback bit of the seed. -/
theorem getD_output_length (taps : List Bool) {ℓ : ℕ} {state : List Bool}
    (h : state.length < ℓ) :
    (output taps ℓ state).getD state.length false = listDot taps state := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : ℓ ≠ 0)
  rcases state with _ | ⟨b, state⟩
  · simp [output_succ]
  · have hget := congrArg (fun l => l.getD state.length false)
      (take_output taps (k := state.length + 1) (ℓ := ℓ)
        (state := state ++ [listDot taps (b :: state)]) (by simp) (by simpa using h))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_add_one, ↓reduceIte] at hget
    simp [output_succ, step_cons, List.getD_eq_getElem?_getD, hget]

/-- The linear recurrence of an `n`-bit register: output bit `t + n` is the feedback bit of
output bits `t, …, t + n - 1`. -/
theorem getD_output_add (taps : List Bool) {t ℓ : ℕ} {state : List Bool}
    (h : t + state.length < ℓ) :
    (output taps ℓ state).getD (t + state.length) false =
      listDot taps (((output taps ℓ state).drop t).take state.length) := by
  have h' := getD_output_length taps (ℓ := ℓ - t) (state := (step taps)^[t] state)
    (by rw [length_iterate_step]; omega)
  rw [length_iterate_step, ← drop_output] at h'
  rw [take_drop_output taps h.le, ← h', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_drop]

/-- Output bit `i ≥ n` of an `n`-bit register is the feedback bit of the last `n` of the first
`i` output bits. -/
private theorem getD_output (taps : List Bool) {i ℓ : ℕ} {state : List Bool}
    (hn : state.length ≤ i) (hi : i < ℓ) :
    (output taps ℓ state).getD i false =
      listDot taps (((output taps ℓ state).take i).drop (i - state.length)) := by
  have := getD_output_add taps (t := i - state.length) (ℓ := ℓ) (state := state) (by omega)
  rw [Nat.sub_add_cancel hn] at this
  rw [this, List.drop_take, Nat.sub_sub_self hn]

/-! ### The generator and Attack Game 3.2 -/

/-- The LFSR with tap mask `taps`, an `n`-bit register and `ℓ` output bits, as a generator on
bit strings. Seed bit `j` is the register bit `b_j`. -/
@[expose] def generator (taps : List Bool) (n ℓ : ℕ) : Generator (BitString n) (BitString ℓ) :=
  ⟨fun seed => BitString.ofList ℓ (output taps ℓ (List.ofFn seed))⟩

/-- The bits of the generated string are the output of the register. -/
theorem ofFn_generator (taps : List Bool) (n ℓ : ℕ) (seed : BitString n) :
    List.ofFn (generator taps n ℓ seed) = output taps ℓ (List.ofFn seed) :=
  BitString.ofFn_ofList (length_output ..)

/-- The predictor for output bit `i` of an `n`-bit register: the feedback bit of the last `n` of
the `i` bits it is given. It is deterministic. -/
@[expose] noncomputable def predictor (taps : List Bool) (n i : ℕ) : Adversary (Fin i → Bool) :=
  fun x => PMF.pure (listDot taps ((List.ofFn x).drop (i - n)))

/-- For every seed, the feedback bit of the `n` output bits before position `i ≥ n` is output
bit `i`. -/
theorem listDot_drop_take_generator (taps : List Bool) {n ℓ : ℕ} (i : Fin ℓ) (hi : n ≤ i)
    (seed : BitString n) :
    listDot taps ((List.ofFn (Fin.take i i.isLt.le (generator taps n ℓ seed))).drop (i - n)) =
      generator taps n ℓ seed i := by
  have h := getD_output taps (i := i) (ℓ := ℓ) (state := List.ofFn seed) (by simpa using hi) i.isLt
  rw [List.length_ofFn] at h
  rw [Fin.ofFn_take_eq_take_ofFn, ofFn_generator, ← h]; rfl

/-- **A single LFSR is predictable** [Boneh and Shoup, Section 3.8, p. 75][BonehShoup2023], in
Attack Game 3.2: for every position `i ≥ n`, the predictor guesses output bit `i` of an `n`-bit
register with probability `1`. -/
theorem predictionExperiment_predictor (taps : List Bool) {n ℓ : ℕ} (i : Fin ℓ) (hi : n ≤ i) :
    (generator taps n ℓ).predictionExperiment i (predictor taps n i) = PMF.pure true := by
  rw [Generator.predictionExperiment_eq_bind, Generator.outputDist, PMF.monad_bind_eq_bind,
    PMF.bind_map]
  simp only [Function.comp_def, predictor, PMF.pure_map, listDot_drop_take_generator taps i hi,
    decide_true, PMF.bind_const]

/-- The predictor has the largest possible advantage `1 / 2` in Attack Game 3.2. -/
theorem predictionAdvantage_predictor (taps : List Bool) {n ℓ : ℕ} (i : Fin ℓ) (hi : n ≤ i) :
    (generator taps n ℓ).predictionAdvantage i (predictor taps n i) = 1 / 2 := by
  rw [Generator.predictionAdvantage, predictionExperiment_predictor taps i hi]; norm_num

/-- The test built from the predictor distinguishes the LFSR output from a uniform string with
advantage `1 / 2` in Attack Game 3.1. -/
theorem advantage_predictionTest_predictor (taps : List Bool) {n ℓ : ℕ} (i : Fin ℓ) (hi : n ≤ i) :
    (generator taps n ℓ).advantage (predictionTest i (predictor taps n i)) = 1 / 2 := by
  rw [Generator.advantage_predictionTest, predictionAdvantage_predictor taps i hi]

/-! ### The register as a linear recurrence -/

section Recurrence

open Cslib.BitString LinearRecurringSeq

/-- `listDot` read in `𝔽₂`: the sum of the tap bits times the bits of a list of length `n`. -/
private theorem bitEquiv_symm_listDot (taps l : List Bool) {n : ℕ} (hl : l.length = n) :
    bitEquiv.symm (listDot taps l) =
      ∑ j : Fin n, bitsToZMod n taps j * bitEquiv.symm (l.getD j false) := by
  subst hl
  induction l generalizing taps with
  | nil => simp
  | cons b l ih =>
    cases taps with
    | nil => simp [bitsToZMod]
    | cons t ts =>
      rw [listDot_cons, map_add, map_mul, ih, List.length_cons, Fin.sum_univ_succ]
      simp [bitsToZMod]

/-- Output bit `i` of the register with tap mask `taps` started in `state`, for every `i`: the
low bit after `i` clock cycles. -/
@[expose] def bit (taps state : List Bool) (i : ℕ) : Bool := ((step taps)^[i] state).headD false

/-- The first `ℓ` output bits are the bits `0, …, ℓ − 1` of the output stream. -/
theorem getD_output_eq_bit (taps state : List Bool) {ℓ i : ℕ} (hi : i < ℓ) :
    (output taps ℓ state).getD i false = bit taps state i := by
  have h := congrArg (fun l => l.headD false) (drop_output taps i ℓ state)
  obtain ⟨k, hk⟩ : ∃ k, ℓ - i = k + 1 := ⟨ℓ - i - 1, by omega⟩
  simp only [hk, output_succ, List.headD_cons] at h
  rw [bit, ← h, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- The recurrence of an `n`-bit register with tap mask `taps`, over `𝔽₂`: in
`u (i + n) = ∑ⱼ cⱼ u (i + j)` the coefficient `cⱼ` of `u (i + j)` is tap bit `j`, so tap `0`
multiplies the oldest bit of the window, and bits beyond the mask are `0`. -/
@[expose] def recurrence (taps : List Bool) (n : ℕ) : LinearRecurrence (ZMod 2) :=
  ⟨n, bitsToZMod n taps⟩

/-- **The register is a linear recurrence.** Read in `𝔽₂`, the output stream of the register with
tap mask `taps` started in `state` is the solution of `recurrence taps state.length` started from
the seed. -/
theorem mkSol_eq_bit (taps state : List Bool) :
    (recurrence taps state.length).mkSol
        (bitsToZMod state.length state) = fun i => bitEquiv.symm (bit taps state i) := by
  refine (LinearRecurrence.eq_mk_of_is_sol_of_eq_init' _ (fun i => ?_) (fun j => ?_)).symm
  · have h := getD_output_add taps (t := i) (ℓ := i + state.length + 1) (state := state) (by omega)
    rw [getD_output_eq_bit _ _ (by omega)] at h
    change bitEquiv.symm (bit taps state (i + state.length)) = ∑ j : Fin state.length,
      bitsToZMod state.length taps j * bitEquiv.symm (bit taps state (i + j))
    rw [h, bitEquiv_symm_listDot _ _ (n := state.length) (by simp; omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, getD_output_eq_bit _ _ (by omega)]
  · simp only [bitsToZMod]
    congr 1
    rw [← getD_output_eq_bit taps state (ℓ := state.length) j.isLt, output_length]

/-- **Frontier's bit-list register has a period of at most `2^n − 1`**, when the tap of the oldest
bit is set. Through `mkSol_eq_bit`, the register is the recurrence that
`Cslib.LinearRecurringSeq.exists_periodic_le` is about. -/
theorem periodic_bit {taps state : List Bool} (h0 : 0 < state.length)
    (htap : taps.getD 0 false = true) :
    ∃ d, 0 < d ∧ d ≤ 2 ^ state.length - 1 ∧
      Function.Periodic (bit taps state) d := by
  let E := recurrence taps state.length
  have hc : IsUnit (E.coeffs ⟨0, h0⟩) := by
    change IsUnit (bitEquiv.symm (taps.getD 0 false))
    rw [htap, bitEquiv_symm_true]
    exact isUnit_one
  obtain ⟨d, hd, hle, hp⟩ := exists_periodic_le E h0 hc (E.is_sol_mkSol _)
  refine ⟨d, hd, by simpa [E, recurrence] using hle, fun n => bitEquiv.symm.injective ?_⟩
  have h := mkSol_eq_bit taps state
  simpa only [← congrFun h] using hp n

end Recurrence

end Cslib.Crypto.PRG.LFSR
