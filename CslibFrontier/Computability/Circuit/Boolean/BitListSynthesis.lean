/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full

/-!
# Shared Little-Endian Bit-List Synthesis Primitives over `fullInterpretation (k := 2)`

Reusable little-endian bit-list evaluation, 3-to-2 full-adder, 2-to-1 multiplexer, and equality
comparator primitives over the binary full basis `fullInterpretation (k := 2)`, consumed by
`CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2`.

## Main definitions

* `Cslib.Circuits.Boolean.BitListSynthesis.b2n`: `{0, 1}` value of a Boolean bit.
* `Cslib.Circuits.Boolean.BitListSynthesis.bitsListVal`: little-endian natural-number value of a
  list of Boolean wire functions.
* `Cslib.Circuits.Boolean.BitListSynthesis.listSet`: set of wire functions occurring in a list.
* `Cslib.Circuits.Boolean.BitListSynthesis.faSum`,
  `Cslib.Circuits.Boolean.BitListSynthesis.faCarry`: Boolean 3-to-2 full-adder sum and carry bits.

## Main results

* `Cslib.Circuits.Boolean.BitListSynthesis.bitsListVal_lt_two_pow`:
  `bitsListVal l x < 2 ^ l.length`.
* `Cslib.Circuits.Boolean.BitListSynthesis.full_bin_mem`: single-gate binary synthesis over
  `fullInterpretation (k := 2)`.
* `Cslib.Circuits.Boolean.BitListSynthesis.fa_spec`: arithmetic specification of 3-to-2 full
  adders.
* `Cslib.Circuits.Boolean.BitListSynthesis.synthesis_fullAdder`: 5-gate 3-to-2 full-adder synthesis.
* `Cslib.Circuits.Boolean.BitListSynthesis.synthesis_mux`: 3-gate 2-to-1 multiplexer synthesis.
* `Cslib.Circuits.Boolean.BitListSynthesis.synthesis_cmpEq`: 1-gate-per-bit little-endian `=`
  comparator against a compile-time constant `t < 2 ^ bits.length`.
-/

public section

open Cslib.Circuits

namespace Cslib.Circuits.Boolean.BitListSynthesis

private abbrev B2 : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

private abbrev BFun (n : ℕ) : Type := (Fin n → Bool) → Bool

/-- Natural-number `{0, 1}` value of a Boolean bit. -/
@[expose]
def b2n (b : Bool) : ℕ :=
  if b then 1 else 0

/-- Little-endian natural-number value `∑ᵢ 2ⁱ · b2n (bits[i] x)` of a list of Boolean functions. -/
@[expose]
def bitsListVal {n : ℕ} : List ((Fin n → Bool) → Bool) → (Fin n → Bool) → ℕ
  | [], _ => 0
  | f :: rest, x => b2n (f x) + 2 * bitsListVal rest x

/-- Set of Boolean wire functions occurring in `fs`. -/
@[expose]
def listSet {n : ℕ} (fs : List ((Fin n → Bool) → Bool)) : Set ((Fin n → Bool) → Bool) :=
  {f | f ∈ fs}

/-- Every `L`-bit little-endian list evaluates to strictly less than `2 ^ L`. -/
theorem bitsListVal_lt_two_pow {n : ℕ} :
    ∀ (l : List ((Fin n → Bool) → Bool)) (x : Fin n → Bool), bitsListVal l x < 2 ^ l.length
  | [], _ => by simp only [bitsListVal, List.length_nil, pow_zero, zero_lt_one]
  | g :: rest, x => by
    have ih := bitsListVal_lt_two_pow rest x
    have hg : b2n (g x) ≤ 1 := by unfold b2n; split_ifs <;> omega
    simp only [bitsListVal, List.length_cons, pow_succ]
    omega

/-- Any binary Boolean operation `op` on two available wires in `s` costs `1` gate in
`fullInterpretation (k := 2)`. -/
theorem full_bin_mem {n : ℕ} {s : Set ((Fin n → Bool) → Bool)} {f g : (Fin n → Bool) → Bool}
    (hf : f ∈ s) (hg : g ∈ s) (op : Bool → Bool → Bool) :
    Synthesis (fullInterpretation (k := 2)) s {fun x => op (f x) (g x)} 1 := by
  simpa only [zero_add] using
    (Synthesis.of_mem (I := B2) hf).full_binary (Synthesis.of_mem hg) op

/-- Sum bit `a ^^ b ^^ c` of a 3-to-2 Boolean full adder. -/
@[expose]
def faSum (a b c : Bool) : Bool :=
  xor (xor a b) c

/-- Carry bit `(a && b) ^^ ((a ^^ b) && c)` of a 3-to-2 Boolean full adder. -/
@[expose]
def faCarry (a b c : Bool) : Bool :=
  xor (a && b) ((xor a b) && c)

/-- Arithmetic identity for a 3-to-2 Boolean full adder. -/
theorem fa_spec (a b c : Bool) :
    b2n (faSum a b c) + 2 * b2n (faCarry a b c) = b2n a + b2n b + b2n c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A 3-to-2 full adder computes both sum and carry in `5` binary full-basis gates. -/
theorem synthesis_fullAdder {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {a b c : (Fin n → Bool) → Bool} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    Synthesis (fullInterpretation (k := 2)) s
      ({fun x => faSum (a x) (b x) (c x)} ∪ {fun x => faCarry (a x) (b x) (c x)}) 5 := by
  let t₁ : BFun n := fun x => xor (a x) (b x)
  let sm : BFun n := fun x => faSum (a x) (b x) (c x)
  let t₂ : BFun n := fun x => a x && b x
  let t₃ : BFun n := fun x => t₁ x && c x
  let cy : BFun n := fun x => faCarry (a x) (b x) (c x)
  have h₁ : Synthesis B2 s {t₁} 1 := full_bin_mem ha hb xor
  have h₁₂ : Synthesis B2 s ({t₁} ∪ {sm}) 2 :=
    h₁.comp (full_bin_mem (Set.mem_union_right _ rfl) (Set.mem_union_left _ hc) xor)
  have h₁₂₃ : Synthesis B2 s (({t₁} ∪ {sm}) ∪ {t₂}) 3 :=
    h₁₂.comp (full_bin_mem (Set.mem_union_left _ ha) (Set.mem_union_left _ hb) and)
  have h₁₂₃₄ : Synthesis B2 s (((({t₁} ∪ {sm}) ∪ {t₂})) ∪ {t₃}) 4 :=
    h₁₂₃.comp (full_bin_mem
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))
      (Set.mem_union_left _ hc) and)
  have h₅ : Synthesis B2 (s ∪ (((({t₁} ∪ {sm}) ∪ {t₂})) ∪ {t₃})) {cy} 1 :=
    full_bin_mem (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl)) xor
  refine (h₁₂₃₄.comp h₅).mono Set.Subset.rfl ?_ le_rfl
  rintro f (rfl | rfl)
  · exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ rfl)))
  · exact Set.mem_union_right _ rfl

/-- A 2-to-1 multiplexer `if sel then hi else lo` uses `3` binary full-basis gates. -/
theorem synthesis_mux {n : ℕ} {s : Set ((Fin n → Bool) → Bool)}
    {sel lo hi : (Fin n → Bool) → Bool} (hsel : sel ∈ s) (hlo : lo ∈ s) (hhi : hi ∈ s) :
    Synthesis (fullInterpretation (k := 2)) s {fun x => if sel x then hi x else lo x} 3 := by
  let t₁ : BFun n := fun x => sel x && hi x
  let t₂ : BFun n := fun x => (!sel x) && lo x
  have h₁ : Synthesis B2 s {t₁} 1 := full_bin_mem hsel hhi and
  have h₂ : Synthesis B2 s {t₂} 1 := full_bin_mem hsel hlo (fun a b => (!a) && b)
  have h₃ := (h₁.union h₂).trans
    (full_bin_mem (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl)) or)
  refine h₃.mono Set.Subset.rfl ?_ le_rfl
  rintro _ rfl
  have heq : (fun x => if sel x then hi x else lo x) = (fun x => t₁ x || t₂ x) := by
    funext x
    dsimp only [t₁, t₂]
    cases sel x <;> cases lo x <;> cases hi x <;> rfl
  rw [heq]
  exact Set.mem_singleton_self _

/-- One-gate-per-bit little-endian `=` comparator: `decide (bitsListVal bits x = t)` in
`bits.length` binary full-basis gates given `(fun _ => true) ∈ s`. -/
theorem synthesis_cmpEq {n : ℕ} :
    ∀ (bits : List ((Fin n → Bool) → Bool)) (t : ℕ) {s : Set ((Fin n → Bool) → Bool)},
      (fun _ => true) ∈ s → listSet bits ⊆ s → t < 2 ^ bits.length →
      Synthesis (fullInterpretation (k := 2)) s {fun x => decide (bitsListVal bits x = t)}
        bits.length
  | [], t, s, hT, _, ht => by
    obtain rfl : t = 0 := by simp only [List.length_nil, pow_zero] at ht; omega
    refine (Synthesis.of_mem hT).mono Set.Subset.rfl ?_ le_rfl
    rintro _ rfl
    have heq : (fun x : Fin n → Bool => decide (bitsListVal [] x = 0)) = fun _ => true := by
      funext x
      simp only [bitsListVal, decide_true]
    rw [heq]
    exact Set.mem_singleton_self _
  | b :: rest, t, s, hT, hbits, ht => by
    have hb : b ∈ s := hbits (List.mem_cons_self ..)
    have hrest : listSet rest ⊆ s := fun f hf => hbits (List.mem_cons_of_mem b hf)
    have ht' : t / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at ht
      omega
    have hrec := synthesis_cmpEq rest (t / 2) hT hrest ht'
    let op : Bool → Bool → Bool :=
      if t % 2 = 0 then fun a acc => (!a) && acc else fun a acc => a && acc
    have hstep := (Synthesis.of_mem (I := B2) hb).full_binary hrec op
    refine hstep.mono Set.Subset.rfl ?_ (by simp only [List.length_cons, zero_add]; exact le_rfl)
    rintro _ rfl
    have heq : (fun x => decide (bitsListVal (b :: rest) x = t)) =
        (fun x => op (b x) (decide (bitsListVal rest x = t / 2))) := by
      funext x
      simp only [bitsListVal, op]
      rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1
      · simp only [h0, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (b x) with hbx | hbx
        · simp only [hbx, b2n, ↓reduceIte, Bool.not_true, Bool.false_and, decide_eq_false_iff_not]
          omega
        · simp only [hbx, b2n, Bool.false_eq_true, ↓reduceIte, zero_add, Bool.not_false,
            Bool.true_and, decide_eq_decide]
          omega
      · simp only [h1, one_ne_zero, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (b x) with hbx | hbx
        · simp only [hbx, b2n, ↓reduceIte, Bool.true_and, decide_eq_decide]
          omega
        · simp only [hbx, b2n, Bool.false_eq_true, ↓reduceIte, zero_add, Bool.false_and,
            decide_eq_false_iff_not]
          omega
    rw [heq]
    exact Set.mem_singleton_self _

end Cslib.Circuits.Boolean.BitListSynthesis
