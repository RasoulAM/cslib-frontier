/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import CslibFrontier.Foundations.Data.BitString.List
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform universal De Morgan circuits

Constructs a uniform polynomial-size universal De Morgan circuit `universalCircuit n S` over
`Cslib.Circuits.Boolean.signature`: for any input arity `n` and gate-count bound `S`,
`universalCircuit n S` reads a fixed-width framed circuit code
`BitString.ofList (2 * encCircuitBound n S + 1) (delimit (encCircuit 1 ⟨n, c⟩))` together with
an input `x : BitString n`, and evaluates `c.eval interpretation x 0` for every single-output
circuit `c : Circuit signature n 1` with `c.size ≤ S`.

## Main definitions

* `Cslib.Circuits.Boolean.encCircuitBound`: explicit polynomial upper bound on
  `(encCircuit 1 ⟨n, c⟩).length` for circuits of arity `n` and size at most `S`.
* `Cslib.Circuits.Boolean.universalInputWidth`: total input width
  `2 * encCircuitBound n S + 1 + n` of `universalCircuit n S`.
* `Cslib.Circuits.Boolean.universalCircuit`: uniform universal De Morgan circuit for arity `n`
  and gate-count bound `S`.

## Main results

* `Cslib.Circuits.Boolean.length_encCircuit_le_encCircuitBound`: encoded length bound for
  single-output circuits of arity `n` and size at most `S`.
* `Cslib.Circuits.Boolean.computableInPolyTime_ofFn_ofList_delimit`: uniform polynomial-time
  computation of fixed-width framed bit lists
  `List.ofFn (BitString.ofList (2 * L + 1) (delimit w))`.
* `Cslib.Circuits.Boolean.eval_universalCircuit`: exact evaluation of `universalCircuit n S` on
  all single-output circuits of arity `n` and size at most `S`.
* `Cslib.Circuits.Boolean.exists_poly_size_universalCircuit`: monotone polynomial gate-count bound
  in `n + S`.
* `Cslib.Circuits.Boolean.computableInPolyTime_universalCircuit_code`,
  `Cslib.Circuits.Boolean.computableCircuitCode_universalCircuit`: uniform polynomial-time code
  generation from `(1^n, 1^S)`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 6.1.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Encoding
open Turing Turing.MultiTapeTM

/-- Explicit upper bound on `(encCircuit 1 ⟨n, c⟩).length` for any single-output De Morgan
circuit `c` of input arity `n` and gate count at most `S`. -/
@[expose] def encCircuitBound (n S : ℕ) : ℕ :=
  2 * n + 1 + (2 * S * (23 + 8 * (n + S)) + 1 + (2 * (n + S) + 1))

/-- Every single-output De Morgan circuit of arity `n` and size at most `S` encodes within
`encCircuitBound n S` bits. -/
theorem length_encCircuit_le_encCircuitBound {n S : ℕ} (c : Circuit signature n 1)
    (hS : c.size ≤ S) : (encCircuit 1 ⟨n, c⟩).length ≤ encCircuitBound n S := by
  rw [encCircuit_apply, length_encProd, encUnary_apply, List.length_replicate]
  exact (Nat.add_le_add_left (length_encCode_le c) _).trans (by
    unfold encCircuitBound
    simp only [one_mul]
    gcongr)

private theorem undelimit_ofFn_ofList_delimit {L : ℕ} {w : List Bool} (hL : w.length ≤ L)
    (suf : List Bool) :
    undelimit (List.ofFn (BitString.ofList (2 * L + 1) (delimit w)) ++ suf) = w := by
  have hdl : (delimit w).length = 2 * w.length + 1 := length_delimit w
  have hof : List.ofFn (BitString.ofList (2 * L + 1) (delimit w)) =
      delimit w ++ List.replicate (2 * L + 1 - (2 * w.length + 1)) false := by
    rw [BitString.ofFn_ofList_eq_take, List.take_append,
      List.take_of_length_le (by omega : (delimit w).length ≤ 2 * L + 1), hdl, List.take_replicate,
      Nat.min_eq_left (by omega)]
  rw [hof, List.append_assoc, undelimit_delimit_append]

/-- Uniform polynomial-time fixed-width framing `BitString.ofList (2 * L + 1) (delimit w)`. -/
theorem computableInPolyTime_ofFn_ofList_delimit :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => List.ofFn (BitString.ofList (2 * p.1 + 1) (delimit p.2)))
      (encProd encUnary encBits) encBits := by
  have hL : ComputableInPolyTime (fun p : ℕ × List Bool => 2 * p.1 + 1)
      (encProd encUnary encBits) encUnary := by polytime
  have hdel : ComputableInPolyTime (fun p : ℕ × List Bool => delimit p.2)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.delimit.comp (ComputableInPolyTime.snd encUnary encBits)
  refine (ComputableInPolyTime.bitsTakeWithInput
    (hdel.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hL)) hL).of_enc_eq fun p =>
    congrArg encBits (by simp only [BitString.ofFn_ofList_eq_take, Function.comp_apply])

/-- Input bit-width of `universalCircuit n S`: framed circuit code plus `n` circuit input bits. -/
@[expose] def universalInputWidth (n S : ℕ) : ℕ :=
  2 * encCircuitBound n S + 1 + n

private structure UnivInput where
  bound : ℕ
  circ : Σ n, Circuit signature n 1
  inp : List Bool
  hbound : (encCircuit 1 circ).length ≤ bound
  hinp : inp.length = circ.1

private def encUnivInput : UnivInput ↪ List Bool :=
  ⟨fun q => List.ofFn (BitString.ofList (2 * q.bound + 1) (delimit (encCircuit 1 q.circ))) ++ q.inp,
    by
      rintro ⟨L₁, c₁, x₁, hL₁, hx₁⟩ ⟨L₂, c₂, x₂, hL₂, hx₂⟩ h
      have hc : c₁ = c₂ := (encCircuit 1).injective (by
        have h' := congrArg undelimit h
        dsimp only at h'
        rwa [undelimit_ofFn_ofList_delimit hL₁, undelimit_ofFn_ofList_delimit hL₂] at h')
      subst hc
      have hlen : 2 * L₁ + 1 + c₁.1 = 2 * L₂ + 1 + c₁.1 := by
        simpa only [List.length_append, List.length_ofFn, hx₁, hx₂] using congrArg List.length h
      have hL : L₁ = L₂ := by omega
      subst hL
      have hx : x₁ = x₂ := by
        simpa only [List.drop_left' (show (List.ofFn (BitString.ofList (2 * L₁ + 1)
          (delimit (encCircuit 1 c₁)))).length = 2 * L₁ + 1 by simp)] using
          congrArg (List.drop (2 * L₁ + 1)) h
      subst hx
      rfl⟩

private theorem encUnivInput_apply (q : UnivInput) :
    encUnivInput q =
      List.ofFn (BitString.ofList (2 * q.bound + 1) (delimit (encCircuit 1 q.circ))) ++ q.inp :=
  rfl

private theorem computableInPolyTime_evalUnivInput :
    ComputableInPolyTime
      (fun q : UnivInput => q.circ.2.eval interpretation (BitString.ofList q.circ.1 q.inp) 0)
      encUnivInput encBool := by
  have hraw : ComputableInPolyTime encUnivInput encUnivInput encBits :=
    (ComputableInPolyTime.id' (encIn := encUnivInput)).of_enc_eq fun _ => rfl
  have hc : ComputableInPolyTime (fun q : UnivInput => q.circ) encUnivInput (encCircuit 1) :=
    (ComputableInPolyTime.undelimit.comp hraw).of_enc_eq
      fun q => (undelimit_ofFn_ofList_delimit q.hbound q.inp).symm
  have hn : ComputableInPolyTime (fun q : UnivInput => q.circ.1) encUnivInput encUnary :=
    (ComputableInPolyTime.fst encUnary encCode).comp
      ((Boolean.computableInPolyTime_arity_code 1).comp hc)
  have hlen : ComputableInPolyTime (fun q : UnivInput => (encUnivInput q).length)
      encUnivInput encUnary :=
    ComputableInPolyTime.length_bits.comp hraw
  have hsub : ComputableInPolyTime (fun q : UnivInput => (encUnivInput q).length - q.circ.1)
      encUnivInput encUnary := by polytime
  have hx : ComputableInPolyTime (fun q : UnivInput => q.inp) encUnivInput encBits :=
    (ComputableInPolyTime.bitsDropWithInput hraw hsub).of_enc_eq fun q => congrArg encBits (by
      have hdrop : (encUnivInput q).length - q.circ.1 = 2 * q.bound + 1 := by
        simp only [encUnivInput_apply, List.length_append, List.length_ofFn, q.hinp]
        omega
      rw [hdrop]
      exact (List.drop_left' (show (List.ofFn (BitString.ofList (2 * q.bound + 1)
        (delimit (encCircuit 1 q.circ)))).length = 2 * q.bound + 1 by simp)).symm)
  exact computableInPolyTime_evalCircuit hc hx

private structure UnivTM where
  k : ℕ
  C : ℕ
  d : ℕ
  State : Type
  [fin : Fintype State]
  [dec : DecidableEq State]
  tm : MultiTapeTM k Bool State
  eval_eq : ∀ q : UnivInput,
    (Tableau.circuit tm (encUnivInput q).length
      (Cslib.Complexity.CircuitValue.timeBound C d (encUnivInput q).length)).eval
      interpretation (fun i => (encUnivInput q)[i]) 0 =
    q.circ.2.eval interpretation (BitString.ofList q.circ.1 q.inp) 0
  code_poly : ComputableInPolyTime (fun w => (Tableau.circuit tm w
    (Cslib.Complexity.CircuitValue.timeBound C d w)).code) encUnary encCode
  size_poly : PolynomiallyBounded (fun w => (Tableau.circuit tm w
    (Cslib.Complexity.CircuitValue.timeBound C d w)).size)

private theorem exists_univTM : Nonempty UnivTM := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := computableInPolyTime_evalUnivInput
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, hbd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨⟨k, C, d, State, tm,
    Cslib.Complexity.CircuitValue.eval_tableau_of_computesFun tm C d htm hbd,
    Cslib.Complexity.CircuitValue.computableInPolyTime_tableauCode tm C d, ?_⟩⟩
  have hsz (w : ℕ) : (Tableau.circuit tm w (Cslib.Complexity.CircuitValue.timeBound C d w)).size =
      Tableau.numGates k State (Cslib.Complexity.CircuitValue.timeBound C d w) := by
    rw [← Circuit.length_code_fst, Tableau.code_circuit, Tableau.gates, List.length_map,
      List.length_range]
  simpa only [hsz] using
    Cslib.Complexity.CircuitValue.polynomiallyBounded_numGates_timeBound (k := k) (State := State)
      C d

/-- **Uniform universal De Morgan circuit** for input arity `n` and gate-count bound `S`: reads
`Fin.append (BitString.ofList (2 * encCircuitBound n S + 1) (delimit (encCircuit 1 ⟨n, c⟩))) x`
and outputs `c.eval interpretation x 0` for every `c : Circuit signature n 1` with `c.size ≤ S`. -/
noncomputable def universalCircuit (n S : ℕ) :
    Circuit signature (universalInputWidth n S) 1 :=
  let u := Classical.choice exists_univTM
  letI := u.fin
  letI := u.dec
  Tableau.circuit u.tm (universalInputWidth n S)
    (Cslib.Complexity.CircuitValue.timeBound u.C u.d (universalInputWidth n S))

/-- **Exact evaluation of `universalCircuit`**. -/
@[simp, scoped grind =]
theorem eval_universalCircuit {n S : ℕ} (c : Circuit signature n 1) (hS : c.size ≤ S)
    (x : BitString n) :
    (universalCircuit n S).eval interpretation
      (Fin.append (BitString.ofList (2 * encCircuitBound n S + 1)
        (delimit (encCircuit 1 ⟨n, c⟩))) x) 0 =
      c.eval interpretation x 0 := by
  let u := Classical.choice exists_univTM
  let pad := BitString.ofList (2 * encCircuitBound n S + 1) (delimit (encCircuit 1 ⟨n, c⟩))
  let q : UnivInput := ⟨encCircuitBound n S, ⟨n, c⟩, List.ofFn x,
    length_encCircuit_le_encCircuitBound c hS, List.length_ofFn⟩
  have hlen : (encUnivInput q).length = 2 * encCircuitBound n S + 1 + n := by
    simp only [encUnivInput_apply, q, List.length_append, List.length_ofFn]
  have hcast : (fun i : Fin (encUnivInput q).length => (encUnivInput q)[i]) =
      Fin.append pad x ∘ Fin.cast hlen := by
    funext i
    change (List.ofFn pad ++ List.ofFn x)[i.val]'(by simpa only [encUnivInput_apply, q] using
      i.isLt) = _
    by_cases hi : i.val < 2 * encCircuitBound n S + 1
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hi), List.getElem_ofFn,
        Function.comp_apply, show Fin.cast hlen i = Fin.castAdd n ⟨i.val, hi⟩ from Fin.ext rfl,
        Fin.append_left]
    · have h2 : i.val - (2 * encCircuitBound n S + 1) < n := by have := i.isLt; omega
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega), Function.comp_apply,
        show Fin.cast hlen i = Fin.natAdd (2 * encCircuitBound n S + 1) ⟨_, h2⟩ from
          Fin.ext (by dsimp; omega), Fin.append_right]
      simp only [List.length_ofFn, List.getElem_ofFn]
  have htr : ∀ {w₁ w₂ : ℕ} (hw : w₁ = w₂) (v : BitString w₂),
      (@Tableau.circuit u.k u.State u.fin u.dec u.tm w₂
        (Cslib.Complexity.CircuitValue.timeBound u.C u.d w₂)).eval interpretation v 0 =
      (@Tableau.circuit u.k u.State u.fin u.dec u.tm w₁
        (Cslib.Complexity.CircuitValue.timeBound u.C u.d w₁)).eval interpretation
        (v ∘ Fin.cast hw) 0 := by
    rintro w _ rfl v
    rfl
  have hev : (universalCircuit n S).eval interpretation (Fin.append pad x) 0 =
      (@Tableau.circuit u.k u.State u.fin u.dec u.tm (encUnivInput q).length
        (Cslib.Complexity.CircuitValue.timeBound u.C u.d (encUnivInput q).length)).eval
        interpretation (fun i => (encUnivInput q)[i]) 0 := by
    rw [hcast]
    exact htr hlen (Fin.append pad x)
  exact hev.trans ((u.eval_eq q).trans (by simp only [q, BitString.ofList_ofFn]))

/-- **Polynomial gate-count bound for `universalCircuit n S`**. -/
theorem exists_poly_size_universalCircuit :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ n S : ℕ, (universalCircuit n S).size ≤ p (n + S) := by
  let u := Classical.choice exists_univTM
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp u.size_poly
  refine ⟨fun m => c * (2 * (2 * m + 1 + (2 * m * (23 + 8 * m) + 1 + (2 * m + 1))) + 1 + m + 1) ^ d,
    by fun_prop, fun a b hab => by dsimp only; gcongr, fun n S => ?_⟩
  refine (hcd (universalInputWidth n S)).trans ?_
  have hw : universalInputWidth n S ≤
      2 * (2 * (n + S) + 1 + (2 * (n + S) * (23 + 8 * (n + S)) + 1 + (2 * (n + S) + 1))) + 1 +
        (n + S) := by
    unfold universalInputWidth encCircuitBound
    nlinarith
  dsimp only
  gcongr

/-- **Uniform polynomial-time code generation for `universalCircuit n S`** from `(1^n, 1^S)`. -/
theorem computableInPolyTime_universalCircuit_code :
    ComputableInPolyTime (fun p : ℕ × ℕ => (universalCircuit p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  let u := Classical.choice exists_univTM
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => universalInputWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    unfold universalInputWidth encCircuitBound
    polytime
  exact u.code_poly.comp hw

/-- `@[fun_prop]` constructor bridge for `universalCircuit`. -/
@[fun_prop]
theorem computableCircuitCode_universalCircuit {α : Type} {enc : α ↪ List Bool}
    {n S : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hS : ComputableInPolyTime S enc encUnary) :
    Circuit.ComputableCircuitCode (fun a => universalCircuit (n a) (S a)) enc encOp :=
  Circuit.computableCircuitCode_of_computableInPolyTime
    (computableInPolyTime_universalCircuit_code.comp (hn.prod hS))

/-! ### Concrete 2-input evaluation witness -/

private def and2Circuit : Circuit signature 2 1 :=
  Circuit.oneGate Op.and ![0, 1]

private example (a b : Bool) :
    (universalCircuit 2 1).eval interpretation
      (Fin.append (BitString.ofList (2 * encCircuitBound 2 1 + 1)
        (delimit (encCircuit 1 ⟨2, and2Circuit⟩))) ![a, b]) 0 = (a && b) := by
  rw [eval_universalCircuit and2Circuit (by simp [and2Circuit])]
  cases a <;> cases b <;> rfl

end Cslib.Circuits.Boolean
