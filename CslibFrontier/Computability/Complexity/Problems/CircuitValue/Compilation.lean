/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
public import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PrefixLogSpace
import CslibFrontier.Computability.Circuit.Encoding.RewireLogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Uniform circuit compilation for polynomial-time function families

Given an instance `a`, print a circuit before knowing any of the `n a` input bits `x`.
It returns the first `m a` bits of `F (a, x)`, padding on the right with `false` if needed.
The printer works in logarithmic space when it can print both widths in unary in that space.
The function `F` itself need only be polynomial-time. The printer does not evaluate it.

Apply the Boolean tableau compiler to the question “is bit `j` of `F (a, x)` true?”.
Hardwire the encoded pair `(a, j)` and leave `x` free. Different positions can give different
gate counts. Recounting the gates of earlier blocks gives the offset without saving the blocks.
No decoder for the instance encoding is needed.

## Main results

* `Cslib.Complexity.CircuitValue.exists_logspaceUniformCircuitFamily`: print the full gate
  and output lists in logarithmic space with instance-dependent input and output widths.
* `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`: one polynomial-time circuit-code
  constructor when the unary widths are only known to be computable in polynomial time.
* `Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily_exact`: specialization to fixed-width
  function families returning well-formed De Morgan circuits with exact widths `n a` and `m a`, a
  polynomial-time code constructor, an explicit polynomial gate-count bound, and exact evaluation
  agreement on `{0, 1} ^ (n a)`.

## References

This is a direct argument. For comparison, [Arora and Barak, January 2007 draft, §6.1,
Definition 6.5 and Theorem 6.7, p. 104][AroraBarak07] treat language recognition using
implicit access to a circuit description. Their proof of Lemma 6.31 (p. 112) fixes an
instance and leaves witness bits free for a single output. Here the instance determines
both widths, and the printer writes the full topological code with binary wire numbers.
-/

public section

namespace Cslib.Complexity.CircuitValue

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

private theorem exists_uniformOutputBits {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInLogSpace n enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    ∃ cs : (a : α) → ℕ → Circuit signature (n a) 1,
      ComputableInLogSpace (fun p : α × ℕ => (cs p.1 p.2).code)
        (encProd enc encUnary) encCode ∧
      ∀ a j (x : Fin (n a) → Bool),
        (cs a j).eval interpretation x 0 = (F (a, List.ofFn x)).getD j false := by
  have hbit : ComputableInPolyTime
      (fun p : (α × ℕ) × List Bool => (F (p.1.1, p.2)).getD p.1.2 false)
      (encProd (encProd enc encUnary) encBits) encBool := by fun_prop
  obtain ⟨circuits, hcode, hcorrect⟩ := exists_logspaceUniformCircuits hbit
  let pre (p : α × ℕ) := delimit (encProd enc encUnary p)
  let cs (a : α) (j : ℕ) : Circuit signature (n a) 1 :=
    prefixCircuit (pre (a, j)) (circuits ((pre (a, j)).length + n a))
  have hprefix : ComputableInLogSpace pre (encProd enc encUnary) encBits :=
    (computableInLogSpace_delimit (encProd enc encUnary)).congr fun _ => rfl
  have hwidth := hn.comp' (ComputableInLogSpace.fst enc encUnary)
  have hlength := (ComputableInLogSpace.bitsLength.comp' hprefix).unaryAdd hwidth
  refine ⟨cs, ?_, ?_⟩
  · exact computableInLogSpace_code_prefixCircuit (m := fun _ => 1)
      (c := fun p : α × ℕ => circuits ((pre p).length + n p.1))
      hprefix hwidth (hcode.comp' hlength)
  · intro a j x
    let word := encProd (encProd enc encUnary) encBits ((a, j), List.ofFn x)
    have hcorrectOfFn (N : ℕ) (y : Fin N → Bool) (hy : word = List.ofFn y) :
        (circuits N).eval interpretation y 0 = (F (a, List.ofFn x)).getD j false := by
      obtain rfl : N = word.length := by
        simpa using (congrArg List.length hy).symm
      have hw : (fun i : Fin word.length => word[i]) = y :=
        List.ofFn_injective (List.ofFn_getElem.trans hy)
      rw [← hw]
      exact hcorrect ((a, j), List.ofFn x)
    unfold cs
    rw [eval_prefixCircuit]
    apply hcorrectOfFn
    rw [List.ofFn_fin_append, List.ofFn_getElem]
    rfl

/-- Print a De Morgan circuit for `x ↦ F (a, x)` in deterministic logarithmic space from
`enc a` alone. Both widths are computed in unary and may be zero. For every assignment to
the free inputs the circuit returns the first `m a` bits, padding with `false` if necessary.
This concerns printing the complete code, not evaluating the circuit in logarithmic space. -/
theorem exists_logspaceUniformCircuitFamily {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInLogSpace n enc encUnary)
    (hm : ComputableInLogSpace m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    ∃ circuits : (a : α) → Circuit signature (n a) (m a),
      ComputableInLogSpace (fun a => (circuits a).code) enc encCode ∧
      ∀ a (x : Fin (n a) → Bool) (j : Fin (m a)),
        (circuits a).eval interpretation x j = (F (a, List.ofFn x)).getD j.val false := by
  obtain ⟨bits, hbits, hsem⟩ := exists_uniformOutputBits hn hF
  have print := Circuit.computableInLogSpace_code_pi (σ := signature) (src := encOp)
    (enc := enc) (n := n) (m := m) (cs := bits) hn hm hbits
  refine ⟨fun a => Circuit.pi (fun j : Fin (m a) => bits a j.val), print, fun a x j => ?_⟩
  rw [Circuit.eval_pi]
  exact hsem a j.val x

/-- Compile a polynomial-time function family into circuits with prescribed input and output
widths. One polynomial-time constructor outputs the code for every instance. Output `j` is the
`j`th bit of the function value, defaulting to `false` when that value is shorter than `m a`. -/
theorem exists_uniformCircuitFamily {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    ∃ circuits : (a : α) → Circuit signature (n a) (m a),
      ComputableInPolyTime (fun a => (circuits a).code) enc encCode ∧
      ∀ a (x : Fin (n a) → Bool) (j : Fin (m a)),
        (circuits a).eval interpretation x j = (F (a, List.ofFn x)).getD j.val false := by
  -- Supply the widths as unary parameters. Only this preprocessing needs polynomial time.
  have widths := ComputableInLogSpace.fst (encProd encUnary encUnary) enc
  have forget := (ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) enc) encBits).snd'
  obtain ⟨circuits, hcode, hsem⟩ := exists_logspaceUniformCircuitFamily widths.fst' widths.snd'
    (hF.comp' (forget.prod (ComputableInPolyTime.snd _ _)))
  exact ⟨fun a => circuits ((n a, m a), a),
    hcode.computableInPolyTime.comp' ((hn.prod hm).prod .id'),
    fun a x j => hsem ((n a, m a), a) x j⟩

/-- Compile fixed-width function families into well-formed De Morgan circuits with exact input and
output widths `n a` and `m a`, a polynomial-time code constructor, an explicit polynomial
gate-count bound, and exact agreement with `F` on `{0, 1} ^ (n a)`. -/
theorem exists_uniformCircuitFamily_exact {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits)
    (hlen : ∀ a u, u.length = n a → (F (a, u)).length = m a) :
    ∃ (circuits : (a : α) → Circuit signature (n a) (m a)) (p : Polynomial ℕ),
      ComputableInPolyTime (fun a => (circuits a).code) enc encCode ∧
      (∀ a, (circuits a).size ≤ p.eval (enc a).length) ∧
      ∀ a u, u.length = n a → evalCircuitOutputs (circuits a).code u = F (a, u) := by
  obtain ⟨circuits, hcode, hsem⟩ := exists_uniformCircuitFamily hn hm hF
  have hsize_pt : ComputableInPolyTime (fun a => (circuits a).size) enc encUnary := by
    convert (ComputableInPolyTime.length_list encGate).comp hcode.fst' using 1
    exact funext fun a => (Circuit.length_code_fst (circuits a)).symm
  obtain ⟨p, hp⟩ := (ComputableInPolyTime.polyBounded hsize_pt).exists_polynomial
  refine ⟨circuits, p, hcode, fun a => hp a, fun a u hu => ?_⟩
  let x (i : Fin (n a)) := u[i.val]'(i.isLt.trans_eq hu.symm)
  have hx : List.ofFn x = u :=
    (List.ofFn_congr hu.symm x).trans List.ofFn_getElem
  rw [← hx, evalCircuitOutputs_code]
  refine List.ext_getElem (by simp [hlen a _ List.length_ofFn]) fun i _ hj => ?_
  simp only [List.getElem_ofFn, hsem a x, List.getD_eq_getElem _ _ hj]

end Cslib.Complexity.CircuitValue
