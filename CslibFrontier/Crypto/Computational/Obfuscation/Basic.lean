/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.SubExp.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured

/-!
# Indistinguishability obfuscation (`iO`) interfaces

Freezes the Day-1 interface for indistinguishability obfuscation (`iO`) of single-output De Morgan
circuits matching Jain, Lin, and Sahai (STOC 2021, arXiv:2008.09317v1, Definition 2.2, pp. 5-6) and
Barak et al. (CRYPTO 2001 / JACM 2012):

* `Cslib.Crypto.Obfuscation.BoolCircuit`: arity-bundled single-output De Morgan circuit, matching
  `Cslib.Circuits.Boolean.encCircuit 1`.
* `Cslib.Crypto.Obfuscation.BoolCircuit.FuncEquiv` and `BoolCircuit.SameShape`: functional
  equivalence and same-shape (input arity and gate count) relations.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator`: uniform randomized obfuscation `obf`
  paired with deterministic evaluation `eval`.
* `IndistinguishabilityObfuscator.IsPPT`, `IndistinguishabilityObfuscator.Correct`,
  `IndistinguishabilityObfuscator.IsSubExpIO`, `IndistinguishabilityObfuscator.IsNonuniformIO`,
  and `IndistinguishabilityObfuscator.IsUniformIO`: uniform strict-PPT efficiency (which implies
  polynomial slowdown), perfect functional correctness, and sub-exponential, nonuniform `P/poly`,
  and uniform strict-PPT indistinguishability security.

## Main definitions

* `Cslib.Crypto.Obfuscation.BoolCircuit`: single-output De Morgan circuit with bundled input arity.
* `Cslib.Crypto.Obfuscation.BoolCircuit.FuncEquiv`: functional equivalence of Boolean circuits.
* `Cslib.Crypto.Obfuscation.BoolCircuit.SameShape`: equality of input arity and gate count.
* `Cslib.Crypto.Obfuscation.ObfInput`, `Cslib.Crypto.Obfuscation.encObfInput`,
  `Cslib.Crypto.Obfuscation.EvalInput`, `Cslib.Crypto.Obfuscation.encEvalInput`: structured inputs
  and framed binary encodings for `obf` and `eval`.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator`: obfuscator syntax (`obf`, `eval`).
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsPPT`: uniform strict-PPT efficiency.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.Correct`: perfect functional
  correctness across all supported obfuscated programs and inputs.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsSubExpIO`: sub-exponential circuit
  indistinguishability obfuscation with universal reciprocal exponent `d > 0`.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsNonuniformIO`: standard nonuniform
  `P/poly` indistinguishability obfuscation.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsUniformIO`: standard uniform
  strict-PPT indistinguishability obfuscation.

## Main results

* `Cslib.Crypto.Obfuscation.BoolCircuit.funcEquiv_equivalence`,
  `Cslib.Crypto.Obfuscation.BoolCircuit.sameShape_equivalence`: equivalence relations for circuit
  functional equivalence and same-shape matching.
* `Cslib.Crypto.Obfuscation.BoolCircuit.FuncEquiv.eval_ofList_eq`: functionally equivalent circuits
  agree on arbitrary bit-list inputs via `BitString.ofList`.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsPPT.exists_obf_width_bound`: uniform
  strict-PPT obfuscation induces a polynomially bounded obfuscated-program length schedule.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.Correct.eval_eq_of_funcEquiv`:
  perfectly correct obfuscations of functionally equivalent circuits agree on every input.
* `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsSubExpIO.toNonuniformIO`,
  `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsNonuniformIO.toUniformIO`,
  `Cslib.Crypto.Obfuscation.IndistinguishabilityObfuscator.IsSubExpIO.toUniformIO`: security
  implications from sub-exponential `iO` to nonuniform `P/poly` `iO` and uniform strict-PPT `iO`.

## References

* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Definition 2.2, pp. 5-6, and Theorem 5.5, pp. 22-23.
* B. Barak, O. Goldreich, R. Impagliazzo, S. Rudich, A. Sahai, S. Vadhan, K. Yang, *On the
  (Im)possibility of Obfuscating Programs*, CRYPTO 2001 / JACM 2012.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 6.1.
-/

public section

namespace Cslib.Crypto.Obfuscation

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Filter

/-! ### Boolean circuit equivalence and shape -/

/-- A single-output De Morgan circuit with its input arity bundled, matching
`Cslib.Circuits.Boolean.encCircuit 1`. -/
abbrev BoolCircuit := Σ n : ℕ, Circuit signature n 1

namespace BoolCircuit

/-- Two single-output De Morgan circuits are **functionally equivalent** when they have the same
input arity and compute the same Boolean function on every input. -/
@[expose] def FuncEquiv (C₀ C₁ : BoolCircuit) : Prop :=
  ∃ h : C₀.1 = C₁.1,
    ∀ x : Fin C₀.1 → Bool,
      C₀.2.eval interpretation x 0 = C₁.2.eval interpretation (x ∘ Fin.cast h.symm) 0

/-- Reflexivity of circuit functional equivalence. -/
@[refl] theorem FuncEquiv.refl (C : BoolCircuit) : C.FuncEquiv C :=
  ⟨rfl, fun x => by simp⟩

/-- Symmetry of circuit functional equivalence. -/
@[symm] theorem FuncEquiv.symm {C₀ C₁ : BoolCircuit} (h : C₀.FuncEquiv C₁) :
    C₁.FuncEquiv C₀ := by
  obtain ⟨harity, heval⟩ := h
  refine ⟨harity.symm, fun x => ?_⟩
  have hx := heval (x ∘ Fin.cast harity)
  simpa [Function.comp_def] using hx.symm

/-- Transitivity of circuit functional equivalence. -/
@[trans] theorem FuncEquiv.trans {C₀ C₁ C₂ : BoolCircuit}
    (h₀₁ : C₀.FuncEquiv C₁) (h₁₂ : C₁.FuncEquiv C₂) : C₀.FuncEquiv C₂ := by
  obtain ⟨h01, hev01⟩ := h₀₁
  obtain ⟨h12, hev12⟩ := h₁₂
  refine ⟨h01.trans h12, fun x => (hev01 x).trans ?_⟩
  simpa [Function.comp_def] using hev12 (x ∘ Fin.cast h01.symm)

/-- `BoolCircuit.FuncEquiv` is an equivalence relation. -/
theorem funcEquiv_equivalence : Equivalence FuncEquiv :=
  ⟨FuncEquiv.refl, FuncEquiv.symm, FuncEquiv.trans⟩

/-- Functional equivalence at identical input arity `n` simplifies to pointwise evaluation
equality. -/
@[simp, scoped grind =]
theorem funcEquiv_iff_of_eq {n : ℕ} (c₀ c₁ : Circuit signature n 1) :
    FuncEquiv ⟨n, c₀⟩ ⟨n, c₁⟩ ↔
      ∀ x : Fin n → Bool, c₀.eval interpretation x 0 = c₁.eval interpretation x 0 := by
  constructor
  · rintro ⟨_, hev⟩ x
    simpa [Function.comp_def] using hev x
  · intro hev
    exact ⟨rfl, fun x => by simpa [Function.comp_def] using hev x⟩

/-- Functionally equivalent circuits agree on arbitrary bit lists read via `BitString.ofList`. -/
theorem FuncEquiv.eval_ofList_eq {C₀ C₁ : BoolCircuit} (h : C₀.FuncEquiv C₁) (xs : List Bool) :
    C₀.2.eval interpretation (Cslib.BitString.ofList C₀.1 xs) 0 =
      C₁.2.eval interpretation (Cslib.BitString.ofList C₁.1 xs) 0 := by
  obtain ⟨_, hev⟩ := h
  exact hev (Cslib.BitString.ofList C₀.1 xs)

/-- Two single-output De Morgan circuits have the **same shape** when they share the same input
arity and gate count (`|C₀| = |C₁|`, matching Jain, Lin, and Sahai, STOC 2021, Definition 2.2). -/
@[expose] def SameShape (C₀ C₁ : BoolCircuit) : Prop :=
  C₀.1 = C₁.1 ∧ C₀.2.size = C₁.2.size

/-- Reflexivity of `BoolCircuit.SameShape`. -/
@[refl] theorem SameShape.refl (C : BoolCircuit) : C.SameShape C :=
  ⟨rfl, rfl⟩

/-- Symmetry of `BoolCircuit.SameShape`. -/
@[symm] theorem SameShape.symm {C₀ C₁ : BoolCircuit} (h : C₀.SameShape C₁) :
    C₁.SameShape C₀ :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `BoolCircuit.SameShape`. -/
@[trans] theorem SameShape.trans {C₀ C₁ C₂ : BoolCircuit}
    (h₀₁ : C₀.SameShape C₁) (h₁₂ : C₁.SameShape C₂) : C₀.SameShape C₂ :=
  ⟨h₀₁.1.trans h₁₂.1, h₀₁.2.trans h₁₂.2⟩

/-- `BoolCircuit.SameShape` is an equivalence relation. -/
theorem sameShape_equivalence : Equivalence SameShape :=
  ⟨SameShape.refl, SameShape.symm, SameShape.trans⟩

end BoolCircuit

/-! ### Structured inputs and encodings -/

/-- Input record to an indistinguishability obfuscator: unary security parameter `secParam` and
single-output De Morgan circuit `circuit`. -/
structure ObfInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Single-output De Morgan circuit to obfuscate. -/
  circuit : BoolCircuit

/-- Framed binary encoding of `ObfInput`: `secParam` in unary via `encUnary`, followed by `circuit`
via `Cslib.Circuits.Boolean.encCircuit 1`. -/
enc_structure encObfInput : ObfInput where
  secParam : encUnary,
  circuit : (encCircuit 1)

/-- Input record to an obfuscated-program evaluator: obfuscated program word `program` and input
bit list `inputBits`. -/
structure EvalInput where
  /-- Obfuscated program word output by `obf`. -/
  program : List Bool
  /-- Input bit string for circuit evaluation. -/
  inputBits : List Bool

/-- Framed binary encoding of `EvalInput`: framed `program` word followed by raw `inputBits`. -/
enc_structure encEvalInput : EvalInput where
  program : encBits,
  inputBits : encBits

/-! ### Indistinguishability obfuscator syntax, efficiency, correctness, and security -/

/-- **Syntax of an indistinguishability obfuscator (`iO`)** for single-output De Morgan circuits
(Jain, Lin, and Sahai, STOC 2021, arXiv:2008.09317v1, Definition 2.2, pp. 5-6):
* `obf κ C` is a randomized algorithm outputting an obfuscated program word `List Bool`;
* `eval P x` deterministically evaluates an obfuscated program `P` on input bits `x`. -/
structure IndistinguishabilityObfuscator where
  /-- Randomized obfuscation algorithm taking `(secParam, circuit)` to an obfuscated word. -/
  obf : ℕ → BoolCircuit → ProbComp (List Bool)
  /-- Deterministic evaluator taking `(program, inputBits)` to a Boolean output. -/
  eval : List Bool → List Bool → Bool

namespace IndistinguishabilityObfuscator

variable (O : IndistinguishabilityObfuscator)

/-- **Uniform strict-PPT efficiency** of an indistinguishability obfuscator, implying polynomial
slowdown in `secParam + |encCircuit 1 C|`: `obf` is uniform strict PPT on `encObfInput`, and `eval`
is deterministic polynomial time on `encEvalInput`. -/
structure IsPPT : Prop where
  /-- Obfuscation is uniform strict PPT on `(1^κ, encCircuit 1 C)`. -/
  obf_ppt : IsPPTOn encObfInput encBits (fun x => O.obf x.secParam x.circuit)
  /-- Evaluation is deterministic polynomial time on `(program, inputBits)`. -/
  eval_poly : ComputableInPolyTime (fun x => O.eval x.program x.inputBits) encEvalInput encBool

/-- Uniform strict-PPT obfuscation guarantees a polynomially bounded obfuscated-program length
schedule for every circuit family with polynomially bounded circuit encoding length. -/
theorem IsPPT.exists_obf_width_bound {O : IndistinguishabilityObfuscator} (hPPT : O.IsPPT)
    {C : ℕ → BoolCircuit} (hC : PolynomiallyBounded fun κ => (encCircuit 1 (C κ)).length) :
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      ∀ κ P, P ∈ (ProbComp.eval (O.obf κ (C κ))).support → P.length ≤ width κ := by
  obtain ⟨c, d, hlen⟩ := hPPT.obf_ppt.length_le
  refine ⟨fun κ => c * ((encObfInput ⟨κ, C κ⟩).length + 1) ^ d, ?_, ?_⟩
  · have hEncLen : ∀ κ, (encObfInput ⟨κ, C κ⟩).length =
        2 * κ + 1 + (encCircuit 1 (C κ)).length := by
      intro κ
      simp only [encObfInput_apply, encObfInputFields, encProd_apply, encUnary_apply,
        List.length_append, Cslib.Encoding.length_delimit, List.length_replicate]
    simp_rw [hEncLen]
    fun_prop
  · intro κ P hP
    simpa only [encBits_apply] using hlen ⟨κ, C κ⟩ P hP

/-- **Perfect functional correctness** (Jain, Lin, and Sahai, STOC 2021, Definition 2.2, pp. 5-6):
every supported obfuscated program `P` of `C` evaluates identically to `C` on every input
`x : Fin C.1 → Bool`. -/
@[expose] def Correct : Prop :=
  ∀ (κ : ℕ) (C : BoolCircuit) (P : List Bool),
    P ∈ (ProbComp.eval (O.obf κ C)).support →
    ∀ x : Fin C.1 → Bool,
      O.eval P (List.ofFn x) = C.2.eval interpretation x 0

/-- Perfectly correct obfuscations of functionally equivalent circuits evaluate identically on
matching inputs. -/
theorem Correct.eval_eq_of_funcEquiv {O : IndistinguishabilityObfuscator} (hCorr : O.Correct)
    {κ : ℕ} {C₀ C₁ : BoolCircuit} (hEq : C₀.FuncEquiv C₁)
    {P₀ P₁ : List Bool}
    (hP₀ : P₀ ∈ (ProbComp.eval (O.obf κ C₀)).support)
    (hP₁ : P₁ ∈ (ProbComp.eval (O.obf κ C₁)).support)
    (x : Fin C₀.1 → Bool) :
    O.eval P₀ (List.ofFn x) = O.eval P₁ (List.ofFn (x ∘ Fin.cast hEq.choose.symm)) := by
  rw [hCorr κ C₀ P₀ hP₀ x, hCorr κ C₁ P₁ hP₁ (x ∘ Fin.cast hEq.choose.symm)]
  exact hEq.choose_spec x

/-- **Sub-exponential indistinguishability obfuscation (`SubExp-iO`)** (Jain, Lin, and Sahai,
STOC 2021, Definition 2.2 and Theorem 5.5, pp. 5-6, 22-23): `O` is uniform strict PPT and perfectly
correct, and there exists a universal reciprocal exponent `d > 0` such that for every pair of
same-shape, functionally equivalent circuit families `(C₀, C₁)` with polynomially bounded encoding
length, `O.obf κ (C₀ κ)` and `O.obf κ (C₁ κ)` are `SubExpCircuitIndistinguishableWithExp d` at
some polynomially bounded output width. -/
@[expose] def IsSubExpIO : Prop :=
  O.IsPPT ∧ O.Correct ∧
  ∃ d : ℕ, 0 < d ∧
    ∀ (C₀ C₁ : ℕ → BoolCircuit),
      PolynomiallyBounded (fun κ => (encCircuit 1 (C₀ κ)).length) →
      (∀ κ, (C₀ κ).SameShape (C₁ κ)) →
      (∀ κ, (C₀ κ).FuncEquiv (C₁ κ)) →
      ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
        SubExpCircuitIndistinguishableWithExp d width
          (fun κ => ProbComp.eval (O.obf κ (C₀ κ)))
          (fun κ => ProbComp.eval (O.obf κ (C₁ κ)))

/-- **Standard nonuniform `P/poly` indistinguishability obfuscation**: `O` is uniform strict PPT
and perfectly correct, and obfuscations of every polynomially bounded same-shape functionally
equivalent circuit pair `(C₀, C₁)` are `NonuniformlyIndistinguishable`. -/
@[expose] def IsNonuniformIO : Prop :=
  O.IsPPT ∧ O.Correct ∧
  ∀ (C₀ C₁ : ℕ → BoolCircuit),
    PolynomiallyBounded (fun κ => (encCircuit 1 (C₀ κ)).length) →
    (∀ κ, (C₀ κ).SameShape (C₁ κ)) →
    (∀ κ, (C₀ κ).FuncEquiv (C₁ κ)) →
    NonuniformlyIndistinguishable
      (fun κ => ProbComp.eval (O.obf κ (C₀ κ)))
      (fun κ => ProbComp.eval (O.obf κ (C₁ κ)))

/-- **Standard uniform strict-PPT indistinguishability obfuscation**: `O` is uniform strict PPT and
perfectly correct, and obfuscations of every polynomially bounded same-shape functionally
equivalent circuit pair `(C₀, C₁)` are `ComputationallyIndistinguishable`. -/
@[expose] def IsUniformIO : Prop :=
  O.IsPPT ∧ O.Correct ∧
  ∀ (C₀ C₁ : ℕ → BoolCircuit),
    PolynomiallyBounded (fun κ => (encCircuit 1 (C₀ κ)).length) →
    (∀ κ, (C₀ κ).SameShape (C₁ κ)) →
    (∀ κ, (C₀ κ).FuncEquiv (C₁ κ)) →
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (O.obf κ (C₀ κ)))
      (fun κ => ProbComp.eval (O.obf κ (C₁ κ)))

/-- Sub-exponential indistinguishability obfuscation implies standard nonuniform `P/poly`
indistinguishability obfuscation via
`SubExpCircuitIndistinguishableWithExp.nonuniformlyIndistinguishable`. -/
theorem IsSubExpIO.toNonuniformIO {O : IndistinguishabilityObfuscator} (h : O.IsSubExpIO) :
    O.IsNonuniformIO := by
  obtain ⟨hPPT, hCorr, d, _, hSec⟩ := h
  refine ⟨hPPT, hCorr, fun C₀ C₁ hLen hShape hEquiv => ?_⟩
  obtain ⟨width, hWidth, hSubExp⟩ := hSec C₀ C₁ hLen hShape hEquiv
  exact hSubExp.nonuniformlyIndistinguishable hWidth

/-- Nonuniform `P/poly` indistinguishability obfuscation implies uniform strict-PPT
indistinguishability obfuscation. -/
theorem IsNonuniformIO.toUniformIO {O : IndistinguishabilityObfuscator} (h : O.IsNonuniformIO) :
    O.IsUniformIO := by
  obtain ⟨hPPT, hCorr, hSec⟩ := h
  exact ⟨hPPT, hCorr, fun C₀ C₁ hLen hShape hEquiv =>
    (hSec C₀ C₁ hLen hShape hEquiv).computationallyIndistinguishable⟩

/-- Sub-exponential indistinguishability obfuscation implies uniform strict-PPT
indistinguishability obfuscation. -/
theorem IsSubExpIO.toUniformIO {O : IndistinguishabilityObfuscator} (h : O.IsSubExpIO) :
    O.IsUniformIO :=
  h.toNonuniformIO.toUniformIO

end IndistinguishabilityObfuscator

end Cslib.Crypto.Obfuscation
