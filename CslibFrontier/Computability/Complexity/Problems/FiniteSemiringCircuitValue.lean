/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Arithmetic.VP
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.SimulationLogSpace
import CslibFrontier.Computability.Circuit.Monotone.Encoding
import CslibFrontier.Computability.Complexity.Problems.MonotoneCircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fin.VecNotation

/-!
# Closed circuit value over a fixed finite semiring

The leaves of a circuit are constants, not variables. Given the circuit and a target value,
does its designated output equal the target? We use the well-formed instances of
[Ganardi et al., §4][GanardiHuckeKoenigLohrey2016] with gates listed in dependency order.
Gates may be shared or unused. We do not sort arbitrarily numbered DAGs in logspace.

The hardness hypothesis is local: a subset closed under both operations has distinct
additive and multiplicative identities `z` and `u`. Neither need be an identity outside the
subset, and we do not assume `z` absorbs multiplication. The proof also drops commutativity
of addition and associativity of multiplication from the semiring laws of §3.2.

Take a positive sum `s` of copies of `u` with `s + s = s`. If `s ≠ z`, encode true by `s`;
otherwise encode it by `u`, which then has an additive inverse. In both cases false is `z`
and AND is multiplication. A single formula `x + (y + (x * y) * c)` computes OR: choose
`c = z` in the first case and the inverse in the second. Thus the reduction need not find
or encode a copy of a modular ring.

## Main definitions

* `Cslib.HasZeroOneSubsemiring`: the negation of being `{0,1}`-free.
* `Cslib.Complexity.FiniteSemiringCircuitValueInstance`: a closed circuit and a target.
* `Cslib.Complexity.FiniteSemiringCircuitValue`, `Cslib.Complexity.encFiniteSemiringCircuitValue`:
  the equality problem and its binary encoding.

## Main results

* `Cslib.Complexity.FiniteSemiringCircuitValue.mem_P`: evaluation and comparison are in `P`
  for any two operations on a finite carrier.
* `Cslib.Complexity.FiniteSemiringCircuitValue.logSpaceComplete`: `P`-completeness under
  deterministic logspace many-one reductions in the non-`{0,1}`-free case.

## References

* [M. Ganardi, D. Hucke, D. König, M. Lohrey, *Circuit Evaluation for Finite Semirings*,
  arXiv:1602.04560v2][GanardiHuckeKoenigLohrey2016], §2 p. 3, §3.2 pp. 4–5, §4 p. 6 and
  Lemma 4.5 pp. 7–8.
-/

public section

namespace Cslib

/-- Some subset closed under both operations has distinct two-sided identities for addition
and multiplication [Ganardi et al., §3.2][GanardiHuckeKoenigLohrey2016]. The additive identity
is not required to be a multiplicative zero. -/
@[expose] def HasZeroOneSubsemiring (R : Type*) [Add R] [Mul R] : Prop :=
  ∃ (S : Set R) (z u : R), z ∈ S ∧ u ∈ S ∧ z ≠ u ∧
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ x * y ∈ S) ∧
    (∀ x ∈ S, z + x = x) ∧ (∀ x ∈ S, x + z = x) ∧
    (∀ x ∈ S, u * x = x) ∧ (∀ x ∈ S, x * u = x)

namespace Complexity

open Circuits Turing.MultiTapeTM

/-- A circuit with no input wires, ordered binary gates and one output, and the requested value.
The carrier and operations are fixed, not part of the instance. -/
structure FiniteSemiringCircuitValueInstance (R : Type) where
  /-- Constants may be any elements of `R`. Every argument names an earlier gate. -/
  circuit : Circuit (arithSignature R) 0 1
  /-- The value to compare with the output. -/
  target : R

/-- The output on the unique empty assignment must equal the supplied target exactly. -/
@[expose] def FiniteSemiringCircuitValue (R : Type) [Add R] [Mul R] :
    Set (FiniteSemiringCircuitValueInstance R) :=
  {x | x.circuit.eval (arithInterpretationWith R id) Fin.elim0 0 = x.target}

variable {R : Type}

/-- The framed gate list and single output wire in binary. The input count is fixed at zero,
so no arity header is needed. Constant labels use `e`. -/
abbrev encClosedArithCircuit (e : R ↪ List Bool) : Circuit (arithSignature R) 0 1 ↪ List Bool :=
  (⟨Circuit.code, Circuit.code_injective⟩ : Circuit (arithSignature R) 0 1 ↪ _).trans
    (Circuit.encCode (ArithOp.encoding e))

/-- A framed binary circuit code followed by the target, with the same encoding `e` for
constants and target. Malformed words are outside the encoded instance domain. -/
enc_structure encFiniteSemiringCircuitValue (e : R ↪ List Bool) :
    FiniteSemiringCircuitValueInstance R where
  circuit : (encClosedArithCircuit e), target : e

namespace FiniteSemiringCircuitValue

/-- The finite gate table suffices for the upper bound; no algebraic laws are needed. -/
theorem mem_P [Finite R] [Add R] [Mul R] (e : R ↪ List Bool) :
    FiniteSemiringCircuitValue R ∈ P (encFiniteSemiringCircuitValue e) := by
  classical
  rcases isEmpty_or_nonempty R with h | h
  · exact ⟨_, .const false, fun x => isEmptyElim x.target⟩
  obtain ⟨d⟩ := h
  have raw : ComputableInPolyTime (fun x : FiniteSemiringCircuitValueInstance R =>
      (x.circuit.code, x.target)) (encFiniteSemiringCircuitValue e)
      (encProd (Circuit.encCode (ArithOp.encoding e)) e) := .of_eq fun _ => rfl
  have outputs := Circuits.computableInPolyTime_evalOutputs (eU := e)
    (arithInterpretationWith R id) d raw.fst' (.const (List.ofFn (Fin.elim0 : Fin 0 → R)))
  have value := outputs.listHeadDWithInput (.const d)
  have compare := ComputableInPolyTime.of_finite (encIn := encProd e e) (encOut := encBool)
    fun p : R × R => decide (p.1 = p.2)
  refine ⟨_, compare.comp' (value.pair raw.snd'), fun x => ?_⟩
  simp only [FiniteSemiringCircuitValue, Set.mem_ofPred_eq, decide_eq_true_eq,
    Circuit.evalOutputs_code, List.ofFn_succ, List.headD_cons]

/-- The two values used by the reduction and the correction for the double-true case of OR. -/
private structure BooleanGates (R : Type) [Add R] [Mul R] where
  bit : Bool → R
  correction : R
  ne : bit false ≠ bit true
  and_eq : ∀ x y, bit (x && y) = bit x * bit y
  or_eq : ∀ x y, bit (x || y) = bit x + (bit y + bit x * bit y * correction)

private theorem booleanGates [Finite R] [AddSemigroup R] [Mul R] [LeftDistribClass R]
    [RightDistribClass R] (h : HasZeroOneSubsemiring R) : Nonempty (BooleanGates R) := by
  obtain ⟨S, z, u, hz, hu, hne, closed, zl, zr, ul, ur⟩ := h
  have zz : z * z = z := by
    calc
      z * z = z * z + z := (zr _ (closed _ hz _ hz).2).symm
      _ = z * z + z * u := by rw [ur _ hz]
      _ = z * (z + u) := (mul_add ..).symm
      _ = z := by rw [zl _ hu, ur _ hz]
  let _ : Zero S := ⟨⟨z, hz⟩⟩
  let _ : Add S := ⟨fun x y => ⟨x.val + y.val, (closed _ x.property _ y.property).1⟩⟩
  let _ : AddMonoid S :=
    { zero_add := fun x => Subtype.ext (zl _ x.property)
      add_zero := fun x => Subtype.ext (zr _ x.property)
      add_assoc := fun x y w => Subtype.ext (add_assoc x.val y.val w.val)
      nsmul := nsmulRec }
  let one : S := ⟨u, hu⟩
  let s (i : ℕ) : R := (i • one : S).val
  have smem (i : ℕ) : s i ∈ S := (i • one : S).property
  have s0 : s 0 = z := congrArg (fun x : S => x.val) (zero_nsmul one)
  have step (i : ℕ) : s (i + 1) = u + s i :=
    congrArg (fun x : S => x.val) (show (i + 1) • one = one + i • one by rw [succ_nsmul'])
  have left (i : ℕ) : z * s i = z := by
    induction i with
    | zero => rw [s0, zz]
    | succ i ih => rw [step, mul_add, ur _ hz, ih, zl _ hz]
  have right (i : ℕ) : s i * z = z := by
    induction i with
    | zero => rw [s0, zz]
    | succ i ih => rw [step, add_mul, ul _ hz, ih, zl _ hz]
  obtain ⟨k, hk, he⟩ := exists_idempotent_pow (Multiplicative.ofAdd one)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have idem : s (n + 1) + s (n + 1) = s (n + 1) :=
    congrArg (fun x : S => x.val)
      (show (n + 1) • one + (n + 1) • one = (n + 1) • one from he.eq)
  obtain ⟨t, c, ht, hne', zt, tz, tt, zc, fix⟩ :
      ∃ t c : R, t ∈ S ∧ z ≠ t ∧ z * t = z ∧ t * z = z ∧ t * t = t ∧
        z * c = z ∧ t + (t + t * c) = t := by
    by_cases hzero : s (n + 1) = z
    · refine ⟨u, s n, hu, hne, ur _ hz, ul _ hz, ul _ hu, left n, ?_⟩
      rw [ul _ (smem n), ← step n, hzero, zr _ hu]
    · have prod (i : ℕ) : s (i + 1) * s (n + 1) = s (n + 1) := by
        induction i with
        | zero => rw [step 0, s0, zr _ hu, ul _ (smem _)]
        | succ i ih => rw [step (i + 1), add_mul, ul _ (smem _), ih, idem]
      refine ⟨s (n + 1), z, smem _, Ne.symm hzero, left _, right _, prod n, zz, ?_⟩
      rw [right, zr _ (smem _), idem]
  refine ⟨⟨fun b => if b then t else z, c, hne', ?_, ?_⟩⟩
  · rintro (_ | _) (_ | _) <;> simp [zz, zt, tz, tt]
  · rintro (_ | _) (_ | _) <;> simp [zz, zt, tz, tt, zc, zl _ hz, zl _ ht, zr _ ht, fix]

private abbrev constants {n : ℕ} (v : Fin n → R) : Circuit (arithSignature R) 0 n :=
  Arithmetic.projectionCircuit fun i => .inr (v i)

/-- Replacing the `n` inputs by the first `n` constant gates changes no wire numbers,
including an output that selects an input directly. -/
private theorem code_close {n : ℕ} (c : Circuit (arithSignature R) n 1) (v : Fin n → R) :
    (c.comp (constants v)).code =
      ((List.ofFn fun i => (ArithOp.const (v i), [])) ++ c.code.1, c.code.2) := by
  let rows : List (ArithOp R × List ℕ) := List.ofFn fun i => (.const (v i), [])
  have hc : (constants v).code = (rows, List.range n) := by
    simp only [constants, Arithmetic.projectionCircuit, Sum.elim_inr, Circuit.code_pi_oneGate]
    refine Prod.ext rfl ?_
    change (List.ofFn fun i : Fin n => 0 + i.val) = List.range n
    simpa using (List.map_range_eq_ofFn n id).symm
  have wire : Circuit.compCodeWire 0 (rows, List.range n) = id := by
    rw [← Circuit.compCodeWire_range_self (Op := ArithOp R) n]
    funext i
    simp [Circuit.compCodeWire, rows]
  rw [Circuit.code_comp, hc, Circuit.compCode, wire]
  simp [rows]

private def padded {n : ℕ} (a : R) (last : Line (arithSignature R) n 4) :
    Circuit (arithSignature R) n 1 :=
  let fill (k : ℕ) : Line (arithSignature R) n k := ⟨.const a, Fin.elim0⟩
  let p := (Program.empty : Program (arithSignature R) n 0).gate (fill 0)
  let q := ((p.gate (fill 1)).gate (fill 2)).gate (fill 3)
  ⟨q.gate last, fun _ => .gate 4⟩

section Reduction

variable [Add R] [Mul R]

/-- Each block returns gate 4. OR needs all five gates, including its constant. -/
private def block (g : BooleanGates R) :
    (op : Monotone.Op) → Circuit (arithSignature R) (Monotone.signature.Arity op) 1
  | .const b => padded (g.bit b) ⟨.const (g.bit b), Fin.elim0⟩
  | .and => padded (g.bit false) ⟨.mul, Wire.input⟩
  | .or =>
    let p := (Program.empty : Program (arithSignature R) 2 0).gate ⟨.const g.correction, Fin.elim0⟩
    let q := p.gate ⟨.mul, Wire.input⟩
    let r := q.gate ⟨.mul, ![.gate 1, .gate 0]⟩
    let s := r.gate ⟨.add, ![.input 1, .gate 2]⟩
    ⟨s.gate ⟨.add, ![.input 0, .gate 3]⟩, fun _ => .gate 4⟩

private theorem layout (g : BooleanGates R) (op : Monotone.Op) :
    (block g op).size = 5 ∧
      ((block g op).outputs 0).toNat = Monotone.signature.Arity op + 5 - 1 := by
  cases op <;> exact ⟨rfl, rfl⟩

private def translate (g : BooleanGates R) (x : MonotoneCircuitValueInstance) :
    FiniteSemiringCircuitValueInstance R where
  circuit := (x.circuit.simulate (block g)).comp (constants (g.bit ∘ x.input))
  target := g.bit true

private theorem translate_correct (g : BooleanGates R) (x : MonotoneCircuitValueInstance) :
    x ∈ MonotoneCircuitValue ↔ translate g x ∈ FiniteSemiringCircuitValue R := by
  let I : Interpretation Monotone.signature R := fun op v =>
    (block g op).eval (arithInterpretationWith R id) v 0
  have realizes : ∀ op, (block g op).Computes (arithInterpretationWith R id) (single (I op)) :=
    fun _ _ => funext fun i => congrArg _ (Subsingleton.elim i 0)
  let h : Homomorphism Monotone.interpretation I :=
    ⟨g.bit, fun op v => by
      cases op with
      | const b => rfl
      | and => exact g.and_eq (v 0) (v 1)
      | or => exact g.or_eq (v 0) (v 1)⟩
  have input : (constants (g.bit ∘ x.input)).eval (arithInterpretationWith R id) Fin.elim0 =
      g.bit ∘ x.input := by
    funext i
    simp [constants]
  have eval : (translate g x).circuit.eval (arithInterpretationWith R id) Fin.elim0 0 =
      g.bit (x.circuit.eval Monotone.interpretation x.input 0) := by
    simp only [translate, Circuit.eval_comp, input,
      x.circuit.eval_simulate (block g) realizes]
    exact (congrFun (x.circuit.map_eval h x.input) 0).symm
  change x.circuit.eval Monotone.interpretation x.input 0 = true ↔
    (translate g x).circuit.eval (arithInterpretationWith R id) Fin.elim0 0 = g.bit true
  rw [eval]
  cases x.circuit.eval Monotone.interpretation x.input 0 <;> simp [g.ne]

private theorem constantRows_logSpace (g : BooleanGates R) (e : R ↪ List Bool) :
    ComputableInLogSpace (fun x : MonotoneCircuitValueInstance =>
      List.ofFn fun i => (ArithOp.const (g.bit (x.input i)), ([] : List ℕ)))
      encMonotoneCircuitValue (encList (Circuit.encGate (ArithOp.encoding e))) := by
  have bit : ComputableInLogSpace (fun p : MonotoneCircuitValueInstance × ℕ =>
      ((List.ofFn p.1.input).drop p.2).headD false) (encProd encMonotoneCircuitValue encUnary)
      encBool := (ComputableInLogSpace.bitsHeadD false).comp' (.bitsDrop'
        (MonotoneCircuitValueInstance.input_logSpace (.fst _ _)) (.snd _ _))
  have row := (ComputableInLogSpace.of_finite (encIn := encBool)
    (encMid := Circuit.encGate (ArithOp.encoding e))
    fun b => (ArithOp.const (g.bit b), ([] : List ℕ))).comp' bit
  have n := MonotoneCircuitValueInstance.arity_logSpace ComputableInLogSpace.id
  refine (n.map_range row).congr_fun fun x => ?_
  rw [List.map_range_eq_ofFn]
  simp [List.headD_eq_head?_getD, List.head?_drop]

private theorem translate_logSpace (g : BooleanGates R) (e : R ↪ List Bool) :
    ComputableInLogSpace (translate g) encMonotoneCircuitValue
      (encFiniteSemiringCircuitValue e) := by
  have circuit : ComputableInLogSpace (fun x : MonotoneCircuitValueInstance =>
      ⟨x.arity, x.circuit⟩) encMonotoneCircuitValue (Monotone.encCircuit 1) :=
    .of_undelimit fun x => by
      rw [Monotone.encCircuit_apply]
      exact (Encoding.undelimit_delimit_append _ (List.ofFn x.input)).symm
  have writer := Circuit.computableInLogSpace_simulate_of_blocks (τ := arithSignature R)
    (dst := ArithOp.encoding e) (fun _ => block g) circuit
    ((ComputableInLogSpace.of_finite fun op => (block g op).program.code).comp' (.snd _ _))
    (fun _ => ⟨5, by decide, fun _ => layout g _⟩)
  have code : ComputableInLogSpace (fun x : MonotoneCircuitValueInstance =>
      (x.arity, (x.circuit.simulate (block g)).code)) encMonotoneCircuitValue
      (encProd encUnary (Circuit.encCode (ArithOp.encoding e))) := writer.congr fun _ => rfl
  have rows := ComputableInLogSpace.listAppend (constantRows_logSpace g e) code.snd'.fst'
  have target : ComputableInLogSpace (fun _ : MonotoneCircuitValueInstance => g.bit true)
      encMonotoneCircuitValue e := .const _
  refine ((rows.pair code.snd'.snd').pair target).congr fun x => ?_
  exact congrArg (fun c => encProd (Circuit.encCode (ArithOp.encoding e)) e (c, g.bit true))
    (code_close (x.circuit.simulate (block g)) (g.bit ∘ x.input))

end Reduction

/-- For a fixed finite carrier with associative addition and both distributive laws, a
subsemiring with distinct local identities makes closed circuit value `P`-complete under
deterministic logspace many-one reductions. This generalizes
[Ganardi et al., Lemma 4.5][GanardiHuckeKoenigLohrey2016] on the topological encoding. -/
theorem logSpaceComplete [Finite R] [AddSemigroup R] [Mul R] [LeftDistribClass R]
    [RightDistribClass R] (e : R ↪ List Bool) (h : HasZeroOneSubsemiring R) :
    LogSpaceComplete @P (encFiniteSemiringCircuitValue e) (FiniteSemiringCircuitValue R) := by
  obtain ⟨g⟩ := booleanGates h
  exact ⟨mem_P e, MonotoneCircuitValue.logSpaceHard.trans
    ⟨translate g, translate_logSpace g e, translate_correct g⟩⟩

end FiniteSemiringCircuitValue

end Complexity

end Cslib
