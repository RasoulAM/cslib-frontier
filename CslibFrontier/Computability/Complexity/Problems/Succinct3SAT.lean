/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier
public import CslibFrontier.Computability.Complexity.Classes.MIP.SuccinctDecoder
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Foundations.Data.BitString.BinaryOrder
public import Mathlib.Computability.Language
import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.MuxTreeCode
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# A single-output truth-table language for succinct 3-SAT

Williams defines succinct 3-SAT by evaluating a single-output AND/OR/NOT circuit on all inputs
in lexicographic order and reading the output word as a 3-CNF. The serialization here is a
choice, not a layout specified by Williams. A circuit on `d + d` inputs, `d ≥ 5`, has one record
per `d`-bit clause address. The record's first `3 * (d + 1)` bits describe three literals; each
has a little-endian `d`-bit variable label followed by the value the variable must take (`true`
for a positive literal). The remaining bits of each record are ignored, even when nonzero.
The circuit code has unary input arity and at most the cube of that arity many gates.
Its single designated output must be a gate wire, not an input wire.

## Main definitions

* `TruthTable3SATCode` and `decTruthTable3SATWord`: the raw circuit description and its strict
  word decoder.
* `TruthTable3SAT.lexTruthTable` and `TruthTable3SAT.parseTable`: lexicographic evaluation and the
  padded explicit formula parser.
* `TruthTable3SAT.toDecoder`: the typed clause decoder obtained by specializing the field inputs.
* `truthTableSuccinct3SAT`: the binary language; malformed words and circuits are nonmembers.
* `TruthTable3SAT.toSuccinctDecoder` and `TruthTable3SAT.fromSuccinctDecoder`: total translations
  between truth-table words and the raw clause decoders used by `MIP.Succinct3SAT`.

## Main results

* `TruthTable3SATCode.isSome_parseCircuit_iff`: the syntax and format conditions for acceptance.
* `TruthTable3SAT.parseTable_lexTruthTable`: parsing a circuit's table agrees with expanding
  its typed clause decoder.
* `TruthTable3SAT.toDecoderCode_code`: a raw-code construction implements that specialization.
* `TruthTable3SAT.computableInPolyTime_toDecoderCode`: the specialization takes polynomial time.
* `TruthTable3SAT.mem_fromDecoderCode_iff`: compiling a typed clause decoder in the reverse
  direction preserves satisfiability.
* `TruthTable3SAT.computableInPolyTime_fromDecoderCode`: the compiler takes polynomial time.
* `mem_truthTableSuccinct3SAT_iff`: the corresponding characterization on raw words.
* `TruthTable3SAT.polyTimeReducible_toSuccinctDecoder` and
  `TruthTable3SAT.polyTimeReducible_fromSuccinctDecoder`: polynomial-time many-one reductions
  in both directions for the positive-label-width decoder language.

## References

* R. Williams, [*A Casual Tour Around a Circuit Complexity Bound*][Williams2011CasualTour],
  4 November 2011, §2, pp. 4–5. This module addresses representation, not the input bound in
  Theorem 2.2.
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Turing.MultiTapeTM

/-- A raw circuit description. Gate arguments and output wires are numbered in binary. -/
structure TruthTable3SATCode where
  /-- The total number of circuit inputs, encoded in unary. -/
  inputBits : ℕ
  /-- The gates in program order and the list of designated output wires. -/
  code : List (Op × List ℕ) × List ℕ

/-- The framed unary input count followed by the framed raw Boolean circuit code. -/
enc_structure encTruthTable3SATCode : TruthTable3SATCode where
  inputBits : encUnary, code : encCode

private theorem encTruthTable3SATCode_eq_arityCode (x : TruthTable3SATCode) :
    encTruthTable3SATCode x = encProd encUnary encCode (x.inputBits, x.code) := rfl

/-- Reject words outside the image of the raw circuit encoding, including noncanonical framing. -/
def decTruthTable3SATWord : PartialDecoder encTruthTable3SATCode :=
  PartialDecoder.ofDecoder (Boolean.decArityCode.map
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.inputBits, x.code)) (fun _ => rfl)
    (fun _ => encTruthTable3SATCode_eq_arityCode _))

namespace TruthTable3SATCode

/-- The width of each half of a circuit input. Odd input counts are rejected by `parseCircuit`. -/
@[expose] def width (x : TruthTable3SATCode) : ℕ := x.inputBits / 2

private theorem computableInPolyTime_width :
    ComputableInPolyTime width encTruthTable3SATCode encUnary := by
  unfold width
  polytime

private def isAndOrNot : Op → Bool
  | .const _ => false
  | .not | .and | .or => true

private def formatCheck (x : TruthTable3SATCode) : Bool :=
  decide (x.inputBits = x.width + x.width) &&
    decide (5 ≤ x.width) &&
    decide (x.code.1.length ≤ x.inputBits * x.inputBits * x.inputBits) &&
    x.code.1.all (fun gate => isAndOrNot gate.1) &&
    x.code.2.all (fun wire => decide (x.inputBits ≤ wire))

/-- Parse an AND/OR/NOT circuit with even arity, sufficient field width, a cubic gate bound, and
one gate wire as output. The circuit parser checks gate arities and all wire references. -/
def parseCircuit (x : TruthTable3SATCode) :
    Option (Circuit signature (x.width + x.width) 1) :=
  if x.formatCheck = true then Circuit.ofCode (x.width + x.width) 1 x.code else none

/-- A raw description parses exactly when it has the chosen format and well-scoped circuit code. -/
theorem isSome_parseCircuit_iff (x : TruthTable3SATCode) :
    x.parseCircuit.isSome ↔
      x.inputBits = x.width + x.width ∧ 5 ≤ x.width ∧
      x.code.1.length ≤ x.inputBits ^ 3 ∧
      (∀ gate ∈ x.code.1, gate.1 = .not ∨ gate.1 = .and ∨ gate.1 = .or) ∧
      Program.IsCodeFrom signature x.inputBits 0 x.code.1 ∧ x.code.2.length = 1 ∧
      (∀ w ∈ x.code.2, x.inputBits ≤ w) ∧
      (∀ w ∈ x.code.2, w < x.inputBits + x.code.1.length) := by
  have hb (op : Op) : isAndOrNot op = true ↔ op = .not ∨ op = .and ∨ op = .or := by
    cases op <;> simp [isAndOrNot]
  have hp : x.parseCircuit.isSome ↔ x.formatCheck = true ∧
      (Circuit.ofCode (σ := signature) (x.width + x.width) 1 x.code).isSome := by
    by_cases h : x.formatCheck = true <;> simp [parseCircuit, h]
  rw [hp, Circuit.isSome_ofCode_iff]
  by_cases h : x.inputBits = x.width + x.width
  · simp only [formatCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, hb, h,
      pow_succ, pow_zero, Nat.one_mul, true_and]
    tauto
  · simp [formatCheck, h]

private theorem formatCheck_of_parseCircuit_eq_some {x : TruthTable3SATCode}
    {C : Circuit signature (x.width + x.width) 1} (h : x.parseCircuit = some C) :
    x.formatCheck = true := by
  by_contra hf
  simp [parseCircuit, hf] at h

/-- Parsing preserves the gate list and output wires of the raw description. -/
theorem code_of_parseCircuit_eq_some {x : TruthTable3SATCode}
    {C : Circuit signature (x.width + x.width) 1} (h : x.parseCircuit = some C) :
    C.code = x.code := by
  rw [parseCircuit, ite_eq_left (formatCheck_of_parseCircuit_eq_some h)] at h
  exact Circuit.code_of_ofCode_eq_some h

/-- A parsed circuit has enough input bits to address every literal field. -/
theorem five_le_width_of_parseCircuit {x : TruthTable3SATCode}
    {C : Circuit signature (x.width + x.width) 1} (h : x.parseCircuit = some C) :
    5 ≤ x.width :=
  (x.isSome_parseCircuit_iff.mp (by simp only [h, Option.isSome_some])).2.1

open ComputableInPolyTime in
/-- Testing whether a raw description parses takes polynomial time in its serialized length. -/
theorem computableInPolyTime_parseCircuit_isSome :
    ComputableInPolyTime (fun x : TruthTable3SATCode => x.parseCircuit.isSome)
      encTruthTable3SATCode encBool := by
  have hw := computableInPolyTime_width
  have hn : ComputableInPolyTime (fun x : TruthTable3SATCode => x.width + x.width)
      encTruthTable3SATCode encUnary := unary_add' hw hw
  have hc : ComputableInPolyTime (fun x : TruthTable3SATCode => x.code)
      encTruthTable3SATCode encCode := by polytime
  have hb : ComputableInPolyTime isAndOrNot encOp encBool := of_finite _
  have hf : ComputableInPolyTime formatCheck encTruthTable3SATCode encBool := by
    polytime [formatCheck]
  have hvalid := Cslib.Circuits.computableInPolyTime_isSome_ofCode (σ := signature) (eOp := encOp)
    (of_finite signature.Arity) hn (const (encOut := encUnary) 1) hc
  exact (hf.bool_and' hvalid).of_enc_eq fun x => by
    cases h : x.formatCheck <;> simp [parseCircuit, h]

end TruthTable3SATCode

namespace TruthTable3SAT

open SuccinctVerifier (addressWire signWire)

private theorem fieldCount_le {d : ℕ} (hd : 5 ≤ d) : 3 * (d + 1) ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private def blockInput {d : ℕ} (c f : Fin (2 ^ d)) : BitString (d + d) :=
  Fin.append (BitString.highBits d c.val) (BitString.highBits d f.val)

/-- The output bits in lexicographic input order. The most significant `d` bits vary by record;
the least significant `d` bits vary within each record. -/
def lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1) : List Bool :=
  List.ofFn fun index : Fin (2 ^ d * 2 ^ d) =>
    let p := finProdFinEquiv.symm index
    C.eval interpretation (blockInput p.1 p.2) 0

/-- Every row of the lexicographic truth table is present. -/
@[simp] theorem length_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1) :
    (lexTruthTable C).length = 2 ^ d * 2 ^ d := List.length_ofFn

/-- At the flattened index `c * 2^d + f`, evaluate on the two big-endian addresses. -/
theorem getElem_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1)
    (c f : Fin (2 ^ d)) :
    (lexTruthTable C)[(finProdFinEquiv (c, f)).val]'(by
      rw [length_lexTruthTable]
      exact (finProdFinEquiv (c, f)).isLt) =
    C.eval interpretation (Fin.append (BitString.highBits d c.val)
      (BitString.highBits d f.val)) 0 := by
  simp only [lexTruthTable, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, blockInput]

private def readField {d : ℕ} (table : List Bool) (hlen : table.length = 2 ^ d * 2 ^ d)
    (hfit : 3 * (d + 1) ≤ 2 ^ d) (c : BitString d) (f : Fin (3 * (d + 1))) : Bool :=
  let k := finProdFinEquiv (BitString.equivFin d c, Fin.castLE hfit f)
  table[k.val]'(by rw [hlen]; exact k.isLt)

/-- Parse `2^d` records of `2^d` bits each. Unused field positions do not affect parsing, and
every retained bit pattern is a legal variable label or sign. -/
def parseTable (d : ℕ) (table : List Bool) : Option (CNF (BitString d)) :=
  if h : 5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d then
    some ((BitString.enum d).map fun c => List.ofFn fun j : Fin 3 =>
      let field := readField table h.2 (fieldCount_le h.1) c
      (fun i => field (addressWire d j i), field (signWire d j)))
  else none

/-- Short widths and words of the wrong length are the only explicit table syntax errors. -/
theorem parseTable_eq_none_iff (d : ℕ) (table : List Bool) :
    parseTable d table = none ↔ ¬ (5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d) := by
  by_cases h : 5 ≤ d ∧ table.length = 2 ^ d * 2 ^ d <;> simp [parseTable, h]

private def fieldInputs {d : ℕ} (f : Fin (3 * (d + 1))) :
    Fin (d + d) → Fin d ⊕ Bool :=
  Fin.append (fun i => .inl i.rev) (fun i => .inr (f.val.testBit i.rev))

private theorem toNat_outputs_fieldInputs {d : ℕ} (f : Fin (3 * (d + 1))) (i : Fin (d + d)) :
    ((substituteCircuit (fieldInputs f)).outputs i).toNat =
      if i.val < d then d - (i.val + 1)
      else d + if f.val.testBit (d - (i.val - d + 1)) then 1 else 0 := by
  rw [toNat_outputs_substituteCircuit]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [fieldInputs, Fin.append_left, Fin.val_castAdd, Fin.val_rev, j.isLt]
  · simp [fieldInputs, -Fin.natAdd_eq_addNat, Fin.val_rev,
      Nat.not_lt.mpr (Nat.le_add_right d j.val)]

open ComputableInPolyTime in
private theorem computableInPolyTime_fieldInputs_code {α : Type} {enc : α ↪ List Bool}
    {d : α → ℕ} {f : (x : α) → Fin (3 * (d x + 1))}
    (hd : ComputableInPolyTime d enc encUnary)
    (hf : ComputableInPolyTime (fun x => (f x).val) enc encNat) :
    ComputableInPolyTime (fun x => (substituteCircuit (fieldInputs (f x))).code) enc encCode := by
  refine computableInPolyTime_substituteCircuit (unary_add' hd hd) ?_
  simp only [toNat_outputs_fieldInputs]
  let e := Circuit.encWithFinUnary enc (fun x => d x + d x)
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := e))
  have hi := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := e))
  have hdb := unary_to_binary.comp (hd.comp hp)
  have ht := binary_testBit_binary (hf.comp hp)
    (binary_sub' hdb (binary_add' (binary_sub' hi hdb) (const 1)))
  exact ite_decide (binary_lt' hi hdb) (binary_sub' hdb (binary_add' hi (const 1)))
    (binary_add' hdb (ht.ite' (const 1) (const 0)))

/-- View a single-output circuit as a clause decoder: keep the clause address live and specialize
the field address separately for each decoder output. The live clause input is little-endian. -/
def toDecoder {d : ℕ} (C : Circuit signature (d + d) 1) :
    Circuit signature d (3 * (d + 1)) :=
  Circuit.pi fun f => C.comp (substituteCircuit (fieldInputs f))

/-- A specialized output looks up the corresponding field of the addressed clause whenever
that field index fits in the allotted bits. -/
theorem eval_toDecoder {d : ℕ} (C : Circuit signature (d + d) 1)
    (c : BitString d) (f : Fin (3 * (d + 1))) (hf : f.val < 2 ^ d) :
    (toDecoder C).eval interpretation c f =
      C.eval interpretation (Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val)) 0 := by
  have harg : substitute (fieldInputs f) c =
      Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [fieldInputs, substitute]
    · simp [fieldInputs, substitute, -Fin.natAdd_eq_addNat,
        BitString.highBits_apply_testBit hf]
  simp only [toDecoder, Circuit.eval_pi, Circuit.eval_comp, eval_substituteCircuit, harg]

/-- Specialize and bundle the `3 * (d + 1)` scalar codes without expanding the truth table.
The result uses the multi-output decoder's literal order and may contain constant gates. -/
def toDecoderCode (d : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  Boolean.appendCodes d (List.ofFn fun f : Fin (3 * (d + 1)) =>
    Boolean.compCode d code (substituteCircuit (fieldInputs f)).code)

/-- Specializing a raw code agrees with the typed clause decoder on codes of circuits. -/
theorem toDecoderCode_code {d : ℕ} (C : Circuit signature (d + d) 1) :
    toDecoderCode d C.code = (toDecoder C).code := by
  simp only [toDecoderCode, Boolean.compCode_code, Boolean.appendCodes_code, toDecoder]

open ComputableInPolyTime in
/-- Generate all the specialized field codes in polynomial time from a unary width and a raw
circuit description. This is a total code transformation, even before syntax checking. -/
theorem computableInPolyTime_toDecoderCode :
    ComputableInPolyTime (fun x : TruthTable3SATCode => toDecoderCode x.width x.code)
      encTruthTable3SATCode encCode := by
  have hd := TruthTable3SATCode.computableInPolyTime_width
  have hc : ComputableInPolyTime TruthTable3SATCode.code encTruthTable3SATCode encCode := by
    polytime
  let k (x : TruthTable3SATCode) := 3 * (x.width + 1)
  let e := Circuit.encWithFinUnary encTruthTable3SATCode k
  have hk : ComputableInPolyTime k encTruthTable3SATCode encUnary :=
    unary_mul' (const 3) (unary_add' hd (const 1))
  have hp := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := e))
  have hf := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := e))
  have hd' := hd.comp hp
  unfold toDecoderCode
  refine Boolean.computableInPolyTime_appendCodes (unary_to_binary.comp hd) ?_
  apply Circuit.computableInPolyTime_ofFn_unary hk
  exact Boolean.computableInPolyTime_compCode (unary_to_binary.comp hd') (hc.comp hp)
    (computableInPolyTime_fieldInputs_code hd' hf)

private theorem readField_lexTruthTable {d : ℕ} (C : Circuit signature (d + d) 1)
    (hfit : 3 * (d + 1) ≤ 2 ^ d) (c : BitString d) (f : Fin (3 * (d + 1))) :
    readField (lexTruthTable C) (length_lexTruthTable C) hfit c f =
      (toDecoder C).eval interpretation c f := by
  simp only [readField, getElem_lexTruthTable, eval_toDecoder C c f (f.isLt.trans_le hfit),
    BitString.highBits_equivFin, Fin.val_castLE]

/-- Parsing the full table and expanding the typed decoder produce the same CNF, including
the order of clauses, labels and signs. -/
theorem parseTable_lexTruthTable {d : ℕ} (hd : 5 ≤ d) (C : Circuit signature (d + d) 1) :
    parseTable d (lexTruthTable C) = some (SuccinctVerifier.toCNF (toDecoder C)) := by
  rw [parseTable, dite_eq_left ⟨hd, length_lexTruthTable C⟩]
  simp only [readField_lexTruthTable, SuccinctVerifier.toCNF]
  rfl

private def fieldWire (d r : ℕ) : ℕ := 2 * d - (r + 1)

private theorem getD_blockInput_field {d i : ℕ} (c f : Fin (2 ^ d)) (hi : i < d) :
    (List.ofFn fun j => blockInput c f (Fin.cast (two_mul d) j)).getD (fieldWire d i) false =
      f.val.testBit i := by
  have hl : ¬fieldWire d i < d := by unfold fieldWire; omega
  have hr : fieldWire d i - d < d := by unfold fieldWire; omega
  rw [← List.ofFn_congr (two_mul d).symm (blockInput c f), blockInput, List.ofFn_fin_append,
    List.getD_ofFn_append, dite_eq_right hl, dite_eq_left hr,
    BitString.highBits_apply_testBit f.isLt]
  apply congrArg (f.val.testBit)
  simp only [Fin.val_rev, fieldWire]
  omega

private theorem decoderInput_blockInput {d q : ℕ} (hq : q ≤ d)
    (c : BitString d) (f : Fin (2 ^ d)) :
    ((List.range q).map fun i =>
      (List.ofFn fun j => blockInput (BitString.equivFin d c) f (Fin.cast (two_mul d) j)).getD
        (d - (i + 1)) false) = List.ofFn (BitString.zeroExtend c : BitString q) := by
  rw [← List.ofFn_congr (two_mul d).symm (blockInput (BitString.equivFin d c) f),
    blockInput, List.ofFn_fin_append]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hiq : i < q := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_ofFn_append,
    dite_eq_left (show d - (i + 1) < d by omega), BitString.highBits_equivFin,
    Function.comp_apply, BitString.zeroExtend, dite_eq_left (hiq.trans_le hq)]
  exact congrArg c (Fin.ext (by simp only [Fin.val_rev]; omega))

private def replaceDecoderConstant (d : ℕ) : Op × List ℕ → Op × List ℕ
  | (.const b, _) => (if b then .or else .and, [fieldWire d 0, 2 * d])
  | g => g

private theorem eval_replaceDecoderConstant {d : ℕ} {values : List Bool} (g : Op × List ℕ)
    (hneg : values.getD (2 * d) false = !(values.getD (fieldWire d 0) false)) :
    interpretation (replaceDecoderConstant d g).1
        (fun i => (replaceDecoderConstant d g).2[i.val]?.elim false (values.getD · false)) =
      interpretation g.1 (fun i => g.2[i.val]?.elim false (values.getD · false)) := by
  obtain ⟨op, args⟩ := g
  cases op with
  | const b =>
    simp only [List.getD_eq_getElem?_getD] at hneg
    cases b <;> cases hs : values[fieldWire d 0]?.getD false <;>
      simp [replaceDecoderConstant, interpretation, hneg, hs]
  | not | and | or => rfl

private theorem evalCode_replaceDecoderConstants {d : ℕ} (x : List Bool)
    (hx : 2 * d < x.length) (hneg : x.getD (2 * d) false = !(x.getD (fieldWire d 0) false))
    (gates : List (Op × List ℕ)) :
    evalCode interpretation false x (gates.map (replaceDecoderConstant d)) =
      evalCode interpretation false x gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, evalCode_append_singleton, evalCode_append_singleton,
      ih, eval_replaceDecoderConstant]
    have hs : fieldWire d 0 < x.length := by unfold fieldWire; omega
    rwa [getD_evalCode_of_lt _ _ _ _ hx, getD_evalCode_of_lt _ _ _ _ hs]

private def selectorNegations (d k : ℕ) : List (Op × List ℕ) :=
  (List.range k).map fun i => (.not, [fieldWire d i])

private theorem length_selectorNegations (d k : ℕ) :
    (selectorNegations d k).length = k := by simp [selectorNegations]

private theorem isCodeFrom_selectorNegations {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Program.IsCodeFrom signature (2 * d) 0 (selectorNegations d k) := by
  apply Program.isCodeFrom_of_getElem
  intro i hi
  simp only [selectorNegations, List.getElem_map, List.getElem_range]
  refine ⟨rfl, ?_⟩
  simp only [List.mem_singleton]
  rintro _ rfl
  unfold fieldWire
  omega

private def selectorPrelude (d k : ℕ) : List (Op × List ℕ) :=
  selectorNegations d k ++ [(.and, [fieldWire d 0, 2 * d])]

private theorem length_selectorPrelude (d k : ℕ) :
    (selectorPrelude d k).length = k + 1 := by
  simp [selectorPrelude, length_selectorNegations]

private def decoderPrefixCode (d k q : ℕ) : List (Op × List ℕ) × List ℕ :=
  (selectorPrelude d k, (List.range q).map fun i => d - (i + 1))

private theorem compCodeWire_decoderPrefix (d k q w : ℕ) :
    Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q) w =
      if w < q then d - (w + 1) else 2 * d + k + 1 + (w - q) := by
  rw [← Circuit.compCodeWire_range_map (Op := Op) (2 * d + k + 1) q (fun i => d - (i + 1)) w]
  simp only [Circuit.compCodeWire, decoderPrefixCode, List.length_nil, Nat.add_zero,
    length_selectorPrelude, Nat.add_assoc]

/-- Every selector negation reads its original field wire, even after appending further gates. -/
private theorem getD_evalCode_selectorPrelude {d k i : ℕ} (x : List Bool)
    (tail : List (Op × List ℕ))
    (hx : x.length = 2 * d) (hd : 0 < d) (hi : i < k) :
    (evalCode interpretation false x (selectorPrelude d k ++ tail)).getD (2 * d + i) false =
      !(x.getD (fieldWire d i) false) := by
  have hg : (selectorNegations d k)[i]? = some (.not, [fieldWire d i]) := by
    simp only [selectorNegations, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  have hs : fieldWire d i < x.length := by simp only [fieldWire, hx]; omega
  have hn := isCodeFrom_selectorNegations hd k
  rw [← hx] at hn
  have hkeep : 2 * d + i < (evalCode interpretation false x (selectorNegations d k)).length := by
    simp only [length_evalCode, hx, length_selectorNegations]
    omega
  rw [selectorPrelude, List.append_assoc, evalCode_append, getD_evalCode_of_lt _ _ _ _ hkeep,
    ← hx, getD_evalCode interpretation false x hn hg]
  have he := getD_evalCode_of_lt interpretation false x (selectorNegations d k) hs
  simp only [List.getD_eq_getElem?_getD] at he
  simp [interpretation, he]

private theorem isCodeFrom_selectorPrelude {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    Program.IsCodeFrom signature (2 * d) 0 (selectorPrelude d k) := by
  rw [selectorPrelude, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_selectorNegations hd k, ⟨⟨rfl, ?_⟩, trivial⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.zero_add, length_selectorNegations]
  rintro _ (rfl | rfl)
  · unfold fieldWire
    omega
  · omega

private theorem getD_evalCode_selectorPrelude_zero {d k : ℕ} (x : List Bool)
    (hx : x.length = 2 * d) (hd : 0 < d) (hk : 0 < k) :
    (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d + k) false = false := by
  have hg : (selectorPrelude d k)[k]? = some (.and, [fieldWire d 0, 2 * d]) := by
    rw [selectorPrelude, List.getElem?_append_right (by simp [length_selectorNegations])]
    simp [length_selectorNegations]
  have hv := isCodeFrom_selectorPrelude hd hk
  rw [← hx] at hv
  have hs : fieldWire d 0 < x.length := by simp only [fieldWire, hx]; omega
  have hf := getD_evalCode_of_lt interpretation false x (selectorPrelude d k) hs
  have hn : (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d) false =
      !(x.getD (fieldWire d 0) false) := by
    simpa only [Nat.add_zero, List.append_nil] using getD_evalCode_selectorPrelude x [] hx hd hk
  have he := getD_evalCode interpretation false x hv hg
  simp only [List.getD_eq_getElem?_getD] at hf hn
  simpa [hx, interpretation, hf, hn] using he

private def decoderPayloadWire (d k q labelBits : ℕ) (outputs : List ℕ) (f : ℕ) : ℕ :=
  let j := f / (d + 1)
  let i := f % (d + 1)
  if j < 3 ∧ (i < labelBits ∨ i = d) then
    Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q)
      (outputs.getD (j * (labelBits + 1) + if i = d then labelBits else i) 0)
  else 2 * d + k

private def decoderFeedCode (d k q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    List (Op × List ℕ) × List ℕ :=
  let indices := List.range k
  let wire := Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q)
  (selectorPrelude d k ++ code.1.map (fun g => replaceDecoderConstant d (g.1, g.2.map wire)),
    (List.range (2 ^ k)).map (decoderPayloadWire d k q r code.2) ++
      indices.map (fieldWire d) ++ indices.map (2 * d + ·))

private theorem getD_decoderFeedCode_payload {d k q r f : ℕ} (hf : f < 2 ^ k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD f 0 = decoderPayloadWire d k q r code.2 f := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append _ _ _ _ (by simpa using hf)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hf]

private theorem getD_decoderFeedCode_bit {d k q r i : ℕ} (hi : i < k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD (2 ^ k + i) 0 = fieldWire d i := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [List.getD_append _ _ _ _ (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private theorem getD_decoderFeedCode_neg {d k q r i : ℕ} (hi : i < k)
    (code : List (Op × List ℕ) × List ℕ) :
    (decoderFeedCode d k q r code).2.getD (2 ^ k + k + i) 0 = 2 * d + i := by
  simp only [decoderFeedCode, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by
    simp only [List.length_map, List.length_range]; omega)]
  simp only [List.length_map, List.length_range, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

private theorem decoderFieldIndex_lt {d r f : ℕ} (hj : f / (d + 1) < 3)
    (hi : f % (d + 1) < r ∨ f % (d + 1) = d) :
    f / (d + 1) * (r + 1) + (if f % (d + 1) = d then r else f % (d + 1)) <
      3 * (r + 1) := by
  let j := f / (d + 1)
  let a := if f % (d + 1) = d then r else f % (d + 1)
  have ha : a ≤ r := by dsimp only [a]; split_ifs <;> omega
  change j * (r + 1) + a < _
  calc
    j * (r + 1) + a < (j + 1) * (r + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ 3 * (r + 1) := Nat.mul_le_mul_right _ (by omega)

private theorem compCodeWire_decoderPrefix_lt {d k q g w : ℕ} (hw : w < q + g) :
    Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q) w < 2 * d + k + 1 + g := by
  rw [compCodeWire_decoderPrefix]
  split_ifs <;> omega

private theorem isCodeFrom_decoderFeedCode {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ) (hg : Program.IsCodeFrom signature q 0 code.1) :
    Program.IsCodeFrom signature (2 * d) 0 (decoderFeedCode d k q r code).1 := by
  rw [decoderFeedCode, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_selectorPrelude hd hk, Program.isCodeFrom_of_getElem ?_⟩
  intro i hi
  have hi' : i < code.1.length := by simpa only [List.length_map] using hi
  obtain ⟨ha, hb⟩ := hg.getElem i hi'
  simp only [List.getElem_map, Nat.zero_add, Nat.add_zero, length_selectorPrelude] at ha hb ⊢
  let wire := Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q)
  have hmap : ∀ w ∈ code.1[i].2.map wire, w < 2 * d + (k + 1) + i := by
    intro w hw
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hw
    simpa only [Nat.add_assoc, wire] using
      compCodeWire_decoderPrefix_lt (d := d) (k := k) (hb a ha')
  generalize code.1[i] = gate at ha hmap ⊢
  obtain ⟨op, args⟩ := gate
  cases op with
  | const b =>
    have hs : fieldWire d 0 < 2 * d := by unfold fieldWire; omega
    cases b <;> refine ⟨rfl, ?_⟩ <;>
      simp only [replaceDecoderConstant, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro w (rfl | rfl) <;> omega
  | not | and | or =>
    exact ⟨by simpa only [replaceDecoderConstant, List.length_map] using ha, hmap⟩

private theorem isSome_decoderFeedCode {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    (Circuit.ofCode (σ := signature) (2 * d) (2 ^ k + k + k)
      (decoderFeedCode d k q r code)).isSome := by
  obtain ⟨hg, hcount, hbounds⟩ := Circuit.isSome_ofCode_iff.mp hcode
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_decoderFeedCode hd hk code hg, ?_, ?_⟩
  · simp [decoderFeedCode, Nat.add_assoc]
  have hlen : (decoderFeedCode d k q r code).1.length = k + 1 + code.1.length := by
    simp [decoderFeedCode, length_selectorPrelude]
  rw [hlen]
  intro w hw
  simp only [decoderFeedCode, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with hw | hw
  · rcases hw with hw | hw
    · obtain ⟨f, _, rfl⟩ := hw
      let j := f / (d + 1)
      let i := f % (d + 1)
      let a := if i = d then r else i
      change (if j < 3 ∧ (i < r ∨ i = d)
          then Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q)
            (code.2.getD (j * (r + 1) + a) 0)
          else 2 * d + k) < _
      split_ifs with h
      · have hidx : j * (r + 1) + a < code.2.length :=
          hcount.symm ▸ decoderFieldIndex_lt h.1 h.2
        have hmem : code.2.getD (j * (r + 1) + a) 0 ∈ code.2 := by
          rw [List.getD_eq_getElem _ _ hidx]
          exact List.getElem_mem _
        simpa only [Nat.add_assoc] using
          compCodeWire_decoderPrefix_lt (d := d) (k := k) (hbounds _ hmem)
      · omega
    · obtain ⟨i, _, rfl⟩ := hw
      unfold fieldWire
      omega
  · obtain ⟨i, hi, rfl⟩ := hw
    omega

private theorem evalCode_decoderFeedCode {d k q r : ℕ} (x : List Bool)
    (hx : x.length = 2 * d) (hd : 0 < d) (hk : 0 < k)
    (code : List (Op × List ℕ) × List ℕ) :
    evalCode interpretation false x (decoderFeedCode d k q r code).1 =
      evalCode interpretation false x
        (Boolean.compCode (2 * d) code (decoderPrefixCode d k q)).1 := by
  let pre := evalCode interpretation false x (selectorPrelude d k)
  let wire := Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q)
  have hlen : 2 * d < pre.length := by simp [pre, hx, length_selectorPrelude]
  have hs : fieldWire d 0 < x.length := by simp only [fieldWire, hx]; omega
  have hneg : pre.getD (2 * d) false = !(pre.getD (fieldWire d 0) false) := by
    change (evalCode interpretation false x (selectorPrelude d k)).getD (2 * d) false = _
    rw [show pre.getD (fieldWire d 0) false = x.getD (fieldWire d 0) false from
      getD_evalCode_of_lt _ _ _ _ hs]
    simpa only [List.append_nil, Nat.add_zero] using getD_evalCode_selectorPrelude x [] hx hd hk
  simp only [decoderFeedCode, Boolean.compCode, Circuit.compCode, decoderPrefixCode]
  rw [evalCode_append, evalCode_append]
  simpa only [List.map_map, Function.comp_def, pre, wire, decoderPrefixCode] using
    evalCode_replaceDecoderConstants pre hlen hneg (code.1.map fun g => (g.1, g.2.map wire))

private theorem isSome_decoderPrefixCode {d k q : ℕ} (hd : 0 < d) (hk : 0 < k) :
    (Circuit.ofCode (σ := signature) (2 * d) q (decoderPrefixCode d k q)).isSome := by
  refine Circuit.isSome_ofCode_iff.mpr
    ⟨isCodeFrom_selectorPrelude hd hk, by simp [decoderPrefixCode], ?_⟩
  rintro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  omega

private theorem eval_decoderPrefixCode {d k q : ℕ} (hd : 0 < d)
    (P : Circuit signature (2 * d) q) (hP : P.code = decoderPrefixCode d k q)
    (x : BitString (2 * d)) :
    List.ofFn (P.eval interpretation x) =
      (List.range q).map fun i => (List.ofFn x).getD (d - (i + 1)) false := by
  rw [← P.evalOutputs_code interpretation false x, hP]
  simp only [evalOutputs, decoderPrefixCode, List.map_map]
  exact List.map_congr_left fun i _ =>
    getD_evalCode_of_lt _ _ _ _ (by simp only [List.length_ofFn]; omega)

private theorem getD_eval_eq_getD_code {n m : ℕ} (C : Circuit signature n m) (x : BitString n)
    {i : ℕ} (hi : i < m) :
    (List.ofFn (C.eval interpretation x)).getD i false =
      (evalCode interpretation false (List.ofFn x) C.code.1).getD (C.code.2.getD i 0) false := by
  rw [← C.evalOutputs_code interpretation false x]
  exact List.getD_map_of_lt _ _ 0 false (by simpa [Circuit.code] using hi)

private theorem eval_eq_getD_code {n m : ℕ} (C : Circuit signature n m) (x : BitString n)
    (f : Fin m) :
    C.eval interpretation x f =
      (evalCode interpretation false (List.ofFn x) C.code.1).getD
        (C.code.2.getD f.val 0) false :=
  (List.getD_ofFn _ f false).symm.trans (getD_eval_eq_getD_code C x f.isLt)

private theorem getD_evalCode_decoderFeedCode {d k q r i : ℕ}
    (hd : 0 < d) (hk : 0 < k) (D : Circuit signature q (3 * (r + 1)))
    (x : BitString (2 * d)) (hi : i < 3 * (r + 1)) :
    (evalCode interpretation false (List.ofFn x) (decoderFeedCode d k q r D.code).1).getD
        (Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q) (D.code.2.getD i 0)) false =
      (evalCode interpretation false ((List.range q).map fun j =>
        (List.ofFn x).getD (d - (j + 1)) false) D.code.1).getD (D.code.2.getD i 0) false := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp (isSome_decoderPrefixCode (q := q) hd hk)
  have hc := Circuit.code_of_ofCode_eq_some hP
  have hout : (Boolean.compCode (2 * d) D.code (decoderPrefixCode d k q)).2.getD i 0 =
      Circuit.compCodeWire (2 * d) (decoderPrefixCode d k q) (D.code.2.getD i 0) :=
    List.getD_map_of_lt _ _ 0 0 (by simpa only [Circuit.code, List.length_ofFn] using hi)
  rw [evalCode_decoderFeedCode _ List.length_ofFn hd hk, ← hout, ← hc, Boolean.compCode_code,
    ← getD_eval_eq_getD_code _ _ hi, Circuit.eval_comp, getD_eval_eq_getD_code _ _ hi,
    eval_decoderPrefixCode hd P hc x]

/-- On every used field, the composed circuit returns the source bit or a zero-extension bit.
The rest of the record is not constrained by this statement. -/
private theorem eval_comp_decoderField {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    (D : Circuit signature q (3 * (r + 1)))
    (mux : Circuit signature (2 ^ k + k + k) 1) (hmux : mux.code = muxTreeCode k)
    (feed : Circuit signature (2 * d) (2 ^ k + k + k))
    (hfeed : feed.code = decoderFeedCode d k q r D.code)
    (x : BitString (2 * d)) (f : Fin (2 ^ k))
    (hused : f.val < 3 * (d + 1))
    (hfield : ∀ i < k, (List.ofFn x).getD (fieldWire d i) false = f.val.testBit i) :
    (mux.comp feed).eval interpretation x 0 =
      if f.val % (d + 1) < r ∨ f.val % (d + 1) = d then
        (evalCode interpretation false ((List.range q).map fun i =>
          (List.ofFn x).getD (d - (i + 1)) false) D.code.1).getD
            (D.code.2.getD (f.val / (d + 1) * (r + 1) +
              if f.val % (d + 1) = d then r else f.val % (d + 1)) 0) false
      else false := by
  have hbit (i : ℕ) (hi : i < k) :
      (List.ofFn (feed.eval interpretation x)).getD (2 ^ k + i) false = f.val.testBit i := by
    rw [getD_eval_eq_getD_code feed x (i := 2 ^ k + i) (by omega), hfeed,
      getD_decoderFeedCode_bit hi,
      getD_evalCode_of_lt _ _ _ _ (by simp only [List.length_ofFn, fieldWire]; omega)]
    exact hfield i hi
  have hneg (i : ℕ) (hi : i < k) :
      (List.ofFn (feed.eval interpretation x)).getD (2 ^ k + k + i) false =
        !(f.val.testBit i) := by
    rw [getD_eval_eq_getD_code feed x (i := 2 ^ k + k + i) (by omega), hfeed,
      getD_decoderFeedCode_neg hi, decoderFeedCode,
      getD_evalCode_selectorPrelude _ _ List.length_ofFn hd hi, hfield i hi]
  rw [Circuit.eval_comp, eval_muxTreeCode mux hmux _ f.isLt hbit hneg,
    getD_eval_eq_getD_code feed x (i := f.val) (by have := f.isLt; omega), hfeed,
    getD_decoderFeedCode_payload f.isLt]
  have hj : f.val / (d + 1) < 3 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  by_cases h : f.val % (d + 1) < r ∨ f.val % (d + 1) = d
  · simpa only [decoderPayloadWire, ite_eq_left h,
      ite_eq_left (And.intro hj h)] using
      getD_evalCode_decoderFeedCode hd hk D x (decoderFieldIndex_lt hj h)
  · have hkeep : 2 * d + k <
        (evalCode interpretation false (List.ofFn x) (selectorPrelude d k)).length := by
      simp only [length_evalCode, List.length_ofFn, length_selectorPrelude]
      omega
    simp only [decoderFeedCode, decoderPayloadWire, h, and_false, ite_false]
    rw [evalCode_append, getD_evalCode_of_lt _ _ _ _ hkeep]
    exact getD_evalCode_selectorPrelude_zero (List.ofFn x) List.length_ofFn hd hk

/-- Compile a raw clause decoder to a single-output circuit. Each address half has width
`5 + clauseBits + labelBits + code.1.length`. The low clause bits select the source clause;
the field address selects a zero-extended label bit or a sign. -/
def fromDecoderCode (clauseBits labelBits : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : TruthTable3SATCode :=
  let d := 5 + clauseBits + labelBits + code.1.length
  let n := 2 * d
  let k := Nat.clog 2 (3 * (d + 1))
  ⟨n, Boolean.compCode n (muxTreeCode k) (decoderFeedCode d k clauseBits labelBits code)⟩

private theorem width_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).width = 5 + q + r + code.1.length := by
  change 2 * (5 + q + r + code.1.length) / 2 = _
  omega

private theorem length_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    let d := 5 + q + r + code.1.length
    let k := Nat.clog 2 (3 * (d + 1))
    (fromDecoderCode q r code).code.1.length = k + 1 + code.1.length + 3 * (2 ^ k - 1) := by
  intro d k
  change (Boolean.compCode (2 * d) (muxTreeCode k) (decoderFeedCode d k q r code)).1.length = _
  simp [length_muxTreeCode, decoderFeedCode, length_selectorPrelude]

private theorem length_fromDecoderCode_le (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.1.length ≤ 20 * (5 + q + r + code.1.length) + 16 := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hg : code.1.length ≤ d := by dsimp [d]; omega
  have hk : k ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (fieldCount_le hd)
  have hp : 2 ^ k ≤ 2 * (3 * (d + 1)) :=
    Nat.pow_clog_le_mul (by decide : 1 < 2) (by omega)
  have hlen : (fromDecoderCode q r code).code.1.length =
      k + 1 + code.1.length + 3 * (2 ^ k - 1) := length_fromDecoderCode q r code
  change (fromDecoderCode q r code).code.1.length ≤ 20 * d + 16
  omega

private theorem basis_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.1.all
      (fun gate => TruthTable3SATCode.isAndOrNot gate.1) = true := by
  rw [List.all_eq_true]
  intro g hg
  simp only [fromDecoderCode, Boolean.compCode, Circuit.compCode, List.mem_append] at hg
  rcases hg with h | h
  · simp only [decoderFeedCode, selectorPrelude, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      rfl
    · obtain rfl := List.mem_singleton.mp h
      rfl
    · obtain ⟨⟨op, args⟩, _, rfl⟩ := List.mem_map.mp h
      cases op with
      | const b => cases b <;> rfl
      | not | and | or => rfl
  · obtain ⟨gate, hgate, rfl⟩ := List.mem_map.mp h
    rcases muxTreeCode_gate hgate with hg | hg <;>
      simp [TruthTable3SATCode.isAndOrNot, hg]

private theorem gateOutput_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).code.2.all
      (fun w => decide ((fromDecoderCode q r code).inputBits ≤ w)) = true := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  let feed := decoderFeedCode d k q r code
  have hp : 3 * (d + 1) ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hfeed : feed.2.length = 2 ^ k + k + k := by simp [feed, decoderFeedCode, Nat.add_assoc]
  have hk : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  obtain ⟨w, hw, hout⟩ := muxTreeCode_gateOutput hk
  rw [← hfeed] at hout
  change (Boolean.compCode (2 * d) (muxTreeCode k) feed).2.all
    (fun w => decide (2 * d ≤ w)) = true
  simp only [Boolean.compCode, Circuit.compCode, hw, List.map_singleton, List.all_cons,
    List.all_nil, Bool.and_true, decide_eq_true_eq, Circuit.compCodeWire,
    ite_eq_right (Nat.not_lt_of_ge hout)]
  omega

private theorem formatCheck_fromDecoderCode (q r : ℕ) (code : List (Op × List ℕ) × List ℕ) :
    (fromDecoderCode q r code).formatCheck = true := by
  let d := 5 + q + r + code.1.length
  let z := fromDecoderCode q r code
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hn : z.inputBits = 2 * d := rfl
  have hw : z.width = d := width_fromDecoderCode q r code
  have harity : z.inputBits = z.width + z.width := by rw [hn, hw, two_mul]
  have hwidth : 5 ≤ z.width := hw.symm ▸ hd
  have hprod : 12 ≤ (2 * d) * (2 * d) :=
    Nat.mul_le_mul (by omega : 4 ≤ 2 * d) (by omega : 3 ≤ 2 * d)
  have hsize : z.code.1.length ≤ z.inputBits * z.inputBits * z.inputBits := by
    rw [hn, Nat.mul_assoc]
    calc
      z.code.1.length ≤ 20 * d + 16 := length_fromDecoderCode_le q r code
      _ ≤ (2 * d) * 12 := by omega
      _ ≤ (2 * d) * ((2 * d) * (2 * d)) := Nat.mul_le_mul_left _ hprod
  have hbasis : z.code.1.all (fun gate => TruthTable3SATCode.isAndOrNot gate.1) = true :=
    basis_fromDecoderCode q r code
  have hout : z.code.2.all (fun w => decide (z.inputBits ≤ w)) = true :=
    gateOutput_fromDecoderCode q r code
  change z.formatCheck = true
  simp only [TruthTable3SATCode.formatCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨harity, hwidth⟩, hsize⟩, hbasis⟩, hout⟩

private theorem exists_decoderCompilerCircuits {d k q r : ℕ} (hd : 0 < d) (hk : 0 < k)
    {code : List (Op × List ℕ) × List ℕ}
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    ∃ (mux : Circuit signature (2 ^ k + k + k) 1)
      (feed : Circuit signature (2 * d) (2 ^ k + k + k)),
      mux.code = muxTreeCode k ∧ feed.code = decoderFeedCode d k q r code := by
  obtain ⟨mux, hmux⟩ := Option.isSome_iff_exists.mp (isSome_muxTreeCode k)
  obtain ⟨feed, hfeed⟩ := Option.isSome_iff_exists.mp (isSome_decoderFeedCode hd hk code hcode)
  exact ⟨mux, feed, Circuit.code_of_ofCode_eq_some hmux, Circuit.code_of_ofCode_eq_some hfeed⟩

/-- The forward code satisfies the circuit syntax checks whenever the original decoder does.
The chosen truth-table format adds a separate width, size, and basis check. -/
private theorem isSome_ofCode_fromDecoderCode {q r : ℕ} (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    let z := fromDecoderCode q r code
    (Circuit.ofCode (σ := signature) (z.width + z.width) 1 z.code).isSome := by
  let d := 5 + q + r + code.1.length
  let k := Nat.clog 2 (3 * (d + 1))
  have hd : 0 < d := by dsimp [d]; omega
  have hk : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  let z := fromDecoderCode q r code
  change (Circuit.ofCode (σ := signature) (z.width + z.width) 1 z.code).isSome
  have hw : z.width + z.width = 2 * d := by rw [width_fromDecoderCode, two_mul]
  obtain ⟨mux, feed, hmux, hfeed⟩ := exists_decoderCompilerCircuits hd hk hcode
  rw [hw]
  change (Circuit.ofCode (σ := signature) (2 * d) 1
    (Boolean.compCode (2 * d) (muxTreeCode k) (decoderFeedCode d k q r code))).isSome
  rw [← hmux, ← hfeed, Boolean.compCode_code, Circuit.ofCode_code, Option.isSome_some]

private theorem parseCircuit_fromDecoderCode_isSome {q r : ℕ}
    (code : List (Op × List ℕ) × List ℕ)
    (hcode : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) code).isSome) :
    (fromDecoderCode q r code).parseCircuit.isSome := by
  simpa only [TruthTable3SATCode.parseCircuit, formatCheck_fromDecoderCode, ↓reduceIte] using
    isSome_ofCode_fromDecoderCode code hcode

private theorem eval_toDecoder_fromDecoderCode {q r : ℕ}
    (D : Circuit signature q (3 * (r + 1))) :
    let z := fromDecoderCode q r D.code
    let d := z.width
    ∀ (C : Circuit signature (d + d) 1), z.parseCircuit = some C →
      ∀ (c : BitString d) (f : Fin (3 * (d + 1))),
        (toDecoder C).eval interpretation c f =
          if f.val % (d + 1) < r ∨ f.val % (d + 1) = d then
            (evalCode interpretation false
              (List.ofFn (BitString.zeroExtend c : BitString q)) D.code.1).getD
                (D.code.2.getD (f.val / (d + 1) * (r + 1) +
                  if f.val % (d + 1) = d then r else f.val % (d + 1)) 0) false
          else false := by
  intro z d C hC c f
  let k := Nat.clog 2 (3 * (d + 1))
  have hw : d = 5 + q + r + D.code.1.length := width_fromDecoderCode q r D.code
  have hd : 5 ≤ d := by omega
  have hk : 0 < k := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hfit : 3 * (d + 1) ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hkd : k ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (fieldCount_le hd)
  have hv : (Circuit.ofCode (σ := signature) q (3 * (r + 1)) D.code).isSome := by
    simp only [Circuit.ofCode_code, Option.isSome_some]
  obtain ⟨mux, feed, hmux, hfeed⟩ := exists_decoderCompilerCircuits (d := d) (by omega) hk hv
  have hraw : z.code =
      Boolean.compCode (2 * d) (muxTreeCode k) (decoderFeedCode d k q r D.code) := by
    dsimp only [k]
    rw [hw]
    rfl
  have hcode : C.code = (mux.comp feed).code := by
    rw [TruthTable3SATCode.code_of_parseCircuit_eq_some hC, hraw, ← hmux, ← hfeed,
      Boolean.compCode_code]
  let x := blockInput (BitString.equivFin d c) (Fin.castLE (fieldCount_le hd) f)
  let y (i : Fin (2 * d)) := x (Fin.cast (two_mul d) i)
  have hx : x = Fin.append (c ∘ Fin.rev) (BitString.highBits d f.val) := by
    simp only [x, blockInput, BitString.highBits_equivFin, Fin.val_castLE]
  rw [eval_toDecoder C c f (f.isLt.trans_le (fieldCount_le hd)), ← hx,
    eval_eq_getD_code C x 0, hcode,
    show List.ofFn x = List.ofFn y from List.ofFn_congr (two_mul d).symm x,
    ← eval_eq_getD_code (mux.comp feed) y 0]
  have he := eval_comp_decoderField (d := d) (by omega) hk D mux hmux feed hfeed
    y (Fin.castLE hfit f) f.isLt (fun i hi => getD_blockInput_field _ _ (hi.trans_le hkd))
  simpa only [Fin.val_castLE, y, x, decoderInput_blockInput (by omega : q ≤ d)] using he

/-- Every target clause has the same signs as the source clause at its low-bit address.
Its variable labels are the zero extensions of the source labels. -/
private theorem clause_fromDecoderCode {q r : ℕ}
    (D : Circuit signature q (3 * (r + 1))) :
    let z := fromDecoderCode q r D.code
    ∀ C, z.parseCircuit = some C → ∀ c : BitString z.width,
      SuccinctVerifier.clause (toDecoder C) c =
        (SuccinctVerifier.clause D (BitString.zeroExtend c)).relabel BitString.zeroExtend := by
  intro z C hC c
  let d := z.width
  have hwidth : (fromDecoderCode q r D.code).width = d := rfl
  have hslot (j : Fin 3) (i : ℕ) (hi : i < d + 1) :
      (j.val * (d + 1) + i) / (d + 1) = j.val ∧
      (j.val * (d + 1) + i) % (d + 1) = i := by
    rw [Nat.mul_comm j.val (d + 1), Nat.mul_add_div (by omega : 0 < d + 1),
      Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    exact ⟨rfl, rfl⟩
  rw [SuccinctVerifier.clause, Clause.relabel, SuccinctVerifier.clause, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply Prod.ext
  · change (fun i => (toDecoder C).eval interpretation c (addressWire d j i)) =
      BitString.zeroExtend
        (fun i => D.eval interpretation (BitString.zeroExtend c) (addressWire r j i))
    funext i
    have hs := hslot j i.val (by have := i.isLt; omega)
    have he := eval_toDecoder_fromDecoderCode D C hC c (addressWire d j i)
    simp only [addressWire, Fin.val_mk, hwidth, hs.1, hs.2,
      ite_eq_right (Nat.ne_of_lt i.isLt)] at he
    by_cases h : i.val < r
    · rw [BitString.zeroExtend, dite_eq_left h, eval_eq_getD_code D]
      simpa only [addressWire, Fin.val_mk, ite_eq_left (Or.inl h)] using he
    · rw [BitString.zeroExtend, dite_eq_right h]
      simpa only [addressWire, ite_eq_right (not_or.mpr ⟨h, Nat.ne_of_lt i.isLt⟩)] using he
  · change (toDecoder C).eval interpretation c (signWire d j) =
      D.eval interpretation (BitString.zeroExtend c) (signWire r j)
    have hs := hslot j d (by omega)
    simpa only [eval_eq_getD_code D, signWire, Fin.val_mk, hwidth, hs.1, hs.2, ite_eq_left rfl,
      or_true, ite_true] using eval_toDecoder_fromDecoderCode D C hC c (signWire d j)

private def twoAddressDecoder : Circuit signature 1 (3 * (1 + 1)) :=
  Circuit.pi fun j =>
    if j.val % 2 = 0 then Circuit.oneGate (.const true) Fin.elim0
    else Circuit.oneGate .not (fun _ => 0)

-- The two addresses select opposite unit clauses on the same variable with nonzero label.
private example :
    let z := fromDecoderCode 1 1 twoAddressDecoder.code
    ∃ C, z.parseCircuit = some C ∧ ¬(SuccinctVerifier.toCNF (toDecoder C)).Satisfiable := by
  intro z
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (parseCircuit_fromDecoderCode_isSome (q := 1) (r := 1) twoAddressDecoder.code
      (by simp only [Circuit.ofCode_code, Option.isSome_some]))
  have hd : 0 < z.width := by
    rw [show z.width = _ from width_fromDecoderCode 1 1 twoAddressDecoder.code]
    omega
  let v : BitString z.width := BitString.zeroExtend (fun _ : Fin 1 => true)
  have hclauses (b : Bool) : SuccinctVerifier.clause (toDecoder C) (fun _ => b) =
      List.replicate 3 (v, !b) := by
    have hrestrict : (BitString.zeroExtend (fun _ : Fin z.width => b) : BitString 1) =
        fun _ => b := by
      funext i
      rw [Fin.eq_zero i]
      exact dite_eq_left hd
    have hclause : SuccinctVerifier.clause twoAddressDecoder (fun _ => b) =
        List.replicate 3 ((fun _ => true), !b) := by
      simp [SuccinctVerifier.clause, SuccinctVerifier.addressWire, SuccinctVerifier.signWire,
        twoAddressDecoder, Circuit.eval_pi, interpretation, List.ofFn_succ]
    rw [clause_fromDecoderCode twoAddressDecoder C hC, hrestrict, hclause]
    simp [Clause.relabel, v]
  refine ⟨C, hC, fun ⟨a, ha⟩ => ?_⟩
  have h := (SuccinctVerifier.eval_toCNF_eq_true_iff _ _).mp ha
  have hsign (b : Bool) : a v = !b := by
    have hb := h (fun _ => b)
    rw [hclauses b] at hb
    simpa [Clause.eval_eq_true_iff] using hb
  exact Bool.noConfusion ((hsign false).symm.trans (hsign true))

/-- Relabeling every variable by zero extension and repeating clauses under the surjective
low-bit projection preserve satisfiability. -/
private theorem satisfiable_toCNF_iff_of_clause {q r d : ℕ} (hq : q ≤ d) (hr : r ≤ d)
    (D : Circuit signature q (3 * (r + 1))) (E : Circuit signature d (3 * (d + 1)))
    (hclause : ∀ x : BitString d,
      SuccinctVerifier.clause E x =
        (SuccinctVerifier.clause D (BitString.zeroExtend x)).relabel BitString.zeroExtend) :
    (SuccinctVerifier.toCNF E).Satisfiable ↔ (SuccinctVerifier.toCNF D).Satisfiable := by
  have hsat (a : BitString d → Bool) :
      (SuccinctVerifier.toCNF E).eval a = true ↔
        (SuccinctVerifier.toCNF D).eval (a ∘ BitString.zeroExtend) = true := by
    simp only [SuccinctVerifier.eval_toCNF_eq_true_iff, hclause, Clause.eval_relabel,
      ← BitString.restrictBitsAddHom_eq_zeroExtend hq]
    constructor
    · intro h x
      obtain ⟨y, rfl⟩ := BitString.restrictBitsAddHom_surjective hq x
      exact h y
    · exact fun h x => h (BitString.restrictBitsAddHom hq x)
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a ∘ BitString.zeroExtend, (hsat a).mp ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨a ∘ BitString.restrictBitsAddHom hr, (hsat _).mpr ?_⟩
    have hcomp : (a ∘ BitString.restrictBitsAddHom hr) ∘ BitString.zeroExtend = a := by
      funext x
      simp [Function.comp_def]
    exact hcomp.symm ▸ ha

end TruthTable3SAT

/-- Canonically encoded AND/OR/NOT circuits whose lexicographic truth table parses as a
satisfiable padded 3-CNF. Word, circuit and formula parsing must all succeed. -/
@[expose] def truthTableSuccinct3SAT : Language Bool :=
  {w | ∃ (x : TruthTable3SATCode) (C : Circuit signature (x.width + x.width) 1)
      (φ : CNF (BitString x.width)),
    decTruthTable3SATWord.decode w = some x ∧ x.parseCircuit = some C ∧
      TruthTable3SAT.parseTable x.width (TruthTable3SAT.lexTruthTable C) = some φ ∧ φ.Satisfiable}

/-- On raw binary words, membership is equivalent to successful circuit parsing and
satisfiability of the specialized typed decoder's CNF. -/
theorem mem_truthTableSuccinct3SAT_iff {w : List Bool} :
    w ∈ truthTableSuccinct3SAT ↔
      ∃ (x : TruthTable3SATCode) (C : Circuit signature (x.width + x.width) 1),
        encTruthTable3SATCode x = w ∧ x.parseCircuit = some C ∧
          (SuccinctVerifier.toCNF (TruthTable3SAT.toDecoder C)).Satisfiable := by
  constructor
  · rintro ⟨x, C, φ, hw, hc, hφ, hs⟩
    rw [TruthTable3SAT.parseTable_lexTruthTable
      (TruthTable3SATCode.five_le_width_of_parseCircuit hc)] at hφ
    exact ⟨x, C, (decTruthTable3SATWord.decode_eq_some_iff _ _).mp hw, hc,
      (Option.some.inj hφ).symm ▸ hs⟩
  · rintro ⟨x, C, hw, hc, hs⟩
    exact ⟨x, C, _, (decTruthTable3SATWord.decode_eq_some_iff _ _).mpr hw, hc,
      TruthTable3SAT.parseTable_lexTruthTable (TruthTable3SATCode.five_le_width_of_parseCircuit hc)
        C, hs⟩

namespace TruthTable3SAT

/-- The compiled single-output circuit belongs to the truth-table language precisely when
the original decoder's formula is satisfiable. -/
theorem mem_fromDecoderCode_iff {q r : ℕ} (D : Circuit signature q (3 * (r + 1))) :
    encTruthTable3SATCode (fromDecoderCode q r D.code) ∈ truthTableSuccinct3SAT ↔
      (SuccinctVerifier.toCNF D).Satisfiable := by
  let z := fromDecoderCode q r D.code
  have hw : z.width = 5 + q + r + D.code.1.length := width_fromDecoderCode q r D.code
  have hq : q ≤ z.width := by rw [hw]; omega
  have hr : r ≤ z.width := by rw [hw]; omega
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
    (parseCircuit_fromDecoderCode_isSome (q := q) (r := r) D.code
      (by simp only [Circuit.ofCode_code, Option.isSome_some]))
  rw [mem_truthTableSuccinct3SAT_iff]
  constructor
  · rintro ⟨w, C', hword, hC', hsat⟩
    have he : w = z := encTruthTable3SATCode.injective hword
    subst w
    exact (satisfiable_toCNF_iff_of_clause hq hr D (toDecoder C')
      (clause_fromDecoderCode D C' hC')).mp hsat
  · intro hsat
    exact ⟨z, C, rfl, hC, (satisfiable_toCNF_iff_of_clause hq hr D (toDecoder C)
      (clause_fromDecoderCode D C hC)).mpr hsat⟩

section CompilerCost

open ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_fieldWire {d i : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => fieldWire (d x) (i x)) enc encNat :=
  binary_sub' (binary_mul' (const 2) hd) (binary_add' hi (const 1))

private theorem computableInPolyTime_decoderPrefixCode {d k q : α → ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hk : ComputableInPolyTime k enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun x => decoderPrefixCode (d x) (k x) (q x)) enc encCode := by
  have db := hd.comp (fst enc encNat)
  have negations := mapWithInput (f := fun x i => (Op.not, [fieldWire (d x) i]))
    (range_binary' hk) ((const (encOut := encOp) Op.not).prod
      ((computableInPolyTime_fieldWire db (snd enc encNat)).cons' (const [])))
  have zeroGate := (const (encOut := encOp) Op.and).prod
    ((computableInPolyTime_fieldWire hd (const 0)).cons'
      ((binary_mul' (const 2) hd).cons' (const [])))
  have inputs := mapWithInput (f := fun x i => d x - (i + 1)) (range_binary' hq)
    (binary_sub' db (binary_add' (snd enc encNat) (const 1)))
  exact (negations.listAppend' (zeroGate.cons' (const []))).prod inputs

private theorem computableInPolyTime_decoderGate {d : α → ℕ} {g : α → Op × List ℕ}
    {pref : α → List (Op × List ℕ) × List ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hpref : ComputableInPolyTime pref enc encCode)
    (hg : ComputableInPolyTime g enc encGate) :
    ComputableInPolyTime (fun x => replaceDecoderConstant (d x)
      ((g x).1, (g x).2.map (Circuit.compCodeWire (2 * d x) (pref x)))) enc encGate := by
  have ho := hg.fst'
  have ha := mapWithInput (f := fun x => Circuit.compCodeWire (2 * d x) (pref x))
    hg.snd' (Circuit.computableInPolyTime_compCodeWire
      ((binary_mul' (const 2) hd).comp (fst enc encNat))
      (hpref.comp (fst enc encNat)) (snd enc encNat))
  have pins := (computableInPolyTime_fieldWire hd (const 0)).cons'
    ((binary_mul' (const 2) hd).cons' (const []))
  refine (ite_decide (decide_eq' ho (const (.const true)))
    ((const (encOut := encOp) Op.or).prod pins)
    (ite_decide (decide_eq' ho (const (.const false)))
      ((const (encOut := encOp) Op.and).prod pins) (ho.prod ha))).of_enc_eq ?_
  intro x
  obtain ⟨op, args⟩ := g x
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => rfl

private theorem computableInPolyTime_decoderPayloadWire {d k q r f : α → ℕ}
    {outputs : α → List ℕ}
    (hd : ComputableInPolyTime d enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hpref : ComputableInPolyTime (fun x => decoderPrefixCode (d x) (k x) (q x)) enc encCode)
    (hr : ComputableInPolyTime r enc encNat)
    (hout : ComputableInPolyTime outputs enc (encList encNat))
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun x => decoderPayloadWire (d x) (k x) (q x) (r x) (outputs x) (f x))
      enc encNat := by
  have row := binary_div' hf (binary_add' hd (const 1))
  have slot := binary_mod' hf (binary_add' hd (const 1))
  have sign := decide_eq' slot hd
  have idx := binary_add' (binary_mul' row (binary_add' hr (const 1)))
    (ite_decide sign hr slot)
  have n := binary_mul' (const 2) hd
  exact ite_decide (decide_and (binary_lt' row (const 3)) (decide_or (binary_lt' slot hr) sign))
    (Circuit.computableInPolyTime_compCodeWire n hpref
      (listGetD_binary (encA := encNat) 0 hout idx))
    (binary_add' n hk)

private theorem computableInPolyTime_decoderFeedCode {d k q r : α → ℕ}
    {code : α → List (Op × List ℕ) × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hp : ComputableInPolyTime (fun x => 2 ^ k x) enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun x => decoderFeedCode (d x) (k x) (q x) (r x) (code x))
      enc encCode := by
  have db := unary_to_binary.comp hd
  have kb := unary_to_binary.comp hk
  have rb := unary_to_binary.comp hr
  have n := binary_mul' (const 2) db
  have pref := computableInPolyTime_decoderPrefixCode db hk hq
  have atField := computableInPolyTime_fieldWire (db.comp (fst enc encNat)) (snd enc encNat)
  have indices := range_binary' hk
  have gates := mapWithInput
    (f := fun x (g : Op × List ℕ) => replaceDecoderConstant (d x)
      (g.1, g.2.map (Circuit.compCodeWire (2 * d x) (decoderPrefixCode (d x) (k x) (q x)))))
    hc.fst' (computableInPolyTime_decoderGate (db.comp (fst enc encGate))
      (pref.comp (fst enc encGate)) (snd enc encGate))
  have payload := mapWithInput
    (f := fun x => decoderPayloadWire (d x) (k x) (q x) (r x) (code x).2)
    (range_binary' hp) (computableInPolyTime_decoderPayloadWire
    (db.comp (fst enc encNat)) (kb.comp (fst enc encNat)) (pref.comp (fst enc encNat))
    (rb.comp (fst enc encNat)) (hc.snd'.comp (fst enc encNat)) (snd enc encNat))
  have complements := mapWithInput (f := fun x i => 2 * d x + i) indices
    (binary_add' (n.comp (fst enc encNat)) (snd enc encNat))
  exact (pref.fst'.listAppend' gates).prod
    ((payload.listAppend'
      (mapWithInput (f := fun x => fieldWire (d x)) indices atField)).listAppend' complements)

/-- Generate the single-output code in polynomial time from unary widths and a raw decoder.
The selector has only `2 ^ Nat.clog 2 (3 * (d + 1))` leaves at width `d`, and the construction
does not enumerate the truth table. Circuit syntax need not be checked before compilation. -/
theorem computableInPolyTime_fromDecoderCode {q r : α → ℕ}
    {code : α → List (Op × List ℕ) × List ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime code enc encCode) :
    ComputableInPolyTime (fun x => fromDecoderCode (q x) (r x) (code x)) enc
      encTruthTable3SATCode := by
  have d := unary_add' (unary_add' (unary_add' (const 5) hq) hr) (length_list' hc.fst')
  have fields := unary_mul' (const 3) (unary_add' d (const 1))
  have k := (unary_clog_const 2).comp fields
  have leaves := unary_pow_clog_const fields 2 2
  have n := unary_mul' (const 2) d
  exact encTruthTable3SATCode_mk_polyTime n
    (Boolean.computableInPolyTime_compCode (unary_to_binary.comp n)
      (computableInPolyTime_muxTreeCode leaves)
      (computableInPolyTime_decoderFeedCode d k leaves hq hr hc))

end CompilerCost

section Reduction

open MIP (Succinct3CNFInstance Succinct3SAT encSuccinct3CNF)

private def rejectedDecoder : Succinct3CNFInstance := ⟨0, 1, ([], [])⟩

private theorem rejectedDecoder_not_mem :
    rejectedDecoder ∉ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  rintro ⟨⟨D, hD, _⟩, _⟩
  have hv := (rejectedDecoder.valid_eq_true_iff).mpr ⟨D, hD⟩
  exact (by decide : rejectedDecoder.valid ≠ true) hv

private theorem decTruthTable3SATWord_nil : decTruthTable3SATWord.decode [] = none := by
  apply (decTruthTable3SATWord.decode_eq_none_iff []).mpr
  rintro ⟨x, hx⟩
  have hl := congrArg List.length hx
  simp only [encTruthTable3SATCode_eq_arityCode, length_encProd, List.length_nil] at hl
  omega

private theorem nil_not_mem_truthTableSuccinct3SAT : [] ∉ truthTableSuccinct3SAT := by
  rintro ⟨x, _, _, hx, _, _, _⟩
  rw [decTruthTable3SATWord_nil] at hx
  cases hx

/-- Specialize an accepted truth-table circuit to a multi-output clause decoder. A noncanonical
word or a rejected circuit yields a fixed decoder with missing output wires. -/
def toSuccinctDecoder (w : List Bool) : Succinct3CNFInstance :=
  (decTruthTable3SATWord.decode w).elim rejectedDecoder fun x =>
    if x.parseCircuit.isSome then ⟨x.width, x.width, toDecoderCode x.width x.code⟩
    else rejectedDecoder

/-- Compile a positive-label-width decoder into a truth-table circuit. An invalid decoder or
zero label width yields the empty word, which cannot encode a truth-table circuit. -/
def fromSuccinctDecoder (x : Succinct3CNFInstance) : List Bool :=
  if x.valid && decide (0 < x.labelBits) then
    encTruthTable3SATCode (fromDecoderCode x.clauseBits x.labelBits x.code)
  else []

private theorem mem_decoderCode_iff {q r : ℕ} (D : Circuit signature q (3 * (r + 1))) :
    (⟨q, r, D.code⟩ : Succinct3CNFInstance) ∈ Succinct3SAT ↔
      (SuccinctVerifier.toCNF D).Satisfiable := by
  constructor
  · rintro ⟨C, hC, hs⟩
    exact Circuit.code_injective hC ▸ hs
  · exact fun hs => ⟨D, rfl, hs⟩

/-- Specializing a truth-table word preserves membership on all inputs, including malformed
words. The resulting label width is positive whenever parsing succeeds. -/
theorem mem_toSuccinctDecoder_iff (w : List Bool) :
    toSuccinctDecoder w ∈ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} ↔
      w ∈ truthTableSuccinct3SAT := by
  cases hx : decTruthTable3SATWord.decode w with
  | none =>
    rw [toSuccinctDecoder, hx, Option.elim_none]
    refine iff_of_false rejectedDecoder_not_mem ?_
    rintro ⟨x, _, _, hword, _, _, _⟩
    rw [hx] at hword
    cases hword
  | some x =>
    have hmem : w ∈ truthTableSuccinct3SAT ↔
        ∃ C, x.parseCircuit = some C ∧ (SuccinctVerifier.toCNF (toDecoder C)).Satisfiable := by
      rw [mem_truthTableSuccinct3SAT_iff]
      simp only [← decTruthTable3SATWord.decode_eq_some_iff, hx, Option.some.injEq]
      constructor
      · rintro ⟨y, C, rfl, hC, hs⟩
        exact ⟨C, hC, hs⟩
      · rintro ⟨C, hC, hs⟩
        exact ⟨x, C, rfl, hC, hs⟩
    rw [hmem, toSuccinctDecoder, hx, Option.elim_some]
    cases hC : x.parseCircuit with
    | none =>
      refine iff_of_false rejectedDecoder_not_mem ?_
      rintro ⟨C, hf, _⟩
      cases hf
    | some C =>
      have hcode := TruthTable3SATCode.code_of_parseCircuit_eq_some hC
      have hp : 0 < x.width := by
        have := TruthTable3SATCode.five_le_width_of_parseCircuit hC
        omega
      simp only [Option.isSome_some, ite_true, Set.mem_ofPred_eq, ← hcode, toDecoderCode_code,
        mem_decoderCode_iff, and_iff_left hp, Option.some.injEq]
      refine ⟨fun hs => ⟨C, rfl, hs⟩, ?_⟩
      rintro ⟨C', h, hs⟩
      exact h ▸ hs

/-- Compiling a raw decoder preserves satisfiability exactly on the positive-label-width
decoder language; failed syntax and width checks do not produce members. -/
theorem mem_fromSuccinctDecoder_iff (x : Succinct3CNFInstance) :
    fromSuccinctDecoder x ∈ truthTableSuccinct3SAT ↔
      x ∈ {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  by_cases h : (x.valid && decide (0 < x.labelBits)) = true
  · obtain ⟨hv, hp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨D, hD⟩ := x.valid_eq_true_iff.mp hv
    have hx : (⟨x.clauseBits, x.labelBits, D.code⟩ : Succinct3CNFInstance) = x := by
      rw [hD]
    change _ ↔ x ∈ Succinct3SAT ∧ 0 < x.labelBits
    rw [fromSuccinctDecoder, ite_eq_left h, ← hD, mem_fromDecoderCode_iff,
      ← mem_decoderCode_iff, hx]
    simp [of_decide_eq_true hp]
  · rw [fromSuccinctDecoder, ite_eq_right h]
    refine iff_of_false nil_not_mem_truthTableSuccinct3SAT ?_
    rintro ⟨⟨D, hD, _⟩, hp⟩
    exact h (Bool.and_eq_true_iff.mpr ⟨x.valid_eq_true_iff.mpr ⟨D, hD⟩, decide_eq_true hp⟩)

open ComputableInPolyTime in
/-- The strict word parser and field specialization give a polynomial-time many-one reduction
from the padded truth-table language to the positive-label-width decoder problem. -/
theorem polyTimeReducible_toSuccinctDecoder :
    PolyTimeReducible encBits encSuccinct3CNF truthTableSuccinct3SAT
      {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits} := by
  refine ⟨toSuccinctDecoder, ?_, fun w => (mem_toSuccinctDecoder_iff w).symm⟩
  have hd := TruthTable3SATCode.computableInPolyTime_width
  have h := MIP.encSuccinct3CNF_mk_polyTime hd hd computableInPolyTime_toDecoderCode
  have hg := TruthTable3SATCode.computableInPolyTime_parseCircuit_isSome.ite h
    (const rejectedDecoder)
  exact decTruthTable3SATWord.computable.optionElimWithInput
    (body := fun _ x => if x.parseCircuit.isSome then
      ⟨x.width, x.width, toDecoderCode x.width x.code⟩ else rejectedDecoder)
    (const rejectedDecoder) (hg.comp (snd encBits encTruthTable3SATCode))

open ComputableInPolyTime in
/-- Syntax checking and the field-selection compiler give a polynomial-time many-one reduction
from the positive-label-width decoder problem to the padded truth-table language. -/
theorem polyTimeReducible_fromSuccinctDecoder :
    PolyTimeReducible encSuccinct3CNF encBits {x | x ∈ Succinct3SAT ∧ 0 < x.labelBits}
      truthTableSuccinct3SAT := by
  refine ⟨fromSuccinctDecoder, ?_, fun x => (mem_fromSuccinctDecoder_iff x).symm⟩
  have hr := MIP.encSuccinct3CNF_labelBits_polyTime id'
  have hguard := MIP.Succinct3CNFInstance.computableInPolyTime_valid.bool_and'
    (unary_lt' (const 0) hr)
  have h := computableInPolyTime_fromDecoderCode (MIP.encSuccinct3CNF_clauseBits_polyTime id')
    hr (MIP.encSuccinct3CNF_code_polyTime id')
  exact hguard.ite (h.of_enc_eq fun _ => rfl) (const [])

-- A malformed word and its rejected decoder give the same rejecting branch in both directions.
private example :
    toSuccinctDecoder [] = rejectedDecoder ∧ fromSuccinctDecoder rejectedDecoder = [] :=
  ⟨by rw [toSuccinctDecoder, decTruthTable3SATWord_nil, Option.elim_none], by decide⟩

end Reduction

end TruthTable3SAT

private example : (TruthTable3SATCode.mk 10 ([], [])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 11 ([(.not, [0])], [11])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.const true, [])], [10])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.not, [10])], [10])).parseCircuit.isSome = false := by decide

private example :
    (TruthTable3SATCode.mk 10 ([(.not, [0])], [0])).parseCircuit.isSome = false := by decide

end Cslib.Complexity
