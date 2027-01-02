/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Fin

/-!
# Circuits over sets of natural numbers

A circuit over sets of natural numbers [McKenzie and Wagner][McKenzieWagner2007] is a finite
directed acyclic graph whose input gates carry single natural numbers and whose inner gates compute
union, intersection, complement, and the elementwise sum `X + Y = {x + y | x ∈ X, y ∈ Y}` and
product `X * Y = {x * y | x ∈ X, y ∈ Y}` of sets of natural numbers. The membership problem asks,
given a circuit `C` and a number `b`, whether `b` belongs to the set computed by `C`.

These are the circuits `Cslib.Circuits.Circuit sig 0 1` of the circuit framework over the signature
`sig` of the operations `Op`, interpreted on `Set ℕ` by `interp`; the input gates of
[McKenzie and Wagner][McKenzieWagner2007] are the nullary constants `Op.const n`, so the circuits
have no inputs. Instances of the membership problem have to be inputs of computable reductions
(`Primcodable`), so a circuit is given by its code (`Cslib.Circuits.Circuit.code`, from
`CslibFrontier.Computability.Circuit.Encoding.Basic`). We write that code as a flat list of gates
(`Circuit`), whose gate `k` names its predecessors by their positions; `Circuit.code` is the
corresponding code with the last gate as the output. Its semantics is the library's total
evaluation of codes (`Cslib.Circuits.evalCode`): `Circuit.values` lists the sets computed by the
gates, a reference to a position that is not an earlier gate denoting the empty set, and
`Circuit.eval` is the value of the last gate, or `∅` for the empty circuit. A list of gates is the
code of a circuit exactly when it is nonempty and references only earlier gates
(`Circuit.WellFormed`, `Circuit.wellFormed_iff_isSome_ofCode`). Both predecessors of a binary gate
may be the same gate, which gives the parallel edges of [McKenzie and Wagner][McKenzieWagner2007],
as in the sum `ℙ + ℙ` of the Goldbach circuit. Membership (`MC`) only admits well-formed circuits.

An addition or multiplication gate is *complex* when neither predecessor is an input gate
(`Circuit.complexAddCount`, `Circuit.complexMulCount`, and `complexCount` on programs of the
framework). Translations `X + n` and dilations `n * X` by an input gate are not complex;
`MCRestricted k ℓ` bounds the numbers of complex multiplications and additions by `k` and `ℓ`.
`mem_MC_iff_exists_circuit` and `mem_MCRestricted_iff_exists_circuit` restate membership through
the circuits of the framework.

## Main definitions

* `Cslib.SetCircuit.Op`, `Cslib.SetCircuit.sig`, `Cslib.SetCircuit.interp`: the signature of
  circuits over sets of natural numbers and its interpretation.
* `Cslib.SetCircuit.complexCount`: the number of complex gates with a given operation in a program.
* `Cslib.SetCircuit.Gate`, `Cslib.SetCircuit.Circuit`, `Cslib.SetCircuit.Circuit.code`: gates and
  circuits as lists of gates, and their codes.
* `Cslib.SetCircuit.Circuit.values`, `Cslib.SetCircuit.Circuit.eval`: the sets computed by all
  gates and by the output gate.
* `Cslib.SetCircuit.Circuit.WellFormed`: references point to earlier gates and there is a gate.
* `Cslib.SetCircuit.Circuit.complexAddCount`, `Cslib.SetCircuit.Circuit.complexMulCount`.
* `Cslib.SetCircuit.Instance`, `Cslib.SetCircuit.MC`, `Cslib.SetCircuit.MCRestricted`: the
  membership problem and its restriction by numbers of complex gates.

## Main results

* `Cslib.SetCircuit.Circuit.wellFormed_iff_isSome_ofCode`: the well-formed lists of gates are the
  codes of circuits.
* `Cslib.SetCircuit.Circuit.eval_eq_eval`, `Cslib.SetCircuit.Circuit.complexCount_mul_eq`,
  `Cslib.SetCircuit.Circuit.complexCount_add_eq`: a list of gates and the circuit it codes compute
  the same set and have the same numbers of complex gates.
* `Cslib.SetCircuit.mem_MC_iff_exists_circuit`,
  `Cslib.SetCircuit.mem_MCRestricted_iff_exists_circuit`: membership through the circuits of the
  framework.

## References

* [P. McKenzie and K. W. Wagner, *The complexity of membership problems for circuits over sets of
  natural numbers*][McKenzieWagner2007]
-/

public section

namespace Cslib.SetCircuit

open scoped Pointwise

/-! ### The signature -/

/-- The operations of circuits over sets of natural numbers. -/
inductive Op
  /-- The constant `{n}`, the input gates of [McKenzie and Wagner][McKenzieWagner2007]. -/
  | const (n : ℕ)
  /-- Union. -/
  | union
  /-- Intersection. -/
  | inter
  /-- Complement in `ℕ`. -/
  | compl
  /-- Elementwise sum. -/
  | add
  /-- Elementwise product. -/
  | mul
  deriving DecidableEq

/-- Whether an operation is a constant, that is, an input gate. -/
@[expose] def Op.isConst : Op → Bool
  | .const _ => true
  | _ => false

/-- The signature of circuits over sets of natural numbers. -/
@[expose] def sig : Circuits.Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .union | .inter | .add | .mul => 2
    | .compl => 1

instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)

/-- The operations of `sig` on sets of natural numbers. -/
@[expose] def interp : Circuits.Interpretation sig (Set ℕ)
  | .const n, _ => {n}
  | .union, X => X (0 : Fin 2) ∪ X (1 : Fin 2)
  | .inter, X => X (0 : Fin 2) ∩ X (1 : Fin 2)
  | .compl, X => (X (0 : Fin 1))ᶜ
  | .add, X => X (0 : Fin 2) + X (1 : Fin 2)
  | .mul, X => X (0 : Fin 2) * X (1 : Fin 2)

/-- Whether a wire of `p` is the output of a gate that is not a constant. -/
@[expose] def isInnerWire {n k : ℕ} (p : Circuits.Program sig n k) : Circuits.Wire n k → Bool
  | .input _ => false
  | .gate j => !(p.lines j).op.isConst

/-- The number of *complex* gates of `p` with operation `o`: those whose arguments are all outputs
of gates that are not constants. -/
@[expose] def complexCount {n k : ℕ} (o : sig.Op) (p : Circuits.Program sig n k) : ℕ :=
  (List.ofFn p.lines).countP fun line => decide (line.op = o ∧ ∀ a, isInnerWire p (line.wires a))

/-! ### Gates -/

/-- A gate of a circuit over sets of natural numbers. Predecessors are named by their positions in
the list of gates of the circuit. -/
inductive Gate
  /-- An input gate carrying the number `n`; it computes `{n}`. -/
  | const (n : ℕ)
  /-- The union of the sets computed by gates `i` and `j`. -/
  | union (i j : ℕ)
  /-- The intersection of the sets computed by gates `i` and `j`. -/
  | inter (i j : ℕ)
  /-- The complement in `ℕ` of the set computed by gate `i`. -/
  | compl (i : ℕ)
  /-- The elementwise sum of the sets computed by gates `i` and `j`. -/
  | add (i j : ℕ)
  /-- The elementwise product of the sets computed by gates `i` and `j`. -/
  | mul (i j : ℕ)
  deriving DecidableEq

namespace Gate

/-- The operation of a gate. -/
@[expose] def op : Gate → sig.Op
  | const n => .const n
  | union .. => .union
  | inter .. => .inter
  | compl _ => .compl
  | add .. => .add
  | mul .. => .mul

/-- The positions of the predecessors of a gate. -/
@[expose] def preds : Gate → List ℕ
  | const _ => []
  | union i j | inter i j | add i j | mul i j => [i, j]
  | compl i => [i]

/-- A gate as a line code (`Cslib.Circuits.Line.code`) of a circuit without inputs: its operation
and the wires of its predecessors. -/
@[expose] def code (g : Gate) : sig.Op × List ℕ := (g.op, g.preds)

/-- The set computed by a gate, given the sets `vals` computed by the gates before it. A position
outside `vals` denotes the empty set. -/
@[expose] def eval (vals : List (Set ℕ)) : Gate → Set ℕ
  | const n => {n}
  | union i j => vals.getD i ∅ ∪ vals.getD j ∅
  | inter i j => vals.getD i ∅ ∩ vals.getD j ∅
  | compl i => (vals.getD i ∅)ᶜ
  | add i j => vals.getD i ∅ + vals.getD j ∅
  | mul i j => vals.getD i ∅ * vals.getD j ∅

private theorem length_preds (g : Gate) : g.preds.length = sig.Arity g.op := by
  cases g <;> rfl

/-- The library's evaluation step on the code of a gate is `Gate.eval`. -/
private theorem interp_code (vals : List (Set ℕ)) (g : Gate) :
    interp g.code.1 (fun a => g.code.2[a.val]?.elim ∅ (vals.getD · ∅)) = g.eval vals := by
  cases g <;> rfl

/-- `Gate` as a sum of its constructor payloads, used for its `Primcodable` instance. -/
@[expose] def equivSum : Gate ≃ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) where
  toFun
    | const n => .inl n
    | union i j => .inr (.inl (i, j))
    | inter i j => .inr (.inr (.inl (i, j)))
    | compl i => .inr (.inr (.inr (.inl i)))
    | add i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
    | mul i j => .inr (.inr (.inr (.inr (.inr (i, j)))))
  invFun
    | .inl n => const n
    | .inr (.inl (i, j)) => union i j
    | .inr (.inr (.inl (i, j))) => inter i j
    | .inr (.inr (.inr (.inl i))) => compl i
    | .inr (.inr (.inr (.inr (.inl (i, j))))) => add i j
    | .inr (.inr (.inr (.inr (.inr (i, j))))) => mul i j
  left_inv g := by cases g <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance : Primcodable Gate := Primcodable.ofEquiv _ equivSum

end Gate

/-! ### Circuits -/

/-- A circuit over sets of natural numbers: its gates in topological order. The last gate is the
output gate. -/
structure Circuit where
  /-- The gates; gate `k` may only use gates at positions below `k`. -/
  gates : List Gate
  deriving DecidableEq

namespace Circuit

/-- The code (`Cslib.Circuits.Circuit.code`) of a circuit without inputs whose gates are `C.gates`
and whose output is the last gate. -/
@[expose] def code (C : Circuit) : List (sig.Op × List ℕ) × List ℕ :=
  (C.gates.map Gate.code, [C.gates.length - 1])

/-- The sets computed by all gates of a circuit, in order: the library's evaluation of its code,
where a wire that is not an earlier gate reads `∅`. -/
@[expose] def values (C : Circuit) : List (Set ℕ) := Circuits.evalCode interp ∅ [] C.code.1

/-- The set computed by a circuit: the value of its last gate, or `∅` for the empty circuit. -/
@[expose] def eval (C : Circuit) : Set ℕ := C.values.getLastD ∅

/-- A circuit is well formed when it has a gate and every gate only uses earlier gates. -/
@[expose] def WellFormed (C : Circuit) : Prop :=
  C.gates ≠ [] ∧ ∀ k (h : k < C.gates.length), ∀ i ∈ (C.gates[k]'h).preds, i < k

instance (C : Circuit) : Decidable C.WellFormed :=
  inferInstanceAs (Decidable (C.gates ≠ [] ∧
    ∀ k (h : k < C.gates.length), ∀ i ∈ (C.gates[k]'h).preds, i < k))

/-- Whether position `i` holds an input gate. -/
@[expose] def IsInputAt (C : Circuit) (i : ℕ) : Bool :=
  match C.gates[i]? with
  | some (.const _) => true
  | _ => false

/-- Whether a gate is a complex addition of `C`: an addition with no input-gate predecessor. -/
@[expose] def isComplexAdd (C : Circuit) : Gate → Bool
  | .add i j => !C.IsInputAt i && !C.IsInputAt j
  | _ => false

/-- Whether a gate is a complex multiplication of `C`: a product with no input-gate predecessor. -/
@[expose] def isComplexMul (C : Circuit) : Gate → Bool
  | .mul i j => !C.IsInputAt i && !C.IsInputAt j
  | _ => false

/-- The number of complex addition gates. -/
@[expose] def complexAddCount (C : Circuit) : ℕ := C.gates.countP C.isComplexAdd

/-- The number of complex multiplication gates. -/
@[expose] def complexMulCount (C : Circuit) : ℕ := C.gates.countP C.isComplexMul

@[simp] theorem length_values (C : Circuit) : C.values.length = C.gates.length := by
  simp [values, code]

/-- The value of an appended gate is computed from the values of the gates before it. -/
theorem values_snoc (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g]⟩ : Circuit).values =
      (⟨gs⟩ : Circuit).values ++ [g.eval (⟨gs⟩ : Circuit).values] := by
  simp only [values, code, List.map_append, List.map_singleton,
    Circuits.evalCode_append_singleton, Gate.interp_code]

/-- The set computed by a circuit is the value of the gate at position `C.gates.length - 1`. -/
theorem eval_eq_getD_values (C : Circuit) :
    C.eval = C.values.getD (C.gates.length - 1) ∅ := by
  rw [eval, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD,
    length_values]

/-- The circuit `⟨gs ++ [g]⟩` computes the value of its last gate `g`. -/
theorem eval_snoc (gs : List Gate) (g : Gate) :
    (⟨gs ++ [g]⟩ : Circuit).eval = g.eval (⟨gs⟩ : Circuit).values := by
  simp [eval, values_snoc]

/-- Values of earlier gates survive appending gates. -/
theorem getD_values_append (gs hs : List Gate) {i : ℕ} (hi : i < gs.length) :
    (⟨gs ++ hs⟩ : Circuit).values.getD i ∅ = (⟨gs⟩ : Circuit).values.getD i ∅ := by
  simp only [values, code, List.map_append, Circuits.evalCode_append]
  exact Circuits.getD_evalCode_of_lt _ _ _ _ (by simpa using hi)

/-- **The codes of circuits over sets of natural numbers**: a list of gates is well formed exactly
when it is the code of a circuit without inputs whose output is its last gate. -/
theorem wellFormed_iff_isSome_ofCode (C : Circuit) :
    C.WellFormed ↔
      (Circuits.Circuit.ofCode 0 1 C.code : Option (Circuits.Circuit sig 0 1)).isSome := by
  rw [Circuits.Circuit.isSome_ofCode_iff]
  simp only [WellFormed, code, List.length_map, List.length_singleton, List.mem_singleton,
    forall_eq, true_and, Nat.zero_add]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨Circuits.Program.isCodeFrom_of_getElem fun j hj => ?_, ?_⟩
    · simp only [List.getElem_map, Gate.code, Nat.zero_add]
      exact ⟨Gate.length_preds _, h j (by simpa using hj)⟩
    · have := List.length_pos_iff.2 hne
      omega
  · rintro ⟨hcode, hlen⟩
    refine ⟨List.length_pos_iff.1 (by omega), fun j hj i hi => ?_⟩
    have := (hcode.getElem j (by simpa using hj)).2 i (by simpa [Gate.code] using hi)
    omega

/-- A circuit coded by a list of gates computes the set computed by the list. -/
theorem eval_eq_eval {C : Circuit} {c : Circuits.Circuit sig 0 1} (h : c.code = C.code) :
    c.eval interp Fin.elim0 0 = C.eval := by
  have h₁ : c.code.1 = C.code.1 := congrArg Prod.fst h
  have h₂ : (c.outputs 0).toNat = C.gates.length - 1 := by
    simpa [Circuits.Circuit.code, code] using congrArg Prod.snd h
  rw [Circuits.Circuit.eval_eq_getD c interp ∅, List.ofFn_zero, h₁, h₂, eval,
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  simp [values, code, List.getD_eq_getElem?_getD]

/-- Whether a wire of a program coded by `C.gates` is an inner wire is read off the gate list. -/
private theorem isInnerWire_eq {C : Circuit} {k : ℕ} {p : Circuits.Program sig 0 k}
    (h : p.code = C.code.1) (w : Circuits.Wire 0 k) : isInnerWire p w = !C.IsInputAt w.toNat := by
  have hk : k = C.gates.length := by simpa [code] using congrArg List.length h
  cases w with
  | input i => exact i.elim0
  | gate j =>
    have hj : j.val < C.gates.length := hk ▸ j.isLt
    have hl := Circuits.Program.getD_code p j (.const 0, [])
    rw [h] at hl
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some] at hl
    have hop : (p.lines j).op = (C.gates[j.val]'hj).op := (congrArg Prod.fst hl).symm
    simp only [isInnerWire, hop, Circuits.Wire.toNat_gate, Nat.zero_add, IsInputAt,
      List.getElem?_eq_getElem hj]
    cases C.gates[j.val] <;> rfl

/-- The complex gates of a program coded by `C.gates`, read off the gate list. -/
private theorem complexCount_eq {C : Circuit} {k : ℕ} {p : Circuits.Program sig 0 k}
    (h : p.code = C.code.1) (o : sig.Op) :
    complexCount o p =
      C.gates.countP fun g => decide (g.op = o) && g.preds.all (!C.IsInputAt ·) := by
  have hk : k = C.gates.length := by simpa [code] using congrArg List.length h
  have hl (j : Fin k) : (p.lines j).code = (C.gates[j.val]'(hk ▸ j.isLt)).code := by
    have hj : j.val < C.gates.length := hk ▸ j.isLt
    have := Circuits.Program.getD_code p j (.const 0, [])
    rw [h] at this
    simpa [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using this.symm
  obtain ⟨gs⟩ := C
  dsimp only at hk hl ⊢
  subst hk
  conv_rhs => arg 2; rw [← List.ofFn_getElem (xs := gs)]
  rw [complexCount, List.countP_ofFn, List.countP_ofFn]
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  have hop : (p.lines j).op = gs[j.val].op := congrArg Prod.fst (hl j)
  have hpreds : List.ofFn (fun a => ((p.lines j).wires a).toNat) = gs[j.val].preds :=
    congrArg Prod.snd (hl j)
  have hw : (∀ a, isInnerWire p ((p.lines j).wires a)) ↔
      ∀ i ∈ gs[j.val].preds, !(⟨gs⟩ : Circuit).IsInputAt i := by
    rw [← hpreds, List.forall_mem_ofFn_iff]
    simp only [isInnerWire_eq h]
  simp only [decide_eq_true_eq, hop, hw, Bool.and_eq_true, List.all_eq_true]

/-- A circuit coded by a list of gates has as many complex multiplications as the list. -/
theorem complexCount_mul_eq {C : Circuit} {k : ℕ} {p : Circuits.Program sig 0 k}
    (h : p.code = C.code.1) : complexCount .mul p = C.complexMulCount := by
  refine (complexCount_eq h _).trans (List.countP_congr fun g _ => ?_)
  cases g <;> simp only [Gate.preds, List.all_cons, List.all_nil, Bool.and_true] <;> exact Iff.rfl

/-- A circuit coded by a list of gates has as many complex additions as the list. -/
theorem complexCount_add_eq {C : Circuit} {k : ℕ} {p : Circuits.Program sig 0 k}
    (h : p.code = C.code.1) : complexCount .add p = C.complexAddCount := by
  refine (complexCount_eq h _).trans (List.countP_congr fun g _ => ?_)
  cases g <;> simp only [Gate.preds, List.all_cons, List.all_nil, Bool.and_true] <;> exact Iff.rfl

end Circuit

/-- An instance of the membership problem: a circuit and a queried number. -/
structure Instance where
  /-- The circuit. -/
  circuit : Circuit
  /-- The number whose membership in the output set is asked. -/
  query : ℕ

/-- Circuits as lists of gates. -/
@[expose] def Circuit.equivList : Circuit ≃ List Gate where
  toFun C := C.gates
  invFun gs := ⟨gs⟩

instance : Primcodable Circuit := Primcodable.ofEquiv _ Circuit.equivList

/-- Instances as pairs of a circuit and a number. -/
@[expose] def Instance.equivProd : Instance ≃ Circuit × ℕ where
  toFun x := (x.circuit, x.query)
  invFun p := ⟨p.1, p.2⟩

instance : Primcodable Instance := Primcodable.ofEquiv _ Instance.equivProd

/-- The membership problem `MC(∪, ∩, ‾, +, ×)` for circuits over sets of natural numbers
[McKenzie and Wagner][McKenzieWagner2007]: is the queried number in the set computed by the
well-formed circuit? -/
@[expose] def MC : Set Instance := {x | x.circuit.WellFormed ∧ x.query ∈ x.circuit.eval}

/-- The membership problem restricted to circuits with at most `k` complex multiplications and at
most `ℓ` complex additions. -/
@[expose] def MCRestricted (k ℓ : ℕ) : Set Instance :=
  {x | x ∈ MC ∧ x.circuit.complexMulCount ≤ k ∧ x.circuit.complexAddCount ≤ ℓ}

theorem MCRestricted_subset_MC (k ℓ : ℕ) : MCRestricted k ℓ ⊆ MC := fun _ h => h.1

/-- **Membership through the circuit framework**: an instance is in `MC` exactly when its gate list
is the code of a circuit `c` of `Cslib.Circuits` over `sig` whose output contains the query. -/
theorem mem_MC_iff_exists_circuit {x : Instance} :
    x ∈ MC ↔ ∃ c : Circuits.Circuit sig 0 1, c.code = x.circuit.code ∧
      x.query ∈ c.eval interp Fin.elim0 0 := by
  constructor
  · rintro ⟨hwf, hq⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((x.circuit.wellFormed_iff_isSome_ofCode).1 hwf)
    have hcode := Circuits.Circuit.code_of_ofCode_eq_some hc
    exact ⟨c, hcode, (Circuit.eval_eq_eval hcode).symm ▸ hq⟩
  · rintro ⟨c, hcode, hq⟩
    refine ⟨(x.circuit.wellFormed_iff_isSome_ofCode).2 ?_, Circuit.eval_eq_eval hcode ▸ hq⟩
    rw [← hcode, Circuits.Circuit.ofCode_code]
    rfl

/-- **Restricted membership through the circuit framework**: an instance is in `MCRestricted k ℓ`
exactly when its gate list is the code of a circuit `c` of `Cslib.Circuits` over `sig` whose output
contains the query and which has at most `k` complex multiplications and at most `ℓ` complex
additions. -/
theorem mem_MCRestricted_iff_exists_circuit {k ℓ : ℕ} {x : Instance} :
    x ∈ MCRestricted k ℓ ↔ ∃ c : Circuits.Circuit sig 0 1, c.code = x.circuit.code ∧
      x.query ∈ c.eval interp Fin.elim0 0 ∧ complexCount .mul c.program ≤ k ∧
        complexCount .add c.program ≤ ℓ := by
  rw [MCRestricted, Set.mem_ofPred_eq, mem_MC_iff_exists_circuit]
  constructor
  · rintro ⟨⟨c, hcode, hq⟩, hmul, hadd⟩
    have h₁ := congrArg Prod.fst hcode
    exact ⟨c, hcode, hq, (Circuit.complexCount_mul_eq h₁).trans_le hmul,
      (Circuit.complexCount_add_eq h₁).trans_le hadd⟩
  · rintro ⟨c, hcode, hq, hmul, hadd⟩
    have h₁ := congrArg Prod.fst hcode
    exact ⟨⟨c, hcode, hq⟩, (Circuit.complexCount_mul_eq h₁).symm.trans_le hmul,
      (Circuit.complexCount_add_eq h₁).symm.trans_le hadd⟩

end Cslib.SetCircuit
