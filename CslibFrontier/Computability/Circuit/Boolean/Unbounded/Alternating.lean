/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Logics.Propositional.DNF.Complexity

/-!
# Alternating layers of unbounded fan-in gates

In [O'Donnell, Definitions 4.26 and 4.27][ODonnell2014] every edge joins consecutive
layers. A layer names its predecessors by index, so several gates may read the same node.
The bottom layer reads from the two literals per variable. Only interior nodes count
towards size, and only the bottom layer contributes to width.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.Layers`: successive layers with a common gate type per layer.
* `Cslib.Circuits.Boolean.Unbounded.Alternating`: a circuit of depth at least two with one output.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.eval` evaluates the output.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.size` and
  `Cslib.Circuits.Boolean.Unbounded.Alternating.width` give the resource measures.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.Alternating.eval_ofNormalForm_true` and
  `Cslib.Circuits.Boolean.Unbounded.Alternating.eval_ofNormalForm_false` give the DNF
  and CNF semantics.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.size_ofNormalForm` and
  `Cslib.Circuits.Boolean.Unbounded.Alternating.width_ofNormalForm` preserve both measures.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.exists_circuit` compiles to the general
  circuit model with one extra charged gate for the output, one free negation per input
  and no increase in AND/OR depth.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.5, pp. 103–104.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.Logic.PL

/-- A stack of `d` layers with `m` gates in its last layer. The Boolean index is true
for AND and false for OR. At the bottom, each variable occurs at most once per gate,
regardless of polarity. At higher layers, the indices refer to the preceding layer. -/
inductive Layers (n : ℕ) : ℕ → Bool → ℕ → Type where
  | bottom {m : ℕ} (a : Bool) (src : Fin m → List (Literal (Fin n)))
      (distinct : ∀ j, ((src j).map Prod.fst).Nodup) : Layers n 1 a m
  | step {d k m : ℕ} {a : Bool} (prev : Layers n d a k) (src : Fin m → List (Fin k))
      (distinct : ∀ j, (src j).Nodup) : Layers n (d + 1) (!a) m

variable {n d m : ℕ} {a : Bool}

/-- Evaluate a conjunction or disjunction, including empty fan-in. -/
@[expose] def Layers.combine {ι : Type} (a : Bool) (v : ι → Bool) (l : List ι) : Bool :=
  if a then l.all v else l.any v

/-- Values of all gates in the final layer on the input `x`. -/
@[expose] def Layers.eval : {d m : ℕ} → {a : Bool} → Layers n d a m → BitString n → Fin m → Bool
  | _, _, _, .bottom a src _, x, j => combine a (Literal.eval x) (src j)
  | _, _, _, @Layers.step _ _ _ _ a prev src _, x, j => combine (!a) (prev.eval x) (src j)

/-- Number of AND and OR gates, including the last layer. -/
@[expose] def Layers.gates : {d m : ℕ} → {a : Bool} → Layers n d a m → ℕ
  | _, m, _, .bottom .. => m
  | _, m, _, .step prev .. => prev.gates + m

/-- The total gate count includes every gate of the last layer. -/
theorem Layers.last_le_gates (L : Layers n d a m) : m ≤ L.gates := by
  cases L <;> simp [Layers.gates]

/-- Largest fan-in in the first layer, or zero when that layer is empty. -/
@[expose] def Layers.width : {d m : ℕ} → {a : Bool} → Layers n d a m → ℕ
  | _, _, _, .bottom _ src _ => Finset.univ.sup fun j => (src j).length
  | _, _, _, .step prev .. => prev.width

/-- A depth-`d` circuit on `n` inputs as in [O'Donnell, Definition 4.26][ODonnell2014]. -/
structure Alternating (n d : ℕ) where
  /-- At least one layer between literals and output. -/
  two_le : 2 ≤ d
  /-- Whether the output gate is an AND. -/
  outputAnd : Bool
  /-- The layers end in a single output gate. -/
  layers : Layers n d outputAnd 1

namespace Alternating

/-- The value of the unique output. -/
@[expose] def eval (C : Alternating n d) (x : BitString n) : Bool := C.layers.eval x 0

/-- Interior gates only, as in [O'Donnell, Definition 4.27][ODonnell2014]. -/
@[expose] def size (C : Alternating n d) : ℕ := C.layers.gates - 1

/-- Maximum bottom fan-in, as in [O'Donnell, Definition 4.27][ODonnell2014]. -/
@[expose] def width (C : Alternating n d) : ℕ := C.layers.width

/-- Give each term (or clause) its own gate. The output reads all these gates. -/
def ofNormalForm (a : Bool) (φ : DNF (Fin n)) (h : ∀ t ∈ φ, (t.map Prod.fst).Nodup) :
    Alternating n 2 :=
  ⟨le_rfl, !a, .step (.bottom a φ.get fun i => h _ (List.get_mem _ i))
    (fun _ => List.finRange φ.length) fun _ => List.nodup_finRange _⟩

variable (φ : DNF (Fin n)) (h : ∀ t ∈ φ, (t.map Prod.fst).Nodup)

/-- A normal form has one interior node per term or clause. -/
@[simp] theorem size_ofNormalForm (a : Bool) : (ofNormalForm a φ h).size = φ.length := by
  simp [size, ofNormalForm, Layers.gates]

/-- The bottom fan-in is precisely the maximum term or clause length. -/
@[simp] theorem width_ofNormalForm (a : Bool) : (ofNormalForm a φ h).width = φ.width := by
  refine eq_of_forall_ge_iff fun w => ?_
  simp only [width, ofNormalForm, Layers.width, Finset.sup_le_iff, Finset.mem_univ,
    true_implies, DNF.width_le_iff, List.forall_mem_iff_get]

/-- AND gates followed by an OR compute the original DNF. -/
@[simp] theorem eval_ofNormalForm_true (x : BitString n) :
    (ofNormalForm true φ h).eval x = φ.eval x := by
  have he := congrArg (fun l => List.any l (Term.eval x)) (List.map_get_finRange φ)
  rw [List.any_map] at he
  exact he

/-- OR gates followed by an AND compute the original CNF. -/
@[simp] theorem eval_ofNormalForm_false (x : BitString n) :
    (ofNormalForm false φ h).eval x = CNF.eval x φ := by
  have he := congrArg (fun l => List.all l (Clause.eval x)) (List.map_get_finRange φ)
  rw [List.all_map] at he
  exact he

-- One negated literal feeds two disjunctions through the same bottom gate.
private example : ∃ C : Alternating 1 3,
    C.size = 3 ∧ C.width = 1 ∧ ∀ x, C.eval x = !x 0 := by
  let L : Layers 1 1 true 1 := .bottom true (fun _ => [(0, false)]) (by simp)
  let M : Layers 1 2 false 2 := .step L (fun _ => [0]) (by simp)
  let C : Alternating 1 3 := ⟨by decide, true, .step M (fun _ => [0, 1]) (by decide)⟩
  exact ⟨C, rfl, by decide +revert, fun x => by
    simp [C, M, L, eval, Layers.eval, Layers.combine]⟩

private def Carries {g : ℕ} {ι : Type} (p : Program signature n g) (u : ι → Wire n g)
    (F : BitString n → ι → Bool) (d : ℕ) : Prop :=
  ∀ i, p.wireDepthsWith andOrCost (u i) ≤ d ∧ ∀ x, p.trace interpretation x (u i) = F x i

private theorem Carries.extend {g : ℕ} {ι : Type} {p : Program signature n g}
    {u : ι → Wire n g} {F : BitString n → ι → Bool} (hu : Carries p u F d)
    (l : Line signature n g) : Carries (p.gate l) (Wire.castSucc ∘ u) F d := by
  intro i
  simpa only [Function.comp_apply, Program.wireDepthsWith_gate_castSucc,
    Program.trace_gate_castSucc] using hu i

-- Keep the old wires accessible while appending a row. This gives each gate all of
-- the preceding layer, with no dependence on gates already emitted in its own layer.
private theorem append_layer {g c : ℕ} {ι : Type} {F : BitString n → ι → Bool}
    {p : Program signature n g} {u : ι → Wire n g} (hu : Carries p u F d)
    (op : Fin m → Op) (src : ∀ j, Fin (op j).arity → ι)
    (hc : ∀ j, andOrCost (op j) = c) :
    ∃ (q : Program signature n (g + m)) (v : ι → Wire n (g + m)) (w : Fin m → Wire n (g + m)),
      q.cost andOrCost = p.cost andOrCost + m * c ∧ Carries q v F d ∧
        Carries q w (fun x j => interpretation (op j) (F x ∘ src j)) (d + c) := by
  induction m with
  | zero => exact ⟨p, u, Fin.elim0, by simp, hu, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨q, v, w, hq, hv, hw⟩ := ih (fun j => op j.castSucc) (fun j => src j.castSucc)
      (fun j => hc j.castSucc)
    let l : Line signature n (g + m) := ⟨op (Fin.last m), v ∘ src (Fin.last m)⟩
    refine ⟨q.gate l, Wire.castSucc ∘ v,
      Fin.lastCases (.gate (Fin.last (g + m))) (Wire.castSucc ∘ w), ?_, hv.extend l, ?_⟩
    · rw [Program.cost_gate, hq, Nat.succ_mul, ← Nat.add_assoc]
      exact congrArg (_ + ·) (hc _)
    intro j
    cases j using Fin.lastCases with
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact hw.extend l i
    | last =>
      simp only [Fin.lastCases_last]
      constructor
      · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        exact Nat.add_le_add (Finset.sup_le fun i _ => (hv (src (Fin.last m) i)).1) (hc _).le
      · intro x
        rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
        exact congrArg (interpretation (op (Fin.last m))) (funext fun i =>
          (hv (src (Fin.last m) i)).2 x)

private def Realized {ι : Type} (F : BitString n → ι → Bool) (d s : ℕ) : Prop :=
  ∃ (p : Program signature n (n + s)) (u : ι → Wire n (n + s)),
    p.cost andOrCost = s ∧ Carries p u F d

private theorem realized_literal : Realized (n := n) Literal.eval 0 0 := by
  have hi : Carries (Program.empty : Program signature n 0) Wire.input (fun x => x) 0 :=
    fun _ => ⟨le_rfl, fun _ => rfl⟩
  have ht := append_layer (m := n) (c := 0) hi (fun _ => .not)
    (fun i _ => i) (fun _ => rfl)
  rw [Nat.zero_add] at ht
  obtain ⟨q, v, w, hq, hv, hw⟩ := ht
  refine ⟨q, fun l => if l.2 then v l.1 else w l.1, by simpa using hq, ?_⟩
  rintro ⟨i, b⟩
  cases b
  · exact ⟨(hw i).1, fun x => by simpa using (hw i).2 x⟩
  · exact ⟨(hv i).1, fun x => by simpa using (hv i).2 x⟩

private theorem Realized.combine {ι : Type} {F : BitString n → ι → Bool} {s : ℕ}
    (hF : Realized F d s) (a : Bool) (src : Fin m → List ι) :
    Realized (fun x j => Layers.combine a (F x) (src j)) (d + 1) (s + m) := by
  obtain ⟨p, u, hp, hu⟩ := hF
  let op := fun j => if a then Op.and (src j).length else Op.or (src j).length
  have ha (j) : (op j).arity = (src j).length := by cases a <;> rfl
  let arg := fun j (i : Fin (op j).arity) => (src j).get (i.cast (ha j))
  obtain ⟨q, _, w, hq, _, hw⟩ := append_layer (c := 1) hu op arg (fun j => by cases a <;> rfl)
  have he : (fun x j => interpretation (op j) (F x ∘ arg j)) =
      (fun x j => Layers.combine a (F x) (src j)) := by
    funext x j
    rw [Bool.eq_iff_iff]
    cases a <;> simp [op, arg, Layers.combine, List.mem_iff_get]
  rw [he] at hw
  unfold Realized
  rw [← Nat.add_assoc]
  exact ⟨q, w, by simpa [hp] using hq, hw⟩

private theorem realized_layers (L : Layers n d a m) : Realized L.eval d L.gates := by
  induction L with
  | bottom a src _ => simpa [Layers.gates, Layers.eval] using realized_literal.combine a src
  | @step d k m a prev src _ ih => exact ih.combine (!a) src

/-- Compile the strict layers to an ordinary unbounded fan-in circuit. Negations
are free in AND/OR depth and cost. The compiler emits one negation for each
input and one gate for the output in addition to the interior gates.
Every shared node is compiled once, even if it has no uses. -/
theorem exists_circuit (C : Alternating n d) :
    ∃ G : Circuit signature n 1, G.Computes interpretation (single C.eval) ∧
      G.program.cost andOrCost = C.size + 1 ∧ G.size = n + C.size + 1 ∧
      G.depthWith andOrCost ≤ d := by
  obtain ⟨p, u, hp, hu⟩ := realized_layers C.layers
  have hg : C.size + 1 = C.layers.gates := Nat.sub_add_cancel C.layers.last_le_gates
  refine ⟨⟨p, u⟩, fun x => funext fun i => ?_, hp.trans hg.symm, ?_,
    (Circuit.depthWith_le_iff _ _).mpr fun j => (hu j).1⟩
  · rw [Subsingleton.elim i 0]
    exact (hu 0).2 x
  · rw [Nat.add_assoc, hg]

end Alternating

end Cslib.Circuits.Boolean.Unbounded
