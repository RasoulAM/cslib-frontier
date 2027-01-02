/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import Mathlib.Order.CompleteLattice.Finset

/-!
# Building circuits over sets of natural numbers gate by gate

Constructions of circuits over sets of natural numbers append gates to a given circuit. This file
provides the bookkeeping for such constructions.

* `Circuit.snoc C g` appends the gate `g`. Earlier values are preserved, well-formedness is
  preserved when `g` only uses existing gates, and the complex counts grow by one exactly when the
  new gate is complex (`complexMulCount_snoc`, `complexAddCount_snoc`).
* `Circuit.Extends C C' m a`: `C'` is a well-formed circuit obtained from `C` by appending gates,
  with at most `m` more complex multiplications and `a` more complex additions.
* `Circuit.HasValue C S`: some gate of `C` computes `S`.
* `Circuit.Buildable C S`: from every extension of `C` without new complex gates one can reach,
  again without complex gates, a circuit with a gate computing `S`. Buildable sets are closed under
  the Boolean operations, translations `S + n`, dilations `n S` and finite unions and
  intersections, and contain all singletons, `∅` and `ℕ`. Several buildable sets can be made
  available in one circuit at once (`Buildable.exists_extends_forall`).

## Main definitions

* `Cslib.SetCircuit.Circuit.snoc`, `Cslib.SetCircuit.Circuit.Extends`,
  `Cslib.SetCircuit.Circuit.HasValue`, `Cslib.SetCircuit.Circuit.Buildable`.

## Main results

* `Cslib.SetCircuit.Circuit.extends_snoc`: appending one gate.
* `Cslib.SetCircuit.Circuit.HasValue.exists_extends_eval`: making a gate the output gate.
* `Cslib.SetCircuit.Circuit.exists_extends_add`, `Cslib.SetCircuit.Circuit.exists_extends_mul`:
  one complex addition or multiplication.
* `Cslib.SetCircuit.Circuit.Buildable.union`, `.inter`, `.compl`, `.translate`, `.dilate`,
  `Cslib.SetCircuit.Circuit.buildable_biUnion`, `Cslib.SetCircuit.Circuit.buildable_biInter`:
  free gadgets.
* `Cslib.SetCircuit.Circuit.Buildable.exists_extends_forall`: finitely many buildable sets at
  once.

## References

* [P. McKenzie and K. W. Wagner, *The complexity of membership problems for circuits over sets of
  natural numbers*][McKenzieWagner2007]
-/

@[expose] public section

namespace Cslib.SetCircuit.Circuit

open scoped Pointwise

/-- The circuit `C` with the gate `g` appended. -/
def snoc (C : Circuit) (g : Gate) : Circuit := ⟨C.gates ++ [g]⟩

/-- Some gate of `C` computes `S`. -/
def HasValue (C : Circuit) (S : Set ℕ) : Prop := ∃ g < C.gates.length, C.values.getD g ∅ = S

/-- `C'` is a well-formed circuit obtained from `C` by appending gates, with at most `m` more
complex multiplications and at most `a` more complex additions than `C`. -/
def Extends (C C' : Circuit) (m a : ℕ) : Prop :=
  C.gates <+: C'.gates ∧ C'.WellFormed ∧ C'.complexMulCount ≤ C.complexMulCount + m ∧
    C'.complexAddCount ≤ C.complexAddCount + a

/-- `S` is buildable from `C`: every extension of `C` without new complex gates extends, again
without new complex gates, to a circuit with a gate computing `S`. -/
def Buildable (C : Circuit) (S : Set ℕ) : Prop :=
  ∀ C', C.Extends C' 0 0 → ∃ C'', C'.Extends C'' 0 0 ∧ C''.HasValue S

end Cslib.SetCircuit.Circuit

end

public section

namespace Cslib.SetCircuit.Circuit

open scoped Pointwise

variable {C C' C'' : Circuit} {g : Gate} {S T : Set ℕ}

/-! ### Appending a gate -/

@[simp] theorem gates_snoc (C : Circuit) (g : Gate) : (C.snoc g).gates = C.gates ++ [g] := rfl

theorem values_snoc' (C : Circuit) (g : Gate) :
    (C.snoc g).values = C.values ++ [g.eval C.values] := values_snoc C.gates g

/-- The value of the appended gate. -/
theorem getD_values_snoc_length (C : Circuit) (g : Gate) :
    (C.snoc g).values.getD C.gates.length ∅ = g.eval C.values := by
  rw [values_snoc', List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- Earlier values survive appending a gate. -/
theorem getD_values_snoc_of_lt (g : Gate) {i : ℕ} (hi : i < C.gates.length) :
    (C.snoc g).values.getD i ∅ = C.values.getD i ∅ :=
  getD_values_append C.gates [g] hi

theorem isInputAt_snoc_of_lt (g : Gate) {i : ℕ} (hi : i < C.gates.length) :
    (C.snoc g).IsInputAt i = C.IsInputAt i := by
  simp [IsInputAt, List.getElem?_append_left hi]

@[simp] theorem isInputAt_snoc_const (C : Circuit) (n : ℕ) :
    (C.snoc (.const n)).IsInputAt C.gates.length = true := by
  simp [IsInputAt]

/-- In a well-formed circuit, every predecessor of a gate is a gate of the circuit. -/
theorem WellFormed.preds_lt (hC : C.WellFormed) {g : Gate} (hg : g ∈ C.gates) :
    ∀ i ∈ g.preds, i < C.gates.length := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hg
  exact fun i hi => (hC.2 k hk i hi).trans hk

private theorem countP_isComplexMul_snoc (hC : C.WellFormed) (g : Gate) :
    C.gates.countP (C.snoc g).isComplexMul = C.gates.countP C.isComplexMul := by
  refine List.countP_congr fun x hx => ?_
  have h := hC.preds_lt hx
  cases x <;> simp_all [isComplexMul, Gate.preds, isInputAt_snoc_of_lt]

private theorem countP_isComplexAdd_snoc (hC : C.WellFormed) (g : Gate) :
    C.gates.countP (C.snoc g).isComplexAdd = C.gates.countP C.isComplexAdd := by
  refine List.countP_congr fun x hx => ?_
  have h := hC.preds_lt hx
  cases x <;> simp_all [isComplexAdd, Gate.preds, isInputAt_snoc_of_lt]

/-- Appending a gate adds one to the complex multiplication count exactly when the new gate is a
complex multiplication. -/
theorem complexMulCount_snoc (hC : C.WellFormed) (g : Gate) :
    (C.snoc g).complexMulCount =
      C.complexMulCount + if (C.snoc g).isComplexMul g then 1 else 0 := by
  simp only [complexMulCount, gates_snoc, List.countP_append, countP_isComplexMul_snoc hC,
    List.countP_singleton]

/-- Appending a gate adds one to the complex addition count exactly when the new gate is a
complex addition. -/
theorem complexAddCount_snoc (hC : C.WellFormed) (g : Gate) :
    (C.snoc g).complexAddCount =
      C.complexAddCount + if (C.snoc g).isComplexAdd g then 1 else 0 := by
  simp only [complexAddCount, gates_snoc, List.countP_append, countP_isComplexAdd_snoc hC,
    List.countP_singleton]

/-- Appending a gate whose predecessors exist preserves well-formedness. -/
theorem WellFormed.snoc (hC : C.WellFormed) (hg : ∀ i ∈ g.preds, i < C.gates.length) :
    (C.snoc g).WellFormed := by
  refine ⟨by simp, fun k hk i hi => ?_⟩
  simp only [gates_snoc, List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · simp only [gates_snoc, List.getElem_append_left hk] at hi
    exact hC.2 k hk i hi
  · simp only [gates_snoc, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_singleton] at hi
    exact hg i hi

/-! ### Extensions -/

theorem Extends.refl (hC : C.WellFormed) : C.Extends C 0 0 :=
  ⟨List.prefix_refl _, hC, by simp, by simp⟩

theorem Extends.wellFormed {m a : ℕ} (h : C.Extends C' m a) : C'.WellFormed := h.2.1

theorem Extends.prefix {m a : ℕ} (h : C.Extends C' m a) : C.gates <+: C'.gates := h.1

theorem Extends.trans {m a m' a' : ℕ} (h : C.Extends C' m a) (h' : C'.Extends C'' m' a') :
    C.Extends C'' (m + m') (a + a') :=
  ⟨h.1.trans h'.1, h'.2.1, by have := h.2.2.1; have := h'.2.2.1; omega,
    by have := h.2.2.2; have := h'.2.2.2; omega⟩

theorem Extends.trans_free {m a : ℕ} (h : C.Extends C' 0 0) (h' : C'.Extends C'' m a) :
    C.Extends C'' m a := by
  simpa using h.trans h'

theorem Extends.mono {m a m' a' : ℕ} (h : C.Extends C' m a) (hm : m ≤ m') (ha : a ≤ a') :
    C.Extends C' m' a' :=
  ⟨h.1, h.2.1, h.2.2.1.trans (by omega), h.2.2.2.trans (by omega)⟩

/-- Appending one gate whose predecessors exist. -/
theorem extends_snoc (hC : C.WellFormed) (hg : ∀ i ∈ g.preds, i < C.gates.length) :
    C.Extends (C.snoc g) (if (C.snoc g).isComplexMul g then 1 else 0)
      (if (C.snoc g).isComplexAdd g then 1 else 0) :=
  ⟨List.prefix_append _ _, hC.snoc hg, (complexMulCount_snoc hC g).le,
    (complexAddCount_snoc hC g).le⟩

/-- Appending one gate that is neither a complex addition nor a complex multiplication. -/
theorem extends_snoc_free (hC : C.WellFormed) (hg : ∀ i ∈ g.preds, i < C.gates.length)
    (hm : (C.snoc g).isComplexMul g = false) (ha : (C.snoc g).isComplexAdd g = false) :
    C.Extends (C.snoc g) 0 0 := by
  simpa [hm, ha] using extends_snoc hC hg

/-! ### Values -/

theorem hasValue_snoc (C : Circuit) (g : Gate) : (C.snoc g).HasValue (g.eval C.values) :=
  ⟨C.gates.length, by simp, getD_values_snoc_length C g⟩

theorem HasValue.mono (h : C.gates <+: C'.gates) (hS : C.HasValue S) : C'.HasValue S := by
  obtain ⟨i, hi, hiS⟩ := hS
  obtain ⟨gs⟩ := C
  obtain ⟨gs'⟩ := C'
  obtain ⟨hs, rfl⟩ := h
  exact ⟨i, by
    have : i < gs.length := hi
    change i < (gs ++ hs).length; simp only [List.length_append]; omega, by
    rw [getD_values_append gs hs hi]; exact hiS⟩

/-! ### Single gates -/

private theorem exists_free_snoc (hC : C.WellFormed) (g : Gate)
    (hg : ∀ i ∈ g.preds, i < C.gates.length)
    (hm : (C.snoc g).isComplexMul g = false) (ha : (C.snoc g).isComplexAdd g = false) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue (g.eval C.values) :=
  ⟨_, extends_snoc_free hC hg hm ha, hasValue_snoc C g⟩

theorem exists_extends_const (hC : C.WellFormed) (n : ℕ) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue {n} :=
  exists_free_snoc hC (.const n) (by simp [Gate.preds]) rfl rfl

theorem exists_extends_union (hC : C.WellFormed) (hS : C.HasValue S) (hT : C.HasValue T) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue (S ∪ T) := by
  obtain ⟨i, hi, rfl⟩ := hS
  obtain ⟨j, hj, rfl⟩ := hT
  exact exists_free_snoc hC (.union i j) (by simp [Gate.preds, hi, hj]) rfl rfl

theorem exists_extends_inter (hC : C.WellFormed) (hS : C.HasValue S) (hT : C.HasValue T) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue (S ∩ T) := by
  obtain ⟨i, hi, rfl⟩ := hS
  obtain ⟨j, hj, rfl⟩ := hT
  exact exists_free_snoc hC (.inter i j) (by simp [Gate.preds, hi, hj]) rfl rfl

theorem exists_extends_compl (hC : C.WellFormed) (hS : C.HasValue S) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue Sᶜ := by
  obtain ⟨i, hi, rfl⟩ := hS
  exact exists_free_snoc hC (.compl i) (by simp [Gate.preds, hi]) rfl rfl

/-- One addition gate, complex or not. -/
theorem exists_extends_add (hC : C.WellFormed) (hS : C.HasValue S) (hT : C.HasValue T) :
    ∃ C', C.Extends C' 0 1 ∧ C'.HasValue (S + T) := by
  obtain ⟨i, hi, rfl⟩ := hS
  obtain ⟨j, hj, rfl⟩ := hT
  refine ⟨_, (extends_snoc (g := .add i j) hC (by simp [Gate.preds, hi, hj])).mono
    (by simp [isComplexMul]) (by split <;> omega), hasValue_snoc C _⟩

/-- One multiplication gate, complex or not. -/
theorem exists_extends_mul (hC : C.WellFormed) (hS : C.HasValue S) (hT : C.HasValue T) :
    ∃ C', C.Extends C' 1 0 ∧ C'.HasValue (S * T) := by
  obtain ⟨i, hi, rfl⟩ := hS
  obtain ⟨j, hj, rfl⟩ := hT
  refine ⟨_, (extends_snoc (g := .mul i j) hC (by simp [Gate.preds, hi, hj])).mono
    (by split <;> omega) (by simp [isComplexAdd]), hasValue_snoc C _⟩

/-- Appending the input gate `{n}` and then a binary gate `op i ℓ`, reading the gate `i` and that
input gate `ℓ`, is free when `op` is not complex once one predecessor is an input gate: this covers
addition and multiplication. -/
private theorem exists_extends_op_const {op : ℕ → ℕ → Gate} {f : Set ℕ → Set ℕ → Set ℕ}
    (hpreds : ∀ i j, (op i j).preds = [i, j])
    (heval : ∀ vals i j, (op i j).eval vals = f (vals.getD i ∅) (vals.getD j ∅))
    (hfree : ∀ (D : Circuit) i j, D.IsInputAt j →
      D.isComplexMul (op i j) = false ∧ D.isComplexAdd (op i j) = false)
    (hC : C.WellFormed) (hS : C.HasValue S) (n : ℕ) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue (f S {n}) := by
  obtain ⟨i, hi, rfl⟩ := hS
  set C₁ := C.snoc (.const n)
  have h₁ : C.Extends C₁ 0 0 := extends_snoc_free hC (by simp [Gate.preds]) rfl rfl
  have hl : C₁.gates.length = C.gates.length + 1 := by simp [C₁]
  have hpred : ∀ x ∈ (op i C.gates.length).preds, x < C₁.gates.length := by
    rw [hpreds, hl]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hinput : (C₁.snoc (op i C.gates.length)).IsInputAt C.gates.length := by
    simp [isInputAt_snoc_of_lt _ (show C.gates.length < C₁.gates.length by omega), C₁]
  obtain ⟨hm, ha⟩ := hfree _ i _ hinput
  have h₂ : C₁.Extends (C₁.snoc (op i C.gates.length)) 0 0 :=
    extends_snoc_free h₁.wellFormed hpred hm ha
  refine ⟨_, h₁.trans_free h₂, ?_⟩
  convert hasValue_snoc C₁ (op i C.gates.length) using 1
  rw [heval, getD_values_snoc_of_lt _ hi, getD_values_snoc_length]
  rfl

/-- A translation `S + n` by an input gate is free. -/
theorem exists_extends_translate (hC : C.WellFormed) (hS : C.HasValue S) (n : ℕ) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue ((· + n) '' S) := by
  simpa [Set.add_singleton] using exists_extends_op_const (op := .add) (f := (· + ·))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ h => by simp [isComplexMul, isComplexAdd, h])
    hC hS n

/-- A dilation `n S` by an input gate is free. -/
theorem exists_extends_dilate (hC : C.WellFormed) (hS : C.HasValue S) (n : ℕ) :
    ∃ C', C.Extends C' 0 0 ∧ C'.HasValue ((n * ·) '' S) := by
  simpa [mul_comm S, Set.singleton_mul] using exists_extends_op_const (op := .mul)
    (f := (· * ·)) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ h => by simp [isComplexMul, isComplexAdd, h]) hC hS n

/-- A gate computing `S` can be made the output gate. -/
theorem HasValue.exists_extends_eval (hC : C.WellFormed) (hS : C.HasValue S) :
    ∃ C', C.Extends C' 0 0 ∧ C'.eval = S := by
  obtain ⟨i, hi, rfl⟩ := hS
  refine ⟨_, extends_snoc_free (g := .union i i) hC (by simp [Gate.preds, hi]) rfl rfl, ?_⟩
  change (⟨C.gates ++ [.union i i]⟩ : Circuit).eval = _
  rw [eval_snoc]
  simp [Gate.eval]

/-! ### Buildable sets -/

theorem HasValue.buildable (h : C.HasValue S) : C.Buildable S :=
  fun C' hC' => ⟨C', Extends.refl hC'.wellFormed, h.mono hC'.prefix⟩

theorem Buildable.of_extends (h : C.Extends C' 0 0) (hS : C.Buildable S) : C'.Buildable S :=
  fun C'' hC'' => hS C'' (h.trans_free hC'')

/-- Build `S`, then use it. -/
theorem Buildable.bind (hS : C.Buildable S)
    (h : ∀ C', C.Extends C' 0 0 → C'.HasValue S → C'.Buildable T) : C.Buildable T := by
  intro C' hC'
  obtain ⟨C₁, h₁, hS₁⟩ := hS C' hC'
  obtain ⟨C₂, h₂, hT₂⟩ := h C₁ (hC'.trans_free h₁) hS₁ C₁ (Extends.refl h₁.wellFormed)
  exact ⟨C₂, h₁.trans_free h₂, hT₂⟩

/-- A set obtained by one free step from a set available in any well-formed circuit. -/
theorem Buildable.step (hS : C.Buildable S)
    (h : ∀ C' : Circuit, C'.WellFormed → C'.HasValue S →
      ∃ C'', C'.Extends C'' 0 0 ∧ C''.HasValue T) :
    C.Buildable T :=
  hS.bind fun _ _ hS' C'' hC'' => h C'' hC''.wellFormed (hS'.mono hC''.prefix)

/-- A set obtained by one free step from two sets available in any well-formed circuit. -/
theorem Buildable.step₂ {R : Set ℕ} (hS : C.Buildable S) (hT : C.Buildable T)
    (h : ∀ C' : Circuit, C'.WellFormed → C'.HasValue S → C'.HasValue T →
      ∃ C'', C'.Extends C'' 0 0 ∧ C''.HasValue R) :
    C.Buildable R :=
  hS.bind fun _ h₁ hS₁ => (hT.of_extends h₁).bind fun _ h₂ hT₂ C₃ hC₃ =>
    h C₃ hC₃.wellFormed (hS₁.mono (h₂.prefix.trans hC₃.prefix)) (hT₂.mono hC₃.prefix)

theorem buildable_singleton (C : Circuit) (n : ℕ) : C.Buildable {n} :=
  fun _ hC' => exists_extends_const hC'.wellFormed n

theorem Buildable.union (hS : C.Buildable S) (hT : C.Buildable T) : C.Buildable (S ∪ T) :=
  hS.step₂ hT fun _ hC => exists_extends_union hC

theorem Buildable.inter (hS : C.Buildable S) (hT : C.Buildable T) : C.Buildable (S ∩ T) :=
  hS.step₂ hT fun _ hC => exists_extends_inter hC

theorem Buildable.compl (hS : C.Buildable S) : C.Buildable Sᶜ :=
  hS.step fun _ hC => exists_extends_compl hC

theorem Buildable.diff (hS : C.Buildable S) (hT : C.Buildable T) : C.Buildable (S \ T) :=
  hS.inter hT.compl

/-- Translation by an input gate. -/
theorem Buildable.translate (hS : C.Buildable S) (n : ℕ) : C.Buildable ((· + n) '' S) :=
  hS.step fun _ hC hS' => exists_extends_translate hC hS' n

/-- Dilation by an input gate. -/
theorem Buildable.dilate (hS : C.Buildable S) (n : ℕ) : C.Buildable ((n * ·) '' S) :=
  hS.step fun _ hC hS' => exists_extends_dilate hC hS' n

/-- `∅ = {0} ∩ {1}`. -/
theorem buildable_empty (C : Circuit) : C.Buildable ∅ := by
  simpa using (buildable_singleton C 0).inter (buildable_singleton C 1)

/-- `ℕ = (ℕ \ ({0} ∩ {1}))`. -/
theorem buildable_univ (C : Circuit) : C.Buildable Set.univ := by
  simpa using (buildable_empty C).compl

theorem buildable_biUnion {ι : Type*} (s : Finset ι) {S : ι → Set ℕ}
    (h : ∀ i ∈ s, C.Buildable (S i)) : C.Buildable (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using buildable_empty C
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp [hi]))

theorem buildable_biInter {ι : Type*} (s : Finset ι) {S : ι → Set ℕ}
    (h : ∀ i ∈ s, C.Buildable (S i)) : C.Buildable (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using buildable_univ C
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (by simp)).inter (ih fun i hi => h i (by simp [hi]))

theorem buildable_iUnion {ι : Type*} [Finite ι] {S : ι → Set ℕ}
    (h : ∀ i, C.Buildable (S i)) : C.Buildable (⋃ i, S i) := by
  have := Fintype.ofFinite ι
  simpa using buildable_biUnion Finset.univ (S := S) fun i _ => h i

/-- Finitely many buildable sets are available at once in one extension. -/
theorem Buildable.exists_extends_forall {ι : Type*} (s : Finset ι) {S : ι → Set ℕ}
    (h : ∀ i ∈ s, C.Buildable (S i)) (hC' : C.Extends C' 0 0) :
    ∃ C'', C'.Extends C'' 0 0 ∧ ∀ i ∈ s, C''.HasValue (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C', Extends.refl hC'.wellFormed, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C₁, h₁, hs⟩ := ih fun i hi => h i (by simp [hi])
    obtain ⟨C₂, h₂, ha'⟩ := h a (by simp) C₁ (hC'.trans_free h₁)
    refine ⟨C₂, h₁.trans_free h₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha'
    · exact (hs i hi).mono h₂.prefix

end Cslib.SetCircuit.Circuit
