/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.Encoded
import CslibFrontier.Computability.Circuit.Boolean.FirstOrder.FiniteVariable
import CslibFrontier.Logics.SecondOrder.Encoding
import Mathlib.Tactic.FinCases

/-!
# Tests for first-order circuit compilation

Ordinary-`import` client checks (no `import all`, zero `native_decide`, zero `sorry`) covering:
1. Concrete evaluation of compiled `FO^2[arb]` circuits on `n = 2`, plus a variable-reusing
   `FO^2[arb]` chain formula (`v = 2`, quantifier depth `4`, `v < formulaSize`) evaluated on
   concrete `n = 4` inputs, verifying exact truth values and that the DAG circuit size obeys the
   `O_φ(n ^ 2)` bound and strictly beats the tree-compiler bound `(n + 2) ^ foSize`.
2. Concrete `FO^3` triangle (`cliqueFormula 3`) evaluation on `K₃`, `P₃`, `C₄`, and `C₄` with a
   diagonal, plus `exists_circuit_computes_clique` instantiation.
3. `FO^2[arb]` graph compilation with an arbitrary non-monotone numerical relation (vertex-index
   parity), exercising `exists_circuit_graphExpansion_computes`, `exists_circuit_sum_arb`, and
   `exists_circuit_realize_structure` with accepting and rejecting witnesses.
4. Boundary cases `n = 0` and `v = 0`.
5. Raw input tables, including a nullary flag, a directed edge and a bad header.
-/

set_option linter.privateModule false

open FirstOrder Language
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ModelChecking (SpecMatches)
open Cslib.Circuits.Boolean.ModelChecking.FiniteVariable
open Cslib.Logic.FO (Atom atomsOf)
open Cslib.Logic.FO.FiniteVariable (GenFormula)
open Cslib.BitString.Graph (edgeCount graph)

namespace CslibFrontierTests.Computability.Circuit.Boolean.FirstOrder.FiniteVariable

/-! ### 1. Variable-reusing `FO^2[arb]` chain formula (`v = 2 < formulaSize`) -/

private inductive MarkOrdRel : ℕ → Type
  | mark : MarkOrdRel 1
  | lt : MarkOrdRel 2
  deriving DecidableEq

private abbrev markOrdLang : Language where
  Functions _ := Empty
  Relations := MarkOrdRel

private instance : markOrdLang.IsRelational := fun _ => inferInstance

/-- Computable atom specification: `mark` reads input bit `t 0`, while built-in `lt` is
hard-wired to the strict order `<` on `Fin n`. -/
private def markOrdSpec (n : ℕ) : Atom markOrdLang n → Fin n ⊕ Bool
  | ⟨⟨_, .mark⟩, t⟩ => .inl (t 0)
  | ⟨⟨_, .lt⟩, t⟩ => .inr (decide (t 0 < t 1))

@[instance_reducible]
private def markOrdStruct {n : ℕ} (x : Fin n → Bool) : markOrdLang.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap
    | .mark, t => x (t 0) = true
    | .lt, t => t 0 < t 1

private theorem specMatches_markOrdSpec {n : ℕ} (x : Fin n → Bool) :
    letI : markOrdLang.Structure (Fin n) := markOrdStruct x
    SpecMatches (markOrdSpec n) x := by
  let : markOrdLang.Structure (Fin n) := markOrdStruct x
  intro l R t
  cases R with
  | mark => exact Iff.rfl
  | lt => simp only [markOrdSpec, decide_eq_true_iff]; rfl

private def mkAnd {L : Language} {v : ℕ}
    (φ ψ : Cslib.Logic.FO.FiniteVariable.Formula L v) :
    Cslib.Logic.FO.FiniteVariable.Formula L v :=
  .imp (.imp φ (.imp ψ .falsum)) .falsum

private theorem realize_mkAnd {L : Language} {v : ℕ} {M : Type*} [L.Structure M]
    (φ ψ : Cslib.Logic.FO.FiniteVariable.Formula L v) (a : Fin v → M) :
    (mkAnd φ ψ).Realize a ↔ φ.Realize a ∧ ψ.Realize a := by
  simp only [mkAnd, GenFormula.realize_imp, GenFormula.realize_falsum, imp_false, not_imp, not_not]

private def markAtom (i : Fin 2) : Cslib.Logic.FO.FiniteVariable.Formula markOrdLang 2 :=
  .rel MarkOrdRel.mark ![i]

private def ltAtom (i j : Fin 2) : Cslib.Logic.FO.FiniteVariable.Formula markOrdLang 2 :=
  .rel MarkOrdRel.lt ![i, j]

private theorem realize_markAtom {n : ℕ} (x : Fin n → Bool) (i : Fin 2) (a : Fin 2 → Fin n) :
    (letI := markOrdStruct x; (markAtom i).Realize a) ↔ x (a i) = true := by
  let := markOrdStruct x
  rw [markAtom, GenFormula.realize_rel]
  exact Iff.rfl

private theorem realize_ltAtom {n : ℕ} (x : Fin n → Bool) (i j : Fin 2) (a : Fin 2 → Fin n) :
    (letI := markOrdStruct x; (ltAtom i j).Realize a) ↔ a i < a j := by
  let := markOrdStruct x
  rw [ltAtom, GenFormula.realize_rel]
  exact Iff.rfl

/-- Strictly increasing chain of `m + 1` marked elements starting at `xᵢ`, reusing just 2
variables (`0` and `1`). -/
private def markedChain : ℕ → Fin 2 → Cslib.Logic.FO.FiniteVariable.Formula markOrdLang 2
  | 0, i => markAtom i
  | m + 1, i =>
      mkAnd (markAtom i) (.quant .ex (i + 1) (mkAnd (ltAtom i (i + 1)) (markedChain m (i + 1))))

/-- `FO^2[arb]` sentence asserting the existence of 4 marked elements (`x₀ < x₁ < x₂ < x₃`),
with quantifier rank `4` using only `v = 2` variables. -/
private def hasFourMarked : Cslib.Logic.FO.FiniteVariable.Formula markOrdLang 2 :=
  .quant .ex 0 (markedChain 3 0)

private def hasFourMarkedCircuit (n : ℕ) (hn : 0 < n) : Circuit Unbounded.signature n 1 :=
  toCircuit (markOrdSpec n) hasFourMarked fun _ => ⟨0, hn⟩

-- Concrete evaluation of a small compiled `FO^2[arb]` formula (`∃ x₀, mark x₀`) via public API.
private def hasOneMarked : Cslib.Logic.FO.FiniteVariable.Formula markOrdLang 2 :=
  .quant .ex 0 (markAtom 0)

example :
    (toCircuit (markOrdSpec 2) hasOneMarked fun _ => 0).eval Unbounded.interpretation
      ![false, true] 0 = true ∧
    (toCircuit (markOrdSpec 2) hasOneMarked fun _ => 0).eval Unbounded.interpretation
      ![false, false] 0 = false := by
  refine ⟨?_, ?_⟩
  · let : markOrdLang.Structure (Fin 2) := markOrdStruct ![false, true]
    rw [eval_toCircuit (specMatches_markOrdSpec _), hasOneMarked, GenFormula.realize_quant,
      Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
    exact ⟨1, (realize_markAtom ![false, true] 0 _).2 (by decide)⟩
  · let : markOrdLang.Structure (Fin 2) := markOrdStruct ![false, false]
    rw [Bool.eq_false_iff, ne_eq, eval_toCircuit (specMatches_markOrdSpec _), hasOneMarked,
      GenFormula.realize_quant, Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
    rintro ⟨c, hc⟩
    have hc' := (realize_markAtom ![false, false] 0 _).1 hc
    simp only [Function.update_self] at hc'
    fin_cases c <;> exact Bool.false_ne_true hc'

private theorem realize_markedChain {n : ℕ} (x : Fin n → Bool) :
    ∀ (m : ℕ) (i : Fin 2) (a : Fin 2 → Fin n),
      (letI := markOrdStruct x; (markedChain m i).Realize a) ↔
        ∃ f : Fin (m + 1) → Fin n, f 0 = a i ∧
          (∀ j : Fin (m + 1), x (f j) = true) ∧
          (∀ j : Fin m, f j.castSucc < f j.succ)
  | 0, i, a => by
    let := markOrdStruct x
    rw [markedChain, realize_markAtom]
    constructor
    · intro hx
      exact ⟨fun _ => a i, rfl, fun _ => hx, fun j => j.elim0⟩
    · rintro ⟨f, hf0, hfx, -⟩
      rw [← hf0]
      exact hfx 0
  | m + 1, i, a => by
    let := markOrdStruct x
    have hne : i + 1 ≠ i := by revert i; decide
    simp only [markedChain, realize_mkAnd, realize_markAtom, realize_ltAtom,
      GenFormula.realize_quant, Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex,
      realize_markedChain x m, Function.update_self, Function.update_of_ne hne.symm]
    constructor
    · rintro ⟨hi, c, hlt, f, hf0, hfx, hstep⟩
      refine ⟨Fin.cons (a i) f, Fin.cons_zero _ _, Fin.forall_fin_succ.2 ⟨hi, hfx⟩,
        Fin.forall_fin_succ.2 ⟨?_, hstep⟩⟩
      change a i < (Fin.cons (a i) f : Fin (m + 2) → Fin n) (Fin.succ 0)
      rw [Fin.cons_succ, hf0]
      exact hlt
    · rintro ⟨f, hf0, hfx, hstep⟩
      refine ⟨hf0 ▸ hfx 0, f 1, ?_, fun j => f j.succ, rfl, fun j => hfx j.succ,
        fun j => hstep j.succ⟩
      rw [← hf0]
      exact hstep 0

private theorem eval_hasFourMarkedCircuit_4 (x : Fin 4 → Bool) :
    (hasFourMarkedCircuit 4 (by decide)).eval Unbounded.interpretation x 0 = true ↔
      ∀ j : Fin 4, x j = true := by
  let := markOrdStruct x
  rw [hasFourMarkedCircuit, eval_toCircuit (specMatches_markOrdSpec x), hasFourMarked,
    GenFormula.realize_quant, Cslib.Logic.FO.FiniteVariable.ExistentialQuant.eval_ex]
  simp only [realize_markedChain x 3, Function.update_self]
  constructor
  · rintro ⟨c, f, -, hfx, hstep⟩
    have h01 : (f 0).val < (f 1).val := hstep 0
    have h12 : (f 1).val < (f 2).val := hstep 1
    have h23 : (f 2).val < (f 3).val := hstep 2
    have h0 : f 0 = 0 := Fin.ext (by omega)
    have h1 : f 1 = 1 := Fin.ext (by omega)
    have h2 : f 2 = 2 := Fin.ext (by omega)
    have h3 : f 3 = 3 := Fin.ext (by omega)
    intro j
    fin_cases j
    · change x 0 = true; rw [← h0]; exact hfx 0
    · change x 1 = true; rw [← h1]; exact hfx 1
    · change x 2 = true; rw [← h2]; exact hfx 2
    · change x 3 = true; rw [← h3]; exact hfx 3
  · intro hall
    exact ⟨0, id, rfl, hall, fun j => by fin_cases j <;> decide⟩

-- Concrete `n = 4` evaluation of `hasFourMarkedCircuit`: accepts iff all 4 elements are marked.
example :
    (hasFourMarkedCircuit 4 (by decide)).eval Unbounded.interpretation
      ![true, true, true, true] 0 = true ∧
    (hasFourMarkedCircuit 4 (by decide)).eval Unbounded.interpretation
      ![true, false, true, true] 0 = false ∧
    (hasFourMarkedCircuit 4 (by decide)).eval Unbounded.interpretation
      ![false, true, true, true] 0 = false ∧
    (hasFourMarkedCircuit 4 (by decide)).eval Unbounded.interpretation
      ![true, true, true, false] 0 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_hasFourMarkedCircuit_4]; decide
  · rw [Bool.eq_false_iff, ne_eq, eval_hasFourMarkedCircuit_4]; decide
  · rw [Bool.eq_false_iff, ne_eq, eval_hasFourMarkedCircuit_4]; decide
  · rw [Bool.eq_false_iff, ne_eq, eval_hasFourMarkedCircuit_4]; decide

-- Variable-exponent size bound strictly beats the tree-compiler bound `(n + 2) ^ foSize`:
-- `v = 2 < formulaSize hasFourMarked`, and the compiled DAG circuit has size `O(4 ^ 2)`.
example :
    2 < formulaSize hasFourMarked ∧
    (hasFourMarkedCircuit 4 (by decide)).size ≤ 2 * formulaSize hasFourMarked * 4 ^ 2 ∧
    (hasFourMarkedCircuit 4 (by decide)).size < (4 + 2) ^ formulaSize hasFourMarked ∧
    (hasFourMarkedCircuit 4 (by decide)).depth ≤ formulaDepth hasFourMarked ∧
    (hasFourMarkedCircuit 4 (by decide)).depthWith Unbounded.andOrCost ≤
      andOrDepth hasFourMarked := by
  refine ⟨by decide, size_toCircuit_le _ _ _, ?_, depth_toCircuit_le _ _ _,
    depthWith_andOrCost_toCircuit_le _ _ _⟩
  have hsize := size_toCircuit_le (markOrdSpec 4) hasFourMarked fun _ => (0 : Fin 4)
  have hlt : 2 * formulaSize hasFourMarked * 4 ^ 2 < (4 + 2) ^ formulaSize hasFourMarked := by
    decide
  exact lt_of_le_of_lt hsize hlt

/-! ### 2. Concrete `FO^3` triangle (`cliqueFormula 3`) witnesses on `n = 3` and `n = 4` -/

/-- Edge index on `Fin 3` (`(0,1) ↦ 0`, `(0,2) ↦ 1`, `(1,2) ↦ 2`). -/
private def edgeIdx3 (u v : Fin 3) : Option (Fin 3) :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 1, 2 | 2, 1 => some 2
  | _, _ => none

private theorem edgeIdx3_symm (u v : Fin 3) : edgeIdx3 u v = edgeIdx3 v u := by
  revert u v
  decide

private theorem edgeIdx3_self (u : Fin 3) : edgeIdx3 u u = none := by
  revert u
  decide

private def edgeSpec3 : Atom Language.graph 3 → Fin 3 ⊕ Bool
  | ⟨⟨_, .adj⟩, t⟩ =>
      match edgeIdx3 (t 0) (t 1) with
      | some i => .inl i
      | none => .inr false

private def graph3 (x : Fin 3 → Bool) : SimpleGraph (Fin 3) where
  Adj u v := (edgeIdx3 u v).any x = true
  symm := ⟨fun u v h => by rwa [edgeIdx3_symm v u]⟩
  loopless := ⟨fun u => by
    simp only [edgeIdx3_self, Option.any_none, Bool.false_eq_true, not_false_eq_true]⟩

private theorem specMatches_edgeSpec3 (x : Fin 3 → Bool) :
    letI : Language.graph.Structure (Fin 3) := (graph3 x).structure
    SpecMatches edgeSpec3 x := by
  let : Language.graph.Structure (Fin 3) := (graph3 x).structure
  intro l R t
  cases R
  change (graph3 x).Adj (t 0) (t 1) ↔ _
  dsimp only [graph3, edgeSpec3]
  cases edgeIdx3 (t 0) (t 1) <;> simp

/-- Edge index on `Fin 4` (`6` edges in lexicographic order). -/
private def edgeIdx4 (u v : Fin 4) : Option (Fin 6) :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 0, 3 | 3, 0 => some 2
  | 1, 2 | 2, 1 => some 3
  | 1, 3 | 3, 1 => some 4
  | 2, 3 | 3, 2 => some 5
  | _, _ => none

private theorem edgeIdx4_symm (u v : Fin 4) : edgeIdx4 u v = edgeIdx4 v u := by
  revert u v
  decide

private theorem edgeIdx4_self (u : Fin 4) : edgeIdx4 u u = none := by
  revert u
  decide

private def edgeSpec4 : Atom Language.graph 4 → Fin 6 ⊕ Bool
  | ⟨⟨_, .adj⟩, t⟩ =>
      match edgeIdx4 (t 0) (t 1) with
      | some i => .inl i
      | none => .inr false

private def graph4 (x : Fin 6 → Bool) : SimpleGraph (Fin 4) where
  Adj u v := (edgeIdx4 u v).any x = true
  symm := ⟨fun u v h => by rwa [edgeIdx4_symm v u]⟩
  loopless := ⟨fun u => by
    simp only [edgeIdx4_self, Option.any_none, Bool.false_eq_true, not_false_eq_true]⟩

private theorem specMatches_edgeSpec4 (x : Fin 6 → Bool) :
    letI : Language.graph.Structure (Fin 4) := (graph4 x).structure
    SpecMatches edgeSpec4 x := by
  let : Language.graph.Structure (Fin 4) := (graph4 x).structure
  intro l R t
  cases R
  change (graph4 x).Adj (t 0) (t 1) ↔ _
  dsimp only [graph4, edgeSpec4]
  cases edgeIdx4 (t 0) (t 1) <;> simp

private def triangleCircuit3 : Circuit Unbounded.signature 3 1 :=
  toCircuit edgeSpec3 (cliqueFormula 3) fun _ => 0

private def triangleCircuit4 : Circuit Unbounded.signature 6 1 :=
  toCircuit edgeSpec4 (cliqueFormula 3) fun _ => 0

-- On 3 vertices: `K₃` accepts, while `P₃` and the empty graph reject.
example :
    triangleCircuit3.eval Unbounded.interpretation ![true, true, true] 0 = true ∧
    triangleCircuit3.eval Unbounded.interpretation ![true, true, false] 0 = false ∧
    triangleCircuit3.eval Unbounded.interpretation ![false, false, false] 0 = false := by
  have hev (x : Fin 3 → Bool) :
      triangleCircuit3.eval Unbounded.interpretation x 0 = true ↔
        ∃ s : Finset (Fin 3), (graph3 x).IsNClique 3 s := by
    let : Language.graph.Structure (Fin 3) := (graph3 x).structure
    exact (eval_toCircuit (specMatches_edgeSpec3 x) (cliqueFormula 3) fun _ => 0).trans
      (realize_cliqueFormula_iff (graph3 x) 3 fun _ => 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hev]
    refine ⟨Finset.univ, fun u _ v _ huv => ?_, by decide⟩
    change (edgeIdx3 u v).any ![true, true, true] = true
    revert u v huv
    decide
  · rw [Bool.eq_false_iff, ne_eq, hev]
    rintro ⟨s, hcl, hcard⟩
    have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
    have h12 := hcl (hsu ▸ Finset.mem_univ (1 : Fin 3)) (hsu ▸ Finset.mem_univ (2 : Fin 3))
      (by decide)
    exact Bool.false_ne_true h12
  · rw [Bool.eq_false_iff, ne_eq, hev]
    rintro ⟨s, hcl, hcard⟩
    have hsu : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard)
    have h01 := hcl (hsu ▸ Finset.mem_univ (0 : Fin 3)) (hsu ▸ Finset.mem_univ (1 : Fin 3))
      (by decide)
    exact Bool.false_ne_true h01

-- On 4 vertices: `C₄` (`0-1-2-3-0`, no triangle) rejects; adding diagonal `(0,2)` accepts.
example :
    triangleCircuit4.eval Unbounded.interpretation
      ![true, false, true, true, false, true] 0 = false ∧
    triangleCircuit4.eval Unbounded.interpretation
      ![true, true, true, true, false, true] 0 = true := by
  have hev (x : Fin 6 → Bool) :
      triangleCircuit4.eval Unbounded.interpretation x 0 = true ↔
        ∃ s : Finset (Fin 4), (graph4 x).IsNClique 3 s := by
    let : Language.graph.Structure (Fin 4) := (graph4 x).structure
    exact (eval_toCircuit (specMatches_edgeSpec4 x) (cliqueFormula 3) fun _ => 0).trans
      (realize_cliqueFormula_iff (graph4 x) 3 fun _ => 0)
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, hev]
    rintro ⟨s, hcl, hcard⟩
    have hdec : ∀ t : Finset (Fin 4), t.card = 3 →
        ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧
          (edgeIdx4 u v).any (![true, false, true, true, false, true] : Fin 6 → Bool) ≠ true := by
      decide
    obtain ⟨u, hu, v, hv, huv, hnot⟩ := hdec s hcard
    exact hnot (hcl hu hv huv)
  · rw [hev]
    refine ⟨{0, 1, 2}, fun u hu v hv huv => ?_, by decide⟩
    change (edgeIdx4 u v).any ![true, true, true, true, false, true] = true
    have hu' : u ∈ ({0, 1, 2} : Finset (Fin 4)) := hu
    have hv' : v ∈ ({0, 1, 2} : Finset (Fin 4)) := hv
    revert u hu' v hv' huv
    decide

-- Variable exponent `v = 3 < formulaSize (cliqueFormula 3)` for triangle detection.
example :
    3 < formulaSize (cliqueFormula 3) ∧
    triangleCircuit4.size ≤ 2 * formulaSize (cliqueFormula 3) * 4 ^ 3 ∧
    triangleCircuit4.size < (4 + 2) ^ formulaSize (cliqueFormula 3) := by
  refine ⟨by decide, size_toCircuit_le _ _ _, ?_⟩
  have hsize := size_toCircuit_le edgeSpec4 (cliqueFormula 3) fun _ => (0 : Fin 4)
  have hlt : 2 * formulaSize (cliqueFormula 3) * 4 ^ 3 <
      (4 + 2) ^ formulaSize (cliqueFormula 3) := by
    decide
  exact lt_of_le_of_lt hsize hlt

-- Non-vacuous client instantiation of `exists_circuit_computes_clique`.
example :
    ∃ C : Circuit Unbounded.signature (edgeCount 4) 1,
      C.Computes Unbounded.interpretation (single (clique 4 3)) ∧
      C.depth ≤ formulaDepth (cliqueFormula 3) ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth (cliqueFormula 3) ∧
      C.size ≤ 2 * formulaSize (cliqueFormula 3) * 4 ^ 3 := by
  obtain ⟨C, hcomp, hd, hao, hs, -⟩ := exists_circuit_computes_clique 4 3 (by decide)
  exact ⟨C, hcomp, hd, hao, hs⟩

/-! ### 3. `FO^2[arb]` graph compilation with an arbitrary non-monotone numerical relation -/

private inductive ParityNumRel : ℕ → Type
  | isEven : ParityNumRel 1
  deriving DecidableEq

private abbrev parityNumLang : Language where
  Functions _ := Empty
  Relations := ParityNumRel

/-- Arbitrary numerical structure on `Fin n` marking even vertex indices. -/
@[instance_reducible]
private def evenIndexStruct (n : ℕ) : parityNumLang.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap
    | .isEven, t => (t 0).val % 2 = 0

private noncomputable def evenOddEdgeFn (n : ℕ) : (Fin (edgeCount n) → Bool) → Bool :=
  fun x =>
    @decide (∃ u v : Fin n, (graph x).Adj u v ∧ u.val % 2 = 0 ∧ v.val % 2 ≠ 0)
      (Classical.propDecidable _)

private inductive SingleGraphNumRel : ℕ → Type
  | edge : SingleGraphNumRel 2
  | isEven : SingleGraphNumRel 1
  deriving DecidableEq

private abbrev singleGraphNumLang : Language where
  Functions _ := Empty
  Relations := SingleGraphNumRel

@[instance_reducible]
private def singleEvenStruct (n : ℕ) : singleGraphNumLang.Structure (Fin n) where
  funMap f := isEmptyElim f
  RelMap
    | .edge, _ => False
    | .isEven, t => (t 0).val % 2 = 0

private def hasEvenOddEdgeSingle :
    Cslib.Logic.FO.FiniteVariable.Formula singleGraphNumLang 2 :=
  .ex 0 (.ex 1
    (.rel SingleGraphNumRel.edge ![0, 1] ⊓
      (.rel SingleGraphNumRel.isEven ![0] ⊓
        (GenFormula.rel SingleGraphNumRel.isEven ![1]).not)))

-- Client instantiation of `exists_circuit_graphExpansion_computes` with accepting (`⊤`) and
-- rejecting (`⊥`) graph witnesses on `n = 3`.
example :
    (evenOddEdgeFn 3 (fun _ => true) = true) ∧
    (evenOddEdgeFn 3 (fun _ => false) = false) ∧
    ∃ C : Circuit Unbounded.signature (edgeCount 3) 1,
      C.Computes Unbounded.interpretation (single (evenOddEdgeFn 3)) ∧
      C.depth ≤ formulaDepth hasEvenOddEdgeSingle ∧
      C.depthWith Unbounded.andOrCost ≤ andOrDepth hasEvenOddEdgeSingle ∧
      C.size ≤ 2 * formulaSize hasEvenOddEdgeSingle * 3 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [evenOddEdgeFn, decide_eq_true_iff, Cslib.BitString.Graph.graph_true]
    exact ⟨0, 1, by decide, by decide, by decide⟩
  · simp only [evenOddEdgeFn, decide_eq_false_iff_not, Cslib.BitString.Graph.graph_false]
    rintro ⟨_, _, hadj, -⟩
    exact hadj
  · obtain ⟨C, hcomp, hd, hao, hs, -⟩ :=
      exists_circuit_graphExpansion_computes SingleGraphNumRel.edge (singleEvenStruct 3)
        hasEvenOddEdgeSingle (fun _ => 0) (f := evenOddEdgeFn 3) fun x => by
          classical
          let M := GraphExpansion SingleGraphNumRel.edge (singleEvenStruct 3) (graph x)
          let a0 : Fin 2 → M := fun _ => (0 : Fin 3)
          have hne : (⟨1, SingleGraphNumRel.isEven⟩ : Σ l, singleGraphNumLang.Relations l) ≠
              ⟨2, SingleGraphNumRel.edge⟩ := fun h => by
            cases h
          change hasEvenOddEdgeSingle.Realize (M := M) a0 ↔ evenOddEdgeFn 3 x = true
          rw [hasEvenOddEdgeSingle, evenOddEdgeFn,
            @decide_eq_true_iff _ (Classical.propDecidable _)]
          rw [GenFormula.realize_ex (M := M)]
          refine exists_congr fun u => ?_
          rw [GenFormula.realize_ex (M := M)]
          refine exists_congr fun v => ?_
          rw [GenFormula.realize_inf (M := M), GenFormula.realize_inf (M := M),
            GenFormula.realize_not (M := M), GenFormula.realize_rel (M := M),
            GenFormula.realize_rel (M := M), GenFormula.realize_rel (M := M)]
          rw [GraphExpansion.relMap_self, GraphExpansion.relMap_of_ne hne,
            GraphExpansion.relMap_of_ne hne]
          change ((graph x).Adj _ _ ∧ (_ : Fin 3).val % 2 = 0 ∧ ¬(_ : Fin 3).val % 2 = 0) ↔ _
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    exact ⟨C, hcomp, hd, hao, hs⟩

-- Client instantiation of `exists_circuit_sum_arb` and `exists_circuit_realize_structure`.
private inductive UnaryRel : ℕ → Type
  | P : UnaryRel 1
  deriving DecidableEq

private abbrev unaryLang : Language where
  Functions _ := Empty
  Relations := UnaryRel

private instance : unaryLang.IsRelational := fun _ => inferInstance

private def unaryAtomEquiv (n : ℕ) : Atom unaryLang n ≃ Fin n where
  toFun | ⟨⟨_, .P⟩, t⟩ => t 0
  invFun i := ⟨⟨1, .P⟩, fun _ => i⟩
  left_inv := by
    rintro ⟨⟨_, r⟩, t⟩
    cases r
    exact congrArg (fun u : Fin 1 → Fin n => (⟨⟨1, UnaryRel.P⟩, u⟩ : Atom unaryLang n))
      (funext fun i => congrArg t (Subsingleton.elim 0 i))
  right_inv _ := rfl

private def existsP : Cslib.Logic.FO.FiniteVariable.Formula unaryLang 1 :=
  .ex 0 (.rel UnaryRel.P ![0])

example :
    ∃ C : Circuit Unbounded.signature 3 1,
      (∀ (M : Type) [unaryLang.Structure M] (eM : M ≃ Fin 3) (a : Fin 1 → M),
        C.eval Unbounded.interpretation (atomsOf (L := unaryLang) eM ∘ (unaryAtomEquiv 3).symm) 0 =
          true ↔ existsP.Realize a) ∧
      C.size ≤ 2 * formulaSize existsP * 3 ^ 1 := by
  have hfree : existsP.freeVars = ∅ := by
    simp only [existsP, GenFormula.freeVars_ex, GenFormula.freeVars_rel]
    decide
  obtain ⟨C, hreal, -, -, hsize⟩ :=
    exists_circuit_realize_structure (unaryAtomEquiv 3) hfree (by decide)
  exact ⟨C, hreal, hsize⟩

example :
    ∃ C : Circuit Unbounded.signature 3 1,
      (∀ s : unaryLang.Structure (Fin 3),
        letI : unaryLang.Structure (Fin 3) := s
        letI : parityNumLang.Structure (Fin 3) := evenIndexStruct 3
        C.eval Unbounded.interpretation
          (atomsOf (L := unaryLang) (Equiv.refl _) ∘ (unaryAtomEquiv 3).symm) 0 = true ↔
          (GenFormula.ex 0 (.rel (Sum.inl UnaryRel.P) ![0] ⊓
            .rel (Sum.inr ParityNumRel.isEven) ![0]) :
              Cslib.Logic.FO.FiniteVariable.Formula (unaryLang.sum parityNumLang) 1).Realize
            fun _ => (0 : Fin 3)) ∧
      C.size ≤ 2 * formulaSize
        (GenFormula.ex 0 (.rel (Sum.inl UnaryRel.P) ![0] ⊓
          .rel (Sum.inr ParityNumRel.isEven) ![0]) :
            Cslib.Logic.FO.FiniteVariable.Formula (unaryLang.sum parityNumLang) 1) * 3 ^ 1 := by
  obtain ⟨C, hreal, -, -, hsize, -⟩ :=
    exists_circuit_sum_arb (unaryAtomEquiv 3) (evenIndexStruct 3)
      (GenFormula.ex 0 (.rel (Sum.inl UnaryRel.P) ![0] ⊓
        .rel (Sum.inr ParityNumRel.isEven) ![0]) :
          Cslib.Logic.FO.FiniteVariable.Formula (unaryLang.sum parityNumLang) 1)
      fun _ => (0 : Fin 3)
  exact ⟨C, hreal, hsize⟩

/-! ### 4. Boundary cases `n = 0` and `v = 0` -/

-- Empty universe `n = 0` with `v = 2`: `0 ^ 2 = 0`, so `toCircuitAll` has zero gates.
example : (toCircuitAll (markOrdSpec 0) hasFourMarked).size = 0 := by
  have h := size_toCircuitAll_le (markOrdSpec 0) hasFourMarked
  omega

-- Zero variables `v = 0` on empty universe `n = 0`: `0 ^ 0 = 1`.
private def emptyAtomSpec (n : ℕ) : Atom Language.empty n → Fin 0 ⊕ Bool
  | ⟨⟨_, R⟩, _⟩ => R.elim

@[instance_reducible]
private def emptyStruct (n : ℕ) : Language.empty.Structure (Fin n) where
  funMap f := f.elim
  RelMap R := R.elim

private theorem specMatches_emptyAtomSpec (n : ℕ) :
    letI : Language.empty.Structure (Fin n) := emptyStruct n
    SpecMatches (emptyAtomSpec n) Fin.elim0 := by
  let : Language.empty.Structure (Fin n) := emptyStruct n
  intro _ R
  exact R.elim

example :
    (toCircuit (emptyAtomSpec 0) (.falsum : Cslib.Logic.FO.FiniteVariable.Formula Language.empty 0)
      Fin.elim0).eval Unbounded.interpretation Fin.elim0 0 = false ∧
    (toCircuit (emptyAtomSpec 0) (.falsum : Cslib.Logic.FO.FiniteVariable.Formula Language.empty 0)
      Fin.elim0).size ≤ 2 * formulaSize
        (.falsum : Cslib.Logic.FO.FiniteVariable.Formula Language.empty 0) * 0 ^ 0 := by
  refine ⟨?_, size_toCircuit_le _ _ _⟩
  let : Language.empty.Structure (Fin 0) := emptyStruct 0
  rw [Bool.eq_false_iff, ne_eq, eval_toCircuit (specMatches_emptyAtomSpec 0)]
  simp only [GenFormula.realize_falsum, not_false_eq_true]

end CslibFrontierTests.Computability.Circuit.Boolean.FirstOrder.FiniteVariable

namespace CslibFrontierTests.Computability.Circuit.Boolean.FirstOrder

open Cslib.Logic.ESO (varLanguage)
open Cslib.Circuits.Boolean.ModelChecking (encodedLanguage)

private abbrev arity : Fin 2 → ℕ := ![0, 2]

private abbrev vocab := varLanguage.vocabulary arity (Equiv.refl (Fin 2))

private def flagAndEdge : Atom (varLanguage arity) 2 → Bool
  | ⟨⟨_, ⟨0, _⟩⟩, _⟩ => true
  | ⟨⟨_, ⟨1, h⟩⟩, t⟩ => decide (t (Fin.cast h (0 : Fin 2)) < t (Fin.cast h (1 : Fin 2)))

-- The flag precedes the table. Its only edge is 0 → 1, not 1 → 0.
example : vocab.encodeLex flagAndEdge = [false, false, true, true, false, true, false, false] := by
  decide +kernel

-- With no vertices the edge table disappears, but the flag still takes one bit.
example : vocab.encodeLex (n := 0) (fun _ => false) = [true, false] ∧
    (varLanguage.vocabulary Fin.elim0 (Equiv.refl (Fin 0))).encodeLex (n := 0) (fun _ => true) =
      [true] := by
  decide +kernel

-- The two copies of the same symbol have different sources: a wire and a fixed fact.
private abbrev flags : ((varLanguage arity).sum (varLanguage arity)).Sentence :=
  Relations.boundedFormula (.inl (⟨0, rfl⟩ : (varLanguage arity).Relations 0)) ![] ⊓
  Relations.boundedFormula (.inr (⟨0, rfl⟩ : (varLanguage arity).Relations 0)) ![]

example (stop bit fixed : Bool) :
    [stop, bit] ∈ encodedLanguage vocab (fun _ _ => fixed) flags ↔
      stop = true ∧ bit = true ∧ fixed = true := by
  constructor
  · rintro ⟨n, x, h, hφ⟩
    have hn : vocab.lexLength 0 = vocab.lexLength n := by
      rw [← vocab.length_encodeLex x, ← h]
      change vocab.lexLength 0 = 2
      decide +kernel
    obtain rfl := vocab.strictMono_lexLength.injective hn
    have hy : List.ofFn ![stop, bit] = vocab.encodeLex x := by
      rw [← h]
      simp [List.ofFn_succ]
    obtain ⟨hp, rfl⟩ := (vocab.ofFn_eq_encodeLex_iff ![stop, bit] x).mp hy
    rw [Sentence.realize_inf] at hφ
    exact ⟨hp 0, hφ.1, hφ.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨0, fun _ => true, by decide +kernel, ?_⟩
    rw [Sentence.realize_inf]
    exact ⟨rfl, rfl⟩

end CslibFrontierTests.Computability.Circuit.Boolean.FirstOrder
