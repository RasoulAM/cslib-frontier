/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.FiniteVariable.OperatorEmbedding
import CslibFrontier.Logics.FirstOrder.Operator.InflationaryFixedPoint
import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
import CslibFrontier.Logics.FirstOrder.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for FO(PFP), FO(IFP), and operator embeddings into L^k_{∞ω} -/

set_option linter.privateModule false

/-! ## Logics/FirstOrder/Operator/PartialFixedPoint.lean -/

section
open FirstOrder Language Cslib.Logic Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.Operator.PartialFixedPoint

/-! ### 1. Monotone stabilizing, oscillating, and non-monotone stabilizing `PFP.pfpVal` witnesses -/

private def reachStep (S : Set (Fin 3)) : Set (Fin 3) :=
  {x | x = 0 ∨ ∃ y ∈ S, y.val + 1 = x.val}

example : PFP.pfpVal reachStep = Set.univ := by
  have h1 : reachStep^[1] ∅ = {0} := by
    ext x
    fin_cases x <;> simp [reachStep]
  have h2 : reachStep^[2] ∅ = {0, 1} := by
    rw [Function.iterate_succ_apply', h1]
    ext x
    fin_cases x <;> simp [reachStep]
  have h3 : reachStep^[3] ∅ = Set.univ := by
    rw [Function.iterate_succ_apply', h2]
    ext x
    fin_cases x <;> simp [reachStep]
  have h4 : reachStep^[4] ∅ = reachStep^[3] ∅ := by
    rw [Function.iterate_succ_apply', h3]
    ext x
    fin_cases x
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inl rfl
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inr ⟨0, trivial, rfl⟩
    · simp only [reachStep, Set.mem_univ, Set.mem_ofPred_eq, iff_true]
      exact Or.inr ⟨1, trivial, rfl⟩
  rw [PFP.pfpVal_eq_of_fix h4, h3]

private theorem pfpVal_compl_eq_empty {α : Type*} [Nonempty α] :
    PFP.pfpVal (fun R : Set α => Rᶜ) = ∅ := by
  have hiter : ∀ t : ℕ, (fun R : Set α => Rᶜ)^[t] ∅ =
      if t % 2 = 0 then ∅ else Set.univ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases h : t % 2 = 0
      · rw [ite_eq_left h, ite_eq_right (by omega : (t + 1) % 2 ≠ 0), Set.compl_empty]
      · rw [ite_eq_right h, ite_eq_left (by omega : (t + 1) % 2 = 0), Set.compl_univ]
  obtain ⟨z⟩ := ‹Nonempty α›
  refine PFP.pfpVal_eq_empty_of_forall_ne fun t ht => ?_
  rw [hiter (t + 1), hiter t] at ht
  by_cases h : t % 2 = 0
  · rw [ite_eq_left h, ite_eq_right (by omega : (t + 1) % 2 ≠ 0)] at ht
    exact Set.notMem_empty z (ht ▸ Set.mem_univ z)
  · rw [ite_eq_right h, ite_eq_left (by omega : (t + 1) % 2 = 0)] at ht
    exact Set.notMem_empty z (ht.symm ▸ Set.mem_univ z)

example : PFP.pfpVal (fun S : Set (Fin 2) => Sᶜ) = ∅ :=
  pfpVal_compl_eq_empty

private noncomputable def nonMonoStab (S : Set (Fin 2)) : Set (Fin 2) :=
  by classical exact if S = ∅ then Set.univ else {(1 : Fin 2)}

example : ¬ Monotone nonMonoStab ∧ PFP.pfpVal nonMonoStab = {(1 : Fin 2)} := by
  refine ⟨?_, ?_⟩
  · intro hmono
    have hsub : nonMonoStab ∅ ⊆ nonMonoStab Set.univ := hmono (Set.empty_subset _)
    have h0 : (0 : Fin 2) ∈ nonMonoStab ∅ := by simp [nonMonoStab]
    have h0' : (0 : Fin 2) ∈ nonMonoStab Set.univ := hsub h0
    have hne : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
    simp [nonMonoStab, hne] at h0'
  · have h1 : nonMonoStab^[1] ∅ = Set.univ := by simp [nonMonoStab]
    have hne : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
    have h2 : nonMonoStab^[2] ∅ = {(1 : Fin 2)} := by
      rw [Function.iterate_succ_apply', h1]
      simp [nonMonoStab, hne]
    have hne1 : ({(1 : Fin 2)} : Set (Fin 2)) ≠ ∅ := (Set.singleton_nonempty _).ne_empty
    have h3 : nonMonoStab^[3] ∅ = nonMonoStab^[2] ∅ := by
      rw [Function.iterate_succ_apply', h2]
      simp [nonMonoStab, hne1]
    rw [PFP.pfpVal_eq_of_fix h3, h2]

/-! ### 2. Unrestricted `PFP.policy` vs positive `LFP.policy` and ordered `PFPDefinable` -/

private abbrev L0 := Ordered.language Language.empty

private def oscFormula : PFP.Formula L0 [] Empty :=
  PFP.pfp (.neg (.rel .here ![.var (.inr 0)])) ![Ordered.zero Language.empty]

example : oscFormula.wellFormed LFP.policy = false := by decide

example : oscFormula.wellFormed PFP.policy = true := by decide

/-- Evaluating `oscFormula` on any ordered structure yields `False`, since negation oscillates. -/
example (M : Ordered.Structure Language.empty) :
    ¬ oscFormula.Realize (M := M) PFP.interpretation ScopedEnv.empty Empty.elim := by
  rw [oscFormula, PFP.realize_pfp]
  have hstep : PFP.step (L := L0) (.neg (.rel .here ![.var (.inr 0)]))
      ScopedEnv.empty Empty.elim = fun R : Set (Fin 1 → M) => Rᶜ := by
    funext R
    ext xs
    simp only [PFP.step, Operator.Formula.Realize, Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hxs : (fun i : Fin 1 =>
        (![(Term.var (Sum.inr 0) : L0.Term (Empty ⊕ Fin 1))] i).realize
          (Sum.elim Empty.elim xs)) = xs :=
      funext fun i => by fin_cases i; rfl
    rw [hxs]
    rfl
  have : Nonempty (Fin 1 → M) := ⟨fun _ => ⟨0, by have := M.size_ge_two; omega⟩⟩
  rw [hstep, pfpVal_compl_eq_empty]
  exact Set.notMem_empty _

example : Ordered.PFPDefinable (Set.univ : Ordered.Query Language.empty) := by
  have h : Ordered.Definable (Set.univ : Ordered.Query Language.empty) := ⟨⊤, fun _ => by simp⟩
  exact h.lfpDefinable.pfpDefinable

end CslibFrontierTests.Logics.FirstOrder.Operator.PartialFixedPoint
end

/-! ## Logics/FirstOrder/Operator/InflationaryFixedPoint.lean -/

section
open FirstOrder Language Cslib.Logic Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.Operator.InflationaryFixedPoint

/-! ### 1. Non-monotone inflationary stabilization vs oscillating `PFP` -/

/-- Under inflationary semantics, `R ↦ Rᶜ` fills `Set.univ` at stage 1 and stabilizes immediately,
unlike `PFP.pfpVal` where `R ↦ Rᶜ` oscillates to `∅`. -/
example : IFP.ifpVal (fun R : Set (Fin 2) => Rᶜ) = Set.univ := by
  have h1 : IFP.stage (fun R : Set (Fin 2) => Rᶜ) 1 = Set.univ := by
    rw [IFP.stage_one, Set.compl_empty]
  have hfix : IFP.stage (fun R : Set (Fin 2) => Rᶜ) 2 =
      IFP.stage (fun R : Set (Fin 2) => Rᶜ) 1 := by
    rw [IFP.stage_succ, h1, Set.univ_union]
  rw [IFP.ifpVal_eq_of_fix hfix, h1]

private noncomputable def twoStageNonMono (S : Set (Fin 3)) : Set (Fin 3) :=
  by classical exact if (0 : Fin 3) ∈ S then {1, 2} else {0}

/-- A genuinely non-monotone operator taking 2 inflationary stages to stabilize on `Fin 3`,
agreeing with `PFP.pfpVal (IFP.inflate twoStageNonMono)`. -/
example : ¬ Monotone twoStageNonMono ∧ IFP.ifpVal twoStageNonMono = Set.univ ∧
    IFP.ifpVal twoStageNonMono = PFP.pfpVal (IFP.inflate twoStageNonMono) := by
  refine ⟨?_, ?_, IFP.ifpVal_eq_pfpVal_inflate twoStageNonMono⟩
  · intro hmono
    have h0 : (0 : Fin 3) ∈ twoStageNonMono ∅ := by simp [twoStageNonMono]
    have h0' : (0 : Fin 3) ∈ twoStageNonMono Set.univ := hmono (Set.empty_subset _) h0
    simp [twoStageNonMono] at h0'
  · have h1 : IFP.stage twoStageNonMono 1 = {(0 : Fin 3)} := by
      simp [IFP.stage_one, twoStageNonMono]
    have h2 : IFP.stage twoStageNonMono 2 = Set.univ := by
      rw [IFP.stage_succ, h1]
      ext x
      fin_cases x <;> simp [twoStageNonMono]
    have hfix : IFP.stage twoStageNonMono 3 = IFP.stage twoStageNonMono 2 := by
      rw [IFP.stage_succ, h2, Set.univ_union]
    rw [IFP.ifpVal_eq_of_fix hfix, h2]

/-! ### 2. Gurevich–Shelah `toLFP` on non-positive `FO(IFP)` across `|M| = 2, 1, 0` -/

private def nonPosIFP : IFP.Formula Language.empty [] (Fin 1) :=
  IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var 0]

/-- `nonPosIFP` is rejected by `LFP.policy` (negative self-reference), accepted by `IFP.policy`,
and compiled by `IFP.toLFP` into a checked positive `FO(LFP)` formula. -/
example : nonPosIFP.wellFormed LFP.policy = false ∧
    nonPosIFP.wellFormed IFP.policy = true ∧
    (IFP.toLFP nonPosIFP).val.wellFormed LFP.policy = true :=
  ⟨by decide, PFP.wellFormed_eq_true nonPosIFP, (IFP.toLFP nonPosIFP).property⟩

private theorem realize_nonPosIFP {M : Type} [Language.empty.Structure M] (x : M) :
    nonPosIFP.Realize IFP.interpretation ScopedEnv.empty ![x] := by
  rw [nonPosIFP, IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  change ¬ (fun _ : Fin 1 => x) ∈ (∅ : Set (Fin 1 → M))
  exact Set.notMem_empty _

private local instance : Language.empty.Structure (Fin 2) where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

private local instance : Language.empty.Structure Unit where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

private local instance : Language.empty.Structure Empty where
  funMap f := Empty.elim f
  RelMap r := Empty.elim r

/-- On `Fin 2` (`|M| ≥ 2`, stage-comparison branch), `IFP.toLFP nonPosIFP` holds on every
element. -/
example (x : Fin 2) : (IFP.toLFP nonPosIFP).Realize ScopedEnv.empty ![x] :=
  (IFP.realize_toLFP nonPosIFP ScopedEnv.empty ![x]).mpr (realize_nonPosIFP x)

/-- On `Unit` (`|M| = 1`, subsingleton branch), `IFP.toLFP nonPosIFP` holds. -/
example : (IFP.toLFP nonPosIFP).Realize ScopedEnv.empty ![()] :=
  (IFP.realize_toLFP nonPosIFP ScopedEnv.empty ![()]).mpr (realize_nonPosIFP ())

/-- On `Empty` (`|M| = 0`), a closed sentence wrapping `nonPosIFP` under `∃` is falsified equally by
`IFP.toLFP` and `IFP.interpretation`. -/
private def closedNonPos : IFP.Formula Language.empty [] Empty :=
  .ex (IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var none])

example : ¬ (IFP.toLFP closedNonPos).Realize (M := Empty) ScopedEnv.empty Empty.elim := by
  rw [IFP.realize_toLFP]
  rintro ⟨x, -⟩
  exact Empty.elim x

/-- Nested non-monotone `FO(IFP)` sentence (nullary `IFP` over `closedNonPos`) compiled by
`IFP.toLFP` holds on `Fin 2`. -/
private def nestedNonPos : IFP.Formula Language.empty [] Empty :=
  IFP.ifp (k := 0) (.conj (.neg (.rel .here Fin.elim0)) (.ex
    (IFP.ifp (.neg (.rel .here ![.var (.inr 0)])) ![.var none]))) Fin.elim0

example : (IFP.toLFP nestedNonPos).Realize (M := Fin 2) ScopedEnv.empty Empty.elim := by
  rw [IFP.realize_toLFP, nestedNonPos, IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  refine ⟨Set.notMem_empty _, 0, ?_⟩
  rw [IFP.realize_ifp]
  refine IFP.stage_subset_ifpVal _ 1 ?_
  rw [IFP.stage_one]
  exact Set.notMem_empty _

/-! ### 3. Forward embedding `FO(LFP) ⊆ FO(IFP)` -/

/-- A checked positive `FO(LFP)` formula agrees under `LFP.interpretation` and `IFP.interpretation`
on every finite structure (`IFP.realize_lfp_eq_ifp`). -/
example :
    let φ : LFP.RawFormula Language.empty [] (Fin 1) :=
      LFP.lfp (.ofFO ((Term.var (.inr 0)).equal (.var (.inr 0)))) ![.var 0]
    φ.Realize (M := Fin 2) LFP.interpretation ScopedEnv.empty ![0] ↔
      φ.Realize (M := Fin 2) IFP.interpretation ScopedEnv.empty ![0] :=
  IFP.realize_lfp_eq_ifp _ (by decide) ScopedEnv.empty ![0]

end CslibFrontierTests.Logics.FirstOrder.Operator.InflationaryFixedPoint
end

/-! ## Logics/FirstOrder/FiniteVariable/OperatorEmbedding.lean -/

section
open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.OperatorEmbedding

/-! ### 1. Nullary `FO(PFP)` on `Empty`: stabilizing vs oscillating witnesses -/

/-- Nullary `FO(PFP)` sentences have width `0`, so `toInfinitarySentence` evaluates even on `Empty`,
separating a stabilizing fixed point (`⊤`) from an oscillating non-stabilizing one (`⊥`). -/
example :
    letI : Language.empty.Structure Empty := Language.emptyStructure
    let pfpTrue : PFP.Formula Language.empty [] Empty :=
      PFP.pfp (.neg (.ofFO ⊥)) Fin.elim0
    let pfpOsc : PFP.Formula Language.empty [] Empty :=
      PFP.pfp (.neg (.rel .here Fin.elim0)) Fin.elim0
    PFP.infinitaryWidth pfpTrue 0 = 0 ∧
    PFP.infinitaryWidth pfpOsc 0 = 0 ∧
    (PFP.toInfinitarySentence.{0} pfpTrue).Realize (M := Empty) (fun i =>
      Fin.elim0 (i.cast (by simp [pfpTrue, PFP.infinitaryWidth, PFP.pfp]))) ∧
    ¬ (PFP.toInfinitarySentence.{0} pfpOsc).Realize (M := Empty) (fun i =>
      Fin.elim0 (i.cast (by simp [pfpOsc, PFP.infinitaryWidth, PFP.pfp]))) := by
  let _ : Language.empty.Structure Empty := Language.emptyStructure
  intro pfpTrue pfpOsc
  refine ⟨by simp [pfpTrue, PFP.infinitaryWidth, PFP.pfp],
    by simp [pfpOsc, PFP.infinitaryWidth, PFP.pfp], ?_, ?_⟩
  · rw [PFP.realize_toInfinitarySentence, PFP.realize_pfp]
    refine ⟨1, ?_, ?_⟩
    · ext x
      simp [PFP.step]
    · simp [PFP.step]
  · rw [PFP.realize_toInfinitarySentence, PFP.realize_pfp]
    rintro ⟨t, hfix, _⟩
    have hmem := congrArg (Fin.elim0 ∈ ·) hfix
    rw [Function.iterate_succ_apply'] at hmem
    simp only [PFP.step, Set.mem_ofPred_eq, Operator.Formula.realize_neg,
      Operator.Formula.realize_rel, ScopedEnv.cons_here] at hmem
    rw [Subsingleton.elim (fun i : Fin 0 =>
      Term.realize (Sum.elim Empty.elim Fin.elim0) (Fin.elim0 i)) Fin.elim0] at hmem
    exact iff_not_self (iff_of_eq hmem.symm)

/-! ### 2. Checked `FO(LFP)` reachability on the 3-vertex directed path `0 → 1 → 2` -/

/-- `FO(LFP)` unary reachability translated via `LFP.toInfinitary` holds on `(0, 2)` and fails on
`(2, 0)` in the directed 3-vertex path `0 → 1 → 2`. -/
example :
    let _ : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
    let bodyRaw : LFP.RawFormula Language.graph [1] (Fin 2 ⊕ Fin 1) :=
      .disj
        (.ofFO (Term.equal (.var (.inr 0)) (.var (.inl 0))))
        (.ex (.conj
          (.rel .here ![.var none])
          (.ofFO (Language.adj.formula₂ (.var none) (.var (some (.inr 0)))))))
    let body : LFP.Formula Language.graph [1] (Fin 2 ⊕ Fin 1) := ⟨bodyRaw, by decide⟩
    let reachLFP : LFP.Formula Language.graph [] (Fin 2) :=
      LFP.Formula.lfp body (by decide) ![.var 1]
    (LFP.toInfinitary.{0} reachLFP).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) ∧
    ¬ (LFP.toInfinitary.{0} reachLFP).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (2 : Fin 3) else 0) := by
  intro _ bodyRaw body reachLFP
  have hpos : LFP.Positive body.val := by decide
  constructor
  · rw [LFP.realize_toInfinitary]
    change (LFP.lfp bodyRaw ![.var 1]).Realize LFP.interpretation ScopedEnv.empty _
    rw [LFP.realize_lfp bodyRaw hpos]
    set v : Fin 2 → Fin 3 := fun j => if j.val = 0 then (0 : Fin 3) else 2
    have hstep : ∀ x : Fin 3, (x = 0 ∨ ∃ u : Fin 3,
        ![u] ∈ OrderHom.lfp (LFP.stepHom bodyRaw hpos ScopedEnv.empty v) ∧
        ((u = 0 ∧ x = 1) ∨ (u = 1 ∧ x = 2))) →
        ![x] ∈ OrderHom.lfp (LFP.stepHom bodyRaw hpos ScopedEnv.empty v) := by
      intro x hx
      rw [← LFP.step_lfp bodyRaw hpos]
      simp only [LFP.step, Set.mem_ofPred_eq, bodyRaw, Operator.Formula.realize_disj,
        Operator.Formula.realize_ex, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
        Operator.Formula.realize_ofFO, ScopedEnv.cons_here, Formula.realize_equal,
        Formula.realize_rel₂]
      rcases hx with rfl | ⟨u, hu, hedge⟩
      · left
        simp [v]
      · right
        refine ⟨u, ?_, ?_⟩
        · convert hu using 1
          funext i
          fin_cases i
          rfl
        · exact hedge
    have h0 := hstep 0 (Or.inl rfl)
    have h1 := hstep 1 (Or.inr ⟨0, h0, Or.inl ⟨rfl, rfl⟩⟩)
    have h2 := hstep 2 (Or.inr ⟨1, h1, Or.inr ⟨rfl, rfl⟩⟩)
    convert h2 using 1
    funext i
    fin_cases i
    rfl
  · rw [LFP.realize_toInfinitary]
    change ¬ (LFP.lfp bodyRaw ![.var 1]).Realize LFP.interpretation ScopedEnv.empty _
    rw [LFP.realize_lfp bodyRaw hpos]
    intro hmem
    have hle := LFP.lfp_le bodyRaw hpos ScopedEnv.empty
      (fun j : Fin 2 => if j.val = 0 then (2 : Fin 3) else 0)
      (R := {xs : Fin 1 → Fin 3 | xs 0 = 2}) (by
        intro xs hxs
        simp only [LFP.step, Set.mem_ofPred_eq, bodyRaw, Operator.Formula.realize_disj,
          Operator.Formula.realize_ex, Operator.Formula.realize_conj, Operator.Formula.realize_rel,
          Operator.Formula.realize_ofFO, ScopedEnv.cons_here, Formula.realize_equal,
          Formula.realize_rel₂] at hxs
        rcases hxs with heq | ⟨u, hu, hedge⟩
        · simpa using heq
        · simp only [Matrix.cons_val_zero, Term.realize_var] at hu
          change u = 2 at hu
          change (u = 0 ∧ xs 0 = 1) ∨ (u = 1 ∧ xs 0 = 2) at hedge
          rw [hu] at hedge
          rcases hedge with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide))
    have h02 : (0 : Fin 3) = 2 := hle hmem
    exact absurd h02 (by decide)

/-! ### 3. `FO(TC)` and `FO(DTC)`: width-`0` boundary and path-vs-fork separation -/

/-- Width-`0` `FO(TC)` boundary on `Empty` (width `0`, realizes `⊤`) and concrete width `5` for
binary reachability with `2` free variables (`base + 3 * 1 = 5`). -/
example :
    let tcZero : Operator.Formula Language.graph TC.shape [] Empty :=
      TC.tc (k := 0) (.ofFO ⊥) Fin.elim0
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    letI : Language.graph.Structure Empty :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun _ _ => False }
    TC.infinitaryWidth tcZero 0 = 0 ∧
    TC.infinitaryWidth tcReach 2 = 5 ∧
    (TC.toInfinitarySentence.{0} tcZero).Realize (M := Empty)
      (fun i => Fin.elim0 (i.cast (by simp [tcZero, TC.infinitaryWidth, TC.tc]))) := by
  intro tcZero tcReach
  let _ : Language.graph.Structure Empty :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun _ _ => False }
  refine ⟨by simp [tcZero, TC.infinitaryWidth, TC.tc],
    by simp [tcReach, TC.infinitaryWidth, TC.tc, TC.shape, Relations.formula₂,
      Relations.formula], ?_⟩
  rw [TC.realize_toInfinitarySentence]
  change Relation.ReflTransGen _ _ _
  exact (congrArg (Relation.ReflTransGen _ _) (Subsingleton.elim _ _)).mp
    Relation.ReflTransGen.refl

/-- On the deterministic path `0 → 1 → 2`, `DTC.toInfinitary` realizes `(0, 2)`. -/
example :
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    let _ : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 2) }
    (DTC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) := by
  intro tcReach _
  rw [DTC.realize_toInfinitary, DTC.realize_tc]
  have hl : (fun i : Fin 1 => Term.realize (L := Language.graph)
      (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
      (TC.left (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![0] := by
    funext i
    fin_cases i
    rfl
  have hr : (fun i : Fin 1 => Term.realize (L := Language.graph)
      (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
      (TC.right (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![2] := by
    funext i
    fin_cases i
    rfl
  rw [hl, hr]
  refine Relation.ReflTransGen.head (b := ![1]) ?_
    (Relation.ReflTransGen.head (b := ![2]) ?_ Relation.ReflTransGen.refl)
  · refine ⟨?_, fun y hy => ?_⟩
    · simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr]
      exact Or.inl ⟨rfl, rfl⟩
    · funext i
      fin_cases i
      simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr] at hy
      change (0 = 0 ∧ y 0 = 1) ∨ (0 = 1 ∧ y 0 = 2) at hy
      rcases hy with ⟨_, h1⟩ | ⟨h0, _⟩
      · exact h1
      · exact absurd h0 (by decide)
  · refine ⟨?_, fun y hy => ?_⟩
    · simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr]
      exact Or.inr ⟨rfl, rfl⟩
    · funext i
      fin_cases i
      simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
        Sum.elim_inr] at hy
      change (1 = 0 ∧ y 0 = 1) ∨ (1 = 1 ∧ y 0 = 2) at hy
      rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (by decide)
      · exact h2

/-- On the branching fork `0 → 1, 0 → 2`, `TC.toInfinitary` realizes `(0, 2)` whereas
`DTC.toInfinitary` does not. -/
example :
    let tcReach : Operator.Formula Language.graph TC.shape [] (Fin 2) :=
      TC.tc (k := 1)
        (.ofFO (Language.adj.formula₂ (.var (.inr 0)) (.var (.inr 1))))
        ![.var 0, .var 1]
    let _ : Language.graph.Structure (Fin 3) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {_} r v =>
          match r with
          | .adj => (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 2) }
    (TC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) ∧
    ¬ (DTC.toInfinitary.{0} tcReach).Realize (M := Fin 3)
      (fun i => if i.val = 0 then (0 : Fin 3) else 2) := by
  intro tcReach _
  constructor
  · rw [TC.realize_toInfinitary, TC.realize_tc]
    refine Relation.ReflTransGen.single ?_
    simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, TC.left, TC.right,
      Term.realize_var, Sum.elim_inr]
    exact Or.inr ⟨rfl, rfl⟩
  · rw [DTC.realize_toInfinitary, DTC.realize_tc]
    have hl : (fun i : Fin 1 => Term.realize (L := Language.graph)
        (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
        (TC.left (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![0] := by
      funext i
      fin_cases i
      rfl
    have hr : (fun i : Fin 1 => Term.realize (L := Language.graph)
        (fun j : Fin 2 => if j.val = 0 then (0 : Fin 3) else 2)
        (TC.right (![.var 0, .var 1] : Fin 2 → Language.graph.Term (Fin 2)) i)) = ![2] := by
      funext i
      fin_cases i
      rfl
    rw [hl, hr]
    intro hreach
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨b, hstep, _⟩
    · have h02 : (0 : Fin 3) = 2 := congrFun heq 0
      exact absurd h02 (by decide)
    · have h1 : ![1] = b := hstep.2 ![1] (by
        simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
          Sum.elim_inr]
        exact Or.inl ⟨rfl, rfl⟩)
      have h2 : ![2] = b := hstep.2 ![2] (by
        simp only [Operator.Formula.realize_ofFO, Formula.realize_rel₂, TC.pair, Term.realize_var,
          Sum.elim_inr]
        exact Or.inr ⟨rfl, rfl⟩)
      have h12 : (1 : Fin 3) = 2 := congrFun (h1.trans h2.symm) 0
      exact absurd h12 (by decide)

/-! ### 4. Pebble-game invariance across `FO(PFP)`, `FO(LFP)`, `FO(TC)`, and `FO(DTC)` -/

/-- No closed `FO(PFP)`, `FO(LFP)`, `FO(TC)`, or `FO(DTC)` sentence over `Language.empty` of
width `k` can distinguish `Fin (k + 1)` from `Fin (k + 2)`. -/
example (φPFP : PFP.Formula Language.empty [] Empty) (φLFP : LFP.Formula Language.empty [] Empty)
    (φTC : Operator.Formula Language.empty TC.shape [] Empty)
    (φDTC : Operator.Formula Language.empty TC.shape [] Empty) :
    letI {M : Type} : Language.empty.Structure M := Language.emptyStructure
    (φPFP.Realize (M := Fin (PFP.infinitaryWidth φPFP 0 + 1)) PFP.interpretation
        ScopedEnv.empty Empty.elim ↔
      φPFP.Realize (M := Fin (PFP.infinitaryWidth φPFP 0 + 2)) PFP.interpretation
        ScopedEnv.empty Empty.elim) ∧
    (φLFP.Realize (M := Fin (LFP.infinitaryWidth φLFP 0 + 1)) ScopedEnv.empty Empty.elim ↔
      φLFP.Realize (M := Fin (LFP.infinitaryWidth φLFP 0 + 2)) ScopedEnv.empty Empty.elim) ∧
    (φTC.Realize (M := Fin (TC.infinitaryWidth φTC 0 + 1)) TC.interpretation
        ScopedEnv.empty Empty.elim ↔
      φTC.Realize (M := Fin (TC.infinitaryWidth φTC 0 + 2)) TC.interpretation
        ScopedEnv.empty Empty.elim) ∧
    (φDTC.Realize (M := Fin (DTC.infinitaryWidth φDTC 0 + 1)) DTC.interpretation
        ScopedEnv.empty Empty.elim ↔
      φDTC.Realize (M := Fin (DTC.infinitaryWidth φDTC 0 + 2)) DTC.interpretation
        ScopedEnv.empty Empty.elim) := by
  let _ {M : Type} : Language.empty.Structure M := Language.emptyStructure
  exact ⟨(pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_pfp_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_lfp_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_tc_iff,
    (pebbleWinsForever_fin_succ _ (fun _ => 0) (fun _ => 0)).realize_dtc_iff⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.OperatorEmbedding
end

/-! ## Logics/FirstOrder/Spectrum.lean (boundary and separation witnesses) -/

section
namespace CslibFrontierTests.Logics.FirstOrder.Spectrum

open Cslib.Logic.FO

example : ¬ IsFOSpectrum ({0, 2} : Set ℕ) := fun h =>
  Nat.lt_irrefl 0 (pos_of_mem_isFOSpectrum h (Set.mem_insert_self 0 _))

example :
    evenPos ∈ {S | IsBoundedAritySpectrum 2 S} ∧
    evenPos ∉ {S | IsBoundedAritySpectrum 1 S} ∧
    IsSigmaOneSpectrum 1 evenPos :=
  ⟨evenPos_isBoundedSpectrum.isBoundedAritySpectrum,
    evenPos_not_isBoundedAritySpectrum_one,
    isFOSpectrum_iff_isSigmaOneSpectrum_one.1 evenPos_isBoundedSpectrum.isFOSpectrum⟩

end CslibFrontierTests.Logics.FirstOrder.Spectrum
end
