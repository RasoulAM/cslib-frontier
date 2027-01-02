/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.Lifting.DagLifting
import Mathlib.Tactic.NormNum

/-!
# Client tests for GGKS DAG-like lifting

Concrete instantiations of `RectangleDag`, `TriangleDag`, `DagProtocol.Solves.exists_triangleDag`,
monotone CSP encodings `liftedMonoFn`, `liftedCNF` unsatisfiability, syntactic Cutting Planes
refutations, and non-vacuity witnesses for the lifted expander Tseitin monotone circuit and Cutting
Planes lower bounds in `CslibFrontier.Computability.Communication.Lifting.DagLifting`.
-/

-- This test module exports no API; its anonymous examples are intentionally private.
set_option linter.privateModule false

open Cslib Cslib.BitString Cslib.Circuits Cslib.Communication Cslib.Communication.Lifting
open Cslib.Logic.PL

namespace DagLiftingTests

/-! ### Concrete DAG, protocol, and CNF witnesses -/

/-- A concrete 3-node `RectangleDag` solving equality on `Fin 2 × Unit`, embedded into a
`TriangleDag`. -/
noncomputable example : TriangleDag (fun (x : Fin 2) (_ : Unit) (o : Fin 2) => o = x) 3 := by
  classical
  let D : RectangleDag (fun (x : Fin 2) (_ : Unit) (o : Fin 2) => o = x) 3 :=
    { aliceSet v := match v with
        | 0 => {0}
        | 1 => {1}
        | 2 => Set.univ
      bobSet _ := Set.univ
      root := 2
      rootUniv _ _ := ⟨trivial, trivial⟩
      step v := by
        fin_cases v
        · exact .inl ⟨0, fun x _ hx => hx.1.symm⟩
        · exact .inl ⟨1, fun x _ hx => hx.1.symm⟩
        · refine .inr ⟨0, 1, fun x _ _ => ?_⟩
          fin_cases x
          · exact .inl ⟨rfl, trivial⟩
          · exact .inr ⟨rfl, trivial⟩ }
  exact D.toTriangleDag

/-- A 1-node `DagProtocol` solving equality on `Fin 2 × Unit` expands to a `TriangleDag` of size
at most `(1 * 2 ^ 1 + 1) * 2 ^ 2 = 12`. -/
example : ∃ (s : ℕ) (_ : TriangleDag (fun (x : Fin 2) (_ : Unit) (o : Fin 2) => o = x) s),
    s ≤ 12 := by
  let P : DagProtocol (Fin 2) Unit (Fin 2) 1 :=
    { step := fun _ =>
        .alice (fun x => decide (x = 1)) (.output (some (.inr 0))) (.output (some (.inr 1)))
      root := .inl 0 }
  have hP : P.Solves (fun (x : Fin 2) (_ : Unit) (o : Fin 2) => o = x) Set.univ Set.univ := by
    refine ⟨fun x _ _ _ => ?_, fun _ x _ _ _ s hs => ?_⟩
    · fin_cases x <;> simp [P, Protocol.run]
    · dsimp only [P] at hs
      change cond (decide (x = 1)) (some (.inr 1)) (some (.inr 0)) = some s at hs
      fin_cases x
      · change some (Sum.inr (0 : Fin 2)) = some s at hs
        cases hs
        rfl
      · change some (Sum.inr (1 : Fin 2)) = some s at hs
        cases hs
        rfl
  have hdepth : P.depth ≤ 1 := by
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    simp [P, Protocol.depth]
  obtain ⟨s, TD, hs⟩ := DagProtocol.Solves.exists_triangleDag hP hdepth
  exact ⟨s, TD, hs.trans (by norm_num)⟩

/-- Concrete unsatisfiable 1-variable CNF witness exercising `liftedMonoFn`, `liftedCNF`, and
3-line `CuttingPlanes.RefutableInSize`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ¬ φ.Satisfiable ∧
    liftedMonoFn φ 2 (aliceEncode φ 2 fun _ => 0) = true ∧
    liftedMonoFn φ 2 (bobEncode φ 2 fun _ _ => false) = false ∧
    Monotone (liftedMonoFn φ 2) ∧
    ¬ (liftedCNF φ 1).Satisfiable ∧
    CuttingPlanes.RefutableInSize φ.toIneqs 3 := by
  let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
  have hunsat : ¬ φ.Satisfiable := by
    rintro ⟨σ, hσ⟩
    have h1 := (CNF.eval_eq_true_iff σ φ).1 hσ [(0, true)] (by simp [φ])
    have h2 := (CNF.eval_eq_true_iff σ φ).1 hσ [(0, false)] (by simp [φ])
    cases h0 : σ 0 <;> simp [Clause.eval, Literal.eval, h0] at h1 h2
  have hcp : CuttingPlanes.RefutableInSize φ.toIneqs 3 := by
    let I₀ : Ineq (Fin 1) := Clause.toIneq [(0, true)]
    let I₁ : Ineq (Fin 1) := Clause.toIneq [(0, false)]
    have hsum : I₀ + I₁ = Ineq.contra := by
      refine Ineq.ext (Finsupp.ext fun v => ?_) ?_
      · fin_cases v
        simp [I₀, I₁, Clause.toIneq]
      · simp [I₀, I₁, Clause.toIneq]
    have hp0 : CuttingPlanes.IsProof φ.toIneqs [I₀] :=
      .hyp .nil (CNF.toIneq_mem_toIneqs (by simp [φ]))
    have hp1 : CuttingPlanes.IsProof φ.toIneqs [I₁, I₀] :=
      .hyp hp0 (CNF.toIneq_mem_toIneqs (by simp [φ]))
    have hp2 : CuttingPlanes.IsProof φ.toIneqs [I₀ + I₁, I₁, I₀] :=
      .add hp1 (by simp) (by simp)
    exact ⟨[I₀ + I₁, I₁, I₀], hp2, by simp [hsum], by simp⟩
  exact ⟨hunsat, liftedMonoFn_aliceEncode φ 2 _, liftedMonoFn_bobEncode hunsat 2 _,
    monotone_liftedMonoFn φ 2, liftedCNF_not_satisfiable hunsat, hcp⟩

/-- Concrete 9-line syntactic Cutting Planes refutation of `(liftedCNF φ 1).toIneqs` using
`@[expose]` `liftedClause` and `mem_liftedCNF_iff`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    CuttingPlanes.RefutableInSize (liftedCNF φ 1).toIneqs 9 := by
  let cT : Clause (Fin 1) := [(0, true)]
  let cF : Clause (Fin 1) := [(0, false)]
  let φ : CNF (Fin 1) := [cT, cF]
  let f₀ : Fin 1 → Fin (2 ^ 1) := fun _ => 0
  let f₁ : Fin 1 → Fin (2 ^ 1) := fun _ => 1
  have hc₀p : liftedClause cT f₀ = [(Sum.inl (0, 0), true), (Sum.inr (0, 0), true)] := by decide
  have hc₀n : liftedClause cF f₀ = [(Sum.inl (0, 0), true), (Sum.inr (0, 0), false)] := by decide
  have hc₁p : liftedClause cT f₁ = [(Sum.inl (0, 0), false), (Sum.inr (0, 1), true)] := by decide
  have hc₁n : liftedClause cF f₁ = [(Sum.inl (0, 0), false), (Sum.inr (0, 1), false)] := by
    decide
  let I₀p : Ineq (liftedVar 1 1) := Clause.toIneq (liftedClause cT f₀)
  let I₀n : Ineq (liftedVar 1 1) := Clause.toIneq (liftedClause cF f₀)
  let I₁p : Ineq (liftedVar 1 1) := Clause.toIneq (liftedClause cT f₁)
  let I₁n : Ineq (liftedVar 1 1) := Clause.toIneq (liftedClause cF f₁)
  let S₀ : Ineq (liftedVar 1 1) := I₀p + I₀n
  let D₀ : Ineq (liftedVar 1 1) := S₀.div 2
  let S₁ : Ineq (liftedVar 1 1) := I₁p + I₁n
  let D₁ : Ineq (liftedVar 1 1) := S₁.div 2
  have hdvd₀ : ∀ v, (2 : ℤ) ∣ S₀.coeff v := by
    intro v
    rcases v with ⟨a, j⟩ | ⟨a, k⟩
    · fin_cases a
      fin_cases j
      simp [S₀, I₀p, I₀n, hc₀p, hc₀n, Clause.toIneq]
    · fin_cases a
      fin_cases k <;> simp [S₀, I₀p, I₀n, hc₀p, hc₀n, Clause.toIneq]
  have hdvd₁ : ∀ v, (2 : ℤ) ∣ S₁.coeff v := by
    intro v
    rcases v with ⟨a, j⟩ | ⟨a, k⟩
    · fin_cases a
      fin_cases j
      simp [S₁, I₁p, I₁n, hc₁p, hc₁n, Clause.toIneq]
    · fin_cases a
      fin_cases k <;> simp [S₁, I₁p, I₁n, hc₁p, hc₁n, Clause.toIneq]
  have hsum : D₀ + D₁ = Ineq.contra := by
    refine Ineq.ext (Finsupp.ext fun v => ?_) ?_
    · rcases v with ⟨a, j⟩ | ⟨a, k⟩
      · fin_cases a
        fin_cases j
        simp [D₀, D₁, S₀, S₁, I₀p, I₀n, I₁p, I₁n, hc₀p, hc₀n, hc₁p, hc₁n, Clause.toIneq]
      · fin_cases a
        fin_cases k <;>
          simp [D₀, D₁, S₀, S₁, I₀p, I₀n, I₁p, I₁n, hc₀p, hc₀n, hc₁p, hc₁n, Clause.toIneq]
    · simp [D₀, D₁, S₀, S₁, I₀p, I₀n, I₁p, I₁n, hc₀p, hc₀n, hc₁p, hc₁n, Clause.toIneq]
  have hm₀p : I₀p ∈ (liftedCNF φ 1).toIneqs :=
    CNF.toIneq_mem_toIneqs (mem_liftedCNF_iff.2 ⟨cT, by simp [φ], f₀, rfl⟩)
  have hm₀n : I₀n ∈ (liftedCNF φ 1).toIneqs :=
    CNF.toIneq_mem_toIneqs (mem_liftedCNF_iff.2 ⟨cF, by simp [φ], f₀, rfl⟩)
  have hm₁p : I₁p ∈ (liftedCNF φ 1).toIneqs :=
    CNF.toIneq_mem_toIneqs (mem_liftedCNF_iff.2 ⟨cT, by simp [φ], f₁, rfl⟩)
  have hm₁n : I₁n ∈ (liftedCNF φ 1).toIneqs :=
    CNF.toIneq_mem_toIneqs (mem_liftedCNF_iff.2 ⟨cF, by simp [φ], f₁, rfl⟩)
  have p₀ := (CuttingPlanes.IsProof.nil.hyp hm₀p).hyp hm₀n
  have p₁ := p₀.add (I := I₀p) (J := I₀n) (by simp) (by simp)
  have p₂ := p₁.div (I := S₀) 2 (by norm_num) hdvd₀ (by simp [S₀])
  have p₃ := (p₂.hyp hm₁p).hyp hm₁n
  have p₄ := p₃.add (I := I₁p) (J := I₁n) (by simp) (by simp)
  have p₅ := p₄.div (I := S₁) 2 (by norm_num) hdvd₁ (by simp [S₁])
  have p₆ := p₅.add (I := D₀) (J := D₁) (by simp [D₀]) (by simp [D₁])
  exact ⟨_, p₆, by simp [hsum], by simp⟩

/-! ### Non-vacuity guards for lifted expander Tseitin lower bounds -/

/-- Non-vacuity guard ruling out constant-`m` witnesses in
`exists_tseitinExpander_monotone_circuit_lb`: at `n = 25_000_000`, the existential witness
forces `1250 ≤ m`, `1250 ^ 1000 ≤ N`, and both `2 ^ 1242 < C.size` and the `2 ^ (N ^ Ω(1))`
real-power bound for every separating monotone circuit. -/
example : ∃ m : ℕ, 1250 ≤ m ∧ m ≤ 120 * 25000000 ∧
    ∃ (ends : Fin m → Sym2 (Fin 25000000)) (χ : Fin 25000000 → Bool),
      let φ := CNF.tseitinFormula ends χ
      let b := 1000 * Nat.clog 2 m
      let N := liftedMonoDim φ (2 ^ b)
      1250 ^ 1000 ≤ N ∧
      ∀ C : Circuit Monotone.signature N 1,
        (∀ x, C.eval Monotone.interpretation (aliceEncode φ (2 ^ b) x) 0 = true) →
        (∀ y, C.eval Monotone.interpretation (bobEncode φ (2 ^ b) y) 0 = false) →
        2 ^ 1242 < C.size ∧
        (2 : ℝ) ^ ((N : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < (C.size : ℝ) := by
  obtain ⟨m, hm_le, ends, χ, hm_ge, _, hN_ge, _, _, _, _, hC⟩ :=
    exists_tseitinExpander_monotone_circuit_lb 25000000 le_rfl
  have hdiv : 25000000 / 20000 = 1250 := by decide
  have hsub : 1250 - 8 = 1242 := by decide
  rw [hdiv] at hm_ge hN_ge hC
  rw [hsub] at hC
  exact ⟨m, hm_ge, hm_le, ends, χ, hN_ge, fun C hU hV => hC C hU hV⟩

/-- Non-vacuity guard ruling out constant-`m` witnesses in
`exists_tseitinExpander_cuttingPlanes_lb`: at `n = 25_000_000`, the existential witness
forces `1250 ≤ m`, `1250 ^ 1001 ≤ |liftedVar m b|`, `1250 ^ 1000 ≤ F.length`, and both
`2 ^ 1250 < s` and the `2 ^ (|V| ^ Ω(1))` / `2 ^ (F.length ^ Ω(1))` real-power bounds for every
semantic or syntactic Cutting Planes refutation. -/
example : ∃ m : ℕ, 1250 ≤ m ∧ m ≤ 120 * 25000000 ∧
    ∃ (ends : Fin m → Sym2 (Fin 25000000)) (χ : Fin 25000000 → Bool),
      let φ := CNF.tseitinFormula ends χ
      let b := 1000 * Nat.clog 2 m
      let F := liftedCNF φ b
      1250 ^ 1001 ≤ Fintype.card (liftedVar m b) ∧
      1250 ^ 1000 ≤ F.length ∧
      (∀ {k : ℕ} {D : Fin k → Set (liftedVar m b → Bool)} {I : Fin k → Ineq (liftedVar m b)},
        IsSemanticRefutation ((fun J : Ineq _ => {σ | J.Holds σ}) '' F.toIneqs) D →
        (∀ j, D j = {σ | (I j).Holds σ}) →
        2 ^ 1250 < k ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < k ∧
        (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < k) ∧
      ∀ {s : ℕ}, CuttingPlanes.RefutableInSize F.toIneqs s →
        2 ^ 1250 < s ∧
        (2 : ℝ) ^ ((Fintype.card (liftedVar m b) : ℝ) ^ (1 / 1001 : ℝ) / 5000000) < s ∧
        (2 : ℝ) ^ ((F.length : ℝ) ^ (1 / 120001 : ℝ) / 20000000) < s := by
  obtain ⟨m, hm_le, ends, χ, hm_ge, _, hV_ge, _, hF_ge, _, hsem, hcp⟩ :=
    exists_tseitinExpander_cuttingPlanes_lb 25000000 le_rfl
  have hdiv : 25000000 / 20000 = 1250 := by decide
  rw [hdiv] at hm_ge hV_ge hF_ge hsem hcp
  exact ⟨m, hm_ge, hm_le, ends, χ, hV_ge, hF_ge, fun hD hI => hsem hD hI, fun href => hcp href⟩

end DagLiftingTests
