/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Computability.Complexity.FineGrained.CountingFiniteCSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Affine
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.CycleConsistency
import CslibFrontier.Logics.Polymorphism.BooleanClone

/-!
# Finite-domain CSP and exact-arity CSP tests

Consolidated unit tests for finite-domain CSP compilation, model counting, and exact-arity
reductions.
-/

set_option linter.privateModule false

/-! ## Finite-domain CSP unit tests -/
namespace Section_FiniteCSP
open Cslib.Logic.PL
open Cslib.BitString
open Cslib.Complexity
open Turing.MultiTapeTM
open SubexponentialSAT

namespace CslibFrontierTests.FiniteCSP

private def requiresTrue : CSP Unit ℕ := [⟨(), [0]⟩]

private def trueSem (_ : Unit) (xs : List Bool) : Bool := xs == [true]

example : requiresTrue.modelCountOn trueSem ∅ (fun _ => false) = 0 := by decide
example : requiresTrue.modelCountOn trueSem ∅ (fun _ => true) = 1 := by decide
example : requiresTrue.modelCountOn trueSem {0} (fun _ => false) =
    requiresTrue.modelCountOn trueSem {0} (fun _ => true) :=
  CSP.modelCountOn_eq_of_coverage _ _ (by decide) _ _

-- Bit width computation
example : CSP.bitWidth 1 = 1 := by decide
example : CSP.bitWidth 2 = 1 := by decide
example : CSP.bitWidth 3 = 2 := by decide
example : CSP.bitWidth 4 = 2 := by decide
example : CSP.bitWidth 5 = 3 := by decide
example : CSP.bitWidth 8 = 3 := by decide

-- Binary encoding round-trips
example : lowBits 2 0 = [false, false] := by decide
example : lowBits 2 1 = [true, false] := by decide
example : lowBits 2 2 = [false, true] := by decide
example : lowBits 2 3 = [true, true] := by decide
example : lsbValue [true, false] = 1 := by decide
example : lsbValue [false, true] = 2 := by decide
example : lsbValue (lowBits 3 5) = 5 := by decide

/-- Disequality semantics over `Fin q`. -/
def semNeq (q : ℕ) : Unit → List (Fin q) → Bool
  | (), [c1, c2] => c1 != c2
  | (), _ => false

/-- Triangle graph K₃ 3-coloring CSP instance. -/
def triangleCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩]

/-- Path graph P₃ 3-coloring CSP instance. -/
def pathCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩]

-- Model counts directly on finite-domain CSP
example : triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) = 6 := by decide
example : pathCSP.modelCountOn (semNeq 3) (Finset.range 3) = 12 := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Model counts on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3))
      (Finset.range 6) = 6 := by
  decide

example :
    (pathCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) = 12 := by
  decide

example :
    (triangleCSP.toBoolean 2 3).modelCountOn (CSP.semBoolean 2 (semNeq 2))
      (Finset.range 3) = 0 := by
  decide

-- Model count equivalence theorem application
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) =
    triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) :=
  CSP.modelCountOn_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

-- Width and variable bounds
example : (triangleCSP.toBoolean 3 3).all (fun c => c.scope.length ≤ 4) = true := by decide
example : (triangleCSP.toBoolean 3 3).vars.all (fun v => decide (v < 6)) = true := by decide
example : CSP.validDeclaredCSP 4 6 (triangleCSP.toBoolean 3 3) = true := by decide

-- Satisfiability and unsatisfiability checks
example : 0 < triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Satisfiability equivalence and variable count bound on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).Satisfiable (CSP.semBoolean 3 (semNeq 3)) ↔
    triangleCSP.Satisfiable (semNeq 3) :=
  CSP.satisfiable_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

example : (triangleCSP.toBoolean 3 3).numVars ≤ 3 * CSP.bitWidth 3 :=
  CSP.numVars_toBoolean_le (by decide)

-- Polynomial-time compilation and compiled encoding length bound
example :
    ComputableInPolyTime (fun x : DeclaredCSP Unit => x.formula.toBoolean 3 x.numVars)
      (encDeclaredCSP encUnit)
      (encCSP (encSilentOption encUnit) encNat) :=
  CSP.computableInPolyTime_toBoolean encUnit 3

example :
    ComputableInPolyTime
      (fun x : DeclaredCSP Unit =>
        { numVars := x.numVars * CSP.bitWidth 3
          formula := x.formula.toBoolean 3 x.numVars : DeclaredCSP (Option Unit) })
      (encDeclaredCSP encUnit)
      (encDeclaredCSP (encSilentOption encUnit)) :=
  CSP.computableInPolyTime_toBooleanDeclared encUnit 3

example :
    PolyBounded
      (fun x : DeclaredCSP Unit => (encDeclaredCSP encUnit x).length)
      (fun x : DeclaredCSP Unit =>
        (encDeclaredCSP (encSilentOption encUnit)
          { numVars := x.numVars * CSP.bitWidth 3
            formula := x.formula.toBoolean 3 x.numVars }).length) :=
  CSP.polyBounded_length_toBooleanDeclared encUnit 3

-- Native declared-variable exact counting on `Fin 3` (graph 3-coloring)
example :
    ∃ (count : DeclaredCSP Unit → ℕ) (T S : DeclaredCSP Unit → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encDeclaredCSP encUnit) encNat T S ∧
      (∀ x, count x = if CSP.validDeclaredCSP 2 x.numVars x.formula then
        x.formula.modelCountOn (semNeq 3) (Finset.range x.numVars) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.numVars) *
        (((encDeclaredCSP encUnit x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * ((encDeclaredCSP encUnit x).length + 1) ^ b_space) :=
  CSP.exists_declaredCounter_finiteDomain encUnit 3 2 (semNeq 3)

-- Native occurring-variable exact counting on `Fin 3`
example :
    ∃ (count : CSP Unit ℕ → ℕ) (T S : CSP Unit ℕ → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encCSP encUnit encNat) encNat T S ∧
      (∀ F : CSP Unit ℕ, (∀ c ∈ F, c.scope.length ≤ 2) → count F = F.modelCount (semNeq 3)) ∧
      (∀ F : CSP Unit ℕ, (T F : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale F.numVars) *
        (((encCSP encUnit encNat F).length : ℝ) + 1) ^ e) + c) ∧
      (∀ F : CSP Unit ℕ, S F ≤ a * ((encCSP encUnit encNat F).length + 1) ^ b_space) :=
  CSP.exists_modelCounter_finiteDomain encUnit encNat 3 2 (semNeq 3)

-- Subexponential-time decision for bounded-arity CSP on `Fin 3`
example : DecidableInSubexpTime (CSP.KCSP 2 (semNeq 3)) (encCSP encUnit encNat) CSP.numVars :=
  CSP.decidableInSubexpTime_finiteDomainKCSP encUnit encNat 3 2 (semNeq 3)

end CslibFrontierTests.FiniteCSP
end Section_FiniteCSP

/-! ## Finite-domain exact-arity CSP unit tests -/
namespace Section_FiniteDomainCSP
namespace CslibFrontierTests.FiniteDomainCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.FinCSP Turing.MultiTapeTM

/-- Binary disequality (`K₃`) constraint language on `Fin 3`. -/
private def neqArity : Unit → ℕ := fun _ ↦ 2

private def neqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a != b
  | (), _ => false

/-- Binary equality constraint language on `Fin 3`. -/
private def eqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a == b
  | (), _ => false

-- Shared definition check: `ExactCSPSAT Bool` agrees definitionally with `CSPSAT`.
example {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ExactCSPSAT Bool arity sem = CSPSAT arity sem :=
  rfl

-- 3-coloring of `K₃` is satisfiable; a self-loop or malformed scope is rejected.
example : [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩] ∈ ExactCSPSAT (Fin 3) neqArity neqSem := by
  refine ⟨by decide, fun v ↦ ⟨v % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  decide

example : [⟨(), [7, 7]⟩] ∉ ExactCSPSAT (Fin 3) neqArity neqSem := by
  rintro ⟨_, σ, hσ⟩
  simp [CSP.eval, Constraint.eval, neqSem] at hσ

example : [⟨(), [0]⟩] ∉ ExactCSPSAT (Fin 3) neqArity (fun _ _ ↦ true) := by
  rintro ⟨hwf, _⟩
  have h := hwf ⟨(), [0]⟩ (by simp)
  norm_num [neqArity] at h

-- Empty domain: even the empty conjunction has no assignment `ℕ → Empty`.
example : ([] : CSP Unit ℕ) ∉ ExactCSPSAT Empty neqArity (fun _ _ ↦ true) := by
  rintro ⟨_, σ, _⟩
  exact (σ 0).elim

-- Connected-component equality contraction: undirected symmetry, transitive chains, isolated
-- vertices, and out-of-range endpoints ignored.
example : eqRepTable 4 [(0, 2), (2, 1)] = [0, 0, 0, 3] := by decide
example : eqRepTable 3 [(0, 5), (5, 2)] = [0, 1, 2] := by decide

-- Finite-domain Inv–Pol: the diagonal equality relation on `Fin 3` is preserved by all operations.
example : Nonempty (PPDefEq neqArity neqSem
    ({a : Fin 2 → Fin 3 | a 0 = a 1} : Set (Fin 2 → Fin 3))) := by
  refine exists_ppDefEq_of_polymorphisms neqArity neqSem _ ⟨fun _ ↦ 0, rfl⟩ ?_
  intro k _ f _ a ha
  exact congrArg f (funext fun j ↦ ha j)

-- Core witness: `K₃` disequality on `Fin 3` is a core.
private theorem isCore_neq : IsCore neqArity neqSem := by
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hmem : (fun i : Fin (neqArity ()) ↦ if i.val = 0 then x else y) ∈
        CSP.relation neqArity neqSem () := by
      rw [CSP.mem_relation_iff]
      simp [neqArity, neqSem, List.ofFn_succ, hne]
    have hres := CSP.mem_relation_iff.mp (he () (fun _ i ↦ if i.val = 0 then x else y)
      (fun _ ↦ hmem))
    simp [neqArity, neqSem, List.ofFn_succ, hxy] at hres
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

-- Non-core witness: binary equality on `Fin 3` admits a constant (non-bijective) endomorphism.
example : ¬ IsCore neqArity eqSem := by
  intro hcore
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 1 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbij := hcore (fun _ ↦ 0) hconst
  have h01 : (0 : Fin 3) = 1 := hbij.1 rfl
  exact absurd h01 (by decide)

-- Empty-relation source language for exercising `polyTimeReducible_of_polymorphisms_all_arities`:
-- `false` is the empty unary relation; `true` is binary disequality on `Fin 3`.
private def emptyAndNeqArity : Bool → ℕ
  | false => 1
  | true => 2

private def emptyAndNeqSem : Bool → List (Fin 3) → Bool
  | false, _ => false
  | true, [a, b] => a != b
  | true, _ => false

example : CSP.relation emptyAndNeqArity emptyAndNeqSem false = ∅ := by
  ext a
  simp [emptyAndNeqSem]

-- `polyTimeReducible_of_polymorphisms_all_arities` reduces `emptyAndNeq` (containing an empty
-- source relation) to `neq` because `neq` has no nullary polymorphism.
example (encUnit : Unit ↪ List Bool) :
    PolyTimeReducible (encCSP encBool encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) emptyAndNeqArity emptyAndNeqSem)
      (ExactCSPSAT (Fin 3) neqArity neqSem) := by
  refine polyTimeReducible_of_polymorphisms_all_arities encBool encUnit
    emptyAndNeqArity emptyAndNeqSem neqArity neqSem ?_
  intro k f hf r
  cases r with
  | true => exact hf ()
  | false =>
    cases k with
    | zero =>
      exfalso
      let mat : Fin 0 → Fin (neqArity ()) → Fin 3 := fun j ↦ j.elim0
      have hbad := hf () mat (fun j ↦ j.elim0)
      rw [CSP.mem_relation_iff] at hbad
      have hconst : (fun i : Fin (neqArity ()) ↦ f (fun j ↦ mat j i)) = fun _ ↦ f Fin.elim0 :=
        funext fun _ ↦ congrArg f (funext fun j ↦ j.elim0)
      rw [hconst] at hbad
      simp [neqArity, neqSem, List.ofFn_succ] at hbad
    | succ k' =>
      intro a ha
      have h0 := CSP.mem_relation_iff.mp (ha 0)
      simp [emptyAndNeqSem] at h0

-- Contrast on the nullary boundary: every positive-arity polymorphism of `eqSem` vacuously
-- preserves the empty relation, whereas the nullary constant `0` preserves `eqSem` but not `∅`.
example : ¬ (∀ (k : ℕ) (f : (Fin k → Fin 3) → Fin 3),
    CSP.HasPolymorphism neqArity eqSem f →
    CSP.HasPolymorphism emptyAndNeqArity emptyAndNeqSem f) := by
  intro hall
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 0 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbad := hall 0 (fun _ ↦ 0) hconst false (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  rw [CSP.mem_relation_iff] at hbad
  simp [emptyAndNeqSem] at hbad

-- Core-with-constants reduction on `K₃` (`Fin 3`).
example (encUnit : Unit ↪ List Bool) (encFin3 : Fin 3 ↪ List Bool) :
    PolyTimeReducible (encCSP (encSum encUnit encFin3) encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) (arityWithConsts neqArity) (semWithConsts neqSem))
      (ExactCSPSAT (Fin 3) neqArity neqSem) :=
  polyTimeReducible_core_with_constants encUnit encFin3 neqArity neqSem isCore_neq

/-! ### Non-vacuity and boundary witnesses for `FiniteDomain.Hardness` -/

/-- `K₃` with a twin fourth vertex (`3` behaves identically to `0`): non-core retracting onto a
3-element core. -/
private def twinK3Retract : Fin 4 → Fin 4
  | ⟨3, _⟩ => 0
  | x => x

private def twinK3Sem : Unit → List (Fin 4) → Bool
  | (), [a, b] => twinK3Retract a != twinK3Retract b
  | (), _ => false

private theorem twinK3Retract_idem (x : Fin 4) :
    twinK3Retract (twinK3Retract x) = twinK3Retract x := by
  revert x; decide

private theorem hasPolymorphism_twinK3Retract :
    CSP.HasPolymorphism neqArity twinK3Sem (fun x : Fin 1 → Fin 4 ↦ twinK3Retract (x 0)) := by
  intro r a ha
  cases r
  have h0 := CSP.mem_relation_iff.mp (ha 0)
  rw [CSP.mem_relation_iff, show List.ofFn (fun i ↦ twinK3Retract (a 0 i)) =
      (List.ofFn (a 0)).map twinK3Retract by rw [List.map_ofFn]; rfl]
  rcases List.length_eq_two.mp (by rw [List.length_ofFn]; rfl : (List.ofFn (a 0)).length = 2) with
    ⟨x, y, hxy⟩
  rw [hxy] at h0 ⊢
  simpa [twinK3Sem, twinK3Retract_idem] using h0

-- Non-core witness: `twinK3Sem` is not a core because `twinK3Retract` is a non-injective
-- endomorphism (`twinK3Retract 0 = twinK3Retract 3`).
example : ¬ IsCore neqArity twinK3Sem := by
  intro hcore
  have h03 : (0 : Fin 4) = 3 := (hcore twinK3Retract hasPolymorphism_twinK3Retract).1 rfl
  exact absurd h03 (by decide)

-- Explicit idempotent core retraction witness on `twinK3Sem`: `twinK3Retract` is idempotent,
-- preserves `twinK3Sem`, and its 3-element range `{0, 1, 2}` is a core.
example :
    CSP.HasPolymorphism neqArity twinK3Sem (fun x : Fin 1 → Fin 4 ↦ twinK3Retract (x 0)) ∧
    (∀ x : Fin 4, twinK3Retract (twinK3Retract x) = twinK3Retract x) ∧
    IsCore neqArity (restrictSem twinK3Sem (Set.range twinK3Retract)) := by
  refine ⟨hasPolymorphism_twinK3Retract, twinK3Retract_idem, ?_⟩
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨ax, hax⟩ := x.property
    obtain ⟨ay, hay⟩ := y.property
    have hne' : twinK3Retract x.val ≠ twinK3Retract y.val := by
      rw [← hax, ← hay, twinK3Retract_idem, twinK3Retract_idem]
      intro h
      exact hne (Subtype.ext (hax.symm.trans (h.trans hay)))
    have hmem : (fun i : Fin (neqArity ()) ↦ if i.val = 0 then x else y) ∈
        CSP.relation neqArity (restrictSem twinK3Sem (Set.range twinK3Retract)) () := by
      rw [CSP.mem_relation_iff]
      simp [neqArity, restrictSem, twinK3Sem, List.ofFn_succ, hne']
    have hres := CSP.mem_relation_iff.mp
      (he () (fun _ i ↦ if i.val = 0 then x else y) (fun _ ↦ hmem))
    simp [neqArity, restrictSem, twinK3Sem, List.ofFn_succ, hxy] at hres
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

-- Negative boundary witness: binary equality `eqSem` on `Fin 3` fails the projection-quotient
-- hypothesis `hproj` of `npComplete_of_proj_quotient_on_core` because any core image has size ≤ 1,
-- so no `ProjQuotient` exists (in particular no surjective `Q.coord : Q.dom → Bool`).
example : ¬ ∃ r : Fin 3 → Fin 3,
    CSP.HasPolymorphism neqArity eqSem (fun x : Fin 1 → Fin 3 ↦ r (x 0)) ∧
    IsCore neqArity (restrictSem eqSem (Set.range r)) ∧
    Nonempty (Cslib.Logic.Polymorphism.AlgProjQuotient
      (@constPolyIdemAlg (Set.range r) Unit (Classical.decEq _) neqArity
        (restrictSem eqSem (Set.range r)))) := by
  rintro ⟨r, _, hcore, ⟨Q⟩⟩
  obtain ⟨s₀, hs₀⟩ := Q.surj false
  obtain ⟨s₁, hs₁⟩ := Q.surj true
  have hne : s₀ ≠ s₁ := fun heq ↦ by
    rw [heq, hs₁] at hs₀
    exact Bool.false_ne_true hs₀.symm
  have hvalNe : s₀.val ≠ s₁.val := fun heq ↦ hne (Subtype.ext heq)
  obtain ⟨i, hi⟩ : ∃ i : Fin Q.dim, s₀.val i ≠ s₁.val i := by
    by_contra hall; push Not at hall; exact hvalNe (funext hall)
  have hconst : CSP.HasPolymorphism neqArity (restrictSem eqSem (Set.range r))
      (fun _ : Fin 1 → Set.range r ↦ s₀.val i) := by
    intro u _ _
    cases u
    rw [CSP.mem_relation_iff]
    simp [neqArity, restrictSem, eqSem, List.ofFn_succ]
  exact hi ((hcore (fun _ ↦ s₀.val i) hconst).1 rfl).symm

-- Positive witness: `SelfDualThreeSAT` satisfies the projection-quotient hypothesis `hproj` of
-- `npComplete_of_proj_quotient_on_core` (`r = id`, `dim = 1`, `dom = Set.univ`,
-- `coord t = (t.val 0).val`).
private theorem not_hasSchaefer_selfDualThreeSAT :
    ¬ CSP.HasSchaeferPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem := by
  rintro (h | h | h | h | h | h)
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun _ : Fin 4 ↦ false) = true :=
      h ⟨true, true, true⟩ (fun _ ↦ ![false, true, false, false]) (fun _ ↦ by
        dsimp only [CSP.relation, Set.mem_ofPred_eq]; decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun _ : Fin 4 ↦ true) = true :=
      h ⟨true, true, true⟩ (fun _ ↦ ![false, true, false, false]) (fun _ ↦ by
        dsimp only [CSP.relation, Set.mem_ofPred_eq]; decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦
          (![false, true, false, false] i) && (![false, false, true, false] i)) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ if j = 0 then ![false, true, false, false] else ![false, false, true, false])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨false, false, false⟩
        (List.ofFn fun i : Fin 4 ↦
          (![false, false, true, true] i) || (![false, true, false, true] i)) = true :=
      h ⟨false, false, false⟩
        (fun j ↦ if j = 0 then ![false, false, true, true] else ![false, true, false, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦ Cslib.majority 3 fun j : Fin 3 ↦
          match j with
          | ⟨0, _⟩ => ![false, true, false, false] i
          | ⟨1, _⟩ => ![false, false, true, false] i
          | ⟨2, _⟩ => ![false, false, false, true] i) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ match j with
          | ⟨0, _⟩ => ![false, true, false, false]
          | ⟨1, _⟩ => ![false, false, true, false]
          | ⟨2, _⟩ => ![false, false, false, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad
  · have hbad : SelfDualThreeSAT.sem ⟨true, true, true⟩
        (List.ofFn fun i : Fin 4 ↦ Cslib.parity 3 fun j : Fin 3 ↦
          match j with
          | ⟨0, _⟩ => ![false, true, true, false] i
          | ⟨1, _⟩ => ![false, true, false, true] i
          | ⟨2, _⟩ => ![false, false, true, true] i) = true :=
      h ⟨true, true, true⟩
        (fun j ↦ match j with
          | ⟨0, _⟩ => ![false, true, true, false]
          | ⟨1, _⟩ => ![false, true, false, true]
          | ⟨2, _⟩ => ![false, false, true, true])
        (fun j ↦ by rw [CSP.mem_relation_iff]; fin_cases j <;> decide)
    exact Bool.false_ne_true hbad

private theorem isCore_selfDualThreeSAT_range_id :
    IsCore SelfDualThreeSAT.arity (restrictSem SelfDualThreeSAT.sem (Set.range id)) := by
  intro e he
  let eB : Bool → Bool := fun b ↦ (e ⟨b, ⟨b, rfl⟩⟩).val
  have heB : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem
      (fun x : Fin 1 → Bool ↦ eB (x 0)) := by
    intro s a ha
    have hres := he s (fun j i ↦ ⟨a j i, ⟨a j i, rfl⟩⟩) fun j ↦ by
      rw [CSP.mem_relation_iff]
      simpa [restrictSem, List.map_ofFn, Function.comp_def] using CSP.mem_relation_iff.mp (ha j)
    rw [CSP.mem_relation_iff] at hres ⊢
    simpa [restrictSem, List.map_ofFn, Function.comp_def, eB] using hres
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hxv : x.val ≠ y.val := fun h ↦ hne (Subtype.ext h)
    have heq : eB false = eB true := by
      have hval := congrArg Subtype.val hxy
      rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩
      · exact absurd rfl hxv
      · exact hval
      · exact hval.symm
      · exact absurd rfl hxv
    have hconst : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem
        (fun _ : Fin 1 → Bool ↦ eB false) := by
      have hfun : (fun x : Fin 1 → Bool ↦ eB (x 0)) = (fun _ : Fin 1 → Bool ↦ eB false) := by
        funext a; cases a 0
        · rfl
        · exact heq.symm
      rwa [hfun] at heB
    cases hval : eB false
    · exact not_hasSchaefer_selfDualThreeSAT (Or.inl (hval ▸ hconst))
    · exact not_hasSchaefer_selfDualThreeSAT (Or.inr (Or.inl (hval ▸ hconst)))
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

example : NPComplete SelfDualThreeSAT.enc
    (ExactCSPSAT Bool SelfDualThreeSAT.arity SelfDualThreeSAT.sem) := by
  refine npComplete_of_proj_quotient_on_core SelfDualThreeSAT.encSign
    SelfDualThreeSAT.arity SelfDualThreeSAT.sem ?_
  refine ⟨id, fun _ ↦ isPolymorphism_projection (0 : Fin 1) _,
    isCore_selfDualThreeSAT_range_id, ⟨{
      dim := 1
      dom := Set.univ
      isSubalg := fun _ _ _ _ ↦ Set.mem_univ _
      coord := fun t ↦ (t.val 0).val
      surj := fun b ↦ ⟨⟨fun _ ↦ ⟨b, ⟨b, rfl⟩⟩, Set.mem_univ _⟩, rfl⟩
      proj := ?_
    }⟩⟩
  rintro m ⟨f, hm, hf⟩
  let fB : (Fin m → Bool) → Bool := fun a ↦ (f (fun j ↦ ⟨a j, ⟨a j, rfl⟩⟩)).val
  have hfB : CSP.HasPolymorphism SelfDualThreeSAT.arity SelfDualThreeSAT.sem fB := by
    intro s a ha
    have hres := hf (Sum.inl s) (fun j i ↦ ⟨a j i, ⟨a j i, rfl⟩⟩) fun j ↦ by
      rw [CSP.mem_relation_iff]
      simpa [arityWithConsts, semWithConsts, restrictSem, List.map_ofFn, Function.comp_def] using
        CSP.mem_relation_iff.mp (ha j)
    rw [CSP.mem_relation_iff] at hres ⊢
    simpa [arityWithConsts, semWithConsts, restrictSem, List.map_ofFn, Function.comp_def, fB]
      using hres
  have hfFalse : fB (fun _ ↦ false) = false := by
    have hres := hf (Sum.inr ⟨false, ⟨false, rfl⟩⟩)
      (fun _ _ ↦ ⟨false, ⟨false, rfl⟩⟩) (fun _ ↦ by
        rw [CSP.mem_relation_iff]
        simp [arityWithConsts, semWithConsts, List.ofFn_succ])
    rw [CSP.mem_relation_iff] at hres
    have hEq : f (fun _ ↦ ⟨false, ⟨false, rfl⟩⟩) = ⟨false, ⟨false, rfl⟩⟩ := by
      simpa [arityWithConsts, semWithConsts, List.ofFn_succ] using hres
    exact congrArg Subtype.val hEq
  obtain ⟨idx, hproj | hneg⟩ :=
    CSP.projection_or_negation_of_not_hasSchaeferPolymorphism
      SelfDualThreeSAT.arity SelfDualThreeSAT.sem not_hasSchaefer_selfDualThreeSAT hm hfB
  · exact ⟨idx, fun xs ↦ congrFun hproj (fun j ↦ ((xs j).val 0).val)⟩
  · have := congrFun hneg (fun _ : Fin m ↦ false)
    rw [hfFalse] at this
    exact (Bool.false_ne_true this).elim

end CslibFrontierTests.FiniteDomainCSP
end Section_FiniteDomainCSP

/-! ## Finite-domain affine CSP and multi-prime coset boundary witnesses -/
namespace Section_FiniteDomainAffineCSP
namespace CslibFrontierTests.FiniteDomainAffineCSP

open Cslib.FieldOps Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.FinCSP Turing.MultiTapeTM

-- 1. Empty moduli (`ι = Empty`): empty system and `0 ≡ 0 (mod 2)` succeed; `0 ≡ 1 (mod 2)` fails.
example :
    (MultiPrimeCoset.solveLinear ⟨[], [], []⟩).map (·.witness) = some [] ∧
    (MultiPrimeCoset.solveLinear ⟨[], [⟨2, [], 2⟩], []⟩).map (·.witness) = some [] ∧
    MultiPrimeCoset.solveLinear ⟨[], [⟨2, [], 1⟩], []⟩ = none := by
  unfold MultiPrimeCoset.solveLinear MultiPrimeCoset.witness solvePrimeBlock
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 2. Empty relation and nullary relation constraints over `moduli = [2]`.
example :
    MultiPrimeCoset.solveLinear ⟨[2], [⟨2, [], 1⟩], []⟩ = none ∧
    MultiPrimeCoset.solveLinear ⟨[3], [⟨2, [], 1⟩], []⟩ = none := by
  unfold MultiPrimeCoset.solveLinear solvePrimeBlock equationToRow coordsOf
    affineCosetOfEquations affineCosetUniv addEquationsWith addEquation
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 3. Duplicate variables in a single equation: `x₀ + x₀ ≡ 1 (mod 3)` has `x₀ = 2`;
-- `x₀ + x₀ ≡ 1 (mod 2)` is infeasible because `2 ≡ 0 (mod 2)`.
example :
    (MultiPrimeCoset.solveLinear ⟨[3], [⟨3, [⟨0, 1⟩, ⟨0, 1⟩], 1⟩], []⟩).map (·.witness) =
      some [2] ∧
    MultiPrimeCoset.solveLinear ⟨[2], [⟨2, [⟨0, 1⟩, ⟨0, 1⟩], 1⟩], []⟩ = none := by
  unfold MultiPrimeCoset.solveLinear MultiPrimeCoset.witness solvePrimeBlock equationToRow coordsOf
    affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelStep dot
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 4. Repeated primes (`ZMod 2 × ZMod 2`) and distinct primes (`ZMod 2 × ZMod 3`).
example :
    (MultiPrimeCoset.solveLinear
      ⟨[2, 2], [⟨2, [⟨0, 1⟩, ⟨1, 1⟩], 1⟩, ⟨2, [⟨1, 1⟩], 0⟩], []⟩).map (·.witness) =
      some [1, 0] ∧
    (MultiPrimeCoset.solveLinear
      ⟨[2, 3], [⟨2, [⟨0, 1⟩], 1⟩, ⟨3, [⟨1, 2⟩], 1⟩], []⟩).map (·.witness) =
      some [1, 2] := by
  unfold MultiPrimeCoset.solveLinear MultiPrimeCoset.witness solvePrimeBlock equationToRow coordsOf
    affineCosetOfEquations affineCosetUniv addEquationsWith addEquation kernelStep dot
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 5. Infeasible system and disjoint coset intersection (combining equations and `cosets`).
example :
    let line : PrimeCosetBlock := ⟨5, [0, 1], ⟨2, [0, 1], [[1, 4], [0, 0]]⟩⟩
    MultiPrimeCoset.solveLinear
      ⟨[5, 5], [⟨5, [⟨0, 1⟩, ⟨1, 1⟩], 1⟩, ⟨5, [⟨0, 1⟩, ⟨1, 1⟩], 2⟩], []⟩ = none ∧
    (MultiPrimeCoset.solveLinear
      ⟨[5, 5], [⟨5, [⟨0, 1⟩], 3⟩], [line]⟩).map (·.witness) = some [3, 3] ∧
    MultiPrimeCoset.solveLinear
      ⟨[5, 5], [⟨5, [⟨0, 1⟩, ⟨1, 1⟩], 2⟩], [line]⟩ = none := by
  unfold MultiPrimeCoset.solveLinear MultiPrimeCoset.witness solvePrimeBlock equationToRow coordsOf
    liftBlockCoset affineCosetOfEquations affineCosetIntersect AffineCoset.isWellFormed
    affineCosetUniv addEquationsWith addEquation kernelBasisWord kernelStep dot
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 5b. Interleaved repeated primes, strict/permuted-subset `PrimeCosetBlock` (exercising nonempty
-- `free` in `liftBlockCoset`), and an empty-coordinate block at a prime absent from `moduli`.
example :
    let permBlock : PrimeCosetBlock := ⟨5, [2, 0], ⟨2, [1, 3], [[1, 1], [0, 0]]⟩⟩
    (MultiPrimeCoset.solveLinear
      ⟨[2, 3, 2], [⟨2, [⟨0, 1⟩, ⟨2, 1⟩], 1⟩, ⟨2, [⟨2, 1⟩], 0⟩, ⟨3, [⟨1, 2⟩], 1⟩], []⟩).map
        (·.witness) = some [1, 2, 0] ∧
    (MultiPrimeCoset.solveLinear
      ⟨[5, 5, 5], [⟨5, [⟨1, 1⟩], 4⟩, ⟨5, [⟨2, 1⟩], 2⟩], [permBlock]⟩).map (·.witness) =
      some [4, 4, 2] ∧
    MultiPrimeCoset.solveLinear
      ⟨[5, 5, 5], [⟨5, [⟨0, 1⟩], 0⟩, ⟨5, [⟨2, 1⟩], 0⟩], [permBlock]⟩ = none ∧
    (MultiPrimeCoset.solveLinear
      ⟨[3], [⟨3, [⟨0, 1⟩], 2⟩], [⟨5, [], ⟨0, [], []⟩⟩]⟩).map (·.witness) = some [2] := by
  unfold MultiPrimeCoset.solveLinear MultiPrimeCoset.witness solvePrimeBlock equationToRow coordsOf
    liftBlockCoset affineCosetOfEquations affineCosetIntersect AffineCoset.isWellFormed
    affineCosetUniv addEquationsWith addEquation kernelBasisWord kernelStep dot
    zmodBinOps zmodOps BinaryGcd.modInv
  decide

-- 6. Empty index type `ι = Empty`, empty `Rel = Empty`, empty relation, and nullary relations
-- satisfy the headline signature `exactCSPSAT_mem_P_of_affineMaltsev`.
example :
    ExactCSPSAT (∀ i : Empty, ZMod (Empty.elim i)) (fun _ : Unit ↦ 0) (fun _ _ ↦ true) ∈
      P (encCSP encUnit encNat) :=
  let _ : ∀ i : Empty, Fact (Nat.Prime (Empty.elim i)) := fun i ↦ i.elim
  exactCSPSAT_mem_P_of_affineMaltsev Empty.elim encUnit _ _ (fun _ _ _ ↦ rfl)

example :
    ExactCSPSAT (∀ i : Empty, ZMod (Empty.elim i)) (fun _ : Unit ↦ 1) (fun _ _ ↦ false) ∈
      P (encCSP encUnit encNat) :=
  let _ : ∀ i : Empty, Fact (Nat.Prime (Empty.elim i)) := fun i ↦ i.elim
  exactCSPSAT_mem_P_of_affineMaltsev Empty.elim encUnit _ _ (fun _ _ ha ↦ ha 0)

example :
    ExactCSPSAT (∀ i : Empty, ZMod (Empty.elim i)) (fun _ : Unit ↦ 0) (fun _ _ ↦ false) ∈
      P (encCSP encUnit encNat) :=
  let _ : ∀ i : Empty, Fact (Nat.Prime (Empty.elim i)) := fun i ↦ i.elim
  exactCSPSAT_mem_P_of_affineMaltsev Empty.elim encUnit _ _ (fun _ _ ha ↦ ha 0)

example :
    ExactCSPSAT (∀ _ : Fin 2, ZMod 2) Empty.elim (fun r ↦ r.elim) ∈
      P (encCSP Function.Embedding.ofIsEmpty encNat) :=
  exactCSPSAT_mem_P_of_affineMaltsev (fun _ ↦ 2) Function.Embedding.ofIsEmpty _ _ (fun r ↦ r.elim)

-- 7. Repeated primes (`ZMod 2 × ZMod 2`) and distinct primes (`ZMod 2 × ZMod 3`) with duplicate
-- scope variables: equality relation `x = y` is affine-Maltsev-closed.
private def eqModSem {p : Fin 2 → ℕ} : Unit → List (∀ i, ZMod (p i)) → Bool
  | (), [a, b] => decide (a = b)
  | (), _ => false

private theorem hasPolymorphism_eqModSem {p : Fin 2 → ℕ} :
    CSP.HasPolymorphism (fun _ : Unit ↦ 2) (eqModSem (p := p))
      (fun x : Fin 3 → (∀ i, ZMod (p i)) ↦ x 0 - x 1 + x 2) := by
  intro r a ha
  cases r
  have h (j : Fin 3) : a j 0 = a j 1 := by
    have hj := CSP.mem_relation_iff.mp (ha j)
    simpa [eqModSem, List.ofFn_succ] using hj
  rw [CSP.mem_relation_iff]
  simp [eqModSem, List.ofFn_succ, h 0, h 1, h 2]

example :
    ExactCSPSAT (∀ _ : Fin 2, ZMod 2) (fun _ : Unit ↦ 2) eqModSem ∈
      P (encCSP encUnit encNat) :=
  exactCSPSAT_mem_P_of_affineMaltsev (fun _ ↦ 2) encUnit _ _ hasPolymorphism_eqModSem

example :
    ExactCSPSAT (∀ i : Fin 2, ZMod (if i = 0 then 2 else 3)) (fun _ : Unit ↦ 2) eqModSem ∈
      P (encCSP encUnit encNat) := by
  let _ : ∀ i : Fin 2, Fact (if i = 0 then 2 else 3).Prime := fun i ↦ by
    fin_cases i <;> exact ⟨by decide⟩
  exact exactCSPSAT_mem_P_of_affineMaltsev _ encUnit _ _ hasPolymorphism_eqModSem

example :
    ([⟨(), [0, 0]⟩] : CSP Unit ℕ) ∈
      ExactCSPSAT (∀ _ : Fin 2, ZMod 2) (fun _ : Unit ↦ 2) eqModSem := by
  refine ⟨by decide, fun _ _ ↦ 0, ?_⟩
  decide

end CslibFrontierTests.FiniteDomainAffineCSP
end Section_FiniteDomainAffineCSP

/-! ## Finite-domain cycle-consistency and semilattice CSP boundary witnesses -/
namespace Section_FiniteDomainCycleConsistency
namespace CslibFrontierTests.FiniteDomainCycleConsistency

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.FinCSP Turing.MultiTapeTM

-- 1. Empty `D`, singleton `D`, empty `Rel`, empty relation, and nullary relations satisfy
-- `exactCSPSAT_mem_P_of_semilattice`.
example :
    ExactCSPSAT Empty (fun _ : Unit ↦ 1) (fun _ _ ↦ true) ∈ P (encCSP encUnit encNat) :=
  exactCSPSAT_mem_P_of_semilattice encUnit _ _ (fun x _ ↦ x)
    (fun x ↦ x.elim) (fun x ↦ x.elim) (fun x ↦ x.elim) (fun _ a _ ↦ (a 0 0).elim)

example :
    ExactCSPSAT PUnit (fun _ : Unit ↦ 2) (fun _ _ ↦ true) ∈ P (encCSP encUnit encNat) :=
  exactCSPSAT_mem_P_of_semilattice encUnit _ _ (fun _ _ ↦ PUnit.unit)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

example :
    ExactCSPSAT (Fin 3) Empty.elim (fun r ↦ r.elim) ∈
      P (encCSP Function.Embedding.ofIsEmpty encNat) :=
  exactCSPSAT_mem_P_of_semilattice Function.Embedding.ofIsEmpty _ _ min
    min_self min_comm min_assoc (fun r ↦ r.elim)

example :
    ExactCSPSAT (Fin 3) (fun _ : Unit ↦ 1) (fun _ _ ↦ false) ∈ P (encCSP encUnit encNat) :=
  exactCSPSAT_mem_P_of_semilattice encUnit _ _ min
    min_self min_comm min_assoc (fun _ _ ha ↦ ha 0)

example :
    ExactCSPSAT (Fin 3) (fun _ : Unit ↦ 0) (fun _ _ ↦ true) ∈ P (encCSP encUnit encNat) ∧
    ExactCSPSAT (Fin 3) (fun _ : Unit ↦ 0) (fun _ _ ↦ false) ∈ P (encCSP encUnit encNat) :=
  ⟨exactCSPSAT_mem_P_of_semilattice encUnit _ _ min
      min_self min_comm min_assoc (fun _ _ _ ↦ rfl),
   exactCSPSAT_mem_P_of_semilattice encUnit _ _ min
      min_self min_comm min_assoc (fun _ _ ha ↦ ha 0)⟩

-- 2. Nullary multi-sorted constraints (true vs false) and duplicate scope variables.
example :
    let nullaryTrue : MultiSortedCSP := ⟨0, [], [⟨[], [[]]⟩]⟩
    let nullaryFalse : MultiSortedCSP := ⟨0, [], [⟨[], []⟩]⟩
    let dupUnsat : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 1], [1, 0]]⟩]⟩
    let dupMixed : MultiSortedCSP := ⟨1, [[0, 1]], [⟨[0, 0], [[0, 0], [0, 1], [1, 1]]⟩]⟩
    (nullaryTrue.cycleConsistentClosure 2).isLocallyNonempty = true ∧
    (nullaryFalse.cycleConsistentClosure 2).isLocallyNonempty = false ∧
    (dupUnsat.cycleConsistentClosure 2).isLocallyNonempty = false ∧
    (dupUnsat.cycleConsistentClosure 2).domains = [[]] ∧
    ((dupMixed.cycleConsistentClosure 2).constraints.map fun c => (c.scope, c.tuples)) =
      [([0, 0], [[0, 0], [1, 1]])] := by
  decide

-- 3. Non-1-consistent pruning: unsupported domain value `1` on variable `0` is removed.
example :
    let non1C : MultiSortedCSP := ⟨2, [[0, 1], [0, 1]], [⟨[0, 1], [[0, 0], [0, 1]]⟩]⟩
    (non1C.cycleConsistentClosure 2).domains = [[0], [0, 1]] ∧
    (non1C.cycleConsistentClosure 2).isLocallyNonempty = true := by
  decide

-- 4. 2-coloring of odd cycle K₃ is 1-consistent, NOT cycle-consistent, and pruned to empty.
private def k3TwoColor : MultiSortedCSP :=
  ⟨3, [[0, 1], [0, 1], [0, 1]],
    [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩, ⟨[2, 0], [[0, 1], [1, 0]]⟩]⟩

example : k3TwoColor.Is1Consistent 2 := by
  refine ⟨?_, ?_⟩
  · intro c hc t _
    simp only [k3TwoColor, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
    · refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · have hlt := (t 0).isLt
          change (t 0).val ∈ [0, 1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        · have hlt := (t 1).isLt
          change (t 1).val ∈ [0, 1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro c hc i a _
    simp only [k3TwoColor, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
    · fin_cases i
      · refine ⟨![a, ⟨1 - a.val, by omega⟩], ?_, rfl⟩
        change List.ofFn (fun k : Fin 2 => (![a, ⟨1 - a.val, by omega⟩] k).val) ∈ [[0, 1], [1, 0]]
        fin_cases a <;> decide
      · refine ⟨![⟨1 - a.val, by omega⟩, a], ?_, rfl⟩
        change List.ofFn (fun k : Fin 2 => (![⟨1 - a.val, by omega⟩, a] k).val) ∈ [[0, 1], [1, 0]]
        fin_cases a <;> decide

example : ¬ k3TwoColor.IsCycleConsistent 2 := by
  intro hcc
  let c01 : MultiConstraint := ⟨[0, 1], [[0, 1], [1, 0]]⟩
  let c12 : MultiConstraint := ⟨[1, 2], [[0, 1], [1, 0]]⟩
  let c20 : MultiConstraint := ⟨[2, 0], [[0, 1], [1, 0]]⟩
  let p : List PathStep := [⟨c01, 0, 1⟩, ⟨c12, 0, 1⟩, ⟨c20, 0, 1⟩]
  have hp : k3TwoColor.IsPath 0 0 p :=
    ⟨1, ⟨by simp [k3TwoColor, c01], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
      ⟨2, ⟨by simp [k3TwoColor, c12], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
        ⟨0, ⟨by simp [k3TwoColor, c20], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩, rfl⟩⟩⟩
  have hmem := hcc.2 0 (by decide) (0 : Fin 2) (by simp [MultiSortedCSP.domSet, k3TwoColor]) p hp
  rcases hmem with ⟨b1, ⟨_, _, t1, ht1, h1a, h1b⟩, b2, ⟨_, _, t2, ht2, h2a, h2b⟩,
    b3, ⟨_, _, t3, ht3, h3a, h3b⟩, h3eq⟩
  have hstep : ∀ (t : Fin 2 → Fin 2), List.ofFn (fun k => (t k).val) ∈ [[0, 1], [1, 0]] →
      (t 0).val ≠ (t 1).val := by
    intro t ht
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
      List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at ht
    rcases ht with ⟨h0v, h1v⟩ | ⟨h0v, h1v⟩ <;> omega
  have hne1 : (t1 0).val ≠ (t1 1).val := hstep t1 ht1
  have hne2 : (t2 0).val ≠ (t2 1).val := hstep t2 ht2
  have hne3 : (t3 0).val ≠ (t3 1).val := hstep t3 ht3
  have h1a' : (t1 0).val = 0 := congrArg Fin.val h1a
  have h1b' : (t1 1).val = b1.val := congrArg Fin.val h1b
  have h2a' : (t2 0).val = b1.val := congrArg Fin.val h2a
  have h2b' : (t2 1).val = b2.val := congrArg Fin.val h2b
  have h3a' : (t3 0).val = b2.val := congrArg Fin.val h3a
  have h3b' : (t3 1).val = b3.val := congrArg Fin.val h3b
  have hb3 : b3.val = 0 := congrArg Fin.val h3eq
  have hb1lt := b1.isLt
  have hb2lt := b2.isLt
  omega

example :
    (k3TwoColor.cycleConsistentClosure 2).domains = [[], [], []] ∧
    (k3TwoColor.cycleConsistentClosure 2).isLocallyNonempty = false := by
  decide

-- 5. Linked vs unlinked cycle-consistent instances:
-- (a) 2-coloring of C₄ is cycle-consistent and unlinked: `closureRound 2` fixes all domains,
--     `(0, 0) ∈ linkedRel`, and `(0, 1) ∉ linkedRel` (every closed path has even length).
private def c4TwoColor : MultiSortedCSP :=
  ⟨4, [[0, 1], [0, 1], [0, 1], [0, 1]],
    [⟨[0, 1], [[0, 1], [1, 0]]⟩, ⟨[1, 2], [[0, 1], [1, 0]]⟩,
     ⟨[2, 3], [[0, 1], [1, 0]]⟩, ⟨[3, 0], [[0, 1], [1, 0]]⟩]⟩

example :
    (closureRound 2 c4TwoColor).domains = [[0, 1], [0, 1], [0, 1], [0, 1]] ∧
    (closureRound 2 c4TwoColor).isLocallyNonempty = true := by
  decide

example :
    ((0 : Fin 2), (0 : Fin 2)) ∈ c4TwoColor.linkedRel 2 0 ∧
    ((0 : Fin 2), (1 : Fin 2)) ∉ c4TwoColor.linkedRel 2 0 := by
  refine ⟨⟨by simp [MultiSortedCSP.domSet, c4TwoColor],
    by simp [MultiSortedCSP.domSet, c4TwoColor], [], rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, p, hp, hrel⟩
  have hinv : ∀ {u v : ℕ} {q : List PathStep} {a b : Fin 2},
      c4TwoColor.IsPath u v q → (a, b) ∈ pathRel 2 q →
      (a.val + u) % 2 = (b.val + v) % 2 := by
    intro u v q
    induction q generalizing u with
    | nil =>
      intro a b hq hr
      obtain rfl : u = v := hq
      obtain rfl : a = b := hr
      rfl
    | cons s qs ih =>
      intro a b ⟨z, ⟨hc, ⟨hi, hiu⟩, ⟨hj, hjz⟩⟩, hqs⟩ ⟨c, ⟨hi', hj', t, ht, hta, htc⟩, hrel'⟩
      rcases s with ⟨con, i, j⟩
      dsimp only at hc hi hj hiu hjz hi' hj' t ht hta htc
      have hstep : (a.val + u) % 2 = (c.val + z) % 2 := by
        simp only [c4TwoColor, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;>
        · have ht' : (t 0).val ≠ (t 1).val := by
            simp only [MultiConstraint.relSet, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
              Fin.isValue, Fin.succ_zero_eq_one, List.mem_cons, List.not_mem_nil, or_false,
              List.cons.injEq, and_true] at ht
            rcases ht with ⟨h0v, h1v⟩ | ⟨h0v, h1v⟩ <;> omega
          simp only [List.length_cons, List.length_nil] at hi hj
          have hi2 : i = 0 ∨ i = 1 := by omega
          have hj2 : j = 0 ∨ j = 1 := by omega
          rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;>
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hiu hjz
            have hta' := congrArg Fin.val hta
            have htc' := congrArg Fin.val htc
            dsimp only [Fin.zero_eta, Fin.mk_one] at hta' htc'
            have h0lt := (t 0).isLt
            have h1lt := (t 1).isLt
            omega
      exact hstep.trans (ih hqs hrel')
  have hbad := hinv hp hrel
  omega

-- (b) 3-coloring of K₃ is cycle-consistent and linked: `closureRound 3` fixes all domains and
--     `(0, 1) ∈ linkedRel 3 0`.
private def k3ThreeColor : MultiSortedCSP :=
  let neq3 := [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]
  ⟨3, [[0, 1, 2], [0, 1, 2], [0, 1, 2]],
    [⟨[0, 1], neq3⟩, ⟨[1, 2], neq3⟩, ⟨[2, 0], neq3⟩]⟩

example :
    (closureRound 3 k3ThreeColor).domains = [[0, 1, 2], [0, 1, 2], [0, 1, 2]] ∧
    (closureRound 3 k3ThreeColor).isLocallyNonempty = true := by
  decide

example : ((0 : Fin 3), (1 : Fin 3)) ∈ k3ThreeColor.linkedRel 3 0 := by
  let neq3 := [[0, 1], [0, 2], [1, 0], [1, 2], [2, 0], [2, 1]]
  let c01 : MultiConstraint := ⟨[0, 1], neq3⟩
  let c12 : MultiConstraint := ⟨[1, 2], neq3⟩
  let c20 : MultiConstraint := ⟨[2, 0], neq3⟩
  refine ⟨by simp [MultiSortedCSP.domSet, k3ThreeColor],
    by simp [MultiSortedCSP.domSet, k3ThreeColor],
    [⟨c01, 0, 1⟩, ⟨c12, 0, 1⟩, ⟨c20, 0, 1⟩], ?_, ?_⟩
  · exact ⟨1, ⟨by simp [k3ThreeColor, c01, neq3], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
      ⟨2, ⟨by simp [k3ThreeColor, c12, neq3], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩,
        ⟨0, ⟨by simp [k3ThreeColor, c20, neq3], ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩, rfl⟩⟩⟩
  · refine ⟨2, ⟨by decide, by decide, ![0, 2],
        by change List.ofFn (fun k : Fin 2 => (![(0 : Fin 3), 2] k).val) ∈ neq3; decide, rfl, rfl⟩,
      0, ⟨by decide, by decide, ![2, 0],
        by change List.ofFn (fun k : Fin 2 => (![(2 : Fin 3), 0] k).val) ∈ neq3; decide, rfl, rfl⟩,
      1, ⟨by decide, by decide, ![0, 1],
        by change List.ofFn (fun k : Fin 2 => (![(0 : Fin 3), 1] k).val) ∈ neq3; decide, rfl, rfl⟩,
      rfl⟩

-- 6. Concrete nontrivial 3-element semilattice CSP on `Fin 3` with `min` polymorphism:
--    `false` = binary `a ≤ b`, `true` = unary `a ∈ {1, 2}` (both preserved by `min`).
private def fin3MinArity : Bool → ℕ
  | false => 2
  | true => 1

private def fin3MinSem : Bool → List (Fin 3) → Bool
  | false, [a, b] => decide (a ≤ b)
  | true, [a] => decide (1 ≤ a.val)
  | _, _ => false

private theorem hasPolymorphism_fin3Min :
    CSP.HasPolymorphism fin3MinArity fin3MinSem (fun x : Fin 2 → Fin 3 ↦ min (x 0) (x 1)) := by
  intro r a ha
  cases r with
  | false =>
    have hof : ∀ f : Fin (fin3MinArity false) → Fin 3,
        List.ofFn f = [f ⟨0, by decide⟩, f ⟨1, by decide⟩] := fun _ => rfl
    have h0 := CSP.mem_relation_iff.mp (ha 0)
    have h1 := CSP.mem_relation_iff.mp (ha 1)
    rw [hof] at h0 h1
    rw [CSP.mem_relation_iff, hof]
    simp only [fin3MinSem, decide_eq_true_eq] at h0 h1 ⊢
    exact min_le_min h0 h1
  | true =>
    have hof : ∀ f : Fin (fin3MinArity true) → Fin 3,
        List.ofFn f = [f ⟨0, by decide⟩] := fun _ => rfl
    have h0 := CSP.mem_relation_iff.mp (ha 0)
    have h1 := CSP.mem_relation_iff.mp (ha 1)
    rw [hof] at h0 h1
    rw [CSP.mem_relation_iff, hof]
    simp only [fin3MinSem, decide_eq_true_eq] at h0 h1 ⊢
    exact le_min h0 h1

example :
    ExactCSPSAT (Fin 3) fin3MinArity fin3MinSem ∈ P (encCSP encBool encNat) :=
  exactCSPSAT_mem_P_of_semilattice encBool fin3MinArity fin3MinSem min
    min_self min_comm min_assoc hasPolymorphism_fin3Min

-- Concrete `cycleConsistentClosure 3` evaluation on the 3-element `min` semilattice language
-- (satisfiable chain `1 ≤ x₀ ≤ x₁` vs unsatisfiable chain `1 ≤ x₀ ≤ x₁ ≤ 0`).
example :
    let le3 := [[0, 0], [0, 1], [0, 2], [1, 1], [1, 2], [2, 2]]
    let satInst : MultiSortedCSP :=
      ⟨2, [[0, 1, 2], [0, 1, 2]], [⟨[0], [[1], [2]]⟩, ⟨[0, 1], le3⟩]⟩
    let unsatInst : MultiSortedCSP :=
      ⟨2, [[0, 1, 2], [0, 1, 2]], [⟨[0], [[1], [2]]⟩, ⟨[0, 1], le3⟩, ⟨[1], [[0]]⟩]⟩
    (satInst.cycleConsistentClosure 3).domains = [[1, 2], [1, 2]] ∧
    (satInst.cycleConsistentClosure 3).isLocallyNonempty = true ∧
    (unsatInst.cycleConsistentClosure 3).domains = [[], []] ∧
    (unsatInst.cycleConsistentClosure 3).isLocallyNonempty = false := by
  decide

end CslibFrontierTests.FiniteDomainCycleConsistency
end Section_FiniteDomainCycleConsistency
