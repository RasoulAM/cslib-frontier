/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Giant.PolyTime
import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for polynomial-time giant detection, affected points, and transitivity degree

External `module` usability client (without `import all`) exercising `Giant.PolyTime` across:

* Degenerate `deg = 0, 1, 2` boundary checks (`isGiant`, `isSymmetric`, `isKTransitive`,
  `transitivityDegree`).
* Concrete small-group witnesses (`S_3`, `A_3`, `A_4`, `V_4`, `D_4`) verifying exact giantness,
  symmetry, `k`-transitivity, and exact transitivity degrees.
* Extended-degree `BaseAction` witnesses demonstrating `buildGiantWitness` / `verifyGiantWitness`
  and affected vs unaffected points (`affectedPoints`, `unaffectedPoints`).
* External-module `ComputableInPolyTime` composition via `polytime`.
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.GiantCertsPolyTime

open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Giant
open Cslib.GroupTheory
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Degenerate `deg = 0, 1, 2` boundary witnesses -/

/-- Degenerate `deg = 0, 1, 2` checks for `isGiant`, `isSymmetric`, `isKTransitive`, and
`transitivityDegree`. -/
example :
    let g0 : PermGroupGen := ⟨0, [FinPerm.id 0, FinPerm.id 0]⟩
    let g1 : PermGroupGen := ⟨1, [FinPerm.id 1, FinPerm.id 1, FinPerm.id 1]⟩
    let g2Triv : PermGroupGen := ⟨2, []⟩
    let g2Sym : PermGroupGen := ⟨2, [swapPerm 2 0 1]⟩
    isGiant g0 = true ∧
      isSymmetric g0 = true ∧
      transitivityDegree g0 = 0 ∧
      isGiant g1 = true ∧
      isSymmetric g1 = true ∧
      transitivityDegree g1 = 1 ∧
      isGiant g2Triv = true ∧
      isSymmetric g2Triv = false ∧
      isKTransitive g2Triv 1 = false ∧
      transitivityDegree g2Triv = 0 ∧
      isGiant g2Sym = true ∧
      isSymmetric g2Sym = true ∧
      isKTransitive g2Sym 2 = true ∧
      transitivityDegree g2Sym = 2 := by
  intro g0 g1 g2Triv g2Sym
  simp only [g0, g1, g2Triv, g2Sym, isGiant, isSymmetric, isKTransitive, transitivityDegree, mem,
    memTable, buildTable, buildState_eq_iterate]
  decide

/-! ### 2. Concrete small-group witnesses (`S_3`, `A_3`, `A_4`, `V_4`, `D_4`) -/

/-- Pre-stepped Schreier-Sims table witnesses for `S_3`, `A_3`, `A_4`, `V_4`, and `D_4`:
exact giant detection, symmetry, `k`-transitivity, and transitivity degree. -/
example :
    let b3 := BaseOrder.standard 3
    let b4 := BaseOrder.standard 4
    let s3 : PermGroupGen := ⟨3, [⟨3, [1, 0, 2]⟩, ⟨3, [0, 2, 1]⟩]⟩
    let a3 : PermGroupGen := ⟨3, [⟨3, [1, 2, 0]⟩]⟩
    let a4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩, ⟨4, [1, 0, 3, 2]⟩]⟩
    let v4 : PermGroupGen := ⟨4, [⟨4, [1, 0, 3, 2]⟩, ⟨4, [2, 3, 0, 1]⟩]⟩
    let d4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 3, 0]⟩, ⟨4, [0, 3, 2, 1]⟩]⟩
    let stS3 := (buildStep b3)^[25] (buildInit b3 s3)
    let stA3 := (buildStep b3)^[15] (buildInit b3 a3)
    let stA4 := (buildStep b4)^[55] (buildInit b4 a4)
    let stV4 := (buildStep b4)^[30] (buildInit b4 v4)
    let stD4 := (buildStep b4)^[45] (buildInit b4 d4)
    stS3.pending = [] ∧ stA3.pending = [] ∧ stA4.pending = [] ∧
      stV4.pending = [] ∧ stD4.pending = [] ∧
      isGiantTable b3 stS3.table = true ∧
      transitivityDegreeTable stS3.table = 3 ∧
      isKTransitiveTable stS3.table 3 = true ∧
      isGiantTable b3 stA3.table = true ∧
      memTable b3 stA3.table (swapPerm 3 0 1) = false ∧
      transitivityDegreeTable stA3.table = 1 ∧
      isKTransitiveTable stA3.table 2 = false ∧
      isGiantTable b4 stA4.table = true ∧
      memTable b4 stA4.table (swapPerm 4 0 1) = false ∧
      transitivityDegreeTable stA4.table = 2 ∧
      isKTransitiveTable stA4.table 3 = false ∧
      isGiantTable b4 stV4.table = false ∧
      transitivityDegreeTable stV4.table = 1 ∧
      isGiantTable b4 stD4.table = false ∧
      transitivityDegreeTable stD4.table = 1 := by
  decide

/-! ### 3. `BaseAction`, giant witnesses, and affected points -/

/-- `A_3` acting on `[0, 1, 2]` inside `deg = 4` (with point `3` fixed): valid giant `BaseAction`,
`buildGiantWitness` passes `verifyGiantWitness`, and points `0, 1, 2` are affected while `3` is
unaffected. -/
example :
    let a3ext : PermGroupGen := ⟨4, [⟨4, [1, 2, 0, 3]⟩]⟩
    let act : BaseAction := ⟨a3ext, [0, 1, 2]⟩
    let w := buildGiantWitness act
    act.isValid = true ∧
      act.isGiant = true ∧
      verifyGiantWitness act w = true ∧
      affectedPoints act [0, 1, 2, 3] = [0, 1, 2] ∧
      unaffectedPoints act [0, 1, 2, 3] = [3] := by
  intro a3ext act w
  have hbuild : ∀ (b : BaseOrder) (G : PermGroupGen) (k : ℕ),
      k ≤ buildFuel b.deg G.gens.length →
      ((buildStep b)^[k] (buildInit b G)).pending = [] →
      buildTable b G = ((buildStep b)^[k] (buildInit b G)).table := fun b G k hk hdone => by
    rw [buildTable, buildState_eq_iterate,
      show buildFuel b.deg G.gens.length = (buildFuel b.deg G.gens.length - k) + k by omega,
      Function.iterate_add_apply, Function.iterate_fixed (by simp only [buildStep, hdone])]
  have hdegA3 : a3ext.deg = 4 := rfl
  have hdegRes : (restrictGroupRaw [0, 1, 2] a3ext).deg = 3 := rfl
  have htRes := hbuild (BaseOrder.standard 3) (restrictGroupRaw [0, 1, 2] a3ext) 25
    (by decide) (by decide)
  have htP : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), buildTable (BaseOrder.pointFirst 4 x) a3ext =
      ((buildStep (BaseOrder.pointFirst 4 x))^[25]
        (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table := by
    intro x hx
    fin_cases hx <;> exact hbuild _ _ 25 (by decide) (by decide)
  have htSub : ∀ x ∈ ([0, 1, 2, 3] : List ℕ),
      buildTable (BaseOrder.standard 3)
        (restrictGroupRaw [0, 1, 2] (strongGenSet ((buildStep (BaseOrder.pointFirst 4 x))^[25]
          (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table 1)) =
      ((buildStep (BaseOrder.standard 3))^[25] (buildInit (BaseOrder.standard 3)
        (restrictGroupRaw [0, 1, 2] (strongGenSet ((buildStep (BaseOrder.pointFirst 4 x))^[25]
          (buildInit (BaseOrder.pointFirst 4 x) a3ext)).table 1)))).table := by
    intro x hx
    fin_cases hx <;> exact hbuild _ _ 25 (by decide) (by decide)
  have hAff : ∀ x ∈ ([0, 1, 2, 3] : List ℕ), isAffectedPoint act x = decide (x ∈ [0, 1, 2]) := by
    intro x hx
    simp only [act, isAffectedPoint, stabilizer, prefixStabilizer, isGiant, hdegA3,
      restrictGroupRaw_deg]
    rw [htP x hx]
    have hlen : ([0, 1, 2] : List ℕ).length = 3 := rfl
    rw [hlen, htSub x hx]
    fin_cases hx <;> decide
  have hVal : act.isValid = true := by decide
  have hGiant : act.isGiant = true := by
    simp only [act, BaseAction.isGiant, isGiant, hdegRes]
    rw [htRes]
    decide
  refine ⟨hVal, hGiant, verifyGiantWitness_buildGiantWitness
    ((BaseAction.isValid_eq_true_iff act).1 hVal)
    ((BaseAction.isGiant_eq_true_iff act ((BaseAction.isValid_eq_true_iff act).1 hVal)).1 hGiant),
    ?_, ?_⟩
  · simp only [affectedPoints, List.filter, hAff 0 (by decide), hAff 1 (by decide),
      hAff 2 (by decide), hAff 3 (by decide)]
    decide
  · simp only [unaffectedPoints, List.filter, hAff 0 (by decide), hAff 1 (by decide),
      hAff 2 (by decide), hAff 3 (by decide)]
    decide

/-! ### 4. External-module `ComputableInPolyTime` composition witnesses -/

/-- Composing `Giant.PolyTime` routines via `polytime` from an external `module` without
`import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {act : γ → BaseAction} {dom : γ → List ℕ} {G : γ → PermGroupGen} {t : γ → ℕ}
    (hact : ComputableInPolyTime act encIn encBaseAction)
    (hdom : ComputableInPolyTime dom encIn (encList encUnary))
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (ht : ComputableInPolyTime t encIn encUnary) :
    ComputableInPolyTime (fun x => verifyGiantWitness (act x) (buildGiantWitness (act x)))
        encIn encBool ∧
      ComputableInPolyTime (fun x => transitivityDegree (unaffectedStabilizer (act x) (dom x)))
        encIn encUnary ∧
      ComputableInPolyTime (fun x => isKTransitive (restrictGroup (dom x) (G x)) (t x))
        encIn encBool ∧
      ComputableInPolyTime (fun x => isSymmetric (G x)) encIn encBool :=
  ⟨by polytime, by polytime, by polytime, by polytime⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.GiantCertsPolyTime
