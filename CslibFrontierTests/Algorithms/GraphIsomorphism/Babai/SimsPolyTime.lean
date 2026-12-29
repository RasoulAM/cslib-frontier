/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.CosetStep
import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime -- shake: keep
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for polynomial-time Schreier-Sims and coset BFS trampoline

External `module` usability client (without `import all`) exercising `Sims.PolyTime` and
`Sims.CosetStep` across:

* Degenerate `deg = 0` and `deg = 1` boundary evaluations, including active compression of
  over-cap redundant generator lists (`gens.length > deg ^ 2` compressed back to `≤ deg ^ 2`).
* Concrete `S_3` (`deg = 3`, index 3) and `A_4` (`deg = 4`, index 3 over `V_4`) executions of
  `CosetTrampoline.init`, `CosetTrampoline.step`, `cosetTrampolineInit`, `cosetTrampolineStep`,
  and `cosetTrampolineFin`, verifying exact halting to `none` (`encSilentOption = []`),
  generator-cap preservation, `cosetStepSlack` step-size bounds, `cosetRepsBounded_length_eq_index`,
  and non-member rejection.
* End-to-end `ComputableInPolyTime` composition via `fun_prop` and `polytime` from an external
  `module`.
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SimsPolyTime

open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Degenerate `deg = 0` and `deg = 1` boundary and over-cap compression witnesses -/

/-- Degenerate `deg = 0` and `deg = 1` witnesses: redundant over-cap generator lists
(`3 > 0 ^ 2` and `5 > 1 ^ 2`) compress back to `≤ deg ^ 2`, and `cosetTrampolineStep` halts cleanly
to `none` (empty `encSilentOption` word) in 1 round. -/
example :
    let g0Over : PermGroupGen := ⟨0, [FinPerm.id 0, FinPerm.id 0, FinPerm.id 0]⟩
    let g1Over : PermGroupGen := ⟨1, List.replicate 5 (FinPerm.id 1)⟩
    let init0 := cosetTrampolineInit g0Over g0Over
    let init1 := cosetTrampolineInit g1Over g1Over
    (generate g0Over).gens.length ≤ 0 ^ 2 ∧
      (generate g1Over).gens.length ≤ 1 ^ 2 ∧
      (stabilizer g1Over 0).gens.length ≤ 1 ^ 2 ∧
      (kernel g1Over [0]).gens.length ≤ 1 ^ 2 ∧
      (cosetTrampolineStep^[2] init0).isNone = true ∧
      encSilentOption encCosetTrampoline (cosetTrampolineStep^[2] init0) = [] ∧
      (cosetTrampolineFin (cosetTrampolineStep^[1] init0)).length = 1 ∧
      (cosetTrampolineStep^[2] init1).isNone = true ∧
      (cosetTrampolineFin (cosetTrampolineStep^[1] init1)).length = 1 := by
  intro g0Over g1Over init0 init1
  simp only [init0, init1, generate, stabilizer, prefixStabilizer, kernel, cosetTrampolineInit,
    CosetTrampoline.init, buildTable, buildState_eq_iterate]
  decide

/-! ### 2. `S_3` (`deg = 3`) and `A_4` (`deg = 4`) trampoline, cap, and membership witnesses -/

/-- `S_3` (`deg = 3`) vs `⟨(1 2)⟩` (index 3): trampoline compresses a 10-generator presentation
(`10 > 3 ^ 2`) to `6 ≤ 9` strong generators, halts after 3 BFS steps to `none`, and enumerates
exactly 3 left-coset representatives. -/
example :
    let swap01 : FinPerm := ⟨3, [1, 0, 2]⟩
    let swap12 : FinPerm := ⟨3, [0, 2, 1]⟩
    let s3Over : PermGroupGen :=
      ⟨3, [swap01, swap12, swap01, swap12, swap01, swap12, swap01, swap12, swap01, swap12]⟩
    let k12 : PermGroupGen := ⟨3, [swap12]⟩
    let b3 := BaseOrder.standard 3
    let stS3 := (buildStep b3)^[40] (buildInit b3 s3Over)
    let stK12 := (buildStep b3)^[15] (buildInit b3 k12)
    let gS3 := strongGenSet stS3.table 0
    let trRaw : CosetTrampoline := ⟨b3, stK12.table, gS3, cosetInit 3⟩
    let tr0 : Option CosetTrampoline := some trRaw
    stS3.pending = [] ∧
      stK12.pending = [] ∧
      s3Over.gens.length = 10 ∧
      gS3.gens.length = 6 ∧
      gS3.gens.length ≤ 3 ^ 2 ∧
      (CosetTrampoline.step^[3] trRaw).search.queue = [] ∧
      (CosetTrampoline.step^[3] trRaw).search.reps.length = 3 ∧
      (cosetTrampolineStep^[3] tr0).isSome = true ∧
      (cosetTrampolineStep^[4] tr0).isNone = true ∧
      encSilentOption encCosetTrampoline (cosetTrampolineStep^[4] tr0) = [] ∧
      (cosetTrampolineFin (cosetTrampolineStep^[3] tr0)).length = 3 ∧
      memTable b3 stK12.table swap01 = false ∧
      memTable b3 stK12.table swap12 = true := by
  decide

/-- `A_4` (`deg = 4`, order 12) vs Klein four-group `V_4` (order 4, index 3): `A_4` compresses to
`9 ≤ 16` strong generators, `V_4` compresses to `7 ≤ 16` entries, `cosetTrampolineStep` halts in 3
rounds returning 3 left-coset representatives, and rejects the odd transposition `(0 1)`. -/
example :
    let cyc012 : FinPerm := ⟨4, [1, 2, 0, 3]⟩
    let dbl1 : FinPerm := ⟨4, [1, 0, 3, 2]⟩
    let dbl2 : FinPerm := ⟨4, [2, 3, 0, 1]⟩
    let swap01 : FinPerm := ⟨4, [1, 0, 2, 3]⟩
    let a4 : PermGroupGen := ⟨4, [cyc012, dbl1]⟩
    let v4 : PermGroupGen := ⟨4, [dbl1, dbl2]⟩
    let b4 := BaseOrder.standard 4
    let stA4 := (buildStep b4)^[51] (buildInit b4 a4)
    let stV4 := (buildStep b4)^[29] (buildInit b4 v4)
    let gA4 := strongGenSet stA4.table 0
    let tr0 : Option CosetTrampoline := some ⟨b4, stV4.table, gA4, cosetInit 4⟩
    stA4.pending = [] ∧
      stV4.pending = [] ∧
      gA4.gens.length = 9 ∧
      gA4.gens.length ≤ 4 ^ 2 ∧
      stV4.table.entries.length = 7 ∧
      (cosetTrampolineStep^[3] tr0).isSome = true ∧
      (cosetTrampolineStep^[4] tr0).isNone = true ∧
      (cosetTrampolineFin (cosetTrampolineStep^[3] tr0)).length = 3 ∧
      memTable b4 stA4.table cyc012 = true ∧
      memTable b4 stA4.table swap01 = false ∧
      memTable b4 stV4.table dbl2 = true ∧
      memTable b4 stV4.table cyc012 = false := by
  decide

/-! ### 3. External-module `ComputableInPolyTime` composition witnesses -/

/-- Composing Schreier-Sims operations (`generate`, `stabilizer`, `kernel`, `mem`, `lift`,
`orbits`) via `fun_prop` and `polytime` from an external `module` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → PermGroupGen} {w : γ → List ℕ} {u : γ → ℕ} {p π' : γ → FinPerm}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hp : ComputableInPolyTime p encIn encFinPerm)
    (hπ' : ComputableInPolyTime π' encIn encFinPerm) :
    ComputableInPolyTime (fun x => mem (kernel (stabilizer (generate (G x)) (u x)) (w x)) (p x))
        encIn encBool ∧
      ComputableInPolyTime (fun x => lift (generate (G x)) (w x) (π' x)) encIn encFinPerm ∧
      ComputableInPolyTime (fun x => orbits (stabilizer (G x) (u x)) (w x))
        encIn (encList (encList encUnary)) :=
  ⟨by polytime, by polytime, by polytime⟩

/-- Composing `CosetTrampoline.init`, `CosetTrampoline.step`, `cosetTrampolineInit`,
`cosetTrampolineStep`, `cosetTrampolineFin`, and `cosetRepsBounded` via `fun_prop` and `polytime`
from an external `module` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {G K : γ → PermGroupGen} {bound : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hbound : ComputableInPolyTime bound encIn encUnary) :
    ComputableInPolyTime
        (fun x => cosetTrampolineFin (cosetTrampolineStep (cosetTrampolineInit (G x) (K x))))
        encIn (encList encFinPerm) ∧
      ComputableInPolyTime (fun x => (CosetTrampoline.init (G x) (K x)).step)
        encIn encCosetTrampoline ∧
      ComputableInPolyTime (fun x => cosetRepsBounded (generate (G x)) (K x) (bound x))
        encIn (encList encFinPerm) :=
  ⟨by polytime, by fun_prop, by polytime⟩

/-- External-module check exercising `CosetTrampoline.init`, `CosetTrampoline.step`,
`CosetTrampoline.init_gens_length_le`, `cosetStepSlack`, and
`cosetRepsBounded_length_eq_index` without `import all`. -/
example :
    let g1 : PermGroupGen := ⟨1, []⟩
    let s0 := CosetTrampoline.init g1 g1
    let s1 := s0.step
    s0.group.gens.length ≤ s0.group.deg ^ 2 ∧
      s1.search.queue = [] ∧
      s1.search.reps.length = 1 ∧
      (encCosetSearchState s1.search).length ≤
        (encCosetSearchState s0.search).length + cosetStepSlack s0.group ∧
      (cosetRepsBounded g1 g1 1).length = 1 := by
  intro g1 s0 s1
  have hvalid : g1.Valid := fun _ h => absurd h List.not_mem_nil
  have hidx : Nat.card (g1.toSubgroupAt rfl hvalid) / Nat.card (g1.toSubgroupAt rfl hvalid) = 1 :=
    Nat.div_self Nat.card_pos
  refine ⟨CosetTrampoline.init_gens_length_le g1 g1, ?_, ?_,
    cosetStep_enc_length_le s0.base s0.tableK s0.group s0.search,
    (cosetRepsBounded_length_eq_index rfl hvalid rfl hvalid le_rfl hidx.le).trans hidx⟩
  · simp only [s1, s0, CosetTrampoline.step, CosetTrampoline.init, generate, buildTable,
      buildState_eq_iterate]
    decide
  · simp only [s1, s0, CosetTrampoline.step, CosetTrampoline.init, generate, buildTable,
      buildState_eq_iterate]
    decide

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.SimsPolyTime
