/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.Nilpotent
import CslibFrontier.Foundations.GroupTheory.Perm.NilpotentPrimitive
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for the Luks DFS stack-frame trampoline and nilpotent solver

External `module` usability client (without `import all`) exercising `NilpotentPrimitive`,
`Luks.Trampoline`, and `Luks.Nilpotent` across:

* Degenerate `deg = 0`, `deg = 1`, and malformed/invalid boundary instances, plus active
  `capGroup` generator-count compression (`gens.length > deg ^ 2` compressed back to `≤ deg ^ 2`),
  for both `baseDispatch` and `luksDispatch` / `luksSolve`.
* Concrete multi-step `trampolineStep` `decide` trajectories exercising every `DispatchAction` and
  `StackFrame` constructor: `.done`, `.seq` (`SeqFrame`), `.branch` (`BranchFrame`),
  `.cosetBranch` (`CosetFrame` -> `Sims.CosetTrampoline.step` -> `BranchFrame`), and `.restrict`
  (`StackFrame.restrict` -> `restrictInstance` -> `liftRestrictedAnswer`), on both isomorphic and
  non-isomorphic string pairs.
* Concrete semantic witnesses for `luksSolve` via `luksSolve_isValidAnswer` on a nilpotent
  `2`-group (`D_4` on `Fin 4`, isomorphic and non-isomorphic pairs) and a non-nilpotent group
  (`S_3` on `Fin 3`).
* External-module theorem usability (`GenCapCoset`, `GenCapState`, `trampolineInit_genCap`,
  `trampolineStep_genCap`, `retStateBound`, `length_encTrampolineState_ret_le`, `RunsTo`,
  `exists_computableInTimeAndSpace_trampoline`, `card_eq_of_isPreprimitive_of_isNilpotent`,
  `blockKernel_index_eq_of_nilpotent`, `luksDispatch_done_genCap`, `luksSolve_isValidAnswer`,
  `luksSolve_base`, `luksSolve_seq`, `luksSolve_cosetBranch`,
  `exists_computableInTimeAndSpace_luksSolve`, `computableInPolyTime_luksSolve_nilpotent`) and
  `ComputableInPolyTime` composition via `fun_prop` and `polytime`.

## References

* Pure-native external client tests exercising `NilpotentPrimitive`, `Luks.Trampoline`, and
  `Luks.Nilpotent` (whose underlying reduction modules adapt single-step Luks reductions from
  Troy Lee's (@troyjlee) Apache-2.0 Lean 4 formalization [Lee2026GraphIso],
  `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`; no external code is copied in this test module).
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.LuksTrampoline

open Equiv
open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Luks
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Nat

/-! ### 1. Degenerate `deg = 0`, `deg = 1`, invalid inputs, and `capGroup` compression -/

/-- Boundary evaluations on `deg = 0`, `deg = 1` (isomorphic and non-isomorphic), malformed
invalid instances (immediate halt at `.ret none` with empty `encOptionTrampolineState`), and
`capGroup` compression on over-cap vs. already-capped generator lists. -/
example :
    let baseDispatch : StringIsoInstance → DispatchAction := fun I => .done (baseAnswer I)
    let checksIso (I : StringIsoInstance) (c : IsoCoset) : Bool :=
      c.isValid && decide (c.deg = I.deg) && decide (c.autGens.gens.length ≤ I.deg ^ 2) &&
        I.matchesPerm c.rep
    let g0Over : PermGroupGen := ⟨0, List.replicate 4 (FinPerm.id 0)⟩
    let g1Over : PermGroupGen := ⟨1, List.replicate 5 (FinPerm.id 1)⟩
    let g1Ok : PermGroupGen := ⟨1, [FinPerm.id 1]⟩
    let inst0 : StringIsoInstance := ⟨0, [], [], [], FinPerm.id 0, ⟨0, []⟩⟩
    let inst1Eq : StringIsoInstance := ⟨1, [7], [7], [0], FinPerm.id 1, g1Ok⟩
    let inst1Ne : StringIsoInstance := ⟨1, [7], [8], [0], FinPerm.id 1, g1Ok⟩
    let instBad : StringIsoInstance := ⟨2, [7], [7, 8], [0, 1], FinPerm.id 2, ⟨2, []⟩⟩
    let s0 := trampolineStep baseDispatch (trampolineInit inst0)
    let s1Eq := trampolineStep baseDispatch (trampolineInit inst1Eq)
    let s1Ne := trampolineStep baseDispatch (trampolineInit inst1Ne)
    let sBad := trampolineInit instBad
    (capGroup g0Over).gens.length ≤ 0 ^ 2 ∧
      (capGroup g1Over).gens.length ≤ 1 ^ 2 ∧
      (capGroup g1Ok).deg = 1 ∧
      (capGroup g1Ok).gens.map FinPerm.img = [[0]] ∧
      instBad.isValid = false ∧
      (match sBad with | some ⟨.ret none, []⟩ => true | _ => false) = true ∧
      (trampolineStep baseDispatch sBad).isNone = true ∧
      encOptionTrampolineState (trampolineStep baseDispatch sBad) = [] ∧
      (trampolineFin sBad).isNone = true ∧
      (trampolineStep baseDispatch s0).isNone = true ∧
      (trampolineFin s0).isSome = true ∧
      (trampolineStep baseDispatch s1Eq).isNone = true ∧
      ((trampolineFin s1Eq).map (checksIso inst1Eq)) = some true ∧
      (trampolineStep baseDispatch s1Ne).isNone = true ∧
      (trampolineFin s1Ne).isNone = true := by
  intro baseDispatch checksIso g0Over g1Over g1Ok inst0 inst1Eq inst1Ne instBad s0 s1Eq s1Ne sBad
  simp only [s0, s1Eq, s1Ne, sBad, baseDispatch, checksIso, trampolineInit, trampolineStep,
    trampolineFin, stepEval, stepRet, capGroup, baseAnswer, generate, buildTable,
    buildState_eq_iterate]
  decide

/-! ### 2. Multi-step `trampolineStep` `decide` trajectories across all frame constructors -/

/-- Explicit `.seq` (`SeqFrame`) and `.cosetBranch` (`CosetFrame` -> `Sims.CosetTrampoline.step`
-> `BranchFrame`) trampoline trajectories on `deg = 2` (`S_2` transitive and `1` intransitive),
validating halting, generator-count cap, and exact isomorphism / non-isomorphism answers. -/
example :
    let stepOrStay (d : StringIsoInstance → DispatchAction) (s : Option TrampolineState) :=
      match trampolineStep d s with | some s' => some s' | none => s
    let checksIso (I : StringIsoInstance) (c : IsoCoset) : Bool :=
      c.isValid && decide (c.deg = I.deg) && decide (c.autGens.gens.length ≤ I.deg ^ 2) &&
        I.matchesPerm c.rep
    let swap : FinPerm := ⟨2, [1, 0]⟩
    let s2 : PermGroupGen := ⟨2, [swap]⟩
    let triv : PermGroupGen := ⟨2, []⟩
    let seqDispatch : StringIsoInstance → DispatchAction := fun I =>
      if I.window.length ≤ 1 then .done (baseAnswer I)
      else match I.window with | u :: us => .seq ⟨[u], us.map fun v => [v]⟩ | [] => .done none
    let instSeqIso : StringIsoInstance := ⟨2, [3, 4], [3, 4], [0, 1], FinPerm.id 2, triv⟩
    let instSeqNe : StringIsoInstance := ⟨2, [3, 4], [3, 5], [0, 1], FinPerm.id 2, triv⟩
    let sSeq1 := trampolineStep seqDispatch (trampolineInit instSeqIso)
    let sSeqIso := (stepOrStay seqDispatch)^[10] (trampolineInit instSeqIso)
    let sSeqNe := (stepOrStay seqDispatch)^[10] (trampolineInit instSeqNe)
    let cosetDispatch : StringIsoInstance → DispatchAction := fun I =>
      if I.window.length ≤ 1 then .done (baseAnswer I)
      else if I.group.gens.isEmpty then
        match I.window with | u :: us => .seq ⟨[u], us.map fun v => [v]⟩ | [] => .done none
      else .cosetBranch triv
    let instCosIso : StringIsoInstance := ⟨2, [3, 4], [4, 3], [0, 1], FinPerm.id 2, s2⟩
    let instCosNe : StringIsoInstance := ⟨2, [3, 3], [3, 4], [0, 1], FinPerm.id 2, s2⟩
    let sCos1 := trampolineStep cosetDispatch (trampolineInit instCosIso)
    let sCosIso := (stepOrStay cosetDispatch)^[30] (trampolineInit instCosIso)
    let sCosNe := (stepOrStay cosetDispatch)^[30] (trampolineInit instCosNe)
    instSeqIso.isValid = true ∧
      (match sSeq1 with | some ⟨.eval _, .seq _ :: []⟩ => true | _ => false) = true ∧
      (trampolineStep seqDispatch sSeqIso).isNone = true ∧
      ((trampolineFin sSeqIso).map (checksIso instSeqIso)) = some true ∧
      (trampolineStep seqDispatch sSeqNe).isNone = true ∧
      (trampolineFin sSeqNe).isNone = true ∧
      instCosIso.isValid = true ∧
      (match sCos1 with | some ⟨.coset _, []⟩ => true | _ => false) = true ∧
      (trampolineStep cosetDispatch sCosIso).isNone = true ∧
      ((trampolineFin sCosIso).map (checksIso instCosIso)) = some true ∧
      (trampolineStep cosetDispatch sCosNe).isNone = true ∧
      (trampolineFin sCosNe).isNone = true := by
  intro stepOrStay checksIso swap s2 triv seqDispatch instSeqIso instSeqNe sSeq1 sSeqIso sSeqNe
    cosetDispatch instCosIso instCosNe sCos1 sCosIso sCosNe
  simp only [sSeq1, sSeqIso, sSeqNe, sCos1, sCosIso, sCosNe, stepOrStay, checksIso, seqDispatch,
    cosetDispatch, trampolineInit, trampolineStep, trampolineFin, stepEval, stepCoset, stepRet,
    launchBranches, capGroup, CosetTrampoline.init, CosetTrampoline.step, baseAnswer,
    mergeBranchAnswer, generate, buildTable, buildState_eq_iterate]
  decide

/-- Explicit `.restrict` (`StackFrame.restrict`) and `.branch` (`BranchFrame`) trampoline
trajectories via custom dispatchers, validating stack push/pop, `restrictInstance`,
`liftRestrictedAnswer`, and `mergeBranchAnswer`. -/
example :
    let stepOrStay (d : StringIsoInstance → DispatchAction) (s : Option TrampolineState) :=
      match trampolineStep d s with | some s' => some s' | none => s
    let checksIso (I : StringIsoInstance) (c : IsoCoset) : Bool :=
      c.isValid && decide (c.deg = I.deg) && decide (c.autGens.gens.length ≤ I.deg ^ 2) &&
        I.matchesPerm c.rep
    let instSub : StringIsoInstance := ⟨2, [9, 5], [8, 5], [1], FinPerm.id 2, ⟨2, []⟩⟩
    let triv2 : PermGroupGen := ⟨2, []⟩
    let restrictDispatch : StringIsoInstance → DispatchAction := fun I =>
      if I.window.length < I.deg then .restrict else .done (baseAnswer I)
    let s1 := trampolineStep restrictDispatch (trampolineInit instSub)
    let sRes := (stepOrStay restrictDispatch)^[5] (trampolineInit instSub)
    let inst2 : StringIsoInstance :=
      ⟨2, [5, 6], [6, 5], [0, 1], FinPerm.id 2, ⟨2, [⟨2, [1, 0]⟩]⟩⟩
    let branchDispatch : StringIsoInstance → DispatchAction := fun I =>
      if I.window.length ≤ 1 then .done (baseAnswer I)
      else if I.group.gens.isEmpty then
        match I.window with | u :: us => .seq ⟨[u], us.map fun v => [v]⟩ | [] => .done none
      else .branch ⟨triv2, [FinPerm.id 2, ⟨2, [1, 0]⟩]⟩
    let b1 := trampolineStep branchDispatch (trampolineInit inst2)
    let sBr := (stepOrStay branchDispatch)^[20] (trampolineInit inst2)
    instSub.isValid = true ∧
      (match s1 with | some ⟨.eval _, .restrict _ :: []⟩ => true | _ => false) = true ∧
      (trampolineStep restrictDispatch sRes).isNone = true ∧
      ((trampolineFin sRes).map (checksIso instSub)) = some true ∧
      inst2.isValid = true ∧
      (match b1 with | some ⟨.eval _, .branch _ :: []⟩ => true | _ => false) = true ∧
      (trampolineStep branchDispatch sBr).isNone = true ∧
      ((trampolineFin sBr).map (checksIso inst2)) = some true := by
  intro stepOrStay checksIso instSub triv2 restrictDispatch s1 sRes inst2
    branchDispatch b1 sBr
  have hlift (G : PermGroupGen) (w : List ℕ) : lift G w = fun π' =>
      (List.range w.length).foldl (liftStep ((buildStep (BaseOrder.windowFirst G.deg w))^[
        buildFuel (BaseOrder.windowFirst G.deg w).deg G.gens.length]
          (buildInit (BaseOrder.windowFirst G.deg w) G)).table w π') (FinPerm.id G.deg) :=
    funext fun π' => by simp only [lift, buildTable, buildState_eq_iterate]
  simp only [s1, sRes, b1, sBr, stepOrStay, checksIso, restrictDispatch, branchDispatch,
    trampolineInit, trampolineStep, trampolineFin, stepEval, stepCoset, stepRet, launchBranches,
    capGroup, CosetTrampoline.init, CosetTrampoline.step, restrictInstance, restrictGroup,
    liftRestrictedAnswer, baseAnswer, mergeBranchAnswer, generate, kernel, prefixStabilizer, hlift,
    buildTable, buildState_eq_iterate]
  decide

/-! ### 3. External-module theorem usability and `ComputableInPolyTime` composition -/

/-- External-module usability witness for the generator-cap invariants (`trampolineInit_genCap`,
`trampolineStep_genCap`), return-state width bound (`length_encTrampolineState_ret_le`),
`RunsTo.done` / `RunsTo.restrict`, and `exists_computableInTimeAndSpace_trampoline` on a concrete
base dispatcher (without `import all`). -/
example {dispatch : StringIsoInstance → DispatchAction}
    (hdone : ∀ I ans, dispatch I = .done ans → GenCapCoset ans)
    {I : StringIsoInstance} {s s' : TrampolineState}
    (hinit : trampolineInit I = some s)
    (hstep : trampolineStep dispatch (some s) = some s')
    {oc : Option IsoCoset} (hoc : ∀ c, oc = some c → c.deg = I.deg ∧ c.Valid)
    {ans' : Option IsoCoset} {r' B' : ℕ}
    (hres : dispatch I = .restrict)
    (hsub : RunsTo dispatch (restrictInstance I) ans' r' B') :
    GenCapState s ∧
      GenCapState s' ∧
      (encTrampolineState ⟨.ret oc, []⟩).length ≤ retStateBound I.deg ∧
      RunsTo dispatch I (liftRestrictedAnswer I ans') (r' + 2)
        (max (encTrampolineState ⟨.eval I, []⟩).length
          (max (B' + (2 * (encStackFrame (.restrict I)).length + 1))
            (encTrampolineState ⟨.ret (liftRestrictedAnswer I ans'), []⟩).length)) ∧
      ∃ c d, ComputableInTimeAndSpace (fun J => if J.isValid then baseAnswer J else none)
        encStringIsoInstance encOptionIsoCoset
        (fun J => c * (1 + 1) *
          (max (encTrampolineState ⟨.eval J, []⟩).length
              (encTrampolineState ⟨.ret (baseAnswer J), []⟩).length +
            (encStringIsoInstance J).length + 1) ^ d)
        (fun J => c *
          (max (encTrampolineState ⟨.eval J, []⟩).length
              (encTrampolineState ⟨.ret (baseAnswer J), []⟩).length +
            (encStringIsoInstance J).length + 1) ^ d) := by
  refine ⟨trampolineInit_genCap I hinit,
    trampolineStep_genCap hdone (trampolineInit_genCap I hinit) hstep,
    length_encTrampolineState_ret_le hoc,
    RunsTo.restrict hres hsub, ?_⟩
  have hdisp :
      ComputableInPolyTime (fun J : StringIsoInstance => DispatchAction.done (baseAnswer J))
        encStringIsoInstance encDispatchAction := by polytime
  exact exists_computableInTimeAndSpace_trampoline hdisp
    (fun J hJ => ite_eq_right fun hv => hJ ((StringIsoInstance.isValid_eq_true_iff J).1 hv))
    fun J hJ => by
      rw [ite_eq_left ((StringIsoInstance.isValid_eq_true_iff J).2 hJ)]
      exact RunsTo.done rfl

/-- External-module usability of `ComputableInPolyTime` composition (`capGroup`, `trampolineInit`,
`trampolineStep`, `trampolineFin`) via `fun_prop` and `polytime` without `import all`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} {K : γ → PermGroupGen} {s : γ → Option TrampolineState}
    {dispatch : StringIsoInstance → DispatchAction}
    (hdisp : ComputableInPolyTime dispatch encStringIsoInstance encDispatchAction)
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hs : ComputableInPolyTime s encIn encOptionTrampolineState) :
    ComputableInPolyTime (fun x => capGroup (K x)) encIn encPermGroupGen ∧
      ComputableInPolyTime (fun x => trampolineInit (I x)) encIn encOptionTrampolineState ∧
      ComputableInPolyTime (fun x => trampolineStep dispatch (s x))
        encIn encOptionTrampolineState ∧
      ComputableInPolyTime (fun x => trampolineFin (s x)) encIn encOptionIsoCoset :=
  ⟨by polytime, by polytime, (computableInPolyTime_trampolineStep hdisp).comp hs, by polytime⟩

/-! ### 4. Nilpotent solver boundary checks and concrete `D_4` / `S_3` witnesses -/

/-- Boundary evaluations comparing `luksDispatch` trampoline runs against `luksSolve` on `deg = 0`,
`deg = 1` (isomorphic and non-isomorphic), and malformed/invalid inputs. -/
example :
    let stepOrStay (d : StringIsoInstance → DispatchAction) (s : Option TrampolineState) :=
      match trampolineStep d s with | some s' => some s' | none => s
    let cosetKey (oc : Option IsoCoset) : Option (ℕ × List ℕ × List (List ℕ)) :=
      oc.map fun c => (c.deg, c.rep.img, c.autGens.gens.map FinPerm.img)
    let checksIso (I : StringIsoInstance) (c : IsoCoset) : Bool :=
      c.isValid && decide (c.deg = I.deg) && decide (c.autGens.gens.length ≤ I.deg ^ 2) &&
        I.matchesPerm c.rep
    let g1Ok : PermGroupGen := ⟨1, [FinPerm.id 1]⟩
    let inst0 : StringIsoInstance := ⟨0, [], [], [], FinPerm.id 0, ⟨0, []⟩⟩
    let inst1Eq : StringIsoInstance := ⟨1, [7], [7], [0], FinPerm.id 1, g1Ok⟩
    let inst1Ne : StringIsoInstance := ⟨1, [7], [8], [0], FinPerm.id 1, g1Ok⟩
    let instBad : StringIsoInstance := ⟨2, [7], [7, 8], [0, 1], FinPerm.id 2, ⟨2, []⟩⟩
    let s0 := (stepOrStay luksDispatch)^[4] (trampolineInit inst0)
    let s1Eq := (stepOrStay luksDispatch)^[4] (trampolineInit inst1Eq)
    let s1Ne := (stepOrStay luksDispatch)^[4] (trampolineInit inst1Ne)
    let sBad := trampolineInit instBad
    (luksSolve instBad).isNone = true ∧
      (trampolineStep luksDispatch sBad).isNone = true ∧
      (trampolineStep luksDispatch s0).isNone = true ∧
      cosetKey (trampolineFin s0) = cosetKey (luksSolve inst0) ∧
      (luksSolve inst0).isSome = true ∧
      (trampolineStep luksDispatch s1Eq).isNone = true ∧
      cosetKey (trampolineFin s1Eq) = cosetKey (luksSolve inst1Eq) ∧
      ((luksSolve inst1Eq).map (checksIso inst1Eq)) = some true ∧
      (trampolineStep luksDispatch s1Ne).isNone = true ∧
      cosetKey (trampolineFin s1Ne) = cosetKey (luksSolve inst1Ne) ∧
      (luksSolve inst1Ne).isNone = true := by
  intro stepOrStay cosetKey checksIso g1Ok inst0 inst1Eq inst1Ne instBad s0 s1Eq s1Ne sBad
  simp only [s0, s1Eq, s1Ne, sBad, stepOrStay, cosetKey, checksIso, trampolineInit,
    trampolineStep, trampolineFin, stepEval, stepCoset, stepRet, launchBranches, capGroup,
    CosetTrampoline.init, CosetTrampoline.step, luksSolve, luksEval, luksDispatch, baseAnswer,
    mergeBranchAnswer, blockKernelGroup, cosetRepsBounded_eq_iterate, generate, kernel,
    prefixStabilizer, buildTable, buildState_eq_iterate]
  decide

/-- Concrete isomorphic pairs under nilpotent `D_4` (`deg = 4`) and non-nilpotent `S_3` (`deg = 3`):
`luksSolve` returns a valid generator-capped isomorphism coset in both cases. -/
example :
    let rot : FinPerm := ⟨4, [1, 2, 3, 0]⟩
    let flip : FinPerm := ⟨4, [0, 3, 2, 1]⟩
    let d4 : PermGroupGen := ⟨4, [rot, flip]⟩
    let instD4 : StringIsoInstance :=
      ⟨4, [0, 1, 0, 2], [2, 0, 1, 0], [0, 1, 2, 3], FinPerm.id 4, d4⟩
    let cyc3 : FinPerm := ⟨3, [1, 2, 0]⟩
    let s3 : PermGroupGen := ⟨3, [cyc3, ⟨3, [1, 0, 2]⟩]⟩
    let instS3 : StringIsoInstance := ⟨3, [1, 2, 3], [3, 1, 2], [0, 1, 2], FinPerm.id 3, s3⟩
    (∃ c, luksSolve instD4 = some c ∧ c.Valid ∧ c.autGens.gens.length ≤ 16) ∧
      (∃ c, luksSolve instS3 = some c ∧ c.Valid ∧ c.autGens.gens.length ≤ 9) := by
  intro rot flip d4 instD4 cyc3 s3 instS3
  have hD4V : instD4.Valid := (StringIsoInstance.isValid_eq_true_iff instD4).1 (by decide)
  have hS3V : instS3.Valid := (StringIsoInstance.isValid_eq_true_iff instS3).1 (by decide)
  have hrotV : rot.Valid := (FinPerm.isValid_eq_true_iff rot).1 (by decide)
  have hcycV : cyc3.Valid := (FinPerm.isValid_eq_true_iff cyc3).1 (by decide)
  have hD4_mem : rot.toPermAt rfl hrotV ∈ instD4.solutionSet hD4V :=
    (instD4.mem_solutionSet hD4V _).2
      ⟨by simpa only [StringIsoInstance.groupSubgroup, StringIsoInstance.repPerm, instD4,
          FinPerm.toPermAt_id, inv_one, one_mul]
          using d4.mem_toSubgroupAt_of_mem_gens rfl hD4V.group_valid List.mem_cons_self,
        fun i _ => by
          simp only [FinPerm.toPermAt_apply, FinPerm.applyNat, rot, instD4]
          fin_cases i <;> decide⟩
  have hS3_mem : cyc3.toPermAt rfl hcycV ∈ instS3.solutionSet hS3V :=
    (instS3.mem_solutionSet hS3V _).2
      ⟨by simpa only [StringIsoInstance.groupSubgroup, StringIsoInstance.repPerm, instS3,
          FinPerm.toPermAt_id, inv_one, one_mul]
          using s3.mem_toSubgroupAt_of_mem_gens rfl hS3V.group_valid List.mem_cons_self,
        fun i _ => by
          simp only [FinPerm.toPermAt_apply, FinPerm.applyNat, cyc3, instS3]
          fin_cases i <;> decide⟩
  have hD4_sol := luksSolve_isValidAnswer hD4V
  have hS3_sol := luksSolve_isValidAnswer hS3V
  constructor
  · rcases h : luksSolve instD4 with _ | c
    · rw [h, isValidAnswer_none_iff] at hD4_sol
      exact absurd (hD4_sol ▸ hD4_mem) (Set.notMem_empty _)
    · obtain ⟨_, hv, _⟩ := isValidAnswer_some_iff.1 (h ▸ hD4_sol)
      exact ⟨c, rfl, hv, luksSolve_autGens_length_le h⟩
  · rcases h : luksSolve instS3 with _ | c
    · rw [h, isValidAnswer_none_iff] at hS3_sol
      exact absurd (hS3_sol ▸ hS3_mem) (Set.notMem_empty _)
    · obtain ⟨_, hv, _⟩ := isValidAnswer_some_iff.1 (h ▸ hS3_sol)
      exact ⟨c, rfl, hv, luksSolve_autGens_length_le h⟩

/-- Concrete non-isomorphic pair under `D_4` (`deg = 4`): opposite-vertex `0`s cannot map to
adjacent `0`s under any `D_4` permutation, so `luksSolve` returns `none`. -/
example :
    let d4 : PermGroupGen := ⟨4, [⟨4, [1, 2, 3, 0]⟩, ⟨4, [0, 3, 2, 1]⟩]⟩
    let instNe : StringIsoInstance :=
      ⟨4, [0, 1, 0, 2], [0, 0, 1, 2], [0, 1, 2, 3], FinPerm.id 4, d4⟩
    luksSolve instNe = none := by
  intro d4 instNe
  have hNeV : instNe.Valid := (StringIsoInstance.isValid_eq_true_iff instNe).1 (by decide)
  have hsol := luksSolve_isValidAnswer hNeV
  rcases h : luksSolve instNe with _ | c
  · rfl
  · exfalso
    obtain ⟨hd, hv, hset⟩ := isValidAnswer_some_iff.1 (h ▸ hsol)
    set g := c.rep.toPermAt (hv.rep_deg.trans hd) hv.rep_valid
    have hmem : g ∈ instNe.solutionSet hNeV := by
      rw [hset, c.mem_denote_toPermCoset hd hv, inv_mul_cancel]
      exact Subgroup.one_mem _
    obtain ⟨hg, hiso⟩ := (instNe.mem_solutionSet hNeV g).1 hmem
    simp only [StringIsoInstance.repPerm, instNe, FinPerm.toPermAt_id, inv_one, one_mul] at hg
    have hpar : (g ⟨0, by decide⟩).val % 2 = (g ⟨2, by decide⟩).val % 2 := by
      have hinv : ∀ p ∈ instNe.groupSubgroup hNeV,
          ∀ a b : Fin 4, a.val % 2 = b.val % 2 ↔ (p a).val % 2 = (p b).val % 2 := fun p hp => by
        rw [StringIsoInstance.groupSubgroup, PermGroupGen.toSubgroupAt_eq_closure] at hp
        refine Subgroup.closure_induction ?_ (fun _ _ => Iff.rfl)
          (fun x y _ _ hx hy a b => (hy a b).trans (hx (y a) (y b)))
          (fun x _ hx a b => by
            simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
              (hx (x⁻¹ a) (x⁻¹ b)).symm) hp
        intro x hx
        rcases hx with ⟨f, hf, rfl⟩
        rcases List.mem_cons.1 hf with rfl | hf'
        · intro a b
          simp only [FinPerm.toPermAt_apply, FinPerm.applyNat]
          fin_cases a <;> fin_cases b <;> decide
        · rcases List.mem_cons.1 hf' with rfl | hf''
          · intro a b
            simp only [FinPerm.toPermAt_apply, FinPerm.applyNat]
            fin_cases a <;> fin_cases b <;> decide
          · cases hf''
      exact (hinv g hg ⟨0, by decide⟩ ⟨2, by decide⟩).1 (by decide)
    have h0 := hiso ⟨0, by decide⟩ (by decide)
    have h2 := hiso ⟨2, by decide⟩ (by decide)
    have hne : g ⟨0, by decide⟩ ≠ g ⟨2, by decide⟩ := g.injective.ne (by decide)
    revert h0 h2 hpar hne
    generalize g ⟨0, by decide⟩ = z₀
    generalize g ⟨2, by decide⟩ = z₂
    fin_cases z₀ <;> fin_cases z₂ <;> decide

/-! ### 5. Nilpotent external-module theorem usability and `polytime` composition -/

/-- External-module usability of public theorems from `NilpotentPrimitive`, `Luks.Trampoline`, and
`Luks.Nilpotent` (without `import all`), including `GenCapCoset` / `GenCapState` preservation under
`luksDispatch`, primitive nilpotent order bounds (including `α = Fin 1`), exact coset transversal
length, `blockKernel_index_eq_of_nilpotent`, and `luksSolve` soundness and unfolding equations
(`luksSolve_base`, `luksSolve_seq`, `luksSolve_cosetBranch`). -/
example {α : Type*} [Nonempty α] (Q : Subgroup (Perm α)) [Group.IsNilpotent Q]
    (hprim : MulAction.IsPreprimitive Q α) (Q₁ : Subgroup (Perm (Fin 1))) [Group.IsNilpotent Q₁]
    (hprim₁ : MulAction.IsPreprimitive Q₁ (Fin 1))
    {I : StringIsoInstance} (hI : I.Valid) [Group.IsNilpotent (I.groupSubgroup hI)]
    {s s' : TrampolineState} (hinit : trampolineInit I = some s)
    (hstep : trampolineStep luksDispatch (some s) = some s') :
    Nat.card Q = Nat.card α ∧
      Nat.card Q₁ = 1 ∧
      GenCapState s ∧
      GenCapState s' ∧
      IsValidAnswer I hI (luksSolve I) ∧
      (∀ c, luksSolve I = some c → c.autGens.gens.length ≤ I.deg ^ 2) ∧
      (I.window.length ≤ 1 → luksSolve I = baseAnswer I) ∧
      (∀ {o₁ o₂ rest}, seqSplitOrbits I = o₁ :: o₂ :: rest →
        luksSolve I = (o₂ :: rest).foldl
          (fun acc w => acc.bind fun c => luksSolve (seqNextInstance I w c))
          (luksSolve (withWindow I o₁))) ∧
      (∀ {o}, 2 ≤ I.window.length → seqSplitOrbits I = [o] →
        let K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
        let reps := Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !
        luksSolve I = (reps.map fun r => luksSolve (branchInstance I K r)).foldl
          (mergeBranchAnswer I.deg) none) ∧
      (∀ {K : PermGroupGen} {bound : ℕ} (hK_deg : K.deg = I.deg) (hK : K.Valid),
        K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI →
        Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound →
        (Sims.cosetRepsBounded (Sims.generate I.group) K bound).length =
          Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK)) ∧
      (Cslib.GroupTheory.StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet →
        1 ≤ I.window.length →
        ∀ hKv : (blockKernelGroup I.group (maxBlocks I.deg I.group I.window)).Valid,
          Nat.card (I.groupSubgroup hI) /
            Nat.card ((blockKernelGroup I.group (maxBlocks I.deg I.group I.window)).toSubgroupAt
              ((blockKernelGroup_deg _ _).trans hI.group_deg) hKv) =
          (maxBlocks I.deg I.group I.window).length) := by
  have hG'_eq := Sims.toSubgroupAt_generate hI.group_deg hI.group_valid
  exact ⟨Cslib.GroupTheory.Perm.card_eq_of_isPreprimitive_of_isNilpotent Q hprim,
    (Cslib.GroupTheory.Perm.card_eq_of_isPreprimitive_of_isNilpotent Q₁ hprim₁).trans
      (Nat.card_fin 1),
    trampolineInit_genCap I hinit,
    trampolineStep_genCap (fun J ans hd => luksDispatch_done_genCap J ans hd)
      (trampolineInit_genCap I hinit) hstep,
    luksSolve_isValidAnswer hI,
    fun _ hc => luksSolve_autGens_length_le hc,
    fun hw => luksSolve_base hI hw,
    fun hs => luksSolve_seq hI hs,
    fun htwo hs => luksSolve_cosetBranch hI htwo hs,
    fun hK_deg hK hle hb => by
      simpa only [StringIsoInstance.groupSubgroup, hG'_eq] using
        Sims.cosetRepsBounded_length_eq_index ((Sims.generate_deg I.group).trans hI.group_deg)
          (Sims.generate_valid hI.group_valid) hK_deg hK
          (by simpa only [StringIsoInstance.groupSubgroup, hG'_eq] using hle)
          (by simpa only [StringIsoInstance.groupSubgroup, hG'_eq] using hb),
    fun htr h1 hKv => blockKernel_index_eq_of_nilpotent hI htr h1 hKv⟩

open Classical in
/-- External-module usability of `ComputableInPolyTime` composition (`luksDispatch`,
`trampolineStep luksDispatch`, `computableInPolyTime_luksSolve_nilpotent`), unified `MultiTapeTM`
certification (`exists_computableInTimeAndSpace_luksSolve`), and specialization to `p`-groups,
`2`-groups, and abelian groups via `IsPGroup.isNilpotent` and `CommGroup.isNilpotent`. -/
example {γ : Type} {encIn : γ ↪ List Bool}
    {I : γ → StringIsoInstance} {s : γ → Option TrampolineState}
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hs : ComputableInPolyTime s encIn encOptionTrampolineState)
    (p : ℕ) [Fact p.Prime] :
    ComputableInPolyTime (fun x => trampolineStep luksDispatch (s x))
        encIn encOptionTrampolineState ∧
      ComputableInPolyTime (fun x => luksDispatch (I x)) encIn encDispatchAction ∧
      (∃ c d, ComputableInTimeAndSpace luksSolve encStringIsoInstance encOptionIsoCoset
        (fun J => c * (if hJ : J.Valid then
            if Group.IsNilpotent (J.groupSubgroup hJ) then ((encStringIsoInstance J).length + 1) ^ d
            else ((J.deg ! + 1) * 16 ^ J.deg * ((encStringIsoInstance J).length + 1)) ^ d
          else ((encStringIsoInstance J).length + 1) ^ d))
        (fun J => c * (if hJ : J.Valid then
            if Group.IsNilpotent (J.groupSubgroup hJ) then ((encStringIsoInstance J).length + 1) ^ d
            else ((J.deg ! + 1) * ((encStringIsoInstance J).length + 1)) ^ d
          else ((encStringIsoInstance J).length + 1) ^ d))) ∧
      ComputableInPolyTime (fun x : NilpotentStringIsoInstance => luksSolve x.val)
        encNilpotentStringIsoInstance encOptionIsoCoset ∧
      ComputableInPolyTime
        (fun x : { J : StringIsoInstance // ∀ hJ : J.Valid, IsPGroup p (J.groupSubgroup hJ) } =>
          luksSolve x.val)
        (Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encStringIsoInstance)
        encOptionIsoCoset ∧
      ComputableInPolyTime
        (fun x : { J : StringIsoInstance // ∀ hJ : J.Valid, IsPGroup 2 (J.groupSubgroup hJ) } =>
          luksSolve x.val)
        (Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encStringIsoInstance)
        encOptionIsoCoset ∧
      ComputableInPolyTime
        (fun x : { J : StringIsoInstance //
            ∀ hJ : J.Valid, IsMulCommutative (J.groupSubgroup hJ) } => luksSolve x.val)
        (Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encStringIsoInstance)
        encOptionIsoCoset :=
  ⟨(computableInPolyTime_trampolineStep computableInPolyTime_luksDispatch).comp hs,
    by polytime,
    exists_computableInTimeAndSpace_luksSolve,
    computableInPolyTime_luksSolve_nilpotent,
    computableInPolyTime_luksSolve_nilpotent.comp (ComputableInPolyTime.of_eq
      (f := fun x : { J : StringIsoInstance // ∀ hJ : J.Valid, IsPGroup p (J.groupSubgroup hJ) } =>
        (⟨x.val, fun hJ => (x.property hJ).isNilpotent⟩ : NilpotentStringIsoInstance))
      fun _ => rfl),
    computableInPolyTime_luksSolve_nilpotent.comp (ComputableInPolyTime.of_eq
      (f := fun x : { J : StringIsoInstance // ∀ hJ : J.Valid, IsPGroup 2 (J.groupSubgroup hJ) } =>
        (⟨x.val, fun hJ => (x.property hJ).isNilpotent⟩ : NilpotentStringIsoInstance))
      fun _ => rfl),
    computableInPolyTime_luksSolve_nilpotent.comp (ComputableInPolyTime.of_eq
      (f := fun x : { J : StringIsoInstance //
          ∀ hJ : J.Valid, IsMulCommutative (J.groupSubgroup hJ) } =>
        (⟨x.val, fun hJ =>
          letI : CommGroup (x.val.groupSubgroup hJ) :=
            { (inferInstance : Group (x.val.groupSubgroup hJ)) with
              mul_comm := (x.property hJ).is_comm.comm }
          inferInstance⟩ : NilpotentStringIsoInstance))
      fun _ => rfl)⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.LuksTrampoline
