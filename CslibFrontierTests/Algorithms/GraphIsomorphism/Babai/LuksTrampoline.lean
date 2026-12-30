/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.Trampoline
import CslibFrontier.Tactic.PolyTime

/-!
# Client tests for the Luks DFS stack-frame trampoline

External `module` usability client (without `import all`) exercising `Luks.Trampoline` across:

* Degenerate `deg = 0`, `deg = 1`, and malformed/invalid boundary instances, plus active
  `capGroup` generator-count compression (`gens.length > deg ^ 2` compressed back to `≤ deg ^ 2`).
* Concrete multi-step `trampolineStep` `decide` trajectories exercising every `DispatchAction` and
  `StackFrame` constructor: `.done`, `.seq` (`SeqFrame`), `.branch` (`BranchFrame`),
  `.cosetBranch` (`CosetFrame` -> `Sims.CosetTrampoline.step` -> `BranchFrame`), and `.restrict`
  (`StackFrame.restrict` -> `restrictInstance` -> `liftRestrictedAnswer`), on both isomorphic and
  non-isomorphic string pairs.
* External-module theorem usability (`GenCapCoset`, `GenCapState`, `trampolineInit_genCap`,
  `trampolineStep_genCap`, `retStateBound`, `length_encTrampolineState_ret_le`, `RunsTo`,
  `exists_computableInTimeAndSpace_trampoline`) and `ComputableInPolyTime` composition via
  `fun_prop` and `polytime`.
-/

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.LuksTrampoline

open Cslib.Algorithms.GraphIsomorphism.Babai
open Cslib.Algorithms.GraphIsomorphism.Babai.Sims
open Cslib.Algorithms.GraphIsomorphism.Babai.Luks
open Turing.MultiTapeTM ComputableInPolyTime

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

end CslibFrontierTests.Algorithms.GraphIsomorphism.Babai.LuksTrampoline
