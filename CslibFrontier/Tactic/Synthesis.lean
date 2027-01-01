/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Synthesis
public meta import Lean.Elab.Tactic.Basic

/-!
# Finding available circuit wires

`synthesis_available` proves membership and inclusion of wire families by following unions,
indexed bundles, and local availability hypotheses. It also finds the wires retained by a
`Synthesis.Builder`. Semantic rewrites and bounds on indices remain ordinary local lemmas.
The tactic never adds a gate or invokes a synthesis theorem.

It first searches concrete builders' `wires` fields and syntactic union members `A₀ ∪ T₁ ∪ ⋯ ∪ Tₖ`
at reducible transparency, unfolding each builder step lazily so equal-width word operations are
never unfolded. Only if that fails does the plain form follow indexed families (`Set.range`,
`Set.iUnion`) and fall back to the general search at default transparency.

`synthesis_available [rules]` never runs the general search. It composes only the listed zero-cost
rewiring lemmas at reducible transparency up to depth 16, closing leaves by the syntactic union
and local-hypothesis search (including quantified membership hypotheses about a union member), so
a missing wire is reported at once. `synthesis_available []` runs that syntactic union search with
no extra rewiring lemmas.

Comparing union members or local subset and membership hypotheses assigns no metavariable of the
goal. The plain form leaves an obligation with an unassigned metavariable to the general search;
the rule-list form reports it as missing unless the listed lemmas determine its premises.

## Main definitions

* `synthesis_available`: close an available-wire obligation by structural proof search.
* `synthesis_step b using rule`: append a certified construction to `b`, finding its input wires.
  `synthesis_step [rules] b using rule` finds them with `synthesis_available [rules]`.
-/

public section

open Lean Meta Elab Tactic

private meta def setLevel? (setTy : Expr) : Option (Level × Expr) :=
  let t := setTy.consumeMData
  if t.isAppOfArity ``Set 1 then
    match t.getAppFn with
    | .const _ [u] => some (u, t.appArg!)
    | _ => none
  else none

private meta def matchSetSubset? (e : Expr) : Option (Level × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``HasSubset.Subset 4 then
    let a := e.getAppArgs
    (setLevel? a[0]!).map fun (u, α) => (u, α, a[2]!, a[3]!)
  else if e.isAppOfArity ``Set.Subset 3 then
    match e.getAppFn with
    | .const _ [u] => let a := e.getAppArgs; some (u, a[0]!, a[1]!, a[2]!)
    | _ => none
  else none

private meta def matchSetMem? (e : Expr) : Option (Level × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Membership.mem 5 then
    let a := e.getAppArgs
    (setLevel? a[1]!).map fun (u, _) => (u, a[0]!, a[3]!, a[4]!)
  else none

private meta def matchSetUnion? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Max.max 4 || e.isAppOfArity ``Union.union 4 then
    let a := e.getAppArgs; some (a[2]!, a[3]!)
  else none

private meta def matchSetSingleton? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Singleton.singleton 4 then some e.getAppArgs[3]! else none

/-- Unfold one `Builder.wires` projection on a concrete builder without reducing its fields. -/
private meta def exposeBuilderWiresStep? (e : Expr) : MetaM (Option Expr) := do
  let e := (← instantiateMVars e).consumeMData
  let some info ← getProjectionFnInfo? ``Cslib.Circuits.Synthesis.Builder.wires | return none
  let builder? := match e with
    | .proj ``Cslib.Circuits.Synthesis.Builder 0 builder => some (builder, #[])
    | _ =>
      if e.isAppOf ``Cslib.Circuits.Synthesis.Builder.wires then
        let a := e.getAppArgs
        a[info.numParams]?.map fun b => (b, a.extract (info.numParams + 1) a.size)
      else none
  let some (builder, trailing) := builder? | return none
  let builder ← withDefault <| whnf builder
  unless builder.isAppOf info.ctorName do return none
  let some wires := builder.getAppArgs[info.numParams + info.i]? | return none
  return some (← instantiateMVars (mkAppN wires trailing))

/-- Pre-indexed local hypotheses relevant to wire availability. -/
private meta structure LocalWireHyps where
  subsets : Array (Expr × Expr × Expr) := #[]
  mems : Array (Expr × Expr × Expr) := #[]
  forallMems : Array (Expr × Expr) := #[]

private meta def collectLocalWireHyps : MetaM LocalWireHyps := do
  let mut hyps : LocalWireHyps := {}
  for d in ← getLCtx do
    if d.isAuxDecl then continue
    let ty ← instantiateMVars d.type
    if let some (_, _, lhs, rhs) := matchSetSubset? ty then
      hyps := { hyps with subsets := hyps.subsets.push (d.toExpr, lhs, rhs) }
    else if let some (_, _, s, f) := matchSetMem? ty then
      hyps := { hyps with mems := hyps.mems.push (d.toExpr, s, f) }
    else if ty.isForall then
      let mut body := ty
      while body.isForall do body := body.bindingBody!
      if let some (_, _, rhs, _) := matchSetMem? body then
        if !rhs.hasLooseBVars then
          hyps := { hyps with forallMems := hyps.forallMems.push (d.toExpr, rhs) }
  return hyps

/-- Compare `a` and `b` without assigning anything. The comparison runs at a new metavariable
depth, so metavariables of the goal are rigid: a proof built from a successful comparison is well
typed as it stands, with no assignment that the caller would have to keep. -/
private meta def isDefEqMode (reducible : Bool) (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth <|
    withTransparency (if reducible then .reducible else .default) <| isDefEq a b

private meta partial def proveSubsetGo (u : Level) (α X S : Expr)
    (matching : Array (Expr × Expr)) (reducible : Bool) : MetaM (Option Expr) := do
  if ← isDefEqMode reducible X S then
    return some (mkApp2 (mkConst ``Set.Subset.rfl [u]) α S)
  for (h, rhs) in matching do
    if ← isDefEqMode reducible rhs S then return some h
  if let some (A, B) := matchSetUnion? S then
    if let some pf ← proveSubsetGo u α X B matching reducible then
      return some (mkApp5 (mkConst ``Set.subset_union_of_subset_right [u]) α X B pf A)
    if let some pf ← proveSubsetGo u α X A matching reducible then
      return some (mkApp5 (mkConst ``Set.subset_union_of_subset_left [u]) α X A pf B)
    return none
  if let some S' ← exposeBuilderWiresStep? S then
    return ← proveSubsetGo u α X S' matching reducible
  return none

private meta def proveSubset (u : Level) (α X S : Expr) (hyps : LocalWireHyps)
    (reducible : Bool := true) : MetaM (Option Expr) := do
  let mut matching : Array (Expr × Expr) := #[]
  for (h, lhs, rhs) in hyps.subsets do
    if ← isDefEqMode reducible X lhs then matching := matching.push (h, rhs)
  proveSubsetGo u α X S matching reducible

/-- Match `f ∈ Set.range g` directly, trying a pair index `(a, b)` when the domain is a product. -/
private meta def proveRangeMem? (u : Level) (α S f : Expr) (reducible : Bool) :
    MetaM (Option Expr) := do
  let S := S.consumeMData
  unless S.isAppOfArity ``Set.range 3 do return none
  let .const _ [_, v] := S.getAppFn | return none
  let a := S.getAppArgs
  let (ι, g) := (a[1]!, a[2]!)
  let mode := if reducible then TransparencyMode.reducible else TransparencyMode.default
  let ιWhnf ← whnfR ι
  if ιWhnf.isAppOfArity ``Prod 2 then
    if let .const _ [v₁, v₂] := ιWhnf.getAppFn then
      let st ← saveState
      let p := ιWhnf.getAppArgs
      let x ← mkFreshExprMVar p[0]!
      let y ← mkFreshExprMVar p[1]!
      let pair := mkApp4 (mkConst ``Prod.mk [v₁, v₂]) p[0]! p[1]! x y
      if ← withTransparency mode <| isDefEq (mkApp g pair).headBeta f then
        if (← x.mvarId!.isAssigned) && (← y.mvarId!.isAssigned) then
          return some (mkApp4 (mkConst ``Set.mem_range_self [u, v]) α ι g (← instantiateMVars pair))
      restoreState st
  let st ← saveState
  let i ← mkFreshExprMVar ι
  if ← withTransparency mode <| isDefEq (mkApp g i).headBeta f then
    if ← i.mvarId!.isAssigned then
      return some (mkApp4 (mkConst ``Set.mem_range_self [u, v]) α ι g (← instantiateMVars i))
  restoreState st
  return none

private meta partial def proveMemGo (u : Level) (α S f : Expr) (hyps : LocalWireHyps)
    (matching : Array (Expr × Expr)) (rangeMode? : Option Bool) : MetaM (Option Expr) := do
  match rangeMode? with
  | none =>
    for (h, rhs) in matching do
      if ← isDefEqMode true rhs S then return some h
    if let some g := matchSetSingleton? S then
      if ← isDefEqMode true f g then
        return some (mkApp2 (mkConst ``Set.mem_singleton_self [u]) α f)
    for (h, rhs) in hyps.forallMems do
      if ← isDefEqMode true rhs S then
        let st ← saveState
        let goalTy := mkApp5 (mkConst ``Membership.mem [u, u]) α
          (mkApp (mkConst ``Set [u]) α) (mkApp (mkConst ``Set.instMembership [u]) α) S f
        let m ← mkFreshExprMVar goalTy
        let ok ← try pure (← withReducible <| m.mvarId!.apply h).isEmpty catch _ => pure false
        if ok then return some (← instantiateMVars m)
        restoreState st
  | some red =>
    if let some pf ← proveRangeMem? u α S f red then return some pf
    if !red then
      if let some g := matchSetSingleton? S then
        if ← isDefEqMode false f g then
          return some (mkApp2 (mkConst ``Set.mem_singleton_self [u]) α g)
  if let some (A, B) := matchSetUnion? S then
    if let some pf ← proveMemGo u α B f hyps matching rangeMode? then
      return some (mkApp5 (mkConst ``Set.mem_union_right [u]) α f B A pf)
    if let some pf ← proveMemGo u α A f hyps matching rangeMode? then
      return some (mkApp5 (mkConst ``Set.mem_union_left [u]) α f A B pf)
    return none
  if let some S' ← exposeBuilderWiresStep? S then
    return ← proveMemGo u α S' f hyps matching rangeMode?
  return none

private meta def proveMem (u : Level) (α S f : Expr) (hyps : LocalWireHyps)
    (rangeMode? : Option Bool := none) : MetaM (Option Expr) := do
  let mut matching : Array (Expr × Expr) := #[]
  if rangeMode?.isNone then
    for (h, s, elem) in hyps.mems do
      if ← isDefEqMode true f elem then matching := matching.push (h, s)
  proveMemGo u α S f hyps matching rangeMode?

/-- Close a single goal syntactically at reducible transparency. -/
private meta def tryCloseSyntactic (g : MVarId) (hyps : LocalWireHyps) : MetaM Bool :=
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if let some (u, α, X, S) := matchSetSubset? ty then
      if let some pf ← proveSubset u α X S hyps true then g.assign pf; return true
      return false
    if let some (u, α, S, f) := matchSetMem? ty then
      if let some pf ← proveMem u α S f hyps none then g.assign pf; return true
      return false
    try withReducible g.assumption; return true catch _ => return false

/-- Close a goal in plain mode by syntactic search, introducing binders if needed, then matching
`Set.range` and singleton/subset members at reducible and then default transparency. -/
private meta def tryCloseDirect (g : MVarId) (hyps : LocalWireHyps) : MetaM Bool := do
  if ← tryCloseSyntactic g hyps then return true
  let st ← saveState
  let (fvars, g') ← g.intros
  let ok ← g'.withContext do
    let hyps' ← if fvars.isEmpty then pure hyps else collectLocalWireHyps
    if !fvars.isEmpty then
      if ← tryCloseSyntactic g' hyps' then return true
    let ty ← instantiateMVars (← g'.getType)
    if let some (u, α, S, f) := matchSetMem? ty then
      if let some pf ← proveMem u α S f hyps' (some true) then g'.assign pf; return true
      if let some pf ← proveMem u α S f hyps' (some false) then g'.assign pf; return true
    else if let some (u, α, X, S) := matchSetSubset? ty then
      if (matchSetSingleton? X).isSome then
        if let some pf ← proveSubset u α X S hyps' false then g'.assign pf; return true
    return false
  if ok then return true
  restoreState st
  return false

/-- Recursively apply only the listed rewiring rules at reducible transparency, closing leaves
with `tryCloseSyntactic`. -/
private meta partial def solveRewire (rules : Array AbstractMVarsResult)
    (hyps : LocalWireHyps) (g : MVarId) (depth : Nat) : MetaM Bool :=
  g.withContext do
    if ← tryCloseSyntactic g hyps then return true
    if depth == 0 then return false
    for r in rules do
      let st ← saveState
      let (mvars, _, e) ← openAbstractMVarsResult r
      let subgoals? ← try some <$> withReducible (g.apply e) catch _ => pure none
      if let some subgoals := subgoals? then
        let mut allOk := true
        for sg in subgoals do
          if ← sg.isAssigned then continue
          unless ← solveRewire rules hyps sg (depth - 1) do
            allOk := false; break
        if allOk && (← mvars.allM fun m => m.mvarId!.isAssigned) then return true
      restoreState st
    return false

/-- The fallback search behind plain `synthesis_available`, for goals outside direct union and
range lookup (such as `Set.iUnion` or definitions that must unfold at default transparency). -/
local syntax (name := synthesisAvailableSearch) "synthesis_available_search" : tactic
macro_rules | `(tactic| synthesis_available_search) => `(tactic|
  first
  | assumption
  | exact Set.mem_range_self _
  | rfl
  | (solve | apply Set.mem_union_right; synthesis_available_search)
  | (solve | apply Set.mem_union_left; synthesis_available_search)
  | (solve |
      change _ ∈ Set.iUnion _
      rw [Set.mem_iUnion]
      refine ⟨?_, ?_⟩
      rotate_left
      synthesis_available_search)
  | (solve | apply Set.range_subset_iff.mpr; intro i; synthesis_available_search)
  | (solve | apply Set.iUnion_subset; intro i; synthesis_available_search)
  | solve_by_elim (maxDepth := 3) (symm := false) (exfalso := false)
      (constructor := false) (intro := false) [Set.mem_range_self]
  | (solve | intro i; synthesis_available_search))

/-- Find already available wires, without synthesizing new functions. Unfolds concrete builders'
`wires` fields lazily, matches syntactic union members and local hypotheses at reducible
transparency, and in the plain form also follows indexed families (`Set.range`, `Set.iUnion`) and
falls back to default-transparency search. `synthesis_available [rules]` composes only the listed
availability lemmas at reducible transparency up to depth 16 and never runs the general search,
failing at once when a wire is missing. Comparing union members or local subset and membership
hypotheses assigns no metavariable of the goal. -/
syntax (name := synthesisAvailable) "synthesis_available" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| synthesis_available $[[$rules,*]]?) => withMainContext do
    let g ← getMainGoal
    let hyps ← collectLocalWireHyps
    match rules with
    | some rules =>
      let ruleRes ← rules.getElems.mapM fun r => do abstractMVars (← elabTerm r none)
      if ← solveRewire ruleRes hyps g 16 then
        replaceMainGoal []
      else
        throwError "synthesis_available could not find these wires among the available ones. \
          With a rule list it applies only the listed lemmas at reducible transparency and \
          matches union members syntactically; it does not follow indexed families. It never adds \
          a gate: append the missing construction first, with `synthesis_step` or `Builder.add`."
    | none =>
      if ← tryCloseDirect g hyps then
        replaceMainGoal []
      else
        evalTactic (← `(tactic| first
          | synthesis_available_search
          | fail "synthesis_available could not find these wires among the available ones. It \
              follows unions, indexed families, the wires of a `Synthesis.Builder` and local \
              hypotheses. It never adds a gate: append the missing construction first, with \
              `synthesis_step` or `Builder.add`."))

/-- Append a synthesis rule to the named builder, solving its available-wire premises with
`synthesis_available`, or with `synthesis_available [rules]` when a rule list is given. -/
syntax (name := synthesisStep) "synthesis_step " (" [" term,* "] ")? ident " using " term : tactic
macro_rules
  | `(tactic| synthesis_step $[[$rules,*]]? $b:ident using $rule:term) =>
    `(tactic| let $b := ($b).add (by apply $rule <;> synthesis_available $[[$rules,*]]?))

end
