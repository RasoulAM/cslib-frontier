/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.SuppCases

/-!
# Collapse Couplings, Burst-Exit Bounds, and Budget Certificates for `UC.TypedPush`

This module proves the subsystem-collapse, burst-exit, outer-absorption, and polynomial-budget
certificates for the push-semantics UC combinators defined in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean`, in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime (original library
infrastructure; not Canetti's PPT ITM UC model). The theorems here supply the collapse,
burst-exit, outer-absorption, and budget certificates consumed by
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Dummy.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.subBurstCouplingCollapse`: exact `SubBurstCoupling` from
  `singletonSub (sub.collapse k)` to `sub` whenever `sub` satisfies `SubExitsWithin` at budget `k`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_collapse`: sampling-call budget preservation for
  `SubSystem.collapse`.
* `Cslib.Crypto.Protocols.UC.TypedPush.compAdvSub_exits`, `compPushSim_cascadeBounded`,
  `compPushSim_polyBounded`: internal burst-exit (`2 * tA + 3`), cascade-budget
  (`tA * (tD + 1) + tD`), and polynomial-budget certificates for `compPushSim`.
* `Cslib.Crypto.Protocols.UC.TypedPush.advAbsorbCtx_outerExits_and_emitBounded`,
  `absorbPushAdv_polyBounded`: outer burst-exit (`2 * m + 2`), emission-budget
  (`m * (tA + 1) + tA`), and polynomial-budget certificates for `absorbPushAdv`.

## Interface lemmas

`eval_initState_singletonSub`, `simPolyBound_pushCompSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 and §3.2 (background
  motivation only; independent statistical call-bounded typed-push formulation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability
open scoped ENNReal

/-! ### Section 1: Collapse coupling -/

section Collapse

/-- Initialization distribution of `singletonSub C`. -/
theorem eval_initState_singletonSub {sig : PortSig} (C : PushComponent sig) :
    (singletonSub C).initState.eval = C.init.eval.map fun s => ⟨fun _ => s, ∅⟩ := by
  have hpi : ProbComp.eval (OracleComp.pi fun _ : Fin 1 => C.init) =
      C.init.eval.map fun s _ => s := by
    simp only [OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
    refine (congrArg C.init.eval.bind (funext fun s => ?_)).trans (PMF.bind_pure_comp ..)
    refine congrArg PMF.pure (funext fun i => ?_)
    fin_cases i
    rfl
  simp only [SubSystem.initState, singletonSub, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (OracleComp.pi fun _ : Fin 1 => C.init)).bind fun vec =>
    PMF.pure (SubCompState.mk (sub := (singletonSub C).comp)
      (fun i => vec (FinEnum.equiv i)) ∅)) = _
  rw [hpi, PMF.bind_map]
  exact PMF.bind_pure_comp (f := fun s => SubCompState.mk (fun _ => s) ∅) C.init.eval

private theorem isQueryBounded_runBurstFrom {Sub : Type} [DecidableEq Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) {t : ℕ}
    (hComp : ∀ i, (sub.comp i).IsBounded t) (k : ℕ) (tok : SubToken subSig)
    (sc : SubCompState sub.comp) :
    (sub.runBurstFrom k tok sc).IsQueryBounded (k * t) := by
  induction k generalizing tok sc with
  | zero => exact .pure _ (0 * t)
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * t) t]
    dsimp only [SubSystem.runBurstFrom]
    split_ifs
    · exact .pure _ (t + k * t)
    · refine ((hComp tok.node).2 tok.input (sc.node tok.node)).bind fun ⟨out, _⟩ => ?_
      cases out with
      | yield | halt => exact .pure _ (k * t)
      | emit p _ =>
        dsimp only
        cases sub.wiring.fromSub tok.node p with
        | toEnv _ _ => exact .pure _ (k * t)
        | toNode _ _ _ => exact (ih _ _).bind_pure

/-- Sampling-call budget preservation for `SubSystem.collapse`. -/
theorem isBounded_collapse {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (k : ℕ) {t : ℕ} (hComp : ∀ i, (sub.comp i).IsBounded t) :
    (sub.collapse k).IsBounded (max (FinEnum.card Sub * t) (k * t)) := by
  refine ⟨?_, fun ⟨p, _⟩ sc => ?_⟩
  · exact ((OracleComp.isCostBounded_pi fun j =>
      (hComp ((FinEnum.equiv (α := Sub)).symm j)).1).bind_pure).mono (le_max_left _ _)
  · refine (OracleComp.IsCostBounded.bind_pure ?_).mono (le_max_right _ _)
    dsimp only [SubSystem.runBurst]
    cases sub.entry p with
    | toEnv _ _ => exact .pure _ (k * t)
    | toNode _ _ _ => exact isQueryBounded_runBurstFrom sub hComp k _ sc

private theorem cast_mem_support {ι : Type} {β : ι → Type} {f : (i : ι) → ProbComp (β i)}
    {a b : ι} (h : a = b) {v : β a} (hv : v ∈ (f a).eval.support) :
    cast (congrArg β h) v ∈ (f b).eval.support := by
  subst h
  exact hv

private theorem collapse_init_coupling {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) (k : ℕ)
    (Inv : SubCompState sub.comp → Prop)
    (hInit : ∀ nSub, (∀ i, nSub i ∈ (sub.comp i).init.eval.support) → Inv ⟨nSub, ∅⟩) :
    ∃ μ₀ : PMF (SubCompState (singletonSub (sub.collapse k)).comp × SubCompState sub.comp),
      (∀ sc ∈ μ₀.support, sc.1.node () = sc.2 ∧ sc.1.halted = ∅ ∧ Inv sc.2) ∧
      μ₀.map Prod.fst = (singletonSub (sub.collapse k)).initState.eval ∧
      μ₀.map Prod.snd = sub.initState.eval := by
  refine ⟨sub.initState.eval.map fun sc => (⟨fun _ => sc, ∅⟩, sc),
    fun _ h => ?_, ?_, (PMF.map_comp ..).trans (PMF.map_id _)⟩
  · supp_cases h with ⟨sc, hsc, rfl⟩
    supp_cases hsc [SubSystem.initState] with ⟨vec, hvec, rfl⟩
    exact ⟨rfl, rfl, hInit _ fun i => cast_mem_support (f := fun j => (sub.comp j).init)
      ((FinEnum.equiv (α := Sub)).symm_apply_apply i)
      ((ProbComp.mem_support_pi_iff _ vec).mp hvec (FinEnum.equiv i))⟩
  · rw [PMF.map_comp, eval_initState_singletonSub]
    rfl

private theorem collapse_burst_match {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) (k : ℕ)
    (Inv : SubCompState sub.comp → Prop)
    (hExit : ∀ tok sc, Inv sc → SubExitsWithin sub.comp sub.wiring Inv k tok sc)
    {sc₁ : SubCompState (singletonSub (sub.collapse k)).comp} {sc₂ : SubCompState sub.comp}
    (hrel : sc₁.node () = sc₂ ∧ sc₁.halted = ∅ ∧ Inv sc₂)
    (p : bdrySig.InPort) (msg : bdrySig.inMsg p) :
    ∃ μ : PMF (StandaloneBurstResult (singletonSub (sub.collapse k)) × StandaloneBurstResult sub),
      (∀ r ∈ μ.support, r.1.exit.isSome ∧ r.1.exit = r.2.exit ∧
        r.1.state.node () = r.2.state ∧ r.1.state.halted = ∅ ∧ Inv r.2.state) ∧
      μ.map Prod.fst = ((singletonSub (sub.collapse k)).runBurst 1 p msg sc₁).eval ∧
      μ.map Prod.snd = (sub.runBurst k p msg sc₂).eval := by
  rcases hrel with ⟨hnode, hhalt, hInv⟩
  let liftR : StandaloneBurstResult sub → StandaloneBurstResult (singletonSub (sub.collapse k)) :=
    fun r => ⟨1, some (r.exit.getD .resume), ⟨Function.update sc₁.node () r.state, ∅⟩⟩
  refine ⟨(sub.runBurst k p msg sc₂).eval.map fun r => (liftR r, r),
    fun _ h => ?_, ?_, (PMF.map_comp ..).trans (PMF.map_id _)⟩
  · supp_cases h with ⟨r, hr, rfl⟩
    have hex : r.exit.isSome ∧ Inv r.state := by
      unfold SubSystem.runBurst at hr
      cases he : sub.entry p with
      | toEnv _ _ =>
        simp only [he, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨rfl, hInv⟩
      | toNode _ _ _ =>
        simp only [he] at hr
        exact (subExitsWithin_iff_support_runBurstFrom sub Inv k _ sc₂).mp (hExit _ sc₂ hInv) r hr
    obtain ⟨ex, hexEq⟩ := Option.isSome_iff_exists.mp hex.1
    exact ⟨rfl, by simp [liftR, hexEq], Function.update_self () r.state sc₁.node, rfl, hex.2⟩
  · rw [PMF.map_comp]
    simp only [SubSystem.runBurst, singletonSub, SubSystem.runBurstFrom, hhalt,
      Finset.notMem_empty, ↓reduceIte, SubSystem.collapse, hnode, pmf_norm]
    refine (PMF.bind_pure_comp ..).symm.trans (congrArg _ (funext fun r => ?_))
    rcases r with ⟨_, _ | (_ | _), _⟩ <;> rfl

/-- Every `SubSystem` exiting within `k` steps under an invariant `Inv` is exactly burst-coupled
to its collapsed single-node component `singletonSub (sub.collapse k)`. -/
@[expose] def subBurstCouplingCollapse {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig) (k : ℕ)
    (Inv : SubCompState sub.comp → Prop)
    (hInit : ∀ nSub, (∀ i, nSub i ∈ (sub.comp i).init.eval.support) → Inv ⟨nSub, ∅⟩)
    (hExit : ∀ tok sc, Inv sc → SubExitsWithin sub.comp sub.wiring Inv k tok sc) :
    SubBurstCoupling (singletonSub (sub.collapse k)) sub 1 k where
  Rel sc₁ sc₂ := sc₁.node () = sc₂ ∧ sc₁.halted = ∅ ∧ Inv sc₂
  init_coupling := by exact collapse_init_coupling sub k Inv hInit
  burst_match := by exact collapse_burst_match sub k Inv hExit

end Collapse

/-! ### Section 2: Shared outer-burst engine -/

section OuterBurstEngine

private theorem inv_update_ne {ι : Type} [DecidableEq ι] {β : ι → Type}
    (f : (i : ι) → β i) {i j : ι} (v : β i) (hne : j ≠ i) {P : β j → Prop} (h : P (f j)) :
    P (Function.update f i v j) :=
  (Function.update_of_ne hne v f).symm ▸ h

variable {Out : Type} {envSig bdrySig : PortSig} {outSig : Out → PortSig}

private def EnvExitPost (ctx : AmbientContext envSig outSig bdrySig)
    (InvZ : ℕ → ctx.env.State → Prop) (P : AbsorbState ctx → Prop) (kZ : ℕ)
    (r : Option (EnvOutcome bdrySig.dual) × AbsorbState ctx) : Prop :=
  match r.1 with
  | none => False
  | some (.decide _) => True
  | some (.emit _ _) => ∃ kZ', kZ' + 1 ≤ kZ ∧ InvZ kZ' r.2.env ∧ P r.2

private theorem envExitPost_mono {ctx : AmbientContext envSig outSig bdrySig}
    {InvZ : ℕ → ctx.env.State → Prop} {P : AbsorbState ctx → Prop} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {r : Option (EnvOutcome bdrySig.dual) × AbsorbState ctx}
    (h : EnvExitPost ctx InvZ P k₁ r) : EnvExitPost ctx InvZ P k₂ r := by
  rcases r with ⟨_ | (_ | _), _⟩
  · exact h
  · obtain ⟨kZ', hk, hz, hp⟩ := h
    exact ⟨kZ', hk.trans hle, hz, hp⟩
  · trivial

private theorem runOuterBurst_from_env [DecidableEq Out]
    (ctx : AmbientContext envSig outSig bdrySig)
    (InvZ : ℕ → ctx.env.State → Prop) (P : AbsorbState ctx → Prop) (c : ℕ)
    (hStepZ : ∀ {k s d out s'}, InvZ k s → (out, s') ∈ (ctx.env.handle d s).eval.support →
      match out with | .emit _ _ => 1 ≤ k ∧ InvZ (k - 1) s' | .decide _ => True)
    (hPEnv : ∀ ast e', P ast → P { ast with env := e' })
    (hRound : ∀ (k kZ' : ℕ) (p : envSig.OutPort) (msg : envSig.outMsg p) (ast : AbsorbState ctx),
      InvZ kZ' ast.env → P ast → kZ' * (c + 1) + 1 + c ≤ k →
      (∀ k'' d'' ast'', kZ' * (c + 1) + 1 ≤ k'' → InvZ kZ' ast''.env → P ast'' →
        ∀ r ∈ (ctx.runOuterBurst k'' (.env d'') ast'').eval.support,
          EnvExitPost ctx InvZ P kZ' r) →
      ∀ r ∈ ((match ctx.fromEnv p with
        | .toEnv q hq => ctx.runOuterBurst k (.env (.deliver ⟨q, hq.symm ▸ msg⟩)) ast
        | .toOuter o q hq => ctx.runOuterBurst k (.node o ⟨q, hq.symm ▸ msg⟩) ast
        | .toSub q hq => pure (some (.emit q (hq.symm ▸ msg : bdrySig.inMsg q)), ast) :
          ProbComp (Option (EnvOutcome bdrySig.dual) × AbsorbState ctx))).eval.support,
        EnvExitPost ctx InvZ P (kZ' + 1) r) :
    ∀ (kZ k : ℕ) (d : EnvDelivery envSig) (ast : AbsorbState ctx),
      kZ * (c + 1) + 1 ≤ k → InvZ kZ ast.env → P ast →
      ∀ r ∈ (ctx.runOuterBurst k (.env d) ast).eval.support,
        EnvExitPost ctx InvZ P kZ r := by
  intro kZ
  induction kZ with
  | zero =>
    intro k d ast hk hZ _ r hr
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    supp_cases hr [AmbientContext.runOuterBurst] with ⟨⟨out, _⟩, hhand, hrem⟩
    have hs := hStepZ hZ hhand
    cases out with
    | decide _ =>
      supp_cases hrem
      trivial
    | emit _ _ => exact absurd hs.1 (by omega)
  | succ kZ' ih =>
    intro k d ast hk hZ hP r hr
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    supp_cases hr [AmbientContext.runOuterBurst] with ⟨⟨out, e'⟩, hhand, hrem⟩
    have hs := hStepZ hZ hhand
    cases out with
    | decide _ =>
      supp_cases hrem
      trivial
    | emit p msg =>
      have hk' : kZ' * (c + 1) + 1 + c ≤ k' := by
        rw [Nat.succ_mul] at hk
        omega
      exact hRound k' kZ' p msg { ast with env := e' } hs.2 (hPEnv ast e' hP) hk' ih r hrem

private theorem mem_support_initAbsorbState [FinEnum Out]
    (ctx : AmbientContext envSig outSig bdrySig) {ast : AbsorbState ctx}
    (h : ast ∈ ctx.initAbsorbState.eval.support) :
    ast.env ∈ ctx.env.init.eval.support ∧
      ∀ o, ast.outNode o ∈ (ctx.outComp o).init.eval.support := by
  supp_cases h [AmbientContext.initAbsorbState] with ⟨_, he₀, vec, hvec, rfl⟩
  exact ⟨he₀, fun o => cast_mem_support (f := fun j => (ctx.outComp j).init)
    ((FinEnum.equiv (α := Out)).symm_apply_apply o)
    ((ProbComp.mem_support_pi_iff _ vec).mp hvec (FinEnum.equiv o))⟩

private theorem outerExits_and_emitBounded_of_potential [DecidableEq Out] [FinEnum Out]
    (ctx : AmbientContext envSig outSig bdrySig) (m t₀ k_out : ℕ)
    (Q : ℕ → ℕ → AbsorbState ctx → Prop)
    (hInit : ∀ ast ∈ ctx.initAbsorbState.eval.support, Q m t₀ ast)
    (hStep : ∀ (d : EnvDelivery bdrySig.dual) (ast : AbsorbState ctx) (kZ k₀ : ℕ),
      kZ ≤ m → k₀ ≤ t₀ → Q kZ k₀ ast →
      ∀ r ∈ (ctx.runOuterBurst k_out (ctx.deliveryToken d) ast).eval.support,
        match r.1 with
        | none => False
        | some (.decide _) => True
        | some (.emit _ _) =>
          ∃ kZ' k₀', kZ' ≤ m ∧ k₀' ≤ t₀ ∧ Q kZ' k₀' r.2 ∧
            kZ' * (t₀ + 1) + k₀' + 1 ≤ kZ * (t₀ + 1) + k₀) :
    (∃ InvOut, ctx.OuterExitsWithin InvOut k_out) ∧
      (ctx.absorbEnv k_out).EmitBounded (m * (t₀ + 1) + t₀) := by
  refine ⟨⟨fun ast => ∃ kZ k₀, kZ ≤ m ∧ k₀ ≤ t₀ ∧ Q kZ k₀ ast,
      fun ast hast => ⟨m, t₀, le_rfl, le_rfl, hInit ast hast⟩,
      fun d ast ⟨kZ, k₀, hm, ht, hq⟩ r hr => ?_⟩,
    ⟨fun k ast => ∃ kZ k₀, kZ ≤ m ∧ k₀ ≤ t₀ ∧ Q kZ k₀ ast ∧ kZ * (t₀ + 1) + k₀ ≤ k,
      fun ast hast => ⟨m, t₀, le_rfl, le_rfl, hInit ast hast, le_rfl⟩,
      fun {k ast d out ast'} ⟨kZ, k₀, hm, ht, hq, hle⟩ hmem => ?_⟩⟩
  · have hs := hStep d ast kZ k₀ hm ht hq r hr
    rcases r with ⟨_ | (_ | _), _⟩
    · exact hs
    · obtain ⟨kZ', k₀', hm', ht', hq', _⟩ := hs
      exact ⟨kZ', k₀', hm', ht', hq'⟩
    · trivial
  · supp_cases hmem [AmbientContext.absorbEnv] with ⟨⟨ro, ast₁⟩, hr, heq⟩
    rcases heq with ⟨rfl, rfl⟩
    have hs := hStep d ast kZ k₀ hm ht hq (ro, ast₁) hr
    rcases ro with _ | (_ | _)
    · exact hs.elim
    · obtain ⟨kZ', k₀', hm', ht', hq', hdec⟩ := hs
      exact ⟨by omega, kZ', k₀', hm', ht', hq', by omega⟩
    · trivial

private theorem envExitPost_of_emit {ctx : AmbientContext envSig outSig bdrySig}
    {InvZ : ℕ → ctx.env.State → Prop} {P : AbsorbState ctx → Prop} {kZ' : ℕ}
    {r : Option (EnvOutcome bdrySig.dual) × AbsorbState ctx}
    {p : bdrySig.dual.OutPort} {msg : bdrySig.dual.outMsg p}
    (h1 : r.1 = some (.emit p msg)) (hz : InvZ kZ' r.2.env) (hp : P r.2) :
    EnvExitPost ctx InvZ P (kZ' + 1) r := by
  rcases r with ⟨r1, r2⟩
  dsimp only at h1 hz hp
  subst h1
  exact ⟨kZ', le_rfl, hz, hp⟩

private theorem potential_of_envExitPost {ctx : AmbientContext envSig outSig bdrySig}
    {InvZ : ℕ → ctx.env.State → Prop} {Inv₀ : ℕ → AbsorbState ctx → Prop}
    {m t₀ kZ k₀ : ℕ} (hm : kZ ≤ m)
    {r : Option (EnvOutcome bdrySig.dual) × AbsorbState ctx}
    (h : EnvExitPost ctx InvZ (fun ast => ∃ j ≤ t₀, Inv₀ j ast) kZ r) :
    match r.1 with
    | none => False
    | some (.decide _) => True
    | some (.emit _ _) =>
      ∃ kZ' k₀', kZ' ≤ m ∧ k₀' ≤ t₀ ∧ (InvZ kZ' r.2.env ∧ Inv₀ k₀' r.2) ∧
        kZ' * (t₀ + 1) + k₀' + 1 ≤ kZ * (t₀ + 1) + k₀ := by
  rcases r with ⟨_ | (_ | _), _⟩
  · exact h
  · obtain ⟨kZ', hk, hz, k₀', hk₀, h0⟩ := h
    exact ⟨kZ', k₀', by omega, hk₀, ⟨hz, h0⟩, by nlinarith⟩
  · trivial

end OuterBurstEngine

/-! ### Section 3: Budgets for `compPushSim` and `absorbPushAdv` -/

section CompSimBudgets

variable {PIn POut AIn AOut NIn NOut NIn₁ NOut₁ NIn₂ NOut₂ : Type}

/-- Every internal burst of `compAdvSub S_D A` exits within `2 * tA + 3` activations whenever `A`
is `tA`-cascade-bounded (for arbitrary `S_D`). -/
theorem compAdvSub_exits (S_D : PushComponent (pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂))
    (A : PushComponent (pushAdvSig AIn AOut NIn₁ NOut₁)) {tA : ℕ}
    (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) tA) :
    ∃ Inv : SubCompState (compAdvSub S_D A).comp → Prop,
      (∀ nSub, (∀ i, nSub i ∈ ((compAdvSub S_D A).comp i).init.eval.support) → Inv ⟨nSub, ∅⟩) ∧
      (∀ tok sc, Inv sc → SubExitsWithin (compAdvSub S_D A).comp (compAdvSub S_D A).wiring
        Inv (2 * tA + 3) tok sc) := by
  let specs : (i : CompAdvRole) → CascadeSpec (compAdvNodeSig AIn AOut NIn₁ NOut₁ NIn₂ NOut₂ i)
    | .outer => pushAdvCascadeSpec AIn AOut NIn₁ NOut₁
    | .inner => leafCascadeSpec _
  let rank : CompAdvRole → ℕ | .outer => 1 | .inner => 0
  let budget : CompAdvRole → ℕ | .outer => tA | .inner => 0
  have hW : SubReactiveWiring (compAdvSub S_D A).wiring specs rank := by
    rintro (_ | _) (_ | _) <;> first | trivial | exact Nat.zero_lt_one
  have hB : rankBudget rank budget 1 = tA := by
    unfold rankBudget
    rw [Fintype.sum_equiv compAdvRoleEquivFin2 _ (fun k : Fin 2 =>
      if rank (compAdvRoleEquivFin2.symm k) = 1 then budget (compAdvRoleEquivFin2.symm k) else 0)
      (fun i => by simp only [Equiv.symm_apply_apply])]
    simp [Fin.sum_univ_two, compAdvRoleEquivFin2, rank, budget]
  have hF : reactiveBurstFuel rank budget 1 = 2 * tA + 3 := by
    simp only [reactiveBurstFuel, hB]
    omega
  rw [← hF]
  refine subExitsWithin_of_subReactiveWiring _ _ specs rank budget 1
    (by rintro (_ | _) <;> decide) (fun i => ?_) hW
  cases i
  · exact hA
  · exact PushComponent.cascadeBounded_leaf S_D

private theorem compAdvSub_runBurstFrom_inv
    (S_D : PushComponent (pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂))
    (A : PushComponent (pushAdvSig AIn AOut NIn₁ NOut₁)) {tA tD : ℕ}
    {InvA : ℕ → A.State → Prop} {InvD : ℕ → S_D.State → Prop}
    (hStepA : CascadeStep A (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) tA InvA)
    (hStepD : CascadeStep S_D (pushAdvCascadeSpec NIn₁ NOut₁ NIn₂ NOut₂) tD InvD) (b : ℕ) :
    ∀ (tok : SubToken (compAdvNodeSig AIn AOut NIn₁ NOut₁ NIn₂ NOut₂))
      (sc : SubCompState (compAdvSub S_D A).comp) (kA kD : ℕ),
      kA ≤ tA → kD ≤ tD → InvA kA (sc.node .outer) → InvD kD (sc.node .inner) →
      ∀ r ∈ ((compAdvSub S_D A).runBurstFrom b tok sc).eval.support,
        ∃ kA' kD', kA' ≤ tA ∧ kD' ≤ tD ∧
          InvA kA' (r.state.node .outer) ∧ InvD kD' (r.state.node .inner) ∧
          (∀ q₂, r.exit = some (.emit .netQuery q₂) →
            match tok with
            | ⟨.inner, ⟨.netReply, _⟩⟩ => kA' * (tD + 1) + kD' + 1 ≤ kA * (tD + 1) + kD
            | ⟨.outer, ⟨.netReply, _⟩⟩ => kA' + 1 ≤ kA
            | ⟨.inner, ⟨.advQuery, _⟩⟩ => kA' ≤ kA
            | ⟨.outer, ⟨.advQuery, _⟩⟩ => True) := by
  induction b with
  | zero =>
    intro _ _ kA kD h1 h2 hA hD r hr
    supp_cases hr [SubSystem.runBurstFrom]
    exact ⟨kA, kD, h1, h2, hA, hD, fun _ h => nomatch h⟩
  | succ b ih =>
    rintro ⟨role, ⟨p, msg⟩⟩ sc kA kD h1 h2 hA hD r hr
    by_cases hh : role ∈ sc.halted
    · supp_cases hr [SubSystem.runBurstFrom, hh]
      exact ⟨kA, kD, h1, h2, hA, hD, fun _ h => nomatch h⟩
    · simp only [SubSystem.runBurstFrom, hh, ↓reduceIte] at hr
      supp_cases hr with ⟨⟨out, s'⟩, hhand, hrem⟩
      cases role with
      | outer =>
        have hs := hStepA hA hhand
        let sc' := { sc with node := Function.update sc.node .outer s' }
        have hD' : InvD kD (sc'.node .inner) := inv_update_ne sc.node s' (by decide) hD
        have hu : sc'.node .outer = s' := Function.update_self CompAdvRole.outer s' sc.node
        rcases out with ⟨_ | _, m⟩ | _ | _
        · supp_cases hrem [compAdvSub]
          exact ⟨tA, kD, le_rfl, h2, hu.symm ▸ by cases p <;> exact hs, hD', fun _ h => nomatch h⟩
        · supp_cases hrem [compAdvSub] with ⟨res, hres, rfl⟩
          cases p with
          | advQuery =>
            obtain ⟨a, d, ha, hd, hiA, hiD, _⟩ :=
              ih ⟨.inner, ⟨.advQuery, m⟩⟩ sc' tA kD le_rfl h2 (hu.symm ▸ hs) hD' res hres
            exact ⟨a, d, ha, hd, hiA, hiD, fun _ _ => trivial⟩
          | netReply =>
            obtain ⟨hpos, hs2⟩ : 1 ≤ kA ∧ InvA (kA - 1) s' := hs
            obtain ⟨a, d, ha, hd, hiA, hiD, hle⟩ := ih ⟨.inner, ⟨.advQuery, m⟩⟩
              sc' (kA - 1) kD (by omega) h2 (hu.symm ▸ hs2) hD' res hres
            exact ⟨a, d, ha, hd, hiA, hiD, fun q₂ hq => Nat.add_le_of_le_sub hpos (hle q₂ hq)⟩
        all_goals
          supp_cases hrem
          exact ⟨tA, kD, le_rfl, h2, hu.symm ▸ by cases p <;> exact hs, hD', fun _ h => nomatch h⟩
      | inner =>
        have hs := hStepD hD hhand
        let sc' := { sc with node := Function.update sc.node .inner s' }
        have hA' : InvA kA (sc'.node .outer) := inv_update_ne sc.node s' (by decide) hA
        have hu : sc'.node .inner = s' := Function.update_self CompAdvRole.inner s' sc.node
        rcases out with ⟨_ | _, m⟩ | _ | _
        · supp_cases hrem [compAdvSub] with ⟨res, hres, rfl⟩
          obtain ⟨a, d, ha, hd, hiA, hiD, hle⟩ := ih ⟨.outer, ⟨.netReply, m⟩⟩
            sc' kA tD h1 le_rfl hA' (hu.symm ▸ by cases p <;> exact hs) res hres
          refine ⟨a, d, ha, hd, hiA, hiD, fun q₂ hq => ?_⟩
          have hlt := hle q₂ hq
          cases p <;> nlinarith
        · supp_cases hrem [compAdvSub]
          cases p with
          | advQuery => exact ⟨kA, tD, h1, le_rfl, hA', hu.symm ▸ hs, fun _ _ => le_rfl⟩
          | netReply =>
            obtain ⟨hpos, hs2⟩ : 1 ≤ kD ∧ InvD (kD - 1) s' := hs
            exact ⟨kA, kD - 1, h1, by omega, hA', hu.symm ▸ hs2, fun _ _ => by omega⟩
        all_goals
          supp_cases hrem
          exact ⟨kA, tD, h1, le_rfl, hA', hu.symm ▸ by cases p <;> exact hs, fun _ h => nomatch h⟩

/-- Collapsing `compAdvSub S_D A` at any burst budget `b` preserves `CascadeBounded` with budget
`tA * (tD + 1) + tD`. -/
theorem compPushSim_cascadeBounded (S_D : PushComponent (pushAdvSig NIn₁ NOut₁ NIn₂ NOut₂))
    (A : PushComponent (pushAdvSig AIn AOut NIn₁ NOut₁)) {tA tD : ℕ} (b : ℕ)
    (hD : S_D.CascadeBounded (pushAdvCascadeSpec NIn₁ NOut₁ NIn₂ NOut₂) tD)
    (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn₁ NOut₁) tA) :
    ((compAdvSub S_D A).collapse b).CascadeBounded
      (pushAdvCascadeSpec AIn AOut NIn₂ NOut₂) (tA * (tD + 1) + tD) := by
  obtain ⟨InvA, hInitA, hStepA⟩ := hA
  obtain ⟨InvD, hInitD, hStepD⟩ := hD
  have hSA : CascadeStep A _ tA InvA := @hStepA
  have hSD : CascadeStep S_D _ tD InvD := @hStepD
  refine ⟨fun k sc => ∃ kA kD, kA ≤ tA ∧ kD ≤ tD ∧
      InvA kA (sc.node .outer) ∧ InvD kD (sc.node .inner) ∧ kA * (tD + 1) + kD ≤ k,
    fun sc hsc => ?_, fun {k sc inp out sc'} ⟨kA, kD, h1, h2, hiA, hiD, hle⟩ hmem => ?_⟩
  · supp_cases hsc [SubSystem.collapse, SubSystem.initState] with ⟨vec, hvec, rfl⟩
    have hv := (ProbComp.mem_support_pi_iff _ vec).mp hvec
    exact ⟨tA, tD, le_rfl, le_rfl, hInitA _ (hv 0), hInitD _ (hv 1), le_rfl⟩
  · supp_cases hmem [SubSystem.collapse] with ⟨r, hr, heq⟩
    rcases heq with ⟨rfl, rfl⟩
    rcases inp with ⟨_ | _, msg⟩
    · obtain ⟨a, d, ha, hd, hiA', hiD', _⟩ := compAdvSub_runBurstFrom_inv S_D A hSA hSD b
        ⟨.outer, ⟨.advQuery, msg⟩⟩ sc kA kD h1 h2 hiA hiD r hr
      exact ⟨a, d, ha, hd, hiA', hiD', by nlinarith⟩
    · obtain ⟨a, d, ha, hd, hiA', hiD', hdec⟩ := compAdvSub_runBurstFrom_inv S_D A hSA hSD b
        ⟨.inner, ⟨.netReply, msg⟩⟩ sc kA kD h1 h2 hiA hiD r hr
      have htop : a * (tD + 1) + d ≤ tA * (tD + 1) + tD := by nlinarith
      rcases hex : r.exit with _ | (⟨_ | _, q₂⟩ | _)
      · exact ⟨a, d, ha, hd, hiA', hiD', htop⟩
      · exact ⟨a, d, ha, hd, hiA', hiD', htop⟩
      · have hd' := hdec q₂ hex
        exact ⟨by omega, a, d, ha, hd, hiA', hiD', by omega⟩
      · exact ⟨a, d, ha, hd, hiA', hiD', htop⟩

/-- Polynomial budget preservation for `compPushSim`. -/
theorem compPushSim_polyBounded {S_D : PushAdversary NIn₁ NOut₁ NIn₂ NOut₂}
    {A : PushAdversary AIn AOut NIn₁ NOut₁} {pD pA : Polynomial ℕ}
    (hD : S_D.PolyBounded pD) (hA : A.PolyBounded pA) :
    (compPushSim S_D A pA.eval).PolyBounded ((2 * pA + 3) * (pA + pD)) := by
  intro κ
  set tA := pA.eval κ
  set tD := pD.eval κ
  have hev : ((2 * pA + 3) * (pA + pD)).eval κ = (2 * tA + 3) * (tA + tD) := by simp [tA, tD]
  rw [hev]
  refine ⟨?_, (compPushSim_cascadeBounded (S_D κ) (A κ) (2 * tA + 3) (hD κ).2 (hA κ).2).mono
    (by nlinarith)⟩
  refine (isBounded_collapse (compAdvSub (S_D κ) (A κ)) (2 * tA + 3) (t := tA + tD) ?_).mono ?_
  · rintro (_ | _)
    · exact (hA κ).1.mono (Nat.le_add_right _ _)
    · exact (hD κ).1.mono (Nat.le_add_left _ _)
  · change max (2 * (tA + tD)) ((2 * tA + 3) * (tA + tD)) ≤ _
    exact max_le (by nlinarith) le_rfl

/-- `compPushSim`'s budget is bounded by `pushCompSimPoly pD` at `κ + pA.eval κ`. -/
theorem simPolyBound_pushCompSim (pD pA : Polynomial ℕ) :
    UC.SimPolyBound (pushCompSimPoly pD) pA ((2 * pA + 3) * (pA + pD)) := fun κ => by
  simp only [pushCompSimPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  have hD : pD.eval κ ≤ pD.eval (κ + pA.eval κ) := pD.eval_mono (Nat.le_add_right _ _)
  nlinarith

private theorem advAbsorb_step_node (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) {tA k kA : ℕ}
    {InvA : ℕ → A.State → Prop}
    (hSA : CascadeStep A (pushAdvCascadeSpec AIn AOut NIn NOut) tA InvA)
    (inp : PortInput (pushAdvSig AIn AOut NIn NOut)) (ast : AbsorbState (advAbsorbCtx A Z))
    (hkA : kA ≤ tA) (hiA : InvA kA (ast.outNode ()))
    {r : Option (EnvOutcome (pushEnvSig PIn POut NIn NOut)) × AbsorbState (advAbsorbCtx A Z)}
    (hr : r ∈ ((advAbsorbCtx A Z).runOuterBurst (k + 1) (.node () inp) ast).eval.support) :
    (∃ nq j, r.1 = some (.emit .advQuery nq) ∧ r.2.env = ast.env ∧ j ≤ tA ∧
      InvA j (r.2.outNode ()) ∧ (inp.1 = .netReply → 1 ≤ kA ∧ j = kA - 1)) ∨
    (∃ d ast' j, ast'.env = ast.env ∧ j ≤ tA ∧ InvA j (ast'.outNode ()) ∧
      r ∈ ((advAbsorbCtx A Z).runOuterBurst k (.env d) ast').eval.support) := by
  by_cases hh : () ∈ ast.outHalted
  · simp only [AmbientContext.runOuterBurst, hh, ↓reduceIte] at hr
    exact Or.inr ⟨.resume, ast, kA, rfl, hkA, hiA, hr⟩
  · simp only [AmbientContext.runOuterBurst, hh, ↓reduceIte] at hr
    supp_cases hr with ⟨⟨out, s'⟩, hhand, hrem⟩
    have hs := hSA hiA hhand
    let ast' : AbsorbState (advAbsorbCtx A Z) :=
      { ast with outNode := Function.update ast.outNode () s' }
    have hu : ast'.outNode () = s' := Function.update_self () s' ast.outNode
    rcases inp with ⟨p, _⟩
    cases out with
    | yield =>
      have hs' : InvA tA s' := by cases p <;> exact hs
      exact Or.inr ⟨.resume, ast', tA, rfl, le_rfl, hu.symm ▸ hs', hrem⟩
    | halt =>
      have hs' : InvA tA s' := by cases p <;> exact hs
      exact Or.inr ⟨.resume, { ast' with outHalted := insert () ast.outHalted },
        tA, rfl, le_rfl, hu.symm ▸ hs', hrem⟩
    | emit q m' =>
      cases q with
      | advReply =>
        have hs' : InvA tA s' := by cases p <;> exact hs
        exact Or.inr ⟨.deliver ⟨.advReply, m'⟩, ast', tA, rfl, le_rfl, hu.symm ▸ hs', hrem⟩
      | netQuery =>
        supp_cases hrem [advAbsorbCtx]
        cases p with
        | advQuery =>
          exact Or.inl ⟨m', tA, rfl, rfl, le_rfl, hu.symm ▸ hs, fun h => nomatch h⟩
        | netReply =>
          obtain ⟨hpos, hs2⟩ : 1 ≤ kA ∧ InvA (kA - 1) s' := hs
          exact Or.inl ⟨m', kA - 1, rfl, rfl, by omega, hu.symm ▸ hs2, fun _ => ⟨hpos, rfl⟩⟩

/-- Outer burst-exit certificate and emission budget for `advAbsorbCtx A Z`. -/
theorem advAbsorbCtx_outerExits_and_emitBounded
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut)) {m tA : ℕ}
    (hZ : Z.EmitBounded m) (hA : A.CascadeBounded (pushAdvCascadeSpec AIn AOut NIn NOut) tA) :
    (∃ InvOut, (advAbsorbCtx A Z).OuterExitsWithin InvOut (2 * m + 2)) ∧
      ((advAbsorbCtx A Z).absorbEnv (2 * m + 2)).EmitBounded (m * (tA + 1) + tA) := by
  obtain ⟨InvZ, hInitZ, hStepZ⟩ := hZ
  obtain ⟨InvA, hInitA, hStepA⟩ := hA
  have hSA : CascadeStep A _ tA InvA := @hStepA
  let ctx := advAbsorbCtx A Z
  let P : AbsorbState ctx → Prop := fun ast => ∃ j ≤ tA, InvA j (ast.outNode ())
  have hFromEnv := runOuterBurst_from_env ctx InvZ P 1 hStepZ (fun _ _ h => h)
    (fun k kZ' p msg ast hz ⟨j, hj, hiA⟩ hk ih r hr => by
      cases p with
      | partyQuery =>
        supp_cases hr [ctx, advAbsorbCtx]
        exact ⟨kZ', le_rfl, hz, j, hj, hiA⟩
      | advQuery =>
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rcases advAbsorb_step_node A Z hSA ⟨.advQuery, msg⟩ ast hj hiA hr with
          ⟨_, j', h1, he, hj', hi', _⟩ | ⟨d', ast', j', he, hj', hi', hr'⟩
        · exact envExitPost_of_emit h1 (he ▸ hz) ⟨j', hj', hi'⟩
        · exact envExitPost_mono (Nat.le_succ _)
            (ih k' d' ast' (by omega) (he ▸ hz) ⟨j', hj', hi'⟩ r hr'))
  refine outerExits_and_emitBounded_of_potential ctx m tA (2 * m + 2)
    (fun kZ kA ast => InvZ kZ ast.env ∧ InvA kA (ast.outNode ()))
    (fun ast hast => let ⟨he, ho⟩ := mem_support_initAbsorbState ctx hast
      ⟨hInitZ _ he, hInitA _ (ho ())⟩)
    (fun d ast kZ kA hm ht ⟨hz, hiA⟩ r hr => ?_)
  rcases d with aux | ⟨_ | _, msg⟩ | _
  · exact potential_of_envExitPost hm
      (hFromEnv kZ _ (.start aux) ast (by omega) hz ⟨kA, ht, hiA⟩ r hr)
  · exact potential_of_envExitPost hm
      (hFromEnv kZ _ (.deliver ⟨.partyReply, msg⟩) ast (by omega) hz ⟨kA, ht, hiA⟩ r hr)
  · rcases advAbsorb_step_node A Z (k := 2 * m + 1) hSA ⟨.netReply, msg⟩ ast ht hiA hr with
      ⟨_, j', h1, he, hj', hi', hrep⟩ | ⟨d', ast', j', he, hj', hi', hr'⟩
    · obtain ⟨hpos, rfl⟩ := hrep rfl
      rcases r with ⟨r1, r2⟩
      dsimp only at h1 he hi'
      subst h1
      exact ⟨kZ, kA - 1, hm, hj', ⟨he ▸ hz, hi'⟩, by omega⟩
    · exact potential_of_envExitPost hm
        (hFromEnv kZ (2 * m + 1) d' ast' (by omega) (he ▸ hz) ⟨j', hj', hi'⟩ r hr')
  · exact potential_of_envExitPost hm (hFromEnv kZ _ .resume ast (by omega) hz ⟨kA, ht, hiA⟩ r hr)

/-- Polynomial budget preservation for `absorbPushAdv`. -/
theorem absorbPushAdv_polyBounded {A : PushAdversary AIn AOut NIn NOut}
    {Z : PushEnvironment PIn POut AIn AOut} {pA pZ : Polynomial ℕ}
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) :
    (absorbPushAdv A Z pZ.eval).PolyBounded (pushAbsorbAdvPoly pZ pA) := by
  intro κ
  set m := pZ.eval κ
  set tA := pA.eval κ
  have hev : (pushAbsorbAdvPoly pZ pA).eval κ = (2 * m + 2) * (m + tA) := by
    simp [pushAbsorbAdvPoly, m, tA]
  rw [hev]
  refine ⟨?_, (advAbsorbCtx_outerExits_and_emitBounded (A κ) (Z κ) (hZ κ).2 (hA κ).2).2.mono
    (by nlinarith)⟩
  refine (isBounded_absorbEnv (advAbsorbCtx (A κ) (Z κ)) (2 * m + 2) (t := m + tA)
    ((hZ κ).1.mono (Nat.le_add_right _ _)) (fun _ => (hA κ).1.mono (Nat.le_add_left _ _))).mono ?_
  have hcard : FinEnum.card Unit = 1 := rfl
  rw [hcard]
  exact max_le (by nlinarith) le_rfl

end CompSimBudgets

end Cslib.Crypto.Protocols.UC.TypedPush
