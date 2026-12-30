/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup.Defs
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Tactic.SuppCases

/-!
# `SubBurstCoupling` Lifting and Single-Slot Global-Setup Composition for `UC.TypedPush`

Lifts `SubBurstCoupling` across `GlobalSetup.Defs` decompositions and defines the native
single-slot outer hybrid context `gSlotCtx` wrapping `gSharedSub G P S`, proving outer-burst
exit, reactive termination, `Z → G` non-interposition through `gCallerMuxComp`, and concrete
single-slot composition via `AmbientContext.absorbEnv` (`#6043`, `#8377`).

All declarations are original library infrastructure in the statistical,
unbounded-local-computation, call-bounded, single-token push runtime with static wiring (not the
PPT ITM GUC/EUC composition theorem of [CanettiDPW2007], ePrint 2006/432, Theorem 2.3, or
[Canetti2020], Theorem 3 or Theorem 22).

## Model and scope

* **Arbitrary-`G` vs. fixed-`G` `SubBurstCoupling`:** Session-level and nested-`SubContext` lifts
  under `gSetupCtx` keep the direct 1-hop `Z ↔ G` wire and hold for every (even
  caller-distinguishing) `G`. Fixed-`G` `gSharedSub` lifting keeps `G` inside the coupled burst,
  allowing `P₁` and `A₂` to query distinct `G` caller ports.
* **Shared `.env` port via `gCallerMuxComp`:** In `plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)`,
  `Z`, `ρ`, and `A` share `G`'s `.env` port through the fixed deterministic zero-budget multiplexer
  `gCallerMuxComp`, while `P` and `S` keep `G`'s `.proto` and `.adv` ports. For a caller-oblivious
  setup (such as `ucGSetupComp G κ`), all five invoke the same `G` handler; for a
  caller-distinguishing `G`, `ρ`'s and `A`'s queries arrive tagged `.env`.
* **No `F * k_out` fuel inflation under reactive termination:** `eval_run_gSlot_eq_absorbEnv`
  matches the plugged system with `gExecSystem G P S ((gSlotCtx ρ A Z).absorbEnv k_out)` at the
  same fuel `F` once the plugged system has zero timeout mass at `F`. (For the timeout-tail variant,
  `typedPush_plugSystem_indistinguishableWithin_of_sub_tail (gSlotCtx ρ A Z)` applies directly
  since `gExecGame G P A` is definitionally `subSystemGame (gSharedSub G P A)`.)

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.GMuxIn`, `GMuxOut`, `gMuxSig`, `gCallerMuxComp`,
  `gMuxCascadeSpec`: fixed deterministic setup-query multiplexer indexed by `GCaller`.
* `Cslib.Crypto.Protocols.UC.TypedPush.GPushHybridIn`, `GPushHybridOut`, `gPushHybridSig`,
  `gPushHybridCascadeSpec`, `GPushHybridAdvIn`, `GPushHybridAdvOut`, `gPushHybridAdvSig`,
  `gPushHybridAdvCascadeSpec`: native hybrid protocol and outer adversary interfaces.
* `Cslib.Crypto.Protocols.UC.TypedPush.GSlotOutRole`, `gSlotOutRoleEquivFin3`, `gSlotOutSig`,
  `gSlotCtx`, `gSlotOuterFuel`, `gSlotBurstFuel`, `gExecGame`: single-slot outer hybrid context,
  explicit burst budgets, and standalone `gExecSystem` game adapter.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_gExecSystem_le_of_subBurstCoupling`,
  `eval_exec_gExecSystem_eq_of_subBurstCoupling`,
  `gExecSystem_indistinguishableWithin_of_subBurstCoupling`,
  `gSetupCtx_compose_indistinguishableWithin_of_subBurstCoupling`,
  `gExecSystem_indistinguishableWithin_of_shared_subBurstCoupling`: `SubBurstCoupling` lifts for
  arbitrary and fixed shared setups.
* `Cslib.Crypto.Protocols.UC.TypedPush.isBounded_gSlotCtx_absorbEnv`,
  `outerExitsWithin_gSlotCtx`, `eval_run_none_eq_zero_gSlot`: sampling budget, outer-burst exit,
  and reactive zero-timeout termination for `gSlotCtx`.
* `Cslib.Crypto.Protocols.UC.TypedPush.support_gSlot_mux_envQuery_from_env`,
  `runFrom_gSlot_env_globalQuery`: `Z → G` provenance and non-interposition in `gSlotCtx`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_gSlot_eq_absorbEnv`,
  `advantage_gSlot_le_of_reactive`: same-fuel context absorption and reactive single-slot
  global-setup composition transfer.

## Interface lemmas

`isBounded_gCallerMuxComp`, `cascadeBounded_gCallerMuxComp`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (full version ePrint 2006/432, October 3, 2007), §2.2.3–§2.2.4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### `SubBurstCoupling` lifting over shared global setups -/

private theorem indist_of_eval_run_eq {N₁ N₂ M₁ M₂ : Type}
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq M₁] [DecidableEq M₂]
    [FinEnum N₁] [FinEnum N₂] [FinEnum M₁] [FinEnum M₂] {Resource : Type*}
    {e₁ e₂ f₁ f₂ : PortSig} {s₁ : N₁ → PortSig} {s₂ : N₂ → PortSig}
    {t₁ : M₁ → PortSig} {t₂ : M₂ → PortSig}
    {S₁ : TypedSystem e₁ s₁} {S₂ : TypedSystem e₂ s₂}
    {T₁ : TypedSystem f₁ t₁} {T₂ : TypedSystem f₂ t₂}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0} {K : ℕ}
    (h₁ : ∀ aux n, (run S₁ aux n).eval = (run T₁ aux n).eval)
    (h₂ : ∀ aux n, (run S₂ aux n).eval = (run T₂ aux n).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame S₁) Within tail)
    (hInd : Game.SuccWithin (typedPushTimeoutGame T₁) Within tail →
      Game.IndistinguishableWithin (typedPushGame T₁)
        (fun aux n => typedPushGame T₂ aux (K * n)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame S₁)
      (fun aux n => typedPushGame S₂ aux (K * n)) Within tail := by
  have hT : Game.SuccWithin (typedPushTimeoutGame T₁) Within tail := fun n r aux hw => by
    simpa only [typedPushTimeoutGame, ProbComp.eval_map, h₁ aux n] using hTail n r aux hw
  intro n r aux hw
  simpa only [typedPushGame, eval_exec, h₁ aux n, h₂ aux (K * n)] using hInd hT n r aux hw

private def emptyOuterCtx {bdrySig : PortSig} (Z : EnvComponent bdrySig.dual) :
    AmbientContext bdrySig.dual (fun e : Empty => e.elim) bdrySig where
  env := Z
  outComp e := e.elim
  fromEnv p := .toSub p
  fromOuter e := e.elim
  fromSub q := .toEnv q

private theorem eval_run_close_eq_plug_empty {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig}
    (sub : SubSystem bdrySig subSig) (Z : EnvComponent bdrySig.dual)
    (aux : List Bool) (fuel : ℕ) :
    (run (sub.close Z) aux fuel).eval =
      (run (plugSystem (emptyOuterCtx Z) sub) aux fuel).eval := by
  let e : Sub ≃ Empty ⊕ Sub := (Equiv.emptySum Empty Sub).symm
  have hSig : (fun x => subSig (e.symm x)) = Sum.elim (fun x : Empty => x.elim) subSig :=
    funext fun | .inl v => v.elim | .inr _ => rfl
  rw [← eval_run_reindexSystem e]
  refine congrArg ProbComp.eval (run_congr_sig hSig _ _ rfl
    (fun | .inl v => v.elim | .inr _ => HEq.rfl) (fun q => ?_) (fun x p₁ p₂ hp => ?_) aux fuel)
  · dsimp only [reindexSystem, reindexWiring, SubSystem.close, plugSystem, emptyOuterCtx,
      plugCtxDest, plugSubDest]
    cases sub.entry q
    exacts [reindexDest_toEnv_heq e hSig, reindexDest_toNode_heq e hSig rfl HEq.rfl]
  · rcases x with v | s
    · exact v.elim
    · cases eq_of_heq hp
      dsimp only [reindexSystem, reindexWiring, SubSystem.close, plugSystem, emptyOuterCtx,
        plugSubDest]
      change reindexDest e (sub.wiring.fromSub s p₁) ≍ _
      cases sub.wiring.fromSub s p₁
      exacts [reindexDest_toEnv_heq e hSig, reindexDest_toNode_heq e hSig rfl HEq.rfl]

section BurstLifts

variable {PIn POut AIn AOut NIn₁ NOut₁ NIn₂ NOut₂ GIn GOut : Type}
  (G : PushComponent (gPushSetupSig GIn GOut))
  {P₁ : PushComponent (gPushProtoSig PIn POut NIn₁ NOut₁ GIn GOut)}
  {A₁ : PushComponent (gPushAdvSig AIn AOut NIn₁ NOut₁ GIn GOut)}
  {P₂ : PushComponent (gPushProtoSig PIn POut NIn₂ NOut₂ GIn GOut)}
  {A₂ : PushComponent (gPushAdvSig AIn AOut NIn₂ NOut₂ GIn GOut)}
  (Z : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut))

/-- **Session-level `SubBurstCoupling` lift (`run`)**: transfers `gExecSystem` at sharp fuel factor
`max 1 b₂` for every shared setup `G` and environment `Z`. -/
theorem eval_run_gExecSystem_le_of_subBurstCoupling {b₁ b₂ : ℕ}
    (c : SubBurstCoupling (gSessionSub P₁ A₁) (gSessionSub P₂ A₂) b₁ b₂)
    (aux : List Bool) (n : ℕ) (b : Bool) :
    (run (gExecSystem G P₁ A₁ Z) aux n).eval (some b) ≤
      (run (gExecSystem G P₂ A₂ Z) aux (n * max 1 b₂)).eval (some b) := by
  rw [eval_run_gExecSystem_eq_plugSystem_gSetupCtx, eval_run_gExecSystem_eq_plugSystem_gSetupCtx]
  exact eval_run_plugSystem_le_of_entersNode (gSetupCtx G Z) c
    (gSessionSub_entersNode P₁ A₁) aux n b

/-- **Zero-timeout session-level `SubBurstCoupling` equality (`exec`)**. -/
theorem eval_exec_gExecSystem_eq_of_subBurstCoupling {b₁ b₂ f₁ f₂ : ℕ}
    (c : SubBurstCoupling (gSessionSub P₁ A₁) (gSessionSub P₂ A₂) b₁ b₂) (aux : List Bool)
    (hnone₁ : (run (gExecSystem G P₁ A₁ Z) aux f₁).eval none = 0)
    (hnone₂ : (run (gExecSystem G P₂ A₂ Z) aux f₂).eval none = 0) :
    (exec (gExecSystem G P₁ A₁ Z) aux f₁).eval =
      (exec (gExecSystem G P₂ A₂ Z) aux f₂).eval := by
  rw [eval_run_gExecSystem_eq_plugSystem_gSetupCtx] at hnone₁ hnone₂
  rw [eval_exec, eval_exec, eval_run_gExecSystem_eq_plugSystem_gSetupCtx,
    eval_run_gExecSystem_eq_plugSystem_gSetupCtx,
    eval_run_plugSystem_eq_of_none_eq_zero (gSetupCtx G Z) c aux hnone₁ hnone₂]

/-- **Concrete session-level `SubBurstCoupling` advantage transfer** at fuel `max 1 b₂ * n`. -/
theorem gExecSystem_indistinguishableWithin_of_subBurstCoupling {Resource : Type*} {b₁ b₂ : ℕ}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling (gSessionSub P₁ A₁) (gSessionSub P₂ A₂) b₁ b₂)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (gExecSystem G P₁ A₁ Z)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame (gExecSystem G P₁ A₁ Z))
      (fun aux n => typedPushGame (gExecSystem G P₂ A₂ Z) aux (max 1 b₂ * n)) Within tail :=
  indist_of_eval_run_eq (eval_run_gExecSystem_eq_plugSystem_gSetupCtx G P₁ A₁ Z)
    (eval_run_gExecSystem_eq_plugSystem_gSetupCtx G P₂ A₂ Z) hTail
    (typedPush_plugSystem_indistinguishableWithin_of_entersNode (gSetupCtx G Z) c
      (gSessionSub_entersNode P₁ A₁))

/-- **Nested single-slot `SubBurstCoupling` transfer under `gSetupCtx`**: keeps the direct 1-hop
`Z ↔ G` wire for arbitrary `G`, `Z`, and middle `SubContext` `mid`, at fuel factor `max 1 b₂`. -/
theorem gSetupCtx_compose_indistinguishableWithin_of_subBurstCoupling
    {Out₂ Sub₁ Sub₂ : Type} [DecidableEq Out₂] [DecidableEq Sub₁] [DecidableEq Sub₂]
    [FinEnum Out₂] [FinEnum Sub₁] [FinEnum Sub₂] {Resource : Type*}
    {bdrySig : PortSig} {outSig₂ : Out₂ → PortSig}
    {subSig₁ : Sub₁ → PortSig} {subSig₂ : Sub₂ → PortSig}
    (mid : SubContext (gSessionBdrySig PIn POut AIn AOut GIn GOut) outSig₂ bdrySig)
    {sub₁ : SubSystem bdrySig subSig₁} {sub₂ : SubSystem bdrySig subSig₂} {b₁ b₂ : ℕ}
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling sub₁ sub₂ b₁ b₂) (hEnter : sub₁.EntersNode)
    (hTail : Game.SuccWithin
      (typedPushTimeoutGame (plugSystem (gSetupCtx G Z) (mid.plugSub sub₁))) Within tail) :
    Game.IndistinguishableWithin
      (typedPushGame (plugSystem (gSetupCtx G Z) (mid.plugSub sub₁)))
      (fun aux n => typedPushGame (plugSystem (gSetupCtx G Z) (mid.plugSub sub₂))
        aux (max 1 b₂ * n))
      Within tail :=
  indist_of_eval_run_eq
    (fun aux n => (eval_run_plugSystem_compose (gSetupCtx G Z) mid sub₁ aux n).symm)
    (fun aux n => (eval_run_plugSystem_compose (gSetupCtx G Z) mid sub₂ aux n).symm) hTail
    (typedPush_plugSystem_indistinguishableWithin_of_entersNode
      ((gSetupCtx G Z).compose mid) c hEnter)

/-- **Fixed-`G` `SubBurstCoupling` advantage transfer**: keeps `G` inside the coupled burst,
allowing `P₁` and `A₂` to query distinct `G` caller ports. -/
theorem gExecSystem_indistinguishableWithin_of_shared_subBurstCoupling {Resource : Type*}
    {b₁ b₂ : ℕ} {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (c : SubBurstCoupling (gSharedSub G P₁ A₁) (gSharedSub G P₂ A₂) b₁ b₂)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (gExecSystem G P₁ A₁ Z)) Within tail) :
    Game.IndistinguishableWithin (typedPushGame (gExecSystem G P₁ A₁ Z))
      (fun aux n => typedPushGame (gExecSystem G P₂ A₂ Z) aux (max 1 b₂ * n)) Within tail :=
  indist_of_eval_run_eq (eval_run_close_eq_plug_empty (gSharedSub G P₁ A₁) Z)
    (eval_run_close_eq_plug_empty (gSharedSub G P₂ A₂) Z) hTail
    (typedPush_plugSystem_indistinguishableWithin_of_entersNode
      (emptyOuterCtx (bdrySig := (gPushEnvSig PIn POut AIn AOut GIn GOut).dual) Z) c
      (gSharedSub_entersNode G P₁ A₁))

end BurstLifts

/-! ### Deterministic setup multiplexer and single-slot outer hybrid context -/

/-- Input ports of `gCallerMuxComp` (`.env` = `Z`, `.proto` = `ρ`, `.adv` = `A`). -/
inductive GMuxIn : Type where
  | query (c : GCaller) | reply
  deriving DecidableEq, Repr

/-- Output ports of `gCallerMuxComp`. -/
inductive GMuxOut : Type where
  | toGlobal | reply (c : GCaller)
  deriving DecidableEq, Repr

/-- Port signature of `gCallerMuxComp`. -/
abbrev gMuxSig (GIn GOut : Type) : PortSig where
  InPort := GMuxIn
  inMsg | .query _ => GIn | .reply => GOut
  OutPort := GMuxOut
  outMsg | .toGlobal => GIn | .reply _ => GOut

/-- Fixed deterministic multiplexer routing outer `Z`, `ρ`, and `A` setup queries to `G`'s `.env`
port and returning each reply to the most recent caller (yielding on an unsolicited reply). -/
@[expose] def gCallerMuxComp (GIn GOut : Type) : PushComponent (gMuxSig GIn GOut) :=
  PushComponent.ofPure (Option GCaller) none fun
    | ⟨.query c, q⟩, _ => (.emit .toGlobal q, some c)
    | ⟨.reply, r⟩, some c => (.emit (.reply c) r, none)
    | ⟨.reply, _⟩, none => (.yield, none)

/-- `gCallerMuxComp` makes zero sampling calls. -/
theorem isBounded_gCallerMuxComp (GIn GOut : Type) : (gCallerMuxComp GIn GOut).IsBounded 0 :=
  PushComponent.isBounded_ofPure _ _ _

/-- Cascade specification for `gCallerMuxComp`. -/
@[expose] def gMuxCascadeSpec (GIn GOut : Type) : CascadeSpec (gMuxSig GIn GOut) where
  isReplyIn | .query _ => false | .reply => true
  isCallOut | .toGlobal => true | .reply _ => false

/-- `gCallerMuxComp` has cascade budget `0`. -/
theorem cascadeBounded_gCallerMuxComp (GIn GOut : Type) :
    (gCallerMuxComp GIn GOut).CascadeBounded (gMuxCascadeSpec GIn GOut) 0 := by
  dsimp only [PushComponent.CascadeBounded, gCallerMuxComp, PushComponent.ofPure]
  refine ⟨fun _ _ => True, fun _ _ => trivial, fun {_ s inp _ _} _ hmem => ?_⟩
  rcases inp with ⟨_ | _, _⟩ <;> cases s <;> supp_cases hmem <;> trivial

/-- Local input ports of a native single-slot global-setup hybrid protocol `ρ`. -/
inductive GPushHybridIn : Type where
  | partyQuery | netQuery | subReply | globalReply
  deriving DecidableEq, Repr

/-- Local output ports of a native single-slot global-setup hybrid protocol `ρ`. -/
inductive GPushHybridOut : Type where
  | partyReply | netReply | subQuery | globalQuery
  deriving DecidableEq, Repr

/-- Port signature of a native single-slot global-setup hybrid protocol `ρ`. -/
abbrev gPushHybridSig (PIn POut NIn NOut SubPIn SubPOut GIn GOut : Type) : PortSig where
  InPort := GPushHybridIn
  inMsg | .partyQuery => PIn | .netQuery => NIn | .subReply => SubPOut | .globalReply => GOut
  OutPort := GPushHybridOut
  outMsg | .partyReply => POut | .netReply => NOut | .subQuery => SubPIn | .globalQuery => GIn

/-- Cascade specification for a native hybrid protocol `ρ`. -/
@[expose] def gPushHybridCascadeSpec (PIn POut NIn NOut SubPIn SubPOut GIn GOut : Type) :
    CascadeSpec (gPushHybridSig PIn POut NIn NOut SubPIn SubPOut GIn GOut) where
  isReplyIn | .subReply | .globalReply => true | .partyQuery | .netQuery => false
  isCallOut | .subQuery | .globalQuery => true | .partyReply | .netReply => false

/-- Local input ports of an outer adversary `A` in `gSlotCtx`. -/
inductive GPushHybridAdvIn : Type where
  | advQuery | outerNetReply | subNetReply | globalReply
  deriving DecidableEq, Repr

/-- Local output ports of an outer adversary `A` in `gSlotCtx`. -/
inductive GPushHybridAdvOut : Type where
  | advReply | outerNetQuery | subNetQuery | globalQuery
  deriving DecidableEq, Repr

/-- Port signature of an outer adversary `A` facing `Z`, `ρ`, the inner slot, and `G`. -/
abbrev gPushHybridAdvSig (AIn AOut NIn NOut SubAIn SubAOut GIn GOut : Type) : PortSig where
  InPort := GPushHybridAdvIn
  inMsg | .advQuery => AIn | .outerNetReply => NOut | .subNetReply => SubAOut | .globalReply => GOut
  OutPort := GPushHybridAdvOut
  outMsg | .advReply => AOut | .outerNetQuery => NIn | .subNetQuery => SubAIn | .globalQuery => GIn

/-- Cascade specification for an outer adversary `A` in `gSlotCtx`. -/
@[expose] def gPushHybridAdvCascadeSpec (AIn AOut NIn NOut SubAIn SubAOut GIn GOut : Type) :
    CascadeSpec (gPushHybridAdvSig AIn AOut NIn NOut SubAIn SubAOut GIn GOut) where
  isReplyIn | .advQuery => false | .outerNetReply | .subNetReply | .globalReply => true
  isCallOut | .advReply => false | .outerNetQuery | .subNetQuery | .globalQuery => true

/-- Outer node roles in `gSlotCtx`: fixed setup multiplexer, hybrid protocol `ρ`, adversary `A`. -/
inductive GSlotOutRole : Type where
  | mux | rho | adv
  deriving DecidableEq, Repr

/-- Explicit equivalence `GSlotOutRole ≃ Fin 3`. -/
@[expose] def gSlotOutRoleEquivFin3 : GSlotOutRole ≃ Fin 3 where
  toFun | .mux => 0 | .rho => 1 | .adv => 2
  invFun | ⟨0, _⟩ => .mux | ⟨1, _⟩ => .rho | ⟨2, _⟩ => .adv
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : FinEnum GSlotOutRole :=
  { card := 3, equiv := gSlotOutRoleEquivFin3, decEq := inferInstance }

/-- Outer node signature family of `gSlotCtx`. -/
abbrev gSlotOutSig (PIn POut AIn AOut NIn NOut SubPIn SubPOut SubAIn SubAOut GIn GOut : Type) :
    GSlotOutRole → PortSig
  | .mux => gMuxSig GIn GOut
  | .rho => gPushHybridSig PIn POut NIn NOut SubPIn SubPOut GIn GOut
  | .adv => gPushHybridAdvSig AIn AOut NIn NOut SubAIn SubAOut GIn GOut

/-- Outer-burst step budget `(m + 1) * (2 * tA + 5)` for `gSlotCtx ρ A Z`. -/
@[expose] def gSlotOuterFuel (m tA : ℕ) : ℕ := (m + 1) * (2 * tA + 5)

/-- Full reactive burst step budget for `plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)`. -/
@[expose] def gSlotBurstFuel (tA tρ tS tP : ℕ) : ℕ :=
  (1 + gReactiveBurstFuel (tS + tρ) tP) * (tA + 1) + 1

/-- Standalone concrete game for `gExecSystem G P A` driven by `(Z, aux)`; definitionally equal to
`subSystemGame (gSharedSub G P A)`. -/
@[expose] noncomputable def gExecGame {PIn POut AIn AOut NIn NOut GIn GOut : Type}
    (G : PushComponent (gPushSetupSig GIn GOut))
    (P : PushComponent (gPushProtoSig PIn POut NIn NOut GIn GOut))
    (A : PushComponent (gPushAdvSig AIn AOut NIn NOut GIn GOut))
    (envAux : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut) × List Bool)
    (fuel : ℕ) : Game :=
  subSystemGame (gSharedSub G P A) envAux fuel

section SlotContext

variable {PIn POut AIn AOut NIn NOut SubPIn SubPOut SubAIn SubAOut GIn GOut : Type}
  (ρ : PushComponent (gPushHybridSig PIn POut NIn NOut SubPIn SubPOut GIn GOut))
  (A : PushComponent (gPushHybridAdvSig AIn AOut NIn NOut SubAIn SubAOut GIn GOut))
  (Z : EnvComponent (gPushEnvSig PIn POut AIn AOut GIn GOut))

/-- Single-slot `AmbientContext` wrapping `gSharedSub G P S` with `ρ`, `A`, `Z`, and the fixed
zero-budget `gCallerMuxComp` sharing `G`'s `.env` port. -/
@[expose] def gSlotCtx :
    AmbientContext (gPushEnvSig PIn POut AIn AOut GIn GOut)
      (gSlotOutSig PIn POut AIn AOut NIn NOut SubPIn SubPOut SubAIn SubAOut GIn GOut)
      (gPushEnvSig SubPIn SubPOut SubAIn SubAOut GIn GOut).dual where
  env := Z
  outComp | .mux => gCallerMuxComp GIn GOut | .rho => ρ | .adv => A
  fromEnv
    | .partyQuery => .toOuter .rho .partyQuery | .advQuery => .toOuter .adv .advQuery
    | .globalQuery => .toOuter .mux (.query .env)
  fromOuter
    | .mux, .toGlobal => .toSub .globalQuery | .mux, .reply .env => .toEnv .globalReply
    | .mux, .reply .proto => .toOuter .rho .globalReply
    | .mux, .reply .adv => .toOuter .adv .globalReply
    | .rho, .partyReply => .toEnv .partyReply | .rho, .netReply => .toOuter .adv .outerNetReply
    | .rho, .subQuery => .toSub .partyQuery | .rho, .globalQuery => .toOuter .mux (.query .proto)
    | .adv, .advReply => .toEnv .advReply | .adv, .outerNetQuery => .toOuter .rho .netQuery
    | .adv, .subNetQuery => .toSub .advQuery | .adv, .globalQuery => .toOuter .mux (.query .adv)
  fromSub
    | .partyReply => .toNode .rho .subReply | .advReply => .toNode .adv .subNetReply
    | .globalReply => .toNode .mux .reply

/-- Sampling-call budget of `(gSlotCtx ρ A Z).absorbEnv k_out` for `t`-bounded `ρ`, `A`, and `Z`. -/
theorem isBounded_gSlotCtx_absorbEnv (k_out : ℕ) {t : ℕ}
    (hρ : ρ.IsBounded t) (hA : A.IsBounded t) (hZ : Z.IsBounded t) :
    ((gSlotCtx ρ A Z).absorbEnv k_out).IsBounded (max (4 * t) (k_out * t)) := by
  have h := isBounded_absorbEnv (gSlotCtx ρ A Z) k_out hZ fun o => match o with
    | .mux => ⟨(isBounded_gCallerMuxComp GIn GOut).1.mono (Nat.zero_le t),
        fun inp s => ((isBounded_gCallerMuxComp GIn GOut).2 inp s).mono (Nat.zero_le t)⟩
    | .rho => hρ
    | .adv => hA
  change ((gSlotCtx ρ A Z).absorbEnv k_out).IsBounded (max (t + 3 * t) (k_out * t)) at h
  rwa [show t + 3 * t = 4 * t by omega] at h

/-! #### Outer-burst exit proof for `gSlotCtx` -/

private structure SlotOuterInv (InvE : ℕ → Z.State → Prop) (InvA : ℕ → A.State → Prop)
    (m tA : ℕ) (ast : AbsorbState (gSlotCtx ρ A Z)) : Prop where
  env_ok : ∃ kE ≤ m, InvE kE ast.env
  adv_ok : ∃ kA ≤ tA, InvA kA (ast.outNode .adv)
  mux_live : GSlotOutRole.mux ∉ ast.outHalted

private def SlotOuterPost (InvE : ℕ → Z.State → Prop) (InvA : ℕ → A.State → Prop) (m tA : ℕ)
    (r : Option (EnvOutcome (gPushEnvSig SubPIn SubPOut SubAIn SubAOut GIn GOut)) ×
      AbsorbState (gSlotCtx ρ A Z)) : Prop :=
  r.1.isSome ∧ ∀ p msg, r.1 = some (.emit p msg) → SlotOuterInv ρ A Z InvE InvA m tA r.2

private def SlotEnvCont (InvE : ℕ → Z.State → Prop) (InvA : ℕ → A.State → Prop)
    (m tA kE B : ℕ) : Prop :=
  ∀ ⦃d⦄ ⦃ast : AbsorbState (gSlotCtx ρ A Z)⦄ ⦃f r⦄,
    r ∈ ((gSlotCtx ρ A Z).runOuterBurst f (.env d) ast).eval.support →
    InvE kE ast.env → (∃ kA ≤ tA, InvA kA (ast.outNode .adv)) →
    GSlotOutRole.mux ∉ ast.outHalted → B ≤ f → SlotOuterPost ρ A Z InvE InvA m tA r

private abbrev HybridAdvStep (InvA : ℕ → A.State → Prop) (tA : ℕ) : Prop :=
  ∀ {k s inp out s'}, InvA k s → (out, s') ∈ (A.handle inp s).eval.support →
    if (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isReplyIn inp.1 then
      match out with
      | .emit q _ =>
        if (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isCallOut q then
          1 ≤ k ∧ InvA (k - 1) s' else InvA tA s'
      | _ => InvA tA s'
    else InvA tA s'

private theorem slot_outer_mux_query {InvE : ℕ → Z.State → Prop} {InvA : ℕ → A.State → Prop}
    {m tA f r} {ast : AbsorbState (gSlotCtx ρ A Z)} {c : GCaller} {q : GIn}
    (hr : r ∈ ((gSlotCtx ρ A Z).runOuterBurst f (.node .mux ⟨.query c, q⟩) ast).eval.support)
    (hInv : SlotOuterInv ρ A Z InvE InvA m tA ast) (hf : 1 ≤ f) :
    SlotOuterPost ρ A Z InvE InvA m tA r := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [AmbientContext.runOuterBurst, hInv.mux_live, ↓reduceIte, gSlotCtx, gCallerMuxComp,
    PushComponent.ofPure, pure_bind, ProbComp.eval_pure] at hr
  exact (PMF.mem_support_pure_iff _ _).mp hr ▸
    ⟨rfl, fun _ _ _ => ⟨hInv.env_ok, hInv.adv_ok, hInv.mux_live⟩⟩

private theorem slot_outer_rho {InvE : ℕ → Z.State → Prop} {InvA : ℕ → A.State → Prop}
    {m tA kE kA B f r} {ast : AbsorbState (gSlotCtx ρ A Z)}
    {inp : PortInput (gPushHybridSig PIn POut NIn NOut SubPIn SubPOut GIn GOut)}
    (hr : r ∈ ((gSlotCtx ρ A Z).runOuterBurst f (.node .rho inp) ast).eval.support)
    (hkE : kE ≤ m) (hE : InvE kE ast.env) (hkA : kA ≤ tA) (hA : InvA kA (ast.outNode .adv))
    (hmux : GSlotOutRole.mux ∉ ast.outHalted) (hf : 2 * kA + 3 + B ≤ f)
    (hEnv : SlotEnvCont ρ A Z InvE InvA m tA kE B)
    (hAdv : ∀ {msg : NOut} {ast' : AbsorbState (gSlotCtx ρ A Z)} {f' r'},
      r' ∈ ((gSlotCtx ρ A Z).runOuterBurst f'
          (.node .adv ⟨.outerNetReply, msg⟩) ast').eval.support →
      InvE kE ast'.env → InvA kA (ast'.outNode .adv) → GSlotOutRole.mux ∉ ast'.outHalted →
      2 * kA + 2 + B ≤ f' → SlotOuterPost ρ A Z InvE InvA m tA r') :
    SlotOuterPost ρ A Z InvE InvA m tA r := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  dsimp only [AmbientContext.runOuterBurst] at hr
  by_cases hh : GSlotOutRole.rho ∈ ast.outHalted
  · exact hEnv (by simpa only [hh, ↓reduceIte] using hr) hE ⟨kA, hkA, hA⟩ hmux (by omega)
  · simp only [hh, ↓reduceIte] at hr
    supp_cases hr with ⟨⟨out, _⟩, _, hcont⟩
    rcases out with ⟨_ | _ | _ | _, _⟩ | _ | _ <;> dsimp only [gSlotCtx] at hcont
    · exact hEnv hcont hE ⟨kA, hkA, hA⟩ hmux (by omega)
    · exact hAdv hcont hE hA hmux (by omega)
    · exact (PMF.mem_support_pure_iff _ _).mp hcont ▸
        ⟨rfl, fun _ _ _ => ⟨⟨kE, hkE, hE⟩, ⟨kA, hkA, hA⟩, hmux⟩⟩
    · exact slot_outer_mux_query ρ A Z hcont ⟨⟨kE, hkE, hE⟩, ⟨kA, hkA, hA⟩, hmux⟩ (by omega)
    · exact hEnv hcont hE ⟨kA, hkA, hA⟩ hmux (by omega)
    · exact hEnv hcont hE ⟨kA, hkA, hA⟩ (by simp [hmux]) (by omega)

private theorem slot_outer_adv {InvE : ℕ → Z.State → Prop} {InvA : ℕ → A.State → Prop}
    {m tA kE B : ℕ} (hStepA : HybridAdvStep A InvA tA) (hkE : kE ≤ m)
    (hEnv : SlotEnvCont ρ A Z InvE InvA m tA kE B) :
    ∀ b {inp : PortInput (gPushHybridAdvSig AIn AOut NIn NOut SubAIn SubAOut GIn GOut)}
      {ast : AbsorbState (gSlotCtx ρ A Z)} {f r},
      r ∈ ((gSlotCtx ρ A Z).runOuterBurst f (.node .adv inp) ast).eval.support →
      InvE kE ast.env → (∃ k₀ ≤ tA, InvA k₀ (ast.outNode .adv)) →
      (if (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isReplyIn inp.1 then
        b ≤ tA ∧ InvA b (ast.outNode .adv) else b = tA + 1) →
      GSlotOutRole.mux ∉ ast.outHalted → 2 * b + 2 + B ≤ f →
      SlotOuterPost ρ A Z InvE InvA m tA r := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro inp ast f r hr hE hA₀ hMode hmux hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    dsimp only [AmbientContext.runOuterBurst] at hr
    by_cases hh : GSlotOutRole.adv ∈ ast.outHalted
    · exact hEnv (by simpa only [hh, ↓reduceIte] using hr) hE hA₀ hmux (by omega)
    · simp only [hh, ↓reduceIte] at hr
      supp_cases hr with ⟨⟨out, s'⟩, hhand, hcont⟩
      have hCall : ∀ q msg, out = .emit q msg →
          (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isCallOut q =
            true → 1 ≤ b ∧ b - 1 ≤ tA ∧ InvA (b - 1) s' := fun q msg ho hq => by
        subst ho
        cases hrep : (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isReplyIn
            inp.1
        · simp only [hrep, Bool.false_eq_true, ↓reduceIte] at hMode
          obtain ⟨_, _, hk₀⟩ := hA₀
          have hs := hStepA hk₀ hhand
          simp only [hrep, Bool.false_eq_true, ↓reduceIte] at hs
          exact ⟨by omega, by omega, by simpa only [hMode, Nat.add_sub_cancel] using hs⟩
        · simp only [hrep, ↓reduceIte] at hMode
          have hs := hStepA hMode.2 hhand
          simp only [hrep, hq, ↓reduceIte] at hs
          exact ⟨hs.1, by omega, hs.2⟩
      have hRet : (∀ q msg, out = .emit q msg → q = .advReply) → InvA tA s' := fun hnr => by
        obtain ⟨_, _, hk₀⟩ := hA₀
        have hs := hStepA hk₀ hhand
        cases hrep : (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut).isReplyIn
            inp.1 <;> simp only [hrep, Bool.false_eq_true, ↓reduceIte] at hs
        · exact hs
        · rcases out with ⟨q, msg⟩ | _ | _
          · simpa only [hnr q msg rfl, gPushHybridAdvCascadeSpec, Bool.false_eq_true,
              ↓reduceIte] using hs
          all_goals exact hs
      rcases out with ⟨_ | _ | _ | _, msg⟩ | _ | _ <;> dsimp only [gSlotCtx] at hcont
      · exact hEnv hcont hE ⟨tA, le_rfl, hRet fun _ _ h => (PushOutcome.emit.inj h).1.symm⟩
          hmux (by omega)
      · obtain ⟨h1, hle, hs'⟩ := hCall .outerNetQuery msg rfl rfl
        exact slot_outer_rho ρ A Z hcont hkE hE hle hs' hmux (by omega) hEnv
          (fun hc h1' h2' h3' h4' => ih (b - 1) (by omega) hc h1' ⟨b - 1, hle, h2'⟩
            ⟨hle, h2'⟩ h3' h4')
      · obtain ⟨_, hle, hs'⟩ := hCall .subNetQuery msg rfl rfl
        exact (PMF.mem_support_pure_iff _ _).mp hcont ▸
          ⟨rfl, fun _ _ _ => ⟨⟨kE, hkE, hE⟩, ⟨b - 1, hle, hs'⟩, hmux⟩⟩
      · obtain ⟨_, hle, hs'⟩ := hCall .globalQuery msg rfl rfl
        exact slot_outer_mux_query ρ A Z hcont ⟨⟨kE, hkE, hE⟩, ⟨b - 1, hle, hs'⟩, hmux⟩ (by omega)
      · exact hEnv hcont hE ⟨tA, le_rfl, hRet fun _ _ h => nomatch h⟩ hmux (by omega)
      · exact hEnv hcont hE ⟨tA, le_rfl, hRet fun _ _ h => nomatch h⟩ (by simp [hmux]) (by omega)

private theorem slot_outer_env {InvE : ℕ → Z.State → Prop} {InvA : ℕ → A.State → Prop}
    {m tA : ℕ}
    (hStepE : ∀ {k s d p msg s'}, InvE k s →
      (EnvOutcome.emit p msg, s') ∈ (Z.handle d s).eval.support → 1 ≤ k ∧ InvE (k - 1) s')
    (hStepA : HybridAdvStep A InvA tA) :
    ∀ kE, kE ≤ m → SlotEnvCont ρ A Z InvE InvA m tA kE (kE * (2 * tA + 5) + 1) := by
  intro kE
  induction kE using Nat.strongRecOn with
  | ind kE ih =>
    intro hkE d ast f r hr hE ⟨kA, hkA, hA⟩ hmux hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    supp_cases hr [AmbientContext.runOuterBurst] with ⟨⟨out, _⟩, hhand, hcont⟩
    rcases out with ⟨p, _⟩ | _
    · obtain ⟨h1, hs⟩ := hStepE hE hhand
      have hEnv' := ih (kE - 1) (by omega) (by omega)
      have hArith : 2 * tA + 4 + ((kE - 1) * (2 * tA + 5) + 1) ≤ f' := by
        obtain ⟨k', rfl⟩ : ∃ k', kE = k' + 1 := ⟨kE - 1, by omega⟩
        simp only [Nat.succ_mul, Nat.add_sub_cancel] at hf ⊢
        omega
      have hAdv := slot_outer_adv ρ A Z hStepA (show kE - 1 ≤ m by omega) hEnv'
      cases p <;> dsimp only [gSlotCtx] at hcont
      · exact slot_outer_rho ρ A Z hcont (by omega) hs hkA hA hmux (by omega) hEnv'
          (fun hc h1' h2' h3' h4' => hAdv kA hc h1' ⟨kA, hkA, h2'⟩ ⟨hkA, h2'⟩ h3' h4')
      · exact hAdv (tA + 1) hcont hs ⟨kA, hkA, hA⟩ rfl hmux (by omega)
      · exact slot_outer_mux_query ρ A Z hcont ⟨⟨kE - 1, by omega, hs⟩, ⟨kA, hkA, hA⟩, hmux⟩
          (by omega)
    · exact (PMF.mem_support_pure_iff _ _).mp hcont ▸ ⟨rfl, fun _ _ h => nomatch h⟩

/-- **Outer burst-exit certificate for `gSlotCtx`** (no cascade bound needed on `ρ`). -/
theorem outerExitsWithin_gSlotCtx {m tA : ℕ} (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut)
      tA) :
    ∃ InvOut : AbsorbState (gSlotCtx ρ A Z) → Prop,
      (gSlotCtx ρ A Z).OuterExitsWithin InvOut (gSlotOuterFuel m tA) := by
  obtain ⟨InvE, hInitE, hStepE⟩ := hZ
  obtain ⟨InvA, hInitA, hStepA⟩ := hA
  have hSA : HybridAdvStep A InvA tA := fun {_ _ _ out _} h1 h2 => by
    cases out <;> exact hStepA h1 h2
  refine ⟨SlotOuterInv ρ A Z InvE InvA m tA, fun ast hast => ?_,
    fun d ast ⟨⟨kE, hkE, hE⟩, ⟨kA, hkA, hA'⟩, hmux⟩ r hr => ?_⟩
  · supp_cases hast [AmbientContext.initAbsorbState] with ⟨e₀, he₀, vec, hvec, rfl⟩
    have hv := (ProbComp.mem_support_pi_iff _ vec).mp hvec (FinEnum.equiv GSlotOutRole.adv)
    exact ⟨⟨m, le_rfl, hInitE e₀ he₀⟩, ⟨tA, le_rfl, hInitA _ hv⟩, Finset.notMem_empty _⟩
  · have hEnv := slot_outer_env ρ A Z (fun h1 h2 => hStepE h1 h2) hSA kE hkE
    have hAdv := slot_outer_adv ρ A Z hSA hkE hEnv
    have hCap : 2 * tA + 4 + (kE * (2 * tA + 5) + 1) ≤ gSlotOuterFuel m tA := by
      have hm := Nat.mul_le_mul_right (2 * tA + 5) hkE
      rw [gSlotOuterFuel, Nat.succ_mul m]
      omega
    have hp : SlotOuterPost ρ A Z InvE InvA m tA r := by
      rcases d with _ | ⟨_ | _ | _, _⟩ | _
      · exact hEnv hr hE ⟨kA, hkA, hA'⟩ hmux (by omega)
      · exact slot_outer_rho ρ A Z hr hkE hE hkA hA' hmux (by omega) hEnv
          (fun hc h1 h2 h3 h4 => hAdv kA hc h1 ⟨kA, hkA, h2⟩ ⟨hkA, h2⟩ h3 h4)
      · exact hAdv kA hr hE ⟨kA, hkA, hA'⟩ ⟨hkA, hA'⟩ hmux (by omega)
      · obtain ⟨f', hf'⟩ : ∃ f', gSlotOuterFuel m tA = f' + 1 := ⟨gSlotOuterFuel m tA - 1, by omega⟩
        rw [hf'] at hr
        dsimp only [AmbientContext.deliveryToken, gSlotCtx, ActiveToken.ofDest,
          AmbientContext.runOuterBurst] at hr
        simp only [hmux, ↓reduceIte, gCallerMuxComp, PushComponent.ofPure, pure_bind] at hr
        cases hst : (ast.outNode .mux : Option GCaller) <;> simp only [hst] at hr
        · exact hEnv hr hE ⟨kA, hkA, hA'⟩ hmux (by omega)
        · rename_i c
          cases c
          · exact hEnv hr hE ⟨kA, hkA, hA'⟩ hmux (by omega)
          · exact slot_outer_rho ρ A Z hr hkE hE hkA hA' hmux (by omega) hEnv
              (fun hc h1 h2 h3 h4 => hAdv kA hc h1 ⟨kA, hkA, h2⟩ ⟨hkA, h2⟩ h3 h4)
          · exact hAdv kA hr hE ⟨kA, hkA, hA'⟩ ⟨hkA, hA'⟩ hmux (by omega)
      · exact hEnv hr hE ⟨kA, hkA, hA'⟩ hmux (by omega)
    rcases r with ⟨_ | (_ | _), _⟩
    · exact nomatch hp.1
    · exact hp.2 _ _ rfl
    · trivial

/-! #### Full-system termination, non-interposition, and composition transfers -/

variable {SubNIn SubNOut SubNIn₁ SubNOut₁ SubNIn₂ SubNOut₂ : Type}
  (G : PushComponent (gPushSetupSig GIn GOut))
  (P : PushComponent (gPushProtoSig SubPIn SubPOut SubNIn SubNOut GIn GOut))
  (S : PushComponent (gPushAdvSig SubAIn SubAOut SubNIn SubNOut GIn GOut))

/-- **Zero timeout mass for a reactive single-slot composed system**. -/
theorem eval_run_none_eq_zero_gSlot {m tA tρ tS tP fuel : ℕ}
    (hZ : Z.EmitBounded m)
    (hA : A.CascadeBounded (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut) tA)
    (hρ : ρ.CascadeBounded (gPushHybridCascadeSpec PIn POut NIn NOut SubPIn SubPOut GIn GOut) tρ)
    (hS : S.CascadeBounded (gPushAdvCascadeSpec SubAIn SubAOut SubNIn SubNOut GIn GOut) tS)
    (hP : P.CascadeBounded (gPushProtoCascadeSpec SubPIn SubPOut SubNIn SubNOut GIn GOut) tP)
    (hfuel : reactiveGlobalFuel m (gSlotBurstFuel tA tρ tS tP) ≤ fuel) (aux : List Bool) :
    (run (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)) aux fuel).eval none = 0 := by
  let sys := plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)
  let specs : (i : GSlotOutRole ⊕ GPushRole) →
      CascadeSpec (Sum.elim
        (gSlotOutSig PIn POut AIn AOut NIn NOut SubPIn SubPOut SubAIn SubAOut GIn GOut)
        (gPushNodeSig SubPIn SubPOut SubAIn SubAOut SubNIn SubNOut GIn GOut) i)
    | .inl .mux => gMuxCascadeSpec GIn GOut
    | .inl .rho => gPushHybridCascadeSpec PIn POut NIn NOut SubPIn SubPOut GIn GOut
    | .inl .adv => gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut
    | .inr .setup => leafCascadeSpec _
    | .inr .proto => gPushProtoCascadeSpec SubPIn SubPOut SubNIn SubNOut GIn GOut
    | .inr .adv => gPushAdvCascadeSpec SubAIn SubAOut SubNIn SubNOut GIn GOut
  let rank : GSlotOutRole ⊕ GPushRole → ℕ
    | .inr .setup => 0 | .inl .mux | .inr .proto => 1
    | .inl .rho | .inr .adv => 2 | .inl .adv => 3
  let budget : GSlotOutRole ⊕ GPushRole → ℕ
    | .inr .setup | .inl .mux => 0 | .inr .proto => tP
    | .inl .rho => tρ | .inr .adv => tS | .inl .adv => tA
  have hW : SubReactiveWiring sys.wiring.toSubWiring specs rank := by
    rintro ((_ | _ | _) | (_ | _ | _)) (_ | (_ | _ | _)) <;>
      simp [sys, plugSystem, gSlotCtx, gSharedSub, gPushWiring, Wiring.toSubWiring,
        plugCtxDest, plugSubDest, specs, rank, leafCascadeSpec, gMuxCascadeSpec,
        gPushProtoCascadeSpec, gPushAdvCascadeSpec, gPushHybridCascadeSpec,
        gPushHybridAdvCascadeSpec]
  have hSum3 : ∀ {α : Type} [Fintype α] (e : α ≃ Fin 3) (f : α → ℕ),
      ∑ i, f i = f (e.symm 0) + f (e.symm 1) + f (e.symm 2) := fun e f => by
    rw [Fintype.sum_equiv e f (fun k => f (e.symm k))
      (fun i => by simp only [Equiv.symm_apply_apply]), Fin.sum_univ_three]
  have hBurst : reactiveBurstFuel rank budget 3 = gSlotBurstFuel tA tρ tS tP := by
    simp only [reactiveBurstFuel, rankBudget, Fintype.sum_sum_type,
      hSum3 gSlotOutRoleEquivFin3, hSum3 gPushRoleEquivFin3,
      gSlotOutRoleEquivFin3, gPushRoleEquivFin3, Equiv.coe_fn_symm_mk,
      rank, budget, gSlotBurstFuel, gReactiveBurstFuel]
    norm_num
    ring
  refine eval_run_none_eq_zero_of_reactive sys specs rank budget m 3 fuel hZ
    (by rintro ((_ | _ | _) | (_ | _ | _)) <;> decide) (fun i => ?_) hW (hBurst ▸ hfuel) aux
  rcases i with (_ | _ | _) | (_ | _ | _)
  exacts [cascadeBounded_gCallerMuxComp GIn GOut, hρ, hA, PushComponent.cascadeBounded_leaf G,
    hP, hS]

/-- Only `Z` can deliver `.query .env` to `gCallerMuxComp` in `gSlotCtx`. -/
theorem support_gSlot_mux_envQuery_from_env (aux : List Bool) (fuel : ℕ) (gq : GIn)
    {ts : SchedulerState _ _} {st : SystemState (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S))}
    (hmem : (ts, st) ∈
      (runFull (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)) aux fuel).eval.support)
    (htok : ts.token = .node (.inl .mux) ⟨.query .env, gq⟩) :
    ts.wireLog.getLast? = some (.fromEnv .globalQuery gq) := by
  obtain ⟨e, hlast, hetok, _⟩ :=
    support_runFull_wiredTo_of_token _ aux fuel hmem (by simp [htok]) (by simp [htok])
  rw [htok] at hetok
  rcases e with ⟨p, _⟩ | ⟨src, p, _⟩
  · cases p <;> cases hetok
    exact hlast
  · rcases src with (_ | _ | _) | (_ | _ | _)
    · rcases p with _ | (_ | _ | _) <;> cases hetok
    all_goals cases p <;> cases hetok

/-- **Non-interposition of `Z → G` through `gCallerMuxComp`**: whenever `G` synchronously replies on
`.env` to `gq`, three scheduler steps from `(.inl .mux, ⟨.query .env, gq⟩)` deliver
`⟨.globalReply, r⟩` directly to `Z`, leaving `ρ`, `A`, `P`, and `S` unactivated and their states
and `halted` unchanged. -/
theorem runFrom_gSlot_env_globalQuery
    {ts : SchedulerState _ _} {st : SystemState (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S))}
    {gq : GIn} {resp : ProbComp (GOut × G.State)}
    (ho : ts.output = none)
    (htok : ts.token = .node (Sum.inl GSlotOutRole.mux) ⟨GMuxIn.query .env, gq⟩)
    (hmux : Sum.inl GSlotOutRole.mux ∉ ts.halted) (hG : Sum.inr GPushRole.setup ∉ ts.halted)
    (hrep : G.handle ⟨.env, gq⟩ (st.node (.inr .setup)) =
      (fun y => (.emit .env y.1, y.2)) <$> resp) :
    ∀ x ∈ (runFrom (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)) 3 ts st).eval.support,
      ∃ y ∈ resp.eval.support,
        x.1.token = .env (.deliver ⟨.globalReply, y.1⟩) ∧ x.1.halted = ts.halted ∧
        x.1.trace = ts.trace ++ [some (.inl .mux), some (.inr .setup), some (.inl .mux)] ∧
        x.2.node (.inl .rho) = st.node (.inl .rho) ∧ x.2.node (.inl .adv) = st.node (.inl .adv) ∧
        x.2.node (.inr .proto) = st.node (.inr .proto) ∧
        x.2.node (.inr .adv) = st.node (.inr .adv) := by
  let sys := plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)
  intro x hx
  rw [runFrom_succ_node_of_pure sys 2 (i := .inl .mux) ho htok hmux
    (out := .emit GMuxOut.toGlobal gq) (s' := some .env) rfl] at hx
  let ts₁ := SchedulerState.stepNode sys.wiring (.inl .mux) ts (.emit GMuxOut.toGlobal gq)
  let st₁ := st.updateNode (.inl .mux) (some GCaller.env)
  change x ∈ (runFrom sys (1 + 1) ts₁ st₁).eval.support at hx
  rw [runFrom_succ_node sys 1 (ts := ts₁) (i := .inr .setup) (input := ⟨.env, gq⟩) ho rfl hG] at hx
  have hGnode : st₁.node (.inr .setup) = st.node (.inr .setup) :=
    SystemState.updateNode_node_ne _ (by decide) _
  let k : PushOutcome (gPushSetupSig GIn GOut) × G.State → ProbComp (SysCfg sys) := fun p =>
    runFrom sys 1 (SchedulerState.stepNode sys.wiring (.inr .setup) ts₁ p.1)
      (st₁.updateNode (.inr .setup) p.2)
  have hbind : G.handle ⟨.env, gq⟩ (st₁.node (.inr .setup)) >>= k =
      resp >>= fun y => k (.emit .env y.1, y.2) := by
    rw [hGnode, hrep, bind_map_left]
  have hx' : x ∈ (resp.eval.bind fun y => (k (.emit .env y.1, y.2)).eval).support := by
    rw [← ProbComp.eval_bind, ← hbind]
    exact hx
  obtain ⟨⟨r, sG'⟩, hr, htail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx'
  let ts₂ := SchedulerState.stepNode sys.wiring (.inr .setup) ts₁ (.emit .env r)
  let st₂ := st₁.updateNode (.inr .setup) sG'
  change x ∈ (runFrom sys (0 + 1) ts₂ st₂).eval.support at htail
  rw [runFrom_succ_node_of_pure sys 0 (ts := ts₂) (i := .inl .mux) (input := ⟨.reply, r⟩)
    ho rfl hmux (out := .emit (GMuxOut.reply .env) r) (s' := none) rfl, runFrom_zero,
    ProbComp.eval_pure] at htail
  rcases (PMF.mem_support_pure_iff _ _).mp htail with rfl
  exact ⟨(r, sG'), hr, rfl, rfl, by simp [ts₂, ts₁, SchedulerState.stepNode, List.append_assoc],
    rfl, rfl, rfl, rfl⟩

/-- **Same-fuel context absorption for `gSlotCtx`** (no `F * k_out` factor at zero timeout). -/
theorem eval_run_gSlot_eq_absorbEnv {InvOut : AbsorbState (gSlotCtx ρ A Z) → Prop} {k_out F : ℕ}
    (hOuter : (gSlotCtx ρ A Z).OuterExitsWithin InvOut k_out) (aux : List Bool)
    (hnone : (run (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)) aux F).eval none = 0) :
    (run (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P S)) aux F).eval =
      (run (gExecSystem G P S ((gSlotCtx ρ A Z).absorbEnv k_out)) aux F).eval :=
  PMF.eq_of_le fun
    | none => by simp [hnone]
    | some b => (eval_run_absorbEnv_le (gSlotCtx ρ A Z) (gSharedSub G P S) hOuter aux).2 F b

/-- **Self-contained reactive single-slot global-setup composition**: in the statistical,
call-bounded, single-token push runtime (not the PPT ITM GUC theorem of [CanettiDPW2007]),
discharges `OuterExitsWithin`, zero timeout on both composed runs, and `EnvComponent.IsBounded`
transfer automatically, bounding composed advantage at any `f₁ ≥ F₁`, `f₂ ≥ F₂` by
`ε (max F₁ F₂) (gSlotOuterFuel m tA * t)` with zero timeout tail and no `F * k_out` inflation. -/
theorem advantage_gSlot_le_of_reactive
    {P₁ : PushComponent (gPushProtoSig SubPIn SubPOut SubNIn₁ SubNOut₁ GIn GOut)}
    {A₁ : PushComponent (gPushAdvSig SubAIn SubAOut SubNIn₁ SubNOut₁ GIn GOut)}
    {P₂ : PushComponent (gPushProtoSig SubPIn SubPOut SubNIn₂ SubNOut₂ GIn GOut)}
    {A₂ : PushComponent (gPushAdvSig SubAIn SubAOut SubNIn₂ SubNOut₂ GIn GOut)}
    {m tA tρ tA₁ tP₁ tA₂ tP₂ t f₁ f₂ : ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hZemit : Z.EmitBounded m)
    (hAcasc : A.CascadeBounded
      (gPushHybridAdvCascadeSpec AIn AOut NIn NOut SubAIn SubAOut GIn GOut) tA)
    (hρcasc : ρ.CascadeBounded
      (gPushHybridCascadeSpec PIn POut NIn NOut SubPIn SubPOut GIn GOut) tρ)
    (hA₁ : A₁.CascadeBounded (gPushAdvCascadeSpec SubAIn SubAOut SubNIn₁ SubNOut₁ GIn GOut) tA₁)
    (hP₁ : P₁.CascadeBounded (gPushProtoCascadeSpec SubPIn SubPOut SubNIn₁ SubNOut₁ GIn GOut) tP₁)
    (hA₂ : A₂.CascadeBounded (gPushAdvCascadeSpec SubAIn SubAOut SubNIn₂ SubNOut₂ GIn GOut) tA₂)
    (hP₂ : P₂.CascadeBounded (gPushProtoCascadeSpec SubPIn SubPOut SubNIn₂ SubNOut₂ GIn GOut) tP₂)
    (hρb : ρ.IsBounded t) (hAb : A.IsBounded t) (hZb : Z.IsBounded t)
    (hSub : Game.IndistinguishableWithin (gExecGame G P₁ A₁) (gExecGame G P₂ A₂)
      (fun _ t' ea => ea.1.IsBounded t') ε)
    (hf₁ : reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₁ tP₁) ≤ f₁)
    (hf₂ : reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₂ tP₂) ≤ f₂) (aux : List Bool) :
    Game.advantage
        (typedPushGame (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P₁ A₁)) aux f₁)
        (typedPushGame (plugSystem (gSlotCtx ρ A Z) (gSharedSub G P₂ A₂)) aux f₂) ≤
      ε (max (reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₁ tP₁))
          (reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₂ tP₂)))
        (gSlotOuterFuel m tA * t) := by
  let F₁ := reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₁ tP₁)
  let F₂ := reactiveGlobalFuel m (gSlotBurstFuel tA tρ tA₂ tP₂)
  let F := max F₁ F₂
  obtain ⟨_, hOuter⟩ := outerExitsWithin_gSlotCtx ρ A Z hZemit hAcasc
  have hn₁ := eval_run_none_eq_zero_gSlot ρ A Z G P₁ A₁ hZemit hAcasc hρcasc hA₁ hP₁ le_rfl aux
  have hn₂ := eval_run_none_eq_zero_gSlot ρ A Z G P₂ A₂ hZemit hAcasc hρcasc hA₂ hP₂ le_rfl aux
  have hEq₁ := (eval_run_eq_of_none_eq_zero _ aux hn₁ hf₁).trans
    (eval_run_eq_of_none_eq_zero _ aux hn₁ (le_max_left F₁ F₂)).symm
  have hEq₂ := (eval_run_eq_of_none_eq_zero _ aux hn₂ hf₂).trans
    (eval_run_eq_of_none_eq_zero _ aux hn₂ (le_max_right F₁ F₂)).symm
  have hnF₁ := (congrArg (· none)
    (eval_run_eq_of_none_eq_zero _ aux hn₁ (le_max_left F₁ F₂))).trans hn₁
  have hnF₂ := (congrArg (· none)
    (eval_run_eq_of_none_eq_zero _ aux hn₂ (le_max_right F₁ F₂))).trans hn₂
  have hMax : max (4 * t) (gSlotOuterFuel m tA * t) = gSlotOuterFuel m tA * t :=
    max_eq_right (Nat.mul_le_mul_right t (by
      simp only [gSlotOuterFuel, Nat.succ_mul]
      omega))
  simp only [typedPushGame, eval_exec, hEq₁, hEq₂,
    eval_run_gSlot_eq_absorbEnv ρ A Z G P₁ A₁ hOuter aux hnF₁,
    eval_run_gSlot_eq_absorbEnv ρ A Z G P₂ A₂ hOuter aux hnF₂]
  rw [← eval_exec, ← eval_exec]
  exact hSub F _ ((gSlotCtx ρ A Z).absorbEnv (gSlotOuterFuel m tA), aux)
    (hMax ▸ isBounded_gSlotCtx_absorbEnv ρ A Z (gSlotOuterFuel m tA) hρb hAb hZb)

end SlotContext

end Cslib.Crypto.Protocols.UC.TypedPush
