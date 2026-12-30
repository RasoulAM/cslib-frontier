/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.JointState.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Option.Compare
import CslibFrontier.Tactic.SuppCases

/-!
# Push-Semantics Joint-State Equivalence, Composition, and Pull-to-Push Bridge

Building on `CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState/Defs.lean`, this module proves
exact lazy-vs-eager equivalence, exact zero-loss multiplexing/demultiplexing equivalences (at
sufficient factor-`3` fuel), single-session `(1, 1)` congruence, `BurstSim` lifting, factor-`1`
joint-state composition (via `plugSystem` and `advantage_plugSystem_le_of_absorbEnv`), and
pull-to-push `F̂` compatibility with `CslibFrontier/Crypto/Protocols/UC/JointState.lean` via
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean` (`ucTypedPushSystem`), together with
inline `private example` witnesses for positive non-vacuity, per-session halt isolation,
cross-session tag-collision separation, and fuel-threshold separation.

## Model boundary and differences from [CanettiRabin2003]

All theorems are independent library-original results in `UC.TypedPush`'s statistical,
unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime, motivated by
[CanettiRabin2003] (§3, Theorem 1) and [Canetti2020] (§3.1.2). This module does **not** prove
Canetti–Rabin's PPT ITM JUC theorem: it makes no Turing-machine, Word-RAM, or PPT running-time
claims, models no cumulative import tokens or adaptive corruptions, and sends no automatic
simultaneous `ssid` notification to the adversary on party outputs (single-token emission emits on
at most one port per activation). Contextual composition requires a finite `[FinEnum I]` session
index and a shared boundary signature `jointPortSig I sig` without a separate
protocol/adversary/simulator split (any simulator translating network ports sits in the surrounding
`AmbientContext` or a `SubContext` wrapping `F̂`); joint state is internal to the joint-state
subsystem, not a global setup (GUC/EUC). By contrast, `SubBurstCoupling.pushMultiSession`,
`eval_run_plugSystem_pushMultiSession_congr`, and the `ucUntagJointProto` pull-to-push bridges hold
for arbitrary `[DecidableEq I]` (including infinite `I`), and the `execSystem` bridges hold against
arbitrary native push adversaries and environments at every fuel (including on
`UC.corruptRouter`-refused queries).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushMultiSession_eq_eager`: exact
  lazy-vs-eager `run` equality at every fuel in any `AmbientContext`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointMux_le`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointMux_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointDemux_le`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushJointDemux_eq`: two-sided factor-`3`
  fuel bounds and exact zero-loss `run` equivalences in both directions.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_plugSystem_pushMultiSession_congr`: single-session
  `(1, 1)` congruence of `pushMultiSession` at every fuel.
* `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_burstSim_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.TypedPush.advantage_plugSystem_pushJointMux_le`,
  `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_indistinguishableWithin_tail`,
  `Cslib.Crypto.Protocols.UC.TypedPush.typedPush_pushJointMux_indistinguishableWithin`: `BurstSim`
  lifting and factor-`1` push-semantics joint-state composition.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_ucProtoComp_multiSessionProtocol`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_ucUntagJointProto_pushMultiSession`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_pushMultiSession_eq_ucExec`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_compose_toJoint`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_ucTypedPushSystem_composeMulti_toJoint`:
  pull-to-push compatibility with `UC.JointState` and `ucTypedPushSystem`.

## Interface lemmas

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_pushJointMux_eq`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plugSystem_pushJointDemux_eq`: Boolean `exec`
  companions of the exact `run` equivalences.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2 (single-token activation).
* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3 and Theorem 1 (background motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Single-node kernel replacement and lazy-vs-eager equivalence -/

section SingleKernel

variable {Out : Type} {envSig bdrySig : PortSig} {outSig : Out → PortSig}
variable (ctx : AmbientContext envSig outSig bdrySig) (C : PushComponent bdrySig)

private def liftSingleState (e : ctx.env.State) (nOut : (o : Out) → (ctx.outComp o).State)
    (s : C.State) : SystemState (plugSystem ctx (singleSubSystem C)) :=
  ⟨e, fun | .inl o => nOut o | .inr _ => s⟩

private theorem liftSingleState_update_inl [DecidableEq Out] (e : ctx.env.State)
    (nOut : (o : Out) → (ctx.outComp o).State) (s : C.State) (o : Out)
    (s' : ((plugSystem ctx (singleSubSystem C)).comp (.inl o)).State) :
    (liftSingleState ctx C e nOut s).updateNode (.inl o) s' =
      liftSingleState ctx C e (Function.update nOut o s') s :=
  congrArg (SystemState.mk (S := plugSystem ctx (singleSubSystem C)) e) (funext fun
    | .inr _ => Function.update_of_ne Sum.inr_ne_inl s' (liftSingleState ctx C e nOut s).node
    | .inl o' => Function.update_apply_of_injective
        (liftSingleState ctx C e nOut s).node Sum.inl_injective o s' o')

private theorem liftSingleState_update_inr [DecidableEq Out] (e : ctx.env.State)
    (nOut : (o : Out) → (ctx.outComp o).State) (s : C.State) (u : Unit)
    (s' : ((plugSystem ctx (singleSubSystem C)).comp (.inr u)).State) :
    (liftSingleState ctx C e nOut s).updateNode (.inr u) s' = liftSingleState ctx C e nOut s' :=
  congrArg (SystemState.mk (S := plugSystem ctx (singleSubSystem C)) e) (funext fun
    | .inl _ => Function.update_of_ne Sum.inl_ne_inr s' (liftSingleState ctx C e nOut s).node
    | .inr _ => Function.update_self (Sum.inr u) s' (liftSingleState ctx C e nOut s).node)

private theorem eval_run_plugSystem_single_of_kernel [DecidableEq Out] [FinEnum Out]
    (ctx : AmbientContext envSig outSig bdrySig) {C₁ C₂ : PushComponent bdrySig}
    (K : C₁.State → PMF C₂.State) (hInit : C₂.init.eval = C₁.init.eval.bind K)
    (hStep : ∀ inp s₁, (K s₁).bind (fun s₂ => (C₂.handle inp s₂).eval) =
      (C₁.handle inp s₁).eval.bind fun y => (K y.2).map fun s₂ => (y.1, s₂))
    (aux : List Bool) (fuel : ℕ) : (run (plugSystem ctx (singleSubSystem C₂)) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem C₁)) aux fuel).eval := by
  have hFrom : ∀ f ts e nOut (s₁ : C₁.State), (K s₁).bind (fun s₂ =>
        (runFrom (plugSystem ctx (singleSubSystem C₂)) f ts
          (liftSingleState ctx C₂ e nOut s₂)).eval.map fun x => x.1.output) =
      (runFrom (plugSystem ctx (singleSubSystem C₁)) f ts
        (liftSingleState ctx C₁ e nOut s₁)).eval.map fun x => x.1.output := by
    intro f
    induction f with
    | zero => exact fun _ _ _ _ => by simp [runFrom_zero]
    | succ f ih =>
      intro ts e nOut s₁
      cases ho : ts.output with
      | some b =>
        have hs : ts.output.isSome := by simp [ho]
        simp only [runFrom_of_output_isSome _ _ hs, ProbComp.eval_pure, PMF.pure_map,
          PMF.bind_const]
      | none =>
        cases ht : ts.token with
        | env d =>
          simp only [runFrom_succ_env _ f ho ht, ProbComp.eval_bind, PMF.map_bind]
          exact (PMF.bind_comm (K s₁) (ctx.env.handle d e).eval _).trans
            (congrArg _ (funext fun ⟨_, e'⟩ => ih _ e' nOut s₁))
        | node i inp =>
          by_cases hh : i ∈ ts.halted
          · simp only [runFrom_succ_node_of_mem_halted _ f ho ht hh]
            exact ih _ e nOut s₁
          · rcases i with o | u
            · simp only [runFrom_succ_node _ f ho ht hh, liftSingleState_update_inl,
                ProbComp.eval_bind, PMF.map_bind]
              exact (PMF.bind_comm (K s₁) ((ctx.outComp o).handle inp (nOut o)).eval _).trans
                (congrArg _ (funext fun ⟨_, s'⟩ => ih _ e (Function.update nOut o s') s₁))
            · simp only [runFrom_succ_node _ f ho ht hh, liftSingleState_update_inr,
                ProbComp.eval_bind, PMF.map_bind]
              let cont : PushOutcome bdrySig × C₂.State → PMF (Option Bool) := fun y =>
                (runFrom (plugSystem ctx (singleSubSystem C₂)) f
                  (ts.stepNode (plugSystem ctx (singleSubSystem C₁)).wiring (.inr u) y.1)
                  (liftSingleState ctx C₂ e nOut y.2)).eval.map fun r => r.1.output
              refine (PMF.bind_bind (K s₁) (fun s₂ => (C₂.handle inp s₂).eval) cont).symm.trans ?_
              rw [hStep inp s₁, PMF.bind_bind]
              exact congrArg _ (funext fun ⟨out, s₁'⟩ => (PMF.bind_map ..).trans
                (ih (ts.stepNode (plugSystem ctx (singleSubSystem C₁)).wiring (.inr u) out)
                  e nOut s₁'))
  simp only [eval_run, eval_initSystem_plugSystem, eval_initState_singleSubSystem, hInit,
    PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun e₀ => congrArg _ (funext fun nOut =>
    congrArg _ (funext fun s₁ => ?_)))
  let rf := fun (C : PushComponent bdrySig) n =>
    (runFrom (plugSystem ctx (singleSubSystem C)) fuel (SchedulerState.initial aux)
      ⟨e₀, n⟩).eval.map (·.1.output)
  refine Eq.trans (congrArg (K s₁).bind (funext fun _ =>
      congrArg (rf C₂) (funext fun | .inl _ | .inr _ => rfl)))
    ((hFrom fuel (SchedulerState.initial aux) e₀ nOut s₁).trans
      (congrArg (rf C₁) (funext fun | .inl _ | .inr _ => rfl)))

private noncomputable def ensureSlot {I S : Type} [DecidableEq I] (init : ProbComp S) (x : I)
    (s : I → Option S) : PMF (I → Option S) :=
  (s x).elim (init.eval.map fun st => Function.update s x (some st)) (fun _ => PMF.pure s)

private noncomputable def samplePending {I S : Type} [DecidableEq I] (init : ProbComp S)
    (xs : List I) (s : I → Option S) : PMF (I → Option S) :=
  xs.foldl (fun μ x => μ.bind (ensureSlot init x)) (PMF.pure s)

private theorem samplePending_lazyStep {I S α : Type} [DecidableEq I] (init : ProbComp S)
    (h : StateT S ProbComp α) (xs : List I) (sid : I) (s : I → Option S) :
    (samplePending init xs s).bind (fun t => (UC.lazySessionStep init h sid t id).eval) =
      (UC.lazySessionStep init h sid s id).eval.bind fun y =>
        (samplePending init xs y.2).map (y.1, ·) := by
  have hone : ∀ x (u : I → Option S),
      (ensureSlot init x u).bind (fun t => (UC.lazySessionStep init h sid t id).eval) =
        (UC.lazySessionStep init h sid u id).eval.bind fun y =>
          (ensureSlot init x y.2).map (y.1, ·) := fun x u => by
    by_cases hx : x = sid
    · subst hx
      cases hu : u x <;> simp [ensureSlot, UC.lazySessionStep, hu, pmf_norm,
        Function.update_idem, ← PMF.bind_pure_comp, Function.comp_def]
    · cases hux : u x <;> cases hus : u sid <;>
        simp only [ensureSlot, UC.lazySessionStep, hux, hus, id_eq, Option.elim_none,
          Option.elim_some, Function.update_of_ne hx, Function.update_of_ne (Ne.symm hx),
          pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
      · exact (PMF.bind_comm ..).trans (congrArg _ (funext fun _ =>
          (PMF.bind_comm ..).trans (by simp only [Function.update_comm (Ne.symm hx)])))
      · exact (PMF.bind_comm ..).trans (by simp only [Function.update_comm (Ne.symm hx)])
  induction xs using List.reverseRecOn with
  | nil => simp [samplePending, pmf_norm]
  | append_singleton xs x ih =>
    simp only [samplePending, List.foldl_append, List.foldl_cons, List.foldl_nil,
      PMF.bind_bind, hone]
    rw [← PMF.bind_bind]
    exact (congrArg (fun μ : PMF _ => μ.bind _) ih).trans (by simp [samplePending, pmf_norm])

private theorem samplePending_mem_isSome {I S : Type} [DecidableEq I] (init : ProbComp S)
    (xs : List I) (s : I → Option S) {t : I → Option S}
    (ht : t ∈ (samplePending init xs s).support) {i : I} (hi : i ∈ xs) : (t i).isSome := by
  induction xs using List.reverseRecOn generalizing t with
  | nil => cases hi
  | append_singleton xs x ih =>
    rcases (PMF.mem_support_bind_iff _ _ _).mp (by
      simpa only [samplePending, List.foldl_append, List.foldl_cons, List.foldl_nil] using ht)
      with ⟨u, hu, htu⟩
    cases hux : u x <;> simp only [ensureSlot, hux, Option.elim_none, Option.elim_some,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at htu
    · rcases htu with ⟨_, _, rfl⟩
      by_cases hix : i = x
      · simp [hix]
      · simpa [hix] using ih hu ((List.mem_append.mp hi).resolve_right (by simp [hix]))
    · rcases List.mem_append.mp hi with h | h
      · exact htu ▸ ih hu h
      · simp [htu, List.mem_singleton.mp h, hux]

private theorem samplePending_ofFn_init {I S : Type} [DecidableEq I] [FinEnum I]
    (init : ProbComp S) (d : S) :
    (samplePending init (List.ofFn (FinEnum.equiv (α := I)).symm) (fun _ => none)).map
        (fun t i => (t i).getD d) =
      (ProbComp.eval (OracleComp.pi fun _ : Fin (FinEnum.card I) => init)).map
        (fun vec i => vec (FinEnum.equiv i)) := by
  let e : I ≃ Fin (FinEnum.card I) := FinEnum.equiv
  let fill : (I → Option S) → PMF (I → S) := fun u =>
    (ProbComp.eval (OracleComp.pi fun _ : Fin (FinEnum.card I) => init)).map
      fun vec i => (u i).getD (vec (e i))
  have hinv ys : (samplePending init ys (fun _ => none)).bind fill = fill (fun _ => none) := by
    induction ys using List.reverseRecOn with
    | nil => simp [samplePending]
    | append_singleton ys x ih =>
      have hx : ∀ u, (ensureSlot init x u).bind fill = fill u := fun u => by
        cases hux : u x with
        | some _ => simp [ensureSlot, hux]
        | none =>
          dsimp only [ensureSlot, fill]
          conv_rhs => rw [← ProbComp.eval_bind_pi_update (fun _ => init) (e x)]
          simp only [hux, Option.elim_none, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
          refine congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
            congrArg PMF.pure (funext fun i => ?_)))
          by_cases hi : i = x
          · simp [hi, hux]
          · simp [hi, e.injective.ne hi]
      simpa only [samplePending, List.foldl_append, List.foldl_cons, List.foldl_nil,
        PMF.bind_bind, hx] using ih
  refine (PMF.bind_pure_comp _ _).symm.trans
    ((PMF.bind_congr_on_support _ _ fill fun t ht => ?_).trans (hinv _))
  have hs (vec : Fin (FinEnum.card I) → S) i : (t i).getD (vec (e i)) = (t i).getD d := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (samplePending_mem_isSome init _ _ ht
      (List.mem_ofFn.mpr ⟨e i, e.symm_apply_apply i⟩))
    simp [hv]
  simp [fill, Function.comp_def, hs, ← PMF.bind_pure_comp]

end SingleKernel

/-- **Exact lazy-vs-eager equivalence for push-semantics `F̂`**: in any `AmbientContext`, replacing
lazy `pushMultiSession I F` with eager `pushMultiSessionEager I F` yields the exact same
`Option Bool` output distribution at every fuel (even when `F.init` is probabilistic). -/
theorem eval_run_plugSystem_pushMultiSession_eq_eager
    {Out I : Type} [DecidableEq Out] [FinEnum Out] [DecidableEq I] [FinEnum I]
    {envSig sig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig (jointPortSig I sig))
    (F : PushComponent sig) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem (pushMultiSessionEager I F))) aux fuel).eval := by
  obtain ⟨d, _⟩ := F.init.eval.support_nonempty
  let xs := List.ofFn (FinEnum.equiv (α := I)).symm
  let get : (I → Option F.State) → I → F.State := fun t i => (t i).getD d
  let K : PushSessionState I (Option F.State) → PMF (PushSessionState I F.State) :=
    fun s => (samplePending F.init xs s.sessions).map fun t => ⟨get t, s.halted⟩
  refine (eval_run_plugSystem_single_of_kernel ctx K ?_ ?_ aux fuel).symm
  · have hi := congrArg (PMF.map fun f : I → F.State =>
      (⟨f, ∅⟩ : PushSessionState I F.State)) (samplePending_ofFn_init F.init d)
    simp only [PMF.map_comp, Function.comp_def] at hi
    simp only [pushMultiSession, pushMultiSessionEager, K, get, xs, pmf_norm]
    exact (PMF.bind_pure_comp _ _).trans hi.symm
  · rintro ⟨p, msg⟩ s
    dsimp only [pushMultiSession, pushMultiSessionEager, K]
    by_cases hh : msg.ssid ∈ s.halted
    · simp only [hh, ↓reduceIte, pmf_norm]
      rfl
    · let wrap : PushOutcome sig × (I → Option F.State) →
          PushOutcome (jointPortSig I sig) × PushSessionState I F.State := fun ⟨out, t'⟩ =>
        match out with
          | .emit q m => (.emit q ⟨msg.ssid, m⟩, ⟨get t', s.halted⟩)
          | .yield => (.yield, ⟨get t', s.halted⟩)
          | .halt => (.yield, ⟨get t', insert msg.ssid s.halted⟩)
      have hL := congrArg (PMF.map wrap)
        (samplePending_lazyStep F.init (F.handle ⟨p, msg.payload⟩) xs msg.ssid s.sessions)
      simp only [hh, ↓reduceIte, pmf_norm] at hL ⊢
      refine (PMF.bind_congr_on_support _ _ _ fun t ht => ?_).trans (hL.trans ?_)
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (samplePending_mem_isSome F.init xs s.sessions
          ht (List.mem_ofFn.mpr ⟨FinEnum.equiv msg.ssid, FinEnum.equiv.symm_apply_apply _⟩))
        have hu : ∀ st', get (Function.update t msg.ssid (some st')) =
            Function.update (get t) msg.ssid st' := fun st' => funext fun i => by
          by_cases hi : i = msg.ssid <;> simp [get, hi]
        rw [show get t msg.ssid = v by simp [get, hv]]
        simp only [UC.lazySessionStep, hv, id_eq, StateT.run, pmf_norm]
        exact congrArg _ (funext fun ⟨o, st'⟩ => by cases o <;> simp only [wrap, hu st'])
      · exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)

/-! ### Section 2: Exact multiplexing and demultiplexing execution equivalences -/

section MuxEquiv

variable {Out I : Type} [DecidableEq Out] [FinEnum Out] [DecidableEq I] [FinEnum I]
variable {envSig sig : PortSig} {outSig : Out → PortSig}

private theorem run_eq_of_bounds {N₁ N₂ : Type} [DecidableEq N₁] [FinEnum N₁]
    [DecidableEq N₂] [FinEnum N₂] {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {k f₁ f₂ : ℕ} (hk : 1 ≤ k) (aux : List Bool)
    (hle : (∀ n b, (run S₁ aux n).eval (some b) ≤ (run S₂ aux (n * k)).eval (some b)) ∧
      (∀ m b, (run S₂ aux m).eval (some b) ≤ (run S₁ aux m).eval (some b)))
    (hnone : (run S₁ aux f₁).eval none = 0) (hfuel : f₁ * k ≤ f₂) :
    (run S₂ aux f₂).eval = (run S₁ aux f₁).eval := PMF.ext_of_apply_some fun b => le_antisymm
    ((hle.2 f₂ b).trans (congrArg (· (some b))
      (eval_run_eq_of_none_eq_zero S₁ aux hnone ((Nat.le_mul_of_pos_right f₁ hk).trans hfuel))).le)
    ((hle.1 f₁ b).trans (eval_run_some_mono S₂ aux hfuel b))

/-- Two-sided factor-`3` fuel-scaled output inequalities between `I` independent copies
`parSessionSubSystem I F` and multiplexed lazy `pushMultiSession I F` in any `AmbientContext`. -/
theorem eval_run_plugSystem_pushJointMux_le
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) :
    (∀ n b, (run (plugSystem ctx (parSessionSubSystem I F)) aux n).eval (some b) ≤
      (run (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSession I F)))) aux (n * 3)).eval (some b)) ∧
    (∀ m b, (run (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSession I F)))) aux m).eval (some b) ≤
      (run (plugSystem ctx (parSessionSubSystem I F)) aux m).eval (some b)) := by
  have heq : ∀ f, (run (plugSystem ctx ((pushJointMux I sig).plugSub
      (singleSubSystem (pushMultiSession I F)))) aux f).eval =
      (run (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSessionEager I F)))) aux f).eval := fun f => by
    rw [← eval_run_plugSystem_compose, eval_run_plugSystem_pushMultiSession_eq_eager,
      eval_run_plugSystem_compose]
  simpa only [heq] using eval_run_burst_le (stepBurstSimParToMux ctx F).toBurstSim aux
    (exists_init_coupling_parToMux ctx F aux)

/-- **Exact push-semantics multiplexing equivalence (`run`)**: zero-loss equality at every
`f_mux ≥ f_par * 3` once `plugSystem ctx (parSessionSubSystem I F)` has zero timeout at `f_par`. -/
theorem eval_run_plugSystem_pushJointMux_eq
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) {f_par f_mux : ℕ}
    (hnone : (run (plugSystem ctx (parSessionSubSystem I F)) aux f_par).eval none = 0)
    (hfuel : f_par * 3 ≤ f_mux) : (run (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSession I F)))) aux f_mux).eval =
      (run (plugSystem ctx (parSessionSubSystem I F)) aux f_par).eval :=
  run_eq_of_bounds (by omega) aux (eval_run_plugSystem_pushJointMux_le ctx F aux) hnone hfuel

/-- Boolean `exec` companion of `eval_run_plugSystem_pushJointMux_eq`. -/
theorem eval_exec_plugSystem_pushJointMux_eq
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) {f_par f_mux : ℕ}
    (hnone : (run (plugSystem ctx (parSessionSubSystem I F)) aux f_par).eval none = 0)
    (hfuel : f_par * 3 ≤ f_mux) : (exec (plugSystem ctx ((pushJointMux I sig).plugSub
        (singleSubSystem (pushMultiSession I F)))) aux f_mux).eval =
      (exec (plugSystem ctx (parSessionSubSystem I F)) aux f_par).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_pushJointMux_eq ctx F aux hnone hfuel]

/-- Two-sided factor-`3` fuel-scaled output inequalities in the reverse direction, between lazy
`pushMultiSession I F` and demultiplexed `parSessionSubSystem I F` in any `AmbientContext`. -/
theorem eval_run_plugSystem_pushJointDemux_le
    (ctx : AmbientContext envSig outSig (jointPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) :
    (∀ n b, (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux n).eval (some b) ≤
      (run (plugSystem ctx ((pushJointDemux I sig).plugSub
        (parSessionSubSystem I F))) aux (n * 3)).eval (some b)) ∧
    (∀ m b, (run (plugSystem ctx ((pushJointDemux I sig).plugSub
        (parSessionSubSystem I F))) aux m).eval (some b) ≤
      (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux m).eval (some b)) := by
  simpa only [eval_run_plugSystem_pushMultiSession_eq_eager] using eval_run_burst_le
    (stepBurstSimEagerToDemux ctx F).toBurstSim aux (exists_init_coupling_eagerToDemux ctx F aux)

/-- **Exact push-semantics demultiplexing equivalence (`run`)**: zero-loss equality at
`f_demux ≥ f_joint * 3` once the lazy `pushMultiSession` run has zero timeout at `f_joint`. -/
theorem eval_run_plugSystem_pushJointDemux_eq
    (ctx : AmbientContext envSig outSig (jointPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) {f_joint f_demux : ℕ}
    (hnone : (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux f_joint).eval
      none = 0) (hfuel : f_joint * 3 ≤ f_demux) :
    (run (plugSystem ctx ((pushJointDemux I sig).plugSub
        (parSessionSubSystem I F))) aux f_demux).eval =
      (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux f_joint).eval :=
  run_eq_of_bounds (by omega) aux (eval_run_plugSystem_pushJointDemux_le ctx F aux) hnone hfuel

/-- Boolean `exec` companion of `eval_run_plugSystem_pushJointDemux_eq`. -/
theorem eval_exec_plugSystem_pushJointDemux_eq
    (ctx : AmbientContext envSig outSig (jointPortSig I sig)) (F : PushComponent sig)
    (aux : List Bool) {f_joint f_demux : ℕ}
    (hnone : (run (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux f_joint).eval
      none = 0) (hfuel : f_joint * 3 ≤ f_demux) :
    (exec (plugSystem ctx ((pushJointDemux I sig).plugSub
        (parSessionSubSystem I F))) aux f_demux).eval =
      (exec (plugSystem ctx (singleSubSystem (pushMultiSession I F))) aux f_joint).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_pushJointDemux_eq ctx F aux hnone hfuel]

end MuxEquiv

/-! ### Section 3: Congruence, `BurstSim` lifting, and joint-state composition -/

/-- **Single-session congruence for `pushMultiSession`**: any `(1, 1)` `SubBurstCoupling` between
`F₁` and `F₂` yields identical `run` distributions for `pushMultiSession I F₁` and
`pushMultiSession I F₂` at every fuel in any `AmbientContext` and for any `[DecidableEq I]`. -/
theorem eval_run_plugSystem_pushMultiSession_congr {Out I : Type} [DecidableEq Out] [FinEnum Out]
    [DecidableEq I] {envSig sig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig (jointPortSig I sig)) {F₁ F₂ : PushComponent sig}
    (c : SubBurstCoupling (singleSubSystem F₁) (singleSubSystem F₂) 1 1)
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem (pushMultiSession I F₁))) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem (pushMultiSession I F₂))) aux fuel).eval :=
  eval_run_burst_eq_of_one (stepBurstSimPlugSystemOfOne ctx (c.pushMultiSession I)
      (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩)).toBurstSim aux fuel
    (exists_init_coupling_plugSystem_of_one ctx (c.pushMultiSession I)
      (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩) aux)

section JointComp

variable {Out I Sub : Type} [DecidableEq Out] [FinEnum Out] [DecidableEq I] [FinEnum I]
  [DecidableEq Sub] [FinEnum Sub] {envSig sig : PortSig} {outSig : Out → PortSig}
  {subSig : Sub → PortSig}

/-- Lift an arbitrary `BurstSim` (including `(sbs : StepBurstSim _ _ k).toBurstSim`) from lazy
`pushMultiSession I F` to `πHat` inside `ctx.compose (pushJointMux I sig)` to concrete
`Game.IndistinguishableWithin` against `parSessionSubSystem I F` at fuel `(3 * k) * n`. -/
theorem typedPush_pushJointMux_burstSim_indistinguishableWithin {Resource : Type*} {k : ℕ}
    (ctx : AmbientContext envSig outSig (multiPortSig I sig)) (F : PushComponent sig)
    (πHat : SubSystem (jointPortSig I sig) subSig)
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (bs : BurstSim
      (plugSystem (ctx.compose (pushJointMux I sig)) (singleSubSystem (pushMultiSession I F)))
      (plugSystem (ctx.compose (pushJointMux I sig)) πHat) k)
    (hInit : ∀ n r aux, Within n r aux →
      ∃ μ₀ : PMF (SystemState (plugSystem (ctx.compose (pushJointMux I sig))
            (singleSubSystem (pushMultiSession I F))) ×
          SystemState (plugSystem (ctx.compose (pushJointMux I sig)) πHat)),
        (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
          (SchedulerState.initial aux, st.2)) ∧
        μ₀.map Prod.fst = (initSystem (plugSystem (ctx.compose (pushJointMux I sig))
          (singleSubSystem (pushMultiSession I F)))).eval ∧
        μ₀.map Prod.snd = (initSystem (plugSystem (ctx.compose (pushJointMux I sig)) πHat)).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (plugSystem ctx (parSessionSubSystem I F)))
      Within tail) : Game.IndistinguishableWithin
      (typedPushGame (plugSystem ctx (parSessionSubSystem I F)))
      (fun aux n => typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat))
        aux ((3 * k) * n))
      Within tail := by
  intro n r aux hw
  have hm := eval_run_plugSystem_pushJointMux_le ctx F aux
  have hb := eval_run_burst_le bs aux (hInit n r aux hw)
  have h1 : typedPushGame (plugSystem ctx (parSessionSubSystem I F)) aux n true ≤
      typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat)) aux ((3 * k) * n) true +
        (run (plugSystem ctx (parSessionSubSystem I F)) aux n).eval none := by
    rw [eval_typedPushGame_true, eval_typedPushGame_true, ← eval_run_plugSystem_compose,
      Nat.mul_comm (3 * k) n, ← Nat.mul_assoc]
    refine ((hm.1 n true).trans ?_).trans le_self_add
    rw [← eval_run_plugSystem_compose]
    exact hb.1 (n * 3) true
  have h2 : typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat))
        aux ((3 * k) * n) true ≤
      typedPushGame (plugSystem ctx (parSessionSubSystem I F)) aux n true +
        (run (plugSystem ctx (parSessionSubSystem I F)) aux n).eval none := by
    rcases Nat.eq_zero_or_pos (3 * k) with hz | hpos
    · rw [hz, Nat.zero_mul, eval_typedPushGame_true, eval_run_zero]
      simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte, zero_le]
    · rw [eval_typedPushGame_true, eval_typedPushGame_true, ← eval_run_plugSystem_compose]
      refine (hb.2 ((3 * k) * n) true).trans ?_
      rw [eval_run_plugSystem_compose]
      exact (hm.2 ((3 * k) * n) true).trans
        (eval_run_some_le_add_none _ aux (Nat.le_mul_of_pos_left n hpos) true)
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ none) h1 h2
  have hsucc := hTail n r aux hw
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at hsucc
  refine NNReal.coe_le_coe.mp (hadv.trans ?_)
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ none)]
  exact NNReal.coe_le_coe.mpr hsucc

/-- **Pointwise factor-`1` push-semantics joint-state composition**: in the statistical,
unbounded-local-computation, single-token push runtime, for any outer-burst-bounded
`AmbientContext ctx` (`k_out`), replacing `I` independent copies `parSessionSubSystem I F` with
`(pushJointMux I sig).plugSub πHat` at any fuels `f₁, f₂ ≥ n * (3 * k_out)` (sufficient, not
minimal, from two-stage absorption of `ctx` and `portRouterEnvCtx`) yields advantage at most the
standalone `subSystemGame` advantage of `πHat` against lazy `pushMultiSession I F` (no `|I|`
factor) plus the `max` of the two absorbed timeout probabilities. -/
theorem advantage_plugSystem_pushJointMux_le
    (ctx : AmbientContext envSig outSig (multiPortSig I sig))
    (F : PushComponent sig) (πHat : SubSystem (jointPortSig I sig) subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out f₁ f₂ : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool) (n : ℕ)
    (hf₁ : n * (3 * k_out) ≤ f₁) (hf₂ : n * (3 * k_out) ≤ f₂) :
    let Z' := (portRouterEnvCtx (ctx.absorbEnv k_out)
      (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3
    Game.advantage
        (typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat)) aux f₁)
        (typedPushGame (plugSystem ctx (parSessionSubSystem I F)) aux f₂) ≤
      Game.advantage (subSystemGame πHat (Z', aux) n)
        (subSystemGame (singleSubSystem (pushMultiSession I F)) (Z', aux) n) +
      max (Game.succProbability (typedPushTimeoutGame (πHat.close Z') aux n))
        (Game.succProbability
          (typedPushTimeoutGame ((singleSubSystem (pushMultiSession I F)).close Z') aux n)) := by
  intro Z'
  let rCtx := portRouterEnvCtx (ctx.absorbEnv k_out)
    (muxInputEquiv I sig) (muxOutputEquiv I sig).symm
  let fHat := singleSubSystem (pushMultiSession I F)
  have hk : 1 ≤ k_out := by
    obtain ⟨a, ha⟩ := ctx.initAbsorbState.eval.support_nonempty
    rcases Nat.eq_zero_or_pos k_out with rfl | hk
    · exact (hOuter.2 .resume a (hOuter.1 a ha) (none, a)
        (by simp [AmbientContext.runOuterBurst])).elim
    · exact hk
  have hcl : ∀ {S : Type} {sS : S → PortSig} (sub : SubSystem (jointPortSig I sig) sS),
      plugSystem rCtx sub = ((pushJointMux I sig).plugSub sub).close (ctx.absorbEnv k_out) :=
    fun _ => congrArg₂ (TypedSystem.mk (ctx.absorbEnv k_out))
      (funext fun | .inl _ | .inr _ => rfl)
      (congrArg (Wiring.mk _) (funext fun | .inl _ | .inr _ => rfl))
  have h3 : ∀ {f}, n * (3 * k_out) ≤ f → n * 3 ≤ f := fun hf =>
    (Nat.le_mul_of_pos_right (n * 3) hk).trans (by rwa [Nat.mul_assoc])
  have hR := outerExitsWithin_portRouterEnvCtx (ctx.absorbEnv k_out)
    (muxInputEquiv I sig) (muxOutputEquiv I sig).symm
  have hA₁ := NNReal.coe_le_coe.mpr
    (advantage_plugSystem_le_of_absorbEnv rCtx πHat fHat hR aux n (h3 hf₁) le_rfl)
  have hA₂ := NNReal.coe_le_coe.mpr (advantage_plugSystem_le_of_absorbEnv rCtx πHat fHat hR aux n
    le_rfl ((h3 hf₂).trans (by omega : f₂ ≤ f₂ * 3)))
  have hπ := eval_run_absorbEnv_le ctx ((pushJointMux I sig).plugSub πHat) hOuter aux
  have hF := eval_run_absorbEnv_le ctx ((pushJointMux I sig).plugSub fHat) hOuter aux
  rw [← hcl πHat] at hπ
  rw [← hcl fHat] at hF
  have hm := eval_run_plugSystem_pushJointMux_le ctx F aux
  have hle : ∀ {N₁ N₂ : Type} [DecidableEq N₁] [FinEnum N₁] [DecidableEq N₂] [FinEnum N₂]
      {e₁ e₂ : PortSig} {s₁ : N₁ → PortSig} {s₂ : N₂ → PortSig}
      {S₁ : TypedSystem e₁ s₁} {S₂ : TypedSystem e₂ s₂} {a b : ℕ},
      (run S₁ aux a).eval (some true) ≤ (run S₂ aux b).eval (some true) →
      (Game.succProbability (typedPushGame S₁ aux a) : ℝ) ≤
        Game.succProbability (typedPushGame S₂ aux b) := fun h => by
    simp only [Game.coe_succProbability, eval_typedPushGame_true]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
  have hπl := hle ((hπ.1 (n * 3) true).trans
    (eval_run_some_mono _ aux (by rwa [Nat.mul_assoc] : n * 3 * k_out ≤ f₁) true))
  have hFl := hle (((hF.1 (n * 3) true).trans
    (eval_run_some_mono _ aux (by rwa [Nat.mul_assoc] : n * 3 * k_out ≤ f₂) true)).trans
    (hm.2 f₂ true))
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  rw [Game.coe_advantage] at hA₁ hA₂
  rw [abs_sub_comm] at hA₂
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub (hle (hπ.2 f₁ true)) hFl).trans ((le_abs_self _).trans hA₁),
      (sub_le_sub (hle ((hm.1 f₂ true).trans (hF.2 (f₂ * 3) true))) hπl).trans
        ((le_abs_self _).trans hA₂)⟩

variable {ResourceOut ResourceSub : Type*} {WithinOut : ℕ → ResourceOut → List Bool → Prop}
variable {WithinSub : ℕ → ResourceSub → EnvComponent (jointPortSig I sig).dual × List Bool → Prop}
variable {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}

/-- **Concrete push-semantics joint-state composition (with `max` timeout tail)**: lifts
standalone `subSystemGame` `ε`-indistinguishability of `πHat` vs. lazy `pushMultiSession I F` to
`plugSystem ctx ((pushJointMux I sig).plugSub πHat)` vs. `plugSystem ctx (parSessionSubSystem I F)`
with factor-`1` error `ε n (mapRes n r) + max (tail₁ n r) (tail₂ n r)` at sufficient fuels
`f₁ n, f₂ n ≥ n * (3 * k_out)`. -/
theorem typedPush_pushJointMux_indistinguishableWithin_tail
    (ctx : AmbientContext envSig outSig (multiPortSig I sig))
    (F : PushComponent sig) {πHat : SubSystem (jointPortSig I sig) subSig}
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ} (hOuter : ctx.OuterExitsWithin InvOut k_out)
    {tail₁ tail₂ : ℕ → ResourceOut → ℝ≥0}
    (hSub : Game.IndistinguishableWithin (subSystemGame πHat)
      (subSystemGame (singleSubSystem (pushMultiSession I F))) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux → WithinSub n (mapRes n r)
      ((portRouterEnvCtx (ctx.absorbEnv k_out)
        (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3, aux))
    (f₁ f₂ : ℕ → ℕ) (hf₁ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₂ n)
    (hTail₁ : Game.SuccWithin (typedPushTimeoutGame (πHat.close ((portRouterEnvCtx
      (ctx.absorbEnv k_out) (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3)))
      WithinOut tail₁)
    (hTail₂ : Game.SuccWithin (typedPushTimeoutGame ((singleSubSystem (pushMultiSession I F)).close
      ((portRouterEnvCtx (ctx.absorbEnv k_out)
        (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3))) WithinOut tail₂) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat)) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx (parSessionSubSystem I F)) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r) + max (tail₁ n r) (tail₂ n r)) := fun n r aux hw =>
  (advantage_plugSystem_pushJointMux_le ctx F πHat hOuter aux n
    (hf₁ n r aux hw) (hf₂ n r aux hw)).trans
    (add_le_add (hSub n (mapRes n r) _ (hTransfer n r aux hw))
      (max_le_max (hTail₁ n r aux hw) (hTail₂ n r aux hw)))

/-- **Concrete push-semantics joint-state composition (exact zero-timeout)**: when both absorbed
standalone runs decide with zero timeout probability at fuel `n`, lifts `ε`-indistinguishability
of `πHat` vs. lazy `pushMultiSession I F` to `plugSystem ctx ((pushJointMux I sig).plugSub πHat)`
vs. `plugSystem ctx (parSessionSubSystem I F)` with exact factor-`1` error `ε n (mapRes n r)`. -/
theorem typedPush_pushJointMux_indistinguishableWithin
    (ctx : AmbientContext envSig outSig (multiPortSig I sig))
    (F : PushComponent sig) {πHat : SubSystem (jointPortSig I sig) subSig}
    {InvOut : AbsorbState ctx → Prop} {k_out : ℕ} (hOuter : ctx.OuterExitsWithin InvOut k_out)
    (hSub : Game.IndistinguishableWithin (subSystemGame πHat)
      (subSystemGame (singleSubSystem (pushMultiSession I F))) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux → WithinSub n (mapRes n r)
      ((portRouterEnvCtx (ctx.absorbEnv k_out)
        (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3, aux))
    (f₁ f₂ : ℕ → ℕ) (hf₁ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₂ n)
    (hnone₁ : ∀ n r aux, WithinOut n r aux → (run (πHat.close ((portRouterEnvCtx
      (ctx.absorbEnv k_out) (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3))
      aux n).eval none = 0)
    (hnone₂ : ∀ n r aux, WithinOut n r aux → (run ((singleSubSystem (pushMultiSession I F)).close
      ((portRouterEnvCtx (ctx.absorbEnv k_out)
        (muxInputEquiv I sig) (muxOutputEquiv I sig).symm).absorbEnv 3)) aux n).eval none = 0) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx ((pushJointMux I sig).plugSub πHat)) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx (parSessionSubSystem I F)) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r)) := by
  simpa only [max_self, add_zero] using
    typedPush_pushJointMux_indistinguishableWithin_tail ctx F hOuter hSub hTransfer f₁ f₂ hf₁ hf₂
      (tail₁ := fun _ _ => 0) (tail₂ := fun _ _ => 0)
      (fun n r aux hw => by
        simp [Game.succProbability, eval_typedPushTimeoutGame_true, hnone₁ n r aux hw])
      (fun n r aux hw => by
        simp [Game.succProbability, eval_typedPushTimeoutGame_true, hnone₂ n r aux hw])

end JointComp

/-! ### Section 4: Pull-to-push `F̂` compatibility with `UC.JointState` and `PullBridge` -/

section PullCompat

private theorem eval_run_execSystem_of_kernel {PIn POut AIn AOut NIn NOut : Type}
    {P₁ P₂ : PushComponent (pushProtoSig PIn POut NIn NOut)}
    (A : PushComponent (pushAdvSig AIn AOut NIn NOut))
    (Z : EnvComponent (pushEnvSig PIn POut AIn AOut))
    (K : P₁.State → PMF P₂.State) (hInit : P₂.init.eval = P₁.init.eval.bind K)
    (hStep : ∀ inp s₁, (K s₁).bind (fun s₂ => (P₂.handle inp s₂).eval) =
      (P₁.handle inp s₁).eval.bind fun y => (K y.2).map fun s₂ => (y.1, s₂))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem P₂ A Z) aux fuel).eval = (run (execSystem P₁ A Z) aux fuel).eval := by
  let ctx : AmbientContext (pushEnvSig PIn POut AIn AOut)
      (fun _ : Unit => pushAdvSig AIn AOut NIn NOut) (pushProtoSig PIn POut NIn NOut) :=
    { env := Z, outComp := fun _ => A
      fromEnv := fun | .partyQuery => .toSub .partyQuery | .advQuery => .toOuter () .advQuery
      fromOuter := fun | (), .advReply => .toEnv .advReply | (), .netQuery => .toSub .netQuery
      fromSub := fun | .partyReply => .toEnv .partyReply | .netReply => .toNode () .netReply }
  let e : Unit ⊕ Unit ≃ PushRole :=
    ⟨fun | .inl () => .adv | .inr () => .proto, fun | .adv => .inl () | .proto => .inr (),
      fun | .inl () | .inr () => rfl, fun | .adv | .proto => rfl⟩
  have hsig : (fun j => Sum.elim (fun _ : Unit => pushAdvSig AIn AOut NIn NOut)
      (fun _ : Unit => pushProtoSig PIn POut NIn NOut) (e.symm j)) =
      pushNodeSig PIn POut AIn AOut NIn NOut := funext fun | .adv | .proto => rfl
  have heq : ∀ P, (run (execSystem P A Z) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem P)) aux fuel).eval := fun P => by
    rw [← eval_run_reindexSystem e]
    refine congrArg ProbComp.eval (run_congr_sig hsig
      (reindexSystem e (plugSystem ctx (singleSubSystem P))) (execSystem P A Z) rfl
      (fun | .adv | .proto => HEq.rfl)
      (fun q => by cases q <;> exact reindexDest_toNode_heq e hsig rfl HEq.rfl)
      (fun i p₁ p₂ hp => ?_) aux fuel).symm
    cases i <;> cases eq_of_heq hp <;> cases p₁ <;>
      first | exact reindexDest_toEnv_heq e hsig | exact reindexDest_toNode_heq e hsig rfl HEq.rfl
  rw [heq P₂, heq P₁]
  exact eval_run_plugSystem_single_of_kernel ctx K hInit hStep aux fuel

variable {I : Type} [DecidableEq I] {n : ℕ} {SubIn SubOut BackQ BackR AdvQ AdvR : Type}

/-- Exact `run` agreement at every fuel between `ucProtoComp (F.multiSessionProtocol I) κ C` and
`ucProtoComp (F.multiSession I).toProtocol κ C` against arbitrary native push adversaries and
environments and any `[DecidableEq I]`. -/
theorem eval_run_execSystem_ucProtoComp_multiSessionProtocol
    (F : UC.IdealFunctionality n SubIn SubOut BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n (UC.SubSessionInput I SubIn) SubOut
      (UC.SubSessionBackdoor I BackQ) BackR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n (UC.SubSessionInput I SubIn) SubOut AdvQ AdvR))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem (ucProtoComp (F.multiSessionProtocol I) κ C) A Z) aux fuel).eval =
      (run (execSystem (ucProtoComp (F.multiSession I).toProtocol κ C) A Z) aux fuel).eval := by
  let mkS : (I → Option F.State) → UC.MultiSessionState n I F.State := UC.MultiSessionState.mk κ C
  have hmap : ∀ q s, (((F.multiSession I).toProtocol κ C).handle q).run (mkS s) =
      Prod.map id mkS <$> ((F.multiSessionProtocol I κ C).handle q).run s := fun q s => by
    rcases q with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, bq⟩ <;>
      dsimp only [UC.IdealFunctionality.multiSession, UC.IdealFunctionality.multiSessionProtocol,
        UC.IdealFunctionality.toProtocol, UC.lazySessionStep, StateT.run, mkS, id_eq] <;>
      rw [← ProbOracleComp.sample_map] <;> cases s sid <;> simp [map_bind]
  have hcr := UC.handle_corruptRouter_map_state C ((F.multiSession I).toProtocol κ C)
    (F.multiSessionProtocol I κ C) mkS hmap
  refine (eval_run_execSystem_of_kernel A Z (fun s => PMF.pure (mkS s))
    (by simp [ucProtoComp, UC.IdealFunctionality.multiSession,
      UC.IdealFunctionality.multiSessionProtocol, UC.IdealFunctionality.toProtocol, mkS])
    (fun inp s => (PMF.pure_bind _ _).trans ?_) aux fuel).symm
  have hcm := fun q => (congrArg (fun c => (Machine.closeProgram c).eval) (hcr q s)).trans
    ((congrArg ProbComp.eval (Machine.closeProgram_map _ _)).trans (ProbComp.eval_map _ _))
  rcases inp with ⟨_ | _, q⟩
  · rcases q with ⟨i, req⟩
    simp only [ucProtoComp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact (congrArg (fun μ : PMF _ => μ.bind _) (hcm (.inl (i, req)))).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (PMF.pure_map _ _).symm)))
  · simp only [ucProtoComp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    exact (congrArg (fun μ : PMF _ => μ.bind _) (hcm (.inr q))).trans
      ((PMF.bind_map ..).trans (congrArg _ (funext fun _ => (PMF.pure_map _ _).symm)))

private theorem close_bp {σ α β γ : Type} (g : α → β) (k : β → γ)
    (m : StateT σ (ProbOracleComp OracleSpec.empty) α) (c : ProbComp (α × σ)) (x : σ)
    (hm : m.run x = ProbOracleComp.sample c) :
    (Machine.closeProgram ((g <$> m).run x) >>= fun y => pure (k y.1, y.2)).eval =
      c.eval.map fun y => (k (g y.1), y.2) := by
  rw [StateT.run_map, Machine.closeProgram_map, hm, Machine.closeProgram_sample,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun _ => ProbComp.eval_pure _)

private theorem eval_lazyStep_pure {S : Type} (init : ProbComp S) (i : I) (t : I → Option S) :
    (lazySessionStep init (pure ()) i t id).eval = (ensureSlot init i t).map ((), ·) := by
  cases h : t i with
  | none => simp [lazySessionStep, ensureSlot, h, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  | some v => simp [lazySessionStep, ensureSlot, h,
      show Function.update t i (some v) = t from h ▸ Function.update_eq_self _ t]

private theorem untag_emit {α : Type} (P : PushComponent (ucProtoSig n SubIn SubOut BackQ BackR))
    (inp : PortInput _) {q} (hq : ucMultiSessionInputEquiv I n SubIn SubOut BackQ BackR inp = q)
    (f : StateT P.State ProbComp α) (o : PushProtoOut) (g : α → _)
    (hF : ∀ st, (P.handle ⟨q.1, q.2.payload⟩ st).eval =
      (f.run st).eval.map fun y => (.emit o (g y.1), y.2)) (t : I → Option P.State) :
    ((ucUntagJointProto (pushMultiSession I P)).handle inp ⟨t, ∅⟩).eval =
      (lazySessionStep P.init f q.2.ssid t id).eval.map fun y => (.emit o (g y.1), ⟨y.2, ∅⟩) := by
  dsimp only [ucUntagJointProto]
  rw [hq]
  cases ht : t q.2.ssid <;> simp only [pushMultiSession, Finset.notMem_empty, ↓reduceIte,
    lazySessionStep, ht, id_eq, StateT.run, hF, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  · exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => by cases o <;> rfl))
  · exact congrArg _ (funext fun _ => by cases o <;> rfl)

private def rejTag (C : Finset (Fin n)) : PortInput (ucProtoSig n (SubSessionInput I SubIn)
    SubOut (SubSessionBackdoor I BackQ) BackR) → Option I
  | ⟨.partyQuery, (i, r)⟩ => if i ∈ C then some r.ssid else none
  | ⟨.netQuery, .inl (i, r)⟩ => if i ∈ C then none else some r.ssid | _ => none

/-- **Pull-to-push `F̂` compatibility (arbitrary native `A, Z`, every `fuel`, arbitrary
`[DecidableEq I]`)**: wrapping `pushMultiSession I (ucProtoComp F.toProtocol κ C)` in
`ucUntagJointProto` yields the exact same `run` distribution as
`ucProtoComp (F.multiSession I).toProtocol κ C` (and hence, at `ucAdvComp`/`ucEnvComp`, as
`ucTypedPushSystem (F.multiSession I).toProtocol A C Z κ`). -/
theorem eval_run_execSystem_ucUntagJointProto_pushMultiSession
    (F : UC.IdealFunctionality n SubIn SubOut BackQ BackR) (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (ucAdvSig n (UC.SubSessionInput I SubIn) SubOut
      (UC.SubSessionBackdoor I BackQ) BackR AdvQ AdvR))
    (Z : EnvComponent (ucEnvSig n (UC.SubSessionInput I SubIn) SubOut AdvQ AdvR))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem (ucUntagJointProto (pushMultiSession I (ucProtoComp F.toProtocol κ C))) A Z)
        aux fuel).eval =
      (run (execSystem (ucProtoComp (F.multiSession I).toProtocol κ C) A Z) aux fuel).eval := by
  let S₀ := ucProtoSig n (SubSessionInput I SubIn) SubOut (SubSessionBackdoor I BackQ) BackR
  let P₀ := ucProtoComp (F.multiSessionProtocol I) κ C
  let uF := ucProtoComp F.toProtocol κ C
  let P₁ := ucUntagJointProto (pushMultiSession I uF)
  let ghost : PushComponent S₀ := ⟨P₀.State × List I, pure (fun _ => none, []),
    fun a ⟨s, xs⟩ => (fun y => (y.1, (y.2, (rejTag C a).elim xs (xs ++ [·])))) <$> P₀.handle a s⟩
  have h1 := eval_run_execSystem_of_kernel (P₁ := ghost) (P₂ := P₀) A Z (PMF.pure ·.1)
    (by simp [P₀, ghost, ucProtoComp, IdealFunctionality.multiSessionProtocol])
    (fun _ ⟨_, _⟩ => (PMF.pure_bind _ _).trans (by simp [ghost, pmf_norm])) aux fuel
  let K : ghost.State → PMF P₁.State := fun p => (samplePending (F.init κ C) p.2 p.1).map (⟨·, ∅⟩)
  refine (eval_run_execSystem_of_kernel (P₁ := ghost) (P₂ := P₁) A Z K
    ((ProbComp.eval_pure _).trans ((PMF.pure_map (fun x => (⟨x, ∅⟩ : P₁.State)) _).symm.trans
      ((PMF.pure_bind (_, []) K).symm.trans (congrArg (·.bind K) (ProbComp.eval_pure _).symm))))
    (fun inp ⟨s, xs⟩ => ?_) aux fuel).trans
    (h1.symm.trans (eval_run_execSystem_ucProtoComp_multiSessionProtocol F κ C A Z aux fuel))
  let q := ucMultiSessionInputEquiv I n SubIn SubOut BackQ BackR inp
  simp only [ghost, ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine (PMF.bind_map ..).trans ?_
  let G := (samplePending (F.init κ C) xs s).bind (fun t => (P₁.handle inp ⟨t, ∅⟩).eval) =
    (P₀.handle inp s).eval.bind fun y => (K (y.2, (rejTag C inp).elim xs (xs ++ [·]))).map (y.1, ·)
  have hacc {α} (f : StateT F.State ProbComp α) o (g : α → _) (ht : rejTag C inp = none)
      (hF : ∀ st, (uF.handle ⟨q.1, q.2.payload⟩ st).eval =
        (f.run st).eval.map fun y => (.emit o (g y.1), y.2))
      (hP₀ : (P₀.handle inp s).eval = (lazySessionStep (F.init κ C) f q.2.ssid s id).eval.map
        fun y => (.emit o (g y.1), y.2)) : G := by
    let w (y : α × (I → Option F.State)) : PushOutcome S₀ × P₁.State := (.emit o (g y.1), ⟨y.2, ∅⟩)
    refine (congrArg _ (funext (untag_emit uF inp rfl f o g hF))).trans
      ((PMF.map_bind _ _ w).symm.trans ((congrArg (PMF.map w)
        (samplePending_lazyStep (F.init κ C) f xs q.2.ssid s)).trans ((PMF.map_bind ..).trans ?_)))
    simp only [K, hP₀, ht, Option.elim_none]
    refine Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_)))
    exact (PMF.map_comp ..).trans (PMF.map_comp (y.1, ·) _ w).symm
  have hrej o v (ht : rejTag C inp = some q.2.ssid)
      (hF : ∀ st, (uF.handle ⟨q.1, q.2.payload⟩ st).eval = PMF.pure (.emit o v, st))
      (hP₀ : (P₀.handle inp s).eval = PMF.pure (.emit o v, s)) : G := by
    refine (congrArg _ (funext fun t => (untag_emit uF inp rfl (pure ()) o (fun _ => v)
      (fun st => (hF st).trans (by simp [StateT.run_pure])) t).trans ((congrArg (PMF.map _)
        (eval_lazyStep_pure (F.init κ C) q.2.ssid t)).trans (PMF.map_comp ..)))).trans ?_
    simp only [K, hP₀, ht, Option.elim_some, samplePending, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact Eq.symm ((PMF.pure_bind _ _).trans ((PMF.map_comp ..).trans (PMF.map_bind ..)))
  rcases inp with ⟨_ | _, req⟩
  · rcases req with ⟨i, ⟨sid, x⟩⟩
    dsimp only [P₀, uF, ucProtoComp, q, ucMultiSessionInputEquiv, Equiv.coe_fn_mk] at hacc hrej
    by_cases hi : i ∈ C
    · refine hrej .partyReply none (ite_eq_left hi) (fun _ => ?_) ?_ <;>
        rw [corruptRouter_handle_inl_of_mem C _ hi] <;> exact ProbComp.eval_pure _
    · refine hacc (F.onInput i x) .partyReply id (ite_eq_right hi) (fun _ => ?_) ?_ <;>
        rw [corruptRouter_handle_inl_of_notMem C _ hi, ← id_map (Machine.handle _ _)] <;>
        refine close_bp id _ _ _ _ ?_ <;> rfl
  · rcases req with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, bq⟩ <;>
      dsimp only [P₀, uF, ucProtoComp, q, ucMultiSessionInputEquiv, Equiv.coe_fn_mk] at hacc hrej
    · by_cases hi : i ∈ C
      · refine hacc (F.onInput i x) .netReply Sum.inl (ite_eq_left hi) (fun _ => ?_) ?_ <;>
          rw [corruptRouter_handle_inr_inl_of_mem C _ hi] <;>
          refine close_bp Sum.inl _ _ _ _ ?_ <;> rfl
      · refine hrej .netReply (.inl none) (ite_eq_right hi) (fun _ => ?_) ?_ <;>
          rw [corruptRouter_handle_inr_inl_of_notMem C _ hi] <;> exact ProbComp.eval_pure _
    · refine hacc (F.onBackdoor bq) .netReply Sum.inr rfl (fun _ => ?_) ?_ <;>
        rw [corruptRouter_handle_inr_inr] <;> refine close_bp Sum.inr _ _ _ _ ?_ <;> rfl

/-- **Pull-to-push `F̂` equivalence with `UC.exec`**: for any `[DecidableEq I]` and sufficient
scheduler fuel `ucPullBridgeFuel bZ tA ≤ fuel`, running
`ucUntagJointProto (pushMultiSession I (ucProtoComp F.toProtocol κ C))` with embedded pull
`ucAdvComp A κ C` and `ucEnvComp Z κ` matches `UC.exec (F.multiSession I).toProtocol A C Z κ z`
(via `ucTypedPushSystem`). -/
theorem eval_exec_pushMultiSession_eq_ucExec
    (F : UC.IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : UC.ExecAdversary n (UC.SubSessionInput I SubIn) SubOut
      (UC.SubSessionBackdoor I BackQ) BackR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n (UC.SubSessionInput I SubIn) SubOut AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (execSystem (ucUntagJointProto (pushMultiSession I (ucProtoComp F.toProtocol κ C)))
        (ucAdvComp A κ C) (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec (F.multiSession I).toProtocol A C Z κ z).eval := by
  rw [eval_exec, eval_run_execSystem_ucUntagJointProto_pushMultiSession, ← eval_exec]
  exact eval_exec_ucTypedPushSystem (F.multiSession I).toProtocol A C Z κ z hZ hA hfuel

variable {m : ℕ} {In Out NetQ NetR : Type}

/-- Pull-to-push lift of `UC.exec_compose_toJoint_multiSession` into `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel bZ tA ≤ fuel`, assuming only a per-activation external-query
bound `tA` on `A κ C` (via `UC.jointDemux_handle_isCostBounded`). -/
theorem eval_exec_ucTypedPushSystem_compose_toJoint
    (ρ : UC.MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : UC.IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : UC.ExecAdversary n In Out (NetQ ⊕ UC.RoutedNetQ n (UC.SubSessionInput (Fin m) SubIn)
      (UC.SubSessionBackdoor (Fin m) BackQ)) (NetR ⊕ UC.RoutedNetR SubOut BackR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (ucTypedPushSystem (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z κ)
        z fuel).eval =
      (exec (ucTypedPushSystem (UC.composeMulti ρ F.toProtocol) (UC.jointDemux A) C Z κ)
        z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel,
    eval_exec_ucTypedPushSystem _ (UC.jointDemux A) C Z κ z hZ
      (fun q => UC.jointDemux_handle_isCostBounded (hA q)) hfuel]
  exact UC.exec_compose_toJoint_multiSession ρ F A C Z κ z

/-- Reverse pull-to-push lift of `UC.exec_composeMulti_toJoint` into `ucTypedPushSystem` at
sufficient fuel `ucPullBridgeFuel bZ tA ≤ fuel`, assuming only a per-activation external-query
bound `tA` on `A κ C` (via `UC.jointMux_handle_isCostBounded`). -/
theorem eval_exec_ucTypedPushSystem_composeMulti_toJoint
    (ρ : UC.MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : UC.IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : UC.ExecAdversary n In Out (UC.MultiNetQ m NetQ (UC.RoutedNetQ n SubIn BackQ))
      (NetR ⊕ UC.RoutedNetR SubOut BackR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {bZ tA fuel : ℕ} (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hA : ∀ q s, ProbOracleComp.IsQueryBounded (((A κ C).handle q).run s) tA)
    (hfuel : ucPullBridgeFuel bZ tA ≤ fuel) :
    (exec (ucTypedPushSystem (UC.composeMulti ρ F.toProtocol) A C Z κ) z fuel).eval =
      (exec (ucTypedPushSystem (UC.compose ρ.toJoint (F.multiSession (Fin m)).toProtocol)
        (UC.jointMux A) C Z κ) z fuel).eval := by
  rw [eval_exec_ucTypedPushSystem _ A C Z κ z hZ hA hfuel,
    eval_exec_ucTypedPushSystem _ (UC.jointMux A) C Z κ z hZ
      (fun q => UC.jointMux_handle_isCostBounded (hA q)) hfuel]
  exact UC.exec_composeMulti_toJoint ρ F A C Z κ z

end PullCompat

/-! ### Section 5: Inline non-vacuity and separation witnesses -/

section Witnesses

private abbrev bitCellSig : PortSig :=
  { InPort := Unit, inMsg := fun _ => Bool, OutPort := Unit, outMsg := fun _ => Bool }

private noncomputable def bitCellComp : PushComponent bitCellSig :=
  PushComponent.ofPure Bool false fun ⟨(), b⟩ s => (.emit () s, b)

private noncomputable def bareMultiCtx (Z : EnvComponent (multiPortSig (Fin 2) bitCellSig).dual) :
    AmbientContext (multiPortSig (Fin 2) bitCellSig).dual (fun _ : Empty => bitCellSig)
      (multiPortSig (Fin 2) bitCellSig) :=
  { env := Z, outComp := Empty.elim, fromEnv := fun p => .toSub p
    fromOuter := Empty.elim, fromSub := fun q => .toEnv q }

private noncomputable def probeTwoSessionsEnv :
    EnvComponent (multiPortSig (Fin 2) bitCellSig).dual :=
  EnvComponent.ofPure Bool false fun d phase => match d, phase with
    | .start _, _ => (.emit ⟨0, ()⟩ true, false)
    | .deliver ⟨⟨0, ()⟩, _⟩, false => (.emit ⟨1, ()⟩ false, true)
    | .deliver ⟨⟨1, ()⟩, b⟩, true => (.decide b, true) | _, _ => (.decide false, phase)

private theorem eval_run_probe_par (f : ℕ) (hf : 5 ≤ f) :
    (run (plugSystem (bareMultiCtx probeTwoSessionsEnv)
      (parSessionSubSystem (Fin 2) bitCellComp)) [] f).eval = PMF.pure (some false) := by
  obtain ⟨k, rfl⟩ : ∃ k, f = k + 5 := ⟨f - 5, by omega⟩
  rw [run, ProbComp.eval_map, eval_runFull_of_pure_init _ [] (k + 5)
    ⟨false, fun | .inl o => o.elim | .inr _ => false⟩ rfl (fun | .inl o => o.elim | .inr _ => rfl),
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_of_output_isSome _ _ rfl, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem eval_run_probe_close (C : PushComponent (jointPortSig (Fin 2) bitCellSig))
    (s₀ s₁ s₂ : C.State) (h0 : C.init = pure s₀)
    (h1 : C.handle ⟨(), ⟨0, true⟩⟩ s₀ = pure (.emit () ⟨0, false⟩, s₁))
    (h2 : C.handle ⟨(), ⟨1, false⟩⟩ s₁ = pure (.emit () ⟨1, false⟩, s₂)) :
    (run ((singleSubSystem C).close ((portRouterEnvCtx
      ((bareMultiCtx probeTwoSessionsEnv).absorbEnv 1)
      (muxInputEquiv (Fin 2) bitCellSig) (muxOutputEquiv (Fin 2) bitCellSig).symm).absorbEnv 3))
      [] 5).eval = PMF.pure (some false) := by
  let Z₀ := (bareMultiCtx probeTwoSessionsEnv).absorbEnv 1
  let Z' := (portRouterEnvCtx Z₀ (muxInputEquiv (Fin 2) bitCellSig)
    (muxOutputEquiv (Fin 2) bitCellSig).symm).absorbEnv 3
  let e₀ : Z'.State := ⟨⟨false, fun o => o.elim, ∅⟩, fun _ => (), ∅⟩
  have hZ₀ : Z₀.init.eval = PMF.pure ⟨false, fun o => o.elim, ∅⟩ :=
    (ProbComp.eval_bind _ _).trans ((congrArg (fun μ : PMF _ => μ.bind _)
      (ProbComp.eval_pure false)).trans ((PMF.pure_bind _ _).trans ((ProbComp.eval_bind _ _).trans
      ((congrArg (fun μ : PMF _ => μ.bind _)
        ((ProbComp.eval_pi_congr fun k => ((FinEnum.equiv (α := Empty)).symm k).elim).trans
          (ProbComp.eval_pi_pure fun k => ((FinEnum.equiv (α := Empty)).symm k).elim))).trans
        ((PMF.pure_bind _ _).trans ((ProbComp.eval_pure _).trans (congrArg PMF.pure
          (congrArg (fun n => AbsorbState.mk (ctx := bareMultiCtx probeTwoSessionsEnv) false n ∅)
            (funext fun o : Empty => o.elim)))))))))
  have hZ : Z'.init.eval = PMF.pure e₀ :=
    (ProbComp.eval_bind _ _).trans ((congrArg (fun μ : PMF _ => μ.bind _) hZ₀).trans
      ((PMF.pure_bind _ _).trans ((ProbComp.eval_bind _ _).trans ((congrArg (fun μ : PMF _ =>
        μ.bind _) (ProbComp.eval_pi_pure fun _ => ())).trans
        ((PMF.pure_bind _ _).trans (ProbComp.eval_pure _))))))
  have hInit : (initSystem ((singleSubSystem C).close Z')).eval = PMF.pure ⟨e₀, fun _ => s₀⟩ := by
    rw [eval_initSystem]
    exact (congrArg (fun μ : PMF _ => μ.bind _) hZ).trans ((PMF.pure_bind _ _).trans
      ((congrArg (PMF.map _) ((ProbComp.eval_pi_congr fun _ => congrArg ProbComp.eval h0).trans
        (ProbComp.eval_pi_pure _))).trans (PMF.pure_map _ _)))
  rw [eval_run, hInit, PMF.pure_bind, runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) h1,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) h2,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- Positive non-vacuity witness: `bareMultiCtx probeTwoSessionsEnv` satisfies `OuterExitsWithin` at
`k_out = 1`, `pushMultiSession` isolates session `0` from session `1`, and a distinct packed-pair
joint-state realization (`State := Bool × Bool`) achieves `0` advantage directly through
`advantage_plugSystem_pushJointMux_le`. -/
private example :
    let packed : PushComponent (jointPortSig (Fin 2) bitCellSig) :=
      PushComponent.ofPure (Bool × Bool) (false, false) fun ⟨(), ⟨sid, b⟩⟩ (s0, s1) =>
        if sid = 0 then (.emit () ⟨0, s0⟩, (b, s1)) else (.emit () ⟨1, s1⟩, (s0, b))
    let ctx := bareMultiCtx probeTwoSessionsEnv
    (exec (plugSystem ctx ((pushJointMux (Fin 2) bitCellSig).plugSub
        (singleSubSystem (pushMultiSession (Fin 2) bitCellComp)))) [] 15).eval = PMF.pure false ∧
    Game.advantage
      (typedPushGame (plugSystem ctx ((pushJointMux (Fin 2) bitCellSig).plugSub
        (singleSubSystem packed))) [] 15)
      (typedPushGame (plugSystem ctx (parSessionSubSystem (Fin 2) bitCellComp)) [] 15) = 0 := by
  intro packed ctx
  have hOuter : ctx.OuterExitsWithin (fun _ => True) 1 := ⟨fun _ _ => trivial, fun d _ _ r hr => by
    have hd : ctx.deliveryToken d = .env d := by rcases d with _ | ⟨_, _⟩ | _ <;> rfl
    rw [hd, AmbientContext.runOuterBurst, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨⟨out, _⟩, _, hc⟩
    cases out with
    | emit p _ =>
      exact ((PMF.mem_support_pure_iff _ _).mp (by
        simpa only [show ctx.fromEnv p = .toSub p rfl from rfl, ProbComp.eval_pure]
          using hc)).symm ▸ trivial
    | decide _ => exact ((PMF.mem_support_pure_iff _ _).mp
        (by simpa only [ProbComp.eval_pure] using hc)).symm ▸ trivial⟩
  have hpar := eval_run_probe_par 5 le_rfl
  have hpk := eval_run_probe_close packed (false, false) (true, false) (true, false) rfl rfl rfl
  have htr := eval_run_probe_close (pushMultiSession (Fin 2) bitCellComp) _ _ _ rfl rfl rfl
  have hadv := advantage_plugSystem_pushJointMux_le ctx bitCellComp (singleSubSystem packed)
    hOuter [] 5 (f₁ := 15) (f₂ := 15) le_rfl le_rfl
  refine ⟨by rw [eval_exec_plugSystem_pushJointMux_eq ctx bitCellComp [] (f_par := 5)
      (by simp [ctx, hpar]) (by omega), eval_exec, hpar, PMF.pure_map, Option.getD_some],
    le_antisymm (hadv.trans ?_) zero_le⟩
  dsimp only [subSystemGame, typedPushGame, ctx]
  simp [eval_exec, Game.succProbability, eval_typedPushTimeoutGame_true, hpk, htr]

/-- Per-session halt-isolation witness: halting session `0` leaves session `1` alive in
`pushMultiSession (Fin 2)`, while a subsequent query to session `0` resumes without emitting. -/
private example :
    let haltOrEcho : PushComponent bitCellSig :=
      PushComponent.stateless fun ⟨(), b⟩ => if b = true then .emit () true else .halt
    let Z : EnvComponent (jointPortSig (Fin 2) bitCellSig).dual :=
      EnvComponent.ofPure ℕ 0 fun d k => match d, k with
        | .start _, _ => (.emit () ⟨0, false⟩, 1)
        | .resume, 1 => (.emit () ⟨0, true⟩, 2)
        | .resume, 2 => (.emit () ⟨1, true⟩, 3)
        | .deliver ⟨(), m⟩, 3 => (.decide (m.ssid == 1 && m.payload), 4)
        | _, _ => (.decide false, 4)
    (run ((singleSubSystem (pushMultiSession (Fin 2) haltOrEcho)).close Z) [] 7).eval =
      PMF.pure (some true) := by
  intro haltOrEcho Z
  rw [run, ProbComp.eval_map, eval_runFull_of_pure_init
    ((singleSubSystem (pushMultiSession (Fin 2) haltOrEcho)).close Z) [] 7
    ⟨(0 : ℕ), fun _ => ⟨fun _ => none, ∅⟩⟩ rfl (fun _ => rfl),
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl,
    runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
  rfl

/-- Negative separation (cross-session tag collision): a broken joint-state component that shares
one `Bool` cell across all `ssid : Fin 2` is distinguished from `parSessionSubSystem (Fin 2)` with
advantage `1`. -/
private example :
    let colliding : PushComponent (jointPortSig (Fin 2) bitCellSig) :=
      PushComponent.ofPure Bool false fun ⟨(), ⟨sid, b⟩⟩ s => (.emit () ⟨sid, s⟩, b)
    let ctx := bareMultiCtx probeTwoSessionsEnv
    Game.advantage
      (typedPushGame (plugSystem ctx ((pushJointMux (Fin 2) bitCellSig).plugSub
        (singleSubSystem colliding))) [] 9)
      (typedPushGame (plugSystem ctx (parSessionSubSystem (Fin 2) bitCellComp)) [] 9) = 1 := by
  intro colliding ctx
  have hbad : (run (plugSystem ctx ((pushJointMux (Fin 2) bitCellSig).plugSub
      (singleSubSystem colliding))) [] 9).eval = PMF.pure (some true) := by
    rw [run, ProbComp.eval_map, eval_runFull_of_pure_init _ [] 9
      ⟨false, fun | .inl o => o.elim | .inr (.inl ()) => () | .inr (.inr ()) => false⟩
      rfl (fun | .inl o => o.elim | .inr (.inl ()) | .inr (.inr ()) => rfl)]
    rw [runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  rw [← NNReal.coe_inj, Game.coe_advantage]
  simp [ctx, Game.coe_succProbability, eval_typedPushGame_true, hbad,
    eval_run_probe_par 9 (by omega)]

/-- Negative separation (fuel threshold): a one-query run of `parSessionSubSystem` finishes with
`some true` at `fuel = 3`, while the `pushJointMux`-wrapped `pushMultiSession` is still `none` at
`fuel = 4` (so `exec` returns `false`, advantage `1`) and decides `some true` at `fuel = 5`
(showing the router hop overhead is real and `f_par * 3 = 9` is sufficient, not a minimum). -/
private example :
    let Z : EnvComponent (multiPortSig (Fin 2) bitCellSig).dual := EnvComponent.stateless fun
      | .start _ => .emit ⟨0, ()⟩ true | .deliver _ => .decide true | .resume => .decide false
    let sPar := plugSystem (bareMultiCtx Z) (parSessionSubSystem (Fin 2) bitCellComp)
    let sMux := plugSystem (bareMultiCtx Z) ((pushJointMux (Fin 2) bitCellSig).plugSub
      (singleSubSystem (pushMultiSession (Fin 2) bitCellComp)))
    (run sPar [] 3).eval = PMF.pure (some true) ∧ (run sMux [] 4).eval = PMF.pure none ∧
      (run sMux [] 5).eval = PMF.pure (some true) := by
  intro Z sPar sMux
  let st₀ : SystemState sMux :=
    ⟨(), fun | .inl o => o.elim | .inr (.inl ()) => () | .inr (.inr ()) => ⟨fun _ => none, ∅⟩⟩
  obtain ⟨ts, st, hk, ho, ht⟩ : ∃ ts st,
      (∀ k, (run sMux [] (k + 4)).eval = (runFrom sMux k ts st).eval.map (·.1.output)) ∧
      ts.output = none ∧ ts.token = .env (.deliver ⟨⟨0, ()⟩, false⟩) := ⟨_, _, fun k => by
      rw [run, ProbComp.eval_map, eval_runFull_of_pure_init sMux [] (k + 4) st₀ rfl
        (fun | .inl o => o.elim | .inr (.inl ()) | .inr (.inr ()) => rfl),
        runFrom_succ_env_of_pure _ _ rfl rfl rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
        runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl], rfl, rfl⟩
  refine ⟨?_, by rw [show 4 = 0 + 4 from rfl, hk 0, runFrom_zero, ProbComp.eval_pure,
      PMF.pure_map, ho], ?_⟩
  · rw [run, ProbComp.eval_map, eval_runFull_of_pure_init sPar [] 3
      ⟨(), fun | .inl o => o.elim | .inr _ => false⟩ rfl (fun | .inl o => o.elim | .inr _ => rfl),
      runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rw [show 5 = 1 + 4 from rfl, hk 1, runFrom_succ_env_of_pure _ _ ho ht rfl,
      runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
