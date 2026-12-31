/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.PullBridgeConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Party-Port-Only Environments in `UC.TypedPush`

An environment that queries only the party port never hands the token to the adversary. Its push run
therefore does not depend on the adversary component at all, and the pull-to-push correspondence
holds against every native `PushComponent`, not only against embedded pull adversaries
`ucAdvComp A κ C` with an external-query bound. This is the natural tool for separations: a
distinguishing environment that uses only the party port defeats every native push simulator.

The results are original library infrastructure (no cited theorem) for the statically typed
three-role runtime of `CslibFrontier/Crypto/Protocols/UC/TypedPush/ThreeRole.lean`. The environment
is still an embedded pull environment `ucEnvComp Z κ`, and no equivalence with interactive Turing
machine UC is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_of_liftParty`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_execSystem_of_liftParty`: cross-port form for
  environments lifted from a common `UC.partySpec` program via `UC.liftParty`, equating the push run
  against any native adversary component over `(AdvQ, AdvR)` with `UC.exec π A C Z'` for any pull
  adversary `A` over any `(AdvQ', AdvR')` (for instance `(Unit, Unit)`, so `AdvR` need not be
  nonempty) once `ucPullBridgeFuel b 0 = 2 * b + 1` steps are available.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_of_partyOnly`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_execSystem_of_partyOnly`: same-port
  `ProbOracleComp.QueriesSatisfy` form, derived by stripping the unused adversary port into
  `UC.partySpec`.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_party_eq_none`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_execSystem_party_party_eq_none`: an environment that
  opens with one (respectively two) party queries is undecided at every smaller step budget, so the
  threshold is tight for one-query and two-query environments.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Probability

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}

private theorem liftParty_sample_bind {α : Type} (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp (UC.partySpec n In Out) α) :
    UC.liftParty (NetQ := AdvQ) (NetR := AdvR)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) fun a => UC.liftParty (cont a) := by
  simp only [PFunctor.FreeM.bind_eq_bind, UC.liftParty, OracleComp.interpret_bind,
    OracleComp.interpret_query]

private theorem liftParty_party_bind {α : Type} (i : Fin n) (x : In)
    (cont : Option Out → ProbOracleComp (UC.partySpec n In Out) α) :
    UC.liftParty (NetQ := AdvQ) (NetR := AdvR)
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (i, x))) cont) =
      PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x))))
        fun o => UC.liftParty (cont o) := by
  simp only [PFunctor.FreeM.bind_eq_bind, UC.liftParty, OracleComp.interpret_bind,
    OracleComp.interpret_query]
  rfl

private def stripAdvPort {α : Type} :
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) α) →
    ProbOracleComp.QueriesSatisfy (fun q => q.isLeft) prog →
    ProbOracleComp (UC.partySpec n In Out) α
  | .pure a, _ => .pure a
  | .liftBind (.inl k) cont, h =>
    .liftBind (.inl k) fun a =>
      stripAdvPort (cont a) ((OracleComp.QueriesSatisfy.liftBind_iff.mp h).2 a)
  | .liftBind (.inr (.inl p)) cont, h =>
    .liftBind (.inr p) fun o =>
      stripAdvPort (cont o) ((OracleComp.QueriesSatisfy.liftBind_iff.mp h).2 o)
  | .liftBind (.inr (.inr _)) _, h =>
    absurd (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1 (by simp)

private theorem liftParty_stripAdvPort {α : Type}
    (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) α)
    (h : ProbOracleComp.QueriesSatisfy (fun q => q.isLeft) prog) :
    UC.liftParty (stripAdvPort prog h) = prog := by
  induction prog with
  | pure _ => rfl
  | liftBind u cont ih =>
    have h' := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    rcases u with k | ⟨i, x⟩ | q
    · change UC.liftParty (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) _) = _
      rw [liftParty_sample_bind]
      exact congrArg _ (funext fun a => ih a (h'.2 a))
    · change UC.liftParty (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (i, x))) _) = _
      rw [liftParty_party_bind]
      exact congrArg _ (funext fun o => ih o (h'.2 o))
    · exact absurd h'.1 (by simp)

section EnvStep

variable (π : UC.Protocol n In Out NetQ NetR)
  (S : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
  (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ)

private abbrev nativeSystem :=
  execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)

private abbrev NativeSched (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) : Type :=
  SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)

private abbrev nativeState (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sS : S.State)
    (sP : (π κ C).State) : SystemState (nativeSystem π S C Z κ) where
  env := sE
  node i := PushRole.casesOn i sS sP

private theorem nativeState_updateProto (sE : Option (UCEnvCont n In Out AdvQ AdvR)) (sS : S.State)
    (sP : (π κ C).State) (sP' : (UC.corruptRouter C (π κ C)).State) :
    (nativeState π S C Z κ sE sS sP).updateNode .proto sP' = nativeState π S C Z κ sE sS sP' :=
  congrArg (SystemState.mk (S := nativeSystem π S C Z κ) sE)
    (funext fun | .adv => rfl | .proto => rfl)

private theorem nativeSystem_handle_party (i : Fin n) (x : In) (sP : (π κ C).State) :
    ((nativeSystem π S C Z κ).comp .proto).handle ⟨.partyQuery, (i, x)⟩ sP =
      (fun y => (PushOutcome.emit PushProtoOut.partyReply y.1, y.2)) <$>
        Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) := by
  simp only [nativeSystem, execSystem, ucProtoComp, bind_pure_comp]
  rfl

private def envRun (f : ℕ) (ts : NativeSched n In Out NetQ NetR AdvQ AdvR) (sS : S.State)
    (sP : (π κ C).State) (prog : ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool) :
    ProbComp (Option Bool) :=
  (fun x => x.1.output) <$> ((ucEnvAction <$> UC.advance prog) >>= fun x =>
    runFrom (nativeSystem π S C Z κ) f (ts.stepEnv (ucWiring n In Out NetQ NetR AdvQ AdvR) x.1)
      (nativeState π S C Z κ x.2 sS sP))

variable (sS : S.State) (sP : (π κ C).State)

private theorem envRun_party_step {ts : NativeSched n In Out NetQ NetR AdvQ AdvR} (f : ℕ)
    (i : Fin n) (x : In)
    (cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    let W := ucWiring n In Out NetQ NetR AdvQ AdvR
    envRun π S C Z κ (f + 1) ts sS sP
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont) =
      Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl (i, x))).run sP) >>=
        fun y => (fun x => x.1.output) <$> runFrom (nativeSystem π S C Z κ) f
          ((ts.stepEnv W (.emit .partyQuery (i, x))).stepNode W .proto (.emit .partyReply y.1))
          (nativeState π S C Z κ (some ⟨.inl (i, x), cont⟩) sS y.2) := by
  intro W
  rw [envRun, UC.advance_query]
  simp only [map_pure, pure_bind, ucEnvAction]
  rw [runFrom_succ_node (nativeSystem π S C Z κ) f
    (ts := ts.stepEnv W (.emit .partyQuery (i, x))) (i := .proto)
    (input := ⟨.partyQuery, (i, x)⟩) ho rfl (by simp [hh])]
  refine (congrArg (Functor.map (SchedulerState.output ∘ Prod.fst)) ((congrArg (· >>= _)
    (nativeSystem_handle_party π S C Z κ i x sP)).trans (bind_map_left ..))).trans ?_
  rw [map_bind]
  refine bind_congr fun y => ?_
  rw [nativeState_updateProto π S C Z κ _ sS sP y.2]
  rfl

private theorem envRun_liftParty_eq_closeProgram {AdvQ' AdvR' : Type}
    {ts : NativeSched n In Out NetQ NetR AdvQ AdvR}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ' AdvR')
    (sA : (A κ C).State) (prog : ProbOracleComp (UC.partySpec n In Out) Bool) {b f : ℕ}
    (hb : ProbOracleComp.IsQueryBounded (UC.liftParty (NetQ := AdvQ) (NetR := AdvR) prog) b)
    (ho : ts.output = none) (hh : ts.halted = ∅) (hf : 2 * b ≤ f) :
    envRun π S C Z κ f ts sS sP (UC.liftParty prog) = (some ∘ Prod.fst) <$>
      Machine.closeProgram ((UC.execMachine π A κ C).runFrom (UC.liftParty prog) (sA, sP)) := by
  let W := ucWiring n In Out NetQ NetR AdvQ AdvR
  induction prog using OracleComp.induction generalizing b f ts sP with
  | pure a =>
    rw [UC.liftParty_pure, UC.liftParty_pure, envRun, UC.advance_pure, map_pure, pure_bind]
    simp only [ucEnvAction]
    rw [runFrom_of_output_isSome _ f (by simp)]
    rfl
  | query_bind u cont ih =>
    rcases u with k | ⟨i, x⟩
    · rw [liftParty_sample_bind] at hb
      rw [liftParty_sample_bind (AdvQ := AdvQ), liftParty_sample_bind (AdvQ := AdvQ')]
      obtain ⟨_, hcontB⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
      rw [← Machine.closeProgram_map,
        UC.machine_runFrom_sample (UC.execMachine π A κ C) k _ (sA, sP),
        show envRun π S C Z κ f ts sS sP
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) fun a => UC.liftParty (cont a)) =
              ProbComp.unifFin k >>= fun a =>
                envRun π S C Z κ f ts sS sP (UC.liftParty (cont a)) by
          simp only [envRun, map_bind]
          rfl]
      uc_norm
      exact bind_congr fun a => ih a sP (hcontB a) ho hh hf
    · rw [liftParty_party_bind] at hb
      rw [liftParty_party_bind (AdvQ := AdvQ), liftParty_party_bind (AdvQ := AdvQ')]
      obtain ⟨hle, hcontB⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
      simp only [Sum.elim_inr] at hle hcontB
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 + 1 := ⟨f - 2, by omega⟩
      refine (envRun_party_step π S C Z κ sS sP (f' + 1) i x _ ho hh).trans ?_
      rw [← Machine.closeProgram_map, UC.execMachine_runFrom_party, map_bind,
        Machine.closeProgram_bind]
      refine bind_congr fun y => ?_
      rw [Machine.closeProgram_map, runFrom_succ_env (nativeSystem π S C Z κ) f'
        (ts := (ts.stepEnv W (.emit .partyQuery (i, x))).stepNode W .proto (.emit .partyReply y.1))
        (d := .deliver ⟨.partyReply, y.1⟩) ho rfl]
      exact ih y.1 y.2 (hcontB y.1) ho (by simp [hh]) (by omega)

private theorem eval_envRun_party_of_lt_two {ts : NativeSched n In Out NetQ NetR AdvQ AdvR}
    {f : ℕ} (hf : f < 2) (i : Fin n) (x : In)
    (cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool)
    (ho : ts.output = none) (hh : ts.halted = ∅) :
    (envRun π S C Z κ f ts sS sP
      (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (Sum.inl (i, x)))) cont)).eval =
        PMF.pure none := by
  obtain rfl | rfl : f = 0 ∨ f = 1 := by omega
  · rw [envRun, UC.advance_query]
    simp only [map_pure, pure_bind, ucEnvAction, runFrom_zero, ProbComp.eval_pure]
    exact congrArg PMF.pure ho
  · refine (congrArg ProbComp.eval (envRun_party_step π S C Z κ sS sP 0 i x cont ho hh)).trans ?_
    simp only [runFrom_zero, map_pure, ProbComp.eval_bind, ProbComp.eval_pure]
    drop_uniform with y
    exact congrArg PMF.pure ho

end EnvStep

section Runs

variable (π : UC.Protocol n In Out NetQ NetR)
  (S : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
  (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)

private theorem eval_run_nativeSystem (f : ℕ) :
    (run (nativeSystem π S C Z κ) z (f + 1)).eval =
      S.init.eval.bind fun sS => (π κ C).init.eval.bind fun sP =>
        (envRun π S C Z κ f (SchedulerState.initial z) sS sP (Z κ z)).eval := by
  rw [eval_run, eval_initSystem_execSystem]
  refine (congrArg (PMF.bind · _) (PMF.pure_bind _ _)).trans ((PMF.bind_bind _ _ _).trans
    (congrArg S.init.eval.bind (funext fun sS => (PMF.bind_map _ _ _).trans
      (congrArg (π κ C).init.eval.bind (funext fun sP => ?_)))))
  rw [Function.comp_apply, runFrom_succ_env (nativeSystem π S C Z κ) f (d := .start z) rfl rfl,
    ← ProbComp.eval_map]
  rfl

/-- **Cross-port party-only pull-to-push correspondence:** if `Z κ z` and `Z' κ z` are both lifted
via `UC.liftParty` from the same party-port program `prog` (possibly over different adversary ports
`(AdvQ, AdvR)` and `(AdvQ', AdvR')`) and `Z κ z` makes at most `b` queries, then for every native
adversary component `S` (with no query bound) and every pull adversary `A` over `(AdvQ', AdvR')`,
the `fuel`-step push run of `Z` has the output law of `UC.exec π A C Z' κ z` once
`ucPullBridgeFuel b 0 ≤ fuel`. Choosing `(AdvQ', AdvR') = (Unit, Unit)` avoids requiring `AdvR` to
be nonempty. -/
theorem eval_run_execSystem_of_liftParty {AdvQ' AdvR' : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ' AdvR')
    (Z' : UC.Environment n In Out AdvQ' AdvR')
    {prog : ProbOracleComp (UC.partySpec n In Out) Bool}
    (hZ : Z κ z = UC.liftParty prog) (hZ' : Z' κ z = UC.liftParty prog)
    {b fuel : ℕ} (hb : ProbOracleComp.IsQueryBounded (Z κ z) b)
    (hfuel : ucPullBridgeFuel b 0 ≤ fuel) :
    (run (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec π A C Z' κ z).eval.map some := by
  simp only [ucPullBridgeFuel] at hfuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hf : 2 * b ≤ f := by omega
  obtain ⟨sA₀, -⟩ := (A κ C).init.eval.support_nonempty
  let G (sA : (A κ C).State) : PMF (Option Bool) := (π κ C).init.eval.bind fun sP =>
    ((some ∘ Prod.fst) <$> Machine.closeProgram
      ((UC.execMachine π A κ C).runFrom (Z' κ z) (sA, sP))).eval
  have hG : ∀ sS sA, ((π κ C).init.eval.bind fun sP =>
      (envRun π S C Z κ f (SchedulerState.initial z) sS sP (Z κ z)).eval) = G sA := fun sS sA =>
    congrArg (π κ C).init.eval.bind (funext fun sP => by
      rw [hZ, hZ']
      exact congrArg ProbComp.eval (envRun_liftParty_eq_closeProgram π S C Z κ sS sP A sA prog
        (hZ ▸ hb) rfl rfl hf))
  obtain ⟨sS₀, -⟩ := S.init.eval.support_nonempty
  refine (eval_run_nativeSystem π S C Z κ z f).trans ((congrArg S.init.eval.bind
    (funext fun sS => hG sS sA₀)).trans ((PMF.bind_const _ _).trans ?_))
  rw [UC.eval_exec_eq_bind_closeProgram, PMF.map_bind]
  refine ((congrArg (PMF.bind _) (funext fun sA => ?_)).trans (PMF.bind_const _ (G sA₀))).symm
  refine Eq.trans ?_ ((hG sS₀ sA).symm.trans (hG sS₀ sA₀))
  simp only [G, PMF.map_bind, ProbComp.eval_map, PMF.map_comp, Function.comp_def]

/-- `exec` form of `eval_run_execSystem_of_liftParty`: the Boolean output law of the push run of `Z`
against any native adversary component equals that of `UC.exec π A C Z' κ z` over any adversary port
`(AdvQ', AdvR')`. -/
theorem eval_exec_execSystem_of_liftParty {AdvQ' AdvR' : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ' AdvR')
    (Z' : UC.Environment n In Out AdvQ' AdvR')
    {prog : ProbOracleComp (UC.partySpec n In Out) Bool}
    (hZ : Z κ z = UC.liftParty prog) (hZ' : Z' κ z = UC.liftParty prog)
    {b fuel : ℕ} (hb : ProbOracleComp.IsQueryBounded (Z κ z) b)
    (hfuel : ucPullBridgeFuel b 0 ≤ fuel) :
    (exec (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec π A C Z' κ z).eval := by
  rw [eval_exec, eval_run_execSystem_of_liftParty π S C Z κ z A Z' hZ hZ' hb hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- **Party-port-only pull-to-push correspondence:** if `Z κ z` queries only the party port, at most
`b` times, then for every native adversary component `S`, with no query bound on it, the
`fuel`-step push run has the output law of the pull execution `UC.exec π A C Z κ z` (for any pull
adversary `A`, which such a `Z` never activates) once `ucPullBridgeFuel b 0 ≤ fuel`. -/
theorem eval_run_execSystem_of_partyOnly (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {b fuel : ℕ} (hparty : ProbOracleComp.QueriesSatisfy (fun q => q.isLeft) (Z κ z))
    (hb : ProbOracleComp.IsQueryBounded (Z κ z) b) (hfuel : ucPullBridgeFuel b 0 ≤ fuel) :
    (run (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec π A C Z κ z).eval.map some :=
  let h := (liftParty_stripAdvPort (Z κ z) hparty).symm
  eval_run_execSystem_of_liftParty π S C Z κ z A Z h h hb hfuel

/-- `exec` form of `eval_run_execSystem_of_partyOnly`: the Boolean output law of the push run
against any native adversary component equals that of `UC.exec π A C Z κ z`. -/
theorem eval_exec_execSystem_of_partyOnly (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    {b fuel : ℕ} (hparty : ProbOracleComp.QueriesSatisfy (fun q => q.isLeft) (Z κ z))
    (hb : ProbOracleComp.IsQueryBounded (Z κ z) b) (hfuel : ucPullBridgeFuel b 0 ≤ fuel) :
    (exec (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval =
      (UC.exec π A C Z κ z).eval := by
  rw [eval_exec, eval_run_execSystem_of_partyOnly π S C Z κ z A hparty hb hfuel, PMF.map_comp]
  exact PMF.map_id _

variable {Z z}

/-- An environment that opens with a party query is undecided, with probability `1`, at every step
budget below `ucPullBridgeFuel 1 0 = 3`. -/
theorem eval_run_execSystem_party_eq_none {i : Fin n} {x : In}
    {cont : Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    (hZ : Z κ z = UC.queryParty i x >>= cont) {fuel : ℕ} (hfuel : fuel < ucPullBridgeFuel 1 0) :
    (run (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval = PMF.pure none := by
  obtain _ | f := fuel
  · exact eval_run_zero _ _
  · rw [eval_run_nativeSystem, hZ]
    simp only [ucPullBridgeFuel] at hfuel
    drop_uniform with sS
    drop_uniform with sP
    exact eval_envRun_party_of_lt_two π S C Z κ sS sP (by omega) i x cont rfl rfl

/-- An environment that opens with two party queries is undecided, with probability `1`, at every
step budget below `ucPullBridgeFuel 2 0 = 5`. -/
theorem eval_run_execSystem_party_party_eq_none {i j : Fin n} {x : In} {y : Option Out → In}
    {cont : Option Out → Option Out → ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool}
    (hZ : Z κ z = UC.queryParty i x >>= fun o => UC.queryParty j (y o) >>= cont o) {fuel : ℕ}
    (hfuel : fuel < ucPullBridgeFuel 2 0) :
    (run (execSystem (ucProtoComp π κ C) S (ucEnvComp Z κ)) z fuel).eval = PMF.pure none := by
  by_cases hlt : fuel < ucPullBridgeFuel 1 0
  · exact eval_run_execSystem_party_eq_none π S C κ hZ hlt
  · simp only [ucPullBridgeFuel] at hfuel hlt
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 + 1 := ⟨fuel - 3, by omega⟩
    rw [eval_run_nativeSystem, hZ]
    drop_uniform with sS
    drop_uniform with sP
    refine (congrArg ProbComp.eval (envRun_party_step π S C Z κ sS sP (f + 1) i x
      (fun o => UC.queryParty j (y o) >>= cont o) rfl rfl)).trans ?_
    rw [ProbComp.eval_bind]
    drop_uniform with r
    rw [runFrom_succ_env (nativeSystem π S C Z κ) f (d := .deliver ⟨.partyReply, r.1⟩) rfl rfl]
    exact eval_envRun_party_of_lt_two π S C Z κ sS r.2 (by omega) j (y r.1) (cont r.1) rfl
      (by simp [SchedulerState.initial])

end Runs

end Cslib.Crypto.Protocols.UC.TypedPush
