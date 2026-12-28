/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators

/-!
# Black-Box Environment Wrapper for Single-Party (`n = 1`) `authGMWWordProtocolOfBC`

At `n = 1` and `C = ∅`, `pairCount 1 = 0`, so an honest `AuthGMWNetQ.startOpen 0 w 0` emits no
subroutine call in `authGMWWordProtocol 1 cap` while broadcasting `[true]` on slot `0` in
`authGMWWordProtocolOfBC 1 cap` (`#1212`). This module defines the black-box environment wrapper
`wrapMachine1`, which records honest `openTo w 0` votes and polls party `0`'s read-only
`queryWire w` before forwarding `startOpen 0 w 0`, proves its generic deterministic-coupling
principle `eval_wrapMachine1_eq_of_inv` (shared with the ideal-world bridge in `SimOne`), and
establishes the real-world bridge `eval_wrapReal_eq` against `absOldProto 1 cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.OldExec1`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.BCExec1`: single-party execution interfaces.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.Wrap1State`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.initWrap1`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.wrapNetCall`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.wrapOpenReady`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.wrapOuter`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.updVotes`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.wrapMachine1`: the black-box wrapper machine.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.updVotes_contains`: membership law for `updVotes`.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.eval_wrapMachine1_eq_of_inv`: conditional
  deterministic-coupling lemma for `wrapMachine1` composed with any closed `OldExec1` machine.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.eval_wrapReal_eq`: exact real-world bridge from
  `absBCProto 1 cap` to `wrapMachine1` over `absOldProto 1 cap` at `C = ∅`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState

/-- Execution oracle interface of `authGMWWordProtocol 1 cap` under `dummyAdversary`. -/
abbrev OldExec1 := execSpec 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWRealQ 1) (AuthGMWRealR 1)

/-- Execution oracle interface of `authGMWWordProtocolOfBC 1 cap` under `dummyAdversary`. -/
abbrev BCExec1 := execSpec 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1)

/-- State of `wrapMachine1`: a `Relay1State` plus the list of in-range `openTo` wire votes. -/
structure Wrap1State : Type where
  /-- Simulated `relayOne` state (broadcast slot, local view, and `zeroInit` flag). -/
  r1 : Relay1State
  /-- Wire indices voted for opening by party `0`. -/
  openVotes : List ℕ := []

/-- Initial state of `wrapMachine1 cap κ`. -/
@[expose] def initWrap1 (cap : ℕ → ℕ) (κ : ℕ) : Wrap1State :=
  { r1 := { base := { bc := MultiBCState.init (authGMWBCCap 1 cap κ) 1 ∅ } } }

/-- Forward a composed-network query on `OldExec1` and unwrap its network reply. -/
@[expose] def wrapNetCall (q : AuthGMWCompNetQ 1) : ProbOracleComp OldExec1 (AuthGMWCompNetR 1) :=
  (fun
    | .inr r => r
    | .inl _ => .inl .ack) <$> ProbOracleComp.query (spec := OldExec1) (.inr (.inr q))

/-- Wrapper counterpart of `relay1OpenReady`, polling party `0`'s read-only `queryWire w`. -/
@[expose] def wrapOpenReady (w : ℕ) (ws : Wrap1State) : ProbOracleComp OldExec1 (Option Bool) :=
  match (ws.r1.base.view 0).get (.openReady 0 w 0) with
  | some b => pure (some b)
  | none => do
    let rw ← ProbOracleComp.query (spec := OldExec1) (.inl (0, .queryWire w))
    let _ ← wrapNetCall (.outer (.startOpen 0 w 0))
    pure (if ws.r1.zeroInit && decide (rw = some .wireReady) && ws.openVotes.contains w then
      some true else none)

/-- Outer scheduling handler of `wrapMachine1`. -/
@[expose] def wrapOuter (κ c : ℕ) (q : AuthGMWBCNetQ 1) (ws : Wrap1State) :
    ProbOracleComp OldExec1 Wrap1State :=
  match q with
  | .step q =>
    match q.bcKey with
    | none =>
      match privateRead? q with
      | some _ => pure ws
      | none => do
        let _ ← wrapNetCall (.outer q)
        pure { ws with r1 := { ws.r1 with zeroInit := ws.r1.zeroInit || isInitZero q } }
    | some key =>
      if key.valid κ c = true then
        match key with
        | .openReady _ w _ =>
          (fun o => { ws with r1 := { ws.r1 with base :=
            (o.elim ws.r1.base fun b => emit κ c key b ws.r1.base) } }) <$> wrapOpenReady w ws
        | .syncChallenge _ | .syncResponse _ => pure ws
      else pure ws
  | .recv i key =>
    pure (if key.valid κ c = true then
      { ws with r1 := { ws.r1 with base := receive κ c i key ws.r1.base } } else ws)

/-- Record an in-range `openTo` vote in `wrapMachine1`'s vote log. -/
@[expose] def updVotes (c : ℕ) (x : AuthGMWInput 1) (vs : List ℕ) : List ℕ :=
  match x with
  | .openTo w _ => if w < c then w :: vs else vs
  | _ => vs

/-- Membership in `updVotes c x vs`. -/
theorem updVotes_contains (c : ℕ) (x : AuthGMWInput 1) (vs : List ℕ) (w : ℕ) :
    (updVotes c x vs).contains w =
      match x with
      | .openTo w₀ _ => if w₀ < c then decide (w = w₀) || vs.contains w else vs.contains w
      | _ => vs.contains w := by
  cases x with
  | openTo w₀ _ =>
    dsimp only [updVotes]
    split_ifs <;> simp
  | _ => rfl

/-- Black-box single-party environment wrapper lifting `OldExec1` to `BCExec1` at `C = ∅`. -/
@[expose] def wrapMachine1 (cap : ℕ → ℕ) (κ : ℕ) : Machine OldExec1 BCExec1 where
  State := Wrap1State
  init := pure (initWrap1 cap κ)
  handle
    | .inl (i, x) => fun ws => do
      let r ← ProbOracleComp.query (spec := OldExec1) (.inl (i, x))
      pure (r, { ws with openVotes := updVotes (cap κ) x ws.openVotes })
    | .inr (.inl _) => fun ws => pure (.inl none, ws)
    | .inr (.inr (.outer q)) => fun ws =>
      (fun ws' => (.inr (.inl .ack), ws')) <$> wrapOuter κ (cap κ) q ws
    | .inr (.inr (.sub j q)) => fun ws =>
      Fin.cases (motive := fun j => RoutedNetQ 1 (AuthGMWBCSubIn 1 j) (AuthGMWBCSubBackQ 1 j) →
          ProbOracleComp OldExec1 (AuthGMWBCRealR 1 × Wrap1State))
        (fun q₀ =>
          let res := relayBroadcast ∅ q₀ ws.r1.base
          pure (.inr (.inr ⟨0, res.1⟩), { ws with r1 := { ws.r1 with base := res.2 } }))
        (fun j' q' =>
          (fun r => (.inr (.inr ⟨j'.succ, replySub j' r⟩), ws)) <$> wrapNetCall (.sub j' q'))
        j q

/-! ### Generic deterministic coupling for `wrapMachine1` -/

private theorem closeEval_comp_map {α R S₁ : Type} (M : Machine OracleSpec.empty OldExec1)
    (g : α → R × S₁) (p : ProbOracleComp OldExec1 α) (t : M.State) :
    Machine.closeEval (Equiv.prodAssoc R S₁ M.State <$> M.runFrom (g <$> p) t) =
      (Machine.closeEval (M.runFrom p t)).map fun y => ((g y.1).1, ((g y.1).2, y.2)) :=
  (Machine.closeEval_map _ _).trans
    ((congrArg (PMF.map _) (Machine.closeEval_runFrom_map M g p t)).trans (PMF.map_comp _ _ _))

private theorem closeEval_comp_pure {R S₁ : Type} (M : Machine OracleSpec.empty OldExec1)
    (r : R) (s₁ : S₁) (t : M.State) :
    Machine.closeEval (Equiv.prodAssoc R S₁ M.State <$> M.runFrom (pure (r, s₁)) t) =
      PMF.pure (r, (s₁, t)) :=
  (Machine.closeEval_map _ _).trans
    ((congrArg (PMF.map _) (Machine.closeEval_pure _)).trans (PMF.pure_map _ _))

private theorem closeEval_wrap_party (cap : ℕ → ℕ) (κ : ℕ) (M : Machine OracleSpec.empty OldExec1)
    (x : AuthGMWInput 1) (ws : Wrap1State) (t : M.State) :
    Machine.closeEval ((((wrapMachine1 cap κ).comp M).handle (.inl (0, x))).run (ws, t)) =
      (Machine.closeEval ((M.handle (.inl (0, x))).run t)).map
        fun y => (y.1, ({ ws with openVotes := updVotes (cap κ) x ws.openVotes }, y.2)) := by
  dsimp only [Machine.comp, wrapMachine1, StateT.run]
  rw [bind_pure_comp]
  exact (closeEval_comp_map M
    (fun r => (r, { ws with openVotes := updVotes (cap κ) x ws.openVotes })) _ t).trans
    (congrArg (PMF.map _) (congrArg Machine.closeEval (Machine.runFrom_query M (.inl (0, x)) t)))

/-- Conditional deterministic-coupling helper comparing a closed `BCExec1` machine `M₁` against
`(wrapMachine1 cap κ).comp M` along a caller-supplied state projection `f` and invariant `Inv`
(assuming `Inv` holds at `initWrap1 cap κ` and is preserved by each activation; discharged at both
call sites `eval_wrapReal_eq` and `SimOne`). -/
theorem eval_wrapMachine1_eq_of_inv (cap : ℕ → ℕ) (κ : ℕ)
    (M₁ : Machine OracleSpec.empty BCExec1) (M : Machine OracleSpec.empty OldExec1)
    (Inv : Wrap1State → M.State → Prop) (f : Wrap1State → M.State → M₁.State)
    (hinit : M₁.init.eval = M.init.eval.map (f (initWrap1 cap κ)))
    (hinv₀ : ∀ t ∈ M.init.eval.support, Inv (initWrap1 cap κ) t)
    (hparty : ∀ x ws t, Inv ws t →
      let ws' := { ws with openVotes := updVotes (cap κ) x ws.openVotes }
      Machine.closeEval ((M₁.handle (.inl (0, x))).run (f ws t)) =
        (Machine.closeEval ((M.handle (.inl (0, x))).run t)).map (fun y => (y.1, f ws' y.2)) ∧
      ∀ y ∈ (Machine.closeEval ((M.handle (.inl (0, x))).run t)).support, Inv ws' y.2)
    (hcorrupt : ∀ i x ws t, Inv ws t →
      Machine.closeEval ((M₁.handle (.inr (.inl (i, x)))).run (f ws t)) =
        PMF.pure (.inl none, f ws t))
    (houter : ∀ q ws t, Inv ws t →
      Machine.closeEval ((M₁.handle (.inr (.inr (.outer q)))).run (f ws t)) =
        (Machine.closeEval (M.runFrom (wrapOuter κ (cap κ) q ws) t)).map
          (fun y => (.inr (.inl .ack), f y.1 y.2)) ∧
      ∀ y ∈ (Machine.closeEval (M.runFrom (wrapOuter κ (cap κ) q ws) t)).support, Inv y.1 y.2)
    (hsub0 : ∀ q ws t, Inv ws t →
      let res := relayBroadcast ∅ q ws.r1.base
      let ws' := { ws with r1 := { ws.r1 with base := res.2 } }
      Machine.closeEval ((M₁.handle (.inr (.inr (.sub 0 q)))).run (f ws t)) =
        PMF.pure (.inr (.inr ⟨0, res.1⟩), f ws' t) ∧ Inv ws' t)
    (hsubS : ∀ j q ws t, Inv ws t →
      Machine.closeEval ((M₁.handle (.inr (.inr (.sub j.succ q)))).run (f ws t)) =
        (Machine.closeEval (M.runFrom (wrapNetCall (.sub j q)) t)).map
          (fun y => (.inr (.inr ⟨j.succ, replySub j y.1⟩), f ws y.2)) ∧
      ∀ y ∈ (Machine.closeEval (M.runFrom (wrapNetCall (.sub j q)) t)).support, Inv ws y.2)
    (prog : ProbOracleComp BCExec1 Bool) :
    (M₁.run prog).eval = (((wrapMachine1 cap κ).comp M).run prog).eval := by
  let M₂ := (wrapMachine1 cap κ).comp M
  let F : M₂.State → M₁.State := fun s => f s.1 s.2
  have hmatch : ∀ {α R : Type} {p₁ : PMF (R × M₁.State)} {p₂ : PMF (R × M₂.State)} {d : PMF α}
      {g : α → R × M₂.State}, p₂ = d.map g → p₁ = d.map (fun a => ((g a).1, F (g a).2)) →
      (∀ a ∈ d.support, Inv (g a).2.1 (g a).2.2) →
      p₁ = p₂.map (fun y => (y.1, F y.2)) ∧ ∀ y ∈ p₂.support, Inv y.2.1 y.2.2 := by
    intro _ R _ _ _ _ h2 h1 hi
    let liftF : R × M₂.State → R × M₁.State := fun y => (y.1, F y.2)
    refine ⟨h1.trans ((congrArg (PMF.map liftF) h2).trans (PMF.map_comp _ _ liftF)).symm,
      fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (h2 ▸ hy)
    exact hi a ha
  have hstep : ∀ q (s : M₂.State), Inv s.1 s.2 →
      Machine.closeEval ((M₁.handle q).run (F s)) =
        (Machine.closeEval ((M₂.handle q).run s)).map (fun y => (y.1, F y.2)) ∧
      ∀ y ∈ (Machine.closeEval ((M₂.handle q).run s)).support, Inv y.2.1 y.2.2 := by
    rintro (⟨i, x⟩ | (⟨i, x⟩ | (q | ⟨j, q⟩))) ⟨ws, t⟩ h
    · rw [Subsingleton.elim i 0]
      exact hmatch (closeEval_wrap_party cap κ M x ws t) (hparty x ws t h).1 (hparty x ws t h).2
    · exact hmatch (d := PMF.pure ()) (g := fun _ => (.inl none, (ws, t)))
        ((closeEval_comp_pure M _ _ t).trans
          (PMF.pure_map (fun _ : Unit => ((.inl none : AuthGMWBCRealR 1), (ws, t))) ()).symm)
        ((hcorrupt i x ws t h).trans
          (PMF.pure_map (fun _ : Unit => ((.inl none : AuthGMWBCRealR 1), f ws t)) ()).symm)
        fun _ _ => h
    · exact hmatch (closeEval_comp_map M
        (fun ws' : Wrap1State => ((.inr (.inl .ack) : AuthGMWBCRealR 1), ws'))
        (wrapOuter κ (cap κ) q ws) t) (houter q ws t h).1 (houter q ws t h).2
    · cases j using Fin.cases with
      | zero =>
        let res := relayBroadcast ∅ q ws.r1.base
        let ws' : Wrap1State := { ws with r1 := { ws.r1 with base := res.2 } }
        exact hmatch (d := PMF.pure ()) (g := fun _ => (.inr (.inr ⟨0, res.1⟩), (ws', t)))
          ((closeEval_comp_pure M _ _ t).trans (PMF.pure_map
            (fun _ : Unit => ((.inr (.inr ⟨0, res.1⟩) : AuthGMWBCRealR 1), (ws', t))) ()).symm)
          ((hsub0 q ws t h).1.trans (PMF.pure_map
            (fun _ : Unit => ((.inr (.inr ⟨0, res.1⟩) : AuthGMWBCRealR 1), f ws' t)) ()).symm)
          fun _ _ => (hsub0 q ws t h).2
      | succ j' =>
        exact hmatch (closeEval_comp_map M
          (fun r => ((.inr (.inr ⟨j'.succ, replySub j' r⟩) : AuthGMWBCRealR 1), ws))
          (wrapNetCall (.sub j' q)) t) (hsubS j' q ws t h).1 (hsubS j' q ws t h).2
  have hi2 : M₂.init.eval = M.init.eval.map fun t => (initWrap1 cap κ, t) :=
    (ProbComp.eval_bind M.init fun t => pure (initWrap1 cap κ, t)).trans
      ((congrArg (PMF.bind _) (funext fun _ => ProbComp.eval_pure _)).trans
        (PMF.bind_pure_comp _ _))
  refine Machine.eval_run_eq_of_kernel M₁ M₂ (fun s => Inv s.1 s.2) (fun s => PMF.pure (F s))
    (fun q s hs => (PMF.pure_bind _ _).trans ((hstep q s hs).1.trans
      ((PMF.bind_pure_comp _ _).symm.trans
        (congrArg (PMF.bind _) (funext fun _ => (PMF.pure_map _ _).symm)))))
    (fun q s hs => (hstep q s hs).2) ?_ (fun s hs => ?_) prog
  · exact hinit.trans (((congrArg (fun p : PMF M₂.State => PMF.bind p fun s => PMF.pure (F s))
      hi2).trans ((PMF.bind_map _ _ _).trans (PMF.bind_pure_comp _ _))).symm)
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hi2 ▸ hs)
    exact hinv₀ t ht

/-! ### Real-world bridge: `absBCProto 1` vs `wrapMachine1` over `absOldProto 1` -/

private structure WrapRealInv (cap : ℕ → ℕ) (κ : ℕ) (ws : Wrap1State)
    (old : HybridState 1 × AuthGMWSubState 1 cap κ ∅) : Prop where
  rel : RelayInv cap κ ∅ ws.r1.base old.1 old.2
  zero : ws.r1.zeroInit = (old.1.party 0).wire.zeroCommitted
  votes : ∀ w, ws.openVotes.contains w = (old.1.party 0).openSt.openVote.contains (w, 0)
  noAbort : (old.1.party 0).openSt.aborted = false

private noncomputable def runOld1 {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (prog : ProbOracleComp OldExec1 α) (old : HybridState 1 × AuthGMWSubState 1 cap κ ∅) :
    PMF (α × (HybridState 1 × AuthGMWSubState 1 cap κ ∅)) :=
  Machine.closeEval ((corruptRouter ∅ (absOldProto 1 cap κ ∅)).runFrom prog old)

private theorem runOld1_pure {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (a : α)
    (old : HybridState 1 × AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (pure a) old = PMF.pure (a, old) :=
  Machine.closeEval_pure _

private theorem runOld1_bind {α β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (p : ProbOracleComp OldExec1 α) (k : α → ProbOracleComp OldExec1 β)
    (old : HybridState 1 × AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (p >>= k) old = (runOld1 cap κ p old).bind fun y => runOld1 cap κ (k y.1) y.2 :=
  Machine.closeEval_runFrom_bind (corruptRouter ∅ (absOldProto 1 cap κ ∅)) p k old

private theorem runOld1_map {α β : Type} (cap : ℕ → ℕ) (κ : ℕ) (f : α → β)
    (p : ProbOracleComp OldExec1 α) (old : HybridState 1 × AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (f <$> p) old = (runOld1 cap κ p old).map fun y => (f y.1, y.2) :=
  Machine.closeEval_runFrom_map (corruptRouter ∅ (absOldProto 1 cap κ ∅)) f p old

private theorem runOld1_net_outer (cap : ℕ → ℕ) (κ : ℕ) (q : AuthGMWNetQ 1) (st : HybridState 1)
    (sub : AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (wrapNetCall (.outer q)) (st, sub) =
      (runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ q st) sub).map
        fun y => (.inl y.1.1, (y.1.2, y.2)) :=
  (runOld1_map cap κ _ _ (st, sub)).trans ((congrArg (PMF.map _)
    ((congrArg Machine.closeEval (Machine.runFrom_query
      (corruptRouter ∅ (absOldProto 1 cap κ ∅)) (.inr (.inr (.outer q))) (st, sub))).trans
        (closeEval_absOld_outer cap κ ∅ q st sub))).trans (PMF.map_comp _ _ _))

private theorem runOld1_net_sub (cap : ℕ → ℕ) (κ : ℕ) (j : Fin (pairCount 1 + 1))
    (q : RoutedNetQ 1 (AuthGMWSubIn 1 j) (AuthGMWSubBackQ 1 j)) (st : HybridState 1)
    (sub : AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (wrapNetCall (.sub j q)) (st, sub) =
      (Machine.closeEval (((corruptRouter ∅ (authGMWSubFamily 1 cap j κ ∅)).handle
        (.inr q)).run (sub j))).map fun y => (.inr ⟨j, y.1⟩, (st, Function.update sub j y.2)) :=
  (runOld1_map cap κ _ _ (st, sub)).trans ((congrArg (PMF.map _)
    ((congrArg Machine.closeEval (Machine.runFrom_query
      (corruptRouter ∅ (absOldProto 1 cap κ ∅)) (.inr (.inr (.sub j q))) (st, sub))).trans
        (closeEval_absOld_sub cap κ ∅ j q st sub))).trans (PMF.map_comp _ _ _))

private theorem runOld1_outer_then_pure (cap : ℕ → ℕ) (κ : ℕ) (q : AuthGMWNetQ 1)
    (ws' : Wrap1State) (st : HybridState 1) (sub : AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (wrapNetCall (.outer q) >>= fun _ => pure ws') (st, sub) =
      (runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ q st) sub).map
        fun y => (ws', (y.1.2, y.2)) := by
  rw [runOld1_bind, runOld1_net_outer, PMF.bind_map]
  exact (congrArg (PMF.bind _) (funext fun _ => runOld1_pure _ _ _ _)).trans
    (PMF.bind_pure_comp _ _)

private theorem runOld1_queryWire (cap : ℕ → ℕ) (κ w : ℕ) (st : HybridState 1)
    (sub : AuthGMWSubState 1 cap κ ∅) :
    runOld1 cap κ (ProbOracleComp.query (spec := OldExec1) (.inl (0, .queryWire w))) (st, sub) =
      PMF.pure (((st.party 0).stepInput (cap κ) 0 (.queryWire w)).1, (st, sub)) := by
  have hsnd : ((st.party 0).stepInput (cap κ) 0 (.queryWire w)).2 = st.party 0 := by
    dsimp only [PartyState.stepInput]
    split_ifs <;> rfl
  refine (congrArg Machine.closeEval (Machine.runFrom_query
    (corruptRouter ∅ (absOldProto 1 cap κ ∅)) (.inl (0, .queryWire w)) (st, sub))).trans
    ((closeEval_absOld_party_honest cap κ ∅ (Finset.notMem_empty 0) (.queryWire w) st sub).trans ?_)
  rw [hsnd]
  exact congrArg (fun p => PMF.pure (((st.party 0).stepInput (cap κ) 0 (.queryWire w)).1,
    (({ party := p, pub := st.pub } : HybridState 1), sub))) (Function.update_eq_self 0 st.party)

private def OuterRealOk (cap : ℕ → ℕ) (κ : ℕ) (ws : Wrap1State) (st : HybridState 1)
    (sub : AuthGMWSubState 1 cap κ ∅) (q : AuthGMWBCNetQ 1) : Prop :=
  runSlots cap κ ∅ (authGMWBCNetHandle κ (cap κ) ∅ q ⟨st.party, ws.r1.base.view⟩)
      (slots cap κ ∅ ws.r1.base.bc sub) =
    (runOld1 cap κ (wrapOuter κ (cap κ) q ws) (st, sub)).map
      (fun y => ((.ack, (replay cap κ ∅ (y.1.r1.base, y.2)).1),
        (replay cap κ ∅ (y.1.r1.base, y.2)).2)) ∧
  ∀ y ∈ (runOld1 cap κ (wrapOuter κ (cap κ) q ws) (st, sub)).support,
    WrapRealInv cap κ y.1 y.2

private theorem outerRealOk_of_det {cap : ℕ → ℕ} {κ : ℕ} {ws ws' : Wrap1State}
    {st st' : HybridState 1} {sub sub' : AuthGMWSubState 1 cap κ ∅} {q : AuthGMWBCNetQ 1}
    (h' : WrapRealInv cap κ ws' (st', sub'))
    (hl : runSlots cap κ ∅ (authGMWBCNetHandle κ (cap κ) ∅ q ⟨st.party, ws.r1.base.view⟩)
      (slots cap κ ∅ ws.r1.base.bc sub) =
        PMF.pure ((.ack, ⟨st'.party, ws'.r1.base.view⟩), slots cap κ ∅ ws'.r1.base.bc sub'))
    (hr : runOld1 cap κ (wrapOuter κ (cap κ) q ws) (st, sub) = PMF.pure (ws', (st', sub'))) :
    OuterRealOk cap κ ws st sub q :=
  let g : Wrap1State × (HybridState 1 × AuthGMWSubState 1 cap κ ∅) → _ :=
    fun y => ((AuthGMWNetR.ack, (replay cap κ ∅ (y.1.r1.base, y.2)).1),
      (replay cap κ ∅ (y.1.r1.base, y.2)).2)
  ⟨hl.trans ((congrArg (PMF.map g) hr).trans (PMF.pure_map g _)).symm, fun _ hy =>
    ((PMF.mem_support_pure_iff _ _).mp (hr ▸ hy)).symm ▸ h'⟩

private theorem runSlots_startOpen_det {cap : ℕ → ℕ} {κ w : ℕ} (hw : w < cap κ)
    (s : AuthGMWBCRelayState 1) (p p' : Fin 1 → PartyState 1) (pub' : PubState 1)
    (sub sub' : AuthGMWSubState 1 cap κ ∅)
    (hloc : runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ (.startOpen 0 w 0) ⟨p, s.view 0⟩) sub =
      PMF.pure ((.ack, ⟨p', pub'⟩), sub')) :
    let s' := (pub'.get (.openReady 0 w 0)).elim s fun b => emit κ (cap κ) (.openReady 0 w 0) b s
    runSlots cap κ ∅ (authGMWBCNetHandle κ (cap κ) ∅ (.step (.startOpen 0 w 0)) ⟨p, s.view⟩)
      (slots cap κ ∅ s.bc sub) = PMF.pure ((.ack, ⟨p', s'.view⟩), slots cap κ ∅ s'.bc sub') :=
  (runSlots_broadcast_step (key := .openReady 0 w 0) (b := false) (Finset.notMem_empty 0)
    (decide_eq_true hw) p s sub).trans ((congrArg (PMF.map _) hloc).trans (PMF.pure_map _ _))

private theorem wrapReal_openReady_flag {cap : ℕ → ℕ} {κ w : ℕ} {ws : Wrap1State}
    {st : HybridState 1} {sub : AuthGMWSubState 1 cap κ ∅} (h : WrapRealInv cap κ ws (st, sub))
    (hw : w < cap κ) (hos : (st.party 0).openSt.openStarted.contains (w, 0) = false) :
    (ws.r1.zeroInit &&
      decide (((st.party 0).stepInput (cap κ) 0 (.queryWire w)).1 = some .wireReady) &&
      ws.openVotes.contains w) = startOpenGuard (cap κ) st.party 0 w 0 := by
  have hab : (st.party 0).openSt.aborted = false := h.noAbort
  have hrdy : decide (((st.party 0).stepInput (cap κ) 0 (.queryWire w)).1 = some .wireReady) =
      (st.party 0).wire.ready.contains w := by
    by_cases hc : w ∈ (st.party 0).wire.ready <;>
      simp [PartyState.stepInput, hw, hc, hab]
  rw [hrdy, h.zero, h.votes w]
  simp only [startOpenGuard, hw, decide_true, hab, hos, Bool.not_false, Bool.and_true,
    Bool.true_and]
  cases (st.party 0).wire.zeroCommitted <;> cases (st.party 0).wire.ready.contains w <;> rfl

private theorem outerRealOk_startOpen_none {cap : ℕ → ℕ} {κ w : ℕ} {ws : Wrap1State}
    {st st' : HybridState 1} {pubL : PubState 1} {sub sub' : AuthGMWSubState 1 cap κ ∅}
    {flag : Bool} (hw : w < cap κ) (hvg : (ws.r1.base.view 0).get (.openReady 0 w 0) = none)
    (hflag : (ws.r1.zeroInit &&
      decide (((st.party 0).stepInput (cap κ) 0 (.queryWire w)).1 = some .wireReady) &&
      ws.openVotes.contains w) = flag)
    (hloc : runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ (.startOpen 0 w 0)
      ⟨st.party, ws.r1.base.view 0⟩) sub = PMF.pure ((.ack, ⟨st'.party, pubL⟩), sub'))
    (hpub : runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ (.startOpen 0 w 0) st) sub =
      PMF.pure ((.ack, st'), sub'))
    (hget : pubL.get (.openReady 0 w 0) = if flag then some true else none)
    (h' : WrapRealInv cap κ { ws with r1 := { ws.r1 with base :=
      ((if flag then some true else none).elim ws.r1.base fun b =>
        emit κ (cap κ) (.openReady 0 w 0) b ws.r1.base) } } (st', sub')) :
    OuterRealOk cap κ ws st sub (.step (.startOpen 0 w 0)) := by
  have hv : (AuthGMWBCKey.openReady (0 : Fin 1) w 0).valid κ (cap κ) = true := decide_eq_true hw
  have hl := runSlots_startOpen_det hw ws.r1.base st.party st'.party pubL sub sub' hloc
  rw [hget] at hl
  refine outerRealOk_of_det h' hl ?_
  simp only [wrapOuter, AuthGMWNetQ.bcKey, hv, ↓reduceIte, wrapOpenReady, hvg, runOld1_map,
    runOld1_bind, runOld1_pure]
  refine (congrArg (PMF.map _) ((congrArg (fun p => PMF.bind p _)
    (runOld1_queryWire cap κ w st sub)).trans ((PMF.pure_bind _ _).trans
      ((congrArg (fun p => PMF.bind p _) ((runOld1_net_outer cap κ _ st sub).trans
        ((congrArg (PMF.map _) hpub).trans (PMF.pure_map _ _)))).trans
          (PMF.pure_bind _ _))))).trans ((PMF.pure_map _ _).trans ?_)
  exact congrArg (fun b : Bool => PMF.pure ({ ws with r1 := { ws.r1 with base :=
    ((if b then some true else none).elim ws.r1.base fun b' =>
      emit κ (cap κ) (.openReady 0 w 0) b' ws.r1.base) } }, (st', sub'))) hflag

private theorem wrapReal_openReady {cap : ℕ → ℕ} {κ w : ℕ} {ws : Wrap1State} {st : HybridState 1}
    {sub : AuthGMWSubState 1 cap κ ∅} (h : WrapRealInv cap κ ws (st, sub)) (hw : w < cap κ) :
    OuterRealOk cap κ ws st sub (.step (.startOpen 0 w 0)) := by
  have h0 := Finset.notMem_empty (0 : Fin 1)
  have hv : (AuthGMWBCKey.openReady (0 : Fin 1) w 0).valid κ (cap κ) = true := decide_eq_true hw
  cases hvg : (ws.r1.base.view 0).get (.openReady 0 w 0) with
  | some b₀ =>
    obtain rfl : b₀ = true := admits_of_get hvg
    have hown := h.rel.view_shared h0 (key := .openReady 0 w 0) h0 hvg
    have hg : startOpenGuard (cap κ) st.party 0 w 0 = false := by
      simp [startOpenGuard, show (w, 0) ∈ (st.party 0).openSt.openStarted by
        simpa using (h.rel.openStarted 0 h0 w 0).mpr hown]
    have hl := runSlots_startOpen_det hw ws.r1.base st.party st.party (ws.r1.base.view 0) sub sub
      (by simp only [handle_startOpen_honest st.party _ h0 w 0, hg, Bool.false_eq_true, ↓reduceIte,
            runSubs_pure])
    let b' := emit κ (cap κ) (.openReady 0 w 0) true ws.r1.base
    exact outerRealOk_of_det (ws' := { ws with r1 := { ws.r1 with base := b' } })
      ⟨h.rel.emit_repeat h0 hv hvg, h.zero, h.votes, h.noAbort⟩
      (by simpa only [hvg, Option.elim_some] using hl)
      (by simp only [wrapOuter, AuthGMWNetQ.bcKey, hv, ↓reduceIte, wrapOpenReady, hvg, map_pure,
            Option.elim_some, runOld1_pure, b'])
  | none =>
    have hflag := wrapReal_openReady_flag h hw (openStarted_false_of_view_none h.rel h0 hvg)
    have hst : netHandleWord κ (cap κ) ∅ (.startOpen 0 w 0) st = _ :=
      handle_startOpen_honest st.party st.pub h0 w 0
    cases hg : startOpenGuard (cap κ) st.party 0 w 0
    · exact outerRealOk_startOpen_none (st' := st) hw hvg (hflag.trans hg)
        (by simp only [handle_startOpen_honest st.party _ h0 w 0, hg, Bool.false_eq_true,
          ↓reduceIte, runSubs_pure])
        (by simp only [hst, hg, Bool.false_eq_true, ↓reduceIte, runSubs_pure]) hvg h
    · obtain ⟨sub', hso, hpad'⟩ := runSubs_startOpenProg h.rel.padReq h0 hw 0
      refine outerRealOk_startOpen_none (st' := ⟨markOpenStarted st.party 0 w 0,
          st.pub.insert (.openReady 0 w 0) true⟩) hw hvg (hflag.trans hg)
        (by simp only [handle_startOpen_honest st.party _ h0 w 0, hg, ↓reduceIte, runSubs_map,
          hso, PMF.pure_map])
        (by simp only [hst, hg, ↓reduceIte, runSubs_map, hso, PMF.pure_map])
        (PubState.get_insert_self
          (rfl : (AuthGMWBCKey.openReady (0 : Fin 1) w 0).admits true = true) (ws.r1.base.view 0))
        ⟨h.rel.emit_openReady h0 hw 0 (h.rel.pub_none_of_view_none h0 hvg) hpad',
          by simpa only [markOpenStarted, Function.update_self] using h.zero,
          by simpa only [markOpenStarted, Function.update_self] using h.votes,
          by simpa only [markOpenStarted, Function.update_self] using h.noAbort⟩

private theorem wrapReal_outer {cap : ℕ → ℕ} {κ : ℕ} {ws : Wrap1State} {st : HybridState 1}
    {sub : AuthGMWSubState 1 cap κ ∅} (h : WrapRealInv cap κ ws (st, sub)) (q : AuthGMWBCNetQ 1) :
    OuterRealOk cap κ ws st sub q := by
  cases q with
  | recv i key =>
    by_cases hv : key.valid κ (cap κ) = true
    · exact outerRealOk_of_det
        (ws' := { ws with r1 := { ws.r1 with base := receive κ (cap κ) i key ws.r1.base } })
        ⟨h.rel.receive i key, h.zero, h.votes, h.noAbort⟩
        (runSlots_recv (Finset.notMem_empty i) hv st.party ws.r1.base sub)
        (by simp only [wrapOuter, hv, ↓reduceIte, runOld1_pure])
    · exact outerRealOk_of_det h (by simp [authGMWBCNetHandle, hv, runSlots_pure])
        (by simp only [wrapOuter, hv, Bool.false_eq_true, ↓reduceIte, runOld1_pure])
  | step q =>
    cases hq : q.bcKey with
    | some key =>
      by_cases hv : key.valid κ (cap κ) = true
      · cases key with
        | syncChallenge sk | syncResponse sk =>
          exact absurd (Subsingleton.elim sk.verifier sk.sender) (syncKey_ne_of_valid hv)
        | openReady i w r =>
          obtain ⟨_, rfl⟩ := exists_eq_netQ hq
          rw [Subsingleton.elim i 0, Subsingleton.elim r 0]
          exact wrapReal_openReady h (of_decide_eq_true hv)
      · exact outerRealOk_of_det h (by simp [authGMWBCNetHandle, hq, hv, runSlots_pure])
          (by simp only [wrapOuter, hq, hv, Bool.false_eq_true, ↓reduceIte, runOld1_pure])
    | none =>
      cases hpr : privateRead? q with
      | some _ =>
        exact outerRealOk_of_det h (runSlots_private_idle hq st.party ws.r1.base sub (by
          cases q with
          | syncVerify sk =>
            simp [netHandleWord, netSyncVerify, Subsingleton.elim sk.verifier sk.sender]
          | sendOpen sd _ r => simp [netHandleWord, netSendOpen, Subsingleton.elim sd r]
          | _ => cases hpr)) (by simp only [wrapOuter, hq, hpr, runOld1_pure])
      | none =>
        let ws' : Wrap1State :=
          { ws with r1 := { ws.r1 with zeroInit := ws.r1.zeroInit || isInitZero q } }
        have hR : runOld1 cap κ (wrapOuter κ (cap κ) (.step q) ws) (st, sub) =
            (runSubs cap κ ∅ (netHandleWord κ (cap κ) ∅ q st) sub).map
              fun y => (ws', (y.1.2, y.2)) := by
          simpa only [wrapOuter, hq, hpr] using runOld1_outer_then_pure cap κ q ws' st sub
        refine ⟨(runSlots_private_eq hq st.party ws.r1.base st.pub sub
          (fun _ he => by cases he.symm ▸ hpr) (fun _ _ _ he => by cases he.symm ▸ hpr)).trans
          (by
            rw [hR, PMF.map_comp]
            rfl), fun _ hy => ?_⟩
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hR ▸ hy)
        have hfr := partyFrame_private κ (cap κ) ∅ hq st (mem_support_of_runSubs cap κ ∅ _ sub hz)
        refine ⟨h.rel.of_same hfr.pub hfr.openStarted
            (preservesPad_private κ (cap κ) ∅ hq st cap ∅ sub z hz), ?_,
          fun w => (h.votes w).trans (congrArg (·.contains (w, 0)) (hfr.openVote 0).symm),
          (hfr.aborted rfl 0).trans h.noAbort⟩
        dsimp only [ws']
        rw [hfr.zeroCommitted 0, h.zero]
        cases q <;> simp [isInitZero, Subsingleton.elim _ (0 : Fin 1)]

private theorem WrapRealInv.of_partyInput {cap : ℕ → ℕ} {κ : ℕ} {ws : Wrap1State}
    {st : HybridState 1} {sub : AuthGMWSubState 1 cap κ ∅} (h : WrapRealInv cap κ ws (st, sub))
    (x : AuthGMWInput 1) :
    WrapRealInv cap κ { ws with openVotes := updVotes (cap κ) x ws.openVotes }
      (st.updParty 0 ((st.party 0).stepInput (cap κ) 0 x).2, sub) := by
  obtain ⟨_, hz, hab, hov⟩ := stepInput_frame (cap κ) 0 x (st.party 0)
  refine ⟨h.rel.of_partyInput 0 x, ?_, fun w => ?_, ?_⟩ <;>
    dsimp only [HybridState.updParty] <;> rw [Function.update_self]
  · exact h.zero.trans hz.symm
  · rw [updVotes_contains, hov]
    cases x with
    | openTo _ r₀ =>
      rw [Subsingleton.elim r₀ 0]
      dsimp only
      have hvw : w ∈ ws.openVotes ↔ (w, 0) ∈ (st.party 0).openSt.openVote := by
        simpa using congrArg (· = true) (h.votes w)
      split_ifs <;> simp [hvw]
    | _ => exact h.votes w
  · exact hab.trans h.noAbort

/-- Exact real-world bridge at `n = 1, C = ∅`: `absBCProto 1 cap` matches `wrapMachine1 cap κ`
composed with `absOldProto 1 cap`. -/
theorem eval_wrapReal_eq (cap : ℕ → ℕ)
    (Z : Environment 1 (AuthGMWInput 1) AuthGMWOutput (AuthGMWBCRealQ 1) (AuthGMWBCRealR 1))
    (κ : ℕ) (z : List Bool) :
    ((corruptRouter ∅ (absBCProto 1 cap κ ∅)).run (Z κ z)).eval =
      (((wrapMachine1 cap κ).comp (corruptRouter ∅ (absOldProto 1 cap κ ∅))).run
        (Z κ z)).eval := by
  have h0 : ∀ i : Fin 1, i ∉ (∅ : Finset (Fin 1)) := Finset.notMem_empty
  refine eval_wrapMachine1_eq_of_inv cap κ (corruptRouter ∅ (absBCProto 1 cap κ ∅))
    (corruptRouter ∅ (absOldProto 1 cap κ ∅)) (WrapRealInv cap κ)
    (fun ws old => replay cap κ ∅ (ws.r1.base, old))
    ((eval_init_absBC cap κ ∅).trans
      ((congrArg (PMF.map fun old => replay cap κ ∅ ((initWrap1 cap κ).r1.base, old))
        (eval_init_absOld cap κ ∅)).trans (PMF.pure_map _ _)).symm)
    (fun t ht => ((PMF.mem_support_pure_iff _ _).mp
      (Eq.mp (congrArg (fun p : PMF (HybridState 1 × AuthGMWSubState 1 cap κ ∅) => t ∈ p.support)
        (eval_init_absOld cap κ ∅)) ht)).symm ▸ ⟨.init cap κ ∅, rfl, fun _ => rfl, rfl⟩)
    (fun x ws ⟨st, sub⟩ h => ?_)
    (fun i x _ _ _ => closeEval_corruptRouter_inr_inl_notMem ∅ _ (h0 i) x _)
    (fun q ws ⟨st, sub⟩ h =>
      let ho := wrapReal_outer h q
      ⟨(closeEval_absBC_outer cap κ ∅ q ⟨st.party, ws.r1.base.view⟩
        (slots cap κ ∅ ws.r1.base.bc sub)).trans ((congrArg (PMF.map _) ho.1).trans
          (PMF.map_comp _ _ _)), ho.2⟩)
    (fun q ws ⟨st, sub⟩ h => ⟨closeEval_absBC_sub0 cap κ ∅ q ⟨st.party, ws.r1.base.view⟩
      ws.r1.base sub, ⟨h.rel.broadcast q, h.zero, h.votes, h.noAbort⟩⟩)
    (fun j q ws ⟨st, sub⟩ h => ?_) (Z κ z)
  · have hM := closeEval_absOld_party_honest cap κ ∅ (h0 0) x st sub
    let gp : Option AuthGMWOutput × (HybridState 1 × AuthGMWSubState 1 cap κ ∅) → _ :=
      fun y => (y.1, replay cap κ ∅ (ws.r1.base, y.2))
    exact ⟨(closeEval_absBC_party_honest cap κ ∅ (h0 0) x ⟨st.party, ws.r1.base.view⟩
        (slots cap κ ∅ ws.r1.base.bc sub)).trans
        ((congrArg (PMF.map gp) hM).trans (PMF.pure_map gp _)).symm,
      fun y hy => ((PMF.mem_support_pure_iff _ _).mp
        (Eq.mp (congrArg (y ∈ ·.support) hM) hy)).symm ▸ h.of_partyInput x⟩
  · have hM := runOld1_net_sub cap κ j q st sub
    let gs : AuthGMWCompNetR 1 × (HybridState 1 × AuthGMWSubState 1 cap κ ∅) → _ :=
      fun y => ((.inr (.inr ⟨j.succ, replySub j y.1⟩) : AuthGMWBCRealR 1),
        replay cap κ ∅ (ws.r1.base, y.2))
    refine ⟨(closeEval_absBC_sub_succ cap κ ∅ j q ⟨st.party, ws.r1.base.view⟩
        ws.r1.base.bc sub).trans (Eq.trans ?_
          ((congrArg (PMF.map gs) hM).trans (PMF.map_comp _ _ gs)).symm), fun y hy => ?_⟩
    · exact congrArg (PMF.map · _) (funext fun y => Prod.ext
        (congrArg (fun r => (Sum.inr (Sum.inr ⟨j.succ, r⟩) : AuthGMWBCRealR 1))
          (replySub_self j y.1).symm) rfl)
    · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (Eq.mp (congrArg (y ∈ ·.support) hM) hy)
      exact ⟨h.rel.of_same rfl (fun _ => rfl) (samePadReqs_of_subNet cap κ ∅ j q sub hz),
        h.zero, h.votes, h.noAbort⟩

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
