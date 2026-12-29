/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete Call Budgets, Online Password-Guessing Bounds, and Key Privacy for `fpake`

Original library characterizations (no cited theorem) over `Game.SuccWithin`,
`Game.IndistinguishableWithin`, and `IsBounded` for `fpake` and `fpakeUniform`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/PAKE.lean`) in the statistical,
unbounded-local-computation, static-corruption, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`:

1. **Tight `1`-vs-`0` call-budget separations:** `0`-call activation refutation
   (`fpakeUniform_not_isBounded_zero`, matching `fpakeUniform_polyBounded`'s `1`-call upper bound),
   and closed-execution `1`-vs-`0` coin-call separation on `pakeFreshNewKeyEnv`
   (`pakeFreshNewKeyEnv_ucWithinCalls`, `exec_pakeFreshNewKeyEnv_isQueryBounded`,
   `exec_pakeFreshNewKeyEnv_not_isQueryBounded_zero`, sharpening generic `isQueryBounded_exec`).
2. **Online `testPwd` budget monitor and sharp `q / |Pwd|` guessing bound:** `fpakeOnlineMonitor`
   (`PAKEPwdInput`, `PAKEOnlineState`, `fpakeOnlineBackdoor`, `pakeOnlineGuessGame`) caps
   compromise probability at `(budget : ℝ≥0) * ε κ` (`fpake_onlineGuess_succWithin`) and
   `(budget : ℝ≥0) / (2 : ℝ≥0) ^ pwLen κ` for uniform passwords
   (`fpake_onlineGuess_uniform_succWithin`), matched tightly at `1 / |Pwd|` by `2`-query
   `pakeSingleTestAttack` (`succProbability_pakeSingleTestAttack_eq`).
3. **Session-key challenge secrecy and leaky-backdoor separation:** `0`-error real-vs-fresh
   challenge secrecy (`pakeHiddenFunctionality`, `pakeKeySeedState`, `pakeKeyChallengeGame`,
   `pakeKeyChallengeGame_eq`, `fpake_keyChallenge_indistinguishableWithin`) across all `C`, `A`,
   `Z`, `pw`, `st`, separated sharply from `pakeLeakyBackdoor` by `1`-query
   `pakeLeakyKeyChallengeAttack` with exact advantage `1 - Pr[kReal = kFresh]`
   (`advantage_pakeLeakyKeyChallengeAttack_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKE.pakeFreshNewKeyEnv`
* `Cslib.Crypto.Protocols.UC.PAKE.PAKEPwdInput`, `Cslib.Crypto.Protocols.UC.PAKE.PAKEOnlineState`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpakeOnlineBackdoor`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpakeOnlineMonitor`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeOnlineGuessGame`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeSingleTestAttack`
* `Cslib.Crypto.Protocols.UC.PAKE.pakeHiddenFunctionality`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeLeakyBackdoor`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeKeySeedState`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeKeyChallengeGame`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeLeakyKeyChallengeAttack`

## Main results

* `Cslib.Crypto.Protocols.UC.PAKE.fpakeUniform_not_isBounded_zero`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeFreshNewKeyEnv_ucWithinCalls`,
  `Cslib.Crypto.Protocols.UC.PAKE.exec_pakeFreshNewKeyEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.exec_pakeFreshNewKeyEnv_not_isQueryBounded_zero`
* `Cslib.Crypto.Protocols.UC.PAKE.fpake_onlineGuess_succWithin`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_onlineGuess_uniform_succWithin`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeSingleTestAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.succProbability_pakeSingleTestAttack_eq`
* `Cslib.Crypto.Protocols.UC.PAKE.pakeKeyChallengeGame_eq`,
  `Cslib.Crypto.Protocols.UC.PAKE.fpake_keyChallenge_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.PAKE.pakeLeakyKeyChallengeAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.PAKE.advantage_pakeLeakyKeyChallengeAttack_eq`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions (all concrete bounds and witnesses below are original to this library).
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKE

open Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.ForMathlib.List (map_upsertAssoc)
open scoped ENNReal NNReal

/-! ### Shared helpers -/

private def initState {Key : Type} (κ : ℕ) (C : Finset (Fin 2)) : PAKEState Key :=
  { secParam := κ, corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C) }

private theorem initState_isCorrupt_false {Key : Type} (κ : ℕ) (C : Finset (Fin 2)) {p : Fin 2}
    (hp : p ∉ C) : (initState (Key := Key) κ C).isCorrupt p = false := by
  match p, hp with
  | ⟨0, _⟩, hp => simpa [initState, PAKEState.isCorrupt] using hp
  | ⟨1, _⟩, hp => simpa [initState, PAKEState.isCorrupt] using hp

private theorem freshPartnerKey_singleton_none {Key : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) :
    ((initState (Key := Key) κ C).setRecord p sid { password := pw }).freshPartnerKey p sid pw =
      none := by
  have hrec : ((initState (Key := Key) κ C).setRecord p sid { password := pw }).getRecord
      (partner p) sid = none := by
    rw [PAKEState.getRecord_setRecord, ite_eq_right (fun h => partner_ne p h.1)]
    rfl
  dsimp only [PAKEState.freshPartnerKey]
  rw [hrec]
  split_ifs <;> rfl

private noncomputable def routerStep {n : ℕ} {S In Out BackQ BackR : Type} (C : Finset (Fin n))
    (onIn : Fin n → In → S → ProbComp (Option Out × S))
    (onBk : BackQ → S → ProbComp (BackR × S))
    (q : (Fin n × In) ⊕ RoutedNetQ n In BackQ) (s : S) :
    PMF (protocolSpec n In Out (RoutedNetQ n In BackQ) (RoutedNetR Out BackR) q × S) :=
  match q with
  | .inl (i, x) => if i ∈ C then PMF.pure (none, s) else (onIn i x s).eval
  | .inr (.inl (i, x)) =>
    if i ∈ C then (onIn i x s).eval.map fun y => (.inl y.1, y.2) else PMF.pure (.inl none, s)
  | .inr (.inr bq) => (onBk bq s).eval.map fun y => (.inr y.1, y.2)

private theorem routerStep_map {n : ℕ} {S₁ S₂ In Out BackQ BackR : Type} (C : Finset (Fin n))
    (f : S₁ → S₂)
    (onIn₁ : Fin n → In → S₁ → ProbComp (Option Out × S₁))
    (onBk₁ : BackQ → S₁ → ProbComp (BackR × S₁))
    (onIn₂ : Fin n → In → S₂ → ProbComp (Option Out × S₂))
    (onBk₂ : BackQ → S₂ → ProbComp (BackR × S₂))
    (q : (Fin n × In) ⊕ RoutedNetQ n In BackQ) (s : S₁)
    (hIn : ∀ i x, q = .inl (i, x) ∨ q = .inr (.inl (i, x)) →
      (onIn₁ i x s).eval.map (fun y => (y.1, f y.2)) = (onIn₂ i x (f s)).eval)
    (hBk : ∀ bq, q = .inr (.inr bq) →
      (onBk₁ bq s).eval.map (fun y => (y.1, f y.2)) = (onBk₂ bq (f s)).eval) :
    (routerStep C onIn₁ onBk₁ q s).map (fun y => (y.1, f y.2)) =
      routerStep C onIn₂ onBk₂ q (f s) := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · dsimp only [routerStep]
    split_ifs
    · simp [PMF.pure_map]
    · exact hIn i x (Or.inl rfl)
  · dsimp only [routerStep]
    split_ifs
    · rw [← hIn i x (Or.inr rfl), PMF.map_comp, PMF.map_comp]
      rfl
    · simp [PMF.pure_map]
  · dsimp only [routerStep]
    rw [← hBk bq rfl, PMF.map_comp, PMF.map_comp]
    rfl

private theorem execMachine_ideal_runFrom_map {n : ℕ}
    {In Out BackQ BackR AdvQ AdvR α β : Type} (F : IdealFunctionality n In Out BackQ BackR)
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (sA : (liftAdversary (A κ C)).State) (sF : F.State)
    (f : α × ((liftAdversary (A κ C)).State × F.State) → β) :
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom prog (sA, sF))).map f =
      (ProbOracleComp.runWith
        (routerStep C (fun i x s => (F.onInput i x).run s) (fun bq s => (F.onBackdoor bq).run s))
        ((liftAdversary (A κ C)).runFrom prog sA) sF).map
          fun ((a, sA'), sF') => f (a, (sA', sF')) := by
  let P := F.toProtocol κ C
  let sF' : (corruptRouter C P).State := sF
  have hstep : (fun q (s : (corruptRouter C P).State) =>
      Machine.closeEval (((corruptRouter C P).handle q).run s)) =
      routerStep C (fun i x s => (F.onInput i x).run s) (fun bq s => (F.onBackdoor bq).run s) := by
    funext q s
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · by_cases hi : i ∈ C
      · simp only [routerStep, ite_eq_left hi, corruptRouter_handle_inl_of_mem C P hi]
        exact Machine.closeEval_pure _
      · simp only [routerStep, ite_eq_right hi, corruptRouter_handle_inl_of_notMem C P hi]
        exact Machine.closeEval_sample _
    · by_cases hi : i ∈ C
      · simp only [routerStep, ite_eq_left hi]
        exact (closeEval_corruptRouter_inr_inl_mem C P hi x s).trans
          (congrArg (PMF.map _) (Machine.closeEval_sample _))
      · simp only [routerStep, ite_eq_right hi]
        exact closeEval_corruptRouter_inr_inl_notMem C P hi x s
    · exact (closeEval_corruptRouter_inr_inr C P bq s).trans
        (congrArg (PMF.map _) (Machine.closeEval_sample _))
  change (Machine.closeEval (((liftAdversary (A κ C)).comp (corruptRouter C P)).runFrom
    prog (sA, sF'))).map f = _
  rw [Machine.runFrom_comp]
  uc_norm [Machine.closeEval_runFrom]
  rw [hstep]
  rfl

private def mapRecords {Key₁ Key₂ : Type} (f : PAKEPartyRecord Key₁ → PAKEPartyRecord Key₂)
    (s : PAKEState Key₁) : PAKEState Key₂ :=
  { secParam := s.secParam, corrupt0 := s.corrupt0, corrupt1 := s.corrupt1,
    sessions := s.sessions.map fun e => (e.1, f e.2) }

private theorem mapRecords_getRecord {Key₁ Key₂ : Type}
    (f : PAKEPartyRecord Key₁ → PAKEPartyRecord Key₂) (s : PAKEState Key₁)
    (p : Fin 2) (sid : PAKESessionId) :
    (mapRecords f s).getRecord p sid = (s.getRecord p sid).map f :=
  List.lookup_map_snd s.sessions f { party := p, sid := sid }

private theorem mapRecords_setRecord {Key₁ Key₂ : Type}
    (f : PAKEPartyRecord Key₁ → PAKEPartyRecord Key₂) (s : PAKEState Key₁)
    (p : Fin 2) (sid : PAKESessionId) (r : PAKEPartyRecord Key₁) :
    mapRecords f (s.setRecord p sid r) = (mapRecords f s).setRecord p sid (f r) :=
  congrArg (fun l => { mapRecords f s with sessions := l })
    (map_upsertAssoc f { party := p, sid := sid } r s.sessions)

private theorem mapRecords_fpakeOnInput {Key₁ Key₂ : Type} (g : Key₁ → Key₂)
    (fOut : PAKEOutput Key₁ → PAKEOutput Key₂) (hfOut : ∀ k, fOut (.key k) = .key (g k))
    (f : PAKEPartyRecord Key₁ → PAKEPartyRecord Key₂) (hkey : ∀ r, (f r).key = r.key.map g)
    (pwMap : List Bool → List Bool) (hnew : ∀ pw, f { password := pw } = { password := pwMap pw })
    (i : Fin 2) (x : PAKEInput) (s : PAKEState Key₁) :
    let x₂ := match x with
      | .newSession sid pw => .newSession sid (pwMap pw)
      | .poll sid => .poll sid
    ((fpakeOnInput i x s).1.map fOut, mapRecords f (fpakeOnInput i x s).2) =
      fpakeOnInput i x₂ (mapRecords f s) := by
  cases x with
  | newSession sid pw =>
    dsimp only [fpakeOnInput]
    rw [show (mapRecords f s).isCorrupt i = s.isCorrupt i from rfl]
    split_ifs
    · rfl
    · rw [mapRecords_getRecord]
      cases s.getRecord i sid <;> simp [mapRecords_setRecord, hnew]
  | poll sid =>
    dsimp only [fpakeOnInput]
    rw [show (mapRecords f s).isCorrupt i = s.isCorrupt i from rfl]
    split_ifs
    · rfl
    · rw [mapRecords_getRecord]
      cases s.getRecord i sid with
      | none => rfl
      | some rec => cases hk : rec.key <;> simp [hkey, hk, hfOut]

private def mapBackQ {Key₁ Key₂ : Type} (g : Key₁ → Key₂) : PAKEBackQ Key₁ → PAKEBackQ Key₂
  | .listSessions => .listSessions
  | .readSession sid p => .readSession sid p
  | .testPwd sid p pw => .testPwd sid p pw
  | .newKey sid p k? => .newKey sid p (k?.map g)

private theorem mapRecords_fpakeOnBackdoor {Key₁ Key₂ : Type}
    (sK₁ : ℕ → ProbComp Key₁) (sK₂ : ℕ → ProbComp Key₂) (g : Key₁ → Key₂)
    (hsamp : ∀ κ, (sK₁ κ).eval.map g = (sK₂ κ).eval)
    (f : PAKEPartyRecord Key₁ → PAKEPartyRecord Key₂)
    (hstat : ∀ r, (f r).status = r.status) (hkey : ∀ r, (f r).key = r.key.map g)
    (hupd : ∀ r k, f { r with key := some k } = { f r with key := some (g k) })
    (s : PAKEState Key₁) (q : PAKEBackQ Key₁) (hq : q.isTestPwd = false)
    (hpw : ∀ p sid r₁ r₂, s.getRecord p sid = some r₁ → s.getRecord (partner p) sid = some r₂ →
      ((f r₂).password == (f r₁).password) = (r₂.password == r₁.password)) :
    (fpakeOnBackdoor sK₁ q s).eval.map (fun y => (y.1, mapRecords f y.2)) =
      (fpakeOnBackdoor sK₂ (mapBackQ g q) (mapRecords f s)).eval := by
  have hviews : (mapRecords f s).sessionViews = s.sessionViews :=
    (List.map_map ..).trans (List.map_congr_left fun ⟨_, r⟩ _ => by
      simp [PAKEPartyRecord.toView, hstat, hkey])
  cases q with
  | listSessions => simp [mapBackQ, fpakeOnBackdoor, hviews, PMF.pure_map]
  | readSession sid p =>
    have hv : (mapRecords f s).getView p sid = s.getView p sid := by
      rw [PAKEState.getView_eq_lookup, PAKEState.getView_eq_lookup, hviews]
    simp [mapBackQ, fpakeOnBackdoor, hv, PMF.pure_map]
  | testPwd _ _ _ => simp at hq
  | newKey sid p c? =>
    simp only [mapBackQ, fpakeOnBackdoor, mapRecords_getRecord]
    cases hr : s.getRecord p sid with
    | none => simp [PMF.pure_map]
    | some rec =>
      simp only [Option.map_some, hkey, Option.isSome_map]
      cases hk : rec.key with
      | some _ => simp [hk, hstat, hkey, PAKEPartyRecord.toView, PMF.pure_map]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have hfp : (mapRecords f s).freshPartnerKey p sid (f rec).password =
            (s.freshPartnerKey p sid rec.password).map g := by
          simp only [PAKEState.freshPartnerKey, mapRecords_getRecord,
            show (mapRecords f s).isCorrupt (partner p) = s.isCorrupt (partner p) from rfl]
          cases s.isCorrupt (partner p)
          · cases hpr : s.getRecord (partner p) sid with
            | none => rfl
            | some prec =>
              simp only [Option.map_some, hstat, hpw p sid rec prec hr hpr, hkey]
              split_ifs <;> rfl
          · rfl
        have hnone :
            ((sK₁ s.secParam >>= fun k => pure (PAKEBackR.keyDelivered
              (some { rec with key := some k }.toView),
              s.setRecord p sid { rec with key := some k })) : ProbComp _).eval.map
                (fun y => (y.1, mapRecords f y.2)) =
            (sK₂ (mapRecords f s).secParam >>= fun k => pure (PAKEBackR.keyDelivered
              (some { f rec with key := some k }.toView),
              (mapRecords f s).setRecord p sid { f rec with key := some k })).eval := by
          simp only [ProbComp.eval_bind, ProbComp.eval_pure,
            show (mapRecords f s).secParam = s.secParam from rfl, ← hsamp, PMF.bind_map,
            PMF.map_bind, PMF.pure_map, Function.comp_def, mapRecords_setRecord, hupd, hstat,
            PAKEPartyRecord.toView, Option.isSome_some]
        cases hst : rec.status
        · rw [hstat, hst, hfp]
          cases s.freshPartnerKey p sid rec.password with
          | some k => simp [mapRecords_setRecord, PAKEPartyRecord.toView, PMF.pure_map,
              show f { password := rec.password, status := .fresh, key := some k } = _ by
                simpa [hst, hstat] using hupd rec k]
          | none => simpa only [hst, hstat, Option.map_none] using hnone
        · rw [hstat, hst]
          cases c? with
          | some k => simp [mapRecords_setRecord, PAKEPartyRecord.toView, PMF.pure_map,
              show f { password := rec.password, status := .compromised, key := some k } = _ by
                simpa [hst, hstat] using hupd rec k]
          | none => simpa only [hst, hstat, Option.map_none] using hnone
        · rw [hstat, hst]
          simpa only [hst, hstat] using hnone

/-! ### 1. Tight `1`-vs-`0` call-budget separations -/

/-- Lower-bound tightness matching `fpakeUniform_polyBounded`'s `1`-call upper bound:
`fpakeUniform keyLen` fails call budget `0`, because `newKey` on an uncompleted fresh session with
no partner calls `BitString.uniformBits`. -/
theorem fpakeUniform_not_isBounded_zero (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    ¬ ((fpakeUniform keyLen).toProtocol κ C).IsBounded 0 := by
  intro hb
  let sid : PAKESessionId := ⟨[]⟩
  let s : PAKEState (List Bool) := (initState κ C).setRecord 0 sid { password := [] }
  have hstep := hb.2 (.inr (.newKey sid 0 none)) s
  have hrec : s.getRecord 0 sid = some { password := [] } := by simp [s]
  have hpar : s.freshPartnerKey 0 sid [] = none := freshPartnerKey_singleton_none κ C 0 sid []
  dsimp only [IdealFunctionality.toProtocol, fpakeUniform, fpake, StateT.run] at hstep
  simp only [fpakeOnBackdoor, hrec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    hpar, BitString.uniformBits, map_eq_bind_pure_comp, bind_assoc,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_unifFin, OracleComp.query] at hstep
  have hcost := (OracleComp.IsCostBounded.liftBind_iff.mp
    (show OracleComp.IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.liftBind (Sum.inl (2 ^ keyLen s.secParam - 1)) _) 0 from hstep)).1
  simp at hcost

/-- `2`-query environment opening `(p, sid)` with password `pw` and triggering a fresh key via
`newKey sid p none`. -/
@[expose] def pakeFreshNewKeyEnv (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) :
    Environment 2 PAKEInput (PAKEOutput (List Bool))
      (RoutedNetQ 2 PAKEInput (PAKEBackQ (List Bool)))
      (RoutedNetR (PAKEOutput (List Bool)) PAKEBackR) :=
  fun _ _ => do
    let _ ← queryParty p (.newSession sid pw)
    let _ ← queryAdv (.inr (.newKey sid p none))
    pure true

/-- `pakeFreshNewKeyEnv` satisfies `ucWithinCalls κ 2` for every `C`, `κ`, and `z`. -/
theorem pakeFreshNewKeyEnv_ucWithinCalls (p : Fin 2) (sid : PAKESessionId) (pw : List Bool)
    (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) :
    ucWithinCalls κ 2 ⟨C, pakeFreshNewKeyEnv p sid pw, z⟩ :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem exec_pakeFreshNewKeyEnv_eq (keyLen : ℕ → ℕ) (C : Finset (Fin 2)) (p : Fin 2)
    (sid : PAKESessionId) (pw z : List Bool) (κ : ℕ) :
    exec (fpakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) C
        (pakeFreshNewKeyEnv p sid pw) κ z =
      if p ∈ C then pure true
      else (fun _ => true) <$> BitString.uniformBits (keyLen κ) := by
  let F := fpakeUniform keyLen
  let s₀ : PAKEState (List Bool) := initState κ C
  let s₁ : PAKEState (List Bool) := s₀.setRecord p sid { password := pw }
  let st₀ : (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State := (PUnit.unit, s₀)
  have hinit : (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).init = pure st₀ :=
    execMachine_ideal_init_of_pure_pair F (dummyAdversary 2 _ _) κ C rfl rfl
  change Machine.closeProgram (ProbOracleComp.sample
    (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).init >>= fun st =>
    Prod.fst <$> (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).runFrom
      (pakeFreshNewKeyEnv p sid pw κ z) st) = _
  rw [hinit, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [pakeFreshNewKeyEnv]
  by_cases hp : p ∈ C
  · simp only [hp, ↓reduceIte]
    have hstep1 := execMachine_handle_inl_of_mem F.toProtocol (dummyAdversary 2 _ _) κ C hp
      (.newSession sid pw)
    have hstep2 := execMachine_dummy_handle_inr_inr_of_pure F κ C (.newKey sid p none) st₀
      (r := .keyDelivered none) (s' := s₀)
      (by simp [F, fpakeUniform, fpake, fpakeOnBackdoor, st₀, s₀, initState, PAKEState.getRecord,
        StateT.run])
    uc_norm [queryParty, queryAdv, hstep1, hstep2]
  · simp only [hp, ↓reduceIte]
    have hcorr : s₀.isCorrupt p = false := initState_isCorrupt_false κ C hp
    have hpar : s₁.freshPartnerKey p sid pw = none := freshPartnerKey_singleton_none κ C p sid pw
    have hstep1 := execMachine_ideal_handle_inl_of_pure F (dummyAdversary 2 _ _) κ C hp
      (.newSession sid pw) st₀ (r := none) (s' := s₁)
      (by
        change pure (fpakeOnInput p (.newSession sid pw) s₀) = pure (none, s₁)
        simp [fpakeOnInput, hcorr, s₁, show s₀.getRecord p sid = none from rfl])
    have hstep2 : ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).handle
        (.inr (.inr (.newKey sid p none)))).run (st₀.1, s₁) =
        ProbOracleComp.sample ((fun k =>
          (Sum.inr (.keyDelivered (some { status := .fresh, completed := true })),
            ((st₀.1, s₁.setRecord p sid { password := pw, key := some k }) :
              (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State))) <$>
          BitString.uniformBits (keyLen κ)) := by
      refine (execMachine_handle_inr F.toProtocol (dummyAdversary 2 _ _) κ C
        (.inr (.newKey sid p none)) (st₀.1, s₁)).trans ?_
      uc_norm [dummyAdversary, Machine.id, liftNet, queryNet, corruptRouter_handle_inr_inr]
      change ProbOracleComp.sample (fpakeOnBackdoor (fun k => BitString.uniformBits (keyLen k))
        (.newKey sid p none) s₁) >>= _ = _
      have hrec : s₁.getRecord p sid = some { password := pw } := by simp [s₁]
      simp only [fpakeOnBackdoor, hrec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpar]
      uc_norm [s₁, PAKEState.secParam_setRecord, s₀, initState, PAKEPartyRecord.toView_mk,
        Option.isSome_some, map_eq_bind_pure_comp, Function.comp_def]
    uc_norm [queryParty, queryAdv, hstep1, hstep2, map_eq_bind_pure_comp]

/-- Closed-execution upper call bound: `pakeFreshNewKeyEnv` against `fpakeUniform` draws at most
`1` coin for every corruption set `C`. -/
theorem exec_pakeFreshNewKeyEnv_isQueryBounded (keyLen : ℕ → ℕ) (C : Finset (Fin 2)) (p : Fin 2)
    (sid : PAKESessionId) (pw z : List Bool) (κ : ℕ) :
    (exec (fpakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) C
      (pakeFreshNewKeyEnv p sid pw) κ z).IsQueryBounded 1 := by
  rw [exec_pakeFreshNewKeyEnv_eq]
  split_ifs
  · exact .pure _ 1
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _)

/-- Closed-execution lower-bound tightness: whenever `p ∉ C`, `pakeFreshNewKeyEnv` against
`fpakeUniform` cannot be executed within `0` coin draws. -/
theorem exec_pakeFreshNewKeyEnv_not_isQueryBounded_zero (keyLen : ℕ → ℕ) (C : Finset (Fin 2))
    (p : Fin 2) (hp : p ∉ C) (sid : PAKESessionId) (pw z : List Bool) (κ : ℕ) :
    ¬ (exec (fpakeUniform keyLen).toProtocol (dummyAdversary 2 _ _) C
        (pakeFreshNewKeyEnv p sid pw) κ z).IsQueryBounded 0 := by
  rw [exec_pakeFreshNewKeyEnv_eq, ite_eq_right hp]
  intro h0
  have h1 := (OracleComp.isCostBounded_map_iff _ _ _).mp h0
  have h2 := (OracleComp.isCostBounded_map_iff _ _ _).mp h1
  have hcost := (OracleComp.IsCostBounded.liftBind_iff.mp
    (show OracleComp.IsCostBounded (fun _ => 1)
      (PFunctor.FreeM.liftBind (2 ^ keyLen κ - 1) pure) 0 from h2)).1
  simp at hcost

/-! ### 2. Online `testPwd` budget monitor and sharp `q / |Pwd|` guessing bound -/

/-- Party inputs for the hidden-password multi-session PAKE budget monitor: honest parties start
sessions using the experiment's secret password `pw` and poll for their delivered key. -/
inductive PAKEPwdInput : Type
  /-- Start session `sid` with the experiment's secret password `pw`. -/
  | startSession (sid : PAKESessionId)
  /-- Poll for the delivered session key of `sid`. -/
  | poll (sid : PAKESessionId)
  deriving DecidableEq, Repr

/-- State of the online `testPwd` budget monitor `fpakeOnlineMonitor`. -/
structure PAKEOnlineState (Key : Type) : Type where
  /-- Underlying `fpake` state. -/
  pake : PAKEState Key
  /-- Active `testPwd` guesses permitted under the online budget `budget`. -/
  guesses : List (List Bool) := []
  /-- Raised iff a permitted active `testPwd` attempt matched the session password. -/
  compromised : Bool := false
  deriving DecidableEq, Repr

/-- Budget-monitored backdoor transition: permits up to `budget` active `testPwd` queries across
all sessions and parties (matching `fpakeOnBackdoor` verbatim while `guesses.length < budget`,
returning `.testResult false` once exhausted) and delegates all other queries to `fpakeOnBackdoor`.
-/
@[expose] def fpakeOnlineBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key) (budget : ℕ)
    (q : PAKEBackQ Key) (m : PAKEOnlineState Key) :
    ProbComp (PAKEBackR × PAKEOnlineState Key) :=
  match q with
  | .testPwd sid p pwGuess =>
    pure <| match m.pake.getRecord p sid with
      | some rec =>
        if rec.status == .fresh && rec.key.isNone && decide (m.guesses.length < budget) then
          let ok := pwGuess == rec.password
          let st : PAKEStatus := if ok then .compromised else .interrupted
          (.testResult ok,
            { pake := m.pake.setRecord p sid { rec with status := st }
              guesses := pwGuess :: m.guesses
              compromised := m.compromised || ok })
        else (.testResult false, m)
      | none => (.testResult false, m)
  | _ => (fun (r, s') => (r, { m with pake := s' })) <$> fpakeOnBackdoor sampleKey q m.pake

/-- Online `testPwd` budget monitor over `fpake`: honest parties open sessions with shared secret
`pw`, at most `budget` active online `testPwd` queries are permitted, and `compromised` records
whether any permitted attempt matched. -/
@[expose] def fpakeOnlineMonitor {Key : Type} (sampleKey : ℕ → ProbComp Key) (pw : List Bool)
    (budget : ℕ) :
    IdealFunctionality 2 PAKEPwdInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR where
  State := PAKEOnlineState Key
  init κ C := (fun s => ({ pake := s } : PAKEOnlineState Key)) <$> (fpake sampleKey).init κ C
  onInput i x m :=
    let step := match x with
      | .startSession sid => fpakeOnInput i (.newSession sid pw) m.pake
      | .poll sid => fpakeOnInput i (.poll sid) m.pake
    pure (step.1, { m with pake := step.2 })
  onBackdoor q m := fpakeOnlineBackdoor sampleKey budget q m

/-- Multi-session online password-guessing game: samples `pw ← pwDist κ`, runs `A` and `Z`
against `fpakeOnlineMonitor sampleKey pw budget`, and outputs `true` iff any permitted `testPwd`
attempt compromised a session. -/
@[expose] noncomputable def pakeOnlineGuessGame {Key AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key) (pwDist : ℕ → ProbComp (List Bool)) (budget : ℕ)
    (A : ExecAdversary 2 PAKEPwdInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 PAKEPwdInput (PAKEOutput Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let getComp (m : PAKEOnlineState Key) : Bool := m.compromised
  (pwDist κ).eval.bind fun pw =>
    ((liftAdversary (A κ C)).init).eval.bind fun sA₀ =>
      ((fpakeOnlineMonitor sampleKey pw budget).init κ C).eval.bind fun sP₀ =>
        (Machine.closeEval
          ((execMachine (fpakeOnlineMonitor sampleKey pw budget).toProtocol A κ C).runFrom
            (Z κ z) (sA₀, sP₀))).map fun (_, (_, m)) => getComp m

private theorem runWith_onlineBudget_le {Q S St α : Type} {spec : Q → Type}
    (μ : PMF (List Bool)) (ε : ℝ≥0∞) (hε : ∀ w, μ w ≤ ε) (b : ℕ)
    (o : List Bool → (q : Q) → StateT St PMF (spec q)) (e : List Bool → S → List (List Bool) → St)
    (f : St → Bool) (hf : ∀ pw s gs, f (e pw s gs) = false)
    (hstep : ∀ q s gs, (∃ d : PMF (spec q × S), ∀ pw, o pw q (e pw s gs) =
        d.map fun y => (y.1, e pw y.2 gs)) ∨ (∃ pwG r s', gs.length < b ∧ ∀ pw, pw ≠ pwG →
        o pw q (e pw s gs) = PMF.pure (r, e pw s' (pwG :: gs))))
    (prog : ProbOracleComp spec α) (s : S) (gs : List (List Bool)) :
    (μ.bind fun pw => (ProbOracleComp.runWith (o pw) prog (e pw s gs)).map fun x => f x.2) true ≤
      ((b - gs.length : ℕ) : ℝ≥0∞) * ε := by
  induction prog using ProbOracleComp.induction generalizing s gs with
  | pure a => simp [ProbOracleComp.runWith_pure, hf]
  | sample_bind n cont ih =>
    simp_rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    rw [PMF.bind_comm]
    exact Probability.PMF.bind_apply_le_on_support _ fun r _ => ih r s gs
  | query_bind q cont ih =>
    simp_rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rcases hstep q s gs with ⟨d, hEq⟩ | ⟨pwG, r, s', hlt, hEq⟩
    · simp_rw [hEq, PMF.bind_map]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_apply_le_on_support _ fun ⟨r, s'⟩ _ => ih r s' gs
    · rw [PMF.bind_apply]
      calc _ ≤ ∑' pw, ((if pw = pwG then μ pw else 0) + μ pw * ((ProbOracleComp.runWith (o pw)
            (cont r) (e pw s' (pwG :: gs))).map fun x => f x.2) true) := tsum_le_tsum fun pw =>
          if heq : pw = pwG then heq ▸ (ite_eq_left rfl).symm ▸
            (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)).trans le_self_add
          else by rw [hEq pw heq, PMF.pure_bind, ite_eq_right heq, zero_add]
        _ = μ pwG + _ := by rw [tsum_add, tsum_ite_eq, PMF.bind_apply]
        _ ≤ ε + ((b - (pwG :: gs).length : ℕ) : ℝ≥0∞) * ε := add_le_add (hε pwG) (ih r s' _)
        _ = ((b - gs.length : ℕ) : ℝ≥0∞) * ε := by
            rw [List.length_cons, show b - gs.length = 1 + (b - (gs.length + 1)) by omega,
              Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Concrete multi-session online password-guessing bound (`q * ε`):** caps compromise under
`fpakeOnlineMonitor` at `(budget : ℝ≥0) * ε κ` when every password has mass at most `ε κ`. -/
theorem fpake_onlineGuess_succWithin {Key AdvQ AdvR : Type} {Resource : Type*}
    (sampleKey : ℕ → ProbComp Key) (pwDist : ℕ → ProbComp (List Bool)) (budget : ℕ)
    (A : ExecAdversary 2 PAKEPwdInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 PAKEPwdInput (PAKEOutput Key) AdvQ AdvR → Prop)
    (ε : ℕ → ℝ≥0) (hε : ∀ κ w, (pwDist κ).eval w ≤ ε κ) :
    Game.SuccWithin (pakeOnlineGuessGame sampleKey pwDist budget A C z) Within
      (fun κ _ => (budget : ℝ≥0) * ε κ) := by
  intro κ _ Z _
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [PMF.toOuterMeasure_apply_singleton, pakeOnlineGuessGame]
  pmf_hoist ((liftAdversary (A κ C)).init).eval
  refine Probability.PMF.bind_apply_le_on_support _ fun sA₀ _ => ?_
  let sp (pw : List Bool) (r : PAKEPartyRecord Key) := { r with password := pw }
  let eb pw s gs : PAKEOnlineState Key := { pake := mapRecords (sp pw) s, guesses := gs }
  let x0 : PAKEPwdInput → PAKEInput | .startSession s => .newSession s [] | .poll s => .poll s
  let in0 i x (u : PAKEState Key) : ProbComp _ := pure (fpakeOnInput i (x0 x) u)
  let M pw := fpakeOnlineMonitor sampleKey pw budget
  have hle := runWith_onlineBudget_le (pwDist κ).eval (ε κ) (hε κ) budget
    (fun pw => routerStep C (fun i x m => ((M pw).onInput i x).run m)
      (fpakeOnlineBackdoor sampleKey budget)) eb PAKEOnlineState.compromised (fun _ _ _ => rfl)
    (fun q s gs => by
    let s' := mapRecords (sp []) s
    have hcomp pw : eb pw s' gs = eb pw s gs := by simp [eb, s', mapRecords, sp, List.map_map]
    by_cases ht : ∃ sid p pwG, q = .inr (.inr (.testPwd sid p pwG))
    · rcases ht with ⟨sid, p, pwG, rfl⟩
      cases hr : s.getRecord p sid with
      | none => exact Or.inl ⟨PMF.pure (.inr (.testResult false), s), fun pw => by
          simp [routerStep, fpakeOnlineBackdoor, eb, mapRecords_getRecord, hr, PMF.pure_map]⟩
      | some rec =>
        by_cases hg : (rec.status == .fresh && rec.key.isNone && decide (gs.length < budget))
        · refine Or.inr ⟨pwG, .inr (.testResult false), s.setRecord p sid { rec with status :=
            .interrupted }, decide_eq_true_eq.mp (Bool.and_eq_true .. |>.mp hg).2, fun pw hne => by
            simp [routerStep, fpakeOnlineBackdoor, eb, mapRecords_getRecord, hr, sp, hg,
              beq_false_of_ne (Ne.symm hne), mapRecords_setRecord, PMF.pure_map]⟩
        · exact Or.inl ⟨PMF.pure (.inr (.testResult false), s), fun pw => by
            simp [routerStep, fpakeOnlineBackdoor, eb, mapRecords_getRecord, hr, sp, hg,
              PMF.pure_map]⟩
    · refine Or.inl ⟨routerStep C in0 (fpakeOnBackdoor sampleKey) q s', fun pw =>
        (hcomp pw ▸ routerStep_map C (fun u => eb pw u gs) in0 (fpakeOnBackdoor sampleKey) _
          (fpakeOnlineBackdoor sampleKey budget) q s' ?_ ?_).symm⟩
      · intro i x _
        have hm := mapRecords_fpakeOnInput id id (fun _ => rfl) (sp pw) (fun _ => by simp [sp])
          (fun _ => pw) (fun _ => rfl) i (x0 x) s'
        cases x <;> simp [M, in0, x0, fpakeOnlineMonitor, StateT.run, eb, PMF.pure_map, ← hm]
      · intro bq hb
        cases hbq : bq with
        | testPwd _ _ _ => exact (ht ⟨_, _, _, hbq ▸ hb⟩).elim
        | _ =>
          have hm := mapRecords_fpakeOnBackdoor sampleKey sampleKey id (fun _ => PMF.map_id _)
            (sp pw) (fun _ => rfl) (fun _ => by simp [sp]) (fun _ _ => rfl) s' bq (hbq ▸ rfl)
            fun _ _ _ _ h₁ h₂ => by
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (mapRecords_getRecord _ s .. ▸ h₁)
              obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp (mapRecords_getRecord _ s .. ▸ h₂)
              simp [sp]
          simp only [hbq, mapBackQ, Option.map_id, id_eq] at hm
          simp only [fpakeOnlineBackdoor, eb, ProbComp.eval_map, ← hm, PMF.map_comp,
            Function.comp_def])
    ((liftAdversary (A κ C)).runFrom (Z κ z) sA₀) (initState κ C) []
  refine Eq.trans_le (congrArg (fun d : PMF Bool => d true)
    (congrArg (PMF.bind _) (funext fun pw => ?_)))
    (by simpa only [List.length_nil, Nat.sub_zero, ENNReal.coe_mul, ENNReal.coe_natCast] using hle)
  refine (congrArg (PMF.bind · _) (by simp [M, fpakeOnlineMonitor, fpake, initState] :
    ((M pw).init κ C).eval = PMF.pure ({ pake := initState κ C } : (M pw).State))).trans ?_
  exact (PMF.pure_bind _ _).trans (execMachine_ideal_runFrom_map (M pw) A κ C (Z κ z) sA₀ _ _)

/-- **Uniform-password specialization (`q / |Pwd|`):** for uniform `pwLen κ`-bit passwords
(`|Pwd| = 2 ^ pwLen κ`), the online password-guessing probability within `budget` active `testPwd`
queries is at most `(budget : ℝ≥0) / (2 : ℝ≥0) ^ pwLen κ`. -/
theorem fpake_onlineGuess_uniform_succWithin {Key AdvQ AdvR : Type} {Resource : Type*}
    (sampleKey : ℕ → ProbComp Key) (pwLen : ℕ → ℕ) (budget : ℕ)
    (A : ExecAdversary 2 PAKEPwdInput (PAKEOutput Key) (PAKEBackQ Key) PAKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 PAKEPwdInput (PAKEOutput Key) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (pakeOnlineGuessGame sampleKey (fun κ => BitString.uniformBits (pwLen κ)) budget A C z)
      Within (fun κ _ => (budget : ℝ≥0) / (2 : ℝ≥0) ^ pwLen κ) := by
  simpa only [div_eq_mul_inv] using
    fpake_onlineGuess_succWithin sampleKey (fun κ => BitString.uniformBits (pwLen κ)) budget A C z
      Within (fun κ => ((2 : ℝ≥0) ^ pwLen κ)⁻¹) fun κ w => by
        rw [BitString.eval_uniformBits]
        refine (BitString.uniformList_apply_le (pwLen κ) w).trans_eq ?_
        rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- `2`-query online password-guessing attack: starts `(p, sid)` with the hidden password and
issues `testPwd sid p pw₀`. -/
@[expose] def pakeSingleTestAttack {Key : Type} (p : Fin 2) (sid : PAKESessionId)
    (pw₀ : List Bool) :
    Environment 2 PAKEPwdInput (PAKEOutput Key)
      (RoutedNetQ 2 PAKEPwdInput (PAKEBackQ Key)) (RoutedNetR (PAKEOutput Key) PAKEBackR) :=
  fun _ _ => do
    let _ ← queryParty p (.startSession sid)
    let _ ← queryAdv (.inr (.testPwd sid p pw₀))
    pure true

/-- `pakeSingleTestAttack` makes at most `2` oracle queries. -/
theorem pakeSingleTestAttack_isQueryBounded {Key : Type} (p : Fin 2) (sid : PAKESessionId)
    (pw₀ : List Bool) (κ : ℕ) (z : List Bool) :
    (pakeSingleTestAttack (Key := Key) p sid pw₀ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- **Exact `1 / |Pwd|` online attack tightness witness:** whenever `p ∉ C` and `1 ≤ budget`,
`pakeSingleTestAttack` succeeds with exact probability `((pwDist κ).eval pw₀).toNNReal`. -/
theorem succProbability_pakeSingleTestAttack_eq {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (pwDist : ℕ → ProbComp (List Bool)) {budget : ℕ} (hbudget : 1 ≤ budget)
    (C : Finset (Fin 2)) (p : Fin 2) (hp : p ∉ C) (sid : PAKESessionId) (pw₀ z : List Bool)
    (κ : ℕ) :
    Game.succProbability (pakeOnlineGuessGame sampleKey pwDist budget (dummyAdversary 2 _ _) C z
      (pakeSingleTestAttack p sid pw₀) κ) = ((pwDist κ).eval pw₀).toNNReal := by
  have hgame : pakeOnlineGuessGame sampleKey pwDist budget (dummyAdversary 2 _ _) C z
      (pakeSingleTestAttack p sid pw₀) κ = (pwDist κ).eval.map fun pw => decide (pw = pw₀) := by
    dsimp only [pakeOnlineGuessGame]
    refine congrArg (PMF.bind _) (funext fun pw => ?_)
    set F := fpakeOnlineMonitor sampleKey pw budget
    let s₀ : PAKEState Key := initState κ C
    let m₀ : F.State := ({ pake := s₀ } : PAKEOnlineState Key)
    let m₁ : PAKEOnlineState Key := { pake := s₀.setRecord p sid { password := pw } }
    let ok := pw₀ == pw
    let m₂ : PAKEOnlineState Key :=
      { pake := m₁.pake.setRecord p sid
          { password := pw, status := if ok then .compromised else .interrupted },
        guesses := [pw₀], compromised := ok }
    have hcorr : s₀.isCorrupt p = false := initState_isCorrupt_false κ C hp
    have hstep1 := execMachine_ideal_handle_inl_of_pure F (dummyAdversary 2 _ _) κ C hp
      (.startSession sid)
      ((PUnit.unit, m₀) : (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State)
      (r := none) (s' := m₁)
      (by
        change pure ((fpakeOnInput p (.newSession sid pw) s₀).1,
          { (m₀ : PAKEOnlineState Key) with pake := (fpakeOnInput p (.newSession sid pw) s₀).2 }) =
            pure (none, m₁)
        simp [fpakeOnInput, hcorr, m₀, m₁, show s₀.getRecord p sid = none from rfl])
    have hstep2 := execMachine_dummy_handle_inr_inr_of_pure F κ C (.testPwd sid p pw₀)
      ((PUnit.unit, m₁) : (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State)
      (r := .testResult ok) (s' := m₂)
      (by
        change fpakeOnlineBackdoor sampleKey budget (.testPwd sid p pw₀) m₁ =
          pure (.testResult ok, m₂)
        simp [fpakeOnlineBackdoor, m₁, m₂, ok, Nat.ne_of_gt hbudget])
    have hi : (F.init κ C).eval = PMF.pure m₀ := by
      simp [F, fpakeOnlineMonitor, fpake, m₀, s₀, initState]
    simp only [liftAdversary, Machine.liftRight, dummyAdversary, Machine.id, ProbComp.eval_pure,
      PMF.pure_bind]
    refine (congrArg (PMF.bind · _) hi).trans ?_
    refine (PMF.pure_bind _ _).trans ?_
    change (Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).runFrom
      (pakeSingleTestAttack p sid pw₀ κ z) (PUnit.unit, m₀))).map
        (fun (_, (_, m)) => (m : PAKEOnlineState Key).compromised) = _
    dsimp only [pakeSingleTestAttack]
    uc_norm [queryParty, queryAdv, hstep1, hstep2]
    by_cases h : pw = pw₀
    · subst h
      simp [m₂, ok]
    · simp [m₂, ok, h, beq_false_of_ne (Ne.symm h)]
  rw [Game.succProbability, hgame, Probability.PMF.map_decide_eq_apply_true]

/-! ### 3. Session-key challenge secrecy and leaky-backdoor separation -/

/-- Key-hidden `fpake` skeleton masking party `poll` outputs (`PAKEOutput Key` to
`PAKEOutput Unit`) while allowing parameterized backdoor behavior `onBack`. -/
@[expose] def pakeHiddenFunctionality {Key BackR : Type} (sampleKey : ℕ → ProbComp Key)
    (onBack : PAKEBackQ Key → PAKEState Key → ProbComp (BackR × PAKEState Key)) :
    IdealFunctionality 2 PAKEInput (PAKEOutput Unit) (PAKEBackQ Key) BackR where
  State := PAKEState Key
  init := (fpake sampleKey).init
  onInput i x s :=
    let p := fpakeOnInput i x s
    pure (p.1.map fun _ => .key (), p.2)
  onBackdoor := onBack

/-- Leaky backdoor exposing `rec.key` on `readSession` while preserving `fpakeOnBackdoor`. -/
@[expose] def pakeLeakyBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : PAKEBackQ Key) (s : PAKEState Key) :
    ProbComp ((Option Key × PAKEBackR) × PAKEState Key) :=
  let leak : Option Key := match q with
    | .readSession sid p => (s.getRecord p sid).bind PAKEPartyRecord.key
    | _ => none
  (fun (r, s') => ((leak, r), s')) <$> fpakeOnBackdoor sampleKey q s

/-- Seeded `PAKEState` holding one completed record `(p, sid)` with `(pw, st, some k)`. -/
@[expose] def pakeKeySeedState {Key : Type} (κ : ℕ) (C : Finset (Fin 2)) (p : Fin 2)
    (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus) (k : Key) : PAKEState Key :=
  { secParam := κ, corrupt0 := decide ((0 : Fin 2) ∈ C), corrupt1 := decide ((1 : Fin 2) ∈ C),
    sessions := [({ party := p, sid := sid }, { password := pw, status := st, key := some k })] }

/-- Real-vs-fresh session-key challenge game for `pakeHiddenFunctionality`. -/
@[expose] noncomputable def pakeKeyChallengeGame {Key BackR AdvQ AdvR : Type}
    (sampleKey : ℕ → ProbComp Key)
    (onBack : PAKEBackQ Key → PAKEState Key → ProbComp (BackR × PAKEState Key))
    (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus)
    (realKey : Bool)
    (A : ExecAdversary 2 PAKEInput (PAKEOutput Unit) (PAKEBackQ Key) BackR AdvQ AdvR)
    (z : List Bool)
    (Z : ℕ → List Bool → Key → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Unit) AdvQ AdvR)
      Bool) (κ : ℕ) : Game :=
  ProbComp.eval do
    let kReal ← sampleKey κ
    let kFresh ← sampleKey κ
    let sA₀ ← (liftAdversary (A κ C)).init
    Machine.closeProgram (Prod.fst <$>
      (execMachine (pakeHiddenFunctionality sampleKey onBack).toProtocol A κ C).runFrom
        (Z κ z (if realKey then kReal else kFresh))
        (sA₀, pakeKeySeedState κ C p sid pw st kReal))

/-- Real-key and fresh-key executions of `pakeKeyChallengeGame` coincide identically under
`pakeHiddenFunctionality` for every `C`, `A`, `Z`, `pw`, `st`, `z`, and `κ`. -/
theorem pakeKeyChallengeGame_eq {Key AdvQ AdvR : Type} (sampleKey : ℕ → ProbComp Key)
    (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus)
    (A : ExecAdversary 2 PAKEInput (PAKEOutput Unit) (PAKEBackQ Key) PAKEBackR AdvQ AdvR)
    (z : List Bool)
    (Z : ℕ → List Bool → Key → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Unit) AdvQ AdvR)
      Bool) (κ : ℕ) :
    pakeKeyChallengeGame sampleKey (fpakeOnBackdoor sampleKey) C p sid pw st false A z Z κ =
      pakeKeyChallengeGame sampleKey (fpakeOnBackdoor sampleKey) C p sid pw st true A z Z κ := by
  let F := pakeHiddenFunctionality sampleKey (fpakeOnBackdoor sampleKey)
  let erase (r : PAKEPartyRecord Key) : PAKEPartyRecord Unit :=
    { password := r.password, status := r.status, key := r.key.map fun _ => () }
  let sK₂ : ℕ → ProbComp Unit := fun k => (fun _ => ()) <$> sampleKey k
  let onIn₂ i x (s : PAKEState Unit) : ProbComp _ := pure (fpakeOnInput i x s)
  let onBk₂ (q : PAKEBackQ Key) s := fpakeOnBackdoor sK₂ (mapBackQ (fun _ => ()) q) s
  have hstep q s :=
    routerStep_map C (mapRecords erase) (fun i x s => (F.onInput i x).run s)
      (fun bq s => (F.onBackdoor bq).run s) onIn₂ onBk₂ q s
      (fun i x _ => by
        have h := mapRecords_fpakeOnInput (fun _ : Key => ()) (fun _ => .key ()) (fun _ => rfl)
          erase (fun _ => rfl) id (fun _ => rfl) i x s
        cases x <;> simpa only [onIn₂, F, pakeHiddenFunctionality, StateT.run, ProbComp.eval_pure,
          PMF.pure_map, id_eq] using congrArg PMF.pure h)
      (fun bq _ => by
        cases hbq : bq with
        | testPwd sid' p' pwG =>
          simp only [onBk₂, mapBackQ, F, pakeHiddenFunctionality, StateT.run, fpakeOnBackdoor,
            mapRecords_getRecord, ProbComp.eval_pure, PMF.pure_map]
          cases s.getRecord p' sid' with
          | none => rfl
          | some rec =>
            have hk : (rec.key.map fun _ => ()).isNone = rec.key.isNone := by cases rec.key <;> rfl
            simp only [Option.map_some, erase, hk]
            split_ifs <;> simp [mapRecords_setRecord]
        | _ =>
          exact hbq ▸ mapRecords_fpakeOnBackdoor sampleKey sK₂ (fun _ => ())
            (fun k => (ProbComp.eval_map _ _).symm) erase (fun _ => rfl) (fun _ => rfl)
            (fun _ _ => rfl) s bq (hbq ▸ rfl) fun _ _ _ _ _ _ => rfl)
  have hrun (kChal kReal : Key) (sA₀ : (liftAdversary (A κ C)).State) :
      (Machine.closeProgram (Prod.fst <$>
        (execMachine (pakeHiddenFunctionality sampleKey (fpakeOnBackdoor sampleKey)).toProtocol
          A κ C).runFrom (Z κ z kChal) (sA₀, pakeKeySeedState κ C p sid pw st kReal))).eval =
      (ProbOracleComp.runWith (routerStep C onIn₂ onBk₂)
        ((liftAdversary (A κ C)).runFrom (Z κ z kChal) sA₀)
        (pakeKeySeedState κ C p sid pw st ())).map fun x => x.1.1 :=
    (congrArg ProbComp.eval (Machine.closeProgram_map ..)).trans <|
      (ProbComp.eval_map ..).trans <|
        (execMachine_ideal_runFrom_map F A κ C (Z κ z kChal) sA₀
          (pakeKeySeedState κ C p sid pw st kReal) Prod.fst).trans <| by
          simpa only [PMF.map_comp, Function.comp_def, mapRecords, erase, pakeKeySeedState,
            List.map, Option.map] using congrArg (PMF.map Prod.fst)
            (ProbOracleComp.runWith_map_fst_of_represent
              (routerStep C (fun i x s => (F.onInput i x).run s)
                (fun bq s => (F.onBackdoor bq).run s))
              (routerStep C onIn₂ onBk₂) (mapRecords erase) hstep
              ((liftAdversary (A κ C)).runFrom (Z κ z kChal) sA₀)
              (pakeKeySeedState κ C p sid pw st kReal))
  dsimp only [pakeKeyChallengeGame]
  simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, hrun]
  pmf_swap

/-- **Concrete `0`-error session-key challenge secrecy** under `pakeHiddenFunctionality`. -/
theorem fpake_keyChallenge_indistinguishableWithin {Key AdvQ AdvR : Type} {Resource : Type*}
    (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId)
    (pw : List Bool) (st : PAKEStatus)
    (A : ExecAdversary 2 PAKEInput (PAKEOutput Unit) (PAKEBackQ Key) PAKEBackR AdvQ AdvR)
    (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → Key → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Unit) AdvQ AdvR)
        Bool) → Prop) :
    Game.IndistinguishableWithin
      (pakeKeyChallengeGame sampleKey (fpakeOnBackdoor sampleKey) C p sid pw st false A z)
      (pakeKeyChallengeGame sampleKey (fpakeOnBackdoor sampleKey) C p sid pw st true A z)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ Z _ =>
    pakeKeyChallengeGame_eq sampleKey C p sid pw st A z Z κ

/-- `1`-query key-challenge distinguisher against `pakeLeakyBackdoor`. -/
@[expose] def pakeLeakyKeyChallengeAttack {Key : Type} [DecidableEq Key] (p : Fin 2)
    (sid : PAKESessionId) (st : PAKEStatus) :
    ℕ → List Bool → Key → ProbOracleComp (execSpec 2 PAKEInput (PAKEOutput Unit)
      (RoutedNetQ 2 PAKEInput (PAKEBackQ Key))
      (RoutedNetR (PAKEOutput Unit) (Option Key × PAKEBackR))) Bool :=
  fun _ _ kChal => do
    let r ← queryAdv (.inr (.readSession sid p))
    pure (decide (r = .inr (some kChal, .sessionView (some { status := st, completed := true }))))

/-- `pakeLeakyKeyChallengeAttack` makes at most `1` oracle query. -/
theorem pakeLeakyKeyChallengeAttack_isQueryBounded {Key : Type} [DecidableEq Key] (p : Fin 2)
    (sid : PAKESessionId) (st : PAKEStatus) (κ : ℕ) (z : List Bool) (kChal : Key) :
    (pakeLeakyKeyChallengeAttack p sid st κ z kChal).IsQueryBounded 1 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Exact distinguishing advantage of `pakeLeakyKeyChallengeAttack` against `pakeLeakyBackdoor`:
`1 - Pr[kReal = kFresh]`. -/
theorem advantage_pakeLeakyKeyChallengeAttack_eq {Key : Type} [DecidableEq Key]
    (sampleKey : ℕ → ProbComp Key) (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId)
    (pw : List Bool) (st : PAKEStatus) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (pakeKeyChallengeGame sampleKey (pakeLeakyBackdoor sampleKey) C p sid pw st false
        (dummyAdversary 2 _ _) z (pakeLeakyKeyChallengeAttack p sid st) κ)
      (pakeKeyChallengeGame sampleKey (pakeLeakyBackdoor sampleKey) C p sid pw st true
        (dummyAdversary 2 _ _) z (pakeLeakyKeyChallengeAttack p sid st) κ) =
      1 - (∑' k : Key, (sampleKey κ).eval k * (sampleKey κ).eval k).toNNReal := by
  let F := pakeHiddenFunctionality sampleKey (pakeLeakyBackdoor sampleKey)
  have heval (b : Bool) : pakeKeyChallengeGame sampleKey (pakeLeakyBackdoor sampleKey) C p sid pw
      st b (dummyAdversary 2 _ _) z (pakeLeakyKeyChallengeAttack p sid st) κ =
      (sampleKey κ).eval.bind fun kReal => (sampleKey κ).eval.map fun kFresh =>
        decide (kReal = if b then kReal else kFresh) := by
    uc_norm [pakeKeyChallengeGame, liftAdversary, Machine.liftRight, dummyAdversary, Machine.id]
    refine congrArg (PMF.bind _) (funext fun kReal =>
      congrArg (PMF.bind _) (funext fun kFresh => ?_))
    let st₀ : (execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).State :=
      (PUnit.unit, pakeKeySeedState κ C p sid pw st kReal)
    have hstep := execMachine_dummy_handle_inr_inr_of_pure F κ C (.readSession sid p) st₀
      (r := (some kReal, .sessionView (some { status := st, completed := true })))
      (s' := pakeKeySeedState κ C p sid pw st kReal)
      (by
        change pakeLeakyBackdoor sampleKey (.readSession sid p)
            (pakeKeySeedState κ C p sid pw st kReal) = _
        simp only [pakeLeakyBackdoor, fpakeOnBackdoor, PAKEState.getView, pakeKeySeedState,
          PAKEState.getRecord, PAKEPartyRecord.toView, List.lookup_cons_eq_ite, ↓reduceIte,
          Option.bind_some, Option.map_some, Option.isSome_some, map_pure]
        rfl)
    change (Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ C).runFrom
      (pakeLeakyKeyChallengeAttack p sid st κ z (if b then kReal else kFresh)) st₀)).map
      Prod.fst = _
    dsimp only [pakeLeakyKeyChallengeAttack]
    uc_norm [queryAdv, hstep]
    cases b <;> simp
  have hcol : (pakeKeyChallengeGame sampleKey (pakeLeakyBackdoor sampleKey) C p sid pw st false
      (dummyAdversary 2 _ _) z (pakeLeakyKeyChallengeAttack p sid st) κ) true =
      ∑' k : Key, (sampleKey κ).eval k * (sampleKey κ).eval k := by
    rw [heval false, PMF.bind_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact tsum_congr fun kReal => congrArg ((sampleKey κ).eval kReal * ·)
      (by simpa only [eq_comm] using
        Probability.PMF.map_decide_eq_apply_true (sampleKey κ).eval kReal)
  have hle : (∑' k : Key, (sampleKey κ).eval k * (sampleKey κ).eval k).toNNReal ≤ 1 :=
    ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans (hcol ▸ PMF.coe_le_one _ true))
  have htrue : Game.succProbability (pakeKeyChallengeGame sampleKey (pakeLeakyBackdoor sampleKey)
      C p sid pw st true (dummyAdversary 2 _ _) z (pakeLeakyKeyChallengeAttack p sid st) κ) = 1 :=
    Game.succProbability_eq_one_of_support (by simp [heval true])
  rw [Game.advantage, htrue, Game.succProbability, hcol, nnDist_comm, NNReal.nnDist_eq,
    tsub_eq_zero_iff_le.mpr hle, max_eq_left zero_le]

/-! ### Boundary, non-vacuity, and negative-separation witnesses -/

/-- Closed-execution `0`-vs-`1` coin boundary: `pakeFreshNewKeyEnv` executes in `0` coins under
corrupted party `0 ∈ {0}`, whereas under honest party `0 ∉ ∅` it uses `≤ 1` coin and fails `0`. -/
private example :
    (exec (fpakeUniform fun _ => 2).toProtocol (dummyAdversary 2 _ _) {0}
      (pakeFreshNewKeyEnv 0 ⟨[]⟩ []) 0 []).IsQueryBounded 0 ∧
    (exec (fpakeUniform fun _ => 2).toProtocol (dummyAdversary 2 _ _) ∅
      (pakeFreshNewKeyEnv 0 ⟨[]⟩ []) 0 []).IsQueryBounded 1 ∧
    ¬ (exec (fpakeUniform fun _ => 2).toProtocol (dummyAdversary 2 _ _) ∅
      (pakeFreshNewKeyEnv 0 ⟨[]⟩ []) 0 []).IsQueryBounded 0 := by
  refine ⟨?_, exec_pakeFreshNewKeyEnv_isQueryBounded _ ∅ 0 ⟨[]⟩ [] [] 0,
    exec_pakeFreshNewKeyEnv_not_isQueryBounded_zero _ ∅ 0 (by simp) ⟨[]⟩ [] [] 0⟩
  rw [exec_pakeFreshNewKeyEnv_eq, ite_eq_left (by simp)]
  exact .pure _ 0

/-- Tight `1 / |Pwd|` online guessing boundary on uniform `2`-bit passwords (`|Pwd| = 4`,
`budget = 1`): `fpake_onlineGuess_uniform_succWithin` achieves `1 / 4`, while `2`-query
`pakeSingleTestAttack` refutes `1 / 5` via `Game.SuccWithin.not_of_lt`. -/
private example :
    let W := fun (κ q : ℕ) (Z : Environment 2 PAKEPwdInput (PAKEOutput (Fin 4)) _ _) =>
      (Z κ []).IsQueryBounded q
    let g := pakeOnlineGuessGame (fun _ => ProbComp.unifFin 3)
      (fun _ => BitString.uniformBits 2) 1 (dummyAdversary 2 _ _) ∅ []
    Game.SuccWithin g W (fun _ _ => 1 / 4) ∧ ¬ Game.SuccWithin g W (fun _ _ => 1 / 5) := by
  intro W g
  refine ⟨?_, ?_⟩
  · have h := fpake_onlineGuess_uniform_succWithin (fun _ => ProbComp.unifFin 3) (fun _ => 2) 1
      (dummyAdversary 2 _ _) ∅ [] W
    simpa [g, show (1 : ℝ≥0) / (2 : ℝ≥0) ^ 2 = 1 / 4 by norm_num] using h
  · refine Game.SuccWithin.not_of_lt 0 2 (pakeSingleTestAttack 0 ⟨[]⟩ [false, false])
      (pakeSingleTestAttack_isQueryBounded 0 ⟨[]⟩ [false, false] 0 []) ?_
    rw [succProbability_pakeSingleTestAttack_eq _ _ le_rfl ∅ 0 (by simp) ⟨[]⟩ [false, false] [] 0,
      BitString.eval_uniformBits, BitString.uniformList_apply]
    norm_num [ENNReal.toNNReal_ofNat]

/-- Non-bitstring `3`-password dictionary witness (`budget = 2` gives `2 / 3`, `budget = 0` gives
`0`) outside `BitString.uniformBits`. -/
private example :
    let pw3 : ℕ → ProbComp (List Bool) := fun _ =>
      (fun i : Fin 3 => match i with | 0 => [] | 1 => [true] | 2 => [false]) <$> ProbComp.unifFin 2
    let W := fun (_ _ : ℕ) (_ : Environment 2 PAKEPwdInput (PAKEOutput (Fin 4)) _ _) => True
    Game.SuccWithin (pakeOnlineGuessGame (fun _ => ProbComp.unifFin 3) pw3 2
      (dummyAdversary 2 _ _) ∅ []) W (fun _ _ => 2 / 3) ∧
    Game.SuccWithin (pakeOnlineGuessGame (fun _ => ProbComp.unifFin 3) pw3 0
      (dummyAdversary 2 _ _) ∅ []) W (fun _ _ => 0) := by
  intro pw3 W
  have hε : ∀ κ w, (pw3 κ).eval w ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := fun _ w => by
    simp only [pw3, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype,
      Fin.sum_univ_three, PMF.uniformOfFintype_apply, Fintype.card_fin]
    rcases w with _ | ⟨b, _ | _⟩
    · norm_num
    · cases b <;> norm_num
    · norm_num
  refine ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using fpake_onlineGuess_succWithin (fun _ => ProbComp.unifFin 3) pw3 2
      (dummyAdversary 2 _ _) ∅ [] W (fun _ => 1 / 3) hε
  · simpa using fpake_onlineGuess_succWithin (fun _ => ProbComp.unifFin 3) pw3 0
      (dummyAdversary 2 _ _) ∅ [] W (fun _ => 1 / 3) hε

/-- Session-key challenge secrecy vs leaky-backdoor separation on `Fin 4`: `fpakeOnBackdoor` gives
`0`-error secrecy at both `(.fresh, ∅)` and `(.interrupted, {1})`, whereas `pakeLeakyBackdoor`
suffers advantage `3 / 4` and refutes `1 / 2` via `Game.IndistinguishableWithin.not_of_lt`. -/
private example :
    let sK : ℕ → ProbComp (Fin 4) := fun _ => ProbComp.unifFin 3
    let W₁ := fun (κ q : ℕ) (Z : ℕ → List Bool → Fin 4 → ProbOracleComp _ Bool) =>
      ∀ k, (Z κ [] k).IsQueryBounded q
    let W₂ := fun (κ q : ℕ) (Z : ℕ → List Bool → Fin 4 → ProbOracleComp _ Bool) =>
      ∀ k, (Z κ [] k).IsQueryBounded q
    let gH C st b := pakeKeyChallengeGame sK (fpakeOnBackdoor sK) C 0 ⟨[]⟩ [] st b
      (dummyAdversary 2 _ _) []
    let gL b := pakeKeyChallengeGame sK (pakeLeakyBackdoor sK) ∅ 0 ⟨[]⟩ [] .fresh b
      (dummyAdversary 2 _ _) []
    Game.IndistinguishableWithin (gH ∅ .fresh false) (gH ∅ .fresh true) W₁ (fun _ _ => 0) ∧
    Game.IndistinguishableWithin (gH {1} .interrupted false) (gH {1} .interrupted true) W₁
      (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin (gL false) (gL true) W₂ (fun _ _ => 1 / 2) := by
  intro sK W₁ W₂ gH gL
  refine ⟨fpake_keyChallenge_indistinguishableWithin sK ∅ 0 ⟨[]⟩ [] .fresh _ [] W₁,
    fpake_keyChallenge_indistinguishableWithin sK {1} 0 ⟨[]⟩ [] .interrupted _ [] W₁, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 0 1 (pakeLeakyKeyChallengeAttack 0 ⟨[]⟩ .fresh)
    (fun k => pakeLeakyKeyChallengeAttack_isQueryBounded 0 ⟨[]⟩ .fresh 0 [] k) ?_
  rw [advantage_pakeLeakyKeyChallengeAttack_eq]
  have hsum : (∑' k : Fin 4, (sK 0).eval k * (sK 0).eval k) = (1 / 4 : ℝ≥0∞) := by
    rw [tsum_fintype]
    simp only [sK, ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin]
    norm_num [← mul_assoc, ENNReal.mul_inv_cancel]
  rw [hsum, ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat,
    ← NNReal.coe_lt_coe, NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
  norm_num

end Cslib.Crypto.Protocols.UC.PAKE
