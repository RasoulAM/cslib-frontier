/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.APAKE
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.QueriesSatisfy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Security Bounds, Privacy, and Sharp Separations for `fapake`

Original library characterizations (no cited theorem) over `Game.SuccWithin`,
`Game.IndistinguishableWithin`, and concrete call budgets for `fapake` and `fapakeUniform`
(`APAKE.lean`) in the statistical, unbounded-local-computation, call-bounded, static-corruption,
pull-based UC port model (`Execution.lean`, adapted from [Canetti2020], `#10521`, `#8377`):
(1) call budgets (`isBounded_execMachine_fapake`, `isQueryBounded_exec_fapake`,
`isQueryBounded_exec_fapakeUniform`); (2) invariants (`execMachine_fapake_uncompromised`,
`fapake_offlineHit_succWithin`, `fapake_fileIntegrity_succWithin`,
`fapake_keyConsistency_succWithin`); (3) privacy (`fapake_uncompromised_backdoor_hides_password`,
`fapake_clientPwdPrivacy_indistinguishableWithin`, `fapake_offlinePwdGuess_succWithin`);
(4) fresh-key guessing (`fapake_freshKeyGuess_succWithin`,
`fapakeUniform_freshKeyGuess_succWithin`); (5) sharp witnesses (`apakeOfflineAttackEnv`,
`apakeDictOfflineEnv`, `apakeConstFreshGuessEnv`).

## References
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.PAKE
open Cslib.ForMathlib.List (lookup_upsertAssoc upsertAssoc)
open ProbOracleComp (QueriesSatisfy runWith simulate simulate_bind simulate_query simulate_pure
  simulate_sample simulate_map simulate_simulate runWith_query runWith_bind runWith_pure
  runWith_sample_bind runWith_simulate sample_pure)
open APAKEState (getFile setFile getRecord setRecord getPendingReg setPendingReg isCorrupt
  sessionPassword hasPartnerKey)
open OracleComp (IsCostBounded)
open scoped ENNReal NNReal

variable {Key AdvQ AdvR α : Type} {Resource : Type*}

private abbrev DNetQ (Key : Type) := RoutedNetQ 2 APAKEInput (APAKEBackQ Key)
private abbrev DNetR (Key : Type) := RoutedNetR (APAKEOutput Key) APAKEBackR
private abbrev DAdv (Key : Type) := dummyAdversary 2 (DNetQ Key) (DNetR Key)
private def initState (Key : Type) (κ : ℕ) (C : Finset (Fin 2)) : APAKEState Key :=
  { secParam := κ, serverCorrupt := decide ((0 : Fin 2) ∈ C),
    clientCorrupt := decide ((1 : Fin 2) ∈ C) }
private def offSt (Key : Type) (κ : ℕ) (C : Finset (Fin 2)) (uid : APAKEUserId) (pw : List Bool)
    (comp : Bool) : APAKEState Key :=
  (((initState Key κ C).setPendingReg uid { password := pw, delivered := false }).setPendingReg uid
    { password := pw, delivered := true }).setFile uid
      { password := pw, compromised := decide ((0 : Fin 2) ∈ C) || comp }
private theorem queriesSatisfy_runFrom_of_link {P : (Fin 2 × APAKEInput) ⊕ DNetQ Key → Prop}
    {A : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin 2)}
    {prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) α}
    (h : QueriesSatisfy P ((liftAdversary (A κ C)).link prog))
    {sA₀ : (A κ C).State} (hsA : sA₀ ∈ (A κ C).init.eval.support) :
    QueriesSatisfy P ((liftAdversary (A κ C)).runFrom prog sA₀) :=
  (OracleComp.queriesSatisfy_map_iff Prod.fst _).mp
    ((OracleComp.QueriesSatisfy.bind_iff.mp h).2 sA₀ (ProbOracleComp.support_sample _ ▸ hsA))
private theorem uncomp_input_step (sk : ℕ → ProbComp Key) (kd : ℕ → Key → Bool) (uid : APAKEUserId)
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key)
    (hx : i = 0 → ∀ u, x = .compromiseFile u → u ≠ uid)
    (hnc : s.serverCorrupt = false) (hu : s.IsUncompromised uid) :
    (fapakeOnInput i x s).2.serverCorrupt = false ∧ (fapakeOnInput i x s).2.IsUncompromised uid :=
  have h := fapake_offlineTestPwd_requires_compromise sk (keyDom := kd) 0 ∅ uid
    (queryParty i x : APAKEProg Key (Option (APAKEOutput Key))) (.query <| match i, x, hx with
      | 0, .compromiseFile u, h => h rfl u rfl
      | 0, .storePwdFile _ _, _ | 0, .register _ _, _ | 0, .serverSession _ _, _
      | 0, .clientSession _ _ _, _ | 0, .poll _, _ | 1, _, _ => trivial)
    hnc hu (by
      uc_norm [queryParty]
      simp only [corruptRouter_handle_inl_of_notMem, Finset.notMem_empty, not_false_eq_true,
        IdealFunctionality.toProtocol, fapake, StateT.run, sample_pure]
      exact Machine.mem_support_closeEval_pure.mpr rfl) [] ⟨[]⟩
  ⟨h.1, h.2.1⟩
private theorem noComp_ne {uid u : APAKEUserId} : ∀ {i : Fin 2} {x : APAKEInput},
    (match (Sum.inl (i, x) : (Fin 2 × APAKEInput) ⊕ AdvQ) with
      | .inl (0, .compromiseFile v) => v ≠ uid | _ => True) →
    i = 0 → x = .compromiseFile u → u ≠ uid
  | 0, .compromiseFile _, hq, _, rfl => hq
private theorem uncomp_back_step (sk : ℕ → ProbComp Key) (kd : ℕ → Key → Bool) (uid : APAKEUserId)
    (bq : APAKEBackQ Key) {s : APAKEState Key} (hnc : s.serverCorrupt = false)
    (hu : s.IsUncompromised uid) {res : APAKEBackR × APAKEState Key}
    (hr : res ∈ (fapakeOnBackdoor sk bq s kd).eval.support) :
    res.2.serverCorrupt = false ∧ res.2.IsUncompromised uid :=
  let h := fapake_unrestricted_backdoor_preserves_uncompromised sk uid (queryNet bq) hnc hu
    (by simpa [queryNet, runWith_query] using hr) [] ⟨[]⟩
  ⟨h.1, h.2.1⟩
private theorem uncomp_reject (sk : ℕ → ProbComp Key) (kd : ℕ → Key → Bool) (uid : APAKEUserId)
    {s : APAKEState Key} (hnc : s.serverCorrupt = false) (hu : s.IsUncompromised uid)
    (pwG : List Bool) (sid : PAKESessionId) :
    fapakeOnBackdoor sk (.offlineTestPwd uid pwG) s kd = pure (.testResult false, s) ∧
    fapakeOnBackdoor sk (.impersonate sid uid) s kd = pure (.testResult false, s) :=
  (fapake_unrestricted_backdoor_preserves_uncompromised sk uid (pure ()) hnc hu
    (show ((), s) ∈ _ by simp [runWith_pure]) pwG sid).2.2
private theorem viewEquiv_uncomp_right {s₁ s₂ : APAKEState Key} (heq : s₁.ViewEquiv s₂)
    (hu : ∀ u, s₁.IsUncompromised u) (u : APAKEUserId) : s₂.IsUncompromised u := fun f hf => by
  have hm := heq.getFile_map_eq u
  cases hf₁ : s₁.getFile u with
  | none => simp [hf₁, hf] at hm
  | some f₁ => exact (Option.some.inj (by simpa [hf₁, hf] using hm)) ▸ hu u f₁ hf₁

/-! ### 1. Tight concrete execution call budgets -/

section Budgets
variable {sampleKey : ℕ → ProbComp Key} {keyDom : ℕ → Key → Bool}
  {A : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR AdvQ AdvR}
  {C : Finset (Fin 2)} {Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR}

private theorem init_isQueryBounded {κ tA : ℕ} (hA : (A κ C).IsBounded tA) :
    (execMachine (fapake sampleKey keyDom).toProtocol A κ C).init.IsQueryBounded tA :=
  (execMachine_ideal_init_of_pure (fapake sampleKey keyDom) A κ C (sF := initState Key κ C) rfl) ▸
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1

/-- Tight per-activation call budget `tA * max B 1` for `fapake` (reusing `fapake_isBounded`). -/
theorem isBounded_execMachine_fapake {κ B tA : ℕ}
    (hF : ((fapake sampleKey keyDom).toProtocol κ C).IsBounded B) (hA : (A κ C).IsBounded tA) :
    (execMachine (fapake sampleKey keyDom).toProtocol A κ C).IsBounded (tA * max B 1) := by
  refine ⟨(init_isQueryBounded hA).mono (Nat.le_mul_of_pos_right tA (by omega)), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | qA
  · by_cases hi : i ∈ C
    · simpa [execMachine_handle_inl_of_mem _ A κ C hi] using IsCostBounded.pure (none, s) _
    · exact (execMachine_ideal_handle_inl_of_pure (fapake sampleKey keyDom) A κ C hi x s rfl) ▸
        .pure _ _
  · exact (execMachine_handle_inr _ A κ C qA s) ▸ (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQueryBounded_runFrom_max (isBounded_routeCorrupt C hF).2
        (Machine.isQueryBounded_liftRightProgram (partySpec 2 _ _) (hA.2 qA s.1)) s.2)

/-- Tight total-call budget `tA + qZ * max (tA * max B 1) 1` for `exec fapake` (`ucWithinCalls`). -/
theorem isQueryBounded_exec_fapake {κ B tA qZ : ℕ} {z : List Bool}
    (hF : ((fapake sampleKey keyDom).toProtocol κ C).IsBounded B) (hA : (A κ C).IsBounded tA)
    (hZ : ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (exec (fapake sampleKey keyDom).toProtocol A C Z κ z).IsQueryBounded
      (tA + qZ * max (tA * max B 1) 1) :=
  Machine.isQueryBounded_closeProgram
    ((Machine.isQueryBounded_sample (init_isQueryBounded hA)).bind fun s =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_runFrom_max (isBounded_execMachine_fapake hF hA).2 hZ s))

/-- Tight total-call budget `tA + qZ * max tA 1` for `fapakeUniform`. -/
theorem isQueryBounded_exec_fapakeUniform (keyLen : ℕ → ℕ)
    {A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR
      AdvQ AdvR} {Z : Environment 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR}
    {κ tA qZ : ℕ} {z : List Bool} (hA : (A κ C).IsBounded tA) (hZ : ucWithinCalls κ qZ ⟨C, Z, z⟩) :
    (exec (fapakeUniform keyLen).toProtocol A C Z κ z).IsQueryBounded (tA + qZ * max tA 1) := by
  have hF : ((fapakeUniform keyLen).toProtocol κ C).IsBounded 1 := by
    simpa only [Polynomial.eval_one] using fapakeUniform_polyBounded keyLen κ C
  simpa only [Nat.max_self, mul_one] using isQueryBounded_exec_fapake hF hA hZ

end Budgets

/-! ### 2. Compromise-gated `offlineTestPwd` invariants, file integrity, and key consistency -/

section Security
variable (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
  (A : ExecAdversary 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR AdvQ AdvR)
  (C : Finset (Fin 2))

/-- Excludes `.inl (0, .compromiseFile uid)` while allowing all other party/adversary queries. -/
@[expose] def APAKENoCompromise (uid : APAKEUserId)
    (prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) α) : Prop :=
  QueriesSatisfy (fun | .inl (0, .compromiseFile u) => u ≠ uid | _ => True) prog

/-- State of `fapakeOfflineMonitor`: `APAKEState` plus sticky `offlineHit` flag for `uid`. -/
structure APAKEOfflineState (Key : Type) : Type where
  /-- Underlying `fapake` state. -/
  apake : APAKEState Key
  /-- Whether any `offlineTestPwd uid _` query has returned `.testResult true`. -/
  offlineHit : Bool := false
  deriving DecidableEq, Repr

/-- Instrumented `fapake` setting `offlineHit` when `offlineTestPwd uid _` returns `true`. -/
@[expose] def fapakeOfflineMonitor (uid : APAKEUserId) :
    IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR where
  State := APAKEOfflineState Key
  init κ C := (APAKEOfflineState.mk · false) <$> (fapake sampleKey keyDom).init κ C
  onInput i x s :=
    pure ((fapakeOnInput i x s.apake).1, { s with apake := (fapakeOnInput i x s.apake).2 })
  onBackdoor q s := do
    let (r, s') ← fapakeOnBackdoor sampleKey q s.apake keyDom
    let hit := match q, r with
      | .offlineTestPwd u _, .testResult true => decide (u = uid) | _, _ => false
    return (r, { apake := s', offlineHit := s.offlineHit || hit })

/-- `fapakeOfflineMonitor` is observationally identical to `fapake` for every `(A, C, Z)`. -/
theorem exec_fapakeOfflineMonitor_eq (uid : APAKEUserId)
    (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fapakeOfflineMonitor sampleKey keyDom uid).toProtocol A C Z κ z =
      exec (fapake sampleKey keyDom).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z APAKEOfflineState.apake rfl fun q s => ?_
  rcases q with ⟨i, x⟩ | bq <;>
    simp [IdealFunctionality.toProtocol, fapakeOfflineMonitor, fapake, StateT.run, sample_pure]

/-- Offline-test game: runs `Z κ z` against `fapakeOfflineMonitor`, winning on `offlineHit`. -/
@[expose] noncomputable def apakeOfflineHitGame (uid : APAKEUserId) (z : List Bool)
    (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fapakeOfflineMonitor sampleKey keyDom uid).toProtocol A κ C
  (Machine.closeProgram ((ProbOracleComp.sample M.init >>= M.runFrom (Z κ z)) >>=
    fun (_, st₁) => pure st₁.2.offlineHit)).eval

/-- Lifts `fapake_offlineTestPwd_requires_compromise` to `execMachine` under `0 ∉ C`. -/
theorem execMachine_fapake_uncompromised (κ : ℕ) (h0 : (0 : Fin 2) ∉ C) (uid : APAKEUserId)
    (prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) α)
    (hprog : APAKENoCompromise uid prog)
    {st₀ st₁ : (execMachine (fapake sampleKey keyDom).toProtocol A κ C).State}
    (hnc₀ : st₀.2.serverCorrupt = false) (hu₀ : st₀.2.IsUncompromised uid) {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fapake sampleKey keyDom).toProtocol A κ C).runFrom prog st₀)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    st₁.2.serverCorrupt = false ∧ st₁.2.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) st₁.2 keyDom =
      pure (.testResult false, st₁.2) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) st₁.2 keyDom =
      pure (.testResult false, st₁.2) := by
  have hinv := execMachine_ideal_invariant_of_mem_support_runFrom (fapake sampleKey keyDom) A κ C
    (fun | .inl (0, .compromiseFile u) => u ≠ uid | _ => True)
    (fun s => s.serverCorrupt = false ∧ s.IsUncompromised uid)
    (fun i x s hq _ ⟨hnc, hu⟩ _ hr => by
      supp_cases hr [fapake, StateT.run]
      exact uncomp_input_step sampleKey keyDom uid i x s (fun hi _ hx' => noComp_ne hq hi hx')
        hnc hu)
    (fun i x s hi ⟨hnc, hu⟩ _ hr => by
      supp_cases hr [fapake, StateT.run]
      exact uncomp_input_step sampleKey keyDom uid i x s (fun h => absurd (h ▸ hi) h0) hnc hu)
    (fun bq _ ⟨hnc, hu⟩ _ hr => uncomp_back_step sampleKey keyDom uid bq hnc hu hr)
    prog hprog ⟨hnc₀, hu₀⟩ hx
  exact ⟨hinv.1, hinv.2, uncomp_reject sampleKey keyDom uid hinv.1 hinv.2 pwGuess sid⟩

/-- Unconditional `0`-error offline-test rejection for `0 ∉ C` and `APAKENoCompromise`. -/
theorem fapake_offlineHit_succWithin (uid : APAKEUserId) (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR → Prop)
    (hNoComp : ∀ κ r Z, Within κ r Z → APAKENoCompromise uid (Z κ z)) :
    Game.SuccWithin (apakeOfflineHitGame sampleKey keyDom A C uid z) Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ r Z hW _ hb => ?_
  uc_norm [apakeOfflineHitGame] at hb
  supp_cases hb with ⟨⟨_, sF₀⟩, hst₀, ⟨_, st₁⟩, hrun, rfl⟩
  have hsf : sF₀ = { apake := initState Key κ C } := mem_support_execMachine_ideal_init_of_pure
    (by simp [fapakeOfflineMonitor, fapake, initState]) hst₀
  let P (s : APAKEOfflineState Key) : Prop :=
    s.apake.serverCorrupt = false ∧ s.apake.IsUncompromised uid ∧ s.offlineHit = false
  have hin i x s (hx : i = 0 → ∀ u, x = .compromiseFile u → u ≠ uid) (hs : P s)
      {p} (hr : p ∈ ((fapakeOfflineMonitor sampleKey keyDom uid).onInput i x s).eval.support) :
      P p.2 := by
    supp_cases hr [fapakeOfflineMonitor]
    have h := uncomp_input_step sampleKey keyDom uid i x s.apake hx hs.1 hs.2.1
    exact ⟨h.1, h.2, hs.2.2⟩
  refine (execMachine_ideal_invariant_of_mem_support_runFrom
    (fapakeOfflineMonitor sampleKey keyDom uid) A κ C
    (fun | .inl (0, .compromiseFile u) => u ≠ uid | _ => True) P
    (fun i x s hq _ hs _ hr => hin i x s (fun hi _ hx' => noComp_ne hq hi hx') hs hr)
    (fun i x s hi hs _ hr => hin i x s (fun h => absurd (h ▸ hi) h0) hs hr)
    (fun bq _ ⟨hnc, hu, hf⟩ _ hr => by
      supp_cases hr [fapakeOfflineMonitor, StateT.run] with ⟨⟨rb, sb⟩, hrb, rfl⟩
      have hs' := uncomp_back_step sampleKey keyDom uid bq hnc hu hrb
      refine ⟨hs'.1, hs'.2, Bool.or_eq_false_iff.mpr ⟨hf, ?_⟩⟩
      split
      · exact decide_eq_false fun h => by
          subst h
          simp_all [(uncomp_reject sampleKey keyDom _ hnc hu _ ⟨[]⟩).1]
      · rfl)
    (Z κ z) (hNoComp κ r Z hW) (hsf ▸ ⟨decide_eq_false h0, (fun _ h => by cases h), rfl⟩) hrun).2.2

private abbrev FilePres (uid : APAKEUserId) (f₀ : APAKEFileRecord) (s : APAKEState Key) : Prop :=
  ∃ f₁, s.getFile uid = some f₁ ∧ f₁.password = f₀.password ∧
    (f₀.compromised = true → f₁.compromised = true)
private theorem file_put_pres {s : APAKEState Key} {uid u : APAKEUserId} {f₀ f : APAKEFileRecord}
    (hs : FilePres uid f₀ s) (hn : s.getFile u = none) : FilePres uid f₀ (s.setFile u f) :=
  let ⟨f₁, hf₁, hp, hc⟩ := hs
  ⟨f₁, by simp [show uid ≠ u from fun h => by simp [h, hn] at hf₁, hf₁], hp, hc⟩
private theorem file_cmp_pres {s : APAKEState Key} {uid u : APAKEUserId} {f₀ f : APAKEFileRecord}
    (hs : FilePres uid f₀ s) (hg : s.getFile u = some f) :
    FilePres uid f₀ (s.setFile u { f with compromised := true }) := by
  rcases hs with ⟨f₁, hf₁, hp, hc⟩
  by_cases h : uid = u
  · exact ⟨{ f with compromised := true }, by simp [h],
      Option.some.inj (hg.symm.trans (h ▸ hf₁)) ▸ hp, fun _ => rfl⟩
  · exact ⟨f₁, by simp [h, hf₁], hp, hc⟩
private theorem fapake_backdoor_file_sec (bq : APAKEBackQ Key) {s : APAKEState Key}
    {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey bq s keyDom).eval.support) :
    r.2.secParam = s.secParam ∧ r.2.clientCorrupt = s.clientCorrupt ∧
      ∀ uid f₀, FilePres uid f₀ s → FilePres uid f₀ r.2 := by
  have id_ok {t : APAKEState Key} (ht : t.secParam = s.secParam)
      (hc : t.clientCorrupt = s.clientCorrupt) (hf : t.files = s.files) :
      t.secParam = s.secParam ∧ t.clientCorrupt = s.clientCorrupt ∧
        ∀ uid f₀, FilePres uid f₀ s → FilePres uid f₀ t :=
    ⟨ht, hc, fun uid f₀ h => by simpa only [FilePres, getFile, hf] using h⟩
  cases bq with
  | newKey sid p ck =>
    rcases mem_support_fapakeOnBackdoor_newKey sampleKey sid p ck s hr with
      ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact id_ok rfl rfl rfl
  | deliverRegister u =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getPendingReg u with
    | none => exact id_ok rfl rfl rfl
    | some _ =>
      dsimp only
      split_ifs <;> try exact id_ok rfl rfl rfl
      cases hg : (s.setPendingReg u _).getFile u with
      | none => exact ⟨rfl, rfl, fun _ _ h => file_put_pres h hg⟩
      | some _ => exact id_ok rfl rfl rfl
  | stealPwdFile u =>
    supp_cases hr [fapakeOnBackdoor]
    split_ifs <;> try exact id_ok rfl rfl rfl
    cases hg : s.getFile u with
    | none => exact id_ok rfl rfl rfl
    | some _ => exact ⟨rfl, rfl, fun _ _ h => file_cmp_pres h hg⟩
  | _ =>
    supp_cases hr [fapakeOnBackdoor]
    repeat (first | exact id_ok rfl rfl rfl | split)

/-- Write-once password-file integrity: once stored, `uid`'s password is fixed and flag monotone. -/
theorem execMachine_fapake_file_preserved (κ : ℕ) (uid : APAKEUserId) {file₀ : APAKEFileRecord}
    (prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) α)
    {st₀ st₁ : (execMachine (fapake sampleKey keyDom).toProtocol A κ C).State}
    (hf₀ : st₀.2.getFile uid = some file₀) {a : α} (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fapake sampleKey keyDom).toProtocol A κ C).runFrom prog st₀)).support) :
    ∃ file₁, st₁.2.getFile uid = some file₁ ∧ file₁.password = file₀.password ∧
      (file₀.compromised = true → file₁.compromised = true) := by
  have hin i x (s : APAKEState Key) (hs : FilePres uid file₀ s)
      {r : Option (APAKEOutput Key) × APAKEState Key}
      (hr : r ∈ (ProbComp.eval (pure (fapakeOnInput i x s))).support) : FilePres uid file₀ r.2 := by
    supp_cases hr [fapakeOnInput]
    split <;> try exact hs
    cases x with
    | storePwdFile u _ =>
      dsimp only
      split_ifs <;> try exact hs
      cases h : s.getFile u with
      | none => exact file_put_pres hs h
      | some _ => exact hs
    | compromiseFile u =>
      dsimp only
      split_ifs <;> try exact hs
      cases h : s.getFile u with
      | none => exact hs
      | some _ => exact file_cmp_pres hs h
    | _ =>
      dsimp only
      repeat (first | exact hs | split)
  exact execMachine_ideal_invariant_of_mem_support_runFrom (fapake sampleKey keyDom) A κ C
    (fun _ => True) (FilePres uid file₀)
    (fun i x s _ _ hs _ hr => hin i x s hs hr) (fun i x s _ hs _ hr => hin i x s hs hr)
    (fun bq _ hs _ hr => (fapake_backdoor_file_sec sampleKey keyDom bq hr).2.2 uid file₀ hs)
    prog (QueriesSatisfy.of_forall (fun _ => trivial) prog) ⟨file₀, hf₀, rfl, id⟩ hx

/-- File-integrity game: server `0` stores `(uid, pw)`; wins if stored password changes. -/
@[expose] noncomputable def apakeFileIntegrityGame (uid : APAKEUserId) (pw : List Bool)
    (z : List Bool) (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fapake sampleKey keyDom).toProtocol A κ C
  (Machine.closeProgram do
    let (_, st₁) ← ProbOracleComp.sample M.init >>= M.runFrom (queryParty 0 (.storePwdFile uid pw))
    let (_, st₂) ← M.runFrom (Z κ z) st₁
    return decide ((st₂.2.getFile uid).map APAKEFileRecord.password ≠ some pw)).eval

/-- Unconditional `0`-error password-file integrity whenever server `0 ∉ C`. -/
theorem fapake_fileIntegrity_succWithin (uid : APAKEUserId) (pw : List Bool) (h0 : (0 : Fin 2) ∉ C)
    (z : List Bool)
    (Within : ℕ → Resource → Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR → Prop) :
    Game.SuccWithin (apakeFileIntegrityGame sampleKey keyDom A C uid pw z) Within
      (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ _ Z _ _ hb => ?_
  uc_norm [apakeFileIntegrityGame] at hb
  supp_cases hb with ⟨⟨_, sF₀⟩, hst₀, ⟨_, sA₁, sF₁'⟩, hq, ⟨_, st₂⟩, hrun, rfl⟩
  have hsf : sF₀ = initState Key κ C := mem_support_execMachine_ideal_init_of_pure rfl hst₀
  obtain ⟨_, hsF₁, _, hst₁⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem h0 hq
  simp only [fapake, StateT.run, ProbComp.eval_pure] at hsF₁
  have he : sF₁' = (fapakeOnInput 0 (.storePwdFile uid pw) (initState Key κ C)).2 :=
    (hst₁.trans (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsF₁)).2).trans
      (congrArg (fun t => (fapakeOnInput 0 (.storePwdFile uid pw) t).2) hsf)
  obtain ⟨_, hf₁, hpw, _⟩ := execMachine_fapake_file_preserved sampleKey keyDom A C κ uid (Z κ z)
    (file₀ := { password := pw, compromised := false })
    ((congrArg (fun t : APAKEState Key => t.getFile uid) he).trans
      (by simp [fapakeOnInput, isCorrupt, initState, h0, getFile,
        setFile, lookup_upsertAssoc])) hrun
  simp [hf₁, hpw]

/-- Key-consistency game at `C = ∅`: wins iff polling `0` and `1` on `sid` yields distinct keys. -/
@[expose] noncomputable def apakeKeyConsistencyGame [DecidableEq Key] (sid : PAKESessionId)
    (z : List Bool) (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fapake sampleKey keyDom).toProtocol A κ ∅
  (Machine.closeProgram ((ProbOracleComp.sample M.init >>= M.runFrom (Z κ z)) >>= fun (_, st₁) =>
    pure (match (fapakeOnInput 0 (.poll sid) st₁.2).1, (fapakeOnInput 1 (.poll sid) st₁.2).1 with
      | some (.key k₀), some (.key k₁) => decide (k₀ ≠ k₁) | _, _ => false))).eval

/-- Unconditional `0`-error key consistency at `C = ∅` under `noServerOnlineTestPwd sid`. -/
theorem fapake_keyConsistency_succWithin [DecidableEq Key] (sid : PAKESessionId) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR → Prop)
    (hNoSrv : ∀ κ r Z, Within κ r Z →
      QueriesSatisfy (noServerOnlineTestPwd sid) (absorbAdversary ∅ A Z κ z)) :
    Game.SuccWithin (apakeKeyConsistencyGame sampleKey keyDom A sid z) Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_support_false fun κ r Z hW _ hb => ?_
  uc_norm [apakeKeyConsistencyGame] at hb
  supp_cases hb with ⟨⟨sA₀, sP₀⟩, hst₀, ⟨a, sA₁, s₁⟩, hrun, rfl⟩
  have hsp : sP₀ = initState Key κ ∅ := mem_support_execMachine_ideal_init_of_pure rfl hst₀
  subst hsp
  let R := corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)
  have hm := congrArg (fun m => (Machine.closeEval m).support)
    (Machine.runFrom_comp (liftAdversary (A κ ∅)) R (Z κ z) sA₀ (initState Key κ ∅)) ▸ hrun
  uc_norm [Machine.closeEval_map] at hm
  rcases (PMF.mem_support_map_iff _ _ _).mp hm with ⟨⟨⟨a', sA'⟩, s'⟩, hcr, heq⟩
  cases heq
  match h0 : (fapakeOnInput 0 (.poll sid) s').1, h1 : (fapakeOnInput 1 (.poll sid) s').1 with
  | some (.key _), some (.key _) =>
    exact decide_eq_false (not_not.mpr <| fapake_honest_partner_key_consistency sampleKey κ sid _
      (queriesSatisfy_runFrom_of_link (hNoSrv κ r Z hW) (mem_support_execMachine_init hst₀).1)
      ((PMF.mem_support_pure_iff _ _).mpr rfl) hcr h0 h1)
  | none, _ | some .abort, _ | some (.key _), none | some (.key _), some .abort => rfl

/-! ### 3. Uncompromised client-password privacy and offline dictionary bounds -/

/-- Uncompromised backdoor password hiding (reusing `fapake_backdoor_hides_password`). -/
theorem fapake_uncompromised_backdoor_hides_password
    (prog : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α)
    (hno : QueriesSatisfy (fun | .testPwd _ _ _ => False | _ => True) prog)
    {s₁ s₂ : APAKEState Key} (heq : s₁.ViewEquiv s₂)
    (hnc : s₁.serverCorrupt = false) (hu : ∀ u, s₁.IsUncompromised u) :
    (runWith (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) prog s₁).map Prod.fst =
      (runWith (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) prog s₂).map Prod.fst := by
  let strip : (q : APAKEBackQ Key) → ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) APAKEBackR
    | .offlineTestPwd _ _ | .impersonate _ _ => pure (.testResult false)
    | q => queryNet q
  let run (s : APAKEState Key) (p : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α) :=
    runWith (fun q t => (fapakeOnBackdoor sampleKey q t keyDom).eval) p s
  have hstrip (p : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α) :
      ∀ s, s.serverCorrupt = false → (∀ u, s.IsUncompromised u) →
        run s (simulate strip p) = run s p := by
    induction p using ProbOracleComp.induction with
    | pure _ => exact fun _ _ _ => by simp [run]
    | sample_bind _ _ ih =>
      exact fun s hs hu' => by
        simp only [run, simulate_bind, simulate_sample, runWith_sample_bind]
        exact congrArg _ (funext fun a => ih a s hs hu')
    | query_bind q _ ih =>
      intro s hs hu'
      cases q with
      | offlineTestPwd u g => simpa [run, strip,
          (uncomp_reject sampleKey keyDom u hs (hu' u) g ⟨[]⟩).1] using ih _ s hs hu'
      | impersonate sid u => simpa [run, strip,
          (uncomp_reject sampleKey keyDom u hs (hu' u) [] sid).2] using ih _ s hs hu'
      | _ =>
        simp only [run, strip, queryNet, simulate_bind, simulate_query, runWith_bind, runWith_query]
        exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s'⟩ hr =>
          ih r s' ((fapakeOnBackdoor_preserves_serverCorrupt sampleKey _ s hr).trans hs)
            fun u => (uncomp_back_step sampleKey keyDom u _ hs (hu' u) hr).2
  have hok : QueriesSatisfy (fun q => !q.isPasswordTest)
      (simulate strip prog) := hno.simulate fun q hq => by
    cases q with
    | testPwd _ _ _ => exact hq.elim
    | offlineTestPwd _ _ | impersonate _ _ => exact .pure _
    | _ => exact .query rfl
  change (run s₁ prog).map Prod.fst = (run s₂ prog).map Prod.fst
  rw [← hstrip prog s₁ hnc hu,
    ← hstrip prog s₂ (heq.serverCorrupt_eq ▸ hnc) (viewEquiv_uncomp_right heq hu)]
  exact fapake_backdoor_hides_password sampleKey (simulate strip prog) hok heq keyDom

/-- Rewrites passwords in client `1`'s `.register` and `.clientSession` inputs via `f`. -/
@[expose] def mapClientPwdInput (f : APAKEUserId → List Bool → List Bool) : APAKEInput → APAKEInput
  | .register uid pw => .register uid (f uid pw)
  | .clientSession sid uid pw => .clientSession sid uid (f uid pw)
  | x => x

/-- Environment adapter applying `mapClientPwdInput f` to every client-`1` party query in `Z`. -/
@[expose] def mapClientPwdEnv (f : APAKEUserId → List Bool → List Bool)
    (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) :
    Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR :=
  fun κ z => simulate (fun
    | .inl (i, x) => ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
        (.inl (i, if i = 1 then mapClientPwdInput f x else x))
    | .inr a => ProbOracleComp.query
        (spec := execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (.inr a)) (Z κ z)

/-- Privacy predicate: excludes server `compromiseFile`, party `.poll`, and online `testPwd`. -/
@[expose] def APAKEPrivQuery (Key : Type) :
    (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop
  | .inl (0, .compromiseFile _) => False
  | .inl (_, .poll _) => False
  | .inr (.inr (.testPwd _ _ _)) => False
  | _ => True

private def UncompView (s₁ s₂ : APAKEState Key) : Prop :=
  s₁.ViewEquiv s₂ ∧ s₁.serverCorrupt = false ∧ ∀ u, s₁.IsUncompromised u
private def pwdRewrite (Key AdvQ AdvR : Type) (f : APAKEUserId → List Bool → List Bool) :
    (q : (Fin 2 × APAKEInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
        (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR q)
  | .inl (i, x) => ProbOracleComp.query (spec := execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
      (.inl (i, if i = 1 then mapClientPwdInput f x else x))
  | .inr a => ProbOracleComp.query
      (spec := execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (.inr a)
private theorem uncompView_back_step (bq : APAKEBackQ Key)
    (hbq : match bq with | .testPwd _ _ _ => False | _ => True)
    {s₁ s₂ : APAKEState Key} (h : UncompView s₁ s₂) {r₁ r₂ : APAKEBackR × APAKEState Key}
    (hr₁ : r₁ ∈ (fapakeOnBackdoor sampleKey bq s₁ keyDom).eval.support)
    (hr₂ : r₂ ∈ (fapakeOnBackdoor sampleKey bq s₂ keyDom).eval.support) :
    r₁.1 = r₂.1 ∧ UncompView r₁.2 r₂.2 := by
  let bd q t := (fapakeOnBackdoor sampleKey q t keyDom).eval
  let probe : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) _ := queryNet bq >>= fun r =>
    queryNet .listFiles >>= fun fl => queryNet .listPendingRegs >>= fun pl =>
      queryNet .listSessions >>= fun sl => pure (r, fl, pl, sl)
  let obs (p : APAKEBackR × APAKEState Key) := (p.1, APAKEBackR.fileList p.2.fileViews,
    APAKEBackR.pendingRegList p.2.pendingRegViews, APAKEBackR.sessionList p.2.sessionViews)
  have hp t : (runWith bd probe t).map Prod.fst = (bd bq t).map obs := by
    simp [bd, probe, obs, queryNet, fapakeOnBackdoor, PMF.map, Function.comp_def]
  have heq : (bd bq s₁).map obs = (bd bq s₂).map obs := (hp s₁).symm.trans <|
    (fapake_uncompromised_backdoor_hides_password sampleKey keyDom probe
      ((QueriesSatisfy.query (by cases bq <;> exact hbq)).bind fun _ =>
        (QueriesSatisfy.query trivial).bind fun _ => (QueriesSatisfy.query trivial).bind fun _ =>
          (QueriesSatisfy.query trivial).bind fun _ => .pure _) h.1 h.2.1 h.2.2).trans (hp s₂)
  obtain ⟨r₂', hr₂', hobs'⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (heq ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨r₁, hr₁, rfl⟩)
  have hdet : obs r₂' = obs r₂ := by
    cases bq with
    | newKey sid p ck =>
      rcases mem_support_fapakeOnBackdoor_newKey sampleKey sid p ck s₂ hr₂' with
        ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      rcases mem_support_fapakeOnBackdoor_newKey sampleKey sid p ck s₂ hr₂ with
        ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp_all [obs, APAKESessionRecord.toView]
    | _ =>
      supp_cases hr₂' [bd, fapakeOnBackdoor]
      supp_cases hr₂ [bd, fapakeOnBackdoor]
      rfl
  obtain ⟨hr, hfl, hpl, hsl⟩ : r₁.1 = r₂.1 ∧ r₁.2.fileViews = r₂.2.fileViews ∧
      r₁.2.pendingRegViews = r₂.2.pendingRegViews ∧ r₁.2.sessionViews = r₂.2.sessionViews := by
    simpa [obs] using hobs'.symm.trans hdet
  have ⟨hf₁, hf₂, hs₁⟩ := And.intro (fapake_backdoor_file_sec sampleKey keyDom bq hr₁)
    (And.intro (fapake_backdoor_file_sec sampleKey keyDom bq hr₂)
      (fapakeOnBackdoor_preserves_serverCorrupt sampleKey bq s₁ hr₁))
  exact ⟨hr, ⟨hf₁.1.trans (h.1.secParam_eq.trans hf₂.1.symm), hs₁.trans (h.1.serverCorrupt_eq.trans
      (fapakeOnBackdoor_preserves_serverCorrupt sampleKey bq s₂ hr₂).symm),
    hf₁.2.1.trans (h.1.clientCorrupt_eq.trans hf₂.2.1.symm), hfl, hpl, hsl⟩,
    hs₁.trans h.2.1, fun u => (uncomp_back_step sampleKey keyDom u bq h.2.1 (h.2.2 u) hr₁).2⟩
private theorem uncompView_input_step (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (f : APAKEUserId → List Bool → List Bool) (i : Fin 2) (x : APAKEInput)
    (hx : match i, x with | 0, .compromiseFile _ => False | _, .poll _ => False | _, _ => True)
    {s₁ s₂ : APAKEState Key} (h : UncompView s₁ s₂) :
    let x₁ := if i = 1 then mapClientPwdInput f x else x
    (fapakeOnInput i x₁ s₁).1 = (fapakeOnInput i x s₂).1 ∧
      UncompView (fapakeOnInput i x₁ s₁).2 (fapakeOnInput i x s₂).2 := by
  have hnc₂ : s₂.serverCorrupt = false := h.1.serverCorrupt_eq ▸ h.2.1
  have hup x' (hno : i = 0 → ∀ u, x' = .compromiseFile u → False) :=
    And.intro ((fapakeOnInput_preserves_serverCorrupt i x' s₁).trans h.2.1) fun v =>
      (uncomp_input_step sampleKey keyDom v i x' s₁ (fun hi u hx' => (hno hi u hx').elim)
        h.2.1 (h.2.2 v)).2
  match i, hx with
  | 0, hx =>
    cases x with
    | poll _ | compromiseFile _ => exact hx.elim
    | storePwdFile u pw =>
      exact ⟨by
        simp only [fapakeOnInput, isCorrupt, h.2.1, hnc₂, show (0 : Fin 2) ≠ 1 by decide,
          ↓reduceIte, Bool.false_eq_true]
        cases s₁.getFile u <;> cases s₂.getFile u <;> rfl,
        h.1.storePwdFile 0 u pw pw, hup _ (by simp)⟩
    | register _ _ | clientSession _ _ _ =>
      simp [fapakeOnInput, isCorrupt, h.2.1, hnc₂, h]
    | serverSession sid u =>
      have ⟨hf, hv⟩ := And.intro (h.1.getFile_map_eq u) (h.1.getView_eq 0 sid)
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, fapakeOnInput, isCorrupt,
        h.2.1, hnc₂, Bool.false_eq_true]
      match hf₁ : s₁.getFile u, hf₂ : s₂.getFile u with
      | none, none => exact ⟨rfl, h⟩
      | none, some _ | some _, none => simp [hf₁, hf₂] at hf
      | some _, some _ =>
        match hr₁ : s₁.getRecord 0 sid, hr₂ : s₂.getRecord 0 sid with
        | none, none => exact ⟨rfl, ⟨h.1.secParam_eq, h.1.serverCorrupt_eq, h.1.clientCorrupt_eq,
            h.1.fileViews_eq, h.1.pendingRegViews_eq, by simp [h.1.sessionViews_eq]⟩, h.2⟩
        | none, some _ | some _, none => simp [APAKEState.getView, hr₁, hr₂] at hv
        | some _, some _ => exact ⟨rfl, h⟩
  | 1, hx =>
    cases x with
    | poll _ => exact hx.elim
    | register u pw =>
      exact ⟨by
        simp only [mapClientPwdInput, fapakeOnInput, isCorrupt, h.1.clientCorrupt_eq, ↓reduceIte]
        cases s₂.clientCorrupt <;> try rfl
        cases s₁.getPendingReg u <;> cases s₂.getPendingReg u <;> rfl,
        h.1.register 1 u (f u pw) pw, hup _ (by simp)⟩
    | clientSession sid u pw =>
      exact ⟨by
        simp only [mapClientPwdInput, fapakeOnInput, isCorrupt, h.1.clientCorrupt_eq, ↓reduceIte]
        cases s₂.clientCorrupt <;> try rfl
        cases s₁.getRecord 1 sid <;> cases s₂.getRecord 1 sid <;> rfl,
        h.1.clientSession sid u (f u pw) pw, hup _ (by simp)⟩
    | _ => simp [mapClientPwdInput, fapakeOnInput, isCorrupt, h.1.clientCorrupt_eq, h]
private theorem eval_router_uncompView (κ : ℕ) (f : APAKEUserId → List Bool → List Bool)
    (prog : APAKEProg Key α) (hprog : QueriesSatisfy (APAKEPrivQuery Key) prog)
    {s₁ s₂ : APAKEState Key} (hR : UncompView s₁ s₂) :
    (Machine.closeEval ((corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)).runFrom
      (simulate (pwdRewrite Key _ _ f) prog) s₁)).map Prod.fst =
      (Machine.closeEval ((corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)).runFrom
        prog s₂)).map Prod.fst := by
  let R := corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)
  let o : (q : _) → StateT R.State PMF _ := fun q s => Machine.closeEval ((R.handle q).run s)
  let o' : (q : _) → StateT R.State PMF _ := fun q s => runWith o (pwdRewrite Key _ _ f q) s
  let both (q : _) (bs : Bool × APAKEState Key) :=
    (if bs.1 then o' q bs.2 else o q bs.2).map fun p => (p.1, bs.1, p.2)
  have hlift (b : Bool) s : (runWith (if b then o' else o) prog s).map Prod.fst =
      (runWith both prog (b, s)).map Prod.fst := by
    simpa using ProbOracleComp.runWith_map_fst_simulation_of_queries (if b then o' else o) both
      (fun t => PMF.pure (b, t)) (fun _ => True) (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
      (fun q t _ _ => by cases b <;> uc_norm [both, PMF.map, Function.comp_def])
      prog s (QueriesSatisfy.of_forall (fun _ => trivial) _) trivial
  exact (congrArg (PMF.map Prod.fst) ((Machine.closeEval_runFrom R _ s₁).trans
    (runWith_simulate o _ prog s₁))).trans <| (hlift true s₁).trans <|
    (ProbOracleComp.runWith_map_fst_eq_of_rel_of_queries both (APAKEPrivQuery Key)
      (fun a b => a.1 = true ∧ b.1 = false ∧ UncompView a.2 b.2)
      (fun q hq {a b} ⟨hba, hbb, h⟩ _ hx _ hy => by
        simp only [both, hba, hbb, ↓reduceIte, Bool.false_eq_true] at hx hy
        obtain ⟨⟨rx, sx⟩, hx₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        obtain ⟨⟨ry, sy⟩, hy₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        have hpure {β : Type} {p t : β × R.State}
            (hp : p ∈ (Machine.closeEval (pure t)).support) : p = t :=
          (PMF.mem_support_pure_iff _ _).mp (Machine.closeEval_pure _ ▸ hp)
        rcases q with ⟨i, xi⟩ | (⟨i, xi⟩ | bq)
        · let x₁ := if i = 1 then mapClientPwdInput f xi else xi
          rw [show o' (.inl (i, xi)) a.2 = o (.inl (i, x₁)) a.2 from runWith_query o _ a.2] at hx₁
          simp only [o, R, corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _),
            IdealFunctionality.toProtocol, fapake, StateT.run, sample_pure] at hx₁ hy₁
          have hu := uncompView_input_step sampleKey keyDom f i xi
            (by fin_cases i <;> cases xi <;> exact hq) h
          exact ⟨(Prod.mk.inj (hpure hx₁)).1.trans (hu.1.trans (Prod.mk.inj (hpure hy₁)).1.symm),
            rfl, rfl, (Prod.mk.inj (hpure hx₁)).2.symm ▸ (Prod.mk.inj (hpure hy₁)).2.symm ▸ hu.2⟩
        · rw [show o' (.inr (.inl (i, xi))) a.2 = o _ a.2 from runWith_query o _ a.2] at hx₁
          simp only [o, R, corruptRouter_handle_inr_inl_of_notMem ∅ _ (Finset.notMem_empty _)]
            at hx₁ hy₁
          exact ⟨(Prod.mk.inj (hpure hx₁)).1.trans (Prod.mk.inj (hpure hy₁)).1.symm, rfl, rfl,
            (Prod.mk.inj (hpure hx₁)).2 ▸ (Prod.mk.inj (hpure hy₁)).2 ▸ h⟩
        · rw [show o' (.inr (.inr bq)) a.2 = o _ a.2 from runWith_query o _ a.2] at hx₁
          have hs (t : APAKEState Key) : o (.inr (.inr bq)) t = (fapakeOnBackdoor sampleKey bq t
              keyDom).eval.map fun p => ((Sum.inr p.1 : DNetR Key), p.2) := by
            simp only [o, R, corruptRouter_handle_inr_inr]
            uc_norm [Functor.map, StateT.map, IdealFunctionality.toProtocol, StateT.run, PMF.map,
              Function.comp_def]
          rcases (PMF.mem_support_map_iff _ _ _).mp (hs a.2 ▸ hx₁) with ⟨_, hp₁, hx'⟩
          rcases (PMF.mem_support_map_iff _ _ _).mp (hs b.2 ▸ hy₁) with ⟨_, hp₂, hy'⟩
          have hr := uncompView_back_step sampleKey keyDom bq (by cases bq <;> exact hq) h hp₁ hp₂
          exact ⟨(Prod.mk.inj hx').1 ▸ (Prod.mk.inj hy').1 ▸ congrArg Sum.inr hr.1, rfl, rfl,
            (Prod.mk.inj hx').2 ▸ (Prod.mk.inj hy').2 ▸ hr.2⟩)
      prog hprog ⟨rfl, rfl, hR⟩).trans <| (hlift false s₂).symm.trans
      (congrArg (PMF.map Prod.fst) (Machine.closeEval_runFrom R prog s₂)).symm
private theorem eval_execMachine_uncompView_id (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) α)
    (hprog : QueriesSatisfy (APAKEPrivQuery Key) ((liftAdversary (A κ ∅)).link prog))
    {s₁ s₂ : APAKEState Key} (hR : UncompView s₁ s₂) :
    ((A κ ∅).init.eval.bind fun sA => (Machine.closeEval
      ((execMachine (fapake sampleKey keyDom).toProtocol A κ ∅).runFrom prog (sA, s₁))).map
        Prod.fst) =
      ((A κ ∅).init.eval.bind fun sA => (Machine.closeEval
        ((execMachine (fapake sampleKey keyDom).toProtocol A κ ∅).runFrom prog (sA, s₂))).map
          Prod.fst) := by
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA hsA => ?_
  have hc (s : APAKEState Key) : (Machine.closeEval ((execMachine (fapake sampleKey
      keyDom).toProtocol A κ ∅).runFrom prog (sA, s))).map Prod.fst = ((Machine.closeEval
        ((corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)).runFrom
          ((liftAdversary (A κ ∅)).runFrom prog sA) s)).map Prod.fst).map Prod.fst :=
    (congrArg (fun m => (Machine.closeEval m).map Prod.fst) (Machine.runFrom_comp
      (liftAdversary (A κ ∅)) (corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅))
      prog sA s)).trans (by uc_norm [Machine.closeEval_map])
  have hid : pwdRewrite Key (DNetQ Key) (DNetR Key) (fun _ w => w) = ProbOracleComp.query :=
    funext fun | .inl (0, _) | .inr _ => rfl | .inl (1, x) => by cases x <;> rfl
  rw [hc s₁, hc s₂]
  have he := eval_router_uncompView sampleKey keyDom κ (fun _ w => w)
    ((liftAdversary (A κ ∅)).runFrom prog sA) (queriesSatisfy_runFrom_of_link hprog hsA) hR
  exact congrArg (PMF.map Prod.fst) (by rwa [hid, ProbOracleComp.simulate_query_self] at he)
private theorem absorbAdversary_mapClientPwdEnv (f : APAKEUserId → List Bool → List Bool)
    (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    absorbAdversary C A (mapClientPwdEnv f Z) κ z =
      mapClientPwdEnv f (absorbAdversary C A Z) κ z := by
  simp only [absorbAdversary, Machine.link, mapClientPwdEnv, simulate_bind,
    simulate_sample, simulate_map]
  refine bind_congr fun s => congrArg (Prod.fst <$> ·) ?_
  have hre : ∀ {Q R : Type}, pwdRewrite Key Q R f = (fun
      | .inl (i, x) => ProbOracleComp.query (spec := execSpec 2 APAKEInput (APAKEOutput Key) Q R)
          (.inl (i, if i = 1 then mapClientPwdInput f x else x))
      | .inr a => ProbOracleComp.query (spec := execSpec 2 APAKEInput (APAKEOutput Key) Q R)
          (.inr a)) := fun {_ _} => funext fun | .inl _ | .inr _ => rfl
  simpa only [Prod.map_id, id_map, id_eq, hre] using
    Machine.runFrom_simulate_left (liftAdversary (A κ C)) (liftAdversary (A κ C)) _root_.id
      (pwdRewrite Key _ _ f) (pwdRewrite Key _ _ f) (fun
        | .inl _, _ => by
          simp [pwdRewrite, liftAdversary, Machine.liftRight, StateT.lift, StateT.run,
            Machine.runFrom_query, Functor.map_map, Prod.map_id]
          rfl
        | .inr _, _ => by
          simp [pwdRewrite, liftAdversary, Machine.liftRight, StateT.run,
            Machine.liftRightProgram_eq_simulate, simulate_simulate, Prod.map_id]
          rfl) (Z κ z) s

/-- Exact UC execution invariance under `mapClientPwdEnv f` for `1 ∈ C` or `APAKEPrivQuery Key`. -/
theorem eval_exec_fapake_mapClientPwdEnv_eq (f : APAKEUserId → List Bool → List Bool)
    (Z : Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hPriv : (1 : Fin 2) ∉ C → (0 : Fin 2) ∉ C ∧
      QueriesSatisfy (APAKEPrivQuery Key) (absorbAdversary C A Z κ z)) :
    (exec (fapake sampleKey keyDom).toProtocol A C (mapClientPwdEnv f Z) κ z).eval =
      (exec (fapake sampleKey keyDom).toProtocol A C Z κ z).eval := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine congrArg (PMF.bind _) (funext fun st₀ => congrArg (PMF.map Prod.fst) ?_)
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom, mapClientPwdEnv, runWith_simulate]
    refine congrArg (fun o' => runWith o' (Z κ z) st₀) (funext₂ fun q s => ?_)
    match q with
    | .inl (0, _) | .inr _ => exact runWith_query _ _ s
    | .inl (1, _) => simp only [runWith_query, execMachine_handle_inl_of_mem _ A κ C h1]
  · obtain ⟨h0, hq⟩ := hPriv h1
    have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i => by fin_cases i <;> assumption
    subst hC
    rw [exec_eq_exec_dummy _ A, exec_eq_exec_dummy _ A, exec_dummyAdversary, exec_dummyAdversary,
      absorbAdversary_mapClientPwdEnv, Machine.eval_run_eq_bind_closeEval,
      Machine.eval_run_eq_bind_closeEval]
    rw [show (corruptRouter ∅ ((fapake sampleKey keyDom).toProtocol κ ∅)).init.eval =
        PMF.pure (initState Key κ ∅) by
      simp [corruptRouter, IdealFunctionality.toProtocol, fapake, initState]]
    uc_norm [mapClientPwdEnv]
    exact eval_router_uncompView sampleKey keyDom κ f (absorbAdversary ∅ A Z κ z) hq
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ h => by cases h⟩

/-- Unconditional `0`-error client-password privacy under `1 ∈ C` or `APAKEPrivQuery Key`. -/
theorem fapake_clientPwdPrivacy_indistinguishableWithin (f : APAKEUserId → List Bool → List Bool)
    (z : List Bool)
    (Within : ℕ → Resource → Environment 2 APAKEInput (APAKEOutput Key) AdvQ AdvR → Prop)
    (hPriv : (1 : Fin 2) ∉ C → (0 : Fin 2) ∉ C ∧ ∀ κ r Z, Within κ r Z →
      QueriesSatisfy (APAKEPrivQuery Key) (absorbAdversary C A Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fapake sampleKey keyDom).toProtocol A C (mapClientPwdEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (fapake sampleKey keyDom).toProtocol A C Z κ' z).eval)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ r Z hW =>
    eval_exec_fapake_mapClientPwdEnv_eq sampleKey keyDom A C f Z κ z
      fun h1 => ⟨(hPriv h1).1, (hPriv h1).2 κ r Z hW⟩

/-- Offline guessing game: draws `pw ← pwDist κ`, registers `(uid, pw)`, wins on `some pw`. -/
@[expose] noncomputable def apakeOfflinePwdGuessGame (pwDist : ℕ → ProbComp (List Bool))
    (uid : APAKEUserId) (z : List Bool) (Z : ℕ → List Bool →
      ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (Option (List Bool)))
    (κ : ℕ) : Game :=
  let M := execMachine (fapake sampleKey keyDom).toProtocol A κ C
  (Machine.closeProgram do
    let pw ← ProbOracleComp.sample (pwDist κ)
    let (_, st₁) ← ProbOracleComp.sample M.init >>= M.runFrom (queryParty 1 (.register uid pw))
    let (g, _) ← M.runFrom (Z κ z) st₁
    return decide (g = some pw)).eval

/-- Query-independent uncompromised offline guessing bound `ε κ` from max-point mass `ε κ`. -/
theorem fapake_offlinePwdGuess_succWithin (pwDist : ℕ → ProbComp (List Bool)) (uid : APAKEUserId)
    (z : List Bool) (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
        (Option (List Bool))) → Prop) (ε : ℕ → ℝ≥0) (hε : ∀ κ pw, (pwDist κ).eval pw ≤ ε κ)
    (hPriv : (1 : Fin 2) ∉ C → (0 : Fin 2) ∉ C ∧ ∀ κ r Z, Within κ r Z →
      QueriesSatisfy (APAKEPrivQuery Key) ((liftAdversary (A κ C)).link (Z κ z))) :
    Game.SuccWithin (apakeOfflinePwdGuessGame sampleKey keyDom A C pwDist uid z) Within
      (fun κ _ => ε κ) := by
  intro κ r Z hW
  let M := execMachine (fapake sampleKey keyDom).toProtocol A κ C
  let runFor (pw : List Bool) : PMF (Option (List Bool)) :=
    (A κ C).init.eval.bind fun sA =>
      (Machine.closeEval ((M.handle (.inl (1, .register uid pw))).run (sA, initState Key κ C))).bind
        fun (_, st₁) => (Machine.closeEval (M.runFrom (Z κ z) st₁)).map Prod.fst
  have hi := execMachine_ideal_init_of_pure (fapake sampleKey keyDom) A κ C
    (sF := initState Key κ C) rfl
  have hind (pw : List Bool) : runFor pw = runFor [] := by
    by_cases h1 : (1 : Fin 2) ∈ C
    · exact congrArg (PMF.bind _) (funext fun _ => by
        simp only [M, execMachine_handle_inl_of_mem _ A κ C h1])
    · obtain ⟨h0, hq⟩ := hPriv h1
      have hC : C = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i => by fin_cases i <;> assumption
      subst hC
      have hrf w : runFor w = (A κ ∅).init.eval.bind fun sA => (Machine.closeEval (M.runFrom (Z κ z)
          (sA, (fapakeOnInput 1 (.register uid w) (initState Key κ ∅)).2))).map Prod.fst :=
        congrArg (PMF.bind _) (funext fun sA => by
          dsimp only [runFor]
          rw [show (M.handle (.inl (1, .register uid w))).run (sA, initState Key κ ∅) =
            pure (none, (sA, (fapakeOnInput 1 (.register uid w) (initState Key κ ∅)).2)) from
            execMachine_ideal_handle_inl_of_pure (fapake sampleKey keyDom) A κ ∅ h1 _ _ rfl]
          uc_norm)
      rw [hrf pw, hrf []]
      exact eval_execMachine_uncompView_id sampleKey keyDom A κ (Z κ z) (hq κ r Z hW)
        (by simpa [mapClientPwdInput] using (uncompView_input_step sampleKey keyDom (fun _ _ => pw)
          1 (.register uid []) trivial
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ h => by cases h⟩).2)
  have hgame : apakeOfflinePwdGuessGame sampleKey keyDom A C pwDist uid z Z κ =
      (pwDist κ).eval.bind fun pw => (runFor []).bind fun g => PMF.pure (decide (g = some pw)) :=
    (show _ = (pwDist κ).eval.bind fun pw => (runFor pw).bind fun g =>
        PMF.pure (decide (g = some pw)) by
      uc_norm [apakeOfflinePwdGuessGame, M, runFor, hi, PMF.map, Function.comp_def,
        Machine.closeEval]).trans (congrArg _ (funext fun pw => congrArg (PMF.bind · _) (hind pw)))
  refine ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)
  rw [hgame, PMF.bind_comm, PMF.bind_apply]
  exact Probability.PMF.tsum_mul_le_of_forall_le (runFor []) fun
    | none => by simp
    | some pw => by
      simpa only [Option.some.injEq, Probability.PMF.bind_pure_decide_eq_apply_true] using hε κ pw

/-! ### 4. Session-key fresh-guess bounds -/

/-- Target session and candidate key returned by an adversary in `apakeFreshKeyGuessGame`. -/
structure APAKEKeyGuess (Key : Type) : Type where
  /-- Target session identifier. -/
  sid : PAKESessionId
  /-- Target party (`0` = server, `1` = client). -/
  party : Fin 2
  /-- Candidate session key. -/
  guess : Key
  deriving DecidableEq, Repr

/-- Adaptive fresh-key guessing game: wins if `(party, sid)` is unkeyed `fresh` and matches. -/
@[expose] noncomputable def apakeFreshKeyGuessGame [DecidableEq Key] (z : List Bool)
    (Z : ℕ → List Bool →
      ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR) (APAKEKeyGuess Key))
    (κ : ℕ) : Game :=
  let M := execMachine (fapake sampleKey keyDom).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (tg, st₁) ← M.runFrom (Z κ z) st₀
    match st₁.2.getRecord tg.party tg.sid with
    | some rec =>
      if rec.status == .fresh && rec.outcome.isNone &&
          (st₁.2.freshPartnerOutcome tg.party tg.sid rec).isNone then
        let (_, s₂) ← ProbOracleComp.sample
          (fapakeOnBackdoor sampleKey (.newKey tg.sid tg.party none) st₁.2 keyDom)
        return decide ((s₂.getRecord tg.party tg.sid).bind APAKESessionRecord.outcome =
          some (.key tg.guess))
      else return false
    | none => return false).eval

private def freshCheck [DecidableEq Key] (tg : APAKEKeyGuess Key) (s : APAKEState Key) :
    ProbOracleComp OracleSpec.empty Bool :=
  match s.getRecord tg.party tg.sid with
  | some rec =>
    if rec.status == .fresh && rec.outcome.isNone &&
        (s.freshPartnerOutcome tg.party tg.sid rec).isNone then
      ProbOracleComp.sample (fapakeOnBackdoor sampleKey (.newKey tg.sid tg.party none) s keyDom) >>=
        fun (_, s₂) => pure (decide ((s₂.getRecord tg.party tg.sid).bind
          APAKESessionRecord.outcome = some (.key tg.guess)))
    else pure false
  | none => pure false
private theorem eval_freshCheck_eq [DecidableEq Key] {tg : APAKEKeyGuess Key} {s : APAKEState Key}
    {rec : APAKESessionRecord Key} (hrec : s.getRecord tg.party tg.sid = some rec)
    (hst : rec.status = .fresh) (ho : rec.outcome = none)
    (hfo : s.freshPartnerOutcome tg.party tg.sid rec = none) :
    Machine.closeEval (freshCheck sampleKey keyDom tg s) =
      (sampleKey s.secParam).eval.map fun k => decide (k = tg.guess) := by
  have hbd : fapakeOnBackdoor sampleKey (.newKey tg.sid tg.party none) s keyDom =
      (fun k => (APAKEBackR.keyDelivered (some { rec with outcome := some (.key k) }.toView),
        s.setRecord tg.party tg.sid { rec with outcome := some (.key k) })) <$>
          sampleKey s.secParam := by simp [fapakeOnBackdoor, hrec, hst, ho, hfo]
  simp only [freshCheck, hrec, hst, ho, hfo, beq_self_eq_true, Option.isNone_none, Bool.and_self,
    ↓reduceIte, hbd]
  uc_norm
  simp [getRecord, setRecord, lookup_upsertAssoc, PMF.map, Function.comp_def]

/-- Adaptive fresh session-key guessing bound `ε κ` from max-point key probability `ε κ`. -/
theorem fapake_freshKeyGuess_succWithin [DecidableEq Key] (z : List Bool) (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) AdvQ AdvR)
        (APAKEKeyGuess Key)) → Prop) (ε : ℕ → ℝ≥0) (hε : ∀ κ k, (sampleKey κ).eval k ≤ ε κ) :
    Game.SuccWithin (apakeFreshKeyGuessGame sampleKey keyDom A C z) Within (fun κ _ => ε κ) := by
  intro κ _ Z _
  rw [show apakeFreshKeyGuessGame sampleKey keyDom A C z Z κ =
      ((execMachine (fapake sampleKey keyDom).toProtocol A κ C).init.eval.bind fun st₀ =>
        Machine.closeEval ((execMachine (fapake sampleKey keyDom).toProtocol A κ C).runFrom
          (Z κ z) st₀)).bind fun x => Machine.closeEval (freshCheck sampleKey keyDom x.1 x.2.2) by
    uc_norm [apakeFreshKeyGuessGame]]
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨tg, _, sF⟩ hx => ?_
  supp_cases hx with ⟨_, hst₀, hrun⟩
  have hin i x (s : APAKEState Key) (hs : s.secParam = κ)
      {r : Option (APAKEOutput Key) × APAKEState Key}
      (hr : r ∈ (ProbComp.eval (pure (fapakeOnInput i x s))).support) : r.2.secParam = κ := by
    supp_cases hr
    exact (fapakeOnInput_preserves_keysInDomain (keyDom := fun _ _ => true) i x s
      (fun _ _ _ _ _ _ => rfl)).1.trans hs
  have hsec : sF.secParam = κ := execMachine_ideal_invariant_of_mem_support_runFrom
    (fapake sampleKey keyDom) A κ C (fun _ => True) (fun s => s.secParam = κ)
    (fun i x s _ _ hs _ hr => hin i x s hs hr) (fun i x s _ hs _ hr => hin i x s hs hr)
    (fun bq _ hs _ hr => (fapake_backdoor_file_sec sampleKey keyDom bq hr).1.trans hs)
    (Z κ z) (QueriesSatisfy.of_forall (fun _ => trivial) _)
    (mem_support_execMachine_ideal_init_of_pure rfl hst₀ ▸ rfl) hrun
  cases hrec : sF.getRecord tg.party tg.sid with
  | none => simp [freshCheck, hrec, Game.succProbability]
  | some rec =>
    by_cases hg : (rec.status == .fresh && rec.outcome.isNone &&
        (sF.freshPartnerOutcome tg.party tg.sid rec).isNone) = true
    · obtain ⟨⟨hst, ho⟩, hfo⟩ := by simpa [Bool.and_eq_true] using hg
      rw [show Machine.closeEval (freshCheck sampleKey keyDom tg sF) = _ from
        eval_freshCheck_eq sampleKey keyDom hrec hst ho hfo, hsec, Game.succProbability,
        Probability.PMF.map_decide_eq_apply_true]
      exact ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans (hε κ tg.guess))
    · simp [freshCheck, hrec, hg, Game.succProbability]

omit C in
/-- Fresh-key guessing bound `((2 : ℝ≥0) ^ keyLen κ)⁻¹` for `fapakeUniform keyLen`. -/
theorem fapakeUniform_freshKeyGuess_succWithin (keyLen : ℕ → ℕ)
    (A : ExecAdversary 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR
      AdvQ AdvR) (C : Finset (Fin 2)) (z : List Bool) (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput (List Bool)) AdvQ AdvR)
        (APAKEKeyGuess (List Bool))) → Prop) :
    Game.SuccWithin (apakeFreshKeyGuessGame (fun κ => BitString.uniformBits (keyLen κ))
      (fun κ k => decide (k.length = keyLen κ)) A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹) :=
  fapake_freshKeyGuess_succWithin _ _ A C z Within _ fun κ k => by
    rw [BitString.eval_uniformBits, ENNReal.coe_inv (by positivity), ENNReal.coe_pow,
      ENNReal.coe_ofNat, ← one_div]
    exact BitString.uniformList_apply_le (keyLen κ) k

/-! ### 5. Sharp exact lower-bound witnesses -/

/-- `3`/`4`-query witness: registers `(uid, pw)`, delivers, optionally compromises, tests. -/
@[expose] def apakeOfflineAttackEnv (Key : Type) (uid : APAKEUserId) (pw : List Bool)
    (compromise : Bool) : Environment 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key)) (RoutedNetR (APAKEOutput Key) APAKEBackR) :=
  fun _ _ => do
    let _ ← queryParty 1 (.register uid pw)
    let _ ← queryAdv (.inr (.deliverRegister uid))
    let _ ← if compromise then queryParty 0 (.compromiseFile uid) else pure none
    let r ← queryAdv (.inr (.offlineTestPwd uid pw))
    return match r with | .inr (.testResult true) => true | _ => false

/-- `apakeOfflineAttackEnv` uses at most `4` calls when `compromise = true` and `3` otherwise. -/
theorem apakeOfflineAttackEnv_isQueryBounded (Key : Type) (uid : APAKEUserId) (pw : List Bool)
    (compromise : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (apakeOfflineAttackEnv Key uid pw compromise κ z)
      (if compromise then 4 else 3) := by
  cases compromise <;> dsimp only [apakeOfflineAttackEnv]
  · exact (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.pure _ 0).bind fun _ => (IsCostBounded.query _).bind fun _ => .pure _ 0
  · exact (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ => .pure _ 0

private theorem router_party_step {β : Type}
    (F : IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : APAKEInput) (s : F.State)
    {res : Option (APAKEOutput Key) × F.State} (h : (F.onInput i x).run s = pure res)
    (k : Option (APAKEOutput Key) → ProbOracleComp
      (protocolSpec 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom (k res.1) res.2 := by
  uc_norm [queryParty]
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  simp only [IdealFunctionality.toProtocol, StateT.run] at h ⊢
  rw [h]
  uc_norm
private theorem router_party_mem_step {β : Type}
    (F : IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR) (κ : ℕ)
    (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∈ C) (x : APAKEInput) (s : F.State)
    (k : Option (APAKEOutput Key) → ProbOracleComp
      (protocolSpec 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryParty i x >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom (k none) s := by
  uc_norm [queryParty]
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  uc_norm
private theorem router_back_step {β : Type}
    (F : IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR) (κ : ℕ)
    (C : Finset (Fin 2)) (q : APAKEBackQ Key) (s : F.State) {res : APAKEBackR × F.State}
    (h : (F.onBackdoor q).run s = pure res) (k : DNetR Key → ProbOracleComp
      (protocolSpec 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key)) β) :
    (corruptRouter C (F.toProtocol κ C)).runFrom (queryAdv (.inr q) >>= k) s =
      (corruptRouter C (F.toProtocol κ C)).runFrom (k (.inr res.1)) res.2 := by
  uc_norm [queryAdv]
  rw [corruptRouter_handle_inr_inr]
  exact (congrArg (fun m => m >>= fun p =>
    (corruptRouter C (F.toProtocol κ C)).runFrom (k p.1) p.2)
    (show ((Sum.inr <$> (F.toProtocol κ C).handle (.inr q)).run s) = pure (.inr res.1, res.2) by
      simp only [Functor.map, StateT.map, IdealFunctionality.toProtocol, StateT.run] at h ⊢
      simp [h, sample_pure])).trans (pure_bind _ _)
private theorem eval_exec_dummy_run {β γ : Type}
    (F : IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR) (κ : ℕ)
    (C : Finset (Fin 2)) {s₀ : F.State} (hi : F.init κ C = pure s₀)
    (prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key)) β)
    {a : β} {s₁ : F.State}
    (hr : (corruptRouter C (F.toProtocol κ C)).runFrom prog s₀ = pure (a, s₁))
    (k : β → (corruptRouter C (F.toProtocol κ C)).State → ProbOracleComp OracleSpec.empty γ) :
    (Machine.closeProgram do
      let st₀ ← ProbOracleComp.sample (execMachine F.toProtocol (DAdv Key) κ C).init
      let (x, st₁) ← (execMachine F.toProtocol (DAdv Key) κ C).runFrom prog st₀
      k x st₁.2).eval = Machine.closeEval (k a s₁) := by
  have hd := hr ▸ execMachine_dummyAdversary_runFrom F.toProtocol κ C prog s₀
  rw [execMachine_ideal_init_of_pure_pair F (DAdv Key) κ C rfl hi]
  uc_norm
  exact (congrArg (fun m => (Machine.closeProgram m).eval.bind fun p =>
    Machine.closeEval (k p.1 p.2.2)) hd).trans (by
      uc_norm
      rfl)
private theorem run_offline_prefix {β : Type} (uid : APAKEUserId) (pw : List Bool) (comp : Bool)
    (κ : ℕ) (h1 : (1 : Fin 2) ∉ C) (k : Option (APAKEOutput Key) → ProbOracleComp
      (protocolSpec 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key)) β) :
    let F := fapake sampleKey keyDom
    (corruptRouter C (F.toProtocol κ C)).runFrom
      (queryParty 1 (.register uid pw) >>= fun _ =>
        queryAdv (.inr (.deliverRegister uid)) >>= fun _ =>
          if comp then queryParty 0 (.compromiseFile uid) >>= k else pure none >>= k)
      (initState Key κ C) =
      (corruptRouter C (F.toProtocol κ C)).runFrom (k none) (offSt Key κ C uid pw comp) := by
  intro F
  refine (router_party_step F κ C h1 _ _
      (res := (none, (initState Key κ C).setPendingReg uid { password := pw, delivered := false }))
      (by simp [F, fapake, StateT.run, fapakeOnInput, isCorrupt, h1, initState, getPendingReg])
      _).trans <|
    (router_back_step F κ C _ _ (res := (.regDelivered true, offSt Key κ C uid pw false))
      (by simp [F, fapake, StateT.run, fapakeOnBackdoor, offSt, initState, getFile,
        getPendingReg, setPendingReg, lookup_upsertAssoc]) _).trans ?_
  cases comp with
  | false => rfl
  | true =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact (router_party_mem_step F κ C h0 _ _ _).trans (by simp [offSt, h0])
    · exact router_party_step F κ C h0 _ _ (res := (none, offSt Key κ C uid pw true))
        (by simp [F, fapake, StateT.run, fapakeOnInput, isCorrupt, getFile,
          setFile, setPendingReg, offSt, initState, h0, upsertAssoc]) _

/-- Sharp `0`-vs-`1` offline-hit probability for `apakeOfflineAttackEnv` when `1 ∉ C`. -/
theorem succProbability_apakeOfflineAttackEnv_eq (uid : APAKEUserId) (pw : List Bool)
    (compromise : Bool) (h1 : (1 : Fin 2) ∉ C) (z : List Bool) (κ : ℕ) :
    Game.succProbability (apakeOfflineHitGame sampleKey keyDom (dummyAdversary 2 _ _) C uid z
      (apakeOfflineAttackEnv Key uid pw compromise) κ) =
      if (0 : Fin 2) ∈ C ∨ compromise = true then 1 else 0 := by
  let M := fapakeOfflineMonitor sampleKey keyDom uid
  let b := decide ((0 : Fin 2) ∈ C) || compromise
  have htail (s : APAKEState Key) (hf : s.getFile uid = some { password := pw, compromised := b }) :
      (corruptRouter C (M.toProtocol κ C)).runFrom (queryAdv (.inr (.offlineTestPwd uid pw)) >>=
        fun r => pure (match r with | .inr (.testResult true) => true | _ => false))
        ({ apake := s } : APAKEOfflineState Key) =
        pure (b, ({ apake := s, offlineHit := b } : APAKEOfflineState Key)) :=
    (router_back_step M κ C _ _ (res := (.testResult b, { apake := s, offlineHit := b }))
      (by cases hb : b <;> simp [M, fapakeOfflineMonitor, StateT.run, fapakeOnBackdoor, hf, hb])
      _).trans ((Machine.runFrom_pure _ _ _).trans (by cases b <;> rfl))
  have hrun : (corruptRouter C (M.toProtocol κ C)).runFrom
      (apakeOfflineAttackEnv Key uid pw compromise κ z)
      ({ apake := initState Key κ C } : APAKEOfflineState Key) =
      pure (b, ({ apake := offSt Key κ C uid pw compromise, offlineHit := b } :
        APAKEOfflineState Key)) := by
    refine (router_party_step M κ C h1 _ _
        (res := (none, { apake := (initState Key κ C).setPendingReg uid ⟨pw, false⟩ }))
        (by simp [M, fapakeOfflineMonitor, StateT.run, fapakeOnInput, isCorrupt, h1,
          initState, getPendingReg]) _).trans <|
      (router_back_step M κ C _ _ (res := (.regDelivered true, ⟨offSt Key κ C uid pw false, false⟩))
        (by simp [M, fapakeOfflineMonitor, StateT.run, fapakeOnBackdoor, offSt, initState,
          getFile, getPendingReg, setPendingReg, lookup_upsertAssoc]) _).trans ?_
    cases compromise with
    | false => exact htail _ (by simp [offSt, b])
    | true =>
      by_cases h0 : (0 : Fin 2) ∈ C
      · exact (router_party_mem_step M κ C h0 _ _ _).trans (by
          rw [show offSt Key κ C uid pw false = offSt Key κ C uid pw true by simp [offSt, h0]]
          exact htail _ (by simp [offSt, b]))
      · exact (router_party_step M κ C h0 _ _ (res := (none, ⟨offSt Key κ C uid pw true, false⟩))
        (by simp [M, fapakeOfflineMonitor, StateT.run, fapakeOnInput, isCorrupt, getFile, setFile,
          setPendingReg, offSt, initState, h0, upsertAssoc]) _).trans (htail _ (by simp [offSt, b]))
  rw [show apakeOfflineHitGame sampleKey keyDom (DAdv Key) C uid z
    (apakeOfflineAttackEnv Key uid pw compromise) κ = PMF.pure b from
      (eval_exec_dummy_run M κ C (s₀ := ⟨initState Key κ C, false⟩)
        (by simp [M, fapakeOfflineMonitor, fapake, initState]) _ hrun
        (fun _ s => pure s.offlineHit)).trans (by uc_norm)]
  by_cases h0 : (0 : Fin 2) ∈ C <;> cases compromise <;> simp [Game.succProbability, b, h0]

/-- Exact advantage `1` privacy break for `apakeOfflineAttackEnv` under compromise and `f ≠ id`. -/
theorem advantage_apakeOfflineAttackEnv_clientPwd_eq (uid : APAKEUserId) (pw : List Bool)
    (compromise : Bool) (f : APAKEUserId → List Bool → List Bool) (h1 : (1 : Fin 2) ∉ C)
    (hcomp : (0 : Fin 2) ∈ C ∨ compromise = true) (hne : f uid pw ≠ pw) (z : List Bool) (κ : ℕ) :
    Game.advantage
      (exec (fapake sampleKey keyDom).toProtocol (dummyAdversary 2 _ _) C
        (mapClientPwdEnv f (apakeOfflineAttackEnv Key uid pw compromise)) κ z).eval
      (exec (fapake sampleKey keyDom).toProtocol (dummyAdversary 2 _ _) C
        (apakeOfflineAttackEnv Key uid pw compromise) κ z).eval = 1 := by
  let F := fapake sampleKey keyDom
  let b := decide ((0 : Fin 2) ∈ C) || compromise
  let env pwReg :
      Environment 2 APAKEInput (APAKEOutput Key) (DNetQ Key) (DNetR Key) := fun _ _ => do
    let _ ← queryParty 1 (.register uid pwReg)
    let _ ← queryAdv (.inr (.deliverRegister uid))
    let _ ← if compromise then queryParty 0 (.compromiseFile uid) else pure none
    let r ← queryAdv (.inr (.offlineTestPwd uid pw))
    return match r with | .inr (.testResult true) => true | _ => false
  have hev pwReg : (exec F.toProtocol (DAdv Key) C (env pwReg) κ z).eval =
      PMF.pure (b && (pw == pwReg)) := by
    have hrun : (corruptRouter C (F.toProtocol κ C)).runFrom (env pwReg κ z) (initState Key κ C) =
        pure (b && (pw == pwReg), offSt Key κ C uid pwReg compromise) :=
      (run_offline_prefix sampleKey keyDom C uid pwReg compromise κ h1 _).trans <|
        (router_back_step F κ C (.offlineTestPwd uid pw) _
          (res := (.testResult (b && (pw == pwReg)), offSt Key κ C uid pwReg compromise))
          (by simp [F, fapake, StateT.run, fapakeOnBackdoor, offSt, b]) _).trans
          ((Machine.runFrom_pure _ _ _).trans (by cases b <;> cases pw == pwReg <;> rfl))
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    uc_norm [show (corruptRouter C (F.toProtocol κ C)).init.eval = PMF.pure (initState Key κ C) by
      simp [corruptRouter, IdealFunctionality.toProtocol, F, fapake, initState]]
    exact (congrArg (fun m => (Machine.closeEval m).map Prod.fst) hrun).trans (by uc_norm)
  have hm : mapClientPwdEnv f (apakeOfflineAttackEnv Key uid pw compromise) κ z =
      env (f uid pw) κ z := by
    cases compromise <;> simp only [mapClientPwdEnv, apakeOfflineAttackEnv, env, queryParty,
      queryAdv, Bool.false_eq_true, ↓reduceIte, simulate_bind,
      simulate_query, simulate_pure, mapClientPwdInput] <;> rfl
  rw [show exec F.toProtocol (DAdv Key) C
      (mapClientPwdEnv f (apakeOfflineAttackEnv Key uid pw compromise)) κ z =
      exec F.toProtocol (DAdv Key) C (env (f uid pw)) κ z by simp [exec, hm],
    hev (f uid pw), show apakeOfflineAttackEnv Key uid pw compromise = env pw from rfl, hev pw,
    show b = true by rcases hcomp with h0 | rfl <;> simp [b, *], beq_self_eq_true,
    beq_false_of_ne hne.symm]
  simp [Game.advantage, Game.succProbability]

/-- Recursive scanner calling `offlineTestPwd uid w` over `dict`, returning the first match. -/
@[expose] def apakeDictScan (Key : Type) (uid : APAKEUserId) : List (List Bool) →
    ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
      (RoutedNetR (APAKEOutput Key) APAKEBackR)) (Option (List Bool))
  | [] => pure none
  | w :: ws => do
    let r ← queryAdv (.inr (.offlineTestPwd uid w))
    match r with | .inr (.testResult true) => pure (some w) | _ => apakeDictScan Key uid ws

/-- Offline dictionary attacker: delivers `uid`, optionally compromises, scans `dict`. -/
@[expose] def apakeDictOfflineEnv (Key : Type) (uid : APAKEUserId) (dict : List (List Bool))
    (compromise : Bool) : ℕ → List Bool → ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
      (RoutedNetR (APAKEOutput Key) APAKEBackR)) (Option (List Bool)) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.deliverRegister uid))
    let _ ← if compromise then queryParty 0 (.compromiseFile uid) else pure none
    apakeDictScan Key uid dict

/-- `apakeDictOfflineEnv` uses at most `dict.length + 2` (or `+ 1`) calls. -/
theorem apakeDictOfflineEnv_isQueryBounded (Key : Type) (uid : APAKEUserId)
    (dict : List (List Bool)) (compromise : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (apakeDictOfflineEnv Key uid dict compromise κ z)
      (dict.length + if compromise then 2 else 1) := by
  have hscan : ∀ d : List (List Bool),
      OracleComp.IsQueryBounded (apakeDictScan Key uid d) d.length := fun d => by
    induction d with
    | nil => exact .pure _ 0
    | cons _ ws ih =>
      exact ((IsCostBounded.query _).bind fun _ => by
        split
        · exact IsCostBounded.pure _ ws.length
        · exact ih).mono (by simp [Nat.add_comm])
  cases compromise <;> simp only [apakeDictOfflineEnv, Bool.false_eq_true, ↓reduceIte]
  · exact ((IsCostBounded.query _).bind fun _ => (IsCostBounded.pure _ 0).bind fun _ =>
      hscan dict).mono (show 1 + (0 + dict.length) ≤ dict.length + 1 by omega)
  · exact ((IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      hscan dict).mono (show 1 + (1 + dict.length) ≤ dict.length + 2 by omega)

/-- Exact recovery probability for `apakeDictOfflineEnv`: `0` uncompromised, `dict` mass else. -/
theorem succProbability_apakeDictOfflineEnv_eq (pwDist : ℕ → ProbComp (List Bool))
    (uid : APAKEUserId) (dict : List (List Bool)) (compromise : Bool) (h1 : (1 : Fin 2) ∉ C)
    (z : List Bool) (κ : ℕ) :
    Game.succProbability (apakeOfflinePwdGuessGame sampleKey keyDom (dummyAdversary 2 _ _) C
      pwDist uid z (apakeDictOfflineEnv Key uid dict compromise) κ) =
      if (0 : Fin 2) ∈ C ∨ compromise = true then
        ((pwDist κ).eval.toOuterMeasure {pw | pw ∈ dict}).toNNReal
      else 0 := by
  let F := fapake sampleKey keyDom
  let b := decide ((0 : Fin 2) ∈ C) || compromise
  have hscan (s : APAKEState Key) pw (flag : Bool) (hf : s.getFile uid = some ⟨pw, flag⟩) d :
      (corruptRouter C (F.toProtocol κ C)).runFrom (apakeDictScan Key uid d) s =
        pure (if flag && decide (pw ∈ d) then some pw else none, s) := by
    induction d with
    | nil =>
      simp only [apakeDictScan, List.not_mem_nil, decide_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      exact Machine.runFrom_pure _ _ _
    | cons w ws ih =>
      refine (congrArg (fun p => (corruptRouter C (F.toProtocol κ C)).runFrom p s)
          (apakeDictScan.eq_2 Key uid w ws)).trans <|
        (router_back_step F κ C _ _ (res := (.testResult (flag && (w == pw)), s))
          (by simp [F, fapake, StateT.run, fapakeOnBackdoor, hf]) _).trans ?_
      cases flag
      · simpa using ih
      · by_cases hw : w = pw
        · subst hw
          simp only [Bool.true_and, beq_self_eq_true, List.mem_cons, true_or, decide_true,
            ↓reduceIte]
          exact Machine.runFrom_pure _ _ _
        · simpa [beq_false_of_ne hw, Ne.symm hw] using ih
  have hgame : apakeOfflinePwdGuessGame sampleKey keyDom (dummyAdversary 2 _ _) C pwDist uid z
      (apakeDictOfflineEnv Key uid dict compromise) κ =
      (pwDist κ).eval.bind fun pw => PMF.pure (b && decide (pw ∈ dict)) := by
    change (Machine.closeProgram (ProbOracleComp.sample (pwDist κ) >>= _)).eval = _
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    refine congrArg _ (funext fun pw => ?_)
    have hall : (corruptRouter C (F.toProtocol κ C)).runFrom
        (queryParty 1 (.register uid pw) >>= fun _ =>
          apakeDictOfflineEnv Key uid dict compromise κ z) (initState Key κ C) =
        pure (if b && decide (pw ∈ dict) then some pw else none, offSt Key κ C uid pw compromise) :=
      (run_offline_prefix sampleKey keyDom C uid pw compromise κ h1
          (fun _ => apakeDictScan Key uid dict)).trans
        (hscan (offSt Key κ C uid pw compromise) pw b (by simp [offSt, b]) dict)
    refine (congrArg (fun m => (Machine.closeProgram m).eval) ((bind_assoc _ _ _).trans
      (bind_congr fun _ => by rw [Machine.runFrom_bind, bind_assoc]))).trans
      ((eval_exec_dummy_run F κ C (s₀ := initState Key κ C) rfl _ hall
        (fun g _ => pure (decide (g = some pw)))).trans (by
          uc_norm
          cases b <;> cases decide (pw ∈ dict) <;> simp))
  have hset : ((pwDist κ).eval.bind fun pw => PMF.pure (decide (pw ∈ dict))) true =
      (pwDist κ).eval.toOuterMeasure {pw | pw ∈ dict} := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun pw => by by_cases hp : pw ∈ dict <;> simp [hp, Set.indicator]
  rw [Game.succProbability, hgame]
  by_cases h0 : (0 : Fin 2) ∈ C <;> cases compromise <;> simp [h0, b, hset]

/-- `3`-query witness: stores `(uid, pw)`, opens matching `fresh` sessions, guesses `k₀`. -/
@[expose] def apakeConstFreshGuessEnv (uid : APAKEUserId) (sid : PAKESessionId) (pw : List Bool)
    (k₀ : Key) : ℕ → List Bool → ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
      (RoutedNetR (APAKEOutput Key) APAKEBackR)) (APAKEKeyGuess Key) :=
  fun _ _ => do
    let _ ← queryParty 0 (.storePwdFile uid pw)
    let _ ← queryParty 0 (.serverSession sid uid)
    let _ ← queryParty 1 (.clientSession sid uid pw)
    return ⟨sid, 0, k₀⟩

/-- `apakeConstFreshGuessEnv` uses at most `3` calls. -/
theorem apakeConstFreshGuessEnv_isQueryBounded (uid : APAKEUserId) (sid : PAKESessionId)
    (pw : List Bool) (k₀ : Key) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (apakeConstFreshGuessEnv uid sid pw k₀ κ z) 3 :=
    (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ => .pure _ 0

/-- Exact baseline guessing probability `((sampleKey κ).eval k₀).toNNReal` at `C = ∅`. -/
theorem succProbability_apakeConstFreshGuessEnv_eq [DecidableEq Key] (uid : APAKEUserId)
    (sid : PAKESessionId) (pw : List Bool) (k₀ : Key) (z : List Bool) (κ : ℕ) :
    Game.succProbability (apakeFreshKeyGuessGame sampleKey keyDom (dummyAdversary 2 _ _) ∅ z
      (apakeConstFreshGuessEnv uid sid pw k₀) κ) = ((sampleKey κ).eval k₀).toNNReal := by
  let F := fapake sampleKey keyDom
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let s₁ := (initState Key κ ∅).setFile uid { password := pw, compromised := false }
  let s₂ := s₁.setRecord 0 sid { uid := uid, password := none }
  let s₃ := s₂.setRecord 1 sid { uid := uid, password := some pw }
  have hrun : (corruptRouter ∅ (F.toProtocol κ ∅)).runFrom
      (apakeConstFreshGuessEnv uid sid pw k₀ κ z) (initState Key κ ∅) =
      pure (⟨sid, 0, k₀⟩, s₃) :=
    (router_party_step F κ ∅ (Finset.notMem_empty _) _ _ (res := (none, s₁))
        (by simp [F, fapake, StateT.run, fapakeOnInput, isCorrupt, s₁, initState,
          getFile]) _).trans <|
      (router_party_step F κ ∅ (Finset.notMem_empty _) _ _ (res := (none, s₂))
        (by simp [F, fapake, StateT.run, fapakeOnInput, isCorrupt, s₂, s₁, initState,
          getFile, getRecord, setFile, lookup_upsertAssoc]) _).trans <|
      (router_party_step F κ ∅ (Finset.notMem_empty _) _ _ (res := (none, s₃))
        (by simp [F, fapake, StateT.run, fapakeOnInput, isCorrupt, s₃, s₂, s₁, initState, h10,
          getRecord, setFile, setRecord, lookup_upsertAssoc]) _).trans (Machine.runFrom_pure _ _ _)
  have hgame : apakeFreshKeyGuessGame sampleKey keyDom (dummyAdversary 2 _ _) ∅ z
      (apakeConstFreshGuessEnv uid sid pw k₀) κ =
      Machine.closeEval (freshCheck sampleKey keyDom ⟨sid, 0, k₀⟩ s₃) :=
    eval_exec_dummy_run F κ ∅ (s₀ := initState Key κ ∅) rfl _ hrun (freshCheck sampleKey keyDom)
  have hfo : s₃.freshPartnerOutcome 0 sid { uid := uid, password := none } = none := by
    simp [APAKEState.freshPartnerOutcome, show partner 0 = 1 from rfl, isCorrupt,
      APAKEState.sessionPassword, h10, s₃, s₂, s₁, initState, getRecord, setRecord, getFile,
      setFile, lookup_upsertAssoc]
  rw [Game.succProbability, hgame, eval_freshCheck_eq sampleKey keyDom
      (rec := { uid := uid, password := none }) (by simp [s₃, s₂, s₁, h10.symm]) rfl rfl hfo,
    Probability.PMF.map_decide_eq_apply_true]
  rfl

end Security

/-! ### 6. Boundary, non-vacuity, and negative-separation witnesses -/

/-- Corrupted server `0 ∈ C` breaks `apakeFileIntegrityGame` with probability `1` (sharpness of
`h0 : 0 ∉ C` in `fapake_fileIntegrity_succWithin`). -/
private example :
    Game.succProbability (apakeFileIntegrityGame (fun _ => pure true) (fun _ _ => true)
      (DAdv Bool) {0} ⟨[false]⟩ [true] [] (fun _ _ => pure false) 1) = 1 := by
  let F := fapake (fun _ => pure true) (fun _ _ => true)
  have hgame : apakeFileIntegrityGame (fun _ => pure true) (fun _ _ => true) (DAdv Bool) {0}
      ⟨[false]⟩ [true] [] (fun _ _ => pure false) 1 = PMF.pure true := by
    rw [apakeFileIntegrityGame]
    dsimp only
    rw [execMachine_ideal_init_of_pure_pair F (DAdv Bool) 1 {0} rfl
      (sF := initState Bool 1 {0}) rfl]
    uc_norm
    rw [execMachine_handle_inl_of_mem F.toProtocol (DAdv Bool) 1 {0} (by simp) _]
    uc_norm [initState, getFile]
  simp [hgame, Game.succProbability]

/-- Cross-user `compromiseFile` is admitted by `APAKENoCompromise` under `0 ∉ {1}`, while
compromising `0` or the user's file flips `apakeOfflineHitGame` from `0` to `1` and breaks
`Game.IndistinguishableWithin` in `3` calls. -/
private example :
    let uA : APAKEUserId := ⟨[false]⟩
    let uB : APAKEUserId := ⟨[true]⟩
    let flip : APAKEUserId → List Bool → List Bool := fun _ w => w.map (!·)
    let prog : ProbOracleComp (execSpec 2 APAKEInput (APAKEOutput Bool) (DNetQ Bool) (DNetR Bool))
        Unit := queryParty 0 (.storePwdFile uA [true]) >>= fun _ =>
          queryParty 0 (.compromiseFile uB) >>= fun _ => pure ()
    let Zok := apakeOfflineAttackEnv Bool uA [true] false
    APAKENoCompromise uA prog ∧
      Game.succProbability (apakeOfflineHitGame (fun _ => pure true) (fun _ _ => true) (DAdv Bool)
        ∅ uA [] Zok 1) = 0 ∧
      Game.succProbability (apakeOfflineHitGame (fun _ => pure true) (fun _ _ => true) (DAdv Bool)
        {0} uA [] Zok 1) = 1 ∧
      Game.succProbability (apakeOfflineHitGame (fun _ => pure true) (fun _ _ => true) (DAdv Bool)
        ∅ uA [] (apakeOfflineAttackEnv Bool uA [true] true) 1) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun Z κ => (exec (fapake (fun _ => pure true) (fun _ _ => true)).toProtocol (DAdv Bool)
          {0} (mapClientPwdEnv flip Z) κ []).eval)
        (fun Z κ => (exec (fapake (fun _ => pure true) (fun _ _ => true)).toProtocol (DAdv Bool)
          {0} Z κ []).eval)
        (fun κ (_ : Unit) Z => OracleComp.IsQueryBounded (Z κ []) 3) (fun _ _ => 1 / 2) := by
  intro uA uB flip prog Zok
  have h1e : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h1s : (1 : Fin 2) ∉ ({(0 : Fin 2)} : Finset (Fin 2)) := by decide
  refine ⟨.bind (.query trivial) fun _ => .bind (.query (fun h => by simp [uA, uB] at h))
      fun _ => .pure _,
    by simpa using succProbability_apakeOfflineAttackEnv_eq _ _ ∅ uA [true] false h1e [] 1,
    by simpa using succProbability_apakeOfflineAttackEnv_eq _ _ {0} uA [true] false h1s [] 1,
    by simpa using succProbability_apakeOfflineAttackEnv_eq _ _ ∅ uA [true] true h1e [] 1, ?_⟩
  refine Game.IndistinguishableWithin.not_of_lt 1 () Zok
    (by simpa [Zok] using apakeOfflineAttackEnv_isQueryBounded Bool uA [true] false 1 []) ?_
  rw [advantage_apakeOfflineAttackEnv_clientPwd_eq _ _ {0} uA [true] false flip h1s
    (Or.inl (by simp)) (by decide) [] 1]
  norm_num

/-- Online `testPwd` splits server/client keys on the same `sid` with probability `1` at `C = ∅`
(sharpness of `noServerOnlineTestPwd` in `fapake_keyConsistency_succWithin`). -/
private example :
    let sk : ℕ → ProbComp Bool := fun _ => pure true
    let kd : ℕ → Bool → Bool := fun _ _ => true
    let uA : APAKEUserId := ⟨[false]⟩
    let sid : PAKESessionId := ⟨[false, true]⟩
    let Zsplit : Environment 2 APAKEInput (APAKEOutput Bool) (DNetQ Bool) (DNetR Bool) :=
      fun _ _ => do
        let _ ← queryParty 0 (.storePwdFile uA [true])
        let _ ← queryParty 0 (.serverSession sid uA)
        let _ ← queryParty 1 (.clientSession sid uA [true])
        let _ ← queryAdv (.inr (.testPwd sid 0 [true]))
        let _ ← queryAdv (.inr (.testPwd sid 1 [true]))
        let _ ← queryAdv (.inr (.newKey sid 0 (some false)))
        let _ ← queryAdv (.inr (.newKey sid 1 (some true)))
        return true
    Game.succProbability (apakeKeyConsistencyGame sk kd (DAdv Bool) sid [] Zsplit 1) = 1 := by
  intro sk kd uA sid Zsplit
  let F := fapake sk kd
  let r pw st o : APAKESessionRecord Bool := ⟨uA, pw, st, o⟩
  let s₁ := (initState Bool 1 ∅).setFile uA ⟨[true], false⟩
  let s₂ := s₁.setRecord 0 sid (r none .fresh none)
  let s₃ := s₂.setRecord 1 sid (r (some [true]) .fresh none)
  let s₄ := s₃.setRecord 0 sid (r none .compromised none)
  let s₅ := s₄.setRecord 1 sid (r (some [true]) .compromised none)
  let r₆ := r none .compromised (some (.key false))
  let r₇ := r (some [true]) .compromised (some (.key true))
  let s₇ := (s₅.setRecord 0 sid r₆).setRecord 1 sid r₇
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let rp {β} i x s {p} := router_party_step (β := β) F 1 ∅ (Finset.notMem_empty i) x s (res := p)
  let rb {β} q s {p} := router_back_step (β := β) F 1 ∅ q s (res := p)
  have hrun : (corruptRouter ∅ (F.toProtocol 1 ∅)).runFrom (Zsplit 1 []) (initState Bool 1 ∅) =
      pure (true, s₇) := by
    refine (rp 0 _ _ (p := (none, s₁)) ?_ _).trans <| (rp 0 _ _ (p := (none, s₂)) ?_ _).trans <|
      (rp 1 _ _ (p := (none, s₃)) ?_ _).trans <|
      (rb _ s₃ (p := (.testResult true, s₄)) ?_ _).trans <|
      (rb _ s₄ (p := (.testResult true, s₅)) ?_ _).trans <|
      (rb _ s₅ (p := (.keyDelivered (some r₆.toView), s₅.setRecord 0 sid r₆)) ?_ _).trans <|
      (rb _ _ (p := (.keyDelivered (some r₇.toView), s₇)) ?_ _).trans (Machine.runFrom_pure _ _ _)
    all_goals simp [F, fapake, StateT.run, fapakeOnInput, fapakeOnBackdoor, s₇, s₅, s₄, s₃, s₂, s₁,
      initState, isCorrupt, r₆, r₇, r, kd, getRecord, getFile, setRecord, setFile, sessionPassword,
      hasPartnerKey, partner, h10, h10.symm, lookup_upsertAssoc]
  have g0 : (fapakeOnInput 0 (.poll sid) s₇).1 = some (.key false) := by
    simp [fapakeOnInput, s₇, show s₇.isCorrupt 0 = false from rfl, r₆, r, h10.symm]
  have g1 : (fapakeOnInput 1 (.poll sid) s₇).1 = some (.key true) := by
    simp [fapakeOnInput, s₇, show s₇.isCorrupt 1 = false from rfl, r₇, r]
  clear_value Zsplit s₇
  refine Game.succProbability_eq_one_of_support fun _ hb => ?_
  uc_norm [apakeKeyConsistencyGame] at hb
  supp_cases hb with ⟨⟨⟨⟩, sP₀⟩, hst₀, ⟨_, _, s₁⟩, hr, rfl⟩
  cases mem_support_execMachine_ideal_init_of_pure rfl hst₀
  have hs := congrArg (fun m => (Machine.closeEval m).support) (hrun ▸
    execMachine_dummyAdversary_runFrom F.toProtocol 1 ∅ (Zsplit 1 []) _) ▸ hr
  uc_norm [Machine.closeEval_map] at hs
  cases (congrArg (fun x => x.2.2) ((PMF.mem_support_pure_iff _ _).mp hs) : s₁ = s₇)
  simp [g0, g1]

/-- Offline dictionary scan over `BitString.uniformBits 2` gets `0` uncompromised (all `4` words)
versus exact `3/4` when compromised (`3` words, `5` calls), refuting `1/4`. -/
private example :
    let uA : APAKEUserId := ⟨[false]⟩
    let d3 : List (List Bool) := [[false, false], [false, true], [true, false]]
    let G := apakeOfflinePwdGuessGame (fun _ => pure true) (fun _ _ => true) (DAdv Bool) ∅
      (fun _ => BitString.uniformBits 2) uA []
    Game.succProbability (G (apakeDictOfflineEnv Bool uA ([true, true] :: d3) false) 1) = 0 ∧
      Game.succProbability (G (apakeDictOfflineEnv Bool uA d3 true) 1) = 3 / 4 ∧
      ¬ Game.SuccWithin G (fun κ (_ : Unit) Z => OracleComp.IsQueryBounded (Z κ []) 5)
        (fun _ _ => 1 / 4) := by
  intro uA d3 G
  have h1e : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := by simp
  have h3 : Game.succProbability (G (apakeDictOfflineEnv Bool uA d3 true) 1) = 3 / 4 := by
    rw [succProbability_apakeDictOfflineEnv_eq _ _ ∅ _ uA d3 true h1e [] 1]
    simp only [or_true, ↓reduceIte, PMF.toOuterMeasure_apply, BitString.eval_uniformBits]
    rw [tsum_eq_sum (s := ({[false, false], [false, true], [true, false]} : Finset (List Bool)))
      (fun x hx => Set.indicator_of_notMem (by simpa [d3] using hx) _)]
    have hsum : (∑ x ∈ ({[false, false], [false, true], [true, false]} : Finset (List Bool)),
        Set.indicator {pw | pw ∈ d3} (BitString.uniformList 2) x) = 4⁻¹ + (4⁻¹ + 4⁻¹) := by
      simp [d3, BitString.uniformList_apply]
      norm_num
    rw [hsum, ENNReal.toNNReal_add (by simp) (by simp), ENNReal.toNNReal_add (by simp) (by simp),
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  refine ⟨by simpa [G] using
      succProbability_apakeDictOfflineEnv_eq _ _ ∅ _ uA ([true, true] :: d3) false h1e [] 1, h3,
    Game.SuccWithin.not_of_lt 1 () (apakeDictOfflineEnv Bool uA d3 true)
      (by simpa [d3] using apakeDictOfflineEnv_isQueryBounded Bool uA d3 true 1 []) (by
        rw [h3]
        norm_num)⟩

/-- `apakeConstFreshGuessEnv` (`3` calls) attains exact `1/8` against `3`-bit uniform keys,
refuting `1/16` (sharpness of `fapakeUniform_freshKeyGuess_succWithin`). -/
private example :
    let G := apakeFreshKeyGuessGame (fun κ => BitString.uniformBits (κ + 1))
      (fun κ k => decide (k.length = κ + 1)) (DAdv (List Bool)) ∅ []
    let Z := apakeConstFreshGuessEnv ⟨[false]⟩ ⟨[false, true]⟩ [true] [false, false, false]
    Game.succProbability (G Z 2) = 1 / 8 ∧
      ¬ Game.SuccWithin G (fun κ (_ : Unit) Z' => OracleComp.IsQueryBounded (Z' κ []) 3)
        (fun _ _ => 1 / 16) := by
  intro G Z
  have hf : Game.succProbability (G Z 2) = 1 / 8 := by
    rw [succProbability_apakeConstFreshGuessEnv_eq, BitString.eval_uniformBits,
      BitString.uniformList_apply]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]
    norm_num
  exact ⟨hf, Game.SuccWithin.not_of_lt 2 () Z
    (apakeConstFreshGuessEnv_isQueryBounded _ _ _ _ 2 []) (by
      rw [hf]
      norm_num)⟩

end Cslib.Crypto.Protocols.UC.APAKE
