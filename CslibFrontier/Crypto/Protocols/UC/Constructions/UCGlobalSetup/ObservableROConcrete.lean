/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.GlobalROConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ObservableRO
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete Call Budgets, Passive-Observation Erasure, and Separations for `ObservableRO`

Concrete coin-bit and factor-`1` execution call budgets, `GlobalExec` and `AuthEmulatesWithin`
passive-observation erasure, authenticated log-access-control invariance, and sharp quantitative
observability and logging-policy separations for `ObservableRO.obsResource`.

## Model and scope

* **Originality:** All definitions and theorems in this module are **original library
  infrastructure** (not formalizations of cited theorems from [CanettiDPW2007] or [Canetti2020],
  cited for model context only).
* **Statistical, call-bounded authenticated global-setup port model (`#6043`, `#11047`):**
  Unbounded local computation, fixed party count `n`, static corruptions `C : Finset (Fin n)`, and
  pull-only communication sharing `ObservableRO.obsResource`. `Machine.IsBounded` and
  `OracleComp.IsQueryBounded` charge `1` per external oracle query and private sample;
  `obsROHashCost` charges `1` on `.hash` and `0` on `.observe`; `obsROCoinBitCost V` charges
  `Nat.clog 2 (Fintype.card (V x))` coin bits on `.hash _ x` (`0` on hits, exact on misses under
  `gROCoinBitCost`) and `0` on `.observe`.
* **Scope:** Tight factor-`1` `GlobalExec` bounds without factor-`2` overhead; passive-observation
  erasure lifting `obsResource_run_hashOnly_eq_progResource` into `GlobalExec` and
  `AuthEmulatesWithin` equivalence; session-scoped and authenticated log-access-control policy
  invariance; `0`-error authorized `.observe` realization and composition; and sharp `1`-vs-`2` and
  `0`-vs-`1` separations for `crossSessionLog` vs. `nonFuncLog`, authorized vs. unauthorized
  `.observe`, self-log detection, and closed plain-UC `ConcreteWitness` separation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROCoinBitCost`: per-query coin-bit cost.
* `Cslib.Crypto.Protocols.UC.ObservableRO.HashReply`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.toObsReq`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.toProgReq`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.eraseObserve`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.eraseProgram`: shared hash/read-only interface,
  embeddings, and erasure maps (lifted via `Cslib.Crypto.Protocols.UC.GlobalPort.mapGlobalPort`).
* `Cslib.Crypto.Protocols.UC.ObservableRO.obsROReaderProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROCheckObserveProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROUnauthObserveProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROSelfLogProbeProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROFalseProto`: authenticated `Inside D` protocols.
* `Cslib.Crypto.Protocols.UC.ObservableRO.sameSessionLogCheckProg`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROObserveCheckEnv`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROSinglePartyProbeEnv`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROLogProbeEnv`: minimal `1`- and `2`-query tests.
* `Cslib.Crypto.Protocols.UC.ObservableRO.localObsROLogProto`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.localObsROProbeEnv`: closed plain-UC witness pair.

## Main results

* `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_handle_isCostBounded_hash_hit`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_handle_isCostBounded_hash_miss_iff`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_handle_isCostBounded_coinBits`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_runFrom_isCostBounded_coinBits`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_runFrom_isCostBounded_zero_of_observeOnly`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_runFrom_isCostBounded_of_cached`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_run_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.globalExec_obsResource_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.globalExec_obsResource_auth_isQueryBounded`: exact
  hit/miss coin-bit bounds, zero-cost cached/observe-only runs, and tight factor-`1` budgets.
* `Cslib.Crypto.Protocols.UC.ObservableRO.eval_globalExec_obsResource_hashOnly_eq_progResource`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.globalExec_obsResource_eraseObserve`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.globalExec_progResource_eraseProgram`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_run_eval_eq_of_policy_agree`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.eval_globalExec_obsResource_policy_eq_of_auth`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.authEmulatesWithin_obsResource_iff_progResource`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.globalExec_obsROCheckObserve_eq_reader`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROCheckObserve_authEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsROCheckObserve_compose`: erasure, invariance, and
  authenticated realization/composition.
* `Cslib.Crypto.Protocols.UC.ObservableRO.sameSessionLogCheckProg_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_policy_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsResource_crossSession_nonFunc_twoQueries_eq_one`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_indistinguishableWithin_crossSession_nonFunc`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.gAdvantage_obsROCheckObserve_unauth_eq_one`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_authEmulatesWithin_obsROCheckObserve_unauth`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.obsRO_crossSession_selfLog_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.gAdvantage_obsROSelfLog_false_eq_one`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_authEmulatesWithin_obsROSelfLog_false`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.gAdvantage_obsROSelfLog_nonFunc_oneQuery_eq_one`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_authEmulatesWithin_obsROSelfLog_nonFunc_false`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.localObsROProbeEnv_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.localObsROLogProto_advantage_eq_one`,
  `Cslib.Crypto.Protocols.UC.ObservableRO.not_concreteWitness_localObsRO_crossSession_nonFunc`:
  sharp quantitative separations and impossibility refutations.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007] (motivation only; exact locators not inspected).
* [R. Canetti, *Universally Composable Security*][Canetti2020] (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.ObservableRO

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Probability
open scoped ENNReal NNReal

attribute [local uc_norm]
  Cslib.ProbOracleComp.simulate_pure Cslib.ProbOracleComp.simulate_bind
  Cslib.ProbOracleComp.simulate_map Cslib.ProbOracleComp.simulate_query
  Cslib.ProbOracleComp.simulate_sample

/-! ### Part 1: Tight Factor-1 Call Budgets and Exact Coin-Bit Bounds -/

section ResourceBudgets

variable {n : ℕ} {Sid X : Type} [DecidableEq Sid] [DecidableEq X]
  (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

omit [DecidableEq Sid] [DecidableEq X] [∀ x, Nonempty (V x)] in
/-- Per-query coin-bit cost on `ObservableRO.obsResource`: `.hash _ x` charges
`Nat.clog 2 (Fintype.card (V x))` bits (`0` on hits, exact on misses under `gROCoinBitCost`), and
`.observe` charges `0` bits. -/
@[expose] def obsROCoinBitCost :
    Caller (Position Sid n) × ObsRequest Sid X → ℕ
  | (_, .hash _ x) => Nat.clog 2 (Fintype.card (V x))
  | (_, .observe) => 0

omit [DecidableEq Sid] [DecidableEq X] [∀ x, Nonempty (V x)] in
/-- `.hash _ x` has coin-bit cost `Nat.clog 2 (Fintype.card (V x))`. -/
@[simp]
theorem obsROCoinBitCost_hash (c : Caller (Position Sid n)) (sid : Sid) (x : X) :
    obsROCoinBitCost (n := n) V (c, .hash sid x) = Nat.clog 2 (Fintype.card (V x)) := rfl

omit [DecidableEq Sid] [DecidableEq X] [∀ x, Nonempty (V x)] in
/-- `.observe` has coin-bit cost `0`. -/
@[simp]
theorem obsROCoinBitCost_observe (c : Caller (Position Sid n)) :
    obsROCoinBitCost (n := n) (Sid := Sid) V (c, .observe) = 0 := rfl

/-- Exact cache-hit cost (`0` for arbitrary `cost`): when `s.ro.cells sid x = some v`, handling
`(c, .hash sid x)` incurs `0` coin cost. -/
theorem obsResource_handle_isCostBounded_hash_hit (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V)
    (v : V x) (h : s.ro.cells sid x = some v) :
    OracleComp.IsCostBounded cost
      (((obsResource n Sid V shouldLog κ).handle (c, .hash sid x)).run s) 0 := by
  rw [obsResource_handle_hash, obsQuery_hit shouldLog c sid x s v h, ProbOracleComp.sample_pure]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Exact cache-miss cost characterization for an arbitrary coin-cost function `cost`: when
`s.ro.cells sid x = none`, handling `(c, .hash sid x)` is `b`-bounded iff
`cost (.inl (Fintype.card (V x) - 1)) ≤ b`. -/
theorem obsResource_handle_isCostBounded_hash_miss_iff (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (c : Caller (Position Sid n)) (sid : Sid) (x : X) (s : ObsState Sid V)
    (h : s.ro.cells sid x = none) (b : ℕ) :
    OracleComp.IsCostBounded cost
        (((obsResource n Sid V shouldLog κ).handle (c, .hash sid x)).run s) b ↔
      cost (.inl (Fintype.card (V x) - 1)) ≤ b := by
  change OracleComp.IsCostBounded cost
    (ProbOracleComp.sample (spec := OracleSpec.empty) (obsQuery shouldLog c sid x s)) b ↔ _
  rw [obsQuery_miss shouldLog c sid x s h, ProbOracleComp.sample_map,
    OracleComp.isCostBounded_map_iff, ProbComp.uniform, PFunctor.FreeM.map_eq_map,
    ProbOracleComp.sample_map, OracleComp.isCostBounded_map_iff, ProbOracleComp.sample_unifFin]
  change OracleComp.IsCostBounded cost
    (PFunctor.FreeM.liftBind (P := ⟨ℕ ⊕ Empty, probOracleSpec OracleSpec.empty⟩)
      (.inl (Fintype.card (V x) - 1)) pure) b ↔ _
  rw [OracleComp.IsCostBounded.liftBind_iff]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', fun _ => .pure _ _⟩⟩

/-- Every activation of `obsResource` spends at most `obsROCoinBitCost V q` coin bits under
`gROCoinBitCost` from any state `s`. -/
theorem obsResource_handle_isCostBounded_coinBits
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (q : Caller (Position Sid n) × ObsRequest Sid X) (s : ObsState Sid V) :
    OracleComp.IsCostBounded gROCoinBitCost
      (((obsResource n Sid V shouldLog κ).handle q).run s) (obsROCoinBitCost V q) := by
  rcases q with ⟨c, ⟨sid, x⟩ | _⟩
  · cases h : s.ro.cells sid x with
    | some v =>
      exact (obsResource_handle_isCostBounded_hash_hit V gROCoinBitCost shouldLog κ
        c sid x s v h).mono (Nat.zero_le _)
    | none =>
      rw [obsResource_handle_isCostBounded_hash_miss_iff V gROCoinBitCost shouldLog κ c sid x s h]
      simp [gROCoinBitCost, Nat.sub_add_cancel Fintype.card_pos]
  · exact obsResource_handle_isCostBounded_observe gROCoinBitCost shouldLog κ c s

/-- Coin-bit budget preservation under `Machine.runFrom` for `obsResource`. -/
theorem obsResource_runFrom_isCostBounded_coinBits
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) {B : ℕ}
    (h : OracleComp.IsCostBounded
      (Sum.elim (fun k => Nat.clog 2 (k + 1)) (obsROCoinBitCost (n := n) (Sid := Sid) V)) prog B)
    (s : ObsState Sid V) :
    OracleComp.IsCostBounded gROCoinBitCost
      ((obsResource n Sid V shouldLog κ).runFrom prog s) B := by
  refine OracleComp.IsCostBounded.run_interpret (fun q st => ?_) h s
  rcases q with k | q₀
  · change OracleComp.IsCostBounded gROCoinBitCost
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run st) (Nat.clog 2 (k + 1))
    rw [StateT.run_lift, bind_pure_comp, ProbOracleComp.sample_unifFin]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query (spec := probOracleSpec OracleSpec.empty) (.inl k))
  · exact obsResource_handle_isCostBounded_coinBits V shouldLog κ q₀ st

/-- Programs making zero private samples and zero `.hash` queries incur `0` cost under
`obsResource.runFrom` for an arbitrary coin-cost function `cost`, across arbitrary `.observe`
calls. -/
theorem obsResource_runFrom_isCostBounded_zero_of_observeOnly (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (h0 : OracleComp.IsCostBounded
      (Sum.elim (fun _ => 1) (obsROHashCost (n := n) (Sid := Sid) (X := X))) prog 0)
    (s : ObsState Sid V) :
    OracleComp.IsCostBounded cost ((obsResource n Sid V shouldLog κ).runFrom prog s) 0 := by
  have h1 := obsResource_runFrom_isQueryBounded_of_hashCost shouldLog κ prog h0 s
  generalize (obsResource n Sid V shouldLog κ).runFrom prog s = p at h1
  cases h1 with
  | pure a => exact .pure a 0

/-- A sample-free program whose `.hash sid x` queries all hit `s.ro.cells sid x` (with arbitrary
`.observe` calls, even as `s.obsLog` grows) incurs `0` cost under `obsResource.runFrom` for an
arbitrary coin-cost function `cost`. -/
theorem obsResource_runFrom_isCostBounded_of_cached (cost : ℕ ⊕ Empty → ℕ)
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (s : ObsState Sid V)
    (hc : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => False) fun
        | (_, .hash sid x) => (s.ro.cells sid x).isSome
        | (_, .observe) => True) prog) :
    OracleComp.IsCostBounded cost ((obsResource n Sid V shouldLog κ).runFrom prog s) 0 := by
  have hgen : ∀ (t : (obsResource n Sid V shouldLog κ).State),
      (t : ObsState Sid V).ro = s.ro →
      OracleComp.IsCostBounded cost ((obsResource n Sid V shouldLog κ).runFrom prog t) 0 := by
    induction prog using OracleComp.induction with
    | pure _ => exact fun _ _ => .pure _ 0
    | query_bind q cont ih =>
      intro t hro
      simp only [PFunctor.FreeM.bind_eq_bind] at hc
      have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hc
      rcases q with _ | ⟨c, ⟨sid, x⟩ | _⟩
      · exact False.elim hq.1
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq.1
        change OracleComp.IsCostBounded cost ((obsResource n Sid V shouldLog κ).runFrom
          (ProbOracleComp.query (c, ObsRequest.hash sid x) >>= cont) t) 0
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        change OracleComp.IsCostBounded cost (ProbOracleComp.sample (obsQuery shouldLog c sid x t)
          >>= fun r => (obsResource n Sid V shouldLog κ).runFrom (cont r.1) r.2) 0
        rw [obsQuery_hit shouldLog c sid x t v (hro.symm ▸ hv), ProbOracleComp.sample_pure,
          pure_bind]
        exact ih v (hq.2 v) _ hro
      · change OracleComp.IsCostBounded cost ((obsResource n Sid V shouldLog κ).runFrom
          (ProbOracleComp.query (c, ObsRequest.observe) >>= cont) t) 0
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        change OracleComp.IsCostBounded cost ((pure (obsObserve c t, t) :
            ProbOracleComp OracleSpec.empty _) >>= fun r =>
          (obsResource n Sid V shouldLog κ).runFrom (cont r.1) r.2) 0
        rw [pure_bind]
        exact ih (obsObserve c t) (hq.2 (obsObserve c t)) t hro
  exact hgen s rfl

/-- Tight factor-`1` coin-call bound under `Machine.run` for any `IsQueryBounded` program on
`obsResource`. -/
theorem obsResource_run_isQueryBounded
    (shouldLog : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((obsResource n Sid V shouldLog κ).run prog) m :=
  obsResource_run_isQueryBounded_of_hashCost shouldLog κ prog
    (hm.of_le fun q => by rcases q with _ | ⟨_, _ | _⟩ <;> simp)

/-- Tight factor-`1` global execution bound for `obsResource` without factor-`2` overhead. -/
theorem globalExec_obsResource_isQueryBounded {In Out NetQ NetR AdvQ AdvR : Type}
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n In Out NetQ NetR (Stamped (Position Sid n) (ObsReply Sid V)))
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR
      (Stamped (Position Sid n) (ObsReply Sid V)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (Stamped (Position Sid n) (ObsReply Sid V)))
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (GlobalExec (obsResource n Sid V shouldLog) π A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) :=
  globalExec_isQueryBounded_of_run (obsResource n Sid V shouldLog) π A C Z
    (fun p _ hp => obsResource_run_isQueryBounded V shouldLog κ p hp) hπ hA hZ

/-- Tight factor-`1` authenticated global execution bound for `obsResource` with a scoped adversary
`routeAccess A` and installed outside environment `bindEnv (install ...) Z`. -/
theorem globalExec_obsResource_auth_isQueryBounded
    {D : Set (Position Sid n)} {In Out Aq Ar NetQ NetR : Type}
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n In Out NetQ NetR (Inside D (ObsReply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (ObsReply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (ObsReply Sid V)))
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded
      (GlobalExec (obsResource n Sid V shouldLog) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) :=
  globalExec_obsResource_isQueryBounded V shouldLog (bindTarget (inside D) π) (routeAccess A) C
    (bindEnv (install (outside D Position.party C)) Z)
    (bindTarget_isBounded (inside D) hπ)
    (bindAdv_isBounded (install (access D Position.party C)) hA)
    (bindEnv_isQueryBounded (install (outside D Position.party C)) hZ)

end ResourceBudgets

/-! ### Part 2: Passive-Observation Erasure, Log-Access-Control Invariance, and Realization -/

section ErasureAndInvariance

variable {n : ℕ} {Sid X : Type} {V : X → Type}

/-- Hash/read-only reply family on `(sid, x) : Sid × X`, shared by `ObservableRO` and
`ProgrammableRO` under `GlobalPort` views (`Stamped`, `Inside`, `bindTarget`, `bindAdv`, `bindEnv`).
-/
abbrev HashReply (Sid : Type) {X : Type} (V : X → Type) : Sid × X → Type :=
  fun p => V p.2

/-- Embed a hash-only `(sid, x)` request into `ObsRequest Sid X`. -/
@[expose] def toObsReq : Sid × X → ObsRequest Sid X :=
  fun p => .hash p.1 p.2

/-- Embed a hash-only `(sid, x)` request into `ProgrammableRO.Request Sid V`. -/
@[expose] def toProgReq : Sid × X → ProgrammableRO.Request Sid V :=
  fun p => .read p.1 p.2

/-- Erase `.observe` requests into the hash-only interface `HashReply Sid V` by answering
`.observe` with `pure none` (matching unauthorized callers on `obsResource`). -/
@[expose] def eraseObserve :
    (q : ObsRequest Sid X) → ProbOracleComp (HashReply Sid V) (ObsReply Sid V q)
  | .hash sid x => ProbOracleComp.query (sid, x)
  | .observe => pure none

/-- Erase `.program` requests into the hash-only interface `HashReply Sid V` by answering
`.program _` with `pure false` (matching unauthorized callers on `ProgrammableRO.resource`). -/
@[expose] def eraseProgram :
    (q : ProgrammableRO.Request Sid V) →
      ProbOracleComp (HashReply Sid V) (ProgrammableRO.Reply Sid V q)
  | .read sid x => ProbOracleComp.query (sid, x)
  | .program _ => pure false

private theorem outside_no_func {D : Set (Position Sid n)}
    (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D) (C : Finset (Fin n))
    {c : Caller (Position Sid n)} (hc : c ∈ outside D Position.party C) (i : Sid) :
    c ≠ .component ⟨i, none⟩ := by
  rintro rfl
  obtain ⟨_, -, hp⟩ := hc (hfunc i)
  cases hp

private theorem globalExec_strip_auth {D : Set (Position Sid n)} {In Out NQ NR AQ AR Q : Type}
    {R : Q → Type} (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D)
    (G : GlobalSetup (Stamped (Position Sid n) R)) (f : Sid × X → Q)
    (strip : (q : Q) → ProbOracleComp (fun p => R (f p)) (R q))
    (hstrip : ∀ c, (∀ i, c ≠ .component ⟨i, none⟩) → ∀ κ q s, ((G κ).handle (c, q)).run s =
      (G κ).runFrom (ProbOracleComp.simulate (fun r => ProbOracleComp.query (c, f r)) (strip q)) s)
    (π : GlobalProtocol n In Out NQ NR (Inside D R))
    (A : ScopedAdv D Position.party AQ AR (RoutedNetQ n In NQ) (RoutedNetR Out NR) R)
    (C : Finset (Fin n)) (Z : GlobalEnvironment n In Out AQ AR
      (Inside (outside D Position.party C) R)) (κ : ℕ) (z : List Bool) :
    GlobalExec G (bindTarget (inside D) π)
      (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ z =
    GlobalExec G (bindTarget (inside D) π)
      (bindAdv (Prod.map id f) (routeAccess fun k c => ⟨_, (A k c).init,
        fun q s => mapGlobalPort strip (((A k c).handle q).run s)⟩)) C
      (bindEnv (Prod.map id f) (bindEnv (install (outside D Position.party C))
        fun k w => mapGlobalPort strip (Z k w))) κ z := by
  let P := outside D Position.party C
  let S := Stamped (Position Sid n) R
  let A₁ :=
    bindAdv (n := n) (B := Inside P R) (accessOutsideMap D Position.party C) fun k _ => A k C
  let Zc := gAbsorbAdversary C A₁ Z κ z
  let M := (shareRight (routeCorrupt C (bindTarget (B := S) (inside D) π κ C))).comp (G κ)
  change GlobalExec G _ (routeAccess.atSet A C) C (bindEnv (install P) Z) κ z = _
  rw [gExec_eq_gExec_dummy, gAbsorbAdversary_install, gExec_dummyAdversary, ← Machine.run_comp,
    gExec_eq_gExec_dummy, gAbsorbAdversary_bind, gExec_dummyAdversary, ← Machine.run_comp]
  let E := execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)
  let σ₂ : (q : _ ⊕ (↥P × Q)) → ProbOracleComp (E ⊕ₒ S) ((E ⊕ₒ Inside P R) q)
    | .inl i => ProbOracleComp.query (Sum.inl i)
    | .inr (c, q) => ProbOracleComp.simulate (fun r => ProbOracleComp.query (Sum.inr (c.val, f r)))
        (strip q)
  have hZ : rename (B := S) _ (Prod.map id f) (gAbsorbAdversary C (routeAccess.atSet (fun k c =>
      ⟨_, (A k c).init, fun q s => mapGlobalPort strip (((A k c).handle q).run s)⟩) C)
      (bindEnv (install P) fun k w => mapGlobalPort strip (Z k w)) κ z) =
      ProbOracleComp.simulate σ₂ Zc := by
    rw [gAbsorbAdversary_install]
    refine (congrArg (rename (B := S) _ (Prod.map id f)) (Eq.trans
      (congrArg (rename (B := Stamped (Position Sid n) (fun p => R (f p))) _ (install P) <|
        gAbsorbAdversary C · _ κ z) (funext fun _ => funext fun _ => congrArg (Machine.mk _ _) <|
        funext fun _ => funext fun _ => by
          simp only [A₁, bindAdv, rename, mapGlobalPort, StateT.run,
            ProbOracleComp.simulate_simulate]
          exact (ProbOracleComp.simulate_simulate _ _ _).trans <|
            congrArg (ProbOracleComp.simulate · _) (funext fun
              | .inl _ => rfl
              | .inr (_, r) => (ProbOracleComp.simulate_simulate _ _ _).trans
                  (by simp [onRight, accessOutsideMap, ProbOracleComp.simulate_query]))))
      (congrArg (rename _ (install P)) (gAbsorbAdversary_mapGlobalPort strip C A₁ Z κ z)))).trans ?_
    exact (ProbOracleComp.simulate_simulate _ _ _).trans <|
      (ProbOracleComp.simulate_simulate _ _ _).trans <|
        congrArg (ProbOracleComp.simulate · Zc) (funext fun
          | .inl _ => rfl
          | .inr _ => (ProbOracleComp.simulate_simulate _ _ _).trans
              (by simp [σ₂, onRight, install, ProbOracleComp.simulate_query]))
  refine congrArg Machine.closeProgram (Eq.trans ?_ (congrArg M.link hZ).symm)
  simp only [bindEnv, Machine.link, rename]
  refine congrArg (Bind.bind _) (funext fun ⟨s₁, sG⟩ => congrArg (Prod.fst <$> ·) ?_)
  refine (Machine.runFrom_simulate M M id (onRight _ (install P)) σ₂ ProbOracleComp.query
    (fun q ⟨t₁, tG⟩ => ?_) Zc (s₁, sG)).trans
    ((congrArg _ (ProbOracleComp.simulate_query_self _)).trans (Prod.map_id.symm ▸ id_map _))
  rw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
  rcases q with l | ⟨⟨c, hc⟩, q⟩
  · rfl
  · have hstep (r : Q) (t : (G κ).State) : M.runFrom (ProbOracleComp.query (.inr (c, r))) (t₁, t) =
        Prod.map id (fun t => (t₁, t)) <$> ((G κ).handle (c, r)).run t := by
      simp only [M, Machine.comp, shareRight, StateT.run, StateT.lift, bind_pure_comp,
        Machine.runFrom_map, Machine.runFrom_query, Functor.map_map, Prod.map_def]
      rfl
    exact (hstep q tG).trans ((congrArg _ (hstrip c (outside_no_func hfunc C hc) κ q tG)).trans
      ((Machine.runFrom_simulate M (G κ) (fun t => (t₁, t))
        (fun r => ProbOracleComp.query (Sum.inr (c, f r))) (fun r => ProbOracleComp.query (c, f r))
        ProbOracleComp.query (fun r t => (hstep (f r) t).trans <| congrArg _
          ((ProbOracleComp.simulate_query_self _).trans (Machine.runFrom_query _ _ _)).symm)
        (strip q) tG).trans (congrArg _ (ProbOracleComp.simulate_query_self _))).symm)

section PolicyAndErasure

variable [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- **Concrete `GlobalExec` passive-observation erasure (`ObservableRO` ↔ `ProgrammableRO`):**
lifts `obsResource_run_hashOnly_eq_progResource` through `bindTarget`, `bindAdv`, and `bindEnv`. -/
theorem eval_globalExec_obsResource_hashOnly_eq_progResource
    {In Out NetQ NetR AdvQ AdvR : Type}
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n In Out NetQ NetR (Stamped (Position Sid n) (HashReply Sid V)))
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR
      (Stamped (Position Sid n) (HashReply Sid V)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (Stamped (Position Sid n) (HashReply Sid V)))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (obsResource n Sid V shouldLog)
        (bindTarget (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) π)
        (bindAdv (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) A) C
        (bindEnv (B := Stamped (Position Sid n) (ObsReply Sid V))
          (Prod.map id toObsReq) Z) κ z).eval =
      (GlobalExec (ProgrammableRO.resource n Sid V)
        (bindTarget (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) π)
        (bindAdv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) A) C
        (bindEnv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) Z) κ z).eval := by
  let prog : ProbOracleComp (Stamped (Position Sid n) (HashReply Sid V)) Bool :=
    (shareRight (routeCorrupt C (π κ C))).link (gAbsorbAdversary C A Z κ z)
  let toHQ : ProbOracleComp (HashOnlySpec n Sid V) Bool :=
    ProbOracleComp.simulate
      (fun r : Caller (Position Sid n) × (Sid × X) =>
        ProbOracleComp.query (spec := HashOnlySpec n Sid V) ⟨r.1, r.2.1, r.2.2⟩) prog
  have hL :
      GlobalExec (obsResource n Sid V shouldLog)
        (bindTarget (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) π)
        (bindAdv (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) A) C
        (bindEnv (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) Z) κ z =
      (obsResource n Sid V shouldLog κ).run (liftHashToObs toHQ) := by
    rw [gExec_eq_gExec_dummy,
      gAbsorbAdversary_bind (B := Stamped (Position Sid n) (ObsReply Sid V))
        (Prod.map id toObsReq) C A Z, gExec_dummyAdversary]
    dsimp only [bindEnv]
    rw [link_bindTarget (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq) π]
    congr 1
    exact ((ProbOracleComp.simulate_simulate
      (fun r : Caller (Position Sid n) × (Sid × X) =>
        ProbOracleComp.query (spec := HashOnlySpec n Sid V) ⟨r.1, r.2.1, r.2.2⟩)
      (fun r : HashQuery n Sid X =>
        ProbOracleComp.query (spec := Stamped (Position Sid n) (ObsReply Sid V))
          (r.caller, .hash r.sid r.input)) prog).trans
      (congrArg (ProbOracleComp.simulate · prog) (funext fun _ =>
        ProbOracleComp.simulate_query _ _))).symm
  have hR :
      GlobalExec (ProgrammableRO.resource n Sid V)
        (bindTarget (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) π)
        (bindAdv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) A) C
        (bindEnv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) Z) κ z =
      (ProgrammableRO.resource n Sid V κ).run (liftHashToProg toHQ) := by
    rw [gExec_eq_gExec_dummy,
      gAbsorbAdversary_bind (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
        (Prod.map id toProgReq) C A Z, gExec_dummyAdversary]
    dsimp only [bindEnv]
    rw [link_bindTarget (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
      (Prod.map id toProgReq) π]
    congr 1
    exact ((ProbOracleComp.simulate_simulate
      (fun r : Caller (Position Sid n) × (Sid × X) =>
        ProbOracleComp.query (spec := HashOnlySpec n Sid V) ⟨r.1, r.2.1, r.2.2⟩)
      (fun r : HashQuery n Sid X =>
        ProbOracleComp.query (spec := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (r.caller, .read r.sid r.input)) prog).trans
      (congrArg (ProbOracleComp.simulate · prog) (funext fun _ =>
        ProbOracleComp.simulate_query _ _))).symm
  rw [hL, hR]
  exact obsResource_run_hashOnly_eq_progResource shouldLog κ toHQ

/-- **Session-scoped logging-policy and log-access-control invariance:** if every authorized
functionality `.observe` call of `prog` targets a session in `U : Set Sid`, and `shouldLog₁` and
`shouldLog₂` agree on every `.hash sid _` query with `sid ∈ U`, then `prog` induces the exact same
output distribution under both policies (`U = ∅` gives `.observe`-free / unauthorized invariance).
-/
theorem obsResource_run_eval_eq_of_policy_agree (U : Set Sid)
    (shouldLog₁ shouldLog₂ : Caller (Position Sid n) → Sid → Bool) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) α)
    (hprog : prog.QueriesSatisfy fun
      | (.component ⟨i, none⟩, .observe) => i ∈ U
      | (_, .observe) => True
      | (c, .hash sid _) => sid ∈ U → shouldLog₁ c sid = shouldLog₂ c sid) :
    ((obsResource n Sid V shouldLog₁ κ).run prog).eval =
      ((obsResource n Sid V shouldLog₂ κ).run prog).eval := by
  let ker (sh : Caller (Position Sid n) → Sid → Bool) :
      (q : Caller (Position Sid n) × ObsRequest Sid X) →
        StateT (ObsState Sid V) PMF (Stamped (Position Sid n) (ObsReply Sid V) q)
    | (c, .hash sid x), st => (obsQuery sh c sid x st).eval
    | (c, .observe), st => PMF.pure (obsObserve c st, st)
  have hgen : ∀ (s₁ s₂ : ObsState Sid V),
      s₁.ro = s₂.ro → (∀ i ∈ U, s₁.obsLog i = s₂.obsLog i) →
      (ProbOracleComp.runWith (ker shouldLog₁) prog s₁).map Prod.fst =
        (ProbOracleComp.runWith (ker shouldLog₂) prog s₂).map Prod.fst := by
    induction prog using ProbOracleComp.induction with
    | pure _ => exact fun _ _ _ _ => by simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | sample_bind _ _ ih =>
      intro s₁ s₂ hro hlog
      simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x =>
        ih x ((OracleComp.QueriesSatisfy.liftBind_iff.mp hprog).2 x) s₁ s₂ hro hlog)
    | query_bind q _ ih =>
      intro s₁ s₂ hro hlog
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      rcases q with ⟨c, ⟨sid, x⟩ | _⟩
      · have hstep (sh : Caller (Position Sid n) → Sid → Bool) (s : ObsState Sid V) :
            ker sh (c, .hash sid x) s = (ProgrammableRO.read sid x s.ro).eval.bind
              (PMF.pure ∘ fun r => (r.1, ⟨r.2, if sh c sid then
                Function.update s.obsLog sid (⟨x, r.1⟩ :: s.obsLog sid) else s.obsLog⟩)) := by
          simp only [ker, obsQuery, ProbComp.eval_map, PMF.map]
          rfl
        rw [hstep shouldLog₁ s₁, hstep shouldLog₂ s₂, hro]
        refine (PMF.bind_bind _ _ _).trans ((Probability.PMF.bind_congr_on_support _ _ _
          fun r _ => ?_).trans (PMF.bind_bind _ _ _).symm)
        simp only [Function.comp_apply]
        refine (PMF.pure_bind (r.1, _) _).trans (Eq.trans ?_ (PMF.pure_bind (r.1, _) _).symm)
        refine ih r.1 (hcont r.1) _ _ rfl fun i hi => ?_
        by_cases his : i = sid
        · subst his
          rw [(by simpa using hq : i ∈ U → shouldLog₁ c i = shouldLog₂ c i) hi]
          split_ifs <;> simp [hlog i hi]
        · split_ifs <;> simp [Function.update_of_ne his, hlog i hi]
      · have hobs : obsObserve c s₁ = obsObserve c s₂ := by
          rcases c with _ | _ | ⟨i, _ | p⟩ <;> try rfl
          exact congrArg some (hlog i hq)
        simp only [ker, PMF.pure_bind, hobs]
        exact ih (obsObserve c s₂) (hcont (obsObserve c s₂)) s₁ s₂ hro hlog
  have hrun (sh : Caller (Position Sid n) → Sid → Bool) :
      ((obsResource n Sid V sh κ).run prog).eval =
        (ProbOracleComp.runWith (ker sh) prog ObsState.empty).map Prod.fst := by
    rw [obsResource_eval_run]
    refine (congrArg (PMF.map Prod.fst)
      (Machine.closeEval_runFrom (obsResource n Sid V sh κ) prog ObsState.empty)).trans
      (congrArg (fun k => (ProbOracleComp.runWith k prog ObsState.empty).map Prod.fst)
        (funext fun ⟨_, req⟩ => funext fun _ => by
          rcases req with ⟨_, _⟩ | _
          · exact Machine.closeEval_sample _
          · exact Machine.closeEval_pure _))
  rw [hrun shouldLog₁, hrun shouldLog₂]
  exact hgen ObsState.empty ObsState.empty rfl (fun _ _ => rfl)

/-- **Authenticated `GlobalExec` log-access-control invariance:** when `D` reserves all
functionality positions (`∀ i, ⟨i, none⟩ ∈ D`) and `π` makes no functionality `.observe` calls,
neither a scoped adversary `routeAccess A` (adversary + corrupted parties) nor an outside
environment `Z` can read any `obsLog`, so any two logging policies `shouldLog₁` and `shouldLog₂`
induce the exact same `GlobalExec` distribution. -/
theorem eval_globalExec_obsResource_policy_eq_of_auth
    {D : Set (Position Sid n)} {In Out NetQ NetR Aq Ar : Type}
    (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D)
    (shouldLog₁ shouldLog₂ : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n In Out NetQ NetR (Inside D (ObsReply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (ObsReply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (ObsReply Sid V)))
    (κ : ℕ) (z : List Bool)
    (hπ : ∀ q s, (((π κ C).handle q).run s).QueriesSatisfy
      (fun r => r.2 = .observe → r.1.val.party ≠ none)) :
    (GlobalExec (obsResource n Sid V shouldLog₁) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z).eval =
      (GlobalExec (obsResource n Sid V shouldLog₂) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z).eval := by
  let R := Stamped (Position Sid n) (ObsReply Sid V)
  let M := shareRight (routeCorrupt C (bindTarget (B := R) (inside D) π κ C))
  have hExec (sh : Caller (Position Sid n) → Sid → Bool) :
      GlobalExec (obsResource n Sid V sh) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z =
      (obsResource n Sid V sh κ).run
        (M.link (bindEnv (B := R) (install (outside D Position.party C))
          (gAbsorbAdversary C
            (bindAdv (accessOutsideMap D Position.party C) (fun k _ => A k C)) Z) κ z)) := by
    change GlobalExec (obsResource n Sid V sh) _ (routeAccess.atSet A C) C _ κ z = _
    rw [gExec_eq_gExec_dummy, gAbsorbAdversary_install, gExec_dummyAdversary]
    rfl
  rw [hExec shouldLog₁, hExec shouldLog₂]
  refine obsResource_run_eval_eq_of_policy_agree ∅ shouldLog₁ shouldLog₂ κ _ ?_
  let noObs : Caller (Position Sid n) × ObsRequest Sid X → Prop := fun
    | (.component ⟨_, none⟩, .observe) => False | _ => True
  have hπsat : ∀ q s, (((bindTarget (B := R) (inside D) π κ C).handle q).run s).QueriesSatisfy
      noObs := fun q s => (hπ q s).simulate fun ⟨⟨⟨_, p⟩, _⟩, req⟩ hr => by
    cases p <;> cases req <;> first | exact .query trivial | exact False.elim (hr rfl rfl)
  have hrun : ∀ (p : ProbOracleComp _ Bool) (s : M.State),
      p.QueriesSatisfy (Sum.elim (fun _ => True) fun r => r.1 ∈ outside D Position.party C) →
      (M.runFrom p s).QueriesSatisfy noObs := by
    intro p
    induction p using ProbOracleComp.induction with
    | pure _ => exact fun _ _ => .pure _
    | sample_bind _ _ ih =>
      intro s hp
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _)
        fun x => ih x s ((OracleComp.QueriesSatisfy.liftBind_iff.mp hp).2 x)
    | query_bind q _ ih =>
      intro s hp
      obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
      rw [Machine.runFrom_bind, Machine.runFrom_query]
      refine OracleComp.QueriesSatisfy.bind ?_ fun res => ih res.1 res.2 (hcont res.1)
      rcases q with (⟨i, x⟩ | (⟨i, x⟩ | u)) | ⟨c, req⟩
      · by_cases hi : i ∈ C <;> simp only [M, shareRight, routeCorrupt, hi, ↓reduceIte, StateT.run]
        · exact .pure _
        · exact hπsat (.inl (i, x)) s
      · by_cases hi : i ∈ C <;>
          simp only [M, shareRight, routeCorrupt, routeNet, hi, ↓reduceIte, StateT.run]
        · exact OracleComp.QueriesSatisfy.bind (hπsat (.inl (i, x)) s) fun _ => .pure _
        · exact .pure _
      · simp only [M, shareRight, routeCorrupt, routeNet, StateT.run]
        exact OracleComp.QueriesSatisfy.bind (hπsat (.inr u) s) fun _ => .pure _
      · simp only [M, shareRight]
        refine (ProbOracleComp.QueriesSatisfy.query ?_).bind fun _ => .pure _
        rcases h : c with _ | _ | ⟨i, _ | _⟩ <;> cases req <;> try trivial
        exact outside_no_func hfunc C hq i h
  have hZsat : (bindEnv (B := R) (install (outside D Position.party C)) (gAbsorbAdversary C
      (bindAdv (accessOutsideMap D Position.party C) (fun k _ => A k C)) Z) κ z).QueriesSatisfy
      (Sum.elim (fun _ => True) fun r => r.1 ∈ outside D Position.party C) :=
    (queriesSatisfy_rename (B := R) (install (outside D Position.party C)) _).mono fun
      | .inl _, _ => trivial
      | .inr _, ⟨⟨c, _⟩, rfl⟩ => c.property
  refine (OracleComp.QueriesSatisfy.bind (ProbOracleComp.QueriesSatisfy.sample _) fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hrun _ s hZsat)).mono fun q hr => ?_
  rcases q with _ | ⟨_ | _ | ⟨_, _ | _⟩, ⟨_, _⟩ | _⟩ <;> simp_all [noObs]

/-- **Authenticated `.observe` erasure on `GlobalExec`:** when `D` reserves all functionality
positions (`∀ i, ⟨i, none⟩ ∈ D`), replacing every `.observe` call of a scoped adversary `A` and
outside environment `Z` by `pure none` via `eraseObserve` preserves `GlobalExec` identically on any
protocol `π` over `Inside D (ObsReply Sid V)` (including protocols that themselves call `.observe`
at reserved functionality positions). -/
theorem globalExec_obsResource_eraseObserve {D : Set (Position Sid n)}
    {In Out NQ NR AQ AR : Type} (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D)
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n In Out NQ NR (Inside D (ObsReply Sid V)))
    (A : ScopedAdv D Position.party AQ AR (RoutedNetQ n In NQ) (RoutedNetR Out NR) (ObsReply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AQ AR (Inside (outside D Position.party C) (ObsReply Sid V)))
    (κ : ℕ) (z : List Bool) :
    GlobalExec (obsResource n Sid V shouldLog)
        (bindTarget (inside D) π)
        (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ z =
      GlobalExec (obsResource n Sid V shouldLog)
        (bindTarget (inside D) π)
        (bindAdv (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq)
          (routeAccess fun k c => ⟨(A k c).State, (A k c).init, fun q s =>
            mapGlobalPort eraseObserve (((A k c).handle q).run s)⟩)) C
        (bindEnv (B := Stamped (Position Sid n) (ObsReply Sid V)) (Prod.map id toObsReq)
          (bindEnv (install (outside D Position.party C)) fun k w =>
            mapGlobalPort eraseObserve (Z k w))) κ z :=
  globalExec_strip_auth hfunc (obsResource n Sid V shouldLog) toObsReq eraseObserve
    (fun c hc _ q _ => by
      rcases q with ⟨_, _⟩ | _
      · exact (Machine.runFrom_query _ _ _).symm
      · rcases c with _ | _ | ⟨i, _ | _⟩
        · rfl
        · rfl
        · exact False.elim (hc i rfl)
        · rfl)
    π A C Z κ z

/-- **Authenticated `.program` erasure on `GlobalExec`:** symmetric dual for
`ProgrammableRO.resource`, replacing unauthorized `.program` calls of `A` and `Z` by `pure false`
via `eraseProgram` on any protocol `π` over `Inside D (ProgrammableRO.Reply Sid V)` (including
protocols that themselves call `.program` at reserved functionality positions). -/
theorem globalExec_progResource_eraseProgram {D : Set (Position Sid n)}
    {In Out NQ NR AQ AR : Type} (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D)
    (π : GlobalProtocol n In Out NQ NR (Inside D (ProgrammableRO.Reply Sid V)))
    (A : ScopedAdv D Position.party AQ AR (RoutedNetQ n In NQ) (RoutedNetR Out NR)
      (ProgrammableRO.Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AQ AR
      (Inside (outside D Position.party C) (ProgrammableRO.Reply Sid V)))
    (κ : ℕ) (z : List Bool) :
    GlobalExec (ProgrammableRO.resource n Sid V)
        (bindTarget (inside D) π)
        (routeAccess A) C (bindEnv (install (outside D Position.party C)) Z) κ z =
      GlobalExec (ProgrammableRO.resource n Sid V)
        (bindTarget (inside D) π)
        (bindAdv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq)
          (routeAccess fun k c => ⟨(A k c).State, (A k c).init, fun q s =>
            mapGlobalPort eraseProgram (((A k c).handle q).run s)⟩)) C
        (bindEnv (B := Stamped (Position Sid n) (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq)
          (bindEnv (install (outside D Position.party C)) fun k w =>
            mapGlobalPort eraseProgram (Z k w))) κ z :=
  globalExec_strip_auth hfunc (ProgrammableRO.resource n Sid V) toProgReq eraseProgram
    (fun c hc _ q _ => by
      rcases q with ⟨_, _⟩ | _
      · exact (Machine.runFrom_query _ _ _).symm
      · rcases c with _ | _ | ⟨i, _ | _⟩
        · rfl
        · rfl
        · exact False.elim (hc i rfl)
        · rfl)
    π A C Z κ z

/-- **Authenticated passive-observation erasure (`AuthEmulatesWithin` equivalence):** when `D`
reserves all functionality positions (`∀ i, ⟨i, none⟩ ∈ D`), hash-only protocols `π` and `φ` satisfy
`AuthEmulatesWithin` under `obsResource n Sid V shouldLog` (for any policy `shouldLog`) iff they
satisfy `AuthEmulatesWithin` under `ProgrammableRO.resource n Sid V` with identical overhead `g`
and error `ε`. -/
theorem authEmulatesWithin_obsResource_iff_progResource
    {D : Set (Position Sid n)} {X' Y U V' U' V'' : Type}
    (hfunc : ∀ i : Sid, (⟨i, none⟩ : Position Sid n) ∈ D)
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (π : GlobalProtocol n X' Y U V' (Inside D (HashReply Sid V)))
    (φ : GlobalProtocol n X' Y U' V'' (Inside D (HashReply Sid V)))
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} :
    AuthEmulatesWithin (obsResource n Sid V shouldLog) Position.party
        (bindTarget (B := Inside D (ObsReply Sid V)) (Prod.map id toObsReq) π)
        (bindTarget (B := Inside D (ObsReply Sid V)) (Prod.map id toObsReq) φ) g ε ↔
      AuthEmulatesWithin (ProgrammableRO.resource n Sid V) Position.party
        (bindTarget (B := Inside D (ProgrammableRO.Reply Sid V)) (Prod.map id toProgReq) π)
        (bindTarget (B := Inside D (ProgrammableRO.Reply Sid V))
          (Prod.map id toProgReq) φ) g ε := by
  let o2p : ∀ q, ProbOracleComp (ProgrammableRO.Reply Sid V) (ObsReply Sid V q)
    | .hash s x => ProbOracleComp.query (toProgReq (V := V) (s, x)) | .observe => pure none
  let p2o : ∀ q, ProbOracleComp (ObsReply Sid V) (ProgrammableRO.Reply Sid V q)
    | .read s x => ProbOracleComp.query (toObsReq (s, x)) | .program _ => pure false
  have ho2p q : ProbOracleComp.simulate eraseProgram (o2p q) = eraseObserve q := by cases q <;> rfl
  have hp2o q : ProbOracleComp.simulate eraseObserve (p2o q) = eraseProgram q := by cases q <;> rfl
  have hqb_o : ∀ q, OracleComp.IsQueryBounded (o2p q) 1
    | .hash _ _ => .query _ | .observe => .pure _ 1
  have hqb_p : ∀ q, OracleComp.IsQueryBounded (p2o q) 1
    | .read _ _ => .query _ | .program _ => .pure _ 1
  have hqb {ι I α Qₐ Qb} {L : ι → Type} {Rₐ : Qₐ → Type} {Rb : Qb → Type} {σ}
      (hσ : ∀ q, OracleComp.IsQueryBounded (σ q) 1) {k : ℕ}
      {p : ProbOracleComp (L ⊕ₒ fun r : I × Qₐ => Rₐ r.2) α} (hp : OracleComp.IsQueryBounded p k) :
      OracleComp.IsQueryBounded (mapGlobalPort (R₂ := Rb) σ p) k :=
    ProbOracleComp.isQueryBounded_simulate_withSamples (fun q => q.casesOn (fun _ => .query _)
      fun x => ProbOracleComp.isQueryBounded_simulate_withSamples (fun _ => .query _) (hσ x.2)) hp
  let mapA {NQ NR AQ AR Q₁ Q₂} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type}
      (σ : ∀ q, ProbOracleComp R₂ (R₁ q)) (A : ScopedAdv D Position.party AQ AR
        (RoutedNetQ n X' NQ) (RoutedNetR Y NR) R₁) : ScopedAdv D Position.party AQ AR _ _ R₂ :=
    fun k c => ⟨_, (A k c).init, fun q s => mapGlobalPort σ (((A k c).handle q).run s)⟩
  have hmapA {NQ NR AQ AR Q₁ Q₂ Q₃} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
      {σ₁ : ∀ q, ProbOracleComp R₂ (R₁ q)} {σ₂ : ∀ q, ProbOracleComp R₃ (R₂ q)}
      {σ₃ : ∀ q, ProbOracleComp R₃ (R₁ q)} (h : ∀ q, ProbOracleComp.simulate σ₂ (σ₁ q) = σ₃ q)
      (A : _) : mapA (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR) σ₂ (mapA σ₁ A) = mapA σ₃ A :=
    funext fun _ => funext fun _ => congrArg (Machine.mk _ _) <|
      funext fun _ => funext fun _ => mapGlobalPort_comp σ₁ σ₂ σ₃ h _
  have hEq {NQ NR AQ AR} (ψ : GlobalProtocol n X' Y NQ NR (Inside D (HashReply Sid V))) {C κ z}
      {A₁ A₂} {Z₁ Z₂ : GlobalEnvironment n X' Y AQ AR (Inside (outside D Position.party C) _)}
      (hA : mapA eraseProgram A₁ = mapA eraseObserve A₂)
      (hZ : ∀ k w, mapGlobalPort eraseProgram (Z₁ k w) = mapGlobalPort eraseObserve (Z₂ k w)) :
      (GlobalExec (ProgrammableRO.resource n Sid V) (bindTarget (inside D) (bindTarget
        (Prod.map id toProgReq) ψ)) (routeAccess A₁) C (bindEnv (install _) Z₁) κ z).eval =
      (GlobalExec (obsResource n Sid V shouldLog) (bindTarget (inside D) (bindTarget
        (Prod.map id toObsReq) ψ)) (routeAccess A₂) C (bindEnv (install _) Z₂) κ z).eval := by
    have h1 := eval_globalExec_obsResource_hashOnly_eq_progResource shouldLog
      (bindTarget (inside D) ψ) (routeAccess (mapA eraseObserve A₂)) C
      (bindEnv (install _) fun k w => mapGlobalPort eraseObserve (Z₂ k w)) κ z
    conv_rhs at h1 => rw [← hA, ← funext fun k => funext (hZ k)]
    have hsw {Q} (R : Q → Type) (f : Sid × X → Q) (h : GlobalProtocol n X' Y NQ NR _) :=
      (bindTarget_comp (B := Stamped (Position Sid n) R) (Prod.map id f) (inside D) h).trans
        (bindTarget_comp (B := Stamped (Position Sid n) R) (inside D) (Prod.map id f) h).symm
    have h1' := hsw (ObsReply Sid V) toObsReq ψ ▸ hsw (ProgrammableRO.Reply Sid V) toProgReq ψ ▸ h1
    exact (congrArg _ (globalExec_progResource_eraseProgram hfunc _ A₁ C Z₁ κ z)).trans <|
      h1'.symm.trans (congrArg _
        (globalExec_obsResource_eraseObserve hfunc shouldLog _ A₂ C Z₂ κ z)).symm
  refine ⟨fun h Aq Ar A pA hA => ?_, fun h Aq Ar A pA hA => ?_⟩
  · obtain ⟨S, pS, hS, hg, hadv⟩ := h Aq Ar (mapA p2o A) pA
      fun k c => ⟨(hA k c).1, fun _ _ => hqb hqb_p ((hA k c).2 _ _)⟩
    refine ⟨mapA o2p S, pS, fun k c => ⟨(hS k c).1, fun _ _ => hqb hqb_o ((hS k c).2 _ _)⟩, hg,
      fun C Z pZ hZ κ z => (congrArg₂ Game.advantage (hEq π (hmapA hp2o A).symm fun _ _ =>
        (mapGlobalPort_comp _ _ _ hp2o _).symm) (hEq φ (hmapA ho2p S) fun _ _ =>
        (mapGlobalPort_comp _ _ _ hp2o _).symm)).trans_le (hadv C _ pZ
        (fun _ _ => hqb hqb_p (hZ _ _)) κ z)⟩
  · obtain ⟨S, pS, hS, hg, hadv⟩ := h Aq Ar (mapA o2p A) pA
      fun k c => ⟨(hA k c).1, fun _ _ => hqb hqb_o ((hA k c).2 _ _)⟩
    refine ⟨mapA p2o S, pS, fun k c => ⟨(hS k c).1, fun _ _ => hqb hqb_p ((hS k c).2 _ _)⟩, hg,
      fun C Z pZ hZ κ z => (congrArg₂ Game.advantage (hEq π (hmapA ho2p A) fun _ _ =>
        mapGlobalPort_comp _ _ _ ho2p _) (hEq φ (hmapA hp2o S).symm fun _ _ =>
        mapGlobalPort_comp _ _ _ ho2p _)).symm.trans_le (hadv C _ pZ
        (fun _ _ => hqb hqb_o (hZ _ _)) κ z)⟩

end PolicyAndErasure

/-! #### Transparent Authorized Observation Realization and Tight Composition -/

section AuthObserveRealization

variable {Val : Type}

/-- Authenticated `ObservableRO` reader protocol over reservation `D`, forwarding party `(i, x)` to
`(.component ⟨t, some i⟩, .hash t x)`. -/
@[expose] def obsROReaderProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .hash t x)
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Authenticated `ObservableRO` protocol hashing `(t, x)` at `⟨t, some i⟩`, calling `.observe` at
authorized `⟨t, none⟩`, and returning `some v` iff `log?.isSome = true`. -/
@[expose] def obsROCheckObserveProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_func : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .hash t x)
          let log? ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_func⟩, .observe)
          return (cond (log? : Option _).isSome (some (v : Val)) none, s)
      | .inr _ => fun s => pure ((), s) }

/-- Executing `obsROCheckObserveProto` produces the exact same `GlobalExec` distribution as
`obsROReaderProto` for every logging policy, adversary, corruption set, and environment. -/
theorem globalExec_obsROCheckObserve_eq_reader [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (t : Sid) (D : Set (Position Sid n))
    (ht_func : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid n) (ObsReply Sid (fun _ : X => Val))))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Val AdvQ AdvR
      (Stamped (Position Sid n) (ObsReply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (obsResource n Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) (obsROCheckObserveProto X Val t D ht_func ht_party))
        A C Z κ z).eval =
      (GlobalExec (obsResource n Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) (obsROReaderProto X Val t D ht_party)) A C Z κ z).eval := by
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp,
    gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  let wrap (P : GlobalProtocol n X Val Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val)))) :=
    (shareRight (routeCorrupt C (bindTarget (inside D) P κ C))).comp
      (obsResource n Sid (fun _ => Val) shouldLog κ)
  refine SSP.eval_run_eq_of_represent
    (wrap (obsROCheckObserveProto X Val t D ht_func ht_party))
    (wrap (obsROReaderProto X Val t D ht_party)) _root_.id (PMF.map_id _) (fun q st => ?_) _
  rcases st with ⟨⟨⟩, s⟩
  have hpair (i : Fin n) (x : X) :
      Machine.closeEval ((obsResource n Sid (fun _ => Val) shouldLog κ).runFrom
        ((bindTarget (B := Stamped (Position Sid n) (ObsReply Sid (fun _ : X => Val))) (inside D)
          (obsROCheckObserveProto X Val t D ht_func ht_party) κ C).handle (.inl (i, x)) ()) s) =
      Machine.closeEval ((obsResource n Sid (fun _ => Val) shouldLog κ).runFrom
        ((bindTarget (B := Stamped (Position Sid n) (ObsReply Sid (fun _ : X => Val))) (inside D)
          (obsROReaderProto X Val t D ht_party) κ C).handle (.inl (i, x)) ()) s) := by
    uc_norm [bindTarget, obsROCheckObserveProto, obsROReaderProto, inside, StateT.run,
      Option.isSome_some, Bool.cond_true]
  change PMF.map (Prod.map id id) _ = _
  rw [Prod.map_id, PMF.map_id]
  rcases q with ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟩⟩⟩ | g
  · by_cases hi : i ∈ C
    · uc_norm [wrap, Machine.comp, shareRight, routeCorrupt, StateT.run, hi]
    · uc_norm [wrap, Machine.comp, shareRight, routeCorrupt, hi, ↓reduceIte,
        Equiv.prodAssoc_apply, hpair i x]
  · by_cases hi : i ∈ C
    · uc_norm [wrap, Machine.comp, shareRight, routeCorrupt, routeNet, hi, ↓reduceIte,
        Equiv.prodAssoc_apply, hpair i x]
    · uc_norm [wrap, Machine.comp, shareRight, routeCorrupt, routeNet, StateT.run, hi]
  · rfl
  · rfl

/-- Concrete black-box authenticated emulation (`AuthEmulatesWithin`) of `obsROReaderProto` by
`obsROCheckObserveProto` with simulator call overhead `Polynomial.X` and error `0`. -/
theorem obsROCheckObserve_authEmulatesWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (t : Sid) (D : Set (Position Sid n))
    (ht_func : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    AuthEmulatesWithin (obsResource n Sid (fun _ => Val) shouldLog) Position.party
      (obsROCheckObserveProto X Val t D ht_func ht_party)
      (obsROReaderProto X Val t D ht_party) Polynomial.X (fun _ _ _ => 0) := by
  intro Aq Ar A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z => ?_⟩
  rw [gAdvantage, globalExec_obsROCheckObserve_eq_reader shouldLog t D ht_func ht_party,
    Game.advantage_self]

/-- Unconditional tight authenticated composition for `obsROCheckObserveProto`: under any outer
hybrid protocol `ρ` (without requiring disjointness or polynomial bounds on `ρ`), replacing
`obsROCheckObserveProto` with `obsROReaderProto` incurs `0` error and overhead `Polynomial.X`. -/
theorem obsROCheckObserve_compose [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] {In Out NQ NR : Type}
    (shouldLog : Caller (Position Sid n) → Sid → Bool)
    (t : Sid) (D E : Set (Position Sid n))
    (ht_func : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Val
      (Inside E (ObsReply Sid (fun _ : X => Val)))) :
    AuthEmulatesWithin (obsResource n Sid (fun _ => Val) shouldLog) Position.party
      (GlobalPort.compose ρ (obsROCheckObserveProto X Val t D ht_func ht_party))
      (GlobalPort.compose ρ (obsROReaderProto X Val t D ht_party))
      Polynomial.X (fun _ _ _ => 0) := by
  intro Aq Ar A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z => ?_⟩
  let R := Stamped (Position Sid n) (ObsReply Sid (fun _ : X => Val))
  have heval (π : GlobalProtocol n X Val Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val)))) :
      (GlobalExec (obsResource n Sid (fun _ => Val) shouldLog)
        (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ π)) (routeAccess A) C
        (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ z).eval =
      (GlobalExec (obsResource n Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) π) (gDummyAdversary n _ _ _) C
        (gAbsorbHybrid C (bindOuter (inside E) ρ)
          (gAbsorbAdversary C (routeAccess A)
            (bindEnv (install (outside (D ∪ E) Position.party C)) Z))) κ z).eval := by
    have hbind : bindTarget (B := R) (inside (D ∪ E)) (GlobalPort.compose ρ π) =
        gCompose (bindOuter (B := R) (inside E) ρ) (bindTarget (B := R) (inside D) π) :=
      (bindTarget_gCompose (B := R) (inside (D ∪ E)) _ _).trans <| congrArg₂ gCompose
        (bindOuter_comp (D := R) (inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_right) id) ρ)
        (bindTarget_comp (B := R) (inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_left) id) π)
    rw [hbind, gExec_eq_gExec_dummy, gExec_gCompose_dummy]
  rw [gAdvantage, heval, heval,
    globalExec_obsROCheckObserve_eq_reader shouldLog t D ht_func ht_party, Game.advantage_self]

end AuthObserveRealization

end ErasureAndInvariance

/-! ### Part 3: Sharp Quantitative Observability and Logging-Policy Separations -/

section Separations

section SetupPolicySeparation

variable {n : ℕ} {Sid X : Type} {V : X → Type}

/-- Minimal `2`-query (`obsROHashCost = 1`) distinguisher separating `crossSessionLog` from
`nonFuncLog`: hashes `(t, x₀)` as `.component ⟨t, some p⟩`, then calls `.observe` as
`.component ⟨t, none⟩` and tests whether the log is nonempty. -/
@[expose] def sameSessionLogCheckProg (t : Sid) (p : Fin n) (x₀ : X) :
    ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) Bool := do
  let _ ← ProbOracleComp.query (spec := Stamped (Position Sid n) (ObsReply Sid V))
    (.component ⟨t, some p⟩, .hash t x₀)
  let log? ← ProbOracleComp.query (spec := Stamped (Position Sid n) (ObsReply Sid V))
    (.component ⟨t, none⟩, .observe)
  return !(log?.getD []).isEmpty

/-- `sameSessionLogCheckProg` makes at most `2` external queries (`ProbOracleComp.IsQueryBounded`).
-/
theorem sameSessionLogCheckProg_isQueryBounded (t : Sid) (p : Fin n) (x₀ : X) :
    ProbOracleComp.IsQueryBounded (sameSessionLogCheckProg (V := V) t p x₀) 2 :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (by decide)

variable [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- **Query minimality (`q = 1`) for logging-policy separation on `obsResource`:** every `1`-query
program (`ProbOracleComp.IsQueryBounded D 1`, arbitrary private coins and caller stamps) achieves
exact advantage `0` between any two policies `shouldLog₁` and `shouldLog₂`. -/
theorem obsResource_policy_within_one_eq_zero
    (shouldLog₁ shouldLog₂ : Caller (Position Sid n) → Sid → Bool) (κ : ℕ)
    (D : ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) Bool)
    (hD : ProbOracleComp.IsQueryBounded D 1) :
    Game.advantage ((obsResource n Sid V shouldLog₁ κ).run D).eval
      ((obsResource n Sid V shouldLog₂ κ).run D).eval = 0 := by
  have hEq := Machine.eval_run_eq_of_probQueryBounded_one
    (obsResource n Sid V shouldLog₁ κ) (obsResource n Sid V shouldLog₂ κ)
    ObsState.empty ObsState.empty rfl rfl (fun q => ?_) hD
  · rw [hEq, Game.advantage_self]
  · rcases q with ⟨c, ⟨sid, x⟩ | _⟩
    · uc_norm [obsQuery, ProbComp.eval_map]
    · uc_norm

/-- **Exact `2`-query separation (`= 1`) between `crossSessionLog` and `nonFuncLog`:**
`sameSessionLogCheckProg t p x₀` achieves exact advantage `1` on `obsResource`. -/
theorem obsResource_crossSession_nonFunc_twoQueries_eq_one (t : Sid) (p : Fin n) (x₀ : X) (κ : ℕ) :
    Game.advantage ((obsResource n Sid V crossSessionLog κ).run
        (sameSessionLogCheckProg t p x₀)).eval
      ((obsResource n Sid V nonFuncLog κ).run
        (sameSessionLogCheckProg t p x₀)).eval = 1 := by
  have hrun (sh : Caller (Position Sid n) → Sid → Bool) :
      ((obsResource n Sid V sh κ).run (sameSessionLogCheckProg t p x₀)).eval =
        PMF.pure (sh (.component ⟨t, some p⟩) t) := by
    rw [obsResource_eval_run]
    uc_norm [sameSessionLogCheckProg,
      obsQuery_miss sh (.component ⟨t, some p⟩) t x₀ ObsState.empty rfl]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
    cases hsh : sh (.component ⟨t, some p⟩) t <;> simp
  rw [hrun crossSessionLog, hrun nonFuncLog, crossSessionLog_component_same,
    nonFuncLog_component_some]
  simp [Game.advantage, Game.succProbability]

/-- Universe-polymorphic `{Resource : Type*}` refutation of any `Game.IndistinguishableWithin`
bound `< 1` between `obsResource ... crossSessionLog` and `obsResource ... nonFuncLog`. -/
theorem not_indistinguishableWithin_crossSession_nonFunc {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) Bool) → Prop}
    (t : Sid) (p : Fin n) (x₀ : X)
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hWithin : Within κ r (fun _ _ => sameSessionLogCheckProg t p x₀)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun (D : ℕ → List Bool → ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) Bool)
        k => ((obsResource n Sid V crossSessionLog k).run (D k [])).eval)
      (fun (D : ℕ → List Bool → ProbOracleComp (Stamped (Position Sid n) (ObsReply Sid V)) Bool)
        k => ((obsResource n Sid V nonFuncLog k).run (D k [])).eval)
      Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r (fun _ _ => sameSessionLogCheckProg t p x₀)
    hWithin ?_
  simpa only [obsResource_crossSession_nonFunc_twoQueries_eq_one] using hε

end SetupPolicySeparation

/-! #### Authenticated Separations (`n = 1`) and Closed Plain-UC `ConcreteWitness` Separation -/

section AuthAndConcreteSeparations

variable {Sid : Type}

/-- Authenticated `ObservableRO` protocol attempting `.observe` from an unauthorized party position
`⟨t, some 0⟩` (always returning `none`). -/
@[expose] def obsROUnauthObserveProto (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .hash t x)
          let log? ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .observe)
          return (cond (log? : Option _).isSome (some (v : Val)) none, s)
      | .inr _ => fun s => pure ((), s) }

/-- Authenticated `ObservableRO` self-log probe protocol: hashes `(t, x)` at `⟨t, some 0⟩`,
observes at `⟨t, none⟩`, and outputs whether session `t`'s observation log is nonempty. -/
@[expose] def obsROSelfLogProbeProto (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) :
    GlobalProtocol 1 X Bool Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let _ ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .hash t x)
          let log? ← ProbOracleComp.query (spec := Inside D (ObsReply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_func⟩, .observe)
          return (some !((log? : Option _).getD []).isEmpty, s)
      | .inr _ => fun s => pure ((), s) }

/-- Ideal constant-`false` authenticated protocol (never queries `obsResource`). -/
@[expose] def obsROFalseProto (X Val : Type) (D : Set (Position Sid 1)) :
    GlobalProtocol 1 X Bool Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, _) => fun s => pure (some false, s)
      | .inr _ => fun s => pure ((), s) }

/-- Minimal `1`-query environment querying party `(0, x₀)` and checking `Option.isSome`. -/
@[expose] def obsROObserveCheckEnv (X Val : Type) (x₀ : X) {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Val AdvQ AdvR (ObsReply Sid (fun _ : X => Val)) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ ObsReply Sid (fun _ : X => Val))
      (.inl (.inl ((0 : Fin 1), x₀)))
    return r.isSome

/-- Minimal `1`-query environment querying party `(0, x₀)` and returning `r.getD false`. -/
@[expose] def obsROSinglePartyProbeEnv (X Val : Type) (x₀ : X) {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Bool AdvQ AdvR (ObsReply Sid (fun _ : X => Val)) :=
  fun _ _ => do
    let r ← ProbOracleComp.query
      (spec := execSpec 1 X Bool AdvQ AdvR ⊕ₒ ObsReply Sid (fun _ : X => Val))
      (.inl (.inl ((0 : Fin 1), x₀)))
    return r.getD false

/-- Minimal `2`-query observability probe environment: hashes `(t, x₀)`, then queries party
`(0, x₀)` and returns `r.getD false`. -/
@[expose] def obsROLogProbeEnv (X Val : Type) (t : Sid) (x₀ : X) {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Bool AdvQ AdvR (ObsReply Sid (fun _ : X => Val)) :=
  fun _ _ => do
    let _ ← ProbOracleComp.query
      (spec := execSpec 1 X Bool AdvQ AdvR ⊕ₒ ObsReply Sid (fun _ : X => Val))
      (.inr (.hash t x₀))
    let r ← ProbOracleComp.query
      (spec := execSpec 1 X Bool AdvQ AdvR ⊕ₒ ObsReply Sid (fun _ : X => Val))
      (.inl (.inl ((0 : Fin 1), x₀)))
    return r.getD false

private abbrev embedNoAdv {X Y AdvQ AdvR ιG : Type} {GSpec : ιG → Type} :
    (q : (Fin 1 × X) ⊕ ιG) →
      ProbOracleComp (execSpec 1 X Y AdvQ AdvR ⊕ₒ GSpec) ((partySpec 1 X Y ⊕ₒ GSpec) q)
  | .inl q => ProbOracleComp.query (spec := execSpec 1 X Y AdvQ AdvR ⊕ₒ GSpec) (.inl (.inl q))
  | .inr g => ProbOracleComp.query (spec := execSpec 1 X Y AdvQ AdvR ⊕ₒ GSpec) (.inr g)

private theorem gAdvantage_noAdv_eq_one {X Y NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
    (G : GlobalSetup GSpec) (π φ : GlobalProtocol 1 X Y NetQ NetR GSpec)
    (A S : GlobalExecAdversary 1 X Y NetQ NetR AdvQ AdvR GSpec)
    (Z : GlobalEnvironment 1 X Y AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp (partySpec 1 X Y ⊕ₒ GSpec) Bool)
    (hZ : Z κ z = ProbOracleComp.simulate embedNoAdv p)
    (h1 : (((shareRight (routeCorrupt ∅ (π κ ∅))).comp (G κ)).run
      (ProbOracleComp.simulate embedNoAdv p)).eval = PMF.pure true)
    (h2 : (((shareRight (routeCorrupt ∅ (φ κ ∅))).comp (G κ)).run
      (ProbOracleComp.simulate embedNoAdv p)).eval = PMF.pure false) :
    gAdvantage G π φ A S ∅ Z κ z = 1 := by
  have heval (ψ : GlobalProtocol 1 X Y NetQ NetR GSpec)
      (A' : GlobalExecAdversary 1 X Y NetQ NetR AdvQ AdvR GSpec) :
      (GlobalExec G ψ A' ∅ Z κ z).eval =
        (((shareRight (routeCorrupt ∅ (ψ κ ∅))).comp (G κ)).run
          (ProbOracleComp.simulate embedNoAdv p)).eval := by
    rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, gAbsorbAdversary, hZ, ← Machine.run_comp]
    have hlink : (gLiftAdversary (In := X) (Out := Y) (A' κ ∅)).link
        (ProbOracleComp.simulate embedNoAdv p) =
        ProbOracleComp.sample (A' κ ∅).init >>= fun _ => ProbOracleComp.simulate embedNoAdv p := by
      dsimp only [Machine.link]
      refine congrArg (Bind.bind _) (funext fun sA => ?_)
      have hf := Machine.runFrom_simulate_of_forward (gLiftAdversary (In := X) (Out := Y) (A' κ ∅))
        sA embedNoAdv embedNoAdv (fun q => by
          cases q <;> rw [Machine.runFrom_query] <;>
            simp [embedNoAdv, gLiftAdversary, StateT.run, StateT.lift, bind_pure_comp]) p
      rw [hf, Functor.map_map]
      exact id_map _
    rw [hlink]
    uc_norm [PMF.bind_const]
  rw [gAdvantage, heval π A, heval φ S, h1, h2]
  simp [Game.advantage, Game.succProbability]

private theorem not_authEmulatesWithin_of_env {X Y Val : Type}
    (shouldLog : Caller (Position Sid 1) → Sid → Bool)
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (D : Set (Position Sid 1))
    {π φ : GlobalProtocol 1 X Y Unit Unit (Inside D (ObsReply Sid (fun _ : X => Val)))}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (Z₀ : GlobalEnvironment 1 X Y (RoutedNetQ 1 X Unit) (RoutedNetR Y Unit)
      (ObsReply Sid (fun _ : X => Val)))
    {qZ : ℕ} (hZ : Z₀.PolyBounded (Polynomial.C qZ)) {κ : ℕ} {bound : ℝ≥0}
    (hadv : ∀ S : GlobalExecAdversary 1 X Y Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Y Unit)
        (Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))),
      gAdvantage (obsResource 1 Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) π) (bindTarget (inside D) φ)
        (gDummyAdversary 1 _ _ _) S ∅ (bindEnv (Prod.mk .environment) Z₀) κ [] = bound)
    (hlt : ε 1 (Polynomial.C qZ) κ < bound) :
    ¬ AuthEmulatesWithin (obsResource 1 Sid (fun _ => Val) shouldLog) Position.party π φ g ε := by
  intro h
  obtain ⟨_, _, S, _, ha⟩ := h.dummy
  have hle := ha ∅ _ (Polynomial.C qZ) (bindEnv_polyBounded
    (B := Inside (outside D Position.party ∅) (ObsReply Sid (fun _ : X => Val)))
    (Prod.mk ⟨.environment, trivial⟩) hZ) κ []
  have hZeq : bindEnv (B := Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (install (outside D Position.party ∅))
      (bindEnv (B := Inside (outside D Position.party ∅) (ObsReply Sid (fun _ : X => Val)))
        (Prod.mk ⟨.environment, trivial⟩) Z₀) =
      bindEnv (Prod.mk .environment) Z₀ :=
    bindEnv_comp (B := Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (install (outside D Position.party ∅)) (Prod.mk ⟨.environment, trivial⟩) Z₀
  rw [hZeq, hadv (routeAccess S)] at hle
  exact not_lt_of_ge hle hlt

/-- **Exact `1`-query separation (`= 1`) between authorized and unauthorized `.observe`:**
`bindEnv (Prod.mk .environment) (obsROObserveCheckEnv X Val x₀)` distinguishes
`obsROCheckObserveProto` from `obsROUnauthObserveProto` with exact advantage `1` against arbitrary
`A` and `S`. -/
theorem gAdvantage_obsROCheckObserve_unauth_eq_one {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (shouldLog : Caller (Position Sid 1) → Sid → Bool)
    (t : Sid) (x₀ : X) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (obsResource 1 Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) (obsROCheckObserveProto X Val t D ht_func
          fun i => Fin.eq_zero i ▸ ht_party))
        (bindTarget (inside D) (obsROUnauthObserveProto X Val t D ht_party))
        A S ∅ (bindEnv (Prod.mk .environment) (obsROObserveCheckEnv X Val x₀)) κ z = 1 := by
  let p : ProbOracleComp
      (partySpec 1 X Val ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))) Bool := do
    let r ← ProbOracleComp.query
      (spec := partySpec 1 X Val ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (.inl ((0 : Fin 1), x₀))
    return (r : Option Val).isSome
  refine gAdvantage_noAdv_eq_one _ _ _ A S _ κ z p
    (by uc_norm [bindEnv, obsROObserveCheckEnv, rename, onRight, p, embedNoAdv]) ?_ ?_
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget,
      obsROCheckObserveProto, inside, StateT.run, Finset.notMem_empty, ↓reduceIte,
      Equiv.prodAssoc_apply, Option.isSome_some, Bool.cond_true]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true)
      fun _ _ => rfl).trans (PMF.bind_const _ _)
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget,
      obsROUnauthObserveProto, inside, StateT.run, Finset.notMem_empty, ↓reduceIte,
      Equiv.prodAssoc_apply, Option.isSome_none, Bool.cond_false, PMF.bind_const]

/-- Refutes `AuthEmulatesWithin` between `obsROCheckObserveProto` and `obsROUnauthObserveProto`
whenever `ε 1 1 κ < 1`. -/
theorem not_authEmulatesWithin_obsROCheckObserve_unauth {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val]
    (shouldLog : Caller (Position Sid 1) → Sid → Bool)
    (t : Sid) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 1 κ < 1) :
    ¬ AuthEmulatesWithin (obsResource 1 Sid (fun _ => Val) shouldLog) Position.party
        (obsROCheckObserveProto X Val t D ht_func fun i => Fin.eq_zero i ▸ ht_party)
        (obsROUnauthObserveProto X Val t D ht_party) g ε :=
  not_authEmulatesWithin_of_env shouldLog D (obsROObserveCheckEnv X Val (Classical.arbitrary X))
    (qZ := 1)
    (fun _ _ => by
      rw [Polynomial.eval_C]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide))
    (fun S => gAdvantage_obsROCheckObserve_unauth_eq_one shouldLog t (Classical.arbitrary X)
      D ht_func ht_party _ S κ [])
    (by simpa only [Polynomial.C_1] using hlt)

/-- **Query minimality (`q = 1`) for `obsROSelfLogProbeProto` under `crossSessionLog`:** every
`1`-query environment gets exact advantage `0` between `obsROSelfLogProbeProto` and
`obsROFalseProto` at every static corruption set `C`. -/
theorem obsRO_crossSession_selfLog_within_one_eq_zero {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Bool (RoutedNetQ 1 X Unit) (RoutedNetR Bool Unit)
      (Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (obsResource 1 Sid (fun _ => Val) crossSessionLog)
      (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D ht_func ht_party))
      (bindTarget (inside D) (obsROFalseProto X Val D))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_handle_fst
    (obsResource 1 Sid (fun _ => Val) crossSessionLog) _ _ C κ () () ObsState.empty rfl rfl rfl
    (fun i x => ?_) (fun u => ?_) Z z hZ
  · obtain rfl : i = 0 := Fin.eq_zero i
    uc_norm [bindTarget, obsROSelfLogProbeProto, obsROFalseProto, inside, StateT.run,
      obsQuery_miss crossSessionLog (.component ⟨t, some 0⟩) t x ObsState.empty rfl,
      crossSessionLog_component_same, ↓reduceIte, obsObserve_component_none,
      ObsState.empty_obsLog, PMF.bind_const]
    simp
  · cases u
    uc_norm [bindTarget, obsROSelfLogProbeProto, obsROFalseProto, StateT.run]

/-- **Exact `2`-query observability separation (`= 1`):** whenever `shouldLog .environment t = true`
(covering `crossSessionLog` and `nonFuncLog`),
`bindEnv (Prod.mk .environment) (obsROLogProbeEnv X Val t x₀)` achieves exact advantage `1`
separating `obsROSelfLogProbeProto` from `obsROFalseProto` against arbitrary `A` and `S`. -/
theorem gAdvantage_obsROSelfLog_false_eq_one {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (shouldLog : Caller (Position Sid 1) → Sid → Bool)
    (t : Sid) (x₀ : X) (hlog : shouldLog .environment t = true) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A S : GlobalExecAdversary 1 X Bool Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (obsResource 1 Sid (fun _ => Val) shouldLog)
        (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D ht_func ht_party))
        (bindTarget (inside D) (obsROFalseProto X Val D))
        A S ∅ (bindEnv (Prod.mk .environment) (obsROLogProbeEnv X Val t x₀)) κ z = 1 := by
  let p : ProbOracleComp
      (partySpec 1 X Bool ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))) Bool := do
    let _ ← ProbOracleComp.query
      (spec := partySpec 1 X Bool ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (.inr (.environment, .hash t x₀))
    let r ← ProbOracleComp.query
      (spec := partySpec 1 X Bool ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (.inl ((0 : Fin 1), x₀))
    return (r : Option Bool).getD false
  refine gAdvantage_noAdv_eq_one _ _ _ A S _ κ z p
    (by uc_norm [bindEnv, obsROLogProbeEnv, rename, onRight, p, embedNoAdv]) ?_ ?_
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget,
      obsROSelfLogProbeProto, inside, StateT.run, StateT.lift, Finset.notMem_empty, ↓reduceIte,
      Equiv.prodAssoc_apply, obsQuery_miss shouldLog .environment t x₀ ObsState.empty rfl,
      ObsState.empty_obsLog, hlog]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
    rw [obsQuery_hit shouldLog (.component ⟨t, some 0⟩) t x₀ _ v (by simp)]
    uc_norm
    cases hsh : shouldLog (.component ⟨t, some 0⟩) t <;> simp
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget, obsROFalseProto,
      inside, StateT.run, StateT.lift, Finset.notMem_empty, ↓reduceIte, Equiv.prodAssoc_apply,
      PMF.bind_const]

/-- Refutes `AuthEmulatesWithin` between `obsROSelfLogProbeProto` and `obsROFalseProto` whenever
`shouldLog .environment t = true` and `ε 1 (Polynomial.C 2) κ < 1`. -/
theorem not_authEmulatesWithin_obsROSelfLog_false {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val]
    (shouldLog : Caller (Position Sid 1) → Sid → Bool)
    (t : Sid) (hlog : shouldLog .environment t = true) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1) :
    ¬ AuthEmulatesWithin (obsResource 1 Sid (fun _ => Val) shouldLog) Position.party
        (obsROSelfLogProbeProto X Val t D ht_func ht_party)
        (obsROFalseProto X Val D) g ε :=
  not_authEmulatesWithin_of_env shouldLog D (obsROLogProbeEnv X Val t (Classical.arbitrary X))
    (qZ := 2)
    (fun _ _ => by
      rw [Polynomial.eval_C]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide))
    (fun S => gAdvantage_obsROSelfLog_false_eq_one shouldLog t (Classical.arbitrary X) hlog
      D ht_func ht_party _ S κ [])
    hlt

/-- **Exact `1`-query separation (`= 1`) under `nonFuncLog`:** contrasting with `crossSessionLog`'s
`0` advantage at `q = 1`, under `nonFuncLog` a single party query separates `obsROSelfLogProbeProto`
from `obsROFalseProto` with exact advantage `1` against arbitrary `A` and `S`. -/
theorem gAdvantage_obsROSelfLog_nonFunc_oneQuery_eq_one {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Fintype Val] [Nonempty Val]
    (t : Sid) (x₀ : X) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A S : GlobalExecAdversary 1 X Bool Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (obsResource 1 Sid (fun _ => Val) nonFuncLog)
        (bindTarget (inside D) (obsROSelfLogProbeProto X Val t D ht_func ht_party))
        (bindTarget (inside D) (obsROFalseProto X Val D))
        A S ∅ (bindEnv (Prod.mk .environment) (obsROSinglePartyProbeEnv X Val x₀)) κ z = 1 := by
  let p : ProbOracleComp
      (partySpec 1 X Bool ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val))) Bool := do
    let r ← ProbOracleComp.query
      (spec := partySpec 1 X Bool ⊕ₒ Stamped (Position Sid 1) (ObsReply Sid (fun _ : X => Val)))
      (.inl ((0 : Fin 1), x₀))
    return (r : Option Bool).getD false
  refine gAdvantage_noAdv_eq_one _ _ _ A S _ κ z p
    (by uc_norm [bindEnv, obsROSinglePartyProbeEnv, rename, onRight, p, embedNoAdv]) ?_ ?_
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget,
      obsROSelfLogProbeProto, inside, StateT.run, Finset.notMem_empty, ↓reduceIte,
      Equiv.prodAssoc_apply,
      obsQuery_miss nonFuncLog (.component ⟨t, some 0⟩) t x₀ ObsState.empty rfl,
      nonFuncLog_component_some, obsObserve_component_none]
    simp [PMF.bind_const]
  · rw [Machine.eval_run_eq_bind_closeEval]
    uc_norm [p, embedNoAdv, Machine.comp, shareRight, routeCorrupt, bindTarget, obsROFalseProto,
      inside, StateT.run, Finset.notMem_empty, ↓reduceIte, Equiv.prodAssoc_apply, PMF.bind_const]

/-- Refutes `AuthEmulatesWithin` between `obsROSelfLogProbeProto` and `obsROFalseProto` under
`nonFuncLog` already at `1` environment query (`ε 1 1 κ < 1`). -/
theorem not_authEmulatesWithin_obsROSelfLog_nonFunc_false {X Val : Type}
    [DecidableEq Sid] [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_func : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 1 κ < 1) :
    ¬ AuthEmulatesWithin (obsResource 1 Sid (fun _ => Val) nonFuncLog) Position.party
        (obsROSelfLogProbeProto X Val t D ht_func ht_party)
        (obsROFalseProto X Val D) g ε :=
  not_authEmulatesWithin_of_env nonFuncLog D
    (obsROSinglePartyProbeEnv X Val (Classical.arbitrary X)) (qZ := 1)
    (fun _ _ => by
      rw [Polynomial.eval_C]
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide))
    (fun S => gAdvantage_obsROSelfLog_nonFunc_oneQuery_eq_one t (Classical.arbitrary X)
      D ht_func ht_party _ S κ [])
    (by simpa only [Polynomial.C_1] using hlt)

/-- Closed plain-UC self-log protocol wrapping `obsResource 1 Unit (fun _ => Val) shouldLog`. -/
@[expose] noncomputable def localObsROLogProto (X Val : Type) [DecidableEq X] [Fintype Val]
    [Nonempty Val]
    (shouldLog : Caller (Position Unit 1) → Unit → Bool) :
    Protocol 1 X Bool Unit Unit :=
  HybridFunctionality.close
    { State := Unit
      init := fun _ _ => pure ()
      onInput := fun _ x => StateT.lift (do
        let _ ← ProbOracleComp.query
          (spec := Stamped (Position Unit 1) (ObsReply Unit (fun _ : X => Val)))
          (.component ⟨(), some 0⟩, .hash () x)
        let log? ← ProbOracleComp.query
          (spec := Stamped (Position Unit 1) (ObsReply Unit (fun _ : X => Val)))
          (.component ⟨(), none⟩, .observe)
        return some !(log?.getD []).isEmpty)
      onBackdoor := fun _ s => pure ((), s) }
    (fun κ _ => obsResource 1 Unit (fun _ : X => Val) shouldLog κ)

/-- Minimal `1`-query plain-UC distinguisher for `localObsROLogProto`. -/
@[expose] def localObsROProbeEnv (X : Type) {AdvQ AdvR : Type} (x₀ : X) :
    Environment 1 X Bool AdvQ AdvR := fun _ _ => do
  let r ← ProbOracleComp.query (spec := execSpec 1 X Bool AdvQ AdvR) (.inl ((0 : Fin 1), x₀))
  return r.getD false

/-- `localObsROProbeEnv` makes at most `1` total call on every execution. -/
theorem localObsROProbeEnv_isQueryBounded (X : Type) {AdvQ AdvR : Type}
    (x₀ : X) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (localObsROProbeEnv X (AdvQ := AdvQ) (AdvR := AdvR) x₀ κ z) 1 :=
  ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by decide)

/-- **Exact `1`-query plain-UC logging-policy separation (`= 1`):** `localObsROProbeEnv x₀`
distinguishes `localObsROLogProto crossSessionLog` from `localObsROLogProto nonFuncLog` with exact
advantage `1` at `C = ∅` against every `A` and `S`. -/
theorem localObsROLogProto_advantage_eq_one (X Val : Type) [DecidableEq X] [Fintype Val]
    [Nonempty Val] {AdvQ AdvR : Type} (x₀ : X)
    (A S : ExecAdversary 1 X Bool Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (localObsROLogProto X Val crossSessionLog) (localObsROLogProto X Val nonFuncLog)
      A S ∅ (localObsROProbeEnv X x₀) κ z = 1 := by
  have heval (sh : Caller (Position Unit 1) → Unit → Bool)
      (A' : ExecAdversary 1 X Bool Unit Unit AdvQ AdvR) :
      (exec (localObsROLogProto X Val sh) A' ∅ (localObsROProbeEnv X x₀) κ z).eval =
        PMF.pure (sh (.component ⟨(), some 0⟩) ()) := by
    rw [exec, Machine.eval_run_eq_bind_closeEval]
    have hinit : (execMachine (localObsROLogProto X Val sh) A' κ ∅).init.eval =
        (liftAdversary (A' κ ∅)).init.eval.bind fun sA =>
          PMF.pure ((sA, (PUnit.unit, ObsState.empty)) :
            (execMachine (localObsROLogProto X Val sh) A' κ ∅).State) := by
      uc_norm [execMachine, Machine.comp, corruptRouter, localObsROLogProto,
        HybridFunctionality.close, HybridFunctionality.toMachine]
    uc_norm [hinit]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun sA _ => ?_).trans (PMF.bind_const _ _)
    uc_norm [localObsROProbeEnv, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, localObsROLogProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      protocolSpec, Finset.notMem_empty, ↓reduceIte, Equiv.prodAssoc_apply]
    uc_norm [StateT.run, Equiv.prodAssoc_apply,
      obsQuery_miss sh (.component ⟨(), some 0⟩) () x₀ ObsState.empty rfl,
      obsObserve_component_none]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
    cases hsh : sh (.component ⟨(), some 0⟩) () <;> rfl
  rw [advantage, heval crossSessionLog A, heval nonFuncLog S, crossSessionLog_component_same,
    nonFuncLog_component_some]
  simp [Game.advantage, Game.succProbability]

/-- Refutes any `ConcreteWitness` between `localObsROLogProto crossSessionLog` and
`localObsROLogProto nonFuncLog` with error strictly below `1`. -/
theorem not_concreteWitness_localObsRO_crossSession_nonFunc (X Val : Type)
    [DecidableEq X] [Fintype Val] [Nonempty Val] {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    {p : ConcreteProfile 1 X Bool Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Bool Unit Unit AdvQ AdvR Res₂}
    (x₀ : X) (A S : ExecAdversary 1 X Bool Unit Unit AdvQ AdvR)
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0} (κ : ℕ) (r : Res₁)
    (ht : p.tester κ r A ∅ (localObsROProbeEnv X x₀) (fun _ => pure []))
    (hlt : ε κ r < 1) :
    ¬ ConcreteWitness p t (localObsROLogProto X Val crossSessionLog)
        (localObsROLogProto X Val nonFuncLog) A S Φ ε := by
  refine ConcreteWitness.not_of_lt κ r ∅ (localObsROProbeEnv X x₀) (fun _ => pure []) ht ?_
  have hadv := localObsROLogProto_advantage_eq_one X Val x₀ A S κ []
  dsimp only [advantage] at hadv
  simpa only [sampled, ProbComp.eval_pure, PMF.pure_bind, hadv] using hlt

end AuthAndConcreteSeparations

end Separations

end Cslib.Crypto.Protocols.UC.ObservableRO
