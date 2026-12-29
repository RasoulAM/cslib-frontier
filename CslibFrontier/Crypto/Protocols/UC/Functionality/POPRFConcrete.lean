/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.POPRF
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Call Budgets, and Guessing Bounds for `fpoprf`

Original library characterizations (no cited theorem) over `Game.SuccWithin`,
`Game.IndistinguishableWithin`, and `OracleComp.IsQueryBounded` (external queries plus private
coins) for `fpoprf` (`CslibFrontier/Crypto/Protocols/UC/Functionality/POPRF.lean`) in the
statistical, unbounded-local-computation, static-corruption, pull-port UC model (`#6043`,
`#11047`). At `outBits κ = 0`, `((2 : ℝ≥0) ^ 0)⁻¹ = 1` is exact because `dyadicSample` outputs zero
deterministically; for `1 ≤ outBits κ` it is strictly below `1`. No UC realization of `fpoprf` by
3HashSDHI is proved here (tracked in `#17987`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.poprfTicketViolationGame`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfHonestTableViolationGame`: per-metadata ticket and
  honest-server table-isolation violation games.
* `Cslib.Crypto.Protocols.UC.POPRF.mapPOPRFClientEvalInput`,
  `Cslib.Crypto.Protocols.UC.POPRF.mapPOPRFClientEvalEnv`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFAvoidsPoll`: metadata-preserving rewrite of client `1`'s
  honest party-port inputs and poll-avoidance predicate.
* `Cslib.Crypto.Protocols.UC.POPRF.poprfFreshGuessGame`,
  `Cslib.Crypto.Protocols.UC.POPRF.poprfInfoGuessGame`,
  `Cslib.Crypto.Protocols.UC.POPRF.POPRFServerAvoidsEval`: fresh-entry and unguarded target-metadata
  guessing games and honest server-port evaluation-avoidance predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_not_isBounded_zero`,
  `Cslib.Crypto.Protocols.UC.POPRF.exec_fpoprf_isQueryBounded`: unit activation floor and
  setup-separated closed-execution call bound.
* `Cslib.Crypto.Protocols.UC.POPRF.execMachine_fpoprf_perInfo_ticket_conservation`,
  `Cslib.Crypto.Protocols.UC.POPRF.execMachine_fpoprf_honestTable_invariant`,
  `Cslib.Crypto.Protocols.UC.POPRF.execMachine_fpoprf_key_commitment_invariant`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_ticketConservation_succWithin`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_honestTable_succWithin`: lifted invariants and
  zero-error concrete bounds.
* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_fpoprf_mapPOPRFClientEvalEnv_eq`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_clientPrivacy_indistinguishableWithin`: exact invariance
  and zero-error client-input privacy (even when `0 ∈ C`; `POPRFAvoidsPoll` only when `1 ∉ C`).
* `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_freshGuess_succWithin`,
  `Cslib.Crypto.Protocols.UC.POPRF.fpoprf_unpolledInfoGuess_succWithin`: fresh-entry and
  post-delivery unpolled target-metadata guessing bounds.

## Tightness and boundary separations

Call-bounded witnesses (composable with `Game.SuccWithin.not_of_lt` and
`Game.IndistinguishableWithin.not_of_lt`): `poprfZeroGuessEnv`
(`succProbability_poprfZeroGuessEnv_fpoprf`, exact `((2 : ℝ≥0) ^ outBits κ)⁻¹`, 0 calls),
`poprfInfoProbeEnv` (`advantage_poprfInfoProbeEnv_fpoprf`, exact advantage `1` on distinct public
metadata without polling, 2 calls), and `poprfOfflineProbeEnv`
(`succProbability_poprfOfflineProbeEnv_fpoprf`, exact `1` when `0 ∈ C`, 1 call).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF background.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework.
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*][DavidsonFazHernandezSullivanWood2023], RFC 9497, Sections 3.1
  and 3.3.3: POPRF mode background.
* [N. Tyagi, S. Celi, T. Ristenpart, N. Sullivan, S. Tessaro, C. A. Wood, *A Fast and Simple
  Partially Oblivious PRF, with Applications*][TyagiCeliRistenpartSullivanTessaroWood2022]:
  POPRF background (no theorem of the paper is claimed here).
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

private abbrev DummyQ := RoutedNetQ 2 POPRFInput POPRFBackQ
private abbrev DummyR (Param : Type) := RoutedNetR (POPRFOutput Param) (POPRFBackR Param)
private abbrev DummySpec (Param : Type) :=
  execSpec 2 POPRFInput (POPRFOutput Param) DummyQ (DummyR Param)
private abbrev ROSpec := RandomOracle.ROSpec POPRFTableKey ℕ

/-! ### 1. Tight call budgets -/

/-- `fpoprf` is never `0`-call bounded, matching the unit floor in `fpoprf_isBounded`. -/
theorem fpoprf_not_isBounded_zero {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) : ¬ ((fpoprf gen outBits).toProtocol κ C).IsBounded 0 := by
  intro hB
  obtain ⟨p, _⟩ := (gen κ).eval.support_nonempty
  let s : POPRFState Param := {
    secParam := κ, param := p,
    serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) }
  have h : OracleComp.IsQueryBounded
      (ProbOracleComp.sample (fpoprfOnInput outBits 0 (.serverEval [] []) s)) 0 :=
    hB.2 (.inl (0, .serverEval [] [])) s
  simp only [fpoprfOnInput, ↓reduceIte, evalTable, evalRandomOracleOn, evalRandomOracle,
    StateT.run, s, memoize_nil, dyadicSample, bind_assoc, pure_bind,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_unifFin] at h
  exact Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h).1

/-- Setup-separated total-call bound for `fpoprf`: pays `Bgen` and `bAInit` once at setup and `1`
per `fpoprf` activation, giving `Bgen + bAInit + qZ * max 1 bA` total calls. -/
theorem exec_fpoprf_isQueryBounded {Param AdvQ AdvR : Type}
    {gen : ℕ → ProbComp Param} {outBits : ℕ → ℕ}
    {A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR}
    {C : Finset (Fin 2)} {Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR}
    {κ Bgen bAInit bA qZ : ℕ} {z : List Bool}
    (hgen : OracleComp.IsQueryBounded (gen κ) Bgen)
    (hAInit : OracleComp.IsQueryBounded (A κ C).init bAInit)
    (hA : ∀ a s, OracleComp.IsQueryBounded (((A κ C).handle a).run s) bA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (exec (fpoprf gen outBits).toProtocol A C Z κ z)
      (Bgen + bAInit + qZ * max 1 bA) := by
  refine Machine.isQueryBounded_closeProgram ((Machine.isQueryBounded_sample
    (hgen.bind_pure.bind fun _ => hAInit.bind_pure)).bind fun st₀ => ?_)
  have hF1 : ((fpoprf (fun _ => pure st₀.2.param) outBits).toProtocol κ C).IsBounded 1 :=
    (fpoprf_isBounded (gen := fun _ => pure st₀.2.param) (outBits := outBits) κ C
      (.pure st₀.2.param 0)).mono (by simp)
  let M := execMachine (fpoprf gen outBits).toProtocol A κ C
  have hMStep (q) (st : M.State) : OracleComp.IsQueryBounded ((M.handle q).run st) (max 1 bA) := by
    rcases q with ⟨i, x⟩ | a
    · by_cases hi : i ∈ C
      · exact execMachine_handle_inl_of_mem _ A κ C hi x ▸ .pure _ _
      · rw [execMachine_handle_inl_of_notMem _ A κ C hi]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((hF1.2 (.inl (i, x)) st.2).mono (le_max_left ..))
    · rw [execMachine_handle_inr]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((isQueryBounded_runFrom_max (isBounded_routeCorrupt C hF1).2
          (Machine.isQueryBounded_liftRightProgram _ (hA a st.1)) st.2).mono (by simp))
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    ((isQueryBounded_runFrom_max hMStep hZ st₀).mono (by simp))

/-! ### 2. Lifted state invariants and `0`-error concrete games -/

section ExecHelpers

variable {Param AdvQ AdvR α : Type} {gen : ℕ → ProbComp Param} {outBits : ℕ → ℕ}
  {A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR}
  {κ : ℕ} {C : Finset (Fin 2)}

private theorem mem_support_execMachine_fpoprf_init
    {st₀ : (execMachine (fpoprf gen outBits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (fpoprf gen outBits).toProtocol A κ C).init.eval.support) :
    ∃ p : Param, st₀.2 = {
      secParam := κ, param := p, committedKey := none,
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C) } := by
  have hinit : (st₀.2 : POPRFState Param) ∈ ((fpoprf gen outBits).init κ C).eval.support :=
    (mem_support_execMachine_init hst₀).2
  supp_cases hinit [fpoprf] with ⟨p, _, hp⟩
  exact ⟨p, hp⟩

private theorem closeEval_execMachine_fpoprf_runFrom
    (prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α)
    (sA₀ : (liftAdversary (A κ C)).State)
    (sF₀ : (corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).State) :
    Machine.closeEval
        ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog (sA₀, sF₀)) =
      (Machine.closeEval ((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).runFrom
        ((liftAdversary (A κ C)).runFrom prog sA₀) sF₀)).map (Equiv.prodAssoc _ _ _) :=
  (congrArg Machine.closeEval (Machine.runFrom_comp (liftAdversary (A κ C))
    (corruptRouter C ((fpoprf gen outBits).toProtocol κ C)) prog sA₀ sF₀)).trans
    (Machine.closeEval_map (Equiv.prodAssoc _ _ _) _)

private theorem mem_support_corruptRouter_of_execMachine
    {prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α}
    {st₀ st₁ : (execMachine (fpoprf gen outBits).toProtocol A κ C).State} {a : α}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    ((a, st₁.1), st₁.2) ∈ (Machine.closeEval
      ((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).runFrom
        ((liftAdversary (A κ C)).runFrom prog st₀.1) st₀.2)).support := by
  rcases st₀ with ⟨sA₀, sF₀⟩
  rcases st₁ with ⟨sA₁, sF₁⟩
  rw [closeEval_execMachine_fpoprf_runFrom] at hx
  rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨⟨_, _⟩, _⟩, hr, hmk⟩
  cases hmk
  exact hr

private theorem corruptRouter_fpoprf_const_fields (prog : ProbOracleComp (DummySpec Param) α)
    {s₀ s₁ : POPRFState Param} {a : α}
    (hx : (a, s₁) ∈ (Machine.closeEval
      ((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s₁.secParam = s₀.secParam ∧ s₁.clientCorrupt = s₀.clientCorrupt := by
  let P (s : POPRFState Param) := s.secParam = s₀.secParam ∧ s.clientCorrupt = s₀.clientCorrupt
  have htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.keyTag = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s' :=
    fun _ _ _ _ hs _ hm => (evalTable_mem_support outBits _ _ hm).elim fun _ hEq => hEq ▸ hs
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fpoprf gen outBits).toProtocol κ C)
    (fun u v => P u → P v) (fun _ h => h) (fun h1 h2 h => h2 (h1 h))
    (fun q u r hr hu => ?_) prog s₀ hx ⟨rfl, rfl⟩
  rcases q with ⟨i, x⟩ | bq
  · exact fpoprfOnInput_inv outBits P (fun _ _ h => h) (fun _ _ h _ => h) (fun _ _ _ h => h) htab
      i x u hu (Machine.closeEval_sample (fpoprfOnInput outBits i x u) ▸ hr)
  · exact fpoprfOnBackdoor_inv outBits P (fun _ _ h _ => h) (fun _ _ h _ => h) (fun _ _ _ h => h)
      htab bq u hu (Machine.closeEval_sample (fpoprfOnBackdoor outBits bq u) ▸ hr)

private noncomputable def routerOracle (outBits : ℕ → ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ DummyQ) → StateT (POPRFState Param) PMF (DummySpec Param q)
  | .inl (i, x), s => if i ∈ C then PMF.pure (none, s) else (fpoprfOnInput outBits i x s).eval
  | .inr (.inl (i, x)), s => if i ∈ C then
      (fpoprfOnInput outBits i x s).eval.map (Prod.map Sum.inl id) else PMF.pure (.inl none, s)
  | .inr (.inr bq), s => (fpoprfOnBackdoor outBits bq s).eval.map (Prod.map Sum.inr id)

private theorem closeEval_router_fpoprf_runFrom (prog : ProbOracleComp (DummySpec Param) α)
    (s₀ : (corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).State) :
    Machine.closeEval ((corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).runFrom prog s₀) =
      ProbOracleComp.runWith (routerOracle outBits C) prog s₀ := by
  let P := (fpoprf gen outBits).toProtocol κ C
  have ho : (fun q (s : POPRFState Param) => Machine.closeEval
      (((corruptRouter C P).handle q).run s)) =
      routerOracle outBits C := funext fun q => funext fun s => by
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
    · refine (closeEval_corruptRouter_inl C P i x s).trans ?_
      by_cases hi : i ∈ C
      · exact (ite_eq_left hi).trans (ite_eq_left hi).symm
      · exact (ite_eq_right hi).trans ((Machine.closeEval_sample _).trans (ite_eq_right hi).symm)
    · by_cases hi : i ∈ C
      · exact (closeEval_corruptRouter_inr_inl_mem C P hi x s).trans
          ((congrArg (PMF.map _) (Machine.closeEval_sample _)).trans (ite_eq_left hi).symm)
      · exact (closeEval_corruptRouter_inr_inl_notMem C P hi x s).trans (ite_eq_right hi).symm
    · exact (closeEval_corruptRouter_inr_inr C P bq s).trans
        (congrArg (PMF.map _) (Machine.closeEval_sample _))
  exact (Machine.closeEval_runFrom _ prog s₀).trans
    (congrArg (fun o => ProbOracleComp.runWith o prog (s₀ : POPRFState Param)) ho)

private theorem closeEval_execMachine_fpoprf_router
    (prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α)
    (sA₀ : (liftAdversary (n := 2) (In := POPRFInput) (Out := POPRFOutput Param) (A κ C)).State)
    (sF₀ : (corruptRouter C ((fpoprf gen outBits).toProtocol κ C)).State) :
    Machine.closeEval
        ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog (sA₀, sF₀)) =
      (ProbOracleComp.runWith (routerOracle outBits C)
        ((liftAdversary (A κ C)).runFrom prog sA₀) sF₀).map
        (Equiv.prodAssoc α (A κ C).State (POPRFState Param)) :=
  (closeEval_execMachine_fpoprf_runFrom prog sA₀ sF₀).trans
    (congrArg (PMF.map (Equiv.prodAssoc _ _ _)) (closeEval_router_fpoprf_runFrom _ sF₀))

end ExecHelpers

section ExecInvariants

variable {Param AdvQ AdvR α : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
  (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)
  (κ : ℕ) (C : Finset (Fin 2))
  (prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α)
  {st₀ st₁ : (execMachine (fpoprf gen outBits).toProtocol A κ C).State} {a : α}

/-- `fpoprf_perInfo_ticket_conservation` lifted along `execMachine`. -/
theorem execMachine_fpoprf_perInfo_ticket_conservation (hs₀ : st₀.2.PerInfoTicketInv)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.PerInfoTicketInv :=
  fpoprf_perInfo_ticket_conservation gen outBits κ C _ st₀.2 hs₀ (a, st₁.1) st₁.2
    (mem_support_corruptRouter_of_execMachine hx)

/-- `fpoprf_honestTable_invariant` lifted along `execMachine`. -/
theorem execMachine_fpoprf_honestTable_invariant (hs₀ : st₀.2.HonestTableInv)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.serverCorrupt = st₀.2.serverCorrupt ∧ st₁.2.HonestTableInv :=
  fpoprf_honestTable_invariant gen outBits κ C _ st₀.2 hs₀ (a, st₁.1) st₁.2
    (mem_support_corruptRouter_of_execMachine hx)

/-- `fpoprf_key_commitment_invariant` lifted along `execMachine`. -/
theorem execMachine_fpoprf_key_commitment_invariant {pk : List Bool}
    (hpk : st₀.2.committedKey = some pk)
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.committedKey = some pk :=
  fpoprf_key_commitment_invariant gen outBits κ C _ st₀.2 hpk (a, st₁.1) st₁.2
    (mem_support_corruptRouter_of_execMachine hx)

end ExecInvariants

section ViolationGames

variable {Param AdvQ AdvR : Type}
  (F : IdealFunctionality 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param))
  (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)
  (C : Finset (Fin 2)) (z : List Bool)

/-- Ticket-violation game: wins iff some `info` ends with `allowedCount < usedCount`. -/
@[expose] noncomputable def poprfTicketViolationGame
    (usedCount allowedCount : F.State → List Bool → ℕ)
    (Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return open Classical in decide (∃ info, allowedCount st₁.2 info < usedCount st₁.2 info)).eval

/-- Table-isolation game: wins iff the final table contains an entry with `keyTag = some _`. -/
@[expose] noncomputable def poprfHonestTableViolationGame
    (table : F.State → List (POPRFTableKey × ℕ))
    (Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return (table st₁.2).any fun e => e.1.keyTag.isSome).eval

end ViolationGames

section ViolationBounds

variable {Param AdvQ AdvR : Type} {Resource : Type*}
  (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
  (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)

/-- Unconditional `0`-error per-metadata ticket conservation for `fpoprf` under any `C`. -/
theorem fpoprf_ticketConservation_succWithin (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR → Prop) :
    Game.SuccWithin (poprfTicketViolationGame (fpoprf gen outBits) A C z
      POPRFState.usedCount POPRFState.allowedCount) Within (fun _ _ => 0) := by
  intro κ _ Z _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [poprfTicketViolationGame, Machine.closeProgram_bind, Machine.closeProgram_sample,
    Machine.closeProgram_pure] with ⟨st₀, hst₀, ⟨_, st₁⟩, hrun, rfl⟩
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  have hinv := execMachine_fpoprf_perInfo_ticket_conservation gen outBits A κ C (Z κ z)
    (fun info => by simp [POPRFState.usedCount, POPRFState.allowedCount, hp]) hrun
  classical exact decide_eq_false fun ⟨info, hlt⟩ => Nat.not_lt.mpr (hinv info) hlt

/-- Unconditional `0`-error honest-server table isolation for `fpoprf` whenever `0 ∉ C`. -/
theorem fpoprf_honestTable_succWithin {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR → Prop) :
    Game.SuccWithin (poprfHonestTableViolationGame (fpoprf gen outBits) A C z POPRFState.table)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [poprfHonestTableViolationGame, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_pure] with ⟨st₀, hst₀, ⟨_, st₁⟩, hrun, rfl⟩
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  have ⟨hsc, hinv⟩ := execMachine_fpoprf_honestTable_invariant gen outBits A κ C (Z κ z)
    (fun _ _ _ hm => by simp [hp] at hm) hrun
  exact List.any_eq_false.mpr fun ⟨k, y⟩ hm => by simp [hinv (by simp [hsc, hp, h0]) k y hm]

end ViolationBounds

/-! ### 3. Unconditional `0`-error client-input privacy -/

/-- Rewrites `.eval info x` to `.eval info (f info x)`, preserving public metadata `info`. -/
@[expose] def mapPOPRFClientEvalInput (f : List Bool → List Bool → List Bool) :
    POPRFInput → POPRFInput
  | .eval info x => .eval info (f info x)
  | inp => inp

/-- Applies `mapPOPRFClientEvalInput f` to every honest party-port query for client `1` in `Z`
(leaving adversary-port queries untouched, so `1 ∈ C` queries are simply dropped by routing). -/
@[expose] def mapPOPRFClientEvalEnv {Param AdvQ AdvR : Type}
    (f : List Bool → List Bool → List Bool)
    (Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) :
    Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR := fun κ z =>
  OracleComp.interpret (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
    fun
      | .inl (1, inp) => ProbOracleComp.query (Sum.inl (1, mapPOPRFClientEvalInput f inp))
      | q => ProbOracleComp.query q) (Z κ z)

/-- Predicate asserting `prog` never queries client `1`'s honest `.poll` party port. -/
@[expose] def POPRFAvoidsPoll {Param AdvQ AdvR α : Type}
    (prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (Sum.elim (fun | (i, .poll) => i ≠ 1 | _ => True) (fun _ => True)) prog

section ROBridge

variable {Param : Type}

private def toRO (s : POPRFState Param) : POPRFState Param × Oracle.Table POPRFTableKey ℕ :=
  ({ s with ready := none, table := [] }, Oracle.Table.ofList s.table)

private def poprfROIn (keep : Bool) (i : Fin 2) (x : POPRFInput) (s : POPRFState Param) :
    ProbOracleComp ROSpec (Option (POPRFOutput Param) × POPRFState Param) := match x with
  | .params => pure (some (.params s.param), s)
  | .publicKey => pure (s.committedKey.map .publicKey, s)
  | .allow info =>
    pure (none, if i = 0 then { s with allowedLog := info :: s.allowedLog } else s)
  | .serverEval info inp => if i = 0 then (fun y => (some (.value y), s)) <$>
      ProbOracleComp.query (RandomOracle.ROQuery.get ⟨none, info, inp⟩) else pure (none, s)
  | .eval info inp => if i = 0 then pure (none, s) else match s.pending with
      | none => pure (none, { s with pending := some ⟨info, if keep then inp else []⟩ })
      | some _ => pure (none, s)
  | .poll => pure (none, s)

private def poprfROBack (q : POPRFBackQ) (s : POPRFState Param) :
    ProbOracleComp ROSpec (POPRFBackR Param × POPRFState Param) :=
  let smp (k : POPRFTableKey) (s' : POPRFState Param) :=
    (fun _ => (POPRFBackR.status s'.toStatus, s')) <$>
      ProbOracleComp.query (spec := ROSpec) (RandomOracle.ROQuery.sample k)
  let get (pk : Option (List Bool)) (info inp : List Bool) := match pk with
    | none => pure (POPRFBackR.evalResult none, s)
    | some k => (fun y => (POPRFBackR.evalResult (some y), s)) <$>
        ProbOracleComp.query (spec := ROSpec) (RandomOracle.ROQuery.get ⟨some k, info, inp⟩)
  match q with
  | .status => pure (.status s.toStatus, s)
  | .registerKey pk =>
    let s' := if s.committedKey.isNone then { s with committedKey := some pk } else s
    pure (.status s'.toStatus, s')
  | .deliver => match s.pending with
    | none => pure (.status s.toStatus, s)
    | some pd =>
      if s.serverCorrupt then match s.committedKey with
        | none => pure (.status s.toStatus, s)
        | some pk => smp ⟨some pk, pd.info, pd.input⟩ { s with pending := none }
      else if s.usedCount pd.info < s.allowedCount pd.info then
        smp ⟨none, pd.info, pd.input⟩ { s with pending := none, usedLog := pd.info :: s.usedLog }
      else pure (.status s.toStatus, s)
  | .offlineEval info inp => get (if s.serverCorrupt then s.committedKey else none) info inp
  | .offlineEvalForKey pk info inp => get (if s.serverCorrupt then some pk else none) info inp

private def poprfROPkg (C : Finset (Fin 2)) (keep : Bool) :
    OraclePkg ROSpec (DummySpec Param) (POPRFState Param) where
  handle
    | .inl (i, x), s => if i ∈ C then pure (none, s) else poprfROIn keep i x s
    | .inr (.inl (i, x)), s =>
      if i ∈ C then (fun p => (.inl p.1, p.2)) <$> poprfROIn keep i x s else pure (.inl none, s)
    | .inr (.inr bq), s => (fun p => (.inr p.1, p.2)) <$> poprfROBack bq s

private theorem run_poprfROPkg (C : Finset (Fin 2)) (keep : Bool) (q) (s : POPRFState Param) :
    ((poprfROPkg C keep).handle q).run s = (poprfROPkg C keep).handle q s := rfl

private noncomputable abbrev attachEval (C : Finset (Fin 2)) (keep : Bool)
    (o : (q : RandomOracle.ROQuery POPRFTableKey) →
      StateT (Oracle.Table POPRFTableKey ℕ) ProbComp (ROSpec q))
    (q : (Fin 2 × POPRFInput) ⊕ DummyQ) (st : POPRFState Param × Oracle.Table POPRFTableKey ℕ) :=
  ProbComp.eval (((poprfROPkg C keep).attach o q).run st)

open ProbOracleComp RandomOracle
open POPRFState (toStatus usedCount allowedCount)
open POPRFOutput (value)
open POPRFBackR (evalResult)

variable (outBits : ℕ → ℕ)

private theorem evalTable_map_ro {α : Type} (k : POPRFTableKey) (s : POPRFState Param)
    (f : ℕ → POPRFState Param → α) (g : ℕ → POPRFState Param → POPRFState Param)
    (h : ∀ y c, (f y { s with table := c }, toRO (g y { s with table := c })) =
      (f y s, ((toRO s).1, .ofList c))) :
    Prod.map id toRO <$> (evalTable outBits k s >>= fun (y, s') => pure (f y s', g y s')) =
      (fun (y, t') => (f y s, ((toRO s).1, t'))) <$> StateT.run (α := ℕ)
        (roLazy (fun _ => dyadicSample outBits s.secParam) (.get k)) (toRO s).2 := by
  rw [show (toRO s).2 = .ofList s.table from rfl, ← map_memoize_eq_roLazy_get]
  simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, bind_assoc, pure_bind,
    map_bind, map_pure, Functor.map_map, Prod.map, id_eq, h]
  exact bind_pure_comp _ _

private theorem evalTable_map_get {α : Type} (k) (s : POPRFState Param) (r : ℕ → α) :
    Prod.map id toRO <$> (evalTable outBits k s >>= fun (y, s') => pure (r y, s')) =
      (Equiv.prodAssoc _ _ _) <$> (runState ((fun y => (r y, (toRO s).1)) <$>
        query (spec := ROSpec) (.get k))
        (roEager fun _ => dyadicSample outBits s.secParam)).run (toRO s).2 := by
  simpa [toRO, Functor.map_map] using evalTable_map_ro outBits k s (fun y _ => r y)
    (fun _ s' => s') (fun _ _ => rfl)

private theorem fpoprfOnInput_eager (i : Fin 2) (x : POPRFInput) (s : POPRFState Param)
    (hi : i = 1 → x ≠ .poll ∧ s.clientCorrupt = false) :
    Prod.map id toRO <$> fpoprfOnInput outBits i x s = (Equiv.prodAssoc _ _ _) <$>
      ((poprfROIn true i x (toRO s).1).runState
        (roEager fun _ => dyadicSample outBits s.secParam)).run (toRO s).2 := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | serverEval a b => exact evalTable_map_get outBits ⟨none, a, b⟩ s (fun y => some (value y))
    | _ => simp [fpoprfOnInput, poprfROIn, toRO]
  · obtain rfl : i = 1 := by omega
    cases x with
    | poll => exact absurd rfl (hi rfl).1
    | eval _ _ => cases hp : s.pending <;> simp [fpoprfOnInput, poprfROIn, toRO, (hi rfl).2, hp]
    | _ => simp [fpoprfOnInput, poprfROIn, toRO]

private theorem fpoprfOnBackdoor_eager (q : POPRFBackQ) (s : POPRFState Param) :
    Prod.map id toRO <$> fpoprfOnBackdoor outBits q s = (Equiv.prodAssoc _ _ _) <$>
      ((poprfROBack q (toRO s).1).runState
        (roEager fun _ => dyadicSample outBits s.secParam)).run (toRO s).2 := by
  have hdel (k) (s₀ : POPRFState Param) := evalTable_map_ro outBits k s₀
    (fun _ s' => POPRFBackR.status s'.toStatus) (fun y s' => { s' with ready := some y })
    (fun _ _ => rfl)
  rcases s with ⟨κ, p, sc, cc, ck, al, ul, pend, rdy, tab⟩
  cases q with
  | deliver => cases pend with
    | none => simp [fpoprfOnBackdoor, poprfROBack, toRO, toStatus]
    | some pd => cases sc with
      | false =>
        by_cases hlt : ul.count pd.info < al.count pd.info
        · simpa [fpoprfOnBackdoor, poprfROBack, toRO, usedCount, allowedCount, hlt,
            run_roEager_sample_eq_map_get, Functor.map_map, toStatus] using
            hdel ⟨none, pd.info, pd.input⟩ ⟨κ, p, false, cc, ck, al, pd.info :: ul, none, rdy, tab⟩
        · simp [fpoprfOnBackdoor, poprfROBack, toRO, usedCount, allowedCount, hlt, toStatus]
      | true => cases ck with
        | none => simp [fpoprfOnBackdoor, poprfROBack, toRO, toStatus]
        | some pk =>
          simpa [fpoprfOnBackdoor, poprfROBack, toRO, run_roEager_sample_eq_map_get,
            Functor.map_map, toStatus] using
            hdel ⟨some pk, pd.info, pd.input⟩ ⟨κ, p, true, cc, some pk, al, ul, none, rdy, tab⟩
  | offlineEval _ _ | offlineEvalForKey _ _ _ =>
    cases sc <;> cases ck <;> dsimp only [fpoprfOnBackdoor, poprfROBack, toRO] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | exact evalTable_map_get outBits _ _ (fun y => evalResult (some y)) | simp [toRO]
  | _ => cases ck <;> simp [fpoprfOnBackdoor, poprfROBack, toRO, toStatus]

private theorem eval_routerOracle_eq_roLazy {α : Type} (κ : ℕ) {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (prog : ProbOracleComp (DummySpec Param) α) (hp : POPRFAvoidsPoll prog)
    (s₀ : POPRFState Param) (hs₀ : s₀.secParam = κ ∧ s₀.clientCorrupt = false) :
    (runWith (routerOracle outBits C) prog s₀).map Prod.fst =
      (runWith (attachEval C true (roLazy fun _ => dyadicSample outBits κ)) prog (toRO s₀)).map
        Prod.fst := by
  let dout : POPRFTableKey → ProbComp ℕ := fun _ => dyadicSample outBits κ
  have hE := runWith_map_fst_simulation_of_queries (routerOracle outBits C)
    (attachEval C true (roEager dout)) (fun s => PMF.pure (toRO s)) _
    (fun s => s.secParam = κ ∧ s.clientCorrupt = false)
    (fun q s _ hs _ _ h =>
      have hc := corruptRouter_fpoprf_const_fields (gen := fun _ => pure s.param) (κ := κ)
        (query q) (((closeEval_router_fpoprf_runFrom (gen := fun _ => pure s.param)
          (outBits := outBits) (κ := κ) (C := C) (query q) s).trans (runWith_query _ q s)).symm ▸ h)
      ⟨hc.1.trans hs.1, hc.2.trans hs.2⟩)
    (fun q s hq hs => by
      simp only [routerOracle, attachEval, pmf_norm, OraclePkg.run_attach, run_poprfROPkg]
      rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
      · by_cases hi : i ∈ C
        · simp [poprfROPkg, hi, pmf_norm]
        · simpa [poprfROPkg, hi, dout, hs.1, pmf_norm, PMF.map, Prod.map] using
            congrArg ProbComp.eval (fpoprfOnInput_eager outBits i x s fun h =>
              ⟨fun hx => by simp [h, hx] at hq, hs.2⟩)
      · by_cases hi : i ∈ C
        · simpa [poprfROPkg, hi, dout, hs.1, pmf_norm, PMF.map, Prod.map] using congrArg
            (fun m => (ProbComp.eval m).map (Prod.map (Sum.inl (β := _)) id))
            (fpoprfOnInput_eager outBits i x s fun h => absurd (h ▸ hi) h1)
        · simp [poprfROPkg, hi, pmf_norm]
      · simpa [poprfROPkg, dout, hs.1, pmf_norm, PMF.map, Prod.map] using congrArg
          (fun m => (ProbComp.eval m).map (Prod.map (Sum.inr (α := _)) id))
          (fpoprfOnBackdoor_eager outBits bq s)) prog s₀ hp hs₀
  have hL := eval_link_roEagerPkg_eq_roLazyPkg dout (poprfROPkg C true) prog (toRO s₀).1 (toRO s₀).2
  simp only [ProbComp.eval_map, eval_runState, OraclePkg.toOracle_link,
    funext (toOracle_roEagerPkg dout), funext (toOracle_roLazyPkg dout)] at hL
  exact (hE.trans (PMF.pure_bind _ _)).trans hL

private theorem poprfROPkg_lazy_erase {α : Type} (dout : POPRFTableKey → ProbComp ℕ)
    (C : Finset (Fin 2)) (prog : ProbOracleComp (DummySpec Param) α)
    (s₀ : POPRFState Param) (t₀ : Oracle.Table POPRFTableKey ℕ) (hp₀ : s₀.pending = none) :
    (runWith (attachEval C true (roLazy dout)) prog (s₀, t₀)).map Prod.fst =
      (runWith (attachEval C false (roLazy dout)) prog (s₀, t₀)).map Prod.fst := by
  let ep (s : POPRFState Param) : POPRFState Param :=
    { s with pending := s.pending.map fun p => ⟨p.info, []⟩ }
  have hIn (i) (x) (s : POPRFState Param) (t) :
      Prod.map (Prod.map id ep) id <$> ((poprfROIn true i x s).runState (roLazy dout)).run t =
        ((poprfROIn false i x (ep s)).runState (roLazy dout)).run t := by
    fin_cases i <;> cases x <;> cases hp : s.pending <;> simp [poprfROIn, ep, hp, Functor.map_map]
  have hBack (bq) (s : POPRFState Param) (t) :
      Prod.map (Prod.map id ep) id <$> ((poprfROBack bq s).runState (roLazy dout)).run t =
        ((poprfROBack bq (ep s)).runState (roLazy dout)).run t := by
    rcases s with ⟨_, _, sc, _, ck, al, ul, pn, _, _⟩
    cases bq with
    | deliver => cases pn with
      | none => simp [poprfROBack, ep, toStatus]
      | some pd => cases sc with
        | false => by_cases hlt : ul.count pd.info < al.count pd.info <;>
            simp [poprfROBack, ep, usedCount, allowedCount, hlt, toStatus]
        | true => cases ck <;> simp [poprfROBack, ep, toStatus]
    | _ => cases sc <;> cases ck <;> cases pn <;> simp [poprfROBack, ep, toStatus, Functor.map_map]
  have h := runWith_map_fst_of_represent (attachEval C true (roLazy dout))
    (attachEval C false (roLazy dout)) (Prod.map ep id) (fun q ⟨s, t⟩ => by
      simp only [attachEval, Prod.map, id_eq, OraclePkg.run_attach, run_poprfROPkg]
      rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
      · by_cases hi : i ∈ C
        · simp [poprfROPkg, hi, pmf_norm]
        · simpa [poprfROPkg, hi, pmf_norm, Prod.map] using congrArg
            (fun m => (ProbComp.eval m).map fun ((r, s'), t') => (r, (s', t'))) (hIn i x s t)
      · by_cases hi : i ∈ C
        · simpa [poprfROPkg, hi, pmf_norm, Prod.map] using congrArg (fun m => (ProbComp.eval m).map
            (Prod.map (Sum.inl (β := POPRFBackR Param)) id ∘ Equiv.prodAssoc _ _ _)) (hIn i x s t)
        · simp [poprfROPkg, hi, pmf_norm]
      · simpa [poprfROPkg, pmf_norm, Prod.map] using congrArg (fun m => (ProbComp.eval m).map
          (Prod.map (Sum.inr (α := Option (POPRFOutput Param))) id ∘ Equiv.prodAssoc _ _ _))
          (hBack bq s t)) prog (s₀, t₀)
  cases s₀
  dsimp only at hp₀
  simpa [ep, hp₀] using h

end ROBridge

section Privacy

variable {Param AdvQ AdvR : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
  (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)
  (C : Finset (Fin 2)) (f : List Bool → List Bool → List Bool)

open ProbOracleComp

private theorem runWith_liftAdv_mapClientEval {S : Type} (κ : ℕ)
    (o : (q : (Fin 2 × POPRFInput) ⊕ DummyQ) → StateT S PMF (DummySpec Param q))
    (ho : ∀ inp st, o (.inl (1, mapPOPRFClientEvalInput f inp)) st = o (.inl (1, inp)) st)
    (Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (z : List Bool)
    (sA : (A κ C).State) (st : S) :
    runWith o ((liftAdversary (A κ C)).runFrom (mapPOPRFClientEvalEnv f Z κ z) sA) st =
      runWith o ((liftAdversary (A κ C)).runFrom (Z κ z) sA) st := by
  refine (runWith_run_interpret (liftAdversary (A κ C)).handle o _ sA st).trans
    ((congrArg (PMF.map _) ?_).trans (runWith_run_interpret _ o _ sA st).symm)
  rw [mapPOPRFClientEvalEnv, runWith_interpret_sumHandler]
  refine congrArg (fun o' => runWith o' (Z κ z) (sA, st)) (funext fun q => funext fun ⟨_, t⟩ => ?_)
  rcases q with ⟨i, inp⟩ | qA
  · fin_cases i
    · exact runWith_query _ (Sum.inl (0, inp)) _
    · exact (runWith_query _ (Sum.inl (1, mapPOPRFClientEvalInput f inp)) _).trans
        (by simp [liftAdversary, Machine.liftRight, StateT.lift, StateT.run, ho inp t])
  · exact runWith_query _ (Sum.inr qA) _

/-- Exact UC execution invariance of `fpoprf` under metadata-preserving rewriting of client `1`'s
honest party-port inputs (requiring `POPRFAvoidsPoll` only when `1 ∉ C`). -/
theorem eval_exec_fpoprf_mapPOPRFClientEvalEnv_eq
    (Z : Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : (1 : Fin 2) ∉ C → POPRFAvoidsPoll (Z κ z)) :
    (exec (fpoprf gen outBits).toProtocol A C (mapPOPRFClientEvalEnv f Z) κ z).eval =
      (exec (fpoprf gen outBits).toProtocol A C Z κ z).eval := by
  simp only [exec, Machine.eval_run_eq_bind_closeEval]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨sA₀, sF₀⟩ hst₀ => ?_
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  have hrew (W : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) Bool) :=
    (congrArg (PMF.map Prod.fst) (closeEval_execMachine_fpoprf_router W sA₀ sF₀)).trans
      ((PMF.map_comp _ _ _).trans (PMF.map_comp Prod.fst _ Prod.fst).symm)
  refine (hrew _).trans ((congrArg (PMF.map Prod.fst) ?_).trans (hrew _).symm)
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact congrArg (PMF.map Prod.fst) (runWith_liftAdv_mapClientEval A C f κ
      (routerOracle outBits C) (fun inp s => by simp [routerOracle, h1]) Z z sA₀ sF₀)
  · have hmp : POPRFAvoidsPoll (mapPOPRFClientEvalEnv f Z κ z) :=
      OracleComp.IsCostBounded.interpret (fun
        | .inl k => (OracleComp.IsCostBounded.query (Sum.inl k)).mono (by simp)
        | .inr (.inl (i, inp)) => by
          fin_cases i
          · exact (OracleComp.IsCostBounded.query _).mono le_rfl
          · cases inp <;> exact (OracleComp.IsCostBounded.query _).mono
              (by simp [mapPOPRFClientEvalInput])
        | .inr (.inr _) => (OracleComp.IsCostBounded.query _).mono le_rfl) (hZ h1)
    have hs₀ : (sF₀ : POPRFState Param).secParam = κ ∧ (sF₀ : POPRFState Param).clientCorrupt =
        false := ⟨congrArg POPRFState.secParam hp,
      (congrArg POPRFState.clientCorrupt hp).trans (decide_eq_false h1)⟩
    have hto (W : ProbOracleComp _ Bool) (hW : POPRFAvoidsPoll W) :=
      (eval_routerOracle_eq_roLazy outBits κ h1 _ (queriesSatisfy_liftAdversary_runFrom (A κ C)
        (fun _ h => h) (fun _ => trivial) W hW sA₀) sF₀ hs₀).trans
        (poprfROPkg_lazy_erase _ C _ (toRO sF₀).1 (toRO sF₀).2 (congrArg POPRFState.pending hp))
    exact (hto _ hmp).trans ((congrArg (PMF.map Prod.fst) (runWith_liftAdv_mapClientEval A C f κ _
      (fun inp ⟨s, t⟩ => by
        simp only [attachEval, OraclePkg.run_attach]
        cases inp <;> simp [mapPOPRFClientEvalInput, poprfROPkg, h1, poprfROIn])
      Z z sA₀ (toRO sF₀))).trans (hto _ (hZ h1)).symm)

/-- Unconditional `0`-error concrete client-input privacy for `fpoprf` (even when `0 ∈ C`). -/
theorem fpoprf_clientPrivacy_indistinguishableWithin {Resource : Type*} (z : List Bool)
    (Within : ℕ → Resource → Environment 2 POPRFInput (POPRFOutput Param) AdvQ AdvR → Prop)
    (hNoPoll : (1 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → POPRFAvoidsPoll (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (fpoprf gen outBits).toProtocol A C (mapPOPRFClientEvalEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (fpoprf gen outBits).toProtocol A C Z κ' z).eval)
      Within (fun _ _ => 0) := fun κ r Z hW => by
  dsimp only
  rw [eval_exec_fpoprf_mapPOPRFClientEvalEnv_eq gen outBits A C f Z κ z
    (fun h1 => hNoPoll h1 κ r Z hW), Game.advantage_self]

end Privacy

/-! ### 4. Fresh-entry, metadata-isolated, and unpolled-delivery guessing bounds -/

private theorem succProbability_dyadicSample_eq (outBits : ℕ → ℕ) (κ y : ℕ) :
    Game.succProbability ((dyadicSample outBits κ).eval.bind fun v => PMF.pure (decide (v = y))) =
      if y < 2 ^ outBits κ then ((2 : ℝ≥0) ^ outBits κ)⁻¹ else 0 := by
  rw [Game.succProbability_eq_iff_apply_true_eq,
    Probability.PMF.bind_pure_decide_eq_apply_true', eval_dyadicSample_apply]
  split_ifs <;> simp [ENNReal.coe_inv]

private theorem succProbability_evalTable_miss {Param : Type} (outBits : ℕ → ℕ)
    {κ y : ℕ} {key : POPRFTableKey} {s : POPRFState Param}
    (hsec : s.secParam = κ) (hlu : s.table.lookup key = none) :
    Game.succProbability (Machine.closeProgram do
      let (v, _) ← ProbOracleComp.sample (evalTable outBits key s)
      return decide (v = y)).eval =
      if y < 2 ^ outBits κ then ((2 : ℝ≥0) ^ outBits κ)⁻¹ else 0 := by
  simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, hsec,
    memoize_of_none _ _ _ hlu, bind_assoc, pure_bind, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_pure, pmf_norm,
    succProbability_dyadicSample_eq]

/-- Forbids honest server-`0` party-port `.serverEval infoStar _` queries (allowing `.allow`). -/
@[expose] def POPRFServerAvoidsEval {Param AdvQ AdvR α : Type} (infoStar : List Bool)
    (prog : ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy (Sum.elim (fun
    | (i, .serverEval info _) => i = 0 → info ≠ infoStar | _ => True) (fun _ => True)) prog

section Guessing

variable {Param AdvQ AdvR : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
  (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)

open ProbOracleComp hiding run_map run_pure
open RandomOracle hiding ofList
open StateT (run_map run_pure)
open POPRFState (secParam clientCorrupt serverCorrupt table)
open Oracle.Table (ofList get_ofList)

private theorem poprfROPkg_lazy_avoids_info {α : Type} (dout : POPRFTableKey → ProbComp ℕ)
    {C : Finset (Fin 2)} (hC : ∀ i, i ∉ C) (infoStar : List Bool)
    (prog : ProbOracleComp (DummySpec Param) α) (hprog : POPRFServerAvoidsEval infoStar prog)
    {s₀ s₁ : POPRFState Param} {t₀ t₁ : Oracle.Table POPRFTableKey ℕ} {a : α}
    (hs₀ : s₀.serverCorrupt = false ∧ ∀ x, t₀.get ⟨none, infoStar, x⟩ = none)
    (hm : (a, (s₁, t₁)) ∈ (runWith (attachEval C true (roLazy dout)) prog (s₀, t₀)).support) :
    s₁.serverCorrupt = false ∧ ∀ x, t₁.get ⟨none, infoStar, x⟩ = none := by
  induction prog using ProbOracleComp.induction generalizing s₀ t₀ with
  | pure _ =>
    supp_cases hm [runWith_pure]
    exact hs₀
  | sample_bind _ _ ih =>
    rw [sample_unifFin] at hprog
    supp_cases hm [runWith_sample_bind] with ⟨r, hr⟩
    exact ih r ((OracleComp.QueriesSatisfy.liftBind_iff.mp hprog).2 r) hs₀ hr
  | query_bind q _ ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
    supp_cases hm [runWith_bind, runWith_query] with ⟨⟨r, s', t'⟩, hstep, hrest⟩
    refine ih r (hcont r) ?_ hrest
    simp only [attachEval, OraclePkg.run_attach, run_poprfROPkg] at hstep
    rcases q with ⟨i, x⟩ | (⟨i, _⟩ | bq)
    · simp only [poprfROPkg, hC i, ↓reduceIte] at hstep
      cases x with
      | serverEval info inp =>
        by_cases hi : i = 0
        · simp only [poprfROIn, hi, ↓reduceIte, runState_map, runState_query, run_map,
            run_roLazy_get] at hstep
          cases hget : t₀.get ⟨none, info, inp⟩ <;> simp only [hget, pmf_norm] at hstep
          · supp_cases hstep with ⟨_, _, _, rfl, rfl⟩
            exact ⟨hs₀.1, fun x' => (Oracle.Table.get_set_of_ne _ _ fun h =>
              hq hi (congrArg POPRFTableKey.info h).symm).trans (hs₀.2 x')⟩
          · supp_cases hstep
            exact hs₀
        · supp_cases hstep [poprfROIn, hi, runState_pure, run_pure, pmf_norm]
          exact hs₀
      | _ =>
        by_cases hi : i = 0 <;> cases hp : s₀.pending <;>
          · supp_cases hstep [poprfROIn, hi, hp, ↓reduceIte, runState_pure, run_pure, pmf_norm]
            exact hs₀
    · supp_cases hstep [poprfROPkg, hC i, runState_pure, run_pure, pmf_norm]
      exact hs₀
    · cases bq <;> cases hp : s₀.pending <;> dsimp only [poprfROPkg, poprfROBack] at hstep <;>
        (try simp only [hp, hs₀.1, Bool.false_eq_true, ↓reduceIte] at hstep) <;>
        (try split_ifs at hstep) <;>
        · supp_cases hstep [Functor.map_map, map_pure, runState_map, runState_query, runState_pure,
            run_map, run_pure, run_roLazy_sample, pmf_norm]
          exact ⟨by first | rfl | exact hs₀.1, hs₀.2⟩

/-- Adaptive fresh-entry guessing game: rejects if `key` is cached, else checks `evalTable = y`. -/
@[expose] noncomputable def poprfFreshGuessGame (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR)
      (POPRFTableKey × ℕ)) (κ : ℕ) : Game :=
  let M := execMachine (fpoprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((key, y), st₁) ← M.runFrom (adv κ z) st₀
    match st₁.2.table.lookup key with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample (evalTable outBits key st₁.2)
      return decide (v = y)).eval

/-- Unguarded target-metadata guessing game evaluating `⟨none, infoStar, x⟩` directly. -/
@[expose] noncomputable def poprfInfoGuessGame (C : Finset (Fin 2)) (infoStar z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR)
      (List Bool × ℕ)) (κ : ℕ) : Game :=
  let M := execMachine (fpoprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((x, y), st₁) ← M.runFrom (adv κ z) st₀
    let (v, _) ← ProbOracleComp.sample (evalTable outBits ⟨none, infoStar, x⟩ st₁.2)
    return decide (v = y)).eval

/-- Unconditional `((2 : ℝ≥0) ^ outBits κ)⁻¹` fresh-entry guessing bound for any `POPRFTableKey`. -/
theorem fpoprf_freshGuess_succWithin {Resource : Type*} (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (POPRFTableKey × ℕ)) → Prop) :
    Game.SuccWithin (poprfFreshGuessGame gen outBits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ _ adv _
  dsimp only [poprfFreshGuessGame]
  simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun st₀ hst₀ => ?_
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨⟨key, y⟩, st₁⟩ hrun => ?_
  have hsec : st₁.2.secParam = κ := (corruptRouter_fpoprf_const_fields _
    (mem_support_corruptRouter_of_execMachine hrun)).1.trans (congrArg POPRFState.secParam hp)
  cases hlu : st₁.2.table.lookup key with
  | some _ => simp [Machine.closeProgram_pure, Game.succProbability_pure_false]
  | none =>
    rw [succProbability_evalTable_miss outBits hsec hlu]
    split_ifs <;> simp

/-- Post-delivery unpolled guessing bound (`0 ∉ C`, `1 ∉ C`): avoiding `.poll` and
`.serverEval infoStar _` caps `poprfInfoGuessGame` at `((2 : ℝ≥0) ^ outBits κ)⁻¹`. -/
theorem fpoprf_unpolledInfoGuess_succWithin {Resource : Type*} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (infoStar z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbOracleComp
      (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR) (List Bool × ℕ)) → Prop)
    (hAvoid : ∀ κ r adv, Within κ r adv →
      POPRFAvoidsPoll (adv κ z) ∧ POPRFServerAvoidsEval infoStar (adv κ z)) :
    Game.SuccWithin (poprfInfoGuessGame gen outBits A C infoStar z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ r adv hW
  obtain ⟨hPoll, hEval⟩ := hAvoid κ r adv hW
  dsimp only [poprfInfoGuessGame]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨sA₀, sF₀⟩ hst₀ => ?_
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  let LA := liftAdversary (n := 2) (In := POPRFInput) (Out := POPRFOutput Param) (A κ C)
  let tail : (List Bool × ℕ) × LA.State → ProbOracleComp (DummySpec Param) Bool :=
    fun ((x, y), _) => queryParty 0 (.serverEval infoStar x) >>= fun out =>
      pure (match out with | some (.value v) => decide (v = y) | _ => false)
  let lifted := LA.runFrom (adv κ z) sA₀
  have hgame : (Machine.closeProgram
      ((execMachine (fpoprf gen outBits).toProtocol A κ C).runFrom (adv κ z) (sA₀, sF₀) >>=
        fun ((x, y), st₁) => sample (evalTable outBits ⟨none, infoStar, x⟩ st₁.2) >>=
          fun (v, _) => pure (decide (v = y)))).eval =
      (runWith (routerOracle outBits C) (lifted >>= tail) sF₀).map Prod.fst := by
    refine (Machine.closeEval_bind _ _).trans ((congrArg (fun m : PMF _ => m.bind _)
      (closeEval_execMachine_fpoprf_router (adv κ z) sA₀ sF₀)).trans ((PMF.bind_map ..).trans
      ((congrArg (PMF.bind _) (funext fun ⟨⟨⟨x, y⟩, _⟩, sF₁⟩ => ?_)).trans
        ((PMF.map_bind ..).symm.trans (congrArg (PMF.map Prod.fst)
          (runWith_bind (routerOracle outBits C) lifted tail (sF₀ : POPRFState Param)).symm)))))
    change Machine.closeEval (sample (evalTable outBits ⟨none, infoStar, x⟩ sF₁) >>=
      fun (v, _) => pure (decide (v = y))) = _
    simp [tail, queryParty, routerOracle, h0, fpoprfOnInput, pmf_norm, Machine.closeEval_sample]
  have hPoll' : POPRFAvoidsPoll (lifted >>= tail) := .bind
    (queriesSatisfy_liftAdversary_runFrom (A κ C) (fun _ h => h) (fun _ => trivial) _ hPoll sA₀)
    fun _ => .bind (QueriesSatisfy.query trivial) fun _ => .pure _
  rw [hgame, eval_routerOracle_eq_roLazy outBits κ h1 _ hPoll' sF₀ ⟨congrArg secParam hp,
    (congrArg clientCorrupt hp).trans (decide_eq_false h1)⟩, runWith_bind, PMF.map_bind]
  refine Game.succProbability_bind_le_of_support _ _ fun ⟨⟨⟨x, y⟩, _⟩, ⟨s₁, t₁⟩⟩ hm => ?_
  have hmiss := (poprfROPkg_lazy_avoids_info _ (fun i => by fin_cases i <;> assumption) infoStar
    lifted (queriesSatisfy_liftAdversary_runFrom (A κ C) (fun _ h => h) (fun _ => trivial) _ hEval
      sA₀) (s₀ := (toRO sF₀).1) (t₀ := (toRO sF₀).2)
    ⟨(congrArg serverCorrupt hp).trans (decide_eq_false h0), fun _ =>
      (congrArg (fun t => (ofList t).get _) (congrArg table hp)).trans (get_ofList [] _)⟩ hm).2 x
  simp only [tail, queryParty, runWith_bind, runWith_query, attachEval]
  rw [OraclePkg.run_attach, run_poprfROPkg]
  simp only [runWith_pure, poprfROPkg, h0, ↓reduceIte, poprfROIn, runState_map, runState_query,
    run_map, run_roLazy_get, hmiss, pmf_norm, PMF.map, succProbability_dyadicSample_eq]
  split_ifs <;> simp

end Guessing

/-! ### 5. Sharp quantitative tightness and boundary separations -/

section Separations

variable {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)

/-- Zero-call predictor outputting `(key₀, 0)` in `poprfFreshGuessGame`. -/
@[expose] def poprfZeroGuessEnv {AdvQ AdvR : Type} (key₀ : POPRFTableKey) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 POPRFInput (POPRFOutput Param) AdvQ AdvR)
      (POPRFTableKey × ℕ) := fun _ _ => pure (key₀, 0)

/-- `poprfZeroGuessEnv` uses `0` calls. -/
theorem poprfZeroGuessEnv_isQueryBounded {AdvQ AdvR : Type} (key₀ : POPRFTableKey)
    (κ : ℕ) (z : List Bool) : OracleComp.IsQueryBounded
      (poprfZeroGuessEnv (Param := Param) (AdvQ := AdvQ) (AdvR := AdvR) key₀ κ z) 0 := .pure _ 0

/-- `poprfZeroGuessEnv` attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly in `poprfFreshGuessGame`. -/
theorem succProbability_poprfZeroGuessEnv_fpoprf {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput Param) POPRFBackQ (POPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool) (key₀ : POPRFTableKey) (κ : ℕ) :
    Game.succProbability (poprfFreshGuessGame gen outBits A C z (poprfZeroGuessEnv key₀) κ) =
      ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  dsimp only [poprfFreshGuessGame, poprfZeroGuessEnv]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
  refine Game.succProbability_bind_eq_of_support _ fun st₀ hst₀ => ?_
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  simp only [Machine.runFrom_pure, pure_bind, hp, List.lookup_nil]
  rw [succProbability_evalTable_miss outBits rfl rfl]
  simp

/-- Two-call poll-avoiding probe submitting `.eval info x` and checking `pendingInfo`. -/
@[expose] def poprfInfoProbeEnv (info target x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param) (RoutedNetQ 2 POPRFInput POPRFBackQ)
      (RoutedNetR (POPRFOutput Param) (POPRFBackR Param)) := fun _ _ => do
  let _ ← queryParty 1 (.eval info x)
  let r ← queryAdv (.inr .status)
  return match r with | .inr (.status st) => decide (st.pendingInfo = some target) | _ => false

/-- `poprfInfoProbeEnv` uses `2` calls and satisfies `POPRFAvoidsPoll`. -/
theorem poprfInfoProbeEnv_isQueryBounded (info target x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (poprfInfoProbeEnv (Param := Param) info target x κ z) 2 ∧
      POPRFAvoidsPoll (poprfInfoProbeEnv (Param := Param) info target x κ z) :=
  ⟨(OracleComp.IsCostBounded.query _).bind fun _ => (OracleComp.IsCostBounded.query _).bind_pure,
   .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ =>
     .bind (ProbOracleComp.QueriesSatisfy.query trivial) fun _ => .pure _⟩

/-- Public-metadata boundary: when `1 ∉ C`, `poprfInfoProbeEnv` separates `info₁ ≠ info₂` with
exact advantage `1` without polling. -/
theorem advantage_poprfInfoProbeEnv_fpoprf {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C)
    {info₁ info₂ : List Bool} (hne : info₁ ≠ info₂) (x₁ x₂ z : List Bool) (κ : ℕ) :
    Game.advantage
      (exec (fpoprf gen outBits).toProtocol (dummyAdversary 2 _ _) C
        (poprfInfoProbeEnv info₁ info₁ x₁) κ z).eval
      (exec (fpoprf gen outBits).toProtocol (dummyAdversary 2 _ _) C
        (poprfInfoProbeEnv info₂ info₁ x₂) κ z).eval = 1 := by
  have hrun (info x : List Bool) (b : Bool)
      (hb : b ∈ (exec (fpoprf gen outBits).toProtocol (dummyAdversary 2 _ _) C
        (poprfInfoProbeEnv info info₁ x) κ z).eval.support) : b = decide (info = info₁) := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval] at hb
    supp_cases hb with ⟨s₀, hs₀, ⟨_, _⟩, hr, rfl⟩
    have hs₀' : (s₀ : POPRFState Param) ∈ ((fpoprf gen outBits).init κ C).eval.support := hs₀
    supp_cases hs₀' [fpoprf] with ⟨p, _, hp⟩
    have hr' := closeEval_router_fpoprf_runFrom (poprfInfoProbeEnv info info₁ x κ z) s₀ ▸ hr
    simp only [poprfInfoProbeEnv, queryParty, queryAdv, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, routerOracle, h1, ↓reduceIte,
      hp, fpoprfOnInput, fpoprfOnBackdoor, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      decide_false, Bool.false_eq_true, POPRFState.toStatus, Option.map_some,
      Option.some.injEq, Prod.map, id_eq, pmf_norm] at hr'
    supp_cases hr'
    rfl
  exact Game.advantage_eq_one_of_support Bool.false_ne_true.symm
    (fun b hb => (hrun info₁ x₁ b hb).trans (decide_eq_true rfl))
    (fun b hb => (hrun info₂ x₂ b hb).trans (decide_eq_false hne.symm))

/-- One-call probe invoking `.offlineEvalForKey pk info x` through the dummy adversary. -/
@[expose] def poprfOfflineProbeEnv (pk info x : List Bool) :
    Environment 2 POPRFInput (POPRFOutput Param) (RoutedNetQ 2 POPRFInput POPRFBackQ)
      (RoutedNetR (POPRFOutput Param) (POPRFBackR Param)) :=
  fun _ _ => queryAdv (.inr (.offlineEvalForKey pk info x)) >>= fun _ => pure false

/-- `poprfOfflineProbeEnv` uses `1` call. -/
theorem poprfOfflineProbeEnv_isQueryBounded (pk info x : List Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (poprfOfflineProbeEnv (Param := Param) pk info x κ z) 1 :=
  (OracleComp.IsCostBounded.query _).bind_pure

/-- Honest-table corruption boundary: when `0 ∈ C`, `poprfOfflineProbeEnv` wins with prob `1`. -/
theorem succProbability_poprfOfflineProbeEnv_fpoprf {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (pk info x z : List Bool) (κ : ℕ) :
    Game.succProbability (poprfHonestTableViolationGame (fpoprf gen outBits)
      (dummyAdversary 2 _ _) C z POPRFState.table (poprfOfflineProbeEnv pk info x) κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [poprfHonestTableViolationGame, Machine.closeProgram_bind,
    Machine.closeProgram_sample, Machine.closeProgram_pure]
    with ⟨⟨⟨⟩, s₀⟩, hst₀, ⟨_, ⟨⟨⟩, s₁⟩⟩, hr, rfl⟩
  obtain ⟨_, hp⟩ := mem_support_execMachine_fpoprf_init hst₀
  have heq := (congrArg Machine.closeEval (execMachine_dummyAdversary_runFrom
    (fpoprf gen outBits).toProtocol κ C (poprfOfflineProbeEnv pk info x κ z) s₀)).trans
    ((Machine.closeEval_map _ _).trans
      (congrArg (PMF.map _) (closeEval_router_fpoprf_runFrom _ s₀)))
  have hr' := heq ▸ (show (_, (PUnit.unit, s₁)) ∈ (Machine.closeEval _).support from hr)
  dsimp only at hp
  simp only [poprfOfflineProbeEnv, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, routerOracle, hp, fpoprfOnBackdoor,
    decide_eq_true h0, ↓reduceIte, evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run,
    memoize_nil, bind_assoc, pure_bind, Prod.map, id_eq, pmf_norm] at hr'
  rcases (PMF.mem_support_map_iff _ _ _).mp hr' with ⟨⟨_, _⟩, hm, hmk⟩
  supp_cases hm with ⟨_, _, _, rfl⟩
  cases hmk
  simp

end Separations

end Cslib.Crypto.Protocols.UC.POPRF
