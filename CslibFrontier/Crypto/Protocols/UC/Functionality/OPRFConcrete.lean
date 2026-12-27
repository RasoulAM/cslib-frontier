/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.OPRF
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.LazyRO
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Security and Guessing Bounds for `foprf`

Original library characterizations (no cited theorem) over `Game.SuccWithin` and
`Game.IndistinguishableWithin` for the ideal two-party oblivious pseudorandom function
functionality `foprf gen outBits` (`CslibFrontier/Crypto/Protocols/UC/Functionality/OPRF.lean`),
in the static-corruption, call-bounded, pull-port UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean` (adapted from [Canetti2020], `#6043`, `#11047`):

1. **Unconditional `0`-error concrete ticket conservation (`foprf_ticketConservation_succWithin`):**
   lifting `foprf_ticket_conservation` along arbitrary `execMachine` executions
   (`execMachine_foprf_ticket_conservation`), no environment/adversary pair `(Z, A)` under any
   static corruption set `C : Finset (Fin 2)` can violate `s.used ≤ s.allowed` (checked at final
   `allowed < used` in `oprfTicketViolationGame`, matching all-prefix conservation on `foprf`),
   yielding `Game.SuccWithin` error `0` over arbitrary `{Resource : Type*}` and `Within`.
2. **Unconditional `0`-error concrete client-input privacy
   (`foprf_clientPrivacy_indistinguishableWithin`):**
   for any corruption set `C : Finset (Fin 2)`, adversary `A` (even if server `0 ∈ C` issues
   `deliver`, `offlineEval`, `serverEval`, `allow`, `params`, or `status` queries arbitrarily), and
   environment `Z`, rewriting every client-`1` `.eval x` submission via `mapClientEvalEnv f`
   preserves the execution distribution exactly (`eval_exec_foprf_mapClientEvalEnv_eq`), provided
   `Z κ z` satisfies `OPRFAvoidsPoll` (matching `.inl (i, .poll) => i ≠ 1` directly so client `1`'s
   local `.poll` port is not called when `1 ∉ C`; otherwise a polled output can be tested against
   `.offlineEval` when `0 ∈ C` or against colliding inputs when `f` is non-injective—when
   `1 ∈ C`, `.inl (1, _)` inputs are ignored without poll restrictions), yielding
   `Game.IndistinguishableWithin` error `0` over arbitrary `{Resource : Type*}` and `Within`.
3. **Unconditional `(2 ^ outBits κ)⁻¹` unqueried-output guessing bound
   (`foprf_freshGuess_succWithin`):**
   no environment/adversary pair `(Z, A)` outputting a candidate `(x, y)` with `(none, x)` absent
   from `s.table` predicts `evalTable outBits (none, x)` in `oprfFreshGuessGame` with probability
   exceeding `((2 : ℝ≥0) ^ outBits κ)⁻¹` (`< 1` whenever `1 ≤ outBits κ`), unconditionally over
   arbitrary `{Resource : Type*}` and `Within`, and the `0`-query predictor `oprfZeroGuessEnv`
   attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly (`succProbability_oprfZeroGuessEnv_foprf`).

## Scope and model conventions

All theorems hold in `cslib-frontier`'s statistical, unbounded-local-computation,
static-corruption, pull-port typed execution model (`#6043`, `#11047`):
`ProbOracleComp.IsQueryBounded` bounds external oracle queries and coin draws on every path while
leaving local computation unbounded, and `foprf` results do not depend on `Polynomial` or
`Negligible` runtime assumptions (for the Hashed-DH realization proofs, see
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Protocol.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.oprfTicketViolationGame`: concrete UC ticket-conservation game
  checking `allowed st.2 < used st.2`.
* `Cslib.Crypto.Protocols.UC.OPRF.mapClientEvalInput`,
  `Cslib.Crypto.Protocols.UC.OPRF.mapClientEvalEnv`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFAvoidsPoll`: honest-client `.eval` rewrite and port
  predicate excluding `queryParty 1 .poll`.
* `Cslib.Crypto.Protocols.UC.OPRF.oprfFreshGuessGame`: adaptive unqueried-input guessing game.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.execMachine_foprf_ticket_conservation`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprf_ticketConservation_succWithin`: lifted ticket invariant
  and unconditional `0`-error concrete ticket conservation for `foprf gen outBits`.
* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_foprf_mapClientEvalEnv_eq`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprf_clientPrivacy_indistinguishableWithin`: execution invariance
  and unconditional `0`-error concrete client-input privacy for `foprf gen outBits` (requiring
  `OPRFAvoidsPoll` when `1 ∉ C`).
* `Cslib.Crypto.Protocols.UC.OPRF.foprf_freshGuess_succWithin`: unconditional
  `(2 ^ outBits κ)⁻¹` unqueried-output guessing bound.

Tightness witness: `Cslib.Crypto.Protocols.UC.OPRF.oprfZeroGuessEnv`,
`Cslib.Crypto.Protocols.UC.OPRF.oprfZeroGuessEnv_isQueryBounded`, and
`Cslib.Crypto.Protocols.UC.OPRF.succProbability_oprfZeroGuessEnv_foprf` witness exact
`((2 : ℝ≥0) ^ outBits κ)⁻¹` success probability in `0` queries.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF security notions.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability Cslib.Crypto.Protocols.UC
open scoped ENNReal NNReal

/-! ### 1. Unconditional `0`-error concrete ticket conservation (`oprfTicketViolationGame`) -/

/-- Concrete UC ticket-conservation game over an OPRF functionality `F` whose state exposes
`used` and `allowed` counters: runs `Z κ z` against `execMachine F.toProtocol A κ C` and wins iff
the final state satisfies `allowed < used`. -/
@[expose] noncomputable def oprfTicketViolationGame {Param AdvQ AdvR : Type}
    (F : IdealFunctionality 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param))
    (used allowed : F.State → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine F.toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let (_, st₁) ← M.runFrom (Z κ z) st₀
    return decide (allowed st₁.2 < used st₁.2)).eval

private theorem mem_support_execMachine_foprf_init {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ (execMachine (foprf gen outBits).toProtocol A κ C).init.eval.support) :
    st₀.2.secParam = κ ∧ st₀.2.allowed = 0 ∧ st₀.2.used = 0 ∧ st₀.2.table = [] := by
  let s : OPRFState Param := st₀.2
  have hinit : s ∈ (ProbComp.eval (gen κ >>= fun p =>
      pure ({
        secParam := κ, param := p, serverCorrupt := decide ((0 : Fin 2) ∈ C),
        clientCorrupt := decide ((1 : Fin 2) ∈ C) } : OPRFState Param))).support :=
    (mem_support_execMachine_init hst₀).2
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hinit
  rcases hinit with ⟨p, _, hp⟩
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  change s.secParam = κ ∧ s.allowed = 0 ∧ s.used = 0 ∧ s.table = []
  simp [hp]

private theorem execMachine_foprf_inv {Param AdvQ AdvR α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (P : OPRFState Param → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s tab', P s → P { s with table := tab' })
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α)
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State} (hs₀ : P st₀.2)
    {a : α} {st₁ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (foprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    P st₁.2 := by
  refine execMachine_invariant_of_mem_support_runFrom (foprf gen outBits).toProtocol A κ C
    (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fun q₀ s r hr hs => ?_) prog st₀ hx hs₀
  have htab' : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s' := by
    intro s _ _ s' hp _ hm
    rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩
    exact htab s _ hp
  rcases q₀ with ⟨i, inp⟩ | bq
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (foprfOnInput outBits i inp s))).support
      at hr
    rw [Machine.closeEval_sample] at hr
    exact foprfOnInput_inv outBits P hallow huse hslot htab' i inp s hs hr
  · change r ∈ (Machine.closeEval (ProbOracleComp.sample (foprfOnBackdoor outBits bq s))).support
      at hr
    rw [Machine.closeEval_sample] at hr
    exact foprfOnBackdoor_inv outBits P huse hslot htab' bq s hs hr

/-- `foprf_ticket_conservation` lifted along `execMachine (foprf gen outBits).toProtocol A κ C`. -/
theorem execMachine_foprf_ticket_conservation {Param AdvQ AdvR α : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α)
    {st₀ : (execMachine (foprf gen outBits).toProtocol A κ C).State} (hs₀ : st₀.2.TicketInv)
    {a : α} {st₁ : (execMachine (foprf gen outBits).toProtocol A κ C).State}
    (hx : (a, st₁) ∈ (Machine.closeEval
      ((execMachine (foprf gen outBits).toProtocol A κ C).runFrom prog st₀)).support) :
    st₁.2.TicketInv :=
  execMachine_foprf_inv gen outBits A κ C OPRFState.TicketInv
    (fun _ h => Nat.le_succ_of_le h) (fun _ _ hlt => Nat.succ_le_of_lt hlt)
    (fun _ _ _ h => h) (fun _ _ h => h) prog hs₀ hx

/-- **Unconditional `0`-error concrete ticket conservation:** across every adversary `A`, every
static corruption set `C`, every auxiliary input `z`, and arbitrary `{Resource : Type*}` / `Within`,
`oprfTicketViolationGame` against `foprf gen outBits` succeeds with probability `0`. -/
theorem foprf_ticketConservation_succWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR → Prop) :
    Game.SuccWithin
      (oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  suffices hfalse :
      oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z Z κ =
        PMF.pure false by
    simp [hfalse, Game.succProbability]
  rw [← PMF.map_id
    (oprfTicketViolationGame (foprf gen outBits) OPRFState.used OPRFState.allowed A C z Z κ),
    Probability.PMF.map_eq_pure_iff]
  intro b hb
  dsimp only [oprfTicketViolationGame] at hb
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hb'⟩
  rw [Machine.closeProgram_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hb'
  rcases hb' with ⟨⟨_, st₁⟩, hrun, hb''⟩
  rw [Machine.closeProgram_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb''
  have ⟨_, ha₀, hu₀, _⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
  have hs₀ : st₀.2.TicketInv := by simp [OPRFState.TicketInv, ha₀, hu₀]
  have hinv := execMachine_foprf_ticket_conservation gen outBits A κ C (Z κ z) hs₀ hrun
  dsimp only at hinv hb''
  rw [id_eq, hb'', decide_eq_false (Nat.not_lt.mpr hinv)]

/-! ### 2. Unconditional `0`-error concrete client-input privacy (`mapClientEvalEnv`) -/

/-- Rewrites honest client `1`'s `.eval x` inputs via `f`, forwarding all other inputs. -/
@[expose] def mapClientEvalInput (f : List Bool → List Bool) : OPRFInput → OPRFInput
  | .eval x => .eval (f x)
  | inp => inp

/-- Environment adapter applying `f` to every client (`1`) `.eval` query in `Z`. -/
@[expose] def mapClientEvalEnv {Param AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) :
    Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        fun
          | .inl (1, inp) => ProbOracleComp.query (Sum.inl (1, mapClientEvalInput f inp))
          | q => ProbOracleComp.query q)
      (Z κ z)

/-- Program predicate asserting the environment never calls client `1`'s local `.poll` port
(matching `.inl (i, .poll) => i ≠ 1` while allowing arbitrary `.eval`, `deliver`, `offlineEval`,
`serverEval`, `allow`, `params`, and `status` queries). -/
@[expose] def OPRFAvoidsPoll {Param AdvQ AdvR α : Type}
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) α) : Prop :=
  ProbOracleComp.QueriesSatisfy
    (fun
      | .inl (i, .poll) => i ≠ 1
      | _ => True)
    prog

private theorem mapClientEvalEnv_avoidsPoll {Param AdvQ AdvR : Type} (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OPRFAvoidsPoll (Z κ z)) :
    OPRFAvoidsPoll (mapClientEvalEnv f Z κ z) := by
  dsimp only [OPRFAvoidsPoll, mapClientEvalEnv] at hZ ⊢
  generalize Z κ z = prog at hZ ⊢
  induction prog using OracleComp.induction with
  | pure a => simp [OracleComp.interpret_pure, OracleComp.QueriesSatisfy.pure]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind] at hZ ⊢
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hZ
    refine OracleComp.QueriesSatisfy.bind ?_ fun r => ih r (hq.2 r)
    rcases q with k | ⟨⟨i, inp⟩ | a⟩
    · exact OracleComp.QueriesSatisfy.query (by simp)
    · fin_cases i
      · cases inp
        all_goals exact OracleComp.QueriesSatisfy.query (by simp)
      · cases inp with
        | poll => exact OracleComp.QueriesSatisfy.query (by simpa using hq.1)
        | _ => exact OracleComp.QueriesSatisfy.query (by simp [mapClientEvalInput])
    · exact OracleComp.QueriesSatisfy.query (by simp)

private abbrev OPRFTableKey := Option (List Bool) × List Bool
private abbrev OPRFROSpec := RandomOracle.ROSpec OPRFTableKey ℕ

private structure OPRFCtrl (Param : Type) where
  param : Param
  serverCorrupt : Bool
  allowed : ℕ
  used : ℕ
  pending : Option (List Bool)

private def toCtrl {Param : Type} (s : OPRFState Param) : OPRFCtrl Param :=
  ⟨s.param, s.serverCorrupt, s.allowed, s.used, s.pending⟩

private def toROState {Param : Type} (s : OPRFState Param) :
    OPRFCtrl Param × Oracle.Table OPRFTableKey ℕ :=
  (toCtrl s, Oracle.Table.ofList s.table)

private def eraseCtrl {Param : Type} (c : OPRFCtrl Param) : OPRFCtrl Param :=
  { c with pending := c.pending.map fun _ => [] }

private def oprfStepIn {Param : Type} (keep : Bool) (i : Fin 2) (x : OPRFInput)
    (c : OPRFCtrl Param) : ProbOracleComp OPRFROSpec (Option (OPRFOutput Param) × OPRFCtrl Param) :=
  if i = 0 then
    match x with
    | .params => pure (some (.params c.param), c)
    | .allow => pure (none, { c with allowed := c.allowed + 1 })
    | .serverEval inp =>
      (fun y => (some (.value y), c)) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get (none, inp))
    | .eval _ | .poll => pure (none, c)
  else
    match x with
    | .params => pure (some (.params c.param), c)
    | .eval inp =>
      match c.pending with
      | none => pure (none, { c with pending := some (if keep then inp else []) })
      | some _ => pure (none, c)
    | .poll | .serverEval _ | .allow => pure (none, c)

private def oprfStepBack {Param : Type} (q : OPRFBackQ) (c : OPRFCtrl Param) :
    ProbOracleComp OPRFROSpec (OPRFBackR Param × OPRFCtrl Param) :=
  let stR (pend : Bool) : OPRFBackR Param :=
    .status { param := c.param, allowed := c.allowed, pending := pend }
  match q with
  | .status => pure (stR c.pending.isSome, c)
  | .deliver tag =>
    match c.pending with
    | none => pure (stR false, c)
    | some inp =>
      if c.serverCorrupt then
        (fun _ => (stR false, { c with pending := none })) <$>
          ProbOracleComp.query (RandomOracle.ROQuery.sample (some (tag.getD []), inp))
      else if c.used < c.allowed then
        (fun _ => (stR false, { c with pending := none, used := c.used + 1 })) <$>
          ProbOracleComp.query (RandomOracle.ROQuery.sample (none, inp))
      else pure (stR true, c)
  | .offlineEval tag inp =>
    if c.serverCorrupt then
      (fun y => (.evalResult (some y), c)) <$>
        ProbOracleComp.query (RandomOracle.ROQuery.get (some tag, inp))
    else pure (.evalResult none, c)

private def routedPkg {Param : Type} (C : Finset (Fin 2)) (keep : Bool) :
    OraclePkg OPRFROSpec
      (fun _ : RoutedNetQ 2 OPRFInput OPRFBackQ =>
        RoutedNetR (OPRFOutput Param) (OPRFBackR Param))
      (OPRFCtrl Param) where
  handle
    | .inl (i, x), c =>
      if i ∈ C then (fun p => (.inl p.1, p.2)) <$> oprfStepIn keep i x c
      else pure (.inl none, c)
    | .inr bq, c => (fun p => (.inr p.1, p.2)) <$> oprfStepBack bq c

private def execPkg {Param AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (keep : Bool) :
    OraclePkg OPRFROSpec (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR)
      ((A κ C).State × OPRFCtrl Param) where
  handle
    | .inl (i, x), (sA, c) =>
      if i ∈ C then pure (none, (sA, c))
      else (fun p => (p.1, (sA, p.2))) <$> oprfStepIn keep i x c
    | .inr qA, (sA, c) =>
      (fun ((r, sA'), c') => (r, (sA', c'))) <$>
        (routedPkg C keep).simulate (((A κ C).handle qA).run sA) c

private theorem run_routedPkg {Param : Type} (C : Finset (Fin 2)) (keep : Bool)
    (q : RoutedNetQ 2 OPRFInput OPRFBackQ) (c : OPRFCtrl Param) :
    ((routedPkg C keep).handle q).run c = (routedPkg C keep).handle q c := rfl

private theorem run_execPkg {Param AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (keep : Bool)
    (q : (Fin 2 × OPRFInput) ⊕ AdvQ) (st : (A κ C).State × OPRFCtrl Param) :
    ((execPkg A κ C keep).handle q).run st = (execPkg A κ C keep).handle q st := rfl

private theorem evalTable_map_roLazy {Param α : Type} (outBits : ℕ → ℕ)
    (key : OPRFTableKey) (s : OPRFState Param)
    (f : ℕ → OPRFState Param → α) (g : ℕ → OPRFState Param → OPRFState Param)
    (hf : ∀ y tab', f y { s with table := tab' } = f y s)
    (hg : ∀ y tab', toROState (g y { s with table := tab' }) = (toCtrl s, .ofList tab')) :
    (fun (r, s') => (r, toROState s')) <$>
        (evalTable outBits key s >>= fun r => pure (f r.1 r.2, g r.1 r.2)) =
      (fun (y, tab') => (f y s, (toCtrl s, tab'))) <$>
        (RandomOracle.roLazy (fun _ => dyadicSample outBits s.secParam) (.get key)).run
          (Oracle.Table.ofList s.table) := by
  rw [← RandomOracle.map_memoize_eq_roLazy_get]
  have hev : evalTable outBits key s =
      (memoize (fun _ => dyadicSample outBits s.secParam) key).run s.table >>=
        fun (v, c') => pure (v, { s with table := c' }) := by
    change (((memoize (fun _ => dyadicSample outBits s.secParam) key).run s.table >>=
        fun (v, c') => pure (v, ({ secParam := s.secParam, cache := c' } :
          RandomOracleState OPRFTableKey ℕ))) >>=
        fun (v, ro') => pure (v, { s with table := ro'.cache })) = _
    simp only [bind_assoc, pure_bind]
  rw [hev]
  simp only [bind_assoc, pure_bind, map_bind, map_pure, Functor.map_map, hf, hg]
  exact bind_pure_comp _ _

private theorem foprfOnInput_map_eager {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (i : Fin 2) (x : OPRFInput) (s : OPRFState Param) (hsec : s.secParam = κ)
    (hi : i = 1 → x ≠ .poll ∧ s.clientCorrupt = false) :
    (fun (r, s') => (r, toROState s')) <$> foprfOnInput outBits i x s =
      (fun ((r, c'), t') => (r, (c', t'))) <$>
        ((oprfStepIn true i x (toCtrl s)).runState
          (RandomOracle.roEager fun _ => dyadicSample outBits κ)).run
          (Oracle.Table.ofList s.table) := by
  by_cases hi0 : i = 0
  · subst hi0
    cases x with
    | serverEval inp =>
      simpa only [foprfOnInput, ↓reduceIte, oprfStepIn, ProbOracleComp.runState_map,
        ProbOracleComp.runState_query, StateT.run_map, RandomOracle.roEager_get, Functor.map_map,
        Function.comp_def, hsec] using
        evalTable_map_roLazy (α := Option (OPRFOutput Param)) outBits (none, inp) s
          (fun y _ => some (.value y)) (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    | _ => simp [foprfOnInput, oprfStepIn, toROState, toCtrl]
  · obtain rfl : i = 1 := by omega
    rcases hi rfl with ⟨hnp, hcc⟩
    cases x with
    | poll => exact absurd rfl hnp
    | eval inp =>
      cases hp : s.pending <;>
        simp [foprfOnInput, oprfStepIn, toROState, toCtrl, hcc, hp]
    | _ => simp [foprfOnInput, oprfStepIn, toROState, toCtrl]

private theorem foprfOnBackdoor_map_eager {Param : Type} (outBits : ℕ → ℕ) (κ : ℕ)
    (q : OPRFBackQ) (s : OPRFState Param) (hsec : s.secParam = κ) :
    (fun (r, s') => (r, toROState s')) <$> foprfOnBackdoor outBits q s =
      (fun ((r, c'), t') => (r, (c', t'))) <$>
        ((oprfStepBack q (toCtrl s)).runState
          (RandomOracle.roEager fun _ => dyadicSample outBits κ)).run
          (Oracle.Table.ofList s.table) := by
  cases q with
  | status => simp [foprfOnBackdoor, oprfStepBack, OPRFState.toStatus, toROState, toCtrl]
  | deliver tag =>
    cases hp : s.pending with
    | none => simp [foprfOnBackdoor, oprfStepBack, OPRFState.toStatus, toROState, toCtrl, hp]
    | some inp =>
      dsimp only [foprfOnBackdoor, oprfStepBack, toCtrl]
      simp only [hp]
      split_ifs with hsc hlt
      · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
          RandomOracle.run_roEager_sample_eq_map_get, Functor.map_map, Function.comp_def,
          OPRFState.toStatus, Option.isSome_none, toCtrl, hsec] using
          evalTable_map_roLazy outBits (some (tag.getD []), inp) { s with pending := none }
            (fun _ s' => (OPRFBackR.status s'.toStatus : OPRFBackR Param))
            (fun y s' => { s' with ready := some y }) (fun _ _ => rfl) (fun _ _ => rfl)
      · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
          RandomOracle.run_roEager_sample_eq_map_get, Functor.map_map, Function.comp_def,
          OPRFState.toStatus, Option.isSome_none, toCtrl, hsec] using
          evalTable_map_roLazy outBits (none, inp) { s with pending := none, used := s.used + 1 }
            (fun _ s' => (OPRFBackR.status s'.toStatus : OPRFBackR Param))
            (fun y s' => { s' with ready := some y }) (fun _ _ => rfl) (fun _ _ => rfl)
      · simp [OPRFState.toStatus, toROState, toCtrl, hp]
  | offlineEval tag inp =>
    dsimp only [foprfOnBackdoor, oprfStepBack, toCtrl]
    split_ifs
    · simpa only [ProbOracleComp.runState_map, ProbOracleComp.runState_query, StateT.run_map,
        RandomOracle.roEager_get, Functor.map_map, Function.comp_def, toCtrl, hsec] using
        evalTable_map_roLazy outBits (some tag, inp) s
          (fun y _ => (OPRFBackR.evalResult (some y) : OPRFBackR Param))
          (fun _ s' => s') (fun _ _ => rfl) (fun _ _ => rfl)
    · simp [toROState, toCtrl]

private theorem idealNetOracle_foprf_secParam {Param : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 OPRFInput OPRFBackQ) (s : OPRFState Param) (hs : s.secParam = κ)
    (a : RoutedNetR (OPRFOutput Param) (OPRFBackR Param)) (s' : OPRFState Param)
    (hm : (a, s') ∈ (idealNetOracle (foprf gen outBits) C q s).support) : s'.secParam = κ := by
  have htab : ∀ (s₀ : OPRFState Param) key y (s₁ : OPRFState Param),
      s₀.secParam = κ → (s₀.serverCorrupt = false → key.1 = none) →
      (y, s₁) ∈ (evalTable outBits key s₀).eval.support → s₁.secParam = κ := by
    intro s₀ _ _ s₁ h₀ _ h
    rcases evalTable_mem_support outBits _ _ h with ⟨_, rfl⟩
    exact h₀
  rcases q with ⟨i, x⟩ | bq
  · have hm' := (Set.ext_iff.mp
      (congrArg PMF.support (idealNetOracle_inl (foprf gen outBits) C i x s)) (a, s')).mp hm
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.mem_support_map_iff] at hm'
      rcases hm' with ⟨⟨_, _⟩, h, heq⟩
      exact (Prod.mk.inj heq).2 ▸ foprfOnInput_inv outBits (·.secParam = κ) (fun _ h => h)
        (fun _ h _ => h) (fun _ _ _ h => h) htab i x s hs h
    · simp only [hi, ↓reduceIte, PMF.mem_support_pure_iff] at hm'
      exact (Prod.mk.inj hm').2 ▸ hs
  · have hm' := (Set.ext_iff.mp
      (congrArg PMF.support (idealNetOracle_inr (foprf gen outBits) C bq s)) (a, s')).mp hm
    rw [PMF.mem_support_map_iff] at hm'
    rcases hm' with ⟨⟨_, _⟩, h, heq⟩
    exact (Prod.mk.inj heq).2 ▸ foprfOnBackdoor_inv outBits (·.secParam = κ)
      (fun _ h _ => h) (fun _ _ _ h => h) htab bq s hs h

private theorem execMachine_foprf_step_eager {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C) (q : (Fin 2 × OPRFInput) ⊕ AdvQ)
    (st : (execMachine (foprf gen outBits).toProtocol A κ C).State)
    (hq : match q with | .inl (i, .poll) => i ≠ 1 | _ => True)
    (hinv : st.2.clientCorrupt = false ∧ st.2.secParam = κ) :
    (Machine.closeEval (((execMachine (foprf gen outBits).toProtocol A κ C).handle q).run st)).map
        (fun (a, st') => (a, ((st'.1, toCtrl st'.2), Oracle.Table.ofList st'.2.table))) =
      ProbComp.eval ((((execPkg A κ C true).link
        (RandomOracle.roEagerPkg fun _ => dyadicSample outBits κ)).toOracle q).run
        ((st.1, toCtrl st.2), Oracle.Table.ofList st.2.table)) := by
  let O := RandomOracle.roEager fun _ : OPRFTableKey => dyadicSample outBits κ
  rcases st with ⟨sA, sF⟩
  rw [OraclePkg.toOracle_link, OraclePkg.run_attach, run_execPkg]
  have hO : (RandomOracle.roEagerPkg fun _ => dyadicSample outBits κ).toOracle = O :=
    funext (RandomOracle.toOracle_roEagerPkg _)
  rw [hO]
  rcases q with ⟨i, x⟩ | qA
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inl (foprf gen outBits) A κ C i x (sA, sF))).trans ?_
    by_cases hi : i ∈ C
    · simp only [execPkg, hi, ↓reduceIte, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm]
      exact PMF.pure_map _ _
    · have hi' : i = 1 → x ≠ .poll ∧ sF.clientCorrupt = false := by
        rintro rfl
        exact ⟨fun hp => by subst hp; exact hq rfl, hinv.1⟩
      have hstep := congrArg (fun m => (ProbComp.eval m).map fun (r, c', t') => (r, ((sA, c'), t')))
        (foprfOnInput_map_eager outBits κ i x sF hinv.2 hi')
      simp only [execPkg, hi, ↓reduceIte, IdealFunctionality.toProtocol, foprf, toROState, O,
        ProbOracleComp.runState_map, StateT.run_map, pmf_norm] at hstep ⊢
      exact (PMF.map_comp _ _ _).trans hstep
  · refine (congrArg (PMF.map _)
      (closeEval_execMachine_ideal_inr (foprf gen outBits) A κ C qA sA sF)).trans ?_
    have hinner := ProbOracleComp.runWith_map_state_of_invariant
      (idealNetOracle (foprf gen outBits) C)
      (fun q' s' => ProbComp.eval ((routedPkg C true).attach O q' s'))
      toROState (·.secParam = κ) (idealNetOracle_foprf_secParam gen outBits C κ)
      (fun q' s' hs' => by
        change _ = ProbComp.eval (((routedPkg C true).attach O q').run (toROState s'))
        rw [OraclePkg.run_attach, run_routedPkg]
        rcases q' with ⟨i, x⟩ | bq
        · refine (congrArg (PMF.map _) (idealNetOracle_inl (foprf gen outBits) C i x s')).trans ?_
          by_cases hi : i ∈ C
          · have hs := congrArg (fun m => (ProbComp.eval m).map
              fun (r, p) => (Sum.inl (β := OPRFBackR Param) r, p))
              (foprfOnInput_map_eager outBits κ i x s' hs' fun h => False.elim (h1 (h ▸ hi)))
            simp only [routedPkg, hi, ↓reduceIte, foprf, toROState, O,
              ProbOracleComp.runState_map, StateT.run_map, pmf_norm] at hs ⊢
            exact hs
          · simp [routedPkg, hi, toROState, pmf_norm]
        · refine (congrArg (PMF.map _) (idealNetOracle_inr (foprf gen outBits) C bq s')).trans ?_
          have hs := congrArg (fun m => (ProbComp.eval m).map
            fun (r, p) => (Sum.inr (α := Option (OPRFOutput Param)) r, p))
            (foprfOnBackdoor_map_eager outBits κ bq s' hs')
          simp only [routedPkg, foprf, toROState, O, ProbOracleComp.runState_map, StateT.run_map,
            pmf_norm] at hs ⊢
          exact hs)
      (((A κ C).handle qA).run sA) sF hinv.2
    have houter := congrArg (PMF.map fun ((r, sA'), c', t') => (r, ((sA', c'), t'))) hinner
    simp only [execPkg, ProbOracleComp.runState_map, StateT.run_map, OraclePkg.runState_simulate,
      ProbOracleComp.eval_runState, toROState, pmf_norm] at houter ⊢
    exact (PMF.map_comp _ _ _).trans houter

private theorem oprfStep_lazy_erase {Param : Type} (dout : OPRFTableKey → ProbComp ℕ) :
    (∀ i x (c : OPRFCtrl Param) (t : Oracle.Table OPRFTableKey ℕ),
      (fun ((r, c'), t') => ((r, eraseCtrl c'), t')) <$>
          ((oprfStepIn true i x c).runState (RandomOracle.roLazy dout)).run t =
        ((oprfStepIn false i x (eraseCtrl c)).runState (RandomOracle.roLazy dout)).run t) ∧
    (∀ q (c : OPRFCtrl Param) (t : Oracle.Table OPRFTableKey ℕ),
      (fun ((r, c'), t') => ((r, eraseCtrl c'), t')) <$>
          ((oprfStepBack q c).runState (RandomOracle.roLazy dout)).run t =
        ((oprfStepBack q (eraseCtrl c)).runState (RandomOracle.roLazy dout)).run t) := by
  refine ⟨fun i x c t => ?_, fun q c t => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      cases x <;> simp [oprfStepIn, eraseCtrl, Functor.map_map]
    · cases x with
      | eval _ => cases hp : c.pending <;> simp [oprfStepIn, eraseCtrl, hi, hp]
      | _ => simp [oprfStepIn, eraseCtrl, hi]
  · cases q with
    | status => simp [oprfStepBack, eraseCtrl]
    | deliver _ =>
      cases hp : c.pending with
      | none => simp [oprfStepBack, eraseCtrl, hp]
      | some _ =>
        dsimp only [oprfStepBack, eraseCtrl]
        simp only [hp, Option.map_some]
        split_ifs <;> simp [hp]
    | offlineEval _ _ =>
      dsimp only [oprfStepBack, eraseCtrl]
      split_ifs <;> simp [Functor.map_map]

private theorem eval_execPkg_lazy_erase {Param AdvQ AdvR : Type}
    (dout : OPRFTableKey → ProbComp ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) Bool)
    (sA : (A κ C).State) (c₀ : OPRFCtrl Param) (t₀ : Oracle.Table OPRFTableKey ℕ) :
    (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((execPkg A κ C true).attach
          (RandomOracle.roLazy dout) q).run s)) prog ((sA, c₀), t₀)).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (((execPkg A κ C false).attach
          (RandomOracle.roLazy dout) q).run s)) prog ((sA, eraseCtrl c₀), t₀)).map Prod.fst := by
  let O := RandomOracle.roLazy dout
  obtain ⟨hIn, hBack⟩ := oprfStep_lazy_erase (Param := Param) dout
  refine ProbOracleComp.runWith_map_fst_of_represent _ _
    (fun ((sA', c), t) => ((sA', eraseCtrl c), t)) (fun q ⟨⟨sA', c⟩, t⟩ => ?_) prog ((sA, c₀), t₀)
  rw [OraclePkg.run_attach, OraclePkg.run_attach, run_execPkg, run_execPkg]
  rcases q with ⟨i, x⟩ | qA
  · by_cases hi : i ∈ C
    · simp [execPkg, hi, pmf_norm]
    · have hs := congrArg (fun m => (ProbComp.eval m).map fun ((r, c'), t') => (r, ((sA', c'), t')))
        (hIn i x c t)
      simpa [execPkg, hi, O, pmf_norm] using hs
  · have hinner := ProbOracleComp.runWith_map_state
      (fun q' s' => ProbComp.eval ((routedPkg C true).attach O q' s'))
      (fun q' s' => ProbComp.eval ((routedPkg C false).attach O q' s'))
      (fun (c', t') => (eraseCtrl c', t'))
      (fun q' ⟨c', t'⟩ => by
        change (ProbComp.eval (((routedPkg C true).attach O q').run (c', t'))).map _ =
          ProbComp.eval (((routedPkg C false).attach O q').run (eraseCtrl c', t'))
        rw [OraclePkg.run_attach, OraclePkg.run_attach, run_routedPkg, run_routedPkg]
        rcases q' with ⟨i, x⟩ | bq
        · by_cases hi : i ∈ C
          · have hs := congrArg (fun m => (ProbComp.eval m).map
              fun ((r, c''), t'') => (Sum.inl (β := OPRFBackR Param) r, (c'', t''))) (hIn i x c' t')
            simpa [routedPkg, hi, O, pmf_norm] using hs
          · simp [routedPkg, hi, pmf_norm]
        · have hs := congrArg (fun m => (ProbComp.eval m).map
            fun ((r, c''), t'') => (Sum.inr (α := Option (OPRFOutput Param)) r, (c'', t'')))
            (hBack bq c' t')
          simpa [routedPkg, O, pmf_norm] using hs)
      (((A κ C).handle qA).run sA') (c, t)
    have houter := congrArg (PMF.map fun ((r, sA''), c', t') => (r, ((sA'', c'), t'))) hinner
    simpa [execPkg, OraclePkg.runState_simulate, ProbOracleComp.eval_runState, O,
      pmf_norm] using houter

private theorem eval_exec_foprf_eq_lazy {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : OPRFAvoidsPoll (Z κ z)) :
    (exec (foprf gen outBits).toProtocol A C Z κ z).eval =
      (gen κ).eval.bind fun p =>
        ((A κ C).init.eval).bind fun sA =>
          (ProbOracleComp.runWith
            (fun q s => ProbComp.eval (((execPkg A κ C false).attach
              (RandomOracle.roLazy fun _ => dyadicSample outBits κ) q).run s))
            (Z κ z) ((sA, ⟨p, decide ((0 : Fin 2) ∈ C), 0, 0, none⟩), ∅)).map Prod.fst := by
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  let dout : OPRFTableKey → ProbComp ℕ := fun _ => dyadicSample outBits κ
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let sF₀ : Param → (A κ C).State → M.State := fun p' sA' => (sA', {
    secParam := κ, param := p', serverCorrupt := decide ((0 : Fin 2) ∈ C),
    clientCorrupt := decide ((1 : Fin 2) ∈ C) })
  have hinit : M.init.eval = (gen κ).eval.bind fun p' => ((A κ C).init).eval.bind fun sA' =>
      PMF.pure (sF₀ p' sA') := by
    dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, foprf]
    simp only [bind_assoc, pure_bind, pmf_norm]
    rfl
  rw [hinit]
  simp only [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sA => ?_))
  rw [PMF.pure_bind, Machine.closeEval_runFrom]
  let c₀ : OPRFCtrl Param := ⟨p, decide ((0 : Fin 2) ∈ C), 0, 0, none⟩
  have hE := ProbOracleComp.runWith_map_fst_simulation_of_queries
    (fun q t => Machine.closeEval ((M.handle q).run t))
    (fun q s => ProbComp.eval (((execPkg A κ C true).link
      (RandomOracle.roEagerPkg dout)).toOracle q |>.run s))
    (fun st => PMF.pure ((st.1, toCtrl st.2), Oracle.Table.ofList st.2.table))
    (fun q => match q with | .inl (i, .poll) => i ≠ 1 | _ => True)
    (fun st => st.2.clientCorrupt = false ∧ st.2.secParam = κ)
    (fun q st _ hinv _ _ hm => execMachine_foprf_inv gen outBits A κ C
      (fun s => s.clientCorrupt = false ∧ s.secParam = κ) (fun _ h => h) (fun _ h _ => h)
      (fun _ _ _ h => h) (fun _ _ h => h) (ProbOracleComp.query q) hinv
      (by simpa only [Machine.runFrom_query] using hm))
    (fun q st hq hinv => by
      simpa only [pmf_norm, PMF.map] using
        execMachine_foprf_step_eager gen outBits A κ C h1 q st hq hinv)
    (Z κ z) (sF₀ p sA) hZ ⟨decide_eq_false h1, rfl⟩
  simp only [pmf_norm, toCtrl, Oracle.Table.ofList_nil, sF₀] at hE
  have hEL := RandomOracle.eval_link_roEagerPkg_eq_roLazyPkg dout (execPkg A κ C true)
    (Z κ z) (sA, c₀) ∅
  simp only [ProbComp.eval_map, ProbOracleComp.eval_runState] at hEL
  have hL : ((execPkg A κ C true).link (RandomOracle.roLazyPkg dout)).toOracle =
      (execPkg A κ C true).attach (RandomOracle.roLazy dout) :=
    funext fun q => by rw [OraclePkg.toOracle_link, funext (RandomOracle.toOracle_roLazyPkg dout)]
  rw [hL] at hEL
  exact hE.trans (hEL.trans (eval_execPkg_lazy_erase dout A κ C (Z κ z) sA c₀ ∅))

private theorem runWith_mapClientEvalEnv_eq {Param AdvQ AdvR S : Type}
    (o : (q : Fin 2 × OPRFInput ⊕ AdvQ) →
      StateT S PMF (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR q))
    (f : List Bool → List Bool)
    (ho : ∀ inp st, o (.inl (1, mapClientEvalInput f inp)) st = o (.inl (1, inp)) st)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool) (st : S) :
    ProbOracleComp.runWith o (mapClientEvalEnv f Z κ z) st =
      ProbOracleComp.runWith o (Z κ z) st := by
  dsimp only [mapClientEvalEnv]
  rw [ProbOracleComp.runWith_interpret_sumHandler]
  refine congrArg (fun o' => ProbOracleComp.runWith o' (Z κ z) st)
    (funext fun q => funext fun s => ?_)
  rcases q with ⟨i, inp⟩ | qA
  · fin_cases i
    · exact ProbOracleComp.runWith_query o (.inl (0, inp)) s
    · change ProbOracleComp.runWith o
        (ProbOracleComp.query (.inl (1, mapClientEvalInput f inp))) s = o (.inl (1, inp)) s
      rw [ProbOracleComp.runWith_query]
      exact ho inp s
  · exact ProbOracleComp.runWith_query o (.inr qA) s

/-- **Exact UC execution invariance under client-`1` input rewriting:** for any corruption set `C`,
even if server `0 ∈ C`, every adversary `A` and environment `Z` produces the exact same execution
distribution under `mapClientEvalEnv f Z` and `Z` (when `1 ∉ C`, requires `OPRFAvoidsPoll (Z κ z)`;
when `1 ∈ C`, holds unconditionally because `.inl (1, _)` inputs are dropped). -/
theorem eval_exec_foprf_mapClientEvalEnv_eq {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (f : List Bool → List Bool)
    (Z : Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hZ : (1 : Fin 2) ∉ C → OPRFAvoidsPoll (Z κ z)) :
    (exec (foprf gen outBits).toProtocol A C (mapClientEvalEnv f Z) κ z).eval =
      (exec (foprf gen outBits).toProtocol A C Z κ z).eval := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval]
    refine congrArg (PMF.bind _) (funext fun st₀ => ?_)
    rw [Machine.closeEval_runFrom, Machine.closeEval_runFrom]
    refine congrArg (PMF.map Prod.fst)
      (runWith_mapClientEvalEnv_eq _ f (fun inp ⟨sA, sF⟩ => ?_) Z κ z st₀)
    exact (closeEval_execMachine_ideal_inl_of_mem (foprf gen outBits) A κ h1
        (mapClientEvalInput f inp) (sA, sF)).trans
      (closeEval_execMachine_ideal_inl_of_mem (foprf gen outBits) A κ h1 inp (sA, sF)).symm
  · rw [eval_exec_foprf_eq_lazy gen outBits A C h1 (mapClientEvalEnv f Z) κ z
        (mapClientEvalEnv_avoidsPoll f Z κ z (hZ h1)),
      eval_exec_foprf_eq_lazy gen outBits A C h1 Z κ z (hZ h1)]
    refine congrArg (PMF.bind _) (funext fun p => congrArg (PMF.bind _) (funext fun sA => ?_))
    congr 1
    exact runWith_mapClientEvalEnv_eq _ f
      (fun inp ⟨⟨_, _⟩, _⟩ => by
        rw [OraclePkg.run_attach, OraclePkg.run_attach, run_execPkg, run_execPkg]
        cases inp <;> simp [mapClientEvalInput, execPkg, h1, oprfStepIn])
      Z κ z _

/-- **Unconditional `0`-error concrete client-input privacy:** for any corruption set `C`,
adversary `A`, input rewrite `f`, and `{Resource : Type*}` / `Within` ensuring `OPRFAvoidsPoll`
when `1 ∉ C`, `mapClientEvalEnv f Z` and `Z` are `Game.IndistinguishableWithin` with error `0`. -/
theorem foprf_clientPrivacy_indistinguishableWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (f : List Bool → List Bool) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 OPRFInput (OPRFOutput Param) AdvQ AdvR → Prop)
    (hNoPoll : (1 : Fin 2) ∉ C → ∀ κ r Z, Within κ r Z → OPRFAvoidsPoll (Z κ z)) :
    Game.IndistinguishableWithin
      (fun Z κ' => (exec (foprf gen outBits).toProtocol A C (mapClientEvalEnv f Z) κ' z).eval)
      (fun Z κ' => (exec (foprf gen outBits).toProtocol A C Z κ' z).eval)
      Within (fun _ _ => 0) :=
  fun κ r Z hW => by
    dsimp only
    rw [eval_exec_foprf_mapClientEvalEnv_eq gen outBits A C f Z κ z (fun h1 => hNoPoll h1 κ r Z hW),
      Game.advantage_self]

/-! ### 3. Unconditional `(2 ^ outBits κ)⁻¹` guessing bound and `0`-query witness -/

/-- Adaptive unqueried-input guessing game over `foprf gen outBits`: runs `adv κ z` against
`execMachine (foprf gen outBits).toProtocol A κ C` to output `(x, y)`, rejects if `(none, x)` was
already evaluated in `st₁.2.table`, and otherwise evaluates `evalTable outBits (none, x) st₁.2` and
wins iff the output equals `y`. -/
@[expose] noncomputable def oprfFreshGuessGame {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (adv : ℕ → List Bool → ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR)
      (List Bool × ℕ))
    (κ : ℕ) : Game :=
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  (Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    let ((x, y), st₁) ← M.runFrom (adv κ z) st₀
    match st₁.2.table.lookup (none, x) with
    | some _ => return false
    | none =>
      let (v, _) ← ProbOracleComp.sample (evalTable outBits (none, x) st₁.2)
      return decide (v = y)).eval

/-- **Unconditional unqueried-output guessing bound:** no environment/adversary pair `(adv, A)`
predicts a fresh `(none, x)` evaluation of `foprf gen outBits` with probability exceeding
`((2 : ℝ≥0) ^ outBits κ)⁻¹`, across arbitrary `{Resource : Type*}` and `Within`. -/
theorem foprf_freshGuess_succWithin {Param AdvQ AdvR : Type} {Resource : Type*}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → (ℕ → List Bool →
      ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR) (List Bool × ℕ)) → Prop) :
    Game.SuccWithin (oprfFreshGuessGame gen outBits A C z) Within
      (fun κ _ => ((2 : ℝ≥0) ^ outBits κ)⁻¹) := by
  intro κ _ adv _
  let M := execMachine (foprf gen outBits).toProtocol A κ C
  let stage1 : ProbComp ((List Bool × ℕ) × M.State) := Machine.closeProgram do
    let st₀ ← ProbOracleComp.sample M.init
    M.runFrom (adv κ z) st₀
  let stage2 : ((List Bool × ℕ) × M.State) → Game := fun ((x, y), (_, sF)) =>
    match sF.table.lookup (none, x) with
    | some _ => PMF.pure false
    | none => ProbComp.eval ((evalTable outBits (none, x) sF).bind
        fun r => pure (decide (r.1 = y)))
  have hgame : oprfFreshGuessGame gen outBits A C z adv κ = stage1.eval.bind stage2 := by
    dsimp only [oprfFreshGuessGame, stage1]
    simp only [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun st₀ =>
      congrArg (PMF.bind _) (funext fun ⟨⟨x, y⟩, ⟨_, sF⟩⟩ => ?_))
    cases hlu : sF.table.lookup (none, x)
    · simp [stage2, hlu, PFunctor.FreeM.bind_eq_bind]
    · simp [stage2, hlu, ProbComp.eval_pure, Machine.closeProgram_pure]
  rw [hgame]
  refine Game.succProbability_bind_le_of_support stage1.eval stage2 fun ⟨⟨x, y⟩, ⟨sA, sF⟩⟩ hx => ?_
  simp only [stage1, Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hx
  rcases hx with ⟨st₀, hst₀, hx'⟩
  have ⟨hsec₀, _⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
  have hsec₁ : sF.secParam = κ :=
    execMachine_foprf_inv gen outBits A κ C (fun s' => s'.secParam = κ)
      (fun _ h => h) (fun _ h _ => h) (fun _ _ _ h => h) (fun _ _ h => h)
      (adv κ z) hsec₀ hx'
  dsimp only [stage2]
  cases hmiss : sF.table.lookup (none, x) with
  | some _ => simp [Game.succProbability]
  | none =>
    simp only [evalTable, evalRandomOracleOn, evalRandomOracle, StateT.run, hsec₁,
      memoize_of_none _ _ _ hmiss, bind_assoc, pure_bind, PFunctor.FreeM.bind_eq_bind,
      Game.succProbability, pmf_norm]
    rw [Probability.PMF.bind_pure_decide_eq_apply_true']
    rw [← ENNReal.coe_le_coe]
    refine ENNReal.coe_toNNReal_le_self.trans ((eval_dyadicSample_le outBits κ y).trans_eq ?_)
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- Constant zero-guess environment (`0` queries) guessing `(x₀, 0)`. -/
@[expose] def oprfZeroGuessEnv {Param AdvQ AdvR : Type} (x₀ : List Bool) :
    ℕ → List Bool → ProbOracleComp (execSpec 2 OPRFInput (OPRFOutput Param) AdvQ AdvR)
      (List Bool × ℕ) :=
  fun _ _ => pure (x₀, 0)

/-- `oprfZeroGuessEnv` uses `0` oracle queries. -/
theorem oprfZeroGuessEnv_isQueryBounded {Param AdvQ AdvR : Type} (x₀ : List Bool) (κ : ℕ)
    (z : List Bool) :
    (oprfZeroGuessEnv (Param := Param) (AdvQ := AdvQ) (AdvR := AdvR) x₀ κ z).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `oprfZeroGuessEnv` attains `((2 : ℝ≥0) ^ outBits κ)⁻¹` exactly in `oprfFreshGuessGame`,
matching `foprf_freshGuess_succWithin` tightly (compose with `Game.SuccWithin.not_of_lt`). -/
theorem succProbability_oprfZeroGuessEnv_foprf {Param AdvQ AdvR : Type}
    (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (A : ExecAdversary 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) AdvQ AdvR)
    (C : Finset (Fin 2)) (z x₀ : List Bool) (κ : ℕ) :
    Game.succProbability
      (oprfFreshGuessGame gen outBits A C z (oprfZeroGuessEnv x₀) κ) =
        ((2 : ℝ≥0) ^ outBits κ)⁻¹ := by
  have hgame :
      oprfFreshGuessGame gen outBits A C z (oprfZeroGuessEnv x₀) κ =
        ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
    dsimp only [oprfFreshGuessGame, oprfZeroGuessEnv]
    rw [Machine.closeProgram_bind, Machine.closeProgram_sample, ProbComp.eval_bind]
    have hinit :
        ((execMachine (foprf gen outBits).toProtocol A κ C).init.eval).bind (fun st₀ =>
          ProbComp.eval (Machine.closeProgram (do
            let ((x, y), st₁) ←
              (execMachine (foprf gen outBits).toProtocol A κ C).runFrom (pure (x₀, 0)) st₀
            match st₁.2.table.lookup (none, x) with
            | some _ => return false
            | none =>
              let (v, _) ← ProbOracleComp.sample (evalTable outBits (none, x) st₁.2)
              return decide (v = y)))) =
          ((execMachine (foprf gen outBits).toProtocol A κ C).init.eval).bind fun _ =>
            ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) := by
      refine PMF.bind_congr_on_support _ _ _ fun st₀ hst₀ => ?_
      have ⟨hsec0, _, _, htab0⟩ := mem_support_execMachine_foprf_init gen outBits A κ C hst₀
      simp only [Machine.runFrom_pure, pure_bind, htab0, List.lookup_nil, evalTable,
        evalRandomOracleOn, evalRandomOracle, StateT.run, hsec0, memoize_nil, bind_assoc,
        Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_pure,
        ProbComp.eval_bind,
        PFunctor.FreeM.bind_eq_bind]
    rw [hinit, PMF.bind_const]
  rw [hgame]
  have happly : ProbComp.eval ((dyadicSample outBits κ).bind fun v => pure (decide (v = 0))) true =
      (dyadicSample outBits κ).eval 0 := by
    rw [PFunctor.FreeM.bind_eq_bind, ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    exact Probability.PMF.bind_pure_decide_eq_apply_true' _ 0
  have hle := eval_dyadicSample_apply outBits κ 0
  have hpos : 0 < 2 ^ outBits κ := Nat.two_pow_pos (outBits κ)
  simp only [hpos, ↓reduceIte] at hle
  have hinv : ((2 : ℝ≥0∞) ^ outBits κ)⁻¹ = (((2 : ℝ≥0) ^ outBits κ)⁻¹ : ℝ≥0) := by
    rw [ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [Game.succProbability, happly, hle, hinv, ENNReal.toNNReal_coe]

end Cslib.Crypto.Protocols.UC.OPRF
