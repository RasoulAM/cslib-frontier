/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard.Tables
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleVitH.BavcCompleteness
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.UntilBad.AsymmetricTwoCost
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith

/-!
# Prefix-Unpredictable Zero Knowledge (Definition 6) and VitH Building Blocks

While `BavcCompleteness.lean` proves the concrete `FAEST-EM-128f` BAVC completeness bound, this
module formalizes Definition 6 (`SeparatedPV`, `PrefixSim`, `PrefixHit`,
`SatisfiesPrefixUnpredictableZK`) and algebraic/adaptive building blocks toward Theorem 3 of
[Katz2026MOLE] (Section 4.6.1). Full FAEST v3 VOLE-in-the-Head Theorem 3 (wiring a concrete
prover/simulator and composing all five hybrids into `SatisfiesPrefixUnpredictableZK`) remains
open under https://github.com/cslib-community/cslib-frontier/issues/24661.

## Main definitions

* `ProveOracleSpec`, `ROSpec`, `PVSpec`, `pvProveCost`, `pvROCost`: separated proving-oracle and
  random-oracle specifications and query-cost indicators.
* `SeparatedPV`, `liftProveComp`, `liftROComp`, `liftProbToPV`, `SeparatedPV.runRounds`,
  `SeparatedPV.toProgram`: Definition 6 cleanly separated stateful `(P, V)` interaction where `P`
  queries only `OProve` and `V` queries only `H`/`Sim_H`.
* `PrefixSim`, `IdealPVState`, `PrefixHit`, `realPVHandler`, `idealPVHandler`, `realPVGame`,
  `idealPVFull`, `idealPVGame`, `idealPVHitProb`, `SatisfiesPrefixUnpredictableZK`: Definition 6
  witness-free simulator, real/ideal games, prefix-hit event, and concrete `(qP, qH, ε_zk)`
  prefix-unpredictable ZK predicate.
* `StoredProofRecord`, `simH05Guess`, `AdaptiveGateState`: `H_05` prefix-guess logger recording
  `(i, Z + L'_e + d_pre)` solely when `Z ≠ L'_e`, and named dual-flag state for the adaptive
  `H_05` private-gate coupling step.
* `qsTopDownMap`: QuickSilver top-down mask map `(a_0, ..., a_{D-2}) ↦ (A_1, ..., A_{D-1})`.
* `epsSeed`, `epsFresh`, `epsTree`, `epsZkBound`: concrete Theorem 3 error terms.

## Main results

* `SeparatedPV.advantage_le_of_prefixUnpredictableZK`, `idealPVHandler_guesses_length_le`:
  automatic channel-separated query budgets for `SeparatedPV.toProgram`, Definition 6 advantage
  application, and `|L| ≤ q_H` guess-list bound.
* `simH05Guess_activeLabel_eq_none`, `simH05Guess_complementary_eq_wPre`,
  `guess_eq_iff_eq_candidateLabel`: zero logging on verifier-reconstructed active gate labels,
  exact prefix recovery on complementary private gate labels, and bridge to
  `CRTHazard.candidateLabel`.
* `uniform_interVector_d_corr`, `uniform_gateCorr`, `kosVerifierTag_eq_proverTag`,
  `uniform_qsTopDown`, `qsReconstructA0_eq`: zero-loss algebraic uniformity bijections and
  Equation (2)/(4) verifier reconstruction identities over arbitrary characteristic-2 rings.
* `marked_tree_nodes_le`, `hop_crtGateHash_adaptive_le`, `epsZkBound_em128f_le`: marked-tree
  node bound `J + τ ≤ T + 2τ - 1`, adaptive CRT gate-hash bad-event step (generalizing
  `CRTDecoupling` `G8 -> G8.5`), and pure numeric `FAEST-EM-128f` specialization of `epsZkBound`.

## Scope and model boundaries

* **Concrete query-bounded classical-ROM building blocks**: security definitions and probabilistic
  steps are stated as finite `ProbOracleComp` / `PMF` inequalities in the classical random-oracle
  model without asymptotic PPT/Word-RAM runtime certificates.
* **Open end-to-end Theorem 3**: this module does not wire a byte-level SHAKE/AES FAEST v3 prover
  or prove `SatisfiesPrefixUnpredictableZK` for the full FAEST v3 VitH scheme (tracked in
  https://github.com/cslib-community/cslib-frontier/issues/24661).

## References

* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE], Definition 6 and
  Section 4.6.1.
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], CRT VOLE masks,
  KOS consistency, and QuickSilver polynomial checks.
* [A. Flamini et al., *Issuer-Hiding BBS-Based Anonymous Credentials without Policy
  Keys*][FlaminiEtAl2026], background issuer-hiding anonymous credentials context.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026], anonymous credential context.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto Cslib.OracleComp Cslib.Probability
open Cslib.Crypto.FAEST Cslib.Crypto.AnonymousToken.CRTHazard
open scoped BigOperators ENNReal

/-! ### 1. Definition 6: Separated `(P, V)` Prefix-Unpredictable Zero Knowledge -/

section Definition6

/-- Proving oracle specification `OProve(x, (w_pre, w_suf)) ↦ Option Proof`. -/
abbrev ProveOracleSpec (Stmt WitPre WitSuf Proof : Type) :
    OracleSpec (Stmt × (WitPre × WitSuf)) :=
  fun _ => Option Proof

/-- Random-oracle specification `H(q) ↦ ROResp q`. -/
abbrev ROSpec (ROQuery : Type) (ROResp : ROQuery → Type) : OracleSpec ROQuery :=
  ROResp

/-- Combined oracle specification for the `(P, V)` experiment: `OProve` on the left, `H` on the
right. -/
abbrev PVSpec (Stmt WitPre WitSuf Proof ROQuery : Type) (ROResp : ROQuery → Type) :=
  ProveOracleSpec Stmt WitPre WitSuf Proof ⊕ₒ ROSpec ROQuery ROResp

/-- Cost indicator charging `1` per `OProve` query (`0` on `H` queries). -/
@[expose] def pvProveCost {Stmt WitPre WitSuf ROQuery : Type} :
    (Stmt × (WitPre × WitSuf)) ⊕ ROQuery → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Cost indicator charging `1` per `H` query (`0` on `OProve` queries). -/
@[expose] def pvROCost {Stmt WitPre WitSuf ROQuery : Type} :
    (Stmt × (WitPre × WitSuf)) ⊕ ROQuery → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Cleanly separated stateful `(P, V)` pair for Definition 6: `P` queries only `OProve` (never
direct `H`) while `V` queries only `H`/`Sim_H` (never `OProve`), exchanging arbitrary messages
over `rounds` interactive rounds before `V` outputs a decision bit. -/
structure SeparatedPV (Stmt WitPre WitSuf Proof ROQuery : Type) (ROResp : ROQuery → Type)
    (StP StV MsgPV MsgVP : Type) where
  /-- Initial private state of `P`. -/
  initP : ProbComp StP
  /-- Initial private state of `V`. -/
  initV : ProbComp StV
  /-- Number of interactive rounds between `P` and `V`. -/
  rounds : ℕ
  /-- Prover round `r`: accesses only `OProve`, takes previous verifier message, outputs next
  prover state and message to `V`. -/
  stepP : Fin rounds → StP → Option MsgVP →
    ProbOracleComp (ProveOracleSpec Stmt WitPre WitSuf Proof) (StP × MsgPV)
  /-- Verifier round `r`: accesses only `H`, takes prover message, outputs next verifier state
  and reply to `P`. -/
  stepV : Fin rounds → StV → MsgPV →
    ProbOracleComp (ROSpec ROQuery ROResp) (StV × MsgVP)
  /-- Verifier finalization: accesses only `H`, outputs final bit `b' : Bool`. -/
  finishV : StV → ProbOracleComp (ROSpec ROQuery ROResp) Bool

/-- Lift a prover-side `ProveOracleComp` into `PVSpec` (using only the `.inl` `OProve` channel). -/
@[expose] def liftProveComp {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type}
    (prog : ProbOracleComp (ProveOracleSpec Stmt WitPre WitSuf Proof) α) :
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun m => OracleComp.query (.inl m))
      (fun q => OracleComp.query (.inr (.inl q)))) prog

/-- Lift a verifier-side `ROComp` into `PVSpec` (using only the `.inr` `H` channel). -/
@[expose] def liftROComp {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type}
    (prog : ProbOracleComp (ROSpec ROQuery ROResp) α) :
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun m => OracleComp.query (.inl m))
      (fun q => OracleComp.query (.inr (.inr q)))) prog

/-- Lift a pure `ProbComp` into `PVSpec` (making zero external oracle queries). -/
@[expose] def liftProbToPV {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type} (prog : ProbComp α) :
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) α :=
  OracleComp.liftLeft prog

/-- Execute rounds `0 .. k - 1` of a `SeparatedPV` interaction inside `PVSpec`. -/
@[expose] def SeparatedPV.runRounds {Stmt WitPre WitSuf Proof ROQuery : Type}
    {ROResp : ROQuery → Type} {StP StV MsgPV MsgVP : Type}
    (pv : SeparatedPV Stmt WitPre WitSuf Proof ROQuery ROResp StP StV MsgPV MsgVP) :
    (k : ℕ) → k ≤ pv.rounds → StP → StV → Option MsgVP →
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) (StP × StV × Option MsgVP)
  | 0, _, stP, stV, lastMsg => pure (stP, stV, lastMsg)
  | k + 1, hk, stP, stV, lastMsg => do
    let (stP₁, stV₁, msg₁) ← pv.runRounds k (Nat.le_of_lt hk) stP stV lastMsg
    let (stP₂, mPV) ← liftProveComp (pv.stepP ⟨k, hk⟩ stP₁ msg₁)
    let (stV₂, mVP) ← liftROComp (pv.stepV ⟨k, hk⟩ stV₁ mPV)
    return (stP₂, stV₂, some mVP)

/-- Compile a cleanly separated `(P, V)` pair into a single `PVSpec` program outputting `V`'s
decision bit `b' : Bool`. -/
@[expose] def SeparatedPV.toProgram {Stmt WitPre WitSuf Proof ROQuery : Type}
    {ROResp : ROQuery → Type} {StP StV MsgPV MsgVP : Type}
    (pv : SeparatedPV Stmt WitPre WitSuf Proof ROQuery ROResp StP StV MsgPV MsgVP) :
    ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool := do
  let stP ← liftProbToPV pv.initP
  let stV ← liftProbToPV pv.initV
  let (_, stVEnd, _) ← pv.runRounds pv.rounds le_rfl stP stV none
  liftROComp (pv.finishV stVEnd)

/-- Stateful zero-knowledge simulator `Sim = (SimH, SimP)` for Definition 6:
`simP` sees only `x : Stmt` (never the witness `w`); `simH` answers `V`'s `H` queries and
optionally emits at most one prefix guess `(i, wHat)` to be added to `L`. -/
structure PrefixSim (Stmt WitPre Proof ROQuery : Type) (ROResp : ROQuery → Type)
    (SimState : Type) where
  /-- Initial simulator state. -/
  init : SimState
  /-- Witness-free proof simulator `Sim_P(x)`. -/
  simP : Stmt → StateT SimState PMF (Option Proof)
  /-- Random-oracle simulator `Sim_H(q)` emitting an answer and at most one guess `(i, wHat)`. -/
  simH : (q : ROQuery) → StateT SimState PMF (ROResp q × Option (ℕ × WitPre))

/-- Definition 6 prefix-hit event: `L` contains a pair `(i, wHat)` matching the 128-bit prefix
`w_pre^(i)` of the `i`-th valid proving query (0-indexed). -/
@[expose] def PrefixHit {WitPre : Type} (validPrefixes : List WitPre)
    (L : List (ℕ × WitPre)) : Prop :=
  ∃ g ∈ L, validPrefixes[g.1]? = some g.2

/-- Real-world handler for Definition 6: valid `OProve(x, w)` queries invoke `prove x w` over the
shared RO state `ROState`, invalid queries return `none`, and `V`'s `H` queries invoke `ro`. -/
@[expose] noncomputable def realPVHandler {Stmt WitPre WitSuf Proof ROQuery ROState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (prove : Stmt → WitPre × WitSuf → StateT ROState PMF (Option Proof))
    (ro : (q : ROQuery) → StateT ROState PMF (ROResp q)) :
    (q : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery) →
      StateT ROState PMF (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp q)
  | .inl (x, w), s => if rel x w then prove x w s else PMF.pure (none, s)
  | .inr q, s => ro q s

/-- Ideal-world state tracking simulator state, chronological list of valid witness prefixes
(so index `i` is the `i`-th valid proving query), and the prefix-guess list `L`. -/
structure IdealPVState (SimState WitPre : Type) where
  /-- Internal simulator state. -/
  sim : SimState
  /-- Prefixes `w_pre^(i)` of valid proving queries in chronological order. -/
  validPrefixes : List WitPre
  /-- Prefix guesses `(i, wHat)` logged by `Sim_H`. -/
  guesses : List (ℕ × WitPre)

/-- Ideal-world handler for Definition 6: valid `OProve(x, w)` queries call `Sim.simP x` (never
passing `w` to `Sim`) and record `w.1` in `validPrefixes`; `V`'s `H` queries call `Sim.simH q`
and record at most one guess into `guesses`. -/
@[expose] noncomputable def idealPVHandler {Stmt WitPre WitSuf Proof ROQuery SimState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState) :
    (q : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery) →
      StateT (IdealPVState SimState WitPre) PMF
        (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp q)
  | .inl (x, w), st =>
    if rel x w then
      (sim.simP x st.sim).map fun (prf, sim') =>
        (prf, ⟨sim', st.validPrefixes ++ [w.1], st.guesses⟩)
    else PMF.pure (none, st)
  | .inr q, st =>
    (sim.simH q st.sim).map fun ((ans, guess?), sim') =>
      let guesses' := match guess? with
        | some g => g :: st.guesses
        | none => st.guesses
      (ans, ⟨sim', st.validPrefixes, guesses'⟩)

/-- Every `H`-query-bounded `(P, V)` program produces a guess list `L` of length at most `qH`. -/
theorem idealPVHandler_guesses_length_le {Stmt WitPre WitSuf Proof ROQuery SimState α : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState)
    {prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) α} {qH : ℕ}
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) pvROCost) prog qH)
    {a : α} {stEnd : IdealPVState SimState WitPre}
    (hmem : (a, stEnd) ∈ (ProbOracleComp.runWith (idealPVHandler rel sim) prog
      ⟨sim.init, [], []⟩).support) :
    stEnd.guesses.length ≤ qH := by
  have hle := ProbOracleComp.IsCostBounded.measure_runWith_le hqH
    (idealPVHandler rel sim) (fun st => st.guesses.length)
    (fun q st res st' hsupp => by
      cases q with
      | inl xw =>
        rcases xw with ⟨x, w⟩
        simp only [idealPVHandler, pvROCost] at hsupp ⊢
        split_ifs at hsupp
        · supp_cases hsupp
          simp
        · supp_cases hsupp
          simp
      | inr q =>
        simp only [idealPVHandler, pvROCost] at hsupp ⊢
        supp_cases hsupp with ⟨⟨⟨ans, g?⟩, sim'⟩, _, rfl, rfl⟩
        cases g? <;> simp) hmem
  simpa using hle

/-- Real-world game `Real_{P, V}` of Definition 6. -/
@[expose] noncomputable def realPVGame {Stmt WitPre WitSuf Proof ROQuery ROState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (prove : Stmt → WitPre × WitSuf → StateT ROState PMF (Option Proof))
    (ro : (q : ROQuery) → StateT ROState PMF (ROResp q))
    (initRO : ROState)
    (prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool) : Game :=
  (ProbOracleComp.runWith (realPVHandler rel prove ro) prog initRO).map Prod.fst

/-- Joint ideal-world execution `(b', stEnd)` of `Ideal_{P, V, Sim}`. -/
@[expose] noncomputable def idealPVFull {Stmt WitPre WitSuf Proof ROQuery SimState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState)
    (prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool) :
    PMF (Bool × IdealPVState SimState WitPre) :=
  ProbOracleComp.runWith (idealPVHandler rel sim) prog ⟨sim.init, [], []⟩

/-- Ideal-world output game `Ideal_{P, V, Sim}` of Definition 6. -/
@[expose] noncomputable def idealPVGame {Stmt WitPre WitSuf Proof ROQuery SimState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState)
    (prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool) : Game :=
  (idealPVFull rel sim prog).map Prod.fst

/-- Probability `Pr_{Ideal}[∃ (i, wHat) ∈ L : wHat = w_pre^(i)]` in Definition 6. -/
@[expose] noncomputable def idealPVHitProb {Stmt WitPre WitSuf Proof ROQuery SimState : Type}
    {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState)
    (prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool) : ℝ :=
  ((idealPVFull rel sim prog).toOuterMeasure
    {r | PrefixHit r.2.validPrefixes r.2.guesses}).toReal

/-- **Definition 6 (Prefix-unpredictable zero knowledge)** for concrete query budgets `(qP, qH)`:
`|Pr[Real_{P,V} = 1] - Pr[Ideal_{P,V,Sim} = 1]| ≤ ε_zk + Pr_{Ideal}[PrefixHit]`. -/
@[expose] def SatisfiesPrefixUnpredictableZK
    {Stmt WitPre WitSuf Proof ROQuery ROState SimState : Type} {ROResp : ROQuery → Type}
    (rel : Stmt → WitPre × WitSuf → Bool)
    (prove : Stmt → WitPre × WitSuf → StateT ROState PMF (Option Proof))
    (ro : (q : ROQuery) → StateT ROState PMF (ROResp q))
    (initRO : ROState)
    (sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState)
    (qP qH : ℕ) (ε_zk : ℝ) : Prop :=
  ∀ prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool,
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost) prog qP →
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost) prog qH →
    (Game.advantage (realPVGame rel prove ro initRO prog)
      (idealPVGame rel sim prog) : ℝ) ≤
      ε_zk + idealPVHitProb rel sim prog

private theorem isCostBounded_liftProbToPV {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type}
    (cost : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery → ℕ) (prog : ProbComp α) :
    IsCostBounded (Sum.elim (fun _ => 0) cost)
      (liftProbToPV (Stmt := Stmt) (WitPre := WitPre) (WitSuf := WitSuf)
        (Proof := Proof) (ROQuery := ROQuery) (ROResp := ROResp) prog) 0 :=
  ProbOracleComp.isCostBounded_sample cost prog

private theorem isCostBounded_interpret_zero {ι κ α : Type} {spec : OracleSpec ι}
    {target : OracleSpec κ} {cost' : κ → ℕ}
    (handler : (q : ι) → OracleComp target (spec q))
    (hhandler : ∀ q, IsCostBounded cost' (handler q) 0)
    (prog : OracleComp spec α) :
    IsCostBounded cost' (OracleComp.interpret handler prog) 0 :=
  (IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0) (fun _ => rfl) prog).interpret hhandler

private theorem isCostBounded_liftProveComp_prove {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type} {n : ℕ}
    {prog : ProbOracleComp (ProveOracleSpec Stmt WitPre WitSuf Proof) α}
    (h : prog.IsQueryBounded n) :
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
      (liftProveComp (ROQuery := ROQuery) (ROResp := ROResp) prog) n :=
  h.interpret fun
    | Sum.inl m => IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvProveCost) (Sum.inl m)
    | Sum.inr q =>
        IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvProveCost) (Sum.inr (Sum.inl q))

private theorem isCostBounded_liftProveComp_ro {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type}
    (prog : ProbOracleComp (ProveOracleSpec Stmt WitPre WitSuf Proof) α) :
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
      (liftProveComp (ROQuery := ROQuery) (ROResp := ROResp) prog) 0 :=
  isCostBounded_interpret_zero _ (fun
    | .inl m => IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvROCost) (Sum.inl m)
    | .inr q => IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvROCost) (Sum.inr (Sum.inl q)))
    prog

private theorem isCostBounded_liftROComp_prove {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type}
    (prog : ProbOracleComp (ROSpec ROQuery ROResp) α) :
    IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
      (liftROComp (Stmt := Stmt) (WitPre := WitPre) (WitSuf := WitSuf) (Proof := Proof) prog) 0 :=
  isCostBounded_interpret_zero _ (fun
    | .inl m => IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvProveCost) (Sum.inl m)
    | .inr q =>
        IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvProveCost) (Sum.inr (Sum.inr q)))
    prog

private theorem isCostBounded_liftROComp_ro {Stmt WitPre WitSuf Proof ROQuery α : Type}
    {ROResp : ROQuery → Type} {n : ℕ}
    {prog : ProbOracleComp (ROSpec ROQuery ROResp) α}
    (h : prog.IsQueryBounded n) :
    IsCostBounded (Sum.elim (fun _ => 0) pvROCost)
      (liftROComp (Stmt := Stmt) (WitPre := WitPre) (WitSuf := WitSuf) (Proof := Proof) prog) n :=
  h.interpret fun
    | Sum.inl m => IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvROCost) (Sum.inl m)
    | Sum.inr q =>
        IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvROCost) (Sum.inr (Sum.inr q))

/-- **Definition 6 separated `(P, V)` channel-isolation theorem**: any `SeparatedPV` whose prover
steps use at most `cP` calls to `OProve` and whose verifier steps and finalization use at most `cV`
and `cF` calls to `H` compiles to a `PVSpec` program with exact budgets `(rounds * cP,
rounds * cV + cF)` (zero cross-channel queries), and therefore inherits the Definition 6 advantage
bound from any `SatisfiesPrefixUnpredictableZK` scheme. -/
theorem SeparatedPV.advantage_le_of_prefixUnpredictableZK
    {Stmt WitPre WitSuf Proof ROQuery ROState SimState StP StV MsgPV MsgVP : Type}
    {ROResp : ROQuery → Type}
    {rel : Stmt → WitPre × WitSuf → Bool}
    {prove : Stmt → WitPre × WitSuf → StateT ROState PMF (Option Proof)}
    {ro : (q : ROQuery) → StateT ROState PMF (ROResp q)}
    {initRO : ROState}
    {sim : PrefixSim Stmt WitPre Proof ROQuery ROResp SimState}
    {cP cV cF : ℕ} {ε_zk : ℝ}
    (pv : SeparatedPV Stmt WitPre WitSuf Proof ROQuery ROResp StP StV MsgPV MsgVP)
    (hP : ∀ r st msg, (pv.stepP r st msg).IsQueryBounded cP)
    (hV : ∀ r st msg, (pv.stepV r st msg).IsQueryBounded cV)
    (hF : ∀ st, (pv.finishV st).IsQueryBounded cF)
    (hzk : SatisfiesPrefixUnpredictableZK rel prove ro initRO sim
      (pv.rounds * cP) (pv.rounds * cV + cF) ε_zk) :
    (Game.advantage (realPVGame rel prove ro initRO pv.toProgram)
      (idealPVGame rel sim pv.toProgram) : ℝ) ≤
      ε_zk + idealPVHitProb rel sim pv.toProgram := by
  have hrunP : ∀ k (hk : k ≤ pv.rounds) stP stV msg,
      IsCostBounded (Sum.elim (fun _ => 0) pvProveCost)
        (pv.runRounds k hk stP stV msg) (k * cP) := by
    intro k
    induction k with
    | zero =>
      intro _ stP stV msg
      rw [SeparatedPV.runRounds, Nat.zero_mul]
      exact .pure _ 0
    | succ k ih =>
      intro hk stP stV msg
      rw [SeparatedPV.runRounds, Nat.succ_mul]
      refine (ih (Nat.le_of_lt hk) stP stV msg).bind fun ⟨stP₁, stV₁, msg₁⟩ => ?_
      refine (isCostBounded_liftProveComp_prove (hP ⟨k, hk⟩ stP₁ msg₁)).bind_zero_right
        fun ⟨stP₂, mPV⟩ => ?_
      exact (isCostBounded_liftROComp_prove (pv.stepV ⟨k, hk⟩ stV₁ mPV)).bind_pure
  have hrunH : ∀ k (hk : k ≤ pv.rounds) stP stV msg,
      IsCostBounded (Sum.elim (fun _ => 0) pvROCost) (pv.runRounds k hk stP stV msg) (k * cV) := by
    intro k
    induction k with
    | zero =>
      intro _ stP stV msg
      rw [SeparatedPV.runRounds, Nat.zero_mul]
      exact .pure _ 0
    | succ k ih =>
      intro hk stP stV msg
      rw [SeparatedPV.runRounds, Nat.succ_mul]
      refine (ih (Nat.le_of_lt hk) stP stV msg).bind fun ⟨stP₁, stV₁, msg₁⟩ => ?_
      refine (isCostBounded_liftProveComp_ro (pv.stepP ⟨k, hk⟩ stP₁ msg₁)).bind_zero_left
        fun ⟨stP₂, mPV⟩ => ?_
      exact (isCostBounded_liftROComp_ro (hV ⟨k, hk⟩ stV₁ mPV)).bind_pure
  refine hzk pv.toProgram ?_ ?_
  · refine (isCostBounded_liftProbToPV pvProveCost pv.initP).bind_zero_left fun stP => ?_
    refine (isCostBounded_liftProbToPV pvProveCost pv.initV).bind_zero_left fun stV => ?_
    refine (hrunP pv.rounds le_rfl stP stV none).bind_zero_right fun ⟨_, stVEnd, _⟩ => ?_
    exact isCostBounded_liftROComp_prove (pv.finishV stVEnd)
  · refine (isCostBounded_liftProbToPV pvROCost pv.initP).bind_zero_left fun stP => ?_
    refine (isCostBounded_liftProbToPV pvROCost pv.initV).bind_zero_left fun stV => ?_
    refine (hrunH pv.rounds le_rfl stP stV none).bind fun ⟨_, stVEnd, _⟩ => ?_
    exact isCostBounded_liftROComp_ro (hF stVEnd)

end Definition6

/-! ### 2. `H_05` Prefix-Guess Logging (`Z ≠ L'_e`) and Bridge to `CRTHazard` -/

section H05Logging

variable {IV : Type} {nMult lam nMask : ℕ}

/-- Per-proof state stored by the `H_05` prefix-guess logger (`(i, iv, d_pre, (L'_e)_e)`). -/
structure StoredProofRecord (IV : Type) (nMult lam : ℕ) where
  /-- 0-based index `i` of this valid proving query. -/
  proofIdx : ℕ
  /-- Distinct per-proof initialization vector `iv`. -/
  iv : IV
  /-- Prefix witness correction `d_pre = u_lbl + w_pre`. -/
  dPre : Fin lam → ZMod 2
  /-- Verifier-reconstructed active gate labels `(L'_e)_{e < nMult}`. -/
  activeLabel : Fin nMult → Fin lam → ZMod 2

/-- `H_05` prefix-guess logger ([Katz2026MOLE], Section 4.6.1): given a query `(iv, e, Z)` to
`H_05`, look up the stored proof with matching `iv`; solely when `Z ≠ L'_e`, output the prefix
guess `(i, Z + L'_e + d_pre)`. -/
@[expose] def simH05Guess [DecidableEq IV]
    (records : List (StoredProofRecord IV nMult lam)) (q : H5Query IV nMult lam) :
    Option (ℕ × (Fin lam → ZMod 2)) :=
  match records.find? (fun r => decide (r.iv = q.iv)) with
  | none => none
  | some r =>
    if q.label = r.activeLabel q.gate then none
    else some (r.proofIdx, q.label + r.activeLabel q.gate + r.dPre)

/-- **Zero logging on verifier-reconstructed gate inputs** ([Katz2026MOLE], Section 4.6.1): when
stored IVs are pairwise distinct, querying `H_05` on `(r.iv, e, r.activeLabel e)` records
`none`. -/
theorem simH05Guess_activeLabel_eq_none [DecidableEq IV]
    {records : List (StoredProofRecord IV nMult lam)}
    (huniq : ∀ r₁ ∈ records, ∀ r₂ ∈ records, r₁.iv = r₂.iv → r₁ = r₂)
    {r : StoredProofRecord IV nMult lam} (hr : r ∈ records) (e : Fin nMult) :
    simH05Guess records ⟨r.iv, e, r.activeLabel e⟩ = none := by
  unfold simH05Guess
  cases hf : records.find? (fun s => decide (s.iv = r.iv)) with
  | none => rfl
  | some s =>
    have hs_mem := List.mem_of_find?_eq_some hf
    have hs_iv : s.iv = r.iv := of_decide_eq_true (by simpa using List.find?_some hf)
    have hsr : s = r := huniq s hs_mem r hr hs_iv
    subst hsr
    simp

/-- **Exact prefix recovery on private gate queries** ([Katz2026MOLE], Section 4.6.1): when
`r.dPre = wPre + uLbl` and `uLbl ≠ 0`, querying `H_05` at the complementary gate label
`L'_e + uLbl` satisfies `Z ≠ L'_e` and logs `some (r.proofIdx, wPre)`. -/
theorem simH05Guess_complementary_eq_wPre [DecidableEq IV]
    {records : List (StoredProofRecord IV nMult lam)}
    (huniq : ∀ r₁ ∈ records, ∀ r₂ ∈ records, r₁.iv = r₂.iv → r₁ = r₂)
    {r : StoredProofRecord IV nMult lam} (hr : r ∈ records)
    {wPre uLbl : Fin lam → ZMod 2} (hd : r.dPre = wPre + uLbl) (hu : uLbl ≠ 0)
    (e : Fin nMult) :
    simH05Guess records ⟨r.iv, e, r.activeLabel e + uLbl⟩ = some (r.proofIdx, wPre) := by
  unfold simH05Guess
  cases hf : records.find? (fun s => decide (s.iv = r.iv)) with
  | none =>
    exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf r hr)
  | some s =>
    have hs_mem := List.mem_of_find?_eq_some hf
    have hs_iv : s.iv = r.iv := of_decide_eq_true (by simpa using List.find?_some hf)
    have hsr : s = r := huniq s hs_mem r hr hs_iv
    rw [hsr]
    dsimp only
    have hne : r.activeLabel e + uLbl ≠ r.activeLabel e := fun heq =>
      hu (add_left_cancel (heq.trans (add_zero _).symm))
    rw [ite_eq_right hne]
    congr 2
    rw [hd]
    calc r.activeLabel e + uLbl + r.activeLabel e + (wPre + uLbl)
        = (r.activeLabel e + r.activeLabel e) + (uLbl + uLbl) + wPre := by abel
      _ = wPre := by rw [zmod2_vec_add_self, zmod2_vec_add_self, add_zero, zero_add]

/-- Bridge to `CRTHazard.candidateLabel`: the logged guess `Z + L'_e + d_pre` equals `wStar` iff
`Z` is `CRTHazard.candidateLabel tbl wStar e`. -/
theorem guess_eq_iff_eq_candidateLabel
    (tbl : CRTMaskTable IV nMult lam nMask) (e : Fin nMult)
    (Z wStar : Fin lam → ZMod 2) :
    Z + tbl.activeLabel e + tbl.dPrefix = wStar ↔ Z = candidateLabel tbl wStar e := by
  unfold candidateLabel
  constructor <;> intro h
  · rw [← h]
    calc Z = Z + (tbl.activeLabel e + tbl.activeLabel e) + (tbl.dPrefix + tbl.dPrefix) := by
            rw [zmod2_vec_add_self, zmod2_vec_add_self, add_zero, add_zero]
      _ = tbl.activeLabel e + tbl.dPrefix + (Z + tbl.activeLabel e + tbl.dPrefix) := by abel
  · rw [h]
    calc tbl.activeLabel e + tbl.dPrefix + wStar + tbl.activeLabel e + tbl.dPrefix
        = (tbl.activeLabel e + tbl.activeLabel e) + (tbl.dPrefix + tbl.dPrefix) + wStar := by abel
      _ = wStar := by rw [zmod2_vec_add_self, zmod2_vec_add_self, add_zero, zero_add]

end H05Logging

/-! ### 3. Non-Vacuity Witnesses for `SatisfiesPrefixUnpredictableZK` and `PrefixHit` -/

section NonvacuityWitnesses

/-- Positive non-vacuity witness: a witness-independent prover satisfies
`SatisfiesPrefixUnpredictableZK` at `ε_zk = 0` for all query budgets `(qP, qH)`. -/
private example (qP qH : ℕ) :
    SatisfiesPrefixUnpredictableZK
      (Stmt := Unit) (WitPre := Bool) (WitSuf := Unit) (Proof := Unit)
      (ROQuery := Unit) (ROResp := fun _ => Unit) (ROState := Unit) (SimState := Unit)
      (fun _ _ => true)
      (fun _ _ s => PMF.pure (some (), s))
      (fun _ s => PMF.pure ((), s))
      ()
      ⟨(), fun _ s => PMF.pure (some (), s), fun _ s => PMF.pure (((), none), s)⟩
      qP qH 0 := by
  intro prog _ _
  let sim : PrefixSim Unit Bool Unit Unit (fun _ => Unit) Unit :=
    ⟨(), fun _ s => PMF.pure (some (), s), fun _ s => PMF.pure (((), none), s)⟩
  have heq : ∀ {α : Type}
      (p : ProbOracleComp (PVSpec Unit Bool Unit Unit Unit (fun _ => Unit)) α)
      (st : IdealPVState Unit Bool),
      (ProbOracleComp.runWith (idealPVHandler (fun _ _ => true) sim) p st).map Prod.fst =
      (ProbOracleComp.runWith
        (realPVHandler (fun _ _ => true) (fun _ _ s => PMF.pure (some (), s))
          (fun _ s => PMF.pure ((), s))) p ()).map Prod.fst := by
    intro α p
    induction p with
    | pure a =>
      intro st
      simp
    | liftBind q cont ih =>
      intro st
      rcases q with m | (⟨x, w⟩ | u)
      · change (ProbOracleComp.runWith (idealPVHandler (fun _ _ => true) sim)
            (ProbOracleComp.sample (OracleComp.query m) >>= cont) st).map Prod.fst =
          (ProbOracleComp.runWith
            (realPVHandler (fun _ _ => true) (fun _ _ s => PMF.pure (some (), s))
              (fun _ s => PMF.pure ((), s)))
            (ProbOracleComp.sample (OracleComp.query m) >>= cont) ()).map Prod.fst
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map]
        congr 1
        funext r
        exact ih r st
      · change (ProbOracleComp.runWith (idealPVHandler (fun _ _ => true) sim)
            (ProbOracleComp.query (.inl (x, w)) >>= cont) st).map Prod.fst =
          (ProbOracleComp.runWith
            (realPVHandler (fun _ _ => true) (fun _ _ s => PMF.pure (some (), s))
              (fun _ s => PMF.pure ((), s)))
            (ProbOracleComp.query (.inl (x, w)) >>= cont) ()).map Prod.fst
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          idealPVHandler, realPVHandler, sim, ↓reduceIte, PMF.pure_map, PMF.pure_bind]
        exact ih (some ()) ⟨(), st.validPrefixes ++ [w.1], st.guesses⟩
      · change (ProbOracleComp.runWith (idealPVHandler (fun _ _ => true) sim)
            (ProbOracleComp.query (.inr u) >>= cont) st).map Prod.fst =
          (ProbOracleComp.runWith
            (realPVHandler (fun _ _ => true) (fun _ _ s => PMF.pure (some (), s))
              (fun _ s => PMF.pure ((), s)))
            (ProbOracleComp.query (.inr u) >>= cont) ()).map Prod.fst
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          idealPVHandler, realPVHandler, sim, PMF.pure_map, PMF.pure_bind]
        exact ih () st
  have hgame : realPVGame (fun _ _ => true) (fun _ _ s => PMF.pure (some (), s))
      (fun _ s => PMF.pure ((), s)) () prog =
    idealPVGame (fun _ _ => true) sim prog :=
    (heq prog ⟨(), [], []⟩).symm
  rw [hgame, Game.advantage_self]
  simp [idealPVHitProb]

/-- Negative falsifiability witness: a prover that leaks the witness prefix `w.1 : ℕ` violates
`SatisfiesPrefixUnpredictableZK` at `(qP, qH) = (1, 0)` for every witness-free simulator `sim` and
every `ε_zk < 1`. -/
private example {SimState : Type}
    (sim : PrefixSim Unit ℕ ℕ Unit (fun _ => Unit) SimState)
    {ε_zk : ℝ} (hε : ε_zk < 1) :
    ¬ SatisfiesPrefixUnpredictableZK
        (Stmt := Unit) (WitPre := ℕ) (WitSuf := Unit) (Proof := ℕ)
        (ROQuery := Unit) (ROResp := fun _ => Unit) (ROState := Unit)
        (fun _ _ => true)
        (fun _ w s => PMF.pure (some w.1, s))
        (fun _ s => PMF.pure ((), s))
        () sim 1 0 ε_zk := by
  intro hzk
  let μ : PMF (Option ℕ) := (sim.simP () sim.init).map Prod.fst
  obtain ⟨N, hN⟩ := exists_nat_gt (1 - ε_zk)⁻¹
  have hpos : 0 < 1 - ε_zk := sub_pos.mpr hε
  have hbound (k : Fin (N + 1)) : 1 - ε_zk ≤ (μ (some k.val)).toReal := by
    let prog : ProbOracleComp (PVSpec Unit ℕ Unit ℕ Unit (fun _ => Unit)) Bool := do
      let prf ← ProbOracleComp.query (.inl ((), (k.val, ())))
      return decide (prf = some k.val)
    have hqP : IsCostBounded (Sum.elim (fun _ => 0) pvProveCost) prog 1 :=
      (IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvProveCost)
        (.inr (.inl ((), (k.val, ()))))).bind_pure
    have hqH : IsCostBounded (Sum.elim (fun _ => 0) pvROCost) prog 0 :=
      (IsCostBounded.query (cost := Sum.elim (fun _ => 0) pvROCost)
        (.inr (.inl ((), (k.val, ()))))).bind_pure
    have hhit : idealPVHitProb (fun _ _ => true) sim prog = 0 := by
      have hzero : (idealPVFull (fun _ _ => true) sim prog).toOuterMeasure
          {r | PrefixHit r.2.validPrefixes r.2.guesses} = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro r
        by_cases hr : r ∈ (idealPVFull (fun _ _ => true) sim prog).support
        · have hnil := List.eq_nil_of_length_eq_zero
            (Nat.eq_zero_of_le_zero (idealPVHandler_guesses_length_le (fun _ _ => true) sim hqH hr))
          simp [PrefixHit, hnil]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hr]
      simp [idealPVHitProb, hzero]
    have hreal : (Game.succProbability
        (realPVGame (fun _ _ => true) (fun _ w s => PMF.pure (some w.1, s))
          (fun _ s => PMF.pure ((), s)) () prog) : ℝ) = 1 := by
      simp [realPVGame, prog, realPVHandler, Game.coe_succProbability]
    have hideal : (Game.succProbability (idealPVGame (fun _ _ => true) sim prog) : ℝ) =
        (μ (some k.val)).toReal := by
      have hpmf : idealPVGame (fun _ _ => true) sim prog =
          μ.map (fun prf => decide (prf = some k.val)) := by
        simp [idealPVGame, idealPVFull, prog, μ, idealPVHandler, PMF.map_comp, Function.comp_def]
      rw [Game.coe_succProbability, hpmf, PMF.map_apply,
        tsum_eq_single (some k.val) (fun x hx => by simp [hx])]
      simp
    have hadv := hzk prog hqP hqH
    rw [hhit, add_zero, Game.coe_advantage, hreal, hideal] at hadv
    linarith [le_abs_self (1 - (μ (some k.val)).toReal)]
  have hsum_enn : (∑ k : Fin (N + 1), μ (some k.val)) ≤ 1 := by
    calc ∑ k : Fin (N + 1), μ (some k.val)
        = ∑ x ∈ (Finset.univ : Finset (Fin (N + 1))).image (fun k => some k.val), μ x :=
          (Finset.sum_image fun _ _ _ _ h => Fin.ext (Option.some.inj h)).symm
      _ ≤ ∑' x, μ x := sum_le_tsum _
      _ = 1 := μ.tsum_coe
  have hsum_le : (∑ k : Fin (N + 1), (μ (some k.val)).toReal) ≤ 1 := by
    rw [← ENNReal.toReal_sum fun k _ => PMF.apply_ne_top μ (some k.val)]
    ennreal_to_real using hsum_enn
  have hsum_ge : ((N + 1 : ℕ) : ℝ) * (1 - ε_zk) ≤
      ∑ k : Fin (N + 1), (μ (some k.val)).toReal := by
    calc ((N + 1 : ℕ) : ℝ) * (1 - ε_zk)
        = ∑ _k : Fin (N + 1), (1 - ε_zk) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin (N + 1), (μ (some k.val)).toReal := Finset.sum_le_sum fun k _ => hbound k
  have h1 : 1 < (N : ℝ) * (1 - ε_zk) :=
    (inv_mul_cancel₀ hpos.ne').symm.trans_lt (mul_lt_mul_of_pos_right hN hpos)
  push_cast at hsum_ge
  linarith

/-- Non-vacuous `PrefixHit` witness: executing a single proving query followed by a complementary
`H_05` gate query via `simH05Guess` triggers `PrefixHit` with probability `1`. -/
private example :
    let uLbl : Fin 1 → ZMod 2 := fun _ => 1
    let wPre : Fin 1 → ZMod 2 := fun _ => 1
    let activeLbl : Fin 1 → Fin 1 → ZMod 2 := fun _ => 0
    let sim : PrefixSim Unit (Fin 1 → ZMod 2) Unit (H5Query Unit 1 1)
        (fun _ => Unit) (List (StoredProofRecord Unit 1 1)) :=
      ⟨[],
       fun _ recs => PMF.pure (some (), ⟨recs.length, (), wPre + uLbl, activeLbl⟩ :: recs),
       fun q recs => PMF.pure (((), simH05Guess recs q), recs)⟩
    let prog : ProbOracleComp
        (PVSpec Unit (Fin 1 → ZMod 2) Unit Unit (H5Query Unit 1 1) (fun _ => Unit)) Bool := do
      let _ ← ProbOracleComp.query (.inl ((), (wPre, ())))
      let _ ← ProbOracleComp.query (.inr ⟨(), 0, activeLbl 0 + uLbl⟩)
      return true
    idealPVHitProb (fun _ _ => true) sim prog = 1 := by
  intro uLbl wPre activeLbl sim prog
  let r0 : StoredProofRecord Unit 1 1 := ⟨0, (), wPre + uLbl, activeLbl⟩
  have hguess : simH05Guess [r0] ⟨(), 0, activeLbl 0 + uLbl⟩ = some (0, wPre) :=
    simH05Guess_complementary_eq_wPre
      (fun r₁ h₁ r₂ h₂ _ => by simp_all)
      (List.mem_singleton_self r0) rfl
      (fun h => by
        have h0 := congrFun h 0
        exact absurd h0 (by decide))
      0
  have hfull : idealPVFull (fun _ _ => true) sim prog =
      PMF.pure (true, ⟨[r0], [wPre], [(0, wPre)]⟩) := by
    simp only [idealPVFull, prog, sim, idealPVHandler, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ↓reduceIte, List.length_nil,
      List.nil_append, PMF.pure_map, PMF.pure_bind]
    change PMF.pure (true, IdealPVState.mk [r0] [wPre]
      (match simH05Guess [r0] ⟨(), 0, activeLbl 0 + uLbl⟩ with
        | some g => [g] | none => [])) = _
    rw [hguess]
  have hhit : PrefixHit [wPre] [(0, wPre)] := ⟨(0, wPre), List.mem_singleton_self _, rfl⟩
  simp [idealPVHitProb, hfull, hhit]

end NonvacuityWitnesses

/-! ### 4. Zero-Loss Algebraic Uniformity and Simulation Bijections (Section 4.6.1) -/

section SimulationBijections

private def interVectorCorrEquiv {τ n : ℕ} [NeZero τ] :
    (Fin τ → Fin n → ZMod 2) ≃ (Fin n → ZMod 2) × (Fin (τ - 1) → Fin n → ZMod 2) where
  toFun u := (u ⟨0, NeZero.pos τ⟩, fun i => u ⟨i.val + 1, by omega⟩ + u ⟨0, NeZero.pos τ⟩)
  invFun p i :=
    if h : i.val = 0 then p.1
    else p.2 ⟨i.val - 1, by omega⟩ + p.1
  left_inv u := by
    funext i
    dsimp only
    split_ifs with h
    · exact congrArg u (Fin.ext h.symm)
    · have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin τ) = i :=
        Fin.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h))
      rw [hi, add_assoc, zmod2_vec_add_self, add_zero]
  right_inv p := by
    rcases p with ⟨u0, corr⟩
    refine Prod.ext (by simp) (funext fun i => ?_)
    have hne : ¬ (i.val + 1 = 0) := by omega
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, add_assoc, zmod2_vec_add_self, add_zero]

/-- Given independent uniform small-VOLE vectors `(u^(i))_i` (after replacing one hidden leaf per
vector), `(d = u^(0) + w, (corr_i)_{i>0})` is uniform and independent of the witness `w`. -/
theorem uniform_interVector_d_corr {τ n : ℕ} [NeZero τ] (w : Fin n → ZMod 2) :
    (PMF.uniformOfFintype (Fin τ → Fin n → ZMod 2)).map
        (fun u => (u ⟨0, NeZero.pos τ⟩ + w,
          fun i : Fin (τ - 1) => u ⟨i.val + 1, by omega⟩ + u ⟨0, NeZero.pos τ⟩)) =
      PMF.uniformOfFintype ((Fin n → ZMod 2) × (Fin (τ - 1) → Fin n → ZMod 2)) := by
  relabel_uniform ((interVectorCorrEquiv (τ := τ) (n := n)).trans
    (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl _)))

/-- Uniform private hashes `t''` map to uniform `c^gate` independently of `tActive` and `fgU`. -/
theorem uniform_gateCorr {nMask nMult : ℕ}
    (tActive fgU : Fin nMask → Fin nMult → ZMod 2) :
    (PMF.uniformOfFintype (Fin nMask → Fin nMult → ZMod 2)).map
        (fun tPriv => tActive + tPriv + fgU) =
      PMF.uniformOfFintype (Fin nMask → Fin nMult → ZMod 2) := by
  relabel_uniform ((Equiv.addLeft tActive).trans (Equiv.addRight fgU))

/-- Exact KOS verifier tag reconstruction ([Katz2026MOLE], Equation 2): in characteristic 2, when
`T = S + Δ • R` and `Q_raw = V + Δ • U`, `T + F(Q_raw) + Δ • (R + F(U)) = S + F(V)`. -/
theorem kosVerifierTag_eq_proverTag {F : Type} [Ring F] [CharP F 2] {m : ℕ}
    (Flin : (Fin m → F) →ₗ[F] (Fin 4 → F))
    (U V : Fin m → F) (R S : Fin 4 → F) (delta : F) :
    let T := S + delta • R
    let Qraw := V + delta • U
    let Utilde := R + Flin U
    T + Flin Qraw + delta • Utilde = S + Flin V := by
  intro T Qraw Utilde
  have h1 : delta • R + delta • R = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have h2 : delta • Flin U + delta • Flin U = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  dsimp only [T, Qraw, Utilde]
  rw [map_add, map_smul, smul_add]
  calc S + delta • R + (Flin V + delta • Flin U) + (delta • R + delta • Flin U)
      = S + Flin V + (delta • R + delta • R) + (delta • Flin U + delta • Flin U) := by abel
    _ = S + Flin V := by rw [h1, h2, add_zero, add_zero]

/-- QuickSilver top-down mask forward map `(a_0, ..., a_{D-2}) ↦ (A_1, ..., A_{D-1})`:
`A_{D-1} = B*_{D-1} + a_{D-2}` and `A_r = B*_r + c_r + a_r * Δ + a_{r-1}` for `1 ≤ r ≤ D - 2`. -/
@[expose] def qsTopDownMap {F : Type} [Ring F] {D : ℕ}
    (Bstar : Fin D → F) (c : Fin (D - 1) → F) (delta : F)
    (a : Fin (D - 1) → F) : Fin (D - 1) → F := fun r =>
  if hr : r.val + 1 < D - 1 then
    Bstar ⟨r.val + 1, by omega⟩ + c ⟨r.val + 1, hr⟩ + a ⟨r.val + 1, hr⟩ * delta + a r
  else
    Bstar ⟨r.val + 1, by omega⟩ + a r

private def qsTopDownInv {F : Type} [Ring F] {D : ℕ}
    (Bstar : Fin D → F) (c : Fin (D - 1) → F) (delta : F)
    (A : Fin (D - 1) → F) (r : Fin (D - 1)) : F :=
  if hr : r.val + 1 < D - 1 then
    A r + Bstar ⟨r.val + 1, by omega⟩ + c ⟨r.val + 1, hr⟩ +
      qsTopDownInv Bstar c delta A ⟨r.val + 1, hr⟩ * delta
  else
    A r + Bstar ⟨r.val + 1, by omega⟩
termination_by (D - 1) - r.val
decreasing_by omega

private theorem charTwo_add_cancel_three {F : Type} [Ring F] [CharP F 2] (x y z w : F) :
    x + y + z + w + x + y + z = w := by
  calc x + y + z + w + x + y + z
      = (x + x) + (y + y) + (z + z) + w := by abel
    _ = w := by
        rw [CharTwo.add_self_eq_zero x, CharTwo.add_self_eq_zero y, CharTwo.add_self_eq_zero z]
        simp

private def qsTopDownEquiv {F : Type} [Ring F] [CharP F 2] {D : ℕ}
    (Bstar : Fin D → F) (c : Fin (D - 1) → F) (delta : F) :
    (Fin (D - 1) → F) ≃ (Fin (D - 1) → F) where
  toFun := qsTopDownMap Bstar c delta
  invFun := qsTopDownInv Bstar c delta
  left_inv a := by
    funext r
    induction hd : (D - 1) - r.val using Nat.strong_induction_on generalizing r with
    | _ k ih =>
      subst hd
      rw [qsTopDownInv]
      split_ifs with hr
      · rw [ih ((D - 1) - (r.val + 1)) (by omega) ⟨r.val + 1, hr⟩ rfl,
          qsTopDownMap, dite_eq_left hr]
        exact charTwo_add_cancel_three _ _ _ _
      · rw [qsTopDownMap, dite_eq_right hr]
        calc Bstar ⟨r.val + 1, by omega⟩ + a r + Bstar ⟨r.val + 1, by omega⟩
            = (Bstar ⟨r.val + 1, by omega⟩ + Bstar ⟨r.val + 1, by omega⟩) + a r := by abel
          _ = a r := by rw [CharTwo.add_self_eq_zero, zero_add]
  right_inv A := by
    funext r
    rw [qsTopDownMap]
    split_ifs with hr
    · conv_lhs => arg 2; rw [qsTopDownInv, dite_eq_left hr]
      have hcomm : ∀ x y z w : F, x + y + z + (w + x + y + z) = w := fun x y z w => by
        rw [show x + y + z + (w + x + y + z) = x + y + z + w + x + y + z by abel]
        exact charTwo_add_cancel_three x y z w
      exact hcomm _ _ _ _
    · rw [qsTopDownInv, dite_eq_right hr]
      calc Bstar ⟨r.val + 1, by omega⟩ + (A r + Bstar ⟨r.val + 1, by omega⟩)
          = (Bstar ⟨r.val + 1, by omega⟩ + Bstar ⟨r.val + 1, by omega⟩) + A r := by abel
        _ = A r := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- Uniform QuickSilver mask slopes `a` map to uniform `zkp_QS = (A_1, ..., A_{D-1})`. -/
theorem uniform_qsTopDown {F : Type} [Ring F] [CharP F 2] [Fintype F] {D : ℕ}
    (Bstar : Fin D → F) (c : Fin (D - 1) → F) (delta : F) :
    (PMF.uniformOfFintype (Fin (D - 1) → F)).map (qsTopDownMap Bstar c delta) =
      PMF.uniformOfFintype (Fin (D - 1) → F) :=
  PMF.uniformOfFintype_map_equiv (qsTopDownEquiv Bstar c delta)

/-- **Equation (4) valid-witness check reconstruction**: when `deg B* ≤ D - 1` (`B*(Δ) = ∑_{r<D}
B*_r Δ^r`) and `c_r = b_r + a_r Δ` over a characteristic-2 ring `F`, the verifier's reconstructed
`A'_0` equals the prover's `A_0 = B*_0 + b_0`. -/
theorem qsReconstructA0_eq {F : Type} [Ring F] [CharP F 2] {D : ℕ} (hD : 2 ≤ D)
    (Bstar : Fin D → F) (a c : Fin (D - 1) → F) (delta : F) :
    let b0 := c ⟨0, by omega⟩ + a ⟨0, by omega⟩ * delta
    let A := qsTopDownMap Bstar c delta a
    (∑ r : Fin D, Bstar r * delta ^ r.val) +
      (∑ r : Fin (D - 1), c r * delta ^ r.val) +
      (∑ r : Fin (D - 1), A r * delta ^ (r.val + 1)) =
      Bstar ⟨0, by omega⟩ + b0 := by
  rcases D with _ | _ | m
  · omega
  · omega
  · change Fin (m + 1) → F at a c
    intro b0 A
    have hA_term (r : Fin (m + 1)) :
        A r * delta ^ (r.val + 1) =
          Bstar r.succ * delta ^ (r.val + 1) + a r * delta ^ (r.val + 1) +
            if hr : r.val + 1 < m + 1 then
              c ⟨r.val + 1, hr⟩ * delta ^ (r.val + 1) +
                a ⟨r.val + 1, hr⟩ * delta ^ (r.val + 2)
            else 0 := by
      dsimp only [A, qsTopDownMap]
      have hsucc : (⟨r.val + 1, by omega⟩ : Fin (m + 2)) = r.succ := rfl
      by_cases hr : r.val + 1 < m + 1
      · have hr' : r.val + 1 < m + 1 + 1 - 1 := hr
        rw [dite_eq_left hr', dite_eq_left hr, add_mul, add_mul, add_mul, mul_assoc, ← pow_succ',
          show r.val + 1 + 1 = r.val + 2 from rfl, hsucc]
        abel
      · have hr' : ¬ (r.val + 1 < m + 1 + 1 - 1) := hr
        rw [dite_eq_right hr', dite_eq_right hr, add_mul, add_zero, hsucc]
    change (∑ r : Fin (m + 2), Bstar r * delta ^ r.val) +
        (∑ r : Fin (m + 1), c r * delta ^ r.val) +
        (∑ r : Fin (m + 1), A r * delta ^ (r.val + 1)) =
      Bstar 0 + (c 0 + a 0 * delta)
    simp_rw [hA_term, Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun r : Fin (m + 2) => Bstar r * delta ^ r.val),
      Fin.sum_univ_succ (f := fun r : Fin (m + 1) => c r * delta ^ r.val),
      Fin.sum_univ_succ (f := fun r : Fin (m + 1) => a r * delta ^ (r.val + 1)),
      Fin.sum_univ_castSucc (f := fun r : Fin (m + 1) =>
        if hr : r.val + 1 < m + 1 then
          c ⟨r.val + 1, hr⟩ * delta ^ (r.val + 1) + a ⟨r.val + 1, hr⟩ * delta ^ (r.val + 2)
        else 0)]
    simp only [Fin.val_zero, pow_zero, mul_one, zero_add, pow_one, Fin.val_succ,
      Fin.val_castSucc, Fin.val_last, lt_irrefl, ↓reduceDIte, add_zero, Fin.is_lt,
      Nat.add_lt_add_iff_right, Finset.sum_add_distrib]
    have hfin (r : Fin m) : (⟨r.val + 1, Nat.add_lt_add_right r.isLt 1⟩ : Fin (m + 1)) = r.succ :=
      rfl
    have hpow (r : Fin m) : r.val + 1 + 1 = r.val + 2 := rfl
    simp_rw [hfin, hpow]
    have hzB := CharTwo.add_self_eq_zero (∑ r : Fin (m + 1), Bstar r.succ * delta ^ (r.val + 1))
    have hzC := CharTwo.add_self_eq_zero (∑ r : Fin m, c r.succ * delta ^ (r.val + 1))
    have hzA := CharTwo.add_self_eq_zero (∑ r : Fin m, a r.succ * delta ^ (r.val + 2))
    calc _ = Bstar 0 + (c 0 + a 0 * delta) +
          ((∑ r : Fin (m + 1), Bstar r.succ * delta ^ (r.val + 1)) +
            ∑ r : Fin (m + 1), Bstar r.succ * delta ^ (r.val + 1)) +
          ((∑ r : Fin m, c r.succ * delta ^ (r.val + 1)) +
            ∑ r : Fin m, c r.succ * delta ^ (r.val + 1)) +
          ((∑ r : Fin m, a r.succ * delta ^ (r.val + 2)) +
            ∑ r : Fin m, a r.succ * delta ^ (r.val + 2)) := by abel
      _ = Bstar 0 + (c 0 + a 0 * delta) := by rw [hzB, hzC, hzA, add_zero, add_zero, add_zero]

end SimulationBijections

/-! ### 5. Adaptive Building Blocks and Concrete `FAEST-EM-128f` Error Terms -/

section Theorem3BuildingBlocks

/-- Seed-derivation collision/guess error `ε_seed`: `((qP choose 2) + qP * qH) / 2^128`. -/
@[expose] noncomputable def epsSeed (qP qH : ℕ) : ℝ :=
  ((qP.choose 2 + qP * qH : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 128

/-- Transcript freshness error `ε_fresh`:
`qP * (qH + qP) * (3 * 2^(-128) + 2^(-1088) + 2^(-448))`. -/
@[expose] noncomputable def epsFresh (qP qH : ℕ) : ℝ :=
  (qP : ℝ) * ((qH + qP : ℕ) : ℝ) *
    (3 * (2 : ℝ)⁻¹ ^ 128 + (2 : ℝ)⁻¹ ^ 1088 + (2 : ℝ)⁻¹ ^ 448)

/-- Marked-tree PRF hybrid error `ε_tree`: `qP * (T + 2 * τ - 1) * ε_prf`. -/
@[expose] noncomputable def epsTree (qP T tau : ℕ) (epsPrf : ℝ) : ℝ :=
  (qP : ℝ) * ((T + 2 * tau - 1 : ℕ) : ℝ) * epsPrf

/-- Marked-node upper bound from `card_copathSiblings_add_tau_eq`: whenever a BAVC opening uses
`S ≤ T` subtree seeds across `τ` hidden leaves, the total number of marked internal nodes
(`J = S + τ - 1`) plus `τ` hidden leaves is at most `T + 2 * τ - 1`. -/
theorem marked_tree_nodes_le (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (hacc : tOpenAccepted p iDelta = true) :
    let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
    let J := (M.filter fun x => x.val < p.totalLeavesL - 1).card
    J + p.tau ≤ p.tOpen + 2 * p.tau - 1 := by
  intro M J
  have hid := card_copathSiblings_add_tau_eq p iDelta
  have hle : (copathSiblings p.totalLeavesL M).card ≤ p.tOpen := by
    simpa [tOpenAccepted, decide_eq_true_eq] using hacc
  have htau := p.chal.repetitions_pos
  dsimp only [M, J, FaestBavcParams.tau] at hid hle htau ⊢
  omega

/-- Combined concrete zero-knowledge error expression from [Katz2026MOLE], Theorem 3:
`ε_seed + ε_fresh + ε_tree + qP * (2^(-128) + (1 - p)^(2^32))`. -/
@[expose] noncomputable def epsZkBound (qP qH T tau : ℕ) (epsPrf p : ℝ) : ℝ :=
  epsSeed qP qH + epsFresh qP qH + epsTree qP T tau epsPrf +
    (qP : ℝ) * ((2 : ℝ)⁻¹ ^ 128 + (1 - p) ^ (2 ^ 32))

/-- Pure numeric `FAEST-EM-128f` specialization of `epsZkBound`, substituting Footnote 4's
counter-exhaustion bound `em128f_counterExhaustion_le_exp` and the marked-tree node count
`T + 2τ - 1 = 105 + 2 * 17 - 1 = 138`. -/
theorem epsZkBound_em128f_le (qP qH : ℕ) (epsPrf : ℝ) :
    epsZkBound qP qH em128fBavcParams.tOpen em128fBavcParams.tau epsPrf
        em128fOpeningSuccessProb ≤
      epsSeed qP qH + epsFresh qP qH + (qP : ℝ) * 138 * epsPrf +
        (qP : ℝ) * ((2 : ℝ)⁻¹ ^ 128 + Real.exp (-(2 ^ 11 : ℝ))) := by
  have htree : epsTree qP em128fBavcParams.tOpen em128fBavcParams.tau epsPrf =
      (qP : ℝ) * 138 * epsPrf := by
    simp [epsTree]
  have hmul : (qP : ℝ) * (1 - em128fOpeningSuccessProb) ^ (2 ^ 32) ≤
      (qP : ℝ) * Real.exp (-(2 ^ 11 : ℝ)) :=
    mul_le_mul_of_nonneg_left em128f_counterExhaustion_le_exp (Nat.cast_nonneg qP)
  unfold epsZkBound
  rw [htree]
  generalize (1 - em128fOpeningSuccessProb) ^ (2 ^ 32) = E1 at hmul ⊢
  generalize Real.exp (-(2 ^ 11 : ℝ)) = E2 at hmul ⊢
  linarith

/-- Instantiating `ProbOracleComp.toOuterMeasure_bad_asymmetric_two_cost_le` on `PVSpec` with
`δ = 2⁻¹²⁸` immediately recovers `epsSeed qP qH`. -/
private example
    {Stmt WitPre WitSuf Proof ROQuery State α : Type} {ROResp : ROQuery → Type}
    (handler : (q : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery) →
      StateT (State × Bool) PMF (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp q))
    (nP nH : State → ℕ)
    (hstepP : ∀ xw s,
      ((handler (.inl xw) (s, false)).toOuterMeasure {r | FlagBad r.2}).toReal ≤
        ((nP s + nH s : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 128)
    (hstepH : ∀ q s,
      ((handler (.inr q) (s, false)).toOuterMeasure {r | FlagBad r.2}).toReal ≤
        (nP s : ℝ) * (2 : ℝ)⁻¹ ^ 128)
    (hgrowP : ∀ xw s res s', (res, (s', false)) ∈ (handler (.inl xw) (s, false)).support →
      nP s' ≤ nP s + 1 ∧ nH s' ≤ nH s)
    (hgrowH : ∀ q s res s', (res, (s', false)) ∈ (handler (.inr q) (s, false)).support →
      nP s' ≤ nP s ∧ nH s' ≤ nH s + 1)
    {prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) α} {qP qH : ℕ}
    (hqP : IsCostBounded (Sum.elim (fun _ => 0) pvProveCost) prog qP)
    (hqH : IsCostBounded (Sum.elim (fun _ => 0) pvROCost) prog qH)
    {s₀ : State} (h0P : nP s₀ = 0) (h0H : nH s₀ = 0) :
    ((ProbOracleComp.runWith handler prog (s₀, false)).toOuterMeasure
      {r | FlagBad r.2}).toReal ≤ epsSeed qP qH := by
  have hbad := ProbOracleComp.toOuterMeasure_bad_asymmetric_two_cost_le
    (handler := handler) (bad := FlagBad) pvProveCost pvROCost
    (fun st => nP st.1) (fun st => nH st.1) ((2 : ℝ≥0∞) ^ 128)⁻¹
    (fun q ⟨s, flg⟩ hgood => by
      have hf : flg = false := Bool.eq_false_iff.mpr hgood
      subst hf
      cases q with
      | inl xw =>
        simp only [pvProveCost, pvROCost, one_mul, zero_mul, add_zero, mul_zero,
          Nat.choose_eq_zero_of_lt Nat.one_lt_two]
        ennreal_to_real
        simpa [inv_pow] using hstepP xw s
      | inr qro =>
        simp only [pvProveCost, pvROCost, zero_mul, one_mul, zero_add, add_zero,
          Nat.choose_zero_succ]
        ennreal_to_real
        simpa [inv_pow] using hstepH qro s)
    (fun q ⟨s, flg⟩ hgood ⟨res, ⟨s', flg'⟩⟩ hr hgood' => by
      have hf : flg = false := Bool.eq_false_iff.mpr hgood
      have hf' : flg' = false := Bool.eq_false_iff.mpr hgood'
      subst hf
      subst hf'
      cases q with
      | inl xw => exact (hgrowP xw s res s' hr).1
      | inr qro => exact (hgrowH qro s res s' hr).1)
    (fun q ⟨s, flg⟩ hgood ⟨res, ⟨s', flg'⟩⟩ hr hgood' => by
      have hf : flg = false := Bool.eq_false_iff.mpr hgood
      have hf' : flg' = false := Bool.eq_false_iff.mpr hgood'
      subst hf
      subst hf'
      cases q with
      | inl xw => exact (hgrowP xw s res s' hr).2
      | inr qro => exact (hgrowH qro s res s' hr).2)
    hqP hqH (s := (s₀, false)) (by simp [FlagBad])
  simp only [h0P, h0H, add_zero, mul_zero, zero_add] at hbad
  unfold epsSeed
  ennreal_to_real at hbad
  simpa [inv_pow] using hbad

/-- Named dual-flag oracle state for the adaptive CRT gate-hash bad-event step. -/
structure AdaptiveGateState (State : Type) where
  /-- Underlying protocol or simulator state. -/
  inner : State
  /-- Sticky flag indicating a zero label offset (`u_lbl = 0`). -/
  badZero : Bool
  /-- Sticky flag indicating a complementary private `H_05` gate query. -/
  badGate : Bool

/-- **Adaptive CRT gate-hash bad-event step** (generalizing the non-adaptive `G8 -> G8.5`
decoupling step of `CRTDecoupling` to adaptive multi-proof executions): suppose two stateful
`PVSpec` handlers `hReal` and `hIdeal` over `AdaptiveGateState` are
`ProbOracleComp.IdenticalUntilBad` with respect to `badZero || badGate`, and whenever `¬ badZero`
and `badGate` holds on a supported ideal execution, the projected `IdealPVState` satisfies
`PrefixHit`. Then
`Game.advantage realGame idealGame ≤ Pr_Ideal[badZero] + Pr_Ideal[PrefixHit]`. -/
theorem hop_crtGateHash_adaptive_le
    {Stmt WitPre WitSuf Proof ROQuery SimState : Type} {ROResp : ROQuery → Type}
    {State : Type}
    (projIdeal : State → IdealPVState SimState WitPre)
    (hReal hIdeal : (q : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery) →
      StateT (AdaptiveGateState State) PMF (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp q))
    (prog : ProbOracleComp (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp) Bool)
    (s₀ : State)
    (hiub : ProbOracleComp.IdenticalUntilBad hReal hIdeal
      (fun st : AdaptiveGateState State => st.badZero = true ∨ st.badGate = true))
    (hgate_imp_hit : ∀ a st,
      (a, st) ∈ (ProbOracleComp.runWith hIdeal prog ⟨s₀, false, false⟩).support →
      st.badZero = false → st.badGate = true →
      PrefixHit (projIdeal st.inner).validPrefixes (projIdeal st.inner).guesses) :
    (Game.advantage
      ((ProbOracleComp.runWith hReal prog ⟨s₀, false, false⟩).map Prod.fst)
      ((ProbOracleComp.runWith hIdeal prog ⟨s₀, false, false⟩).map Prod.fst) : ℝ) ≤
      ((ProbOracleComp.runWith hIdeal prog ⟨s₀, false, false⟩).toOuterMeasure
        {r | r.2.badZero = true}).toReal +
      ((ProbOracleComp.runWith hIdeal prog ⟨s₀, false, false⟩).toOuterMeasure
        {r | PrefixHit (projIdeal r.2.inner).validPrefixes
          (projIdeal r.2.inner).guesses}).toReal := by
  have habs := hiub.abs_sub_le prog ⟨s₀, false, false⟩ (fun x => PMF.pure x.1) true
  rw [hiub.bad_eq] at habs
  have hmap (h : (q : (Stmt × (WitPre × WitSuf)) ⊕ ROQuery) →
      StateT (AdaptiveGateState State) PMF (PVSpec Stmt WitPre WitSuf Proof ROQuery ROResp q)) :
      ((ProbOracleComp.runWith h prog ⟨s₀, false, false⟩).bind
        (fun x => PMF.pure x.1) true).toReal =
      (Game.succProbability ((ProbOracleComp.runWith h prog ⟨s₀, false, false⟩).map Prod.fst) :
        ℝ) := by
    rw [Game.coe_succProbability, PMF.map]
    rfl
  rw [Game.coe_advantage, ← hmap hReal, ← hmap hIdeal]
  refine habs.trans ?_
  set μ := ProbOracleComp.runWith hIdeal prog ⟨s₀, false, false⟩
  let E₁ : Set (Bool × AdaptiveGateState State) := {x | x.2.badZero = true}
  let E₂ : Set (Bool × AdaptiveGateState State) :=
    {x | PrefixHit (projIdeal x.2.inner).validPrefixes (projIdeal x.2.inner).guesses}
  have hsub : μ.toOuterMeasure {x | x.2.badZero = true ∨ x.2.badGate = true} ≤
      μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ := by
    have h1 : μ.toOuterMeasure {x | x.2.badZero = true ∨ x.2.badGate = true} ≤
        μ.toOuterMeasure (E₁ ∪ E₂) := by
      classical
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ μ.support
      · by_cases hbad : x.2.badZero = true ∨ x.2.badGate = true
        · have hmem : x ∈ E₁ ∪ E₂ := by
            rcases hbad with h0 | h2
            · exact Or.inl h0
            · by_cases h0 : x.2.badZero = true
              · exact Or.inl h0
              · exact Or.inr (hgate_imp_hit x.1 x.2 hx (Bool.eq_false_iff.mpr h0) h2)
          rw [Set.indicator_of_mem hbad, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hbad]
          exact zero_le
      · rw [Set.indicator_apply, Set.indicator_apply, (PMF.apply_eq_zero_iff μ x).mpr hx]
        split_ifs <;> exact le_rfl
    exact h1.trans (MeasureTheory.measure_union_le _ _)
  ennreal_to_real using hsub

end Theorem3BuildingBlocks

end Cslib.Crypto.AnonymousToken.VoleVitH
