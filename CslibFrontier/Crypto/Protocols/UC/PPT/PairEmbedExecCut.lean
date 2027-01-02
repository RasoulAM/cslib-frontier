/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.RealizePPT

/-!
# Execution-capped (`Profile.execCut`) pairwise UC embedding and composition

Original library infrastructure (no cited theorem) toward `#6043` and `#10521` (related: `#5293`,
`#11047`): lifts two-party-to-`n`-party pairwise UC embedding (`Protocol.embedPair`,
`embedDummySim`, `restrictPairEnv`) and single-child pair-embedded subroutine composition
(`compose ρ (π.embedPair p0 p1 hne)`) to `Computational.Profile.execCut` over `WordPort.party`.
Ideal functionalities lift via `IdealFunctionality.toProtocol_embedPair`.

## Model boundary

Fixed-`n`-party (`[NeZero n]`, `p0 ≠ p1` forces `n ≥ 2`), static-corruption, pull-based, uniform
strict-PPT word-port UC model; `n` is constant in `κ`, and `Computational.Close` uses uniform
strict-PPT auxiliary-input samplers (`IsPPTOn encUnary encBits`), not non-uniform advice. No
equivalence with ITM UC ([Canetti2020]) is claimed and no hardness assumption is used.

* `ProtocolCap` transfers across `Protocol.embedPair` and `embedDummySim` unconditionally (`↔`).
  `AdversaryCap` quantifies over arbitrary imported oracles of `liftAdversary`, which may return
  `some _` on an inert party `i ∉ {p0, p1}`; it pulls back unconditionally, lifts as an `↔` under
  `PairActivePartyEnv` (automatic for `n = 2`), and fails to lift unconditionally whenever an inert
  party exists (proved in
  `CslibFrontier/Crypto/Protocols/UC/PPT/PairEmbedExecCut/Separations.lean`).
* `pairEmbedCostExecCutSource` retains `AdversaryRequestCostBounded` for stateful reply-bounded
  simulators (dropped for subsingleton state in `embedPair_boundedEmulation_of_subsingleton`).
  `pairEmbedSteadyExecCutSource` retains `SteadyAdversaryAdmissible` and `HasPolyRequestCost` to
  drop `Machine.IsReplyBounded` on `π, φ, S`. Single-child `compose` theorems assume reply-bounded
  `ρ, π, φ, S`; non-reply-bounded `compose` is out of scope here.
* `WithinPPTEnv` drops PTM halting time, so `ConcreteProfile.ofPPTBudget` witnesses are statistical
  in `(Z, draw)` with `pairRestrictBudget` (`reqLen + 2`, `1 ≤ b.replyCap` for the 1-bit inert
  routed reply `[false]`). Asymptotic lifts use `Environment.IsPPT.restrictPairEnv` directly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pairEmbedCostExecCutSource`,
  `Cslib.Crypto.Protocols.UC.pairEmbedSteadyExecCutSource`: `Profile.execCut` source profiles.
* `Cslib.Crypto.Protocols.UC.PairActivePartyEnv`: direct party queries target only `{p0, p1}`.
* `Cslib.Crypto.Protocols.UC.pairRestrictBudget`: `PPTEnvBudget` transformer (`reqLen + 2`).

## Main results

* **Transport:** `Protocol.IsPPT.embedPair`, `Environment.IsPPT.restrictPairEnv`,
  `isCostBounded_restrictPairEnv`, `hasPolyRequestCost_restrictPairEnv`,
  `Computational.WithinPPTEnv.restrictPairEnv`.
* **Reply bounds & caps:** `restrictPairEnv_absorbAdversary_embedDummySim`,
  `Machine.isReplyBounded_embedPair_iff`, `Machine.isReplyBounded_embedDummySim_iff`,
  `Computational.protocolCap_embedPair_iff`,
  `Computational.protocolCap_embedPair_embedDummySim_iff`,
  `Computational.protocolCap_embedPair_compSim_iff`,
  `Computational.adversaryCap_restrictPairEnv_of_embedDummySim`,
  `Computational.adversaryCap_embedDummySim_iff_of_active`,
  `Computational.execCap_embedPair_dummy_iff`,
  `Computational.execCap_embedPair_embedDummySim_iff_of_active`,
  `Computational.execCap_embedPair_compSim_of_cost`.
* **Concrete & asymptotic lifting and composition:**
  `embedPair_execCut_concreteDummyWitness_of_replyBounded`,
  `embedPair_execCut_concreteWitness_of_replyBounded`,
  `compose_embedPair_execCut_concreteWitness_of_replyBounded`,
  `embedPair_execCut_dummyWitness_of_active`, `embedPair_two_execCut_dummyWitness`,
  `embedPair_execCut_dummyWitness_of_replyBounded`, `embedPair_steady_execCut_dummyWitness`,
  `embedPair_execCut_emulatesOn_of_replyBounded`, `embedPair_boundedEmulation_of_subsingleton`,
  `embedPair_steady_execCut_emulatesOn`, `embedPair_steady_execCut_harden_of_all`,
  `compose_embedPair_execCut_emulatesOn_of_replyBounded`.
* **Closed strict-PPT output laws:** `isPPT_exec_embedPair_of_execCap`,
  `isPPT_exec_embedPair_compSim_of_reachable`, `isPPT_exec_embedPair_compSim_of_cost`.

Sharp `#10521` echo-doubling and inert-party separations together with inline boundary and
non-vacuity examples live in
`CslibFrontier/Crypto/Protocols/UC/PPT/PairEmbedExecCut/Separations.lean`.

## Interface lemmas

* `pairEmbedCostExecCutSource_eligible_dummy`, `pairEmbedSteadyExecCutSource_eligible_dummy`,
  `pairEmbedSteadyExecCutSource_tests_of_cost`, `pairActivePartyEnv_two`,
  `close_embedPair_of_dummy`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: model context only.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 3.1,
  3.11: concrete security reductions and resource mapping.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime
open _root_.Turing _root_.Turing.MultiTapeTM Computational
open scoped NNReal

/-! ### 1. Profiles, active-party predicate, and dummy admission -/

section Profiles
variable {n : ℕ} {In Out NQ NR Q R : Type}

/-- `Profile.execCut` source profile with `AdversaryRequestCostBounded` (`#5293`, `#10521`). -/
@[expose] def pairEmbedCostExecCutSource (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (control : WordPort Q R) (X : Protocol n In Out NQ NR) :
    Profile n In Out NQ NR Q R :=
  { Profile.execCut party net control X with
    adversary := AdversaryRequestCostBounded (party.sum net) control }

/-- `Profile.execCut` source profile with `SteadyAdversaryAdmissible` and `HasPolyRequestCost`
testers (`#5293`, `#10521`), avoiding global `Machine.IsReplyBounded` assumptions. -/
@[expose] def pairEmbedSteadyExecCutSource (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (control : WordPort Q R) (X : Protocol n In Out NQ NR) :
    Profile n In Out NQ NR Q R :=
  { (Profile.execCut party net control X).andTester
      (fun _ _ Z => HasPolyRequestCost party control Z) with
    adversary := SteadyAdversaryAdmissible (party.sum net) control }

/-- Environment issues direct party queries only to `p0` or `p1` (control queries unconstrained). -/
@[expose] def PairActivePartyEnv (p0 p1 : Fin n) (Z : Environment n In Out Q R) : Prop :=
  ∀ κ z, (Z κ z).QueriesSatisfy (Sum.elim (fun pq => pq.1 = p0 ∨ pq.1 = p1) fun _ => True)

/-- `PPTEnvBudget` transformer for `restrictPairEnv`, adding `2` bits to `reqLen`. -/
@[expose] def pairRestrictBudget (b : PPTEnvBudget) : PPTEnvBudget :=
  ⟨b.queries, b.reqLen + 2, b.replyCap, b.auxLen⟩

/-- `dummyAdversary` is eligible in `pairEmbedCostExecCutSource`. -/
theorem pairEmbedCostExecCutSource_eligible_dummy (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (X : Protocol n In Out NQ NR) :
    (pairEmbedCostExecCutSource party net (party.sum net) X).Eligible
      (party.sum net) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, adversaryRequestCostBounded_dummyAdversary n _⟩

/-- `dummyAdversary` is eligible in `pairEmbedSteadyExecCutSource`. -/
theorem pairEmbedSteadyExecCutSource_eligible_dummy (party : WordPort (Fin n × In) (Option Out))
    (net : WordPort NQ NR) (X : Protocol n In Out NQ NR) :
    (pairEmbedSteadyExecCutSource party net (party.sum net) X).Eligible
      (party.sum net) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-- Strict-PPT `HasPolyRequestCost` environments are admitted by `pairEmbedSteadyExecCutSource`
against strict-PPT protocols and strict-PPT `AdversaryRequestCostBounded` adversaries. -/
theorem pairEmbedSteadyExecCutSource_tests_of_cost
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NQ NR} {control : WordPort Q R}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    {X : Protocol n In Out NQ NR} (hX : X.IsPPT party net)
    {A : ExecAdversary n In Out NQ NR Q R} (hA : A.IsPPT (party.sum net) control)
    (hAc : AdversaryRequestCostBounded (party.sum net) control A) (C : Finset (Fin n))
    {Z : Environment n In Out Q R} (hZ : Z.IsPPT party control)
    (hZc : HasPolyRequestCost party control Z) :
    (pairEmbedSteadyExecCutSource party net control X).Tests party control A C Z :=
  ⟨hZ, execCap_of_cost party net control hparty hX hA hAc C Z hZc, hZc⟩

/-- Every two-party environment satisfies `PairActivePartyEnv p0 p1` for `p0 ≠ p1`. -/
theorem pairActivePartyEnv_two {p0 p1 : Fin 2} (hne : p0 ≠ p1) (Z : Environment 2 In Out Q R) :
    PairActivePartyEnv p0 p1 Z := fun κ z =>
  ProbOracleComp.QueriesSatisfy.of_forall (fun
    | .inr _ => trivial
    | .inl (i, _) => by fin_cases i <;> fin_cases p0 <;> fin_cases p1 <;> simp_all) (Z κ z)

end Profiles

/-! ### 2. Strict-PPT, request-cost, and `WithinPPTEnv` transport -/

section Transport
variable {n : ℕ} [NeZero n] {In Out NQ NR : Type}

private def partyInPair (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (w : List Bool) : Bool :=
  (pairIndex p0 p1 hne ((WordPort.party (n := n) inPort).queryDecoder.decode w).1).isSome

private theorem remapPartyWord_query (inPort : WordPort In Out) {p0 p1 i : Fin n} {hne : p0 ≠ p1}
    {j : Fin 2} (x : In) (hj : pairIndex p0 p1 hne i = some j) :
    remapPartyWord inPort p0 p1 hne ((WordPort.party (n := n) inPort).query (i, x)) =
      (WordPort.party (n := 2) inPort).query (j, x) := by
  dsimp only [remapPartyWord]
  rw [(WordPort.party (n := n) inPort).queryDecoder.decode_enc, hj]

/-- `Protocol.embedPair` preserves `Protocol.IsPPT` over `WordPort.party inPort`. -/
theorem Protocol.IsPPT.embedPair {inPort : WordPort In Out} {net : WordPort NQ NR}
    {π : Protocol 2 In Out NQ NR} (hπ : π.IsPPT inPort.party net) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    (π.embedPair p0 p1 hne).IsPPT inPort.party net :=
  hπ.elim fun cert => ⟨cert.embedPair p0 p1 hne⟩

private def restrictWordHandler (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (e : EnvParam) : (Unit ⊕ Unit) × List Bool → FunctionOracleComp (Unit ⊕ Unit) (List Bool)
  | (.inl (), w) => if partyInPair inPort p0 p1 hne w then
      List.take e.replyBound <$> ProbOracleComp.query (.inl (), remapPartyWord inPort p0 p1 hne w)
    else pure []
  | (.inr (), w) => if w.headD false then
      List.take e.replyBound <$> ProbOracleComp.query (.inr (), w)
    else if partyInPair inPort p0 p1 hne w.tail then List.take e.replyBound <$>
      ProbOracleComp.query (.inr (), false :: remapPartyWord inPort p0 p1 hne w.tail)
    else pure [false]

private theorem restrictWordHandler_ppt (inPort : WordPort In Out) (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    IsOraclePPTOn (encStatelessHandlerCall encEnvParam (encFinite (Unit ⊕ Unit))) encBits
      (fun x => restrictWordHandler inPort p0 p1 hne x.1 x.2) := by
  let E := encStatelessHandlerCall encEnvParam (encFinite (Unit ⊕ Unit))
  have hin : ComputableInPolyTime (partyInPair inPort p0 p1 hne) encBits encBool :=
    (ComputableInPolyTime.of_finite (fun i : Fin n => (pairIndex p0 p1 hne i).isSome)).comp
      ((ComputableInPolyTime.fst _ _).comp
        (WordPort.party (n := n) inPort).queryDecoder.computableInPolyTime)
  have hrem := computable_remapPartyWord inPort p0 p1 hne
  have hlim : ComputableInPolyTime (fun x : EnvParam × ((Unit ⊕ Unit) × List Bool) =>
      x.1.replyBound) E encUnary := by realize_ppt [E, encStatelessHandlerCall]
  have hw : ComputableInPolyTime (fun x : EnvParam × ((Unit ⊕ Unit) × List Bool) => x.2.2)
      E encBits := by realize_ppt [E, encStatelessHandlerCall]
  refine IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
    (tag := fun x : EnvParam × ((Unit ⊕ Unit) × List Bool) => x.2.1)
    (branch := fun c (x : EnvParam × ((Unit ⊕ Unit) × List Bool)) =>
      restrictWordHandler inPort p0 p1 hne x.1 (c, x.2.2))
    (by realize_ppt [encStatelessHandlerCall]) fun
    | .inl () => IsOraclePPTOn.cond (hin.comp hw)
        (IsOraclePPTOn.query_take (Sum.inl ()) (hrem.comp hw) hlim)
        (ComputableInPolyTime.const []).isOraclePPTOn
    | .inr () => IsOraclePPTOn.cond (by realize_ppt [encStatelessHandlerCall])
        (IsOraclePPTOn.query_take (Sum.inr ()) hw hlim)
        (IsOraclePPTOn.cond (hin.comp (ComputableInPolyTime.bitsTail.comp hw))
          (IsOraclePPTOn.query_take (Sum.inr ())
            (show ComputableInPolyTime (fun x : EnvParam × ((Unit ⊕ Unit) × List Bool) =>
              false :: remapPartyWord inPort p0 p1 hne x.2.2.tail) E encBits by
                realize_ppt [E, encStatelessHandlerCall]) hlim)
          (ComputableInPolyTime.const [false]).isOraclePPTOn)

/-- `restrictPairEnv` preserves `Environment.IsPPT` over `WordPort.party inPort`. -/
theorem Environment.IsPPT.restrictPairEnv {inPort : WordPort In Out} {net : WordPort NQ NR}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    (hZ : Z.IsPPT inPort.party (inPort.party.sum net)) :
    (UC.restrictPairEnv p0 p1 hne Z).IsPPT inPort.party (inPort.party.sum net) := by
  let prep : EnvParam → EnvParam := fun e => ⟨e.secParam, e.replyBound + 1, e.aux⟩
  refine (hZ.isOraclePPTOn_simulate (prepare := prep) (by realize_ppt [prep])
    (restrictWordHandler_ppt inPort p0 p1 hne)).of_eq fun e => ?_
  let pN := WordPort.party (n := n) inPort
  let iN := WordInterface.exec pN (pN.sum net)
  let p2 := WordPort.party (n := 2) inPort
  let h := restrictWordHandler inPort p0 p1 hne e
  have htake (c : (Unit ⊕ Unit) × List Bool) : List.take (e.replyBound + 1) <$>
      (List.take e.replyBound <$> (ProbOracleComp.query c : FunctionOracleComp _ _)) =
      List.take e.replyBound <$> ProbOracleComp.query c :=
    (Functor.map_map _ _ _).trans (congrArg (· <$> _) (funext fun u => by
      simp only [List.take_take, Nat.min_eq_right (Nat.le_succ _)]))
  have hsim (q) : ProbOracleComp.simulate h (iN.lowerQuery (e.replyBound + 1) q) =
      iN.decodeReply q <$> (List.take (e.replyBound + 1) <$> h (iN.channel q, iN.request q)) :=
    (ProbOracleComp.simulate_map _ _ _).trans (congrArg _
      ((ProbOracleComp.simulate_map _ _ _).trans (congrArg _ (ProbOracleComp.simulate_query _ _))))
  have hR : ProbOracleComp.lowerWith (.exec p2 (p2.sum net)) e.replyBound
      (UC.restrictPairEnv p0 p1 hne Z e.secParam e.aux) = ProbOracleComp.simulate (fun q =>
        ProbOracleComp.simulate ((WordInterface.exec p2 (p2.sum net)).lowerQuery e.replyBound)
          (restrictQuery p0 p1 hne q)) (Z e.secParam e.aux) :=
    (congrArg _ (restrictPairEnv_eq_simulate p0 p1 hne Z _ _)).trans
      (ProbOracleComp.simulate_simulate _ _ _)
  refine (ProbOracleComp.simulate_simulate _ _ _).trans
    ((congrArg (ProbOracleComp.simulate · _) (funext fun q => (hsim q).trans ?_)).trans hR.symm)
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · change pN.replyDecoder.decode <$> (List.take (e.replyBound + 1) <$>
      h (.inl (), pN.query (i, x))) = _
    simp only [h, pN, restrictWordHandler, partyInPair,
      (WordPort.party (n := n) inPort).queryDecoder.decode_enc, restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, map_pure, List.take_nil,
        ProbOracleComp.simulate_pure]
      exact congrArg (pure : _ → FunctionOracleComp _ _) (pN.replyDecoder.decode_enc none)
    | some j =>
      simp only [Option.isSome_some, ↓reduceIte, remapPartyWord_query inPort x hj, htake]
      exact (ProbOracleComp.simulate_query _ _).symm
  · change (pN.sum net).replyDecoder.decode <$> (List.take (e.replyBound + 1) <$>
      h (.inr (), false :: pN.query (i, x))) = _
    simp only [h, pN, restrictWordHandler, List.headD_cons, List.tail_cons, Bool.false_eq_true,
      ↓reduceIte, partyInPair, (WordPort.party (n := n) inPort).queryDecoder.decode_enc,
      restrictQuery]
    cases hj : pairIndex p0 p1 hne i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, map_pure, List.take_succ_cons,
        List.take_nil, ProbOracleComp.simulate_pure]
      exact congrArg (pure : _ → FunctionOracleComp (Unit ⊕ Unit) _)
        ((pN.sum net).replyDecoder.decode_enc (.inl none))
    | some j =>
      simp only [Option.isSome_some, ↓reduceIte, remapPartyWord_query inPort x hj, htake]
      exact (ProbOracleComp.simulate_query _ _).symm
  · change (pN.sum net).replyDecoder.decode <$> (List.take (e.replyBound + 1) <$>
      h (.inr (), true :: net.query nq)) = _
    simp only [h, restrictWordHandler, List.headD_cons, ↓reduceIte, htake]
    exact (ProbOracleComp.simulate_query _ _).symm

/-- `restrictPairEnv` multiplies total `WordInterface.requestCost` by at most `3`. -/
theorem isCostBounded_restrictPairEnv (inPort : WordPort In Out) (net : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)} {κ B : ℕ} {z : List Bool}
    (h : OracleComp.IsCostBounded
      (WordInterface.exec inPort.party (inPort.party.sum net)).requestCost (Z κ z) B) :
    OracleComp.IsCostBounded
      (WordInterface.exec inPort.party (inPort.party.sum net)).requestCost
      (restrictPairEnv p0 p1 hne Z κ z) (B * 3) := by
  let pN := WordPort.party (n := n) inPort
  let p2 := WordPort.party (n := 2) inPort
  refine (h.mul_of_le (cost' := fun op =>
    (WordInterface.exec pN (pN.sum net)).requestCost op * 3) fun _ => le_rfl).interpret ?_
  rintro (_ | (⟨i, x⟩ | (⟨i, x⟩ | nq)))
  · exact .query _
  · dsimp only [OracleComp.sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i with
    | none => exact .pure _ _
    | some j =>
      refine (OracleComp.IsCostBounded.query _).mono ?_
      have hl : (p2.query (j, x)).length ≤ (pN.query (i, x)).length + 2 :=
        length_partyQuery_two_le inPort j i x
      change (p2.query (j, x)).length + 1 ≤ ((pN.query (i, x)).length + 1) * 3
      omega
  · dsimp only [OracleComp.sumHandler, restrictQuery]
    cases pairIndex p0 p1 hne i with
    | none => exact .pure _ _
    | some j =>
      refine (OracleComp.IsCostBounded.query _).mono ?_
      have hl : (p2.query (j, x)).length ≤ (pN.query (i, x)).length + 2 :=
        length_partyQuery_two_le inPort j i x
      change (p2.query (j, x)).length + 1 + 1 ≤ ((pN.query (i, x)).length + 1 + 1) * 3
      omega
  · exact (OracleComp.IsCostBounded.query _).mono (Nat.le_mul_of_pos_right _ (by omega))

/-- `restrictPairEnv` preserves `HasPolyRequestCost` over `WordPort.party inPort`. -/
theorem hasPolyRequestCost_restrictPairEnv (inPort : WordPort In Out) (net : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)}
    (hZ : HasPolyRequestCost inPort.party (inPort.party.sum net) Z) :
    HasPolyRequestCost inPort.party (inPort.party.sum net) (restrictPairEnv p0 p1 hne Z) :=
  let ⟨B, hB, hZB⟩ := hZ
  ⟨fun p => B p * 3, by realize_ppt,
    fun κ z => isCostBounded_restrictPairEnv inPort net p0 p1 hne (hZB κ z)⟩

/-- Concrete `WithinPPTEnv` transport across `restrictPairEnv` (`1 ≤ b.replyCap` covers the 1-bit
inert routed reply `[false]`). -/
theorem Computational.WithinPPTEnv.restrictPairEnv {inPort : WordPort In Out} {net : WordPort NQ NR}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {κ : ℕ} {b : PPTEnvBudget}
    {Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)} {draw : Sampler}
    (hrc : 1 ≤ b.replyCap) (h : WithinPPTEnv inPort.party (inPort.party.sum net) κ b Z draw) :
    WithinPPTEnv inPort.party (inPort.party.sum net) κ (pairRestrictBudget b)
      (UC.restrictPairEnv p0 p1 hne Z) draw := by
  rcases h with ⟨haux, Z', hZq, hZr, hEq⟩
  let pN := WordPort.party (n := n) inPort
  let p2 := WordPort.party (n := 2) inPort
  refine ⟨haux, UC.restrictPairEnv p0 p1 hne Z', fun κ' z' => (hZq κ' z').interpret (fun
      | .inl _ | .inr (.inr (.inr _)) => .query _
      | .inr (.inl (i, _)) | .inr (.inr (.inl (i, _))) => by
        dsimp only [OracleComp.sumHandler, restrictQuery]
        cases pairIndex p0 p1 hne i <;> first | exact .pure _ 1 | exact .query _),
    fun κ' z' => restrictPairEnv_eq_simulate p0 p1 hne Z' κ' z' ▸
      (hZr κ' z').simulate (fun q hq => by
        rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
        · dsimp only [restrictQuery]
          cases pairIndex p0 p1 hne i with
          | none => exact .pure _
          | some j => exact .query ((length_partyQuery_two_le inPort j i x).trans
              (Nat.add_le_add_right hq 2))
        · dsimp only [restrictQuery]
          cases pairIndex p0 p1 hne i with
          | none => exact .pure _
          | some j =>
            refine .query ?_
            have hl : (p2.query (j, x)).length ≤ (pN.query (i, x)).length + 2 :=
              length_partyQuery_two_le inPort j i x
            have hq' : (pN.query (i, x)).length + 1 ≤ b.reqLen := hq
            change (p2.query (j, x)).length + 1 ≤ b.reqLen + 2
            omega
        · exact .query (Nat.le_trans hq (Nat.le_add_right _ 2))),
    fun z hz σ oracle inv hstep s hs => ?_⟩
  rw [restrictPairEnv_eq_simulate, restrictPairEnv_eq_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  refine hEq z hz (fun q => ProbOracleComp.runWith oracle (restrictQuery p0 p1 hne q)) inv
    (fun q st hst x hx => ?_) s hs
  rcases q with ⟨i, xq⟩ | ⟨⟨i, xq⟩ | nq⟩
  · cases hj : pairIndex p0 p1 hne i <;> simp only [restrictQuery, hj] at hx
    · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
      exact hx ▸ ⟨Nat.zero_le _, hst⟩
    · exact hstep (.inl (_, xq)) st hst x (by rwa [queryParty, ProbOracleComp.runWith_query] at hx)
  · cases hj : pairIndex p0 p1 hne i <;> simp only [restrictQuery, hj] at hx
    · rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
      exact hx ▸ ⟨hrc, hst⟩
    · exact hstep (.inr (.inl (_, xq))) st hst x
        (by rwa [queryAdv, ProbOracleComp.runWith_query] at hx)
  · exact hstep (.inr (.inr nq)) st hst x
      (by rwa [restrictQuery, queryAdv, ProbOracleComp.runWith_query] at hx)

end Transport

/-! ### 3. Reply bounds and `ProtocolCap` / `AdversaryCap` / `ExecCap` transfer -/

private def liftPairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (p : PPTParam 2) : PPTParam n :=
  ⟨p.secParam, p.replyBound, p.corrupted.map (pairEmb p0 p1 hne)⟩

private theorem pairCorrupt_liftPairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) (p : PPTParam 2) :
    pairCorrupt p0 p1 hne (liftPairParam p0 p1 hne p).corrupted = p.corrupted := by
  ext j
  simp only [liftPairParam, mem_pairCorrupt, Finset.mem_map, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right]

private theorem computable_liftPairParam {n : ℕ} (p0 p1 : Fin n) (hne : p0 ≠ p1) :
    ComputableInPolyTime (liftPairParam p0 p1 hne) (encPPTParam 2) (encPPTParam n) := by
  have hc : ComputableInPolyTime (fun C : Finset (Fin 2) => C.map (pairEmb p0 p1 hne))
      (encFinite (Finset (Fin 2))) (encFinite (Finset (Fin n))) := .of_finite _
  realize_ppt [liftPairParam]

/-- Restricting `absorbAdversary C (embedDummySim p0 p1 hne S) Z` equals absorbing `S` at
`pairCorrupt p0 p1 hne C` into `restrictPairEnv p0 p1 hne Z`. -/
theorem restrictPairEnv_absorbAdversary_embedDummySim {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)) :
    restrictPairEnv p0 p1 hne (absorbAdversary C (embedDummySim p0 p1 hne S) Z) =
      absorbAdversary (pairCorrupt p0 p1 hne C) S (restrictPairEnv p0 p1 hne Z) := by
  funext κ z
  have hret : ∀ {α : Type}
      (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂)) α),
      ProbOracleComp.simulate (restrictQuery p0 p1 hne)
          (Machine.liftRightProgram (partySpec n In Out) (liftRoutedProgram p0 p1 hne prog)) =
        Machine.liftRightProgram (partySpec 2 In Out) prog := fun prog => by
    rw [Machine.liftRightProgram_eq_simulate, Machine.liftRightProgram_eq_simulate,
      liftRoutedProgram_eq_simulate, ProbOracleComp.simulate_simulate,
      ProbOracleComp.simulate_simulate]
    refine congrArg (ProbOracleComp.simulate · prog) (funext fun q => ?_)
    rcases q with ⟨j, x⟩ | nq <;>
      simp only [ProbOracleComp.simulate_query, embedRoutedNetQ, restrictQuery, pairIndex_pairEmb,
        queryAdv]
  rw [restrictPairEnv_eq_simulate]
  dsimp only [absorbAdversary]
  rw [restrictPairEnv_eq_simulate]
  refine (Machine.link_simulate_left (liftAdversary (S κ (pairCorrupt p0 p1 hne C)))
    (liftAdversary (embedDummySim p0 p1 hne S κ C)) (fun s => s)
    (restrictQuery p0 p1 hne) (restrictQuery p0 p1 hne) (id_map' _).symm
    (fun q s => ?_) (Z κ z)).symm
  have hid : ∀ {α : Type} (m : ProbOracleComp (protocolSpec 2 In Out (RoutedNetQ 2 In NQ₂)
      (RoutedNetR Out NR₂)) (α × (S κ (pairCorrupt p0 p1 hne C)).State)),
      Prod.map _root_.id (fun t => t) <$> m = m := fun m => by
    change Prod.map _root_.id _root_.id <$> m = m
    rw [Prod.map_id, id_map]
  refine Eq.trans ?_ (hid _).symm
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · have hR := (congrArg (ProbOracleComp.simulate (restrictQuery p0 p1 hne))
      (liftAdversary_handle_inl (Out := Out) (embedDummySim p0 p1 hne S κ C) (i, x) s)).trans
      ((ProbOracleComp.simulate_map _ _ _).trans (congrArg _ (ProbOracleComp.simulate_query _ _)))
    refine Eq.trans ?_ hR.symm
    cases hj : pairIndex p0 p1 hne i <;> simp only [restrictQuery, hj]
    · exact (Machine.runFrom_pure _ _ _).trans (map_pure _ _).symm
    · exact (Machine.runFrom_query _ _ _).trans
        (liftAdversary_handle_inl (Out := Out) (S κ (pairCorrupt p0 p1 hne C)) _ s)
  · cases hj : pairIndex p0 p1 hne i
    · simp only [restrictQuery, liftAdversary, Machine.liftRight, embedDummySim, StateT.run, hj,
        Machine.liftRightProgram_pure, ProbOracleComp.simulate_pure]
      exact Machine.runFrom_pure _ _ _
    · simp only [restrictQuery, liftAdversary, Machine.liftRight, embedDummySim, StateT.run, hj]
      exact (Machine.runFrom_query _ _ _).trans (hret _).symm
  · exact (Machine.runFrom_query _ _ _).trans (hret _).symm

section Caps
variable {n : ℕ} [NeZero n] {In Out NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}

/-- `Protocol.embedPair` is globally `Machine.IsReplyBounded` iff `π` is. -/
theorem Machine.isReplyBounded_embedPair_iff (inPort : WordPort In Out) (net : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) :
    Machine.IsReplyBounded (π.embedPair p0 p1 hne) .empty (.protocol inPort.party net) ↔
      Machine.IsReplyBounded π .empty (.protocol inPort.party net) := by
  refine ⟨fun ⟨bd, hbd, hle⟩ => ⟨fun p => bd (liftPairParam p0 p1 hne p),
      hbd.comp (computable_liftPairParam p0 p1 hne).polyBounded_length, fun p q => ?_⟩,
    fun ⟨bd, hbd, hle⟩ => ⟨fun p => bd (pairParam p0 p1 hne p),
      hbd.comp (computable_pairParam p0 p1 hne).polyBounded_length, fun p q s x hx => ?_⟩⟩
  · have haux : ∀ C₂, pairCorrupt p0 p1 hne (liftPairParam p0 p1 hne p).corrupted = C₂ →
        ∀ (s : (π p.secParam C₂).State) x, x ∈ OracleComp.support (ProbOracleComp.lowerWith .empty
          p.replyBound (((π p.secParam C₂).handle q).run s)) →
          ((WordInterface.protocol (WordPort.party (n := 2) inPort) net).reply q x.1).length ≤
            bd (liftPairParam p0 p1 hne p) := by
      rintro _ rfl s x hx
      rcases q with ⟨j, inp⟩ | nq
      · have hh : ((π.embedPair p0 p1 hne p.secParam (liftPairParam p0 p1 hne p).corrupted).handle
            (.inl (pairEmb p0 p1 hne j, inp))).run s = ((π p.secParam _).handle (.inl (j, inp))).run
            s := by simp only [Protocol.embedPair, pairIndex_pairEmb]
        exact hle (liftPairParam p0 p1 hne p) (.inl (pairEmb p0 p1 hne j, inp)) s x (hh.symm ▸ hx)
      · exact hle (liftPairParam p0 p1 hne p) (.inr nq) s x hx
    exact haux p.corrupted (pairCorrupt_liftPairParam p0 p1 hne p)
  · rcases q with ⟨i, inp⟩ | nq
    · cases hj : pairIndex p0 p1 hne i <;> simp only [Protocol.embedPair, hj] at hx
      · exact (WordInterface.eq_of_mem_lowerWith_pure hx) ▸ Nat.zero_le _
      · exact hle (pairParam p0 p1 hne p) (.inl (_, inp)) s x hx
    · exact hle (pairParam p0 p1 hne p) (.inr nq) s x hx

private theorem support_lowerWith_liftRoutedProgram {α : Type} (inPort : WordPort In Out)
    (net : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1) (b : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
        (.net ((WordPort.party (n := n) inPort).sum net)) b (liftRoutedProgram p0 p1 hne prog)) =
      OracleComp.support (ProbOracleComp.lowerWith
        (.net ((WordPort.party (n := 2) inPort).sum net)) b prog) := by
  rw [liftRoutedProgram_eq_simulate]
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    ext x
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample, OracleComp.support,
      OracleComp.mem_supportWith_bind_iff] at ih ⊢
    exact exists_congr fun u => and_congr_right fun _ => Set.ext_iff.mp (ih u) x
  | query_bind q _ ih =>
    ext x
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.lowerWith_bind, OracleComp.support,
      OracleComp.mem_supportWith_bind_iff] at ih ⊢
    refine exists_congr fun r => and_congr ?_ (Set.ext_iff.mp (ih r) x)
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.net, OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
      Set.mem_univ, true_and]
    rfl

/-- `embedDummySim` is globally `Machine.IsReplyBounded` iff `S` is. -/
theorem Machine.isReplyBounded_embedDummySim_iff (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)) :
    Machine.IsReplyBounded (embedDummySim p0 p1 hne S)
        (.net (inPort.party.sum netOut)) (.net (inPort.party.sum netIn)) ↔
      Machine.IsReplyBounded S
        (.net (inPort.party.sum netOut)) (.net (inPort.party.sum netIn)) := by
  refine ⟨fun ⟨bd, hbd, hle⟩ => ⟨fun p => bd (liftPairParam p0 p1 hne p),
      hbd.comp (computable_liftPairParam p0 p1 hne).polyBounded_length, fun p q => ?_⟩,
    fun ⟨bd, hbd, hle⟩ => ⟨fun p => bd (pairParam p0 p1 hne p) + 1,
      (hbd.comp (computable_pairParam p0 p1 hne).polyBounded_length).add (.const 1),
      fun p q s x hx => ?_⟩⟩
  · have haux : ∀ C₂, pairCorrupt p0 p1 hne (liftPairParam p0 p1 hne p).corrupted = C₂ →
        ∀ (s : (S p.secParam C₂).State) x, x ∈ OracleComp.support (ProbOracleComp.lowerWith
          (.net ((WordPort.party (n := 2) inPort).sum netOut)) p.replyBound
          (((S p.secParam C₂).handle q).run s)) →
          (((WordPort.party (n := 2) inPort).sum netIn).reply x.1).length ≤
            bd (liftPairParam p0 p1 hne p) := by
      rintro _ rfl s x hx
      have hx' := (support_lowerWith_liftRoutedProgram inPort netOut p0 p1 hne p.replyBound _).symm
        ▸ hx
      rcases q with ⟨j, inp⟩ | nq
      · have hh : ((embedDummySim p0 p1 hne S p.secParam (liftPairParam p0 p1 hne p).corrupted
            ).handle (.inl (pairEmb p0 p1 hne j, inp))).run s =
            liftRoutedProgram p0 p1 hne (((S p.secParam _).handle (.inl (j, inp))).run s) := by
          simp only [embedDummySim, StateT.run, pairIndex_pairEmb]
        exact hle (liftPairParam p0 p1 hne p) (.inl (pairEmb p0 p1 hne j, inp)) s x (hh.symm ▸ hx')
      · exact hle (liftPairParam p0 p1 hne p) (.inr nq) s x hx'
    exact haux p.corrupted (pairCorrupt_liftPairParam p0 p1 hne p)
  · rcases q with ⟨i, inp⟩ | nq
    · cases hj : pairIndex p0 p1 hne i <;> simp only [embedDummySim, StateT.run, hj] at hx
      · exact (WordInterface.eq_of_mem_lowerWith_pure hx) ▸ Nat.le_add_left 1 _
      · exact (hle (pairParam p0 p1 hne p) (.inl (_, inp)) s x
          ((support_lowerWith_liftRoutedProgram inPort netOut p0 p1 hne p.replyBound _) ▸ hx)).trans
          (Nat.le_succ _)
    · exact (hle (pairParam p0 p1 hne p) (.inr nq) s x
        ((support_lowerWith_liftRoutedProgram inPort netOut p0 p1 hne p.replyBound _) ▸ hx)).trans
        (Nat.le_succ _)

private theorem repliesFitOn_restrict {ιIN ιI2 α State : Type} {IN : ιIN → Type} {I2 : ιI2 → Type}
    (inPort : WordPort In Out) (net : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {mN : Machine IN (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR))}
    {m2 : Machine I2 (execSpec 2 In Out (RoutedNetQ 2 In NQ) (RoutedNetR Out NR))}
    (f : m2.State → mN.State) {iIN : WordInterface IN} {iI2 : WordInterface I2} {b L : ℕ}
    {oN : iIN.Channel × List Bool → StateT State PMF (List Bool)}
    {o2 : iI2.Channel × List Bool → StateT State PMF (List Bool)}
    (P : (Fin n × In) ⊕ RoutedNetQ n In NQ → Prop)
    (hnoneR : ∀ i x, pairIndex p0 p1 hne i = none → ∀ s t,
      ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
        ((mN.handle (.inr (.inl (i, x)))).run (f s))) t = PMF.pure ((.inl none, f s), t))
    (hsomeP : ∀ i x j, pairIndex p0 p1 hne i = some j → ∀ s t,
      ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
        ((mN.handle (.inl (i, x))).run (f s))) t =
      (ProbOracleComp.runWith o2 (ProbOracleComp.lowerWith iI2 b
        ((m2.handle (.inl (j, x))).run s)) t).map fun y => ((y.1.1, f y.1.2), y.2))
    (hsomeR : ∀ i x j, pairIndex p0 p1 hne i = some j → ∀ s t,
      ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
        ((mN.handle (.inr (.inl (i, x)))).run (f s))) t =
      (ProbOracleComp.runWith o2 (ProbOracleComp.lowerWith iI2 b
        ((m2.handle (.inr (.inl (j, x)))).run s)) t).map fun y => ((y.1.1, f y.1.2), y.2))
    (hnet : ∀ nq s t,
      ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
        ((mN.handle (.inr (.inr nq))).run (f s))) t =
      (ProbOracleComp.runWith o2 (ProbOracleComp.lowerWith iI2 b
        ((m2.handle (.inr (.inr nq))).run s)) t).map fun y => ((y.1.1, f y.1.2), y.2))
    (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) α)
    (s : m2.State) (t : State) :
    let iEN := WordInterface.exec (WordPort.party (n := n) inPort)
      ((WordPort.party (n := n) inPort).sum net)
    let iE2 := WordInterface.exec (WordPort.party (n := 2) inPort)
      ((WordPort.party (n := 2) inPort).sum net)
    ((∀ i x, pairIndex p0 p1 hne i = none → ∀ s t, ((none, f s), t) ∈
        (ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
          ((mN.handle (.inl (i, x))).run (f s))) t).support) →
      RepliesFitOn mN iIN iEN b L oN prog (f s) t →
      RepliesFitOn m2 iI2 iE2 b L o2 (ProbOracleComp.simulate (restrictQuery p0 p1 hne) prog) s t) ∧
    (1 ≤ L → prog.QueriesSatisfy P →
      (∀ i x, pairIndex p0 p1 hne i = none → P (.inl (i, x)) → ∀ s t,
        ProbOracleComp.runWith oN (ProbOracleComp.lowerWith iIN b
          ((mN.handle (.inl (i, x))).run (f s))) t = PMF.pure ((none, f s), t)) →
      RepliesFitOn m2 iI2 iE2 b L o2 (ProbOracleComp.simulate (restrictQuery p0 p1 hne) prog) s t →
      RepliesFitOn mN iIN iEN b L oN prog (f s) t) := by
  intro iEN iE2
  induction prog using ProbOracleComp.induction generalizing s t with
  | pure a => exact ⟨fun _ _ => RepliesFitOn.pure a s t, fun _ _ _ _ => RepliesFitOn.pure a (f s) t⟩
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      RepliesFitOn.bind_sample_iff]
    exact ⟨fun hn h u hu => (ih u s t).1 hn (h u hu), fun hL hP hn h u hu =>
      (ih u s t).2 hL ((OracleComp.QueriesSatisfy.liftBind_iff.mp hP).2 u) hn (h u hu)⟩
  | query_bind q _ ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
    · cases hj : pairIndex p0 p1 hne i <;> simp only [restrictQuery, hj]
      · rw [pure_bind, repliesFitOn_query_iff]
        refine ⟨fun hn h => (ih none s t).1 hn (h none _ t (hn i x hj s t)).2,
          fun hL hP hn h r s1 t' hy => ?_⟩
        obtain ⟨hq, hc⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hP
        rw [hn i x hj hq s t, PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
        rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨Nat.zero_le _, (ih none s t').2 hL (hc none) hn h⟩
      · rw [queryParty, repliesFitOn_query_iff, repliesFitOn_query_iff, hsomeP i x _ hj]
        exact ⟨fun hn h r s1 t' hz =>
            let hy := h r (f s1) t' ((PMF.mem_support_map_iff _ _ _).mpr ⟨((r, s1), t'), hz, rfl⟩)
            ⟨hy.1, (ih _ _ _).1 hn hy.2⟩,
          fun hL hP hn h r s1 t' hy => by
            obtain ⟨⟨⟨r', s1'⟩, t''⟩, hz, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
            cases hEq
            exact ⟨(h r' s1' t'' hz).1,
              (ih _ _ _).2 hL ((OracleComp.QueriesSatisfy.liftBind_iff.mp hP).2 _)
                hn (h r' s1' t'' hz).2⟩⟩
    · cases hj : pairIndex p0 p1 hne i <;> simp only [restrictQuery, hj]
      · rw [pure_bind, repliesFitOn_query_iff, hnoneR i x hj]
        exact ⟨fun hn h => (ih _ s t).1 hn (h _ _ _ ((PMF.mem_support_pure_iff _ _).mpr rfl)).2,
          fun hL hP hn h r s1 t' hy => by
            rw [PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at hy
            rcases hy with ⟨⟨rfl, rfl⟩, rfl⟩
            exact ⟨hL, (ih _ s t').2 hL ((OracleComp.QueriesSatisfy.liftBind_iff.mp hP).2 _)
              hn h⟩⟩
      · rw [queryAdv, repliesFitOn_query_iff, repliesFitOn_query_iff, hsomeR i x _ hj]
        exact ⟨fun hn h r s1 t' hz =>
            let hy := h r (f s1) t' ((PMF.mem_support_map_iff _ _ _).mpr ⟨((r, s1), t'), hz, rfl⟩)
            ⟨hy.1, (ih _ _ _).1 hn hy.2⟩,
          fun hL hP hn h r s1 t' hy => by
            obtain ⟨⟨⟨r', s1'⟩, t''⟩, hz, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
            cases hEq
            exact ⟨(h r' s1' t'' hz).1,
              (ih _ _ _).2 hL ((OracleComp.QueriesSatisfy.liftBind_iff.mp hP).2 _)
                hn (h r' s1' t'' hz).2⟩⟩
    · rw [restrictQuery, queryAdv, repliesFitOn_query_iff, repliesFitOn_query_iff, hnet nq]
      exact ⟨fun hn h r s1 t' hz =>
          let hy := h r (f s1) t' ((PMF.mem_support_map_iff _ _ _).mpr ⟨((r, s1), t'), hz, rfl⟩)
          ⟨hy.1, (ih _ _ _).1 hn hy.2⟩,
        fun hL hP hn h r s1 t' hy => by
          obtain ⟨⟨⟨r', s1'⟩, t''⟩, hz, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
          cases hEq
          exact ⟨(h r' s1' t'' hz).1,
            (ih _ _ _).2 hL ((OracleComp.QueriesSatisfy.liftBind_iff.mp hP).2 _)
              hn (h r' s1' t'' hz).2⟩⟩

/-- Unconditional `ProtocolCap` equivalence for `Protocol.embedPair` against any `A` and `Z`. -/
theorem Computational.protocolCap_embedPair_iff (inPort : WordPort In Out) (net : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR)
    (A : ExecAdversary n In Out NQ NR Q R) (C : Finset (Fin n)) (Z : Environment n In Out Q R) :
    ProtocolCap inPort.party net (π.embedPair p0 p1 hne) A C Z ↔
      ProtocolCap inPort.party net π (dummyAdversary 2 _ _)
        (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne (absorbAdversary C A Z)) := by
  let mN (κ : ℕ) := corruptRouter C (π.embedPair p0 p1 hne κ C)
  let m2 (κ : ℕ) := corruptRouter (pairCorrupt p0 p1 hne C) (π κ (pairCorrupt p0 p1 hne C))
  have hm {i j} (hj : pairIndex p0 p1 hne i = some j) : j ∈ pairCorrupt p0 p1 hne C ↔ i ∈ C := by
    rw [mem_pairCorrupt, pairEmb_of_pairIndex_eq_some hj]
  have hmk (e : EnvParam) (L : ℕ) (St : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) s0 sO :=
    repliesFitOn_restrict inPort net p0 p1 hne (mN := mN e.secParam) (m2 := m2 e.secParam)
      (fun s => s) (iIN := .empty) (iI2 := .empty) (b := e.replyBound) (L := L) (oN := o) (o2 := o)
      (fun _ => True)
      (fun i x hj s t => by
        have hp : ((mN e.secParam).handle (.inr (.inl (i, x)))).run s = pure (.inl none, s) := by
          by_cases hi : i ∈ C <;>
            simp only [mN, corruptRouter, routeNet, Protocol.embedPair, hi, hj, ↓reduceIte] <;> rfl
        exact (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith .empty
          e.replyBound p) t) hp).trans ((congrArg (ProbOracleComp.runWith o · t)
          (ProbOracleComp.lowerWith_pure _ _ _)).trans (ProbOracleComp.runWith_pure _ _ _)))
      (fun i x j hj s t => by
        have hp : ((mN e.secParam).handle (.inl (i, x))).run s =
            ((m2 e.secParam).handle (.inl (j, x))).run s := by
          by_cases hi : i ∈ C <;> simp only [mN, m2, corruptRouter_handle_inl_of_mem,
            corruptRouter_handle_inl_of_notMem, hi, (hm hj).mpr, mt (hm hj).mp, not_false_eq_true,
            Protocol.embedPair, hj] <;> rfl
        exact (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith .empty
          e.replyBound p) t) hp).trans (PMF.map_id _).symm)
      (fun i x j hj s t => by
        have hp : ((mN e.secParam).handle (.inr (.inl (i, x)))).run s =
            ((m2 e.secParam).handle (.inr (.inl (j, x)))).run s := by
          by_cases hi : i ∈ C <;> simp only [mN, m2, corruptRouter_handle_inr_inl_of_mem,
            corruptRouter_handle_inr_inl_of_notMem, hi, (hm hj).mpr, mt (hm hj).mp,
            not_false_eq_true, Protocol.embedPair, hj] <;> rfl
        exact (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith .empty
          e.replyBound p) t) hp).trans (PMF.map_id _).symm)
      (fun _ _ _ => (PMF.map_id _).symm) (absorbAdversary C A Z e.secParam e.aux) s0 sO
  have hnp (e : EnvParam) (St : Type)
      (o : WordInterface.empty.Channel × List Bool → StateT St PMF (List Bool)) i x
      (hj : pairIndex p0 p1 hne i = none) (s : (mN e.secParam).State) t :
      ProbOracleComp.runWith o (ProbOracleComp.lowerWith .empty e.replyBound
        (((mN e.secParam).handle (.inl (i, x))).run s)) t = PMF.pure ((none, s), t) := by
    have hp : ((mN e.secParam).handle (.inl (i, x))).run s = pure (none, s) := by
      by_cases hi : i ∈ C <;>
        simp only [mN, corruptRouter, Protocol.embedPair, hi, hj, ↓reduceIte] <;> rfl
    rw [hp, ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  simp only [ProtocolCap, absorbAdversary_dummy, ReplyCap, ReplyCapOn, restrictPairEnv_eq_simulate]
  exact ⟨fun ⟨cap, hc, hf⟩ => ⟨cap, hc, fun e St o sO s0 hs0 =>
      (hmk e (cap e) St o s0 sO).1 (fun i x hj s t => by
        rw [hnp e St o i x hj s t, PMF.mem_support_pure_iff]) (hf e St o sO s0 hs0)⟩,
    fun ⟨cap, hc, hf⟩ => ⟨fun e => cap e + 1, by realize_ppt, fun e St o sO s0 hs0 =>
      (hmk e (cap e + 1) St o s0 sO).2 (Nat.le_add_left 1 _)
        (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)
        (fun i x hj _ => hnp e St o i x hj) ((hf e St o sO s0 hs0).mono_cap (Nat.le_succ _))⟩⟩

/-- Unconditional `ProtocolCap` equivalence for `Protocol.embedPair` with `embedDummySim`. -/
theorem Computational.protocolCap_embedPair_embedDummySim_iff (inPort : WordPort In Out)
    (net₂ : WordPort NQ₂ NR₂) (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)) :
    ProtocolCap inPort.party net₂ (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S) C Z ↔
      ProtocolCap inPort.party net₂ φ S (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne Z) := by
  rw [protocolCap_embedPair_iff, restrictPairEnv_absorbAdversary_embedDummySim]
  simp only [ProtocolCap, absorbAdversary_dummy]

/-- Unconditional `ProtocolCap` equivalence for `Protocol.embedPair` with `compSim`. -/
theorem Computational.protocolCap_embedPair_compSim_iff (inPort : WordPort In Out)
    (net₂ : WordPort NQ₂ NR₂) (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (A : ExecAdversary n In Out NQ₁ NR₁ Q R) (C : Finset (Fin n)) (Z : Environment n In Out Q R) :
    ProtocolCap inPort.party net₂ (φ.embedPair p0 p1 hne)
        (compSim (embedDummySim p0 p1 hne S) A) C Z ↔
      ProtocolCap inPort.party net₂ φ S (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne (absorbAdversary C A Z)) := by
  rw [← protocolCap_embedPair_embedDummySim_iff]
  simp only [ProtocolCap, absorbAdversary_compSim]

private theorem runWith_lowerWith_liftRight_liftRouted {α State : Type} (inPort : WordPort In Out)
    (net : WordPort NQ NR) (p0 p1 : Fin n) (hne : p0 ≠ p1) (b : ℕ)
    (oN o2 : (Unit ⊕ Unit) × List Bool → StateT State PMF (List Bool))
    (ho : ∀ q : RoutedNetQ 2 In NQ,
      oN (.inr (), ((WordPort.party (n := n) inPort).sum net).query (embedRoutedNetQ p0 p1 hne q)) =
        o2 (.inr (), ((WordPort.party (n := 2) inPort).sum net).query q))
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) α) (sO : State) :
    ProbOracleComp.runWith oN (ProbOracleComp.lowerWith
        (.exec (WordPort.party (n := n) inPort) ((WordPort.party (n := n) inPort).sum net)) b
        (Machine.liftRightProgram (partySpec n In Out) (liftRoutedProgram p0 p1 hne prog))) sO =
      ProbOracleComp.runWith o2 (ProbOracleComp.lowerWith
        (.exec (WordPort.party (n := 2) inPort) ((WordPort.party (n := 2) inPort).sum net)) b
        (Machine.liftRightProgram (partySpec 2 In Out) prog)) sO := by
  rw [liftRoutedProgram_eq_simulate]
  induction prog using ProbOracleComp.induction generalizing sO with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
    exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_query, ProbOracleComp.lowerWith_bind]
    have hq : ProbOracleComp.runWith oN (ProbOracleComp.lowerWith
          (.exec (WordPort.party (n := n) inPort) ((WordPort.party (n := n) inPort).sum net)) b
          (ProbOracleComp.query (Sum.inr (embedRoutedNetQ p0 p1 hne q)))) sO =
        ProbOracleComp.runWith o2 (ProbOracleComp.lowerWith
          (.exec (WordPort.party (n := 2) inPort) ((WordPort.party (n := 2) inPort).sum net)) b
          (ProbOracleComp.query (Sum.inr q))) sO := by
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, WordInterface.exec,
        WordInterface.sum, WordInterface.net]
      exact congrArg (fun m : PMF (List Bool × State) =>
        PMF.map (Prod.map ((WordPort.party (n := 2) inPort).sum net).replyDecoder.decode _root_.id)
          (PMF.map (Prod.map (List.take b) _root_.id) m)) (congrFun (ho q) sO)
    refine (ProbOracleComp.runWith_bind _ _ _ _).trans
      (Eq.trans ?_ (ProbOracleComp.runWith_bind _ _ _ _).symm)
    exact congr (congrArg PMF.bind hq) (funext fun x => ih x.1 x.2)

private theorem repliesFitOn_liftAdv_embedDummySim {α State : Type} (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (κ b L : ℕ) (C : Finset (Fin n))
    (oN o2 : (Unit ⊕ Unit) × List Bool → StateT State PMF (List Bool))
    (ho : ∀ q : RoutedNetQ 2 In NQ₂,
      oN (.inr (), ((WordPort.party (n := n) inPort).sum netOut).query
        (embedRoutedNetQ p0 p1 hne q)) =
        o2 (.inr (), ((WordPort.party (n := 2) inPort).sum netOut).query q))
    (hoP : ∀ i x j, pairIndex p0 p1 hne i = some j →
      oN (.inl (), (WordPort.party (n := n) inPort).query (i, x)) =
        o2 (.inl (), (WordPort.party (n := 2) inPort).query (j, x)))
    (prog : ProbOracleComp (execSpec n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)) α)
    (s : (S κ (pairCorrupt p0 p1 hne C)).State) (t : State) :
    let pN := WordPort.party (n := n) inPort
    let p2 := WordPort.party (n := 2) inPort
    let SN := liftAdversary (Out := Out) (embedDummySim p0 p1 hne S κ C)
    let S2 := liftAdversary (Out := Out) (S κ (pairCorrupt p0 p1 hne C))
    ((∀ i x, pairIndex p0 p1 hne i = none → oN (.inl (), pN.query (i, x)) = pure []) →
      RepliesFitOn SN (.exec pN (pN.sum netOut)) (.exec pN (pN.sum netIn)) b L oN prog s t →
      RepliesFitOn S2 (.exec p2 (p2.sum netOut)) (.exec p2 (p2.sum netIn)) b L o2
        (ProbOracleComp.simulate (restrictQuery p0 p1 hne) prog) s t) ∧
    (1 ≤ L → prog.QueriesSatisfy (Sum.elim (fun pq => pq.1 = p0 ∨ pq.1 = p1) fun _ => True) →
      RepliesFitOn S2 (.exec p2 (p2.sum netOut)) (.exec p2 (p2.sum netIn)) b L o2
        (ProbOracleComp.simulate (restrictQuery p0 p1 hne) prog) s t →
      RepliesFitOn SN (.exec pN (pN.sum netOut)) (.exec pN (pN.sum netIn)) b L oN prog s t) := by
  intro pN p2 SN S2
  have h := repliesFitOn_restrict inPort netIn p0 p1 hne (mN := SN) (m2 := S2) (fun u => u)
    (iIN := .exec pN (pN.sum netOut)) (iI2 := .exec p2 (p2.sum netOut)) (b := b) (L := L)
    (oN := oN) (o2 := o2) (Sum.elim (fun pq => pq.1 = p0 ∨ pq.1 = p1) fun _ => True)
    (fun i x hj u v => by
      have hp : (SN.handle (.inr (.inl (i, x)))).run u = pure (.inl none, u) := by
        simp only [SN, liftAdversary, Machine.liftRight, embedDummySim, StateT.run, hj,
          Machine.liftRightProgram_pure]
        rfl
      exact (congrArg (fun p => ProbOracleComp.runWith oN (ProbOracleComp.lowerWith
        (.exec pN (pN.sum netOut)) b p) v) hp).trans ((congrArg (ProbOracleComp.runWith oN · v)
        (ProbOracleComp.lowerWith_pure _ _ _)).trans (ProbOracleComp.runWith_pure _ _ _)))
    (fun i x j hj u v =>
      ((runWith_lowerWith_liftAdv_inl pN (pN.sum netOut) b (embedDummySim p0 p1 hne S κ C)
        oN (i, x) u v).trans ((congrArg (PMF.map _) (congrFun (hoP i x j hj) v)).trans
        (runWith_lowerWith_liftAdv_inl p2 (p2.sum netOut) b (S κ (pairCorrupt p0 p1 hne C))
          o2 (j, x) u v).symm)).trans (PMF.map_id _).symm)
    (fun i x j hj u v => by
      have hs : (SN.handle (.inr (.inl (i, x)))).run u = Machine.liftRightProgram
          (partySpec n In Out) (liftRoutedProgram p0 p1 hne
            (((S κ (pairCorrupt p0 p1 hne C)).handle (.inl (j, x))).run u)) := by
        simp only [SN, liftAdversary, Machine.liftRight, embedDummySim, StateT.run, hj]
      exact ((congrArg (fun m => ProbOracleComp.runWith oN (ProbOracleComp.lowerWith
        (.exec pN (pN.sum netOut)) b m) v) hs).trans
        (runWith_lowerWith_liftRight_liftRouted inPort netOut p0 p1 hne b oN o2 ho _ v)).trans
        (PMF.map_id _).symm)
    (fun nq u v => (runWith_lowerWith_liftRight_liftRouted inPort netOut p0 p1 hne b oN o2 ho
      (((S κ (pairCorrupt p0 p1 hne C)).handle (.inr nq)).run u) v).trans (PMF.map_id _).symm)
    prog s t
  refine ⟨fun hn => h.1 fun i x hj u v => ?_, fun hL hP => h.2 hL hP fun i _ hj hp => ?_⟩
  · refine (runWith_lowerWith_liftAdv_inl pN (pN.sum netOut) b (embedDummySim p0 p1 hne S κ C)
      oN (i, x) u v).symm ▸ ?_
    rw [hn i x hj]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨([], v), (PMF.mem_support_pure_iff _ _).mpr rfl,
      congrArg (fun r => ((r, u), v))
        ((congrArg pN.replyDecoder.decode List.take_nil).trans (pN.replyDecoder.decode_enc none))⟩
  · rcases hp with rfl | rfl <;> simp at hj

/-- Unconditional pullback of `AdversaryCap` from `embedDummySim` to `restrictPairEnv`. -/
theorem Computational.adversaryCap_restrictPairEnv_of_embedDummySim (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    {C : Finset (Fin n)} {Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)}
    (h : AdversaryCap inPort.party (inPort.party.sum netOut) (inPort.party.sum netIn)
      (embedDummySim p0 p1 hne S) C Z) :
    AdversaryCap inPort.party (inPort.party.sum netOut) (inPort.party.sum netIn)
      S (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) := by
  obtain ⟨cap, hcap, hfit⟩ := h
  refine ⟨cap, hcap, fun e State o2 sO s0 hs0 => ?_⟩
  let oN : (Unit ⊕ Unit) × List Bool → StateT State PMF (List Bool)
    | (.inl (), w) => if partyInPair inPort p0 p1 hne w then
        o2 (.inl (), remapPartyWord inPort p0 p1 hne w) else pure []
    | (.inr (), w) =>
      o2 (.inr (), if w.headD false then w else false :: remapPartyWord inPort p0 p1 hne w.tail)
  rw [restrictPairEnv_eq_simulate]
  refine (repliesFitOn_liftAdv_embedDummySim inPort netOut netIn p0 p1 hne S e.secParam
    e.replyBound (cap e) C oN o2 (fun
      | .inl (j, x) => congrArg (fun w => o2 (.inr (), false :: w))
          (remapPartyWord_query inPort x (pairIndex_pairEmb p0 p1 hne j))
      | .inr _ => rfl)
    (fun i x j hj => by
      simp only [oN, partyInPair, (WordPort.party (n := n) inPort).queryDecoder.decode_enc, hj,
        Option.isSome_some, ↓reduceIte, remapPartyWord_query inPort x hj]
      rfl)
    _ s0 sO).1 (fun i x hj => by
      simp only [oN, partyInPair, (WordPort.party (n := n) inPort).queryDecoder.decode_enc, hj,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]) (hfit e State oN sO s0 hs0)

/-- Exact `AdversaryCap` equivalence for `embedDummySim` under `PairActivePartyEnv`. -/
theorem Computational.adversaryCap_embedDummySim_iff_of_active (inPort : WordPort In Out)
    (netOut : WordPort NQ₂ NR₂) (netIn : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (C : Finset (Fin n)) {Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)}
    (hact : PairActivePartyEnv p0 p1 Z) :
    AdversaryCap inPort.party (inPort.party.sum netOut) (inPort.party.sum netIn)
        (embedDummySim p0 p1 hne S) C Z ↔
      AdversaryCap inPort.party (inPort.party.sum netOut) (inPort.party.sum netIn)
        S (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) := by
  refine ⟨adversaryCap_restrictPairEnv_of_embedDummySim inPort netOut netIn p0 p1 hne,
    fun ⟨cap, hcap, hfit⟩ => ⟨fun e => cap e + 1, by realize_ppt, fun e State oN sO s0 hs0 => ?_⟩⟩
  let embP (w : List Bool) : List Bool :=
    let q := (WordPort.party (n := 2) inPort).queryDecoder.decode w
    (WordPort.party (n := n) inPort).query (pairEmb p0 p1 hne q.1, q.2)
  let o2 : (Unit ⊕ Unit) × List Bool → StateT State PMF (List Bool)
    | (.inl (), w) => oN (.inl (), embP w)
    | (.inr (), w) => oN (.inr (), if w.headD false then w else false :: embP w.tail)
  have h0 := (hfit e State o2 sO s0 hs0).mono_cap (Nat.le_succ _)
  rw [restrictPairEnv_eq_simulate] at h0
  exact (repliesFitOn_liftAdv_embedDummySim inPort netOut netIn p0 p1 hne S e.secParam
    e.replyBound (cap e + 1) C oN o2 (fun
      | .inl (j, x) => by
        change _ = oN (.inr (), false :: embP ((WordPort.party (n := 2) inPort).query (j, x)))
        dsimp only [embP]
        rw [(WordPort.party (n := 2) inPort).queryDecoder.decode_enc]
        rfl
      | .inr _ => rfl)
    (fun i x j hj => by
      dsimp only [o2, embP]
      rw [(WordPort.party (n := 2) inPort).queryDecoder.decode_enc,
        pairEmb_of_pairIndex_eq_some hj]
      rfl)
    _ s0 sO).2 (Nat.le_add_left 1 _) (hact e.secParam e.aux) h0

/-- Unconditional `ExecCap` equivalence for `Protocol.embedPair` against `dummyAdversary`. -/
theorem Computational.execCap_embedPair_dummy_iff (inPort : WordPort In Out) (net : WordPort NQ NR)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) :
    ExecCap inPort.party net (inPort.party.sum net) (π.embedPair p0 p1 hne)
        (dummyAdversary n _ _) C Z ↔
      ExecCap inPort.party net (inPort.party.sum net) π (dummyAdversary 2 _ _)
        (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) := by
  have hp := protocolCap_embedPair_iff inPort net p0 p1 hne π (dummyAdversary n _ _) C Z
  rw [absorbAdversary_dummy] at hp
  exact ⟨fun h => ⟨adversaryCap_dummy _ _ _ _, hp.mp h.2⟩,
    fun h => ⟨adversaryCap_dummy _ _ _ _, hp.mpr h.2⟩⟩

/-- Exact `ExecCap` equivalence for `Protocol.embedPair` and `embedDummySim` under
`PairActivePartyEnv`. -/
theorem Computational.execCap_embedPair_embedDummySim_iff_of_active (inPort : WordPort In Out)
    (net₂ : WordPort NQ₂ NR₂) (net₁ : WordPort NQ₁ NR₁) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (φ : Protocol 2 In Out NQ₂ NR₂)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (C : Finset (Fin n)) {Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)}
    (hact : PairActivePartyEnv p0 p1 Z) :
    ExecCap inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne)
        (embedDummySim p0 p1 hne S) C Z ↔
      ExecCap inPort.party net₂ (inPort.party.sum net₁) φ S (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne Z) :=
  and_congr (adversaryCap_embedDummySim_iff_of_active inPort net₂ net₁ p0 p1 hne S C hact)
    (protocolCap_embedPair_embedDummySim_iff inPort net₂ p0 p1 hne φ S C Z)

/-- `ExecCap` for `compSim (embedDummySim p0 p1 hne S) A` against `φ.embedPair` from strict PPT and
request-cost bounds alone (no steadiness, `IsReplyBounded`, or `PairActivePartyEnv`). -/
theorem Computational.execCap_embedPair_compSim_of_cost (inPort : WordPort In Out)
    (net₂ : WordPort NQ₂ NR₂) (net₁ : WordPort NQ₁ NR₁) (control : WordPort Q R)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {φ : Protocol 2 In Out NQ₂ NR₂}
    (hφ : φ.IsPPT inPort.party net₂)
    {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    (hS : S.IsPPT (inPort.party.sum net₂) (inPort.party.sum net₁))
    (hSc : AdversaryRequestCostBounded (inPort.party.sum net₂) (inPort.party.sum net₁) S)
    {A : ExecAdversary n In Out NQ₁ NR₁ Q R} (hA : A.IsPPT (inPort.party.sum net₁) control)
    (hAc : AdversaryRequestCostBounded (inPort.party.sum net₁) control A) (C : Finset (Fin n))
    {Z : Environment n In Out Q R} (hZc : HasPolyRequestCost inPort.party control Z) :
    ExecCap inPort.party net₂ control (φ.embedPair p0 p1 hne)
      (compSim (embedDummySim p0 p1 hne S) A) C Z :=
  ⟨adversaryCap_compSim_of_cost _ _ _ _ (hS.embedDummySim inPort p0 p1 hne) hA hAc C Z hZc,
    (protocolCap_embedPair_compSim_iff inPort net₂ p0 p1 hne φ S A C Z).mpr
      (execCap_of_cost _ net₂ _ (WordPort.computable_partyIndex inPort) hφ hS hSc _ _
        (hasPolyRequestCost_restrictPairEnv inPort net₁ p0 p1 hne
          (hasPolyRequestCost_absorbAdversary _ _ _ hAc C Z hZc))).2⟩

end Caps

/-! ### 4. Concrete and asymptotic `Profile.execCut` lifting and composition -/

private theorem sampled_exec_embedPair_dummy {n : ℕ} {In Out NQ NR : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (π : Protocol 2 In Out NQ NR) (C : Finset (Fin n))
    (Z : Environment n In Out (RoutedNetQ n In NQ) (RoutedNetR Out NR)) (draw : Sampler) (κ : ℕ) :
    sampled (exec (π.embedPair p0 p1 hne) (dummyAdversary n _ _) C Z) draw κ =
      sampled (exec π (dummyAdversary 2 _ _) (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne Z)) draw κ :=
  congrArg (PMF.bind _) (funext fun z =>
    congrArg ProbComp.eval (exec_embedPair_dummy p0 p1 hne π C Z κ z))

private theorem sampled_exec_embedPair_sim {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁))
    (draw : Sampler) (κ : ℕ) :
    sampled (exec (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S) C Z) draw κ =
      sampled (exec φ S (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z)) draw κ :=
  congrArg (PMF.bind _) (funext fun z =>
    congrArg ProbComp.eval (exec_embedPair_sim p0 p1 hne φ S C Z κ z))

/-- Lift two-party `Close` under `restrictPairEnv` to `Protocol.embedPair` and `embedDummySim`. -/
theorem close_embedPair_of_dummy {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
    {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    {C : Finset (Fin n)} {Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁)}
    (h : Close (exec π (dummyAdversary 2 _ _) (pairCorrupt p0 p1 hne C)
        (restrictPairEnv p0 p1 hne Z))
      (exec φ S (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z))) :
    Close (exec (π.embedPair p0 p1 hne) (dummyAdversary n _ _) C Z)
      (exec (φ.embedPair p0 p1 hne) (embedDummySim p0 p1 hne S) C Z) := fun draw hdraw => by
  have hL := funext (sampled_exec_embedPair_dummy p0 p1 hne π C Z draw)
  have hR := funext (sampled_exec_embedPair_sim p0 p1 hne φ S C Z draw)
  simpa only [hL, hR] using h draw hdraw

section Lifting
variable {n : ℕ} [NeZero n] {In Out NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  (inPort : WordPort In Out) (net₁ : WordPort NQ₁ NR₁) (net₂ : WordPort NQ₂ NR₂)
  {π : Protocol 2 In Out NQ₁ NR₁} {φ : Protocol 2 In Out NQ₂ NR₂}
  {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
  {minCap₁ minCap₂ : ℕ → ℕ} {Φ : ℕ → PPTEnvBudget → PPTEnvBudget} {ε : ℕ → PPTEnvBudget → ℝ≥0}

/-- Concrete `PPTEnvBudget` dummy lift onto `Profile.execCut` for a globally reply-bounded `S`
(statistical in `(Z, draw)`; no reply bound on `π` or `φ`). -/
theorem embedPair_execCut_concreteDummyWitness_of_replyBounded (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hSR : Machine.IsReplyBounded S (.net (inPort.party.sum net₂)) (.net (inPort.party.sum net₁)))
    (child : ConcreteWitness
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π) minCap₁)
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) minCap₂)
      π φ (dummyAdversary 2 _ _) S Φ ε) :
    ConcreteWitness
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) (π.embedPair p0 p1 hne))
        (fun κ => max 1 (minCap₁ κ)))
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne))
        (fun κ => max 1 (minCap₁ κ)))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) (dummyAdversary n _ _)
      (embedDummySim p0 p1 hne S) (fun _ r => r) (fun κ r => ε κ (pairRestrictBudget r)) :=
  let hSR' := (Machine.isReplyBounded_embedDummySim_iff inPort net₂ net₁ p0 p1 hne S).mpr hSR
  ⟨⟨child.eligible.1.embedDummySim inPort p0 p1 hne, trivial⟩,
    fun κ r C Z draw ⟨ht, hm, hW⟩ => ⟨⟨ReplyCap.of_global Z C (hSR'.liftRight (iL := .net _)),
      (protocolCap_embedPair_embedDummySim_iff inPort net₂ p0 p1 hne φ S C Z).mpr
        (child.carry κ (pairRestrictBudget r) _ _ draw
          ⟨(execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp ht,
            (le_max_right 1 _).trans hm,
            hW.restrictPairEnv p0 p1 hne ((le_max_left 1 _).trans hm)⟩).1.2⟩, hm, hW⟩,
    fun κ r C Z draw ⟨ht, hm, hW⟩ => by
      rw [sampled_exec_embedPair_dummy, sampled_exec_embedPair_sim]
      exact child.bound κ (pairRestrictBudget r) _ _ draw
        ⟨(execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp ht,
          (le_max_right 1 _).trans hm, hW.restrictPairEnv p0 p1 hne ((le_max_left 1 _).trans hm)⟩⟩

/-- Concrete `PPTEnvBudget` lift to any `AdversaryRequestCostBounded` strict-PPT `A` targeting
`Profile.execCut` (statistical in `(Z, draw)`; no reply bound on `π` or `φ`), given explicit
adversary-absorption constants `(c, d, cR, dR)` and `WithinPPTEnv` transfer `habs` (obtainable
independently of `child`, `S`, `minCap₁`, `minCap₂`, `Φ`, and `ε` via
`Computational.WithinPPTEnv.absorbAdversary`). -/
theorem embedPair_execCut_concreteWitness_of_replyBounded (control : WordPort Q R)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {A : ExecAdversary n In Out NQ₁ NR₁ Q R}
    (hSR : Machine.IsReplyBounded S (.net (inPort.party.sum net₂)) (.net (inPort.party.sum net₁)))
    (child : ConcreteWitness
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π) minCap₁)
      (ConcreteProfile.ofPPTBudget inPort.party (inPort.party.sum net₁)
        (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) minCap₂)
      π φ (dummyAdversary 2 _ _) S Φ ε)
    (hA : A.IsPPT (inPort.party.sum net₁) control)
    (hAc : AdversaryRequestCostBounded (inPort.party.sum net₁) control A)
    {c d cR dR : ℕ}
    (habs : ∀ {κ rcOut : ℕ} (C : Finset (Fin n)) {b : PPTEnvBudget}
      {Z : Environment n In Out Q R} {draw : Sampler},
      gluePoly cR dR (2 * κ + 2 * rcOut + Nat.card (Finset (Fin n)) + 2) ≤ b.replyCap →
      WithinPPTEnv inPort.party control κ b Z draw →
      WithinPPTEnv inPort.party (inPort.party.sum net₁) κ
        ⟨gluePoly c d (κ + b.queries + b.reqLen + rcOut),
          gluePoly c d (κ + b.queries + b.reqLen + rcOut), rcOut, b.auxLen⟩
        (absorbAdversary C A Z) draw)
    (minCap minCap' : ℕ → ℕ) (hmin : ∀ κ, minCap' κ ≤ minCap κ)
    (hcap : ∀ κ, gluePoly cR dR
      (2 * κ + 2 * max 1 (minCap₁ κ) + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) :
    ConcreteWitness
      (ConcreteProfile.ofPPTBudget inPort.party control
        (pairEmbedCostExecCutSource inPort.party net₁ control (π.embedPair p0 p1 hne)) minCap)
      (ConcreteProfile.ofPPTBudget inPort.party control
        (Profile.execCut inPort.party net₂ control (φ.embedPair p0 p1 hne)) minCap')
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) A (compSim (embedDummySim p0 p1 hne S) A)
      (fun _ r => r) (fun κ r =>
        let m := gluePoly c d (κ + r.queries + r.reqLen + max 1 (minCap₁ κ))
        ε κ (pairRestrictBudget ⟨m, m, max 1 (minCap₁ κ), r.auxLen⟩)) := by
  have hdum := embedPair_execCut_concreteDummyWitness_of_replyBounded inPort net₁ net₂ p0 p1 hne
    hSR child
  have hSR' := (Machine.isReplyBounded_embedDummySim_iff inPort net₂ net₁ p0 p1 hne S).mpr hSR
  obtain ⟨bd, hbd, hsends⟩ := hAc
  let Φa : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    let m := gluePoly c d (κ + r.queries + r.reqLen + max 1 (minCap₁ κ))
    ⟨m, m, max 1 (minCap₁ κ), r.auxLen⟩
  exact ConcreteWitness.of_dummy hdum Φa (fun _ r => r)
    ⟨hA.comp_of_replyBounded_cost hdum.eligible.1 hSR' bd hbd fun p req s => hsends p req.2 s,
      trivial⟩
    (fun _ _ C _ _ hp => ⟨⟨adversaryCap_dummy _ _ _ _, by
        simpa only [ProtocolCap, absorbAdversary_dummy] using hp.1.2⟩,
      le_rfl, habs C ((hcap _).trans hp.2.1) hp.2.2⟩)
    (fun _ _ _ _ _ hp ht => ⟨⟨adversaryCap_compSim hSR' hp.1.1, by
        simpa only [ProtocolCap, absorbAdversary_compSim] using ht.1.2⟩,
      (hmin _).trans hp.2.1, hp.2.2⟩)

/-- Lift a two-party `Profile.execCut` dummy `Witness` for `PairActivePartyEnv` testers (no
`IsReplyBounded` or `HasPolyRequestCost`). -/
theorem embedPair_execCut_dummyWitness_of_active (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    Witness inPort.party (inPort.party.sum net₁)
      ((Profile.execCut inPort.party net₁ (inPort.party.sum net₁)
        (π.embedPair p0 p1 hne)).andTester fun _ _ Z => PairActivePartyEnv p0 p1 Z)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) :=
  ⟨⟨child.eligible.1.embedDummySim inPort p0 p1 hne, trivial⟩,
    fun C Z ⟨hZ, hcap, hact⟩ => ⟨hZ,
      (execCap_embedPair_embedDummySim_iff_of_active inPort net₂ net₁ p0 p1 hne φ S C hact).mpr
        (child.carry _ _ ⟨hZ.restrictPairEnv p0 p1 hne,
          (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap⟩).2⟩,
    fun C Z ⟨hZ, hcap, _⟩ => close_embedPair_of_dummy p0 p1 hne (child.close _ _
      ⟨hZ.restrictPairEnv p0 p1 hne,
        (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap⟩)⟩

/-- Two-party specialization (`n = 2`, including `embedPair 1 0`): unconditional matched
`Profile.execCut` dummy-witness lift, hardening `embedPair_swap_dummyWitness`. -/
theorem embedPair_two_execCut_dummyWitness (p0 p1 : Fin 2) (hne : p0 ≠ p1)
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary 2 _ _) (embedDummySim p0 p1 hne S) :=
  (embedPair_execCut_dummyWitness_of_active inPort net₁ net₂ p0 p1 hne child).mono id
    (fun _ Z h => ⟨h.1, h.2, pairActivePartyEnv_two hne Z⟩) (fun _ _ _ ht => ht)

/-- Matched `Profile.execCut` dummy-witness lift when `S` is globally `Machine.IsReplyBounded`
(no reply bound on `π` or `φ`). -/
theorem embedPair_execCut_dummyWitness_of_replyBounded (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hSR : Machine.IsReplyBounded S (.net (inPort.party.sum net₂)) (.net (inPort.party.sum net₁)))
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) :=
  let hSR' := (Machine.isReplyBounded_embedDummySim_iff inPort net₂ net₁ p0 p1 hne S).mpr hSR
  ⟨⟨child.eligible.1.embedDummySim inPort p0 p1 hne, trivial⟩,
    fun C Z ⟨hZ, hcap⟩ => ⟨hZ, ReplyCap.of_global Z C (hSR'.liftRight (iL := .net _)),
      (protocolCap_embedPair_embedDummySim_iff inPort net₂ p0 p1 hne φ S C Z).mpr
        (child.carry _ _ ⟨hZ.restrictPairEnv p0 p1 hne,
          (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap⟩).2.2⟩,
    fun C Z ⟨hZ, hcap⟩ => close_embedPair_of_dummy p0 p1 hne (child.close _ _
      ⟨hZ.restrictPairEnv p0 p1 hne,
        (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap⟩)⟩

/-- Dummy-witness lift from `pairEmbedSteadyExecCutSource` to `Profile.execCut` (no
`IsReplyBounded` or `PairActivePartyEnv`). -/
theorem embedPair_steady_execCut_dummyWitness (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (child : Witness inPort.party (inPort.party.sum net₁)
      (pairEmbedSteadyExecCutSource inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    Witness inPort.party (inPort.party.sum net₁)
      (pairEmbedSteadyExecCutSource inPort.party net₁ (inPort.party.sum net₁)
        (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) :=
  let hS' := child.eligible.1.embedDummySim inPort p0 p1 hne
  ⟨⟨hS', trivial⟩,
    fun C Z ⟨hZ, hcap, hZc⟩ => ⟨hZ,
      (hS'.liftAdversary (party := inPort.party)).replyCapOn_of_cost C Z hZc,
      (protocolCap_embedPair_embedDummySim_iff inPort net₂ p0 p1 hne φ S C Z).mpr
        (child.carry _ _ ⟨hZ.restrictPairEnv p0 p1 hne,
          (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap,
          hasPolyRequestCost_restrictPairEnv inPort net₁ p0 p1 hne hZc⟩).2.2⟩,
    fun C Z ⟨hZ, hcap, hZc⟩ => close_embedPair_of_dummy p0 p1 hne (child.close _ _
      ⟨hZ.restrictPairEnv p0 p1 hne,
        (execCap_embedPair_dummy_iff inPort net₁ p0 p1 hne π C Z).mp hcap,
        hasPolyRequestCost_restrictPairEnv inPort net₁ p0 p1 hne hZc⟩)⟩

/-- Lift a reply-bounded two-party `Profile.execCut` dummy witness to `n`-party `EmulatesOn` from
`pairEmbedCostExecCutSource` to `Profile.execCut` over any `control` port. -/
theorem embedPair_execCut_emulatesOn_of_replyBounded (control : WordPort Q R)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hSR : Machine.IsReplyBounded S (.net (inPort.party.sum net₂)) (.net (inPort.party.sum net₁)))
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    EmulatesOn inPort.party control
      (pairEmbedCostExecCutSource inPort.party net₁ control (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ control (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  have hdum := embedPair_execCut_dummyWitness_of_replyBounded inPort net₁ net₂ p0 p1 hne hSR child
  have hSR' := (Machine.isReplyBounded_embedDummySim_iff inPort net₂ net₁ p0 p1 hne S).mpr hSR
  rintro A ⟨hA, bd, hbd, hsends⟩
  exact ⟨compSim (embedDummySim p0 p1 hne S) A, hdum.of_dummy
    ⟨hA.comp_of_replyBounded_cost hdum.eligible.1 hSR' bd hbd fun p req s => hsends p req.2 s,
      trivial⟩
    (fun C Z ⟨hZ, hcap⟩ => ⟨hZ.absorbAdversary_of_reachable hA C hcap.1,
      adversaryCap_dummy _ _ _ _, by simpa only [ProtocolCap, absorbAdversary_dummy] using hcap.2⟩)
    (fun _ _ ⟨hZ, hcap⟩ ht => ⟨hZ, adversaryCap_compSim hSR' hcap.1,
      by simpa only [ProtocolCap, absorbAdversary_compSim] using ht.2.2⟩)⟩

/-- Full `BoundedEmulation` (all strict-PPT adversaries, matched `Profile.execCut`) when `π, φ` are
strict PPT and `S` is globally reply-bounded with subsingleton state. -/
theorem embedPair_boundedEmulation_of_subsingleton (control : WordPort Q R)
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hπ : π.IsPPT inPort.party net₁) (hφ : φ.IsPPT inPort.party net₂)
    (hSR : Machine.IsReplyBounded S (.net (inPort.party.sum net₂)) (.net (inPort.party.sum net₁)))
    (hsub : ∀ κ C, Subsingleton (S κ C).State)
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.execCut inPort.party net₁ (inPort.party.sum net₁) π)
      (Profile.execCut inPort.party net₂ (inPort.party.sum net₁) φ) π φ (dummyAdversary 2 _ _) S) :
    BoundedEmulation inPort.party control net₁ net₂
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  have hdum := embedPair_execCut_dummyWitness_of_replyBounded inPort net₁ net₂ p0 p1 hne hSR child
  have hSR' := (Machine.isReplyBounded_embedDummySim_iff inPort net₂ net₁ p0 p1 hne S).mpr hSR
  exact ⟨WordPort.computable_partyIndex inPort, hπ.embedPair p0 p1 hne, hφ.embedPair p0 p1 hne,
    fun A ⟨hA, _⟩ => ⟨compSim (embedDummySim p0 p1 hne S) A, hdum.of_dummy
      ⟨hA.comp_of_replyBounded_subsingleton hdum.eligible.1 hSR'
        fun κ C => hsub κ (pairCorrupt p0 p1 hne C), trivial⟩
      (fun C Z ⟨hZ, hcap⟩ => ⟨hZ.absorbAdversary_of_reachable hA C hcap.1,
        adversaryCap_dummy _ _ _ _,
        by simpa only [ProtocolCap, absorbAdversary_dummy] using hcap.2⟩)
      (fun _ _ ⟨hZ, hcap⟩ ht => ⟨hZ, adversaryCap_compSim hSR' hcap.1,
        by simpa only [ProtocolCap, absorbAdversary_compSim] using ht.2.2⟩)⟩⟩

/-- Lift two-party `EmulatesOn` (`pairEmbedSteadyExecCutSource → Profile.execCut`) to `n`-party
`EmulatesOn` over any `control` port, with no `IsReplyBounded` or simulator cost bound. -/
theorem embedPair_steady_execCut_emulatesOn (control : WordPort Q R) (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (hEm : EmulatesOn (WordPort.party (n := 2) inPort) ((WordPort.party (n := 2) inPort).sum net₁)
      (pairEmbedSteadyExecCutSource (WordPort.party (n := 2) inPort) net₁
        ((WordPort.party (n := 2) inPort).sum net₁) π)
      (Profile.execCut (WordPort.party (n := 2) inPort) net₂
        ((WordPort.party (n := 2) inPort).sum net₁) φ) π φ) :
    EmulatesOn inPort.party control
      (pairEmbedSteadyExecCutSource inPort.party net₁ control (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ control (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  obtain ⟨S, child⟩ := hEm _ (pairEmbedSteadyExecCutSource_eligible_dummy _ _ π)
  have hdum := embedPair_steady_execCut_dummyWitness inPort net₁ net₂ p0 p1 hne child
  rintro A ⟨hA, hAs⟩
  exact ⟨compSim (embedDummySim p0 p1 hne S) A, hdum.of_dummy
    ⟨hAs.isPPT_compSim hdum.eligible.1, trivial⟩
    (fun C Z ⟨hZ, hcap, hZc⟩ => ⟨hZ.absorbAdversary_of_reachable hA C hcap.1,
      ⟨adversaryCap_dummy _ _ _ _, by simpa only [ProtocolCap, absorbAdversary_dummy] using hcap.2⟩,
      hasPolyRequestCost_absorbAdversary _ _ _ hAs.requestCostBounded C Z hZc⟩)
    (fun C Z ⟨hZ, _, hZc⟩ ht => ⟨hZ,
      adversaryCap_compSim_of_cost _ _ _ _ hdum.eligible.1 hA hAs.requestCostBounded C Z hZc,
      by simpa only [ProtocolCap, absorbAdversary_compSim] using ht.2.2⟩)⟩

/-- Harden an uncapped `Profile.all` two-party dummy witness into `n`-party `Profile.execCut`
`EmulatesOn` when `φ` is strict PPT and `S` is `AdversaryRequestCostBounded`. -/
theorem embedPair_steady_execCut_harden_of_all (control : WordPort Q R)
    (p0 p1 : Fin n) (hne : p0 ≠ p1) (hφ : φ.IsPPT inPort.party net₂)
    (hSc : AdversaryRequestCostBounded (inPort.party.sum net₂) (inPort.party.sum net₁) S)
    (child : Witness inPort.party (inPort.party.sum net₁)
      (Profile.all (inPort.party.sum net₁)) (Profile.all (inPort.party.sum net₂))
      π φ (dummyAdversary 2 _ _) S) :
    EmulatesOn inPort.party control
      (pairEmbedSteadyExecCutSource inPort.party net₁ control (π.embedPair p0 p1 hne))
      (Profile.execCut inPort.party net₂ control (φ.embedPair p0 p1 hne))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) := by
  have hS' := child.eligible.1.embedDummySim inPort p0 p1 hne
  have hdum : Witness inPort.party (inPort.party.sum net₁)
      (Profile.all (inPort.party.sum net₁)) (Profile.all (inPort.party.sum net₂))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) :=
    ⟨⟨hS', trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun _ _ h =>
      close_embedPair_of_dummy p0 p1 hne (child.close _ _ ⟨h.1.restrictPairEnv p0 p1 hne, trivial⟩)⟩
  rintro A ⟨hA, hAs⟩
  exact ⟨compSim (embedDummySim p0 p1 hne S) A, hdum.of_dummy ⟨hAs.isPPT_compSim hS', trivial⟩
    (fun C Z ⟨hZ, hcap, _⟩ => ⟨hZ.absorbAdversary_of_reachable hA C hcap.1, trivial⟩)
    (fun C Z ⟨hZ, _, hZc⟩ _ => ⟨hZ, execCap_embedPair_compSim_of_cost inPort net₂ net₁ control
      p0 p1 hne hφ child.eligible.1 hSc hA hAs.requestCostBounded C hZc⟩)⟩

end Lifting

section Compose
variable {n : ℕ} [NeZero n] {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (subIn : WordPort SubIn SubOut) (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
  (control : WordPort Q R) (p0 p1 : Fin n) (hne : p0 ≠ p1)
  (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
    encBits (encFinite (Fin n)))
  {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
  {π : Protocol 2 SubIn SubOut NQ₁ NR₁} {φ : Protocol 2 SubIn SubOut NQ₂ NR₂}
  {S : ExecAdversary 2 SubIn SubOut NQ₂ NR₂ (RoutedNetQ 2 SubIn NQ₁) (RoutedNetR SubOut NR₁)}
include hparty

/-- Concrete `PPTEnvBudget` single-child composition of a pair-embedded subroutine into
`Profile.execCut` when `ρ, π, φ, S, A` are globally `Machine.IsReplyBounded` (statistical in
`(Z, draw)`), accepting an arbitrary child target `ConcreteProfile` given `S.IsPPT`: extracts
existentially quantified hybrid-absorption constants `(cP, dP, cRP, dRP)` from `(hparty, hρ, hρR)`
ahead of `A`, and adversary-absorption constants `(cA, dA, cRA, dRA)` from `(hA, hAR)` ahead of
`π`, `φ`, `S`, `child`, `minCap₁`, `Φ`, and `ε`. -/
theorem compose_embedPair_execCut_concreteWitness_of_replyBounded.{u}
    (hρ : ρ.IsPPT party raw subIn.party)
    (hρR : Machine.IsReplyBounded ρ (.net subIn.party) (.protocol party raw)) :
    ∃ cP dP cRP dRP : ℕ, 1 ≤ cP ∧ 1 ≤ dP ∧ 1 ≤ cRP ∧ 1 ≤ dRP ∧
      ∀ {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₁)
          (NetR ⊕ RoutedNetR SubOut NR₁) Q R},
        A.IsPPT (outerNetPort party raw subIn.party subNet₁) control →
        Machine.IsReplyBounded A (.net (outerNetPort party raw subIn.party subNet₁))
          (.net control) →
        ∃ cA dA cRA dRA : ℕ, 1 ≤ cA ∧ 1 ≤ dA ∧ 1 ≤ cRA ∧ 1 ≤ dRA ∧
          ∀ {ResChild₂ : Type u} {minCap₁ : ℕ → ℕ}
            {π : Protocol 2 SubIn SubOut NQ₁ NR₁} {φ : Protocol 2 SubIn SubOut NQ₂ NR₂}
            {S : ExecAdversary 2 SubIn SubOut NQ₂ NR₂ (RoutedNetQ 2 SubIn NQ₁)
              (RoutedNetR SubOut NR₁)}
            {pf : ConcreteProfile 2 SubIn SubOut NQ₂ NR₂
              (RoutedNetQ 2 SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₂}
            {Φ : ℕ → PPTEnvBudget → ResChild₂} {ε : ℕ → PPTEnvBudget → ℝ≥0},
            AdversaryRequestCostBounded (outerNetPort party raw subIn.party subNet₁) control A →
            Machine.IsReplyBounded π .empty (.protocol subIn.party subNet₁) →
            Machine.IsReplyBounded φ .empty (.protocol subIn.party subNet₂) →
            S.IsPPT (subIn.party.sum subNet₂) (subIn.party.sum subNet₁) →
            Machine.IsReplyBounded S (.net (subIn.party.sum subNet₂))
              (.net (subIn.party.sum subNet₁)) →
            ConcreteWitness
              (ConcreteProfile.ofPPTBudget subIn.party (subIn.party.sum subNet₁)
                (Profile.execCut subIn.party subNet₁ (subIn.party.sum subNet₁) π) minCap₁)
              pf π φ (dummyAdversary 2 _ _) S Φ ε →
            ∀ minCap minCap' rcMid : ℕ → ℕ, (∀ κ, minCap' κ ≤ minCap κ) →
              (∀ κ, gluePoly cRA dRA (2 * κ + 2 * rcMid κ + Nat.card (Finset (Fin n)) + 2) ≤
                minCap κ) →
              (∀ κ, gluePoly cRP dRP
                (2 * κ + 2 * max 1 (minCap₁ κ) + Nat.card (Finset (Fin n)) + 2) ≤ rcMid κ) →
              ConcreteWitness
                (ConcreteProfile.ofPPTBudget party control (pairEmbedCostExecCutSource party
                  (raw.sum (subIn.party.sum subNet₁)) control (compose ρ (π.embedPair p0 p1 hne)))
                  minCap)
                (ConcreteProfile.ofPPTBudget party control (Profile.execCut party
                  (raw.sum (subIn.party.sum subNet₂)) control (compose ρ (φ.embedPair p0 p1 hne)))
                  minCap')
                (compose ρ (π.embedPair p0 p1 hne)) (compose ρ (φ.embedPair p0 p1 hne))
                A (compSim (hybridSim (embedDummySim p0 p1 hne S)) A) (fun _ r => r)
                (fun κ r => let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
                  let mc := max 1 (minCap₁ κ)
                  let ch := gluePoly cP dP (κ + mid + mid + mc)
                  ε κ (pairRestrictBudget ⟨ch, ch, mc, r.auxLen⟩)) := by
  obtain ⟨cP, dP, cRP, dRP, hcP, hdP, hcRP, hdRP, habsP⟩ :=
    WithinPPTEnv.absorbHybrid (nq := subNet₁) hparty hρ hρR
  refine ⟨cP, dP, cRP, dRP, hcP, hdP, hcRP, hdRP, fun {A} hA hAR => ?_⟩
  obtain ⟨cA, dA, cRA, dRA, hcA, hdA, hcRA, hdRA, habsA⟩ :=
    WithinPPTEnv.absorbAdversary (party := party) hA hAR
  refine ⟨cA, dA, cRA, dRA, hcA, hdA, hcRA, hdRA,
    fun {ResChild₂ minCap₁ π φ S pf Φ ε}
      hAc hπR hφR hS hSR child minCap minCap' rcMid hmin hcapA hcapP => ?_⟩
  have hS' := hS.embedDummySim subIn p0 p1 hne
  have hdum : ConcreteWitness
      (ConcreteProfile.ofPPTBudget subIn.party (subIn.party.sum subNet₁)
        (Profile.execCut subIn.party subNet₁ (subIn.party.sum subNet₁) (π.embedPair p0 p1 hne))
        (fun κ => max 1 (minCap₁ κ)))
      (ConcreteProfile.ofPPTBudget subIn.party (subIn.party.sum subNet₁)
        (Profile.all (subIn.party.sum subNet₂)) (fun κ => max 1 (minCap₁ κ)))
      (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne) (dummyAdversary n _ _)
      (embedDummySim p0 p1 hne S) (fun _ r => r) (fun κ r => ε κ (pairRestrictBudget r)) :=
    ⟨⟨hS', trivial⟩, fun _ _ _ _ _ ⟨_, hm, hW⟩ => ⟨trivial, hm, hW⟩,
      fun κ r C Z draw ⟨ht, hm, hW⟩ => by
        rw [sampled_exec_embedPair_dummy, sampled_exec_embedPair_sim]
        exact child.bound κ (pairRestrictBudget r) _ _ draw
          ⟨(execCap_embedPair_dummy_iff subIn subNet₁ p0 p1 hne π C Z).mp ht,
            (le_max_right 1 _).trans hm, hW.restrictPairEnv p0 p1 hne ((le_max_left 1 _).trans hm)⟩⟩
  have hHR := ((Machine.isReplyBounded_embedDummySim_iff subIn subNet₂ subNet₁ p0 p1 hne S).mpr
    hSR).hybridSim party raw
  have hπR' := (Machine.isReplyBounded_embedPair_iff subIn subNet₁ p0 p1 hne π).mpr hπR
  have hφR' := (Machine.isReplyBounded_embedPair_iff subIn subNet₂ p0 p1 hne φ).mpr hφR
  obtain ⟨bd, hbd, hsends⟩ := hAc
  let Φ_absorb : ℕ → PPTEnvBudget → PPTEnvBudget := fun κ r =>
    let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
    let mc := max 1 (minCap₁ κ)
    let ch := gluePoly cP dP (κ + mid + mid + mc)
    ⟨ch, ch, mc, r.auxLen⟩
  exact concreteOneChildWitness ρ (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
    (embedDummySim p0 p1 hne S) hdum A Φ_absorb (fun _ r => r)
    (p := ConcreteProfile.ofPPTBudget party control (pairEmbedCostExecCutSource party
      (raw.sum (subIn.party.sum subNet₁)) control (compose ρ (π.embedPair p0 p1 hne))) minCap)
    (t := ConcreteProfile.ofPPTBudget party control (Profile.execCut party
      (raw.sum (subIn.party.sum subNet₂)) control (compose ρ (φ.embedPair p0 p1 hne))) minCap')
    ⟨hA.comp_of_replyBounded_cost (hS'.hybridSim party raw) hHR bd hbd
      fun p req s => hsends p req.2 s, trivial⟩
    (fun κ _ C _ _ hp => ⟨⟨adversaryCap_dummy _ _ _ _, ReplyCap.of_global _ C hπR'.routeCorrupt⟩,
      le_rfl, habsP C (hcapP κ) (habsA C ((hcapA κ).trans hp.2.1) hp.2.2)⟩)
    (fun κ _ C _ _ hp _ => ⟨⟨adversaryCap_compSim hHR hp.1.1,
      ReplyCap.of_global _ C (hρR.hybridWrap.comp hφR'.routeCorrupt).routeCorrupt⟩,
      (hmin κ).trans hp.2.1, hp.2.2⟩)

/-- Asymptotic single-child `Profile.execCut` composition of a pair-embedded subroutine when
`ρ, π, φ, S` are globally `Machine.IsReplyBounded`, accepting both `Profile.execCut` and uncapped
`Profile.all` child targets. -/
theorem compose_embedPair_execCut_emulatesOn_of_replyBounded
    {tAdv : ExecAdversary 2 SubIn SubOut NQ₂ NR₂
      (RoutedNetQ 2 SubIn NQ₁) (RoutedNetR SubOut NR₁) → Prop}
    {tTest : ExecAdversary 2 SubIn SubOut NQ₂ NR₂ (RoutedNetQ 2 SubIn NQ₁) (RoutedNetR SubOut NR₁) →
      Finset (Fin 2) →
      Environment 2 SubIn SubOut (RoutedNetQ 2 SubIn NQ₁) (RoutedNetR SubOut NR₁) → Prop}
    (hρ : ρ.IsPPT party raw subIn.party)
    (hρR : Machine.IsReplyBounded ρ (.net subIn.party) (.protocol party raw))
    (hπR : Machine.IsReplyBounded π .empty (.protocol subIn.party subNet₁))
    (hφR : Machine.IsReplyBounded φ .empty (.protocol subIn.party subNet₂))
    (hSR : Machine.IsReplyBounded S (.net (subIn.party.sum subNet₂))
      (.net (subIn.party.sum subNet₁)))
    (child : Witness subIn.party (subIn.party.sum subNet₁)
      (Profile.execCut subIn.party subNet₁ (subIn.party.sum subNet₁) π)
      ⟨subIn.party.sum subNet₂, tAdv, tTest⟩ π φ (dummyAdversary 2 _ _) S) :
    EmulatesOn party control
      (pairEmbedCostExecCutSource party (raw.sum (subIn.party.sum subNet₁)) control
        (compose ρ (π.embedPair p0 p1 hne)))
      (Profile.execCut party (raw.sum (subIn.party.sum subNet₂)) control
        (compose ρ (φ.embedPair p0 p1 hne)))
      (compose ρ (π.embedPair p0 p1 hne)) (compose ρ (φ.embedPair p0 p1 hne)) := by
  have hS' := child.eligible.1.embedDummySim subIn p0 p1 hne
  have hHR := ((Machine.isReplyBounded_embedDummySim_iff subIn subNet₂ subNet₁ p0 p1 hne S).mpr
    hSR).hybridSim party raw
  have hπR' := (Machine.isReplyBounded_embedPair_iff subIn subNet₁ p0 p1 hne π).mpr hπR
  have hφR' := (Machine.isReplyBounded_embedPair_iff subIn subNet₂ p0 p1 hne φ).mpr hφR
  have hch : Witness subIn.party (subIn.party.sum subNet₁)
      (Profile.execCut subIn.party subNet₁ (subIn.party.sum subNet₁) (π.embedPair p0 p1 hne))
      (Profile.all (subIn.party.sum subNet₂)) (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
      (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) :=
    ⟨⟨hS', trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z ⟨hZ, hcap⟩ =>
      close_embedPair_of_dummy p0 p1 hne (child.close _ _ ⟨hZ.restrictPairEnv p0 p1 hne,
        (execCap_embedPair_dummy_iff subIn subNet₁ p0 p1 hne π C Z).mp hcap⟩)⟩
  rintro A ⟨hA, bd, hbd, hsends⟩
  exact ⟨compSim (hybridSim (embedDummySim p0 p1 hne S)) A,
    oneChildWitness ρ _ _ _ party control _ _ _ _ _ _ hch A
      ⟨hA.comp_of_replyBounded_cost (hS'.hybridSim party raw) hHR bd hbd
        fun p req s => hsends p req.2 s, trivial⟩
      (fun C Z ⟨hZ, hcap⟩ => ⟨innerTester_ppt_of_cuts hρ hparty hA hZ hcap.1
          (ReplyCap.of_global _ C hρR.hybridWrap.routeCorrupt),
        adversaryCap_dummy _ _ _ _, ReplyCap.of_global _ C hπR'.routeCorrupt⟩)
      (fun C _ ⟨hZ, hcap⟩ _ => ⟨hZ, adversaryCap_compSim hHR hcap.1,
        ReplyCap.of_global _ C (hρR.hybridWrap.comp hφR'.routeCorrupt).routeCorrupt⟩)⟩

end Compose

/-! ### 5. Untruncated closed strict-PPT output laws -/

section ClosedExec
variable {n : ℕ} [NeZero n] {In Out NQ NR NQ₁ NR₁ NQ₂ NR₂ Q R : Type}
  {inPort : WordPort In Out} {control : WordPort Q R}

/-- Untruncated execution of a pair-embedded strict-PPT protocol is `IsPPT encBool` under
`ExecCap`. -/
theorem isPPT_exec_embedPair_of_execCap {net : WordPort NQ NR} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {π : Protocol 2 In Out NQ NR} (hπ : π.IsPPT inPort.party net)
    {A : ExecAdversary n In Out NQ NR Q R} (hA : A.IsPPT (inPort.party.sum net) control)
    {Z : Environment n In Out Q R} (hZ : Z.IsPPT inPort.party control) (C : Finset (Fin n))
    (hcap : ExecCap inPort.party net control (π.embedPair p0 p1 hne) A C Z) :
    IsPPT encBool (fun κ z => exec (π.embedPair p0 p1 hne) A C Z κ z) :=
  isPPT_exec_of_reachable (WordPort.computable_partyIndex inPort) (hπ.embedPair p0 p1 hne)
    hA hZ C hcap.1 hcap.2

/-- Untruncated ideal execution of `compSim (embedDummySim p0 p1 hne S) A` is `IsPPT encBool` from
`AdversaryCap` of `A` and the two-party `ExecCap` of `(φ, S)` on
`restrictPairEnv (absorbAdversary C A Z)` (no `compSim` certificate, steadiness, or
`PairActivePartyEnv`). -/
theorem isPPT_exec_embedPair_compSim_of_reachable {net₁ : WordPort NQ₁ NR₁}
    {net₂ : WordPort NQ₂ NR₂} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {φ : Protocol 2 In Out NQ₂ NR₂} (hφ : φ.IsPPT inPort.party net₂)
    {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    (hS : S.IsPPT (inPort.party.sum net₂) (inPort.party.sum net₁))
    {A : ExecAdversary n In Out NQ₁ NR₁ Q R} (hA : A.IsPPT (inPort.party.sum net₁) control)
    {Z : Environment n In Out Q R} (hZ : Z.IsPPT inPort.party control) (C : Finset (Fin n))
    (capA : AdversaryCap inPort.party (inPort.party.sum net₁) control A C Z)
    (capS : ExecCap inPort.party net₂ (inPort.party.sum net₁) φ S
      (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne (absorbAdversary C A Z))) :
    IsPPT encBool (fun κ z =>
      exec (φ.embedPair p0 p1 hne) (compSim (embedDummySim p0 p1 hne S) A) C Z κ z) :=
  (isPPT_exec_of_reachable (WordPort.computable_partyIndex inPort) hφ hS
    ((hZ.absorbAdversary_of_reachable hA C capA).restrictPairEnv p0 p1 hne)
    (pairCorrupt p0 p1 hne C) capS.1 capS.2).congr fun κ z => by
      rw [exec_compSim, exec_embedPair_sim]

/-- Untruncated closed `IsPPT encBool` law for `compSim (embedDummySim p0 p1 hne S) A` under
request-cost bounds alone (no steadiness or `Machine.IsReplyBounded`). -/
theorem isPPT_exec_embedPair_compSim_of_cost {net₁ : WordPort NQ₁ NR₁} {net₂ : WordPort NQ₂ NR₂}
    (p0 p1 : Fin n) (hne : p0 ≠ p1) {φ : Protocol 2 In Out NQ₂ NR₂}
    (hφ : φ.IsPPT inPort.party net₂)
    {S : ExecAdversary 2 In Out NQ₂ NR₂ (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)}
    (hS : S.IsPPT (inPort.party.sum net₂) (inPort.party.sum net₁))
    (hSc : AdversaryRequestCostBounded (inPort.party.sum net₂) (inPort.party.sum net₁) S)
    {A : ExecAdversary n In Out NQ₁ NR₁ Q R} (hA : A.IsPPT (inPort.party.sum net₁) control)
    (hAc : AdversaryRequestCostBounded (inPort.party.sum net₁) control A) (C : Finset (Fin n))
    {Z : Environment n In Out Q R} (hZ : Z.IsPPT inPort.party control)
    (hZc : HasPolyRequestCost inPort.party control Z) :
    IsPPT encBool (fun κ z =>
      exec (φ.embedPair p0 p1 hne) (compSim (embedDummySim p0 p1 hne S) A) C Z κ z) :=
  isPPT_exec_embedPair_compSim_of_reachable p0 p1 hne hφ hS hA hZ C
    ((hA.liftAdversary (party := inPort.party)).replyCapOn_of_cost C Z hZc)
    (execCap_of_cost _ net₂ _ (WordPort.computable_partyIndex inPort) hφ hS hSc _ _
      (hasPolyRequestCost_restrictPairEnv inPort net₁ p0 p1 hne
        (hasPolyRequestCost_absorbAdversary _ _ _ hAc C Z hZc)))

end ClosedExec

end Cslib.Crypto.Protocols.UC

end
