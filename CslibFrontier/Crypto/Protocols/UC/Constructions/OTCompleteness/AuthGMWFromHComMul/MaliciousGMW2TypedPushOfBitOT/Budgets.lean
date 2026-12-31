/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets and Outer-Query Reduction for `maliciousGMW2WordDummySimOfBitOT`

Establishes the per-activation external-query budget of `maliciousGMW2WordDummySimOfBitOT`,
proves that every nested subroutine activation below `authGMW2HybridWord` emits `0` external
queries to `fsfe`, and provides the outer-network handler reduction used by
`MaliciousGMW2TypedPushOfBitOT.Sharpness` and `MaliciousGMW2TypedPushOfBitOT`.

## Model and scope

Every result is original library infrastructure for the two-party, fixed-circuit, single-session,
static-corruption, pull-based simulator `maliciousGMW2WordDummySimOfBitOT wIn wOut C` (no
computational hardness assumptions), reusing `isCostBounded_comp_run` and
`isCostBounded_liftSubNet_of_cost` from `UC.ComposeStepConcrete`:

* **Subroutine-query collapse:** `authGMW2SimWord` answers every `.inr (.inr subQ)` query purely
  via `routedPure` on its shadow `HComMulWordState`, and `hybridSim` keeps `.sub` traffic inside
  `.inr (.inr _)`. Thus `maliciousGMW2WordDummySimOfBitOT` emits `0` external queries on every
  nested commitment, committed-AND, committed-multiplication, string-OT, or bit-OT activation,
  without unfolding `hComMulSimWord` or any lower subroutine simulator.
* **Per-activation external-query budget:** `maliciousGMW2SimOfBitOTExtBound wOut Cset` equals `0`
  at `Cset = Finset.univ`, `2` at `Cset = ∅`, `5` for singleton `Cset` when `wOut = 0`, and `6`
  for singleton `Cset` when `0 < wOut` (independent of `wIn`, `C`, and `κ`). Tightness over
  arbitrary simulator pre-states is proved in `MaliciousGMW2TypedPushOfBitOT.Sharpness`.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` for
  `maliciousGMW2WordDummySimOfBitOT` is not proved here because `hComMulSimWord` and lower
  subroutine simulators are not bounded by this module.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2SimOfBitOTExtBound`: per-activation external-query
  budget of `maliciousGMW2WordDummySimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2OfBitOTOuterQ`: embedding of an outer `AGMWNetQ` query
  into the routed real-network port of `maliciousGMW2WordProtocolOfBitOT`.

## Main results

* `Cslib.Crypto.Protocols.UC.isQueryBounded_maliciousGMW2WordDummySimOfBitOT_sub_zero`: zero
  external queries on every nested subroutine activation.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT`: per-activation
  external-query budget `maliciousGMW2SimOfBitOTExtBound wOut Cset`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2OfBitOT_handle_outer`: reduction of outer scheduling
  queries `maliciousGMW2OfBitOTOuterQ nq` to `agmwSimNetWord` inside `maliciousGMWAuthSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-! ### Budget definition and outer-query embedding -/

/-- Worst-case per-activation external-query budget of `maliciousGMW2WordDummySimOfBitOT` for
output width `wOut` and static corruption set `Cset`: `0` when `Cset = Finset.univ`, `2` when
`Cset = ∅`, `5` for singleton `Cset` with `wOut = 0`, and `6` for singleton `Cset` with
`0 < wOut`. Independent of `wIn`, `C`, and `κ`. -/
@[expose] def maliciousGMW2SimOfBitOTExtBound (wOut : ℕ) (Cset : Finset (Fin 2)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else if wOut = 0 then 5 else 6

/-- Embed an outer `AGMWNetQ` scheduling query into the routed real-network port of
`maliciousGMW2WordProtocolOfBitOT wIn wOut C`. -/
@[expose] def maliciousGMW2OfBitOTOuterQ {wIn : ℕ} (nq : AGMWNetQ) :
    RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ :=
  .inr (.inr (.inr (.inl nq)))

/-! ### Internal query-cost tables -/

private def gmw2IdealCost (wOut : ℕ) (Cset : Finset (Fin 2)) :
    RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2) → ℕ
  | .inl (_, .queryOpen _) => if wOut = 0 then 1 else 2
  | .inl (_, _) => 1
  | .inr .abort => 2
  | .inr (.deliverOpen _ _) => Cset.card + 2
  | .inr _ => 1

private def gmw2OuterCost (B : ℕ) : RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ → ℕ
  | .inr (.inl _) => B
  | _ => 0

private def gmw2OuterBitOTCost (B : ℕ) : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ → ℕ
  | .inr (.inl _) => B
  | _ => 0

private def gmw2RealCost (wIn wOut : ℕ) (Cset : Finset (Fin 2)) : GMWAuthRealQ 2 wIn → ℕ
  | .inr (.inr q) => if Cset = Finset.univ then 0 else gmw2IdealCost wOut Cset q
  | _ => 0

private theorem isCostBounded_gmw2Ideal_query {wOut : ℕ} {Cset : Finset (Fin 2)} :
    (∀ bq : AuthGMWBackQ 2, OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (gmw2IdealCost wOut Cset))
      (qAGMWIdealBack bq) (gmw2IdealCost wOut Cset (.inr bq))) ∧
    (∀ (i : Fin 2) (x : AuthGMWInput 2), OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (gmw2IdealCost wOut Cset))
      (qAGMWIdealParty i x) (gmw2IdealCost wOut Cset (.inl (i, x)))) :=
  ⟨fun bq => (ProbOracleComp.isCostBounded_query _ (Sum.inr bq)).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0,
   fun i x => (ProbOracleComp.isCostBounded_query _ (Sum.inl (i, x))).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0⟩

private theorem isCostBounded_gmwSimFlushCorrupt {wIn wOut : ℕ}
    (Cset : Finset (Fin 2)) (a : AuthGMWState 2) :
    ProbOracleComp.IsQueryBounded
      (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a) Cset.card := by
  have hcard : Cset.card = (if (0 : Fin 2) ∈ Cset then 1 else 0) +
      (if (1 : Fin 2) ∈ Cset then 1 else 0) := by
    rw [show Cset.card = (Finset.univ.filter (· ∈ Cset)).card by
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter],
      Finset.card_filter, Fin.sum_univ_two]
  rw [gmwSimFlushCorrupt, show List.finRange 2 = [0, 1] by decide, hcard]
  dsimp only [gmwSimFlushCorruptAux]
  by_cases h0 : (0 : Fin 2) ∈ Cset <;> by_cases h1 : (1 : Fin 2) ∈ Cset <;>
    simp only [h0, h1, ↓reduceIte]
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact .pure _ 0

private theorem isCostBounded_gmwSimCorruptOpenReply {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (a : AuthGMWState 2)
    (i : Fin 2) (w : ℕ) :
    ProbOracleComp.IsQueryBounded
      (gmwSimCorruptOpenReply C a i w) (if wOut = 0 then 0 else 1) := by
  dsimp only [gmwSimCorruptOpenReply]
  by_cases h1 : w < a.cap ∧ a.opened w i = true
  · rw [ite_eq_left h1]
    by_cases h2 : w = gmwZeroBarrier 2 wIn
    · rw [ite_eq_left h2]
      exact .pure _ _
    · rw [ite_eq_right h2]
      by_cases h3 : gmwOutBase 2 wIn C ≤ w ∧ w < gmwCapVal 2 wIn wOut C
      · have hw : wOut ≠ 0 := by
          have := h3.2
          rw [gmwCapVal_eq] at this
          omega
        rw [dite_eq_left h3, ite_eq_right hw]
        exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
          rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0
      · rw [dite_eq_right h3]
        exact .pure _ _
  · rw [ite_eq_right h1]
    split_ifs <;> exact .pure _ _

private theorem isCostBounded_maliciousGMWAuthSim {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (κ : ℕ) (Cset : Finset (Fin 2)) (q : GMWAuthRealQ 2 wIn)
    (b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWAuthSim 2 wIn wOut C κ Cset).handle q).run b)
      (gmw2RealCost wIn wOut Cset q) := by
  have hpoll : ProbOracleComp.IsQueryBounded
      (gmwPollSFEStatus (n := 2) (wIn := wIn) (wOut := wOut)) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0
  dsimp only [maliciousGMWAuthSim, StateT.run, gmw2RealCost]
  by_cases hU : Cset = Finset.univ
  · rw [ite_eq_left hU]
    rcases q with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact .pure _ _
  rw [ite_eq_right hU]
  rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩ <;> try exact .pure _ _
  · dsimp only [gmw2IdealCost]
    rw [ite_eq_right hU]
    by_cases hi : i ∈ Cset
    · rw [ite_eq_left hi]
      cases x with
      | queryOpen w =>
        exact (hpoll.bind fun _ =>
          (isCostBounded_gmwSimCorruptOpenReply C _ i w).bind_pure).mono
          (show 1 + (if wOut = 0 then 0 else 1) ≤ if wOut = 0 then 1 else 2 by
            split_ifs <;> omega)
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0
    · rw [ite_eq_right hi]
      exact .pure _ _
  · dsimp only [gmw2IdealCost]
    rw [ite_eq_right hU]
    cases bq with
    | abort =>
      refine hpoll.bind (m := 1) fun _ => ?_
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact .pure _ 1
    | deliverOpen _ _ =>
      refine (hpoll.bind (m := Cset.card + 1) fun _ =>
        OracleComp.IsCostBounded.bind_pure ?_).mono
        (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
      split_ifs
      · exact (isCostBounded_gmwSimFlushCorrupt Cset _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (isCostBounded_gmwSimFlushCorrupt Cset _).bind_pure.mono (Nat.le_succ _)
      · exact .pure _ (Cset.card + 1)
    | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

private theorem isCostBounded_agmwSimNetWord {wOut : ℕ} (c : ℕ) (Cset : Finset (Fin 2))
    (nq : AGMWNetQ) (sS : AGMWSimWordState) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmw2IdealCost wOut Cset))
      (agmwSimNetWord c Cset nq sS) (maliciousGMW2SimOfBitOTExtBound wOut Cset) := by
  obtain ⟨hB, hP⟩ := isCostBounded_gmw2Ideal_query (wOut := wOut) (Cset := Cset)
  have hbd : ∀ S : Finset (Fin 2), S ≠ Finset.univ →
      (S.card + 2 ≤ if S = ∅ then 2 else 5) ∧ (∀ x ∈ S, S ≠ ∅ ∧ S.card = 1) := by decide
  have hle (hU : Cset ≠ Finset.univ) :
      Cset.card + 2 ≤ maliciousGMW2SimOfBitOTExtBound wOut Cset := by
    simp only [maliciousGMW2SimOfBitOTExtBound, hU, ↓reduceIte]
    exact (hbd Cset hU).1.trans (by split_ifs <;> omega)
  cases nq with
  | initZero _ | finishAndShare _ _ => exact .pure _ _
  | startWire _ _ _ | startOpen _ _ _ =>
    dsimp only [agmwSimNetWord, agmwSimStartWireWord, agmwSimStartOpenWord]
    split_ifs with h <;> try exact .pure _ _
    exact (hB _).bind_pure.mono
      (le_trans (by dsimp only [gmw2IdealCost]; omega) (hle fun hU => by simp [hU] at h))
  | finalizeWire w op =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeWireWord]
    split_ifs with hok <;> try exact .pure _ _
    have hvote : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmw2IdealCost wOut Cset))
        (agmwSubmitCorruptVoteWord Cset sS.hm w op) 1 := by
      dsimp only [agmwSubmitCorruptVoteWord]
      split_ifs <;> first
        | exact (hP _ _).bind_pure.mono (by cases op <;> simp [gmw2IdealCost, agmwCorruptVoteWord])
        | exact .pure _ 1
    exact (hvote.bind fun _ => (hB _).bind_pure).mono
      (le_trans (Nat.le_add_left 2 _) (hle fun hU => by simp [hU, agmwSimFinalizeOkWord] at hok))
  | sendOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimSendOpenWord]
    split_ifs with h1 hr <;> try exact .pure _ _
    · obtain ⟨hne, hc⟩ := (hbd Cset (fun hU => by simp [hU] at h1)).2 r hr
      refine ((hP r _).bind fun _ => (hB _).bind fun _ => (hP r _).bind_pure).mono ?_
      simp only [gmw2IdealCost, maliciousGMW2SimOfBitOTExtBound, hne, hc, ↓reduceIte,
        show Cset ≠ Finset.univ from fun hU => by simp [hU] at h1]
      split_ifs <;> omega
    · exact ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ _
  | finalizeOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord]
    split_ifs with h1 hs <;> try exact .pure _ _
    · obtain ⟨hne, hc⟩ := (hbd Cset (fun hU => by simp [hU] at h1)).2 (1 - r) hs
      refine (((hP (1 - r) _).bind_pure).bind fun _ => (hB _).bind_pure).mono ?_
      simp only [gmw2IdealCost, maliciousGMW2SimOfBitOTExtBound, hne, hc, ↓reduceIte,
        show Cset ≠ Finset.univ from fun hU => by simp [hU] at h1]
      split_ifs <;> omega
    · rw [pure_bind]
      exact (hB _).bind_pure.mono (hle fun hU => hs (hU ▸ Finset.mem_univ _))
  | abort =>
    dsimp only [agmwSimNetWord, agmwSimAbortWord]
    split_ifs with hne hboth <;> try exact .pure _ _
    exact (hB .abort).bind_pure.mono (le_trans (Nat.le_add_left 2 _)
      (hle fun hU => hboth ⟨hU ▸ Finset.mem_univ 0, hU ▸ Finset.mem_univ 1⟩))

private theorem isCostBounded_authGMW2WordSimOfBitOT {wOut : ℕ} (cap : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin 2))
    (q : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ)
    (s : (authGMW2WordSimOfBitOT cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmw2IdealCost wOut Cset))
      (((authGMW2WordSimOfBitOT cap κ Cset).handle q).run s)
      (gmw2OuterBitOTCost (maliciousGMW2SimOfBitOTExtBound wOut Cset) q) := by
  let B := maliciousGMW2SimOfBitOTExtBound wOut Cset
  refine isCostBounded_comp_run (M := authGMW2SimWord cap κ Cset) (c₁ := gmw2OuterCost B) ?_ ?_ s.2
  · rintro (p | nq | subQ) s'
    · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_agmwSimNetWord (cap κ) Cset nq s')
    · exact .pure _ _
  · rcases q with p | nq | sq
    · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (gmw2OuterCost B) (.inl p))
    · exact (OracleComp.isCostBounded_run_lift_map s.1).mpr
        (ProbOracleComp.isCostBounded_query (gmw2OuterCost B) (.inr (.inl nq)))
    · exact isCostBounded_liftSubNet_of_cost (c₁ := fun _ => 0) (fun _ => Nat.zero_le _)
        (OracleComp.IsCostBounded.of_forall_cost_eq_zero (by rintro (_ | _) <;> rfl) _)

private theorem isCostBounded_gmw2Lift_of_outer {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (κ : ℕ) (Cset : Finset (Fin 2))
    (q : RoutedNetQ 2 (SFEInput (BitString wIn)) MaliciousGMW2OfBitOTNetQ)
    (b : ℕ)
    (hsub : Cset ≠ Finset.univ → ∀ aq : RoutedNetQ 2 (AuthGMWInput 2) AuthGMW2OfBitOTNetQ,
      q = .inr (.inr aq) →
      gmw2OuterBitOTCost (maliciousGMW2SimOfBitOTExtBound wOut Cset) aq ≤ b)
    (s : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).handle q).run s) b := by
  rcases s with ⟨sA, bs⟩
  refine isCostBounded_comp_run (M := maliciousGMWAuthSim 2 wIn wOut C κ Cset)
    (isCostBounded_maliciousGMWAuthSim C κ Cset) ?_ bs
  by_cases hU : Cset = Finset.univ
  · refine (OracleComp.IsCostBounded.of_forall_cost_eq_zero ?_ _).mono (Nat.zero_le _)
    rintro (_ | (_ | (_ | _))) <;> simp [gmw2RealCost, hU]
  rcases q with p | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map sA).mpr
      (ProbOracleComp.isCostBounded_query (gmw2RealCost wIn wOut Cset) (.inl p))).mono
      (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map sA).mpr
      (ProbOracleComp.isCostBounded_query (gmw2RealCost wIn wOut Cset) (.inr (.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_of_cost (c₁ := gmw2IdealCost wOut Cset)
      (fun _ => by simp [gmw2RealCost, hU]) ?_
    exact ((isCostBounded_authGMW2WordSimOfBitOT (wOut := wOut) (gmwCap 2 wIn wOut C) κ Cset aq
      sA).bind_pure).mono (hsub hU aq rfl)

/-! ### Public query budgets -/

/-- **Subroutine-query collapse:** every nested commitment, committed-AND,
committed-multiplication, string-OT, or bit-OT activation of `maliciousGMW2WordDummySimOfBitOT`
emits `0` external queries to `fsfe`, for every `(wIn, wOut, C, κ, Cset)` and simulator state. -/
theorem isQueryBounded_maliciousGMW2WordDummySimOfBitOT_sub_zero (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (κ : ℕ) (Cset : Finset (Fin 2)) (sq : HComMulOfBitOTRealQ)
    (s : (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr sq))))).run s) 0 :=
  isCostBounded_gmw2Lift_of_outer C κ Cset _ 0 (fun _ _ h => by
    cases h
    rfl) s

/-- Each activation of `maliciousGMW2WordDummySimOfBitOT wIn wOut C` makes at most
`maliciousGMW2SimOfBitOTExtBound wOut Cset` external queries, for every `(wIn, wOut, C, κ, Cset)`.
-/
theorem isExtQueryBounded_maliciousGMW2WordDummySimOfBitOT (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (κ : ℕ) (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).IsExtQueryBounded
      (maliciousGMW2SimOfBitOTExtBound wOut Cset) := fun q s =>
  isCostBounded_gmw2Lift_of_outer C κ Cset q _ (fun _ aq _ => by
    rcases aq with _ | _ | _ <;> simp [gmw2OuterBitOTCost]) s

/-! ### Outer-query reduction -/

private theorem runFrom_liftSubNet_map {In Out NetQ NetR : Type} {n : ℕ}
    {In' Out' NetQ' NetR' α β : Type} {ι : Type} {tgt : OracleSpec ι}
    (M : Machine tgt (netSpec (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n In' NetQ'))
      (RoutedNetR Out (NetR ⊕ RoutedNetR Out' NetR'))))
    (f : α → β) (p : ProbOracleComp (netSpec (RoutedNetQ n In' NetQ') (RoutedNetR Out' NetR')) α)
    (b : M.State) :
    M.runFrom (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (f <$> p)) b =
      Prod.map f id <$>
        M.runFrom (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) p) b := by
  dsimp only [liftSubNet]
  exact (congrArg (fun t => M.runFrom t b) (OracleComp.interpret_map _ f p)).trans
    (Machine.runFrom_map M f _ b)

/-- On an outer scheduling query `maliciousGMW2OfBitOTOuterQ nq`,
`maliciousGMW2WordDummySimOfBitOT` leaves its nested multiplication-simulator state untouched and
executes `agmwSimNetWord` directly inside `maliciousGMWAuthSim`. -/
theorem maliciousGMW2OfBitOT_handle_outer (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    (κ : ℕ) (Cset : Finset (Fin 2)) (nq : AGMWNetQ)
    (sMul : (hComMulWordSimOfBitOT (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ Cset).State)
    (sAG : AGMWSimWordState) (b : BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)) :
    ((maliciousGMW2WordDummySimOfBitOT wIn wOut C κ Cset).handle
        (maliciousGMW2OfBitOTOuterQ nq)).run ((sMul, sAG), b) =
      (fun (((_, sAG'), b') :
          (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR) ×
            AGMWSimWordState) × BoundedAuthState 2 (gmwCapVal 2 wIn wOut C)) =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
            RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR),
          ((sMul, sAG'), b'))) <$>
        (maliciousGMWAuthSim 2 wIn wOut C κ Cset).runFrom
          (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
            (NetQ := Unit) (NetR := Unit)
            ((fun sAG' =>
              ((Sum.inr (Sum.inl AGMWNetR.ack) :
                RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR)),
                sAG')) <$>
              agmwSimNetWord (gmwCapVal 2 wIn wOut C) Cset nq sAG)) b := by
  let M := maliciousGMWAuthSim 2 wIn wOut C κ Cset
  let M₁ := authGMW2SimWord (gmwCap 2 wIn wOut C) κ Cset
  let p := agmwSimNetWord (gmwCapVal 2 wIn wOut C) Cset nq sAG
  let fH : RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR) →
      RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR ×
        (hComMulWordSimOfBitOT (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ Cset).State :=
    fun r => (outerReply r, sMul)
  let mkR {α : Type} (r : α) := fun (sAG' : AGMWSimWordState) => (r, (sMul, sAG'))
  have h1 : ((authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C) κ Cset).handle (.inr (.inl nq))).run
      (sMul, sAG) = mkR (Sum.inr (Sum.inl AGMWNetR.ack) :
        RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) <$> p := by
    have hpH : ((StateT.lift (σ :=
        (hComMulWordSimOfBitOT (authGMW2MulCap (gmwCap 2 wIn wOut C)) κ Cset).State)
        (outerReply <$> queryNet (NetQ := AGMWRealQ) (NetR := AGMWRealR)
          (.inr (.inl nq)))).run sMul) =
        fH <$> ProbOracleComp.query (spec := netSpec AGMWRealQ AGMWRealR) (.inr (.inl nq)) :=
      (StateT.run_lift _ _).trans (bind_pure_comp _ _)
    refine (congrArg (fun t => Equiv.prodAssoc _ _ _ <$> M₁.runFrom t sAG) hpH).trans ?_
    refine (congrArg (Functor.map (Equiv.prodAssoc _ _ _))
      ((Machine.runFrom_map M₁ fH _ sAG).trans
        (congrArg (Functor.map (Prod.map fH id))
          (Machine.runFrom_query M₁ (Sum.inr (Sum.inl nq) : AGMWRealQ) sAG)))).trans ?_
    change Equiv.prodAssoc _ _ _ <$> (Prod.map fH id <$>
      ((fun sAG' => (Sum.inr (Sum.inl AGMWNetR.ack), sAG')) <$> p)) = _
    simp only [Functor.map_map]
    rfl
  let wrap : RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR →
      Option (SFEOutput (BitString wOut)) ⊕ Unit ⊕
        RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR := fun r => .inr (.inr r)
  have hinner : ((wrap <$>
      (authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C) κ Cset).handle (.inr (.inl nq))).run
      (sMul, sAG)) = mkR (Sum.inr (Sum.inr (Sum.inr (Sum.inl AGMWNetR.ack))) :
        Option (SFEOutput (BitString wOut)) ⊕ Unit ⊕
          RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR) <$> p :=
    (StateT.run_map (σ := (authGMW2WordSimOfBitOT (gmwCap 2 wIn wOut C) κ Cset).State) _ _ _).trans
      ((congrArg (Functor.map (Prod.map wrap id)) h1).trans (Functor.map_map _ _ _))
  refine (congrArg (fun t => Equiv.prodAssoc _ _ _ <$>
    M.runFrom (liftSubNet (In := SFEInput (BitString wIn)) (Out := SFEOutput (BitString wOut))
      (NetQ := Unit) (NetR := Unit) t) b) hinner).trans ?_
  let gR : (RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR) ×
        AGMWSimWordState) × M.State → _ :=
    fun ((_, sAG'), b') => ((Sum.inr (Sum.inr (Sum.inr (Sum.inl .ack))) :
      RoutedNetR (SFEOutput (BitString wOut)) MaliciousGMW2OfBitOTNetR), ((sMul, sAG'), b'))
  have hL := congrArg (Functor.map (Equiv.prodAssoc _ _ _))
    (runFrom_liftSubNet_map M (mkR (Sum.inr (Sum.inr (Sum.inr (Sum.inl AGMWNetR.ack))) :
      Option (SFEOutput (BitString wOut)) ⊕ Unit ⊕
        RoutedNetR AuthGMWOutput AuthGMW2OfBitOTNetR)) p b)
  have hR := congrArg (Functor.map gR) (runFrom_liftSubNet_map M
    (fun sAG' => ((Sum.inr (Sum.inl AGMWNetR.ack) :
      RoutedNetR AuthGMWOutput (AGMWNetR ⊕ RoutedNetR HComMulOutput HComMulBackR)), sAG')) p b)
  refine hL.trans (Eq.trans ?_ hR.symm)
  simp only [Functor.map_map]
  exact congrArg (fun f => f <$> _) (funext fun ⟨_, _⟩ => rfl)

end Cslib.Crypto.Protocols.UC
