/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.QueryBounds
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Simulator
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Per-Query External-Query Budgets for the Circuit-Family Malicious GMW Simulator

Original library infrastructure (no cited external theorem) supporting `#1212` and `#5285`:
per-query external-query weights and bounds for the `n`-party uniform straight-line simulator
`maliciousGMWCircuitFamilySim`, together with the single-query `liftSubNet` unfolding and
`DenseAuthState` pre-state helpers shared by downstream `UC.TypedPush` budget and sharpness proofs
(such as `RandSFE.HonestSimBudgets`, `RandSFE.TypedPushOfBitOT.Budgets`,
`RandSFE.TypedPushPolyTimeTwoParty.Budgets`, and `TypedPushPolyTimeSFETwoParty.Budgets`).

## Model and scope

Every statement holds for every `n : ℕ` (including `n = 0`), every static corruption set
`Cset : Finset (Fin n)`, every security parameter `κ`, arbitrary width schedules and circuit
families, and arbitrary `DenseAuthState n` pre-states (not claimed reachable from `init`), with no
computational hardness assumptions, in this library's static-corruption, pull-based UC model (not
interactive Turing machine UC [Canetti2020]).

Unlike the uniform `n + 2` bound `isQueryBounded_maliciousGMWCircuitFamilySimHandle` in
`CircuitFamily.Simulator`, `gmwFamilyRealCost` assigns `0` to outer-port and `Unit`-channel queries
and to every query when `Cset = Finset.univ`, `1` to ordinary `fAuthGMW` queries, `2` to
corrupted-party `queryOpen` and backdoor `abort`, and `Cset.card + 2` to `deliverOpen`. The
underlying `authGMWIdealCost` is left unguarded at `Cset = Finset.univ` so callers bounding inner
authenticated-GMW simulators can reuse it without case-splitting on full corruption.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWIdealCost`: unguarded per-query ideal-SFE weight of a routed
  `fAuthGMW` query.
* `Cslib.Crypto.Protocols.UC.gmwFamilyRealCost`: per-query external-query budget of
  `maliciousGMWCircuitFamilySim`, collapsing to `0` on outer ports and at `Cset = Finset.univ`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySimExtBound`: shared worst-case per-activation
  external-query budget (`0` at `Finset.univ`, `2` at `∅`, `2 * Cset.card + 4` otherwise).
* `Cslib.Crypto.Protocols.UC.gmwWeights`: `AuthGMWSimWordState.QueryWeights` profile matching
  `authGMWIdealCost Cset` with caller-supplied private-coin weight `coin`.
* `Cslib.Crypto.Protocols.UC.witnessDense`: explicit `DenseAuthState n` pre-state for sharpness
  proofs.

## Main results

* `Cslib.Crypto.Protocols.UC.gmwFamilyRealCost_le_gmwWeights`: dominance of
  `(gmwWeights coin Cset).ideal` over `gmwFamilyRealCost`.
* `Cslib.Crypto.Protocols.UC.isCostBounded_gmwFamilySim`: each activation of
  `maliciousGMWCircuitFamilySim` on `q` issues at most `gmwFamilyRealCost Cset q` external queries.
* `Cslib.Crypto.Protocols.UC.runFrom_gmw_query_bind`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWCircuitFamilySim_handle_abort`: single-query and
  abort-handler peeling through `maliciousGMWCircuitFamilySim`.
* `Cslib.Crypto.Protocols.UC.witnessDense_valid`: capacity validity of `witnessDense`.
* `Cslib.Crypto.Protocols.UC.DenseAuthState.syncHonest_false_eq`,
  `Cslib.Crypto.Protocols.UC.DenseAuthState.setRow_update_getD_self`: `DenseAuthState` helpers.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC simulation
  and hybrid composition, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits

/-- Unguarded ideal-SFE query weight of one routed `fAuthGMW` query answered by
`maliciousGMWCircuitFamilySim` when at least one party is honest (`2` for corrupted-party
`queryOpen` and backdoor `abort`, `Cset.card + 2` for `deliverOpen`, and `1` otherwise). Under full
corruption `Cset = Finset.univ`, `gmwFamilyRealCost` collapses the weight to `0`. -/
@[expose] def authGMWIdealCost {n : ℕ} (Cset : Finset (Fin n)) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inl (_, .queryOpen _) => 2
  | .inl (_, _) => 1
  | .inr .abort => 2
  | .inr (.deliverOpen _ _) => Cset.card + 2
  | .inr _ => 1

/-- Per-query external-query budget of `maliciousGMWCircuitFamilySim` at static corruption set
`Cset`: `0` on outer-party and outer `Unit`-channel queries and whenever `Cset = Finset.univ`, and
`authGMWIdealCost Cset q` on forwarded `fAuthGMW` queries otherwise. -/
@[expose] def gmwFamilyRealCost {n : ℕ} (Cset : Finset (Fin n)) : GMWCircuitFamilyRealQ n → ℕ
  | .inr (.inr q) => if Cset = Finset.univ then 0 else authGMWIdealCost Cset q
  | _ => 0

/-- Shared worst-case per-activation external-query budget for `maliciousGMWCircuitFamilySim`
composed over authenticated GMW simulators (e.g. `OfHCom2`, `OfHCom2OT`, `OfBitOT`) at static
corruption set `Cset`: `0` under full corruption (including `n = 0`), `2` when `Cset = ∅` and
`n ≥ 1`, and `2 * Cset.card + 4` under partial corruption. -/
@[expose] def maliciousGMWCircuitFamilySimExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 2 * Cset.card + 4

/-- `AuthGMWSimWordState.QueryWeights` profile matching `authGMWIdealCost Cset` with private-coin
weight `coin`. -/
@[expose] def gmwWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n)) :
    AuthGMWSimWordState.QueryWeights :=
  ⟨coin, 1, 2, 1, 1, Cset.card + 2, 2⟩

/-- `gmwFamilyRealCost Cset` on forwarded `fAuthGMW` queries is bounded above by
`(gmwWeights coin Cset).ideal`. -/
theorem gmwFamilyRealCost_le_gmwWeights {n : ℕ} (coin : ℕ) (Cset : Finset (Fin n))
    (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)) :
    gmwFamilyRealCost Cset (.inr (.inr q)) ≤ (gmwWeights coin Cset).ideal q := by
  dsimp only [gmwFamilyRealCost]
  split_ifs
  · exact Nat.zero_le _
  · rcases q with ⟨_, x⟩ | bq <;> first | cases x <;> rfl | cases bq <;> rfl

private theorem isQueryBounded_gmwFamilyFlushCorrupt {n : ℕ} (wIn : ℕ) (Cset : Finset (Fin n))
    (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded (gmwFamilyFlushCorrupt wIn Cset s) Cset.card := by
  simpa only [gmwFamilyFlushCorrupt, Nat.mul_one] using
    isCostBounded_foldlM_corrupt Cset 1 _ fun _ _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind_pure

/-- Each activation of `maliciousGMWCircuitFamilySim` on `q` issues at most
`gmwFamilyRealCost Cset q` external ideal-network queries, for every `n`, width schedule, circuit
family, `κ`, corruption set `Cset` (including `Cset = Finset.univ`, where the bound is `0`), and
pre-state `s`. -/
theorem isCostBounded_gmwFamilySim {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle q).run s)
      (gmwFamilyRealCost Cset q) := by
  have hpoll : ProbOracleComp.IsQueryBounded (gmwFamilyPollSubmitted n) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | aq
  · exact .pure _ 0
  · exact .pure _ 0
  by_cases hU : Cset = Finset.univ
  · rcases aq with ⟨i, x⟩ | bq <;>
      simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
        ↓reduceIte] <;> exact .pure _ _
  rcases aq with ⟨i, x⟩ | bq <;>
    simp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run, hU,
      ↓reduceIte, gmwFamilyRealCost, authGMWIdealCost]
  · split_ifs
    · cases x with
      | queryOpen _ =>
        refine hpoll.bind (m := 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_
        dsimp only [gmwFamilyCorruptOpenReply]
        split_ifs
        · exact .pure _ 1
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
            rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0
        all_goals exact .pure _ 1
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0
    · exact .pure _ _
  · cases bq with
    | abort =>
      refine hpoll.bind (m := 1) fun _ => ?_
      dsimp only
      split_ifs
      · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact .pure _ 1
    | deliverOpen _ _ =>
      refine (hpoll.bind (m := Cset.card + 1) fun _ => OracleComp.IsCostBounded.bind_pure ?_).mono
        (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
      dsimp only [gmwFamilyDeliverOpenSync]
      split_ifs
      · exact (isQueryBounded_gmwFamilyFlushCorrupt _ Cset _).bind fun _ =>
          (ProbOracleComp.IsQueryBounded.query _).bind_pure
      · exact (isQueryBounded_gmwFamilyFlushCorrupt _ Cset _).bind fun _ => .pure _ 1
      · exact .pure _ _
    | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

/-- Peel one `liftSubNet`-embedded `queryNet` call through `maliciousGMWCircuitFamilySim`. -/
theorem runFrom_gmw_query_bind {n : ℕ} {α : Type} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (s : DenseAuthState n) :
    (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) s =
      ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle (.inr (.inr q))).run s >>=
        fun p => (maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 :=
  rfl

/-- Unfolding of `maliciousGMWCircuitFamilySim` on backdoor `.abort` when `Cset ≠ Finset.univ`:
polls `.inr .query`, syncs honest inputs, and if `Cset.Nonempty` issues `.inr .abort` and marks
`aborted := true`. -/
theorem maliciousGMWCircuitFamilySim_handle_abort {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ) (sD : DenseAuthState n) :
    let M := gmwCodeCap n (wIn κ) (C κ).code
    ((maliciousGMWCircuitFamilySim n wIn wOut C κ Cset).handle (.inr (.inr (.inr .abort)))).run
        sD =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M (wIn κ) (gmwCodeWireSpec n (wIn κ) (C κ).code)
          (gmwCodePartyOpenWires n (wIn κ) (C κ).code) Cset sub
        if Cset.Nonempty then
          queryNet (.inr .abort) >>= fun _ =>
            pure (.inr (.inr (.inr .ack)), { s₁ with aborted := true })
        else pure (.inr (.inr (.inr .ack)), s₁) := by
  intro M
  dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
    gmwFamilyPollSubmitted]
  rw [ite_eq_right hneU, bind_assoc]
  refine congrArg _ (funext fun r₁ => ?_)
  rcases r₁ with _ | (_ | _) <;> rw [pure_bind]

/-- Explicit `DenseAuthState n` pre-state of capacity `M` for query-budget sharpness proofs: every
wire stores `some false`, no inputs or wire commands are recorded, every party has voted to open
every wire to every party, `aborted = false`, and `opened` and `canAbort` are supplied directly.
Not claimed reachable from `DenseAuthState.empty`. -/
@[expose] def witnessDense {n : ℕ} (M : ℕ) (opd : List (Fin n → Bool)) (ca : Bool) :
    DenseAuthState n where
  wires := List.replicate M (some false)
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => none)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := ca

/-- `witnessDense M opd ca` is valid at capacity `M` whenever `opd.length = M`. -/
theorem witnessDense_valid {n : ℕ} (M : ℕ) {opd : List (Fin n → Bool)}
    (hopd : opd.length = M) (ca : Bool) : (witnessDense M opd ca).Valid M :=
  ⟨by simp [witnessDense], by simp [witnessDense], by simp [witnessDense], by simp [witnessDense],
    hopd, fun row hr _ _ h => by rw [List.eq_of_mem_replicate hr] at h; cases h⟩

/-- When no party is marked submitted, `DenseAuthState.syncHonest` leaves every `Valid M` state
unchanged. -/
theorem DenseAuthState.syncHonest_false_eq {n : ℕ} (M wIn : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (ow : Fin n → List ℕ) (Cset : Finset (Fin n)) {s : DenseAuthState n} (hs : s.Valid M) :
    s.syncHonest M wIn spec ow Cset (fun _ => false) = s := by
  rw [DenseAuthState.syncHonest_eq]
  rcases s with ⟨_, _, _, _, _, _, _⟩
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, DenseAuthState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.ext_getElem
      (by simp [hs.inputVal_length, hs.wireCmd_length, hs.openVote_length]) fun i _ hi => by
        simp [List.getD_eq_getElem?_getD, hi]

/-- Setting party `r`'s flag to `true` in row `w < opd.length` via `DenseAuthState.setRow` reads
back `true` at `(w, r)`. -/
theorem DenseAuthState.setRow_update_getD_self {n : ℕ} {opd : List (Fin n → Bool)} {w : ℕ}
    (hw : w < opd.length) (r : Fin n) :
    (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
      w (fun _ => false) r = true := by
  simp only [DenseAuthState.setRow, List.getD_eq_getElem?_getD, List.getElem?_set_self hw,
    Option.getD_some]
  change (Vector.ofFn (Function.update (opd[w]?.getD fun _ => false) r true))[r.val] = true
  rw [Vector.getElem_ofFn, Fin.eta, Function.update_self]

end Cslib.Crypto.Protocols.UC
