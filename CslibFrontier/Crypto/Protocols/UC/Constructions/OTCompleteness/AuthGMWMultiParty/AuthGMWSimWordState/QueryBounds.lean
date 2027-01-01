/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Weighted Per-Activation Query-Cost Bounds for `authGMWSimWord`

Original library infrastructure (no cited external theorem; supporting `#1212` and `#5285`)
providing a corrupt-party `List.foldlM` cost bound and a single weighted per-activation cost bound
for `authGMWSimWord n cap κ Cset` parameterized by `AuthGMWSimWordState.QueryWeights`. Separating
corrupt-party `AuthGMWInput.queryOpen` queries from ideal backdoor polls (`queryWire` and
`queryOpen`) and from private coin draws lets downstream SFE simulator budget modules (both
randomized and reactive, and both external-query and total-call counts) compose `authGMWSimWord`
with outer simulators at linear rather than multiplicative cost.

## Model and scope

All declarations hold for every `n : ℕ` (including `n = 0` and `n = 1`), every capacity function
`cap`, every `κ`, every static corruption set `Cset : Finset (Fin n)`, and every simulator state
`s : AuthGMWSimWordState n` in the pull-based UC machine model, with no `[NeZero n]` or PPT
hypothesis. This module is kept outside `AuthGMWSimWordState.lean` so callers of the strict-PPT
certificate do not rebuild when query-budget helpers evolve.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights`: per-kind cost weights for private
  coin draws and outgoing ideal-network queries of `authGMWSimWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.ideal`: induced cost function on
  `RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.real`: induced per-activation upper
  bound on `AuthGMWRealQ n` for a static corruption set `Cset`.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_foldlM_corrupt`: corrupt-party `foldlM` cost bound.
* `Cslib.Crypto.Protocols.UC.AuthGMWSimWordState.QueryWeights.isCostBounded_authGMWSimWord`:
  weighted per-activation cost bound for `authGMWSimWord n cap κ Cset`.
* `Cslib.Crypto.Protocols.UC.exists_sendOpen_witness_sim`: pre-state sharpness witness for
  `simNetWord` on `.sendOpen`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC simulation context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem countP_finRange_mem {n : ℕ} (Cset : Finset (Fin n)) :
    (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
  have h : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
  have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [← h, Finset.card_def, Finset.filter_val, hu, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

/-- Folding a step of cost at most `k` over every party `j ∈ Cset` in `List.finRange n` (and
returning `pure ()` for `j ∉ Cset`) has total cost at most `Cset.card * k`. -/
theorem isCostBounded_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type} {cost : ι → ℕ}
    (Cset : Finset (Fin n)) (k : ℕ) (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, OracleComp.IsCostBounded cost (step j) k) :
    OracleComp.IsCostBounded cost
      ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      (Cset.card * k) := by
  have hlist : ∀ l : List (Fin n), OracleComp.IsCostBounded cost
      (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      (l.countP (fun j => decide (j ∈ Cset)) * k) := fun l => by
    induction l with
    | nil => exact .pure () _
    | cons j js ih =>
      simp only [List.foldlM_cons, List.countP_cons]
      by_cases hj : j ∈ Cset
      · simp only [hj, ↓reduceIte, decide_true, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
        exact (hstep j hj).bind fun _ => ih
      · simpa only [hj, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero,
          pure_bind] using ih
  exact countP_finRange_mem Cset ▸ hlist (List.finRange n)

namespace AuthGMWSimWordState

/-- Per-kind cost weights assigned to private coin draws and outgoing ideal-network queries of
`authGMWSimWord`. Corrupt-party `AuthGMWInput.queryOpen` queries are weighted separately from
ideal backdoor polls (`queryWire` and `queryOpen`) because outer SFE simulators may charge them
differently (e.g. `maliciousGMWCircuitFamilySim` charges `2` vs. `1`). -/
structure QueryWeights where
  /-- Cost of each private random sample (`ProbComp.unifFin`). -/
  coin : ℕ
  /-- Cost of each corrupt-party ideal input other than `AuthGMWInput.queryOpen`. -/
  vote : ℕ
  /-- Cost of each corrupt-party `AuthGMWInput.queryOpen` query (`.inl (_, .queryOpen _)`). -/
  partyQueryOpen : ℕ
  /-- Cost of each ideal backdoor poll (`.inr (.queryWire _ _)` or `.inr (.queryOpen _ _)`). -/
  backQuery : ℕ
  /-- Cost of each ideal `.inr (.deliverWire _ _)` backdoor query. -/
  deliverWire : ℕ
  /-- Cost of each ideal `.inr (.deliverOpen _ _)` backdoor query. -/
  deliverOpen : ℕ
  /-- Cost of each ideal `.inr .abort` backdoor query. -/
  abort : ℕ

/-- Outgoing ideal-network query cost induced by `wt` on
`RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)`. -/
@[expose] def QueryWeights.ideal {n : ℕ} (wt : QueryWeights) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inl (_, .queryOpen _) => wt.partyQueryOpen
  | .inl _ => wt.vote
  | .inr (.queryWire _ _) | .inr (.queryOpen _ _) => wt.backQuery
  | .inr (.deliverWire _ _) => wt.deliverWire
  | .inr (.deliverOpen _ _) => wt.deliverOpen
  | .inr .abort => wt.abort

/-- Per-activation upper bound on the weighted cost of `authGMWSimWord n cap κ Cset` for an
incoming query `q : AuthGMWRealQ n` under static corruption set `Cset`. -/
@[expose] def QueryWeights.real {n : ℕ} (wt : QueryWeights) (Cset : Finset (Fin n)) :
    AuthGMWRealQ n → ℕ
  | .inl _ => 0
  | .inr (.sub j _) => Fin.cases 0 (fun _ => wt.coin) j
  | .inr (.outer nq) => match nq with
    | .initZero _ | .finishInputShare _ _ | .finishAndShare _ _ | .sacFinishProd _ _ _
    | .sacOpenV _ _ _ | .sacVerify _ _ _ | .syncVerify _ => 0
    | .sacStart i _ _ | .sacCommitCoin i _ _ | .sacOpenCoin i _ _ | .sacOpenD i _ _ =>
      if i ∈ Cset then 0 else wt.coin
    | .syncCommitMask sk | .syncRespond sk _ => if sk.sender ∈ Cset then 0 else wt.coin
    | .syncChallenge sk _ => if sk.verifier ∈ Cset then 0 else wt.coin
    | .startWire i _ _ | .startOpen i _ _ => if i ∈ Cset then 0 else wt.backQuery
    | .sendOpen s _ r =>
      if s ∈ Cset then 0
      else if r ∈ Cset then Cset.card * wt.vote + wt.deliverOpen + wt.partyQueryOpen
      else wt.coin
    | .finalizeOpen _ r => if r ∈ Cset then 0 else Cset.card * wt.vote + wt.deliverOpen
    | .finalizeWire _ _ => if Cset = Finset.univ then 0 else Cset.card * wt.vote + wt.deliverWire
    | .abort => if Cset = Finset.univ ∨ Cset = ∅ then 0 else wt.abort

/-- Every activation of `authGMWSimWord n cap κ Cset` on `q : AuthGMWRealQ n` from any state `s`
has total cost at most `wt.real Cset q` when private coin draws cost `wt.coin` and outgoing
ideal-network queries cost `wt.ideal`. -/
theorem QueryWeights.isCostBounded_authGMWSimWord {n : ℕ} (wt : QueryWeights) (cap : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => wt.coin) wt.ideal)
      (((authGMWSimWord n cap κ Cset).handle q).run s) (wt.real Cset q) := by
  let c : ℕ ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ :=
    Sum.elim (fun _ => wt.coin) wt.ideal
  have hcoin {α : Type} {p : ProbComp α} (hp : p.IsQueryBounded 1) :
      (ProbOracleComp.sample (spec := AuthGMWSim.IdealNetSpec n) p).IsCostBounded c wt.coin := by
    have hh := OracleComp.IsCostBounded.interpret (cost' := c)
      (fun k => OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSim.IdealNetSpec n))
        (Sum.inl k))
      (hp.mul_of_le (c := wt.coin) (cost' := fun _ => wt.coin) fun _ => by simp)
    simpa only [ProbOracleComp.sample, OracleComp.substitute_eq_interpret, Nat.one_mul] using hh
  have hqB (bq : AuthGMWBackQ n) :
      (AuthGMWSim.qIdealBack bq).IsCostBounded c (wt.ideal (.inr bq)) :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr bq))).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0
  have hqP (i : Fin n) (x : AuthGMWInput n) :
      (AuthGMWSim.qIdealParty i x).IsCostBounded c (wt.ideal (.inl (i, x))) :=
    (OracleComp.IsCostBounded.query (Sum.inr (Sum.inl (i, x)))).bind_zero_right fun r => by
      cases r <;> exact .pure _ 0
  have hfc (f : Fin n → AuthGMWInput n) (hf : ∀ j, wt.ideal (.inl (j, f j)) ≤ wt.vote) :
      (AuthGMWSim.forCorrupt Cset f).IsCostBounded c (Cset.card * wt.vote) :=
    isCostBounded_foldlM_corrupt Cset wt.vote _ fun j _ => ((hqP j (f j)).mono (hf j)).bind_pure
  have hneU (hp : AuthGMWSim.pivot? Cset ≠ none) : Cset ≠ Finset.univ := fun h =>
    hp (by simp [h, AuthGMWSim.pivot?])
  have hneE : Cset.Nonempty → Cset ≠ ∅ := Finset.Nonempty.ne_empty
  rcases q with _ | (nq | ⟨j, subQ⟩)
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    cases nq <;> dsimp only [simNetWord, QueryWeights.real, simStartWireWord, simSacStartWord,
      simSacCommitCoinWord, simSacOpenCoinWord, simSacOpenDWord, simSyncCommitMaskWord,
      simSyncChallengeWord, simSyncRespondWord, simStartOpenWord, simSendOpenWord,
      simFinalizeOpenWord, simFinalizeWireWord, simAbortWord]
    all_goals repeat' (first
      | exact .pure _ _
      | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | split
      | exact (hcoin unifBool_isQueryBounded).bind_pure
      | exact (hqB _).bind_pure
      | exact (hqB _).bind_zero_right fun _ => by split <;> exact .pure _ 0
      | exact (hfc _ fun _ => le_rfl).bind fun _ => (hqB _).bind_pure
      | exact (hfc _ fun _ => by cases ‹AuthGMWWireOp n› <;> exact le_rfl).bind fun _ =>
          (hqB _).bind_pure
      | exact ((hfc _ fun _ => le_rfl).bind fun _ => (hqB _).bind fun _ =>
          (hqP _ _).bind_pure).mono (Nat.add_assoc _ _ _).ge)
    all_goals exact False.elim (by simp_all)
  · refine Fin.cases (fun _ => .pure _ 0) (fun e subQ => ?_) j subQ
    simp only [authGMWSimWord, StateT.run, handleWord, simSubWord, QueryWeights.real,
      Fin.cases_succ]
    refine (hcoin ?_).bind_pure
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [simPairRoutedWord]
      repeat' (first | exact .pure _ 1 | split)
    · refine OracleComp.IsCostBounded.bind_pure ?_
      cases bq <;> dsimp only [simPairBackdoorWord]
      all_goals repeat' (first | exact unifBool_isQueryBounded.bind_pure | exact .pure _ 1 | split)

end AuthGMWSimWordState

private def witnessPadHM (mId : ℕ) : HComMulWordState :=
  let bk : HComWordState := { cap := mId + 1, opened := [([], false)], openDelivered := [[]] }
  { HComMulWordState.init (mId + 1) ∅ with
    hcomAnd := { HComAndWordState.init (mId + 1) with hcom := { bank0 := bk, bank1 := bk } }
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }

private theorem pairReply_witnessPadHM_mul {n : ℕ} (mId : ℕ) {i j : Fin n} (hne : i ≠ j) :
    authGMWExtractMulShare
      (AuthGMWSimWordState.pairReplyWord (fun _ => witnessPadHM mId) i j (.queryMul mId)) =
      some false := by
  dsimp only [AuthGMWSimWordState.pairReplyWord, findPair?]
  rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ _)]
  dsimp only [HComMulState.stepInput]
  rw [HComMulWordState.toHComMulState_cap]
  simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
    HComMulWordState.init, mkBool2, witnessPadHM, authGMWExtractMulShare]

/-- Pre-state witness for `simNetWord` on `.sendOpen h₀ w r` from the honest pivot `h₀` to a
corrupted party `r ∈ Cset`: triggers `forCorrupt Cset (openTo w r)`, `deliverOpen w r`, and
`queryOpen w`. -/
theorem exists_sendOpen_witness_sim {n : ℕ} (κ M w : ℕ) (hw : w < M)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sAG f, AuthGMWSimWordState.simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
      AuthGMWSim.forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }
            pub := { openReady := (List.finRange n).map fun j => (j, w, r) } }
    hm := fun _ => witnessPadHM mId }
  refine ⟨h₀, sAG, ?_⟩
  dsimp only [AuthGMWSimWordState.simNetWord, AuthGMWSimWordState.simSendOpenWord]
  rw [ite_eq_left hne, ite_eq_right hh₀,
    show AuthGMWWordState.allOpenStarted sAG.st.pub w r = true by
      simp [AuthGMWWordState.allOpenStarted, sAG]]
  simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
    Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte,
    pairReply_witnessPadHM_mul mId hne, show AuthGMWSim.isPivot Cset h₀ = true by
      simp [AuthGMWSim.isPivot, AuthGMWSim.pivot?, hH, h₀], hr, map_eq_pure_bind, bind_assoc, mId]
  exact ⟨_, rfl⟩

end Cslib.Crypto.Protocols.UC

end
