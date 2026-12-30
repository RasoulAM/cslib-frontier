/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBitOT
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# External-Query Budgets and Sharpness for `randSFESimOfBitOT`

Proves the exact worst-case per-activation external-query budget of `randSFESimOfBitOT` (and of the
intermediate hybrid simulator for `randSFEProtocolOfBitOT` over `randSFEProtocol`), together with
the outer-query reduction used by `RandSFE.TypedPushOfBitOT` to establish `UC.TypedPush` fuel
thresholds and single-party honest completion.

## Model and scope

Every result is original library infrastructure supporting `#1212` and `#5285` for the fixed-`n`,
single-session, static-corruption, pull-based simulator `randSFESimOfBitOT` (all `n : ℕ`, including
`0`, arbitrary widths and circuit families, no hardness assumptions).

* **Subroutine-query collapse:** `authGMWSimWord` answers every `.sub j sq` query using only
  private coins and local shadow state, and every lower simulator layer (`hetMultiHybridSim` and
  `singleSlotSim`) keeps `.sub` traffic inside `.sub`. Thus `randSFESimOfBitOT` emits `0` external
  queries on every nested commitment, multiplication, or bit-OT subroutine activation, without
  unfolding `multiHComSimWord` or any lower subroutine simulator.
* **Exact external-query budget:** `randSFESimOfBitOTExtBound Cset` equals `0` when
  `Cset = Finset.univ` (including `n = 0`), `2` when `Cset = ∅` and `n ≥ 1`, and
  `2 * Cset.card + 4` for every nonempty proper `Cset`, independent of `κ`, `wIn`, `wRand`, `wOut`,
  and `C`.
* **Pre-state sharpness:** the budget cannot be lowered over arbitrary simulator pre-states (as
  quantified by `Machine.IsExtQueryBounded`) at `n = 1, Cset = ∅` (refuting `1` via `finalizeOpen`)
  or at any nonempty proper `Cset` whenever `0 < wOut κ` (refuting `2 * Cset.card + 3` via
  `sendOpen` on the first masked output wire; when `wOut κ = 0`, no masked output wire exists, so
  the final `queryOpen` poll is absent). These refutations construct explicit pre-states and do not
  claim reachability from `init`.
* **Total sampling-call bounds omitted:** `Machine.IsBounded` for `randSFESimOfBitOT` is not proved
  here because `multiHComSimWord` is not `@[expose]` and exports no public `IsBounded` lemma.

## Main definitions

* `Cslib.Crypto.Protocols.UC.randSFESimOfBitOTExtBound`: worst-case per-activation external-query
  budget of `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOTOuterQ`: embedding of an outer `AuthGMWNetQ n` query into
  the routed real-network port of `randSFEProtocolOfBitOT`.

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEOfBitOT_midSim`: external-query budget of the
  intermediate `hybridSim (maliciousGMWCircuitFamilySimOfBitOT …)` simulator when
  `Cset ≠ Finset.univ`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_randSFESimOfBitOT_sub_zero`: zero external queries on
  every nested subroutine activation of `randSFESimOfBitOT`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFESimOfBitOT`: per-activation external-query
  budget `randSFESimOfBitOTExtBound Cset`.
* `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_honest_handle_outer`,
  `Cslib.Crypto.Protocols.UC.randSFEOfBitOT_honest_handle_back`: forwarding and one-backdoor-query
  reductions of the honest-branch simulator on `randSFEOfBitOTOuterQ nq`.
* `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_empty_one`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_randSFESimOfBitOT_pred`: pre-state sharpness of
  `randSFESimOfBitOTExtBound`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  and simulation, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState
open AuthGMWSim (IdealNetSpec pivot? isPivot forCorrupt)

/-! ### External-query budget and subroutine-query collapse -/

/-- Worst-case per-activation external-query budget of `randSFESimOfBitOT` for static corruption set
`Cset`: `0` under full corruption (including `n = 0`), `2` when `Cset = ∅` and `n ≥ 1`, and
`2 * Cset.card + 4` under partial corruption. Independent of `κ`, widths, and the circuit. -/
@[expose] def randSFESimOfBitOTExtBound {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if Cset = Finset.univ then 0 else if Cset = ∅ then 2 else 2 * Cset.card + 4

/-- Embed an outer `AuthGMWNetQ n` scheduling query into the routed real-network port of
`randSFEProtocolOfBitOT`. -/
@[expose] def randSFEOfBitOTOuterQ {n : ℕ} (nq : AuthGMWNetQ n) :
    RoutedNetQ n (SFEInput (List Bool)) (RandSFEOfBitOTNetQ n) :=
  .inr (.inr (.inr (.inr (.inr (.outer nq)))))

private def authGMWIdealCost {n : ℕ} (Cset : Finset (Fin n)) :
    RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inl (_, .queryOpen _) => 2
  | .inl (_, _) => 1
  | .inr .abort => 2
  | .inr (.deliverOpen _ _) => Cset.card + 2
  | .inr _ => 1

private def gmwRealCost {n : ℕ} (Cset : Finset (Fin n)) : GMWCircuitFamilyRealQ n → ℕ
  | .inr (.inr q) => authGMWIdealCost Cset q
  | _ => 0

private def hetOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 1) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private abbrev AuthGMWSubRQ (n : ℕ) (NQ : Fin (pairCount n + 1) → Type) :
    Fin (pairCount n + 1) → Type :=
  fun i => RoutedNetQ n (AuthGMWSubIn n i) (NQ i)

private abbrev AuthGMWSubSim (n : ℕ) (NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 1) → Type) :=
  (j : Fin (pairCount n + 1)) →
    Adversary n (AuthGMWSubRQ n NQ₁ j) (RoutedNetR (AuthGMWSubOut n j) (NR₁ j))
      (AuthGMWSubRQ n NQ₂ j) (RoutedNetR (AuthGMWSubOut n j) (NR₂ j))

private theorem countP_finRange_mem {n : ℕ} (Cset : Finset (Fin n)) :
    (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
  have h : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
  have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [← h, Finset.card_def, Finset.filter_val, hu, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

private theorem isCostBounded_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type}
    {cost : ι → ℕ} (Cset : Finset (Fin n)) (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, OracleComp.IsCostBounded cost (step j) 1) :
    OracleComp.IsCostBounded cost
      ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      Cset.card := by
  suffices h : ∀ l : List (Fin n), OracleComp.IsCostBounded cost
      (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) ())
      (l.countP fun x => decide (x ∈ Cset)) from (countP_finRange_mem Cset) ▸ h (List.finRange n)
  intro l
  induction l with
  | nil => exact .pure () 0
  | cons j l ih =>
    simp only [List.foldlM_cons, List.countP_cons]
    by_cases hj : j ∈ Cset
    · simp only [hj, ↓reduceIte, decide_true]
      exact ((hstep j hj).bind fun _ => ih).mono (Nat.add_comm 1 _).le
    · simp only [hj, ↓reduceIte, decide_false, pure_bind]
      exact ih

private theorem isCostBounded_comp_run {ι₁ ι₂ : Type} {S₁ : ι₁ → Type} {S₂ : ι₂ → Type}
    {α σ₁ : Type} {c₁ : ι₁ → ℕ} {c₂ : ι₂ → ℕ} {b : ℕ} {M : Machine S₂ S₁}
    (hM : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂) ((M.handle q).run s) (c₁ q))
    {p : ProbOracleComp S₁ (α × σ₁)}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₁) p b) (s₂ : M.State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂)
      (Equiv.prodAssoc α σ₁ M.State <$> M.runFrom p s₂) b :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsCostBounded.run_interpret hM hp s₂)

private theorem isCostBounded_hetSub_map {n : ℕ} {NQ : Fin (pairCount n + 1) → Type}
    {R α : Type} (B : ℕ) (j : Fin (pairCount n + 1)) (q : AuthGMWSubRQ n NQ j) (f : R → α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B))
      (f <$> ProbOracleComp.query (spec := netSpec _ R) (Sum.inr (.sub j q))) 0 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query (hetOuterCost (SubQ := AuthGMWSubRQ n NQ) B)
      (Sum.inr (.sub j q)))

private theorem isCostBounded_hetMulti_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 1) → Type} (S : AuthGMWSubSim n NQ₁ NR₁ NQ₂ NR₂)
    (κ : ℕ) (Cset : Finset (Fin n)) (B : ℕ) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
      (((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWNetQ n) (NetR := AuthGMWNetR) S κ Cset).handle q).run s)
      (hetOuterCost B q) := by
  rw [hetMultiHybridSim_eq_pkg]
  rintro (p | nq | ⟨j, sq⟩) s
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
  · exact (OracleComp.isCostBounded_run_lift_map s).mpr
      (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
  · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
      (fun _ => rfl) _).interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr q' => isCostBounded_hetSub_map (NQ := NQ₂) B j q' _

private theorem isCostBounded_authGMWSimWord {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWRealQ n) (s : AuthGMWSimWordState n) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((authGMWSimWord n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then 2 else 2 * Cset.card + 4) q) := by
  let cost := authGMWIdealCost Cset
  set B := if Cset = ∅ then 2 else 2 * Cset.card + 4
  have hB (bq : AuthGMWBackQ n) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (AuthGMWSim.qIdealBack bq) (cost (.inr bq)) :=
    (ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) cost (.inr bq)).bind_zero_right
      fun r => by cases r <;> exact .pure _ 0
  have hP (i : Fin n) (x : AuthGMWInput n) : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
      (AuthGMWSim.qIdealParty i x) (cost (.inl (i, x))) :=
    (ProbOracleComp.isCostBounded_query (spec := IdealNetSpec n) cost (.inl (i, x))).bind_zero_right
      fun r => by cases r <;> exact .pure _ 0
  have hFC (f : Fin n → AuthGMWInput n) (hf : ∀ j, cost (.inl (j, f j)) = 1) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (forCorrupt Cset f) Cset.card :=
    isCostBounded_foldlM_corrupt Cset _ fun j _ => (hP j (f j)).bind_pure.mono (hf j).le
  have hB2 : 2 * Cset.card + 2 ≤ B := by by_cases he : Cset = ∅ <;> simp [B, he]
  rcases q with _ | nq | ⟨j, sq⟩
  · exact .pure _ 0
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    change OracleComp.IsCostBounded _ (simNetWord κ (cap κ) Cset nq s) B
    cases nq
    all_goals dsimp only [simNetWord, simStartWireWord, simSacStartWord, simSacCommitCoinWord,
      simSacOpenCoinWord, simSacOpenDWord, simSyncCommitMaskWord, simSyncChallengeWord,
      simSyncRespondWord, simStartOpenWord, simSendOpenWord, simFinalizeOpenWord,
      simFinalizeWireWord, simAbortWord]
    all_goals repeat' first
      | with_reducible exact .pure _ _
      | with_reducible refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      | with_reducible refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
      | split
    · exact (hB _).bind_pure.mono (show 1 ≤ B by omega)
    · exact ((hFC _ fun _ => by cases ‹AuthGMWWireOp n› <;> rfl).bind fun _ =>
        (hB _).bind_pure).mono (show Cset.card + 1 ≤ B by omega)
    · exact ((hB _).bind_zero_right fun _ => by split_ifs <;> exact .pure _ 0).mono
        (show 1 ≤ B by omega)
    · exact ((hB _).bind_zero_right fun _ => by split_ifs <;> exact .pure _ 0).mono
        (show 1 ≤ B by omega)
    · refine ((hFC (fun _ => .openTo _ _) fun _ => rfl).bind fun _ => (hB _).bind fun _ =>
        (hP _ _).bind_pure).mono ?_
      simp only [B, cost, authGMWIdealCost, Finset.ne_empty_of_mem ‹_ ∈ Cset›, ↓reduceIte]
      omega
    · exact ((hFC (fun _ => .openTo _ _) fun _ => rfl).bind fun _ => (hB _).bind_pure).mono
        (show Cset.card + (Cset.card + 2) ≤ B by omega)
    · exact (hB _).bind_pure.mono (show 2 ≤ B by omega)
  · exact Fin.cases (fun _ => .pure _ 0)
      (fun _ _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0) j sq

private theorem isCostBounded_authGMWWordSimOfBitOT {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : AuthGMWOfBitOTRealQ n)
    (s : (authGMWWordSimOfBitOT n cap κ Cset).State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset))
      (((authGMWWordSimOfBitOT n cap κ Cset).handle q).run s)
      (hetOuterCost (if Cset = ∅ then 2 else 2 * Cset.card + 4) q) := by
  let B := if Cset = ∅ then 2 else 2 * Cset.card + 4
  have h1 : ∀ q' s', OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (hetOuterCost B))
      (((authGMWWordSimOfHCom2 n cap κ Cset).handle q').run s') (hetOuterCost B q') := by
    rintro (p | nq | ⟨j, sq⟩) s'
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inl p))
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (hetOuterCost B) (Sum.inr (.outer nq)))
    · exact Fin.cases (motive := fun j => ∀ sq', OracleComp.IsCostBounded
          (Sum.elim (fun _ => 0) (hetOuterCost B))
          (((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.sub j sq'))).run s') 0)
        (fun _ => (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
            (fun _ => rfl) _).interpret fun
          | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
          | .inr q₀ => isCostBounded_hetSub_map (NQ := AuthGMWSubBackQ n) B 0 q₀ _)
        (fun e qₑ => isCostBounded_hetSub_map (NQ := AuthGMWSubBackQ n) B e.succ qₑ _) j sq
  have h2 (q' : AuthGMWOfHCom2OTRealQ n)
      (s' : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State × _) :=
    isCostBounded_comp_run (M := authGMWWordSimOfHCom2 n cap κ Cset) h1
      (isCostBounded_hetMulti_outer _ κ Cset B q' s'.1) s'.2
  have h3 := fun q' (s' : _ × _) => isCostBounded_comp_run (M := authGMWSimWord n cap κ Cset)
    (isCostBounded_authGMWSimWord cap κ Cset) (h2 q' s'.1) s'.2
  exact isCostBounded_comp_run (M := authGMWWordSimOfHCom2OT n cap κ Cset) h3
    (isCostBounded_hetMulti_outer _ κ Cset B q s.1) s.2

private theorem isCostBounded_gmwFamilySim {n : ℕ} (wI wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (n * wI κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : GMWCircuitFamilyRealQ n) (s : DenseAuthState n) :
    ProbOracleComp.IsQueryBounded
      (((maliciousGMWCircuitFamilySim n wI wOut D κ Cset).handle q).run s)
      (gmwRealCost Cset q) := by
  have hpoll : ProbOracleComp.IsQueryBounded (gmwFamilyPollSubmitted n) 1 :=
    (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
      rcases r with _ | (_ | _) <;> exact .pure _ 0
  rcases q with _ | ⟨⟩ | (⟨i, x⟩ | bq)
  · exact .pure _ 0
  · exact .pure _ 0
  · dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmwRealCost]
    split_ifs with _ _
    · exact .pure _ _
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
  · dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmwRealCost]
    split
    · exact .pure _ _
    · cases bq with
      | abort =>
        refine hpoll.bind (m := 1) fun _ => ?_
        dsimp only
        split_ifs
        · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
        · exact .pure _ 1
      | deliverOpen _ _ =>
        refine (hpoll.bind (m := Cset.card + 1) fun _ =>
          OracleComp.IsCostBounded.bind_pure ?_).mono
          (show 1 + (Cset.card + 1) ≤ Cset.card + 2 by omega)
        dsimp only [gmwFamilyDeliverOpenSync]
        split
        · refine (isCostBounded_foldlM_corrupt Cset _ fun _ _ =>
            (ProbOracleComp.IsQueryBounded.query _).bind_pure).bind fun _ => ?_
          split
          · exact (ProbOracleComp.IsQueryBounded.query _).bind_pure
          · exact .pure _ 1
        · exact .pure _ _
      | _ => exact hpoll.bind_zero_right fun _ => .pure _ 0

private theorem isCostBounded_liftSubNet_gmw {n : ℕ} {α : Type} (Cset : Finset (Fin n))
    {p : ProbOracleComp (IdealNetSpec n) α} {b : ℕ}
    (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (authGMWIdealCost Cset)) p b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (gmwRealCost Cset))
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) b :=
  hp.interpret fun
    | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
    | .inr q => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.isCostBounded_query (gmwRealCost Cset) (Sum.inr (Sum.inr q)))

private theorem isExtQueryBounded_randSFEHonestSim (n : ℕ) (wIn wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

/-- When some party is honest (`Cset ≠ Finset.univ`), the intermediate simulator
`hybridSim (maliciousGMWCircuitFamilySimOfBitOT …)` mapping `randSFEProtocolOfBitOT` to the
coin-sharing hybrid `randSFEProtocol` makes at most `randSFESimOfBitOTExtBound Cset` external
queries per activation. -/
theorem isExtQueryBounded_randSFEOfBitOT_midSim {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    (hybridSim (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)) κ Cset).IsExtQueryBounded
      (randSFESimOfBitOTExtBound Cset) := by
  have h1 : 1 ≤ randSFESimOfBitOTExtBound Cset := by
    simp only [randSFESimOfBitOTExtBound, hC, ↓reduceIte]
    split_ifs <;> omega
  refine (hybridSim_isExtQueryBounded (tS := randSFESimOfBitOTExtBound Cset) fun q s => ?_).mono
    (max_le le_rfl h1)
  refine isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
    (isCostBounded_gmwFamilySim _ wOut _ κ Cset) ?_ s.2
  rcases q with p' | ⟨⟩ | aq
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwRealCost Cset) (Sum.inl p'))).mono (Nat.zero_le _)
  · exact ((OracleComp.isCostBounded_run_lift_map s.1).mpr
      (ProbOracleComp.isCostBounded_query (gmwRealCost Cset) (Sum.inr (Sum.inl ())))).mono
      (Nat.zero_le _)
  · refine isCostBounded_liftSubNet_gmw Cset
      ((isCostBounded_authGMWWordSimOfBitOT _ κ Cset aq s.1).bind_pure.mono ?_)
    rcases aq with _ | _ | _ <;> simp [hetOuterCost, randSFESimOfBitOTExtBound, hC]

/-- **Subroutine-query collapse:** every nested commitment, multiplication, or bit-OT subroutine
activation of `randSFESimOfBitOT` emits `0` external queries to `fsfeRandCircuitFamily`, for every
`n`, circuit family, `κ`, corruption set, and simulator state. -/
theorem isQueryBounded_randSFESimOfBitOT_sub_zero (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (j : Fin (pairCount n + 1))
    (sq : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfBitOTNQ n j))
    (s : (randSFESimOfBitOT n wIn wRand wOut C κ Cset).State) :
    ProbOracleComp.IsQueryBounded
      (((randSFESimOfBitOT n wIn wRand wOut C κ Cset).handle
        (.inr (.inr (.inr (.inr (.inr (.sub j sq))))))).run s) 0 := by
  revert s
  by_cases hC : Cset = Finset.univ
  · have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
        localSim (randSFEProtocolOfBitOT n wIn wRand wOut C) κ Cset := ite_eq_left hC
    rw [hS]
    exact fun _ => ProbOracleComp.IsQueryBounded.sample _
  · have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
        compSim (randSFEHonestSim n wIn wRand)
          (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C))) κ Cset := ite_eq_right hC
    rw [hS]
    rintro ⟨⟨sA, sD⟩, sH⟩
    have ha := isCostBounded_authGMWWordSimOfBitOT
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset (.inr (.sub j sq)) sA
    have hg : ProbOracleComp.IsQueryBounded
        (((maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C) κ Cset).handle
          (.inr (.inr (.inr (.sub j sq))))).run (sA, sD)) 0 :=
      isCostBounded_comp_run (M := maliciousGMWCircuitFamilySim n _ wOut _ κ Cset)
        (isCostBounded_gmwFamilySim _ wOut _ κ Cset)
        (isCostBounded_liftSubNet_gmw Cset ha.bind_pure) sD
    exact isCostBounded_comp_run (M := randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)
      (isExtQueryBounded_liftSubNet hg.bind_pure) sH

/-- Each activation of `randSFESimOfBitOT` makes at most `randSFESimOfBitOTExtBound Cset` external
queries, for every `n` (including `0`), circuit family, `κ`, and static corruption set `Cset`. -/
theorem isExtQueryBounded_randSFESimOfBitOT (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfBitOTExtBound Cset) := by
  dsimp only [randSFESimOfBitOT, fullCorruptionSim]
  by_cases hC : Cset = Finset.univ
  · simp only [hC, ↓reduceIte, randSFESimOfBitOTExtBound]
    exact fun _ _ => ProbOracleComp.IsQueryBounded.sample _
  · simp only [hC, ↓reduceIte]
    exact ((isExtQueryBounded_randSFEOfBitOT_midSim wIn wRand wOut C κ hC).comp
      (isExtQueryBounded_randSFEHonestSim n wIn wRand κ Cset)).mono (Nat.mul_one _).le

/-! ### Outer-query reduction -/

private theorem hetMultiHybridSim_handle_outer {n : ℕ}
    {NQ₁ NR₁ NQ₂ NR₂ : Fin (pairCount n + 1) → Type} (S : AuthGMWSubSim n NQ₁ NR₁ NQ₂ NR₂)
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n) :
    ∀ s, ((hetMultiHybridSim (In := AuthGMWInput n) (Out := AuthGMWOutput)
        (NetQ := AuthGMWNetQ n) (NetR := AuthGMWNetR) S κ Cset).handle (.inr (.outer nq))).run s =
      (fun r => (outerReply r, s)) <$> ProbOracleComp.query (.inr (.outer nq)) := by
  rw [hetMultiHybridSim_eq_pkg]
  exact StateT.run_lift_map outerReply _

private theorem authGMWWordSimOfBitOT_handle_outer {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n cap κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n cap κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n cap κ Cset).State) (sAG : AuthGMWSimWordState n) :
    ((authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run
        (sSlot, (sTail, sMH), sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), (sSlot, (sTail, sMH), res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
  let sAG₀ : (authGMWSimWord n cap κ Cset).State := sAG
  let sMid : (authGMWWordSimOfHCom2OT n cap κ Cset).State := ((sTail, sMH), sAG)
  have hS1 : ((authGMWWordSlotSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run sSlot =
      (fun r => (outerReply r, sSlot)) <$> ProbOracleComp.query (.inr (.outer nq)) :=
    hetMultiHybridSim_handle_outer _ κ Cset nq sSlot
  have hS2 : ((authGMWWordTailSimOfHCom2OT n cap κ Cset).handle (.inr (.outer nq))).run sTail =
      (fun r => (outerReply r, sTail)) <$> ProbOracleComp.query (.inr (.outer nq)) :=
    hetMultiHybridSim_handle_outer _ κ Cset nq sTail
  have hS3 : ((authGMWWordSimOfHCom2 n cap κ Cset).handle (.inr (.outer nq))).run sMH =
      (fun r => (outerReply r, sMH)) <$> ProbOracleComp.query (.inr (.outer nq)) := rfl
  have hS4 : ((authGMWSimWord n cap κ Cset).handle (.inr (.outer nq))).run sAG₀ =
      (fun res => (Sum.inr (Sum.inl res.1), res.2)) <$> simNetWord κ (cap κ) Cset nq sAG := rfl
  have hmid : ((authGMWWordSimOfHCom2OT n cap κ Cset).handle (.inr (.outer nq))).run sMid =
      (fun res => (Sum.inr (Sum.inl res.1), ((sTail, sMH), res.2))) <$>
        simNetWord κ (cap κ) Cset nq sAG := by
    refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (authGMWSimWord n cap κ Cset).runFrom
      (Equiv.prodAssoc _ _ _ <$> (authGMWWordSimOfHCom2 n cap κ Cset).runFrom p sMH) sAG₀)
      hS2).trans ?_
    simp only [Machine.runFrom_map, Machine.runFrom_query, hS3, hS4, Functor.map_map]
    exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)
  refine (congrArg (fun p => Equiv.prodAssoc _ _ _ <$>
    (authGMWWordSimOfHCom2OT n cap κ Cset).runFrom p sMid) hS1).trans ?_
  simp only [Machine.runFrom_map, Machine.runFrom_query, hmid]
  exact (congrArg _ (Functor.map_map _ _ _)).trans (Functor.map_map _ _ _)

/-- On an outer scheduling query `randSFEOfBitOTOuterQ nq`, the honest-branch simulator of
`randSFESimOfBitOT` leaves all three nested subroutine-simulator states unchanged and runs
`simNetWord` directly through `maliciousGMWCircuitFamilySim` and `randSFEHonestSim`. -/
theorem randSFEOfBitOT_honest_handle_outer {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (nq : AuthGMWNetQ n)
    (sSlot : (authGMWWordSlotSimOfBitOT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    ((compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ Cset).handle
        (randSFEOfBitOTOuterQ nq)).run (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit) =
      (fun (((r, sAG'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n)),
          (((sSlot, (sTail, sMH), sAG'), sD'), sH'))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
              (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
              (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit)
                (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
                  (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD)) PUnit.unit := by
  let D := xorRandCircuit n wIn wRand wOut C
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut D
  let G := maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  let M := maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  let mkA (x : AuthGMWSimWordState n) : (authGMWWordSimOfBitOT n cap κ Cset).State :=
    (sSlot, (sTail, sMH), x)
  let sD₀ : G.State := sD
  let sM : M.State := (mkA sAG, sD₀)
  let sH₀ : (randSFEHonestSim n wIn wRand κ Cset).State := PUnit.unit
  have hA : ((authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG) =
      (fun res => (Sum.inr (Sum.inl res.1), mkA res.2)) <$> simNetWord κ (cap κ) Cset nq sAG :=
    authGMWWordSimOfBitOT_handle_outer cap κ Cset nq sSlot sTail sMH sAG
  have hM : (M.handle (.inr (.inr (.inr (.outer nq))))).run sM =
      (fun ((r, sAG'), sD') => (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))), (mkA sAG', sD'))) <$>
        G.runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (simNetWord κ (cap κ) Cset nq sAG)) sD₀ := by
    change Equiv.prodAssoc _ _ _ <$> G.runFrom (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      (authGMWWordSimOfBitOT n cap κ Cset).handle (.inr (.outer nq))).run (mkA sAG))) sD₀ = _
    rw [StateT.run_map, hA]
    simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
    rfl
  change Equiv.prodAssoc _ _ _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$>
      M.handle (.inr (.inr (.inr (.outer nq))))).run sM)) sH₀ = _
  rw [StateT.run_map, hM]
  simp only [liftSubNet, Functor.map_map, OracleComp.interpret_map, Machine.runFrom_map]
  rfl

private theorem runFrom_honest_query_bind {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ)
    (Cset : Finset (Fin n)) (q : GMWCircuitFamilyIdealQ n)
    (k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α) :
    (randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) PUnit.unit =
      queryNet (randSFESimQuery (wIn κ) (wRand κ) (.inr (.inr q))) >>= fun r =>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            (k (subReply (randSFESimReply (.inr (.inr q)) r)))) PUnit.unit := by
  simp only [liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

private theorem runFrom_gmw_query_bind {n : ℕ} {α : Type} (wI wOut : ℕ → ℕ)
    (D : (κ : ℕ) → Circuit Boolean.signature (n * wI κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) (q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (s : DenseAuthState n) :
    (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) s =
      ((maliciousGMWCircuitFamilySim n wI wOut D κ Cset).handle (.inr (.inr q))).run s >>=
        fun p => (maliciousGMWCircuitFamilySim n wI wOut D κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2 := by
  simp only [liftSubNet, queryNet, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query, bind_map_left]
  rfl

/-- One-backdoor-query reduction for the honest-branch simulator of `randSFESimOfBitOT`: when
`Cset ≠ Finset.univ`, `simNetWord` opens with `queryNet (.inr bq) >>= k`, and any `.deliverOpen`
occurs at `Cset = ∅` (so no corrupted-input flush is emitted), the activation polls `.inr .query`,
issues at most one follow-up `SFEBackdoor` query (`.abort` when `bq = .abort` and `Cset.Nonempty`,
or `.deliver r` when `.deliverOpen w r` finishes opening `r`'s wires), and resumes `k (.inr br)`. -/
theorem randSFEOfBitOT_honest_handle_back {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {nq : AuthGMWNetQ n} {bq : AuthGMWBackQ n}
    (hnoFlush : ∀ w r, bq = .deliverOpen w r → Cset = ∅)
    {k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (IdealNetSpec n) (AuthGMWNetR × AuthGMWSimWordState n)}
    (sSlot : (authGMWWordSlotSimOfBitOT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sTail : (authGMWWordTailSimOfHCom2OT n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sMH : (authGMWWordSimOfHCom2 n
      (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C))
      κ Cset).State)
    (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n)
    (hsim : simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
      (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG = queryNet (.inr bq) >>= k) :
    let D := xorRandCircuit n wIn wRand wOut C
    let wI := wIn κ + wRand κ
    let M := gmwCodeCap n wI (D κ).code
    let step (s₁ : DenseAuthState n) :
        Option (SFEBackdoor n) × AuthGMWBackR n × DenseAuthState n :=
      match bq with
      | .abort =>
        if Cset.Nonempty then (some .abort, .ack, { s₁ with aborted := true }) else (none, .ack, s₁)
      | .deliverOpen w r =>
        let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
        let go := (s₂.opened.getD w (fun _ => false) r && !s₁.opened.getD w (fun _ => false) r) &&
          (gmwCodePartyOpenWires n wI (D κ).code r).all
            (fun u => s₂.opened.toArray.getD u (fun _ => false) r)
        (if go then some (.deliver r) else none, .ack, s₂)
      | _ => (none, s₁.stepBackdoor M bq)
    let resume (br : AuthGMWBackR n) (s₂ : DenseAuthState n) :=
      (fun (((r, sAG'), sD'), sH') =>
        ((Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))) :
            RoutedNetR (SFEOutput (List Bool)) (RandSFEOfBitOTNetR n)),
          (((sSlot, (sTail, sMH), sAG'), sD'), sH'))) <$>
        (randSFEHonestSim n wIn wRand κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit)
            ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
              (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
                (NetQ := Unit) (NetR := Unit) (k (.inr br))) s₂)) PUnit.unit
    ((compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut D))
        κ Cset).handle (randSFEOfBitOTOuterQ nq)).run
        (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit) =
      queryNet (.inr .query) >>= fun r₁ =>
        let sub := match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false
        let s₁ := (sD.normalizeCap M).syncHonest M wI (gmwCodeWireSpec n wI (D κ).code)
          (gmwCodePartyOpenWires n wI (D κ).code) Cset sub
        match step s₁ with
        | (none, br, s₂) => resume br s₂
        | (some bd, br, s₂) => queryNet (.inr bd) >>= fun _ => resume br s₂ := by
  intro D wI M step resume
  let G := maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset
  let sync (r₁ : GMWCircuitFamilyIdealR n) :=
    (sD.normalizeCap M).syncHonest M wI (gmwCodeWireSpec n wI (D κ).code)
      (gmwCodePartyOpenWires n wI (D κ).code) Cset
      (match r₁ with | .inr (.status st) => st.submitted | _ => fun _ => false)
  let gres (br : AuthGMWBackR n) (s₂ : DenseAuthState n) :=
    G.runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) (k (.inr br))) s₂
  have hfl (l : List (Fin n)) : l.foldlM (m := ProbOracleComp (netSpec
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))) (fun _ _ => pure ()) () =
      pure () := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa only [List.foldlM_cons, pure_bind] using ih
  have hG : G.runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) (queryNet (.inr bq) >>= k)) sD =
      queryNet (.inr .query) >>= fun r₁ =>
        match step (sync r₁) with
        | (none, br, s₂) => gres br s₂
        | (some bd, br, s₂) => queryNet (.inr bd) >>= fun _ => gres br s₂ := by
    refine (runFrom_gmw_query_bind _ wOut D κ Cset (.inr bq) k sD).trans ?_
    dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run,
      gmwFamilyPollSubmitted]
    rw [ite_eq_right hneU, bind_assoc, bind_assoc]
    refine congrArg _ (funext fun r₁ => ?_)
    rcases r₁ with _ | (_ | _) <;>
      · dsimp only [sync, M, wI, step]
        rw [pure_bind]
        cases bq with
        | abort => split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
        | deliverOpen w r =>
          have hE := hnoFlush w r rfl
          dsimp only [gmwFamilyDeliverOpenSync, gmwFamilyFlushCorrupt]
          simp only [hE, Finset.notMem_empty, ↓reduceIte, decide_false, Bool.false_or, hfl,
            pure_bind, Bool.and_eq_true, ite_and]
          split_ifs <;> simp only [bind_assoc, pure_bind] <;> rfl
        | _ => rfl
  refine (randSFEOfBitOT_honest_handle_outer wIn wRand wOut C κ Cset nq sSlot sTail sMH sAG
    sD).trans ?_
  rw [hsim]
  refine (congrArg (fun p => _ <$> (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit) p) PUnit.unit) hG).trans ?_
  rw [runFrom_honest_query_bind, map_bind]
  refine congrArg _ (funext fun r₁ => ?_)
  rcases r₁ with _ | (_ | _) <;>
    · dsimp only [randSFESimReply, subReply, sync]
      rcases step _ with ⟨_ | bd, br, s₂⟩
      · rfl
      · rw [runFrom_honest_query_bind, map_bind]
        rfl

/-! ### Pre-state sharpness of `randSFESimOfBitOTExtBound` -/

private abbrev HonestRun {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ) (Cset : Finset (Fin n))
    (p : ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α)
    (b : ℕ) : Prop :=
  ProbOracleComp.IsQueryBounded
    ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) p) PUnit.unit) b

private theorem peel_honest_query {n : ℕ} {α : Type} {wIn wRand : ℕ → ℕ} {κ b : ℕ}
    {Cset : Finset (Fin n)} {q : GMWCircuitFamilyIdealQ n}
    {k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α}
    (h : HonestRun wIn wRand κ Cset (queryNet q >>= k) b) :
    1 ≤ b ∧ ∀ r, HonestRun wIn wRand κ Cset
      (k (subReply (randSFESimReply (.inr (.inr q)) r))) (b - 1) := by
  rw [HonestRun, runFrom_honest_query_bind] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

private theorem peel_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type} {α : Type}
    (Cset : Finset (Fin n)) (P : OracleComp spec α → ℕ → Prop)
    (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, ∀ (k : OracleComp spec α) b, P (step j >>= fun _ => k) b → P k (b - 1))
    (k : Unit → OracleComp spec α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k)
      b) : P (k ()) (b - Cset.card) := by
  suffices haux : ∀ (l : List (Fin n)) {m : ℕ},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k) m →
      P (k ()) (m - l.countP fun x => decide (x ∈ Cset)) from
    countP_finRange_mem Cset ▸ haux (List.finRange n) h
  intro l
  induction l with
  | nil =>
    intro m hm
    simpa using hm
  | cons j l ih =>
    intro m hm
    simp only [List.foldlM_cons, List.countP_cons] at hm ⊢
    by_cases hj : j ∈ Cset
    · simp only [hj, ↓reduceIte, decide_true, bind_assoc] at hm ⊢
      simpa only [Nat.sub_sub, Nat.add_comm 1] using ih (hstep j hj _ m hm)
    · simp only [hj, ↓reduceIte, decide_false, pure_bind] at hm ⊢
      exact ih hm

private def witnessDense {n : ℕ} (M : ℕ) (opd : List (Fin n → Bool)) (ca : Bool) :
    DenseAuthState n where
  wires := List.replicate M (some false)
  inputVal := List.replicate M (fun _ => none)
  wireCmd := List.replicate M (fun _ => none)
  openVote := List.replicate M (fun _ _ => true)
  opened := opd
  aborted := false
  canAbort := ca

private theorem witnessDense_valid {n : ℕ} (M : ℕ) {opd : List (Fin n → Bool)}
    (hopd : opd.length = M) (ca : Bool) : (witnessDense M opd ca).Valid M :=
  ⟨by simp [witnessDense], by simp [witnessDense], by simp [witnessDense], by simp [witnessDense],
    hopd, fun row hr _ _ h => by
      rw [List.eq_of_mem_replicate hr] at h
      cases h⟩

private theorem syncHonest_false_eq {n : ℕ} (M wI : ℕ) (spec : List (ℕ × AuthGMWWireOp n))
    (ow : Fin n → List ℕ) (Cset : Finset (Fin n)) {s : DenseAuthState n} (hs : s.Valid M) :
    s.syncHonest M wI spec ow Cset (fun _ => false) = s := by
  rw [DenseAuthState.syncHonest_eq]
  rcases s with ⟨_, _, _, _, _, _, _⟩
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, DenseAuthState.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.ext_getElem
      (by simp [hs.inputVal_length, hs.wireCmd_length, hs.openVote_length]) fun i _ hi => by
        simp [List.getD_eq_getElem?_getD, hi]

private theorem setRow_update_getD_self {n : ℕ} {opd : List (Fin n → Bool)} {w : ℕ}
    (hw : w < opd.length) (r : Fin n) :
    (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)).getD
      w (fun _ => false) r = true := by
  simp only [DenseAuthState.setRow, List.getD_eq_getElem?_getD, List.getElem?_set_self hw,
    Option.getD_some]
  change (Vector.ofFn (Function.update (opd[w]?.getD fun _ => false) r true))[r.val] = true
  rw [Vector.getElem_ofFn, Fin.eta, Function.update_self]

private theorem peel_gmw_poll {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin n)} {q : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n)}
    {sD : DenseAuthState n} (hsD : sD.Valid (gmwCodeCap n (wIn κ + wRand κ) (D κ).code))
    (body : DenseAuthState n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
        (GMWCircuitFamilyRealR n × DenseAuthState n))
    (hhd : ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).handle
        (.inr (.inr q))).run sD =
      gmwFamilyPollSubmitted n >>= fun sub =>
        body ((sD.normalizeCap (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)).syncHonest
          (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) (wIn κ + wRand κ)
          (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
          (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub))
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) → ProbOracleComp (IdealNetSpec n) α)
    (h : HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) sD) b) :
    HonestRun wIn wRand κ Cset
      (body sD >>= fun p =>
        (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2) (b - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  have hsD' : sD.Valid M := hsD
  let cont : GMWCircuitFamilyRealR n × DenseAuthState n → _ := fun p =>
    (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2
  have h0 : HonestRun wIn wRand κ Cset
      ((gmwFamilyPollSubmitted n >>= fun sub => body ((sD.normalizeCap M).syncHonest M
        (wIn κ + wRand κ) (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
        (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub)) >>= cont) b := by
    rw [runFrom_gmw_query_bind] at h
    exact (congrArg (fun m => HonestRun wIn wRand κ Cset (m >>= cont) b) hhd).mp h
  dsimp only [gmwFamilyPollSubmitted] at h0
  rw [bind_assoc, bind_assoc] at h0
  have h1 := (peel_honest_query h0).2 (.inr .ack)
  dsimp only [randSFESimReply, subReply] at h1
  rwa [pure_bind, DenseAuthState.normalizeCap_eq_self_of_valid hsD',
    syncHonest_false_eq M _ _ _ Cset hsD'] at h1

private theorem peel_deliverOpen_witness {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
    {D : (κ : ℕ) → Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ)}
    {κ b w : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    {opd : List (Fin n → Bool)} {ca : Bool} {r : Fin n}
    (hopd : opd.length = gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
    (hw : w < gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
    (hfalse : opd.getD w (fun _ => false) r = false)
    (hdel : (decide (r ∈ Cset) ||
      (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code r).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r
          true)).toArray.getD u (fun _ => false) r) = true)
    (k : AuthGMWBackR n → ProbOracleComp (IdealNetSpec n) α)
    (h : HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (AuthGMWSim.qIdealBack (.deliverOpen w r) >>= k))
        (witnessDense (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) opd ca)) b) :
    1 ≤ b - 1 - Cset.card ∧ HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (k .ack))
        (witnessDense (gmwCodeCap n (wIn κ + wRand κ) (D κ).code)
          (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true))
          ca)) (b - 1 - Cset.card - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  let sD := witnessDense M opd ca
  have hsb : (sD.stepBackdoor M (.deliverOpen w r)).2 =
      witnessDense M (DenseAuthState.setRow opd w
        (Function.update (opd.getD w (fun _ => false)) r true)) ca := by
    simp [sD, M, witnessDense, DenseAuthState.stepBackdoor, hw, hfalse, List.getD_eq_getElem?_getD]
  have htrue := setRow_update_getD_self (hopd.symm ▸ hw) r
  simp only [AuthGMWSim.qIdealBack, bind_assoc] at h
  have h1 := peel_gmw_poll (witnessDense_valid M hopd ca) (fun s₁ =>
      let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
      gmwFamilyDeliverOpenSync (wIn κ + wRand κ) (D κ).code Cset s₁ s₂ w r >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU]) _ h
  dsimp only at h1
  rw [hsb] at h1
  dsimp only [gmwFamilyDeliverOpenSync, sD, witnessDense] at h1
  rw [htrue, hfalse] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, gmwFamilyFlushCorrupt, bind_assoc] at h1
  have h2 := peel_foldlM_corrupt Cset (HonestRun wIn wRand κ Cset) _
    (fun _ _ _ _ hm => by
      simp only [bind_assoc, pure_bind] at hm
      exact (peel_honest_query hm).2 (.inl none)) _ h1
  rw [hdel, ite_eq_left rfl] at h2
  simp only [bind_assoc, pure_bind] at h2
  obtain ⟨hle, h3⟩ := peel_honest_query h2
  exact ⟨hle, h3 (.inr .ack)⟩

private theorem honest_outer_of_isExtQueryBounded {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    {κ b : ℕ} {Cset : Finset (Fin n)} (hneU : Cset ≠ Finset.univ)
    (h : (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded b)
    (nq : AuthGMWNetQ n) (sAG : AuthGMWSimWordState n) (sD : DenseAuthState n) :
    HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          (simNetWord κ (gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
            (xorRandCircuit n wIn wRand wOut C) κ) Cset nq sAG)) sD) b := by
  let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C)
  obtain ⟨sSlot, _⟩ := (authGMWWordSlotSimOfBitOT n cap κ Cset).init.eval.support_nonempty
  obtain ⟨sTail, _⟩ := (authGMWWordTailSimOfHCom2OT n cap κ Cset).init.eval.support_nonempty
  obtain ⟨sMH, _⟩ := (authGMWWordSimOfHCom2 n cap κ Cset).init.eval.support_nonempty
  have hS : randSFESimOfBitOT n wIn wRand wOut C κ Cset =
      compSim (randSFEHonestSim n wIn wRand)
        (hybridSim (maliciousGMWCircuitFamilySimOfBitOT n (fun κ => wIn κ + wRand κ) wOut
          (xorRandCircuit n wIn wRand wOut C))) κ Cset := ite_eq_right hneU
  rw [hS] at h
  have h0 := h (randSFEOfBitOTOuterQ nq) (((sSlot, (sTail, sMH), sAG), sD), PUnit.unit)
  rw [randSFEOfBitOT_honest_handle_outer] at h0
  exact (OracleComp.isCostBounded_map_iff _ _ _).mp h0

/-- The budget `randSFESimOfBitOTExtBound ∅ = 2` is sharp at `n = 1` over arbitrary simulator
pre-states: `finalizeOpen` on the zero-barrier wire polls `fsfeRandCircuitFamily` and delivers
party `0`'s output, making `2` external queries. -/
theorem not_isExtQueryBounded_randSFESimOfBitOT_empty_one (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)) (κ : ℕ) :
    ¬ (randSFESimOfBitOT 1 wIn wRand wOut C κ ∅).IsExtQueryBounded 1 := fun h => by
  let D := xorRandCircuit 1 wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap 1 wI (D κ).code
  let w := gmwZeroBarrier 1 wI
  have hw : w < M := by
    simp only [w, M, gmwCodeCap, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  have hne : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
  let sAG : AuthGMWSimWordState 1 := { AuthGMWSimWordState.init 1 κ M ∅ with
    st := { party := fun _ => { openSt := { openStarted := [(w, 0)] } } } }
  let opd : List (Fin 1 → Bool) := (List.replicate M (fun _ => true)).set w (fun _ => false)
  have h1 := honest_outer_of_isExtQueryBounded hne h (.finalizeOpen w 0) sAG
    (witnessDense M opd false)
  have hsim : simNetWord κ (gmwCircuitFamilyCap 1 (fun κ => wIn κ + wRand κ) wOut D κ) ∅
      (.finalizeOpen w 0) sAG = AuthGMWSim.qIdealBack (.deliverOpen w 0) >>= fun _ =>
        pure (.ack, { sAG with
          st := sAG.st.updOpen 0 ({ openStarted := [(w, 0)], opened := [(w, false)] }) }) := by
    rw [gmwCircuitFamilyCap_eq_code]
    dsimp only [simNetWord, simFinalizeOpenWord]
    simp only [sAG, show decide (w < gmwCodeCap 1 (wIn κ + wRand κ) (D κ).code) = true from
      decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true, Bool.true_or,
      List.lookup_nil, Option.isNone_none, Bool.and_self, ↓reduceIte, collectPeerOpenWord,
      foldOptXorPeersWord, List.finRange_succ, List.finRange_zero, List.map_nil, List.foldl_cons,
      List.foldl_nil, ne_eq, not_true_eq_false, Finset.notMem_empty, forCorrupt, List.foldlM_cons,
      List.foldlM_nil, pure_bind, map_eq_pure_bind, bind_assoc]
  rw [hsim] at h1
  have hdel : (decide ((0 : Fin 1) ∈ (∅ : Finset (Fin 1))) ||
      (gmwCodePartyOpenWires 1 wI (D κ).code 0).all fun u =>
        (DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) 0
          true)).toArray.getD u (fun _ => false) 0) = true := by
    simp only [Finset.notMem_empty, decide_false, Bool.false_or, List.all_eq_true]
    intro u hu
    have huM : u < M := by
      simp only [gmwCodePartyOpenWires, gmwOpenWires, List.mem_cons, List.mem_map,
        List.mem_range] at hu
      rcases hu with rfl | ⟨j, hj, rfl⟩
      · exact hw
      · simp only [M, gmwCodeCap, Nat.div_one] at hj ⊢
        omega
    by_cases huw : u = w
    · subst huw
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      exact setRow_update_getD_self (by simp [opd, huM]) 0
    · simp [DenseAuthState.setRow, opd, Array.getD_eq_getD_getElem?, huM, Ne.symm huw]
  have hle := (peel_deliverOpen_witness hne (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) hdel _ h1).1
  simp at hle

private theorem exists_sendOpen_witness_sim {n : ℕ} (κ M w : ℕ) (hw : w < M)
    {Cset : Finset (Fin n)} {r : Fin n} (hr : r ∈ Cset) (hneU : Cset ≠ Finset.univ) :
    ∃ h₀ sAG f, simNetWord κ M Cset (.sendOpen h₀ w r) sAG =
      forCorrupt Cset (fun _ => .openTo w r) >>= fun _ =>
        AuthGMWSim.qIdealBack (.deliverOpen w r) >>= fun _ =>
          AuthGMWSim.qIdealParty r (.queryOpen w) >>= f := by
  have hH : (Finset.univ \ Cset).Nonempty := Finset.sdiff_nonempty.mpr fun hs =>
    hneU (Finset.eq_univ_of_forall fun i => hs (Finset.mem_univ i))
  let h₀ := (Finset.univ \ Cset).min' hH
  have hh₀ : h₀ ∉ Cset := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
  have hne : h₀ ≠ r := fun he => hh₀ (he ▸ hr)
  let mId := mpGMWMulId κ w (.pad (pairRoleOf r h₀))
  let hm0 : HComMulWordState := { HComMulWordState.init (mId + 1) ∅ with
    flags := { shares := [(mId, (false, false))], deliv0 := [mId], deliv1 := [mId] } }
  have hpad : authGMWExtractMulShare (pairReplyWord (fun _ => hm0) h₀ r (.queryMul mId)) =
      some false := by
    dsimp only [pairReplyWord, findPair?]
    rw [dite_eq_left hne, congrArg Prod.fst (HComMulWordState.stepInput_toHComMulState _ _ hm0)]
    dsimp only [HComMulState.stepInput]
    rw [HComMulWordState.toHComMulState_cap]
    simp [HComMulWordState.toHComMulState, HComMulWordState.mulSlot, HComMulWordState.cap,
      HComMulWordState.init, HComAndWordState.init, HCom2WordState.init, HComWordState.init,
      mkBool2, hm0, authGMWExtractMulShare]
  let sAG : AuthGMWSimWordState n := { AuthGMWSimWordState.init n κ M Cset with
    st := { party := fun _ => { openSt := { openStarted := [(w, r)] } }
            pub := { openReady := (List.finRange n).map fun j => (j, w, r) } }
    hm := fun _ => hm0 }
  have hallO : AuthGMWWordState.allOpenStarted sAG.st.pub w r = true := by
    simp [AuthGMWWordState.allOpenStarted, sAG]
  have hpiv : isPivot Cset h₀ = true := by simp [isPivot, pivot?, hH, h₀]
  refine ⟨h₀, sAG, ?_⟩
  dsimp only [simNetWord, simSendOpenWord]
  rw [ite_eq_left hne, ite_eq_right hh₀, hallO]
  simp only [sAG, decide_eq_true hw, Bool.not_false, List.contains_cons, beq_self_eq_true,
    Bool.true_or, List.contains_nil, Bool.and_self, ↓reduceIte, hpad, hpiv, hr, map_eq_pure_bind,
    bind_assoc, mId]
  exact ⟨_, rfl⟩

/-- The partial-corruption budget `randSFESimOfBitOTExtBound Cset = 2 * Cset.card + 4` is sharp over
arbitrary simulator pre-states for every `n`, every nonempty proper `Cset`, and every `κ` with
`0 < wOut κ`: `sendOpen` from the honest pivot to a corrupted party `r ∈ Cset` on the first masked
output wire issues `Cset.card` `openTo` polls, `1 + Cset.card + 1` queries in `deliverOpen`, and
`2` queries in `queryOpen`. -/
theorem not_isExtQueryBounded_randSFESimOfBitOT_pred {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    {κ : ℕ} (hwOut : 0 < wOut κ) {Cset : Finset (Fin n)}
    (hne0 : Cset.Nonempty) (hneU : Cset ≠ Finset.univ) :
    ¬ (randSFESimOfBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded (2 * Cset.card + 3) := by
  intro h
  obtain ⟨r, hr⟩ := hne0
  let D := xorRandCircuit n wIn wRand wOut C
  let wI := wIn κ + wRand κ
  let M := gmwCodeCap n wI (D κ).code
  let w := gmwCodeOutBase n wI (D κ).code
  have hw : w < M := by
    have hpos : 0 < n * wOut κ := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwOut
    simp only [M, w, gmwCodeCap, Circuit.code, List.length_ofFn]
    omega
  have hwz : w ≠ gmwZeroBarrier n wI := by
    simp only [w, gmwCodeOutBase, gmwGateBase, gmwZeroBarrier]
    omega
  obtain ⟨h₀, sAG, f, hf⟩ := exists_sendOpen_witness_sim κ M w hw hr hneU
  let opd : List (Fin n → Bool) := List.replicate M (fun _ => false)
  have h1 := honest_outer_of_isExtQueryBounded hneU h (.sendOpen h₀ w r) sAG
    (witnessDense M opd true)
  rw [gmwCircuitFamilyCap_eq_code, hf] at h1
  have hsD := witnessDense_valid M (opd := opd) (by simp [opd]) true
  have h2 := peel_foldlM_corrupt Cset (fun p b => HonestRun wIn wRand κ Cset
      ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) (witnessDense M opd true)) b) _
    (fun j hj _ _ hm => by
      simp only [AuthGMWSim.qIdealParty, bind_assoc, pure_bind] at hm
      have hm' := peel_gmw_poll hsD (fun s₁ =>
          let (rep, s₂) := s₁.stepInput M j (.openTo w r)
          pure (.inr (.inr (.inl rep)), s₂))
        (by
          dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
          rw [ite_eq_right hneU, ite_eq_left hj]) _ hm
      have hsi : (witnessDense M opd true).stepInput M j (.openTo w r) =
          (none, witnessDense M opd true) := by
        simp [DenseAuthState.stepInput, witnessDense, hw, List.getD_eq_getElem?_getD]
      simpa only [hsi, pure_bind, subReply] using hm') _ h1
  have h3 := (peel_deliverOpen_witness hneU (by simp [opd, M, wI]) hw
    (by simp [opd, List.getD_eq_getElem?_getD, hw]) (by simp [hr]) _ h2).2
  set opd' := DenseAuthState.setRow opd w (Function.update (opd.getD w (fun _ => false)) r true)
  simp only [AuthGMWSim.qIdealParty, bind_assoc] at h3
  have h4 := peel_gmw_poll
    (witnessDense_valid M (opd := opd') (by simp [opd', DenseAuthState.setRow, opd]) true)
    (fun s₁ => gmwFamilyCorruptOpenReply wI (D κ).code s₁ r w >>=
      fun rep => pure (.inr (.inr (.inl rep)), s₁))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU, ite_eq_left hr]) _ h3
  have hop' : opd'.getD w (fun _ => false) r = true := setRow_update_getD_self (by simp [opd, hw]) r
  dsimp only [gmwFamilyCorruptOpenReply, witnessDense] at h4
  rw [show decide (w < gmwCodeCap n wI (D κ).code) = true from decide_eq_true hw,
    hop', Bool.and_self, ite_eq_left rfl, ite_eq_right hwz, ite_eq_left (le_refl w)] at h4
  simp only [bind_assoc] at h4
  have hle := (peel_honest_query h4).1
  omega

end Cslib.Crypto.Protocols.UC
