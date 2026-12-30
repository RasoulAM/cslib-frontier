/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveConcrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingSampling
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridge
import CslibFrontier.Crypto.Protocols.UC.AdaptiveCompositionConcrete
import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.PullBridgeConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Query and Sampling Budgets for the Sampled Erasing DH-OTP Channel in `UC.TypedPush`

Original library results (no cited theorem) establishing per-activation external-query budgets,
total-call (fair-coin sampling plus external-query) budgets, and all-fuel reachable-run
sampling-call budgets for the fair-coin sampled Beaver–Haber erasing adaptive DH-OTP channel
`bhOTPChannelSampled`, the ideal functionality `fsmtGroupAdaptive`, and the simulator
`bhOTPSimSampled` (`UCAdaptiveOTPChannel.ErasingSampling`) when embedded in
`UC.TypedPush.adaptiveTypedPushSystem` (`UC.TypedPush.Adaptive.PullBridge`).

## Model and scope

* **Two cost notions:** `Machine.IsExtQueryBounded` and `ProbOracleComp.IsQueryBounded` charge `1`
  per external oracle query and `0` per private coin draw (governing `ucPullBridgeFuel`).
  `Machine.IsBounded` and `OracleComp.IsQueryBounded` charge `1` per external query and `1` per
  private coin draw, where `PrimeOrderGroupFamily.sampleExp κ (d κ)` flips at most
  `L := κ + |encNat (F.order (d κ))|` fair coins.
* **Tight simulator external-query budget:** A single parameterized cost analysis (`cc : Bool`
  toggling coin cost) shows `bhOTPSimSampled` uses at most `5` external queries per activation from
  every state (refuted at `4` by `not_isExtQueryBounded_four_bhOTPSimSampled` on the explicit state
  `{ bh := { corrupted := {0}, recvKey := some (F.encode (d κ) 0) } }`), and at most `4` on
  `.corrupt i` queries. Thus `adaptiveHybridSim mode C₀ (bhOTPSimSampled F d C₀)` also stays within
  `5` external queries per activation (rather than `6`). With coins counted (`cc = true`),
  `bhOTPSimSampled` satisfies `IsBounded (3 * L + 4)`.
* **Reachable-run sampling budgets:** `isQueryBounded_run_adaptiveTypedPushSystem_*` instantiate the
  generic reachable-run bound `TypedPush.isQueryBounded_run_adaptiveTypedPushSystem`
  (`UC.TypedPush.Adaptive.PullBridgeConcrete`) with the per-activation budgets above (plus
  `compAdaptiveSim_isBounded`, `composeAdaptive_isBounded`, and `adaptiveHybridSim_isBounded_at`)
  for all `fuel : ℕ` (including partial fuel below `ucPullBridgeFuel`). No PPT or Word-RAM runtime
  claim is made here; security lifts live in `UCAdaptiveOTPChannel.TypedPush` and
  `UCAdaptiveOTPChannel.TypedPush.Composition`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhCorruptProbeEnv`: 1-query adaptive probe environment issuing
  `.corrupt i` and returning whether the reply is `.corrupt (some _)`.

## Main results

* `Cslib.Crypto.Protocols.UC.isBounded_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.isBounded_fsmtGroupAdaptive`: per-activation total-call budgets `L` and
  `0`.
* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_bhOTPSimSampled`,
  `Cslib.Crypto.Protocols.UC.not_isExtQueryBounded_four_bhOTPSimSampled`,
  `Cslib.Crypto.Protocols.UC.isBounded_bhOTPSimSampled`,
  `Cslib.Crypto.Protocols.UC.isExtQueryBounded_adaptiveHybridSim_bhOTPSimSampled`: tight `5`
  external-query budgets (with sharpness refutation at `4`) and `3 * L + 4` total-call budget.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_bhHonestEnv`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_bhCorruptProbeEnv`: exact `10`-call and `1`-call budgets
  for `bhHonestEnv` and `bhCorruptProbeEnv`.
* `Cslib.Crypto.Protocols.UC.isQueryBounded_run_adaptiveTypedPushSystem_bhOTPChannelSampled`,
  `Cslib.Crypto.Protocols.UC.isQueryBounded_run_adaptiveTypedPushSystem_compose_bhOTPSampled`:
  all-fuel reachable-run sampling-call budgets for standalone and composed runs.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Crypto.Protocols.UC.TypedPush Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Protocol and functionality total-call budgets -/

private abbrev bhExpLen (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) : ℕ :=
  κ + (encNat (F.order desc)).length

private theorem isQueryBounded_bhSenderStepSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (x : SmtInput) (s : BHState) :
    (bhSenderStepSampled F κ desc x s).IsQueryBounded (bhExpLen F κ desc) := by
  cases x with
  | recv => exact .pure _ _
  | send _ =>
    dsimp only [bhSenderStepSampled]
    split_ifs
    · exact (F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc).bind_pure
    · exact .pure _ _

private theorem isQueryBounded_bhRecvStepSampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (s : BHState) :
    (bhRecvStepSampled F κ desc s).IsQueryBounded (bhExpLen F κ desc) := by
  dsimp only [bhRecvStepSampled, bhRecvDeriveSampled]
  split_ifs <;> try exact .pure _ _
  cases s.deliveredA with
  | none => exact .pure _ _
  | some _ =>
    dsimp only
    split_ifs
    · exact (F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc).bind_pure.bind_pure
    · exact .pure _ _

private theorem isQueryBounded_bhDeliverASampled (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (w : List Bool) (s : BHState) :
    (bhDeliverASampled F κ desc w s).IsQueryBounded (bhExpLen F κ desc) := by
  dsimp only [bhDeliverASampled, bhRecvDeriveSampled]
  split_ifs <;>
    first
    | exact (F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc).bind_pure.bind_pure
    | exact .pure _ _

/-- Per-activation total-call (fair-coin sampling) budget `κ + |encNat (F.order (d κ))|` for
`bhOTPChannelSampled F d`. -/
theorem isBounded_bhOTPChannelSampled (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) :
    ((bhOTPChannelSampled F d).machine κ).IsBounded (κ + (encNat (F.order (d κ))).length) := by
  refine ⟨.pure _ _, fun q _ => ?_⟩
  rcases q with ⟨_, x⟩ | nq <;> dsimp only [bhOTPChannelSampled, StateT.run, StateT.mk] <;>
    refine Machine.isQueryBounded_sample ?_
  · split_ifs
    · exact isQueryBounded_bhSenderStepSampled F κ (d κ) x _
    · exact isQueryBounded_bhRecvStepSampled F κ (d κ) _
  · cases nq with
    | deliverA w => exact isQueryBounded_bhDeliverASampled F κ (d κ) w _
    | leakA | leakB | deliverB _ | leakC | deliverC _ => exact .pure _ _

/-- `fsmtGroupAdaptive F d` is purely deterministic (`0` sampling calls and `0` external queries on
initialization and every activation). -/
theorem isBounded_fsmtGroupAdaptive (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (κ : ℕ) :
    ((fsmtGroupAdaptive F d).machine κ).IsBounded 0 :=
  ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩

/-! ### 2. Unified simulator cost analysis and sharpness -/

private abbrev bhSimCost (cc : Bool) : ℕ ⊕ AdaptiveNetQ 2 SmtInput SmtBackdoor → ℕ :=
  Sum.elim (fun _ => if cc then 1 else 0) (fun _ => 1)

private theorem bhSimCost_sample {α : Type} (cc : Bool) {sp : ProbComp α} {m : ℕ}
    (h : sp.IsQueryBounded m) :
    OracleComp.IsCostBounded (bhSimCost cc)
      (ProbOracleComp.sample (spec := FsmtNetSpec) sp) (if cc then m else 0) := by
  cases cc with
  | false => exact ProbOracleComp.isCostBounded_sample (fun _ => 1) sp
  | true => exact (Machine.isQueryBounded_sample h).of_le fun q => by cases q <;> simp

private theorem bhSimCost_query_bind {α : Type} (cc : Bool)
    (q : AdaptiveNetQ 2 SmtInput SmtBackdoor)
    {k : FsmtNetSpec q → ProbOracleComp FsmtNetSpec α} {m : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded (bhSimCost cc) (k r) m) :
    OracleComp.IsCostBounded (bhSimCost cc) (queryNet q >>= k) (m + 1) := by
  rw [Nat.add_comm]
  exact (OracleComp.IsCostBounded.query (cost := bhSimCost cc) (Sum.inr q)).bind hk

private abbrev bhSyncBound (L : ℕ) (cor : Finset (Fin 2)) (dANone : Bool) : ℕ :=
  (if (0 : Fin 2) ∈ cor then 0 else L) +
    ((if (1 : Fin 2) ∈ cor ∨ dANone = true then 0 else L) +
      (if (0 : Fin 2) ∈ cor then 0 else if (1 : Fin 2) ∈ cor then 2 else L)) + 1

private abbrev bhBodyBound (L : ℕ) (cor : Finset (Fin 2)) (dANone : Bool)
    (q : AdaptiveNetQ 2 SmtInput BHNetQ) : ℕ :=
  match q with
  | .party _ _ => if (0 : Fin 2) ∈ cor ∨ (1 : Fin 2) ∈ cor then L else 0
  | .corrupt _ => if (1 : Fin 2) ∈ cor then 1 else 3
  | .net (.deliverA _) => if (1 : Fin 2) ∉ cor ∧ dANone = true then L else 0
  | .net (.deliverB _) => 1
  | .net (.deliverC _) => if (0 : Fin 2) ∈ cor ∧ (1 : Fin 2) ∉ cor then 4 else 1
  | .net _ => 0

private theorem bhFinishSenderWord_cor_dA (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) :
    (bhFinishSenderWord F desc s).corrupted = s.corrupted ∧
      (bhFinishSenderWord F desc s).deliveredA = s.deliveredA := by
  dsimp only [bhFinishSenderWord]
  split_ifs <;> try exact ⟨rfl, rfl⟩
  cases s.senderExp <;> cases s.pendingMsg <;> cases s.deliveredB <;> try exact ⟨rfl, rfl⟩
  dsimp only
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem bhSimSyncDeliverSampled_bind_cost {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (κ : ℕ) (desc : F.Desc) (cc : Bool) (sm : SmtStatus) (st : BHSimState) (bh : BHState)
    {k : BHSimState → ProbOracleComp FsmtNetSpec α} {m : ℕ}
    (hc : bh.corrupted = st.bh.corrupted) (hd : bh.deliveredA = st.bh.deliveredA)
    (hk : ∀ st₁, st₁.bh.corrupted = st.bh.corrupted → st₁.bh.deliveredA = st.bh.deliveredA →
      OracleComp.IsCostBounded (bhSimCost cc) (k st₁) m) :
    OracleComp.IsCostBounded (bhSimCost cc) (bhSimSyncDeliverSampled F κ desc sm st bh >>= k)
      ((if (0 : Fin 2) ∈ st.bh.corrupted then 0
        else if (1 : Fin 2) ∈ st.bh.corrupted then 2
        else if cc then bhExpLen F κ desc else 0) + m) := by
  dsimp only [bhSimSyncDeliverSampled]
  by_cases hg : ((0 : Fin 2) ∉ bh.corrupted && sm.live && !bh.senderSent) = true
  · have h0 : (0 : Fin 2) ∉ st.bh.corrupted := by
      simpa [hc] using ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hg).1).1
    rw [ite_eq_left hg, ite_eq_right h0]
    by_cases h1 : (1 : Fin 2) ∈ st.bh.corrupted
    · rw [ite_eq_right (by simp [hc, h1]), ite_eq_left h1]
      simp only [bind_assoc, pure_bind]
      refine (bhSimCost_query_bind cc _ (m := m + 1) fun _ =>
        bhSimCost_query_bind cc _ (m := m) fun rM => ?_).mono (by omega)
      obtain ⟨hfc, hfd⟩ := bhFinishSenderWord_cor_dA F desc
        { bh with pendingMsg := bhSanitizeOpt F desc (fsmtPartyOutOf rM) }
      exact hk _ (hfc.trans hc) (hfd.trans hd)
    · rw [ite_eq_left (by rwa [hc]), ite_eq_right h1]
      simp only [bind_assoc, pure_bind]
      exact (bhSimCost_sample cc (F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc)).bind
        fun _ => hk _ hc hd
  · rw [ite_eq_right hg, pure_bind]
    exact (hk _ hc hd).mono (Nat.le_add_left _ _)

private theorem bhSimSyncSampled_bind_cost {α : Type} (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (cc : Bool) (st : BHSimState)
    {k : BHSimState → ProbOracleComp FsmtNetSpec α} {m : ℕ}
    (hk : ∀ st₁, st₁.bh.corrupted = st.bh.corrupted → st₁.bh.deliveredA = st.bh.deliveredA →
      OracleComp.IsCostBounded (bhSimCost cc) (k st₁) m) :
    OracleComp.IsCostBounded (bhSimCost cc) (bhSimSyncSampled F κ desc st >>= k)
      (bhSyncBound (if cc then bhExpLen F κ desc else 0) st.bh.corrupted
        st.bh.deliveredA.isNone + m) := by
  set L := if cc then bhExpLen F κ desc else 0
  set c0 := if (0 : Fin 2) ∈ st.bh.corrupted then 0 else L
  set c1 := if (1 : Fin 2) ∈ st.bh.corrupted ∨ st.bh.deliveredA.isNone = true then 0 else L
  set c2 := if (0 : Fin 2) ∈ st.bh.corrupted then 0
    else if (1 : Fin 2) ∈ st.bh.corrupted then 2 else L
  have hexp := bhSimCost_sample cc (F.toPrimeOrderGroupFamily.sampleExp_isQueryBounded κ desc)
  have hD (sm : SmtStatus) (bh : BHState) (hc : bh.corrupted = st.bh.corrupted)
      (hd : bh.deliveredA = st.bh.deliveredA) :
      OracleComp.IsCostBounded (bhSimCost cc)
        (bhSimSyncDeliverSampled F κ desc sm st bh >>= k) (c2 + m) :=
    bhSimSyncDeliverSampled_bind_cost F κ desc cc sm st bh hc hd hk
  have hR (sm : SmtStatus) (bh : BHState) (hc : bh.corrupted = st.bh.corrupted)
      (hd : bh.deliveredA = st.bh.deliveredA) :
      OracleComp.IsCostBounded (bhSimCost cc)
        (bhSimSyncRecvSampled F κ desc sm bh >>= fun bh₂ =>
          bhSimSyncDeliverSampled F κ desc sm st bh₂ >>= k) (c1 + (c2 + m)) := by
    dsimp only [bhSimSyncRecvSampled, bhRecvStepSampled, bhRecvDeriveSampled]
    split_ifs with hg
    · cases hdA : bh.deliveredA with
      | none =>
        simp only [map_pure, ProbOracleComp.sample_pure, pure_bind]
        exact OracleComp.IsCostBounded.mono (hD sm _ hc (hdA.symm.trans hd)) (Nat.le_add_left _ _)
      | some _ =>
        dsimp only
        split_ifs
        · have h1 : (1 : Fin 2) ∉ st.bh.corrupted := by
            simpa [hc] using ((Bool.and_eq_true _ _).mp hg).1
          have hnn : st.bh.deliveredA.isNone = false := by simp [← hd, hdA]
          simp only [map_bind, map_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
            bind_assoc, pure_bind, c1, h1, hnn, Bool.false_eq_true, or_self, ↓reduceIte]
          exact hexp.bind fun _ => hD sm _ hc (hdA.symm.trans hd)
        · simp only [map_pure, ProbOracleComp.sample_pure, pure_bind]
          exact OracleComp.IsCostBounded.mono (hD sm _ hc (hdA.symm.trans hd)) (Nat.le_add_left _ _)
    all_goals
      simp only [map_pure, ProbOracleComp.sample_pure, pure_bind]
      exact OracleComp.IsCostBounded.mono (hD sm _ hc hd) (Nat.le_add_left _ _)
  simp only [bhSimSyncSampled, bind_assoc]
  refine (bhSimCost_query_bind cc _ (m := c0 + (c1 + (c2 + m))) fun _ => ?_).mono (by
    dsimp only [bhSyncBound]
    omega)
  dsimp only [bhSimSyncSenderSampled]
  split_ifs with hs
  · have h0 : (0 : Fin 2) ∉ st.bh.corrupted := by
      simpa using ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).1
    simp only [bind_assoc, pure_bind, c0, h0, ↓reduceIte]
    exact hexp.bind fun _ => hR _ _ rfl rfl
  · rw [pure_bind]
    exact (hR _ _ rfl rfl).mono (Nat.le_add_left _ _)

private theorem bhSimDeliverCSampled_cost (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (cc : Bool) (w : List Bool) (st : BHSimState) :
    OracleComp.IsCostBounded (bhSimCost cc) (bhSimDeliverCSampled F desc w st)
      (if (0 : Fin 2) ∈ st.bh.corrupted ∧ (1 : Fin 2) ∉ st.bh.corrupted then 4 else 1) := by
  dsimp only [bhSimDeliverCSampled]
  by_cases hsd : st.simDelivered = true
  · rw [ite_eq_left hsd]
    exact .pure _ _
  by_cases hlr : st.lazyRecvKey = true
  · rw [ite_eq_right hsd, ite_eq_left hlr]
    split_ifs <;>
      first | exact (bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0).mono (by omega)
            | exact .pure _ _
  rw [ite_eq_right hsd, ite_eq_right hlr]
  by_cases hdel : (st.bh.delivered.isNone && decide ((1 : Fin 2) ∉ st.bh.corrupted)) = true
  · rw [ite_eq_left hdel]
    cases (bhDeliverCWord F desc w st.bh).delivered with
    | none => exact .pure _ _
    | some _ =>
      dsimp only
      by_cases h0 : (0 : Fin 2) ∈ st.bh.corrupted
      · have hn1 : (1 : Fin 2) ∉ st.bh.corrupted := by
          simpa using ((Bool.and_eq_true _ _).mp hdel).2
        rw [ite_eq_left h0, ite_eq_left ⟨h0, hn1⟩]
        exact bhSimCost_query_bind cc _ (m := 3) fun _ =>
          bhSimCost_query_bind cc _ (m := 2) fun _ =>
            bhSimCost_query_bind cc _ (m := 1) fun _ =>
              bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0
      · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]
        exact bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0
  · rw [ite_eq_right hdel]
    exact .pure _ _

private theorem bhSimBodySampled_cost (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (cc : Bool) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    OracleComp.IsCostBounded (bhSimCost cc) (bhSimBodySampled F κ desc q st)
      (bhBodyBound (if cc then bhExpLen F κ desc else 0) st.bh.corrupted
        st.bh.deliveredA.isNone q) := by
  rcases q with ⟨i, x⟩ | i | nq
  · dsimp only [bhSimBodySampled, bhBodyBound]
    by_cases hi : i ∈ st.bh.corrupted
    · have hcor : (0 : Fin 2) ∈ st.bh.corrupted ∨ (1 : Fin 2) ∈ st.bh.corrupted := by
        fin_cases i <;> tauto
      rw [ite_eq_left hi, ite_eq_left hcor]
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0]
        exact (bhSimCost_sample cc (isQueryBounded_bhSenderStepSampled F κ desc x st.bh)).bind_pure
      · rw [ite_eq_right hi0]
        exact (bhSimCost_sample cc (isQueryBounded_bhRecvStepSampled F κ desc st.bh)).bind_pure
    · rw [ite_eq_right hi]
      exact .pure _ _
  · dsimp only [bhSimBodySampled, bhBodyBound]
    by_cases hi : i ∈ st.bh.corrupted
    · rw [ite_eq_left hi]
      exact .pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ st.bh.corrupted
      · have hi0 : i = 0 := by fin_cases i <;> first | rfl | exact absurd h1 hi
        subst hi0
        simp only [hi, h1, ↓reduceIte]
        exact bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0
      · simp only [hi, h1, ↓reduceIte]
        refine bhSimCost_query_bind cc _ (m := 2) fun _ => ?_
        split_ifs <;> try exact .pure _ _
        exact bhSimCost_query_bind cc _ (m := 1) fun _ =>
          bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0
  · cases nq with
    | leakA | leakB | leakC => exact .pure _ _
    | deliverA w =>
      dsimp only [bhSimBodySampled, bhBodyBound]
      by_cases hg : (1 : Fin 2) ∉ st.bh.corrupted ∧ st.bh.deliveredA.isNone = true
      · rw [ite_eq_left hg]
        exact (bhSimCost_sample cc (isQueryBounded_bhDeliverASampled F κ desc w st.bh)).bind_pure
      · simp only [hg, ↓reduceIte, bhDeliverASampled]
        split_ifs with h1 _ h2
        · have hn1 : (1 : Fin 2) ∉ st.bh.corrupted := by
            simpa using ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2).1).2
          exact absurd ⟨hn1, ((Bool.and_eq_true _ _).mp h1).1⟩ hg
        all_goals simpa only [ProbOracleComp.sample_pure, pure_bind] using .pure _ 0
    | deliverB _ =>
      dsimp only [bhSimBodySampled, bhBodyBound]
      split_ifs
      · exact bhSimCost_query_bind cc _ (m := 0) fun _ => .pure _ 0
      · exact .pure _ 1
    | deliverC w => exact bhSimDeliverCSampled_cost F desc cc w st

private theorem bhOTPSimSampled_handle_ext (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) (q : AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHSimState) :
    ProbOracleComp.IsQueryBounded ((((bhOTPSimSampled F d C₀).machine κ).handle q).run st)
      (match q with | .corrupt _ => 4 | _ => 5) := by
  let s₀ := bhSanitizeState F (d κ) st.bh
  have hcost : OracleComp.IsCostBounded (bhSimCost false)
      (bhSimSyncSampled F κ (d κ) { st with bh := s₀ } >>= bhSimBodySampled F κ (d κ) q)
      (bhSyncBound 0 s₀.corrupted s₀.deliveredA.isNone +
        bhBodyBound 0 s₀.corrupted s₀.deliveredA.isNone q) := by
    refine bhSimSyncSampled_bind_cost F κ (d κ) false { st with bh := s₀ } fun st₁ hc hd => ?_
    have hb := bhSimBodySampled_cost F κ (d κ) false q st₁
    simpa only [hc, hd, Bool.false_eq_true, ↓reduceIte] using hb
  refine hcost.mono ?_
  by_cases h0 : (0 : Fin 2) ∈ s₀.corrupted <;> by_cases h1 : (1 : Fin 2) ∈ s₀.corrupted <;>
    rcases q with ⟨_, _⟩ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp [bhSyncBound, bhBodyBound, h0, h1]

/-- Tight all-states per-activation external-query budget `5` for `bhOTPSimSampled F d C₀` (private
fair-coin draws are free; see `not_isExtQueryBounded_four_bhOTPSimSampled` for sharpness). -/
theorem isExtQueryBounded_bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) :
    ((bhOTPSimSampled F d C₀).machine κ).IsExtQueryBounded 5 := fun q st =>
  (bhOTPSimSampled_handle_ext F d C₀ κ q st).mono (by cases q <;> dsimp only <;> decide)

/-- Sharpness of `isExtQueryBounded_bhOTPSimSampled`: on the explicit state with
`corrupted = {0}` and `recvKey = some (F.encode (d κ) 0)`, handling
`.net (.deliverC (F.encode (d κ) 0))` issues `5` external queries (`.net .status`,
`.party 0 (.send _)`, `.net .arm`, `.party 0 .recv`, `.net .deliver`), so budget `4` fails. -/
theorem not_isExtQueryBounded_four_bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) :
    ¬ ((bhOTPSimSampled F d C₀).machine κ).IsExtQueryBounded 4 := by
  intro h
  have hinv {α : Type} {q : AdaptiveNetQ 2 SmtInput SmtBackdoor}
      {k : FsmtNetSpec q → ProbOracleComp FsmtNetSpec α} {n : ℕ}
      (hq : ProbOracleComp.IsQueryBounded (queryNet q >>= k) n) :
      1 ≤ n ∧ ∀ r, ProbOracleComp.IsQueryBounded (k r) (n - 1) := by
    obtain ⟨h1, h2⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    exact ⟨h1, fun r => by
      simpa only [PFunctor.FreeM.bind_eq_bind, pure_bind, Sum.elim_inr] using h2 r⟩
  let w0 := F.encode (d κ) 0
  let st : BHSimState := { bh := { corrupted := {0}, recvKey := some w0 } }
  let sm0 : SmtStatus := { submitted := false, live := false, receiverActive := false }
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have h00 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have h4 : ProbOracleComp.IsQueryBounded
      (bhSimSyncSampled F κ (d κ) { st with bh := bhSanitizeState F (d κ) st.bh } >>=
        bhSimBodySampled F κ (d κ) (.net (.deliverC w0))) 4 := h (.net (.deliverC w0)) st
  simp only [bhSimSyncSampled, bind_assoc] at h4
  have h3 := (hinv h4).2 (AdaptiveNetR.net sm0)
  have hsan : bhSanitizeState F (d κ) st.bh = st.bh := by
    simp [st, w0, bhSanitizeState, bhSanitizeOpt, F.isElem_encode]
  rw [hsan] at h3
  simp only [sm0, st, w0, bhSimSyncSenderSampled, bhSimSyncRecvSampled, bhSimSyncDeliverSampled,
    bhSimBodySampled, bhSimDeliverCSampled, bhDeliverCWord, bhWordSubOpt, F.isElem_encode,
    h00, h10, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Option.isNone_none,
    Bool.false_and, Bool.and_false, Bool.and_true, Bool.or_true, Bool.false_eq_true,
    ↓reduceIte, pure_bind] at h3
  have h2 := (hinv h3).2 (AdaptiveNetR.party none)
  have h1 := (hinv h2).2 (AdaptiveNetR.net sm0)
  have h0 := (hinv h1).2 (AdaptiveNetR.party none)
  have hbad := (hinv h0).1
  omega

/-- All-states initialization and per-activation total-call budget
`3 * (κ + |encNat (F.order (d κ))|) + 4` for `bhOTPSimSampled F d C₀` (counting both fair-coin
samples and external queries, using `F.order (d κ) ≥ 2` so `|encNat (F.order (d κ))| ≥ 1`). -/
theorem isBounded_bhOTPSimSampled (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) :
    ((bhOTPSimSampled F d C₀).machine κ).IsBounded
      (3 * (κ + (encNat (F.order (d κ))).length) + 4) := by
  have hL : 1 ≤ κ + (encNat (F.order (d κ))).length := by
    have hpos : 0 < (encNat (F.order (d κ))).length := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pos]
      exact (F.prime_order (d κ)).pos
    omega
  refine ⟨.pure _ _, fun q st => ?_⟩
  let s₀ := bhSanitizeState F (d κ) st.bh
  let L := bhExpLen F κ (d κ)
  have hcost : OracleComp.IsCostBounded (bhSimCost true)
      (bhSimSyncSampled F κ (d κ) { st with bh := s₀ } >>= bhSimBodySampled F κ (d κ) q)
      (bhSyncBound L s₀.corrupted s₀.deliveredA.isNone +
        bhBodyBound L s₀.corrupted s₀.deliveredA.isNone q) := by
    refine bhSimSyncSampled_bind_cost F κ (d κ) true { st with bh := s₀ } fun st₁ hc hd => ?_
    have hb := bhSimBodySampled_cost F κ (d κ) true q st₁
    simpa only [hc, hd, ↓reduceIte] using hb
  refine (hcost.of_le fun c => by cases c <;> simp [bhSimCost]).mono ?_
  by_cases h0 : (0 : Fin 2) ∈ s₀.corrupted <;> by_cases h1 : (1 : Fin 2) ∈ s₀.corrupted <;>
    cases s₀.deliveredA.isNone <;>
    rcases q with ⟨_, _⟩ | _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [bhSyncBound, bhBodyBound, L, bhExpLen, h0, h1, not_true_eq_false,
      not_false_eq_true, Bool.false_eq_true, or_true, or_false, and_true, and_false,
      ↓reduceIte] <;> omega

private theorem isExtQueryBounded_liftSimSubNet {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂ α : Type}
    (expectedC : Finset (Fin n))
    {program : ProbOracleComp (netSpec (AdaptiveNetQ n SubIn NQ₂)
      (AdaptiveNetR SubOut NR₂ View₂)) α} {m : ℕ}
    (h : ProbOracleComp.IsQueryBounded program m) :
    ProbOracleComp.IsQueryBounded
      (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
        expectedC program) m := by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) h
  rcases q with k | (⟨_, _⟩ | _ | _)
  · exact OracleComp.IsCostBounded.query (Sum.inl k)
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _)
  · dsimp only [OracleComp.sumHandler]
    split_ifs
    · exact (OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _)
    · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff ..).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- Tight all-states per-activation external-query budget `5` for
`adaptiveHybridSim mode C₀ (bhOTPSimSampled F d C₀)` in every `CorruptionMode`: because
`bhOTPSimSampled` makes at most `4` external queries on `.corrupt i`, the extra outer `.corrupt i`
query of `adaptiveHybridSim` stays within `5` rather than `6`. -/
theorem isExtQueryBounded_adaptiveHybridSim_bhOTPSimSampled
    {In Out NetQ NetR Viewρ : Type} (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C₀ : ℕ → Finset (Fin 2)) (κ : ℕ) :
    ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ (bhOTPSimSampled F d C₀)).machine κ).IsExtQueryBounded 5 := by
  rintro q ⟨sS, expectedC⟩
  rcases q with ⟨_, _⟩ | i | (_ | q)
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (by omega)
  · change ProbOracleComp.IsQueryBounded
      (((adaptiveHybridSimMachine mode (C₀ κ) ((bhOTPSimSampled F d C₀).machine κ)).handle
        (.corrupt i)).run (sS, expectedC)) 5
    rw [adaptiveHybridSimMachine_handle_corrupt]
    split_ifs
    · exact .pure _ _
    · have h4 : ProbOracleComp.IsQueryBounded
          ((((bhOTPSimSampled F d C₀).machine κ).handle (.corrupt i)).run sS) 4 :=
        bhOTPSimSampled_handle_ext F d C₀ κ (.corrupt i) sS
      exact (isExtQueryBounded_liftSimSubNet _ h4).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind_pure
  · exact ((OracleComp.isCostBounded_map_iff ..).mpr
      (ProbOracleComp.IsQueryBounded.query _)).mono (by omega)
  · exact (isExtQueryBounded_liftSimSubNet _
      (isExtQueryBounded_bhOTPSimSampled F d C₀ κ (routedToAdaptiveNetQ q) sS)).bind_pure

/-! ### 3. Canonical environment budgets and `bhCorruptProbeEnv` -/

/-- Exact `10`-call total budget (`4` party queries, `6` network queries, `0` private samples) for
the canonical honest-run environment `bhHonestEnv`. -/
theorem isQueryBounded_bhHonestEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (m : (κ : ℕ) → F.Carrier (d κ)) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (bhHonestEnv F d m κ z) 10 := by
  have hq (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) {k : ℕ}
      {cont : BHDummySpec q → ProbOracleComp BHDummySpec Bool}
      (hc : ∀ r, OracleComp.IsQueryBounded (cont r) k) :
      OracleComp.IsQueryBounded (ProbOracleComp.query q >>= cont) (k + 1) := by
    rw [Nat.add_comm]
    exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) (Sum.inr q)).bind hc
  exact hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ =>
    hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ => hq _ fun _ => .pure _ 0

/-- One-query adaptive probe environment issuing `.corrupt i` on the adversary port and returning
`true` iff the reply is `.corrupt (some _)`. -/
@[expose] def bhCorruptProbeEnv (i : Fin 2) :
    AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  fun _ _ => do
    let r ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.corrupt i))
    return match r with | .corrupt (some _) => true | _ => false

/-- Exact `1`-call total budget for `bhCorruptProbeEnv i`. -/
theorem isQueryBounded_bhCorruptProbeEnv (i : Fin 2) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (bhCorruptProbeEnv i κ z) 1 :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec BHDummySpec) (cost := fun _ => 1)
    (Sum.inr (Sum.inr (.corrupt i)))).bind_pure

/-! ### 4. All-fuel reachable-run sampling-call budgets -/

/-- Reachable-run sampling-call budgets for `bhOTPChannelSampled` and `fsmtGroupAdaptive` (with
`compAdaptiveSim (bhOTPSimSampled F d A.initial) A`) in `adaptiveTypedPushSystem`, in every
`CorruptionMode` and for all `fuel₁, fuel₂ : ℕ` (including partial fuel below
`ucPullBridgeFuel`). -/
theorem isQueryBounded_run_adaptiveTypedPushSystem_bhOTPChannelSampled
    (mode : CorruptionMode) (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {AdvQ AdvR : Type}
    (A : AdaptiveAdversary 2 SmtInput (List Bool) BHNetQ BHNetR BHView AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool) AdvQ AdvR)
    {κ qA qZ : ℕ} {z : List Bool}
    (hA : (A.machine κ).IsBounded qA) (hZ : OracleComp.IsQueryBounded (Z κ z) qZ)
    (fuel₁ fuel₂ : ℕ) :
    let qP := κ + (encNat (F.order (d κ))).length
    let qS := adaptiveCompSimBound (3 * qP + 4) qA
    (TypedPush.run (adaptiveTypedPushSystem mode (bhOTPChannelSampled F d) A Z κ)
        z fuel₁).IsQueryBounded (qA + qP + fuel₁ * max qZ (max qA qP)) ∧
      (TypedPush.run (adaptiveTypedPushSystem mode (fsmtGroupAdaptive F d)
          (compAdaptiveSim (bhOTPSimSampled F d A.initial) A) Z κ)
        z fuel₂).IsQueryBounded (qS + fuel₂ * max qZ qS) := by
  refine ⟨isQueryBounded_run_adaptiveTypedPushSystem mode
    (isBounded_bhOTPChannelSampled F d κ) hA hZ fuel₁, ?_⟩
  have hS := compAdaptiveSim_isBounded (isBounded_bhOTPSimSampled F d A.initial κ) hA
  simpa only [Nat.add_zero, Nat.max_zero] using
    isQueryBounded_run_adaptiveTypedPushSystem mode (isBounded_fsmtGroupAdaptive F d κ) hS hZ fuel₂

/-- Reachable-run sampling-call budgets for the single-session composed `adaptiveTypedPushSystem`
runs of `composeAdaptive ρ (bhOTPChannelSampled F d)` and
`composeAdaptive ρ (fsmtGroupAdaptive F d)` in every `CorruptionMode` and for all
`fuel₁, fuel₂ : ℕ`. -/
theorem isQueryBounded_run_adaptiveTypedPushSystem_compose_bhOTPSampled
    {In Out NetQ NetR Viewρ AdvQ AdvR : Type} (mode : CorruptionMode)
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (ρ : AdaptiveHybridProtocol 2 In Out NetQ NetR SmtInput (List Bool) Viewρ)
    (A : AdaptiveAdversary 2 In Out (NetQ ⊕ RoutedNetQ 2 SmtInput BHNetQ)
      (NetR ⊕ RoutedNetR (List Bool) BHNetR) (AdaptiveHybridView Viewρ BHView) AdvQ AdvR)
    (Z : AdaptiveEnvironment 2 In Out AdvQ AdvR)
    {κ qρ qA qZ : ℕ} {z : List Bool}
    (hρ : (ρ.machine κ).IsBounded qρ) (hA : (A.machine κ).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) (fuel₁ fuel₂ : ℕ) :
    let L := κ + (encNat (F.order (d κ))).length
    let qR := adaptiveCompSimBound L qρ
    let qS := adaptiveCompSimBound (3 * L + 5) qA
    (TypedPush.run (adaptiveTypedPushSystem mode (composeAdaptive ρ (bhOTPChannelSampled F d))
        A Z κ) z fuel₁).IsQueryBounded (qA + qR + fuel₁ * max qZ (max qA qR)) ∧
      (TypedPush.run (adaptiveTypedPushSystem mode (composeAdaptive ρ (fsmtGroupAdaptive F d))
          (compAdaptiveSim (adaptiveHybridSim mode A.initial (bhOTPSimSampled F d A.initial)) A)
          Z κ) z fuel₂).IsQueryBounded (qS + qρ + fuel₂ * max qZ (max qS qρ)) := by
  have hI : ((composeAdaptive ρ (fsmtGroupAdaptive F d)).machine κ).IsBounded qρ := by
    simpa [adaptiveCompSimBound] using
      composeAdaptive_isBounded hρ (isBounded_fsmtGroupAdaptive F d κ)
  have hHS := adaptiveHybridSim_isBounded_at (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) mode A.initial (isBounded_bhOTPSimSampled F d A.initial κ)
  exact ⟨isQueryBounded_run_adaptiveTypedPushSystem mode
      (composeAdaptive_isBounded hρ (isBounded_bhOTPChannelSampled F d κ)) hA hZ fuel₁,
    isQueryBounded_run_adaptiveTypedPushSystem mode hI
      (compAdaptiveSim_isBounded hHS hA) hZ fuel₂⟩

end Cslib.Crypto.Protocols.UC
