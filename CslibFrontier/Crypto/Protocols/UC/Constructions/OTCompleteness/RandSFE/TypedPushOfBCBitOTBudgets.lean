/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.TypedPushOfBitOT.Budgets
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# External-Query Budgets for `RandSFE/OfBCBitOT`

Proves the total-call bound `1` for `fsfeRandCircuitFamily` and a `κ`-, width-, and
circuit-independent per-activation external-query budget (`Machine.IsExtQueryBounded`, where private
coin draws cost `0`) for the verbatim word-state simulator `randSFESimOfBCBitOT`.

## Model and scope

Original library infrastructure supporting `#1212` and `#5285` for the fixed-`n`, single-session,
static-corruption, pull-based simulator `randSFESimOfBCBitOT` (all `n : ℕ`, including `0`, arbitrary
widths and circuit families, no hardness assumptions), retaining the synchronous-barrier stand-ins
and local ideal subroutines of `OfBCBitOT.lean`.

* **Subroutine-query collapse:** `authGMWWordTailSimOfBCBitOT` (`hetMultiHybridSim`) keeps every
  `.sub` activation inside `.sub`. Above it, `authGMWSimWordOfBC` answers slot `0` (`fMultiBCWord`)
  purely and forwards every slot `j.succ` to `AuthGMWSimWordState.simSubWord`, which makes `0`
  external queries (only local shadow-state updates and private coins). None of the lower-layer
  commitment, multiplication, or bit-OT simulators (`multiHComSimWord`, `hComMulSimWord`,
  `comAndSimWord`, `hCom2BitOTSimWord`, `hComSim0Word`) are unfolded.
* **Reuse of `RandSFE.TypedPushOfBitOT.Budgets`:** general outer `AuthGMWNetQ` activations of
  `authGMWSimWord` composed through `maliciousGMWCircuitFamilySim` and `randSFEHonestSim` are
  bounded directly by `randSFESimOfBitOTExtBound Cset` via `isExtQueryBounded_randSFESimOfBitOT`
  and `randSFEOfBitOT_honest_handle_outer`. The broadcast relay's auxiliary `syncChallenge`,
  `syncRespond`, and corrupted-party `startOpen` pushes emit `0` external queries, so for `n ≠ 1`
  the budget stays `randSFESimOfBitOTExtBound Cset`. At `n = 1` with `Cset = ∅`,
  `AuthGMWBCRelay.relay1OpenReady` performs two direct status backdoor queries (`queryWire`,
  `queryOpen`) plus one `startOpen 0 w 0`, giving budget `3`. Only upper bounds are proved here;
  sharpness of `randSFESimOfBCBitOTExtBudget` and total sampling-call `Machine.IsBounded` bounds for
  `randSFESimOfBCBitOT` are not claimed.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `randSFESimOfBCBitOTExtBudget`: per-activation external-query budget of `randSFESimOfBCBitOT`
  (`0` at `Cset = Finset.univ`, `3` at `n = 1, Cset = ∅`, `2` at `n ≥ 2, Cset = ∅`, and
  `2 * Cset.card + 4` for nonempty proper `Cset`).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `fsfeRandCircuitFamily_isBounded`: total-call bound `1` for the ideal functionality.
* `randSFESimOfBCBitOT_isExtQueryBounded`: per-activation external-query budget
  `randSFESimOfBCBitOTExtBudget Cset` for `randSFESimOfBCBitOT`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability AuthGMWSimWordState AuthGMWBCRelay

/-! ### Ideal functionality total-call bound -/

/-- Every activation of `fsfeRandCircuitFamily` makes at most `1` call (sampling the random tape
when the last party submits). -/
theorem fsfeRandCircuitFamily_isBounded (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    ((fsfeRandCircuitFamily n wIn wRand wOut C).toProtocol κ Cset).IsBounded 1 := by
  refine ⟨.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, val | _⟩ | bq
  · dsimp only [IdealFunctionality.toProtocol, fsfeRandCircuitFamily, RandSFEFamilyState.input,
      RandSFEFamilyState.inputWith, StateT.run]
    split_ifs
    · exact Machine.isQueryBounded_sample
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (BitString.uniformBits_isQueryBounded _))
    · exact .pure _ 1
  · exact .pure _ 1
  · exact .pure _ 1

/-! ### Simulator external-query budget via subroutine-query collapse -/

/-- Per-activation external-query budget of `randSFESimOfBCBitOT` for static corruption set `Cset`:
`3` when `n = 1` and `Cset = ∅` (from `AuthGMWBCRelay.relay1OpenReady`), and
`randSFESimOfBitOTExtBound Cset` otherwise (`0` under full corruption including `n = 0`, `2` when
`n ≥ 2` and `Cset = ∅`, and `2 * Cset.card + 4` under partial corruption). Independent of `κ`,
widths, and the circuit; sharpness is not claimed. -/
@[expose] def randSFESimOfBCBitOTExtBudget {n : ℕ} (Cset : Finset (Fin n)) : ℕ :=
  if n = 1 ∧ Cset = ∅ then 3 else randSFESimOfBitOTExtBound Cset

private def bcOuterCost {n : ℕ} {SubQ : Fin (pairCount n + 2) → Type} (B : ℕ) :
    RoutedNetQ n (AuthGMWInput n) (HetMultiNetQ (pairCount n + 2) (AuthGMWBCNetQ n) SubQ) → ℕ
  | .inr (.outer _) => B
  | _ => 0

private def idealQCost {n : ℕ} : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n) → ℕ
  | .inr (.queryWire _ _) | .inr (.queryOpen _ _) => 1
  | _ => n + 2

private def agCost {n : ℕ} (Cset : Finset (Fin n)) : AuthGMWRealQ n → ℕ
  | .inl _ | .inr (.sub _ _) => 0
  | .inr (.outer (.syncChallenge _ _)) | .inr (.outer (.syncRespond _ _)) => 0
  | .inr (.outer (.startOpen j _ _)) => if j ∈ Cset then 0 else 1
  | .inr (.outer _) => randSFESimOfBitOTExtBound Cset

private abbrev randSFECap {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) : ℕ → ℕ :=
  gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut (xorRandCircuit n wIn wRand wOut C)

private abbrev gmwSim {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :=
  maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut
    (xorRandCircuit n wIn wRand wOut C) κ Cset

private abbrev runGH {n : ℕ} (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) {α : Type}
    (p : ProbOracleComp (AuthGMWSim.IdealNetSpec n) α)
    (sD : (gmwSim wIn wRand wOut C κ Cset).State)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State := PUnit.unit) :=
  (randSFEHonestSim n wIn wRand κ Cset).runFrom
    (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      ((gmwSim wIn wRand wOut C κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) sD)) sH

private theorem one_le_extBound {n : ℕ} {Cset : Finset (Fin n)} (hC : Cset ≠ Finset.univ) :
    1 ≤ randSFESimOfBitOTExtBound Cset := by
  simp only [randSFESimOfBitOTExtBound, hC, ↓reduceIte]
  split_ifs <;> omega

private theorem isCB_map_q {Q R α : Type} (c : Q → ℕ) (q : Q) (f : R → α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      (f <$> ProbOracleComp.query (spec := netSpec Q R) q) (c q) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.isCostBounded_query c q)

private theorem isCB_map_q_pure {Q R α β : Type} (c : Q → ℕ) (q : Q) (f : R → α) (g : α → β)
    {b : ℕ} (hb : c q ≤ b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      ((f <$> ProbOracleComp.query (spec := netSpec Q R) q) >>= fun a => pure (g a)) b :=
  (isCB_map_q c q f).bind_pure.mono hb

private theorem isCB_lift_q {Q R α σ : Type} (c : Q → ℕ) (q : Q) (f : R → α) (s : σ)
    {b : ℕ} (hb : c q ≤ b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      ((StateT.lift (f <$> ProbOracleComp.query (spec := netSpec Q R) q)).run s) b :=
  (OracleComp.isCostBounded_run_lift_map s).mpr ((ProbOracleComp.isCostBounded_query c q).mono hb)

private theorem isQB_runH {n : ℕ} {wIn wRand : ℕ → ℕ} {κ b : ℕ} {Cset : Finset (Fin n)} {α : Type}
    {p : ProbOracleComp (netSpec (RandSFERealQ n) (RandSFERealR n)) α}
    (hp : ProbOracleComp.IsQueryBounded p b)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State) :
    ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom p sH) b :=
  ProbOracleComp.IsCostBounded.run_interpret
    (fun q s => isCB_lift_q (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q)
      (randSFESimReply q) s le_rfl) hp sH

section RunGH

variable {n : ℕ} {wIn wRand wOut : ℕ → ℕ}
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
  {κ : ℕ} {Cset : Finset (Fin n)}

private theorem isQB_runGH_map {α β : Type} (f : α → β)
    {p : ProbOracleComp (AuthGMWSim.IdealNetSpec n) α}
    {sD : (gmwSim wIn wRand wOut C κ Cset).State}
    {sH : (randSFEHonestSim n wIn wRand κ Cset).State} {b : ℕ}
    (hp : ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset p sD sH) b) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset (f <$> p) sD sH) b := by
  simp only [runGH, liftSubNet, OracleComp.interpret_map, Machine.runFrom_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hp

private theorem isQB_runGH_bind {α β : Type}
    {p : ProbOracleComp (AuthGMWSim.IdealNetSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSim.IdealNetSpec n) β}
    {sD : (gmwSim wIn wRand wOut C κ Cset).State}
    {sH : (randSFEHonestSim n wIn wRand κ Cset).State} {b₁ b₂ : ℕ}
    (hp : ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset p sD sH) b₁)
    (hk : ∀ a sD' sH',
      ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset (k a) sD' sH') b₂) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset (p >>= k) sD sH) (b₁ + b₂) := by
  simp only [runGH, liftSubNet, OracleComp.interpret_bind, Machine.runFrom_bind]
  exact hp.bind fun ⟨⟨a, sD'⟩, sH'⟩ => hk a sD' sH'

private theorem isQB_runGH_runFrom {ι : Type} {S₁ : ι → Type} {α : Type}
    (X : Machine (AuthGMWSim.IdealNetSpec n) S₁) {c : ι → ℕ}
    (hX : ∀ q sX sD sH, ProbOracleComp.IsQueryBounded
      (runGH wIn wRand wOut C κ Cset ((X.handle q).run sX) sD sH) (c q))
    {p : ProbOracleComp S₁ α} {b : ℕ} (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) p b)
    (sX : X.State) (sD : (gmwSim wIn wRand wOut C κ Cset).State)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset (X.runFrom p sX) sD sH) b := by
  induction hp generalizing sX sD sH with
  | pure _ _ => exact .pure _ _
  | liftBind q cont m _ ih =>
    rcases q with k | q
    · rw [Machine.runFrom_bind, runFrom_query_sample, bind_map_left]
      simp only [runGH, liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, Machine.runFrom_bind]
      exact .liftBind (Sum.inl k) _ m fun a => ih a sX sD sH
    · rw [Machine.runFrom_bind, show X.runFrom (OracleComp.query (Sum.inr q)) sX =
        (X.handle q).run sX from Machine.runFrom_query X q sX]
      exact (isQB_runGH_bind (hX q sX sD sH) fun ⟨r, sX'⟩ sD' sH' => ih r sX' sD' sH').mono
        (Nat.add_comm _ _).le

private theorem isQB_runGH_of_zero {α : Type}
    {p : ProbOracleComp (AuthGMWSim.IdealNetSpec n) α}
    (hp : ProbOracleComp.IsQueryBounded p 0)
    (sD : (gmwSim wIn wRand wOut C κ Cset).State)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset p sD sH) 0 := by
  induction p with
  | pure _ => exact .pure _ 0
  | liftBind q cont ih =>
    obtain ⟨hq, hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    rcases q with k | _
    · change ProbOracleComp.IsQueryBounded
        (runGH wIn wRand wOut C κ Cset (OracleComp.query (Sum.inl k) >>= cont) sD sH) 0
      simp only [runGH, liftSubNet, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.sumHandler, Machine.runFrom_bind]
      exact .liftBind (Sum.inl k) _ 0 fun a => ih a (hc a)
    · exact absurd hq (Nat.not_succ_le_zero 0)

private theorem isQB_runGH_idealQ (iq : RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
    (sD : (gmwSim wIn wRand wOut C κ Cset).State)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset (queryNet iq) sD sH)
      (idealQCost iq) := by
  have hG : ProbOracleComp.IsQueryBounded
      (((gmwSim wIn wRand wOut C κ Cset).handle (.inr (.inr iq))).run sD) (idealQCost iq) := by
    have hall : ProbOracleComp.IsQueryBounded
        (((gmwSim wIn wRand wOut C κ Cset).handle (.inr (.inr iq))).run sD) (n + 2) :=
      (isQueryBounded_maliciousGMWCircuitFamilySimHandle n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C) κ Cset (.inr (.inr iq)) sD).of_le
        (fun c => by cases c <;> simp)
    have hpoll : ProbOracleComp.IsQueryBounded (gmwFamilyPollSubmitted n) 1 :=
      (ProbOracleComp.IsQueryBounded.query _).bind_zero_right fun r => by
        rcases r with _ | (_ | _) <;> exact .pure _ 0
    rcases iq with _ | bq
    · exact hall
    · cases bq with
      | queryWire _ _ | queryOpen _ _ =>
        dsimp only [gmwSim, maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle,
          StateT.run, idealQCost]
        split
        · exact .pure _ 1
        · exact hpoll.bind_zero_right fun _ => .pure _ 0
      | _ => exact hall
  have hq : liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
      (NetQ := Unit) (NetR := Unit)
      (queryNet (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR n)) iq) =
      subReply <$> ProbOracleComp.query (Sum.inr (Sum.inr iq)) :=
    OracleComp.interpret_query _ _
  have hrun : ProbOracleComp.IsQueryBounded ((gmwSim wIn wRand wOut C κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) (queryNet iq)) sD) (idealQCost iq) := by
    rw [hq, Machine.runFrom_map, Machine.runFrom_query]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hG
  exact isQB_runH (isExtQueryBounded_liftSubNet hrun) sH

private theorem agCost_outer_le (hC : Cset ≠ Finset.univ) (nq : AuthGMWNetQ n) :
    agCost Cset (.inr (.outer nq)) ≤ randSFESimOfBitOTExtBound Cset := by
  have h1 := one_le_extBound hC
  cases nq <;> dsimp only [agCost] <;> try exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · split_ifs <;> omega

private theorem isQB_runGH_ag (hC : Cset ≠ Finset.univ) (q : AuthGMWRealQ n)
    (sAG : AuthGMWSimWordState n) (sD : (gmwSim wIn wRand wOut C κ Cset).State)
    (sH : (randSFEHonestSim n wIn wRand κ Cset).State) :
    ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset
      (((authGMWSimWord n (randSFECap wIn wRand wOut C) κ Cset).handle q).run sAG) sD sH)
      (agCost Cset q) := by
  let cap := randSFECap wIn wRand wOut C
  have houter (nq : AuthGMWNetQ n) : ProbOracleComp.IsQueryBounded
      (runGH wIn wRand wOut C κ Cset (simNetWord κ (cap κ) Cset nq sAG) sD sH)
      (randSFESimOfBitOTExtBound Cset) := by
    obtain ⟨sSlot, _⟩ := (authGMWWordSlotSimOfBitOT n cap κ Cset).init.eval.support_nonempty
    obtain ⟨sTail, _⟩ := (authGMWWordTailSimOfHCom2OT n cap κ Cset).init.eval.support_nonempty
    obtain ⟨sMH, _⟩ := (authGMWWordSimOfHCom2 n cap κ Cset).init.eval.support_nonempty
    have h := isExtQueryBounded_randSFESimOfBitOT n wIn wRand wOut C κ Cset
    rw [show randSFESimOfBitOT n wIn wRand wOut C κ Cset = _ from ite_eq_right hC] at h
    let sD₀ : DenseAuthState n := sD
    have hq := h (randSFEOfBitOTOuterQ nq) (((sSlot, (sTail, sMH), sAG), sD₀), PUnit.unit)
    rw [randSFEOfBitOT_honest_handle_outer] at hq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mp hq
  rcases q with _ | nq | ⟨j, sq⟩
  · exact .pure _ 0
  · refine isQB_runGH_map _ ?_
    cases nq with
    | syncChallenge _ _ | syncRespond _ _ =>
      refine isQB_runGH_of_zero ?_ sD sH
      dsimp only [simNetWord, simSyncChallengeWord, simSyncRespondWord]
      repeat' first
        | exact .pure _ 0
        | refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
        | split
    | startOpen j w r =>
      refine isQB_runGH_map _ ?_
      dsimp only [simStartOpenWord, agCost]
      by_cases hj : j ∈ Cset
      · simp only [hj, ↓reduceIte]
        split <;> exact .pure _ 0
      · simp only [hj, ↓reduceIte]
        split
        · dsimp only [AuthGMWSim.qIdealBack]
          refine isQB_runGH_bind (b₁ := 1) (b₂ := 0) ?_ fun _ _ _ => by split <;> exact .pure _ 0
          exact isQB_runGH_bind (b₁ := 1) (b₂ := 0)
            (isQB_runGH_idealQ (.inr (.queryOpen w r)) sD sH)
            fun rep _ _ => by cases rep <;> exact .pure _ 0
        · exact .pure _ 1
    | _ => exact houter _
  · refine isQB_runGH_of_zero ?_ sD sH
    exact Fin.cases (fun _ => .pure _ 0)
      (fun _ _ => ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0) j sq

private theorem isExtQB_of_bcRelay {Q R : Type} {B : ℕ} {c : Q → ℕ}
    (hC : Cset ≠ Finset.univ) (h1 : 1 ≤ B)
    (X : Machine (AuthGMWSim.IdealNetSpec n) (netSpec Q R))
    (rel : Machine (netSpec Q R) (netSpec (AuthGMWBCRealQ n) (AuthGMWBCRealR n)))
    (hsim : authGMWSimWordOfBC n (randSFECap wIn wRand wOut C) κ Cset = rel.comp X)
    (hX : ∀ q sX sD sH, ProbOracleComp.IsQueryBounded
      (runGH wIn wRand wOut C κ Cset ((X.handle q).run sX) sD sH) (c q))
    (hrel : ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c)
      ((rel.handle q).run s) (bcOuterCost B q)) :
    (randSFESimOfBCBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded B := by
  have hagbc : ∀ q (s : (authGMWSimWordOfBC n (randSFECap wIn wRand wOut C) κ Cset).State) sD sH,
      ProbOracleComp.IsQueryBounded (runGH wIn wRand wOut C κ Cset
        (((authGMWSimWordOfBC n (randSFECap wIn wRand wOut C) κ Cset).handle q).run s) sD sH)
        (bcOuterCost B q) := by
    rw [hsim]
    exact fun q ⟨sR, sX⟩ sD sH => isQB_runGH_map _ (isQB_runGH_runFrom X hX (hrel q sR) sX sD sH)
  dsimp only [randSFESimOfBCBitOT, fullCorruptionSim]
  rw [ite_eq_right hC]
  rintro q ⟨⟨⟨sTail, sBC⟩, sD⟩, sH⟩
  match q with
  | .inl _ | .inr (.inl ()) =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (isQB_runH (isCB_lift_q (fun _ => 1) _ _ _ h1) sH)
  | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl ()))) => exact .pure _ B
  | .inr (.inr (.inr (.inr aq))) =>
    let T := authGMWWordTailSimOfBCBitOT n (randSFECap wIn wRand wOut C) κ Cset
    have htail : ∀ q (st : T.State),
        OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (bcOuterCost B))
          ((T.handle q).run st) (bcOuterCost B q) := by
      dsimp only [T, authGMWWordTailSimOfBCBitOT]
      rw [hetMultiHybridSim_eq_pkg]
      rintro (p | nq | ⟨j, _⟩) st
      · exact isCB_lift_q (bcOuterCost B) (.inl p) _ st le_rfl
      · exact isCB_lift_q (bcOuterCost B) (.inr (.outer nq)) _ st le_rfl
      · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (cost := fun _ => 0)
          (fun _ => rfl) _).interpret fun
          | .inl k => .query (Sum.inl k)
          | .inr q' => isCB_map_q (Q := AuthGMWBCRealQ n) (bcOuterCost B) (Sum.inr (.sub j q')) _
    let A := authGMWWordSimOfBCBitOT n (randSFECap wIn wRand wOut C) κ Cset
    let M := (hybridSimMachine A).comp (gmwSim wIn wRand wOut C κ Cset)
    let sA : A.State := (sTail, sBC)
    let sM : M.State := (sA, sD)
    have hM : (M.handle (.inr (.inr aq))).run sM =
        (fun ((r, sA'), sD') => (Sum.inr (Sum.inr r), (sA', sD'))) <$>
          (gmwSim wIn wRand wOut C κ Cset).runFrom (liftSubNet ((A.handle aq).run sA)) sD := by
      change Equiv.prodAssoc _ _ _ <$> (gmwSim wIn wRand wOut C κ Cset).runFrom
        (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$> A.handle aq).run sA)) sD = _
      simp only [StateT.run_map, liftSubNet, OracleComp.interpret_map, Machine.runFrom_map,
        Functor.map_map]
      rfl
    refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    change ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (((fun r => Sum.inr (Sum.inr r)) <$> M.handle (.inr (.inr aq))).run sM)) sH) B
    simp only [StateT.run_map, hM, liftSubNet, OracleComp.interpret_map, Machine.runFrom_map,
      Functor.map_map]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((isQB_runGH_map (Equiv.prodAssoc _ _ _)
      (isQB_runGH_runFrom _ hagbc (htail aq sTail) sBC sD sH)).mono
      (by rcases aq with _ | _ | _ <;> simp [bcOuterCost]))

private theorem isExtQB_one
    {C₁ : (κ : ℕ) → Circuit Boolean.signature (1 * wIn κ + wRand κ) (1 * wOut κ)}
    {Cset₁ : Finset (Fin 1)} (hC : Cset₁ ≠ Finset.univ) :
    (randSFESimOfBCBitOT 1 wIn wRand wOut C₁ κ Cset₁).IsExtQueryBounded
      (randSFESimOfBCBitOTExtBudget Cset₁) := by
  obtain rfl : Cset₁ = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    hC (Finset.eq_univ_of_forall fun j => Subsingleton.elim j i ▸ hi)
  simp only [randSFESimOfBCBitOTExtBudget, and_self, ↓reduceIte]
  let pc : PeekQ → ℕ := Sum.elim idealQCost (agCost ∅)
  refine isExtQB_of_bcRelay (c := pc) hC (by decide)
    (peekSim (authGMWSimWord 1 (randSFECap wIn wRand wOut C₁)) κ ∅) (relayOne _ κ ∅) rfl
    (fun pq sAG sD' sH' => match pq with
      | .inl iq => isQB_runGH_map _ (isQB_runGH_idealQ iq sD' sH')
      | .inr rq => isQB_runGH_map _ (isQB_runGH_ag hC rq sAG sD' sH'))
    (fun q _ => ?_)
  rcases q with _ | _ | ⟨j, sq⟩
  · exact .pure _ 0
  · dsimp only [relayOne, relay1Outer, relay1OpenReady, StateT.run, bcOuterCost]
    repeat' first
      | exact .pure _ 3 | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_ | split
    · exact isCB_map_q_pure pc _ _ _ ((agCost_outer_le hC _).trans (by decide))
    · exact ((isCB_map_q pc _ _).bind fun _ => (isCB_map_q pc _ _).bind fun _ =>
        isCB_map_q_pure pc _ _ _ le_rfl).mono (by simp [pc, idealQCost, agCost])
  · exact Fin.cases (fun _ => .pure _ 0) (fun j' q' =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCB_map_q pc (.inr (.inr (.sub j' q'))) _))
      j sq

private theorem isExtQB_ge_two {k : ℕ}
    {C₂ : (κ : ℕ) → Circuit Boolean.signature ((k + 2) * wIn κ + wRand κ) ((k + 2) * wOut κ)}
    {Cset₂ : Finset (Fin (k + 2))} (hC : Cset₂ ≠ Finset.univ) :
    (randSFESimOfBCBitOT (k + 2) wIn wRand wOut C₂ κ Cset₂).IsExtQueryBounded
      (randSFESimOfBCBitOTExtBudget Cset₂) := by
  let c := agCost Cset₂
  simp only [randSFESimOfBCBitOTExtBudget, show k + 2 ≠ 1 by omega, false_and, ↓reduceIte]
  refine isExtQB_of_bcRelay hC (one_le_extBound hC)
    (authGMWSimWord (k + 2) (randSFECap wIn wRand wOut C₂) κ Cset₂)
    (authGMWBCRelay (k + 2) _ κ Cset₂) rfl (isQB_runGH_ag hC) (fun q _ => ?_)
  rcases q with _ | _ | ⟨j, sq⟩
  · exact .pure _ 0
  · dsimp only [authGMWBCRelay, relayOuter, relayPrivate, relayEstablish, relaySyncPeers,
      StateT.run, bcOuterCost]
    repeat' first
      | exact .pure _ _ | refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_ | split
    · exact isCB_map_q_pure c _ _ _ (agCost_outer_le hC _)
    · exact (isCB_map_q c (.inr (.outer (.syncRespond _ _))) _).bind_zero_left fun _ =>
        isCB_map_q_pure c _ _ _ (agCost_outer_le hC _)
    · refine OracleComp.IsCostBounded.bind_zero_left ?_ fun _ =>
        isCB_map_q_pure c _ _ _ (agCost_outer_le hC _)
      simpa only [Nat.mul_zero] using OracleComp.IsCostBounded.foldlM (k := 0) (fun _ j => by
        split_ifs with hj <;>
          first | exact isCB_map_q_pure c _ _ _ (by simp [c, agCost, hj]) | exact .pure () 0)
        () (List.finRange (k + 2))
    · exact (ProbOracleComp.isCostBounded_query c _).mono (by simp [c, agCost])
    · exact ((isCB_map_q c (.inr (.outer (.syncChallenge _ _))) _).bind_zero_left fun _ =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isCB_map_q c (.inr (.outer (.syncRespond _ _))) _)).mono (Nat.zero_le _)
    · exact ((isCB_map_q c (.inr (.outer (.startOpen _ _ _))) _).bind_zero_right fun _ =>
        isCB_map_q_pure c (.inr (.sub _ _)) _ _ le_rfl).mono (agCost_outer_le hC _)
  · exact Fin.cases (fun _ => .pure _ 0) (fun j' q' =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isCB_map_q c (.inr (.sub j' q')) _)) j sq

end RunGH

/-- Every activation of the verbatim word-state simulator `randSFESimOfBCBitOT` makes at most
`randSFESimOfBCBitOTExtBudget Cset` external queries (`0` when `Cset = Finset.univ`, `3` when
`n = 1` and `Cset = ∅`, `2` when `n ≥ 2` and `Cset = ∅`, and `2 * Cset.card + 4` otherwise), for
every `n` (including `0`), circuit family, `κ`, and static corruption set `Cset`. -/
theorem randSFESimOfBCBitOT_isExtQueryBounded (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ))
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFESimOfBCBitOT n wIn wRand wOut C κ Cset).IsExtQueryBounded
      (randSFESimOfBCBitOTExtBudget Cset) := by
  by_cases hC : Cset = Finset.univ
  · simp only [randSFESimOfBCBitOT, fullCorruptionSim, hC, ↓reduceIte]
    exact fun _ _ => (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le _)
  · match n with
    | 0 => exact absurd (Subsingleton.elim Cset Finset.univ) hC
    | 1 => exact isExtQB_one hC
    | _ + 2 => exact isExtQB_ge_two hC

end Cslib.Crypto.Protocols.UC
