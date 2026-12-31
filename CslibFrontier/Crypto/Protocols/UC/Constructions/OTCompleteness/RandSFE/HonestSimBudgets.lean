/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.Budgets
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Shared External-Query Budget and Query-Peeling Helpers for `randSFEHonestSim`

Original library infrastructure (no cited external theorem): `n`-generic external-query bounds and
query-peeling lemmas for `randSFEHonestSim` composed with `maliciousGMWCircuitFamilySim`, shared by
`RandSFE.TypedPushOfBitOT.Budgets` and `RandSFE.TypedPushPolyTimeTwoParty.{Budgets,Sharpness}`.

## Model and scope

Holds for every `n : ℕ` (including `n = 0`), static corruption set `Cset : Finset (Fin n)`, `κ`,
arbitrary width schedules, circuit families, and `DenseAuthState n` pre-states (reachability from
`init` not claimed), with no hardness assumptions, in the static-corruption pull-based UC model
(not ITM UC [Canetti2020]).

## Main results

* `Cslib.Crypto.Protocols.UC.isExtQueryBounded_randSFEHonestSim`: `1` external query per activation.
* `Cslib.Crypto.Protocols.UC.runFrom_randSFEHonestSim_query_bind`,
  `Cslib.Crypto.Protocols.UC.peel_randSFEHonest_query`: peel one `queryNet` call through
  `randSFEHonestSim`.
* `Cslib.Crypto.Protocols.UC.peel_foldlM_corrupt`: peel `Cset.card` unit steps from a `finRange`
  fold.
* `Cslib.Crypto.Protocols.UC.peel_randSFE_gmw_poll`,
  `Cslib.Crypto.Protocols.UC.peel_randSFE_deliverOpen_witness`: peel `gmwFamilyPollSubmitted` and
  `.deliverOpen w r` through `maliciousGMWCircuitFamilySim` and `randSFEHonestSim`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3, as context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability

/-- Each activation of `randSFEHonestSim` makes at most `1` external query. -/
theorem isExtQueryBounded_randSFEHonestSim (n : ℕ) (wIn wRand : ℕ → ℕ)
    (κ : ℕ) (Cset : Finset (Fin n)) :
    (randSFEHonestSim n wIn wRand κ Cset).IsExtQueryBounded 1 := fun q s =>
  (OracleComp.isCostBounded_run_lift_map s).mpr
    (ProbOracleComp.isCostBounded_query (fun _ => 1) (randSFESimQuery (wIn κ) (wRand κ) q))

/-- Peel one `liftSubNet`-embedded `queryNet` call through `randSFEHonestSim`. -/
theorem runFrom_randSFEHonestSim_query_bind {n : ℕ} {α : Type} (wIn wRand : ℕ → ℕ) (κ : ℕ)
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

/-- Peel one `queryNet` step from an external-query bound on `randSFEHonestSim.runFrom`. -/
theorem peel_randSFEHonest_query {n : ℕ} {α : Type} {wIn wRand : ℕ → ℕ} {κ b : ℕ}
    {Cset : Finset (Fin n)} {q : GMWCircuitFamilyIdealQ n}
    {k : GMWCircuitFamilyIdealR n →
      ProbOracleComp (netSpec (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n)) α}
    (h : ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) PUnit.unit) b) :
    1 ≤ b ∧ ∀ r, ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          (k (subReply (randSFESimReply (.inr (.inr q)) r)))) PUnit.unit) (b - 1) := by
  rw [runFrom_randSFEHonestSim_query_bind] at h
  exact OracleComp.IsCostBounded.liftBind_iff.mp h

/-- Peel `Cset.card` unit steps from a `List.finRange n` fold guarded by `· ∈ Cset`. -/
theorem peel_foldlM_corrupt {n : ℕ} {ι : Type} {spec : ι → Type} {α : Type}
    (Cset : Finset (Fin n)) (P : OracleComp spec α → ℕ → Prop)
    (step : Fin n → OracleComp spec Unit)
    (hstep : ∀ j ∈ Cset, ∀ (k : OracleComp spec α) b, P (step j >>= fun _ => k) b → P k (b - 1))
    (k : Unit → OracleComp spec α) {b : ℕ}
    (h : P ((List.finRange n).foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k)
      b) : P (k ()) (b - Cset.card) := by
  have hcnt : (List.finRange n).countP (fun x => decide (x ∈ Cset)) = Cset.card := by
    have hf : (Finset.univ.filter (· ∈ Cset)).card = Cset.card := by simp
    have hu : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
    rw [← hf, Finset.card_def, Finset.filter_val, hu, Multiset.filter_coe,
      Multiset.coe_card, List.countP_eq_length_filter]
  suffices haux : ∀ (l : List (Fin n)) {m : ℕ},
      P (l.foldlM (fun _ j => if j ∈ Cset then step j else pure ()) () >>= k) m →
      P (k ()) (m - l.countP fun x => decide (x ∈ Cset)) from hcnt ▸ haux (List.finRange n) h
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

/-- Peel the initial `gmwFamilyPollSubmitted` query through `maliciousGMWCircuitFamilySim` and
`randSFEHonestSim` on a `Valid` `DenseAuthState` pre-state (feeding `.inr .ack`, so `syncHonest`
leaves `sD` unchanged). -/
theorem peel_randSFE_gmw_poll {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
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
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (h : ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ
          Cset).runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (queryNet q >>= k)) sD)) PUnit.unit) b) :
    ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) (body sD >>= fun p =>
          (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
            (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
              (NetR := Unit) (k (subReply p.1))) p.2)) PUnit.unit) (b - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  have hsD' : sD.Valid M := hsD
  let cont : GMWCircuitFamilyRealR n × DenseAuthState n → _ := fun p =>
    (maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
        (NetQ := Unit) (NetR := Unit) (k (subReply p.1))) p.2
  have h0 : ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit)
          ((gmwFamilyPollSubmitted n >>= fun sub => body ((sD.normalizeCap M).syncHonest M
            (wIn κ + wRand κ) (gmwCodeWireSpec n (wIn κ + wRand κ) (D κ).code)
            (gmwCodePartyOpenWires n (wIn κ + wRand κ) (D κ).code) Cset sub)) >>= cont))
        PUnit.unit) b := by
    rw [runFrom_gmw_query_bind] at h
    exact (congrArg (fun m => ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) (m >>= cont)) PUnit.unit) b) hhd).mp h
  dsimp only [gmwFamilyPollSubmitted] at h0
  rw [bind_assoc, bind_assoc] at h0
  have h1 := (peel_randSFEHonest_query h0).2 (.inr .ack)
  dsimp only [randSFESimReply, subReply] at h1
  rwa [pure_bind, DenseAuthState.normalizeCap_eq_self_of_valid hsD',
    DenseAuthState.syncHonest_false_eq M _ _ _ Cset hsD'] at h1

/-- Peel a `.deliverOpen w r` query through `maliciousGMWCircuitFamilySim` and `randSFEHonestSim`
on a `witnessDense` pre-state: strips the initial poll (`1`), the `Cset.card` corrupt-input flushes,
and the `.deliver r` query (`1`), leaving `1 ≤ b - 1 - Cset.card` and the continuation at budget
`b - 1 - Cset.card - 1`. -/
theorem peel_randSFE_deliverOpen_witness {n : ℕ} {α : Type} {wIn wRand wOut : ℕ → ℕ}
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
    (k : RoutedNetR AuthGMWOutput (AuthGMWBackR n) →
      ProbOracleComp (netSpec (RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
        (RoutedNetR AuthGMWOutput (AuthGMWBackR n))) α)
    (h : ProbOracleComp.IsQueryBounded ((randSFEHonestSim n wIn wRand κ Cset).runFrom
      (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
        (NetR := Unit) ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ
          Cset).runFrom (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
            (NetQ := Unit) (NetR := Unit) (queryNet (.inr (.deliverOpen w r)) >>= k))
          (witnessDense (gmwCodeCap n (wIn κ + wRand κ) (D κ).code) opd ca))) PUnit.unit) b) :
    1 ≤ b - 1 - Cset.card ∧ ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom (liftSubNet (In := SFEInput (List Bool))
        (Out := SFEOutput (List Bool)) (NetQ := Unit) (NetR := Unit)
        ((maliciousGMWCircuitFamilySim n (fun κ => wIn κ + wRand κ) wOut D κ Cset).runFrom
          (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) (NetQ := Unit)
            (NetR := Unit) (k (.inr .ack))) (witnessDense (gmwCodeCap n (wIn κ + wRand κ)
              (D κ).code) (DenseAuthState.setRow opd w
                (Function.update (opd.getD w (fun _ => false)) r true)) ca))) PUnit.unit)
      (b - 1 - Cset.card - 1) := by
  let M := gmwCodeCap n (wIn κ + wRand κ) (D κ).code
  let sD := witnessDense M opd ca
  have hsb : (sD.stepBackdoor M (.deliverOpen w r)).2 =
      witnessDense M (DenseAuthState.setRow opd w
        (Function.update (opd.getD w (fun _ => false)) r true)) ca := by
    simp [sD, M, witnessDense, DenseAuthState.stepBackdoor, hw, hfalse, List.getD_eq_getElem?_getD]
  have htrue := DenseAuthState.setRow_update_getD_self (hopd.symm ▸ hw) r
  have h1 := peel_randSFE_gmw_poll (witnessDense_valid M hopd ca) (fun s₁ =>
      let s₂ := (s₁.stepBackdoor M (.deliverOpen w r)).2
      gmwFamilyDeliverOpenSync (wIn κ + wRand κ) (D κ).code Cset s₁ s₂ w r >>= fun _ =>
        pure (.inr (.inr (.inr .ack)), s₂))
    (by
      dsimp only [maliciousGMWCircuitFamilySim, maliciousGMWCircuitFamilySimHandle, StateT.run]
      rw [ite_eq_right hneU]) k h
  dsimp only at h1
  rw [hsb] at h1
  dsimp only [gmwFamilyDeliverOpenSync, sD, witnessDense] at h1
  rw [htrue, hfalse] at h1
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, gmwFamilyFlushCorrupt, bind_assoc] at h1
  have h2 := peel_foldlM_corrupt Cset (fun p m => ProbOracleComp.IsQueryBounded
      ((randSFEHonestSim n wIn wRand κ Cset).runFrom
        (liftSubNet (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool))
          (NetQ := Unit) (NetR := Unit) p) PUnit.unit) m) _
    (fun _ _ _ _ hm => by
      simp only [bind_assoc, pure_bind] at hm
      exact (peel_randSFEHonest_query hm).2 (.inl none)) _ h1
  rw [hdel, ite_eq_left rfl] at h2
  simp only [bind_assoc, pure_bind] at h2
  obtain ⟨hle, h3⟩ := peel_randSFEHonest_query h2
  exact ⟨hle, h3 (.inr .ack)⟩

end Cslib.Crypto.Protocols.UC
