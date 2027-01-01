/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Termination -- shake: keep
public import CslibFrontier.Computability.Distributed.RoundRobin
import CslibFrontier.Computability.Distributed.Byzantine.NodeBound
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.EquivFin

/-!
# Post-GST deterministic liveness and tight resiliency bounds under partial synchrony

Lifts single-honest-view termination
(`CslibFrontier.Computability.Distributed.PartialSynchrony.Termination`) via the shared round-robin
coordinator `Cslib.Distributed.rotatingCoordinator` to post-`GST` bounded termination in the
section 3.1 basic round model, proves the matching resiliency lower bounds (`2t < n` for
crash/fail-stop and general send-and-receive omission faults, and `3t < n` for unauthenticated
Byzantine faults), and establishes the exact solvability characterizations of deterministic
consensus in the §3.1 basic round model of partial synchrony
([Dwork, Lynch and Stockmeyer, §3.1 and Table I, p. 291][DworkLynchStockmeyer1988]).

## Main definitions

* `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.toSyncProtocol`: specializes a
  `PartialSyncProtocol` at `GST = 0` without message omissions (`deliver = fun _ _ _ => true`) to a
  synchronous `Cslib.Distributed.Byzantine.SyncProtocol`.

## Main results

* `Cslib.Distributed.PartialSynchrony.byzQuorum_terminates_after_gst`,
  `Cslib.Distributed.PartialSynchrony.solvesByzantinePartialSync_byzQuorumProtocol`: post-`GST`
  bounded termination (`gst + 6 * (t + 2)`) and full consensus correctness of `byzQuorumProtocol`
  for `3 * t < |P|`.
* `Cslib.Distributed.PartialSynchrony.omission_terminates_after_gst`,
  `Cslib.Distributed.PartialSynchrony.solvesOmissionPartialSync_omissionQuorumProtocol`: post-`GST`
  bounded termination (`gst + 3 * (t + 2)`) and full consensus correctness of
  `omissionQuorumProtocol` for `2 * t < |P|`.
* `Cslib.Distributed.PartialSynchrony.not_partialSync_of_le_three_t`,
  `Cslib.Distributed.PartialSynchrony.not_solvesByzantinePartialSync`: fixed-round and unbounded
  unauthenticated Byzantine impossibility for `2 ≤ Fintype.card P ≤ 3 * t`.
* `Cslib.Distributed.PartialSynchrony.not_crashPartialSync_weakUnanimity`,
  `Cslib.Distributed.PartialSynchrony.not_omissionPartialSync_weakUnanimity`,
  `Cslib.Distributed.PartialSynchrony.not_solvesOmissionPartialSync`: round-0 crash/fail-stop and
  general (send-and-receive) omission impossibility for `2 ≤ Fintype.card P ≤ 2 * t` over
  `[Nontrivial V]`.
* `Cslib.Distributed.PartialSynchrony.exists_solvesByzantinePartialSync_iff`,
  `Cslib.Distributed.PartialSynchrony.exists_solvesOmissionPartialSync_iff`: sharp characterizations
  `Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P` and `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
* [M. Pease, R. Shostak, L. Lamport, *Reaching agreement in the presence of
  faults*][PeaseShostakLamport1980]
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Post-GST bounded termination under `rotatingCoordinator` -/

/-- Lift single-honest-view termination of a `k`-subround irrevocable protocol under
`rotatingCoordinator` to uniform post-`GST` termination by round `gst + k * (t + 2)`. -/
private theorem terminates_after_gst_of_honest_view {P V : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {F : Finset P} {t k : ℕ} (hk : 0 < k) (hF : F.card ≤ t) (ht : t < Fintype.card P)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst)
    {dec : ℕ → P → Option V}
    (hirrev : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ i val, dec r₁ i = some val → dec r₂ i = some val)
    (hview : ∀ vStar, rotatingCoordinator procs fallback vStar ∉ F →
      (∀ r, k * vStar ≤ r → r < k * (vStar + 1) → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true) →
      ∀ i ∉ F, (dec (k * (vStar + 1)) i).isSome = true) :
    ∀ i ∉ F, (dec (gst + k * (t + 2)) i).isSome = true := by
  let v₀ := (gst + (k - 1)) / k
  obtain ⟨vStar, hv₀_le, hvStar_le, hl⟩ :=
    exists_rotatingCoordinator_notMem hprocs fallback hF ht v₀
  have hgst_le_kv₀ : gst ≤ k * v₀ := by
    have hlt : gst + (k - 1) < k * (v₀ + 1) := Nat.lt_mul_div_succ (gst + (k - 1)) hk
    have hmul : k * (v₀ + 1) = k * v₀ + k := Nat.mul_succ k v₀
    omega
  have hkv₀_le : k * v₀ ≤ gst + (k - 1) := Nat.mul_div_le (gst + (k - 1)) k
  have hkvStar_ge : gst ≤ k * vStar := hgst_le_kv₀.trans (Nat.mul_le_mul_left k hv₀_le)
  have hkvStar_le : k * (vStar + 1) ≤ gst + k * (t + 2) := by
    have h1 : k * (vStar + 1) ≤ k * (v₀ + (t + 1)) := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_add k v₀] at h1
    have h2 : k * (t + 2) = k * (t + 1) + k := Nat.mul_succ k (t + 1)
    omega
  have hdec := hview vStar hl fun r hr_ge _ j hj i hi => hgst r (hkvStar_ge.trans hr_ge) j hj i hi
  intro i hi
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 (hdec i hi)
  exact Option.isSome_iff_exists.2 ⟨val, hirrev hkvStar_le i val hval⟩

section PostGST

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {procs : List P} {t : ℕ}

/-- **Post-GST bounded termination (`byzQuorum_terminates_after_gst`):** under
`rotatingCoordinator`, once `IsGST deliver F gst` holds with `3 * t < Fintype.card P` and
`F.card ≤ t`, every correct process `i ∉ F` has decided by round `gst + 6 * (t + 2)` (`O(t)` rounds
after `GST`, cf.
[Dwork, Lynch and Stockmeyer, §3.2.3, Remark 1, p. 302][DworkLynchStockmeyer1988]). -/
theorem byzQuorum_terminates_after_gst {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) :
    ∀ i ∉ F,
      ((byzQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).byzantineDecision
        F deliver adv x (gst + 6 * (t + 2)) i).isSome = true :=
  terminates_after_gst_of_honest_view hprocs fallback (k := 6) (by omega) hF (by omega) hgst
    (fun hr i val h => byzQuorum_irrevocable _ F deliver adv x hr i val h)
    fun _ hl hsync => byzQuorum_terminates_in_honest_view _ hprocs hn hF (adv := adv) x hl hsync

/-- `byzQuorumProtocol` with `rotatingCoordinator` solves unauthenticated Byzantine
partial-synchrony consensus whenever `3 * t < Fintype.card P` (witnessing the existence half of
[Dwork, Lynch and Stockmeyer, Theorem 3.3, p. 302][DworkLynchStockmeyer1988] in the §3.1 basic round
model via a six-subround rotating-coordinator view-locking protocol). -/
theorem solvesByzantinePartialSync_byzQuorumProtocol
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P) (hn : 3 * t < Fintype.card P) :
    (byzQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).SolvesByzantinePartialSync
      t where
  irrevocable F _ deliver adv x _ _ hr i _ val hdec :=
    byzQuorum_irrevocable (rotatingCoordinator procs fallback) F deliver adv x hr i val hdec
  agreement _ hF deliver adv x _ _ _ _ _ _ _ _ h₁ h₂ :=
    byzQuorum_agreement (rotatingCoordinator procs fallback) hprocs hn hF deliver adv x h₁ h₂
  validity _ hF deliver adv _ _ hv r i _ _ hw :=
    byzQuorum_validity (rotatingCoordinator procs fallback) hprocs hn hF deliver adv hv r i hw
  termination _ hF _ gst adv x hgst i hi :=
    ⟨gst + 6 * (t + 2), byzQuorum_terminates_after_gst hprocs fallback hn hF hgst adv x i hi⟩

/-- **Post-GST bounded omission termination (`omission_terminates_after_gst`):** under
`rotatingCoordinator`, once `IsGST deliver F gst` holds with `2 * t < Fintype.card P` and
`F.card ≤ t`, every correct process `i ∉ F` has decided by round `gst + 3 * (t + 2)`. -/
theorem omission_terminates_after_gst {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    (hn : 2 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst) (x : P → V) :
    ∀ i ∉ F,
      ((omissionQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).omissionDecision
        deliver x (gst + 3 * (t + 2)) i).isSome = true :=
  terminates_after_gst_of_honest_view hprocs fallback (k := 3) (by omega) hF (by omega) hgst
    (fun hr i val h => omission_irrevocable _ deliver x hr i val h)
    fun _ hl hsync => omission_terminates_in_honest_view _ hprocs hn hF x hl hsync

/-- `omissionQuorumProtocol` with `rotatingCoordinator` solves general (send-and-receive) omission
partial-synchrony consensus whenever `2 * t < Fintype.card P` (witnessing the existence half of
[Dwork, Lynch and Stockmeyer, Theorem 3.1, p. 297][DworkLynchStockmeyer1988] in the §3.1 basic round
model via a three-subround rotating-coordinator view-locking protocol; this also covers crash and
send-omission schedules as special cases of `IsGST`). -/
theorem solvesOmissionPartialSync_omissionQuorumProtocol
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P) (hn : 2 * t < Fintype.card P) :
    (omissionQuorumProtocol P V procs
      (rotatingCoordinator procs fallback) t).SolvesOmissionPartialSync t where
  irrevocable deliver x _ _ hr i val hdec :=
    omission_irrevocable (rotatingCoordinator procs fallback) deliver x hr i val hdec
  agreement deliver x _ _ _ _ _ _ h₁ h₂ :=
    omission_agreement (rotatingCoordinator procs fallback) hprocs hn deliver x h₁ h₂
  validity deliver _ _ hv r i _ hw :=
    omission_validity (rotatingCoordinator procs fallback) hprocs hn deliver hv r i hw
  termination _ hF _ gst x hgst i hi :=
    ⟨gst + 3 * (t + 2), omission_terminates_after_gst hprocs fallback hn hF hgst x i hi⟩

end PostGST

/-! ### Synchronous `GST = 0` reduction and tight lower bounds (`2t < n` and `3t < n`) -/

/-- Specializes a `PartialSyncProtocol P V S M` to a synchronous
`Cslib.Distributed.Byzantine.SyncProtocol P V (Option V) S (Option M)` at `GST = 0`
(`deliver = fun _ _ _ => true`), wrapping every honest message in `some`. -/
@[expose] def PartialSyncProtocol.toSyncProtocol {P V S M : Type*}
    (π : PartialSyncProtocol P V S M) :
    Byzantine.SyncProtocol P V (Option V) S (Option M) where
  init := π.init
  send r i s j := some (π.send r i s j)
  update := π.update
  output := π.output

/-- With zero network omissions (`deliver = fun _ _ _ => true`), `byzantineState` coincides round
for round with `π.toSyncProtocol.state`. -/
theorem PartialSyncProtocol.byzantineState_always_eq_state {P V S M : Type*}
    [DecidableEq P] (π : PartialSyncProtocol P V S M)
    (F : Finset P) (adv : ℕ → P → P → Option M) (x : P → V) :
    ∀ r i, π.byzantineState F (fun _ _ _ => true) adv x r i =
      π.toSyncProtocol.state F adv x r i
  | 0, _ => rfl
  | r + 1, i => by
    rw [PartialSyncProtocol.byzantineState, Byzantine.SyncProtocol.state]
    congr 1
    · exact π.byzantineState_always_eq_state F adv x r i
    · funext j
      by_cases hj : j ∈ F <;>
        simp [hj, PartialSyncProtocol.toSyncProtocol,
          π.byzantineState_always_eq_state F adv x r j]

/-- **Synchronous-special-case impossibility (`not_partialSync_of_le_three_t`):** since `GST = 0`
with `deliver = fun _ _ _ => true` embeds synchronous `Byzantine.SyncProtocol` directly,
`Cslib.Distributed.Byzantine.SyncProtocol.not_solvesByzantineAgreement` rules out any protocol
that achieves fixed-round `R` agreement, correct-input validity, and termination at
`deliver = fun _ _ _ => true` when `2 ≤ Fintype.card P ≤ 3 * t`. -/
theorem not_partialSync_of_le_three_t {P V S M : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (π : PartialSyncProtocol P V S M) {t R : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h3 : Fintype.card P ≤ 3 * t)
    (hag : ∀ F : Finset P, F.card ≤ t → ∀ adv x,
      ∀ i ∉ F, ∀ j ∉ F, ∀ v₁ v₂,
        π.byzantineDecision F (fun _ _ _ => true) adv x R i = some v₁ →
        π.byzantineDecision F (fun _ _ _ => true) adv x R j = some v₂ → v₁ = v₂)
    (hval : ∀ F : Finset P, F.card ≤ t → ∀ adv x v,
      (∀ i ∉ F, x i = v) → ∀ i ∉ F, ∀ w,
        π.byzantineDecision F (fun _ _ _ => true) adv x R i = some w → w = v)
    (hbdd : ∀ F : Finset P, F.card ≤ t → ∀ adv x,
      ∀ i ∉ F, (π.byzantineDecision F (fun _ _ _ => true) adv x R i).isSome = true) :
    False := by
  obtain ⟨v₀, _, _⟩ := exists_pair_ne V
  let π' : Byzantine.SyncProtocol P V V S (Option M) :=
    { init := π.init, send := fun r i s j => some (π.send r i s j), update := π.update,
      output := fun i s => (π.output i s).getD v₀ }
  have hdec (F : Finset P) (adv) (x : P → V) (i : P) :
      π'.decision F adv x R i =
        (π.byzantineDecision F (fun _ _ _ => true) adv x R i).getD v₀ := by
    rw [Byzantine.SyncProtocol.decision,
      Byzantine.SyncProtocol.state_eq_of_init_eq π' π.toSyncProtocol x x
        rfl rfl (fun _ => rfl) F adv R,
      PartialSyncProtocol.byzantineDecision, π.byzantineState_always_eq_state]
  refine π'.not_solvesByzantineAgreement (t := t) (R := R) h2 h3
    ⟨fun F hF adv x i hi j hj => ?_, fun F hF adv x v hv i hi => ?_⟩
  · obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.1 (hbdd F hF adv x i hi)
    obtain ⟨wj, hwj⟩ := Option.isSome_iff_exists.1 (hbdd F hF adv x j hj)
    simp only [hdec, hwi, hwj, Option.getD_some]
    exact hag F hF adv x i hi j hj wi wj hwi hwj
  · obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.1 (hbdd F hF adv x i hi)
    simp only [hdec, hwi, Option.getD_some]
    exact hval F hF adv x v hv i hi wi hwi

/-- **Unbounded unauthenticated Byzantine impossibility (`not_solvesByzantinePartialSync`,
[Dwork, Lynch and Stockmeyer, §1.2 and Table I, p. 291][DworkLynchStockmeyer1988]):** when
`2 ≤ Fintype.card P ≤ 3 * t` and `V` has at least two values, no deterministic protocol solves
`SolvesByzantinePartialSync t` (even with run-dependent unbounded termination rounds and infinite
message spaces).

As noted in [Dwork, Lynch and Stockmeyer, §1.2, p. 291][DworkLynchStockmeyer1988], for
unauthenticated Byzantine faults with correct-input validity (`∀ i ∉ F, x i = v`) the `2 ≤ |P| ≤ 3t`
lower bound reduces at `GST = 0` (`deliver = fun _ _ _ => true`) to the completely synchronous
bound of [Pease, Shostak and Lamport][PeaseShostakLamport1980], proved here via the synchronous
double-cover lemma `Cslib.Distributed.Byzantine.SyncProtocol.exists_hexagon_adv` of
[Fischer, Lynch and Merritt][FischerLynchMerritt1985] (distinct from DLS Theorem 4.4, p. 306, which
establishes `2 ≤ N ≤ 3t` for *authenticated* Byzantine faults and *weak unanimity* via pre-`GST`
partition delay and is not formalized here). -/
theorem not_solvesByzantinePartialSync {P V S M : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial V]
    (π : PartialSyncProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h3 : Fintype.card P ≤ 3 * t) :
    ¬ π.SolvesByzantinePartialSync t := by
  intro h
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨g, a, c, hcard, ha, hc⟩ := Byzantine.exists_three_partition h2 h3
  obtain ⟨adv₀, adv₁, adv₂, hst₂, hst₀⟩ := π.toSyncProtocol.exists_hexagon_adv g v₀ v₁
  have hnotMem : ∀ (k : Fin 3) (i : P), i ∉ ({j | g j = k} : Finset P) ↔ g i ≠ k := by simp
  have hgst0 : ∀ F : Finset P, IsGST (fun _ _ _ => true) F 0 := fun _ _ _ _ _ _ _ => rfl
  have hrun (k : Fin 3) (adv : ℕ → P → P → Option M) (v : V) (p : P) (hp : g p ≠ k) :
      ∃ R, π.byzantineDecision {j | g j = k} (fun _ _ _ => true) adv (fun _ => v) R p =
        some v := by
    obtain ⟨R, hR⟩ := h.termination _ (hcard k) _ 0 adv (fun _ => v) (hgst0 _) p
      ((hnotMem k p).2 hp)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hR
    exact ⟨R, hw.trans (congrArg some (h.validity _ (hcard k) _ adv (fun _ => v) v
      (fun _ _ => rfl) R p ((hnotMem k p).2 hp) w hw))⟩
  obtain ⟨R₀, hdec₀⟩ := hrun 0 adv₀ v₀ c (by simp [hc])
  obtain ⟨R₂, hdec₂⟩ := hrun 2 adv₂ v₁ a (by simp [ha])
  have hdec_c : π.byzantineDecision {j | g j = 1} (fun _ _ _ => true) adv₁
      (fun j => if g j = 0 then v₁ else v₀) R₀ c = some v₀ := by
    simpa only [PartialSyncProtocol.byzantineDecision,
      π.byzantineState_always_eq_state, hst₂ R₀ c hc] using hdec₀
  have hdec_a : π.byzantineDecision {j | g j = 1} (fun _ _ _ => true) adv₁
      (fun j => if g j = 0 then v₁ else v₀) R₂ a = some v₁ := by
    simpa only [PartialSyncProtocol.byzantineDecision,
      π.byzantineState_always_eq_state, hst₀ R₂ a ha] using hdec₂
  exact hne (h.agreement _ (hcard 1) _ adv₁ _ R₀ R₂
    c ((hnotMem 1 c).2 (by simp [hc])) a ((hnotMem 1 a).2 (by simp [ha]))
    v₀ v₁ hdec_c hdec_a)

/-- Prefix indistinguishability on a closed group `S : P → Prop` for `omissionState`: if `x₁` and
`x₂` agree on `S`, and before round `N` the delivery schedules `d₁` and `d₂` agree on every
recipient `i` in `S` and deliver to `i` only from senders in `S`, then `omissionState` agrees on `S`
for all `r ≤ N`. -/
private theorem omissionState_eq_of_prefix {P V State Msg : Type*}
    (π : PartialSyncProtocol P V State Msg)
    {d₁ d₂ : ℕ → P → P → Bool} {x₁ x₂ : P → V} {S : P → Prop} {N : ℕ}
    (hx : ∀ i, S i → x₁ i = x₂ i)
    (hd : ∀ r < N, ∀ j i, S i → d₁ r j i = d₂ r j i ∧ (d₂ r j i = true → S j)) :
    ∀ r ≤ N, ∀ i, S i → π.omissionState d₁ x₁ r i = π.omissionState d₂ x₂ r i
  | 0, _, i, hi => by simp only [PartialSyncProtocol.omissionState, hx i hi]
  | r + 1, hr, i, hi => by
    have hr_lt : r < N := by omega
    simp only [PartialSyncProtocol.omissionState]
    congr 1
    · exact omissionState_eq_of_prefix π hx hd r (by omega) i hi
    · funext j
      obtain ⟨hdeq, hclosed⟩ := hd r hr_lt j i hi
      rw [hdeq]
      cases hd₂ : d₂ r j i
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte,
          omissionState_eq_of_prefix π hx hd r (by omega) j (hclosed hd₂)]

/-- **Weak-unanimity crash/omission lower bound (`not_crashPartialSync_weakUnanimity`,
[Dwork, Lynch and Stockmeyer, Theorem 4.3, pp. 305-306][DworkLynchStockmeyer1988]):** in the §3.1
basic round model, when `2 ≤ Fintype.card P ≤ 2 * t` and `V` has at least two values, no
deterministic protocol achieves termination on round-0 crash schedules for `≤ t` faulty processes
(`∀ r j i, i ∉ F → (deliver r j i = true ↔ j ∉ F)`) together with failure-free (`F = ∅`,
`∃ gst, IsGST deliver ∅ gst`) agreement and weak unanimity.

Directly covers fail-stop/crash, send-omission, and general (send-and-receive) omission models:
partitioning `P` into `A` and `Aᶜ` of size `≤ t` forces `a ∈ A` to decide at some round `R₀` on
all-`v₀` inputs under a round-0 crash schedule for `Aᶜ` (matching `healAt R₀` on `A` via
`omissionState_eq_of_prefix`, so weak unanimity forces `v₀`) and `b ∉ A` to decide `v₁` at some
round `R₁` on all-`v₁` inputs under a round-0 crash schedule for `A`, contradicting failure-free
agreement on the mixed-input schedule healing at `max R₀ R₁`. -/
theorem not_crashPartialSync_weakUnanimity {P V S M : Type*}
    [Fintype P] [Nontrivial V]
    (π : PartialSyncProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h2t : Fintype.card P ≤ 2 * t)
    (hag : ∀ deliver x r₁ r₂ i j v₁ v₂, (∃ gst, IsGST deliver ∅ gst) →
      π.omissionDecision deliver x r₁ i = some v₁ →
      π.omissionDecision deliver x r₂ j = some v₂ → v₁ = v₂)
    (hwu : ∀ deliver x v, (∃ gst, IsGST deliver ∅ gst) → (∀ i, x i = v) →
      ∀ r i w, π.omissionDecision deliver x r i = some w → w = v)
    (hterm : ∀ F : Finset P, F.card ≤ t → ∀ x,
      ∃ deliver, (∀ r j i, i ∉ F → (deliver r j i = true ↔ j ∉ F)) ∧
        ∀ i ∉ F, ∃ r, (π.omissionDecision deliver x r i).isSome = true) :
    False := by
  classical
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨A, -, hA_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset P)) (n := Fintype.card P / 2) (by finset_card)
  let B : Finset P := Finset.univ \ A
  obtain ⟨a, haA⟩ : A.Nonempty := by finset_card
  obtain ⟨b, hbB⟩ : B.Nonempty := by finset_card
  have hbA : b ∉ A := (Finset.mem_sdiff.1 hbB).2
  have haB : a ∉ B := fun h => (Finset.mem_sdiff.1 h).2 haA
  have hnotB (p : P) : p ∉ B ↔ p ∈ A := by simp [B]
  let partDeliver : ℕ → P → P → Bool := fun _ j i => decide (j ∈ A ↔ i ∈ A)
  let healAt (T : ℕ) : ℕ → P → P → Bool := fun r j i => if r < T then partDeliver r j i else true
  have hgst_heal : ∀ T, IsGST (healAt T) ∅ T := fun T r hr _ _ _ _ => by
    simp only [healAt, Nat.not_lt.mpr hr, ↓reduceIte]
  obtain ⟨dA, hdA, htermA⟩ := hterm B (by finset_card) (fun _ => v₀)
  obtain ⟨R₀, hR₀⟩ := htermA a haB
  obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.1 hR₀
  have hA_eq (T : ℕ) (x : P → V) (hx : ∀ i, i ∈ A → x i = v₀) (hT : R₀ ≤ T) :
      π.omissionDecision (healAt T) x R₀ a = π.omissionDecision dA (fun _ => v₀) R₀ a :=
    congrArg (π.output a) (omissionState_eq_of_prefix π (S := (· ∈ A)) hx
      (fun r hr j i hi => by
        have hiff : dA r j i = true ↔ j ∈ A := by
          simpa only [hnotB] using hdA r j i ((hnotB i).2 hi)
        refine ⟨?_, hiff.1⟩
        simp only [healAt, hr, ↓reduceIte, partDeliver, hi, iff_true]
        exact Bool.eq_iff_iff.2 (by simpa only [decide_eq_true_eq] using hiff.symm))
      R₀ hT a haA)
  rw [hwu (healAt R₀) (fun _ => v₀) v₀ ⟨R₀, hgst_heal R₀⟩ (fun _ => rfl) R₀ a w₀
    ((hA_eq R₀ (fun _ => v₀) (fun _ _ => rfl) le_rfl).trans hw₀)] at hw₀
  obtain ⟨dB, hdB, htermB⟩ := hterm A (by omega) (fun _ => v₁)
  obtain ⟨R₁, hR₁⟩ := htermB b hbA
  obtain ⟨w₁, hw₁⟩ := Option.isSome_iff_exists.1 hR₁
  have hB_eq (T : ℕ) (x : P → V) (hx : ∀ i, i ∉ A → x i = v₁) (hT : R₁ ≤ T) :
      π.omissionDecision (healAt T) x R₁ b = π.omissionDecision dB (fun _ => v₁) R₁ b :=
    congrArg (π.output b) (omissionState_eq_of_prefix π (S := (· ∉ A)) hx
      (fun r hr j i hi => by
        have hiff : dB r j i = true ↔ j ∉ A := hdB r j i hi
        refine ⟨?_, hiff.1⟩
        simp only [healAt, hr, ↓reduceIte, partDeliver, hi, iff_false]
        exact Bool.eq_iff_iff.2 (by simpa only [decide_eq_true_eq] using hiff.symm))
      R₁ hT b hbA)
  rw [hwu (healAt R₁) (fun _ => v₁) v₁ ⟨R₁, hgst_heal R₁⟩ (fun _ => rfl) R₁ b w₁
    ((hB_eq R₁ (fun _ => v₁) (fun _ _ => rfl) le_rfl).trans hw₁)] at hw₁
  let G := max R₀ R₁
  let xMix : P → V := fun i => if i ∈ A then v₀ else v₁
  have hdec_a : π.omissionDecision (healAt G) xMix R₀ a = some v₀ :=
    (hA_eq G xMix (fun i hi => by simp only [xMix, hi, ↓reduceIte]) (le_max_left R₀ R₁)).trans hw₀
  have hdec_b : π.omissionDecision (healAt G) xMix R₁ b = some v₁ :=
    (hB_eq G xMix (fun i hi => by simp only [xMix, hi, ↓reduceIte]) (le_max_right R₀ R₁)).trans hw₁
  exact hne (hag (healAt G) xMix R₀ R₁ a b v₀ v₁ ⟨G, hgst_heal G⟩ hdec_a hdec_b)

/-- **General-omission weak-unanimity lower bound (`not_omissionPartialSync_weakUnanimity`,
[Dwork, Lynch and Stockmeyer, Theorem 4.3, pp. 305-306][DworkLynchStockmeyer1988]):** in the §3.1
basic round model, when `2 ≤ Fintype.card P ≤ 2 * t` and `V` has at least two values, no
deterministic protocol achieves post-`GST` termination against `≤ t` general (send-and-receive)
omission faults (`IsGST deliver F gst`) together with failure-free
(`F = ∅`, `∃ gst, IsGST deliver ∅ gst`) agreement and weak unanimity.

Specializes `not_crashPartialSync_weakUnanimity` to general omission schedules (`IsGST`); callers
holding only fail-stop/crash or send-omission termination can instantiate
`not_crashPartialSync_weakUnanimity` directly. -/
theorem not_omissionPartialSync_weakUnanimity {P V S M : Type*}
    [Fintype P] [Nontrivial V]
    (π : PartialSyncProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h2t : Fintype.card P ≤ 2 * t)
    (hag : ∀ deliver x r₁ r₂ i j v₁ v₂, (∃ gst, IsGST deliver ∅ gst) →
      π.omissionDecision deliver x r₁ i = some v₁ →
      π.omissionDecision deliver x r₂ j = some v₂ → v₁ = v₂)
    (hwu : ∀ deliver x v, (∃ gst, IsGST deliver ∅ gst) → (∀ i, x i = v) →
      ∀ r i w, π.omissionDecision deliver x r i = some w → w = v)
    (hterm : ∀ F : Finset P, F.card ≤ t → ∀ deliver gst x,
      IsGST deliver F gst → ∀ i ∉ F, ∃ r, (π.omissionDecision deliver x r i).isSome = true) :
    False := by
  classical
  exact not_crashPartialSync_weakUnanimity π h2 h2t hag hwu fun F hF x =>
    ⟨fun _ j _ => decide (j ∉ F), fun _ j _ _ => decide_eq_true_iff,
      hterm F hF (fun _ j _ => decide (j ∉ F)) 0 x fun _ _ j hj _ _ => by simp [hj]⟩

/-- **General (send-and-receive) omission lower bound (`not_solvesOmissionPartialSync`,
[Dwork, Lynch and Stockmeyer, Theorem 4.3, pp. 305-306][DworkLynchStockmeyer1988]):** in the §3.1
basic round model, when `2 ≤ Fintype.card P ≤ 2 * t` and `V` has at least two values, no
deterministic protocol solves `SolvesOmissionPartialSync t` (immediate from
`not_omissionPartialSync_weakUnanimity`; for fail-stop/crash or send-omission termination, see
`not_crashPartialSync_weakUnanimity`). -/
theorem not_solvesOmissionPartialSync {P V S M : Type*}
    [Fintype P] [Nontrivial V]
    (π : PartialSyncProtocol P V S M) {t : ℕ}
    (h2 : 2 ≤ Fintype.card P) (h2t : Fintype.card P ≤ 2 * t) :
    ¬ π.SolvesOmissionPartialSync t := fun h =>
  not_omissionPartialSync_weakUnanimity π h2 h2t
    (fun deliver x r₁ r₂ i j v₁ v₂ _ => h.agreement deliver x r₁ r₂ i j v₁ v₂)
    (fun deliver x v _ => h.validity deliver x v)
    h.termination

/-! ### Sharp resiliency characterizations -/

/-- **Sharp characterization of unauthenticated Byzantine consensus under partial synchrony
(`exists_solvesByzantinePartialSync_iff`,
[Dwork, Lynch and Stockmeyer, §3.1 and Table I, p. 291][DworkLynchStockmeyer1988]):** in the §3.1
basic round model over any nontrivial value domain `[Nontrivial V]`, deterministic consensus
tolerating `t` unauthenticated Byzantine faults under partial synchrony is solvable if and only if
`Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P`. -/
theorem exists_solvesByzantinePartialSync_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesByzantinePartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P := by
  classical
  refine ⟨fun ⟨_, _, π, hsol⟩ => or_iff_not_imp_left.2 fun h1 =>
    not_le.1 fun h3 => not_solvesByzantinePartialSync π (by omega) h3 hsol, ?_⟩
  rintro (h1 | h3t)
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 h1
    exact ⟨V, PUnit.{v + 1}, ownInputProtocol P V, solvesByzantinePartialSync_ownInput t⟩
  · let e := Fintype.equivFin P
    exact ⟨ByzViewState V, ByzViewMsg V,
      byzQuorumProtocol P V (List.ofFn e.symm)
        (rotatingCoordinator (List.ofFn e.symm) (e.symm ⟨0, by omega⟩)) t,
      solvesByzantinePartialSync_byzQuorumProtocol
        (fun p => List.mem_ofFn.2 ⟨e p, e.symm_apply_apply p⟩) _ h3t⟩

/-- **Sharp characterization of general (send-and-receive) omission consensus under partial
synchrony (`exists_solvesOmissionPartialSync_iff`,
[Dwork, Lynch and Stockmeyer, §3.1 and Table I, p. 291][DworkLynchStockmeyer1988]):** in the §3.1
basic round model over any nontrivial value domain `[Nontrivial V]`, deterministic consensus
tolerating `t` general (send-and-receive) omission faults (`SolvesOmissionPartialSync t`) under
partial synchrony is solvable if and only if `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`. -/
theorem exists_solvesOmissionPartialSync_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : PartialSyncProtocol P V S M), π.SolvesOmissionPartialSync t) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P := by
  classical
  refine ⟨fun ⟨_, _, π, hsol⟩ => or_iff_not_imp_left.2 fun h1 =>
    not_le.1 fun h2 => not_solvesOmissionPartialSync π (by omega) h2 hsol, ?_⟩
  rintro (h1 | h2t)
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.1 h1
    exact ⟨V, PUnit.{v + 1}, ownInputProtocol P V,
      (solvesByzantinePartialSync_ownInput t).toOmission⟩
  · let e := Fintype.equivFin P
    exact ⟨OmissionViewState V, OmissionViewMsg V,
      omissionQuorumProtocol P V (List.ofFn e.symm)
        (rotatingCoordinator (List.ofFn e.symm) (e.symm ⟨0, by omega⟩)) t,
      solvesOmissionPartialSync_omissionQuorumProtocol
        (fun p => List.mem_ofFn.2 ⟨e p, e.symm_apply_apply p⟩) _ h2t⟩

end Cslib.Distributed.PartialSynchrony
