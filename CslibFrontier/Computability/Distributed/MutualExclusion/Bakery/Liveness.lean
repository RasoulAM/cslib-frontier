/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Defs
import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Safety
import CslibFrontier.Foundations.Data.OmegaSequence.Temporal

/-!
# Per-Process Starvation Freedom for Lamport's Bakery Algorithm

This module establishes per-process starvation freedom (`bakery_starvationFree`, weak-fairness
corollary following [Lamport1974], Assertion 3, p. 455): under weak per-process step fairness
(`BakeryState.WeakFair`), bounded total failures (`BakeryAction.NoFailAfter`), and the target's
no-failure premise, every trying process eventually enters `CriticalSection`.

## Main results

* `Cslib.Distributed.MutualExclusion.bakery_starvationFree`: Per-Process Starvation Freedom
  (per-process weak-fairness corollary following [Lamport1974], Assertion 3, p. 455).

## References

* [L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*][Lamport1974]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib Cslib.ωSequence

variable {P : Type*}

/-! ### Non-bakery drain measure and fair progress helpers -/

private def nonBakeryMeasure [Fintype P] [DecidableEq P] : BakeryPhase P → ℕ
  | .failed => 1
  | .writeNumberZero => 1
  | .writeChoosingTrue => Fintype.card P + 4
  | .readMax scanned _ => (Finset.univ \ scanned).card + 3
  | .writeNumber _ => 2
  | .writeChoosingFalse => 1
  | .remainder | .waitL2 _ _ | .waitL3 _ _ | .cs => 0

private theorem phase_ne_remainder_of_nonBakeryMeasure_pos [Fintype P] [DecidableEq P]
    {ph : BakeryPhase P} (h : 0 < nonBakeryMeasure ph) : ph ≠ .remainder := by
  rintro rfl
  simp [nonBakeryMeasure] at h

private theorem nonBakeryMeasure_eq_zero_iff [Fintype P] [DecidableEq P]
    {s : BakeryState P} {q : P} :
    nonBakeryMeasure (s.phase q) = 0 ↔ s.phase q = .remainder ∨ s.inBakery q := by
  unfold nonBakeryMeasure BakeryState.inBakery BakeryState.inWaiting BakeryState.inCS
    BakeryPhase.isWaiting
  cases hph : s.phase q <;> simp

private theorem sdiff_insert_card_lt [Fintype P] [DecidableEq P] {A : Finset P} {x : P}
    (hx : x ∉ A) : (Finset.univ \ insert x A).card < (Finset.univ \ A).card := by
  rw [Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

private theorem nonBakeryMeasure_step_lt [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {q : P}
    (htr : bakeryStep? s μ = some s') (hact : μ.actor = some q) (hnf : μ ≠ .fail q)
    (hpos : 0 < nonBakeryMeasure (s.phase q)) :
    nonBakeryMeasure (s'.phase q) < nonBakeryMeasure (s.phase q) := by
  cases bakeryActorStep_of_step htr hact with
  | readTk _ _ _ scanned acc hph hj_not =>
    simp only [Function.update_self, hph, nonBakeryMeasure]
    have := sdiff_insert_card_lt hj_not
    omega
  | fail => exact absurd rfl hnf
  | _ => grind [nonBakeryMeasure]

/-- Under weak fairness, a measure on `q`'s phase that drops at each of `q`'s steps while positive
(and is unchanged by other processes' steps) eventually reaches zero, provided `q` is not in its
remainder section while the measure is positive. -/
private theorem exists_measure_zero [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs) (hfair : BakeryState.WeakFair ss μs)
    {q : P} (f : BakeryPhase P → ℕ) {i : ℕ}
    (hdec : ∀ k ≥ i, (μs k).actor = some q → 0 < f ((ss k).phase q) →
      f ((ss (k + 1)).phase q) < f ((ss k).phase q))
    (hrem : ∀ k ≥ i, 0 < f ((ss k).phase q) → (ss k).phase q ≠ .remainder) :
    ∃ k ≥ i, f ((ss k).phase q) = 0 := by
  exact ωSequence.leadsTo_measure (xs := ⟨id⟩) (fun k => f ((ss k).phase q))
    (p := {k | i ≤ k}) (q := {k | f ((ss k).phase q) = 0}) (fun n => by
      rcases n with _ | n
      · exact fun k ⟨_, hk⟩ => ⟨k, le_rfl, .inl hk⟩
      · refine ωSequence.leadsTo_of_step_of_exit (fun k ⟨⟨hik, hk⟩, _⟩ => ?_) fun k hall => ?_
        · change f ((ss k).phase q) = n + 1 at hk
          by_cases hact : (μs k).actor = some q
          · exact .inr (.inr ⟨Nat.le_succ_of_le hik,
              hk ▸ hdec k hik hact (hk.symm ▸ Nat.succ_pos n)⟩)
          · exact .inl ⟨Nat.le_succ_of_le hik,
              (congrArg f (step_actor_frame (hexec k) hact).1).trans hk⟩
        · obtain ⟨k₀, hk₀, hact₀⟩ := hfair q k fun j hj =>
            hrem j (hall j hj).1.1
              ((show f ((ss j).phase q) = n + 1 from (hall j hj).1.2).symm ▸ Nat.succ_pos n)
          obtain ⟨⟨hik₀, hfk₀⟩, _⟩ := hall k₀ hk₀
          change f ((ss k₀).phase q) = n + 1 at hfk₀
          exact ⟨k₀, hk₀, .inr ⟨Nat.le_succ_of_le hik₀,
            hfk₀ ▸ hdec k₀ hik₀ hact₀ (hfk₀.symm ▸ Nat.succ_pos n)⟩⟩) i (Nat.le_refl i)

private theorem exists_nonBakeryMeasure_zero [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs)
    (hfair : BakeryState.WeakFair ss μs)
    {q : P} {i : ℕ} (hnf : ∀ k ≥ i, μs k ≠ .fail q) :
    ∃ k ≥ i, nonBakeryMeasure ((ss k).phase q) = 0 :=
  exists_measure_zero hexec hfair nonBakeryMeasure
    (fun k hk hact hpos => nonBakeryMeasure_step_lt (hexec k) hact (hnf k hk) hpos)
    fun _ _ => phase_ne_remainder_of_nonBakeryMeasure_pos

private theorem isTrying_step_of_not_cs [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p : P}
    (htr : bakeryStep? s μ = some s') (hnf : μ ≠ .fail p)
    (htry : s.isTrying p) (hncs : ¬ s'.inCS p) :
    s'.isTrying p := by
  by_cases hact : μ.actor = some p
  · cases bakeryActorStep_of_step htr hact <;>
      grind [BakeryState.isTrying, BakeryState.inDoorway, BakeryState.inWaiting,
        BakeryState.inCS, BakeryPhase.isDoorway, BakeryPhase.isWaiting]
  · unfold BakeryState.isTrying BakeryState.inDoorway BakeryState.inWaiting at htry ⊢
    rwa [(step_actor_frame htr hact).1]

private theorem inWaiting_step_of_not_cs [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p : P}
    (htr : bakeryStep? s μ = some s') (hnf : μ ≠ .fail p)
    (hw : s.inWaiting p) (hncs : ¬ s'.inCS p) :
    s'.inWaiting p ∧ s'.number p = s.number p := by
  by_cases hact : μ.actor = some p
  · cases bakeryActorStep_of_step htr hact <;>
      grind [BakeryState.inWaiting, BakeryState.inCS, BakeryPhase.isWaiting]
  · obtain ⟨hph, _, hnum⟩ := step_actor_frame htr hact
    unfold BakeryState.inWaiting at hw ⊢
    rw [hph]
    exact ⟨hw, hnum⟩

private theorem beforeDoorwayScan_of_exit_bakery [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {q : P}
    (htr : bakeryStep? s μ = some s') (hnf : μ ≠ .fail q)
    (hbak : s.inBakery q) (hnbak : ¬ s'.inBakery q) :
    s'.beforeDoorwayScan q := by
  by_cases hact : μ.actor = some q
  · cases bakeryActorStep_of_step htr hact <;>
      grind [BakeryState.inBakery, BakeryState.inWaiting, BakeryState.inCS,
        BakeryState.beforeDoorwayScan, BakeryPhase.isWaiting, BakeryPhase.isBeforeDoorwayScan]
  · exact absurd ((inBakery_congr (step_actor_frame htr hact).1).mpr hbak) hnbak

private theorem step_cs_stays_of_inBakery [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {q : P}
    (htr : bakeryStep? s μ = some s') (hnf : μ ≠ .fail q)
    (hcs : s.phase q = .cs) (hbak' : s'.inBakery q) : s'.phase q = .cs ∧ μ.actor ≠ some q := by
  by_cases hact : μ.actor = some q
  · cases bakeryActorStep_of_step htr hact <;>
      grind [BakeryState.inBakery, BakeryState.inWaiting, BakeryState.inCS, BakeryPhase.isWaiting]
  · exact ⟨(step_actor_frame htr hact).1.trans hcs, hact⟩

private theorem step_clean_reset_fail [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {r : P}
    (htr : bakeryStep? s μ = some s') (hnf_act : μ ≠ .fail r)
    (hncs : ¬ s.inCS r)
    (hcl : s.phase r ≠ .failed ∧ s.phase r ≠ .writeNumberZero) :
    s'.phase r ≠ .failed ∧ s'.phase r ≠ .writeNumberZero := by
  by_cases hact : μ.actor = some r
  · cases bakeryActorStep_of_step htr hact <;> grind [BakeryState.inCS]
  · rw [(step_actor_frame htr hact).1]
    exact hcl

private theorem step_not_rem_of_clean [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {r : P}
    (htr : bakeryStep? s μ = some s') (hnf_act : μ ≠ .fail r)
    (hcl : s.phase r ≠ .failed ∧ s.phase r ≠ .writeNumberZero)
    (hnrem : s.phase r ≠ .remainder) :
    s'.phase r ≠ .remainder := by
  by_cases hact : μ.actor = some r
  · cases bakeryActorStep_of_step htr hact <;> grind
  · rw [(step_actor_frame htr hact).1]
    exact hnrem

private theorem phase_rem_or_waiting_of_clean {s : BakeryState P} {r : P}
    (hndw : ¬ s.inDoorway r) (hncs : ¬ s.inCS r)
    (hcl : s.phase r ≠ .failed ∧ s.phase r ≠ .writeNumberZero) :
    s.phase r = .remainder ∨ s.inWaiting r := by
  cases hph : s.phase r <;>
    simp [BakeryState.inDoorway, BakeryPhase.isDoorway, BakeryState.inCS,
      BakeryState.inWaiting, BakeryPhase.isWaiting, hph] at hndw hncs hcl ⊢

private theorem exists_forall_ge_of_forall_exists [Finite P] {Q : P → ℕ → Prop} {t₀ : ℕ}
    (h : ∀ r : P, ∃ u, ∀ k ≥ u, Q r k) :
    ∃ t ≥ t₀, ∀ k ≥ t, ∀ r : P, Q r k := by
  have := Fintype.ofFinite P
  choose f hf using h
  exact ⟨Finset.univ.sup f ⊔ t₀, le_sup_right, fun k hk r =>
    hf r k (((Finset.le_sup (Finset.mem_univ r)).trans le_sup_left).trans hk)⟩

private theorem inWaiting_stays_of_no_cs [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs) {r : P} {t : ℕ}
    (hnf : ∀ k ≥ t, μs k ≠ .fail r) (hncs : ∀ k ≥ t, ¬ (ss (k + 1)).inCS r)
    (hw : (ss t).inWaiting r) :
    ∀ k ≥ t, (ss k).inWaiting r ∧ (ss k).number r = (ss t).number r :=
  fun k hk => Nat.le_induction ⟨hw, rfl⟩ (fun m hm ih =>
    have h := inWaiting_step_of_not_cs (hexec m) (hnf m hm) ih.1 (hncs m hm)
    ⟨h.1, h.2.trans ih.2⟩) k hk

private theorem exists_inWaiting_of_no_rem_no_cs [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs) (hfair : BakeryState.WeakFair ss μs)
    {r : P} {i : ℕ} (hnf : ∀ k ≥ i, μs k ≠ .fail r)
    (hnrem : ∀ k ≥ i, (ss k).phase r ≠ .remainder)
    (hncs : ∀ k ≥ i, ¬ (ss k).inCS r) :
    ∃ u ≥ i, (ss u).inWaiting r :=
  (exists_nonBakeryMeasure_zero hexec hfair hnf).imp fun u ⟨hu, h0⟩ =>
    ⟨hu, ((nonBakeryMeasure_eq_zero_iff.mp h0).resolve_left (hnrem u hu)).resolve_right
      (hncs u hu)⟩

private theorem exists_forall_eq_of_antitone_finset
    {f : ℕ → Finset P} {t₁ : ℕ} (hanti : ∀ k ≥ t₁, f (k + 1) ⊆ f k) :
    ∃ t ≥ t₁, ∀ k ≥ t, f k = f t := by
  suffices ∀ c t₁, (∀ k ≥ t₁, f (k + 1) ⊆ f k) → (f t₁).card = c →
      ∃ t ≥ t₁, ∀ k ≥ t, f k = f t from this _ t₁ hanti rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro t₁ hanti hc
    by_cases hall : ∀ k ≥ t₁, f k = f t₁
    · exact ⟨t₁, le_rfl, hall⟩
    push Not at hall
    obtain ⟨k₀, hk₀, hne⟩ := hall
    have hsub : f k₀ ⊆ f t₁ :=
      Nat.le_induction (Finset.Subset.refl _) (fun k hk ihk => (hanti k hk).trans ihk) k₀ hk₀
    obtain ⟨t, ht, hstab⟩ := ih _ (hc ▸ Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)) k₀ (fun k hk => hanti k (by omega)) rfl
    exact ⟨t, by omega, hstab⟩

/-! ### Waiting-loop drain measure and stabilization stages -/

private def waitMeasure [Fintype P] [DecidableEq P] : BakeryPhase P → ℕ
  | .waitL2 checked _ => 2 * (Finset.univ \ checked).card
  | .waitL3 checked _ => 2 * (Finset.univ \ checked).card - 1
  | _ => 0

private theorem waitMeasure_pos_of_inWaiting [Fintype P] [LinearOrder P]
    {s : BakeryState P} {q : P} (hl : LocalInv s q) (hw : s.inWaiting q) :
    0 < waitMeasure (s.phase q) := by
  cases hph : s.phase q with
  | waitL2 checked target | waitL3 checked target =>
    simp only [LocalInv, hph] at hl
    have := sdiff_insert_card_lt hl.2.2
    simp only [waitMeasure]
    omega
  | _ => simp [BakeryState.inWaiting, BakeryPhase.isWaiting, hph] at hw

private theorem waitMeasure_step_lt_of_quiescent [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {q : P}
    (hl : ∀ r, LocalInv s r)
    (htr : bakeryStep? s μ = some s') (hact : μ.actor = some q) (hnf : μ ≠ .fail q)
    (hw : s.inWaiting q)
    (hquiesce : ∀ r, s.phase r = .remainder ∨ s.inWaiting r)
    (hmin : ∀ r, s.inWaiting r → r ≠ q → s.ticket q < s.ticket r) :
    waitMeasure (s'.phase q) < waitMeasure (s.phase q) := by
  cases bakeryActorStep_of_step htr hact with
  | pollChSpin _ _ target hph hsafe =>
    have hlt := hl target
    rcases hquiesce target with h | h
    · simp_all [LocalInv, BakeryState.SafeReadChoosing, BakeryState.isWritingChoosing]
    · simp [BakeryState.SafeReadChoosing, isWritingChoosing_false_of_inWaiting h,
        localInv_choosing_false_of_inWaiting hlt h] at hsafe
  | pollChPass _ checked target hph | pollNumNext _ _ checked target _ hph
  | pollNumCS _ _ checked target hph =>
    have hlq := hl q
    simp only [LocalInv, hph] at hlq
    have := sdiff_insert_card_lt hlq.2.2
    simp only [Function.update_self, hph, waitMeasure]
    omega
  | pollNumSpin _ val _ target _ hsafe hspin =>
    rcases hquiesce target with ht_rem | ht_w
    · have hlt := hl target
      simp only [LocalInv, BakeryState.SafeReadNumber, BakeryState.isWritingNumber, ht_rem,
        Bool.false_eq_true, false_or] at hlt hsafe
      exact absurd (hsafe ▸ hlt.2) hspin.1
    · have hnwr := isWritingNumber_false_of_inBakery (BakeryState.inBakery_of_inWaiting ht_w)
      simp only [BakeryState.SafeReadNumber, hnwr, Bool.false_eq_true, false_or] at hsafe
      subst hsafe
      rcases eq_or_ne target q with rfl | hne
      · exact (lt_irrefl _ hspin.2).elim
      · exact (lt_asymm hspin.2 (hmin target ht_w hne)).elim
  | fail => exact absurd rfl hnf
  | _ => grind [BakeryState.inWaiting, BakeryPhase.isWaiting]

/-- Once `p` stays waiting from `t₀ ≥ N` onward with constant number, every process eventually
finishes any in-progress doorway or recovery so that subsequent entries respect `doorwayAfter`. -/
private theorem exists_doorwayAfter_all [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs)
    (hfair : BakeryState.WeakFair ss μs)
    {N t₀ : ℕ} (hbound : BakeryAction.NoFailAfter μs N) (ht₀ : N ≤ t₀)
    {p : P} (hw_p : ∀ k ≥ t₀, (ss k).inWaiting p ∧ (ss k).number p = (ss t₀).number p) :
    ∃ t₁ ≥ t₀, ∀ k ≥ t₁, ∀ q,
      ((ss k).inBakery q ∧ (ss (k + 1)).inBakery q) ∨
        doorwayAfter ((ss t₀).number p) p q (ss (k + 1)) := by
  refine exists_forall_ge_of_forall_exists fun q => ?_
  obtain ⟨u, hu_ge, h0⟩ := exists_nonBakeryMeasure_zero hexec hfair (q := q) (i := t₀)
    fun k hk => hbound k (by omega) q
  have hstep_da {m : ℕ} (hm : u ≤ m)
      (ih : (ss m).inBakery q ∨ doorwayAfter ((ss t₀).number p) p q (ss m)) :
      ((ss m).inBakery q ∧ (ss (m + 1)).inBakery q) ∨
        doorwayAfter ((ss t₀).number p) p q (ss (m + 1)) :=
    ih.elim
      (fun hbak => if hnext : (ss (m + 1)).inBakery q then Or.inl ⟨hbak, hnext⟩
        else Or.inr (doorwayAfter_of_beforeDoorwayScan (beforeDoorwayScan_of_exit_bakery
          (hexec m) (hbound m (by omega) q) hbak hnext)))
      fun hda => (hw_p (m + 1) (by omega)).2 ▸ Or.inr (doorwayAfter_step (hexec m)
        (.inl (hw_p m (by omega)).1) ((hw_p m (by omega)).2.symm ▸ hda))
  have hinv : ∀ k ≥ u, (ss k).inBakery q ∨ doorwayAfter ((ss t₀).number p) p q (ss k) :=
    fun k hk => Nat.le_induction
      ((nonBakeryMeasure_eq_zero_iff.mp h0).symm.imp_right fun hrem =>
        doorwayAfter_of_beforeDoorwayScan (BakeryState.beforeDoorwayScan_of_remainder hrem))
      (fun m hm ih => (hstep_da hm ih).imp_left And.right) k hk
  exact ⟨u, fun k hk => hstep_da hk (hinv k hk)⟩

/-- Bounded-ticket stabilization: once no new process can enter the bakery with ticket `≤ T_p`, the
set of such bakery processes stabilizes and its minimum-ticket member `q_star` remains permanently
waiting, blocking every process from entering `CriticalSection`. -/
private theorem exists_min_waiter_no_cs [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hreach_all : ∀ k, (ss k).Reachable)
    (hexec : (bakeryLTS P).OmegaExecution ss μs)
    (hfair : BakeryState.WeakFair ss μs)
    {N t₀ t₁ : ℕ} (hbound : BakeryAction.NoFailAfter μs N) (ht₀ : N ≤ t₀) (ht₁ : t₀ ≤ t₁)
    {p : P} (hw_p : ∀ k ≥ t₀, (ss k).inWaiting p ∧ (ss k).number p = (ss t₀).number p)
    (hda_all : ∀ k ≥ t₁, ∀ q,
      ((ss k).inBakery q ∧ (ss (k + 1)).inBakery q) ∨
        doorwayAfter ((ss t₀).number p) p q (ss (k + 1))) :
    ∃ t_s ≥ t₁, ∃ q_star,
      (∀ k ≥ t_s, (ss k).inWaiting q_star) ∧
      (∀ k ≥ t_s, ∀ r, (ss k).inBakery r → r ≠ q_star → (ss k).ticket q_star < (ss k).ticket r) ∧
      (∀ k ≥ t_s, ∀ r, ¬ (ss k).inCS r) := by
  let T_p := (ss t₀).ticket p
  let B : ℕ → Finset P := fun k =>
    Finset.univ.filter (fun q => (ss k).inBakery q ∧ (ss k).ticket q ≤ T_p)
  have hB_anti : ∀ k ≥ t₁, B (k + 1) ⊆ B k := fun k hk q hq_mem => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq_mem ⊢
    rcases hda_all k hk q with ⟨hq_bak0, _⟩ | hda1
    · exact ⟨hq_bak0, by
        simpa [BakeryState.ticket, inBakery_number_preserved (hexec k) hq_bak0] using hq_mem.2⟩
    · exact absurd hq_mem.2 (not_le_of_gt ((BakeryState.ticket_lt_iff _ _ p q).mpr
        (Or.inl (hda1.2 (Or.inr hq_mem.1)))))
  obtain ⟨t_s, ht_s_ge, hB_stab⟩ := exists_forall_eq_of_antitone_finset hB_anti
  have hp_mem_Bs : p ∈ B t_s := by
    obtain ⟨hw_s, hnum_s⟩ := hw_p t_s (by omega)
    simp [B, T_p, BakeryState.ticket, hnum_s, BakeryState.inBakery_of_inWaiting hw_s]
  let tickets_Bs := (B t_s).image (fun q => (ss t_s).ticket q)
  obtain ⟨q_star, hq_star_mem, hq_star_min_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem tickets_Bs ⟨_, Finset.mem_image_of_mem _ hp_mem_Bs⟩)
  have hB_bak : ∀ r ∈ B t_s, ∀ k ≥ t_s,
      (ss k).inBakery r ∧ (ss k).number r = (ss t_s).number r := fun r hr_mem k hk =>
    Nat.le_induction ⟨(Finset.mem_filter.mp hr_mem).2.1, rfl⟩ (fun m hm ihm =>
      have hbak1 := (Finset.mem_filter.mp (hB_stab (m + 1) (Nat.le_succ_of_le hm) ▸ hr_mem)).2.1
      ⟨hbak1, (inBakery_number_preserved (hexec m) ihm.1).trans ihm.2⟩) k hk
  have hq_star_bak : ∀ k ≥ t_s, (ss k).inBakery q_star :=
    fun k hk => (hB_bak q_star hq_star_mem k hk).1
  have hq_star_wait : ∀ k ≥ t_s, (ss k).inWaiting q_star := fun k hk =>
    (hq_star_bak k hk).resolve_right fun hcs => by
      have hstay_cs : ∀ j ≥ k, (ss j).phase q_star = .cs := fun j hj =>
        Nat.le_induction hcs (fun j hj ih => (step_cs_stays_of_inBakery (hexec j)
          (hbound j (by omega) q_star) ih (hq_star_bak (j + 1) (by omega))).1) j hj
      obtain ⟨m, hm_ge, hact_m⟩ := hfair q_star k (fun j hj => by simp [hstay_cs j hj])
      exact (step_cs_stays_of_inBakery (hexec m) (hbound m (by omega) q_star)
        (hstay_cs m hm_ge) (hq_star_bak (m + 1) (by omega))).2 hact_m
  have hq_star_min : ∀ k ≥ t_s, ∀ r, (ss k).inBakery r → r ≠ q_star →
      (ss k).ticket q_star < (ss k).ticket r := by
    intro k hk r hr_bak hr_ne
    have htk : ∀ r ∈ B t_s, (ss k).ticket r = (ss t_s).ticket r := fun r hr => by
      simp [BakeryState.ticket, (hB_bak r hr k hk).2]
    rw [htk _ hq_star_mem]
    by_cases hr_le : (ss k).ticket r ≤ T_p
    · have hr_mem_Bs : r ∈ B t_s :=
        hB_stab k hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_bak, hr_le⟩
      rw [htk _ hr_mem_Bs]
      exact lt_of_le_of_ne
        (hq_star_min_eq ▸ Finset.min'_le tickets_Bs _ (Finset.mem_image_of_mem _ hr_mem_Bs))
        fun heq => hr_ne (Prod.ext_iff.mp (ofLex_inj.mpr heq)).2.symm
    · exact lt_of_le_of_lt (Finset.mem_filter.mp hq_star_mem).2.2 (not_le.mp hr_le)
  refine ⟨t_s, ht_s_ge, q_star, hq_star_wait, hq_star_min, fun k hk r hr_cs => ?_⟩
  rcases eq_or_ne r q_star with rfl | hr_ne
  · rw [BakeryState.inCS] at hr_cs
    simpa [BakeryState.inWaiting, BakeryPhase.isWaiting, hr_cs] using hq_star_wait k hk
  · exact lt_asymm (bakery_cs_lt (hreach_all k) hr_cs (hq_star_bak k hk) hr_ne)
      (hq_star_min k hk r (.inr hr_cs) hr_ne)

/-- Global doorway and recovery quiescence: once failures have ceased and no process enters
`CriticalSection` from `t_s` onward, all `.failed`, `.writeNumberZero`, and doorway phases drain
by some `t₂ ≥ t_s`, leaving every process permanently in `.remainder ∨ inWaiting`. -/
private theorem exists_quiescent_after [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hexec : (bakeryLTS P).OmegaExecution ss μs)
    (hfair : BakeryState.WeakFair ss μs)
    {N t_s : ℕ} (hbound : BakeryAction.NoFailAfter μs N) (ht_s : N ≤ t_s)
    (hno_cs_after : ∀ k ≥ t_s, ∀ r, ¬ (ss k).inCS r) :
    ∃ t₂ ≥ t_s, ∀ k ≥ t₂, ∀ r, (ss k).phase r = .remainder ∨ (ss k).inWaiting r := by
  obtain ⟨t_A, ht_A_ge, hclean_after_tA⟩ :=
    exists_forall_ge_of_forall_exists (t₀ := t_s)
      (Q := fun r k => (ss k).phase r ≠ .failed ∧ (ss k).phase r ≠ .writeNumberZero) fun r =>
      (exists_nonBakeryMeasure_zero hexec hfair (q := r) (i := t_s)
        fun k hk => hbound k (by omega) r).imp fun u ⟨hu_ge, hu_zero⟩ =>
        fun k hk => Nat.le_induction
          (by cases hph : (ss u).phase r <;> simp [nonBakeryMeasure, hph] at hu_zero ⊢)
          (fun m hm ihm => step_clean_reset_fail (hexec m) (hbound m (by omega) r)
            (hno_cs_after m (by omega) r) ihm) k hk
  obtain ⟨t₂, ht₂_ge, hquiesce_all⟩ :=
    exists_forall_ge_of_forall_exists (t₀ := t_A)
      (Q := fun r k => (ss k).phase r = .remainder ∨ (ss k).inWaiting r) fun r => by
      by_cases h_ever_dw : ∃ m ≥ t_A, (ss m).inDoorway r
      · obtain ⟨m, hm_ge, hdw_m⟩ := h_ever_dw
        have hnot_rem : ∀ j ≥ m, (ss j).phase r ≠ .remainder := fun j hj =>
          Nat.le_induction
            (fun hrem => by simp [BakeryState.inDoorway, BakeryPhase.isDoorway, hrem] at hdw_m)
            (fun l hml ihl => step_not_rem_of_clean (hexec l) (hbound l (by omega) r)
              (hclean_after_tA l (by omega) r) ihl) j hj
        obtain ⟨w, hw_ge, hw_w⟩ := exists_inWaiting_of_no_rem_no_cs hexec hfair
          (fun k hk => hbound k (by omega) r) hnot_rem (fun k hk => hno_cs_after k (by omega) r)
        exact ⟨w, fun k hk => Or.inr (inWaiting_stays_of_no_cs hexec
          (fun l hl => hbound l (by omega) r) (fun l hl => hno_cs_after (l + 1) (by omega) r)
          hw_w k hk).1⟩
      · push Not at h_ever_dw
        exact ⟨t_A, fun k hk => phase_rem_or_waiting_of_clean
          (h_ever_dw k hk) (hno_cs_after k (by omega) r) (hclean_after_tA k hk r)⟩
  exact ⟨t₂, by omega, hquiesce_all⟩

/-- **Per-Process Starvation Freedom** (weak-fairness corollary following [Lamport1974],
Assertion 3, p. 455): in any infinite execution from a reachable state under weak per-process step
fairness (`BakeryState.WeakFair`, under which processes in `CriticalSection` eventually exit and
in-progress writes/recoveries complete) and bounded total failures (`BakeryAction.NoFailAfter`),
every trying process `p` that never fails (`∀ k, μs k ≠ .fail p`) eventually enters
`CriticalSection`.

Whereas Assertion 3 in [Lamport1974] (p. 455) states bounded-failure progress for *some* process in
the bakery, this theorem formalizes the ensuing per-process lockout-freedom consequence under
explicit weak step fairness and `p`'s no-failure premise. -/
theorem bakery_starvationFree [Fintype P] [LinearOrder P]
    {ss : ωSequence (BakeryState P)} {μs : ωSequence (BakeryAction P)}
    (hreach : (ss 0).Reachable)
    (hexec : (bakeryLTS P).OmegaExecution ss μs)
    (hfair : BakeryState.WeakFair ss μs)
    {N : ℕ} (hbound : BakeryAction.NoFailAfter μs N)
    {p : P} (hp_nofail : ∀ k, μs k ≠ .fail p)
    (htry : (ss 0).isTrying p) :
    ∃ k, (ss k).inCS p := by
  by_contra! hno_cs
  have hreach_all : ∀ k, (ss k).Reachable := fun k =>
    hreach.mTr (hexec.extract_mTr (Nat.zero_le k))
  have htry_all : ∀ k, (ss k).isTrying p := fun k => Nat.rec htry
    (fun k ih => isTrying_step_of_not_cs (hexec k) (hp_nofail k) ih (hno_cs (k + 1))) k
  obtain ⟨t₀, ht₀_ge, hw_t₀⟩ := exists_inWaiting_of_no_rem_no_cs hexec hfair (r := p) (i := N)
    (fun k _ => hp_nofail k)
    (fun k _ hrem => by
      simpa [BakeryState.isTrying, BakeryState.inDoorway, BakeryState.inWaiting,
        BakeryPhase.isDoorway, BakeryPhase.isWaiting, hrem] using htry_all k)
    (fun k _ => hno_cs k)
  have hw_p := inWaiting_stays_of_no_cs hexec (fun k _ => hp_nofail k) (fun k _ => hno_cs (k + 1))
    hw_t₀
  obtain ⟨t₁, ht₁_ge, hda_all⟩ := exists_doorwayAfter_all hexec hfair hbound ht₀_ge hw_p
  obtain ⟨t_s, ht_s_ge, q_star, hq_star_wait, hq_star_min, hno_cs_after⟩ :=
    exists_min_waiter_no_cs hreach_all hexec hfair hbound ht₀_ge ht₁_ge hw_p hda_all
  obtain ⟨t₂, ht₂_ge, hquiesce_all⟩ :=
    exists_quiescent_after hexec hfair hbound (by omega) hno_cs_after
  obtain ⟨k, hk, hk_zero⟩ := exists_measure_zero hexec hfair (q := q_star) (i := t₂) waitMeasure
    (fun j hj hact _ => waitMeasure_step_lt_of_quiescent (hreach_all j).localInv
      (hexec j) hact (hbound j (by omega) q_star) (hq_star_wait j (by omega)) (hquiesce_all j hj)
      fun r hr_w hr_ne => hq_star_min j (by omega) r
        (BakeryState.inBakery_of_inWaiting hr_w) hr_ne)
    fun _ _ hpos hrem => by simp [hrem, waitMeasure] at hpos
  exact (waitMeasure_pos_of_inWaiting ((hreach_all k).localInv q_star)
    (hq_star_wait k (by omega))).ne' hk_zero

end Cslib.Distributed.MutualExclusion
