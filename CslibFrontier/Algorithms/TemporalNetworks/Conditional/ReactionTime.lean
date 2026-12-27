/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Checker
public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Game
public import Mathlib.Algebra.Order.Archimedean.Defs
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Horizon
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Rounding
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Conditional temporal networks with a reaction time

Suppose that whoever executes a conditional network can only use an observation some time after it
is made. Then a strategy is *dynamic with the reaction time `ε`* if every decision only depends on
what has been observed at least `ε` earlier. This is no harder to decide than dynamic consistency.
Replace every observation by a time-point that comes exactly `ε` after it, and assume that these
can be used at once. The new network is dynamically consistent exactly if the old one has a strategy
with the reaction time `ε`.

If all bounds are integers, an arbitrarily short reaction time is also a fixed one: there is a
strategy that only uses an observation later exactly if there is one with a reaction time of
`1 / (2 ^ k * n)`, for `n` time-points and `k` propositions.

## Proof

From left to right, the time-points of the old network keep their times. For the converse, the new
observations get the times they have to have. Those at one time also need an order, and any fixed
one works (`CSTN.exists_isDynamic_of_onlyUsesPast`).

For integer bounds, long gaps are shortened first (`CSTN.squeeze`). Then the finitely many times are
rounded to multiples of the reaction time (`exists_isRounding`). This keeps their order and all
constraints.

## Relation to the source

The reduction is Definition 7, Theorem 14 and Theorem 24 of
[HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon]. The source leaves out the proof of
Theorem 24. The last result is Theorem 2 of [CairoCominRizzi2016][CairoCominRizzi2016], which quotes
it from earlier work. They differ as follows.

* As in `CSTN`, there is one bound for two time-points and a label, no time is before that of
  `zero`, and a strategy ends within some horizon. The new network can need a horizon that is `ε`
  later.
* Times lie in any linearly ordered commutative group, and in Theorem 2 in any linearly
  ordered field. Both sources have real numbers.
* Several propositions can share an observation.
* `delay` has the constraints for the new observations under every label, instead of under the empty
  one. That is the same.
* Where an observation is used strictly later, "the same history" is written as "the scenarios
  agree on what the first one has observed" (`OnlyUsesPast`). For finitely many time-points this is
  equivalent.
* [CairoCominRizzi2016][CairoCominRizzi2016] defines the reaction time by an inequality for every
  two scenarios (Definition 13), and has labels on time-points. Here the definition is that of
  [HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon], Definition 16. For finite networks
  without such labels they are equivalent.
* In Theorem 2, `zero` is one of the `n` time-points. The source has no time-point that is fixed at
  `0` and comes first, so a network without one needs another time-point here, which counts in `n`.
* Theorem 27 of [HunsbergerPosenato2018Epsilon][HunsbergerPosenato2018Epsilon], on rules for a
  network with a reaction time, is not here. The rules are applied to the new network instead.

## Main definitions

* `CSTN.IsDelayedDynamic`, `CSTN.IsDelayedConsistent`: strategies with a reaction time.
* `CSTN.delay`: the network with later observations.
* `CSTN.isConsistentWithDelay`: a program that decides whether there is a strategy.

## Main results

* `CSTN.delay_iff`: a reaction time can be replaced by later observations.
* `CSTN.delay_onlyUsesPast_iff`: the same for a reaction time of more than `ε`.
* `CSTN.exists_isDelayedConsistent_iff`: the rules of `Conditional.Propagation` decide whether there
  is a strategy.
* `CSTN.isConsistentWithDelay_iff_scale`: the program is correct.
* `CSTN.exists_onlyUsesPast_iff`: with integer bounds, arbitrarily short reaction times are no
  better than a certain fixed one.
* `CSTN.IsDelayedConsistent.mono`: a shorter reaction time does no harm.

## References

* [Hunsberger and Posenato, *Reducing ε-DC Checking for Conditional Simple Temporal Networks to DC
  Checking*][HunsbergerPosenato2018Epsilon]
* [Cairo, Comin and Rizzi, *Instantaneous Reaction-Time in Dynamic-Consistency Checking of
  Conditional Simple Temporal Networks*][CairoCominRizzi2016], Theorem 2
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {V P G : Type*}

/-- What has been observed at least `ε` before the time `t`. -/
@[expose] def delayedHistory [Add G] [LE G] (N : CSTN V P G) (ε : G) (σ : Strategy V P G) (t : G)
    (s : P → Bool) : Set (P × Bool) :=
  {q | q.2 = s q.1 ∧ σ.time s (N.obs q.1) + ε ≤ t}

/-- The strategy needs the time `ε` to react: if another scenario has the same observations at least
`ε` before `x` is executed, `x` is executed there at the same time. The order of the observations
plays no role. This is meant for `0 < ε`: otherwise the time of an observation could depend on its
own result. -/
@[expose] def IsDelayedDynamic [Add G] [LE G] (N : CSTN V P G) (ε : G) (σ : Strategy V P G) :
    Prop :=
  ∀ s₁ s₂ x, N.delayedHistory ε σ (σ.time s₁ x) s₁ = N.delayedHistory ε σ (σ.time s₁ x) s₂ →
    σ.time s₂ x = σ.time s₁ x

/-- There is a viable strategy that needs the time `ε` to react. -/
@[expose] def IsDelayedConsistent [Zero G] [Add G] [LE G] (N : CSTN V P G) (ε h : G) : Prop :=
  ∃ σ, N.IsViable h σ ∧ N.IsDelayedDynamic ε σ

/-- Every observation is replaced by a new one, which comes exactly `ε` later. -/
@[expose] def delay [DecidableEq V] [Neg G] (N : CSTN V P G) (ε : G) : CSTN (V ⊕ P) P G where
  zero := .inl N.zero
  obs := .inr
  con x y l := match x, y with
    | .inl i, .inl j => N.con i j l
    | .inl i, .inr p => if i = N.obs p then ε else ⊤
    | .inr p, .inl i => if i = N.obs p then ((-ε : G) : WithTop G) else ⊤
    | .inr _, .inr _ => ⊤

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {N : CSTN V P G}
  {σ : Strategy V P G} {ε h : G}

/-- With a positive reaction time, scenarios that agree on what the first one observes at least `ε`
before `t` have the same history there. -/
theorem IsDelayedDynamic.history_eq [Finite (Set.range N.obs)] (hε : 0 < ε)
    (hσ : N.IsDelayedDynamic ε σ)
    (s₁ s₂ : P → Bool) (t : G) (hs : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → s₂ p = s₁ p) :
    N.delayedHistory ε σ t s₁ = N.delayedHistory ε σ t s₂ := by
  have lt : ∀ {a : G}, a + ε ≤ t → a < t := (lt_add_of_pos_right _ hε).trans_le
  have h₁ : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → σ.time s₂ (N.obs p) = σ.time s₁ (N.obs p) :=
    fun p hp => hσ s₁ s₂ _ (history_eq hε hσ s₁ s₂ _ fun q hq => hs q (hq.trans (lt hp).le))
  have h₂ : ∀ p, σ.time s₂ (N.obs p) + ε ≤ t → σ.time s₁ (N.obs p) = σ.time s₂ (N.obs p) :=
    fun p hp => hσ s₂ s₁ _ (history_eq hε hσ s₁ s₂ _ fun q hq => hs q (hq.trans (lt hp).le)).symm
  ext ⟨p, b⟩
  constructor
  · rintro ⟨hb, hp⟩
    exact ⟨hb.trans (hs p hp).symm, (h₁ p hp).symm ▸ hp⟩
  · rintro ⟨hb, hp⟩
    have hp' : σ.time s₁ (N.obs p) + ε ≤ t := (h₂ p hp).symm ▸ hp
    exact ⟨hb.trans (hs p hp'), hp'⟩
termination_by
  (((Set.toFinite (Set.range N.obs)).image (σ.time s₁)).toFinset.filter (· < t)).card +
    (((Set.toFinite (Set.range N.obs)).image (σ.time s₂)).toFinset.filter (· < t)).card
decreasing_by
  · exact Nat.add_lt_add_of_lt_of_le
      (card_filter_lt_lt_card_filter_lt (by simp) (lt hp))
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans (lt hp)))
  · exact Nat.add_lt_add_of_le_of_lt
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans (lt hp)))
      (card_filter_lt_lt_card_filter_lt (by simp) (lt hp))

/-- Such scenarios execute the same up to `t`. -/
theorem IsDelayedDynamic.time_eq [Finite (Set.range N.obs)] (hε : 0 < ε)
    (hσ : N.IsDelayedDynamic ε σ)
    {s₁ s₂ : P → Bool} {t : G} (hs : ∀ p, σ.time s₁ (N.obs p) + ε ≤ t → s₂ p = s₁ p) {x : V}
    (hx : σ.time s₁ x ≤ t ∨ σ.time s₂ x ≤ t) : σ.time s₂ x = σ.time s₁ x := by
  have key : ∀ a ≤ t, N.delayedHistory ε σ a s₁ = N.delayedHistory ε σ a s₂ := fun a ha =>
    hσ.history_eq hε s₁ s₂ a fun p hp => hs p (hp.trans ha)
  exact hx.elim (fun h => hσ s₁ s₂ x (key _ h)) fun h => (hσ s₂ s₁ x (key _ h).symm).symm

section Delay
variable [DecidableEq V]

/-- The new observations come exactly `ε` after the old ones, and otherwise nothing changes. -/
private theorem delay_meets_iff {s : P → Bool} {t : V ⊕ P → G} :
    (∀ x y l, Sat s l → (t y : WithTop G) ≤ t x + (N.delay ε).con x y l) ↔
      (∀ i j l, Sat s l → (t (.inl j) : WithTop G) ≤ t (.inl i) + N.con i j l) ∧
      ∀ p, t (.inr p) = t (.inl (N.obs p)) + ε := by
  constructor
  · refine fun H => ⟨fun i j l => H (.inl i) (.inl j) l, fun p => le_antisymm ?_ ?_⟩
    · have := H (.inl (N.obs p)) (.inr p) (fun _ => none) nofun
      simpa [delay, ← WithTop.coe_add] using this
    · have := H (.inr p) (.inl (N.obs p)) (fun _ => none) nofun
      simp only [delay, ite_true, ← WithTop.coe_add, WithTop.coe_le_coe] at this
      rwa [← sub_eq_add_neg, le_sub_iff_add_le] at this
  · rintro ⟨H, hp⟩ (i | p) (j | q) l hl
    · exact H i j l hl
    · by_cases h : i = N.obs q <;> simp [delay, h, hp]
    · by_cases h : j = N.obs p
      · simp only [delay, h, ite_true, hp, ← WithTop.coe_add, add_neg_cancel_right, le_refl]
      · simp [delay, h]
    · simp [delay]

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem pos_inl (τ : Strategy (V ⊕ P) P G) (s : P → Bool) (x : V) :
    (N.delay ε).pos τ s (.inl x) = ⊤ := by
  simp [pos, delay]

private theorem IsViable.delay (hε : 0 ≤ ε) (hv : N.IsViable h σ) (o : (P → Bool) → P → ℕ) :
    (N.delay ε).IsViable (h + ε)
      ⟨fun s => Sum.elim (σ.time s) fun p => σ.time s (N.obs p) + ε, o⟩ := by
  refine ⟨hv.zero, ?_, ?_, fun s => delay_meets_iff.mpr ⟨hv.meets s, fun _ => rfl⟩⟩
  · rintro s (x | p)
    exacts [hv.nonneg s x, add_nonneg (hv.nonneg s _) hε]
  · rintro s (x | p)
    exacts [(hv.le s x).trans (le_add_of_nonneg_right hε), add_le_add_left (hv.le s _) ε]

private theorem IsViable.of_delay {τ : Strategy (V ⊕ P) P G} (hv : (N.delay ε).IsViable h τ) :
    N.IsViable h ⟨fun s x => τ.time s (.inl x), τ.order⟩ :=
  ⟨hv.zero, fun s _ => hv.nonneg s _, fun s _ => hv.le s _,
    fun s => (delay_meets_iff.mp (hv.meets s)).1⟩

/-- A strategy for the new network gives one for the old network. -/
theorem IsDynamicallyConsistent.of_delay (hc : (N.delay ε).IsDynamicallyConsistent h) :
    N.IsDelayedConsistent ε h := by
  obtain ⟨τ, hv, hd⟩ := hc
  have hm := fun s => delay_meets_iff.mp (hv.meets s)
  refine ⟨_, hv.of_delay, fun s₁ s₂ x hx => (hd.dynamic s₁ s₂ (.inl x) ?_).1⟩
  have hist : ∀ s t, (N.delay ε).history τ t ⊤ s =
      N.delayedHistory ε ⟨fun s x => τ.time s (.inl x), τ.order⟩ t s := fun s t => by
    ext q
    simp [history, Before, delayedHistory, ← (hm s).2, delay]
  rw [pos_inl, hist, hist]
  exact hx

/-- A strategy for the old network gives one for the new network. At one time, the observations come
first. -/
theorem IsDelayedConsistent.delay [Finite P] (hε : 0 < ε)
    (hc : N.IsDelayedConsistent ε h) : (N.delay ε).IsDynamicallyConsistent (h + ε) := by
  obtain ⟨σ, hv, hd⟩ := hc
  let τ : (P → Bool) → V ⊕ P → G ×ₗ ℕ := fun s =>
    Sum.elim (fun x => toLex (σ.time s x, 1)) fun p => toLex (σ.time s (N.obs p) + ε, 0)
  have hτ : OnlyUsesPast (N.delay ε).obs τ := by
    rintro s s' (x | r) hs
    · refine congrArg (fun a => toLex (a, 1)) (hd.time_eq hε (fun p hp => hs p ?_) (.inl le_rfl))
      exact Prod.Lex.toLex_lt_toLex.mpr (hp.lt_or_eq.imp id fun h => ⟨h, one_pos⟩)
    · refine congrArg (fun a => toLex (a + ε, 0))
        (hd.time_eq hε (fun p hp => hs p ?_) (.inl le_rfl))
      exact Prod.Lex.toLex_lt_toLex.mpr
        (.inl (add_lt_add_left ((lt_add_of_pos_right _ hε).trans_le hp) ε))
  obtain ⟨o, ho⟩ := exists_isDynamic_of_onlyUsesPast hτ
  have e : (fun s x => (ofLex (τ s x)).1) =
      fun s => Sum.elim (σ.time s) fun p => σ.time s (N.obs p) + ε := by
    funext s x
    cases x <;> rfl
  exact ⟨_, e ▸ hv.delay hε.le o, ho⟩

/-- **A reaction time can be replaced by instantaneous reaction to later observations.** -/
theorem delay_iff [Finite P] (hε : 0 < ε) :
    (∃ h, (N.delay ε).IsDynamicallyConsistent h) ↔ ∃ h, N.IsDelayedConsistent ε h :=
  ⟨fun ⟨h, hc⟩ => ⟨h, hc.of_delay⟩, fun ⟨_, hc⟩ => ⟨_, hc.delay hε⟩⟩

/-- The same if an observation can only be used after *more* than `ε`. In the new network it can
then only be used later. -/
theorem delay_onlyUsesPast_iff (hε : 0 ≤ ε) :
    (∃ h σ, (N.delay ε).IsViable h σ ∧ OnlyUsesPast (N.delay ε).obs σ.time) ↔
      ∃ h σ, N.IsViable h σ ∧ ∀ s s' x,
        (∀ p, σ.time s (N.obs p) + ε < σ.time s x → s' p = s p) → σ.time s' x = σ.time s x := by
  constructor
  · rintro ⟨h, τ, hv, hτ⟩
    refine ⟨h, _, hv.of_delay, fun s s' x hs => hτ s s' (.inl x) fun p hp => hs p ?_⟩
    exact ((delay_meets_iff.mp (hv.meets s)).2 p).symm.trans_lt hp
  · rintro ⟨h, σ, hv, hσ⟩
    refine ⟨_, _, hv.delay hε σ.order, ?_⟩
    rintro s s' (x | r) hs
    · exact hσ s s' x hs
    · exact congrArg (· + ε) (hσ s s' (N.obs r) fun p hp =>
        hs p (add_lt_add_left ((le_add_of_nonneg_right hε).trans_lt hp) ε))

/-- **The rules decide whether there is a strategy with a reaction time**: there is one exactly if
the rules of `Conditional.Propagation` give no contradiction for the new network. The times have to
be Archimedean and the horizon `H` long enough. -/
theorem exists_isDelayedConsistent_iff [Archimedean G] [Finite V] [Finite P] [DecidableEq P]
    {M H : G} (hε : 0 < ε) (hεM : ε ≤ M) (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l)
    (hH : (Nat.card V + Nat.card P - 1) • M ≤ H) :
    (∃ h, N.IsDelayedConsistent ε h) ↔ ¬ (N.delay ε).HasContradiction H := by
  rw [← delay_iff hε]
  refine exists_isDynamicallyConsistent_iff Sum.inr_injective (hε.le.trans hεM) ?_
    (by rwa [Nat.card_sum])
  rintro (i | p) (j | q) l <;> simp only [delay]
  · exact hw i j l
  · split_ifs
    · exact WithTop.coe_le_coe.mpr ((neg_nonpos.mpr (hε.le.trans hεM)).trans hε.le)
    · exact le_top
  · split_ifs
    · exact WithTop.coe_le_coe.mpr (neg_le_neg hεM)
    · exact le_top
  · exact le_top

end Delay

/-! ### A checker -/

section Checker
variable {n k : ℕ}

/-- Does a network with whole numbers as bounds have a viable strategy that needs the time `e` to
react? This is meant for `0 < e`. -/
def isConsistentWithDelay (N : CSTN (Fin n) (Fin k) ℤ) (e : ℤ) : Bool :=
  ((N.delay e).relabel finSumFinEquiv (.refl _)).isConsistent

omit [IsOrderedAddMonoid G] [LinearOrder G] in
private theorem delay_scale [DecidableEq V] (N : CSTN V P ℤ) (e : ℤ) (g : G) :
    (N.delay e).scale g = (N.scale g).delay (e • g) := by
  simp only [delay, scale, CSTN.mk.injEq, true_and]
  funext x y l
  rcases x with i | p <;> rcases y with j | q <;>
    simp only [apply_ite (WithTop.map fun z : ℤ => z • g), WithTop.map_coe, WithTop.map_top,
      neg_zsmul] <;>
    congr!

/-- **The program is correct** for times in any linearly ordered commutative group, if the bounds
and the reaction time are multiples of one positive `g`. -/
theorem isConsistentWithDelay_iff_scale {N : CSTN (Fin n) (Fin k) ℤ} {e : ℤ} {g : G} (he : 0 < e)
    (hg : 0 < g) :
    N.isConsistentWithDelay e = true ↔ ∃ h, (N.scale g).IsDelayedConsistent (e • g) h := by
  rw [isConsistentWithDelay, isConsistent_iff_scale
    (finSumFinEquiv.injective.comp Sum.inr_injective) hg, ← delay_iff (zsmul_pos hg he),
    ← delay_scale]
  exact exists_congr fun h => isDynamicallyConsistent_relabel_iff (N := (N.delay e).scale g)

end Checker

/-! ### Arbitrarily short reaction times -/

/-- With a positive reaction time, an observation is only used later. -/
theorem IsDelayedDynamic.onlyUsesPast [Finite (Set.range N.obs)] (hε : 0 < ε)
    (hσ : N.IsDelayedDynamic ε σ) :
    OnlyUsesPast N.obs σ.time := fun _ _ _ hs =>
  hσ.time_eq hε (fun p hp => hs p ((lt_add_of_pos_right _ hε).trans_le hp)) (.inl le_rfl)

/-- A strategy with a long reaction time is also one with a shorter one. -/
theorem IsDelayedConsistent.mono [Finite (Set.range N.obs)] {δ : G} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hc : N.IsDelayedConsistent ε h) : N.IsDelayedConsistent δ h := by
  obtain ⟨σ, hv, hσ⟩ := hc
  exact ⟨σ, hv, fun s₁ _ _ he => hσ.time_eq hε (fun p hp => ((Set.ext_iff.mp he (p, s₁ p)).mp
    ⟨rfl, (add_le_add_right hδ _).trans hp⟩).1.symm) (.inl le_rfl)⟩

/-- Squeezing every scenario of a strategy keeps it viable. -/
private theorem IsViable.squeeze [Fintype V] [DecidableEq G] {M : G} (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l)
    (hv : N.IsViable h σ) : N.IsViable ((Fintype.card V - 1) • M)
      ⟨fun s x => CSTN.squeeze M (Finset.univ.image (σ.time s)) (σ.time s x), σ.order⟩ := by
  have hT : ∀ s x, σ.time s x ∈ Finset.univ.image (σ.time s) := fun s x =>
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨fun s => squeeze_eq_zero ?_, fun s x => squeeze_nonneg hM (hT s x),
    fun s x => squeeze_le_nsmul hM (hT s x) Finset.card_image_le,
    fun s x y l hl => squeeze_le_add hM (hT s x) (hT s y) (hw x y l) (hv.meets s x y l hl)⟩
  simp only [Finset.mem_image]
  rintro _ ⟨x, -, rfl⟩
  exact (hv.zero s).trans_le (hv.nonneg s x)

/-- Squeezing a strategy that only uses observations later gives one that still does, with a horizon
that depends on the network. -/
private theorem IsViable.exists_onlyUsesPast [Fintype V] [Finite P] {M : G} (hM : 0 < M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hv : N.IsViable h σ)
    (hσ : OnlyUsesPast N.obs σ.time) :
    ∃ τ, N.IsViable ((Fintype.card V - 1) • M) τ ∧ OnlyUsesPast N.obs τ.time := by
  classical
  refine ⟨_, hv.squeeze hM.le hw, fun s s' x hs => ?_⟩
  have hs' : ∀ p, σ.time s (N.obs p) < σ.time s x → s' p = s p := fun p hp =>
    hs p (squeeze_lt_squeeze hM (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hp)
  have key := fun y => hσ.eq_of_le hs' (x := y)
  change CSTN.squeeze M _ (σ.time s' x) = CSTN.squeeze M _ (σ.time s x)
  rw [key x (.inl le_rfl)]
  refine squeeze_congr fun a ha => ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (key y (.inr ha.le)).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, key y (.inl ha.le)⟩

/-- Finitely many integer bounds are not below some `-M`. -/
private theorem exists_neg_le_scale (K : Type*) [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite V] [Finite P] (N : CSTN V P ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∀ x y l, ((-(M : K) : K) : WithTop K) ≤ (N.scale (1 : K)).con x y l := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun q : V × V × (P → Option Bool) =>
    N.con q.1 q.2.1 q.2.2).bddBelow
  refine ⟨(b.untopD 0).natAbs + 1, Nat.succ_pos _, fun x y l => ?_⟩
  have h1 : b ≤ N.con x y l := hb ⟨(x, y, l), rfl⟩
  cases h : N.con x y l with
  | top => simp [scale, h]
  | coe w =>
    rw [h] at h1
    cases b with
    | top => simp at h1
    | coe b =>
      have h2 : b ≤ w := WithTop.coe_le_coe.mp h1
      have h3 : -((b.natAbs + 1 : ℕ) : ℤ) ≤ w := by omega
      simp only [scale, h, WithTop.map_coe, zsmul_eq_mul, mul_one, WithTop.coe_le_coe,
        WithTop.untopD_coe]
      exact_mod_cast h3

/-- **With integers as bounds, an arbitrarily short reaction time is no better than a certain fixed
one.** There is a strategy that only uses an observation later exactly if there is one that needs
the time `1 / (2 ^ k * n)` to react, for `n` time-points and `k` propositions. -/
theorem exists_onlyUsesPast_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype V] [Fintype P] {N : CSTN V P ℤ} :
    (∃ h σ, (N.scale (1 : K)).IsViable h σ ∧ OnlyUsesPast N.obs σ.time) ↔
      ∃ h, (N.scale (1 : K)).IsDelayedConsistent
        (1 / (2 ^ Fintype.card P * Fintype.card V : K)) h := by
  classical
  have : Nonempty V := ⟨N.zero⟩
  have hV : (0 : K) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨_, _, hv, hσ⟩
    obtain ⟨M, hM, hw⟩ := N.exists_neg_le_scale K
    obtain ⟨σ, hv, hσ⟩ := hv.exists_onlyUsesPast (Nat.cast_pos.mpr hM) hw hσ
    set B := (Fintype.card V - 1) * M
    have hB : (Fintype.card V - 1) • (M : K) = B := by simp [B]
    let S : Finset K := Finset.univ.image fun i : (P → Bool) × V => σ.time i.1 i.2
    have hS : ∀ s x, σ.time s x ∈ S := fun s x =>
      Finset.mem_image_of_mem (fun i : (P → Bool) × V => σ.time i.1 i.2) (Finset.mem_univ (s, x))
    set R := 2 ^ Fintype.card P * Fintype.card V with hR
    have hR0 : (0 : K) < R := by rw [hR]; push_cast; positivity
    obtain ⟨f, hf⟩ := exists_isRounding S (B := B) (R := R) (by
        simp only [S, Finset.forall_mem_image]
        exact fun i _ => ⟨hv.nonneg _ _, (hv.le _ _).trans hB.le⟩) (by
      rw [Finset.insert_eq_of_mem (hv.zero (fun _ => true) ▸ hS _ _)]
      exact Finset.card_image_le.trans (by simp [hR]))
    refine ⟨B, ⟨fun s x => f (σ.time s x) / R, σ.order⟩, ⟨fun s => ?_, fun s x => by positivity,
      fun s x => (div_le_iff₀ hR0).mpr (by exact_mod_cast hf.le _ (hS s x)), fun s x y l hl => ?_⟩,
      fun s₁ s₂ x he => ?_⟩
    · simp [show σ.time s (N.scale (1 : K)).zero = 0 from hv.zero s, hf.zero]
    · have := hv.meets s x y l hl
      revert this
      cases h : N.con x y l with
      | top => simp [scale, h]
      | coe w =>
        simp only [scale, h, WithTop.map_coe, zsmul_eq_mul, mul_one, ← WithTop.coe_add,
          WithTop.coe_le_coe]
        intro this
        rw [div_le_iff₀ hR0, add_mul, div_mul_cancel₀ _ hR0.ne']
        exact_mod_cast (hf.le_iff _ (hS s y) _ (hS s x) w).mp this
    · refine congrArg (fun a => (f a : K) / R) (hσ s₁ s₂ x fun p hp =>
        ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, ?_⟩).1.symm)
      have : f (σ.time s₁ (N.obs p)) + 1 ≤ f (σ.time s₁ x) := (hf.lt_iff (hS _ _) (hS _ _)).mpr hp
      rw [show (1 / (2 ^ Fintype.card P * Fintype.card V) : K) = 1 / R by simp [hR]]
      change (f (σ.time s₁ (N.obs p)) : K) / R + 1 / R ≤ f (σ.time s₁ x) / R
      rw [← add_div]
      gcongr
      exact_mod_cast this
  · rintro ⟨h, σ, hv, hσ⟩
    exact ⟨h, σ, hv, hσ.onlyUsesPast (by positivity)⟩

/-! ### Examples -/

/-- `some ()` is the observation. The other time-point, `none`, comes at least `2` later if the
result is `true`, and at most `1` later otherwise. -/
private def react : CSTN (Option Unit) Unit ℤ where
  zero := some ()
  obs := some
  con x y l := match x, y, l () with
    | none, some _, some true => ((-2 : ℤ) : WithTop ℤ)
    | some _, none, some false => ((1 : ℤ) : WithTop ℤ)
    | _, _, _ => ⊤

/-- The time `1` is enough to react. -/
private example : react.IsDelayedConsistent 1 2 := by
  refine ⟨⟨fun s x => x.elim (if s () then 2 else 1) fun _ => 0, fun _ _ => 0⟩,
    ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · rintro s (_ | _) <;> cases h : s () <;> simp [h]
  · rintro s (_ | _) <;> cases h : s () <;> simp [h]
  · intro s x y l hl
    have := hl ()
    rcases x with _ | _ <;> rcases y with _ | _ <;> rcases h : l () with _ | _ | _ <;>
      simp_all [react]
  · rintro s₁ s₂ (_ | _) hx
    · have := (Set.ext_iff.mp hx ((), s₁ ())).mp ⟨rfl, by
        cases h : s₁ () <;> simp [react, h]⟩
      simp [show s₁ () = s₂ () from this.1]
    · rfl

/-- The time `2` is not. -/
private example : ¬ ∃ h, react.IsDelayedConsistent 2 h := by
  rintro ⟨h, σ, hv, hσ⟩
  have h₀ : ∀ s, σ.time s (some ()) = 0 := hv.zero
  have h₁ : σ.time (fun _ => false) none ≤ 1 := by
    have := hv.meets (fun _ => false) (some ()) none (fun _ => some false) (by simp [Sat])
    rw [h₀, show react.con (some ()) none (fun _ => some false) = ((1 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, WithTop.coe_le_coe] at this
    omega
  have h₂ : 2 ≤ σ.time (fun _ => true) none := by
    have := hv.meets (fun _ => true) none (some ()) (fun _ => some true) (by simp [Sat])
    rw [h₀, show react.con none (some ()) (fun _ => some true) = ((-2 : ℤ) : WithTop ℤ) from rfl,
      ← WithTop.coe_add, WithTop.coe_le_coe] at this
    omega
  have := hσ.time_eq (s₂ := fun _ => true) (by norm_num) (fun p hp => by
    have := (add_le_add_left (h₀ _).ge 2).trans (hp.trans h₁)
    norm_num at this) (.inl le_rfl)
  omega

end Cslib.Algorithms.TemporalNetworks.CSTN
