/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import CslibFrontier.Foundations.Order.Possibility
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Abel

/-!
# Strategies for durations outside the bounds

A dynamic strategy of a network with uncertainty says what to do when every duration is within its
bounds. `STNU.IsDynamic.exists_extension` extends it to all positive durations: the
extended strategy is dynamic, gives every link its duration, and is the old strategy when the
durations are within the bounds. It need not meet the requirements elsewhere.

The agent acts on a *pretended* execution. A link that ends too late is pretended to end at its
greatest duration, and one that ends too early at its least. If its end activates another link, the
pretended duration of that link absorbs the shift, so the agent always knows the pretended past.

This gives a meaning to bounds that do not always hold. Let each link have a possibility profile
([Klir2006][Klir2006], Section 5.2), and let the durations not interact, so that they are together
as possible as the least possible one. If the bounds are the cut of the profiles above `α`, the
network is dynamically controllable if and only if some dynamic strategy fails with possibility at
most `α` (`STNU.exists_possibility_failure_le_iff`).

## Main definitions

* `STNU.IsTotalStrategy`: a dynamic strategy for all positive durations.
* `STNU.successes`: the durations for which a strategy meets the requirements.

## Main results

* `STNU.IsDynamic.exists_extension`: a dynamic strategy extends to all positive durations.
* `STNU.exists_possibility_failure_le_iff`: controllability of a cut is a bound on the possibility
  of failure.

The possibility of a set of durations for all links is `Cslib.Order.possibility`, which says how it
relates to the source. Temporal networks are not in the source, and the two main results are
original to this library.

## References

* [Klir, *Uncertainty and Information: Foundations of Generalized Information Theory*][Klir2006],
  Section 5.2.
-/

@[expose] public section

open Cslib.Order

namespace Cslib.Algorithms.TemporalNetworks.STNU

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]
variable {N : STNU V K G} {σ : (K → G) → V → G} {r : Reaction}

/-- A strategy *executes* the network on all positive durations: it gives every link its duration
and is dynamic. It need not meet the requirements. -/
structure IsTotalStrategy (N : STNU V K G) (σ : (K → G) → V → G) (r : Reaction := .delayed) :
    Prop where
  follows : ∀ ω, (∀ k, 0 < ω k) → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k
  dynamic : N.IsDynamicOn {ω | ∀ k, 0 < ω k} σ r

/-- The durations for which a strategy meets the requirements. -/
def successes (N : STNU V K G) (σ : (K → G) → V → G) : Set (K → G) :=
  {ω | ∀ i j, (σ ω j : WithTop G) ≤ σ ω i + N.req i j}

/-- The duration within the bounds of `k` that is nearest to `d`: the value of `Set.projIcc`, which
also needs a proof that the bounds are in order. -/
private def clamp (N : STNU V K G) (k : K) (d : G) : G := max (N.lower k) (min (N.upper k) d)

omit [AddCommGroup G] in
private theorem clamp_of_mem {k : K} {d : G} (h : N.lower k ≤ d ∧ d ≤ N.upper k) :
    N.clamp k d = d :=
  congrArg Subtype.val (Set.projIcc_of_mem (h.1.trans h.2) h)

private theorem clamp_le (hN : N.WellFormed) (k : K) (d : G) : N.clamp k d ≤ N.upper k :=
  (Set.projIcc _ _ (hN.lower_le_upper k) d).property.2

private theorem clamp_of_lt (hN : N.WellFormed) {k : K} {d : G} (h : N.clamp k d < d) :
    N.clamp k d = N.upper k := by
  have h' : N.upper k < d := by
    by_contra! hd
    rw [clamp, min_eq_right hd] at h
    exact (le_max_right _ _).not_gt h
  exact congrArg Subtype.val (Set.projIcc_of_right_le (hN.lower_le_upper k) h'.le)

/-- The schedule `s` is pretended while the schedule `a` with durations `ω` takes place. -/
private structure Shadows (N : STNU V K G) (ω : K → G) (s a : V → G) : Prop where
  executable : ∀ x, ¬ N.IsContingent x → a x = s x
  follows : ∀ k, a (N.tgt k) = a (N.act k) + ω k
  pretends : ∀ k, s (N.tgt k) = s (N.act k) + N.clamp k (a (N.tgt k) - s (N.act k))

variable [IsOrderedAddMonoid G]

/-- If a strategy gives every link its duration, the links do not form a cycle. -/
private theorem wellFounded_links [Finite V] (hN : N.WellFormed)
    (hf : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k) :
    WellFounded fun x y => ∃ k, N.act k = x ∧ N.tgt k = y := by
  have hs : N.IsSituation N.lower := fun k => ⟨le_rfl, hN.lower_le_upper k⟩
  have : WellFounded fun x y => σ N.lower x < σ N.lower y :=
    @Finite.wellFounded_of_trans_of_irrefl V _ _ ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩
  refine Subrelation.wf ?_ this
  rintro _ _ ⟨k, rfl, rfl⟩
  rw [hf _ hs k]
  exact lt_add_of_pos_right _ (hN.lower_pos k)

omit [IsOrderedAddMonoid G] in
/-- The delay `e` of each time-point behind the pretended execution. -/
private theorem exists_delay (hN : N.WellFormed)
    (hw : WellFounded fun x y => ∃ k, N.act k = x ∧ N.tgt k = y) (ω : K → G) :
    ∃ e : V → G, (∀ x, ¬ N.IsContingent x → e x = 0) ∧
      ∀ k, e (N.tgt k) = e (N.act k) + ω k - N.clamp k (e (N.act k) + ω k) := by
  classical
  let F : ∀ y, (∀ x, (∃ k, N.act k = x ∧ N.tgt k = y) → G) → G := fun y f =>
    if h : ∃ k, N.tgt k = y then
      f (N.act h.choose) ⟨_, rfl, h.choose_spec⟩ + ω h.choose -
        N.clamp h.choose (f (N.act h.choose) ⟨_, rfl, h.choose_spec⟩ + ω h.choose)
    else 0
  refine ⟨hw.fix F, fun x hx => (hw.fix_eq F x).trans (dite_eq_right hx), fun k => ?_⟩
  have h : ∃ k', N.tgt k' = N.tgt k := ⟨k, rfl⟩
  refine ((hw.fix_eq F _).trans (dite_eq_left h)).trans ?_
  change hw.fix F (N.act h.choose) + ω h.choose -
    N.clamp h.choose (hw.fix F (N.act h.choose) + ω h.choose) = _
  rw [hN.tgt_injective h.choose_spec]

private theorem Shadows.lt (hN : N.WellFormed) {ω : K → G} {s a : V → G} (h : N.Shadows ω s a)
    (k : K) : s (N.act k) < s (N.tgt k) := by
  rw [h.pretends k]
  exact lt_add_of_pos_right _ ((hN.lower_pos k).trans_le (le_max_left _ _))

/-- One time in the two executions of two situations agrees if it does for all earlier times and
the same durations are known. -/
private theorem step (hN : N.WellFormed) {ω₁ ω₂ : K → G} {s₁ s₂ a₁ a₂ : V → G}
    (h₁ : N.Shadows ω₁ s₁ a₁) (h₂ : N.Shadows ω₂ s₂ a₂) (hω : ∀ k, 0 < ω₁ k) {u : G}
    (hs : ∀ y, s₁ y < u ∨ s₂ y < u → s₁ y = s₂ y) (ha : ∀ y, a₁ y < u ∨ a₂ y < u → a₁ y = a₂ y)
    (hk : ∀ k, a₁ (N.tgt k) ≤ u → ω₁ k = ω₂ k) (k : K) :
    (a₁ (N.tgt k) = u → a₁ (N.tgt k) = a₂ (N.tgt k)) ∧
      (s₁ (N.tgt k) = u → s₁ (N.tgt k) = s₂ (N.tgt k)) := by
  have hA (h : a₁ (N.tgt k) = u) : a₁ (N.tgt k) = a₂ (N.tgt k) := by
    have : a₁ (N.act k) < u := by
      rw [← h, h₁.follows k]; exact lt_add_of_pos_right _ (hω k)
    rw [h₁.follows, h₂.follows, ha _ (.inl this), hk k h.le]
  refine ⟨hA, fun h => ?_⟩
  have hp : s₁ (N.act k) = s₂ (N.act k) := hs _ (.inl (h ▸ h₁.lt hN k))
  rcases le_or_gt (a₁ (N.tgt k)) u with hu | hu
  · rw [h₁.pretends, h₂.pretends, hp, hu.lt_or_eq.elim (fun h => ha _ (.inl h)) hA]
  · have hu' : s₁ (N.tgt k) = s₁ (N.act k) + N.upper k := by
      have h' := h₁.pretends k
      rw [h', clamp_of_lt hN]
      rw [lt_sub_iff_add_lt', ← h', h]
      exact hu
    have : s₂ (N.tgt k) ≤ u := by
      rw [← h, hu', h₂.pretends, hp]
      gcongr
      exact clamp_le hN k _
    exact this.lt_or_eq.elim (fun h' => hs _ (.inr h')) fun h' => h.trans h'.symm

omit [IsOrderedAddMonoid G] in
private theorem history_subset {s₁ s₂ : V → G} {t : G} (hs : ∀ y, s₁ y < t → s₁ y = s₂ y)
    (hc : ∀ k, r.Seen (s₁ (N.tgt k)) t → s₁ (N.tgt k) = s₂ (N.tgt k))
    (hl : ∀ k, s₁ (N.act k) < s₁ (N.tgt k)) : N.history s₁ t r ⊆ N.history s₂ t r := by
  rintro ⟨k, d⟩ ⟨h, hd⟩
  have ha := hs _ ((hl k).trans_le h.le)
  exact ⟨by simpa only [← hc k h] using h, by simpa only [← hc k h, ← ha] using hd⟩

/-- Two executions agree on what is known at `t`, pretended or real, if the same durations are. -/
private theorem agree [Finite V] (hN : N.WellFormed) {ω₁ ω₂ : K → G} {s₁ s₂ a₁ a₂ : V → G}
    (h₁ : N.Shadows ω₁ s₁ a₁) (h₂ : N.Shadows ω₂ s₂ a₂) (hω₁ : ∀ k, 0 < ω₁ k)
    (hω₂ : ∀ k, 0 < ω₂ k)
    (hd₁ : ∀ x, ¬ N.IsContingent x → N.history s₁ (s₁ x) r = N.history s₂ (s₁ x) r → s₁ x = s₂ x)
    (hd₂ : ∀ x, ¬ N.IsContingent x → N.history s₂ (s₂ x) r = N.history s₁ (s₂ x) r → s₂ x = s₁ x)
    {t : G} (hk₁ : ∀ k, r.Seen (a₁ (N.tgt k)) t → ω₁ k = ω₂ k)
    (hk₂ : ∀ k, r.Seen (a₂ (N.tgt k)) t → ω₂ k = ω₁ k) (u : G) (hu : r.Seen u t) :
    ∀ y, (s₁ y = u ∨ s₂ y = u → s₁ y = s₂ y) ∧ (a₁ y = u ∨ a₂ y = u → a₁ y = a₂ y) := by
  let T : Set G := Set.range s₁ ∪ Set.range s₂ ∪ (Set.range a₁ ∪ Set.range a₂)
  have hT : T.Finite := ((Set.finite_range _).union (Set.finite_range _)).union
    ((Set.finite_range _).union (Set.finite_range _))
  by_cases huT : u ∈ T
  swap
  · intro y
    refine ⟨fun h => (huT ?_).elim, fun h => (huT ?_).elim⟩
    · exact h.elim (fun h => .inl (.inl ⟨y, h⟩)) fun h => .inl (.inr ⟨y, h⟩)
    · exact h.elim (fun h => .inr (.inl ⟨y, h⟩)) fun h => .inr (.inr ⟨y, h⟩)
  revert hu
  refine Set.WellFoundedOn.induction (P := fun u => r.Seen u t → ∀ y,
    (s₁ y = u ∨ s₂ y = u → s₁ y = s₂ y) ∧ (a₁ y = u ∨ a₂ y = u → a₁ y = a₂ y)) hT.isWF huT ?_
  intro u _ ih hu
  have hs (y) (h : s₁ y < u ∨ s₂ y < u) : s₁ y = s₂ y := by
    rcases h with h | h
    · exact (ih _ (.inl (.inl ⟨y, rfl⟩)) h (hu.mono h.le le_rfl) y).1 (.inl rfl)
    · exact (ih _ (.inl (.inr ⟨y, rfl⟩)) h (hu.mono h.le le_rfl) y).1 (.inr rfl)
  have ha (y) (h : a₁ y < u ∨ a₂ y < u) : a₁ y = a₂ y := by
    rcases h with h | h
    · exact (ih _ (.inr (.inl ⟨y, rfl⟩)) h (hu.mono h.le le_rfl) y).2 (.inl rfl)
    · exact (ih _ (.inr (.inr ⟨y, rfl⟩)) h (hu.mono h.le le_rfl) y).2 (.inr rfl)
  have c₁ := step hN h₁ h₂ hω₁ hs ha fun k h => hk₁ k (hu.mono h le_rfl)
  have c₂ := step hN h₂ h₁ hω₂ (fun y h => (hs y h.symm).symm) (fun y h => (ha y h.symm).symm)
    fun k h => hk₂ k (hu.mono h le_rfl)
  have hc (k) : (s₁ (N.tgt k) ≤ u ∨ s₂ (N.tgt k) ≤ u) → s₁ (N.tgt k) = s₂ (N.tgt k) := by
    rintro (h | h)
    · exact h.lt_or_eq.elim (fun h => hs _ (.inl h)) (c₁ k).2
    · exact h.lt_or_eq.elim (fun h => hs _ (.inr h)) fun h => ((c₂ k).2 h).symm
  have hh : N.history s₁ u r = N.history s₂ u r := Set.Subset.antisymm
    (history_subset (fun y h => hs y (.inl h)) (fun k h => hc k (.inl h.le)) (h₁.lt hN))
    (history_subset (fun y h => (hs y (.inr h)).symm) (fun k h => (hc k (.inr h.le)).symm)
      (h₂.lt hN))
  intro y
  by_cases hy : N.IsContingent y
  · obtain ⟨k, rfl⟩ := hy
    exact ⟨fun h => hc k (h.imp le_of_eq le_of_eq),
      fun h => h.elim (c₁ k).1 fun h => ((c₂ k).1 h).symm⟩
  · have hy' : s₁ y = u ∨ s₂ y = u → s₁ y = s₂ y := by
      rintro (h | h)
      · exact hd₁ y hy (h ▸ hh)
      · exact (hd₂ y hy (h ▸ hh.symm)).symm
    exact ⟨hy', by rwa [h₁.executable y hy, h₂.executable y hy]⟩

/-- **A strategy extends to durations outside the bounds**: a dynamic strategy that gives every link
its duration agrees, on the durations within the bounds, with one that is dynamic on all positive
durations and gives every link its duration there. The requirements play no part. -/
theorem IsDynamic.exists_extension [Finite V] (hd : N.IsDynamic σ r) (hN : N.WellFormed)
    (hv : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k) :
    ∃ σ', N.IsTotalStrategy σ' r ∧ ∀ ω, N.IsSituation ω → σ' ω = σ ω := by
  have hw := wellFounded_links hN hv
  choose e he₀ he using exists_delay hN hw
  let p (ω : K → G) (k : K) : G := N.clamp k (e ω (N.act k) + ω k)
  have hp (ω) : N.IsSituation (p ω) := fun k => ⟨le_max_left _ _, clamp_le hN k _⟩
  have hf (ω) : N.Shadows ω (σ (p ω)) fun x => σ (p ω) x + e ω x := by
    have h (k) := hv _ (hp ω) k
    refine ⟨fun x hx => by simp [he₀ ω x hx], fun k => ?_, fun k => ?_⟩
    · simp only [h, he, p]; abel
    · have : σ (p ω) (N.tgt k) + e ω (N.tgt k) - σ (p ω) (N.act k) = e ω (N.act k) + ω k := by
        simp only [h, he, p]; abel
      rw [this, h]
  refine ⟨fun ω x => σ (p ω) x + e ω x, ⟨fun ω _ => (hf ω).follows, ?_⟩, fun ω hω => ?_⟩
  · intro ω₁ h₁ ω₂ h₂ x hx hh
    have hk {ω ω' : K → G} {t : G}
        (hh : N.history (fun x => σ (p ω) x + e ω x) t r =
          N.history (fun x => σ (p ω') x + e ω' x) t r) (k : K)
        (h : r.Seen (σ (p ω) (N.tgt k) + e ω (N.tgt k)) t) : ω k = ω' k := by
      have : (k, ω k) ∈ N.history (fun x => σ (p ω) x + e ω x) t r :=
        ⟨h, sub_eq_of_eq_add' ((hf ω).follows k)⟩
      rw [hh] at this
      exact this.2.symm.trans (sub_eq_of_eq_add' ((hf ω').follows k))
    have ag := agree hN (hf ω₁) (hf ω₂) h₁ h₂ (hd _ _ (hp _) (hp _)) (hd _ _ (hp _) (hp _))
      (hk hh) (hk hh.symm)
    simp only [he₀ _ x hx, add_zero] at ag ⊢
    refine hd _ _ (hp _) (hp _) x hx (Set.Subset.antisymm ?_ ?_)
    · exact history_subset (fun y h => (ag _ (.of_lt h) y).1 (.inl rfl))
        (fun k h => (ag _ h _).1 (.inl rfl)) ((hf ω₁).lt hN)
    · exact history_subset (fun y h => ((ag _ (.of_lt h) y).1 (.inr rfl)).symm)
        (fun k h => ((ag _ h _).1 (.inr rfl)).symm) ((hf ω₂).lt hN)
  · have h0 (x) : e ω x = 0 := by
      induction x using hw.induction with
      | _ x ih =>
        by_cases hx : N.IsContingent x
        · obtain ⟨k, rfl⟩ := hx
          rw [he, ih _ ⟨k, rfl, rfl⟩, zero_add, clamp_of_mem (hω k), sub_self]
        · exact he₀ ω x hx
    have : p ω = ω := funext fun k => by simp only [p, h0, zero_add, clamp_of_mem (hω k)]
    simp only [h0, this, add_zero]

/-- A network is dynamically controllable if and only if some strategy for all positive durations
succeeds whenever they are within the bounds. -/
theorem isDynamicallyControllable_iff_exists_isTotalStrategy [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllable r ↔
      ∃ σ, N.IsTotalStrategy σ r ∧ {ω | N.IsSituation ω} ⊆ N.successes σ := by
  constructor
  · rintro ⟨σ, hv, hd⟩
    obtain ⟨σ', hσ', he⟩ := hd.exists_extension hN hv.follows
    refine ⟨σ', hσ', fun ω hω => ?_⟩
    simpa only [successes, Set.mem_ofPred_eq, he ω hω] using hv.meets ω hω
  · rintro ⟨σ, hσ, hs⟩
    have hpos {ω} (hω : N.IsSituation ω) (k) : 0 < ω k := (hN.lower_pos k).trans_le (hω k).1
    exact ⟨σ, ⟨fun ω hω => hσ.follows ω (hpos hω), fun ω hω => hs hω⟩,
      fun ω₁ ω₂ h₁ h₂ => hσ.dynamic ω₁ (hpos h₁) ω₂ (hpos h₂)⟩

/-! ### Possibility -/

/-- **Controllability of a cut is a guarantee on the possibility of failure**: if the bounds are the
cut of the possibility profiles above a level `α < ⊤`, the network is dynamically controllable if
and only if some strategy for all positive durations fails with possibility at most `α`. Durations
that are not positive also count as failures if a requirement is not met. They are outside the
cut. -/
theorem exists_possibility_failure_le_iff [Finite V] {L : Type*} [CompleteLinearOrder L]
    {π : K → G → L} {α : L} (hα : α < ⊤) (hN : N.WellFormed)
    (hπ : ∀ k d, α < π k d ↔ N.lower k ≤ d ∧ d ≤ N.upper k) :
    (∃ σ, N.IsTotalStrategy σ r ∧ possibility π (N.successes σ)ᶜ ≤ α) ↔
      N.IsDynamicallyControllable r := by
  have : Finite K := Finite.of_injective _ hN.tgt_injective
  simp only [isDynamicallyControllable_iff_exists_isTotalStrategy hN, possibility_compl_le_iff hα,
    hπ, IsSituation]

/-! ### Example

A link takes between `2` and `5` units, or less possibly between `1` and `7`, and must end within
`5` units. -/

private def deadline (l u : ℤ) : STNU (Fin 2) (Fin 1) ℤ where
  req i j := if i = 0 ∧ j = 1 then (5 : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := l
  upper _ := u

private def profile (_ : Fin 1) (d : ℤ) : Fin 3 :=
  if 2 ≤ d ∧ d ≤ 5 then 2 else if 1 ≤ d ∧ d ≤ 7 then 1 else 0

/-- Some strategy misses the deadline only with the possibility of the outer durations. -/
private example : ∃ σ, (deadline 2 5).IsTotalStrategy σ ∧
    possibility profile ((deadline 2 5).successes σ)ᶜ ≤ 1 := by
  refine (exists_possibility_failure_le_iff (by decide)
    ⟨by simp [deadline], by simp [deadline], fun _ _ _ => Subsingleton.elim _ _⟩
    fun k d => ?_).mpr ⟨fun ω i => if i = 0 then 0 else ω 0, ⟨fun ω _ k => ?_, fun ω hω => ?_⟩, ?_⟩
  · simp only [profile, deadline]
    split_ifs <;> simp_all
  · simp [deadline, Subsingleton.elim k 0]
  · have := (hω 0).2
    simp only [deadline] at this
    simp only [Fin.forall_fin_two]
    have h : (ω 0 : WithTop ℤ) ≤ (5 : ℤ) := by exact_mod_cast this
    simpa [deadline] using h
  · intro ω₁ ω₂ _ _ x hx _
    have : x = 0 := by
      by_contra h
      exact hx ⟨0, by simp only [deadline]; omega⟩
    simp [this]

/-- No strategy excludes it: the outer durations are possible. -/
private example : ¬ ∃ σ, (deadline 1 7).IsTotalStrategy σ ∧
    possibility profile ((deadline 1 7).successes σ)ᶜ ≤ 0 := by
  rw [exists_possibility_failure_le_iff (by decide)
    ⟨by simp [deadline], by simp [deadline], fun _ _ _ => Subsingleton.elim _ _⟩ fun k d => ?_]
  · rintro ⟨σ, hv, -⟩
    have hs : (deadline 1 7).IsSituation fun _ => 7 := fun _ => by simp [deadline]
    have h₁ : σ (fun _ => 7) 1 = σ (fun _ => 7) 0 + 7 := hv.follows _ hs 0
    have h₂ : (σ (fun _ => 7) 1 : WithTop ℤ) ≤ σ (fun _ => 7) 0 + (5 : ℤ) := by
      simpa [deadline] using hv.meets _ hs 0 1
    have h₃ : σ (fun _ => 7) 1 ≤ σ (fun _ => 7) 0 + 5 := by exact_mod_cast h₂
    omega
  · simp only [profile, deadline]
    split_ifs <;> simp_all; omega

end Cslib.Algorithms.TemporalNetworks.STNU
