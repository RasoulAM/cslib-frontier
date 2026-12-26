/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Basic
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Hardness
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-!
# Dynamic controllability of conditional temporal networks with uncertain durations

In a conditional temporal network some time-points are observations, which reveal the truth value of
a proposition, and a constraint can have a label that says for which truth values it has to hold.
Here some durations are uncertain too: a contingent link starts at one time-point and ends at
another one, after a time between two bounds that is only observed. Is there a strategy that meets
all constraints and only uses what has been observed? This module shows that the question is
`PSPACE`-complete.

A strategy can react at once, as in `CSTNU.IsDynamicallyControllable`: observations and ends of
links can be used at the time at which they happen. The time-point `zero` is at time `0`, no time is
negative, and all times are at most some horizon.

## Networks as data

Bounds are integers, and times lie in any linearly ordered commutative ring. The start and the end
of every link are time-points even if they are not listed as such. A network is only accepted if it
is well-formed (`CSTNU.WellFormed`): every proposition has its own observation, every link has its
own end, which is not an observation, and `0 < lower ≤ upper`. For the rest see
`ConditionalNetwork`.

## Proof

Without links this is `ConditionalNetwork.dynamicallyConsistent`, which is `PSPACE`-hard. For
membership, `CSTNU.toConditional` replaces every link by an observation, made when its least
duration has passed: if the result is `true`, the link ends then, and otherwise after its greatest
duration. The reduction writes this network down. The given time-points get even numbers and the
new observations odd ones. Literals for numbers that are not propositions have no meaning in the
given network and are dropped, because the new propositions have such numbers.

## Relation to the literature

That the problem is `PSPACE`-complete is part of
[BhargavaWilliams2019, Theorem 9][BhargavaWilliams2019]. As here, hardness comes from networks
without links. The differences are:

* For membership the source has a recursive algorithm that tries finitely many times and durations.
  It assumes that all numbers have a fixed number of bits (p. 20), and does not prove that this
  makes no difference for real times. Here only the least and the greatest durations are needed
  (`CSTNU.isDynamicallyControllableOn_extremes_iff`), and `ConditionalTemporalNetwork.Discrete`
  proves that finitely many times are enough.
* The source describes dynamic controllability in words. The definition here is that of
  [HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete], with the differences listed in
  `ConditionalUncertainty.Basic`.
* The source allows a least duration of `0` and real numbers as bounds. Here least durations are
  positive and bounds are integers.
* The source allows two propositions with the same observation, and an observation that is the end
  of a link. Here such networks are not well-formed. In the source a link starts at a time-point
  that is not the end of another link, which is not required here.
* The theorem of the source is also about networks with disjunctions, which are not covered here.

The conversion is Algorithm 1 of [HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete].
The source says that it takes linear time. Here it is polynomial time on Turing machines, with a
test whether the network is well-formed.

## Main definitions

* `Cslib.Complexity.ContingentLink`, `Cslib.Complexity.UncertainNetwork`: links and networks as
  finite data, with the encodings `encContingentLink` and `UncertainNetwork.enc`.
* `Cslib.Complexity.UncertainNetwork.dynamicallyControllable`: the decision problem.

## Main results

* `Cslib.Complexity.UncertainNetwork.dynamicallyControllable_reducible`: observations can replace
  uncertain durations in polynomial time.
* `Cslib.Complexity.UncertainNetwork.dynamicallyControllable_mem_PSPACE`,
  `Cslib.Complexity.UncertainNetwork.dynamicallyControllable_pspaceComplete`: the problem is in
  `PSPACE`, and it is `PSPACE`-complete.

## References

* [Bhargava and Williams, *Complexity Bounds for the Controllability of Temporal Networks with
  Conditions, Disjunctions, and Uncertainty*][BhargavaWilliams2019], Definition 8 and Theorem 9.
* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete],
  Algorithm 1.
-/

namespace Cslib.Complexity

open Turing.MultiTapeTM Algorithms.TemporalNetworks

public section

/-- A contingent link: `target` comes after `source`, and how long after is only observed. -/
structure ContingentLink where
  /-- The time-point at which the link starts. -/
  source : ℕ
  /-- The time-point at which the link ends. -/
  target : ℕ
  /-- The least duration. -/
  lower : ℤ
  /-- The greatest duration. -/
  upper : ℤ
  deriving DecidableEq, Repr

/-- Numbers in binary, and the durations in signed binary. -/
enc_structure encContingentLink : ContingentLink where
  source : encNat, target : encNat, lower : encIntBin, upper : encIntBin

/-- A conditional network with contingent links. -/
structure UncertainNetwork where
  /-- The network without the links. -/
  network : ConditionalNetwork
  /-- The contingent links. -/
  links : List ContingentLink
  deriving DecidableEq, Repr

namespace UncertainNetwork

/-- The network, and the list of links. -/
enc_structure enc : UncertainNetwork where
  network : ConditionalNetwork.enc, links : (encList encContingentLink)

/-- The network without the links, with the starts and ends of all links as time-points. -/
@[expose] def base (N : UncertainNetwork) : ConditionalNetwork :=
  { N.network with
    others := N.network.others ++ N.links.flatMap fun c => [c.source, c.target] }

/-- The network with its links. -/
@[expose] def toCSTNU (K : Type*) [IntCast K] [LinearOrder K] (N : UncertainNetwork) :
    CSTNU N.base.Point (Fin N.base.observations.length) (Fin N.links.length) K where
  toCSTN := N.base.toCSTN K
  act k := ⟨N.links[k].source, by
    simp only [base, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inr (.inr (.inr ⟨_, List.getElem_mem k.isLt, by simp⟩))⟩
  tgt k := ⟨N.links[k].target, by
    simp only [base, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inr (.inr (.inr ⟨_, List.getElem_mem k.isLt, by simp⟩))⟩
  lower k := N.links[k].lower
  upper k := N.links[k].upper

/-- The well-formed networks with a viable dynamic strategy. -/
@[expose] def dynamicallyControllable (K : Type*) [Ring K] [LinearOrder K] :
    Set UncertainNetwork :=
  {N | (N.toCSTNU K).WellFormed ∧ ∃ h, (N.toCSTNU K).IsDynamicallyControllable h}

end UncertainNetwork

end

namespace UncertainNetwork

/-! ### Well-formed networks -/

/-- A test whether a network is well-formed. -/
private def isWellFormed (N : UncertainNetwork) : Bool :=
  decide N.network.observations.Nodup && (decide (N.links.map ContingentLink.target).Nodup &&
    N.links.all fun c => decide (0 < c.lower) && (decide (c.lower ≤ c.upper) &&
      !decide (c.target ∈ N.network.observations)))

private theorem isWellFormed_iff {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : UncertainNetwork} : N.isWellFormed = true ↔ (N.toCSTNU K).WellFormed := by
  have h1 : (∀ c ∈ N.links, 0 < c.lower ∧ c.lower ≤ c.upper ∧
      c.target ∉ N.network.observations) ↔ ∀ k : Fin N.links.length, 0 < N.links[k].lower ∧
        N.links[k].lower ≤ N.links[k].upper ∧ N.links[k].target ∉ N.network.observations :=
    ⟨fun h k => h _ (List.getElem_mem k.isLt), fun h c hc => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact h ⟨i, hi⟩⟩
  simp only [isWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, h1]
  constructor
  · rintro ⟨ho, ht, h⟩
    refine ⟨⟨fun k => Int.cast_pos.mpr (h k).1, fun k => Int.cast_le.mpr (h k).2.1,
      fun j k hjk => Fin.ext ?_⟩, ConditionalNetwork.obs_injective ho, fun p k hpk => ?_⟩
    · have := congrArg Subtype.val hjk
      exact (ht.getElem_inj_iff (hi := by simp) (hj := by simp)).mp (by simpa [toCSTNU] using this)
    · have : N.network.observations[p.val]'p.isLt = N.links[k].target := congrArg Subtype.val hpk
      exact (h k).2.2 (this ▸ List.getElem_mem _)
  · intro h
    refine ⟨ConditionalNetwork.nodup_of_obs_injective (N := N.base) h.obs_injective,
      List.nodup_iff_injective_getElem.mpr fun j k hjk => ?_,
      fun k => ⟨Int.cast_pos.mp (h.lower_pos k), Int.cast_le.mp (h.lower_le_upper k),
        fun hk => ?_⟩⟩
    · have := @h.tgt_injective ⟨j, by simpa using j.isLt⟩ ⟨k, by simpa using k.isLt⟩
        (Subtype.ext (by simpa [toCSTNU] using hjk))
      exact Fin.ext (Fin.mk.inj this)
    · obtain ⟨p, hp, e⟩ := List.getElem_of_mem hk
      exact h.obs_ne_tgt ⟨p, hp⟩ k (Subtype.ext e)

/-! ### Examples -/

/-- `1` comes `1` to `3` after `0`, and at most `d` after it. -/
private def deadline (d : ℤ) : UncertainNetwork :=
  ⟨⟨0, [], [], [⟨0, 1, d, []⟩]⟩, [⟨0, 1, 1, 3⟩]⟩

/-- The only link. -/
private def link (d : ℤ) : Fin (deadline d).links.length := (0 : Fin 1)

private theorem eq_link {d : ℤ} (k : Fin (deadline d).links.length) : k = link d :=
  Subsingleton.elim (α := Fin 1) _ _

/-- This holds for every duration if `d` is `3`. -/
private example : deadline 3 ∈ dynamicallyControllable ℤ := by
  refine ⟨isWellFormed_iff.mp (by decide), 3,
    fun ω => ⟨fun _ x => if x.val = 1 then ω (link 3) else 0, fun _ => Fin.elim0⟩,
    ⟨fun ω hω => ?_, fun ω _ s k => ?_⟩,
    ⟨fun _ _ _ p => p.elim0, fun _ _ _ p => p.elim0, fun s₁ s₂ ω₁ _ ω₂ _ x hx _ _ => ?_⟩⟩
  · have h1 : 1 ≤ ω (link 3) ∧ ω (link 3) ≤ 3 := hω (link 3)
    refine ⟨fun _ => rfl, fun s x => ?_, fun s x => ?_, fun s => ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega
    · refine ConditionalNetwork.meets_iff.mpr fun c hc x y hx hy _ => ?_
      obtain rfl : c = ⟨0, 1, 3, []⟩ := by simpa [deadline, base] using hc
      simp only at hx hy
      simp [hx, hy, h1.2]
  · obtain rfl := eq_link k
    simp [toCSTNU, deadline, link]
  · have : x.val ≠ 1 := fun h => hx ⟨link 3, Subtype.ext h.symm⟩
    simp [this, CSTN.pos]

/-- It does not if `d` is `2`, because the link can take `3`. -/
private example : deadline 2 ∉ dynamicallyControllable ℤ := by
  rintro ⟨_, _, σ, hv, _⟩
  have hω : (fun _ => 3) ∈ {ω | (toCSTNU ℤ (deadline 2)).links.IsSituation ω} := fun k => by
    obtain rfl := eq_link k
    exact ⟨by decide, by decide⟩
  have h1 := hv.follows _ hω (fun _ => true) (link 2)
  have h2 := ConditionalNetwork.meets_iff.mp ((hv.viable _ hω).meets fun _ => true)
    ⟨0, 1, 2, []⟩ (by simp [deadline, base]) ((toCSTNU ℤ (deadline 2)).act (link 2))
    ((toCSTNU ℤ (deadline 2)).tgt (link 2)) rfl rfl (by simp)
  push_cast at h2
  omega

/-- A least duration of `0` is not allowed. -/
private example : ⟨⟨0, [], [], []⟩, [⟨0, 1, 0, 3⟩]⟩ ∉ dynamicallyControllable ℤ :=
  fun h => absurd (isWellFormed_iff.mpr h.1) (by decide)

/-! ### The conversion -/

/-- The constraints for the link `c` with the number `k`, if there are `n` propositions. The
time-point `2 * k + 1` is its new observation, which reveals the proposition `n + k`. -/
private def linkConstraints (n : ℕ) (c : ContingentLink) (k : ℕ) : List ConditionalConstraint :=
  [⟨2 * c.source, 2 * k + 1, c.lower, []⟩, ⟨2 * k + 1, 2 * c.source, -c.lower, []⟩,
    ⟨2 * c.target, 2 * k + 1, 0, []⟩, ⟨2 * k + 1, 2 * c.target, c.upper - c.lower, []⟩,
    ⟨2 * k + 1, 2 * c.target, 0, [(n + k, true)]⟩,
    ⟨2 * c.target, 2 * k + 1, c.lower - c.upper, [(n + k, false)]⟩]

/-- The network in which observations replace the links. The given time-points get even numbers.
Literals for numbers that are not propositions are dropped, because the new propositions have such
numbers. -/
private def compile (N : UncertainNetwork) : ConditionalNetwork where
  zero := 2 * N.network.zero
  observations := N.network.observations.map (2 * ·) ++
    (List.range N.links.length).map (2 * · + 1)
  others := N.base.others.map (2 * ·)
  constraints := N.network.constraints.map (fun c => ⟨2 * c.source, 2 * c.target, c.bound,
      c.label.filter fun l => decide (l.1 < N.network.observations.length)⟩) ++
    N.links.zipIdx.flatMap fun q => linkConstraints N.network.observations.length q.1 q.2

/-- The proposition `0` is observed at `1`, and the new proposition `1` at `2 * 0 + 1`. The literal
for `1` has no meaning in the given network, and is dropped. -/
private example : compile ⟨⟨0, [1], [], [⟨0, 1, 5, [(0, true), (1, false)]⟩]⟩, [⟨0, 2, 1, 3⟩]⟩ =
    ⟨0, [2, 1], [0, 4], [⟨0, 2, 5, [(0, true)]⟩, ⟨0, 1, 1, []⟩, ⟨1, 0, -1, []⟩, ⟨4, 1, 0, []⟩,
      ⟨1, 4, 2, []⟩, ⟨1, 4, 0, [(1, true)]⟩, ⟨4, 1, -2, [(1, false)]⟩]⟩ := by
  simp [compile, base, linkConstraints]

variable {N : UncertainNetwork}

private theorem mem_compile {v : ℕ} :
    v ∈ N.compile.zero :: (N.compile.observations ++ N.compile.others) ↔
      (∃ x ∈ N.base.zero :: (N.base.observations ++ N.base.others), 2 * x = v) ∨
        ∃ k < N.links.length, 2 * k + 1 = v := by
  simp only [compile, base, List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | (⟨x, hx, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact .inl ⟨_, .inl rfl, rfl⟩
    · exact .inl ⟨x, .inr (.inl hx), rfl⟩
    · exact .inr ⟨k, hk, rfl⟩
    · exact .inl ⟨x, .inr (.inr hx), rfl⟩
  · rintro (⟨x, rfl | hx | hx, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl (.inl ⟨x, hx, rfl⟩))
    · exact .inr (.inr ⟨x, hx, rfl⟩)
    · exact .inr (.inl (.inr ⟨k, hk, rfl⟩))

/-- The time-points of the new network. -/
private noncomputable def points (N : UncertainNetwork) :
    N.base.Point ⊕ Fin N.links.length ≃ N.compile.Point :=
  Equiv.ofBijective (Sum.elim (fun x => ⟨2 * x.val, mem_compile.mpr (.inl ⟨_, x.property, rfl⟩)⟩)
    fun k => ⟨2 * k.val + 1, mem_compile.mpr (.inr ⟨_, k.isLt, rfl⟩)⟩) (by
    constructor
    · rintro (x | j) (y | k) h <;> have := congrArg Subtype.val h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at this
      · exact congrArg _ (Subtype.ext (by omega))
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · rintro ⟨v, hv⟩
      rcases mem_compile.mp hv with ⟨x, hx, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨k, hk⟩, rfl⟩)

@[simp] private theorem points_inl (x : N.base.Point) : (N.points (.inl x)).val = 2 * x.val := rfl

@[simp] private theorem points_inr (k : Fin N.links.length) :
    (N.points (.inr k)).val = 2 * k.val + 1 := rfl

/-- The propositions of the new network. -/
private def props (N : UncertainNetwork) : Fin N.base.observations.length ⊕ Fin N.links.length ≃
    Fin N.compile.observations.length :=
  finSumFinEquiv.trans (finCongr (by simp [compile, base]))

@[simp] private theorem props_inl (p : Fin N.base.observations.length) :
    (N.props (.inl p)).val = p.val := rfl

@[simp] private theorem props_inr (k : Fin N.links.length) :
    (N.props (.inr k)).val = N.network.observations.length + k.val := rfl

private theorem obs_props (p : Fin N.base.observations.length ⊕ Fin N.links.length) :
    N.compile.obs (N.props p) = N.points (Sum.map N.base.obs id p) := by
  refine Subtype.ext ?_
  rcases p with p | k
  · have hp : p.val < N.network.observations.length := p.isLt
    change N.compile.observations[p.val]'_ = 2 * N.network.observations[p.val]
    simp [compile, hp]
  · change N.compile.observations[N.network.observations.length + k.val]'_ = 2 * k.val + 1
    simp [compile]

section Correct
variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem linkConstraints_iff {s : Fin N.compile.observations.length → Bool}
    {t : N.compile.Point → K} (k : Fin N.links.length) (hk : N.links[k].lower ≤ N.links[k].upper) :
    (∀ c ∈ linkConstraints N.network.observations.length N.links[k] k, ∀ x y : N.compile.Point,
      x.val = c.source → y.val = c.target → (∀ p b, (p.val, b) ∈ c.label → s p = b) →
        t y ≤ t x + c.bound) ↔
    t (N.points (.inr k)) = t (N.points (.inl ((N.toCSTNU K).act k))) + (N.toCSTNU K).lower k ∧
      t (N.points (.inl ((N.toCSTNU K).tgt k))) = t (N.points (.inl ((N.toCSTNU K).act k))) +
        if s (N.props (.inr k)) then (N.toCSTNU K).lower k else (N.toCSTNU K).upper k := by
  have ha : ∀ x : N.compile.Point, x.val = 2 * N.links[k].source ↔
      x = N.points (.inl ((N.toCSTNU K).act k)) := fun x => by rw [Subtype.ext_iff]; rfl
  have ht : ∀ x : N.compile.Point, x.val = 2 * N.links[k].target ↔
      x = N.points (.inl ((N.toCSTNU K).tgt k)) := fun x => by rw [Subtype.ext_iff]; rfl
  have ho : ∀ x : N.compile.Point, x.val = 2 * k.val + 1 ↔ x = N.points (.inr k) :=
    fun x => by rw [Subtype.ext_iff]; rfl
  have hp : ∀ b, (∀ p b', (p.val, b') ∈ [(N.network.observations.length + k.val, b)] →
      s p = b') ↔ s (N.props (.inr k)) = b := fun b => by
    constructor
    · exact fun h => h _ _ (by simp)
    · rintro rfl p b' h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rw [h.2, show p = N.props (.inr k) from Fin.ext h.1]
  have hk' : (N.links[k].lower : K) ≤ N.links[k].upper := Int.cast_le.mpr hk
  simp only [linkConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ha, ht, ho, false_imp_iff, implies_true, true_imp_iff]
  have hp' := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  simp only [hp', toCSTNU]
  push_cast
  cases s (N.props (.inr k)) <;> simp only [reduceCtorEq, false_imp_iff, true_imp_iff, true_and,
    and_true, ite_true, Bool.false_eq_true, ite_false]
  all_goals
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem compile_meets_iff (hN : (N.toCSTNU K).WellFormed)
    (s : Fin N.compile.observations.length → Bool) (t : N.compile.Point → K) :
    (∀ x y l, CSTN.Sat (s ∘ N.props) l → (t (N.points y) : WithTop K) ≤
      t (N.points x) + (N.toCSTNU K).toConditional.con x y l) ↔
    ∀ x y l, CSTN.Sat s l → (t y : WithTop K) ≤ t x + (N.compile.toCSTN K).con x y l := by
  refine (CSTNU.toConditional_meets_iff (τ := t ∘ N.points) hN.lower_le_upper).trans ?_
  refine .trans ?_ ConditionalNetwork.meets_iff.symm
  simp only [compile, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
  refine and_congr ?_ ?_
  · refine (ConditionalNetwork.meets_iff (N := N.base) (t := t ∘ N.points ∘ .inl)).trans ?_
    refine forall₂_congr fun c hc => ?_
    have hl : (∀ p b, ((p : Fin N.base.observations.length).val, b) ∈ c.label →
        ((s ∘ N.props) ∘ .inl) p = b) ↔ ∀ p b, ((p : Fin N.compile.observations.length).val, b) ∈
          c.label.filter (fun l => decide (l.1 < N.network.observations.length)) → s p = b := by
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h p b hp
        exact h ⟨p.val, hp.2⟩ b hp.1
      · exact fun h p b hp => h _ b ⟨hp, p.isLt⟩
    constructor
    · intro h x y hx hy hs
      obtain ⟨x | k, rfl⟩ := N.points.surjective x
      · obtain ⟨y | k, rfl⟩ := N.points.surjective y
        · exact h x y (by simpa using hx) (by simpa using hy) (hl.mpr hs)
        · simp only [points_inr] at hy; omega
      · simp only [points_inr] at hx; omega
    · exact fun h x y hx hy hs => h (N.points (.inl x)) (N.points (.inl y)) (by simp [hx])
        (by simp [hy]) (hl.mp hs)
  · have key := fun k : Fin N.links.length =>
      linkConstraints_iff (K := K) (s := s) (t := t) k (Int.cast_le.mp (hN.lower_le_upper k))
    refine (forall_congr' fun k => (key k).symm).trans ⟨fun h q hq => ?_, fun h k => ?_⟩
    · obtain ⟨hlt, e⟩ := List.mem_zipIdx' (x := q.1) (i := q.2) hq
      rw [e]
      exact h ⟨q.2, hlt⟩
    · exact h (N.links[k], k.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))

private theorem compile_iff (hN : (N.toCSTNU K).WellFormed) :
    N.compile ∈ ConditionalNetwork.dynamicallyConsistent K ↔
      ∃ h, (N.toCSTNU K).IsDynamicallyControllable h := by
  have hn : N.compile.observations.Nodup := by
    refine ConditionalNetwork.nodup_of_obs_injective ?_
    have : N.compile.obs = N.points ∘ Sum.map N.base.obs id ∘ N.props.symm := by
      funext p
      simpa using obs_props (N.props.symm p)
    rw [this]
    exact N.points.injective.comp ((hN.obs_injective.sumMap Function.injective_id).comp
      N.props.symm.injective)
  refine (and_iff_right hn).trans (exists_congr fun h => ?_)
  rw [← CSTNU.toConditional_iff hN]
  exact (CSTN.isDynamicallyConsistent_congr N.points N.props rfl obs_props
    (compile_meets_iff hN)).symm

end Correct

/-- A network in which two propositions have the same observation. -/
private def noNetwork : ConditionalNetwork := ⟨0, [0, 0], [], []⟩

/-- The reduction. -/
private def reduce (N : UncertainNetwork) : ConditionalNetwork :=
  if N.isWellFormed then N.compile else noNetwork

private theorem reduce_mem_iff (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (N : UncertainNetwork) :
    N ∈ dynamicallyControllable K ↔ reduce N ∈ ConditionalNetwork.dynamicallyConsistent K := by
  unfold reduce
  split_ifs with h
  · have hN := isWellFormed_iff (K := K) |>.mp h
    exact (and_iff_right hN).trans (compile_iff hN).symm
  · exact iff_of_false (fun hN => h (isWellFormed_iff.mpr hN.1)) fun hN => by
      simpa [noNetwork] using hN.1

/-! ### Polynomial time -/

open scoped ConditionalNetwork

private theorem poly_isWellFormed : ComputableInPolyTime isWellFormed enc encBool := by
  have h1 : ComputableInPolyTime (fun N : UncertainNetwork =>
      decide N.network.observations.Nodup) enc encBool := .decide_nodup (by polytime)
  have h2 : ComputableInPolyTime (fun N : UncertainNetwork =>
      decide (N.links.map ContingentLink.target).Nodup) enc encBool :=
    .decide_nodup (encA := encNat) (by polytime)
  unfold isWellFormed
  polytime

private theorem poly_linkConstraints : ComputableInPolyTime
    (fun q : UncertainNetwork × (ContingentLink × ℕ) =>
      linkConstraints q.1.network.observations.length q.2.1 q.2.2)
    (encProd enc (encProd encContingentLink encUnary)) (encList encConditionalConstraint) := by
  have hk : ComputableInPolyTime (fun q : UncertainNetwork × (ContingentLink × ℕ) => q.2.2)
      (encProd enc (encProd encContingentLink encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by polytime)
  unfold linkConstraints
  polytime

private theorem poly_compile : ComputableInPolyTime compile enc ConditionalNetwork.enc := by
  have h1 : ComputableInPolyTime (fun N : UncertainNetwork => List.range N.links.length) enc
      (encList encNat) := .range_binary' (by polytime)
  have h2 : ComputableInPolyTime (fun N : UncertainNetwork => N.links.zipIdx.flatMap fun q =>
      linkConstraints N.network.observations.length q.1 q.2) enc
      (encList encConditionalConstraint) :=
    .flatMapWithInput ((ComputableInPolyTime.zipIdx _).comp (by polytime)) poly_linkConstraints
  unfold compile base
  polytime

private theorem poly_reduce : ComputableInPolyTime reduce enc ConditionalNetwork.enc := by
  have h1 := poly_isWellFormed
  have h2 := poly_compile
  unfold reduce
  polytime

/-! ### The results -/

section Results
variable (K : Type*) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Observations can replace uncertain durations in polynomial time.** -/
public theorem dynamicallyControllable_reducible : PolyTimeReducible enc ConditionalNetwork.enc
    (dynamicallyControllable K) (ConditionalNetwork.dynamicallyConsistent K) :=
  ⟨reduce, poly_reduce, reduce_mem_iff K⟩

/-- Networks without links are a special case. -/
private theorem mk_nil_mem_iff (N : ConditionalNetwork) :
    N ∈ ConditionalNetwork.dynamicallyConsistent K ↔
      (⟨N, []⟩ : UncertainNetwork) ∈ dynamicallyControllable K := by
  have hb : base ⟨N, []⟩ = N := by simp [base]
  have : IsEmpty (Fin (⟨N, []⟩ : UncertainNetwork).links.length) := Fin.isEmpty
  have hw : N.observations.Nodup ↔ (toCSTNU K ⟨N, []⟩).WellFormed := by
    rw [← isWellFormed_iff]; simp [isWellFormed]
  refine and_congr hw (exists_congr fun h => ?_)
  refine .trans ?_ (CSTNU.isDynamicallyControllableOn_iff_of_isEmpty
    ⟨isEmptyElim, fun k => isEmptyElim k⟩).symm
  change _ ↔ ((base ⟨N, []⟩).toCSTN K).IsDynamicallyConsistent h
  rw [hb]

/-- **Dynamic controllability is in `PSPACE`.** -/
public theorem dynamicallyControllable_mem_PSPACE : dynamicallyControllable K ∈ PSPACE enc :=
  (dynamicallyControllable_reducible K).mem_PSPACE
    (ConditionalNetwork.dynamicallyConsistent_mem_PSPACE K)

/-- **Dynamic controllability is `PSPACE`-complete.** -/
public theorem dynamicallyControllable_pspaceComplete :
    PSPACEComplete enc (dynamicallyControllable K) :=
  ⟨dynamicallyControllable_mem_PSPACE K,
    (ConditionalNetwork.dynamicallyConsistent_pspaceHard K).trans
      ⟨fun N => ⟨N, []⟩, by polytime, mk_nil_mem_iff K⟩⟩

end Results

end UncertainNetwork

end Cslib.Complexity
