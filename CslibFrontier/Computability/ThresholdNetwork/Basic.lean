/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF

/-!
# Recurrent threshold networks with edge latencies

A recurrent network of linear threshold units in discrete time. Every edge has a latency: a unit
that fires in round `σ` acts on its target in round `σ + ℓ`. With all latencies `1` this is the
usual synchronous recurrent threshold network. Units have no state besides their firing, and
self-loops always have latency `1`, so a unit can hold its own activity.

The first theorem on the model says that waiting needs units. Suppose that the latencies are
unknown to the network, fixed over time, and between `1` and `L`. If a unit fires for some
latencies, and never before round `t`, then at least `min t L` units lie outside the initial set.
The chain of `n + 1` units attains the bound.

For the proof, let layer `0` be the initial set, and let layer `k + 1` add the units that the
positive weights from layer `k` can bring to their threshold. The layers stop growing after `n`
steps, where `n` is the number of units outside the initial set. If the target lies in no layer, it
never fires. If its first layer is `k ≤ n`, then there are latencies for which every unit of a first
layer `j ≤ n` fires in round `j` and not earlier: excitatory edges are timed to arrive exactly then,
and inhibitory edges one round too late.

## Main definitions

* `Cslib.ThresholdNetwork`: weights, nonnegative thresholds and the initially firing units.
* `Cslib.ThresholdNetwork.edgeLatency`: the latency of an edge, `1` for self-loops.
* `Cslib.ThresholdNetwork.fires`: whether a unit fires in a round.
* `Cslib.ThresholdNetwork.arrivals`: the sources whose spikes reach a unit in a round.
* `Cslib.ThresholdNetwork.chain`: the chain of `n + 1` units.

## Main results

* `Cslib.ThresholdNetwork.fires_succ`: a unit fires iff its threshold gate accepts the arrivals.
* `Cslib.ThresholdNetwork.never_fires_or_exists_fires_le`: a unit outside the initial set never
  fires, or it fires early for some latencies.
* `Cslib.ThresholdNetwork.min_le_card_compl_initial`: waiting needs units.
* `Cslib.ThresholdNetwork.exists_fires_chain_last` and
  `Cslib.ThresholdNetwork.not_fires_chain_last`: the chain attains the bound.

## References

* [S. Senge, *Synchronizing Spiking Networks with Fixed Edge Latencies Takes Θ(n+L)
  Neurons*][Senge2026]
-/

public section

namespace Cslib

open Finset Circuits.Boolean.WeightedThreshold

/-- A recurrent network of linear threshold units on the finite type `V`. -/
structure ThresholdNetwork (V : Type*) where
  /-- The weight of the edge from the first to the second unit. -/
  weight : V → V → ℝ
  /-- The threshold of each unit. -/
  threshold : V → ℝ
  /-- Thresholds are nonnegative. -/
  threshold_nonneg : ∀ v, 0 ≤ threshold v
  /-- The units that fire in round `0`. -/
  initial : Finset V

namespace ThresholdNetwork

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The latency of the edge from `u` to `v`. Self-loops have latency `1`. -/
@[expose] def edgeLatency (ℓ : V → V → ℕ) (u v : V) : ℕ := if u = v then 1 else ℓ u v

omit [Fintype V] in
@[simp]
theorem edgeLatency_self (ℓ : V → V → ℕ) (v : V) : edgeLatency ℓ v v = 1 := by
  simp [edgeLatency]

omit [Fintype V] in
theorem edgeLatency_of_ne (ℓ : V → V → ℕ) {u v : V} (h : u ≠ v) : edgeLatency ℓ u v = ℓ u v := by
  simp [edgeLatency, h]

/-- Whether unit `v` fires in round `τ` when the edges have latencies `ℓ`. Edges between different
units whose latency is `0` carry no signal. See `fires_zero` and `fires_succ`. -/
noncomputable def fires (N : ThresholdNetwork V) (ℓ : V → V → ℕ) : ℕ → V → Bool
  | 0, v => decide (v ∈ N.initial)
  | τ + 1, v => ltfEval (fun u => N.weight u v) (N.threshold v) fun u =>
      if _h : 1 ≤ edgeLatency ℓ u v ∧ edgeLatency ℓ u v ≤ τ + 1 then
        fires N ℓ (τ + 1 - edgeLatency ℓ u v) u
      else false
termination_by τ => τ
decreasing_by omega

/-- The units `u` whose signal reaches `v` in round `τ`. -/
@[expose] noncomputable def arrivals (N : ThresholdNetwork V) (ℓ : V → V → ℕ) (τ : ℕ) (v u : V) :
    Bool :=
  decide (1 ≤ edgeLatency ℓ u v ∧ edgeLatency ℓ u v ≤ τ ∧ N.fires ℓ (τ - edgeLatency ℓ u v) u)

variable (N : ThresholdNetwork V) (ℓ : V → V → ℕ)

/-- In round `0` exactly the initial units fire. -/
theorem fires_zero (v : V) : N.fires ℓ 0 v ↔ v ∈ N.initial := by
  rw [fires, decide_eq_true_iff]

/-- In a later round a unit fires iff its threshold gate accepts the arriving signals. -/
theorem fires_succ (τ : ℕ) (v : V) :
    N.fires ℓ (τ + 1) v =
      ltfEval (fun u => N.weight u v) (N.threshold v) (N.arrivals ℓ (τ + 1) v) := by
  rw [fires]
  congr 1
  funext u
  by_cases h : 1 ≤ edgeLatency ℓ u v ∧ edgeLatency ℓ u v ≤ τ + 1
  · simp [arrivals, h]
  · have h' : ¬ (1 ≤ edgeLatency ℓ u v ∧ edgeLatency ℓ u v ≤ τ + 1 ∧
        N.fires ℓ (τ + 1 - edgeLatency ℓ u v) u) := fun h2 => h ⟨h2.1, h2.2.1⟩
    simp only [arrivals, h, h', dite_false, decide_false]

/-- In a later round a unit fires iff the weights of the arriving signals reach its threshold. -/
theorem fires_succ_iff (τ : ℕ) (v : V) :
    N.fires ℓ (τ + 1) v ↔
      N.threshold v ≤ ∑ u, if N.arrivals ℓ (τ + 1) v u then N.weight u v else 0 := by
  have h : ∀ u, N.weight u v * ((N.arrivals ℓ (τ + 1) v u).toNat : ℝ) =
      if N.arrivals ℓ (τ + 1) v u then N.weight u v else 0 := by
    intro u
    cases N.arrivals ℓ (τ + 1) v u <;> simp
  rw [fires_succ, ltfEval, decide_eq_true_iff, sum_congr rfl fun u _ => h u]

/-- `arrivals` as a proposition. -/
theorem arrivals_iff (τ : ℕ) (v u : V) :
    N.arrivals ℓ τ v u ↔ 1 ≤ edgeLatency ℓ u v ∧ edgeLatency ℓ u v ≤ τ ∧
      N.fires ℓ (τ - edgeLatency ℓ u v) u := by
  rw [arrivals, decide_eq_true_iff]

/-! ### Layers -/

/-- The initial set, then all units that positive weights from the layer before can bring to their
threshold. -/
private noncomputable def layer : ℕ → Finset V
  | 0 => N.initial
  | k + 1 => layer k ∪ univ.filter fun v => N.threshold v ≤ ∑ u ∈ layer k, max (N.weight u v) 0

private lemma mem_layer_succ {k : ℕ} {v : V} : v ∈ N.layer (k + 1) ↔
    v ∈ N.layer k ∨ N.threshold v ≤ ∑ u ∈ N.layer k, max (N.weight u v) 0 := by
  rw [layer, mem_union, mem_filter]
  simp only [mem_univ, true_and]

private lemma layer_mono : Monotone N.layer :=
  monotone_nat_of_le_succ fun _ _ hv => N.mem_layer_succ.2 (Or.inl hv)

private lemma layer_stable {k : ℕ} (h : N.layer (k + 1) = N.layer k) (j : ℕ) :
    N.layer (k + j) = N.layer k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : N.layer (k + j + 1) = N.layer (k + 1) := by
      rw [layer, ih, ← layer]
    rw [← add_assoc, e, h]

/-- The layers stop growing after as many steps as there are units outside the initial set. -/
private lemma layer_subset (k : ℕ) : N.layer k ⊆ N.layer #N.initialᶜ := by
  have hn := card_add_card_compl N.initial
  have key : ∃ i ≤ #N.initialᶜ, N.layer (i + 1) = N.layer i := by
    by_contra hcon
    push Not at hcon
    have grow : ∀ i ≤ #N.initialᶜ + 1, #N.initial + i ≤ #(N.layer i) := by
      intro i
      induction i with
      | zero => intro _; simp [layer]
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : N.layer i ⊂ N.layer (i + 1) :=
          (N.layer_mono (Nat.le_succ i)).ssubset_of_ne fun e => hcon i (by omega) e.symm
        have h3 := card_lt_card h2
        omega
    have h4 := grow _ le_rfl
    have h5 := card_le_univ (N.layer (#N.initialᶜ + 1))
    omega
  obtain ⟨i, hi, he⟩ := key
  rcases le_total k i with h | h
  · exact N.layer_mono (h.trans hi)
  · have h1 := N.layer_stable he (k - i)
    rw [show i + (k - i) = k by omega] at h1
    rw [h1]
    exact N.layer_mono hi

/-- A unit outside all layers never fires. -/
private lemma mem_layer_of_fires (τ : ℕ) :
    ∀ v, N.fires ℓ τ v → v ∈ N.layer #N.initialᶜ := by
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v hv
    cases τ with
    | zero => exact N.layer_mono (Nat.zero_le _) ((N.fires_zero ℓ v).1 hv)
    | succ τ =>
      refine N.layer_subset (#N.initialᶜ + 1) (N.mem_layer_succ.2 (Or.inr ?_))
      refine ((N.fires_succ_iff ℓ τ v).1 hv).trans ?_
      rw [← sum_subset (subset_univ (N.layer #N.initialᶜ))]
      · refine sum_le_sum fun u _ => ?_
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      · intro u _ hu
        refine ite_eq_right fun ha => hu ?_
        obtain ⟨h1, h2, h3⟩ := (N.arrivals_iff ℓ _ v u).1 ha
        exact ih _ (by omega) u h3

/-! ### Latencies for which every unit fires as early as its layer -/

open scoped Classical in
/-- The first layer that contains `v`, and `n + 1` if there is none, where `n` is the number of
units outside the initial set. -/
private noncomputable def rank (v : V) : ℕ :=
  if h : ∃ k, v ∈ N.layer k then Nat.find h else #N.initialᶜ + 1

private lemma rank_le_iff {k : ℕ} (hk : k ≤ #N.initialᶜ) (v : V) :
    N.rank v ≤ k ↔ v ∈ N.layer k := by
  classical
  unfold rank
  split_ifs with h
  · exact ⟨fun h1 => N.layer_mono h1 (Nat.find_spec h), fun h1 => Nat.find_min' h h1⟩
  · exact ⟨fun h1 => by omega, fun h1 => absurd ⟨k, h1⟩ h⟩

/-- Excitatory edges arrive in the round of the rank of their target, inhibitory edges one round
later. Edges that do not lead to a later layer get the largest latency. -/
private noncomputable def rankLatency (u v : V) : ℕ :=
  if N.rank u < N.rank v ∧ N.rank v ≤ #N.initialᶜ then
    if 0 ≤ N.weight u v then N.rank v - N.rank u else N.rank v - N.rank u + 1
  else #N.initialᶜ + 1

private lemma rankLatency_bounds (u v : V) :
    1 ≤ N.rankLatency u v ∧ N.rankLatency u v ≤ #N.initialᶜ + 1 := by
  unfold rankLatency
  split_ifs <;> omega

/-- Up to round `τ` every unit is silent before its rank and fires in the round of its rank. -/
private def FollowsRank (τ : ℕ) : Prop :=
  ∀ σ ≤ τ, ∀ u, (σ < N.rank u → ¬ N.fires N.rankLatency σ u) ∧
    (σ = N.rank u → N.fires N.rankLatency σ u)

private lemma not_fires_of_lt_rank {τ : ℕ} (hτ : τ + 1 ≤ #N.initialᶜ) (ih : N.FollowsRank τ)
    {v : V} (hv : τ + 1 < N.rank v) : ¬ N.fires N.rankLatency (τ + 1) v := by
  have hsum : ∑ u, (if N.arrivals N.rankLatency (τ + 1) v u then N.weight u v else 0) = 0 := by
    refine sum_eq_zero fun u _ => ite_eq_right fun ha => ?_
    obtain ⟨h1, h2, h3⟩ := (N.arrivals_iff _ _ v u).1 ha
    by_cases huv : u = v
    · subst huv
      rw [edgeLatency_self] at h3
      exact (ih τ le_rfl u).1 (by omega) h3
    · rw [edgeLatency_of_ne _ huv] at h1 h2 h3
      refine (ih _ (by omega) u).1 ?_ h3
      unfold rankLatency at h2 ⊢
      split_ifs at h2 ⊢ <;> omega
  rw [fires_succ_iff, hsum, not_le]
  refine (N.threshold_nonneg v).lt_of_ne fun h => ?_
  have h1 : v ∈ N.layer 1 := by
    refine N.mem_layer_succ.2 (Or.inr ?_)
    rw [← h]
    exact sum_nonneg fun u _ => le_max_right _ _
  have h2 := (N.rank_le_iff (by omega) v).2 h1
  omega

private lemma fires_of_eq_rank {τ : ℕ} (hτ : τ + 1 ≤ #N.initialᶜ) (ih : N.FollowsRank τ)
    {v : V} (hv : τ + 1 = N.rank v) : N.fires N.rankLatency (τ + 1) v := by
  have hnot : v ∉ N.layer τ := fun h => by
    have := (N.rank_le_iff (by omega) v).2 h
    omega
  have hin : v ∈ N.layer (τ + 1) := (N.rank_le_iff hτ v).1 (by omega)
  rw [fires_succ_iff]
  refine ((N.mem_layer_succ.1 hin).resolve_left hnot).trans (le_of_eq ?_)
  rw [← sum_subset (subset_univ (N.layer τ))]
  · refine sum_congr rfl fun u hu => ?_
    have hru : N.rank u ≤ τ := (N.rank_le_iff (by omega) u).2 hu
    have huv : u ≠ v := fun h => hnot (h ▸ hu)
    have hlat := edgeLatency_of_ne N.rankLatency huv
    by_cases hw : 0 ≤ N.weight u v
    · have h5 : N.rankLatency u v = N.rank v - N.rank u := by
        unfold rankLatency
        split_ifs <;> omega
      have h6 : τ + 1 - N.rankLatency u v = N.rank u := by omega
      have h7 : N.arrivals N.rankLatency (τ + 1) v u := by
        rw [arrivals_iff, hlat, h6]
        exact ⟨by omega, by omega, (ih _ hru u).2 rfl⟩
      rw [ite_eq_left h7, max_eq_left hw]
    · have h5 : N.rankLatency u v = N.rank v - N.rank u + 1 := by
        unfold rankLatency
        split_ifs <;> omega
      have h7 : ¬ N.arrivals N.rankLatency (τ + 1) v u := by
        rw [arrivals_iff, hlat]
        rintro ⟨h1, h2, h3⟩
        exact (ih _ (by omega) u).1 (by omega) h3
      rw [ite_eq_right h7, max_eq_right (le_of_not_ge hw)]
  · intro u _ hu
    have hu' : ¬ N.rank u ≤ τ := fun h => hu ((N.rank_le_iff (by omega) u).1 h)
    refine ite_eq_right fun ha => ?_
    obtain ⟨h1, h2, h3⟩ := (N.arrivals_iff _ _ v u).1 ha
    exact (ih _ (by omega) u).1 (by omega) h3

private lemma followsRank (τ : ℕ) (hτ : τ ≤ #N.initialᶜ) : N.FollowsRank τ := by
  induction τ with
  | zero =>
    intro σ hσ u
    obtain rfl : σ = 0 := by omega
    have h0 := N.rank_le_iff (Nat.zero_le _) u
    rw [layer] at h0
    rw [fires_zero]
    exact ⟨fun h1 h2 => by have := h0.2 h2; omega, fun h1 => h0.1 (by omega)⟩
  | succ τ ih =>
    intro σ hσ u
    have ih' := ih (by omega)
    rcases Nat.lt_or_eq_of_le hσ with h | rfl
    · exact ih' σ (by omega) u
    · exact ⟨N.not_fires_of_lt_rank hτ ih', N.fires_of_eq_rank hτ ih'⟩

/-! ### Waiting needs units -/

/-- Let `n` be the number of units outside the initial set, and let `y` be one of them. Then `y`
never fires, whatever the latencies are, or there are latencies between `1` and `n + 1` for which
`y` fires in one of the rounds `1, …, n`. -/
theorem never_fires_or_exists_fires_le {y : V} (hy : y ∉ N.initial) :
    (∀ ℓ τ, ¬ N.fires ℓ τ y) ∨
      ∃ ℓ : V → V → ℕ, (∀ u v, 1 ≤ ℓ u v ∧ ℓ u v ≤ #N.initialᶜ + 1) ∧
        ∃ τ, 1 ≤ τ ∧ τ ≤ #N.initialᶜ ∧ N.fires ℓ τ y := by
  by_cases h : y ∈ N.layer #N.initialᶜ
  · right
    have h1 : N.rank y ≤ #N.initialᶜ := (N.rank_le_iff le_rfl y).2 h
    have h2 : N.rank y ≠ 0 := fun h0 => hy (by
      have := (N.rank_le_iff (Nat.zero_le _) y).1 (by omega)
      rwa [layer] at this)
    exact ⟨N.rankLatency, N.rankLatency_bounds, N.rank y, by omega, h1,
      (N.followsRank _ h1 _ le_rfl y).2 rfl⟩
  · exact Or.inl fun ℓ τ hf => h (N.mem_layer_of_fires ℓ τ y hf)

/-- **Waiting needs units.** If a unit fires for some latencies, and never before round `t` for
latencies between `1` and `L`, then at least `min t L` units lie outside the initial set. -/
theorem min_le_card_compl_initial {t L : ℕ} {y : V} (hfire : ∃ ℓ τ, N.fires ℓ τ y)
    (hlate : ∀ ℓ : V → V → ℕ, (∀ u v, 1 ≤ ℓ u v ∧ ℓ u v ≤ L) → ∀ τ < t, ¬ N.fires ℓ τ y) :
    min t L ≤ #N.initialᶜ := by
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  have hy : y ∉ N.initial := fun hy =>
    hlate (fun _ _ => 1) (fun _ _ => ⟨le_rfl, by omega⟩) 0 (by omega) ((N.fires_zero _ y).2 hy)
  rcases N.never_fires_or_exists_fires_le hy with h | ⟨ℓ, hℓ, τ, _, h2, h3⟩
  · obtain ⟨ℓ, τ, hτ⟩ := hfire
    exact h ℓ τ hτ
  · exact hlate ℓ (fun u v => ⟨(hℓ u v).1, by have := (hℓ u v).2; omega⟩) τ (by omega) h3

/-! ### The chain -/

/-- The chain `0 → 1 → ⋯ → n` with weights and thresholds `1`, started at `0`. -/
@[expose] noncomputable def chain (n : ℕ) : ThresholdNetwork (Fin (n + 1)) where
  weight u v := if v.val = u.val + 1 then 1 else 0
  threshold _ := 1
  threshold_nonneg _ := zero_le_one
  initial := {0}

/-- The chain has `n` units outside the initial set. -/
theorem card_compl_initial_chain (n : ℕ) : #(chain n).initialᶜ = n := by
  simp [chain, card_compl]

private lemma val_le_of_fires_chain (n : ℕ) (ℓ : Fin (n + 1) → Fin (n + 1) → ℕ) (τ : ℕ) :
    ∀ v, (chain n).fires ℓ τ v → v.val ≤ τ := by
  induction τ using Nat.strong_induction_on with
  | _ τ ih =>
    intro v hv
    cases τ with
    | zero =>
      have h : v = 0 := by simpa [chain] using ((chain n).fires_zero ℓ v).1 hv
      simp [h]
    | succ τ =>
      by_contra hcon
      have h0 : ∑ u, (if (chain n).arrivals ℓ (τ + 1) v u then (chain n).weight u v else 0)
          = 0 := by
        refine sum_eq_zero fun u _ => ?_
        split_ifs with ha
        · obtain ⟨h1, h2, h3⟩ := ((chain n).arrivals_iff ℓ _ v u).1 ha
          have h4 := ih _ (by omega) u h3
          exact ite_eq_right (by omega)
        · rfl
      have h1 := ((chain n).fires_succ_iff ℓ τ v).1 hv
      rw [h0] at h1
      exact absurd h1 (by simp [chain])

private lemma exists_fires_chain (n : ℕ) {ℓ : Fin (n + 1) → Fin (n + 1) → ℕ}
    (hℓ : ∀ u v, 1 ≤ ℓ u v) (k : ℕ) (hk : k < n + 1) : ∃ τ, (chain n).fires ℓ τ ⟨k, hk⟩ := by
  induction k with
  | zero => exact ⟨0, ((chain n).fires_zero ℓ _).2 (by simp [chain])⟩
  | succ k ih =>
    obtain ⟨σ, hσ⟩ := ih (by omega)
    have huv : (⟨k, by omega⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by simp
    have h1 := hℓ ⟨k, by omega⟩ ⟨k + 1, hk⟩
    obtain ⟨m, hm⟩ : ∃ m, σ + ℓ ⟨k, by omega⟩ ⟨k + 1, hk⟩ = m + 1 :=
      ⟨σ + ℓ ⟨k, by omega⟩ ⟨k + 1, hk⟩ - 1, by omega⟩
    refine ⟨m + 1, ((chain n).fires_succ_iff ℓ m _).2 ?_⟩
    have ha : (chain n).arrivals ℓ (m + 1) ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
      rw [arrivals_iff, edgeLatency_of_ne ℓ huv, ← hm, Nat.add_sub_cancel]
      exact ⟨h1, by omega, hσ⟩
    have hnn : ∀ u ∈ (univ : Finset (Fin (n + 1))), (0 : ℝ) ≤
        if (chain n).arrivals ℓ (m + 1) ⟨k + 1, hk⟩ u then (chain n).weight u ⟨k + 1, hk⟩
        else 0 := by
      intro u _
      unfold chain
      dsimp only
      split_ifs <;> norm_num
    refine le_trans (le_of_eq ?_) (single_le_sum hnn (mem_univ ⟨k, by omega⟩))
    rw [ite_eq_left ha]
    simp [chain]

/-- The last unit of the chain fires for all latencies that are at least `1`. -/
theorem exists_fires_chain_last (n : ℕ) {ℓ : Fin (n + 1) → Fin (n + 1) → ℕ}
    (hℓ : ∀ u v, 1 ≤ ℓ u v) : ∃ τ, (chain n).fires ℓ τ (Fin.last n) :=
  exists_fires_chain n hℓ n (Nat.lt_succ_self n)

/-- The last unit of the chain is silent before round `n`. With `card_compl_initial_chain` and
`exists_fires_chain_last` this shows that `min_le_card_compl_initial` is attained for `t = n`. -/
theorem not_fires_chain_last (n : ℕ) (ℓ : Fin (n + 1) → Fin (n + 1) → ℕ) {τ : ℕ} (hτ : τ < n) :
    ¬ (chain n).fires ℓ τ (Fin.last n) := fun h => by
  have := val_le_of_fires_chain n ℓ τ _ h
  rw [Fin.val_last] at this
  omega

end ThresholdNetwork

end Cslib
