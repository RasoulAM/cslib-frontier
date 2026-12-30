/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.RegisterNetwork
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Information in registers behind a moving cut

A matrix `M` is hidden in the edge weights of networks `net M i`, one network for each row `i`. An
algorithm is started on all of them from a configuration `C M` that does not depend on `i`. If after
`ℓ` rounds the registers of some nodes `x j` reveal the row `i`, then the registers have carried the
whole matrix.

They can do so in two ways. The nodes `x j` lie in a region `B 0` in which the networks do not
depend on `M`, so the start configuration of this region may hold information on all rows at once.
Information on a single row can also enter the region during the rounds. The region shrinks from
round to round, and a node of `B (t + 1)` reads in round `t` only registers of `B t` and of a small
set `E t` of nodes outside. This gives an upper bound on the number of matrices in terms of the
number of register values.

## Main results

* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm.card_pow_le_of_cut`: the bound
  `|α| ^ (|ι| * |κ|) ≤ |R| ^ (|B 0| + |ι| * ∑ t < ℓ, |E t|)` for matrices with rows in `ι`, columns
  in `κ` and entries in `α`.

The theorem and its proof are original to this development.
-/

public section

namespace Cslib.Distributed.SelfStabilization.RegisterAlgorithm

variable {n : ℕ} {R : Type*}

/-- The new register of a node other than the source depends only on its weights, its register and
the registers of its neighbours. -/
private lemma next_congr (A : RegisterAlgorithm n R) {N N' : RegisterNetwork n} {c c' : Fin n → R}
    {v : Fin n} (hs : v ≠ N.source) (hs' : v ≠ N'.source) (hw : N.weight v = N'.weight v)
    (hv : c v = c' v) (hu : ∀ u, (N.weight v u).isSome → c u = c' u) :
    A.next N c v = A.next N' c' v := by
  simp only [next, decide_eq_false hs, decide_eq_false hs', hv, ← hw]
  congr 1
  funext u
  cases h : N.weight v u with
  | none => rfl
  | some a => simp [hu u (by simp [h])]

/-- Two executions agree on the shrinking region `B` if they start with the same registers there and
agree on the nodes `E t` that the region reads from outside. -/
private lemma iterate_next_eq {A : RegisterAlgorithm n R} {N N' : RegisterNetwork n}
    {c c' : Fin n → R} {B E : ℕ → Finset (Fin n)} {ℓ : ℕ} (hB : Antitone B)
    (hs : N.source ∉ B 0) (hs' : N'.source ∉ B 0) (hw : ∀ v ∈ B 0, N.weight v = N'.weight v)
    (hE : ∀ t < ℓ, ∀ v ∈ B (t + 1), ∀ u, (N.weight v u).isSome → u ∈ B t ∨ u ∈ E t)
    (h0 : ∀ v ∈ B 0, c v = c' v)
    (hm : ∀ t < ℓ, ∀ u ∈ E t, (A.next N)^[t] c u = (A.next N')^[t] c' u) :
    ∀ t ≤ ℓ, ∀ v ∈ B t, (A.next N)^[t] c v = (A.next N')^[t] c' v := by
  intro t
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    intro ht v hv
    have hv0 := hB (Nat.zero_le _) hv
    have ih := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact next_congr A (fun h => hs (h ▸ hv0)) (fun h => hs' (h ▸ hv0)) (hw v hv0)
      (ih v (hB t.le_succ hv)) fun u hu => (hE t ht v hv u hu).elim (ih u) (hm t ht u)

/-- **Registers behind a moving cut.** The networks `net M i` have the same weights at the nodes of
`B 0` for all matrices `M`. In round `t` the nodes of `B (t + 1)` read only registers of `B t` and
`E t`. If the registers of the nodes `x j` in `B ℓ` determine the entries `M i j` after `ℓ` rounds
from the configuration `C M`, then the number of matrices is at most the number of values of the
registers of `B 0` at the start and of the registers of all `E t`, `t < ℓ`, for every row. -/
theorem card_pow_le_of_cut {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype R]
    (A : RegisterAlgorithm n R) (net : (ι → κ → α) → ι → RegisterNetwork n)
    (C : (ι → κ → α) → Fin n → R) {B E : ℕ → Finset (Fin n)} {ℓ : ℕ} (x : κ → Fin n)
    (hB : Antitone B) (hs : ∀ M i, (net M i).source ∉ B 0)
    (hw : ∀ M M' i, ∀ v ∈ B 0, (net M i).weight v = (net M' i).weight v)
    (hE : ∀ M i, ∀ t < ℓ, ∀ v ∈ B (t + 1), ∀ u,
      ((net M i).weight v u).isSome → u ∈ B t ∨ u ∈ E t)
    (hx : ∀ j, x j ∈ B ℓ)
    (hM : ∀ M M' i j, (A.next (net M i))^[ℓ] (C M) (x j) = (A.next (net M' i))^[ℓ] (C M') (x j) →
      M i j = M' i j) :
    Fintype.card α ^ (Fintype.card ι * Fintype.card κ) ≤
      Fintype.card R ^ ((B 0).card + Fintype.card ι * ∑ t ∈ Finset.range ℓ, (E t).card) := by
  classical
  let f : (ι → κ → α) → (B 0 → R) × (ι → (Σ t : Fin ℓ, E t) → R) := fun M =>
    (fun v => C M v, fun i q => (A.next (net M i))^[q.1] (C M) q.2)
  have hf : Function.Injective f := by
    intro M M' h
    obtain ⟨h0, hm⟩ := Prod.mk.inj h
    funext i j
    exact hM M M' i j <| iterate_next_eq hB (hs M i) (hs M' i) (hw M M' i) (hE M i)
      (fun v hv => congrFun h0 ⟨v, hv⟩)
      (fun t ht u hu => congrFun (congrFun hm i) ⟨⟨t, ht⟩, ⟨u, hu⟩⟩) ℓ le_rfl _ (hx j)
  have h := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_sigma, ← pow_mul,
    ← pow_add] at h
  rwa [Finset.sum_range, mul_comm (Fintype.card ι) (Fintype.card κ), mul_comm (Fintype.card ι)]

end Cslib.Distributed.SelfStabilization.RegisterAlgorithm
