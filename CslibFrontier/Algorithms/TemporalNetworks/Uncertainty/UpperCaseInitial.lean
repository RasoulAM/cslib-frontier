/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseSize
import Mathlib.Order.Int.LeastGreatest

/-!
# The first potential of the upper-case checker

The Bellman–Ford algorithm on a list of arcs, in place: all values start at `0`, and a pass
lowers the value at the end of each arc to what the arc allows. If the arcs have a potential, then
`n` passes find the greatest one that is not positive. Each pass reaches it at one more vertex,
because otherwise it could be raised by `1` at all the others.

## Main results

* `STNU.relaxPass_iterate_isPotential`: `n` passes find a potential, if there is one.
* `STNU.le_relaxPass_iterate`: they are at least every potential that is not positive.
* `STNU.neg_le_relaxPass_iterate`: they are not too small even if there is no potential.
* `STNU.relaxPass_iterate_spec`: for the arcs of a network, they are a potential with values from
  `-n * W` to `0`, if there is one.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

variable {n : ℕ}

/-- Lower the value at the end of an arc `(p, q, c)` to what the arc allows. -/
@[expose] def relaxArc (h : Fin n → ℤ) : Fin n × Fin n × ℤ → Fin n → ℤ
  | (p, q, c) => Function.update h q (min (h q) (h p + c))

/-- Lower the values along all arcs, one after the other. -/
@[expose] def relaxPass (A : List (Fin n × Fin n × ℤ)) (h : Fin n → ℤ) : Fin n → ℤ :=
  A.foldl relaxArc h

/-- The values `h` are a potential of the arcs `(p, q, c)`: `h q ≤ h p + c` for each of them. -/
@[expose] def IsPotential (A : List (Fin n × Fin n × ℤ)) (h : Fin n → ℤ) : Prop :=
  ShortestPaths.ArcGraph.IsFeasiblePotential (E := Fin n × Fin n × ℤ)
    ⟨fun (p, _, _) => p, fun (_, q, _) => q, fun (_, _, c) => c⟩ (· ∈ A) h

variable {A : List (Fin n × Fin n × ℤ)} {h s : Fin n → ℤ}

theorem isPotential_append {B : List (Fin n × Fin n × ℤ)} :
    IsPotential (A ++ B) h ↔ IsPotential A h ∧ IsPotential B h := by
  simp only [IsPotential, ShortestPaths.ArcGraph.IsFeasiblePotential, List.mem_append, or_imp,
    forall_and]

theorem isPotential_singleton {p q : Fin n} {c : ℤ} :
    IsPotential [(p, q, c)] h ↔ h q ≤ h p + c := by
  simp [IsPotential, ShortestPaths.ArcGraph.IsFeasiblePotential]

private theorem relaxArc_eq (h : Fin n → ℤ) (a : Fin n × Fin n × ℤ) :
    relaxArc h a = Function.update h a.2.1 (min (h a.2.1) (h a.1 + a.2.2)) := rfl

private theorem relaxArc_le (h : Fin n → ℤ) (a : Fin n × Fin n × ℤ) (p : Fin n) :
    relaxArc h a p ≤ h p := by
  rw [relaxArc_eq]
  by_cases hp : p = a.2.1
  · subst hp; simp
  · rw [Function.update_of_ne hp]

theorem relaxPass_le (A : List (Fin n × Fin n × ℤ)) (h : Fin n → ℤ) (p : Fin n) :
    relaxPass A h p ≤ h p := by
  induction A generalizing h with
  | nil => exact le_rfl
  | cons a A ih => exact (ih _).trans (relaxArc_le h a p)

private theorem relaxPass_le_of_mem {a : Fin n × Fin n × ℤ} (ha : a ∈ A) (h : Fin n → ℤ) :
    relaxPass A h a.2.1 ≤ h a.1 + a.2.2 := by
  induction A generalizing h with
  | nil => simp at ha
  | cons b A ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (relaxPass_le A _ _).trans (by simp [relaxArc_eq])
    · exact (ih ha _).trans (by have := relaxArc_le h b a.1; omega)

private theorem le_relaxPass (hs : IsPotential A s) (h : Fin n → ℤ) (hsh : ∀ p, s p ≤ h p)
    (p : Fin n) : s p ≤ relaxPass A h p := by
  induction A generalizing h with
  | nil => exact hsh p
  | cons a A ih =>
    refine ih (fun _ hb => hs _ (List.mem_cons_of_mem a hb)) _ fun q => ?_
    rw [relaxArc_eq]
    by_cases hq : q = a.2.1
    · subst hq
      rw [Function.update_self]
      have : s a.2.1 ≤ s a.1 + a.2.2 := hs _ (List.mem_cons_self (a := a))
      have := hsh a.1
      exact le_min (hsh _) (by omega)
    · rw [Function.update_of_ne hq]
      exact hsh q

theorem relaxPass_iterate_nonpos (A : List (Fin n × Fin n × ℤ)) (k : ℕ) (p : Fin n) :
    (relaxPass A)^[k] 0 p ≤ 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact (relaxPass_le A _ p).trans ih

/-- The values are at least every potential that is not positive. -/
theorem le_relaxPass_iterate (hs : IsPotential A s) (hs₀ : ∀ p, s p ≤ 0) (k : ℕ) (p : Fin n) :
    s p ≤ (relaxPass A)^[k] 0 p := by
  induction k generalizing p with
  | zero => exact hs₀ p
  | succ k ih => rw [Function.iterate_succ_apply']; exact le_relaxPass hs _ ih p

/-- **The passes find a potential**, if there is one. -/
theorem relaxPass_iterate_isPotential (hs : IsPotential A s) :
    IsPotential A ((relaxPass A)^[n] 0) := by
  classical
  -- Shift the potential below zero.
  obtain ⟨s, hs, hs₀⟩ : ∃ s, IsPotential A s ∧ ∀ p, s p ≤ 0 := by
    refine ⟨fun p => s p - (Finset.univ.sup fun q => (s q).toNat : ℕ), fun a ha => ?_, fun p => ?_⟩
    · have := hs a ha
      dsimp only at this ⊢
      omega
    · have : (s p).toNat ≤ _ := Finset.le_sup (f := fun q => (s q).toNat) (Finset.mem_univ p)
      dsimp only
      omega
  -- A potential `g` with the greatest sum.
  obtain ⟨_, ⟨g, ⟨hg, hg₀⟩, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ g : Fin n → ℤ, (IsPotential A g ∧ ∀ p, g p ≤ 0) ∧ ∑ p, g p = z)
    ⟨0, fun _ ⟨g, ⟨_, hg₀⟩, e⟩ => e ▸ Finset.sum_nonpos fun p _ => hg₀ p⟩ ⟨_, s, ⟨hs, hs₀⟩, rfl⟩
  have hge (k : ℕ) (p : Fin n) : g p ≤ (relaxPass A)^[k] 0 p := le_relaxPass_iterate hg hg₀ k p
  have hcard (k : ℕ) (hk : k ≤ n) :
      k ≤ (Finset.univ.filter fun p => (relaxPass A)^[k] 0 p = g p).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have ih := ih (by omega)
      set h := (relaxPass A)^[k] 0 with hh
      have hnext : (relaxPass A)^[k + 1] 0 = relaxPass A h := Function.iterate_succ_apply' ..
      have hsub : (Finset.univ.filter fun p => h p = g p) ⊆
          Finset.univ.filter fun p => (relaxPass A)^[k + 1] 0 p = g p := fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h₁ := hge (k + 1) p
        have h₂ : (relaxPass A)^[k + 1] 0 p ≤ h p := hnext ▸ relaxPass_le A h p
        omega
      by_cases hall : ∀ p, h p = g p
      · have : (Finset.univ.filter fun p => h p = g p) = Finset.univ := by simp [hall]
        rw [this] at hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      push Not at hall
      obtain ⟨v, hv⟩ := hall
      -- Raise `g` where the values are not yet final.
      let g' (p : Fin n) : ℤ := if h p = g p then g p else g p + 1
      have hsum : ∑ p, g p < ∑ p, g' p := Finset.sum_lt_sum
        (fun p _ => by simp only [g']; split_ifs <;> omega)
        ⟨v, Finset.mem_univ v, by simp [g', hv]⟩
      have hg'₀ (p : Fin n) : g' p ≤ 0 := by
        have h₁ : g p ≤ h p := hge k p
        have h₂ : h p ≤ 0 := relaxPass_iterate_nonpos A k p
        simp only [g']
        split_ifs <;> omega
      have hbad : ¬ IsPotential A g' := fun hg' => (hmax _ ⟨g', ⟨hg', hg'₀⟩, rfl⟩).not_gt hsum
      unfold IsPotential ShortestPaths.ArcGraph.IsFeasiblePotential at hbad
      push Not at hbad
      obtain ⟨⟨p, q, c⟩, ha, hlt⟩ := hbad
      dsimp only at hlt
      have h₁ : g q ≤ g p + c := hg _ ha
      have h₂ : relaxPass A h q ≤ h p + c := relaxPass_le_of_mem ha h
      have h₃ := hge (k + 1) q
      rw [hnext] at h₃
      have hpq : h p = g p ∧ h q ≠ g q := by
        simp only [g'] at hlt
        split_ifs at hlt <;> omega
      simp only [g', hpq.1, hpq.2, ite_true, ite_false] at hlt
      have hq : relaxPass A h q = g q := by omega
      refine ih.trans_lt (Finset.card_lt_card ⟨hsub, fun hsup => hpq.2 ?_⟩)
      have := hsup (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnext ▸ hq⟩)
      simpa using this
  have hall : (relaxPass A)^[n] 0 = g := by
    funext p
    have h := hcard n le_rfl
    have : (Finset.univ.filter fun p => (relaxPass A)^[n] 0 p = g p) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using h))
    have hp := Finset.mem_univ p
    rw [← this] at hp
    simpa using hp
  rw [hall]
  exact hg

/-- A pass lowers the values by at most `W` for each arc. -/
theorem sub_le_relaxPass {W : ℕ} (hW : ∀ {p q c}, (p, q, c) ∈ A → -(W : ℤ) ≤ c) {b : ℤ}
    (hb : ∀ p, b ≤ h p) (p : Fin n) : b - A.length * W ≤ relaxPass A h p := by
  induction A generalizing h b with
  | nil => simpa [relaxPass] using hb p
  | cons a A ih =>
    have := ih (h := relaxArc h a) (b := b - W) (fun hc => hW (List.mem_cons_of_mem a hc))
      fun q => by
        rw [relaxArc_eq]
        have h₁ := hb q
        by_cases hq : q = a.2.1
        · subst hq
          rw [Function.update_self]
          have : -(W : ℤ) ≤ a.2.2 := hW (List.mem_cons_self (a := a))
          have := hb a.1
          exact le_min (by omega) (by omega)
        · rw [Function.update_of_ne hq]
          omega
    rw [List.length_cons]
    push_cast
    calc b - (A.length + 1) * W = b - W - A.length * W := by ring
      _ ≤ _ := this

/-- The values do not get too small, even if there is no potential. -/
theorem neg_le_relaxPass_iterate {W : ℕ} (hW : ∀ {p q c}, (p, q, c) ∈ A → -(W : ℤ) ≤ c) (k : ℕ)
    (p : Fin n) :
    -((k * A.length * W : ℕ) : ℤ) ≤ (relaxPass A)^[k] 0 p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans (le_of_eq ?_) (sub_le_relaxPass hW ih p)
    push_cast
    ring

/-! ### The arcs of a network -/

variable {m : ℕ} {N : STNU (Fin n) (Fin m) ℤ} {req : List (Fin n × Fin n × ℤ)}

/-- The lower-case edges as arcs. -/
@[expose] def lowerArcs (N : STNU (Fin n) (Fin m) ℤ) : List (Fin n × Fin n × ℤ) :=
  (List.finRange m).map fun j => (N.act j, N.tgt j, N.lower j)

/-- The potentials of the arcs are those of the network, if `req` lists its edges. -/
theorem isPotential_iff (hle : ∀ {p q w}, (p, q, w) ∈ req → N.req p q ≤ (w : ℤ))
    (hmem : ∀ {p q} {w : ℤ}, N.req p q = w → (p, q, w) ∈ req) :
    IsPotential (req ++ N.lowerArcs) h ↔ N.IsLowerPotential N.req h := by
  constructor
  · refine fun hh => ⟨fun p q => ?_, fun k => hh (N.act k, N.tgt k, N.lower k)
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k)))⟩
    cases e : N.req p q with
    | top => simp
    | coe w => exact_mod_cast hh _ (List.mem_append_left _ (hmem e))
  · rintro hh ⟨p, q, w⟩ ha
    dsimp only
    rcases List.mem_append.mp ha with ha | ha
    · exact_mod_cast (hh.ordinary p q).trans (add_le_add_right (hle ha) _)
    · obtain ⟨j, -, hj⟩ := List.mem_map.mp ha
      simp only [Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl, rfl⟩ := hj
      exact hh.lower j

/-- **The first potential.** If the network has a potential, then the passes find one with values
from `-n * W` to `0`. -/
theorem relaxPass_iterate_spec {W : ℕ} (hW : N.Within W)
    (hle : ∀ {p q w}, (p, q, w) ∈ req → N.req p q ≤ (w : ℤ))
    (hmem : ∀ {p q} {w : ℤ}, N.req p q = w → (p, q, w) ∈ req) (hs : N.IsLowerPotential N.req s) :
    N.IsLowerPotential N.req ((relaxPass (req ++ N.lowerArcs))^[n] 0) ∧
      ∀ p, ((relaxPass (req ++ N.lowerArcs))^[n] 0 p).natAbs ≤ n * W := by
  have hneg {p q : Fin n} {v : ℤ} (hv : N.req p q = v) : -(W : ℤ) ≤ v := by
    have := hW.req hv
    omega
  obtain ⟨g, hg, hg'⟩ := (small_init (h₀ := s) hneg).exists_potential hs (fun _ _ => le_rfl) hneg
    fun k => by have := hW.lower_nonneg k; omega
  have hbasic : N.basicEdges N.req = N.req := by
    funext p q
    simp [basicEdges]
  rw [hbasic] at hg'
  have hpot : IsPotential (req ++ N.lowerArcs) fun p => g p - n * W := fun a ha => by
    have := (isPotential_iff hle hmem).mpr hg' a ha
    dsimp only at this ⊢
    omega
  have hnonpos (p : Fin n) : g p - n * W ≤ 0 := by have := hg p; omega
  refine ⟨(isPotential_iff hle hmem).mp (relaxPass_iterate_isPotential hpot), fun p => ?_⟩
  have h₁ := le_relaxPass_iterate hpot hnonpos n p
  have h₂ := relaxPass_iterate_nonpos (req ++ N.lowerArcs) n p
  have h₃ := hg p
  zify
  rw [abs_le]
  constructor <;> omega

end Cslib.Algorithms.TemporalNetworks.STNU
