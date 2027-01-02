/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.CoinFlips
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# No Borel indicator for the limit in probability of bit sequences

We strengthen Blackwell’s nonexistence result as described in [Kriz2011],
Definition 2 and the discussion on pp. 44–45. The counterexample law is the
continuous image of fair coins, and the decoder fails on every seed.

Inside any nonempty open set we construct a random tape meeting countably many
dense open conditions. To meet the next condition, partition the random seed by
its first `n` bits. Give each cell its own block of output positions, filling the
other cells with the target bit. Each output position then has error at most `2⁻ⁿ`.

## Main results

* `Cslib.BitString.exists_probabilityLimit_ne`
-/

namespace Cslib.BitString

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal

local notation "Tape" => (ℕ → Bool)

private lemma inside {U : Set Tape} (ho : IsOpen U) {x : Tape} (hx : x ∈ U) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨_, ⟨y, n, rfl⟩, hy, hs⟩ :=
    (isTopologicalBasis_cylinders fun _ => Bool).exists_subset_of_mem_open hx ho
  exact ⟨n, (PiNat.mem_cylinder_iff_eq.mp hy).symm ▸ hs⟩

/-- A random tape with a finite initial segment already fixed for every seed. -/
private structure Stage where
  len : ℕ
  tape : Tape → Tape
  cont : Continuous tape

private lemma extend_stage (a : Stage) (b : Bool) {U : Set Tape} (ho : IsOpen U) (hd : Dense U)
    (n : ℕ) (s : Finset (Fin n → Bool)) :
    ∃ c : Stage, a.len < c.len ∧ (∀ t, c.tape t ∈ PiNat.cylinder (a.tape t) a.len) ∧
      (∀ i, a.len ≤ i → i < c.len → coinFlips {t | c.tape t i ≠ b} ≤ (2 ^ n)⁻¹) ∧
      ∀ y ∈ s, ∀ t ∈ prefixCylinder y, PiNat.cylinder (c.tape t) c.len ⊆ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let f := fun t i => if i < a.len then a.tape t i else b
    have hf : Continuous f := continuous_pi fun i => by
      unfold f
      split <;> first | exact (continuous_apply i).comp a.cont | exact continuous_const
    refine ⟨⟨a.len + 1, f, hf⟩, Nat.lt_succ_self _, fun t =>
      PiNat.mem_cylinder_iff.mpr fun i hi => ite_eq_left hi, ?_, by simp⟩
    intro i hi _
    simp [f, not_lt.mpr hi]
  | @insert y s _ ih =>
    obtain ⟨c, hc, ha, he, hu⟩ := ih
    have h (w : Fin c.len → Bool) : ∃ x : Tape, (∀ i : Fin c.len, x i = w i) ∧
        ∃ m, PiNat.cylinder x m ⊆ U := by
      let z : Tape := fun i => if hi : i < c.len then w ⟨i, hi⟩ else b
      obtain ⟨x, hx, hxU⟩ := hd.inter_open_nonempty _ (isOpen_cylinder _ z c.len)
        ⟨z, self_mem_cylinder _ _⟩
      exact ⟨x, fun i => (PiNat.mem_cylinder_iff.mp hx i i.isLt).trans (dite_eq_left i.isLt),
        inside ho hxU⟩
    choose x hx m hm using h
    obtain ⟨M, hM⟩ := Finite.bddAbove_range m
    let w := fun t (i : Fin c.len) => c.tape t i
    have hw : Continuous w := continuous_pi fun i =>
      (continuous_apply i.val).comp c.cont
    let f := fun t i => if i < c.len then c.tape t i else
      if t ∈ prefixCylinder y then x (w t) i else b
    have hf : Continuous f := continuous_pi fun i => by
      let q := fun t : Tape => fun j : Fin n => t j
      have hq : Continuous q := continuous_pi fun j => continuous_apply j.val
      have hmem (t) : t ∈ prefixCylinder y ↔ q t = y := mem_prefixCylinder.trans funext_iff.symm
      unfold f
      split
      · exact (continuous_apply i).comp c.cont
      simp only [hmem]
      exact (continuous_of_discreteTopology (f := fun z : (Fin n → Bool) × (Fin c.len → Bool) =>
        if z.1 = y then x z.2 i else b)).comp (hq.prodMk hw)
    have hp (t) : f t ∈ PiNat.cylinder (c.tape t) c.len :=
      PiNat.mem_cylinder_iff.mpr fun i hi => ite_eq_left hi
    refine ⟨⟨max c.len M, f, hf⟩, hc.trans_le (le_max_left _ _), fun t =>
      PiNat.mem_cylinder_iff.mpr fun i hi => (PiNat.mem_cylinder_iff.mp (hp t) i
        (hi.trans hc)).trans (PiNat.mem_cylinder_iff.mp (ha t) i hi), ?_, ?_⟩
    · intro i hi _
      change coinFlips {t | f t i ≠ b} ≤ _
      by_cases hj : i < c.len
      · simpa only [f, ite_eq_left hj] using he i hi hj
      rw [← coinFlips_prefixCylinder y]
      exact measure_mono fun t ht => by
        by_contra hn
        exact ht (by simp [f, hj, hn])
    intro z hz t ht
    change PiNat.cylinder (f t) (max c.len M) ⊆ U
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have hft : f t = x (w t) := by
        funext i
        by_cases hi : i < c.len
        · exact (ite_eq_left hi).trans (hx (w t) ⟨i, hi⟩).symm
        simp [f, hi, ht]
      rw [hft]
      exact (cylinder_anti _ ((hM (mem_range_self _)).trans (le_max_right _ _))).trans (hm _)
    refine (cylinder_anti _ (le_max_left _ _)).trans ?_
    rw [PiNat.mem_cylinder_iff_eq.mp (hp t)]
    exact hu z hz t ht

private lemma random_tape {U : ℕ → Set Tape} (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n))
    (x : Tape) (N : ℕ) (b : Bool) :
    ∃ f : Tape → Tape, Continuous f ∧
      (∀ t, f t ∈ PiNat.cylinder x N ∧ ∀ n, f t ∈ U n) ∧
      Tendsto (fun i => coinFlips {t | f t i ≠ b}) atTop (𝓝 0) := by
  classical
  choose step hl hp he hu using fun n a =>
    extend_stage a b (ho n) (hd n) n Finset.univ
  let a : ℕ → Stage := Nat.rec ⟨N, fun _ => x, continuous_const⟩ step
  have hlen : StrictMono fun n => (a n).len := strictMono_nat_of_lt_succ fun n => hl n (a n)
  have eq (t : Tape) (i j k : ℕ) (hj : i < (a j).len) (hjk : j ≤ k) :
      (a k).tape t i = (a j).tape t i := by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact (PiNat.mem_cylinder_iff.mp (hp k (a k) t) i
        (hj.trans_le (hlen.monotone hk))).trans ih
  let f := fun t i => (a (i + 1)).tape t i
  have hc (t : Tape) (n : ℕ) : f t ∈ PiNat.cylinder ((a n).tape t) (a n).len := by
    refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
    rcases le_total n (i + 1) with h | h
    · exact eq t i _ _ hi h
    exact (eq t i (i + 1) n (lt_of_lt_of_le (Nat.lt_succ_self i) (hlen.id_le (i + 1))) h).symm
  refine ⟨f, continuous_pi fun i => (continuous_apply i).comp (a (i + 1)).cont,
    fun t => ⟨hc t 0, fun n => hu n (a n) (fun i => t i) (Finset.mem_univ _)
      t (mem_prefixCylinder.mpr fun _ => rfl) (hc t (n + 1))⟩, ?_⟩
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)
  refine ENNReal.tendsto_atTop_zero.mpr fun r hr => ?_
  obtain ⟨k, hk⟩ := ENNReal.tendsto_atTop_zero.mp ht r hr
  refine ⟨(a k).len, fun i hi => ?_⟩
  obtain ⟨j, hkj, hj, hj'⟩ := hlen.tendsto_atTop.exists_le_lt_succ hi
  simp only [show ∀ t, f t i = (a (j + 1)).tape t i from fun t =>
    PiNat.mem_cylinder_iff.mp (hc t (j + 1)) i hj']
  exact (he j (a j) i hj hj').trans (by simpa only [ENNReal.inv_pow] using hk j hkj)

/-- For every measurable bit decoder there is a continuous simulation whose bits
converge in probability to a constant, yet the decoder is wrong for every seed. -/
public theorem exists_probabilityLimit_ne {g : Tape → Bool} (hg : Measurable g) :
    ∃ (f : C(Tape, Tape)) (b : Bool),
      Tendsto (fun i => coinFlips {t | f t i ≠ b}) atTop (𝓝 0) ∧ ∀ t, g (f t) ≠ b := by
  obtain ⟨V, hv, he⟩ :=
    (hg (measurableSet_singleton true)).baireMeasurableSet.residualEq_isOpen
  obtain ⟨S, ho, hd, hs, hS⟩ := mem_residual_iff.mp he
  obtain ⟨U, hU⟩ := (hs.insert univ).exists_eq_range (insert_nonempty _ _)
  have hu (n : ℕ) : IsOpen (U n) ∧ Dense (U n) := by
    have hn : U n ∈ insert univ S := hU.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with h | h
    · rw [h]
      exact ⟨isOpen_univ, dense_univ⟩
    exact ⟨ho _ h, hd _ h⟩
  have h : ∃ (x : Tape) (N : ℕ) (b : Bool),
      ∀ y ∈ PiNat.cylinder x N, (y ∈ V ↔ b = false) := by
    rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨fun _ => false, 0, true, by simp⟩
    obtain ⟨N, hn⟩ := inside hv hx
    exact ⟨x, N, false, fun y hy => iff_of_true (hn hy) rfl⟩
  obtain ⟨x, N, b, hb⟩ := h
  obtain ⟨f, hf, hc, ht⟩ := random_tape (fun n => (hu n).1) (fun n => (hu n).2) x N b
  refine ⟨⟨f, hf⟩, b, ht, fun t => ?_⟩
  have ht' : f t ∈ ⋂₀ S := by
    refine mem_sInter.mpr fun s hs' => ?_
    have hsU : s ∈ range U := by
      rw [← hU]
      exact mem_insert_iff.mpr (Or.inr hs')
    obtain ⟨n, rfl⟩ := hsU
    exact (hc t).2 n
  have hh : g (f t) = true ↔ b = false :=
    (show g (f t) = true ↔ f t ∈ V from hS ht').trans (hb _ (hc t).1)
  cases b <;> simp_all

end Cslib.BitString
