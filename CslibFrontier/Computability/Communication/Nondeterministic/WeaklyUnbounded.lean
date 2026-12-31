/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.WeaklyUnbounded
import CslibFrontier.Computability.Communication.Nondeterministic.Functions
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From nondeterministic covers to weakly-unbounded error

A `1`-cover lets Alice and Bob verify a `yes` certificate with two bits: each checks one side
of a proposed rectangle. Sampling the certificate need not succeed on a majority of seeds.
Instead, use four equally likely modes: accept, accept except on one distinguished seed,
or run the rectangle test (in the other two modes). If there are `N = 2^k` certificates,
exactly `2*N - 1` seeds accept on a `no` input and at least `2*N + 1` accept on a `yes` input.

## Main results

* `Nondeterministic.HasCover.exists_publicCoin`: a depth-at-most-two public-coin protocol with
  worst-case success probability at least `1 / 2 + 1 / 2^(k+2)`.
* `Nondeterministic.HasCover.ppComplexityFun_le`: native weakly-unbounded cost at most `k + 3`.
* `polylog_oneCover_ssubset_PPCC`: polylogarithmic nondeterministic cost gives a strict subclass
  of `PPCC` on total two-party Boolean families, with equality witnessing strictness.

## References

The exact bound is for the library's `depth + log₂(1 / (2 γ))` convention at bias `γ`.
For the communication classes, see [BabaiFranklSimon1986] and the fair-public-coin convention
in Definitions B.1 and B.23 of [GoosPitassiWatson2018Landscape].
-/

public section

namespace Cslib.Communication

open BitString Finset Probability
open scoped ENNReal

namespace Nondeterministic

variable {X Y : Type*} {k : ℕ} {f : X → Y → Bool}

open Classical in
private noncomputable def coverTrial (C : BitString k → Set X × Set Y)
    (s : Fin 4 × BitString k) : Protocol X Y Bool :=
  if s.1 = 0 then .output true
  else if s.1 = 1 then .output (decide (s.2 ≠ fun _ => false))
  else .alice (fun x => decide (x ∈ (C s.2).1)) (.output false)
    (.bob (fun y => decide (y ∈ (C s.2).2)) (.output false) (.output true))

private theorem run_coverTrial_test (C : BitString k → Set X × Set Y)
    {s : Fin 4 × BitString k} (h0 : s.1 ≠ 0) (h1 : s.1 ≠ 1) (x : X) (y : Y) :
    (coverTrial C s).run x y = true ↔ x ∈ (C s.2).1 ∧ y ∈ (C s.2).2 := by
  classical
  by_cases hx : x ∈ (C s.2).1 <;> by_cases hy : y ∈ (C s.2).2 <;>
    simp [coverTrial, h0, h1, Protocol.run_alice, Protocol.run_bob, hx, hy]

private theorem card_filter_four_prod {W : Type*} [Fintype W] (p : Fin 4 × W → Prop)
    [DecidablePred p] :
    #{s | p s} =
      #{w | p (0, w)} + #{w | p (1, w)} + #{w | p (2, w)} + #{w | p (3, w)} := by
  simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]

/-- A `1`-cover with `k` witness bits gives a public-coin protocol communicating at most two bits,
with per-input success probability at least `1 / 2 + 1 / 2^(k+2)`. The coin is uniform on
`Fin 4 × BitString k`, so it uses exactly `k + 2` shared fair bits. -/
theorem HasCover.exists_publicCoin
    (h : HasCover true (fun x y b => f x y = b) Set.univ Set.univ k) :
    ∃ μ : PublicCoin X Y Bool, μ.depth ≤ 2 ∧
      μ.Solves (1 / 2 - 1 / (2 : ℝ) ^ (k + 2)) (fun x y b => f x y = b) Set.univ Set.univ := by
  classical
  obtain ⟨C, hC⟩ := h
  obtain ⟨hsound, hcover⟩ := isCover_fun_iff.mp hC
  refine ⟨(PMF.uniformOfFintype (Fin 4 × BitString k)).map (coverTrial C), ?_, ?_⟩
  · refine PMF.maxCost_map_le_of_le Protocol.depth _ _ fun s _ => ?_
    by_cases h0 : s.1 = 0 <;> by_cases h1 : s.1 = 1 <;>
      simp [coverTrial, h0, h1, Protocol.depth]
  · intro x _ y _
    rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, Fintype.card_fin,
      BitString.card]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hbad : #{s : Fin 4 × BitString k | ¬f x y = (coverTrial C s).run x y} ≤
        2 * 2 ^ k - 1 := by
      let hit (w : BitString k) : Prop := x ∈ (C w).1 ∧ y ∈ (C w).2
      have hzero (w : BitString k) : (coverTrial C (0, w)).run x y = true := by
        simp [coverTrial]
      have hone (w : BitString k) :
          (coverTrial C (1, w)).run x y = decide (w ≠ fun _ => false) := by
        simp [coverTrial, show (1 : Fin 4) ≠ 0 by decide]
      have hrun (t : Fin 4) (h0 : t ≠ 0) (h1 : t ≠ 1) (w : BitString k) :
          (coverTrial C (t, w)).run x y = true ↔ hit w :=
        run_coverTrial_test C (s := (t, w)) h0 h1 x y
      rw [card_filter_four_prod (fun s => ¬f x y = (coverTrial C s).run x y)]
      rcases (Bool.eq_false_or_eq_true (f x y)).symm with hf | hf
      · have hmiss (w : BitString k) : ¬hit w :=
          fun hw => Bool.false_ne_true (hf.symm.trans (hsound w x trivial hw.1 y trivial hw.2))
        have htest (t : Fin 4) (h0 : t ≠ 0) (h1 : t ≠ 1) (w : BitString k) :
            (coverTrial C (t, w)).run x y = false :=
          Bool.eq_false_iff.mpr (fun he => hmiss w ((hrun t h0 h1 w).mp he))
        simp only [hf, hzero, hone, htest 2 (by decide) (by decide),
          htest 3 (by decide) (by decide), Bool.true_eq_false, Bool.false_eq,
          decide_eq_false_iff_not, not_not, not_false_eq_true, eq_self, not_true_eq_false,
          filter_false, filter_true, card_empty, add_zero, card_univ, BitString.card]
        rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, BitString.card]
        omega
      · obtain ⟨w, hw⟩ := hcover x trivial y trivial hf
        have hsub : (univ.filter fun v : BitString k => ¬hit v) ⊆ univ.erase w := by
          intro v hv
          refine mem_erase.mpr ⟨?_, mem_univ _⟩
          rintro rfl
          exact (mem_filter.mp hv).2 hw
        have hcount := card_le_card hsub
        rw [card_erase_of_mem (mem_univ _), card_univ, BitString.card] at hcount
        simp only [hf, hzero, hone, Bool.true_eq, hrun 2 (by decide) (by decide),
          hrun 3 (by decide) (by decide), decide_eq_true_eq, eq_self, not_not, not_true_eq_false,
          filter_false, card_empty, zero_add]
        rw [filter_eq', ite_eq_left (mem_univ _), card_singleton]
        change 1 + #{w : BitString k | ¬hit w} + #{w : BitString k | ¬hit w} ≤ _
        have hN : 0 < (2 : ℕ) ^ k := by positivity
        omega
    have hNat : (1 : ℕ) ≤ 2 * 2 ^ k := Nat.succ_le_of_lt (by positivity)
    have hbound := (Nat.cast_le (α := ℝ)).mpr hbad
    rw [Nat.cast_sub hNat] at hbound
    push_cast at hbound ⊢
    have hden : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by
      rw [pow_add]
      ring
    have hd : (0 : ℝ) < 4 * 2 ^ k := by positivity
    rw [hden, div_le_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith

/-- A `1`-cover with `k` witness bits bounds the native weakly-unbounded cost by `k + 3`. -/
theorem HasCover.ppComplexityFun_le
    (h : HasCover true (fun x y b => f x y = b) Set.univ Set.univ k) :
    PublicCoin.ppComplexityFun f ≤ (k : ℝ≥0∞) + 3 := by
  obtain ⟨μ, hdepth, hsolve⟩ := h.exists_publicCoin
  have hγ : (0 : ℝ) < 1 / 2 ^ (k + 2) := by positivity
  have hγ' : (1 / (2 : ℝ) ^ (k + 2)) ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (1 : ℕ) ≤ 2 ^ (k + 2) := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_one] at hpow
    exact one_div_le_one_div_of_le (by norm_num) hpow
  refine (PublicCoin.ppComplexityFun_le hγ hγ' hdepth hsolve).trans_eq ?_
  have hinv : (1 / (2 * (1 / (2 : ℝ) ^ (k + 2)))) = (2 : ℝ) ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    field_simp
  rw [hinv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  calc
    _ = ENNReal.ofReal (((k + 3 : ℕ) : ℝ)) := by
      congr 1
      push_cast
      ring
    _ = _ := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using ENNReal.ofReal_natCast (k + 3)

private example :
    ∃ μ : PublicCoin Bool Bool Bool, μ.depth ≤ 2 ∧
      μ.Solves (1 / 4) (fun x y b => (x && y) = b) Set.univ Set.univ := by
  have hc : HasCover true (fun x y b => (x && y) = b) Set.univ Set.univ 0 := by
    refine ⟨fun _ => ({true}, {true}), isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
    · intro _ x _ hx y _ hy
      exact (Bool.and_eq_true _ _).mpr ⟨hx, hy⟩
    · intro x _ y _ hxy
      exact ⟨fun _ => false, (Bool.and_eq_true _ _).mp hxy⟩
  simpa only [show (1 / 2 - 1 / (2 : ℝ) ^ (0 + 2)) = 1 / 4 by norm_num] using
    hc.exists_publicCoin

end Nondeterministic

open Filter in
/-- On total two-party Boolean families, polylogarithmic `1`-cover cost defines a strict
subclass of `PPCC`: equality has constant weakly-unbounded cost but linear `1`-cover cost. -/
theorem polylog_oneCover_ssubset_PPCC :
    {F : ∀ n, BitString n → BitString n → Bool |
      ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
        ∀ n, Nondeterministic.ecomplexityFun true (F n) Set.univ Set.univ ≤
          (p (Nat.clog 2 n + 1) : ℕ∞)} ⊂ PPCC := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro F ⟨p, hp, hF⟩
    refine ⟨fun l => p l + 3, by fun_prop, fun n => ?_⟩
    exact (Nondeterministic.ecomplexityFun_le_iff.mp (hF n)).ppComplexityFun_le.trans_eq (by simp)
  · intro heq
    have hN := equality_mem_PPCC
    rw [← heq] at hN
    obtain ⟨p, hp, hF⟩ := hN
    have hpoly : PolynomiallyBounded (fun m => p (m + 1)) := hp.comp (by fun_prop)
    obtain ⟨m, hm⟩ := hpoly.eventually_lt_two_pow.exists
    have hle := hF (2 ^ m)
    rw [Nondeterministic.ecomplexityFun_equality, Nat.clog_pow _ _ Nat.one_lt_two] at hle
    exact hm.not_ge (Nat.cast_le.mp hle)

end Cslib.Communication
