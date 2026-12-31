/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import CslibFrontier.Computability.SetCircuit.Hardness.Addresses
import Mathlib.Tactic.Ring

/-!
# Address facts for the realization lemma

Facts about the addresses of a Fractran program used in the realization lemma of
[Anonymous][Anonymous2026SetCircuits], Lemma 7.6: runs from `2 ^ e` to a power of two, and the
configurations and successors of the addresses `3 Q ^ k n p` along such a run.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.exists_run`: a run from `2 ^ e` to a power of two for
  `e` in the first-return set.
* `Cslib.SetCircuit.Hardness.Addr.config_three_mul_Q_pow_mul_mul`: `config (3 Q ^ k n p) = n`
  when the prime factors of `n` lie in `S` and no prime of `S` divides `p`.
* `Cslib.SetCircuit.Hardness.Addr.succ_three_mul_Q_pow_mul`: if `n` steps to `n'`, then
  `succ (3 Q ^ (k + 1) n) = some (3 Q ^ k n')`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Addr

open Cslib.Machines

variable {F : Fractran}

/-! ### Address facts -/

/-- The primes dividing a numerator or a denominator of a fraction of `F` lie in `S`. -/
theorem mem_S_of_dvd {q : ℚ} (hq : q ∈ F.fractions) {l : ℕ} (hl : l.Prime)
    (hd : l ∣ q.num.natAbs ∨ l ∣ q.den) : l ∈ S F := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  have hf : f F i ≠ 0 := by
    rw [f, fr_of_lt _ hi]
    exact Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (F.pos _ hq).ne')
  have hg : g F i ≠ 0 := by rw [g]; exact (fr F i).den_nz
  refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩)
  rcases hd with hd | hd
  · exact Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨hl, by rwa [f, fr_of_lt _ hi], hf⟩)
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, by rwa [g, fr_of_lt _ hi], hg⟩)

/-- The configuration of `3 Q ^ k n p` is `n` when the prime factors of `n` lie in `S` and no
prime of `S` divides `p`. -/
theorem config_three_mul_Q_pow_mul_mul (hF : ThreeFree F) (k : ℕ) {n p : ℕ} (hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ S F) (hp : ∀ q ∈ S F, ¬q ∣ p) :
    config F (3 * Q F ^ k * n * p) = n := by
  rw [config_mul_of_not_dvd F hp, mul_comm (3 * Q F ^ k),
    config_mul_of_not_dvd F fun q hq => hF.not_dvd_three_mul_Q_pow k hq, config_eq_self F hn hsub]

/-- If the configuration `n` steps to `n'`, the address `3 Q ^ (k + 1) n` has the successor
`3 Q ^ k n'`. -/
theorem succ_three_mul_Q_pow_mul (hF : ThreeFree F) {n n' : ℕ} (hstep : F.step n = some n')
    (k : ℕ) : succ F (3 * Q F ^ (k + 1) * n) = some (3 * Q F ^ k * n') := by
  have hc (i : ℕ) : (g F i).Coprime (3 * Q F ^ (k + 1)) :=
    Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (hF.not_dvd_g i)).symm
      ((hF.coprime_Q_g i).symm.pow_right _)
  rw [Fractran.step, Option.map_eq_some_iff] at hstep
  obtain ⟨q, hq, rfl⟩ := hstep
  rw [List.find?_eq_bind_findIdx?_getElem?, Option.bind_eq_some_iff] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
  rw [List.getElem?_eq_getElem hlt, Option.some_inj] at hqi
  subst hqi
  have hs : succIdx F (3 * Q F ^ (k + 1) * n) = some i := by
    rw [succIdx, ite_eq_left ⟨Q F ^ k * n, by ring⟩,
      findIdx?_den_congr F fun j => (hc j).dvd_mul_left, hi]
  obtain ⟨hdvd, hsv⟩ := succ_of_succIdx hF hs
  obtain ⟨m, rfl⟩ := (hc i).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hdvd)
  rw [hsv, f, g, fr_of_lt F hlt]
  have hd := F.fractions[i].den_pos
  rw [Nat.mul_div_cancel_left _ hd, show 3 * Q F ^ (k + 1) * (F.fractions[i].den * m) =
    Q F * F.fractions[i].den * (3 * Q F ^ k * m) by ring,
    Nat.mul_div_cancel_left _ (Nat.mul_pos (Q_pos F) hd)]
  congr 1
  ring

/-- A step multiplies by a fraction of `F`: it keeps positivity, and new prime factors lie in
`S`. -/
theorem step_spec {n n' : ℕ} (hstep : F.step n = some n') (hn : n ≠ 0) :
    n' ≠ 0 ∧ ∀ l, l.Prime → l ∣ n' → l ∣ n ∨ l ∈ S F := by
  rw [Fractran.step, Option.map_eq_some_iff] at hstep
  obtain ⟨q, hq, rfl⟩ := hstep
  have hqm := List.mem_of_find?_eq_some hq
  have hdvd : q.den ∣ n := by simpa using List.find?_some hq
  refine ⟨?_, fun l hl hd => ?_⟩
  · refine mul_ne_zero ?_ (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 (F.pos _ hqm).ne'))
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) q.den_pos).ne'
  · rcases hl.dvd_mul.1 hd with h | h
    · exact Or.inl (h.trans (Nat.div_dvd_of_dvd hdvd))
    · exact Or.inr (mem_S_of_dvd hqm hl (Or.inl h))

/-- For `e` in the first-return set, a run of length `H ≥ 1` from `2 ^ e` to a power of two. -/
theorem exists_run {e : ℕ} (he : e ∈ F.firstReturnSet) :
    ∃ H, 1 ≤ H ∧ ∃ n : ℕ → ℕ, n 0 = 2 ^ e ∧ (∃ k, n H = 2 ^ k) ∧
      ∀ j < H, F.step (n j) = some (n (j + 1)) := by
  obtain ⟨k, hk⟩ : ∃ m, StateTransition.Reaches₁ F.step (2 ^ e) (2 ^ m) := he
  suffices ∀ b, StateTransition.Reaches₁ F.step (2 ^ e) b → ∃ H, 1 ≤ H ∧ ∃ n : ℕ → ℕ,
      n 0 = 2 ^ e ∧ n H = b ∧ ∀ j < H, F.step (n j) = some (n (j + 1)) by
    obtain ⟨H, hH, n, h0, hn, hs⟩ := this _ hk
    exact ⟨H, hH, n, h0, ⟨k, hn⟩, hs⟩
  intro b hb
  induction hb with
  | @single c h =>
    exact ⟨1, le_rfl, fun j => if j = 0 then 2 ^ e else c, rfl, rfl,
      fun j hj => by obtain rfl : j = 0 := by omega
                     simpa using h⟩
  | @tail b' c _ h ih =>
    obtain ⟨H, hH, n, h0, hn, hs⟩ := ih
    refine ⟨H + 1, by omega, fun j => if j ≤ H then n j else c, by simpa using h0,
      by simp, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j H with hj' | hj'
    · simpa [hj'.le, Nat.succ_le_of_lt hj'] using hs j hj'
    · obtain rfl : j = H := by omega
      simpa [hn] using h

/-- Every configuration of a run from `2 ^ e` is positive and has its prime factors in `S`. -/
theorem run_spec {H e : ℕ} {n : ℕ → ℕ} (h0 : n 0 = 2 ^ e)
    (hs : ∀ j < H, F.step (n j) = some (n (j + 1))) :
    ∀ j ≤ H, n j ≠ 0 ∧ ∀ l, l.Prime → l ∣ n j → l ∈ S F := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨by simp [h0], fun l hl hd => ?_⟩
    rw [h0] at hd
    rw [(Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 (hl.dvd_of_dvd_pow hd)]
    exact Finset.mem_insert_self _ _
  | succ j ih =>
    intro hj
    obtain ⟨hn, hS⟩ := ih (by omega)
    obtain ⟨hn', hS'⟩ := step_spec (hs j (by omega)) hn
    exact ⟨hn', fun l hl hd => (hS' l hl hd).elim (hS l hl) id⟩

end Cslib.SetCircuit.Hardness.Addr
