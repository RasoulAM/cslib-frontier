/-
Copyright (c) 2026 Samuel Schlesinger, Alexej Horner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Alexej Horner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.StructureLemmas
public import CslibFrontier.Foundations.Data.Nat.Radix
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import Mathlib.Algebra.BigOperators.ModEq

/-!
# Exact thresholds modulo primes and base-`B` digit counts (after Chen–Tal–Wang)

Specification steps after the top-gate reduction of [ChenTalWang2026], toward #16252.
`StructureLemmas` writes a `THR` gate as a disjoint OR of exact threshold (`ETHR`) gates
(`thrToDorEthr`). Following the idea of [ChenTalWang2026], this module replaces each `ETHR` gate
by modular tests and each modular test by digit counts. No running times are proved. The precise
lemma and appendix numbers of these steps in [ChenTalWang2026] have not been checked against the
paper, so they are not cited here.

1. **Modular tests (`firstPrimes`, `ethrModPrime`).** An `ETHR` gate is replaced by its tests
   modulo the first `P` primes. An accepted input passes all `P` tests
   (`countP_ethrModPrime_firstPrimes_true`). A rejected input passes at most
   `ltfBits L + Nat.log 2 (n + 1)` of them, because a nonzero margin has only logarithmically
   many prime divisors (`countP_ethrModPrime_firstPrimes_false_le`). So the `ETHR` gate is a
   gap-AND of the modular tests.
2. **Gap form of `THR ⊆ DOR ∘ ETHR` (`countP_thrToDorEthr_modPrime_bounds`).** Combining both steps,
   the number of passed pairs `(g, p)` with `g ∈ thrToDorEthr n L` and `p ∈ firstPrimes P` lies in
   `[P, P + (k - 1) e]` if `L` accepts and in `[0, k e]` if `L` rejects, where `k` is the number of
   `ETHR` gates and `e` the uniform collision bound. This is the counting form in which the top
   gate enters the rest of the reduction.
3. **Digit counts (`Cslib.Radix.digit`).** A test modulo `p ≤ B ^ D` depends only on the `D`
   digit counts `S_d(y) = ∑ᵢ digit_d(wᵢ mod p) · yᵢ` with digits below `B`
   (`ethrModPrime_eq_digitSum_mod`). Writing each `S_d` as a count of ones among repeated inputs
   is left to the follow-up that builds the counting circuit.

Running-time certificates for these maps and the rest of the top-gate reduction are follow-ups
(see #16252).

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.length_firstPrimes`: `firstPrimes P` lists `P` primes.
* `Cslib.Circuits.Boolean.ChenTalWang.countP_ethrModPrime_firstPrimes_true`,
  `Cslib.Circuits.Boolean.ChenTalWang.countP_ethrModPrime_firstPrimes_false_le`:
  the modular tests form a gap-AND (no running time).
* `Cslib.Circuits.Boolean.ChenTalWang.countP_thrToDorEthr_modPrime_bounds`: the gap form.
* `Cslib.Circuits.Boolean.ChenTalWang.ethrModPrime_eq_digitSum_mod`: a modular test depends only on
  digit counts (no running time).

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd

/-! ### 1. The first `P` primes and modular `ETHR` tests -/

/-- The first `P` prime numbers, found below Chebyshev's bound `Nat.chebyshevPrimeBound P`. -/
@[expose] def firstPrimes (P : ℕ) : List ℕ :=
  ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).take P

/-- Every entry of `firstPrimes P` is a prime at most `Nat.chebyshevPrimeBound P`. -/
theorem mem_firstPrimes_spec {P p : ℕ} (hp : p ∈ firstPrimes P) :
    p.Prime ∧ p ≤ Nat.chebyshevPrimeBound P := by
  have hm := List.mem_of_mem_take hp
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  exact ⟨hm.2, by omega⟩

/-- `firstPrimes P` has no duplicates. -/
theorem nodup_firstPrimes (P : ℕ) : (firstPrimes P).Nodup :=
  (List.nodup_range.filter _).take

/-- `firstPrimes P` has length exactly `P`. -/
@[simp]
theorem length_firstPrimes (P : ℕ) : (firstPrimes P).length = P := by
  rw [firstPrimes, List.length_take, min_eq_left]
  have hcard := Nat.le_card_primesLE_mul_log P
  have hsub : Nat.primesLE (Nat.chebyshevPrimeBound P) ⊆
      ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).toFinset := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hp.2⟩
  calc P ≤ #(Nat.primesLE (Nat.chebyshevPrimeBound P)) := hcard
    _ ≤ #(((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).toFinset) :=
        Finset.card_le_card hsub
    _ = ((List.range (Nat.chebyshevPrimeBound P + 1)).filter fun p => decide p.Prime).length :=
        List.toFinset_card_of_nodup (List.nodup_range.filter _)

/-- The test `∑ᵢ wᵢ xᵢ ≡ t (mod p)` for the `ETHR` gate `L` and modulus `p`. -/
@[expose] def ethrModPrime (n p : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : Bool :=
  decide (((∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold) % (p : ℤ) = 0)

/-- If the `ETHR` gate `L` accepts `x`, then `x` passes the test modulo each of the first `P`
primes. -/
theorem countP_ethrModPrime_firstPrimes_true (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool)
    (hx : evalIntETHRCode n L x = true) :
    ((firstPrimes P).countP fun p => ethrModPrime n p L x) = P := by
  simp only [evalIntETHRCode, decide_eq_true_eq] at hx
  have hall : ∀ p ∈ firstPrimes P, ethrModPrime n p L x = true := fun p _ => by
    simp only [ethrModPrime, sub_eq_zero.mpr hx, Int.zero_emod, decide_true]
  rw [List.countP_eq_length.mpr hall, length_firstPrimes]

/-- Collision bound, a step after [ChenTalWang2026]: if the `ETHR` gate `L` rejects `x`, then `x`
passes the test modulo at most `ltfBits L + Nat.log 2 (n + 1)` of the first `P` primes, for every
`P`. No running time is proved here. -/
theorem countP_ethrModPrime_firstPrimes_false_le (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool)
    (hx : evalIntETHRCode n L x = false) :
    ((firstPrimes P).countP fun p => ethrModPrime n p L x) ≤
      ltfBits L + Nat.log 2 (n + 1) := by
  simp only [evalIntETHRCode, decide_eq_false_iff_not] at hx
  set Δ : ℤ := (∑ i : Fin n, if x i then L.weights.getD i.val 0 else 0) - L.threshold
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hx
  have hΔ_lt : Δ.natAbs < (n + 1) * 2 ^ ltfBits L :=
    (natAbs_ltfMargin_le_ltfAbsSum n L x).trans_lt (ltfAbsSum_lt_succ_mul_two_pow_ltfBits n L)
  have hpow_lt : Δ.natAbs < 2 ^ (ltfBits L + Nat.log 2 (n + 1) + 1) := by
    have hn1 : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
    calc Δ.natAbs < (n + 1) * 2 ^ ltfBits L := hΔ_lt
      _ ≤ 2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ ltfBits L := Nat.mul_le_mul_right _ hn1.le
      _ = 2 ^ (ltfBits L + Nat.log 2 (n + 1) + 1) := by rw [← pow_add]; congr 1; ring
  have hlog_le : Nat.log 2 Δ.natAbs ≤ ltfBits L + Nat.log 2 (n + 1) :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hΔ_ne) hpow_lt)
  have hcoll := Nat.card_filter_prime_dvd_le_log (Q := (firstPrimes P).toFinset)
    (fun p hp => (mem_firstPrimes_spec (List.mem_toFinset.mp hp)).1) hΔ_ne
  have hcnt : ((firstPrimes P).countP fun p => ethrModPrime n p L x) =
      ((firstPrimes P).toFinset.filter fun p : ℕ => (p : ℤ) ∣ Δ).card := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_firstPrimes P).filter _)]
    congr 1; ext p
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, ethrModPrime,
      decide_eq_true_eq, Int.dvd_iff_emod_eq_zero, Δ]
  rw [hcnt]
  exact hcoll.trans hlog_le

/-! ### 2. Gap form of `THR ⊆ DOR ∘ ETHR` modulo primes -/

/-- Uniform collision bound for the `ETHR` gates of `thrToDorEthr n L`: a rejected gate passes at
most this many of the modular tests. -/
@[expose] def thrModPrimeCollisionBound (n : ℕ) (L : IntLTFCode) : ℕ :=
  2 * ltfBits L + 2 * (n + 4).size + 16 + Nat.log 2 (n + 1)

/-- Number of pairs `(g, p)` with `g ∈ thrToDorEthr n L`, `p ∈ firstPrimes P` and
`ethrModPrime n p g x`. -/
@[expose] def thrModPrimeCount (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool) : ℕ :=
  ((thrToDorEthr n L).map fun g => (firstPrimes P).countP fun p => ethrModPrime n p g x).sum

private theorem countP_modPrime_le_of_mem_thrToDorEthr (n P : ℕ) (L : IntLTFCode)
    (x : Fin n → Bool) {g : IntLTFCode} (hg : g ∈ thrToDorEthr n L)
    (hrej : evalIntETHRCode n g x = false) :
    ((firstPrimes P).countP fun p => ethrModPrime n p g x) ≤ thrModPrimeCollisionBound n L := by
  have h1 := countP_ethrModPrime_firstPrimes_false_le n P g x hrej
  have h2 := ltfBits_thrToDorEthr_le n L hg
  unfold thrModPrimeCollisionBound
  omega

/-- Sum over a list whose summands are `P` where `a` holds and at most `e` elsewhere. -/
private theorem sum_map_bounds_of_countP {α : Type*} {l : List α} {a : α → Bool}
    {f : α → ℕ} {P e : ℕ} (hacc : ∀ g ∈ l, a g = true → f g = P)
    (hrej : ∀ g ∈ l, a g = false → f g ≤ e) :
    P * l.countP a ≤ (l.map f).sum ∧
      (l.map f).sum ≤ P * l.countP a + e * (l.length - l.countP a) := by
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun g' hg' => hacc g' (List.mem_cons_of_mem g hg'))
      (fun g' hg' => hrej g' (List.mem_cons_of_mem g hg'))
    have hle : l.countP a ≤ l.length := List.countP_le_length
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    cases ha : a g
    · have hf := hrej g List.mem_cons_self ha
      rw [List.countP_cons_of_neg (by simp [ha])]
      refine ⟨by omega, ?_⟩
      have : e * (l.length + 1 - l.countP a) = e * (l.length - l.countP a) + e := by
        rw [show l.length + 1 - l.countP a = (l.length - l.countP a) + 1 by omega, mul_add_one]
      omega
    · have hf := hacc g List.mem_cons_self ha
      rw [List.countP_cons_of_pos (by simp [ha]), hf,
        show l.length + 1 - (l.countP a + 1) = l.length - l.countP a by omega, mul_add_one]
      omega

/-- Gap form of `THR ⊆ DOR ∘ ETHR`, a step after [ChenTalWang2026]. Let
`k = (thrToDorEthr n L).length` and `e = thrModPrimeCollisionBound n L`. If the threshold gate `L`
accepts `x`, the number of passed pairs `(g, p)` lies in `[P, P + (k - 1) * e]`; if it rejects,
it is at most `k * e`. For `P > k * e` the two ranges are disjoint. -/
theorem countP_thrToDorEthr_modPrime_bounds (n P : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    (evalIntLTFCode n L x = true →
        P ≤ thrModPrimeCount n P L x ∧
          thrModPrimeCount n P L x ≤
            P + ((thrToDorEthr n L).length - 1) * thrModPrimeCollisionBound n L) ∧
      (evalIntLTFCode n L x = false →
        thrModPrimeCount n P L x ≤
          (thrToDorEthr n L).length * thrModPrimeCollisionBound n L) := by
  have hexact := countP_evalIntETHRCode_thrToDorEthr n L x
  obtain ⟨h₁, h₂⟩ := sum_map_bounds_of_countP (l := thrToDorEthr n L)
    (a := fun g => evalIntETHRCode n g x)
    (f := fun g => (firstPrimes P).countP fun p => ethrModPrime n p g x)
    (P := P) (e := thrModPrimeCollisionBound n L)
    (fun g _ hg => countP_ethrModPrime_firstPrimes_true n P g x hg)
    (fun g hg hrej => countP_modPrime_le_of_mem_thrToDorEthr n P L x hg hrej)
  unfold thrModPrimeCount
  refine ⟨fun hacc => ?_, fun hrej => ?_⟩
  · rw [hacc, Bool.toNat_true] at hexact
    rw [hexact, mul_one] at h₁ h₂
    exact ⟨h₁, by rw [mul_comm] at h₂; exact h₂⟩
  · rw [hrej, Bool.toNat_false] at hexact
    rw [hexact, mul_zero, zero_add, Nat.sub_zero, mul_comm] at h₂
    exact h₂

/-! ### 3. Base-`B` digit counts -/

/-- Digit-count form, a step after [ChenTalWang2026]: for a modulus `0 < p ≤ B ^ D`, the test
`ethrModPrime m p L y` depends only on the `D` digit counts `S_d(y) = ∑ᵢ digit_d(wᵢ mod p) · yᵢ`,
whose multiplicities are below `B`. No running time is proved here. -/
theorem ethrModPrime_eq_digitSum_mod {m p B D : ℕ} (hp : 0 < p) (hpB : p ≤ B ^ D)
    (L : IntLTFCode) (y : Fin m → Bool) :
    let a (i : ℕ) : ℕ := (L.weights.getD i 0 % (p : ℤ)).toNat
    let S (d : ℕ) : ℕ := ∑ i : Fin m, Cslib.Radix.digit B (a i) d * (y i).toNat
    ethrModPrime m p L y =
      decide ((∑ d ∈ Finset.range D, B ^ d * S d) % p = (L.threshold % (p : ℤ)).toNat) := by
  intro a S
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have ha_lt : ∀ i, a i < p := fun i => by
    have h1 := Int.emod_nonneg (L.weights.getD i 0) hpZ.ne'
    have h2 := Int.emod_lt_of_pos (L.weights.getD i 0) hpZ
    dsimp only [a]; omega
  have hS_eq : ∑ d ∈ Finset.range D, B ^ d * S d = ∑ i : Fin m, a i * (y i).toNat := by
    simp only [S, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, Cslib.Radix.sum_digit_mul_pow,
      Nat.mod_eq_of_lt ((ha_lt i.val).trans_le hpB)]
  rw [hS_eq, ethrModPrime, decide_eq_decide]
  have hsum_mod : ((∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) : ℤ) % (p : ℤ) =
      ((∑ i : Fin m, a i * (y i).toNat : ℕ) : ℤ) % (p : ℤ) := by
    rw [← Int.ModEq]
    have hterm : ∀ i : Fin m,
        (if y i then L.weights.getD i.val 0 else 0) ≡
          ((a i * (y i).toNat : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
      intro i
      cases y i
      · simp [Int.ModEq]
      · simp only [↓reduceIte, Bool.toNat_true, mul_one, Int.ModEq]
        have h1 := Int.emod_nonneg (L.weights.getD i.val 0) hpZ.ne'
        have h2 : ((a i : ℕ) : ℤ) = L.weights.getD i.val 0 % (p : ℤ) := Int.toNat_of_nonneg h1
        rw [h2, Int.emod_emod]
    simpa [Nat.cast_sum] using Int.ModEq.sum fun i _ => hterm i
  have ht_eq : ((L.threshold % (p : ℤ)).toNat : ℤ) = L.threshold % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg L.threshold hpZ.ne')
  have hsub_iff : (((∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) - L.threshold) %
      (p : ℤ) = 0) ↔
      (∑ i : Fin m, if y i then L.weights.getD i.val 0 else 0) % (p : ℤ) =
        L.threshold % (p : ℤ) := by
    rw [← Int.dvd_iff_emod_eq_zero, ← Int.modEq_iff_dvd, Int.ModEq, eq_comm]
  rw [hsub_iff, hsum_mod, ← ht_eq]
  have hnat_cast : (((∑ i : Fin m, a i * (y i).toNat : ℕ) % p : ℕ) : ℤ) =
      ((∑ i : Fin m, a i * (y i).toNat : ℕ) : ℤ) % (p : ℤ) :=
    Int.natCast_emod _ p
  rw [← hnat_cast]
  exact Nat.cast_inj

end Cslib.Circuits.Boolean.ChenTalWang
