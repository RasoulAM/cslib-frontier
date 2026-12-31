/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import CslibFrontier.Computability.SetCircuit.Hardness.NumberTheory
import CslibFrontier.Computability.SetCircuit.Hardness.SignedPowers
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Number theory for the realization lemma

Facts about numbers of the form `2 ^ n ± 1` used to build accepting witnesses, after
[Anonymous][Anonymous2026SetCircuits], Lemma 7.6. We write `R_r = 2 ^ r - 1`.

## Main results

* `Cslib.SetCircuit.Hardness.Realization.two_pow_R_add_one_dvd_iff`: for odd `A` and `r ≥ 1`,
  `2 ^ R_r + 1 ∣ 2 ^ z (2 ^ A + 1) ↔ R_r ∣ A`.
* `Cslib.SetCircuit.Hardness.Realization.le_of_dpow_le`: a split `dpow t + y` of
  `2 ^ z + 2 * dpow u` with `z ≤ 2 ^ u` has `t ≤ u`.
* `Cslib.SetCircuit.Hardness.Realization.exists_prime_dvd_split`: for `t < u` and
  `2 ^ t + 2 ≤ z`, the number `2 ^ z + 2 * dpow u - dpow t` has a prime factor `3 mod 4`.
* `Cslib.SetCircuit.Hardness.Realization.R_dvd_prod_mul_iff`: for a set `D` of primes `s ≥ 3`,
  a divisor `g` of a Fermat number and a prime `ℓ ≡ 3 (mod 8)`, `R_r` divides
  `(∏_{s ∈ D} R_s) g ℓ`, for odd `r ≥ 2`, exactly when `r ∈ D`;
  `Cslib.SetCircuit.Hardness.Realization.prod_R_mul_mod_six`: that number is `5 mod 6` when
  `g ℓ` is.
* `Cslib.SetCircuit.Hardness.Realization.fermat_dvd_R_mul_add`: the residue of `R_p X` modulo
  `2 ^ 2 ^ (e + 1) + 1` is that of `X` when `2 ^ (e + 2) ∣ p - 1`.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Realization

/-- For `r ≥ 1` and odd `A`, `2 ^ R_r + 1` divides `2 ^ z (2 ^ A + 1)` exactly when `R_r`
divides `A`. -/
theorem two_pow_R_add_one_dvd_iff {r z A : ℕ} (hr : 1 ≤ r) (hA : Odd A) :
    2 ^ (2 ^ r - 1) + 1 ∣ 2 ^ z * (2 ^ A + 1) ↔ 2 ^ r - 1 ∣ A := by
  have hR : 1 ≤ 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  have hodd : Odd (2 ^ (2 ^ r - 1) + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  rw [(Nat.coprime_two_right.2 hodd).pow_right z |>.dvd_mul_left,
    two_pow_add_one_dvd_two_pow_add_one_iff hR]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by omega)]
  exact (Nat.odd_mul.1 hA).2

/-- A split `dpow t + y` of `2 ^ z + 2 * dpow u`, with `u ≥ 1` and `z ≤ 2 ^ u`, has `t ≤ u`. -/
theorem le_of_dpow_le {t u z : ℕ} (hu : 1 ≤ u) (hz : z ≤ 2 ^ u)
    (h : dpow t ≤ 2 ^ z + 2 * dpow u) : t ≤ u := by
  by_contra! htu
  have h1 : dpow (u + 1) ≤ dpow t := not_lt.1 (mt dpow_lt_dpow.1 (by omega))
  have h2 : 2 ^ z ≤ dpow u := Nat.pow_le_pow_right two_pos hz
  have h4 : 2 ^ 2 ≤ dpow u := Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) 2)
  have h3 : dpow (u + 1) = dpow u * dpow u := by rw [dpow, dpow, pow_succ, pow_mul, sq]
  nlinarith

/-- For `t < u` and `2 ^ t + 2 ≤ z`, the number `2 ^ z + 2 * dpow u - dpow t` has an odd prime
factor `3 mod 4`. -/
theorem exists_prime_dvd_split {z u t : ℕ} (htu : t < u) (hz : 2 ^ t + 2 ≤ z) :
    ∃ p, p.Prime ∧ p ∣ 2 ^ z + 2 * dpow u - dpow t ∧ p ≠ 2 ∧ p % 4 = 3 := by
  set a := 2 ^ t with ha
  have hau : 2 * a ≤ 2 ^ u := by
    rw [ha, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) htu
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  obtain ⟨b, hb⟩ : ∃ b, z = a + 2 + b := ⟨z - (a + 2), by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ u + 1 = a + 2 + c := ⟨2 ^ u + 1 - (a + 2), by omega⟩
  have hdu : 2 * dpow u = 2 ^ a * (4 * 2 ^ c) := by
    rw [dpow, ← pow_succ', show 2 ^ u + 1 = a + 2 + c from hc, pow_add, pow_add]; ring
  have hz' : 2 ^ z = 2 ^ a * (4 * 2 ^ b) := by rw [hb, pow_add, pow_add]; ring
  set w := 4 * 2 ^ b + 4 * 2 ^ c - 1 with hw
  have hw4 : w % 4 = 3 := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  have hy : 2 ^ z + 2 * dpow u - dpow t = 2 ^ a * w := by
    have h1 : 2 ^ a * w + 2 ^ a = 2 ^ a * (4 * 2 ^ b) + 2 ^ a * (4 * 2 ^ c) := by
      rw [← mul_add, ← mul_add_one]
      congr 1
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    rw [hz', hdu, dpow, ← ha]
    omega
  by_contra! h
  have := mod_four_eq_one_of_forall_prime_dvd (q := w) (fun p hp hpw hp2 => by
    have := h p hp (hy ▸ dvd_mul_of_dvd_right hpw _) hp2
    have := hp.eq_two_or_odd.resolve_left hp2
    omega) (by omega)
  omega

private theorem sq_sub_one (x : ℕ) : x ^ 2 - 1 = (x + 1) * (x - 1) := by
  rcases x with _ | y
  · simp
  · apply Nat.sub_eq_of_eq_add
    simp only [Nat.add_sub_cancel]
    ring

/-- `R_r` and `R_s` are coprime for coprime `r` and `s`. -/
private theorem coprime_two_pow_sub_one {r s : ℕ} (h : r.Coprime s) :
    (2 ^ r - 1).Coprime (2 ^ s - 1) := by
  rw [Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one, h.gcd_eq_one]; norm_num

/-- `2 ^ 2 ^ k + 1` is coprime to `R_r` for odd `r`. -/
theorem coprime_fermat {k r : ℕ} (hr : Odd r) : (2 ^ 2 ^ k + 1).Coprime (2 ^ r - 1) := by
  have hdvd : 2 ^ 2 ^ k + 1 ∣ 2 ^ 2 ^ (k + 1) - 1 := by
    have h : 2 ^ 2 ^ (k + 1) = (2 ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
    rw [h]
    exact ⟨_, sq_sub_one _⟩
  refine Nat.Coprime.coprime_dvd_left hdvd (coprime_two_pow_sub_one ?_)
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (by rintro ⟨m, rfl⟩; exact (Nat.not_even_iff_odd.2 hr) (even_two_mul m)))

/-- A prime `3 mod 8` divides no `R_r` with `r` odd. -/
theorem not_dvd_of_mod_eight {l r : ℕ} (hl : l.Prime) (hl8 : l % 8 = 3) (hr : Odd r) :
    ¬l ∣ 2 ^ r - 1 := by
  intro hd
  have := Fact.mk hl
  have h1 : (2 : ZMod l) ^ r = 1 := by
    have : ((2 ^ r - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at this
    push_cast at this
    exact sub_eq_zero.1 this
  obtain ⟨k, rfl⟩ := hr
  have hsq : IsSquare (2 : ZMod l) :=
    ⟨2 ^ (k + 1), by rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, pow_succ,
      h1, one_mul]⟩
  rcases (ZMod.exists_sq_eq_two_iff (by rintro rfl; omega)).1 hsq with h | h <;> omega

/-- For numbers at least `2`, the sum is at most the product. -/
private theorem sum_le_prod (D : Finset ℕ) (hD : ∀ s ∈ D, 2 ≤ s) : ∑ s ∈ D, s ≤ ∏ s ∈ D, s := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 := hD a (Finset.mem_insert_self a D)
    have ih := ih fun s hs => hD s (Finset.mem_insert_of_mem hs)
    rcases D.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have : 2 ≤ ∏ s ∈ D, s := le_trans (hD b (Finset.mem_insert_of_mem hb))
        (Finset.single_le_prod (fun s hs => by
          have := hD s (Finset.mem_insert_of_mem hs); change 1 ≤ s; omega) hb)
      nlinarith

/-- If distinct primes `s ≥ 3` of `D` divide `r` and `r ∉ D`, `r ≥ 1`, then their sum is less
than `r`. -/
private theorem sum_lt_of_dvd (D : Finset ℕ) (hD : ∀ s ∈ D, s.Prime ∧ 3 ≤ s) {r : ℕ}
    (hr : 1 ≤ r) (hdvd : ∀ s ∈ D, s ∣ r) (hrD : r ∉ D) : ∑ s ∈ D, s < r := by
  have hprod : ∏ s ∈ D, s ∣ r :=
    Finset.prod_primes_dvd r (fun s hs => (hD s hs).1.prime) hdvd
  have hprod_le := Nat.le_of_dvd hr hprod
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [Finset.sum_empty]; omega
  rcases (D.erase a).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · have : D = {a} := by
      ext x; constructor
      · intro hx; by_contra hxa
        exact (Finset.notMem_empty x) (he ▸ Finset.mem_erase.2 ⟨by simpa using hxa, hx⟩)
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact ha
    subst this
    simp only [Finset.sum_singleton]
    have := Nat.le_of_dvd hr (hdvd a (Finset.mem_singleton_self a))
    have : a ≠ r := fun h => hrD (h ▸ Finset.mem_singleton_self a)
    omega
  · have hsum := sum_le_prod (D.erase a) fun s hs => by
      have := (hD s (Finset.mem_of_mem_erase hs)).2; omega
    have h3 : 3 ≤ ∏ s ∈ D.erase a, s := le_trans (hD b (Finset.mem_of_mem_erase hb)).2
      (Finset.single_le_prod (fun s hs => by
        have := (hD s (Finset.mem_of_mem_erase hs)).2; change 1 ≤ s; omega) hb)
    have ha3 := (hD a ha).2
    rw [← Finset.add_sum_erase D _ ha]
    rw [← Finset.mul_prod_erase D _ ha] at hprod_le
    nlinarith

/-- If `R_r` divides `∏_{s ∈ 𝒮} R_s` for a set `𝒮` of primes `s ≥ 3` and `r ≥ 2`, then
`r ∈ 𝒮`. -/
theorem mem_of_dvd_prod {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s) {r : ℕ} (hr : 2 ≤ r)
    (hdvd : 2 ^ r - 1 ∣ ∏ s ∈ S, (2 ^ s - 1)) : r ∈ S := by
  by_contra hrS
  set D := S.filter (· ∣ r) with hD
  have h1 : 2 ^ r - 1 ∣ ∏ s ∈ D, (2 ^ s - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∣ r)] at hdvd
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.prod_right fun s hs => ?_) hdvd
    obtain ⟨hsS, hsr⟩ := Finset.mem_filter.1 hs
    exact coprime_two_pow_sub_one
      ((Nat.Prime.coprime_iff_not_dvd (hS s hsS).1).2 hsr).symm
  have hsum : ∑ s ∈ D, s < r :=
    sum_lt_of_dvd D (fun s hs => hS s (Finset.mem_filter.1 hs).1) (by omega)
      (fun s hs => (Finset.mem_filter.1 hs).2) (fun h => hrS (Finset.mem_filter.1 h).1)
  have hpos : 0 < ∏ s ∈ D, (2 ^ s - 1) := Finset.prod_pos fun s hs => by
    have := (hS s (Finset.mem_filter.1 hs).1).2
    have : 2 ≤ 2 ^ s := Nat.le_self_pow (by omega) 2
    omega
  have h2 := Nat.le_of_dvd hpos h1
  have h3 : ∏ s ∈ D, (2 ^ s - 1) ≤ 2 ^ (r - 1) := by
    calc ∏ s ∈ D, (2 ^ s - 1) ≤ ∏ s ∈ D, 2 ^ s := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
      _ = 2 ^ ∑ s ∈ D, s := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : 2 ≤ 2 ^ (r - 1) := Nat.le_self_pow (by omega) 2
  omega

/-- For a set `D` of primes `s ≥ 3`, a divisor `g` of `2 ^ 2 ^ k + 1` and a prime `ℓ ≡ 3 (mod 8)`,
`R_r` divides `(∏_{s ∈ D} R_s) g ℓ`, for odd `r ≥ 2`, exactly when `r ∈ D`. -/
theorem R_dvd_prod_mul_iff {D : Finset ℕ} (hD : ∀ s ∈ D, s.Prime ∧ 3 ≤ s) {k g l : ℕ}
    (hg : g ∣ 2 ^ 2 ^ k + 1) (hl : l.Prime) (hl8 : l % 8 = 3) {r : ℕ} (hr : Odd r)
    (hr2 : 2 ≤ r) : 2 ^ r - 1 ∣ (∏ s ∈ D, (2 ^ s - 1)) * (g * l) ↔ r ∈ D := by
  refine ⟨fun h => mem_of_dvd_prod hD hr2 ?_,
    fun h => dvd_mul_of_dvd_left (D.dvd_prod_of_mem _ h) _⟩
  have hcop : (2 ^ r - 1).Coprime (g * l) :=
    Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_left hg (coprime_fermat hr)).symm
      ((Nat.Prime.coprime_iff_not_dvd hl).2 (not_dvd_of_mod_eight hl hl8 hr)).symm
  exact hcop.dvd_of_dvd_mul_right h

private theorem two_pow_sub_one_mod_six {s : ℕ} (hs : Odd s) : (2 ^ s - 1) % 6 = 1 := by
  obtain ⟨k, rfl⟩ := hs
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  rw [this]
  omega

/-- For a set `D` of odd numbers and `c ≡ 5 (mod 6)`, `(∏_{s ∈ D} R_s) c ≡ 5 (mod 6)`. -/
theorem prod_R_mul_mod_six {D : Finset ℕ} (hD : ∀ s ∈ D, Odd s) {c : ℕ} (hc : c % 6 = 5) :
    (∏ s ∈ D, (2 ^ s - 1)) * c % 6 = 5 := by
  rw [Nat.mul_mod, Finset.prod_nat_mod,
    Finset.prod_congr rfl (g := fun _ => 1) fun s hs => two_pow_sub_one_mod_six (hD s hs), hc]
  simp

/-- If `2 ^ (e + 2) ∣ p - 1`, then `R_p X ≡ X` modulo `2 ^ 2 ^ (e + 1) + 1`: if the latter
divides `X + λ`, it divides `R_p X + λ`. -/
theorem fermat_dvd_R_mul_add {e p X lam : ℕ} (hp : 1 ≤ p) (h : 2 ^ (e + 2) ∣ p - 1)
    (hX : 2 ^ 2 ^ (e + 1) + 1 ∣ X + lam) : 2 ^ 2 ^ (e + 1) + 1 ∣ (2 ^ p - 1) * X + lam := by
  have h1 : 2 ^ 2 ^ (e + 1) + 1 ∣ 2 ^ 2 ^ (e + 2) - 1 := by
    have hsq : 2 ^ 2 ^ (e + 2) = (2 ^ 2 ^ (e + 1)) ^ 2 := by rw [pow_succ 2 (e + 1), pow_mul]
    rw [hsq]
    exact ⟨_, sq_sub_one _⟩
  have h2 : 2 ^ 2 ^ (e + 2) - 1 ∣ 2 ^ (p - 1) - 1 :=
    (Nat.pow_sub_one_dvd_pow_sub_one_iff (by norm_num)).2 h
  have h4 : 2 ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ']; congr 1; omega
  have h5 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have : (2 ^ p - 1) * X + lam = 2 * (2 ^ (p - 1) - 1) * X + (X + lam) := by
    rw [show 2 ^ p - 1 = 2 * (2 ^ (p - 1) - 1) + 1 by omega]
    ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h1.trans h2) 2) _) hX

end Cslib.SetCircuit.Hardness.Realization
