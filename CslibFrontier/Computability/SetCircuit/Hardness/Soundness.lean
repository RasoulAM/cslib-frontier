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
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Soundness of accepting witnesses

An accepting witness `N = 2 ^ z + 2 * dpow u` of a Fractran program `F` certifies that the run of
`F` from `2 ^ ν₂(m)`, where `m = (u - T) / 10`, returns to a power of two
([Anonymous][Anonymous2026SetCircuits], Lemma 7.5). The split of `N` at `t = u` has summand
`y = 2 ^ z + 2 ^ 2 ^ u`, whose odd prime factors are `1 mod 4`; so rule (M1) makes `m` clean and
marked with a marked successor, and rule (M2) lets Lemma 6.4 follow the marks.

## Main results

* `Cslib.SetCircuit.Hardness.mod_four_eq_one_of_dvd_two_pow_add_two_pow`: an odd prime dividing
  `2 ^ a + 2 ^ c` with `a` and `c` even is `1 mod 4`.
* `Cslib.SetCircuit.Hardness.shaped_exponents_eq`: the exponents of a shaped number are unique.
* `Cslib.SetCircuit.Hardness.Addr.reaches₁_of_isAcceptingWitness`: Lemma 7.5 (soundness).

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

/-- An odd prime dividing `2 ^ a + 2 ^ c`, for even `a` and `c`, is `1` modulo `4`: `-1` is a
square modulo it. -/
theorem mod_four_eq_one_of_dvd_two_pow_add_two_pow {a c p : ℕ} (ha : Even a) (hc : Even c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 2 ^ c) : p % 4 = 1 := by
  wlog hlt : a ≤ c generalizing a c
  · exact this hc ha (by rwa [add_comm]) (by omega)
  obtain ⟨e, he⟩ : ∃ e, c = a + 2 * e := ⟨(c - a) / 2, by
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hc; omega⟩
  have hsplit : 2 ^ a + 2 ^ c = 2 ^ a * (4 ^ e + 1) := by
    rw [he, pow_add, pow_mul]; ring
  have hcop : p.Coprime (2 ^ a) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  rw [hsplit] at hdvd
  have hdvd' := hcop.dvd_of_dvd_mul_left hdvd
  have := Fact.mk hp
  have hzero : ((4 ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd'
  have hsq : ((2 : ZMod p) ^ e) ^ 2 = -1 := by
    push_cast at hzero
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    linear_combination hzero
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd := hp.eq_two_or_odd
  omega

private theorem two_pow_mul_odd_inj {a c x y : ℕ} (hx : ¬2 ∣ x) (hy : ¬2 ∣ y)
    (h : 2 ^ a * x = 2 ^ c * y) : a = c ∧ x = y := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero 2)
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero 2)
  have h2 := congrArg (fun n => n.factorization 2) h
  simp only [Nat.factorization_mul (pow_pos two_pos _).ne' hx0,
    Nat.factorization_mul (pow_pos two_pos _).ne' hy0, Nat.Prime.factorization_pow Nat.prime_two,
    add_apply, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hx, Nat.factorization_eq_zero_of_not_dvd hy,
    add_zero] at h2
  subst h2
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

private theorem not_two_dvd_one_add_two_pow {k : ℕ} (hk : k ≠ 0) : ¬2 ∣ 1 + 2 ^ k := by
  rw [Nat.dvd_add_left (dvd_pow_self 2 hk)]
  norm_num

private theorem two_pow_add_two_pow_eq_of_le {a b c d : ℕ} (hab : a ≤ b) (hcd : c < d)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hR : 2 ^ c + 2 ^ d = 2 ^ c * (1 + 2 ^ (d - c)) := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hcd.le]
  have hRodd := not_two_dvd_one_add_two_pow (show d - c ≠ 0 by omega)
  rcases hab.lt_or_eq with hab | rfl
  · have hL : 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
    obtain ⟨rfl, hx⟩ := two_pow_mul_odd_inj (not_two_dvd_one_add_two_pow (by omega)) hRodd
      (hL.symm.trans (h.trans hR))
    have := Nat.pow_right_injective le_rfl (Nat.add_left_cancel hx)
    exact ⟨rfl, by omega⟩
  · have hL : 2 ^ a + 2 ^ a = 2 ^ (a + 1) * 1 := by ring
    have := (two_pow_mul_odd_inj (by norm_num) hRodd (hL.symm.trans (h.trans hR))).2
    have : 0 < 2 ^ (d - c) := by positivity
    omega

private theorem two_pow_add_two_pow_eq {a b c d : ℕ} (hcd : c ≠ d)
    (h : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hab <;> rcases hcd.lt_or_gt with hcd | hcd
  · exact Or.inl (two_pow_add_two_pow_eq_of_le hab hcd h)
  · exact Or.inr (two_pow_add_two_pow_eq_of_le hab hcd (h.trans (add_comm _ _)))
  · obtain ⟨h1, h2⟩ := two_pow_add_two_pow_eq_of_le hab hcd ((add_comm _ _).trans h)
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := two_pow_add_two_pow_eq_of_le hab hcd
      ((add_comm _ _).trans (h.trans (add_comm _ _)))
    exact Or.inl ⟨h2, h1⟩

/-- The exponents `z` and `u` of a shaped number `2 ^ z + 2 * dpow u` (with `6 ∣ z` and
`u > 0`) are determined by the number: its binary ones sit at the positions `z` and `2 ^ u + 1`,
which differ in parity. -/
theorem shaped_exponents_eq {z u z' u' : ℕ} (hz' : 6 ∣ z') (hu' : 0 < u')
    (h : 2 ^ z + 2 * dpow u = 2 ^ z' + 2 * dpow u') : z = z' ∧ u = u' := by
  have hd (j : ℕ) : 2 * dpow j = 2 ^ (2 ^ j + 1) := by rw [dpow, pow_succ']
  rw [hd, hd] at h
  have h2u' : 2 ∣ 2 ^ u' := dvd_pow_self 2 hu'.ne'
  rcases two_pow_add_two_pow_eq (by omega) h with ⟨rfl, h2⟩ | ⟨-, h2⟩
  · exact ⟨rfl, Nat.pow_right_injective le_rfl (show 2 ^ u = 2 ^ u' by omega)⟩
  · rcases Nat.eq_zero_or_pos u with rfl | hu
    · omega
    · have : 2 ∣ 2 ^ u := dvd_pow_self 2 hu.ne'
      omega

namespace Addr

open Cslib.Machines

variable {F : Fractran}

/-- An address `v ≤ m_N` is the address of the split `(T + 10 v, N - dpow (T + 10 v))`. -/
private theorem isSplit_of_le {N z u v : ℕ} (hN : N = 2 ^ z + 2 * dpow u) (hTu : T F < u)
    (hv : IsAddress v) (hvm : v ≤ (u - T F) / 10) :
    IsSplit (T F) N (T F + 10 * v) (N - dpow (T F + 10 * v)) ∧
      (T F + 10 * v - T F) / 10 = v := by
  have htu : T F + 10 * v ≤ u := by omega
  have hle : dpow (T F + 10 * v) ≤ dpow u :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos htu)
  have hpos : 0 < dpow u := by unfold dpow; positivity
  obtain ⟨hv0, k, hk⟩ := hv
  generalize 2 ^ z = A at hN
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- **Lemma 7.5 (soundness).** If `N = 2 ^ z + 2 * dpow u` is an accepting witness of a
three-free Fractran program `F`, then the run of `F` from `2 ^ ν₂(m)`, with
`m = (u - T) / 10`, returns to a power of two after at least one step, i.e. `ν₂(m)` lies in the
first-return set of `F`. -/
theorem reaches₁_of_isAcceptingWitness (h3 : ThreeFree F) {N z u : ℕ}
    (hN : IsAcceptingWitness F N) (hNzu : N = 2 ^ z + 2 * dpow u) :
    ∃ e, StateTransition.Reaches₁ F.step (2 ^ ((u - T F) / 10).factorization 2) (2 ^ e) := by
  obtain ⟨⟨z', u', hz', hTu, hmod, hN'⟩, hrules⟩ := hN
  obtain ⟨rfl, rfl⟩ := shaped_exponents_eq hz' (by omega) (hNzu.symm.trans hN')
  have hm : IsAddress ((u - T F) / 10) := ⟨by omega, by omega⟩
  obtain ⟨hsplit, haddr⟩ := isSplit_of_le hNzu hTu hm le_rfl
  have htm : T F + 10 * ((u - T F) / 10) = u := by omega
  have hy : N - dpow u = 2 ^ z + 2 ^ 2 ^ u := by rw [hNzu]; unfold dpow; generalize 2 ^ z = A; omega
  rw [htm, hy] at hsplit
  rw [htm] at haddr
  have h1mod4 : ∀ p, p.Prime → p ∣ 2 ^ z + 2 ^ 2 ^ u → p ≠ 2 → p % 4 = 1 := by
    intro p hp hpy hp2
    exact mod_four_eq_one_of_dvd_two_pow_add_two_pow
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 6).trans hz'))
      ((Nat.even_pow' (by omega)).2 even_two) hp hp2 hpy
  obtain ⟨hclean, hmarked, hsucc⟩ := haddr ▸ (hrules _ _ hsplit).1 h1mod4
  refine reaches₁_of_marks h3 (M := {v | Marked F N v}) (fun v hv => hv.1) hmarked hclean
    hsucc fun v hv hvm hc => ?_
  obtain ⟨hsv, hav⟩ := isSplit_of_le hNzu hTu hv.1 hvm
  have := (hrules _ _ hsv).2
  rw [hav] at this
  exact this hv hc

end Addr

end Cslib.SetCircuit.Hardness
