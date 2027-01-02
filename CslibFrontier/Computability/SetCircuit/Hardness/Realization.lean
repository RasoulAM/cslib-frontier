/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
public import Mathlib.Data.Nat.ModEq
import CslibFrontier.Computability.SetCircuit.Hardness.Addresses
import CslibFrontier.Computability.SetCircuit.Hardness.RealizationAddr
import CslibFrontier.Computability.SetCircuit.Hardness.RealizationArith
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp

/-!
# The realization lemma

For a Fractran program `F` in which `3` divides no numerator or denominator, every `e` in the
first-return set of `F` has an accepting witness `N = 2 ^ z + 2 * dpow u` with
`2 ^ (e + 1) ∥ u - T` and `z ≡ 2 ^ u + 1 + λ (mod 2 ^ 2 ^ (e + 1) + 1)`
([Anonymous][Anonymous2026SetCircuits], Lemma 7.6).

## Proof

Let `n_0 = 2 ^ e, …, n_H` be a run to a power of two, `γ_j = 3 Q ^ (H - j) n_j` and `μ = γ_0`.
We take distinct primes `q_j ≡ -1 (mod K)` larger than all `γ_i`, `L` and `T`, and a prime
`p ≡ 1 (mod K 2 ^ (e + 2))` with `q_j ∣ γ_j p + L`, larger than the cofactor `X` below.
Put `u = T + 10 μ p`, `A = (2 ^ p - 1) X` and `z = 2 ^ u + 1 - A`, so that
`N = 2 ^ z (2 ^ A + 1)`.

The source chooses `A` by a counting argument. We instead take the explicit
`X = ∏_j (2 ^ q_j - 1) * g * ℓ`, where `g = gcd(λ, d)` for `d = 2 ^ 2 ^ (e + 1) + 1` and `ℓ` is a
Dirichlet prime `3 mod 8` that fixes `A` modulo `3` and `d`. Every prime factor of `g` and `ℓ` has
an even order of `2`, so they are coprime to every `2 ^ r - 1` with `r` odd. Hence, for odd
`r ≥ 2`, `2 ^ r - 1 ∣ A` exactly when `r ∈ {p, q_0, …, q_H}`, without the bound `r ≤ m + max 𝓑`
of the source, and `2 ^ (2 ^ r - 1) + 1 ∣ N` exactly when `2 ^ r - 1 ∣ A`. Since `p ≡ 1` modulo
`2 ^ (e + 2)`, `2 ^ p - 1 ≡ 1 (mod d)`, so the congruence of `A` modulo `d` is set before `p` is
chosen; this gives the bound `A < 2 ^ (u - 1)` directly.

The marked addresses up to `m = μ p` are then the `γ_j p`, and the rules (M1) and (M2) follow as
in the source. Only the start and the end of the run need to be clean, so the run need not stop at
its first power of two.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.exists_acceptingWitness`: the realization lemma.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Addr

open Cslib.Machines Cslib.SetCircuit.Hardness.Realization

variable {F : Fractran}

/-! ### Parameters of `F` -/

private theorem Q_odd : Odd (Q F) := by unfold Q; exact Odd.pow (by decide)

private theorem T_even : Even (T F) := ⟨100 + 5 * maxShift F, by rw [T]; ring⟩

/-! ### Choosing primes -/

/-- Primes in progressions with prescribed residues modulo `K'` and pairwise distinct primes. -/
private theorem exists_prime_crt {H K' : ℕ} (hK' : 0 < K') (q c : ℕ → ℕ)
    (hq : ∀ j ≤ H, (q j).Prime) (hinj : ∀ i ≤ H, ∀ j ≤ H, q i = q j → i = j)
    (hqK : ∀ j ≤ H, (q j).Coprime K') (hc : ∀ j ≤ H, ¬q j ∣ c j) (b : ℕ) :
    ∃ p > b, p.Prime ∧ p ≡ 1 [MOD K'] ∧ ∀ j ≤ H, p ≡ c j [MOD q j] := by
  set t := Finset.range (H + 1)
  have hmem : ∀ {j}, j ∈ t ↔ j ≤ H := by simp [t]
  have hs : ∀ j ∈ t, q j ≠ 0 := fun j hj => (hq j (hmem.1 hj)).ne_zero
  have pp : Set.Pairwise t (Function.onFun Nat.Coprime q) := fun i hi j hj hij =>
    (Nat.coprime_primes (hq i (hmem.1 hi)) (hq j (hmem.1 hj))).2
      fun h => hij (hinj i (hmem.1 hi) j (hmem.1 hj) h)
  obtain ⟨k₁, hk₁⟩ := Nat.chineseRemainderOfFinset c q t hs pp
  have co : K'.Coprime (∏ j ∈ t, q j) :=
    Nat.Coprime.prod_right fun j hj => (hqK j (hmem.1 hj)).symm
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co 1 k₁
  have hkq : ∀ j ≤ H, k ≡ c j [MOD q j] := fun j hj =>
    (hk2.of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans (hk₁ j (hmem.2 hj))
  have hcop : k.Coprime (K' * ∏ j ∈ t, q j) := by
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun j hj => ?_)
    · rw [Nat.Coprime, hk1.gcd_eq]; exact Nat.gcd_one_left _
    · rw [Nat.Coprime, (hkq j (hmem.1 hj)).gcd_eq, Nat.gcd_comm]
      exact (Nat.Prime.coprime_iff_not_dvd (hq j (hmem.1 hj))).2 (hc j (hmem.1 hj))
  obtain ⟨p, hpb, hp, hpk⟩ := Nat.forall_exists_prime_gt_and_modEq b
    (Nat.mul_ne_zero hK'.ne' (Finset.prod_ne_zero_iff.2 hs)) hcop
  refine ⟨p, hpb, hp, (hpk.of_mul_right _).trans hk1, fun j hj => ?_⟩
  exact ((hpk.of_mul_left _).of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans
    ((hk2.of_dvd (Finset.dvd_prod_of_mem q (hmem.2 hj))).trans (hk₁ j (hmem.2 hj)))

/-- A strictly increasing sequence of primes `≡ -1 (mod K)` above a bound. -/
private theorem exists_prime_seq {K : ℕ} (hK : 1 < K) (b : ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ j, (q j).Prime ∧ b < q j ∧ q j % K = K - 1 := by
  have hc : (K - 1).Coprime K := by
    have h := (Nat.coprime_self_add_right (m := K - 1) (n := 1)).2 (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hK.le] at h
  have : ∀ m, ∃ q > m, q.Prime ∧ q ≡ K - 1 [MOD K] := fun m =>
    Nat.forall_exists_prime_gt_and_modEq m (by omega) hc
  choose next hgt hpr hmod using this
  let q : ℕ → ℕ := fun j => Nat.rec (next b) (fun _ prev => next prev) j
  have hstep : ∀ j, q (j + 1) = next (q j) := fun _ => rfl
  have hspec : ∀ j, (q j).Prime ∧ b < q j ∧ q j % K = K - 1 := by
    intro j
    have hmod' : ∀ m, next m % K = K - 1 := fun m => by
      rw [hmod m, Nat.mod_eq_of_lt (by omega)]
    induction j with
    | zero => exact ⟨hpr b, hgt b, hmod' b⟩
    | succ j ih => rw [hstep]; exact ⟨hpr _, lt_trans ih.2.1 (hgt _), hmod' _⟩
  exact ⟨q, strictMono_nat_of_lt_succ fun j => by rw [hstep]; exact hgt _, hspec⟩

/-- A residue `c` with `q ∣ γ c + L` and `q ∤ c`. -/
private theorem exists_residue {q γ L : ℕ} (hq : q.Prime) (hγ : ¬q ∣ γ) (hL : ¬q ∣ L) :
    ∃ c, q ∣ γ * c + L ∧ ¬q ∣ c := by
  have := Fact.mk hq
  have hγ0 : (γ : ZMod q) ≠ 0 := fun h => hγ ((ZMod.natCast_eq_zero_iff _ _).1 h)
  refine ⟨(-(L : ZMod q) * (γ : ZMod q)⁻¹).val, ?_, fun h => hL ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  · have h' := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [ZMod.natCast_zmod_val] at h'
    rcases mul_eq_zero.1 h' with h' | h'
    · exact (ZMod.natCast_eq_zero_iff _ _).1 (neg_eq_zero.1 h')
    · exact absurd (inv_eq_zero.1 h') hγ0

/-- A residue `c` coprime to `d` with `d ∣ P c + λ`, for `P` coprime to `d`. -/
private theorem exists_coprime_residue {d lam P : ℕ} (hd : 0 < d) (hP : P.Coprime d)
    (hlam : lam.Coprime d) : ∃ c, d ∣ P * c + lam ∧ c.Coprime d := by
  have := NeZero.of_pos hd
  let v := ZMod.unitOfCoprime P hP
  have hc : d ∣ P * (-(lam : ZMod d) * (v⁻¹ : (ZMod d)ˣ)).val + lam := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hv : (P : ZMod d) * ((v⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
      rw [← ZMod.coe_unitOfCoprime P hP, Units.mul_inv]
    linear_combination (-(lam : ZMod d)) * hv
  refine ⟨_, hc, ?_⟩
  rw [Nat.Coprime, ← Nat.dvd_one, ← hlam]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P)).1
    ((Nat.gcd_dvd_right _ _).trans hc)

private theorem fermat_mod {e : ℕ} : (2 ^ 2 ^ (e + 1) + 1) % 2 = 1 ∧
    (2 ^ 2 ^ (e + 1) + 1) % 3 = 2 := by
  have h : 2 ^ 2 ^ (e + 1) = 4 ^ 2 ^ e := by rw [pow_succ', pow_mul]; norm_num
  have h3 : 4 ^ 2 ^ e % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 4 ^ 2 ^ e % 2 = 0 := by
    rw [Nat.pow_mod]; norm_num
  rw [h]
  omega

/-- The cofactor `g ℓ` for `d = 2 ^ 2 ^ (e + 1) + 1`: `g ∣ d`, `ℓ` a prime `3 mod 8`,
`g ℓ ≡ 5 (mod 6)` and `d ∣ P g ℓ + λ`. -/
private theorem exists_cofactor {e lam P : ℕ} (hP : P.Coprime (2 ^ 2 ^ (e + 1) + 1)) :
    ∃ g l, g ∣ 2 ^ 2 ^ (e + 1) + 1 ∧ l.Prime ∧ l % 8 = 3 ∧ g * l % 6 = 5 ∧
      2 ^ 2 ^ (e + 1) + 1 ∣ P * (g * l) + lam := by
  obtain ⟨hd2, hd3⟩ := fermat_mod (e := e)
  generalize 2 ^ 2 ^ (e + 1) + 1 = d at hP hd2 hd3 ⊢
  have hd0 : 0 < d := by omega
  set g := Nat.gcd lam d with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hd0
  set d' := d / g
  set lam' := lam / g
  have hdd' : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hll' : lam = g * lam' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hd'0 : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_right _ _)) hg0
  obtain ⟨c, hc, hcc⟩ := exists_coprime_residue hd'0
    (hP.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
    (Nat.coprime_div_gcd_div_gcd hg0)
  have hg2 : g % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hd2) (Nat.gcd_dvd_right _ _))
  have h3g : g % 3 ≠ 0 := fun h => by
    have := (Nat.dvd_of_mod_eq_zero h).trans (Nat.gcd_dvd_right lam d)
    omega
  set r := if g % 3 = 1 then 11 else 19 with hr
  have hr24 : r.Coprime 24 := by rw [hr]; split_ifs <;> decide
  have co : Nat.Coprime 24 d' := by
    refine Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) ?_
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    refine Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left 3 ?_, ?_⟩
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder co r c
  have hkc : k.Coprime (24 * d') := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, hk1.gcd_eq]; exact hr24
    · rw [Nat.Coprime, hk2.gcd_eq]; exact hcc
  obtain ⟨l, -, hl, hlk⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega) hkc
  have hl24 : l % 24 = r := by
    have := (hlk.of_mul_right _).trans hk1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (show r < 24 by rw [hr]; split_ifs <;> norm_num)] at this
    exact this
  rw [hr] at hl24
  refine ⟨g, l, Nat.gcd_dvd_right _ _, hl, by split_ifs at hl24 <;> omega, ?_, ?_⟩
  · rw [Nat.mul_mod]
    split_ifs at hl24 with h
    · rw [show g % 6 = 1 by omega, show l % 6 = 5 by omega]
    · rw [show g % 6 = 5 by omega, show l % 6 = 1 by omega]
  · have hdl : d' ∣ P * l + lam' := by
      have := ((hlk.of_mul_left _).trans hk2).mul_left P |>.add_right lam'
      exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 hc)))
    rw [hdd', hll', show P * (g * l) + g * lam' = g * (P * l + lam') by ring]
    exact Nat.mul_dvd_mul_left g hdl

/-! ### Small arithmetic facts -/

private theorem two_pow_mod_six {u : ℕ} (hu : Even u) (hu2 : 2 ≤ u) : 2 ^ u % 6 = 4 := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 2 ^ (j + 1 + (j + 1)) = 4 * 4 ^ j := by
    rw [← two_mul, pow_mul]; norm_num; ring
  rw [this]
  omega

private theorem coprime_of_mod_eq {r K : ℕ} (hK : 1 < K) (h : r % K = 1 ∨ r % K = K - 1) :
    r.Coprime K := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
  rcases h with h | h
  · rw [h, Nat.gcd_one_left]
  · rw [h]
    have h' := (Nat.coprime_self_add_right (m := K - 1) (n := 1)).2 (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel hK.le] at h'

/-! ### Choosing the primes -/

/-- The primes `q_j`: a strictly increasing sequence of primes `q_j ≡ -1 (mod K)` above `b` and
above all `γ_i`, with residues `c_j` such that `q_j ∣ γ_j c_j + L` and `q_j ∤ c_j` for `j ≤ H`. -/
private theorem exists_primes_q {H : ℕ} {γ : ℕ → ℕ} (hγ : ∀ j ≤ H, 0 < γ j) (b : ℕ) :
    ∃ q c : ℕ → ℕ, StrictMono q ∧
      (∀ j, (q j).Prime ∧ b < q j ∧ q j % K F = K F - 1 ∧ ∀ i ≤ H, γ i < q j) ∧
      ∀ j ≤ H, q j ∣ γ j * c j + L F ∧ ¬q j ∣ c j := by
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hγΓ : ∀ i ≤ H, γ i ≤ ∑ i ∈ Finset.range (H + 1), γ i := fun i hi =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  obtain ⟨q, hqmono, hqspec⟩ := exists_prime_seq (K := K F) (by omega)
    (∑ i ∈ Finset.range (H + 1), γ i + L F + b)
  have hqγ : ∀ j, ∀ i ≤ H, γ i < q j := fun j i hi => by
    have := hγΓ i hi
    have := (hqspec j).2.1
    omega
  have hres : ∀ j, ∃ c, j ≤ H → q j ∣ γ j * c + L F ∧ ¬q j ∣ c := by
    intro j
    by_cases hj : j ≤ H
    · have := hqγ j j hj
      have := (hqspec j).2.1
      obtain ⟨c, h1, h2⟩ := exists_residue (hqspec j).1
        (fun h => absurd (Nat.le_of_dvd (hγ j hj) h) (by omega))
        (fun h => absurd (Nat.le_of_dvd (L_pos F) h) (by omega))
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose c hc using hres
  refine ⟨q, c, hqmono, fun j => ⟨(hqspec j).1, ?_, (hqspec j).2.2, hqγ j⟩, hc⟩
  have := (hqspec j).2.1
  omega

/-- The prime `p`: a prime above `b` with `p ≡ 1 (mod K 2 ^ (e + 2))`, `q_j ∤ p` and
`q_j ∣ γ_j p + L` for `j ≤ H`. -/
private theorem exists_prime_p {H : ℕ} (e : ℕ) {q c γ : ℕ → ℕ} (hqmono : StrictMono q)
    (hq : ∀ j, (q j).Prime ∧ q j % K F = K F - 1) (hqodd : ∀ j, Odd (q j))
    (hc : ∀ j ≤ H, q j ∣ γ j * c j + L F ∧ ¬q j ∣ c j) (b : ℕ) :
    ∃ p > b, p.Prime ∧ p % K F = 1 ∧ 2 ^ (e + 2) ∣ p - 1 ∧ (∀ j ≤ H, ¬q j ∣ p) ∧
      ∀ j ≤ H, q j ∣ γ j * p + L F := by
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hK' : 0 < K F * 2 ^ (e + 2) := Nat.mul_pos (K_pos F) (by positivity)
  obtain ⟨p, hpb, hp, hp1, hpc⟩ := exists_prime_crt (H := H) hK' q c (fun j _ => (hq j).1)
    (fun i _ j _ h => hqmono.injective h)
    (fun j _ => Nat.Coprime.mul_right (coprime_of_mod_eq (by omega) (Or.inr (hq j).2))
      ((Nat.coprime_two_right.2 (hqodd j)).pow_right _))
    (fun j hj => (hc j hj).2) b
  have hpK : p % K F = 1 := by
    have := hp1.of_mul_right (2 ^ (e + 2))
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < K F)] at this
  refine ⟨p, hpb, hp, hpK, (Nat.modEq_iff_dvd' hp.one_lt.le).1 (hp1.of_mul_left _).symm,
    fun j _ h => ?_, fun j hj => ?_⟩
  · have := ((Nat.prime_dvd_prime_iff_eq (hq j).1 hp).1 h) ▸ (hq j).2
    omega
  · exact Nat.modEq_zero_iff_dvd.1 ((((hpc j hj).mul_left (γ j)).add_right (L F)).trans
      (Nat.modEq_zero_iff_dvd.2 (hc j hj).1))

/-! ### Accepting witnesses from the chosen data -/

/-- The address `γ_j = 3 Q ^ (H - j) n_j`. -/
private def gam (F : Fractran) (H : ℕ) (n : ℕ → ℕ) (j : ℕ) : ℕ := 3 * Q F ^ (H - j) * n j

/-- If the divisors `R_r` of an odd `A`, for odd `r ≥ 2`, are those with `P r`, then the test
`C_σ^N(m)` for `N = 2 ^ z (2 ^ A + 1)` asks for some `r ∈ R_σ` with `P r` dividing `m`. -/
private theorem test_iff {A z : ℕ} (hAo : Odd A) {P : ℕ → Prop}
    (hA : ∀ r, Odd r → 2 ≤ r → (2 ^ r - 1 ∣ A ↔ P r)) (pos : Bool) (m : ℕ) :
    Test F pos (2 ^ z * (2 ^ A + 1)) m ↔ ∃ r ∈ Rset F pos, r ∣ m ∧ P r := by
  refine exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => ?_
  have hro : Odd r := Nat.coprime_two_right.1
    ((coprime_K_of_mem_Rset hr).coprime_dvd_right ((by norm_num : 2 ∣ 30).trans (thirty_dvd_K F)))
  have hrT : T F + 5 < r := hr.1
  rw [two_pow_R_add_one_dvd_iff (by omega) hAo, hA r hro (by omega)]

/-- The marked addresses up to `γ_0 p` are the `γ_j p`: if `w p ≤ γ_0 p` and `q_j ∣ w p + L`,
then `w = γ_j`, as `q_j ∣ γ_j p + L`, `q_j ∤ p` and `w, γ_j < q_j`. -/
private theorem eq_gam_of_le {H p : ℕ} {n q : ℕ → ℕ} (hp : 0 < p)
    (hq : ∀ j ≤ H, (q j).Prime) (hγq : ∀ i ≤ H, ∀ j ≤ H, gam F H n i < q j)
    (hqd : ∀ j ≤ H, q j ∣ gam F H n j * p + L F) (hqp : ∀ j ≤ H, ¬q j ∣ p) {w j : ℕ}
    (hw : w * p ≤ gam F H n 0 * p) (hj : j ≤ H) (hqj : q j ∣ w * p + L F) :
    w = gam F H n j := by
  have hw' : w ≤ gam F H n 0 := Nat.le_of_mul_le_mul_right hw hp
  have h1 : w * p + L F ≡ gam F H n j * p + L F [MOD q j] :=
    (Nat.modEq_zero_iff_dvd.2 hqj).trans (Nat.modEq_zero_iff_dvd.2 (hqd j hj)).symm
  have h2 := Nat.ModEq.cancel_right_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd (hq j hj)).2 (hqp j hj)) (Nat.ModEq.add_right_cancel' _ h1)
  exact h2.eq_of_lt_of_lt (lt_of_le_of_lt hw' (hγq 0 (Nat.zero_le _) j hj)) (hγq j hj j hj)

/-- An accepting witness from the chosen run, primes and exponent. -/
private theorem isAcceptingWitness_of_data (hF : ThreeFree F) {H e : ℕ} (hH : 1 ≤ H)
    {n : ℕ → ℕ} (h0 : n 0 = 2 ^ e) (hk : ∃ k, n H = 2 ^ k)
    (hs : ∀ j < H, F.step (n j) = some (n (j + 1)))
    {p : ℕ} (hp : p.Prime) (hpS : ∀ s ∈ S F, ¬s ∣ p) (hpK : p % K F = 1) (hpT : T F + 5 < p)
    {q : ℕ → ℕ} (hq : ∀ j ≤ H, (q j).Prime ∧ q j % K F = K F - 1 ∧ T F + 5 < q j)
    (hγq : ∀ i ≤ H, ∀ j ≤ H, gam F H n i < q j)
    (hqd : ∀ j ≤ H, q j ∣ gam F H n j * p + L F) (hqp : ∀ j ≤ H, ¬q j ∣ p)
    {A z u : ℕ} (hAo : Odd A)
    (hA : ∀ r, Odd r → 2 ≤ r → (2 ^ r - 1 ∣ A ↔ r = p ∨ ∃ j ≤ H, r = q j))
    (hu : u = T F + 10 * (gam F H n 0 * p)) (hzA : z + A = 2 ^ u + 1)
    (hz : 2 ^ (u - 1) ≤ z) (h6 : 6 ∣ z) :
    IsAcceptingWitness F (2 ^ z + 2 * dpow u) := by
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hrun := run_spec h0 hs
  have hA1 : 1 ≤ A := hAo.pos
  have hNA : 2 ^ z + 2 * dpow u = 2 ^ z * (2 ^ A + 1) := by
    rw [dpow, ← pow_succ', ← hzA, pow_add]
    ring
  have hTt : ∀ m, Test F true (2 ^ z + 2 * dpow u) m ↔ p ∣ m := fun m => by
    rw [hNA, test_iff hAo hA]
    simp only [Rset, Set.mem_ofPred_eq, ↓reduceIte]
    constructor
    · rintro ⟨r, ⟨-, hrK⟩, hrm, rfl | ⟨j, hj, rfl⟩⟩
      · exact hrm
      · have := (hq j hj).2.1
        omega
    · exact fun hpm => ⟨p, ⟨hpT, hpK⟩, hpm, Or.inl rfl⟩
  have hTf : ∀ m, Test F false (2 ^ z + 2 * dpow u) m ↔ ∃ j ≤ H, q j ∣ m := fun m => by
    rw [hNA, test_iff hAo hA]
    simp only [Rset, Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨r, ⟨-, hrK⟩, hrm, rfl | ⟨j, hj, rfl⟩⟩
      · omega
      · exact ⟨j, hj, hrm⟩
    · rintro ⟨j, hj, hqm⟩
      exact ⟨q j, ⟨(hq j hj).2.2, (hq j hj).2.1⟩, hqm, Or.inr ⟨j, hj, rfl⟩⟩
  -- the addresses `γ_j p` along the run
  have hclean : ∀ j ≤ H, ∀ k, n j = 2 ^ k → Clean F (gam F H n j * p) := fun j hj k hk =>
    ⟨k, by rw [gam, config_three_mul_Q_pow_mul_mul hF _ (hrun j hj).1 (fun l hl => (hrun j hj).2 l
      (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)) hpS, hk]⟩
  have hsucc : ∀ j < H, succ F (gam F H n j * p) = some (gam F H n (j + 1) * p) := by
    intro j hj
    have h3p : ¬3 ∣ p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
      omega
    rw [succ_mul_of_not_dvd hF h3p hpS, gam, show H - j = H - (j + 1) + 1 by omega,
      succ_three_mul_Q_pow_mul hF (hs j hj)]
    rfl
  have hmarked : ∀ j ≤ H, Marked F (2 ^ z + 2 * dpow u) (gam F H n j * p) := fun j hj =>
    ⟨⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Q_pos F) _))
      (Nat.pos_of_ne_zero (hrun j hj).1)) hp.pos,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 3 _) _) p⟩,
      (hTt _).2 (dvd_mul_left p _), (hTf _).2 ⟨j, hj, hqd j hj⟩⟩
  -- the rules
  obtain ⟨⟨hm0, c, hc⟩, -⟩ := hmarked 0 (Nat.zero_le _)
  refine ⟨⟨z, u, h6, by omega, by omega, rfl⟩, fun t y ⟨hNt, hy, hTt', _⟩ => ?_⟩
  have htu : t ≤ u := le_of_dpow_le (z := z) (by omega) (by omega) (by omega)
  have hvle : (t - T F) / 10 ≤ gam F H n 0 * p := by omega
  constructor
  · intro hall
    rcases lt_or_eq_of_le htu with hlt | rfl
    · exfalso
      have hz' : 2 ^ t + 2 ≤ z := by
        have h1 : 2 ^ (t + 1) ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
        rw [pow_succ] at h1
        omega
      obtain ⟨r, hr, hrd, hr2, hr4⟩ := exists_prime_dvd_split hlt hz'
      have := hall r hr (by rwa [show y = 2 ^ z + 2 * dpow u - dpow t by omega]) hr2
      omega
    · rw [show (t - T F) / 10 = gam F H n 0 * p by omega]
      exact ⟨hclean 0 (Nat.zero_le _) e h0, hmarked 0 (Nat.zero_le _), _, hsucc 0 (by omega),
        hmarked 1 hH⟩
  · intro hmk hnc
    obtain ⟨w, hw⟩ := (hTt _).1 hmk.2.1
    obtain ⟨j, hj, hqj⟩ := (hTf _).1 hmk.2.2
    rw [hw, mul_comm p w] at hqj hvle hnc ⊢
    rw [eq_gam_of_le hp.pos (fun j hj => (hq j hj).1) hγq hqd hqp hvle hj hqj] at hnc ⊢
    obtain ⟨k, hk⟩ := hk
    have hjH : j < H := lt_of_le_of_ne hj fun h => hnc (h ▸ hclean H le_rfl k hk)
    exact ⟨_, hsucc j hjH, hmarked (j + 1) hjH⟩

/-! ### The realization lemma -/

/-- **Realization** ([Anonymous][Anonymous2026SetCircuits], Lemma 7.6). If `3` divides no
numerator or denominator of `F`, then every `e` in the first-return set of `F` and every `λ`
admit an accepting witness `2 ^ z + 2 * dpow u` with `2 ^ (e + 1) ∥ u - T` and
`z ≡ 2 ^ u + 1 + λ (mod 2 ^ 2 ^ (e + 1) + 1)`. -/
theorem exists_acceptingWitness {F : Fractran} (hF : ThreeFree F) {e : ℕ}
    (he : e ∈ F.firstReturnSet) (lam : ℕ) :
    ∃ z u, IsAcceptingWitness F (2 ^ z + 2 * dpow u) ∧
      (2 ^ (e + 1) ∣ u - T F ∧ ¬2 ^ (e + 2) ∣ u - T F) ∧
      z ≡ 2 ^ u + 1 + lam [MOD 2 ^ 2 ^ (e + 1) + 1] := by
  obtain ⟨H, hH, n, h0, hk, hs⟩ := exists_run he
  have hrun := run_spec h0 hs
  have hγpos : ∀ j ≤ H, 0 < gam F H n j := fun j hj =>
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Q_pos F) _)) (Nat.pos_of_ne_zero (hrun j hj).1)
  have hK30 := Nat.le_of_dvd (K_pos F) (thirty_dvd_K F)
  have hT200 : 200 ≤ T F := Nat.le_add_right _ _
  -- the primes `q_j` and the cofactor `g ℓ`
  obtain ⟨q, c, hqmono, hqspec, hc⟩ :=
    exists_primes_q (F := F) (γ := gam F H n) hγpos (L F + T F + 5)
  have hqT : ∀ j, T F + 5 < q j := fun j => by
    have := (hqspec j).2.1
    omega
  have hqodd : ∀ j, Odd (q j) := fun j => (hqspec j).1.odd_of_ne_two (by have := hqT j; omega)
  obtain ⟨Qs, hQsdef⟩ : ∃ Qs, Qs = (Finset.range (H + 1)).image q := ⟨_, rfl⟩
  have hQs : ∀ s, s ∈ Qs ↔ ∃ j ≤ H, s = q j := by
    intro s
    rw [hQsdef, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩
  have hPd : (∏ s ∈ Qs, (2 ^ s - 1)).Coprime (2 ^ 2 ^ (e + 1) + 1) :=
    Nat.Coprime.prod_left fun s hs => by
      obtain ⟨j, -, rfl⟩ := (hQs s).1 hs
      exact (coprime_fermat (hqodd j)).symm
  obtain ⟨g, l, hgd, hl, hl8, hgl6, hdX⟩ := exists_cofactor (lam := lam) hPd
  obtain ⟨X, hX⟩ : ∃ X, X = (∏ s ∈ Qs, (2 ^ s - 1)) * (g * l) := ⟨_, rfl⟩
  rw [← hX] at hdX
  -- the prime `p`
  obtain ⟨p, hpb, hp, hpK, hp2, hqp, hqd⟩ := exists_prime_p (F := F) (H := H) (γ := gam F H n) e
    hqmono
    (fun j => ⟨(hqspec j).1, (hqspec j).2.2.1⟩) hqodd hc (X + T F + 5)
  have hpS : ∀ s ∈ S F, ¬s ∣ p := fun s hs h => (prime_of_mem_S F hs).one_lt.ne'
    ((Nat.Coprime.coprime_dvd_left h (coprime_of_mod_eq (by omega) (Or.inl hpK))).eq_one_of_dvd
      (dvd_K_of_mem_S F hs))
  -- the exponent `A = R_p X`
  have hpQs : p ∉ Qs := fun h => by
    obtain ⟨j, -, rfl⟩ := (hQs p).1 h
    have := (hqspec j).2.2.1
    omega
  have hD : ∀ s ∈ insert p Qs, s.Prime ∧ 3 ≤ s := fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨hp, by omega⟩
    · obtain ⟨j, -, rfl⟩ := (hQs s).1 hs
      exact ⟨(hqspec j).1, by have := hqT j; omega⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = (∏ s ∈ insert p Qs, (2 ^ s - 1)) * (g * l) := ⟨_, rfl⟩
  have hAX : A = (2 ^ p - 1) * X := by
    rw [hAdef, Finset.prod_insert hpQs, hX]
    ring
  have hA6 : A % 6 = 5 := by
    rw [hAdef]
    exact prod_R_mul_mod_six
      (fun s hs => (hD s hs).1.odd_of_ne_two (ne_of_gt (hD s hs).2)) hgl6
  have hA : ∀ r, Odd r → 2 ≤ r → (2 ^ r - 1 ∣ A ↔ r = p ∨ ∃ j ≤ H, r = q j) := fun r hr hr2 => by
    rw [hAdef, R_dvd_prod_mul_iff hD hgd hl hl8 hr hr2, Finset.mem_insert, hQs]
  -- the numbers `u` and `z`
  obtain ⟨u, hu⟩ : ∃ u, u = T F + 10 * (gam F H n 0 * p) := ⟨_, rfl⟩
  have hpm : p ≤ gam F H n 0 * p := Nat.le_mul_of_pos_left _ (hγpos 0 (Nat.zero_le _))
  have hAlt : A < 2 ^ (u - 1) := by
    rw [hAX]
    calc (2 ^ p - 1) * X ≤ 2 ^ p * X := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ < 2 ^ p * 2 ^ p :=
        Nat.mul_lt_mul_of_pos_left (lt_trans (by omega) Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (p + p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2u : 2 ^ u = 2 * 2 ^ (u - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ u)]
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ u + 1 - A := ⟨_, rfl⟩
  have hzA : z + A = 2 ^ u + 1 := by omega
  have hu6 : 2 ^ u % 6 = 4 :=
    two_pow_mod_six (hu ▸ (T_even (F := F)).add ⟨5 * (gam F H n 0 * p), by ring⟩) (by omega)
  have hW := isAcceptingWitness_of_data hF hH h0 hk hs hp hpS hpK (by omega)
    (fun j _ => ⟨(hqspec j).1, (hqspec j).2.2.1, hqT j⟩)
    (fun i hi j _ => (hqspec j).2.2.2 i hi) hqd hqp (Nat.odd_iff.2 (by omega)) hA hu hzA
    (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
  -- the side conditions
  have hut : u - T F = 2 ^ (e + 1) * (15 * Q F ^ H * p) := by
    rw [show u - T F = 10 * (gam F H n 0 * p) by omega, gam, Nat.sub_zero, h0, pow_succ]
    ring
  refine ⟨z, u, hW, ⟨⟨_, hut⟩, ?_⟩, ?_⟩
  · rw [hut, pow_succ 2 (e + 1), Nat.mul_dvd_mul_iff_left (by positivity)]
    intro h2
    have : Odd (15 * Q F ^ H * p) := ((by decide : Odd 15).mul Q_odd.pow).mul
      (hp.odd_of_ne_two (by omega))
    exact (Nat.not_even_iff_odd.2 this) (even_iff_two_dvd.2 h2)
  · have hdA : 2 ^ 2 ^ (e + 1) + 1 ∣ A + lam := by
      rw [hAX]
      exact fermat_dvd_R_mul_add hp.one_lt.le hp2 hdX
    rw [← hzA]
    refine (Nat.modEq_iff_dvd' (by omega)).2 ?_
    rwa [show z + A + lam - z = A + lam by omega]

end Cslib.SetCircuit.Hardness.Addr
