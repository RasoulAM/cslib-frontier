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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Addresses of a Fractran program

For a Fractran program `F`, this file proves the basic properties of the addresses of
[Anonymous][Anonymous2026SetCircuits], Section 6, and the shift lemma of Section 7. Under
`ThreeFree F` (the prime `3` divides no numerator or denominator), the configuration of the
successor of an address is the Fractran step from the configuration of the address, and the
successor is a smaller address. Following successors from a clean address until the next clean one
therefore traces a run of `F` from a power of two to a power of two.

## Main results

* `Cslib.SetCircuit.Hardness.Addr.dvd_iff_dvd_config`: divisibility by numbers made of primes in
  `S` only depends on the configuration.
* `Cslib.SetCircuit.Hardness.Addr.succ_spec`: the successor is a smaller address whose
  configuration is the step from the configuration (Definition 6.3).
* `Cslib.SetCircuit.Hardness.Addr.config_mul_of_not_dvd`,
  `Cslib.SetCircuit.Hardness.Addr.succ_mul_of_not_dvd`: multiplying by a number with no prime
  factor in `S ∪ {3}` changes neither the configuration nor the successor structure.
* `Cslib.SetCircuit.Hardness.Addr.reaches₁_of_marks`: Lemma 6.4 (following marks).
* `Cslib.SetCircuit.Hardness.Addr.clean_iff_of_modEq`,
  `Cslib.SetCircuit.Hardness.Addr.succIdx_eq_of_modEq`: Lemma 7.2(a).
* `Cslib.SetCircuit.Hardness.Addr.marked_succ_iff`: Lemma 7.2(b).

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness.Addr

open Cslib.Machines

variable (F : Fractran)

/-! ### Numerators, denominators and the modulus -/

theorem fr_of_lt {i : ℕ} (hi : i < F.fractions.length) : fr F i = F.fractions[i] := by
  simp [fr, List.getD_eq_getElem?_getD, hi]

theorem fr_of_le {i : ℕ} (hi : F.fractions.length ≤ i) : fr F i = 1 := by
  simp [fr, List.getD_eq_getElem?_getD, hi]

theorem f_of_le {i : ℕ} (hi : F.fractions.length ≤ i) : f F i = 1 := by
  simp [f, fr_of_le F hi]

theorem g_of_le {i : ℕ} (hi : F.fractions.length ≤ i) : g F i = 1 := by
  simp [g, fr_of_le F hi]

theorem fr_pos (i : ℕ) : 0 < fr F i := by
  rcases lt_or_ge i F.fractions.length with hi | hi
  · rw [fr_of_lt F hi]; exact F.pos _ (List.getElem_mem hi)
  · rw [fr_of_le F hi]; exact one_pos

theorem f_pos (i : ℕ) : 0 < f F i :=
  Int.natAbs_pos.2 (Rat.num_pos.2 (fr_pos F i)).ne'

theorem g_pos (i : ℕ) : 0 < g F i := (fr F i).den_pos

/-- The denominator of a fraction of `F` is the corresponding `g`. -/
theorem exists_g_eq_den {q : ℚ} (hq : q ∈ F.fractions) : ∃ i, q.den = g F i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  exact ⟨i, by rw [g, fr_of_lt F hi]⟩

theorem f_dvd_L (i : ℕ) : f F i ∣ L F := by
  rcases lt_or_ge i F.fractions.length with hi | hi
  · exact List.dvd_prod (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · rw [f_of_le F hi]; exact one_dvd _

theorem L_pos : 0 < L F := by
  unfold L
  refine List.prod_pos fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact f_pos F i

theorem Q_pos : 0 < Q F := by unfold Q; positivity

theorem f_lt_Q (i : ℕ) : f F i < Q F :=
  (Nat.le_of_dvd (L_pos F) (f_dvd_L F i)).trans_lt (Nat.lt_pow_self (by norm_num))

/-- `b i` is an exact quotient. -/
theorem f_mul_b (i : ℕ) : f F i * b F i = L F * Q F * g F i :=
  Nat.mul_div_cancel' (((f_dvd_L F i).mul_right _).mul_right _)

private theorem fg_dvd_prod (i : ℕ) :
    f F i * g F i ∣ ((List.range F.fractions.length).map fun i => f F i * g F i).prod := by
  rcases lt_or_ge i F.fractions.length with hi | hi
  · exact List.dvd_prod (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · rw [f_of_le F hi, g_of_le F hi]; exact one_dvd _

private theorem prod_fg_pos :
    0 < ((List.range F.fractions.length).map fun i => f F i * g F i).prod := by
  refine List.prod_pos fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mul_pos (f_pos F i) (g_pos F i)

theorem K_pos : 0 < K F := by
  have := Q_pos F
  have := prod_fg_pos F
  unfold K
  positivity

theorem three_mul_Q_dvd_K : 3 * Q F ∣ K F :=
  (mul_dvd_mul_right (by norm_num : (3 : ℕ) ∣ 30) _).mul_right _

theorem thirty_dvd_K : 30 ∣ K F := by
  unfold K
  rw [mul_assoc]
  exact dvd_mul_right _ _

theorem f_dvd_K (i : ℕ) : f F i ∣ K F :=
  (dvd_mul_right _ _).trans ((fg_dvd_prod F i).trans (dvd_mul_left _ _))

theorem g_dvd_K (i : ℕ) : g F i ∣ K F :=
  (dvd_mul_left _ _).trans ((fg_dvd_prod F i).trans (dvd_mul_left _ _))

theorem two_mem_S : 2 ∈ S F := Finset.mem_insert_self _ _

private theorem mem_S_iff {q : ℕ} : q ∈ S F ↔ q = 2 ∨ ∃ i < F.fractions.length,
    q ∈ (f F i).primeFactors ∨ q ∈ (g F i).primeFactors := by
  simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]

theorem prime_of_mem_S {q : ℕ} (hq : q ∈ S F) : q.Prime := by
  rcases (mem_S_iff F).1 hq with rfl | ⟨i, -, hi | hi⟩
  · exact Nat.prime_two
  · exact Nat.prime_of_mem_primeFactors hi
  · exact Nat.prime_of_mem_primeFactors hi

/-- Every prime of `S` divides `K`. -/
theorem dvd_K_of_mem_S {q : ℕ} (hq : q ∈ S F) : q ∣ K F := by
  rcases (mem_S_iff F).1 hq with rfl | ⟨i, -, hi | hi⟩
  · exact (by norm_num : 2 ∣ 30).trans (thirty_dvd_K F)
  · exact (Nat.dvd_of_mem_primeFactors hi).trans (f_dvd_K F i)
  · exact (Nat.dvd_of_mem_primeFactors hi).trans (g_dvd_K F i)

theorem primeFactors_f_subset (i : ℕ) : (f F i).primeFactors ⊆ S F := by
  intro q hq
  rcases lt_or_ge i F.fractions.length with hi | hi
  · exact (mem_S_iff F).2 (Or.inr ⟨i, hi, Or.inl hq⟩)
  · simp [f_of_le F hi] at hq

theorem primeFactors_g_subset (i : ℕ) : (g F i).primeFactors ⊆ S F := by
  intro q hq
  rcases lt_or_ge i F.fractions.length with hi | hi
  · exact (mem_S_iff F).2 (Or.inr ⟨i, hi, Or.inr hq⟩)
  · simp [g_of_le F hi] at hq

section ThreeFree

variable {F}

theorem ThreeFree.not_dvd_f (h3 : ThreeFree F) (i : ℕ) : ¬3 ∣ f F i := by
  rcases lt_or_ge i F.fractions.length with hi | hi
  · rw [f, fr_of_lt F hi]; exact (h3 _ (List.getElem_mem hi)).1
  · rw [f_of_le F hi]; norm_num

theorem ThreeFree.not_dvd_g (h3 : ThreeFree F) (i : ℕ) : ¬3 ∣ g F i := by
  rcases lt_or_ge i F.fractions.length with hi | hi
  · rw [g, fr_of_lt F hi]; exact (h3 _ (List.getElem_mem hi)).2
  · rw [g_of_le F hi]; norm_num

theorem ThreeFree.three_notMem_S (h3 : ThreeFree F) : 3 ∉ S F := by
  intro h
  rcases (mem_S_iff F).1 h with h | ⟨i, -, hi | hi⟩
  · norm_num at h
  · exact h3.not_dvd_f i (Nat.dvd_of_mem_primeFactors hi)
  · exact h3.not_dvd_g i (Nat.dvd_of_mem_primeFactors hi)

theorem ThreeFree.coprime_Q_g (h3 : ThreeFree F) (i : ℕ) : (Q F).Coprime (g F i) :=
  Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (h3.not_dvd_g i))

/-- No prime of `S` divides `3 Q ^ k`. -/
theorem ThreeFree.not_dvd_three_mul_Q_pow (h3 : ThreeFree F) (k : ℕ) {q : ℕ} (hq : q ∈ S F) :
    ¬q ∣ 3 * Q F ^ k := by
  intro h
  have hq' := prime_of_mem_S F hq
  rw [Q, ← pow_mul, ← pow_succ'] at h
  have := (Nat.prime_dvd_prime_iff_eq hq' Nat.prime_three).1 (hq'.dvd_of_dvd_pow h)
  exact h3.three_notMem_S (this ▸ hq)

end ThreeFree

/-! ### Configurations -/

theorem config_pos (v : ℕ) : 0 < config F v :=
  Finset.prod_pos fun _ hq => pow_pos (prime_of_mem_S F hq).pos _

/-- The configuration keeps the exponents of the primes in `S` and drops the others. -/
theorem factorization_config (v r : ℕ) :
    (config F v).factorization r = if r ∈ S F then v.factorization r else 0 := by
  unfold config
  rw [Nat.factorization_prod fun q hq => (pow_pos (prime_of_mem_S F hq).pos _).ne',
    Finset.sum_congr rfl fun q hq => (prime_of_mem_S F hq).factorization_pow]
  simp only [sum_apply, Finsupp.single_apply, Finset.sum_ite_eq]

theorem config_mul {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    config F (a * c) = config F a * config F c := by
  simp only [config, Nat.factorization_mul ha hc, add_apply, pow_add,
    Finset.prod_mul_distrib]

/-- A number made of primes in `S` is its own configuration. -/
theorem config_eq_self {d : ℕ} (hd : d ≠ 0) (hS : d.primeFactors ⊆ S F) : config F d = d := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  unfold config
  rw [Finsupp.prod, Nat.support_factorization]
  refine (Finset.prod_subset hS fun _ _ hq => ?_).symm
  rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]), pow_zero]

/-- A number with no prime factor in `S` has trivial configuration. -/
theorem config_eq_one {p : ℕ} (hp : ∀ q ∈ S F, ¬q ∣ p) : config F p = 1 :=
  Finset.prod_eq_one fun q hq => by
    rw [Nat.factorization_eq_zero_of_not_dvd (hp q hq), pow_zero]

/-- Multiplying by a number with no prime factor in `S` keeps the configuration. -/
theorem config_mul_of_not_dvd {p : ℕ} (hp : ∀ q ∈ S F, ¬q ∣ p) (v : ℕ) :
    config F (v * p) = config F v := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp 2 (two_mem_S F) (dvd_zero 2)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [config_mul F hv hp0, config_eq_one F hp, mul_one]

/-- A number `d` made of primes in `S` divides `v` exactly when it divides its configuration. -/
theorem dvd_iff_dvd_config {d v : ℕ} (hd : d ≠ 0) (hv : v ≠ 0) (hS : d.primeFactors ⊆ S F) :
    d ∣ v ↔ d ∣ config F v := by
  rw [← Nat.factorization_le_iff_dvd hd hv,
    ← Nat.factorization_le_iff_dvd hd (config_pos F v).ne', Finsupp.le_def, Finsupp.le_def]
  refine forall_congr' fun r => ?_
  rw [factorization_config]
  split_ifs with hr
  · rfl
  · have : d.factorization r = 0 :=
      Finsupp.notMem_support_iff.1 fun h => hr (hS (by rwa [Nat.support_factorization] at h))
    simp [this]

theorem g_dvd_iff_dvd_config {v : ℕ} (hv : v ≠ 0) (i : ℕ) : g F i ∣ v ↔ g F i ∣ config F v :=
  dvd_iff_dvd_config F (g_pos F i).ne' hv (primeFactors_g_subset F i)

/-- `v` is clean exactly when its configuration is the power of two it contains. -/
theorem clean_iff (v : ℕ) : Clean F v ↔ config F v = 2 ^ v.factorization 2 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨_, h⟩⟩
  have h2 := factorization_config F v 2
  rw [ite_eq_left (two_mem_S F), hk, Nat.Prime.factorization_pow Nat.prime_two,
    Finsupp.single_eq_same] at h2
  rw [hk, h2]

/-- For `v ≠ 0`, `v` is clean when no odd prime of `S` divides it. -/
theorem clean_iff_forall {v : ℕ} (hv : v ≠ 0) : Clean F v ↔ ∀ q ∈ S F, q ≠ 2 → ¬q ∣ v := by
  rw [clean_iff]
  constructor
  · intro h q hq h2 hqv
    have := factorization_config F v q
    rw [h, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply,
      ite_eq_right h2, ite_eq_left hq] at this
    exact (Nat.Prime.factorization_pos_of_dvd (prime_of_mem_S F hq) hv hqv).ne' this.symm
  · intro h
    refine Nat.eq_of_factorization_eq (config_pos F v).ne' (by positivity) fun r => ?_
    rw [factorization_config, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply]
    by_cases hr2 : r = 2
    · subst hr2; simp [two_mem_S]
    · rw [ite_eq_right hr2]
      split_ifs with hr
      · exact Nat.factorization_eq_zero_of_not_dvd (h r hr hr2)
      · rfl

/-! ### Successors -/

private theorem findIdx?_congr {l : List ℚ} {p p' : ℚ → Bool} (h : ∀ q ∈ l, p q = p' q) :
    l.findIdx? p = l.findIdx? p' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findIdx?_cons, h a List.mem_cons_self,
      ih fun q hq => h q (List.mem_cons_of_mem a hq)]

/-- The search for a denominator only depends on which denominators divide. -/
theorem findIdx?_den_congr {v v' : ℕ} (h : ∀ i, g F i ∣ v ↔ g F i ∣ v') :
    F.fractions.findIdx? (fun q => decide (q.den ∣ v)) =
      F.fractions.findIdx? (fun q => decide (q.den ∣ v')) :=
  findIdx?_congr fun q hq => by
    obtain ⟨i, hi⟩ := exists_g_eq_den F hq
    simp only [hi, h i]

theorem succIdx_spec {v i : ℕ} (h : succIdx F v = some i) :
    3 * Q F ∣ v ∧ i < F.fractions.length ∧ g F i ∣ v := by
  unfold succIdx at h
  split_ifs at h with hQ
  obtain ⟨hi, hd, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨hQ, hi, by rw [g, fr_of_lt F hi]; simpa using hd⟩

variable {F}

/-- The successor given by `i` is `f i * k` where `v = Q g_i k`. -/
theorem succ_of_succIdx (h3 : ThreeFree F) {v i : ℕ} (h : succIdx F v = some i) :
    Q F * g F i ∣ v ∧ succ F v = some (f F i * (v / (Q F * g F i))) := by
  obtain ⟨hQ, -, hg⟩ := succIdx_spec F h
  have hdvd : Q F * g F i ∣ v :=
    (h3.coprime_Q_g i).mul_dvd_of_dvd_of_dvd ((dvd_mul_left _ _).trans hQ) hg
  exact ⟨hdvd, by rw [succ, h, Option.map_some, Nat.mul_div_assoc _ hdvd]⟩

/-- The successor of an address is a smaller address, and its configuration is the Fractran step
from the configuration of the address. -/
theorem succ_spec (h3 : ThreeFree F) {v w : ℕ} (hv : IsAddress v) (h : succ F v = some w) :
    IsAddress w ∧ w < v ∧ F.step (config F v) = some (config F w) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hdvd, -⟩ := succ_of_succIdx h3 hi
  obtain ⟨hQ, hlt, hg⟩ := succIdx_spec F hi
  rw [Nat.mul_div_assoc _ hdvd]
  obtain ⟨k, hk⟩ := hdvd
  have hQ0 := Q_pos F
  have hg0 := g_pos F i
  have hf0 := f_pos F i
  have hk0 : k ≠ 0 := by rintro rfl; exact hv.1.ne' (by simpa using hk)
  have hvk : v / (Q F * g F i) = k := by rw [hk, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hvk]
  refine ⟨⟨by positivity, ?_⟩, ?_, ?_⟩
  · rw [hk, mul_assoc] at hQ
    have h3k : 3 ∣ g F i * k := (Nat.mul_dvd_mul_iff_right hQ0).1 (by simpa [mul_comm] using hQ)
    exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2
      (h3.not_dvd_g i)).dvd_of_dvd_mul_left h3k).mul_left _
  · have := f_lt_Q F i
    have : Q F ≤ Q F * g F i := Nat.le_mul_of_pos_right _ hg0
    rw [hk]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hk0)
  · have hQc : config F (Q F) = 1 := config_eq_one F fun q hq hqQ => h3.three_notMem_S <| by
      rwa [← (Nat.prime_dvd_prime_iff_eq (prime_of_mem_S F hq) Nat.prime_three).1
        ((prime_of_mem_S F hq).dvd_of_dvd_pow hqQ)]
    have hcv : config F v = g F i * config F k := by
      rw [hk, config_mul F (by positivity) hk0, config_mul F hQ0.ne' hg0.ne', hQc, one_mul,
        config_eq_self F hg0.ne' (primeFactors_g_subset F i)]
    have hfind : F.fractions.find? (fun q => decide (q.den ∣ config F v)) =
        some F.fractions[i] := by
      unfold succIdx at hi
      rw [ite_eq_left hQ, findIdx?_den_congr F fun j =>
        g_dvd_iff_dvd_config F hv.1.ne' j] at hi
      rw [List.find?_eq_bind_findIdx?_getElem?, hi, Option.bind_some, List.getElem?_eq_getElem]
    have hden : F.fractions[i].den = g F i := by rw [g, fr_of_lt F hlt]
    have hnum : F.fractions[i].num.natAbs = f F i := by rw [f, fr_of_lt F hlt]
    rw [Fractran.step, hfind, Option.map_some, hden, hnum, hcv,
      Nat.mul_div_cancel_left _ hg0, config_mul F hf0.ne' hk0,
      config_eq_self F hf0.ne' (primeFactors_f_subset F i), mul_comm]

/-- Multiplying by `p` with no prime factor in `S ∪ {3}` keeps the successor structure: `v` and
`v * p` have the same successor index. -/
theorem succIdx_mul_of_not_dvd {p : ℕ} (hp3 : ¬3 ∣ p) (hpS : ∀ q ∈ S F, ¬q ∣ p) (v : ℕ) :
    succIdx F (v * p) = succIdx F v := by
  have h3p : Nat.Coprime 3 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hp3
  have hQp : Nat.Coprime (3 * Q F) p := Nat.coprime_mul_iff_left.2 ⟨h3p, h3p.pow_left _⟩
  have hgp (i : ℕ) : Nat.Coprime (g F i) p := Nat.coprime_of_dvd fun k hk hkg hkp =>
    hpS k (primeFactors_g_subset F i (Nat.mem_primeFactors.2 ⟨hk, hkg, (g_pos F i).ne'⟩)) hkp
  unfold succIdx
  rw [findIdx?_den_congr F fun i => (hgp i).dvd_mul_right]
  simp only [hQp.dvd_mul_right]

/-- Multiplying by `p` with no prime factor in `S ∪ {3}` commutes with taking successors. -/
theorem succ_mul_of_not_dvd (h3 : ThreeFree F) {p : ℕ} (hp3 : ¬3 ∣ p)
    (hpS : ∀ q ∈ S F, ¬q ∣ p) (v : ℕ) : succ F (v * p) = (succ F v).map (· * p) := by
  have hs := succIdx_mul_of_not_dvd hp3 hpS v
  cases hi : succIdx F v with
  | none => simp [succ, hs, hi]
  | some i =>
    obtain ⟨hdvd, hsv⟩ := succ_of_succIdx h3 hi
    obtain ⟨-, hsvp⟩ := succ_of_succIdx h3 (hs.trans hi)
    rw [hsv, hsvp, Option.map_some, Nat.mul_div_right_comm hdvd, mul_assoc]

/-! ### Following marks -/

/-- **Lemma 6.4 (following marks).** Let `M` be a set of addresses and `m ∈ M` a clean address
whose successor lies in `M`. If every non-clean `v ∈ M` with `v ≤ m` has a successor in `M`, then
the run of `F` from `2 ^ ν₂(m)` returns to a power of two after at least one step. -/
theorem reaches₁_of_marks (h3 : ThreeFree F) {M : Set ℕ} (hM : ∀ v ∈ M, IsAddress v) {m : ℕ}
    (hmM : m ∈ M) (hm : Clean F m) (hsm : ∃ w, succ F m = some w ∧ w ∈ M)
    (hstep : ∀ v ∈ M, v ≤ m → ¬Clean F v → ∃ w, succ F v = some w ∧ w ∈ M) :
    ∃ e, StateTransition.Reaches₁ F.step (2 ^ m.factorization 2) (2 ^ e) := by
  have key (v : ℕ) :
      v ∈ M → v ≤ m → ∃ e, StateTransition.Reaches F.step (config F v) (2 ^ e) := by
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv hvm
      by_cases hc : Clean F v
      · obtain ⟨e, he⟩ := hc
        exact ⟨e, he ▸ Relation.ReflTransGen.refl⟩
      · obtain ⟨w, hw, hwM⟩ := hstep v hv hvm hc
        obtain ⟨-, hwv, hst⟩ := succ_spec h3 (hM v hv) hw
        obtain ⟨e, he⟩ := ih w hwv hwM (hwv.le.trans hvm)
        exact ⟨e, Relation.ReflTransGen.head (Option.mem_def.2 hst) he⟩
  obtain ⟨w, hw, hwM⟩ := hsm
  obtain ⟨-, hwm, hst⟩ := succ_spec h3 (hM m hmM) hw
  obtain ⟨e, he⟩ := key w hwM hwm.le
  refine ⟨e, ?_⟩
  rw [← (clean_iff F m).1 hm]
  exact Relation.TransGen.head' (Option.mem_def.2 hst) he

/-! ### Shifts -/

/-- **Lemma 7.2(a), cleanness.** Cleanness of an address only depends on its residue modulo
`K`. -/
theorem clean_iff_of_modEq {v v' : ℕ} (hv : IsAddress v) (hv' : IsAddress v')
    (h : Nat.ModEq (K F) v v') : Clean F v ↔ Clean F v' := by
  rw [clean_iff_forall F hv.1.ne', clean_iff_forall F hv'.1.ne']
  exact forall₂_congr fun q hq => imp_congr_right fun _ =>
    not_congr (h.dvd_iff (dvd_K_of_mem_S F hq))

/-- **Lemma 7.2(a), successors.** Whether `v` has a successor and which fraction gives it only
depend on the residue of `v` modulo `K`. -/
theorem succIdx_eq_of_modEq {v v' : ℕ} (h : Nat.ModEq (K F) v v') : succIdx F v = succIdx F v' := by
  unfold succIdx
  rw [findIdx?_den_congr F fun i => h.dvd_iff (g_dvd_K F i)]
  simp only [h.dvd_iff (three_mul_Q_dvd_K F)]

/-- Every element of `R_σ` is coprime to `K`. -/
theorem coprime_K_of_mem_Rset {pos : Bool} {r : ℕ} (hr : r ∈ Rset F pos) : r.Coprime (K F) := by
  have hK := K_pos F
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hr.2]
  cases pos
  · exact (Nat.coprime_self_sub_left hK).2 (Nat.coprime_one_left _)
  · exact Nat.gcd_one_left _

private theorem test_congr {pos : Bool} {N n n' : ℕ}
    (h : ∀ r, r.Coprime (K F) → (r ∣ n ↔ r ∣ n')) : Test F pos N n ↔ Test F pos N n' :=
  exists_congr fun _ => and_congr_right fun hr =>
    and_congr_left' (h _ (coprime_K_of_mem_Rset hr))

/-- **Lemma 7.2(b) (shifts).** If the successor `w` of an address `v` is given by `i`, then `w` is
`N`-marked exactly when `C_1^N(v)` and `C_{-1}^N(v + b i)` hold. -/
theorem marked_succ_iff (h3 : ThreeFree F) {N v i w : ℕ} (hv : IsAddress v)
    (hi : succIdx F v = some i) (hw : succ F v = some w) :
    Marked F N w ↔ Test F true N v ∧ Test F false N (v + b F i) := by
  obtain ⟨hdvd, hsv⟩ := succ_of_succIdx h3 hi
  obtain ⟨k, hk⟩ := hdvd
  have hQg0 : 0 < Q F * g F i := Nat.mul_pos (Q_pos F) (g_pos F i)
  have hwk : w = f F i * k := by
    rw [hw, hk, Nat.mul_div_cancel_left _ hQg0, Option.some_inj] at hsv
    exact hsv
  have hcop (r : ℕ) (hr : r.Coprime (K F)) :
      r.Coprime (f F i) ∧ r.Coprime (Q F * g F i) :=
    ⟨hr.coprime_dvd_right (f_dvd_K F i), Nat.Coprime.mul_right
      (hr.coprime_dvd_right ((dvd_mul_left _ 3).trans (three_mul_Q_dvd_K F)))
      (hr.coprime_dvd_right (g_dvd_K F i))⟩
  have hshift : Q F * g F i * (w + L F) = f F i * (v + b F i) := by
    rw [hwk, mul_add, mul_add, hk, f_mul_b]; ring
  unfold Marked
  rw [and_iff_right (succ_spec h3 hv hw).1]
  refine and_congr (test_congr fun r hr => ?_) (test_congr fun r hr => ?_)
  · rw [hwk, hk, (hcop r hr).1.dvd_mul_left, (hcop r hr).2.dvd_mul_left]
  · rw [← (hcop r hr).2.dvd_mul_left, hshift, (hcop r hr).1.dvd_mul_left]

end Cslib.SetCircuit.Hardness.Addr
