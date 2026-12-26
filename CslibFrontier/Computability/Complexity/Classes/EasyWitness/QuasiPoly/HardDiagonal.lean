/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# A padded `PSPACE` language that is hard at every large length

A language in `PSPACE` that needs more than `s n` gates at every large length `n`, for the
quasi-polynomial `s = padLen r`, for the proof of [MurrayWilliams2018], Theorem 3.1.
Kannan's language ([Kannan1981]), padded with `true`s, plays the role of `L_diag` of their
Theorem 2.3 at `s = padLen r`; [MurrayWilliams2018] build `L_diag` by folklore diagonalization. A
word `y` is in the padded language when `y` followed by `padLen r |y|` letters `true` is in Kannan's
language. At the padded length `N = n + padLen r n`, Kannan's language reads only its first
`O(log N) = O((log n) ^ r + log n)` bits, which are among the first `n`, and its slice needs more
than `N + 1` gates. Fixing the other `n` inputs shows that the padded slice needs more than
`padLen r n` gates.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.padLen`: the padding length, `2 ^ (log₂ n + 1) ^ r`.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_padded_PSPACE_eventually_lt`: the padded
  language is in `PSPACE` and its slices need more than `padLen r n` gates at all large `n`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.3
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*, technical memo
  MIT/LCS/TM-205][Kannan1981]
-/

open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Filter

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- The padding length at input length `n` and exponent `r`: `2 ^ (⌊log₂ n⌋ + 1) ^ r`,
quasi-polynomial in `n`, and larger than every polynomial for `r ≥ 2`. -/
@[expose] def padLen (r n : ℕ) : ℕ := 2 ^ (Nat.log 2 n + 1) ^ r

/-- The padding is longer than the instance. -/
theorem lt_padLen {r : ℕ} (hr : r ≠ 0) (n : ℕ) : n < padLen r n := by
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le ?_
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow hr _)

/-- The padding length exceeds every polynomial: `C * (n + 1) ^ e ≤ padLen r n` for all large `n`,
when `r ≥ 2`. -/
theorem eventually_mul_pow_le_padLen {r : ℕ} (hr : 2 ≤ r) (C e : ℕ) :
    ∀ᶠ n in atTop, C * (n + 1) ^ e ≤ padLen r n := by
  filter_upwards [eventually_ge_atTop (2 ^ (e + C))] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := e + C); omega
  have hL : e + C ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hlt : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hexp : C + (Nat.log 2 n + 1) * e ≤ (Nat.log 2 n + 1) ^ r :=
    (show C + (Nat.log 2 n + 1) * e ≤ (Nat.log 2 n + 1) ^ 2 by nlinarith).trans
      (Nat.pow_le_pow_right (by omega) hr)
  calc C * (n + 1) ^ e ≤ 2 ^ C * (2 ^ (Nat.log 2 n + 1)) ^ e :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hlt e)
    _ = 2 ^ (C + (Nat.log 2 n + 1) * e) := by rw [← pow_mul, ← pow_add]
    _ ≤ padLen r n := Nat.pow_le_pow_right (by norm_num) hexp

/-- The padding length exceeds every quasi-polynomial of a smaller exponent:
`2 ^ (C * (log₂ n + 1) ^ e) ≤ padLen r n` for all large `n`, when `e < r`. -/
theorem eventually_two_pow_le_padLen {r e : ℕ} (he : e < r) (C : ℕ) :
    ∀ᶠ n in atTop, 2 ^ (C * (Nat.log 2 n + 1) ^ e) ≤ padLen r n := by
  filter_upwards [eventually_ge_atTop (2 ^ C)] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := C); omega
  have hL : C ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc C * (Nat.log 2 n + 1) ^ e ≤ (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ^ e :=
        Nat.mul_le_mul_right _ (by omega)
    _ = (Nat.log 2 n + 1) ^ (e + 1) := (pow_succ' _ _).symm
    _ ≤ (Nat.log 2 n + 1) ^ r := Nat.pow_le_pow_right (by omega) he

/-- Kannan's language reads only its first `n` bits at the padded length `n + padLen r n`, for all
large `n`. -/
private theorem eventually_arity_padLen_le {r : ℕ} :
    ∀ᶠ n in atTop, Kannan.arity 0 (n + padLen r n) ≤ n := by
  filter_upwards [eventually_ge_atTop (2 ^ (4 * (r + 1) ^ 2 + 24))] with n hn
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := 4 * (r + 1) ^ 2 + 24); omega
  have hL : 4 * (r + 1) ^ 2 + 24 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) hn0).2 hn
  have hr1 : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : (Nat.log 2 n + 1) ^ (r + 1) ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.pow_le_two_pow (by omega) (by omega)
  have h2 : (Nat.log 2 n + 1) ^ 2 ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.pow_le_two_pow (by omega) (by norm_num; omega)
  have h24 : 24 * (Nat.log 2 n + 1) ^ r ≤ (Nat.log 2 n + 1) ^ (r + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have h2L : 2 ^ (Nat.log 2 n + 1) = 2 * 2 ^ Nat.log 2 n := pow_succ' 2 _
  have hsq : 29 * (Nat.log 2 n + 1) ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  have hlog : Nat.log 2 (n + padLen r n + 1) <
      (Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1) + 2 := by
    refine Nat.log_lt_of_lt_pow (by omega) ?_
    have ha : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ ((Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
    have hb : padLen r n ≤ 2 ^ ((Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
    calc n + padLen r n + 1
        ≤ 2 ^ ((Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1)) * 2 := by omega
      _ = 2 ^ ((Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1) + 1) := (pow_succ 2 _).symm
      _ < 2 ^ ((Nat.log 2 n + 1) ^ r + (Nat.log 2 n + 1) + 2) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold Kannan.arity
  omega

/-- Membership of a padded word in Kannan's language, through its first hard table. -/
private theorem padded_mem_iff {r n : ℕ} {T : List Bool}
    (hT : BitString.IsLeastBinary (Kannan.IsHard 0 (n + padLen r n)) T) (u : List Bool)
    (hu : u.length = n) :
    u ++ List.replicate (padLen r u.length) true ∈ Kannan.language 0 ↔
      MCSP.tableValue T ((u ++ List.replicate (padLen r n) true).take
        (Kannan.arity 0 (n + padLen r n))) = true := by
  subst hu
  change (∃ T', BitString.IsLeastBinary
      (Kannan.IsHard 0 (u ++ List.replicate (padLen r u.length) true).length) T' ∧ _) ↔ _
  simp only [List.length_append, List.length_replicate]
  exact ⟨fun ⟨T', hT', h⟩ => hT.unique (fun _ h => h.1) hT' ▸ h, fun h => ⟨T, hT, h⟩⟩

/-- **A padded `PSPACE` language that is hard at every large length**: some language
`A` in `PSPACE` pads to a language, whose word `y` is in it when `y` followed by `padLen r |y|`
letters `true` is in `A`, whose slices need more than `padLen r n` gates at all large `n`. Kannan's
language, padded, plays the role of `L_diag` of [MurrayWilliams2018], Theorem 2.3, at
`s = padLen r`; [MurrayWilliams2018] build `L_diag` by folklore diagonalization. -/
theorem exists_padded_PSPACE_eventually_lt {r : ℕ} :
    ∃ A : Language Bool, (A : Set (List Bool)) ∈ PSPACE encBits ∧
      ∀ᶠ n in atTop, padLen r n < complexity interpretation
        (single (Language.slice ({y | y ++ List.replicate (padLen r y.length) true ∈ A} :
          Language Bool) n)) := by
  refine ⟨Kannan.language 0, Kannan.language_mem_PSPACE 0, ?_⟩
  have hhard : ∀ᶠ n in atTop, ∃ T, Kannan.IsHard 0 (n + padLen r n) T :=
    (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n (padLen r n)) tendsto_id).eventually
      (Kannan.eventually_exists_isHard 0)
  filter_upwards [eventually_arity_padLen_le, hhard, eventually_ge_atTop 1] with n hm hT hn1
  obtain ⟨T, hT⟩ := BitString.exists_isLeastBinary hT
  set P : Language Bool := {y | y ++ List.replicate (padLen r y.length) true ∈ Kannan.language 0}
  have hfun : MCSP.tableFunction (Kannan.arity 0 (n + padLen r n)) T =
      fun y => P.slice n (substitute (padInputs (Kannan.arity 0 (n + padLen r n)) n) y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    have hu : (List.ofFn (substitute (padInputs (Kannan.arity 0 (n + padLen r n)) n)
        y)).length = n := List.length_ofFn
    change _ ↔ (List.ofFn _) ++ _ ∈ Kannan.language 0
    rw [padded_mem_iff hT _ hu, List.take_append_of_le_length (by rw [hu]; exact hm),
      take_ofFn_substitute_padInputs hm]
    exact Iff.rfl
  have hc := hT.1.2
  rw [hfun] at hc
  have hsub := complexity_substitute_le (padInputs (Kannan.arity 0 (n + padLen r n)) n)
    (P.slice n)
  have hth : Kannan.threshold 0 (n + padLen r n) = n + padLen r n + 1 := by
    simp [Kannan.threshold]
  omega

end Cslib.Complexity.EasyWitness.QuasiPoly
