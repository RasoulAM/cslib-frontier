/-
Copyright (c) 2027 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive
public import CslibFrontier.Foundations.Data.OmegaSequence.Cycle

import CslibFrontier.Foundations.Data.List.Period

/-!
# The Periodicity Theorem for two words

The Periodicity Theorem of Fine and Wilf in its two-word form
[Choffrut–Karhumäki, §6.2][ChoffrutKarhumaki1997]: two words `u` and `v` are powers of one word
iff `u^ω` and `v^ω` have a common prefix of length `|u| + |v| - gcd(|u|, |v|)`; then they have the
same primitive root. We also prove the cube lemma used for Theorem 6.3 of that chapter: a square
`v²` with a period `q` close to `|v|` ends with a cube `x³`, `|x| = |v| - q`.

The proofs reduce to Mathlib's periodicity lemma `List.HasPeriod.gcd`.

The infinite word `u^ω` is `Cslib.ωSequence.cycle u hu` for `u ≠ []`, and its prefix of length
`L` is `Cslib.ωSequence.take L`. The proof compares these prefixes with prefixes of the finite
powers `u^{|v|}` and `v^{|u|}`, which have length `|u| |v| ≥ |u| + |v| - gcd(|u|, |v|)`.

## Main results

* `Cslib.Combinatorics.Words.exists_common_root_iff_take_cycle_eq`: the Periodicity Theorem
  (Theorem 6.1).
* `Cslib.Combinatorics.Words.primitiveRoot_eq_of_take_cycle_eq`: Corollary 6.2, corrected to a
  common prefix (the source's hypothesis is a common factor, under which it fails).
* `Cslib.Combinatorics.Words.exists_eq_append_cube_of_hasPeriod`: Lemma 6.1, under the weaker
  hypothesis `|v| ≤ 3q`.

## References

* [C. Choffrut and J. Karhumäki, *Combinatorics of Words*, Handbook of Formal Languages, Vol. 1,
  Ch. 6][ChoffrutKarhumaki1997]
-/

public section

namespace Cslib.Combinatorics.Words

variable {α : Type*}

/-- A prefix `u` of a word `w` with period `g` is the power of the prefix of `w` of length `g`,
when `g ∣ |u|`. -/
private theorem eq_wordPow_take_of_prefix {u w : List α} {g : ℕ} (hg : w.HasPeriod g)
    (huw : u <+: w) (hdvd : g ∣ u.length) : u = wordPow (w.take g) (u.length / g) := by
  rcases eq_or_ne u [] with rfl | hu
  · simp [wordPow_zero]
  have hgle : g ≤ u.length := Nat.le_of_dvd (List.length_pos_iff.mpr hu) hdvd
  have htake : u.take g = w.take g := by
    rw [List.prefix_iff_eq_take.mp huw, List.take_take, Nat.min_eq_left hgle]
  rw [← htake]
  exact eq_wordPow_take_of_hasPeriod (List.HasPeriod.infix hg huw.isInfix) hdvd

/-- `|u| + |v| - gcd(|u|, |v|) ≤ |u| |v|` for positive lengths. -/
private theorem add_sub_gcd_le_mul {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    p + q - p.gcd q ≤ p * q := by
  have := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_one.mpr hp
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_one.mpr hq
  have : (a + 1) * (b + 1) = a * b + a + b + 1 := Nat.succ_mul_succ a b
  rw [← ha, ← hb] at this
  omega

/-- The prefix of length `N ≤ k |u|` of `u^ω` is the prefix of length `N` of `uᵏ`. -/
private theorem take_cycle_eq_take_wordPow {u : List α} (hu : u ≠ []) {N k : ℕ}
    (hN : N ≤ k * u.length) : (ωSequence.cycle u hu).take N = (wordPow u k).take N := by
  apply List.ext_getElem
  · rw [ωSequence.length_take, List.length_take, wordPow_length]
    omega
  · intro i h1 h2
    rw [List.getElem_take, wordPow_getElem (List.length_pos_iff.mpr hu)]
    simp

/-- Two words are powers of a common word iff the prefixes of length
`|u| + |v| - gcd(|u|, |v|)` of `u^{|v|}` and `v^{|u|}` agree. -/
private theorem exists_common_root_iff_take_wordPow_eq (u v : List α) :
    (∃ (t : List α) (m n : ℕ), u = wordPow t m ∧ v = wordPow t n) ↔
      (wordPow u v.length).take (u.length + v.length - u.length.gcd v.length) =
        (wordPow v u.length).take (u.length + v.length - u.length.gcd v.length) := by
  constructor
  · rintro ⟨t, m, n, rfl, rfl⟩
    simp only [wordPow_length, ← wordPow_mul]
    rw [Nat.mul_left_comm]
  intro h
  rcases eq_or_ne u [] with rfl | hu
  · exact ⟨v, 0, 1, rfl, (wordPow_one v).symm⟩
  rcases eq_or_ne v [] with rfl | hv
  · exact ⟨u, 1, 0, (wordPow_one u).symm, rfl⟩
  set p := u.length
  set q := v.length
  set L := p + q - p.gcd q with hL
  have hp : 0 < p := List.length_pos_iff.mpr hu
  have hq : 0 < q := List.length_pos_iff.mpr hv
  have hgp : p.gcd q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq : p.gcd q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hLpq : L ≤ p * q := add_sub_gcd_le_mul hp hq
  set w := (wordPow u q).take L with hw
  have hwl : w.length = L := by
    rw [hw, List.length_take, wordPow_length]
    exact Nat.min_eq_left (Nat.mul_comm p q ▸ hLpq)
  have hwp : w.HasPeriod p :=
    List.HasPeriod.infix (hasPeriod_wordPow q u) (List.take_prefix _ _).isInfix
  have hwq : w.HasPeriod q := by
    rw [h]
    exact List.HasPeriod.infix (hasPeriod_wordPow p v) (List.take_prefix _ _).isInfix
  have hg := hwp.gcd hwq hwl.ge
  -- `u` and `v` are prefixes of `w`.
  have hpow : ∀ (y : List α) (k : ℕ), 0 < k → y.length ≤ L → y <+: (wordPow y k).take L :=
    fun y k hk hyL => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hk
      rw [wordPow_succ', List.prefix_take_iff]
      exact ⟨List.prefix_append _ _, hyL⟩
  have huw : u <+: w := hpow u q hq (by omega)
  have hvw : v <+: w := by
    rw [h]
    exact hpow v p hp (by omega)
  exact ⟨w.take (p.gcd q), p / p.gcd q, q / p.gcd q,
    eq_wordPow_take_of_prefix hg huw (Nat.gcd_dvd_left p q),
    eq_wordPow_take_of_prefix hg hvw (Nat.gcd_dvd_right p q)⟩

/-- **Periodicity Theorem** [ChoffrutKarhumaki1997, Theorem 6.1, p. 378]: two nonempty words
`u` and `v` are powers of a common word iff `u^ω` and `v^ω` have a common prefix of length
`|u| + |v| - gcd(|u|, |v|)`. -/
theorem exists_common_root_iff_take_cycle_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    (∃ (t : List α) (m n : ℕ), u = wordPow t m ∧ v = wordPow t n) ↔
      (ωSequence.cycle u hu).take (u.length + v.length - u.length.gcd v.length) =
        (ωSequence.cycle v hv).take (u.length + v.length - u.length.gcd v.length) := by
  have hL := add_sub_gcd_le_mul (List.length_pos_iff.mpr hu) (List.length_pos_iff.mpr hv)
  rw [take_cycle_eq_take_wordPow hu (Nat.mul_comm u.length v.length ▸ hL),
    take_cycle_eq_take_wordPow hv hL]
  exact exists_common_root_iff_take_wordPow_eq u v

/-- Corrected variant of [ChoffrutKarhumaki1997, Corollary 6.2, p. 379]: if `u^ω` and `v^ω` have
a common prefix of length `L = |u| + |v| - gcd(|u|, |v|)`, then `u` and `v` have the same
primitive root.

Source corrected: the printed hypothesis is `l(u^ω, v^ω) ≥ L`, where `l(u, v)` is the length of
a longest common *factor* of `u` and `v` (§2.1, p. 333). Read that way the printed statement
fails: for `u = ab`, `v = ba` the word `ab` is a common factor of length `L = 2` of `u^ω` and
`v^ω`, but `ρ(u) = ab ≠ ba = ρ(v)` (see the `private example` below). This theorem assumes a
common prefix of length `L`, the reading under which the corollary holds. -/
theorem primitiveRoot_eq_of_take_cycle_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (h : (ωSequence.cycle u hu).take (u.length + v.length - u.length.gcd v.length) =
      (ωSequence.cycle v hv).take (u.length + v.length - u.length.gcd v.length)) :
    primitiveRoot u = primitiveRoot v := by
  obtain ⟨t, m, n, rfl, rfl⟩ := (exists_common_root_iff_take_cycle_eq hu hv).mpr h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hu (wordPow_zero t)
  have hn : n ≠ 0 := by
    rintro rfl
    exact hv (wordPow_zero t)
  rw [primitiveRoot_wordPow t hm, primitiveRoot_wordPow t hn]

/-- The factor reading of Corollary 6.2 fails: `ab` is a factor of (a prefix of) both `(ab)^ω`
and `(ba)^ω`, of length `|ab| + |ba| - gcd = 2`, but `ρ(ab) ≠ ρ(ba)`. -/
private example :
    [0, 1] <:+: (ωSequence.cycle [0, 1] (by simp)).take 3 ∧
      [0, 1] <:+: (ωSequence.cycle [1, 0] (by simp)).take 3 ∧
      primitiveRoot [0, 1] ≠ primitiveRoot [1, 0] := by
  refine ⟨by decide, by decide, ?_⟩
  rw [(primitiveRoot_eq_iff (by simp)).mpr
      ⟨isPrimitive_of_count_eq_one (a := 0) (by decide), 1, (wordPow_one _).symm⟩,
    (primitiveRoot_eq_iff (by simp)).mpr
      ⟨isPrimitive_of_count_eq_one (a := 0) (by decide), 1, (wordPow_one _).symm⟩]
  decide

/-- [ChoffrutKarhumaki1997, Lemma 6.1, p. 386]: if `w = v²` has a period `q` with
`|v| ≤ 3q`, then `w = u x³` with `|x| = |v| - q`. The source assumes `(2/3)|v| < q < |v|`; the
lower bound is weakened to `|v|/3 ≤ q`, and for `q ≥ |v|` the statement holds with `x = ε`. -/
theorem exists_eq_append_cube_of_hasPeriod {v : List α} {q : ℕ} (hq : (v ++ v).HasPeriod q)
    (h3 : v.length ≤ 3 * q) :
    ∃ u x : List α, v ++ v = u ++ wordPow x 3 ∧ x.length = v.length - q := by
  rcases Nat.lt_or_ge q v.length with hlt | hge
  swap
  · exact ⟨v ++ v, [], by simp [wordPow_nil], by simp; omega⟩
  set k := v.length - q
  have hvv : (v ++ v).HasPeriod v.length := by
    simpa [wordPow, List.replicate_succ] using hasPeriod_wordPow 2 v
  have hlen : (v ++ v).length = 2 * v.length := by rw [List.length_append]; omega
  have hg := hvv.gcd hq (by omega)
  have hk : (v ++ v).HasPeriod k :=
    Cslib.ForMathlib.List.HasPeriod.of_dvd hg (Nat.dvd_sub (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_right _ _))
  set s := (v ++ v).drop (2 * v.length - 3 * k)
  have hsl : s.length = 3 * k := by
    simp only [s, List.length_drop, hlen]
    omega
  have hs := eq_wordPow_take_of_hasPeriod (List.HasPeriod.infix hk (List.drop_suffix _ _).isInfix)
    (show k ∣ s.length from hsl ▸ Nat.dvd_mul_left k 3)
  rw [hsl, Nat.mul_div_cancel _ (by omega)] at hs
  refine ⟨(v ++ v).take (2 * v.length - 3 * k), s.take k, ?_, ?_⟩
  · rw [← hs, List.take_append_drop]
  · rw [List.length_take, hsl]
    omega

end Cslib.Combinatorics.Words
