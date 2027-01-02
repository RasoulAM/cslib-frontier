/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.Data.Code.LocalListDecoding
public import CslibFrontier.Foundations.Data.Code.SelfCorrection
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reed–Muller agreement boosting to Lipton worst-case self-correction

Composes the library's Berlekamp–Welch unique decoder (`Cslib.Code.berlekampWelch`,
[WelchBerlekamp1986]) and Sudan–Trevisan–Vadhan local list decoder (`Cslib.Code.lineListDecode`,
[SudanTrevisanVadhan2001]) with random-line Chebyshev sampling
(`card_filter_lineAgree_le_mul_sq_le`) and Lipton's line self-correction
(`Cslib.Code.card_lagrangeDecode_ne_le`, [Lipton1991]):

1. **Berlekamp–Welch fixed-direction boosting (`bwLineDecode`, `bwLineDecode_eq_of_le_lineAgree`,
   `exists_dir_card_bwLineDecode_ne_le`, `exists_dir_bwBoost_to_lipton`):**
   Building on [GemmellLiptonRubinfeldSudanWigderson1991] and [GemmellSudan1992], given any
   degree-`≤ d` Reed–Muller codeword `p` in `N ≥ 1` variables over a finite field `F` of size `q`
   and an arbitrary oracle `g` agreeing with `p` on at least a `1 / 2 + (d + 1) / (2 * q) + ε`
   fraction of `F ^ N` (with `3 * (d + 1) ≤ q * ε ^ 2`), averaging Chebyshev's random-line bound
   over nonzero directions yields a single fixed direction `u₀ ≠ 0` such that Berlekamp–Welch line
   decoding along `t ↦ x + t • u₀` errs on at most `q ^ N / (3 * (d + 1))` inputs. Composing with
   Lipton's line interpolation [Lipton1991] then recovers `p x` for **every** `x : Fin N → F` on at
   least `2 / 3` of all random directions.
2. **Sudan–Trevisan–Vadhan `O(√(d / q))` advice boosting (`exists_advice_stvBoost_to_lipton`):**
   After [SudanTrevisanVadhan2001] (and matching the `1 / poly` permanent regime of
   [CaiPavanSivakumar1999] up to the single non-uniform advice point `(z, p z)`), for any oracle
   with agreement fraction at least `α` satisfying `2 * D ≤ q * α`,
   `2 * d * q < (D + 1) * (D + 2)`, and
   `1 / q ^ N + 4 / (q * α) + D / (q - 1) ≤ 1 / (3 * (d + 1))`, a single advice point `(z, p z)`
   boosts `g` via `lineListDecode` to error `≤ q ^ N / (3 * (d + 1))`, again feeding directly into
   Lipton's worst-case line self-correction [Lipton1991].

## Scope and model conventions

All results operate in the non-uniform oracle evaluation model on finite fields (`berlekampWelch`,
`lineListDecode`, `lagrangeDecode`), without formalizing bit-level Turing-machine running time for
linear-system solving or bivariate root-finding.

## Main definitions

* `Cslib.Code.bwLineDecode`: fixed-direction Berlekamp–Welch line decoder.

## Main results

* `Cslib.Code.bwLineDecode_eq_of_le_lineAgree`: exact recovery on lines with `≥ q - e` agreements.
* `Cslib.Code.exists_dir_card_bwLineDecode_ne_le`: Chebyshev fixed-direction error bound for
  `bwLineDecode`.
* `Cslib.Code.exists_dir_bwBoost_to_lipton`: Berlekamp–Welch `1 / 2 + ε` boosting to Lipton
  worst-case self-correction.
* `Cslib.Code.exists_advice_stvBoost_to_lipton`: Sudan–Trevisan–Vadhan `O(√(d / q))` advice
  boosting to Lipton worst-case self-correction.

## References

* [J.-Y. Cai, A. Pavan, D. Sivakumar, *On the Hardness of Permanent*][CaiPavanSivakumar1999]
* [P. Gemmell, R. J. Lipton, R. Rubinfeld, M. Sudan, A. Wigderson, *Self-Testing/Correcting for
  Polynomials and for Approximate Functions*][GemmellLiptonRubinfeldSudanWigderson1991]
* [P. Gemmell, M. Sudan, *Highly Resilient Correctors for Polynomials*][GemmellSudan1992]
* [R. J. Lipton, *New Directions in Testing*][Lipton1991]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [L. R. Welch, E. R. Berlekamp, *Error correction for algebraic block codes*][WelchBerlekamp1986]
-/

public section

namespace Cslib.Code

open Finset

/-- Fixed-direction Berlekamp–Welch line decoder: decodes `t ↦ g (x + t • u)` as a degree-`≤ d`
polynomial with error radius `e` via `Cslib.Code.berlekampWelch` [WelchBerlekamp1986] and
evaluates at `0` (defaulting to `0` on failure). -/
@[expose] noncomputable def bwLineDecode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N : ℕ} (g : (Fin N → F) → F) (d e : ℕ) (u x : Fin N → F) : F :=
  match berlekampWelch id e (d + 1) (fun t : F => g (x + t • u)) with
  | some P => P.eval 0
  | none => 0

/-- On any line `t ↦ x + t • u` where `g` agrees with a degree-`≤ d` Reed–Muller codeword `p` on
at least `|F| - e` points (with `2 * e + (d + 1) ≤ |F|`), `bwLineDecode g d e u x = p x`. -/
theorem bwLineDecode_eq_of_le_lineAgree {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d e : ℕ} (hn : 2 * e + (d + 1) ≤ Fintype.card F)
    {p : (Fin N → F) → F} (hp : p ∈ reedMuller F N d) (g : (Fin N → F) → F)
    (u x : Fin N → F)
    (hagree : Fintype.card F - e ≤ lineAgree {y | g y = p y} x u) :
    bwLineDecode g d e u x = p x := by
  obtain ⟨P, hPdeg, hPeval⟩ := exists_natDegree_le_eval_eq_of_mem_reedMuller hp x u
  have hx : P.eval 0 = p x := by simpa only [zero_smul, add_zero] using hPeval 0
  have hPdeg_lt : P.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hPdeg)
  have hcard_eq : #{t : F | P.eval t = g (x + t • u)} = lineAgree {y | g y = p y} x u := by
    refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
    rw [hPeval t, eq_comm]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum : #{t : F | P.eval t = g (x + t • u)} +
      hammingDist (fun t : F => P.eval t) (fun t => g (x + t • u)) = Fintype.card F := by
    simpa only [hammingDist, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun t : F => P.eval t = g (x + t • u))
  have hdist : hammingDist (fun t : F => P.eval (id t)) (fun t => g (x + t • u)) ≤ e := by
    simp only [id_eq]
    rw [hcard_eq] at hsum
    omega
  rw [bwLineDecode, berlekampWelch_eq_some Function.injective_id hn hPdeg_lt hdist]
  exact hx

/-- **Berlekamp–Welch fixed-direction boosting** (after [GemmellSudan1992], building on
[GemmellLiptonRubinfeldSudanWigderson1991] and [WelchBerlekamp1986]): for any degree-`≤ d`
Reed–Muller codeword `p` in `N ≥ 1` variables over a finite field `F` of size `q`, any oracle `g`,
and error radius `e` with `2 * e + (d + 1) ≤ q` and mean line agreement `μ = q * a / q^N > q - e -
1`, there exists a single nonzero direction `u₀ ≠ 0` such that `bwLineDecode g d e u₀` disagrees
with `p` on at most `q * a / (μ - (q - e - 1))^2` points of `F ^ N`. -/
theorem exists_dir_card_bwLineDecode_ne_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d e : ℕ} (hN : 1 ≤ N) (hn : 2 * e + (d + 1) ≤ Fintype.card F)
    {p : (Fin N → F) → F} (hp : p ∈ reedMuller F N d) (g : (Fin N → F) → F)
    (hμ : ((Fintype.card F - e - 1 : ℕ) : ℝ) <
      (Fintype.card F : ℝ) * #{y | g y = p y} / (Fintype.card F : ℝ) ^ N) :
    ∃ u : Fin N → F, u ≠ 0 ∧
      (#{x | bwLineDecode g d e u x ≠ p x} : ℝ) ≤
        (Fintype.card F : ℝ) * #{y | g y = p y} /
          ((Fintype.card F : ℝ) * #{y | g y = p y} / (Fintype.card F : ℝ) ^ N -
            ((Fintype.card F - e - 1 : ℕ) : ℝ)) ^ 2 := by
  classical
  set A : Finset (Fin N → F) := {y | g y = p y}
  set q : ℕ := Fintype.card F
  set Q : ℕ := q ^ N
  set D : ℕ := q - e - 1
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hQ2 : 2 ≤ Q := le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hQ1 : 1 ≤ Q := by omega
  have hdirs_ne : ((Finset.univ : Finset (Fin N → F)).erase 0).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hcard : #((Finset.univ : Finset (Fin N → F)).erase 0) = Q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    rw [h0, Finset.card_empty] at hcard
    omega
  have hsum_le :
      (∑ u ∈ (Finset.univ : Finset (Fin N → F)).erase 0,
          (#{x | bwLineDecode g d e u x ≠ p x} : ℝ)) ≤
        (#{xu : (Fin N → F) × (Fin N → F) |
            xu.2 ≠ 0 ∧ (lineAgree A xu.1 xu.2 : ℝ) ≤ (D : ℝ)} : ℝ) := by
    norm_cast
    have hswap :
        ∑ u ∈ (Finset.univ : Finset (Fin N → F)).erase 0, #{x | bwLineDecode g d e u x ≠ p x} =
          #{xu : (Fin N → F) × (Fin N → F) |
              xu.2 ≠ 0 ∧ bwLineDecode g d e xu.2 xu.1 ≠ p xu.1} := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin N → F))]
      have h0 : (if (0 : Fin N → F) ≠ 0 ∧ bwLineDecode g d e 0 x ≠ p x then 1 else 0) = 0 := by
        simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      simp only [hne0, ne_eq, not_false_eq_true, true_and]
    rw [hswap]
    refine Finset.card_le_card fun xu hxu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxu ⊢
    refine ⟨hxu.1, ?_⟩
    have hlt : lineAgree A xu.1 xu.2 < q - e := by
      by_contra! hge
      exact hxu.2 (bwLineDecode_eq_of_le_lineAgree hn hp g xu.2 xu.1 hge)
    exact_mod_cast (by omega : lineAgree A xu.1 xu.2 ≤ D)
  have hcheb := (le_div_iff₀ (pow_pos (sub_pos.2 hμ) 2)).2
    (card_filter_lineAgree_le_mul_sq_le A hμ)
  have hcard_dirs : (#((Finset.univ : Finset (Fin N → F)).erase 0) : ℝ) = (q : ℝ) ^ N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_sub hQ1, Nat.cast_pow, Nat.cast_one]
  obtain ⟨u, hu_mem, hu_le⟩ := Finset.exists_le_of_sum_le_card_mul hdirs_ne
    (f := fun u : Fin N → F => (#{x | bwLineDecode g d e u x ≠ p x} : ℝ))
    (c := (q : ℝ) * #A / ((q : ℝ) * #A / (q : ℝ) ^ N - (D : ℝ)) ^ 2) <| by
      rw [hcard_dirs]; exact hsum_le.trans (hcheb.trans_eq (by ring))
  exact ⟨u, (Finset.mem_erase.mp hu_mem).1, hu_le⟩

private theorem lipton_of_card_ne_mul_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d : ℕ} {p : (Fin N → F) → F} (hp : p ∈ reedMuller F N d) (g' : (Fin N → F) → F)
    (herr_real : (#{x | g' x ≠ p x} : ℝ) * (3 * ((d + 1 : ℕ) : ℝ)) ≤ (Fintype.card F : ℝ) ^ N) :
    #{x | g' x ≠ p x} ≤ Fintype.card F ^ N / (3 * (d + 1)) ∧
      ∀ (ν : Fin (d + 1) ↪ F), (∀ i, ν i ≠ 0) → ∀ x : Fin N → F,
        3 * #{v | lagrangeDecode ν g' x v ≠ p x} ≤ Fintype.card F ^ N := by
  have herr_nat : #{x | g' x ≠ p x} * (3 * (d + 1)) ≤ Fintype.card F ^ N := by
    exact_mod_cast herr_real
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr herr_nat, fun ν hν x => ?_⟩
  have hlipton := card_lagrangeDecode_ne_le ν hν hp g' x
  have h3 : 3 * ((d + 1) * #{y | g' y ≠ p y}) = #{y | g' y ≠ p y} * (3 * (d + 1)) := by ring
  calc 3 * #{v | lagrangeDecode ν g' x v ≠ p x}
      ≤ 3 * ((d + 1) * #{y | g' y ≠ p y}) := Nat.mul_le_mul_left 3 hlipton
    _ = #{y | g' y ≠ p y} * (3 * (d + 1)) := h3
    _ ≤ Fintype.card F ^ N := herr_nat

/-- **Berlekamp–Welch `1/2 + ε` boosting to Lipton worst-case self-correction** (combining
`exists_dir_card_bwLineDecode_ne_le` [GemmellSudan1992; GemmellLiptonRubinfeldSudanWigderson1991]
with Lipton's line self-correction `card_lagrangeDecode_ne_le` [Lipton1991]):
for any degree-`≤ d` Reed–Muller codeword `p` in `N ≥ 1` variables over a finite field `F` of size
`q` and any oracle `g : (Fin N → F) → F` agreeing with `p` on at least a
`1 / 2 + (d + 1) / (2 * q) + ε` fraction of `F ^ N` (where `ε > 0` and `3 * (d + 1) ≤ q * ε ^ 2`,
which implies `d + 2 ≤ q`), there exists a single fixed nonzero direction `u₀ ≠ 0` such that the
Berlekamp–Welch line decoder `g' := bwLineDecode g d ((q - (d + 1)) / 2) u₀` satisfies:
1. `#{x | g' x ≠ p x} ≤ q ^ N / (3 * (d + 1))`, and
2. for **every** `x : Fin N → F` and any `d + 1` distinct nonzero nodes `ν : Fin (d + 1) ↪ F`,
   Lipton line interpolation `lagrangeDecode ν g' x v` recovers `p x` for at least `2 / 3` of all
   directions `v : Fin N → F` (`3 * #{v | lagrangeDecode ν g' x v ≠ p x} ≤ q ^ N`). -/
theorem exists_dir_bwBoost_to_lipton {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d : ℕ} (hN : 1 ≤ N)
    {p : (Fin N → F) → F} (hp : p ∈ reedMuller F N d) (g : (Fin N → F) → F)
    {ε : ℝ} (hε : 0 < ε) (hqε : 3 * ((d + 1 : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) * ε ^ 2)
    (hagree : (1 / 2 + ((d + 1 : ℕ) : ℝ) / (2 * (Fintype.card F : ℝ)) + ε) *
        (Fintype.card F : ℝ) ^ N ≤ (#{y | g y = p y} : ℝ)) :
    let e := (Fintype.card F - (d + 1)) / 2
    ∃ u₀ : Fin N → F, u₀ ≠ 0 ∧
      #{x | bwLineDecode g d e u₀ x ≠ p x} ≤ Fintype.card F ^ N / (3 * (d + 1)) ∧
      ∀ (ν : Fin (d + 1) ↪ F), (∀ i, ν i ≠ 0) → ∀ x : Fin N → F,
        3 * #{v | lagrangeDecode ν (bwLineDecode g d e u₀) x v ≠ p x} ≤ Fintype.card F ^ N := by
  intro e
  set q : ℕ := Fintype.card F
  set Q : ℕ := q ^ N
  set a : ℕ := #{y | g y = p y}
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  have ha_le_Q : (a : ℝ) ≤ (q : ℝ) ^ N := by
    have : a ≤ Q := (Finset.card_le_univ _).trans_eq (by simp [Q, q])
    exact_mod_cast this
  have hqd : d + 2 ≤ q := by
    have hfrac : 1 / 2 + ((d + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) + ε ≤ 1 := by
      have h1 : (1 / 2 + ((d + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) + ε) * (q : ℝ) ^ N ≤
          1 * (q : ℝ) ^ N := by linarith
      exact le_of_mul_le_mul_right h1 hQ_pos
    have hlt : ((d + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) < 1 / 2 := by linarith
    have hdq_real : ((d + 1 : ℕ) : ℝ) < (q : ℝ) := by
      have h2q : (0 : ℝ) < 2 * (q : ℝ) := by positivity
      have hmul := (div_lt_iff₀ h2q).mp hlt
      linarith
    have hdq : d + 1 < q := by exact_mod_cast hdq_real
    omega
  have hn : 2 * e + (d + 1) ≤ q := by omega
  have hD_le : ((q - e - 1 : ℕ) : ℝ) ≤ ((q : ℝ) + ((d + 1 : ℕ) : ℝ)) / 2 := by
    have hnat : 2 * (q - e - 1) ≤ q + (d + 1) := by omega
    cast_linarith only [hnat]
  have hμ_ge : ((q : ℝ) + ((d + 1 : ℕ) : ℝ)) / 2 + (q : ℝ) * ε ≤
      (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N := by
    rw [le_div_iff₀ hQ_pos]
    have h1 := mul_le_mul_of_nonneg_left hagree hq_pos.le
    have hsimp : (q : ℝ) * ((1 / 2 + ((d + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) + ε) * (q : ℝ) ^ N) =
        (((q : ℝ) + ((d + 1 : ℕ) : ℝ)) / 2 + (q : ℝ) * ε) * (q : ℝ) ^ N := by
      field_simp [hq_pos.ne']
    linarith
  have hgap : (q : ℝ) * ε ≤ (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - ((q - e - 1 : ℕ) : ℝ) := by linarith
  have hμ_gt : ((q - e - 1 : ℕ) : ℝ) < (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N := by
    have : 0 < (q : ℝ) * ε := mul_pos hq_pos hε
    linarith
  obtain ⟨u₀, hu₀, hcard_le⟩ := exists_dir_card_bwLineDecode_ne_le hN hn hp g hμ_gt
  have hgap_sq : ((q : ℝ) * ε) ^ 2 ≤
      ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - ((q - e - 1 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have herr_real : (#{x | bwLineDecode g d e u₀ x ≠ p x} : ℝ) * (3 * ((d + 1 : ℕ) : ℝ)) ≤
      (q : ℝ) ^ N := by
    have h1 : (#{x | bwLineDecode g d e u₀ x ≠ p x} : ℝ) ≤ (q : ℝ) ^ N / ((q : ℝ) * ε ^ 2) := by
      calc (#{x | bwLineDecode g d e u₀ x ≠ p x} : ℝ)
          ≤ (q : ℝ) * (a : ℝ) /
              ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - ((q - e - 1 : ℕ) : ℝ)) ^ 2 := hcard_le
        _ ≤ (q : ℝ) * (q : ℝ) ^ N / ((q : ℝ) * ε) ^ 2 := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha_le_Q hq_pos.le)
              (by positivity) hgap_sq
        _ = (q : ℝ) ^ N / ((q : ℝ) * ε ^ 2) := by field_simp [hq_pos.ne', hε.ne']
    have h2 : (q : ℝ) ^ N / ((q : ℝ) * ε ^ 2) * (3 * ((d + 1 : ℕ) : ℝ)) ≤ (q : ℝ) ^ N := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hqε hQ_pos.le
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  exact ⟨u₀, hu₀, lipton_of_card_ne_mul_le hp (bwLineDecode g d e u₀) herr_real⟩

/-- **Sudan–Trevisan–Vadhan `O(√(d / q))` advice boosting to Lipton worst-case self-correction**
(combining `exists_card_lineListDecode_ne_le` [SudanTrevisanVadhan2001] with Lipton's line
self-correction [Lipton1991]; compare the `1 / poly` permanent regime of [CaiPavanSivakumar1999]):
for any degree-`≤ d` Reed–Muller codeword `p` (`1 ≤ d`) over a finite field `F` of size `q` and
any oracle `g : (Fin N → F) → F` with agreement fraction at least `α`
(`α ≤ #{y | g y = p y} / q ^ N`) satisfying `2 * D ≤ q * α`, `2 * d * q < (D + 1) * (D + 2)`, and
`1 / q ^ N + 4 / (q * α) + D / (q - 1) ≤ 1 / (3 * (d + 1))` (which imply `0 < α` and `D < q`),
there exists a single advice point `z : Fin N → F` such that `g' := lineListDecode g d D z (p z)`
satisfies:
1. `#{x | g' x ≠ p x} ≤ q ^ N / (3 * (d + 1))`, and
2. for **every** `x : Fin N → F` and any `d + 1` distinct nonzero nodes `ν : Fin (d + 1) ↪ F`,
   Lipton line interpolation `lagrangeDecode ν g' x v` recovers `p x` for at least `2 / 3` of all
   directions `v : Fin N → F`. -/
theorem exists_advice_stvBoost_to_lipton {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N d D : ℕ} (hd : 1 ≤ d) (hmon : 2 * d * Fintype.card F < (D + 1) * (D + 2))
    {p : (Fin N → F) → F} (hp : p ∈ reedMuller F N d) (g : (Fin N → F) → F)
    {α : ℝ} (hα_le : α ≤ (#{y | g y = p y} : ℝ) / (Fintype.card F : ℝ) ^ N)
    (h2D : 2 * (D : ℝ) ≤ (Fintype.card F : ℝ) * α)
    (herr_sum : 1 / (Fintype.card F : ℝ) ^ N + 4 / ((Fintype.card F : ℝ) * α) +
        (D : ℝ) / ((Fintype.card F : ℝ) - 1) ≤ 1 / (3 * ((d + 1 : ℕ) : ℝ))) :
    ∃ z : Fin N → F,
      #{x | lineListDecode g d D z (p z) x ≠ p x} ≤ Fintype.card F ^ N / (3 * (d + 1)) ∧
      ∀ (ν : Fin (d + 1) ↪ F), (∀ i, ν i ≠ 0) → ∀ x : Fin N → F,
        3 * #{v | lagrangeDecode ν (lineListDecode g d D z (p z)) x v ≠ p x} ≤
          Fintype.card F ^ N := by
  set q : ℕ := Fintype.card F
  set a : ℕ := #{y | g y = p y}
  obtain ⟨α', hα'_eq⟩ : ∃ x : ℝ, x = (a : ℝ) / (q : ℝ) ^ N := ⟨_, rfl⟩
  have hα_le' : α ≤ α' := hα'_eq.symm ▸ hα_le
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by cast_linarith only [hq2]
  have hQ_pos : (0 : ℝ) < (q : ℝ) ^ N := by positivity
  have hD_pos : 1 ≤ D := by
    by_contra hD0
    have : D = 0 := by omega
    subst this
    nlinarith
  have hα_pos : 0 < α := by
    have hqα_ge : (2 : ℝ) ≤ (q : ℝ) * α := by cast_linarith only [hD_pos, h2D]
    nlinarith
  have hα'_pos : 0 < α' := lt_of_lt_of_le hα_pos hα_le'
  have h2D' : 2 * (D : ℝ) ≤ (q : ℝ) * α' :=
    h2D.trans (mul_le_mul_of_nonneg_left hα_le' hq_pos.le)
  have hDq : D < q := by
    have hpos1 : (0 : ℝ) < 1 / (q : ℝ) ^ N := by positivity
    have hpos2 : (0 : ℝ) < 4 / ((q : ℝ) * α) := by positivity
    have hd6 : (6 : ℝ) ≤ 3 * ((d + 1 : ℕ) : ℝ) := by cast_linarith only [hd]
    have hrhs : 1 / (3 * ((d + 1 : ℕ) : ℝ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hDlt : (D : ℝ) / ((q : ℝ) - 1) < 1 / 6 := by linarith
    have hDmul : (D : ℝ) < ((q : ℝ) - 1) / 6 := by
      have hmul := (div_lt_iff₀ hqm1_pos).mp hDlt
      linarith
    have hDq_real : (D : ℝ) < (q : ℝ) := by linarith
    exact_mod_cast hDq_real
  have hn : q < #(Sudan.monomials d D) := by
    have := Sudan.add_one_mul_add_two_le_two_mul_mul_card_monomials (w := d) hd D
    exact Nat.lt_of_mul_lt_mul_left (hmon.trans_le this)
  have hμ_eq : (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N = (q : ℝ) * α' := by
    rw [hα'_eq]
    ring
  have hμ_gt : (D : ℝ) < (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N := by
    rw [hμ_eq]
    have hqα'_pos : 0 < (q : ℝ) * α' := mul_pos hq_pos hα'_pos
    linarith
  obtain ⟨z, hz⟩ := exists_card_lineListDecode_ne_le hn hDq hp g hμ_gt
  have hgap : (q : ℝ) * α' / 2 ≤ (q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - (D : ℝ) := by
    rw [hμ_eq]
    linarith
  have hgap_sq : ((q : ℝ) * α' / 2) ^ 2 ≤ ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - (D : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have ha_eq : (a : ℝ) = α' * (q : ℝ) ^ N := by
    rw [hα'_eq]
    field_simp [hQ_pos.ne']
  have hterm1 :
      (q : ℝ) * (a : ℝ) * ((q : ℝ) ^ N - 1) /
          ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - (D : ℝ)) ^ 2 ≤
        4 / ((q : ℝ) * α) * ((q : ℝ) ^ N) ^ 2 := by
    have hnum :
        (q : ℝ) * (a : ℝ) * ((q : ℝ) ^ N - 1) ≤ (q : ℝ) * (α' * (q : ℝ) ^ N) * (q : ℝ) ^ N := by
      rw [ha_eq]
      gcongr
      linarith
    calc (q : ℝ) * (a : ℝ) * ((q : ℝ) ^ N - 1) /
            ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - (D : ℝ)) ^ 2
        ≤ (q : ℝ) * (α' * (q : ℝ) ^ N) * (q : ℝ) ^ N / ((q : ℝ) * α' / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hgap_sq
      _ = 4 / ((q : ℝ) * α') * ((q : ℝ) ^ N) ^ 2 := by
          field_simp [hq_pos.ne', hα'_pos.ne']
          ring
      _ ≤ 4 / ((q : ℝ) * α) * ((q : ℝ) ^ N) ^ 2 := by
          gcongr
  have hterm2 :
      (q : ℝ) ^ N * ((q : ℝ) ^ N - 1) * ((D - d : ℕ) : ℝ) / ((q : ℝ) - 1) ≤
        (D : ℝ) / ((q : ℝ) - 1) * ((q : ℝ) ^ N) ^ 2 := by
    have hDd : ((D - d : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D d
    have hnum : (q : ℝ) ^ N * ((q : ℝ) ^ N - 1) * ((D - d : ℕ) : ℝ) ≤
        (D : ℝ) * ((q : ℝ) ^ N) ^ 2 := by
      calc (q : ℝ) ^ N * ((q : ℝ) ^ N - 1) * ((D - d : ℕ) : ℝ)
          ≤ (q : ℝ) ^ N * (q : ℝ) ^ N * (D : ℝ) := by
            have h1 : (q : ℝ) ^ N - 1 ≤ (q : ℝ) ^ N := by linarith
            have hQn : (0 : ℝ) ≤ (q : ℝ) ^ N - 1 := by
              have : (1 : ℝ) ≤ (q : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
              linarith
            gcongr
        _ = (D : ℝ) * ((q : ℝ) ^ N) ^ 2 := by ring
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum hqm1_pos.le
  have herr_frac :
      (#{x | lineListDecode g d D z (p z) x ≠ p x} : ℝ) ≤
        (1 / (q : ℝ) ^ N + 4 / ((q : ℝ) * α) + (D : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ N := by
    calc (#{x | lineListDecode g d D z (p z) x ≠ p x} : ℝ)
        ≤ 1 + ((q : ℝ) * (a : ℝ) * ((q : ℝ) ^ N - 1) /
              ((q : ℝ) * (a : ℝ) / (q : ℝ) ^ N - (D : ℝ)) ^ 2 +
            (q : ℝ) ^ N * ((q : ℝ) ^ N - 1) * ((D - d : ℕ) : ℝ) / ((q : ℝ) - 1)) /
            (q : ℝ) ^ N := hz
      _ ≤ 1 + (4 / ((q : ℝ) * α) * ((q : ℝ) ^ N) ^ 2 +
            (D : ℝ) / ((q : ℝ) - 1) * ((q : ℝ) ^ N) ^ 2) / (q : ℝ) ^ N := by
          gcongr
      _ = (1 / (q : ℝ) ^ N + 4 / ((q : ℝ) * α) + (D : ℝ) / ((q : ℝ) - 1)) * (q : ℝ) ^ N := by
          field_simp [hQ_pos.ne']
          ring
  have herr_real : (#{x | lineListDecode g d D z (p z) x ≠ p x} : ℝ) * (3 * ((d + 1 : ℕ) : ℝ)) ≤
      (q : ℝ) ^ N := by
    have h1 : (#{x | lineListDecode g d D z (p z) x ≠ p x} : ℝ) ≤
        (1 / (3 * ((d + 1 : ℕ) : ℝ))) * (q : ℝ) ^ N :=
      herr_frac.trans (mul_le_mul_of_nonneg_right herr_sum hQ_pos.le)
    have hpos3 : (0 : ℝ) < 3 * ((d + 1 : ℕ) : ℝ) := by positivity
    calc (#{x | lineListDecode g d D z (p z) x ≠ p x} : ℝ) * (3 * ((d + 1 : ℕ) : ℝ))
        ≤ (1 / (3 * ((d + 1 : ℕ) : ℝ))) * (q : ℝ) ^ N * (3 * ((d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hpos3.le
      _ = (q : ℝ) ^ N := by field_simp [hpos3.ne']
  exact ⟨z, lipton_of_card_ne_mul_le hp (lineListDecode g d D z (p z)) herr_real⟩

end Cslib.Code
