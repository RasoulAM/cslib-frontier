/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Real.GoldenRatio
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
import CslibFrontier.Computability.Circuit.CastLE
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
import CslibFrontier.Tactic.LinarithCast

/-!
# Golden-ratio all-depth threshold circuits for parity

This module formalizes the all-depth threshold circuit upper bound for parity of Paturi and Saks
([PaturiSaks1994], Section 3, Theorem 1, pp. 260-262; conference version [PaturiSaks1990],
Section 2, Theorem 1, p. 399), achieving `O(m ^ (1 + 1 / (F_{D+1} - 1)))` wires and `O(m)` gates
at threshold depth `D ≥ 2`, where `F_k = Nat.fib k` is the `k`-th Fibonacci number
(`1 / (F_{D+1} - 1) ≤ 4 * φ ^ (-D)` with `φ = Real.goldenRatio`). Whenever
`m ≤ 2 ^ (F_{D+1} - 1)` (attained at `D = O(log log m)`), the wire bound specializes to `O(m)`
wires and `O(m)` gates simultaneously ([PaturiSaks1994], Remark, p. 261).
The superlinear wire lower bound `n ^ (1 + c * θ ^ (-d))` of Impagliazzo, Paturi, and Saks
([ImpagliazzoPaturiSaks1997], Section 1, p. 694; Corollaries 2 and 4) matches the `O(log log m)`
depth threshold for linear wire count, while using a different exponential base in the superlinear
wire-count exponent (`1 + 1 / (F_{D+1} - 1)` with Fibonacci base `φ = Real.goldenRatio` here,
versus the lower-bound bases `3` and `1 + √2` in [ImpagliazzoPaturiSaks1997]);
the companion Fibonacci schedule linear program achieving the same excess exponent
`1 / (F_{D+1} - 1)` is analyzed in
`CslibFrontier/Computability/Circuit/Boolean/Threshold/ToeplitzScheduleLP.lean`.

## Construction overview

For every `D ≥ 2` and `m ≥ 1`, we build a single shared **zero-internal-`NOT`** positive-threshold
network on `2 * m` dual-rail input wires `(x, !x)` (`AltFormula.literals x`) via bottom-up
staged block grouping in at most `D - 1` stages (producing a general bounded-depth threshold DAG):

* Stage `0` exposes the `m` individual dual-rail input bits `(x_i, !x_i)` at depth `0`.
* Given `R` blocks at stage `k` (each carrying a depth-`≤ k` dual linear representation and a
  depth-`≤ k + 1` dual parity pair), stage `k + 1` stops early if `R ≤ 1` and otherwise partitions
  the `R` blocks into `R ⌈/⌉ r_k` super-blocks of width at most `r_k`. For each super-block of
  width `s`, `2 * (s / 2)` threshold gates at depth `≤ k + 1` produce its new linear representation
  of width `s + 2 * (s / 2) ≤ 2 * s`, and `2` threshold gates at depth `≤ k + 2` produce its dual
  parity pair.
* Choosing the geometrically damped Fibonacci width schedule
  `r_k = ⌈α ^ F_{k+1} / 2 ^ (F_{k+2} - 1)⌉₊` with `α = 8 * m ^ (1 / (F_{D+1} - 1))` guarantees
  `r_k ≥ 4` at every stage, `∏_{k < D - 1} r_k ≥ m` (so stage `D - 1` terminates at a single block
  of depth `≤ D`), a telescoping gate-count potential `size + 4 * numBlocks ≤ 4 * m`, and a
  geometrically decaying per-stage wire cost summing to at most
  `58 * m ^ (1 + 1 / (F_{D+1} - 1))` with no multiplicative `D` factor.

Composing this network with a Layer-0 negation layer yields
`Threshold.exists_goldenRatio_parity_circuit`, while compiling the zero-`NOT` dual-rail network into
`WeightedThreshold.signature` using `±1` input weights eliminates Layer-0 negations and yields exact
depth `≤ D` in `WeightedThreshold.exists_goldenRatio_parity_circuit`.

## Mapping to Paturi-Saks Theorem 1

Compared with [PaturiSaks1994], Section 3, Theorem 1 (p. 260; Remark, p. 261; [PaturiSaks1990],
Section 2, Theorem 1, p. 399), which states that for `d ≥ 2` and `d = O(log log n)` there exists a
depth-`d` threshold circuit with `O(n ^ (1 + c / φ ^ d))` edges, `O(n)` nodes, and `O(log n)`-bit
integer weights computing parity (giving `O(n)` edges and `O(n)` nodes at `d = O(log log n)`):

* **Bounded-depth DAG vs. adjacent-level layering:** this formalization certifies general
  bounded-depth threshold DAGs (`Circuit`), where a higher-level gate may consume original input
  wires directly alongside intermediate gate wires (for example, at `m = 2, D = 2`, the top gate
  reads original inputs together with a level-1 gate wire via `BlockBundle.linPos1` and
  `BlockBundle.topLines`). Both [PaturiSaks1994] and [PaturiSaks1990] assume adjacent-level edges
  in their layered presentation, leaving an explicit layered-only wire bound separate.
* **Depth and input range:** both `exists_goldenRatio_parity_circuit` theorems hold for all `D ≥ 2`
  (and `m ≥ 1` for unweighted `Threshold`, or all `m : ℕ` for `WeightedThreshold`), without a
  `D = O(log log m)` upper cutoff. The linear-wire specializations hold for all `D : ℕ` with
  `m ≥ 1` (`Threshold.exists_linear_wire_parity_circuit`, handling `D < 2` where `m = 1` via
  `Circuit.id`) and all `D ≥ 1`, `m : ℕ` (`WeightedThreshold.exists_linear_wire_parity_circuit`,
  handling `D = 1` where `m ≤ 1` via a constant-false gate at `m = 0` and `Circuit.id` at `m = 1`).
* **Wire bound and exponent:** `Threshold.exists_goldenRatio_parity_circuit` certifies
  `totalFanIn ≤ 59 * m ^ (1 + 1 / (F_{D+1} - 1))` and
  `WeightedThreshold.exists_goldenRatio_parity_circuit` certifies both `totalFanIn` and active
  `wireCount` at most `58 * m ^ (1 + 1 / (F_{D+1} - 1))`, with `1 / (F_{D+1} - 1) ≤ 4 * φ ^ (-D)`
  (`inv_fib_sub_one_le_goldenRatio_pow`) and no multiplicative factor in `D`. When
  `m ≤ 2 ^ (F_{D+1} - 1)` (attained at `D = 2 * Nat.log 2 (Nat.log 2 m + 1) + 4` by
  `le_two_pow_fib_sub_one_log_log`), the wire bounds specialize to `118 * m` and `116 * m`
  (`Threshold.exists_linear_wire_parity_circuit`,
  `WeightedThreshold.exists_linear_wire_parity_circuit`).
* **Node/gate count:** `Threshold.exists_goldenRatio_parity_circuit` certifies `C.size ≤ 5 * m` and
  `WeightedThreshold.exists_goldenRatio_parity_circuit` certifies `C.size ≤ 4 * m + 1`.
* **Gate and weight conventions:** `Threshold.signature` uses unweighted positive threshold gates
  with Layer-0 negations (`depthWith thresholdCost ≤ D`, unweighted `depth ≤ D + 1`, `totalFanIn`),
  and `WeightedThreshold.signature` uses `≥ threshold` gates with `±1` syntactic per-slot weights
  and integer thresholds `|t| ≤ arity + 1` at exact `depth ≤ D` (parallel wires duplicated on
  `nbWire`/`bWire` merge to aggregated `lineWeight = 2` in `wireCount`), whereas Paturi-Saks uses
  strict `> 0` integer-weighted gates with a constant-`1` source node and `O(log n)`-bit weights.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2` and
  `m ≥ 1`, a `Threshold.signature` circuit computing `parity m` with threshold depth `≤ D`,
  unweighted depth `≤ D + 1`, `totalFanIn ≤ 59 * m ^ (1 + 1 / (F_{D+1} - 1))`, and
  `size ≤ 5 * m`.
* `Cslib.Circuits.Boolean.Threshold.exists_linear_wire_parity_circuit`: for all `D : ℕ` and `m ≥ 1`
  with `m ≤ 2 ^ (F_{D+1} - 1)`, linear-wire and linear-gate specialization (`totalFanIn ≤ 118 * m`,
  `size ≤ 5 * m`).
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_goldenRatio_parity_circuit`: for all `D ≥ 2`
  and `m : ℕ`, a `WeightedThreshold.signature` circuit computing `parity m` with exact depth `≤ D`,
  `totalFanIn` and `wireCount` at most `58 * m ^ (1 + 1 / (F_{D+1} - 1))`, `size ≤ 4 * m + 1`,
  `±1` per-slot weights, and integer thresholds bounded by `arity + 1`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_linear_wire_parity_circuit`: for all `D ≥ 1` and
  `m : ℕ` with `m ≤ 2 ^ (F_{D+1} - 1)`, linear-wire and linear-gate specialization
  (`totalFanIn, wireCount ≤ 116 * m`, `size ≤ 4 * m + 1`).
* `Cslib.Circuits.Boolean.inv_fib_sub_one_le_goldenRatio_pow`: quantitative comparison of the
  Fibonacci excess exponent `1 / (F_{D+1} - 1)` with `4 * Real.goldenRatio ^ (-D)`.
* `Cslib.Circuits.Boolean.le_two_pow_fib_sub_one_log_log`: explicit `O(log log m)` depth bound
  satisfying `m ≤ 2 ^ (F_{D+1} - 1)`.

## References

* [R. Paturi, M. E. Saks, *Approximating Threshold Circuits by Rational Functions*, Section 3,
  Theorem 1, pp. 260-262][PaturiSaks1994]
* [R. Paturi, M. E. Saks, *On Threshold Circuits for Parity*, Section 2, Theorem 1,
  p. 399][PaturiSaks1990]
* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997] (lower-bound comparison: matches the `O(log log m)`
  linear-wire depth threshold with a different superlinear exponent base)
-/

public section

namespace Cslib.Circuits.Boolean

open Finset BitString

/-! ### Fibonacci helpers -/

section FibonacciHelpers

private theorem fib_sub_one_pos {n : ℕ} (hn : 3 ≤ n) :
    (0 : ℝ) < (Nat.fib n : ℝ) - 1 := by
  have h : 2 ≤ Nat.fib n := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono hn)
  cast_linarith

private theorem fib_add_two_le_two_mul (k : ℕ) : Nat.fib (k + 2) ≤ 2 * Nat.fib (k + 1) := by
  cases k with
  | zero => decide
  | succ k =>
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
    have hrec : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hmono : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
    omega

private theorem add_two_le_fib_add_three (n : ℕ) : n + 2 ≤ Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 3 = n + 4 by omega]
    have hrec : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have hpos : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    omega

private theorem sum_range_fib_add_two_sub_one (n : ℕ) :
    ∑ j ∈ range n, (Nat.fib (j + 2) - 1) = Nat.fib (n + 3) - 2 - n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ, ih, show n + 1 + 3 = n + 4 by omega]
    have hrec : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    have h3 := add_two_le_fib_add_three n
    have hpos : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    omega

private theorem two_pow_le_fib_sub_one (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 3) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec1 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
    have hrec2 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have hpos : 1 ≤ Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (Nat.succ_pos _)
    rw [pow_succ', show 2 * (k + 1) + 3 = 2 * k + 5 by omega]
    omega

private theorem rpow_one_add_fibEps_le_two_mul {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (hlog : m ≤ 2 ^ (Nat.fib (D + 1) - 1)) :
    (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ≤ 2 * (m : ℝ) := by
  have hfib_pos := fib_sub_one_pos (n := D + 1) (by omega)
  have hfib1 : 1 ≤ Nat.fib (D + 1) := Nat.fib_pos.mpr (Nat.succ_pos D)
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.fib (D + 1) - 1) := by exact_mod_cast hlog
  have hpow : (m : ℝ) ^ (1 / ((Nat.fib (D + 1) : ℝ) - 1)) ≤ 2 := by
    calc (m : ℝ) ^ (1 / ((Nat.fib (D + 1) : ℝ) - 1))
        ≤ ((2 : ℝ) ^ (Nat.fib (D + 1) - 1)) ^ (1 / ((Nat.fib (D + 1) : ℝ) - 1)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by positivity)
      _ = (2 : ℝ) ^ (((Nat.fib (D + 1) - 1 : ℕ) : ℝ) * (1 / ((Nat.fib (D + 1) : ℝ) - 1))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = 2 := by
          rw [Nat.cast_sub hfib1, Nat.cast_one, mul_one_div_cancel hfib_pos.ne', Real.rpow_one]
  rw [Real.rpow_add (by positivity : (0 : ℝ) < m), Real.rpow_one]
  nlinarith

end FibonacciHelpers

namespace Threshold

/-! ### Block-partition helpers -/

section BlockPartitionHelpers

/-- Size of block `q` when partitioning `m` coordinates into contiguous blocks of width `b`. -/
private def blockSizeAt (m b q : ℕ) : ℕ :=
  min b (m - q * b)

private theorem block_index_lt {m b q j : ℕ} (hj : j < blockSizeAt m b q) :
    q * b + j < m :=
  Nat.add_lt_of_lt_sub' (lt_of_lt_of_le hj (min_le_right _ _))

private theorem blockSizeAt_pos {m b q : ℕ} (hb : 1 ≤ b) (hq : q < m ⌈/⌉ b) :
    1 ≤ blockSizeAt m b q := by
  have : ¬ m ≤ q * b := fun h => Nat.not_le_of_gt hq ((Nat.ceilDiv_le_iff (by omega)).mpr h)
  exact Nat.le_min.mpr ⟨hb, by omega⟩

private theorem mul_add_blockSizeAt_le {m b q : ℕ} (hb : 1 ≤ b) (hq : q < m ⌈/⌉ b) :
    q * b + blockSizeAt m b q ≤ m := by
  have : q * b < m := Nat.lt_of_not_le fun h =>
    Nat.not_le_of_gt hq ((Nat.ceilDiv_le_iff (by omega)).mpr h)
  have := min_le_right b (m - q * b)
  dsimp only [blockSizeAt]
  omega

private theorem sum_range_blockSizeAt_eq {M : Type*} [AddCommMonoid M] (m b k : ℕ) (f : ℕ → M) :
    ∑ q ∈ range k, ∑ j ∈ range (blockSizeAt m b q), f (q * b + j) =
      ∑ i ∈ range (min m (k * b)), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases le_or_gt (k * b) m with h | h
    · rw [min_eq_right h, ← sum_range_add]
      congr 2
      unfold blockSizeAt
      rw [Nat.succ_mul]
      omega
    · rw [show blockSizeAt m b k = 0 by simp [blockSizeAt, Nat.sub_eq_zero_of_le h.le],
        range_zero, sum_empty, add_zero, min_eq_left h.le,
        min_eq_left (le_trans h.le (Nat.mul_le_mul_right b (Nat.le_succ k)))]

private theorem sum_range_blockSizeAt_full {M : Type*} [AddCommMonoid M] {m b : ℕ}
    (hb : 1 ≤ b) (f : ℕ → M) :
    ∑ q ∈ range (m ⌈/⌉ b), ∑ j ∈ range (blockSizeAt m b q), f (q * b + j) =
      ∑ i ∈ range m, f i := by
  rw [sum_range_blockSizeAt_eq, min_eq_left (Nat.le_ceilDiv_mul (a := m) (by omega : 0 < b))]

private theorem ceilDiv_eq_one_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ⌈/⌉ b = 1 :=
  le_antisymm
    ((Nat.ceilDiv_le_iff (by omega)).2 (by omega))
    (Nat.pos_of_mul_pos_right (lt_of_lt_of_le ha (Nat.le_ceilDiv_mul (by omega))))

private theorem two_mul_ceilDiv_le {n r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r) :
    2 * (n ⌈/⌉ r) ≤ n := by
  by_cases h1 : n ⌈/⌉ r ≤ 1
  · omega
  · have hlt : (n ⌈/⌉ r - 1) * r < n := Nat.lt_of_not_le fun h => by
      have := (Nat.ceilDiv_le_iff (by omega)).2 h
      omega
    have : 3 * (n ⌈/⌉ r - 1) ≤ (n ⌈/⌉ r - 1) * r := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hr
    omega

end BlockPartitionHelpers

/-! ### Bit-string weight, parity, and dual-threshold identities -/

section DualThresholdMath

/-- Dual threshold identity: for complementary bit strings `na = !a`, `Th^K_{K + 1 - c}(na)` is
exactly `!Th^K_c(a)` for every cutoff `c : ℕ`. -/
private theorem threshold_dual {K c : ℕ} {a na : BitString K}
    (hdual : ∀ u : Fin K, na u = !a u) :
    Cslib.threshold K (K + 1 - c) na = !Cslib.threshold K c a := by
  have hw : weight na = K - weight a := by simpa [funext hdual] using weight_not a
  have := weight_le_length a
  rw [Cslib.threshold_apply, Cslib.threshold_apply, hw, Bool.eq_iff_iff, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Core linearization identity: given `a` with `weight a = 2 * S + weight p` and `T = R / 2`,
replacing `a` by `p` plus two copies of `nb_j = !Th^K_{2 * (S + j + 1)}(a)` yields a string of
weight `2 * T + (parity R p).toNat`. -/
private theorem weight_linearized_parity {K R S : ℕ} {a na : BitString K} {p : BitString R}
    (hdual : ∀ u, na u = !a u) (hwa : weight a = 2 * S + weight p) :
    let T := R / 2
    let nb : BitString T :=
      fun j => Cslib.threshold K (K + 1 - 2 * (S + j.val + 1)) na
    weight (Fin.append p (Fin.append nb nb)) = 2 * T + (parity R p).toNat := by
  intro T nb
  have hle : weight p / 2 ≤ T := Nat.div_le_div_right (weight_le_length p)
  have hnb : nb = fun j : Fin T => !decide (2 * (j.val + 1) ≤ weight p) := funext fun j =>
    (threshold_dual hdual).trans (congrArg (!·) ((Cslib.threshold_apply ..).trans
      (decide_eq_decide.mpr (by omega))))
  have hweven : weight (fun j : Fin T => decide (2 * (j.val + 1) ≤ weight p)) = weight p / 2 :=
    (Finset.card_nbij (s := univ) (Fin.castLE hle)
      (fun j _ => mem_filter.2 ⟨mem_univ _, decide_eq_true (by omega : 2 * (j.val + 1) ≤ weight p)⟩)
      (Fin.castLE_injective hle).injOn fun j hj =>
        ⟨⟨j.val, (Nat.le_div_iff_mul_le (by decide)).2
          (by linarith [of_decide_eq_true (mem_filter.1 hj).2])⟩, mem_univ _, rfl⟩
    ).symm.trans (Finset.card_fin _)
  rw [weight_append, weight_append, hnb, weight_not, Fintype.card_fin, hweven,
    parity_eq_decide_weight]
  by_cases hmod : weight p % 2 = 1 <;> simp [hmod] <;> omega

/-- Parity of `m` bits splits across a contiguous partition into `m ⌈/⌉ b` blocks of width
at most `b`. -/
private theorem parity_eq_parity_blocks {m b : ℕ} (hb : 1 ≤ b) (x : BitString m) :
    parity m x =
      parity (m ⌈/⌉ b) fun q =>
        parity (blockSizeAt m b q.val) fun j =>
          x ⟨q.val * b + j.val, block_index_lt j.isLt⟩ := by
  let f (i : ℕ) : Bool := if h : i < m then x ⟨i, h⟩ else false
  have h1 : ∀ (k : ℕ) (g : Fin k → ℕ) (hg : ∀ j, g j < m),
      ∑ j : Fin k, x ⟨g j, hg j⟩ = ∑ j : Fin k, f (g j) :=
    fun _ _ hg => sum_congr rfl fun j _ => by simp only [f, hg j, ↓reduceDIte]
  simp only [parity, parityOn_eq_sum]
  rw [h1 _ Fin.val Fin.isLt, Fin.sum_univ_eq_sum_range f, ← sum_range_blockSizeAt_full hb f,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun q _ => ?_
  rw [← Fin.sum_univ_eq_sum_range, h1]

end DualThresholdMath

/-! ### Parallel gate-layer and program-extension helpers on `Program` -/

section AppendLayer

open Cslib.Circuits

/-- Append `k` parallel gates, each reading only wires from `p`, to `p : Program σ n g`. -/
private def appendLayer {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    {k : ℕ} → (Fin k → Line σ n g) → Program σ n (g + k)
  | 0, _ => p
  | k + 1, lines =>
      (appendLayer p (fun j => lines j.castSucc)).gate
        ((lines (Fin.last k)).mapWires (Wire.castAdd k))

private theorem trace_appendLayer_castAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (w : Wire n g) :
    (appendLayer p lines).trace I x (w.castAdd k) = p.trace I x w := by
  induction k with
  | zero => cases w <;> rfl
  | succ k ih =>
    cases w <;> exact (Program.trace_gate_castSucc _ _ I x _).trans (ih fun j => lines j.castSucc)

private theorem trace_appendLayer_natAdd {σ : Signature} {U : Type*} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) (j : Fin k) :
    (appendLayer p lines).trace I x (.gate (Fin.natAdd g j)) =
      I (lines j).op (fun a => p.trace I x ((lines j).wires a)) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · refine (Program.trace_gate_last _ _ I x).trans ?_
      exact congrArg (I _) (funext fun a => trace_appendLayer_castAdd p _ I x _)
    · exact (Program.trace_gate_castSucc _ _ I x (.gate (Fin.natAdd g j))).trans (ih _ j)

private theorem wireDepths_appendLayer_castAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (w : Wire n g) :
    (appendLayer p lines).wireDepths (w.castAdd k) = p.wireDepths w :=
  trace_appendLayer_castAdd p lines (depthInterpretation fun _ => 1) (fun _ => 0) w

private theorem wireDepths_appendLayer_natAdd {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (j : Fin k) :
    (appendLayer p lines).wireDepths (.gate (Fin.natAdd g j)) =
      (lines j).depth p.wireDepths :=
  trace_appendLayer_natAdd p lines (depthInterpretation fun _ => 1) (fun _ => 0) j

private theorem cost_appendLayer {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) (cost : σ.Op → ℕ) :
    (appendLayer p lines).cost cost = p.cost cost + ∑ j : Fin k, cost (lines j).op := by
  induction k with
  | zero => simp [appendLayer]
  | succ k ih =>
    rw [appendLayer, Program.cost_gate, ih, Fin.sum_univ_castSucc, Line.mapWires_op, Nat.add_assoc]

private theorem forall_op_appendLayer {σ : Signature} {n g k : ℕ} {P : σ.Op → Prop}
    (p : Program σ n g) (lines : Fin k → Line σ n g)
    (hp : ∀ i, P (p.lines i).op) (hl : ∀ j, P (lines j).op) (i : Fin (g + k)) :
    P ((appendLayer p lines).lines i).op := by
  induction k with
  | zero => exact hp i
  | succ k ih =>
    induction i using Fin.lastCases with
    | last =>
      change P (((appendLayer p fun j => lines j.castSucc).gate
        ((lines (Fin.last k)).mapWires (Wire.castAdd k))).lines (Fin.last (g + k))).op
      rw [Program.lines_gate_last, Line.mapWires_op, Line.mapWires_op]
      exact hl (Fin.last k)
    | cast i =>
      rw [appendLayer, Program.lines_gate_castSucc, Line.mapWires_op]
      exact ih (fun j => lines j.castSucc) (fun j => hl j.castSucc) i

/-- `p` extends `p₀` if every wire of `p₀` evaluates identically under `Wire.castLE h` in `p`. -/
private structure ProgramExtends {σ : Signature} {n g₀ g : ℕ} (h : g₀ ≤ g)
    (p₀ : Program σ n g₀) (p : Program σ n g) : Prop where
  trace : ∀ {U : Type} (I : Interpretation σ U) (x : Fin n → U) (w : Wire n g₀),
    p.trace I x (Wire.castLE h w) = p₀.trace I x w

private theorem ProgramExtends.refl {σ : Signature} {n g : ℕ} (p : Program σ n g) :
    ProgramExtends le_rfl p p :=
  ⟨fun _ _ w => by rw [Wire.castLE_self]⟩

private theorem ProgramExtends.trans {σ : Signature} {n g₀ g₁ g₂ : ℕ}
    {h₁ : g₀ ≤ g₁} {h₂ : g₁ ≤ g₂} {p₀ : Program σ n g₀} {p₁ : Program σ n g₁}
    {p₂ : Program σ n g₂} (e₁ : ProgramExtends h₁ p₀ p₁) (e₂ : ProgramExtends h₂ p₁ p₂) :
    ProgramExtends (h₁.trans h₂) p₀ p₂ :=
  ⟨fun I x w => by rw [← Wire.castLE_trans h₁ h₂, e₂.trace, e₁.trace]⟩

private theorem ProgramExtends.appendLayer {σ : Signature} {n g k : ℕ}
    (p : Program σ n g) (lines : Fin k → Line σ n g) :
    ProgramExtends (Nat.le_add_right g k) p (appendLayer p lines) :=
  ⟨fun I x w => by
    rw [show Wire.castLE (Nat.le_add_right g k) w = w.castAdd k by cases w <;> rfl,
      trace_appendLayer_castAdd]⟩

private theorem ProgramExtends.wireDepths {σ : Signature} {n g₀ g : ℕ} {h : g₀ ≤ g}
    {p₀ : Program σ n g₀} {p : Program σ n g} (e : ProgramExtends h p₀ p) (w : Wire n g₀) :
    p.wireDepths (Wire.castLE h w) = p₀.wireDepths w :=
  e.trace (depthInterpretation fun _ => 1) (fun _ => 0) w

end AppendLayer

/-! ### Zero-internal-`NOT` dual-rail positive-threshold parity network -/

open Cslib.Circuits

/-- Cost assigning `1` to negation gates and `0` to positive threshold gates. -/
private def notCost : Op → ℕ
  | .not => 1
  | .threshold _ _ => 0

/-- Wire interface of a single block inside a size-`g` dual-rail program: a depth-`≤ d` dual
linear representation (`linPos`, `linNeg`) and a depth-`≤ d + 1` dual parity pair. -/
private structure BlockRep (m g : ℕ) where
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) g
  linNeg : Fin linCount → Wire (m + m) g
  parPos : Wire (m + m) g
  parNeg : Wire (m + m) g

/-- Lift all wires of a `BlockRep` into a larger gate space. -/
private def BlockRep.castWire {m g₀ g : ℕ} (h : g₀ ≤ g) (b : BlockRep m g₀) : BlockRep m g where
  linCount := b.linCount
  offset := b.offset
  linPos u := Wire.castLE h (b.linPos u)
  linNeg u := Wire.castLE h (b.linNeg u)
  parPos := Wire.castLE h b.parPos
  parNeg := Wire.castLE h b.parNeg

/-- Semantic and depth invariant for one `BlockRep m g` computing `f` at linear depth `d`. -/
private structure BlockRepInv {m g : ℕ} (p : Program signature (m + m) g) (b : BlockRep m g)
    (d : ℕ) (f : BitString m → Bool) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin b.linCount),
    p.trace interpretation (AltFormula.literals x) (b.linNeg u) =
      !p.trace interpretation (AltFormula.literals x) (b.linPos u)
  lin_weight : ∀ x : BitString m,
    weight (fun u => p.trace interpretation (AltFormula.literals x) (b.linPos u)) =
      2 * b.offset + (f x).toNat
  par_pos : ∀ x : BitString m,
    p.trace interpretation (AltFormula.literals x) b.parPos = f x
  par_neg : ∀ x : BitString m,
    p.trace interpretation (AltFormula.literals x) b.parNeg = !f x
  lin_depth : ∀ u : Fin b.linCount,
    p.wireDepths (b.linPos u) ≤ d ∧ p.wireDepths (b.linNeg u) ≤ d
  par_depth :
    p.wireDepths b.parPos ≤ d + 1 ∧ p.wireDepths b.parNeg ≤ d + 1
  offset_bound : 2 * b.offset + 1 ≤ b.linCount
  parPos_notNeg : ∀ i : Fin m, b.parPos ≠ .input (Fin.natAdd m i)

private theorem BlockRepInv.castWire {m g₀ g d : ℕ} {h : g₀ ≤ g}
    {p₀ : Program signature (m + m) g₀} {p : Program signature (m + m) g}
    {b : BlockRep m g₀} {f : BitString m → Bool}
    (hb : BlockRepInv p₀ b d f) (hext : ProgramExtends h p₀ p) :
    BlockRepInv p (b.castWire h) d f where
  lin_dual x u := by simpa only [BlockRep.castWire, hext.trace] using hb.lin_dual x u
  lin_weight x := by
    simp only [BlockRep.castWire, hext.trace]
    exact hb.lin_weight x
  par_pos x := (hext.trace ..).trans (hb.par_pos x)
  par_neg x := (hext.trace ..).trans (hb.par_neg x)
  lin_depth u := by simpa only [BlockRep.castWire, hext.wireDepths] using hb.lin_depth u
  par_depth := by simpa only [BlockRep.castWire, hext.wireDepths] using hb.par_depth
  offset_bound := hb.offset_bound
  parPos_notNeg i heq := by
    cases hw : b.parPos with
    | input idx =>
      rw [BlockRep.castWire, hw] at heq
      exact hb.parPos_notNeg i (hw.trans (congrArg Wire.input (Wire.input.inj heq)))
    | gate _ =>
      rw [BlockRep.castWire, hw] at heq
      cases heq

private theorem BlockRepInv.mono_depth {m g d d' : ℕ} {p : Program signature (m + m) g}
    {b : BlockRep m g} {f : BitString m → Bool} (hb : BlockRepInv p b d f) (hd : d ≤ d') :
    BlockRepInv p b d' f :=
  { hb with
    lin_depth := fun u => ⟨(hb.lin_depth u).1.trans hd, (hb.lin_depth u).2.trans hd⟩
    par_depth := ⟨hb.par_depth.1.trans (Nat.add_le_add_right hd 1),
      hb.par_depth.2.trans (Nat.add_le_add_right hd 1)⟩ }

/-- A single closed super-block network: extended program together with its output `BlockRep`. -/
private structure DualParityNet (m : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  block : BlockRep m size

/-- Intermediate bundle of `R` sub-blocks sharing one program on `m + m` dual-rail inputs. -/
private structure BlockBundle (m R : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) size
  linNeg : Fin linCount → Wire (m + m) size
  parPos : Fin R → Wire (m + m) size
  parNeg : Fin R → Wire (m + m) size

/-- Global middle threshold layer added when closing a `BlockBundle m R`. -/
private def BlockBundle.midLines {m R : ℕ} (B : BlockBundle m R) :
    Fin (R / 2 + R / 2) → Line signature (m + m) B.size :=
  Fin.append
    (fun j : Fin (R / 2) => ⟨.threshold B.linCount (2 * (B.offset + j.val + 1)), B.linPos⟩)
    (fun j : Fin (R / 2) =>
      ⟨.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)), B.linNeg⟩)

private def BlockBundle.p1 {m R : ℕ} (B : BlockBundle m R) :
    Program signature (m + m) (B.size + (R / 2 + R / 2)) :=
  appendLayer B.program B.midLines

private def BlockBundle.bWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.castAdd (R / 2) j))

private def BlockBundle.nbWire {m R : ℕ} (B : BlockBundle m R) (j : Fin (R / 2)) :
    Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  .gate (Fin.natAdd B.size (Fin.natAdd (R / 2) j))

private def BlockBundle.linPos1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parPos q).castAdd (R / 2 + R / 2)) (Fin.append B.nbWire B.nbWire)

private def BlockBundle.linNeg1 {m R : ℕ} (B : BlockBundle m R) :
    Fin (R + (R / 2 + R / 2)) → Wire (m + m) (B.size + (R / 2 + R / 2)) :=
  Fin.append (fun q => (B.parNeg q).castAdd (R / 2 + R / 2)) (Fin.append B.bWire B.bWire)

private def BlockBundle.topLines {m R : ℕ} (B : BlockBundle m R) :
    Fin 2 → Line signature (m + m) (B.size + (R / 2 + R / 2)) :=
  ![⟨.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1), B.linPos1⟩,
    ⟨.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) + 1 - (2 * (R / 2) + 1)), B.linNeg1⟩]

/-- Close a `BlockBundle m R` into a `DualParityNet m` by adding `2 * (R / 2)` global threshold
gates at depth `≤ d + 1` and `2` top parity gates at depth `≤ d + 2`. -/
private def closeBundle {m R : ℕ} (B : BlockBundle m R) : DualParityNet m where
  size := B.size + (R / 2 + R / 2) + 2
  program := appendLayer B.p1 B.topLines
  block :=
    { linCount := R + (R / 2 + R / 2)
      offset := R / 2
      linPos := fun u => (B.linPos1 u).castAdd 2
      linNeg := fun u => (B.linNeg1 u).castAdd 2
      parPos := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 0)
      parNeg := .gate (Fin.natAdd (B.size + (R / 2 + R / 2)) 1) }

/-- Semantic, depth, and structural invariant for a `BlockBundle m R` at linear depth `d`. -/
private structure BundleInv {m R : ℕ} (B : BlockBundle m R) (d : ℕ)
    (blockPar : BitString m → BitString R) : Prop where
  lin_dual : ∀ (x : BitString m) (u : Fin B.linCount),
    B.program.trace interpretation (AltFormula.literals x) (B.linNeg u) =
      !B.program.trace interpretation (AltFormula.literals x) (B.linPos u)
  par_pos : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parPos q) = blockPar x q
  par_neg : ∀ (x : BitString m) (q : Fin R),
    B.program.trace interpretation (AltFormula.literals x) (B.parNeg q) = !blockPar x q
  lin_weight : ∀ x : BitString m,
    weight (fun u => B.program.trace interpretation (AltFormula.literals x) (B.linPos u)) =
      2 * B.offset + weight (blockPar x)
  lin_depth : ∀ u : Fin B.linCount,
    B.program.wireDepths (B.linPos u) ≤ d ∧ B.program.wireDepths (B.linNeg u) ≤ d
  par_depth : ∀ q : Fin R,
    B.program.wireDepths (B.parPos q) ≤ d + 1 ∧ B.program.wireDepths (B.parNeg q) ≤ d + 1
  no_not : B.program.cost notCost = 0
  offset_bound : 2 * B.offset + R ≤ B.linCount
  thresh_bound : ∀ g, ∃ r j, (B.program.lines g).op = .threshold r j ∧ j ≤ r + 1

private theorem closeBundle_cost {m R : ℕ} (B : BlockBundle m R) (c : Op → ℕ) :
    (closeBundle B).program.cost c =
      B.program.cost c +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (2 * (B.offset + j.val + 1)))) +
      (∑ j : Fin (R / 2), c (.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)))) +
      c (.threshold (R + (R / 2 + R / 2)) (2 * (R / 2) + 1)) +
      c (.threshold (R + (R / 2 + R / 2)) (R + (R / 2 + R / 2) + 1 - (2 * (R / 2) + 1))) := by
  dsimp only [closeBundle, BlockBundle.p1, BlockBundle.midLines, BlockBundle.topLines]
  rw [cost_appendLayer, cost_appendLayer, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem closeBundle_fanIn {m R : ℕ} (B : BlockBundle m R) :
    (closeBundle B).program.cost Op.arity =
      B.program.cost Op.arity + 2 * (R / 2) * B.linCount + 2 * (R + 2 * (R / 2)) := by
  rw [closeBundle_cost]
  simp only [Op.arity, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem closeBundle_size_ge {m R : ℕ} (B : BlockBundle m R) :
    B.size ≤ (closeBundle B).size := by
  dsimp only [closeBundle]
  omega

private theorem closeBundle_extends {m R : ℕ} (B : BlockBundle m R) :
    ProgramExtends (closeBundle_size_ge B) B.program (closeBundle B).program :=
  (ProgramExtends.appendLayer B.program B.midLines).trans
    (ProgramExtends.appendLayer B.p1 B.topLines)

private theorem closeBundle_p1_inv {m R d : ℕ} (B : BlockBundle m R)
    (blockPar : BitString m → BitString R) (hB : BundleInv B d blockPar) :
    (∀ (x : BitString m) (u : Fin (R + (R / 2 + R / 2))),
      B.p1.trace interpretation (AltFormula.literals x) (B.linNeg1 u) =
        !B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u)) ∧
    (∀ x : BitString m,
      weight (fun u => B.p1.trace interpretation (AltFormula.literals x) (B.linPos1 u)) =
        2 * (R / 2) + (parity R (blockPar x)).toNat) ∧
    (∀ u : Fin (R + (R / 2 + R / 2)),
      B.p1.wireDepths (B.linPos1 u) ≤ d + 1 ∧ B.p1.wireDepths (B.linNeg1 u) ≤ d + 1) := by
  let tr x := B.program.trace interpretation (AltFormula.literals x)
  let ev x (l : Line signature (m + m) B.size) := interpretation l.op (tr x ∘ l.wires)
  have hb x j : B.p1.trace interpretation (AltFormula.literals x) (B.bWire j) =
      Cslib.threshold B.linCount (2 * (B.offset + j.val + 1)) (tr x ∘ B.linPos) :=
    (trace_appendLayer_natAdd ..).trans (congrArg (ev x) (Fin.append_left _ _ j))
  have hnb x j : B.p1.trace interpretation (AltFormula.literals x) (B.nbWire j) =
      Cslib.threshold B.linCount (B.linCount + 1 - 2 * (B.offset + j.val + 1)) (tr x ∘ B.linNeg) :=
    (trace_appendLayer_natAdd ..).trans (congrArg (ev x) (Fin.append_right _ _ j))
  refine ⟨fun x => Fin.addCases (fun q => by simp only [BlockBundle.linNeg1, BlockBundle.linPos1,
      BlockBundle.p1, Fin.append_left, trace_appendLayer_castAdd, hB.par_neg, hB.par_pos])
      (fun u => by induction u using Fin.addCases <;> simp only [BlockBundle.linNeg1,
        BlockBundle.linPos1, Fin.append_right, Fin.append_left, hnb, hb, Function.comp_def, tr,
        threshold_dual (hB.lin_dual x), Bool.not_not]),
    fun x => by
      change weight (B.p1.trace interpretation (AltFormula.literals x) ∘ B.linPos1) = _
      rw [BlockBundle.linPos1, Fin.comp_append, Fin.comp_append]
      simp only [Function.comp_def, hnb, tr]
      simpa only [BlockBundle.p1, trace_appendLayer_castAdd, hB.par_pos] using
        weight_linearized_parity (hB.lin_dual x) (hB.lin_weight x),
    Fin.addCases (fun q => by simpa only [BlockBundle.linPos1, BlockBundle.linNeg1, BlockBundle.p1,
      Fin.append_left, wireDepths_appendLayer_castAdd] using hB.par_depth q)
      (fun u => by induction u using Fin.addCases <;> simp only [BlockBundle.linPos1,
        BlockBundle.linNeg1, BlockBundle.p1, BlockBundle.bWire, BlockBundle.nbWire,
        BlockBundle.midLines, Fin.append_right, Fin.append_left, wireDepths_appendLayer_natAdd,
        Line.depth_le_add_one_iff] <;>
        exact ⟨fun a => (hB.lin_depth a).2, fun a => (hB.lin_depth a).1⟩)⟩

private theorem closeBundle_inv {m R d : ℕ} (hR : 1 ≤ R) (B : BlockBundle m R)
    (blockPar : BitString m → BitString R) (hB : BundleInv B d blockPar) :
    BlockRepInv (closeBundle B).program (closeBundle B).block (d + 1)
        (fun x => parity R (blockPar x)) ∧
      (closeBundle B).program.cost notCost = 0 ∧
      ∀ g, ∃ r j, ((closeBundle B).program.lines g).op = .threshold r j ∧ j ≤ r + 1 := by
  obtain ⟨hlin1_dual, hlin1_weight, hlin1_depth⟩ := closeBundle_p1_inv B blockPar hB
  have htc := trace_appendLayer_castAdd B.p1 B.topLines interpretation
  refine ⟨{
    lin_dual := fun x u => by simpa only [closeBundle, htc] using hlin1_dual x u
    lin_weight := fun x => (congrArg weight (funext fun u => htc ..)).trans (hlin1_weight x)
    par_pos := fun x => by
      simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines, Matrix.cons_val_zero,
        interpretation_threshold, Cslib.threshold_apply, hlin1_weight]
      cases parity R (blockPar x) <;> simp
    par_neg := fun x => by
      simp only [closeBundle, trace_appendLayer_natAdd, BlockBundle.topLines, Matrix.cons_val_one,
        Matrix.cons_val_zero, interpretation_threshold, threshold_dual (hlin1_dual x),
        Cslib.threshold_apply, hlin1_weight]
      cases parity R (blockPar x) <;> simp
    lin_depth := fun u => by
      simpa only [closeBundle, wireDepths_appendLayer_castAdd] using hlin1_depth u
    par_depth := by
      simpa only [closeBundle, wireDepths_appendLayer_natAdd, BlockBundle.topLines,
        Matrix.cons_val_zero, Matrix.cons_val_one, Line.depth_le_add_one_iff] using
        ⟨fun a => (hlin1_depth a).1, fun a => (hlin1_depth a).2⟩
    offset_bound := show 2 * (R / 2) + 1 ≤ R + (R / 2 + R / 2) by omega
    parPos_notNeg := fun _ => nofun },
    by simp [closeBundle_cost, hB.no_not, notCost],
    forall_op_appendLayer (P := fun op : Op => ∃ r j, op = .threshold r j ∧ j ≤ r + 1) B.p1
      B.topLines (forall_op_appendLayer B.program B.midLines hB.thresh_bound <| Fin.addCases
        (fun j => ⟨_, _, congrArg Line.op (Fin.append_left ..),
          by linarith [hB.offset_bound, j.isLt, Nat.mul_div_le R 2]⟩)
        (fun j => ⟨_, _, congrArg Line.op (Fin.append_right ..), by omega⟩))
      (fun j => by fin_cases j <;> exact ⟨_, _, rfl, by omega⟩)⟩

/-! ### Bottom-up layered block-grouping network -/

/-- Multi-block layered state: `numBlocks` parity blocks sharing one zero-`NOT` program. -/
private structure LayerState (m : ℕ) where
  size : ℕ
  program : Program signature (m + m) size
  numBlocks : ℕ
  blocks : Fin numBlocks → BlockRep m size

/-- Sum of linear-representation widths across all blocks in a `LayerState`. -/
private def LayerState.totalLinCount {m : ℕ} (S : LayerState m) : ℕ :=
  ∑ q : Fin S.numBlocks, (S.blocks q).linCount

/-- Total-function view of `(S.blocks ·).linCount` padded with `0` outside `Fin S.numBlocks`. -/
private def LayerState.blockLinCountAt {m : ℕ} (S : LayerState m) (i : ℕ) : ℕ :=
  if h : i < S.numBlocks then (S.blocks ⟨i, h⟩).linCount else 0

private theorem sum_range_blockLinCountAt {m : ℕ} (S : LayerState m) :
    ∑ i ∈ range S.numBlocks, S.blockLinCountAt i = S.totalLinCount := by
  rw [LayerState.totalLinCount, ← Fin.sum_univ_eq_sum_range S.blockLinCountAt]
  exact sum_congr rfl fun q _ => by simp only [LayerState.blockLinCountAt, q.isLt, ↓reduceDIte]

/-- Extract the single-output parity circuit from a `LayerState` with at least one block. -/
private def LayerState.toParityCircuit {m : ℕ} (S : LayerState m) (h : 0 < S.numBlocks) :
    Circuit signature (m + m) 1 :=
  ⟨S.program, fun _ => (S.blocks ⟨0, h⟩).parPos⟩

/-- Invariant for a `LayerState m` at linear depth `d` computing `blockPar`. -/
private structure LayerInv {m : ℕ} (S : LayerState m) (d : ℕ)
    (blockPar : BitString m → BitString S.numBlocks) : Prop where
  blocks : ∀ q : Fin S.numBlocks, BlockRepInv S.program (S.blocks q) d (fun x => blockPar x q)
  no_not : S.program.cost notCost = 0
  thresh_bound : ∀ g, ∃ r j, (S.program.lines g).op = .threshold r j ∧ j ≤ r + 1

private theorem LayerInv.mono_depth {m d d' : ℕ} {S : LayerState m}
    {blockPar : BitString m → BitString S.numBlocks} (h : LayerInv S d blockPar) (hd : d ≤ d') :
    LayerInv S d' blockPar :=
  ⟨fun q => (h.blocks q).mono_depth hd, h.no_not, h.thresh_bound⟩

/-- Stage-0 `LayerState m`: each of the `m` dual-rail input bits is a trivial size-1 block. -/
private def inputLayerState (m : ℕ) : LayerState m where
  size := 0
  program := .empty
  numBlocks := m
  blocks i :=
    { linCount := 1
      offset := 0
      linPos := fun _ => .input (Fin.castAdd m i)
      linNeg := fun _ => .input (Fin.natAdd m i)
      parPos := .input (Fin.castAdd m i)
      parNeg := .input (Fin.natAdd m i) }

private theorem inputLayerState_inv (m : ℕ) :
    LayerInv (inputLayerState m) 0 (fun x => x) where
  blocks q :=
    { lin_dual := fun x _ =>
        (Fin.append_right x (fun i => !x i) q).trans
          (congrArg (!·) (Fin.append_left x (fun i => !x i) q).symm)
      lin_weight := fun x => by
        change weight (fun _ : Fin 1 => AltFormula.literals x (Fin.castAdd m q)) =
          2 * 0 + (x q).toNat
        simp only [weight_eq_sum_toNat, Fin.sum_univ_one, AltFormula.literals, Nat.mul_zero,
          Nat.zero_add]
        exact congrArg Bool.toNat (Fin.append_left x (fun i => !x i) q)
      par_pos := fun x => Fin.append_left x (fun i => !x i) q
      par_neg := fun x => Fin.append_right x (fun i => !x i) q
      lin_depth := fun _ => ⟨le_rfl, le_rfl⟩
      par_depth := ⟨Nat.zero_le 1, Nat.zero_le 1⟩
      offset_bound := le_rfl
      parPos_notNeg := fun i h => by
        have hq : q.val < m := q.isLt
        have hval := congrArg Fin.val (Wire.input.inj h)
        change q.val = m + i.val at hval
        omega }
  no_not := rfl
  thresh_bound g := g.elim0

/-- Program-independent wire data for building a `BlockBundle m k` on an existing program of size
`g`. -/
private structure BundleWires (m g k : ℕ) where
  linCount : ℕ
  offset : ℕ
  linPos : Fin linCount → Wire (m + m) g
  linNeg : Fin linCount → Wire (m + m) g
  parPos : Fin k → Wire (m + m) g
  parNeg : Fin k → Wire (m + m) g

private def BundleWires.toBundle {m g k : ℕ} (p : Program signature (m + m) g)
    (W : BundleWires m g k) : BlockBundle m k where
  size := g
  program := p
  linCount := W.linCount
  offset := W.offset
  linPos := W.linPos
  linNeg := W.linNeg
  parPos := W.parPos
  parNeg := W.parNeg

private def emptyWires (m g : ℕ) : BundleWires m g 0 where
  linCount := 0
  offset := 0
  linPos := Fin.elim0
  linNeg := Fin.elim0
  parPos := Fin.elim0
  parNeg := Fin.elim0

private def addBlockWires {m g k : ℕ} (W : BundleWires m g k) (b : BlockRep m g) :
    BundleWires m g (k + 1) where
  linCount := W.linCount + b.linCount
  offset := W.offset + b.offset
  linPos := Fin.append W.linPos b.linPos
  linNeg := Fin.append W.linNeg b.linNeg
  parPos := Fin.snoc W.parPos b.parPos
  parNeg := Fin.snoc W.parNeg b.parNeg

/-- Extract `k` contiguous blocks `[start, start + k)` from `S` into a `BundleWires m g k` lifted
via `BlockRep.castWire hsize`. -/
private def extractWires {m g : ℕ} (S : LayerState m) (hsize : S.size ≤ g) (start : ℕ) :
    (k : ℕ) → start + k ≤ S.numBlocks → BundleWires m g k
  | 0, _ => emptyWires m g
  | k + 1, hk =>
      addBlockWires (extractWires S hsize start k (by omega))
        ((S.blocks ⟨start + k, by omega⟩).castWire hsize)

private theorem extractWires_linCount {m g : ℕ} (S : LayerState m) (hsize : S.size ≤ g)
    (start : ℕ) : ∀ (k : ℕ) (hk : start + k ≤ S.numBlocks),
      (extractWires S hsize start k hk).linCount =
        ∑ j ∈ range k, S.blockLinCountAt (start + j)
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [extractWires, addBlockWires, BlockRep.castWire]
      rw [extractWires_linCount S hsize start k (by omega), sum_range_succ,
        LayerState.blockLinCountAt, dite_eq_left (by omega : start + k < S.numBlocks)]

private theorem addBlockWires_inv {m g k d : ℕ} (p : Program signature (m + m) g)
    (W : BundleWires m g k) (blockPar : BitString m → BitString k)
    (hW : BundleInv (W.toBundle p) d blockPar) (b : BlockRep m g) (f : BitString m → Bool)
    (hb : BlockRepInv p b d f) :
    BundleInv ((addBlockWires W b).toBundle p) d (fun x => Fin.snoc (blockPar x) (f x)) where
  lin_dual x u := by
    induction u using Fin.addCases with
    | left u =>
      simp only [BundleWires.toBundle, addBlockWires, Fin.append_left]
      exact hW.lin_dual x u
    | right u =>
      simp only [BundleWires.toBundle, addBlockWires, Fin.append_right]
      exact hb.lin_dual x u
  par_pos x q := by
    induction q using Fin.lastCases with
    | last => simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_last] using hb.par_pos x
    | cast q =>
      simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_castSucc] using hW.par_pos x q
  par_neg x q := by
    induction q using Fin.lastCases with
    | last => simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_last] using hb.par_neg x
    | cast q =>
      simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_castSucc] using hW.par_neg x q
  lin_weight x := by
    change weight (fun u : Fin (W.linCount + b.linCount) =>
      p.trace interpretation (AltFormula.literals x) (Fin.append W.linPos b.linPos u)) =
      2 * (W.offset + b.offset) + weight (Fin.snoc (blockPar x) (f x))
    rw [weight_eq_sum_toNat, Fin.sum_univ_add (a := W.linCount) (b := b.linCount)]
    simp only [Fin.append_left, Fin.append_right, ← weight_eq_sum_toNat, hb.lin_weight, weight_snoc]
    have hWw : weight (fun u => p.trace interpretation (AltFormula.literals x) (W.linPos u)) =
        2 * W.offset + weight (blockPar x) := hW.lin_weight x
    omega
  lin_depth u := by
    induction u using Fin.addCases with
    | left u =>
      simp only [BundleWires.toBundle, addBlockWires, Fin.append_left]
      exact hW.lin_depth u
    | right u =>
      simp only [BundleWires.toBundle, addBlockWires, Fin.append_right]
      exact hb.lin_depth u
  par_depth q := by
    induction q using Fin.lastCases with
    | last => simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_last] using hb.par_depth
    | cast q =>
      simpa only [BundleWires.toBundle, addBlockWires, Fin.snoc_castSucc] using hW.par_depth q
  no_not := hW.no_not
  offset_bound := by
    have hWo : 2 * W.offset + k ≤ W.linCount := hW.offset_bound
    have hbo := hb.offset_bound
    dsimp only [BundleWires.toBundle, addBlockWires]
    omega
  thresh_bound := hW.thresh_bound

private theorem extractWires_inv {m g d : ℕ} (S : LayerState m) (p : Program signature (m + m) g)
    (hsize : S.size ≤ g) (hext : ProgramExtends hsize S.program p)
    (hnot : p.cost notCost = 0)
    (hthresh : ∀ idx, ∃ r j, (p.lines idx).op = .threshold r j ∧ j ≤ r + 1)
    (blockPar : BitString m → BitString S.numBlocks) (hS : LayerInv S d blockPar) (start : ℕ) :
    ∀ (k : ℕ) (hk : start + k ≤ S.numBlocks),
      BundleInv ((extractWires S hsize start k hk).toBundle p) d
        (fun x j => blockPar x ⟨start + j.val, by omega⟩)
  | 0, _ =>
      { lin_dual := fun _ u => u.elim0
        par_pos := fun _ q => q.elim0
        par_neg := fun _ q => q.elim0
        lin_weight := fun _ => by
          dsimp only [BundleWires.toBundle, extractWires, emptyWires]
          rw [Nat.mul_zero, Nat.zero_add]
          exact congrArg weight (funext fun u => u.elim0)
        lin_depth := fun u => u.elim0
        par_depth := fun q => q.elim0
        no_not := hnot
        offset_bound := le_rfl
        thresh_bound := hthresh }
  | k + 1, hk => by
      have hrec := extractWires_inv S p hsize hext hnot hthresh blockPar hS start k (by omega)
      have hstep := addBlockWires_inv p (extractWires S hsize start k (by omega)) _ hrec _ _
        ((hS.blocks ⟨start + k, by omega⟩).castWire hext)
      dsimp only [extractWires]
      convert hstep using 1
      funext x j
      induction j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> rfl

/-- Append one closed super-block `N` onto an accumulating `LayerState m`. -/
private def snocNet {m : ℕ} (A : LayerState m) (N : DualParityNet m)
    (hsz : A.size ≤ N.size) : LayerState m where
  size := N.size
  program := N.program
  numBlocks := A.numBlocks + 1
  blocks := Fin.lastCases N.block (fun q => (A.blocks q).castWire hsz)

private theorem totalLinCount_snocNet {m : ℕ} (A : LayerState m) (N : DualParityNet m)
    (hsz : A.size ≤ N.size) :
    (snocNet A N hsz).totalLinCount = A.totalLinCount + N.block.linCount := by
  unfold LayerState.totalLinCount snocNet
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, BlockRep.castWire]

private theorem snocNet_inv {m d : ℕ} (A : LayerState m) (N : DualParityNet m)
    (hsz : A.size ≤ N.size) (hext : ProgramExtends hsz A.program N.program)
    (blockPar : BitString m → BitString A.numBlocks) (f : BitString m → Bool)
    (hA : LayerInv A (d + 1) blockPar)
    (hNb : BlockRepInv N.program N.block (d + 1) f)
    (hNnot : N.program.cost notCost = 0)
    (hNth : ∀ g, ∃ r j, (N.program.lines g).op = .threshold r j ∧ j ≤ r + 1) :
    LayerInv (snocNet A N hsz) (d + 1) (fun x => Fin.lastCases (f x) (blockPar x)) :=
  ⟨Fin.lastCases (by simpa only [snocNet, Fin.lastCases_last] using hNb)
    (fun q => by simpa only [snocNet, Fin.lastCases_castSucc] using (hA.blocks q).castWire hext),
    hNnot, hNth⟩

/-- Accumulator carrying a growing `LayerState m` whose program extends `S.program`. -/
private structure LayerAcc {m : ℕ} (S : LayerState m) where
  state : LayerState m
  size_ge : S.size ≤ state.size

/-- Build the first `k` super-blocks of width `r` from `S` in one shared program. -/
private def groupLayerPrefix {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    (k : ℕ) → k ≤ S.numBlocks ⌈/⌉ r → LayerAcc S
  | 0, _ => ⟨⟨S.size, S.program, 0, Fin.elim0⟩, le_rfl⟩
  | k + 1, hk =>
      let A := groupLayerPrefix S r hr k (by omega)
      let s := blockSizeAt S.numBlocks r k
      let B := (extractWires S A.size_ge (k * r) s
        (mul_add_blockSizeAt_le hr (by omega))).toBundle A.state.program
      ⟨snocNet A.state (closeBundle B) (closeBundle_size_ge B),
        A.size_ge.trans (closeBundle_size_ge B)⟩

private theorem groupLayerPrefix_numBlocks {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r), (groupLayerPrefix S r hr k hk).state.numBlocks = k
  | 0, _ => rfl
  | k + 1, hk => congrArg (· + 1) (groupLayerPrefix_numBlocks S r hr k (by omega))

private theorem groupLayerPrefix_extends {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r),
      ProgramExtends (groupLayerPrefix S r hr k hk).size_ge
        S.program (groupLayerPrefix S r hr k hk).state.program
  | 0, _ => ProgramExtends.refl S.program
  | k + 1, hk => by
      let A := groupLayerPrefix S r hr k (by omega)
      let B := (extractWires S A.size_ge (k * r) (blockSizeAt S.numBlocks r k)
        (mul_add_blockSizeAt_le hr (by omega))).toBundle A.state.program
      exact (groupLayerPrefix_extends S r hr k (by omega)).trans (closeBundle_extends B)

private theorem groupLayerPrefix_size {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r),
      (groupLayerPrefix S r hr k hk).state.size =
        S.size + ∑ q ∈ range k, (2 * (blockSizeAt S.numBlocks r q / 2) + 2)
  | 0, _ => by simp [groupLayerPrefix]
  | k + 1, hk => by
      dsimp only [groupLayerPrefix, snocNet, closeBundle, BundleWires.toBundle]
      rw [groupLayerPrefix_size S r hr k (by omega), sum_range_succ]
      omega

private theorem groupLayerPrefix_totalLinCount {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r),
      (groupLayerPrefix S r hr k hk).state.totalLinCount =
        ∑ q ∈ range k, (blockSizeAt S.numBlocks r q + 2 * (blockSizeAt S.numBlocks r q / 2))
  | 0, _ => by simp [groupLayerPrefix, LayerState.totalLinCount]
  | k + 1, hk => by
      refine (totalLinCount_snocNet _ _ _).trans ?_
      rw [groupLayerPrefix_totalLinCount S r hr k (by omega), sum_range_succ]
      dsimp only [closeBundle]
      omega

private theorem groupLayerPrefix_fanIn {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r),
      (groupLayerPrefix S r hr k hk).state.program.cost Op.arity =
        S.program.cost Op.arity +
          ∑ q ∈ range k,
            (2 * (blockSizeAt S.numBlocks r q / 2) *
                (∑ j ∈ range (blockSizeAt S.numBlocks r q), S.blockLinCountAt (q * r + j)) +
              2 * (blockSizeAt S.numBlocks r q + 2 * (blockSizeAt S.numBlocks r q / 2)))
  | 0, _ => by simp [groupLayerPrefix]
  | k + 1, hk => by
      dsimp only [groupLayerPrefix, snocNet]
      rw [closeBundle_fanIn]
      dsimp only [BundleWires.toBundle]
      rw [groupLayerPrefix_fanIn S r hr k (by omega), extractWires_linCount, sum_range_succ]
      ring

private theorem groupLayerPrefix_inv {m d : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r)
    (blockPar : BitString m → BitString S.numBlocks) (hS : LayerInv S d blockPar) :
    ∀ (k : ℕ) (hk : k ≤ S.numBlocks ⌈/⌉ r),
      LayerInv (groupLayerPrefix S r hr k hk).state (d + 1)
        (fun x q => parity (blockSizeAt S.numBlocks r q.val) fun j =>
          blockPar x ⟨q.val * r + j.val, block_index_lt j.isLt⟩)
  | 0, _ => ⟨fun q => q.elim0, hS.no_not, hS.thresh_bound⟩
  | k + 1, hk => by
      let A := groupLayerPrefix S r hr k (by omega)
      have hs := mul_add_blockSizeAt_le hr (by omega : k < S.numBlocks ⌈/⌉ r)
      let B := (extractWires S A.size_ge (k * r) _ hs).toBundle A.state.program
      have hrec := groupLayerPrefix_inv S r hr blockPar hS k (by omega)
      obtain ⟨hNb, hNnot, hNth⟩ := closeBundle_inv (blockSizeAt_pos hr (by omega)) B _
        (extractWires_inv S A.state.program A.size_ge
          (groupLayerPrefix_extends S r hr k (by omega)) hrec.no_not hrec.thresh_bound
          blockPar hS (k * r) _ hs)
      let g i x := parity (blockSizeAt S.numBlocks r i) fun j =>
        blockPar x ⟨i * r + j.val, block_index_lt j.isLt⟩
      have hfun : (fun x (q : Fin (A.state.numBlocks + 1)) => g q.val x) =
          fun x => Fin.lastCases (g k x) (fun q : Fin A.state.numBlocks => g q.val x) :=
        funext fun x => funext <| Fin.lastCases
          (by simpa only [Fin.lastCases_last, Fin.val_last] using
            congrFun (congrArg g (groupLayerPrefix_numBlocks S r hr k (by omega))) x)
          (fun _ => by simp only [Fin.lastCases_castSucc, Fin.val_castSucc])
      exact hfun.symm ▸ snocNet_inv A.state (closeBundle B) (closeBundle_size_ge B)
        (closeBundle_extends B) _ _ hrec hNb hNnot hNth

/-- Active grouping stage partitioning `S.numBlocks` blocks into `S.numBlocks ⌈/⌉ r`
super-blocks. -/
private def groupLayerActive {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) : LayerState m :=
  (groupLayerPrefix S r hr (S.numBlocks ⌈/⌉ r) le_rfl).state

/-- One grouping stage with early termination when `S.numBlocks ≤ 1`. -/
private def groupLayer {m : ℕ} (S : LayerState m) (r : ℕ) : LayerState m :=
  if S.numBlocks ≤ 1 then S else groupLayerActive S (max 1 r) (le_max_left 1 r)

private theorem groupLayerActive_size_le {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    (groupLayerActive S r hr).size ≤ S.size + S.numBlocks + 2 * (S.numBlocks ⌈/⌉ r) := by
  rw [groupLayerActive, groupLayerPrefix_size]
  have hsum : ∑ q ∈ range (S.numBlocks ⌈/⌉ r), blockSizeAt S.numBlocks r q = S.numBlocks := by
    simpa only [sum_const, card_range, smul_eq_mul, mul_one] using
      sum_range_blockSizeAt_full (m := S.numBlocks) (b := r) hr (fun _ => (1 : ℕ))
  have hle : ∑ q ∈ range (S.numBlocks ⌈/⌉ r), (2 * (blockSizeAt S.numBlocks r q / 2) + 2) ≤
      S.numBlocks + 2 * (S.numBlocks ⌈/⌉ r) := by
    calc _ ≤ ∑ q ∈ range (S.numBlocks ⌈/⌉ r), (blockSizeAt S.numBlocks r q + 2) :=
          sum_le_sum fun q _ => by omega
      _ = (∑ q ∈ range (S.numBlocks ⌈/⌉ r), blockSizeAt S.numBlocks r q) +
            ∑ _q ∈ range (S.numBlocks ⌈/⌉ r), 2 := sum_add_distrib
      _ = S.numBlocks + 2 * (S.numBlocks ⌈/⌉ r) := by
          rw [hsum, sum_const, card_range, smul_eq_mul, Nat.mul_comm]
  omega

private theorem groupLayerActive_totalLinCount_le {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    (groupLayerActive S r hr).totalLinCount ≤ 2 * S.numBlocks := by
  rw [groupLayerActive, groupLayerPrefix_totalLinCount]
  have hsum : ∑ q ∈ range (S.numBlocks ⌈/⌉ r), blockSizeAt S.numBlocks r q = S.numBlocks := by
    simpa only [sum_const, card_range, smul_eq_mul, mul_one] using
      sum_range_blockSizeAt_full (m := S.numBlocks) (b := r) hr (fun _ => (1 : ℕ))
  calc _ ≤ ∑ q ∈ range (S.numBlocks ⌈/⌉ r), 2 * blockSizeAt S.numBlocks r q :=
        sum_le_sum fun q _ => by omega
    _ = 2 * S.numBlocks := by rw [← mul_sum, hsum]

private theorem groupLayerActive_fanIn_le {m : ℕ} (S : LayerState m) (r : ℕ) (hr : 1 ≤ r) :
    (groupLayerActive S r hr).program.cost Op.arity ≤
      S.program.cost Op.arity + r * S.totalLinCount + 4 * S.numBlocks := by
  rw [groupLayerActive, groupLayerPrefix_fanIn, sum_add_distrib]
  have hsum_s : ∑ q ∈ range (S.numBlocks ⌈/⌉ r), blockSizeAt S.numBlocks r q = S.numBlocks := by
    simpa only [sum_const, card_range, smul_eq_mul, mul_one] using
      sum_range_blockSizeAt_full (m := S.numBlocks) (b := r) hr (fun _ => (1 : ℕ))
  have h1 : ∑ q ∈ range (S.numBlocks ⌈/⌉ r),
      2 * (blockSizeAt S.numBlocks r q / 2) *
        ∑ j ∈ range (blockSizeAt S.numBlocks r q), S.blockLinCountAt (q * r + j) ≤
      r * S.totalLinCount := by
    calc _ ≤ ∑ q ∈ range (S.numBlocks ⌈/⌉ r),
          r * ∑ j ∈ range (blockSizeAt S.numBlocks r q), S.blockLinCountAt (q * r + j) :=
          sum_le_sum fun q _ => Nat.mul_le_mul_right _
            ((Nat.mul_div_le _ 2).trans (min_le_left _ _))
      _ = r * S.totalLinCount := by
          rw [← mul_sum, sum_range_blockSizeAt_full hr S.blockLinCountAt, sum_range_blockLinCountAt]
  have h2 : ∑ q ∈ range (S.numBlocks ⌈/⌉ r),
      2 * (blockSizeAt S.numBlocks r q + 2 * (blockSizeAt S.numBlocks r q / 2)) ≤
      4 * S.numBlocks := by
    calc _ ≤ ∑ q ∈ range (S.numBlocks ⌈/⌉ r), 4 * blockSizeAt S.numBlocks r q :=
          sum_le_sum fun q _ => by omega
      _ = 4 * S.numBlocks := by rw [← mul_sum, hsum_s]
  omega

/-- Run `k` bottom-up grouping stages starting from `inputLayerState m` with width schedule `r`. -/
private def runLayers (r : ℕ → ℕ) (m : ℕ) : ℕ → LayerState m
  | 0 => inputLayerState m
  | k + 1 => groupLayer (runLayers r m k) (r k)

private theorem runLayers_numBlocks (r : ℕ → ℕ) (hr : ∀ j, 1 ≤ r j) (m : ℕ) :
    ∀ k, (runLayers r m k).numBlocks = m ⌈/⌉ ∏ j ∈ range k, r j
  | 0 => by simp [runLayers, inputLayerState]
  | k + 1 => by
      have ih := runLayers_numBlocks r hr m k
      have hP : 0 < ∏ j ∈ range k, r j := Finset.prod_pos fun j _ => hr j
      by_cases h1 : (runLayers r m k).numBlocks ≤ 1
      · rw [runLayers, groupLayer, ite_eq_left h1, prod_range_succ,
          ← Nat.ceilDiv_ceilDiv hP (hr k), ← ih]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
        · simp [h0]
        · rw [h1', ceilDiv_eq_one_of_le le_rfl (hr k)]
      · rw [runLayers, groupLayer, ite_eq_right h1, groupLayerActive, groupLayerPrefix_numBlocks,
          max_eq_right (hr k), ih, prod_range_succ, Nat.ceilDiv_ceilDiv hP (hr k)]

private theorem runLayers_inv (r : ℕ → ℕ) (hr : ∀ j, 1 ≤ r j) (m : ℕ) :
    ∀ k, ∃ blockPar : BitString m → BitString (runLayers r m k).numBlocks,
      LayerInv (runLayers r m k) k blockPar ∧
        ∀ x : BitString m, parity (runLayers r m k).numBlocks (blockPar x) = parity m x
  | 0 => ⟨fun x => x, inputLayerState_inv m, fun _ => rfl⟩
  | k + 1 => by
      obtain ⟨blockPar, hinv, hpar⟩ := runLayers_inv r hr m k
      by_cases h1 : (runLayers r m k).numBlocks ≤ 1
      · rw [runLayers, groupLayer, ite_eq_left h1]
        exact ⟨blockPar, hinv.mono_depth (Nat.le_succ k), hpar⟩
      · rw [runLayers, groupLayer, ite_eq_right h1, groupLayerActive]
        refine ⟨_, groupLayerPrefix_inv _ _ _ blockPar hinv _ le_rfl, fun x => ?_⟩
        have hnb := groupLayerPrefix_numBlocks (runLayers r m k) (max 1 (r k))
          (le_max_left 1 (r k)) ((runLayers r m k).numBlocks ⌈/⌉ max 1 (r k)) le_rfl
        rw [← hpar x, parity_eq_parity_blocks (le_max_left 1 (r k)) (blockPar x)]
        have heq : ∀ (a b : ℕ) (h : a = b) (f : BitString b),
            parity a (fun q => f (q.cast h)) = parity b f := by
          intro a b h f
          subst h
          rfl
        let f : BitString ((runLayers r m k).numBlocks ⌈/⌉ max 1 (r k)) :=
          fun q => parity (blockSizeAt (runLayers r m k).numBlocks (max 1 (r k)) q.val) fun j =>
            blockPar x ⟨q.val * max 1 (r k) + j.val, block_index_lt j.isLt⟩
        exact heq _ _ hnb f

private theorem runLayers_size_le (r : ℕ → ℕ) (hr : ∀ j, 3 ≤ r j) (m : ℕ) :
    ∀ k, (runLayers r m k).size + 4 * (runLayers r m k).numBlocks ≤ 4 * m
  | 0 => by simp [runLayers, inputLayerState]
  | k + 1 => by
      have ih := runLayers_size_le r hr m k
      by_cases h1 : (runLayers r m k).numBlocks ≤ 1
      · simp only [runLayers, groupLayer, ite_eq_left h1]
        exact ih
      · simp only [runLayers, groupLayer, ite_eq_right h1]
        have hsz := groupLayerActive_size_le (runLayers r m k) (max 1 (r k)) (le_max_left 1 (r k))
        have hnb : (groupLayerActive (runLayers r m k) (max 1 (r k))
            (le_max_left 1 (r k))).numBlocks = (runLayers r m k).numBlocks ⌈/⌉ max 1 (r k) :=
          groupLayerPrefix_numBlocks ..
        have hdiv := two_mul_ceilDiv_le (by omega : 2 ≤ (runLayers r m k).numBlocks)
          (le_trans (hr k) (le_max_right 1 (r k)))
        omega

private theorem runLayers_active_succ_bounds (r : ℕ → ℕ) (m k : ℕ)
    (h2 : 2 ≤ (runLayers r m (k + 1)).numBlocks) :
    2 ≤ (runLayers r m k).numBlocks ∧
      (runLayers r m (k + 1)).totalLinCount ≤ 2 * (runLayers r m k).numBlocks := by
  by_cases h1 : (runLayers r m k).numBlocks ≤ 1
  · simp only [runLayers, groupLayer, ite_eq_left h1] at h2
    omega
  · simp only [runLayers, groupLayer, ite_eq_right h1]
    exact ⟨by omega, groupLayerActive_totalLinCount_le ..⟩

private theorem runLayers_fanIn_potential_le (r : ℕ → ℕ) (hr : ∀ j, 3 ≤ r j) (m : ℕ) :
    ∀ k, (runLayers r m k).program.cost Op.arity + 8 * (runLayers r m k).numBlocks ≤
      8 * m + ∑ j ∈ range k,
        if 2 ≤ (runLayers r m j).numBlocks then r j * (runLayers r m j).totalLinCount else 0
  | 0 => by simp [runLayers, inputLayerState]
  | k + 1 => by
      have ih := runLayers_fanIn_potential_le r hr m k
      rw [sum_range_succ]
      by_cases h1 : (runLayers r m k).numBlocks ≤ 1
      · have hnot2 : ¬ 2 ≤ (runLayers r m k).numBlocks := by omega
        rw [runLayers, groupLayer, ite_eq_left h1, ite_eq_right hnot2, add_zero]
        exact ih
      · have h2 : 2 ≤ (runLayers r m k).numBlocks := by omega
        rw [runLayers, groupLayer, ite_eq_right h1, ite_eq_left h2]
        have hmax : max 1 (r k) = r k := max_eq_right (le_trans (by decide : 1 ≤ 3) (hr k))
        have hfan := groupLayerActive_fanIn_le (runLayers r m k) (max 1 (r k)) (le_max_left 1 (r k))
        have hnb : (groupLayerActive (runLayers r m k) (max 1 (r k))
            (le_max_left 1 (r k))).numBlocks = (runLayers r m k).numBlocks ⌈/⌉ max 1 (r k) :=
          groupLayerPrefix_numBlocks ..
        have hdiv := two_mul_ceilDiv_le h2 (le_trans (hr k) (le_max_right 1 (r k)))
        have hmul : max 1 (r k) * (runLayers r m k).totalLinCount =
            r k * (runLayers r m k).totalLinCount := by rw [hmax]
        omega

/-! ### Geometrically damped Fibonacci width schedule -/

/-- Excess wire exponent `ε_D = 1 / (F_{D+1} - 1)`. -/
private noncomputable def fibEps (D : ℕ) : ℝ :=
  1 / ((Nat.fib (D + 1) : ℝ) - 1)

/-- Scale parameter `α = 8 * m ^ (1 / (F_{D+1} - 1))`. -/
private noncomputable def fibScale (D m : ℕ) : ℝ :=
  8 * (m : ℝ) ^ fibEps D

/-- Real target width `ρ_k = α ^ F_{k+1} / 2 ^ (F_{k+2} - 1)` for stage `k`. -/
private noncomputable def fibRho (D m k : ℕ) : ℝ :=
  fibScale D m ^ Nat.fib (k + 1) / (2 : ℝ) ^ (Nat.fib (k + 2) - 1)

/-- Integer stage-`k` block width `r_k = ⌈ρ_k⌉₊`. -/
private noncomputable def fibWidth (D m k : ℕ) : ℕ :=
  ⌈fibRho D m k⌉₊

private theorem fibEps_nonneg {D : ℕ} (hD : 2 ≤ D) : 0 ≤ fibEps D :=
  div_nonneg zero_le_one (fib_sub_one_pos (by omega)).le

private theorem eight_le_fibScale {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    (8 : ℝ) ≤ fibScale D m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ fibEps D :=
    Real.one_le_rpow (by exact_mod_cast hm) (fibEps_nonneg hD)
  dsimp only [fibScale]
  linarith

private theorem four_le_fibRho {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (k : ℕ) :
    (4 : ℝ) ≤ fibRho D m k := by
  have hα : (8 : ℝ) ≤ fibScale D m := eight_le_fibScale hD hm
  have hf1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
  have hf2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (Nat.succ_pos (k + 1))
  have hle : Nat.fib (k + 2) ≤ 2 * Nat.fib (k + 1) := fib_add_two_le_two_mul k
  have h2pow : (4 : ℝ) * (2 : ℝ) ^ (Nat.fib (k + 2) - 1) ≤ (8 : ℝ) ^ Nat.fib (k + 1) := by
    calc (4 : ℝ) * (2 : ℝ) ^ (Nat.fib (k + 2) - 1)
        = (2 : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (Nat.fib (k + 2) - 1)) := by ring
      _ = (2 : ℝ) * (2 : ℝ) ^ Nat.fib (k + 2) := by
          rw [← pow_succ', show Nat.fib (k + 2) - 1 + 1 = Nat.fib (k + 2) by omega]
      _ ≤ (2 : ℝ) ^ Nat.fib (k + 1) * (2 : ℝ) ^ (2 * Nat.fib (k + 1)) :=
          mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ (by norm_num) hle) (by positivity) (by positivity)
      _ = (8 : ℝ) ^ Nat.fib (k + 1) := by
          rw [pow_mul, ← mul_pow]
          norm_num
  rw [fibRho, le_div_iff₀ (by positivity)]
  exact h2pow.trans (pow_le_pow_left₀ (by norm_num) hα _)

private theorem fibWidth_bounds {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (k : ℕ) :
    4 ≤ fibWidth D m k ∧ fibRho D m k ≤ (fibWidth D m k : ℝ) ∧
      (fibWidth D m k : ℝ) ≤ (5 / 4 : ℝ) * fibRho D m k := by
  have h4 := four_le_fibRho hD hm k
  have hle : fibRho D m k ≤ (fibWidth D m k : ℝ) := Nat.le_ceil (fibRho D m k)
  have hlt : (fibWidth D m k : ℝ) < fibRho D m k + 1 :=
    Nat.ceil_lt_add_one (show (0 : ℝ) ≤ fibRho D m k by linarith)
  refine ⟨by exact_mod_cast h4.trans hle, hle, by linarith⟩

private theorem prod_range_fibRho {D m : ℕ} (n : ℕ) :
    ∏ j ∈ range n, fibRho D m j =
      fibScale D m ^ (Nat.fib (n + 2) - 1) / (2 : ℝ) ^ (Nat.fib (n + 3) - 2 - n) := by
  have hsum : ∑ j ∈ range n, Nat.fib (j + 1) = Nat.fib (n + 2) - 1 := by
    have h : Nat.fib (n + 2) = (∑ k ∈ range (n + 1), Nat.fib k) + 1 :=
      Nat.fib_succ_eq_succ_sum (n + 1)
    rw [sum_range_succ', Nat.fib_zero, add_zero] at h
    omega
  simp only [fibRho, prod_div_distrib, prod_pow_eq_pow_sum, hsum, sum_range_fib_add_two_sub_one]

private theorem fibRho_succ_div_prod {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (j : ℕ) :
    fibRho D m (j + 1) / (∏ i ∈ range j, fibRho D m i) = fibScale D m / (2 : ℝ) ^ (j + 1) := by
  have hα : (0 : ℝ) < fibScale D m := by linarith [eight_le_fibScale hD hm]
  have hf1 : 1 ≤ Nat.fib (j + 2) := Nat.fib_pos.mpr (Nat.succ_pos (j + 1))
  have hf3 : j + 2 ≤ Nat.fib (j + 3) := add_two_le_fib_add_three j
  rw [prod_range_fibRho, fibRho, div_div_div_eq, div_eq_div_iff (by positivity) (by positivity)]
  have h1 : fibScale D m ^ Nat.fib (j + 2) =
      fibScale D m * fibScale D m ^ (Nat.fib (j + 2) - 1) := by
    rw [← pow_succ', show Nat.fib (j + 2) - 1 + 1 = Nat.fib (j + 2) by omega]
  have h2 : (2 : ℝ) ^ (Nat.fib (j + 3) - 1) =
      (2 : ℝ) ^ (Nat.fib (j + 3) - 2 - j) * (2 : ℝ) ^ (j + 1) := by
    rw [← pow_add, show Nat.fib (j + 3) - 2 - j + (j + 1) = Nat.fib (j + 3) - 1 by omega]
  rw [h1, h2]
  ring

private theorem le_prod_range_fibWidth {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    m ≤ ∏ j ∈ range (D - 1), fibWidth D m j := by
  have hfib1 : 1 ≤ Nat.fib (D + 1) := Nat.fib_pos.mpr (Nat.succ_pos D)
  have hfib_pos := fib_sub_one_pos (n := D + 1) (by omega)
  have hα_pow : fibScale D m ^ (Nat.fib (D + 1) - 1) =
      (8 : ℝ) ^ (Nat.fib (D + 1) - 1) * (m : ℝ) := by
    rw [fibScale, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ fibEps D),
      ← Real.rpow_mul (Nat.cast_nonneg m), fibEps, Nat.cast_sub hfib1, Nat.cast_one,
      one_div_mul_cancel hfib_pos.ne', Real.rpow_one]
  have hexp : Nat.fib (D + 2) - 2 - (D - 1) ≤ 3 * (Nat.fib (D + 1) - 1) := by
    have := fib_add_two_le_two_mul D
    have : 2 ≤ Nat.fib (D + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
    omega
  have h2le : (2 : ℝ) ^ (Nat.fib (D + 2) - 2 - (D - 1)) ≤ (8 : ℝ) ^ (Nat.fib (D + 1) - 1) := by
    calc (2 : ℝ) ^ (Nat.fib (D + 2) - 2 - (D - 1))
        ≤ (2 : ℝ) ^ (3 * (Nat.fib (D + 1) - 1)) := pow_le_pow_right₀ (by norm_num) hexp
      _ = (8 : ℝ) ^ (Nat.fib (D + 1) - 1) := by
          rw [pow_mul]
          norm_num
  have hreal : (m : ℝ) ≤ ((∏ j ∈ range (D - 1), fibWidth D m j : ℕ) : ℝ) := by
    calc (m : ℝ)
        ≤ (8 : ℝ) ^ (Nat.fib (D + 1) - 1) * (m : ℝ) /
            (2 : ℝ) ^ (Nat.fib (D + 2) - 2 - (D - 1)) := by
          rw [le_div_iff₀ (by positivity), mul_comm (m : ℝ)]
          exact mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg m)
      _ = ∏ j ∈ range (D - 1), fibRho D m j := by
          rw [prod_range_fibRho, show D - 1 + 2 = D + 1 by omega,
            show D - 1 + 3 = D + 2 by omega, hα_pow]
      _ ≤ ∏ j ∈ range (D - 1), (fibWidth D m j : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ => by linarith [four_le_fibRho hD hm j])
            (fun j _ => (fibWidth_bounds hD hm j).2.1)
      _ = ((∏ j ∈ range (D - 1), fibWidth D m j : ℕ) : ℝ) := by rw [Nat.cast_prod]
  exact_mod_cast hreal

private theorem mul_fibScale_eq {D m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * fibScale D m = 8 * (m : ℝ) ^ (1 + fibEps D) := by
  rw [fibScale, Real.rpow_add (by positivity : (0 : ℝ) < m), Real.rpow_one]
  ring

private theorem le_rpow_one_add_fibEps {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    (m : ℝ) ≤ (m : ℝ) ^ (1 + fibEps D) := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    (by linarith [fibEps_nonneg hD] : (1 : ℝ) ≤ 1 + fibEps D)

private theorem stage_wire_bound_succ {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) (j : ℕ) :
    (if 2 ≤ (runLayers (fibWidth D m) m (j + 1)).numBlocks then
        ((fibWidth D m (j + 1) * (runLayers (fibWidth D m) m (j + 1)).totalLinCount : ℕ) : ℝ)
      else 0) ≤
      40 * (m : ℝ) ^ (1 + fibEps D) * (1 / 2 : ℝ) ^ (j + 1) := by
  set r := fibWidth D m
  have hr1 : ∀ i, 1 ≤ r i := fun i => le_trans (by decide : 1 ≤ 4) (fibWidth_bounds hD hm i).1
  split_ifs with h2
  · set P := ∏ i ∈ range j, r i
    have hP_pos : 1 ≤ P := Finset.one_le_prod fun i _ => hr1 i
    have hnb_j : (runLayers r m j).numBlocks = m ⌈/⌉ P := runLayers_numBlocks r hr1 m j
    obtain ⟨h2j, hlin_le⟩ := runLayers_active_succ_bounds r m j h2
    have hlinP : ((runLayers r m (j + 1)).totalLinCount : ℝ) * P ≤ 4 * m := by
      have hPm : P < m := Nat.lt_of_not_le fun h =>
        Nat.not_le_of_gt (by omega : 1 < m ⌈/⌉ P) ((Nat.ceilDiv_le_iff (by omega)).2 (by omega))
      have h3 : (runLayers r m j).numBlocks * P ≤ 2 * m :=
        hnb_j.symm ▸ Nat.le_of_lt ((Nat.ceilDiv_mul_lt (by omega)).trans_le (by omega))
      exact_mod_cast (Nat.mul_le_mul_right P hlin_le).trans
        (by linarith [Nat.mul_assoc 2 (runLayers r m j).numBlocks P])
    have hρ (i : ℕ) : (0 : ℝ) < fibRho D m i := by linarith [four_le_fibRho hD hm i]
    have hP_ge : ∏ i ∈ range j, fibRho D m i ≤ P :=
      (Nat.cast_prod (R := ℝ) (s := range j) (f := r)) ▸ Finset.prod_le_prod₀
        (fun i _ => (hρ i).le) (fun i _ => (fibWidth_bounds hD hm i).2.1)
    calc ((r (j + 1) * (runLayers r m (j + 1)).totalLinCount : ℕ) : ℝ)
        = (r (j + 1) : ℝ) / P * (((runLayers r m (j + 1)).totalLinCount : ℝ) * P) := by
          rw [Nat.cast_mul]
          field_simp [show (P : ℝ) ≠ 0 by positivity]
      _ ≤ (5 / 4 * fibRho D m (j + 1) / ∏ i ∈ range j, fibRho D m i) * (4 * m) :=
          mul_le_mul (div_le_div₀ (by linarith [hρ (j + 1)]) (fibWidth_bounds hD hm (j + 1)).2.2
            (Finset.prod_pos fun i _ => hρ i) hP_ge)
            hlinP (by positivity)
            (div_nonneg (by linarith [hρ (j + 1)]) (Finset.prod_nonneg fun i _ => (hρ i).le))
      _ = 5 * ((m : ℝ) * fibScale D m) * (1 / 2 : ℝ) ^ (j + 1) := by
          rw [mul_div_assoc, fibRho_succ_div_prod hD hm j, one_div_pow]
          ring
      _ = 40 * (m : ℝ) ^ (1 + fibEps D) * (1 / 2 : ℝ) ^ (j + 1) := by
          rw [mul_fibScale_eq hm]
          ring
  · positivity

private theorem layeredNet_fanIn_le {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ((runLayers (fibWidth D m) m (D - 1)).program.cost Op.arity : ℝ) ≤
      58 * (m : ℝ) ^ (1 + fibEps D) := by
  set r := fibWidth D m
  have hr3 : ∀ j, 3 ≤ r j := fun j => le_trans (by decide : 3 ≤ 4) (fibWidth_bounds hD hm j).1
  have hpot : ((runLayers r m (D - 1)).program.cost Op.arity : ℝ) ≤
      8 * m + ∑ j ∈ range (D - 1),
        if 2 ≤ (runLayers r m j).numBlocks then
          ((r j * (runLayers r m j).totalLinCount : ℕ) : ℝ) else 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast,
      Nat.cast_zero] using (Nat.cast_le (α := ℝ).mpr
        ((Nat.le_add_right _ _).trans (runLayers_fanIn_potential_le r hr3 m (D - 1))))
  have h0 : (if 2 ≤ (runLayers r m 0).numBlocks then
        ((r 0 * (runLayers r m 0).totalLinCount : ℕ) : ℝ) else 0) ≤
      10 * (m : ℝ) ^ (1 + fibEps D) := by
    split_ifs
    · have hlin : (runLayers r m 0).totalLinCount = m := show ∑ _ : Fin m, 1 = m by simp
      rw [hlin, Nat.cast_mul]
      nlinarith [mul_fibScale_eq (D := D) hm, Nat.cast_nonneg (α := ℝ) m,
        show (r 0 : ℝ) ≤ 5 / 4 * fibScale D m by simpa [fibRho] using (fibWidth_bounds hD hm 0).2.2]
    · positivity
  have hgeom : ∀ n : ℕ, ∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  obtain ⟨k, hk⟩ : ∃ k, D - 1 = k + 1 := ⟨D - 2, by omega⟩
  have htail : ∑ j ∈ range k, (if 2 ≤ (runLayers r m (j + 1)).numBlocks then
        ((r (j + 1) * (runLayers r m (j + 1)).totalLinCount : ℕ) : ℝ) else 0) ≤
      40 * (m : ℝ) ^ (1 + fibEps D) :=
    (sum_le_sum fun j _ => stage_wire_bound_succ hD hm j).trans <| by
      rw [← mul_sum, hgeom k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k,
        Real.rpow_nonneg (Nat.cast_nonneg m) (1 + fibEps D)]
  rw [hk]
  rw [hk, sum_range_succ'] at hpot
  linarith [le_rpow_one_add_fibEps hD hm]

/-- Structural correctness, depth, and gate-count specification of the `D - 1`-stage layered
network on `m ≥ 1` inputs. -/
private theorem layeredNet_spec {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    let net := runLayers (fibWidth D m) m (D - 1)
    ∃ hnb0 : 0 < net.numBlocks,
      (∀ x : BitString m,
        net.program.trace interpretation (AltFormula.literals x) (net.blocks ⟨0, hnb0⟩).parPos =
          parity m x) ∧
      net.program.wireDepths (net.blocks ⟨0, hnb0⟩).parPos ≤ D ∧
      net.program.cost notCost = 0 ∧
      (∀ g, ∃ r j, (net.program.lines g).op = .threshold r j ∧ j ≤ r + 1) ∧
      (∀ i : Fin m, (net.blocks ⟨0, hnb0⟩).parPos ≠ .input (Fin.natAdd m i)) ∧
      net.size ≤ 4 * m := by
  have hr1 : ∀ j, 1 ≤ fibWidth D m j :=
    fun j => le_trans (by decide : 1 ≤ 4) (fibWidth_bounds hD hm j).1
  have hr3 : ∀ j, 3 ≤ fibWidth D m j :=
    fun j => le_trans (by decide : 3 ≤ 4) (fibWidth_bounds hD hm j).1
  have hnb : (runLayers (fibWidth D m) m (D - 1)).numBlocks = 1 := by
    rw [runLayers_numBlocks _ hr1 m (D - 1)]
    exact ceilDiv_eq_one_of_le hm (le_prod_range_fibWidth hD hm)
  have hnb0 : 0 < (runLayers (fibWidth D m) m (D - 1)).numBlocks := by omega
  obtain ⟨blockPar, hinv, hpar⟩ := runLayers_inv (fibWidth D m) hr1 m (D - 1)
  have hb0 := hinv.blocks ⟨0, hnb0⟩
  have hsz := runLayers_size_le (fibWidth D m) hr3 m (D - 1)
  refine ⟨hnb0, fun x => ?_, hb0.par_depth.1.trans (by omega), hinv.no_not, hinv.thresh_bound,
    hb0.parPos_notNeg, by omega⟩
  have hp1 : blockPar x ⟨0, hnb0⟩ =
      parity (runLayers (fibWidth D m) m (D - 1)).numBlocks (blockPar x) := by
    have : ∀ (k : ℕ) (hk : k = 1) (v : BitString k), v ⟨0, by omega⟩ = parity k v := by
      rintro _ rfl v
      simp [parity, parityOn_eq_sum]
    exact this _ hnb (blockPar x)
  exact (hb0.par_pos x).trans (hp1.trans (hpar x))

/-- **Golden-ratio all-depth unweighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260-262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m ≥ 1`, there is a `Threshold.signature` circuit computing
`parity m` with threshold depth (`depthWith thresholdCost`) at most `D`, unweighted depth at most
`D + 1`, total incoming wire count (`Circuit.totalFanIn`) at most
`59 * m ^ (1 + 1 / (F_{D+1} - 1))`, and gate count at most `5 * m`.

Compared with Paturi-Saks Theorem 1, this formalization certifies general bounded-depth threshold
DAGs (where higher-level gates may consume original input wires directly alongside intermediate
wires, e.g., at `m = 2, D = 2` via `BlockBundle.linPos1` and `BlockBundle.topLines`, whereas
Paturi-Saks's layered presentation assumes adjacent-level edges, leaving an explicit layered-only
wire bound separate), holds for all `D ≥ 2` (without a `D = O(log log m)` cutoff), uses unweighted
positive threshold gates with Layer-0 negations (instead of `O(log m)`-bit integer weights), gives
exact Fibonacci excess `1 / (F_{D+1} - 1)` (bounded by `4 * Real.goldenRatio ^ (-D)` in
`inv_fib_sub_one_le_goldenRatio_pow`) with constant prefactor `59` independent of `D`, and
certifies linear gate count `C.size ≤ 5 * m`. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depthWith thresholdCost ≤ D ∧
      C.depth ≤ D + 1 ∧
      (C.totalFanIn : ℝ) ≤ 59 * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ 5 * m := by
  set net := runLayers (fibWidth D m) m (D - 1)
  obtain ⟨hnb0, heval, hdep, -, -, -, hsz⟩ := layeredNet_spec hD hm
  let netC := net.toParityCircuit hnb0
  let C := netC.comp (dualInputCircuit m)
  have hnet_d : netC.depth ≤ D := (Circuit.depth_le_iff _).2 fun _ => hdep
  have hfan : C.totalFanIn = m + net.program.cost Op.arity := by
    simp only [C, Circuit.totalFanIn_comp, totalFanIn_dualInputCircuit]
    rfl
  refine ⟨C, fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, Circuit.eval_comp, dualInputCircuit, Circuit.eval_append,
      Circuit.eval_pi, single_apply]
    exact heval x
  · have hnet_dw :=
      (Circuit.depthWith_le_depth (σ := signature) thresholdCost_le_one _).trans hnet_d
    circuit_bound [C, depthWith_dualInputCircuit, hnet_dw]
  · circuit_bound [C, depth_dualInputCircuit_le, hnet_d]
  · rw [hfan, Nat.cast_add]
    change (m : ℝ) + (net.program.cost Op.arity : ℝ) ≤ 59 * (m : ℝ) ^ (1 + fibEps D)
    linarith [le_rpow_one_add_fibEps hD hm, layeredNet_fanIn_le hD hm]
  · simp only [C, netC, LayerState.toParityCircuit, Circuit.size_comp, size_dualInputCircuit]
    have hsz' : net.size ≤ 4 * m := hsz
    omega

/-- **Linear-wire and linear-gate unweighted threshold circuits for parity**
([PaturiSaks1994], Section 3, Theorem 1 and Remark, pp. 260-261; [PaturiSaks1990], Section 2,
Theorem 1, p. 399): for every `D : ℕ` and `m ≥ 1` with `m ≤ 2 ^ (F_{D+1} - 1)` (attained at
`D = O(log log m)` by `le_two_pow_fib_sub_one_log_log`), there is a `Threshold.signature` circuit
computing `parity m` with threshold depth at most `D`, unweighted depth at most `D + 1`,
`totalFanIn ≤ 118 * m`, and `size ≤ 5 * m`. This holds in the general bounded-depth threshold DAG
model (leaving an explicit adjacent-level layered wire bound separate). -/
theorem exists_linear_wire_parity_circuit {D m : ℕ} (hm : 1 ≤ m)
    (hlog : m ≤ 2 ^ (Nat.fib (D + 1) - 1)) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depthWith thresholdCost ≤ D ∧
      C.depth ≤ D + 1 ∧
      C.totalFanIn ≤ 118 * m ∧
      C.size ≤ 5 * m := by
  by_cases hD : 2 ≤ D
  · obtain ⟨C, hcomp, hdw, hd, hfan, hsz⟩ := exists_goldenRatio_parity_circuit hD hm
    refine ⟨C, hcomp, hdw, hd, ?_, hsz⟩
    have hr := rpow_one_add_fibEps_le_two_mul hD hm hlog
    have hcast : (C.totalFanIn : ℝ) ≤ ((118 * m : ℕ) : ℝ) := by cast_linarith
    exact_mod_cast hcast
  · have hfib : Nat.fib (D + 1) - 1 = 0 := by
      rcases (by omega : D = 0 ∨ D = 1) with rfl | rfl <;> decide
    have hm1 : m = 1 := by
      rw [hfib, pow_zero] at hlog
      omega
    subst hm1
    refine ⟨Circuit.id signature 1, fun x => funext fun o => ?_,
      (Circuit.depthWith_wiring thresholdCost _).trans_le (Nat.zero_le D),
      by simp, by simp, by simp⟩
    rw [Subsingleton.elim o 0, single_apply]
    simp [Circuit.id, parity, parityOn_eq_sum]

end Threshold

/-! ### Signed-input compilation into `WeightedThreshold.signature` (exact depth `≤ D`) -/

namespace WeightedThreshold

open Cslib.Circuits

/-- Predicate testing whether a wire of a dual-rail `(m + m)`-input program reads a negated input
coordinate (`Fin.natAdd m i`, i.e. index `≥ m`). -/
private def isNegInput {m g : ℕ} : Wire (m + m) g → Bool
  | .input idx => Fin.addCases (fun _ => false) (fun _ => true) idx
  | .gate _ => false

/-- Collapse a dual-rail wire on `m + m` inputs `(x, !x)` onto its underlying `m`-input wire. -/
private def collapseWire {m g : ℕ} : Wire (m + m) g → Wire m g
  | .input idx => .input (Fin.addCases id id idx)
  | .gate k => .gate k

/-- Translate one `Threshold` line on `m + m` dual-rail inputs into a `WeightedThreshold` line on
`m` inputs, assigning weight `-1` (and shifting the threshold by `-1`) to negated input wires. -/
private def toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g) :
    Line signature m g :=
  match line with
  | ⟨.not, wires⟩ =>
      ⟨ofThresholdOp .not, fun a => collapseWire (wires a)⟩
  | ⟨.threshold r j, wires⟩ =>
      let negCount : ℕ := #{a : Fin r | isNegInput (wires a) = true}
      let op : Op :=
        { arity := r
          weight := fun a => if isNegInput (wires a) then (-1 : ℝ) else 1
          threshold := (j : ℝ) - (negCount : ℝ) }
      ⟨op, fun a => collapseWire (wires a)⟩

private def toWeightedSignedProgram {m : ℕ} :
    {g : ℕ} → Program Threshold.signature (m + m) g → Program signature m g
  | _, .empty => .empty
  | _, .gate p line => (toWeightedSignedProgram p).gate (toWeightedSignedLine line)

/-- Eliminate Layer-0 input negations from any zero-`.not` `Threshold` circuit on `m + m` dual-rail
inputs by compiling to `WeightedThreshold.signature` on `m` inputs with `±1` input weights. -/
private def toWeightedSigned {m k : ℕ} (c : Circuit Threshold.signature (m + m) k) :
    Circuit signature m k :=
  ⟨toWeightedSignedProgram c.program, fun o => collapseWire (c.outputs o)⟩

private theorem signed_term_eq {m g : ℕ} (x : BitString m) (z : Fin g → Bool)
    (w : Wire (m + m) g) :
    (if isNegInput w = true then (-1 : ℝ) else 1) *
        ((Wire.elim x z (collapseWire w)).toNat : ℝ) =
      ((Wire.elim (AltFormula.literals x) z w).toNat : ℝ) -
        if isNegInput w = true then 1 else 0 := by
  cases w with
  | gate _ => simp [isNegInput, collapseWire]
  | input idx =>
    induction idx using Fin.addCases with
    | left i => simp [isNegInput, collapseWire, AltFormula.literals]
    | right i =>
      simp only [isNegInput, collapseWire, Fin.addCases_right, id_eq, ↓reduceIte,
        Wire.elim_input, AltFormula.literals, Fin.append_right]
      cases x i <;> norm_num

private theorem eval_toWeightedSignedLine {m g : ℕ} (line : Line Threshold.signature (m + m) g)
    (hnot : line.op ≠ .not) (x : BitString m) (z : Fin g → Bool) :
    (toWeightedSignedLine line).eval interpretation x z =
      line.eval Threshold.interpretation (AltFormula.literals x) z := by
  rcases line with ⟨_ | ⟨r, j⟩, wires⟩
  · exact (hnot rfl).elim
  · change decide ((j : ℝ) - (#{a : Fin r | isNegInput (wires a) = true} : ℝ) ≤
        ∑ a : Fin r, (if isNegInput (wires a) = true then (-1 : ℝ) else 1) *
          ((Wire.elim x z (collapseWire (wires a))).toNat : ℝ)) =
      Cslib.threshold r j (fun a : Fin r => Wire.elim (AltFormula.literals x) z (wires a))
    simp only [Cslib.threshold_apply, signed_term_eq, Finset.sum_sub_distrib, Finset.sum_boole,
      weight_eq_sum_toNat, ← Nat.cast_sum]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, sub_le_sub_iff_right, Nat.cast_le]

private theorem eval_toWeightedSignedProgram {m : ℕ} {U : Type*}
    {I : Interpretation signature U} {J : Interpretation Threshold.signature U}
    {x : Fin m → U} {y : Fin (m + m) → U}
    (hstep : ∀ {k} (line : Line Threshold.signature (m + m) k) (z : Fin k → U),
      line.op ≠ .not → (toWeightedSignedLine line).eval I x z = line.eval J y z) :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g), p.cost Threshold.notCost = 0 →
      (toWeightedSignedProgram p).eval I x = p.eval J y
  | _, .empty, _ => funext fun k => k.elim0
  | _, .gate p line, hcost => by
    rw [Program.cost_gate] at hcost
    have hline : line.op ≠ .not := fun h => by simp [h, Threshold.notCost] at hcost
    have ih := eval_toWeightedSignedProgram hstep p (by omega)
    funext k
    cases k using Fin.lastCases with
    | last =>
      rw [toWeightedSignedProgram, Program.eval_gate_last, Program.eval_gate_last, ih]
      exact hstep line _ hline
    | cast _ =>
      rw [toWeightedSignedProgram, Program.eval_gate_castSucc, Program.eval_gate_castSucc, ih]

private theorem cost_arity_toWeightedSignedProgram {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (toWeightedSignedProgram p).cost Op.arity = p.cost Threshold.Op.arity
  | _, .empty => rfl
  | _, .gate p ⟨.not, _⟩ => congrArg (· + 1) (cost_arity_toWeightedSignedProgram p)
  | _, .gate p ⟨.threshold r _, _⟩ => congrArg (· + r) (cost_arity_toWeightedSignedProgram p)

private theorem lines_toWeightedSignedProgram_spec {m : ℕ} :
    ∀ {g : ℕ} (p : Program Threshold.signature (m + m) g),
      (∀ i, ∃ r j, (p.lines i).op = .threshold r j ∧ j ≤ r + 1) →
      ∀ i,
        (∀ a, ((toWeightedSignedProgram p).lines i).op.weight a = 1 ∨
          ((toWeightedSignedProgram p).lines i).op.weight a = -1) ∧
        (∃ t : ℤ, ((toWeightedSignedProgram p).lines i).op.threshold = t ∧
          t.natAbs ≤ ((toWeightedSignedProgram p).lines i).op.arity + 1)
  | _, .empty, _, i => i.elim0
  | _, .gate p ⟨.not, _⟩, hspec, _ => by
    obtain ⟨_, _, hop, _⟩ := hspec (Fin.last _)
    simp [Program.lines_gate_last, Line.mapWires_op] at hop
  | _, .gate p ⟨.threshold r j, wires⟩, hspec, i => by
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨_, _, hop, hj⟩ := hspec (Fin.last _)
      rw [Program.lines_gate_last, Line.mapWires_op] at hop
      cases hop
      have hneg : #{a : Fin r | isNegInput (wires a) = true} ≤ r :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [toWeightedSignedProgram, Program.lines_gate_last]
      dsimp only [Line.mapWires, toWeightedSignedLine]
      refine ⟨fun a => by split_ifs <;> simp,
        ⟨(j : ℤ) - (#{a : Fin r | isNegInput (wires a) = true} : ℤ), ?_, by omega⟩⟩
      push_cast
      rfl
    | cast i =>
      rw [toWeightedSignedProgram, Program.lines_gate_castSucc]
      exact lines_toWeightedSignedProgram_spec p (fun k => by
        simpa only [Program.lines_gate_castSucc, Line.mapWires_op] using hspec k.castSucc) i

private theorem depths_toWeightedSignedProgram {m g : ℕ}
    (p : Program Threshold.signature (m + m) g) (hnot : p.cost Threshold.notCost = 0) :
    (toWeightedSignedProgram p).depths = p.depths :=
  eval_toWeightedSignedProgram (fun line z hne => by
    rcases line with ⟨_ | ⟨r, j⟩, wires⟩
    · exact (hne rfl).elim
    · have hw (a) : Wire.elim (fun _ => 0) z (collapseWire (wires a)) =
          Wire.elim (fun _ => 0) z (wires a) := by cases wires a <;> rfl
      simp only [toWeightedSignedLine, Line.eval, depthInterpretation, Function.comp_def,
        Threshold.signature, Threshold.Op.arity, hw])
    p hnot

private theorem exists_zero_input_parity_circuit :
    ∃ C : Circuit signature 0 1,
      C.Computes interpretation (single (parity 0)) ∧
      C.depth ≤ 1 ∧
      C.totalFanIn = 0 ∧
      C.wireCount = 0 ∧
      C.size = 1 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1) := by
  let C : Circuit signature 0 1 := Circuit.oneGate ⟨0, Fin.elim0, 1⟩ Fin.elim0
  have hline : ∀ g : Fin C.size, (C.program.lines g).op = ⟨0, Fin.elim0, 1⟩ := fun g =>
    congrArg (fun k => (C.program.lines k).op)
      (Fin.ext (Nat.lt_one_iff.mp (by simpa only [C, Circuit.size_oneGate] using g.isLt)) :
        g = ⟨0, by simp [C]⟩)
  have hfan0 : C.totalFanIn = 0 := by simp [C]
  refine ⟨C, fun x => funext fun o => ?_, (Circuit.depth_oneGate ..).le, hfan0,
    Nat.eq_zero_of_le_zero (C.wireCount_le_cost_arity.trans_eq hfan0),
    by simp [C], fun g a => (Fin.cast (congrArg Op.arity (hline g)) a).elim0,
    fun g => ⟨1, by simp [hline g], by simp [hline g]⟩⟩
  rw [Subsingleton.elim o 0, single_apply]
  simp only [C, Circuit.eval_oneGate, interpretation, Finset.univ_eq_empty, Finset.sum_empty,
    parity, parityOn_eq_sum]
  norm_num
  rfl

/-- **Golden-ratio all-depth weighted threshold circuit upper bound for parity**
([PaturiSaks1994], Section 3, Theorem 1, pp. 260-262; [PaturiSaks1990], Section 2, Theorem 1,
p. 399): for every `D ≥ 2` and `m : ℕ`, there is a `WeightedThreshold.signature` circuit computing
`parity m` with exact depth at most `D`, syntactic fan-in `totalFanIn` and active `wireCount` both
at most `58 * m ^ (1 + 1 / (F_{D+1} - 1))`, gate count at most `4 * m + 1`, syntactic per-slot
weights in `{-1, 1}`, and integer thresholds `t` with `|t| ≤ arity + 1`.

Compared with Paturi-Saks Theorem 1, this formalization certifies general bounded-depth threshold
DAGs (where higher-level gates may consume original input wires directly alongside intermediate
wires, e.g., at `m = 2, D = 2` via `BlockBundle.linPos1` and `BlockBundle.topLines`, whereas
Paturi-Saks's layered presentation assumes adjacent-level edges, leaving an explicit layered-only
wire bound separate), holds for all `D ≥ 2` and `m : ℕ` (without a `D = O(log log m)` cutoff),
uses `±1` per-slot weights and integer thresholds under the `≥ threshold` convention (parallel
wires on duplicated `nbWire`/`bWire` slots merge to aggregated `lineWeight = 2` in `wireCount`,
instead of `O(log m)`-bit integer weights under strict `> 0`), gives exact Fibonacci excess
`1 / (F_{D+1} - 1)` (bounded by `4 * Real.goldenRatio ^ (-D)` in
`inv_fib_sub_one_le_goldenRatio_pow`) with constant prefactor `58` independent of `D`, and
certifies linear gate count `C.size ≤ 4 * m + 1`. -/
theorem exists_goldenRatio_parity_circuit {D m : ℕ} (hD : 2 ≤ D) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depth ≤ D ∧
      (C.totalFanIn : ℝ) ≤ 58 * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      (C.wireCount : ℝ) ≤ 58 * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) ∧
      C.size ≤ 4 * m + 1 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨C, hcomp, hdep, hfan, hwire, hsz, hw, ht⟩ := exists_zero_input_parity_circuit
    have h0 : ((0 : ℕ) : ℝ) ≤
        58 * ((0 : ℕ) : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
      rw [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    exact ⟨C, hcomp, hdep.trans (by omega), by simpa only [hfan] using h0,
      by simpa only [hwire] using h0, by omega, hw, ht⟩
  · set net := Threshold.runLayers (Threshold.fibWidth D m) m (D - 1)
    obtain ⟨hnb0, heval_net, hdep_net, hnot, hthresh, hnotneg, hsz⟩ :=
      Threshold.layeredNet_spec hD hm
    set w0 := (net.blocks ⟨0, hnb0⟩).parPos
    let C := toWeightedSigned (net.toParityCircuit hnb0)
    have hfan_le :
        (C.totalFanIn : ℝ) ≤ 58 * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) := by
      simpa only [C, toWeightedSigned, Threshold.LayerState.toParityCircuit, Circuit.totalFanIn,
        cost_arity_toWeightedSignedProgram, Threshold.fibEps, net] using
        Threshold.layeredNet_fanIn_le hD hm
    have hlines := lines_toWeightedSignedProgram_spec net.program hthresh
    refine ⟨C, fun x => funext fun o => ?_, ?_, hfan_le,
      (Nat.cast_le.mpr C.wireCount_le_cost_arity).trans hfan_le, Nat.le_succ_of_le hsz,
      fun g => (hlines g).1, fun g => (hlines g).2⟩
    · have heval := eval_toWeightedSignedProgram (fun l z h => eval_toWeightedSignedLine l h x z)
        net.program hnot
      rw [Subsingleton.elim o 0, single_apply, ← heval_net x]
      change (toWeightedSignedProgram net.program).trace interpretation x (collapseWire w0) =
        net.program.trace Threshold.interpretation (AltFormula.literals x) w0
      cases hw : w0 with
      | gate k => simp only [Program.trace, collapseWire, Wire.elim_gate, heval]
      | input idx =>
        induction idx using Fin.addCases with
        | left i => simp only [Program.trace, collapseWire, Fin.addCases_left, id_eq,
            Wire.elim_input, AltFormula.literals, Fin.append_left]
        | right i => exact (hnotneg i hw).elim
    · have hdep := depths_toWeightedSignedProgram net.program hnot
      refine (Circuit.depth_le_iff _).2 fun _ => ?_
      change (toWeightedSignedProgram net.program).wireDepths (collapseWire w0) ≤ D
      cases hw : w0 with
      | gate k =>
        rw [hw] at hdep_net
        simpa only [Program.wireDepths, collapseWire, Wire.elim_gate, hdep] using hdep_net
      | input idx => simp only [Program.wireDepths, collapseWire, Wire.elim_input, Nat.zero_le]

/-- **Linear-wire and linear-gate weighted threshold circuits for parity**
([PaturiSaks1994], Section 3, Theorem 1 and Remark, pp. 260-261; [PaturiSaks1990], Section 2,
Theorem 1, p. 399): whenever `D ≥ 1` and `m ≤ 2 ^ (F_{D+1} - 1)` (attained at `D = O(log log m)`
by `le_two_pow_fib_sub_one_log_log`), there is a `WeightedThreshold.signature` circuit computing
`parity m` with exact depth at most `D`, `totalFanIn ≤ 116 * m`, `wireCount ≤ 116 * m`,
`size ≤ 4 * m + 1`, `±1` per-slot weights, and integer thresholds bounded by `arity + 1`. This
holds in the general bounded-depth threshold DAG model (leaving an explicit adjacent-level layered
wire bound separate). -/
theorem exists_linear_wire_parity_circuit {D m : ℕ} (hD : 1 ≤ D)
    (hlog : m ≤ 2 ^ (Nat.fib (D + 1) - 1)) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single (parity m)) ∧
      C.depth ≤ D ∧
      C.totalFanIn ≤ 116 * m ∧
      C.wireCount ≤ 116 * m ∧
      C.size ≤ 4 * m + 1 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1) := by
  by_cases hD2 : 2 ≤ D
  · obtain ⟨C, hcomp, hdep, hfan, hwire, hsz, hw, ht⟩ :=
      exists_goldenRatio_parity_circuit (D := D) (m := m) hD2
    have hbound : ∀ k : ℕ, (k : ℝ) ≤ 58 * (m : ℝ) ^ (1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1)) →
        k ≤ 116 * m := fun k hk => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hpos : (0 : ℝ) < 1 + 1 / ((Nat.fib (D + 1) : ℝ) - 1) := by
          have := fib_sub_one_pos (n := D + 1) (by omega)
          positivity
        rw [Nat.cast_zero, Real.zero_rpow hpos.ne', mul_zero] at hk
        have h0 : k ≤ 0 := by exact_mod_cast hk
        omega
      · have hr := rpow_one_add_fibEps_le_two_mul hD2 hm hlog
        have hcast : (k : ℝ) ≤ ((116 * m : ℕ) : ℝ) := by cast_linarith
        exact_mod_cast hcast
    exact ⟨C, hcomp, hdep, hbound _ hfan, hbound _ hwire, hsz, hw, ht⟩
  · have hD1 : D = 1 := by omega
    subst hD1
    have hm1 : m ≤ 1 := by simpa using hlog
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · obtain ⟨C, hcomp, hdep, hfan, hwire, hsz, hw, ht⟩ := exists_zero_input_parity_circuit
      exact ⟨C, hcomp, hdep, by omega, by omega, by omega, hw, ht⟩
    · refine ⟨Circuit.id signature 1, fun x => funext fun o => ?_, by simp, by simp,
        (Circuit.wireCount_le_cost_arity _).trans (by simp), by simp,
        fun g => g.elim0, fun g => g.elim0⟩
      rw [Subsingleton.elim o 0, single_apply]
      simp [Circuit.id, parity, parityOn_eq_sum]

/-- Positive and negative witnesses for `WeightedThreshold.exists_goldenRatio_parity_circuit` and
`WeightedThreshold.exists_linear_wire_parity_circuit`: at `D = 2, m = 2`, the existential
certifies `±1` per-slot weights, bounded integer thresholds, and `size ≤ 4 * 2 + 1`; conversely, a
rescaled gate with weight `2` fails the `±1` slot-weight predicate, and two parallel `+1` slots on
the same wire have aggregated `lineWeight = 2`. -/
private example :
    (∃ C : Circuit signature 2 1,
      C.Computes interpretation (single (parity 2)) ∧
      C.depth ≤ 2 ∧
      C.totalFanIn ≤ 116 * 2 ∧
      C.size ≤ 4 * 2 + 1 ∧
      (∀ g a, (C.program.lines g).op.weight a = 1 ∨ (C.program.lines g).op.weight a = -1) ∧
      (∀ g, ∃ t : ℤ, (C.program.lines g).op.threshold = t ∧
        t.natAbs ≤ (C.program.lines g).op.arity + 1)) ∧
    (¬ ∀ a : Fin 1, (⟨1, fun _ => (2 : ℝ), 1⟩ : Op).weight a = 1 ∨
      (⟨1, fun _ => (2 : ℝ), 1⟩ : Op).weight a = -1) ∧
    lineWeight (⟨⟨2, fun _ => (1 : ℝ), 1⟩, fun _ => .input 0⟩ : Line signature 1 0) (.input 0) =
      2 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hcomp, hdep, hfan, -, hsz, hw, ht⟩ :=
      exists_linear_wire_parity_circuit (D := 2) (m := 2) (by decide) (by decide)
    exact ⟨C, hcomp, hdep, hfan, hsz, hw, ht⟩
  · intro h
    rcases h 0 with h1 | h1 <;> norm_num at h1
  · dsimp only [lineWeight]
    norm_num [Fin.sum_univ_two]

end WeightedThreshold

/-! ### Golden-ratio and `O(log log m)` depth comparison lemmas -/

section GoldenRatioBounds

/-- Quantitative Fibonacci-to-golden-ratio excess bound: for all `D ≥ 2`,
`1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ))`. -/
theorem inv_fib_sub_one_le_goldenRatio_pow {D : ℕ} (hD : 2 ≤ D) :
    1 / ((Nat.fib (D + 1) : ℝ) - 1) ≤ 4 * Real.goldenRatio ^ (-(D : ℝ)) := by
  have hfib_pos := fib_sub_one_pos (n := D + 1) (by omega)
  have hφ_pos := Real.goldenRatio_pos
  have hconj : -Real.goldenConj ≤ 1 := by
    linarith [Real.goldenRatio_add_goldenConj, Real.goldenRatio_lt_two]
  have hfib_le : Nat.fib D ≤ Nat.fib (D + 1) := Nat.fib_mono (Nat.le_succ D)
  have h2 : 2 ≤ Nat.fib (D + 1) := (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
  have hpow : Real.goldenRatio ^ D ≤ 4 * ((Nat.fib (D + 1) : ℝ) - 1) := by
    rw [← Real.fib_succ_sub_goldenConj_mul_fib D]
    cast_nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib D)]
  rw [Real.rpow_neg hφ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ hfib_pos (pow_pos hφ_pos D)]
  linarith

/-- Explicit `O(log log m)` depth achieving the linear-wire regime `m ≤ 2 ^ (F_{D+1} - 1)` of
Paturi-Saks ([PaturiSaks1994], Remark, p. 261): for every `m : ℕ`, setting
`D = 2 * Nat.log 2 (Nat.log 2 m + 1) + 4` satisfies `m ≤ 2 ^ (Nat.fib (D + 1) - 1)`. -/
theorem le_two_pow_fib_sub_one_log_log (m : ℕ) :
    m ≤ 2 ^ (Nat.fib (2 * Nat.log 2 (Nat.log 2 m + 1) + 4 + 1) - 1) := by
  have h1 : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have h2 : Nat.log 2 m + 1 ≤ 2 ^ (Nat.log 2 (Nat.log 2 m + 1) + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 m + 1)).le
  have h3 : 2 ^ (Nat.log 2 (Nat.log 2 m + 1) + 1) ≤
      Nat.fib (2 * (Nat.log 2 (Nat.log 2 m + 1) + 1) + 3) - 1 :=
    two_pow_le_fib_sub_one (Nat.log 2 (Nat.log 2 m + 1) + 1)
  have h4 : Nat.log 2 m + 1 ≤ Nat.fib (2 * Nat.log 2 (Nat.log 2 m + 1) + 4 + 1) - 1 := by
    simpa only [show 2 * (Nat.log 2 (Nat.log 2 m + 1) + 1) + 3 =
      2 * Nat.log 2 (Nat.log 2 m + 1) + 4 + 1 by omega] using h2.trans h3
  exact h1.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h4)

end GoldenRatioBounds

end Cslib.Circuits.Boolean
