/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Recursion.Progress
public import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
public import CslibFrontier.Foundations.GroupTheory.Perm.Pyber.Lemma12
public import CslibFrontier.Foundations.GroupTheory.Perm.Transitivity.QuadBound

import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Quasipolynomial Thresholds and `2 ^ (c * (log₂ n + 1) ^ 8)` Bounds

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It instantiates the abstract Babai recursion thresholds
unconditionally with the CFSG-free primitive-group bounds from
`CslibFrontier.Foundations.GroupTheory.Perm.Pyber.Lemma12` (`Pyber.Kpy`, `altQuotientIso_pyber`)
and `CslibFrontier.Foundations.GroupTheory.Perm.Transitivity.QuadBound` (`Transitivity.Tq`,
`transitivityBound_quad`), and proves the closed `2 ^ (c * (Nat.log 2 n + 1) ^ 8)` step-count and
stack-depth bounds with zero unproved interface hypotheses and zero CFSG axioms.

1. **Threshold contracts (`CertThresholds`, `TBelow`, `SharpThresholds`, `QPHyp`) and concrete
   parameters (`qpLog`, `certSize`, `transBaseThreshold`, `baseThreshold`, `unionCellBound`):**
   verifies that `QPHyp K T C C' j` implies `SharpThresholds K T n₀ (certSize C n₀)
   (baseThreshold C C' n₀)` and `labelThreshold n₀ ≤ baseThreshold C C' n₀`.
2. **Unconditional Pyber + Wielandt instantiation (`qpHyp_pyber_wielandt`,
   `sharpThresholds_pyber_wielandt`):** proves `TBelow Transitivity.Tq (transBaseThreshold 181)`
   (since `1024 * (L + 1) ^ 2 + 6 ≤ 2 ^ L` for `21 ≤ L` and `2 ^ 21 ≤ 64 * 182 ^ 2`), discharging
   `QPHyp Pyber.Kpy Transitivity.Tq 192 181 pyberDepthBound` with zero custom axioms.
3. **Closed `2 ^ (c * (Nat.log 2 n + 1) ^ 8)` bounds (`babaiStepBudget`, `qp_pot_closed_le`,
   `quasipoly_pot_eight`, `unconditional_recurrence_bounds`, `quasipoly_iterateWhile_bound`):**
   proves that the unconditional macro-step branching budget satisfies a degree-`6` quasipolynomial
   bound, whence the unhinted potential, abstract `RecStep` step count, stack depth, and
   `iterateWhile` overhead all lie in `2 ^ (c * (Nat.log 2 n + 1) ^ 8)`. Every fixed-degree bound
   here converts directly in one line to `Cslib.QuasipolynomiallyBounded` via
   `Cslib.QuasipolynomiallyBounded.of_le_two_pow_log_succ` without pulling `Real`/`Complex`
   asymptotics into this purely arithmetic module.

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.CertThresholds`, `TBelow`,
  `SharpThresholds`, `QPHyp`: group-theoretic and numeric threshold contracts for Babai's
  dispatcher.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.qpLog`, `certSize`, `transBaseThreshold`,
  `baseThreshold`, `unionCellBound`, `pyberDepthBound`, `babaiStepBudget`: computable threshold
  and per-step branching-budget functions.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.tBelow_Tq`, `not_tBelow_id`: unconditional
  quadratic transitivity-ceiling proof for `Transitivity.Tq` and falsifiability witness for `id`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.qpHyp_pyber_wielandt`,
  `sharpThresholds_pyber_wielandt`: unconditional CFSG-free discharge of `QPHyp` and
  `SharpThresholds` using `Pyber.altQuotientIso_pyber` and `Transitivity.transitivityBound_quad`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion.babaiStepBudget_quasiPoly`,
  `qp_pot_closed_le`, `quasipoly_pot_eight`, `unconditional_recurrence_bounds`,
  `unconditional_recurrence_bounds_of_poly`, `quasipoly_iterateWhile_bound`: closed unconditional
  `2 ^ (c * (Nat.log 2 n + 1) ^ 8)` step-count, stack-depth, and `iterateWhile` runtime bounds.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically
  lean/GraphIso/Certificates/Local.lean (`Thresholds`), lean/GraphIso/Main/FullSharp.lean
  (`TBelow`, `SharpHyp`), lean/GraphIso/Main/PotThr.lean, lean/GraphIso/Main/Growth.lean,
  lean/GraphIso/Main/QPBound.lean, lean/GraphIso/Main/QPJ.lean, and
  lean/GraphIso/Wielandt/Final.lean.
  Modifications (Apache-2.0 Section 4(b)): placed in
  `Cslib.Algorithms.GraphIsomorphism.Babai.Recursion` on Lean 4.38, wired directly to
  `Cslib.GroupTheory.Perm.Pyber.altQuotientIso_pyber` and
  `Cslib.GroupTheory.Perm.Transitivity.transitivityBound_quad`, reused
  `CslibFrontier.Foundations.Data.Nat.Power` (`Nat.le_two_pow_mul`,
  `Nat.add_le_two_pow_add_add_one_mul`, `Nat.mul_le_two_pow_add_mul`,
  `Cslib.ForMathlib.Nat.two_pow_le_factorial`)
  and `CslibFrontier.Foundations.Data.Nat.Log2` (`Cslib.ForMathlib.Nat.log_two_mul_add_one_le`)
  while keeping
  fixed-degree growth-closure helpers private (avoiding any collision with `Cslib.QuasiPolyBound`
  while staying `Real`/`Complex`-free), eliminated the PHOAS threshold program and list-based
  `supTo` in favor of universal prefix quantification in `TBelow` and `QPHyp`, proved
  `unconditional_recurrence_bounds` over the abstract `RecStep` contract (without requiring
  `(μ x).base = none`) for both step count and stack depth, added `quasipoly_iterateWhile_bound`
  for native `MultiTapeTM` consumers, minimized `@[expose]`, and added scoped `simp`/`grind` APIs
  and boundary/non-leaf witnesses.
* [Babai2017GraphIsomorphism]: quasipolynomial recurrence thresholds and Section 13.1 CFSG-free
  analysis (tracking issue `https://github.com/cslib-community/cslib-frontier/issues/23324`).
* László Pyber (2017), *A CFSG-free analysis of Babai's quasipolynomial GI-algorithm*,
  `arXiv:1605.08266v2`, Lemma 12.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Recursion

open Cslib.GroupTheory.Perm

/-! ### 1. Private fixed-degree growth-closure helpers -/

section Growth

private def PolyLogDeg (e : ℕ) (v : ℕ → ℕ) : Prop :=
  ∃ c, ∀ n, v n ≤ c * (Nat.log 2 n + 1) ^ e

private def QuasiPolyDeg (d : ℕ) (v : ℕ → ℕ) : Prop :=
  ∃ c, ∀ n, v n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ d)

private theorem QuasiPolyDeg.mono {d : ℕ} {f g : ℕ → ℕ} (h : QuasiPolyDeg d f)
    (hle : ∀ n, g n ≤ f n) : QuasiPolyDeg d g :=
  let ⟨c, hc⟩ := h
  ⟨c, fun n => (hle n).trans (hc n)⟩

private theorem QuasiPolyDeg.const (d a : ℕ) : QuasiPolyDeg d (fun _ => a) :=
  ⟨a, fun _ => Nat.le_two_pow_mul a _ (Nat.one_le_pow _ _ (Nat.succ_pos _))⟩

private theorem QuasiPolyDeg.lift {d d' : ℕ} {f : ℕ → ℕ} (h : QuasiPolyDeg d f) (hd : d ≤ d') :
    QuasiPolyDeg d' f :=
  let ⟨c, hc⟩ := h
  ⟨c, fun n => (hc n).trans (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd)))⟩

private theorem QuasiPolyDeg.add {d : ℕ} {f g : ℕ → ℕ} (hf : QuasiPolyDeg d f)
    (hg : QuasiPolyDeg d g) : QuasiPolyDeg d (fun n => f n + g n) :=
  let ⟨c₁, h₁⟩ := hf
  let ⟨c₂, h₂⟩ := hg
  ⟨c₁ + c₂ + 1, fun n =>
    Nat.add_le_two_pow_add_add_one_mul (Nat.one_le_pow _ _ (Nat.succ_pos _)) (h₁ n) (h₂ n)⟩

private theorem QuasiPolyDeg.mul {d : ℕ} {f g : ℕ → ℕ} (hf : QuasiPolyDeg d f)
    (hg : QuasiPolyDeg d g) : QuasiPolyDeg d (fun n => f n * g n) :=
  let ⟨c₁, h₁⟩ := hf
  let ⟨c₂, h₂⟩ := hg
  ⟨c₁ + c₂, fun n => Nat.mul_le_two_pow_add_mul (h₁ n) (h₂ n)⟩

private theorem QuasiPolyDeg.pow_const {d : ℕ} (k : ℕ) {f : ℕ → ℕ} (hf : QuasiPolyDeg d f) :
    QuasiPolyDeg d (fun n => f n ^ k) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c * k, fun n => ?_⟩
  calc f n ^ k ≤ (2 ^ (c * (Nat.log 2 n + 1) ^ d)) ^ k := Nat.pow_le_pow_left (hc n) k
    _ = 2 ^ (c * k * (Nat.log 2 n + 1) ^ d) := by rw [← pow_mul]; congr 1; ring

private theorem PolyLogDeg.quasiPoly {e : ℕ} {f : ℕ → ℕ} (h : PolyLogDeg e f) :
    QuasiPolyDeg 1 f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + e, fun n => (hc n).trans ?_⟩
  have h1 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have h2 : (Nat.log 2 n + 1) ^ e ≤ 2 ^ (e * (Nat.log 2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le e
  calc c * (Nat.log 2 n + 1) ^ e ≤ 2 ^ c * 2 ^ (e * (Nat.log 2 n + 1)) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (c + e * (Nat.log 2 n + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((c + e) * (Nat.log 2 n + 1) ^ 1) :=
        Nat.pow_le_pow_right two_pos (by rw [pow_one, Nat.add_mul]; nlinarith)

private theorem QuasiPolyDeg.pow {e : ℕ} {f g : ℕ → ℕ} (hf : QuasiPolyDeg 1 f)
    (hg : PolyLogDeg e g) : QuasiPolyDeg (e + 1) (fun n => f n ^ g n) := by
  obtain ⟨c₁, h₁⟩ := hf
  obtain ⟨c₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, fun n => ?_⟩
  calc f n ^ g n ≤ (2 ^ (c₁ * (Nat.log 2 n + 1) ^ 1)) ^ (c₂ * (Nat.log 2 n + 1) ^ e) :=
        (Nat.pow_le_pow_left (h₁ n) _).trans (Nat.pow_le_pow_right Nat.one_le_two_pow (h₂ n))
    _ = 2 ^ (c₁ * c₂ * (Nat.log 2 n + 1) ^ (e + 1)) := by rw [← pow_mul]; congr 1; ring

private theorem QuasiPolyDeg.factorial {e : ℕ} {g : ℕ → ℕ} (hg : PolyLogDeg e g) :
    QuasiPolyDeg (e + 1) (fun n => (g n).factorial) :=
  (QuasiPolyDeg.pow hg.quasiPoly hg).mono fun _ => Nat.factorial_le_pow _

private theorem id_quasiPoly : QuasiPolyDeg 1 id :=
  ⟨1, fun n => by
    rw [one_mul, pow_one]
    exact (Nat.lt_pow_succ_log_self one_lt_two n).le⟩

private theorem poly_quasiPoly (c d : ℕ) : QuasiPolyDeg 1 (fun n => c * (n + 1) ^ d) :=
  (QuasiPolyDeg.const 1 c).mul ((id_quasiPoly.add (QuasiPolyDeg.const 1 1)).pow_const d)

end Growth

/-! ### 2. Group-theoretic and numeric threshold contracts -/

section ThresholdContracts

/-- **Local-certificate threshold contract** for alternating-quotient bound `K` in degree `n`
with test-set size `k`. -/
structure CertThresholds (K : ℕ → ℕ) (n k : ℕ) : Prop where
  /-- Alternating-quotient injectivity contract at `K`. -/
  iso : AltQuotient.AltQuotientIso K
  /-- Monotonicity of `K`. -/
  mono : Monotone K
  /-- Test-set size is at least `5`. -/
  five_le : 5 ≤ k
  /-- Test-set size meets the alternating-quotient threshold `K n`. -/
  le : K n ≤ k
  /-- Domain degree fits strictly below `k! / 2`. -/
  lt_half_factorial : n < k.factorial / 2

/-- `CertThresholds` restricts to any smaller degree `n' ≤ n`. -/
theorem CertThresholds.of_le {K : ℕ → ℕ} {n n' k : ℕ} (h : CertThresholds K n k)
    (hn : n' ≤ n) :
    CertThresholds K n' k :=
  ⟨h.iso, h.mono, h.five_le, (h.mono hn).trans h.le, lt_of_le_of_lt hn h.lt_half_factorial⟩

/-- **Transitivity ceiling above `ℓ`:** every base of size `m > ℓ` dominates `4 * T m' + 6` for
all `m' ≤ m` (preventing M3 fallback and ensuring Split-or-Johnson depth margin above `ℓ`). -/
@[expose] def TBelow (T : ℕ → ℕ) (ℓ : ℕ) : Prop :=
  ∀ m, ℓ < m → ∀ m' ≤ m, 4 * T m' + 6 ≤ m

/-- `TBelow` is monotone in the threshold `ℓ`. -/
theorem TBelow.mono {T : ℕ → ℕ} {ℓ ℓ' : ℕ} (h : TBelow T ℓ) (hℓ : ℓ ≤ ℓ') : TBelow T ℓ' :=
  fun m hm => h m (lt_of_le_of_lt hℓ hm)

/-- Non-triviality witness: the trivial bound `T = id` (`transitivityBound_id`) fails `TBelow`
at every threshold `ℓ`. -/
theorem not_tBelow_id (ℓ : ℕ) : ¬ TBelow id ℓ := fun h => by
  have h1 := h (ℓ + 1) (Nat.lt_succ_self ℓ) (ℓ + 1) le_rfl
  simp only [id] at h1
  omega

/-- **Numeric threshold contract of Babai's sharp dispatcher** at ambient size `n₀`, certificate
size `k`, and base threshold `ℓ`. -/
structure SharpThresholds (K T : ℕ → ℕ) (n₀ k ℓ : ℕ) : Prop where
  /-- Local-certificate thresholds at `(n₀, k)`. -/
  cert : CertThresholds K n₀ k
  /-- Multiple-transitivity bound contract at `T`. -/
  trans : AltQuotient.TransitivityBound T
  /-- Base threshold is at least `4 * k`. -/
  four_mul_le : 4 * k ≤ ℓ
  /-- Transitivity depth stays small above `ℓ`. -/
  below : TBelow T ℓ

/-- Ceiling logarithm `qpLog n₀ = Nat.clog 2 (n₀ + 2)`. -/
@[expose] def qpLog (n₀ : ℕ) : ℕ :=
  Nat.clog 2 (n₀ + 2)

/-- Boundary value of `qpLog` at `0`. -/
@[simp, scoped grind =]
theorem qpLog_zero : qpLog 0 = 1 := by decide

/-- Boundary value of `qpLog` at `1`. -/
@[simp, scoped grind =]
theorem qpLog_one : qpLog 1 = 2 := by decide

/-- Lower bound `Nat.log 2 n₀ + 1 ≤ qpLog n₀`. -/
theorem log2_add_one_le_qpLog (n₀ : ℕ) : Nat.log 2 n₀ + 1 ≤ qpLog n₀ := by
  unfold qpLog
  rw [Nat.add_one_le_iff, Nat.lt_clog_iff_pow_lt one_lt_two]
  rcases Nat.eq_zero_or_pos n₀ with rfl | hn
  · decide
  · have h := Nat.pow_log_le_self 2 hn.ne'
    omega

/-- Upper bound `qpLog n₀ ≤ 2 * (Nat.log 2 n₀ + 1)`. -/
theorem qpLog_le_two_mul (n₀ : ℕ) : qpLog n₀ ≤ 2 * (Nat.log 2 n₀ + 1) := by
  have h := Nat.lt_pow_succ_log_self one_lt_two n₀
  have h2 : n₀ + 2 ≤ 2 ^ (Nat.log 2 n₀ + 2) := by rw [pow_succ]; omega
  exact (Nat.clog_le_of_le_pow h2).trans (by omega)

/-- Certificate test-set size `certSize C n₀ = C * qpLog n₀ ^ 5 + qpLog n₀ + 5`. -/
@[expose] def certSize (C n₀ : ℕ) : ℕ :=
  C * qpLog n₀ ^ 5 + qpLog n₀ + 5

/-- Every `certSize C n₀` is at least `5`. -/
theorem five_le_certSize (C n₀ : ℕ) : 5 ≤ certSize C n₀ := by
  unfold certSize
  omega

scoped grind_pattern five_le_certSize => certSize C n₀

/-- Explicit degree-`5` polylogarithmic bound on `certSize C n₀`. -/
theorem certSize_le (C n₀ : ℕ) : certSize C n₀ ≤ (32 * C + 7) * (Nat.log 2 n₀ + 1) ^ 5 := by
  have hL := qpLog_le_two_mul n₀
  have hX : 1 ≤ Nat.log 2 n₀ + 1 := Nat.succ_pos _
  have hZ : Nat.log 2 n₀ + 1 ≤ (Nat.log 2 n₀ + 1) ^ 5 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right hX (by decide))
  have h5 : qpLog n₀ ^ 5 ≤ 32 * (Nat.log 2 n₀ + 1) ^ 5 := calc
    qpLog n₀ ^ 5 ≤ (2 * (Nat.log 2 n₀ + 1)) ^ 5 := Nat.pow_le_pow_left hL 5
    _ = 32 * (Nat.log 2 n₀ + 1) ^ 5 := by ring
  unfold certSize
  have hC := Nat.mul_le_mul_left C h5
  calc C * qpLog n₀ ^ 5 + qpLog n₀ + 5
      ≤ C * (32 * (Nat.log 2 n₀ + 1) ^ 5) + 7 * (Nat.log 2 n₀ + 1) ^ 5 := by omega
    _ = (32 * C + 7) * (Nat.log 2 n₀ + 1) ^ 5 := by ring

/-- Base floor `transBaseThreshold C' = 64 * (C' + 1) ^ 2` for the transitivity ceiling. -/
@[expose] def transBaseThreshold (C' : ℕ) : ℕ :=
  64 * (C' + 1) ^ 2

/-- Small-base threshold `baseThreshold C C' n₀ = 4 * certSize C n₀ + qpLog n₀ ^ 3 + 2 ^ 11 +
transBaseThreshold C'`. -/
@[expose] def baseThreshold (C C' n₀ : ℕ) : ℕ :=
  4 * certSize C n₀ + qpLog n₀ ^ 3 + 2 ^ 11 + transBaseThreshold C'

/-- `4 * certSize C n₀ ≤ baseThreshold C C' n₀`. -/
theorem four_mul_certSize_le (C C' n₀ : ℕ) : 4 * certSize C n₀ ≤ baseThreshold C C' n₀ := by
  unfold baseThreshold
  omega

/-- `transBaseThreshold C' ≤ baseThreshold C C' n₀`. -/
theorem transBaseThreshold_le (C C' n₀ : ℕ) : transBaseThreshold C' ≤ baseThreshold C C' n₀ := by
  unfold baseThreshold
  omega

scoped grind_pattern four_mul_certSize_le => baseThreshold C C' n₀
scoped grind_pattern transBaseThreshold_le => baseThreshold C C' n₀

/-- The Johnson label-invariant threshold `labelThreshold n₀` lies below
`baseThreshold C C' n₀`. -/
theorem labelThreshold_le_baseThreshold (C C' n₀ : ℕ) :
    labelThreshold n₀ ≤ baseThreshold C C' n₀ := by
  have h3 := Nat.pow_le_pow_left (log2_add_one_le_qpLog n₀) 3
  unfold labelThreshold baseThreshold
  rw [max_le_iff]
  constructor <;> omega

/-- Explicit degree-`5` polylogarithmic bound on `baseThreshold C C' n₀`. -/
theorem baseThreshold_le (C C' n₀ : ℕ) :
    baseThreshold C C' n₀ ≤
      (4 * (32 * C + 7) + 8 + 2048 + transBaseThreshold C') * (Nat.log 2 n₀ + 1) ^ 5 := by
  have hk := certSize_le C n₀
  have hL := qpLog_le_two_mul n₀
  have hX : 1 ≤ Nat.log 2 n₀ + 1 := Nat.succ_pos _
  have hZ1 : 1 ≤ (Nat.log 2 n₀ + 1) ^ 5 := Nat.one_le_pow _ _ hX
  have h3 : qpLog n₀ ^ 3 ≤ 8 * (Nat.log 2 n₀ + 1) ^ 5 := calc
    qpLog n₀ ^ 3 ≤ (2 * (Nat.log 2 n₀ + 1)) ^ 3 := Nat.pow_le_pow_left hL 3
    _ = 8 * (Nat.log 2 n₀ + 1) ^ 3 := by ring
    _ ≤ 8 * (Nat.log 2 n₀ + 1) ^ 5 :=
        Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hX (by decide))
  have hT : transBaseThreshold C' ≤ transBaseThreshold C' * (Nat.log 2 n₀ + 1) ^ 5 :=
    Nat.le_mul_of_pos_right _ hZ1
  unfold baseThreshold
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
  omega

/-- Union-cell bound `unionCellBound n₀ = 2 * (Nat.log 2 n₀ + 1) ^ 2` supplied by `LabelInv`
above `labelThreshold n₀`. -/
@[expose] def unionCellBound (n₀ : ℕ) : ℕ :=
  2 * (Nat.log 2 n₀ + 1) ^ 2

/-- Boundary value of `unionCellBound` at `0`. -/
@[simp, scoped grind =]
theorem unionCellBound_zero : unionCellBound 0 = 2 := by decide

/-- Boundary value of `unionCellBound` at `1`. -/
@[simp, scoped grind =]
theorem unionCellBound_one : unionCellBound 1 = 2 := by decide

/-- **Generalized quasipolynomial interface hypothesis** (covering both linear and polynomial-in-
`log` transitivity bounds such as `Transitivity.Tq`): `AltQuotientIso K` with monotone
`K n ≤ C * (Nat.log 2 n + 1) ^ 5`, and `TransitivityBound T` satisfying
`TBelow T (transBaseThreshold C')` and `T m ≤ j n₀` for all `m ≤ 2 * n₀`. -/
structure QPHyp (K T : ℕ → ℕ) (C C' : ℕ) (j : ℕ → ℕ) : Prop where
  /-- Alternating-quotient injectivity contract at `K`. -/
  iso : AltQuotient.AltQuotientIso K
  /-- Monotonicity of `K`. -/
  mono : Monotone K
  /-- Degree-`5` polylog upper bound on `K`. -/
  K_le : ∀ n, K n ≤ C * (Nat.log 2 n + 1) ^ 5
  /-- Multiple-transitivity bound contract at `T`. -/
  trans : AltQuotient.TransitivityBound T
  /-- Transitivity ceiling holds above `transBaseThreshold C'`. -/
  below : TBelow T (transBaseThreshold C')
  /-- Depth bound on all bases of size at most `2 * n₀`. -/
  depth_le : ∀ n₀ m, m ≤ 2 * n₀ → T m ≤ j n₀

/-- `QPHyp` supplies `CertThresholds K n₀ (certSize C n₀)` for every `n₀`. -/
theorem QPHyp.certThresholds {K T : ℕ → ℕ} {C C' : ℕ} {j : ℕ → ℕ} (h : QPHyp K T C C' j)
    (n₀ : ℕ) :
    CertThresholds K n₀ (certSize C n₀) := by
  have hL := log2_add_one_le_qpLog n₀
  refine ⟨h.iso, h.mono, five_le_certSize C n₀, ?_, ?_⟩
  · have h5 : C * (Nat.log 2 n₀ + 1) ^ 5 ≤ C * qpLog n₀ ^ 5 :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left hL 5)
    have hK := h.K_le n₀
    unfold certSize
    omega
  · have hk := five_le_certSize C n₀
    have hlt : n₀ < 2 ^ (Nat.log 2 n₀ + 1) := Nat.lt_pow_succ_log_self one_lt_two n₀
    have hle : 2 ^ (Nat.log 2 n₀ + 1) ≤ 2 ^ (certSize C n₀ - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold certSize at hk ⊢; omega)
    have hf := Cslib.ForMathlib.Nat.two_pow_le_factorial (by omega : 4 ≤ certSize C n₀)
    have he : 2 ^ certSize C n₀ = 2 ^ (certSize C n₀ - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hdiv : 2 ^ (certSize C n₀ - 1) ≤ (certSize C n₀).factorial / 2 :=
      (Nat.le_div_iff_mul_le two_pos).2 (he ▸ hf)
    omega

/-- `QPHyp` discharges `SharpThresholds K T n₀ (certSize C n₀) (baseThreshold C C' n₀)` for every
`n₀`. -/
theorem QPHyp.sharpThresholds {K T : ℕ → ℕ} {C C' : ℕ} {j : ℕ → ℕ} (h : QPHyp K T C C' j)
    (n₀ : ℕ) :
    SharpThresholds K T n₀ (certSize C n₀) (baseThreshold C C' n₀) :=
  ⟨h.certThresholds n₀, h.trans, four_mul_certSize_le C C' n₀,
    h.below.mono (transBaseThreshold_le C C' n₀)⟩

end ThresholdContracts

/-! ### 3. Unconditional CFSG-free instantiation (`Pyber.Kpy` and `Transitivity.Tq`) -/

section UnconditionalPyberWielandt

private theorem sq_le_two_pow {L : ℕ} (hL : 21 ≤ L) : 1024 * (L + 1) ^ 2 + 6 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L _ ih =>
    have h : 1024 * (L + 1 + 1) ^ 2 + 6 ≤ 2 * (1024 * (L + 1) ^ 2 + 6) := by nlinarith
    rw [pow_succ 2 L]
    omega

/-- **Unconditional transitivity ceiling for `Transitivity.Tq`:** above
`transBaseThreshold 181 = 64 * 182 ^ 2 > 2 ^ 21`, every `m' ≤ m` satisfies
`4 * Transitivity.Tq m' + 6 ≤ m`. -/
theorem tBelow_Tq : TBelow Transitivity.Tq (transBaseThreshold 181) := by
  intro m hm m' hm'
  have hm21 : 2 ^ 21 ≤ m := by
    unfold transBaseThreshold at hm
    omega
  have hL : 21 ≤ Nat.log 2 m := Nat.le_log_of_pow_le one_lt_two hm21
  have hp : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hmono : Transitivity.Tq m' ≤ 256 * (Nat.log 2 m + 1) ^ 2 := Transitivity.monotone_Tq hm'
  have h2 := sq_le_two_pow hL
  omega

/-- Concrete depth bound `pyberDepthBound n₀ = Transitivity.Tq (2 * n₀)`. -/
@[expose] def pyberDepthBound (n₀ : ℕ) : ℕ :=
  Transitivity.Tq (2 * n₀)

/-- Boundary value of `pyberDepthBound` at `0`. -/
@[simp, scoped grind =]
theorem pyberDepthBound_zero : pyberDepthBound 0 = 256 := by decide

/-- Boundary value of `pyberDepthBound` at `1`. -/
@[simp, scoped grind =]
theorem pyberDepthBound_one : pyberDepthBound 1 = 1024 := by decide

/-- Explicit quadratic-in-logarithm bound on `pyberDepthBound n₀`. -/
theorem pyberDepthBound_le (n₀ : ℕ) : pyberDepthBound n₀ ≤ 1024 * (Nat.log 2 n₀ + 1) ^ 2 := by
  have hlog : Nat.log 2 (2 * n₀) ≤ Nat.log 2 n₀ + 1 :=
    (Nat.log_mono_right (Nat.le_succ (2 * n₀))).trans
      (Cslib.ForMathlib.Nat.log_two_mul_add_one_le n₀)
  change 256 * (Nat.log 2 (2 * n₀) + 1) ^ 2 ≤ 1024 * (Nat.log 2 n₀ + 1) ^ 2
  calc 256 * (Nat.log 2 (2 * n₀) + 1) ^ 2
      ≤ 256 * (2 * (Nat.log 2 n₀ + 1)) ^ 2 :=
        Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 2)
    _ = 1024 * (Nat.log 2 n₀ + 1) ^ 2 := by ring

/-- **Unconditional CFSG-free interface discharge:** `Pyber.Kpy` (`altQuotientIso_pyber`) and
`Transitivity.Tq` (`transitivityBound_quad`) satisfy `QPHyp` at `(C, C') = (192, 181)`. -/
theorem qpHyp_pyber_wielandt :
    QPHyp Pyber.Kpy Transitivity.Tq 192 181 pyberDepthBound :=
  ⟨Pyber.altQuotientIso_pyber, Pyber.monotone_Kpy, fun _ => le_rfl,
    Transitivity.transitivityBound_quad, tBelow_Tq,
    fun _ _ hm => Transitivity.monotone_Tq hm⟩

/-- **Unconditional sharp thresholds** for Babai's dispatcher at every `n₀`, using Pyber's
Lemma 12 and the elementary quadratic transitivity bound. -/
theorem sharpThresholds_pyber_wielandt (n₀ : ℕ) :
    SharpThresholds Pyber.Kpy Transitivity.Tq n₀ (certSize 192 n₀) (baseThreshold 192 181 n₀) :=
  qpHyp_pyber_wielandt.sharpThresholds n₀

end UnconditionalPyberWielandt

/-! ### 4. Closed unconditional `2 ^ (c * (Nat.log 2 n + 1) ^ 8)` bounds -/

section ClosedBounds

/-- Concrete per-step branching and work budget at ambient size `n₀` for the unconditional
`Pyber.Kpy` / `Transitivity.Tq` thresholds (`C = 192`, `C' = 181`): combines the window margin
`n₀ + 2`, the small-base M3 factorial `min(baseThreshold 192 181 n₀, 2 * n₀)!`, the M4 orbital
Split-or-Johnson factor `(2 * n₀ + j) ^ j * max (2 * n₀) u!`, the M5 local-certificate and
alignment factor `C(2 * n₀, k) * k! * (2 * n₀) ^ j * u!`, and caller-supplied per-step work
`work n₀`. -/
@[expose] def babaiStepBudget (work : ℕ → ℕ) (n₀ : ℕ) : ℕ :=
  n₀ + 2 + (min (baseThreshold 192 181 n₀) (2 * n₀)).factorial +
    (2 * n₀ + pyberDepthBound n₀) ^ pyberDepthBound n₀ *
      max (2 * n₀) (unionCellBound n₀).factorial +
    (2 * n₀).choose (certSize 192 n₀) * (certSize 192 n₀).factorial *
      (2 * n₀) ^ pyberDepthBound n₀ * (unionCellBound n₀).factorial +
    work n₀

/-- `n₀ + 2 ≤ babaiStepBudget work n₀`. -/
theorem add_two_le_babaiStepBudget (work : ℕ → ℕ) (n₀ : ℕ) :
    n₀ + 2 ≤ babaiStepBudget work n₀ := by
  unfold babaiStepBudget
  omega

/-- `work n₀ ≤ babaiStepBudget work n₀`. -/
theorem work_le_babaiStepBudget (work : ℕ → ℕ) (n₀ : ℕ) :
    work n₀ ≤ babaiStepBudget work n₀ := by
  unfold babaiStepBudget
  omega

scoped grind_pattern add_two_le_babaiStepBudget => babaiStepBudget work n₀
scoped grind_pattern work_le_babaiStepBudget => babaiStepBudget work n₀

/-- Whenever per-step work satisfies a degree-`6` quasipolynomial bound
`work n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6)`, the full unconditional Babai step budget
`babaiStepBudget work` satisfies the same degree-`6` quasipolynomial bound. -/
theorem babaiStepBudget_quasiPoly {work : ℕ → ℕ}
    (hw : ∃ c, ∀ n, work n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6)) :
    ∃ c, ∀ n, babaiStepBudget work n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6) := by
  have h2n : QuasiPolyDeg 1 (fun n₀ => 2 * n₀) := (QuasiPolyDeg.const 1 2).mul id_quasiPoly
  have hk : PolyLogDeg 5 (certSize 192) := ⟨_, certSize_le 192⟩
  have hℓ : PolyLogDeg 5 (fun n₀ => min (baseThreshold 192 181 n₀) (2 * n₀)) :=
    ⟨_, fun n₀ => (Nat.min_le_left _ _).trans (baseThreshold_le 192 181 n₀)⟩
  have huPL : PolyLogDeg 2 unionCellBound := ⟨2, fun _ => le_rfl⟩
  have hjPL : PolyLogDeg 2 pyberDepthBound := ⟨1024, pyberDepthBound_le⟩
  have hm3 : QuasiPolyDeg 6 (fun n₀ => (min (baseThreshold 192 181 n₀) (2 * n₀)).factorial) :=
    QuasiPolyDeg.factorial hℓ
  have hu : QuasiPolyDeg 3 (fun n₀ => (unionCellBound n₀).factorial) :=
    QuasiPolyDeg.factorial huPL
  have hjpow : QuasiPolyDeg 3 (fun n₀ => (2 * n₀ + pyberDepthBound n₀) ^ pyberDepthBound n₀) :=
    QuasiPolyDeg.pow (h2n.add hjPL.quasiPoly) hjPL
  have hmax : QuasiPolyDeg 3 (fun n₀ => max (2 * n₀) (unionCellBound n₀).factorial) :=
    ((h2n.lift (by decide)).add hu).mono fun _ =>
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hm4 : QuasiPolyDeg 6 (fun n₀ => (2 * n₀ + pyberDepthBound n₀) ^ pyberDepthBound n₀ *
      max (2 * n₀) (unionCellBound n₀).factorial) :=
    (hjpow.mul hmax).lift (by decide)
  have hch : QuasiPolyDeg 6 (fun n₀ => (2 * n₀).choose (certSize 192 n₀)) :=
    (QuasiPolyDeg.pow h2n hk).mono fun _ => Nat.choose_le_pow _ _
  have hkf : QuasiPolyDeg 6 (fun n₀ => (certSize 192 n₀).factorial) := QuasiPolyDeg.factorial hk
  have h2nj : QuasiPolyDeg 6 (fun n₀ => (2 * n₀) ^ pyberDepthBound n₀) :=
    (QuasiPolyDeg.pow h2n hjPL).lift (by decide)
  have hm5 : QuasiPolyDeg 6 (fun n₀ => (2 * n₀).choose (certSize 192 n₀) *
      (certSize 192 n₀).factorial * (2 * n₀) ^ pyberDepthBound n₀ *
      (unionCellBound n₀).factorial) :=
    ((hch.mul hkf).mul h2nj).mul (hu.lift (by decide))
  have hbase : QuasiPolyDeg 6 (fun n₀ => n₀ + 2) :=
    (id_quasiPoly.add (QuasiPolyDeg.const 1 2)).lift (by decide)
  exact (((hbase.add hm3).add hm4).add hm5).add hw

/-- **Closed-form quasipolynomial potential bound:** if `Q ≤ 2 ^ (c₀ * (Nat.log 2 N + 1) ^ d)`,
then `(Measure.mk N none).pot Q 2 + Q ≤ 2 ^ ((306 * c₀ + 7) * (Nat.log 2 N + 1) ^ (d + 2))`. -/
theorem qp_pot_closed_le {N Q c₀ d : ℕ} (hQ : Q ≤ 2 ^ (c₀ * (Nat.log 2 N + 1) ^ d)) :
    (Measure.mk N none).pot Q 2 + Q ≤ 2 ^ ((306 * c₀ + 7) * (Nat.log 2 N + 1) ^ (d + 2)) := by
  set X := Nat.log 2 N + 1
  set Y := X ^ (d + 2)
  have hX1 : 1 ≤ X := Nat.succ_pos _
  have hXY : X ≤ Y := (pow_one X).symm.le.trans (Nat.pow_le_pow_right hX1 (by omega))
  have hdY : X ^ d ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have hY1 : 1 ≤ Y := hX1.trans hXY
  have hN : N + 1 ≤ 2 ^ X := Nat.lt_pow_succ_log_self one_lt_two N
  set B := (306 * c₀ + 5) * Y
  have hE := two_mul_potExp_none_le N
  have hQE : Q ^ (2 * potExp N (2 * N + 1)) ≤ 2 ^ (306 * c₀ * Y) := calc
    Q ^ (2 * potExp N (2 * N + 1))
        ≤ (2 ^ (c₀ * X ^ d)) ^ (2 * potExp N (2 * N + 1)) := Nat.pow_le_pow_left hQ _
    _ = 2 ^ (c₀ * X ^ d * (2 * potExp N (2 * N + 1))) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (306 * c₀ * Y) := Nat.pow_le_pow_right two_pos <| calc
          c₀ * X ^ d * (2 * potExp N (2 * N + 1))
              ≤ c₀ * X ^ d * (306 * X ^ 2) := Nat.mul_le_mul_left _ hE
          _ = 306 * c₀ * (X ^ d * X ^ 2) := by ring
          _ = 306 * c₀ * Y := by simp only [Y, pow_add]
  have h2N : 2 * N + 2 ≤ 2 ^ (2 * Y) := calc
    2 * N + 2 = 2 * (N + 1) := by ring
    _ ≤ 2 * 2 ^ X := Nat.mul_le_mul_left 2 hN
    _ = 2 ^ (X + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (2 * Y) := Nat.pow_le_pow_right two_pos (by omega)
  have hN2 : N ^ 2 ≤ 2 ^ (2 * Y) := calc
    N ^ 2 ≤ (2 ^ X) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ = 2 ^ (2 * X) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 * Y) := Nat.pow_le_pow_right two_pos (by omega)
  have hpot : (Measure.mk N none).pot Q 2 ≤ 2 ^ B := calc
    (Measure.mk N none).pot Q 2
        = (2 * N + 2) * N ^ 2 * Q ^ (2 * potExp N (2 * N + 1)) := by
          simp only [Measure.pot_mk_none, pot]; ring
    _ ≤ 2 ^ (2 * Y) * 2 ^ (2 * Y) * 2 ^ (306 * c₀ * Y) :=
        Nat.mul_le_mul (Nat.mul_le_mul h2N hN2) hQE
    _ = 2 ^ (2 * Y + 2 * Y + 306 * c₀ * Y) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right two_pos (by simp only [B]; nlinarith)
  have hQle : Q ≤ 2 ^ B :=
    hQ.trans (Nat.pow_le_pow_right two_pos (by simp only [B]; nlinarith))
  calc (Measure.mk N none).pot Q 2 + Q ≤ 2 ^ B * 2 := by omega
    _ = 2 ^ (B + 1) := (pow_succ 2 B).symm
    _ ≤ 2 ^ ((306 * c₀ + 7) * Y) := Nat.pow_le_pow_right two_pos (by simp only [B]; nlinarith)

/-- Any degree-`6` quasipolynomial step budget `Q` yields a degree-`8` quasipolynomial
potential bound `(Measure.mk N none).pot (Q N) 2 + Q N`. -/
theorem quasipoly_pot_eight {Q : ℕ → ℕ}
    (hQ : ∃ c, ∀ n, Q n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6)) :
    ∃ c, ∀ N, (Measure.mk N none).pot (Q N) 2 + Q N ≤ 2 ^ (c * (Nat.log 2 N + 1) ^ 8) :=
  let ⟨c₀, hc₀⟩ := hQ
  ⟨306 * c₀ + 7, fun N => qp_pot_closed_le (hc₀ N)⟩

/-- **Unconditional quasipolynomial step-count and stack-depth bounds:** for any per-step work
bound `work n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6)`, there exists a constant `c : ℕ` such that for
every ambient size `n₀` and every recursion system governed by
`RecStep (babaiStepBudget work n₀) (certSize 192 n₀)` (with no unproved group-theoretic
hypotheses and no CFSG axioms), every start state on at most `n₀` points satisfies:
* `cost x ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8)`;
* `depth x ≤ n₀ * (2 * n₀ + 2) + (2 * n₀ + 1) ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8)`. -/
theorem unconditional_recurrence_bounds {work : ℕ → ℕ}
    (hw : ∃ c, ∀ n, work n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ 6)) :
    ∃ c : ℕ, ∀ (n₀ : ℕ) {α : Type*} (μ : α → Measure) (cost depth : α → ℕ)
      (hstep : ∀ x : α, RecStep (babaiStepBudget work n₀) (certSize 192 n₀) μ cost x),
      (∀ x : α, (μ x).effBase ≤ 2 * n₀ + 1) →
      (∀ x : α, depth x ≤
        (((hstep x).children ++ (hstep x).certCalls ++ (hstep x).halfCalls).map
          fun y => depth y + 1).foldr max 0) →
      ∀ x : α, (μ x).win ≤ n₀ →
        cost x ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8) ∧
        depth x ≤ n₀ * (2 * n₀ + 2) + (2 * n₀ + 1) ∧
        depth x ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8) := by
  obtain ⟨c₁, hc₁⟩ := quasipoly_pot_eight (babaiStepBudget_quasiPoly hw)
  have hrank_qp : QuasiPolyDeg 8 (fun n₀ => n₀ * (2 * n₀ + 2) + (2 * n₀ + 1)) := by
    have hpoly : QuasiPolyDeg 1 (fun n₀ => 4 * (n₀ + 1) ^ 2) := poly_quasiPoly 4 2
    exact (hpoly.mono fun n₀ => by nlinarith).lift (by decide)
  obtain ⟨c₂, hc₂⟩ := hrank_qp
  refine ⟨max c₁ c₂, fun n₀ α μ cost depth hstep heff hdepth x hwin => ?_⟩
  have hk2 : 2 ≤ certSize 192 n₀ := by grind
  have hQ2 : 2 ≤ babaiStepBudget work n₀ := by grind
  have hcost_pot : cost x ≤ (Measure.mk n₀ none).pot (babaiStepBudget work n₀) 2 +
      babaiStepBudget work n₀ := by
    have h1 := cost_le_pot_add hk2 hQ2 hstep x
    have hmono : (μ x).pot (babaiStepBudget work n₀) 2 ≤
        (Measure.mk n₀ none).pot (babaiStepBudget work n₀) 2 :=
      pot_mono hwin (heff x)
    omega
  have hdepth_rk : depth x ≤ n₀ * (2 * n₀ + 2) + (2 * n₀ + 1) :=
    (depth_le_rank hk2 hstep heff hdepth x).trans
      (Measure.rank_le_of_bounds hwin (heff x))
  have hle1 : 2 ^ (c₁ * (Nat.log 2 n₀ + 1) ^ 8) ≤
      2 ^ (max c₁ c₂ * (Nat.log 2 n₀ + 1) ^ 8) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left c₁ c₂))
  have hle2 : 2 ^ (c₂ * (Nat.log 2 n₀ + 1) ^ 8) ≤
      2 ^ (max c₁ c₂ * (Nat.log 2 n₀ + 1) ^ 8) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right c₁ c₂))
  exact ⟨hcost_pot.trans ((hc₁ n₀).trans hle1), hdepth_rk,
    hdepth_rk.trans ((hc₂ n₀).trans hle2)⟩

/-- Polynomial-work specialization of `unconditional_recurrence_bounds`. -/
theorem unconditional_recurrence_bounds_of_poly (cw dw : ℕ) :
    ∃ c : ℕ, ∀ (n₀ : ℕ) {α : Type*} (μ : α → Measure) (cost depth : α → ℕ)
      (hstep : ∀ x : α,
        RecStep (babaiStepBudget (fun n => cw * (n + 1) ^ dw) n₀) (certSize 192 n₀) μ cost x),
      (∀ x : α, (μ x).effBase ≤ 2 * n₀ + 1) →
      (∀ x : α, depth x ≤
        (((hstep x).children ++ (hstep x).certCalls ++ (hstep x).halfCalls).map
          fun y => depth y + 1).foldr max 0) →
      ∀ x : α, (μ x).win ≤ n₀ →
        cost x ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8) ∧
        depth x ≤ n₀ * (2 * n₀ + 2) + (2 * n₀ + 1) ∧
        depth x ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8) :=
  unconditional_recurrence_bounds ((poly_quasiPoly cw dw).lift (by decide))

/-- **Multi-tape `iterateWhile` runtime closure:** for any `1 ≤ d`, if step count `r` and max
encoded stack size `l` both satisfy degree-`d` quasipolynomial bounds, then
`c_tm * (r L + 1) * (l L + L + 1) ^ d_tm` also satisfies a degree-`d` quasipolynomial bound. -/
theorem quasipoly_iterateWhile_bound {d : ℕ} (hd : 1 ≤ d) {r l : ℕ → ℕ}
    (hr : ∃ c, ∀ n, r n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ d))
    (hl : ∃ c, ∀ n, l n ≤ 2 ^ (c * (Nat.log 2 n + 1) ^ d))
    (c_tm d_tm : ℕ) :
    ∃ c, ∀ L, c_tm * (r L + 1) * (l L + L + 1) ^ d_tm ≤ 2 ^ (c * (Nat.log 2 L + 1) ^ d) :=
  ((QuasiPolyDeg.const d c_tm).mul (QuasiPolyDeg.add hr (QuasiPolyDeg.const d 1))).mul
    (((QuasiPolyDeg.add hl (id_quasiPoly.lift hd)).add (QuasiPolyDeg.const d 1)).pow_const d_tm)

end ClosedBounds

/-! ### 5. Inline boundary witnesses (`n = 0, 1, 2`, small regimes, non-vacuity) -/

-- Concrete threshold values at `n = 0, 1, 2`, including `Nat.log 2 0 = 0`.
private example :
    qpLog 0 = 1 ∧ qpLog 1 = 2 ∧ qpLog 2 = 2 ∧
      unionCellBound 0 = 2 ∧ unionCellBound 1 = 2 ∧ pyberDepthBound 0 = 256 ∧
      5 ≤ certSize 192 0 ∧ 4 * certSize 192 2 ≤ baseThreshold 192 181 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by grind,
    four_mul_certSize_le 192 181 2⟩

-- Unconditional `SharpThresholds` at small window/base regimes `n₀ = 0, 1, 2`.
private example :
    SharpThresholds Pyber.Kpy Transitivity.Tq 0 (certSize 192 0) (baseThreshold 192 181 0) ∧
    SharpThresholds Pyber.Kpy Transitivity.Tq 1 (certSize 192 1) (baseThreshold 192 181 1) ∧
    SharpThresholds Pyber.Kpy Transitivity.Tq 2 (certSize 192 2) (baseThreshold 192 181 2) :=
  ⟨sharpThresholds_pyber_wielandt 0, sharpThresholds_pyber_wielandt 1,
    sharpThresholds_pyber_wielandt 2⟩

-- Non-vacuity witness for `unconditional_recurrence_bounds_of_poly` on a leaf-only recursion.
private example :
    ∃ c : ℕ, ∀ n₀ : ℕ,
      1 ≤ 2 ^ (c * (Nat.log 2 n₀ + 1) ^ 8) ∧ 0 ≤ n₀ * (2 * n₀ + 2) + (2 * n₀ + 1) := by
  obtain ⟨c, hc⟩ := unconditional_recurrence_bounds_of_poly 1 0
  refine ⟨c, fun n₀ => ?_⟩
  let μ : Unit → Measure := fun _ => Measure.mk n₀ none
  have hstep : ∀ u : Unit,
      RecStep (babaiStepBudget (fun n => 1 * (n + 1) ^ 0) n₀) (certSize 192 n₀) μ
        (fun _ => 1) u := fun _ =>
    { macroCase := .base
      baseSize := 0
      factor := 0
      work := 1
      children := []
      certCalls := []
      halfCalls := []
      work_le := (by simp : 1 ≤ 1 * (n₀ + 1) ^ 0).trans
        (work_le_babaiStepBudget (fun n => 1 * (n + 1) ^ 0) n₀)
      budget_le := Nat.zero_le _
      child_budget := ⟨by simp, by simp, by simp⟩
      unhinted_case := fun _ => Or.inl rfl
      hinted_case := fun _ h => by simp [μ] at h
      base_factor := fun _ => rfl
      free_factor := fun _ => Nat.zero_le _
      small_base := fun _ => Nat.zero_le _
      zero_win_counted := fun _ => ⟨rfl, rfl⟩
      cert_measure := fun _ h => by cases h
      half_measure := fun _ h => by cases h
      cost_le := by simp }
  obtain ⟨hcost, hdep, -⟩ :=
    hc n₀ μ (fun _ => 1) (fun _ => 0) hstep (fun _ => le_rfl) (fun _ => Nat.zero_le _) () le_rfl
  exact ⟨hcost, hdep⟩

-- Non-leaf 1-step witness for `unconditional_recurrence_bounds_of_poly` exercising a recursive
-- `.chain` child and a counted halving call on a `Bool`-indexed system (`depth = 1`, `cost = 5`).
private example :
    ∃ c : ℕ, ∀ n₀ : ℕ,
      5 ≤ 2 ^ (c * (Nat.log 2 (n₀ + 2) + 1) ^ 8) ∧
        1 ≤ (n₀ + 2) * (2 * (n₀ + 2) + 2) + (2 * (n₀ + 2) + 1) := by
  obtain ⟨c, hc⟩ := unconditional_recurrence_bounds_of_poly 1 0
  refine ⟨c, fun n₀ => ?_⟩
  let Q := babaiStepBudget (fun n => 1 * (n + 1) ^ 0) (n₀ + 2)
  have hQ2 : 2 ≤ Q := by grind
  have h1Q : 1 ≤ Q := by omega
  let μ : Bool → Measure := fun b => if b then Measure.mk (n₀ + 2) none else Measure.mk 1 none
  let cost : Bool → ℕ := fun b => if b then 5 else 1
  let depth : Bool → ℕ := fun b => if b then 1 else 0
  let hstep : ∀ b : Bool, RecStep Q (certSize 192 (n₀ + 2)) μ cost b := fun
    | false =>
      { macroCase := .base
        baseSize := 0
        factor := 0
        work := 1
        children := []
        certCalls := []
        halfCalls := []
        work_le := h1Q
        budget_le := Nat.zero_le _
        child_budget := ⟨by simp, by simp, by simp⟩
        unhinted_case := fun _ => Or.inl rfl
        hinted_case := fun _ h => by simp [μ] at h
        base_factor := fun _ => rfl
        free_factor := fun _ => Nat.zero_le _
        small_base := fun _ => Nat.zero_le _
        zero_win_counted := fun _ => ⟨rfl, rfl⟩
        cert_measure := fun _ h => by cases h
        half_measure := fun _ h => by cases h
        cost_le := by simp [cost] }
    | true =>
      { macroCase := .chain, baseSize := 0, factor := 1, work := 1
        children := [false], certCalls := [], halfCalls := [false]
        work_le := h1Q
        budget_le := by
          dsimp only [List.length_nil, List.length_cons]
          nlinarith
        child_budget := ⟨by simp [μ], by simp [μ, MacroCase.childPred, ChainChild], by simp [μ]⟩
        unhinted_case := fun _ => Or.inr (Or.inl rfl)
        hinted_case := fun _ h => by simp [μ] at h
        base_factor := fun h => by cases h
        free_factor := fun _ => le_rfl
        small_base := fun _ => le_rfl
        zero_win_counted := fun h => by simp [μ] at h
        cert_measure := fun _ h => by cases h
        half_measure := fun y hy => by
          simp only [List.mem_singleton] at hy
          subst hy
          simp [μ]
        cost_le := by simp [cost] }
  obtain ⟨hcost, hdep, -⟩ := hc (n₀ + 2) μ cost depth hstep
    (fun b => by cases b <;> simp [μ])
    (fun b => by cases b <;> simp [hstep, depth]) true (by simp [μ])
  exact ⟨hcost, hdep⟩

end Cslib.Algorithms.GraphIsomorphism.Babai.Recursion
