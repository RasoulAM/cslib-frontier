/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.MinimumOrderCertificate
public import CslibFrontierTests.TIDA060021BoardIdeal
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # TIDA-060021: which requirements force a filter of order 4?

`CslibFrontierTests.TIDA060021MinimumOrder` and `CslibFrontierTests.TIDA060021Order3` show that the
normalized magnitude bands of TIDUEH7B Table 1 (p. 2) need order 3 and no more, while TI's design
has order 4. This file asks what else would force order 4. Three kinds of requirement are kept
apart.

## (a) What TI states

* **The order itself.** Table 1 (p. 2) lists "Filter order: 4th-order" and the quality factors
  `0.556` and `1.06` of two sections. Two sections with different quality factors above `1 / 2` are
  two different pairs of complex poles, hence order at least 4:
  `four_le_natDegree_of_table1`. This is true and says little: these rows describe the design that
  was chosen.
* **The response type.** §2.2.2 (p. 4) says that a `0.05°` equiripple linear-phase response was
  chosen. Together with the cut-off (`1.04 MHz`), the attenuation (`40 dB` from `4.53 MHz` on, both
  Table 1) and the chosen topology this does force order 4.
  `four_le_natDegree_of_meetsStated_allPole`: if `Q` is any real polynomial and `k / Q` meets
  `MeetsStated`, then `deg Q ≥ 4`. The proof allows a phase error of `0.5°`, ten times TI's figure.
  `isLeast_allPole_order`: order 4 suffices, with TI's own resistors.

  Two things in this statement are readings, not quotations. *The class:* `k / Q` has no finite
  zeros. That is the form of the multiple-feedback section that TI chose (§2.2.1 and equation (1),
  p. 3) with an ideal op amp, and of every cascade of such sections with simple RC sections.
  *The bands:* the guide names no frequency range for the `0.05°` and no reference level for the
  `40 dB`. Here the phase is linear over the pass band `[0, 1.04 MHz]`, the cut-off is a half-power
  frequency of at least `1.04 MHz`, and levels are relative to DC.
* **Without the topology it does not force order 4.** `order_three_meetsStated`: a third-order
  filter with a pair of zeros on the imaginary axis meets the same figures.

The remaining statements of the guide are about circuits, not about a transfer function's order
(gain `40 dB`, input impedance `412 Ω`, no inversion, supply range), or have no number ("minimal
overshoot and ringing", "low-distortion and low-noise", p. 1).

## (b) What TI reports for the finished board

Nothing in the guide's results (§3.2.2, pp. 6–8) excludes order 3 as far as we can tell. The
frequency response (Figure 6) is drawn down to `-30 dB` only, and noise and distortion are not
properties of the order. TI's component values miss the stated attenuation relative to DC
(`CslibFrontierTests.TIDA060021Board.ideal_stopband_violation`: just under `40 dB` at `4.53 MHz`
with the op-amp macromodel; numerically `33.6 dB` with ideal op amps), so the design that attains
`isLeast_allPole_order` has all four filter capacitors increased by a quarter. The phase of TI's own
values is numerically within `0.05°` of linear up to `1.04 MHz` with ideal op amps, and within
`0.7°` with the macromodel.

## (c) A requirement that we invent

For the magnitude alone and for **every** real-rational transfer function, order 3 is better than
the board until far into the stop band. `isLeast_order_meetsFarStopband`: `3 dB` up to `1.04 MHz`
and `165 dB` from `200 MHz` on need order 4, and TI's values meet them, with ideal op amps and with
the macromodel (`board_meetsFarStopband`). These numbers were chosen so that order 3 fails. They
are no evidence of why TI chose order 4, and no board attenuates by `165 dB` at `200 MHz`: this
only locates where the order starts to matter for the magnitude.

Largest attenuation from `f` on, for a pass band with `3 dB` up to `1.04 MHz` (untrusted numerics;
order 3 is the elliptic bound, the board is `idealText`):

| `f` | order 3, any zeros | order 3, no zeros | board, macromodel | board, ideal op amps |
|---|---|---|---|---|
| `4.53 MHz` | `62.1 dB` | `50.0 dB` | `39.5 dB` | `33.6 dB` |
| `15.16 MHz` | `93.9 dB` | `81.8 dB` | `81.5 dB` | `75.9 dB` |
| `45.3 MHz` | `122.4 dB` | `110.4 dB` | `119.0 dB` | `114.0 dB` |
| `100 MHz` | `143.0 dB` | `131.0 dB` | `151.6 dB` | `141.5 dB` |
| `200 MHz` | `161.1 dB` | `149.1 dB` | `182.4 dB` | `165.6 dB` |

## Not proved

If "pass-band ripple `< 1 dB`" is read as at most `1 dB` of loss up to `1.04 MHz`, a numerical
search over stable third-order filters with arbitrary zeros found no phase error below `0.30°`
together with `40 dB` from `4.53 MHz` on, and fourth-order filters with `0.003°`. So that reading
seems to force order 4 in every topology. It is not proved here, and TI's board does not meet it
(`CslibFrontierTests.TIDA060021Board.ideal_droop`: `2.9 dB` of loss at `1.04 MHz`).

## The proof for all-pole filters

Normalize `Q (0) = 1` and take the cut-off as the unit of frequency; let `z` be the denominator. An
order of at most 3 leaves three real coefficients, so `z` at the cut-off and at its half determine
`z` at the quarter and at `453 / 104`. Four conditions remain (`Conditions`): `|z|² ≤ 2` at the
cut-off and at its half, `|z|² ≥ 10⁴` at `453 / 104`, and `arg z (2 ω) ≈ 2 arg z (ω)` for the two
pairs, which is what a linear phase means. The kernel shows by bisection of a cube, about 5000
pieces, that they cannot hold together (`excluded_check`, integer interval arithmetic).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021FourthOrder

open Real Polynomial Complex Cslib.ForMathlib.Polynomial Cslib.ForMathlib.Complex
  Cslib.LinearAlgebra Cslib.RealRoot

/-! ### The stated figures -/

/-- The transfer function `P / Q` at the frequency `f` in hertz, relative to its value at DC. -/
noncomputable def relResponse (P Q : ℝ[X]) (f : ℝ) : ℂ :=
  aeval (((2 * π * f : ℝ) : ℂ) * I) P / aeval (((2 * π * f : ℝ) : ℂ) * I) Q /
    (aeval (0 : ℂ) P / aeval (0 : ℂ) Q)

/-- **TI's figures for the response**, with a phase tolerance `δ` (TI: `0.05°`, `π / 3600`):
no loss above half power up to `1.04 MHz`; `40 dB` from `4.53 MHz` on; and a phase within `δ` of
linear, a pure delay `τ`, up to `1.04 MHz`. All levels are relative to DC. See the module
documentation for what is quoted and what is a reading. -/
structure MeetsStated (δ : ℝ) (P Q : ℝ[X]) : Prop where
  /-- The gain at DC is not zero. -/
  num_zero : P.eval 0 ≠ 0
  /-- There is no pole at DC. -/
  den_zero : Q.eval 0 ≠ 0
  /-- The half-power frequency is at least `1.04 MHz`. -/
  cutoff : ∀ f ∈ Set.Icc (0 : ℝ) 1040000, 1 ≤ 2 * ‖relResponse P Q f‖ ^ 2
  /-- `40 dB` of attenuation from `4.53 MHz` on. -/
  stop : ∀ f ∈ Set.Ici (4530000 : ℝ), aeval (((2 * π * f : ℝ) : ℂ) * I) Q ≠ 0 ∧
    ‖relResponse P Q f‖ ≤ 1 / 100
  /-- The phase is linear up to `δ` in the pass band. -/
  phase : ∃ τ : ℝ, ∀ f ∈ Set.Icc (0 : ℝ) 1040000,
    |arg (relResponse P Q f * exp (((2 * π * f * τ : ℝ) : ℂ) * I))| ≤ δ

/-- A larger phase tolerance is a weaker requirement. -/
theorem MeetsStated.mono {δ δ' : ℝ} {P Q : ℝ[X]} (h : MeetsStated δ P Q) (hδ : δ ≤ δ') :
    MeetsStated δ' P Q :=
  { h with phase := h.phase.imp fun _ ht f hf => (ht f hf).trans hδ }

/-! ### Interval arithmetic over the integers -/

/-- A closed interval with integer ends. -/
structure Ivl where
  /-- The lower end. -/
  lo : ℤ
  /-- The upper end. -/
  hi : ℤ

namespace Ivl

/-- The real `x` lies in the interval. -/
def Mem (x : ℝ) (I : Ivl) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ I.hi

/-- Sums. -/
def add (I J : Ivl) : Ivl := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Differences. -/
def sub (I J : Ivl) : Ivl := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- The integer combination `k x + m`. -/
def lin (k m : ℤ) (I : Ivl) : Ivl :=
  if 0 ≤ k then ⟨k * I.lo + m, k * I.hi + m⟩ else ⟨k * I.hi + m, k * I.lo + m⟩

/-- Products. -/
def mul (I J : Ivl) : Ivl :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩

/-- Squares. -/
def sq (I : Ivl) : Ivl :=
  if 0 ≤ I.lo then ⟨I.lo * I.lo, I.hi * I.hi⟩
  else if I.hi ≤ 0 then ⟨I.hi * I.hi, I.lo * I.lo⟩
  else ⟨0, max (I.lo * I.lo) (I.hi * I.hi)⟩

variable {x y : ℝ} {I J : Ivl}

theorem Mem.add (hx : I.Mem x) (hy : J.Mem y) : (I.add J).Mem (x + y) := by
  simp only [Mem, Ivl.add] at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem Mem.sub (hx : I.Mem x) (hy : J.Mem y) : (I.sub J).Mem (x - y) := by
  simp only [Mem, Ivl.sub] at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem Mem.lin (k m : ℤ) (hx : I.Mem x) : (I.lin k m).Mem (k * x + m) := by
  simp only [Mem, Ivl.lin] at *
  split_ifs with hk
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hk).le
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]

theorem Mem.mul (hx : I.Mem x) (hy : J.Mem y) : (I.mul J).Mem (x * y) := by
  simp only [Mem, Ivl.mul] at *
  push_cast
  have h (u : ℝ) : min (I.lo * u) (I.hi * u) ≤ x * u ∧ x * u ≤ max (I.lo * u) (I.hi * u) := by
    rcases le_total 0 u with hu | hu
    · exact ⟨min_le_of_left_le (by nlinarith [hx.1]), le_max_of_le_right (by nlinarith [hx.2])⟩
    · exact ⟨min_le_of_right_le (by nlinarith [hx.2]), le_max_of_le_left (by nlinarith [hx.1])⟩
  have h1 := h J.lo
  have h2 := h J.hi
  rcases le_total 0 x with hx0 | hx0
  · have h3 : x * J.lo ≤ x * y := by nlinarith [hy.1]
    have h4 : x * y ≤ x * J.hi := by nlinarith [hy.2]
    grind
  · have h3 : x * J.hi ≤ x * y := by nlinarith [hy.2]
    have h4 : x * y ≤ x * J.lo := by nlinarith [hy.1]
    grind

theorem Mem.sq (hx : I.Mem x) : I.sq.Mem (x ^ 2) := by
  simp only [Mem, Ivl.sq] at *
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ I.lo := by exact_mod_cast h1
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]
  · have : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]
  · push_cast
    refine ⟨sq_nonneg x, ?_⟩
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (by nlinarith [hx.2])
    · exact le_max_of_le_left (by nlinarith [hx.1])

end Ivl

/-! ### No third-order all-pole response -/

/-- Whether interval arithmetic leaves room for `|Im w| ≤ 131 / 5000 * Re w` with
`w = (A + i B) (A' - i B')²`. The factor is an upper bound of `tan (π / 120)`, three times the
phase tolerance `0.5°`. -/
def phaseCanHold (A B A' B' : Ivl) : Bool :=
  let P := A'.sq.sub B'.sq
  let Q := (A'.mul B').lin 2 0
  let re := (A.mul P).add (B.mul Q)
  let im := (B.mul P).sub (A.mul Q)
  decide (5000 * im.lo ≤ 131 * re.hi) && decide (-(131 * re.hi) ≤ 5000 * im.hi)

/-- The denominator of the box coordinates. -/
def unit : ℤ := 16384

/-- Whether interval arithmetic leaves room, on the box, for all the conditions: with `z ω` the
normalized denominator at `ω` times the cut-off, `a = Re z 1`, `b = Im z 1`, `c = Im z (1 / 2)`,
all times `unit`. -/
def canHold (a b c : Ivl) : Bool :=
  let a₂ := a.lin 1 (3 * unit)
  let c₂ := c.lin 4 0
  decide ((a.sq.add b.sq).lo ≤ 2 * unit ^ 2) &&
  decide ((a₂.sq.add c₂.sq).lo ≤ 32 * unit ^ 2) &&
  decide (9 * 10 ^ 4 * 10816 ^ 3 * unit ^ 2 ≤
    (((a.lin 205209 (-194393 * unit)).sq.lin (9 * 10816) 0).add
      (((c.lin (-1555144) 0).add (b.lin 810020 0)).sq.lin 205209 0)).hi) &&
  phaseCanHold a b a₂ c₂ &&
  phaseCanHold a₂ c₂ (a.lin 1 (15 * unit)) ((c.lin 10 0).sub b)

/-- `k x`, where the kernel first evaluates the integer `x` to a literal. -/
def force (x : ℤ) (k : ℤ → Bool) : Bool :=
  match x with
  | .ofNat 0 => k 0
  | .ofNat (n + 1) => k (.ofNat (Nat.succ n))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (Nat.succ n))

private theorem force_eq (x : ℤ) (k : ℤ → Bool) : force x k = k x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

/-- Bisection: the conditions fail on the whole box. -/
def excluded : ℕ → Ivl → Ivl → Ivl → Bool
  | 0, _, _, _ => false
  | n + 1, a, b, c =>
    !canHold a b c ||
      if a.hi - a.lo ≤ 4 * (c.hi - c.lo) ∧ b.hi - b.lo ≤ 4 * (c.hi - c.lo) then
        force ((c.lo + c.hi) / 2) fun m => excluded n a b ⟨c.lo, m⟩ && excluded n a b ⟨m, c.hi⟩
      else if a.hi - a.lo ≤ b.hi - b.lo then
        force ((b.lo + b.hi) / 2) fun m => excluded n a ⟨b.lo, m⟩ c && excluded n a ⟨m, b.hi⟩ c
      else
        force ((a.lo + a.hi) / 2) fun m => excluded n ⟨a.lo, m⟩ b c && excluded n ⟨m, a.hi⟩ b c

/-- The kernel's search: no point of the half cube of half side `23 / 16`. -/
theorem excluded_check :
    excluded 32 ⟨-23552, 23552⟩ ⟨-23552, 23552⟩ ⟨0, 23552⟩ = true := by
  decide +kernel

/-- The conditions of `canHold` at a point, for the normalized denominator `z`: the half-power
condition at the cut-off and at half of it, the attenuation at `453 / 104` times the cut-off, and
the two phase conditions. `(a, b) = z 1`, `(a₂, c) = z (1 / 2)`, `(a₄, c₄) = z (1 / 4)`. -/
structure Conditions (a b c : ℝ) : Prop where
  /-- Half power at the cut-off. -/
  half : a ^ 2 + b ^ 2 ≤ 2
  /-- Half power at half the cut-off. -/
  quarter : ((3 + a) / 4) ^ 2 + c ^ 2 ≤ 2
  /-- `40 dB` at `453 / 104` times the cut-off. -/
  stop : 10 ^ 4 ≤ (1 - 205209 / 10816 * (1 - a)) ^ 2 +
    205209 / 10816 * ((8 * c - b) / 3 - 205209 / 10816 * ((8 * c - 4 * b) / 3)) ^ 2
  /-- The phase at the cut-off is twice that at its half, within `1.5°`. -/
  phase₁ : 5000 * |b * (((3 + a) / 4) ^ 2 - c ^ 2) - 2 * a * ((3 + a) / 4) * c| ≤
    131 * (a * (((3 + a) / 4) ^ 2 - c ^ 2) + 2 * b * ((3 + a) / 4) * c)
  /-- The phase at half the cut-off is twice that at its quarter, within `1.5°`. -/
  phase₂ : 5000 * |c * (((15 + a) / 16) ^ 2 - ((10 * c - b) / 16) ^ 2) -
      2 * ((3 + a) / 4) * ((15 + a) / 16) * ((10 * c - b) / 16)| ≤
    131 * ((3 + a) / 4 * (((15 + a) / 16) ^ 2 - ((10 * c - b) / 16) ^ 2) +
      2 * c * ((15 + a) / 16) * ((10 * c - b) / 16))

private theorem phaseCanHold_of_mem {A B A' B' : Ivl} {a b a' b' : ℝ} (hA : A.Mem a) (hB : B.Mem b)
    (hA' : A'.Mem a') (hB' : B'.Mem b')
    (h : 5000 * |b * (a' ^ 2 - b' ^ 2) - 2 * a * a' * b'| ≤
      131 * (a * (a' ^ 2 - b' ^ 2) + 2 * b * a' * b')) : phaseCanHold A B A' B' = true := by
  have hP := hA'.sq.sub hB'.sq
  have hQ := (hA'.mul hB').lin 2 0
  have hre := ((hA.mul hP).add (hB.mul hQ)).2
  have him := (hB.mul hP).sub (hA.mul hQ)
  have h1 := him.1
  have h2 := him.2
  have h3 := (abs_le.1 (show |b * (a' ^ 2 - b' ^ 2) - 2 * a * a' * b'| ≤
    131 * (a * (a' ^ 2 - b' ^ 2) + 2 * b * a' * b') / 5000 by linarith))
  simp only [phaseCanHold, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rify
    push_cast at *
    linarith [h3.2]
  · rify
    push_cast at *
    linarith [h3.1]

private theorem canHold_of_mem {A B C : Ivl} {a b c : ℝ} (hA : A.Mem (16384 * a))
    (hB : B.Mem (16384 * b)) (hC : C.Mem (16384 * c)) (h : Conditions a b c) :
    canHold A B C = true := by
  have hA₂ := hA.lin 1 (3 * unit)
  have hC₂ := hC.lin 4 0
  have hA₄ := hA.lin 1 (15 * unit)
  have hC₄ := (hC.lin 10 0).sub hB
  have h1 := (hA.sq.add hB.sq).1
  have h2 := (hA₂.sq.add hC₂.sq).1
  have h3 := (((hA.lin 205209 (-194393 * unit)).sq.lin (9 * 10816) 0).add
      (((hC.lin (-1555144) 0).add (hB.lin 810020 0)).sq.lin 205209 0)).2
  simp only [canHold, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rify
    simp only [unit] at *
    push_cast at *
    nlinarith [h.half]
  · rify
    simp only [unit] at *
    push_cast at *
    nlinarith [h.quarter]
  · rify
    refine le_trans ?_ h3
    have := h.stop
    simp only [unit]
    push_cast
    nlinarith
  · refine phaseCanHold_of_mem hA hB hA₂ hC₂ ?_
    have := mul_le_mul_of_nonneg_left h.phase₁ (show (0 : ℝ) ≤ 16 * 16384 ^ 3 by positivity)
    rw [mul_left_comm, ← abs_of_nonneg (show (0 : ℝ) ≤ 16 * 16384 ^ 3 by positivity), ← abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 16 * 16384 ^ 3 by positivity)] at this
    simp only [unit]
    push_cast
    convert this using 1
    · congr 2
      ring
    · ring
  · refine phaseCanHold_of_mem hA₂ hC₂ hA₄ hC₄ ?_
    have := mul_le_mul_of_nonneg_left h.phase₂ (show (0 : ℝ) ≤ 1024 * 16384 ^ 3 by positivity)
    rw [mul_left_comm, ← abs_of_nonneg (show (0 : ℝ) ≤ 1024 * 16384 ^ 3 by positivity), ← abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 1024 * 16384 ^ 3 by positivity)] at this
    simp only [unit]
    push_cast
    convert this using 1
    · congr 2
      ring
    · ring

private theorem not_conditions_of_excluded {a b c : ℝ} (h : Conditions a b c) :
    ∀ (n : ℕ) (A B C : Ivl), excluded n A B C = true → A.Mem (16384 * a) → B.Mem (16384 * b) →
      C.Mem (16384 * c) → False := by
  have split {x : ℝ} {I : Ivl} (m : ℤ) (hx : I.Mem x) :
      Ivl.Mem x ⟨I.lo, m⟩ ∨ Ivl.Mem x ⟨m, I.hi⟩ :=
    (le_total x m).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩
  intro n
  induction n with
  | zero => simp [excluded]
  | succ n ih =>
    intro A B C he hA hB hC
    simp only [excluded, canHold_of_mem hA hB hC h, Bool.not_true, Bool.false_or, force_eq] at he
    split_ifs at he <;> rw [Bool.and_eq_true] at he
    · rcases split ((C.lo + C.hi) / 2) hC with hm | hm
      · exact ih _ _ _ he.1 hA hB hm
      · exact ih _ _ _ he.2 hA hB hm
    · rcases split ((B.lo + B.hi) / 2) hB with hm | hm
      · exact ih _ _ _ he.1 hA hm hC
      · exact ih _ _ _ he.2 hA hm hC
    · rcases split ((A.lo + A.hi) / 2) hA with hm | hm
      · exact ih _ _ _ he.1 hm hB hC
      · exact ih _ _ _ he.2 hm hB hC

/-- **The conditions cannot hold together.** -/
theorem not_conditions (a b c : ℝ) : ¬ Conditions a b c := by
  intro h
  wlog hc : 0 ≤ c generalizing b c
  · refine this (-b) (-c) ⟨by simpa using h.half, by simpa using h.quarter, ?_, ?_, ?_⟩
      (by linarith)
    · convert h.stop using 2
      ring
    · convert h.phase₁ using 1
      · rw [← abs_neg]
        congr 2
        ring
      · ring
    · convert h.phase₂ using 1
      · rw [← abs_neg]
        congr 2
        ring
      · ring
  · refine not_conditions_of_excluded h _ _ _ _ excluded_check ?_ ?_ ?_
    · have := h.half
      constructor <;> norm_num <;> nlinarith [sq_nonneg b]
    · have := h.half
      constructor <;> norm_num <;> nlinarith [sq_nonneg a]
    · have := h.quarter
      constructor <;> norm_num <;> nlinarith [sq_nonneg (3 + a)]

private theorem sin_le_of_le {x : ℝ} (h0 : |x| ≤ π / 120) :
    5000 * |Real.sin x| ≤ 131 * Real.cos x := by
  have hpi := Real.pi_lt_d4
  have h1 : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h3 : |x| ≤ 2618 / 100000 := h0.trans (by linarith)
  have h4 : x ^ 2 ≤ (2618 / 100000) ^ 2 := by
    rw [← sq_abs x]
    gcongr
  linarith

/-- The phase of `h₁ (conj h₂)²`. -/
private theorem mul_conj_sq_eq (h₁ h₂ : ℂ) : h₁ * (starRingEnd ℂ) h₂ ^ 2 =
    ((‖h₁‖ * ‖h₂‖ ^ 2 : ℝ) : ℂ) * exp (((arg h₁ - 2 * arg h₂ : ℝ) : ℂ) * I) := by
  have e₂ : (starRingEnd ℂ) h₂ = ‖h₂‖ * exp (-(arg h₂ * I)) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I h₂]
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  rw [e₂]
  conv_lhs => rw [← norm_mul_exp_arg_mul_I h₁]
  rw [mul_pow, ← Complex.exp_natCast_mul]
  have : exp (((arg h₁ - 2 * arg h₂ : ℝ) : ℂ) * I) =
      exp (arg h₁ * I) * exp ((2 : ℕ) * -(arg h₂ * I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  push_cast
  ring

/-- The phase condition of `Conditions` from the phase of the response at `ω` and `2 ω`. -/
private theorem phase_condition {z w h₁ h₂ u : ℂ} (h₁0 : h₁ ≠ 0) (h₂0 : h₂ ≠ 0) (hu : ‖u‖ = 1)
    (hz : z * h₁ = u ^ 2) (hw : w * h₂ = u) (ha₁ : |arg h₁| ≤ π / 360) (ha₂ : |arg h₂| ≤ π / 360) :
    5000 * |z.im * (w.re ^ 2 - w.im ^ 2) - 2 * z.re * w.re * w.im| ≤
      131 * (z.re * (w.re ^ 2 - w.im ^ 2) + 2 * z.im * w.re * w.im) := by
  have huu : u * (starRingEnd ℂ) u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]
    norm_num
  set θ := arg h₁ - 2 * arg h₂
  have hθ : |θ| ≤ π / 120 := by
    rw [abs_le] at *
    constructor <;> linarith [ha₁.1, ha₁.2, ha₂.1, ha₂.2]
  -- `z * conj w ^ 2 * (h₁ * conj h₂ ^ 2) = 1`
  have key : z * (starRingEnd ℂ) w ^ 2 * (h₁ * (starRingEnd ℂ) h₂ ^ 2) = 1 := by
    have hc : (starRingEnd ℂ) w * (starRingEnd ℂ) h₂ = (starRingEnd ℂ) u := by
      rw [← map_mul, hw]
    calc z * (starRingEnd ℂ) w ^ 2 * (h₁ * (starRingEnd ℂ) h₂ ^ 2)
        = z * h₁ * ((starRingEnd ℂ) w * (starRingEnd ℂ) h₂) ^ 2 := by ring
      _ = (u * (starRingEnd ℂ) u) ^ 2 := by rw [hz, hc]; ring
      _ = 1 := by rw [huu, one_pow]
  set r := ‖h₁‖ * ‖h₂‖ ^ 2
  have hr : 0 < r := by positivity
  have hval : z * (starRingEnd ℂ) w ^ 2 = ((r⁻¹ : ℝ) : ℂ) * exp (((-θ : ℝ) : ℂ) * I) := by
    rw [mul_conj_sq_eq h₁ h₂] at key
    have he : exp (θ * I) * exp (((-θ : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]
      simp
    have hr' : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    calc z * (starRingEnd ℂ) w ^ 2
        = z * (starRingEnd ℂ) w ^ 2 * (exp (θ * I) * exp (((-θ : ℝ) : ℂ) * I)) := by
          rw [he, mul_one]
      _ = (z * (starRingEnd ℂ) w ^ 2 * (r * exp (θ * I))) * exp (((-θ : ℝ) : ℂ) * I) / r := by
          field_simp
      _ = _ := by rw [key]; push_cast; field_simp
  have hre := congrArg re hval
  have him := congrArg im hval
  rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg] at hre
  rw [im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hre' : z.re * (w.re ^ 2 - w.im ^ 2) + 2 * z.im * w.re * w.im = r⁻¹ * Real.cos θ := by
    rw [← hre]
    simp [sq]
    ring
  have him' : z.im * (w.re ^ 2 - w.im ^ 2) - 2 * z.re * w.re * w.im = r⁻¹ * -Real.sin θ := by
    rw [← him]
    simp [sq]
    ring
  rw [hre', him', abs_mul, abs_neg, abs_of_pos (inv_pos.2 hr)]
  have := mul_le_mul_of_nonneg_left (sin_le_of_le hθ) (inv_pos.2 hr).le
  linarith

/-- The value at `i x` of the polynomial `1 + a s + b s² + c s³`. -/
def cubicAt (a b c x : ℝ) : ℂ := ⟨1 - b * x ^ 2, a * x - c * x ^ 3⟩

/-- A denominator of degree at most 3, divided by its constant term, with the cut-off as the unit of
frequency. -/
private theorem exists_cubicAt {Q : ℝ[X]} (hQ : Q.natDegree < 4) (hq : Q.coeff 0 ≠ 0) :
    ∃ a b c : ℝ, ∀ x : ℝ, aeval (((2 * π * (1040000 * x) : ℝ) : ℂ) * I) Q =
      Q.coeff 0 * cubicAt a b c x := by
  set ω₀ : ℝ := 2 * π * 1040000
  refine ⟨Q.coeff 1 / Q.coeff 0 * ω₀, Q.coeff 2 / Q.coeff 0 * ω₀ ^ 2,
    Q.coeff 3 / Q.coeff 0 * ω₀ ^ 3, fun x => ?_⟩
  rw [show 2 * π * (1040000 * x) = ω₀ * x by ring, aeval_eq_sum_range' hQ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, real_smul]
  apply Complex.ext <;> simp [cubicAt, pow_succ] <;> field_simp <;> ring

section AllPole

variable {δ k a b c x : ℝ} {Q : ℝ[X]}

private theorem cubicAt_mul_relResponse (hk : k ≠ 0) (hq : Q.coeff 0 ≠ 0)
    (hx : aeval (((2 * π * (1040000 * x) : ℝ) : ℂ) * I) Q = Q.coeff 0 * cubicAt a b c x)
    (hz : cubicAt a b c x ≠ 0) :
    cubicAt a b c x * relResponse (C k) Q (1040000 * x) = 1 := by
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hqC : ((Q.coeff 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq
  have h0 : aeval (0 : ℂ) Q = Q.coeff 0 := by
    rw [coeff_zero_eq_aeval_zero, ← coe_algebraMap, ← aeval_algebraMap_apply, map_zero]
  rw [relResponse, hx, h0]
  simp only [aeval_C, coe_algebraMap]
  field_simp

private theorem normSq_cubicAt :
    (cubicAt a b c x).re ^ 2 + (cubicAt a b c x).im ^ 2 = ‖cubicAt a b c x‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  ring

/-- The half-power condition in the pass band. -/
private theorem cubicAt_pass (h : MeetsStated δ (C k) Q)
    (hQ : ∀ x : ℝ, aeval (((2 * π * (1040000 * x) : ℝ) : ℂ) * I) Q =
      Q.coeff 0 * cubicAt a b c x) (hx : x ∈ Set.Icc 0 1) :
    cubicAt a b c x * relResponse (C k) Q (1040000 * x) = 1 ∧
      (cubicAt a b c x).re ^ 2 + (cubicAt a b c x).im ^ 2 ≤ 2 := by
  have h1 := h.cutoff (1040000 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hz : cubicAt a b c x ≠ 0 := by
    intro hz
    rw [relResponse, hQ, hz] at h1
    norm_num at h1
  have h2 := cubicAt_mul_relResponse (by simpa using h.num_zero)
    (by simpa [coeff_zero_eq_eval_zero] using h.den_zero) (hQ x) hz
  refine ⟨h2, ?_⟩
  have h3 : ‖cubicAt a b c x‖ ^ 2 * ‖relResponse (C k) Q (1040000 * x)‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, h2]
    simp
  rw [normSq_cubicAt]
  nlinarith [sq_nonneg ‖cubicAt a b c x‖]

/-- The phase condition for a frequency in the pass band and its half. -/
private theorem cubicAt_phase (h : MeetsStated (π / 360) (C k) Q)
    (hQ : ∀ x : ℝ, aeval (((2 * π * (1040000 * x) : ℝ) : ℂ) * I) Q =
      Q.coeff 0 * cubicAt a b c x) (hx : x ∈ Set.Icc 0 1) :
    let z := cubicAt a b c x
    let w := cubicAt a b c (x / 2)
    5000 * |z.im * (w.re ^ 2 - w.im ^ 2) - 2 * z.re * w.re * w.im| ≤
      131 * (z.re * (w.re ^ 2 - w.im ^ 2) + 2 * z.im * w.re * w.im) := by
  intro z w
  obtain ⟨τ, hτ⟩ := h.phase
  have hx2 : x / 2 ∈ Set.Icc 0 1 := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have e (y : ℝ) : exp (((2 * π * (1040000 * y) * τ : ℝ) : ℂ) * I) ≠ 0 := exp_ne_zero _
  have hz := (cubicAt_pass h hQ hx).1
  have hw := (cubicAt_pass h hQ hx2).1
  refine phase_condition (u := exp (((2 * π * (1040000 * (x / 2)) * τ : ℝ) : ℂ) * I))
    (h₁ := relResponse (C k) Q (1040000 * x) * exp (((2 * π * (1040000 * x) * τ : ℝ) : ℂ) * I))
    (h₂ := relResponse (C k) Q (1040000 * (x / 2)) *
      exp (((2 * π * (1040000 * (x / 2)) * τ : ℝ) : ℂ) * I))
    (mul_ne_zero (right_ne_zero_of_mul_eq_one hz) (e x))
    (mul_ne_zero (right_ne_zero_of_mul_eq_one hw) (e (x / 2)))
    (norm_exp_ofReal_mul_I _) ?_ ?_
    (hτ _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (hτ _ ⟨by linarith [hx2.1], by linarith [hx2.2]⟩)
  · rw [← mul_assoc, hz, one_mul, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · rw [← mul_assoc, hw, one_mul]

/-- The attenuation at `4.53 MHz`, `453 / 104` times the cut-off. -/
private theorem cubicAt_stop (h : MeetsStated δ (C k) Q)
    (hQ : ∀ x : ℝ, aeval (((2 * π * (1040000 * x) : ℝ) : ℂ) * I) Q =
      Q.coeff 0 * cubicAt a b c x) :
    (10 : ℝ) ^ 4 ≤ (cubicAt a b c (453 / 104)).re ^ 2 + (cubicAt a b c (453 / 104)).im ^ 2 := by
  obtain ⟨h1, h2⟩ := h.stop (1040000 * (453 / 104)) (by norm_num)
  have hz : cubicAt a b c (453 / 104) ≠ 0 := fun hz => h1 (by rw [hQ, hz, mul_zero])
  have h3 := cubicAt_mul_relResponse (by simpa using h.num_zero)
    (by simpa [coeff_zero_eq_eval_zero] using h.den_zero) (hQ _) hz
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  have h5 : (100 : ℝ) ≤ ‖cubicAt a b c (453 / 104)‖ := by
    nlinarith [norm_nonneg (cubicAt a b c (453 / 104))]
  rw [normSq_cubicAt]
  nlinarith

/-- **A filter without finite zeros needs order 4 to meet TI's figures**: if `k / Q` meets
`MeetsStated` with a phase tolerance of `0.5°`, ten times TI's `0.05°`, then `deg Q ≥ 4`. Nothing is
assumed about the poles, stable or not. -/
theorem four_le_natDegree_of_meetsStated_allPole (h : MeetsStated (π / 360) (C k) Q) :
    4 ≤ Q.natDegree := by
  by_contra hdeg
  obtain ⟨a, b, c, hQ⟩ := exists_cubicAt (not_le.1 hdeg)
    (by simpa [coeff_zero_eq_eval_zero] using h.den_zero)
  have p1 := cubicAt_phase h hQ (x := 1) (by norm_num)
  have p2 := cubicAt_phase h hQ (x := 1 / 2) (by norm_num)
  refine not_conditions (cubicAt a b c 1).re (cubicAt a b c 1).im (cubicAt a b c (1 / 2)).im
    ⟨(cubicAt_pass h hQ (by norm_num)).2, ?_, ?_, ?_, ?_⟩
  · convert (cubicAt_pass h hQ (x := 1 / 2) (by norm_num)).2 using 3
    simp only [cubicAt]
    ring
  · convert cubicAt_stop h hQ using 3 <;> simp only [cubicAt] <;> ring
  · convert p1 using 5 <;> simp only [cubicAt] <;> ring
  · convert p2 using 5 <;> simp only [cubicAt] <;> ring

end AllPole

/-! ### A certificate check for explicit transfer functions -/

/-- The real polynomial with the rational coefficients `cs`, from `s⁰` up. -/
noncomputable def realPoly (cs : List ℚ) : ℝ[X] := (ofCoeffList cs).map (algebraMap ℚ ℝ)

private theorem normSq_realPoly (cs : List ℚ) (ω : ℝ) :
    ‖aeval ((ω : ℂ) * I) (realPoly cs)‖ ^ 2 = (realPoly (sqAbsImag cs)).eval (ω ^ 2) := by
  rw [realPoly, realPoly, aeval_map_algebraMap, eval_map_algebraMap, ← normSq_eq_norm_sq,
    normSq_aeval]

private theorem eval_realPoly_sub (p q : List ℚ) (x : ℝ) :
    (realPoly (CoeffList.sub p q)).eval x = (realPoly p).eval x - (realPoly q).eval x := by
  rw [realPoly, CoeffList.ofCoeffList_sub, Polynomial.map_sub, eval_sub, realPoly, realPoly]

private theorem eval_realPoly_smul (a : ℚ) (p : List ℚ) (x : ℝ) :
    (realPoly (CoeffList.smul a p)).eval x = a * (realPoly p).eval x := by
  rw [realPoly, CoeffList.ofCoeffList_smul, Polynomial.map_mul, eval_mul, map_C, eval_C, realPoly]
  rfl

private theorem eval_realPoly_nonneg {cs : List ℚ} {a : ℚ} {hi : Option ℚ}
    (h : nonnegOn cs a hi = true) {x : ℝ} (hx : x ∈ bandSet a hi) : 0 ≤ (realPoly cs).eval x :=
  eval_nonneg_of_nonnegOn h hx

private theorem sq_mem_bandSet {ω : ℝ} {w : ℚ} (h₀ : 0 ≤ ω) (h : ω ≤ w) :
    ω ^ 2 ∈ bandSet 0 (some (w * w)) := ⟨by simpa using sq_nonneg ω, by
  rintro b ⟨⟩
  push_cast
  nlinarith⟩

/-- The coefficients of the Taylor polynomial of degree `n - 1` of `exp (τ s)`. -/
def expList (τ : ℚ) (n : ℕ) : List ℚ := (List.range n).map fun k => τ ^ k / k.factorial

/-- The check that `N / Q` meets `MeetsStated` with `δ = 0.05°`, for the delay `τ`, on the angular
frequencies `[0, wp]` and `[ws, ∞)`: sign conditions on polynomials in `ω²`. For the phase,
`exp (i ω τ)` is replaced by its Taylor polynomial with `n` terms, whose error is at most `r`. -/
def statedOk (N Q : List ℚ) (τ wp ws : ℚ) (n : ℕ) : Bool :=
  let A := sqAbsImag N
  let B := sqAbsImag Q
  let n₀ := evalAt N 0
  let q₀ := evalAt Q 0
  let M := mulConjParts (CoeffList.mul N (expList τ n)) Q
  let r := 2 * (τ * wp) ^ n / n.factorial
  decide (0 < n₀) && decide (0 < q₀) && decide (0 ≤ τ) && decide (0 ≤ wp) && decide (0 ≤ ws) &&
    decide (2 * (τ * wp) ≤ n + 1) && decide (8 * r ≤ 1) &&
    decide (87 / 100000 + 2 * r ≤ 872 / 1000000 * (1 - 2 * r)) &&
    rootFreeOn B 0 none &&
    nonnegOn (CoeffList.sub (CoeffList.smul (2 * q₀ ^ 2) A) (CoeffList.smul (n₀ ^ 2) B)) 0
      (some (wp * wp)) &&
    nonnegOn (CoeffList.sub (CoeffList.smul (n₀ ^ 2) B) (CoeffList.smul (10 ^ 4 * q₀ ^ 2) A))
      (ws * ws) none &&
    posOn M.1 0 (some (wp * wp)) &&
    nonnegOn (CoeffList.sub (CoeffList.smul ((87 / 100000) ^ 2) (CoeffList.mul M.1 M.1))
      (CoeffList.shift 1 (CoeffList.mul M.2 M.2))) 0 (some (wp * wp))

private theorem aeval_realPoly (cs : List ℚ) (z : ℂ) :
    aeval z (realPoly cs) = aeval z (ofCoeffList cs) := by
  rw [realPoly, aeval_map_algebraMap]

private theorem aeval_expList (τ : ℚ) (n : ℕ) (z : ℂ) :
    aeval z (ofCoeffList (expList τ n)) = ∑ k ∈ Finset.range n, (τ * z) ^ k / k.factorial := by
  have hd (k : ℕ) : (ofCoeffList (expList τ n)).coeff k =
      if k < n then τ ^ k / k.factorial else 0 := by
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, expList, List.getElem?_map]
    split_ifs with hk <;> simp [hk]
  have hdeg : (ofCoeffList (expList τ n)).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_)
    rw [hd, ite_eq_right (by omega)]
  rw [aeval_eq_sum_range' hdeg, Finset.sum_range_succ, hd, ite_eq_right (lt_irrefl n), zero_smul,
    add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hd, ite_eq_left (Finset.mem_range.1 hk), Algebra.smul_def, eq_ratCast]
  push_cast
  ring

private theorem abs_arg_le_of_near {w w' : ℂ} {T r δ : ℝ} (hT : 0 ≤ T) (hT' : T ≤ 1 / 2)
    (hr0 : 0 ≤ r) (hr : 8 * r ≤ 1) (hδ : T + 2 * r ≤ δ * (1 - 2 * r)) (hre : 0 < w'.re)
    (him : |w'.im| ≤ T * w'.re) (hnear : ‖w - w'‖ ≤ r * ‖w‖) : |arg w| ≤ δ := by
  have h1 : ‖w'‖ ≤ (1 + T) * w'.re := by
    have := norm_le_abs_re_add_abs_im w'
    rw [abs_of_pos hre] at this
    linarith
  have h2 : ‖w‖ ≤ ‖w'‖ + ‖w - w'‖ := by
    simpa using norm_add_le w' (w - w')
  have h3 : ‖w‖ ≤ 2 * w'.re := by nlinarith [norm_nonneg w]
  have h4 := (abs_le.1 (abs_re_le_norm (w - w')))
  have h5 := (abs_le.1 (abs_im_le_norm (w - w')))
  rw [sub_re] at h4
  rw [sub_im] at h5
  have h6 : r * ‖w‖ ≤ r * (2 * w'.re) := mul_le_mul_of_nonneg_left h3 hr0
  have hwre : w'.re * (1 - 2 * r) ≤ w.re := by linarith [h4.1]
  have hpos : 0 < w.re := lt_of_lt_of_le (mul_pos hre (by linarith)) hwre
  have hwim : |w.im| ≤ (T + 2 * r) * w'.re := by
    have := abs_le.1 him
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2, this.1, this.2]
  have hδ0 : 0 ≤ δ := by
    by_contra hneg
    nlinarith
  have hmain : |w.im| ≤ δ * w.re :=
    calc |w.im| ≤ (T + 2 * r) * w'.re := hwim
      _ ≤ δ * (1 - 2 * r) * w'.re := by gcongr
      _ = δ * (w'.re * (1 - 2 * r)) := by ring
      _ ≤ δ * w.re := by gcongr
  have harg : |arg w| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (.inl hpos)
  have htan : Real.tan |arg w| = |w.im| / w.re := by
    rcases abs_cases (arg w) with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h, tan_arg, abs_of_nonneg (arg_nonneg_iff.1 h0)]
    · rw [h, Real.tan_neg, tan_arg, abs_of_neg (arg_neg_iff.1 h0), neg_div]
  calc |arg w| ≤ Real.tan |arg w| := Real.le_tan (abs_nonneg _) harg
    _ = |w.im| / w.re := htan
    _ ≤ δ := (div_le_iff₀ hpos).2 hmain

private theorem eval_zero_realPoly (cs : List ℚ) : (realPoly cs).eval 0 = evalAt cs 0 := by
  rw [realPoly, ← Rat.cast_zero, eval_map_algebraMap, aeval_ratCast]

private theorem aeval_zero_realPoly (cs : List ℚ) :
    aeval (0 : ℂ) (realPoly cs) = ((evalAt cs 0 : ℝ) : ℂ) := by
  rw [← eval_zero_realPoly, ← ofReal_zero, ← coe_algebraMap, aeval_algebraMap_apply]
  simp

/-- The Taylor polynomial against the exponential function on the imaginary axis. -/
private theorem norm_exp_sub_expList_le {τ wp : ℚ} {n : ℕ} (hτ : 0 ≤ τ)
    (hn : 2 * (τ * wp) ≤ n + 1) {ω : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ wp) :
    ‖exp (((ω * τ : ℝ) : ℂ) * I) - aeval ((ω : ℂ) * I) (ofCoeffList (expList τ n))‖ ≤
      ((2 * (τ * wp) ^ n / n.factorial : ℚ) : ℝ) := by
  have hτ' : (0 : ℝ) ≤ τ := by exact_mod_cast hτ
  have h0 : 0 ≤ ω * τ := mul_nonneg hω hτ'
  have hωτ : ω * τ ≤ τ * wp := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hω' hτ'
  have hn' : 2 * (τ * wp : ℝ) ≤ n + 1 := by exact_mod_cast hn
  have hx : ‖((ω * τ : ℝ) : ℂ) * I‖ = ω * τ := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0]
  have h1 := exp_bound' (x := ((ω * τ : ℝ) : ℂ) * I) (n := n) (by
    rw [hx, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  rw [hx] at h1
  rw [aeval_expList, show ∑ k ∈ Finset.range n, ((τ : ℂ) * ((ω : ℂ) * I)) ^ k / k.factorial =
    ∑ k ∈ Finset.range n, (((ω * τ : ℝ) : ℂ) * I) ^ k / k.factorial from
      Finset.sum_congr rfl fun k _ => by push_cast; ring]
  refine h1.trans ?_
  push_cast
  rw [mul_div_assoc, mul_comm]
  gcongr

/-- The response has the phase of `N (i ω) conj (Q (i ω))`. -/
private theorem arg_relResponse_mul {N Q : List ℚ} (hN : 0 < evalAt N 0) (hQ : 0 < evalAt Q 0)
    {f : ℝ} (hf : aeval (((2 * π * f : ℝ) : ℂ) * I) (realPoly Q) ≠ 0) (e : ℂ) :
    arg (relResponse (realPoly N) (realPoly Q) f * e) =
      arg (aeval (((2 * π * f : ℝ) : ℂ) * I) (realPoly N) *
        (starRingEnd ℂ) (aeval (((2 * π * f : ℝ) : ℂ) * I) (realPoly Q)) * e) := by
  rw [relResponse, aeval_zero_realPoly, aeval_zero_realPoly]
  generalize ((2 * π * f : ℝ) : ℂ) * I = z at *
  set q := aeval z (realPoly Q)
  have hN' : (0 : ℝ) < evalAt N 0 := by exact_mod_cast hN
  have hQ' : (0 : ℝ) < evalAt Q 0 := by exact_mod_cast hQ
  have hn : ((evalAt N 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  have hc : (starRingEnd ℂ) q ≠ 0 := (_root_.map_ne_zero _).2 hf
  have hq : 0 < ‖q‖ := norm_pos_iff.2 hf
  have hr : 0 < (evalAt Q 0 / evalAt N 0 : ℝ) * (‖q‖ ^ 2)⁻¹ := by positivity
  refine Eq.trans ?_ (arg_ofReal_mul hr _)
  congr 1
  push_cast
  rw [← mul_conj']
  field_simp

/-- The part of `statedOk` for the phase. -/
private theorem abs_arg_le_of_statedOk {N Q : List ℚ} {τ wp : ℚ} {n : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : 8 * r ≤ 1)
    (hδ : (87 / 100000 + 2 * r : ℝ) ≤ 872 / 1000000 * (1 - 2 * r))
    (hre : posOn (mulConjParts (CoeffList.mul N (expList τ n)) Q).1 0 (some (wp * wp)) = true)
    (him : nonnegOn (CoeffList.sub (CoeffList.smul ((87 / 100000) ^ 2)
      (CoeffList.mul (mulConjParts (CoeffList.mul N (expList τ n)) Q).1
        (mulConjParts (CoeffList.mul N (expList τ n)) Q).1))
      (CoeffList.shift 1 (CoeffList.mul (mulConjParts (CoeffList.mul N (expList τ n)) Q).2
        (mulConjParts (CoeffList.mul N (expList τ n)) Q).2))) 0 (some (wp * wp)) = true)
    {ω : ℝ} (hω : 0 ≤ ω) (hω' : ω ≤ wp) {e : ℂ} (he : ‖e‖ = 1)
    (hE : ‖e - aeval ((ω : ℂ) * I) (ofCoeffList (expList τ n))‖ ≤ r) :
    |arg (aeval ((ω : ℂ) * I) (realPoly N) *
      (starRingEnd ℂ) (aeval ((ω : ℂ) * I) (realPoly Q)) * e)| ≤ π / 3600 := by
  set M := mulConjParts (CoeffList.mul N (expList τ n)) Q
  set E : ℂ := aeval ((ω : ℂ) * I) (ofCoeffList (expList τ n))
  set m : ℂ := aeval ((ω : ℂ) * I) (realPoly N) *
    (starRingEnd ℂ) (aeval ((ω : ℂ) * I) (realPoly Q))
  have hmem := sq_mem_bandSet hω hω'
  have hM : m * E = ((aeval (ω ^ 2) (ofCoeffList M.1) : ℝ) : ℂ) +
      (ω : ℂ) * I * ((aeval (ω ^ 2) (ofCoeffList M.2) : ℝ) : ℂ) := by
    rw [← aeval_mul_conj, CoeffList.ofCoeffList_mul, map_mul]
    simp only [m, E, aeval_realPoly]
    ring
  have hMre : (m * E).re = aeval (ω ^ 2) (ofCoeffList M.1) := by
    rw [hM]
    simp
  have hMim : (m * E).im = ω * aeval (ω ^ 2) (ofCoeffList M.2) := by
    rw [hM]
    simp
  have hpos : 0 < aeval (ω ^ 2) (ofCoeffList M.1) := eval_pos_of_posOn hre hmem
  have hbound : |(m * E).im| ≤ 87 / 100000 * (m * E).re := by
    have h1 := eval_realPoly_nonneg him hmem
    rw [eval_realPoly_sub, eval_realPoly_smul, realPoly, realPoly, CoeffList.ofCoeffList_shift,
      CoeffList.ofCoeffList_mul, CoeffList.ofCoeffList_mul, eval_map_algebraMap,
      eval_map_algebraMap] at h1
    simp only [map_mul, pow_one, aeval_X] at h1
    push_cast at h1
    rw [hMre, hMim]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have hnear : ‖m * e - m * E‖ ≤ r * ‖m * e‖ := by
    rw [← mul_sub, norm_mul m, norm_mul m, he, mul_one, mul_comm]
    gcongr
  exact abs_arg_le_of_near (T := 87 / 100000) (by norm_num) (by norm_num) hr0 hr
    (hδ.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_d4]) (by linarith)))
    (hMre ▸ hpos) hbound hnear

/-- **Soundness of `statedOk`.** -/
theorem meetsStated_of_statedOk {N Q : List ℚ} {τ wp ws : ℚ} {n : ℕ}
    (h : statedOk N Q τ wp ws n = true) (hp : 2 * π * 1040000 ≤ wp) (hs : ws ≤ 2 * π * 4530000) :
    MeetsStated (π / 3600) (realPoly N) (realPoly Q) := by
  simp only [statedOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn₀, hq₀⟩, hτ⟩, hwp⟩, hws⟩, hx⟩, hr⟩, hδ⟩, hB⟩, hcut⟩, hstop⟩, hre⟩, him⟩ := h
  have hn₀' : (0 : ℝ) < evalAt N 0 := by exact_mod_cast hn₀
  have hq₀' : (0 : ℝ) < evalAt Q 0 := by exact_mod_cast hq₀
  have hQne (ω : ℝ) : aeval ((ω : ℂ) * I) (realPoly Q) ≠ 0 := fun h0 =>
    eval_ne_zero_of_rootFreeOn hB (x := ω ^ 2) ⟨by simpa using sq_nonneg ω, by simp⟩
      ((normSq_realPoly Q ω).symm.trans (by simp [h0]))
  have hB0 (ω : ℝ) : 0 < (realPoly (sqAbsImag Q)).eval (ω ^ 2) := by
    rw [← normSq_realPoly]
    have := hQne ω
    positivity
  have hrel (f : ℝ) : ‖relResponse (realPoly N) (realPoly Q) f‖ ^ 2 =
      (evalAt Q 0 : ℝ) ^ 2 * (realPoly (sqAbsImag N)).eval ((2 * π * f) ^ 2) /
        ((evalAt N 0 : ℝ) ^ 2 * (realPoly (sqAbsImag Q)).eval ((2 * π * f) ^ 2)) := by
    rw [relResponse, aeval_zero_realPoly, aeval_zero_realPoly, norm_div, norm_div, norm_div,
      div_pow, div_pow, div_pow, normSq_realPoly, normSq_realPoly, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have := (hB0 (2 * π * f)).ne'
    field_simp
  have hω {f : ℝ} (hf : f ∈ Set.Icc 0 1040000) : 0 ≤ 2 * π * f ∧ 2 * π * f ≤ wp :=
    ⟨by have := hf.1; positivity, le_trans (by have := hf.2; gcongr) hp⟩
  refine ⟨eval_zero_realPoly N ▸ hn₀'.ne', eval_zero_realPoly Q ▸ hq₀'.ne', fun f hf => ?_, fun f
    hf => ?_,
    τ, fun f hf => ?_⟩
  · have := eval_realPoly_nonneg hcut (sq_mem_bandSet (hω hf).1 (hω hf).2)
    rw [eval_realPoly_sub, eval_realPoly_smul, eval_realPoly_smul] at this
    push_cast at this
    have h1 := hB0 (2 * π * f)
    rw [hrel, ← mul_div_assoc, one_le_div (by positivity)]
    linarith
  · have hws' : (0 : ℝ) ≤ ws := by exact_mod_cast hws
    have h2 : (ws : ℝ) ≤ 2 * π * f := hs.trans (by have := Set.mem_Ici.1 hf; gcongr)
    have := eval_realPoly_nonneg hstop (x := (2 * π * f) ^ 2) ⟨by push_cast; nlinarith, by simp⟩
    rw [eval_realPoly_sub, eval_realPoly_smul, eval_realPoly_smul] at this
    push_cast at this
    have h1 := hB0 (2 * π * f)
    refine ⟨hQne _, (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_⟩
    rw [hrel, div_le_iff₀ (by positivity)]
    linarith
  · have hδ' := (Rat.cast_le (K := ℝ)).2 hδ
    have hE := norm_exp_sub_expList_le hτ hx (hω hf).1 (hω hf).2
    rw [arg_relResponse_mul hn₀ hq₀ (hQne _)]
    exact abs_arg_le_of_statedOk ((norm_nonneg _).trans hE) (by exact_mod_cast hr)
      (by push_cast at hδ' ⊢; exact hδ') hre him (hω hf).1 (hω hf).2
      (norm_exp_ofReal_mul_I _) hE

private theorem natDegree_realPoly {l : List ℚ} {n : ℕ} (hn : l.length = n + 1)
    (h : l.getD n 0 ≠ 0) : (realPoly l).natDegree = n := by
  rw [realPoly, natDegree_map]
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_ofCoeffList])
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
  rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-! ### Designs that meet TI's figures -/

/-- The denominator of the multiple-feedback section of TIDUEH7B equation (1) (p. 3), times
`C₁ C₂ R₁ R₂ R₃`: input resistor `R₁`, series resistor `R₂`, feedback resistor `R₃`, shunt
capacitor `C₁`, feedback capacitor `C₂`, and an ideal op amp. The numerator is then `-R₃`. -/
def mfbDen (R₁ R₂ R₃ C₁ C₂ : ℚ) : List ℚ :=
  [R₁, C₂ * (R₁ * R₂ + R₁ * R₃ + R₂ * R₃), C₁ * C₂ * R₁ * R₂ * R₃]

/-- The two sections of the fourth-order board with ideal op amps, from the voltage at J4 to the
output of the second op amp: the component values of `idealText`
(`CslibFrontierTests.TIDA060021BoardIdeal`), with all four capacitors multiplied by `x`. -/
def designDen (x : ℚ) : List ℚ :=
  CoeffList.mul (mfbDen 412 576 8250 (x * 270 / 10 ^ 12) (x * 10 / 10 ^ 12))
    (mfbDen 732 604 3650 (x * 270 / 10 ^ 12) (x * 10 / 10 ^ 12))

/-- The numerator of the two sections: the product of the two factors `-R₃`. -/
def designNum : ℚ := (-8250) * (-3650)

private theorem natDegree_designDen {x : ℚ} (h : (designDen x).length = 5)
    (h' : (designDen x).getD 4 0 ≠ 0) : (realPoly (designDen x)).natDegree = 4 :=
  natDegree_realPoly h h'

/-- **TI's design with all four filter capacitors 5/4 times as large meets TI's figures**
(`337.5 pF` and `12.5 pF` instead of `270 pF` and `10 pF`; ideal op amps). -/
theorem design_meetsStated :
    MeetsStated (π / 3600) (C (designNum : ℝ)) (realPoly (designDen (5 / 4))) := by
  have h : statedOk [designNum] (designDen (5 / 4)) (3462479 / 10 ^ 13) 6534514 28462823 16 =
    true := by decide +kernel
  have := meetsStated_of_statedOk h (by push_cast; linarith [Real.pi_lt_d6])
    (by push_cast; linarith [Real.pi_gt_d6])
  simpa [realPoly, ofCoeffList_cons] using this

/-- **The least order of a filter without finite zeros that meets TI's figures is 4.** -/
theorem isLeast_allPole_order :
    IsLeast {n | ∃ (k : ℝ) (Q : ℝ[X]), Q.natDegree = n ∧ MeetsStated (π / 3600) (C k) Q} 4 :=
  ⟨⟨_, _, natDegree_designDen (by decide +kernel) (by decide +kernel), design_meetsStated⟩, by
    rintro _ ⟨k, Q, rfl, h⟩
    exact four_le_natDegree_of_meetsStated_allPole
      (h.mono (by linarith [Real.pi_pos]))⟩

/-- **With finite zeros, order 3 meets TI's figures**: a third-order filter with one pair of zeros
on the imaginary axis, near `5.18 MHz`. -/
theorem order_three_meetsStated :
    ∃ P Q : ℝ[X], Q.natDegree = 3 ∧ MeetsStated (π / 3600) P Q := by
  have h : statedOk [842900000000000000000, 0, 842900000 / 1059]
      [842900000000000000000, 211000000000000, 21360000, 1] (2500223 / 10 ^ 13) 6534514 28462823
      14 = true := by decide +kernel
  exact ⟨_, _, natDegree_realPoly rfl (by simp), meetsStated_of_statedOk h
    (by push_cast; linarith [Real.pi_lt_d6]) (by push_cast; linarith [Real.pi_gt_d6])⟩

/-! ### The quality factors of Table 1 -/

/-- **Two sections with different quality factors above `1 / 2` need order 4.** -/
theorem four_le_natDegree_of_qualityFactors {Q : ℝ[X]} (hQ : Q ≠ 0) {w₁ w₂ q₁ q₂ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hq₁ : 1 / 2 < q₁) (hq₂ : 1 / 2 < q₂) (hq : q₁ ≠ q₂)
    (h₁ : X ^ 2 + C (w₁ / q₁) * X + C (w₁ ^ 2) ∣ Q)
    (h₂ : X ^ 2 + C (w₂ / q₂) * X + C (w₂ ^ 2) ∣ Q) : 4 ≤ Q.natDegree := by
  have hdeg (b c : ℝ) : (X ^ 2 + C b * X + C c).natDegree = 2 := by compute_degree!
  have hmonic (b c : ℝ) : (X ^ 2 + C b * X + C c).Monic := by monicity!
  have hirr {w q : ℝ} (hw : 0 < w) (hq : 1 / 2 < q) :
      Irreducible (X ^ 2 + C (w / q) * X + C (w ^ 2)) := by
    refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]) (by rw [hdeg]; omega)).2
      (Multiset.eq_zero_of_forall_notMem fun x hx => ?_)
    have h0 := (mem_roots'.1 hx).2
    simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
    have hq' : 0 < q := by linarith
    have h1 : q * x ^ 2 + w * x + q * w ^ 2 = 0 := by
      field_simp at h0
      linarith
    nlinarith [sq_nonneg (2 * q * x + w), mul_pos hw hw, mul_pos (mul_pos hw hw) hq',
      mul_pos (mul_pos hw hw) (show 0 < 4 * q ^ 2 - 1 by nlinarith)]
  have hcop : IsCoprime (X ^ 2 + C (w₁ / q₁) * X + C (w₁ ^ 2))
      (X ^ 2 + C (w₂ / q₂) * X + C (w₂ ^ 2)) := by
    refine ((hirr hw₁ hq₁).isCoprime_or_dvd _).resolve_right fun hd => hq ?_
    have he := eq_of_monic_of_associated (hmonic _ _) (hmonic _ _)
      ((hirr hw₁ hq₁).associated_of_dvd (hirr hw₂ hq₂) hd)
    have e0 : w₁ ^ 2 = w₂ ^ 2 := by
      simpa [coeff_X, coeff_C, -map_pow] using congrArg (fun p => p.coeff 0) he
    have e1 : w₁ / q₁ = w₂ / q₂ := by
      simpa [coeff_X, coeff_C, -map_pow] using congrArg (fun p => p.coeff 1) he
    have hw : w₁ = w₂ := (sq_eq_sq₀ hw₁.le hw₂.le).1 e0
    subst hw
    field_simp at e1
    linarith
  have := natDegree_le_of_dvd (hcop.mul_dvd h₁ h₂) hQ
  rwa [natDegree_mul (hmonic _ _).ne_zero (hmonic _ _).ne_zero, hdeg, hdeg] at this

/-- **The quality factors of Table 1** (p. 2), `0.556` and `1.06`, need order 4: any denominator
with two sections of these quality factors, at any two natural frequencies, has degree at least 4.
They describe the design that TI chose, so this does not explain the choice. -/
theorem four_le_natDegree_of_table1 {Q : ℝ[X]} (hQ : Q ≠ 0) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂) (h₁ : X ^ 2 + C (w₁ / 0.556) * X + C (w₁ ^ 2) ∣ Q)
    (h₂ : X ^ 2 + C (w₂ / 1.06) * X + C (w₂ ^ 2) ∣ Q) : 4 ≤ Q.natDegree :=
  four_le_natDegree_of_qualityFactors hQ hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num) h₁ h₂

/-! ### An invented requirement: 165 dB from 200 MHz -/

/-- The check that `N / Q` meets a gain specification about the reference level `c`: no pole on
the imaginary axis, `c / l ≤ |N / Q|² ≤ c` for `ω ∈ [0, wp]` and `|N / Q|² ≤ c / m` for `ω ≥ ws`,
each as a sign condition on a polynomial in `ω²`. -/
def bandsOk (N Q : List ℚ) (wp ws l m c : ℚ) : Bool :=
  let A := sqAbsImag N
  let B := sqAbsImag Q
  rootFreeOn B 0 none && decide (0 ≤ ws) &&
    nonnegOn (CoeffList.sub (CoeffList.smul c B) A) 0 (some (wp * wp)) &&
    nonnegOn (CoeffList.sub A (CoeffList.smul (c / l) B)) 0 (some (wp * wp)) &&
    nonnegOn (CoeffList.sub (CoeffList.smul (c / m) B) A) (ws * ws) none

/-- **Soundness of `bandsOk`.** -/
theorem meetsGainSpec_of_bandsOk {N Q : List ℚ} {wp ws l m c : ℚ}
    (h : bandsOk N Q wp ws l m c = true) :
    MeetsGainSpec (realPoly N) (realPoly Q) wp ws l m c := by
  simp only [bandsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hB, hws⟩, hle⟩, hge⟩, hstop⟩ := h
  set A := realPoly (sqAbsImag N)
  set B := realPoly (sqAbsImag Q)
  have hpos (ω : ℝ) : aeval ((ω : ℂ) * I) (realPoly Q) ≠ 0 ∧ 0 < B.eval (ω ^ 2) := by
    have h0 : B.eval (ω ^ 2) ≠ 0 :=
      eval_ne_zero_of_rootFreeOn hB ⟨by simpa using sq_nonneg ω, by simp⟩
    have h1 := normSq_realPoly Q ω
    exact ⟨fun h => h0 (by rw [← h1, h]; simp), lt_of_le_of_ne (h1 ▸ sq_nonneg _) h0.symm⟩
  have hG (ω : ℝ) : gainSq (realPoly N) (realPoly Q) ω = A.eval (ω ^ 2) / B.eval (ω ^ 2) := by
    rw [gainSq, normSq_realPoly, normSq_realPoly]
  refine ⟨fun ω hω => ⟨(hpos ω).1, ?_, ?_⟩, fun ω hω => ⟨(hpos ω).1, ?_⟩⟩
  · have hm : ω ^ 2 ∈ bandSet 0 (some (wp * wp)) := sq_mem_bandSet hω.1 hω.2
    have := eval_realPoly_nonneg hge hm
    rw [eval_realPoly_sub, eval_realPoly_smul] at this
    rw [hG, le_div_iff₀ (hpos ω).2]
    push_cast at this
    linarith
  · have hm : ω ^ 2 ∈ bandSet 0 (some (wp * wp)) := sq_mem_bandSet hω.1 hω.2
    have := eval_realPoly_nonneg hle hm
    rw [eval_realPoly_sub, eval_realPoly_smul] at this
    rw [hG, div_le_iff₀ (hpos ω).2]
    linarith
  · have hws' : (0 : ℝ) ≤ ws := by exact_mod_cast hws
    have hm : ω ^ 2 ∈ bandSet (ws * ws) none := ⟨by
      push_cast
      nlinarith [Set.mem_Ici.1 hω], by simp⟩
    have := eval_realPoly_nonneg hstop hm
    rw [eval_realPoly_sub, eval_realPoly_smul] at this
    rw [hG, div_le_iff₀ (hpos ω).2]
    push_cast at this
    linarith

/-- `bandsOk` on rational bands around the hertz bands `[0, fp]` and `[fs, ∞)`, with the levels in
decibels. -/
theorem meetsGainSpec_hertz {N Q : List ℚ} {wp ws l m c r a : ℚ} {fp fs : ℝ}
    (h : bandsOk N Q wp ws l m c = true) (hl : dbLe l r = true) (hl0 : 0 < l)
    (hm : dbGe m a = true) (hp : 2 * π * fp ≤ wp) (hs : ws ≤ 2 * π * fs) :
    MeetsGainSpec (realPoly N) (realPoly Q) (2 * π * fp) (2 * π * fs) (10 ^ ((r : ℝ) / 10))
      (10 ^ ((a : ℝ) / 10)) c :=
  (meetsGainSpec_of_bandsOk h).mono hp hs (by exact_mod_cast hl0) (dbLe_eq_true_iff.1 hl).2
    (by positivity) (dbGe_eq_true_iff.1 hm).2

/-- **An invented requirement**: half-power pass band (`3 dB`) up to `1.04 MHz` and `165 dB` of
attenuation from `200 MHz` on, about some reference level. TI states no such number, and the module
documentation says why it means little. -/
def MeetsFarStopband (P Q : ℝ[X]) : Prop :=
  ∃ c > 0, MeetsGainSpec P Q (2 * π * 1040000) (2 * π * 200000000) (10 ^ ((3 : ℝ) / 10))
    (10 ^ ((165 : ℝ) / 10)) c

/-- `MeetsFarStopband` on slightly smaller rational bands, in rad/s. -/
def farSpec : LowPassSpec := ⟨6534511, 1256637200, 3, 165⟩

/-- The certificate that refutes order 3: `8` up-steps and `2` down-steps, certified order bound
`3.008` against the elliptic bound `3.067`. -/
def farCert : MinOrderCert where
  e2 := 995262314969 / 1000000000000
  a2 := 31622776601683793
  landen :=
    { up := [
        (5199998058309908380875562174985747676417664541523997538828 * 10 ^ 60 +
          231409988499465080295251485472497551401470527850042955914403) / 10 ^ 120,
        (143475949433690824502930513004196964493097576770005712035381 * 10 ^ 60 +
          852707975495884306990344815715692340473658119512718408689088) / 10 ^ 120,
        (662510117141204255995107190736291626567771757261964243475442 * 10 ^ 60 +
          79962165649213594915793168103133350403919858353367310148860) / 10 ^ 120,
        (979178696477748143960904166714769648661731236506678794929060 * 10 ^ 60 +
          461893973753127757066725831315236422761147002661878391002428) / 10 ^ 120,
        (999944661442269789827721358146608985834725482211309671247170 * 10 ^ 60 +
          356978340149800124687757258434089257602187996598542491266757) / 10 ^ 120,
        (999999999617184319294687361129349140610629444821532992107910 * 10 ^ 60 +
          667637118254734357546697938418116837858733370610471238183947) / 10 ^ 120,
        (999999999999999999981681519318753413921375919040986324889515 * 10 ^ 60 +
          559166047781761383995241355794087682144714184796361657265771) / 10 ^ 120,
        (999999999999999999999999999999999999999958054158191349451449 * 10 ^ 60 +
          729321793130219305945229692141222369368548095670817996503440) / 10 ^ 120],
      down := [
        (7868239461584835192997576873575132214304540 * 10 ^ 60 +
          312520985763902425031224139177687686375854141764936746563410) / 10 ^ 120,
        (15477298056210204302198050 * 10 ^ 60 +
          667764560444979982612919857432616335418135670654868936863703) / 10 ^ 120],
      annulus := 59886688780192042102897409525756608972590437608017 / 10 ^ 120
      grid := 10 ^ 30
      squarings := 30
      logUp := 18802381 / 100000
      logDown := 40423413 / 250000
      piUpper := 3141593 / 1000000 }

/-- No filter of degree at most `3` meets `farSpec`. -/
theorem far_check : minOrderCheck farSpec 3 farCert = true := by decide +kernel

/-- **Order 3 is not enough for the invented requirement**: every pair of real polynomials `P, Q`
that meets it has `deg Q ≥ 4`, whatever its zeros and poles, stable or not, and whatever circuit
realizes it. -/
theorem four_le_natDegree_of_meetsFarStopband {P Q : ℝ[X]} (h : MeetsFarStopband P Q) :
    4 ≤ Q.natDegree := by
  by_contra hQ
  obtain ⟨c, hc, h⟩ := h
  refine LowPassSpec.not_satisfies_of_minOrderCheck far_check (by omega : Q.natDegree ≤ 3)
    ⟨c, hc, h.mono ?_ ?_ (by positivity) (by simp [farSpec]) (by positivity) (by simp [farSpec])⟩
  · have := Real.pi_gt_d6
    norm_num [farSpec]
    linarith
  · have := Real.pi_lt_d6
    norm_num [farSpec]
    linarith

/-- The two sections of TI's design, with ideal op amps, meet the invented requirement. -/
theorem design_meetsFarStopband :
    MeetsFarStopband (realPoly [designNum]) (realPoly (designDen 1)) := by
  have h : bandsOk [designNum] (designDen 1) 6534514 1256636800 (19952 / 10000)
      31622776601683794 ((2509375 / 25132) ^ 2) = true := by decide +kernel
  have := meetsGainSpec_hertz (r := 3) (a := 165) (fp := 1040000) (fs := 200000000) h
    (by decide +kernel) (by norm_num) (by decide +kernel) (by push_cast; linarith [Real.pi_lt_d6])
    (by push_cast; linarith [Real.pi_gt_d6])
  exact ⟨((2509375 / 25132 : ℚ) ^ 2 : ℚ), by norm_num, by simpa using this⟩

/-- **The least order for the invented requirement is 4**, attained by the component values of
TI's design with ideal op amps. -/
theorem isLeast_order_meetsFarStopband :
    IsLeast {n | ∃ P Q : ℝ[X], Q.natDegree = n ∧ MeetsFarStopband P Q} 4 :=
  ⟨⟨_, _, natDegree_designDen (by decide +kernel) (by decide +kernel),
      design_meetsFarStopband⟩, by
    rintro _ ⟨P, Q, rfl, h⟩
    exact four_le_natDegree_of_meetsFarStopband h⟩

open TIDA060021Board in
/-- **The flattened board meets it too**: the transfer function of `idealText` from J4 to J3
(`ideal_transferFunction`), with the linear OPA2810 macromodel and ten states. -/
theorem board_meetsFarStopband : MeetsFarStopband (realPoly idealNum) (realPoly idealChi) := by
  have h : bandsOk idealNum idealChi 6534514 1256636800 (19952 / 10000) (31622776601683794)
      ((3136718746876250000661500 / 62768880008968458271647) ^ 2) = true := by decide +kernel
  have := meetsGainSpec_hertz (r := 3) (a := 165) (fp := 1040000) (fs := 200000000) h
    (by decide +kernel) (by norm_num) (by decide +kernel) (by push_cast; linarith [Real.pi_lt_d6])
    (by push_cast; linarith [Real.pi_gt_d6])
  exact ⟨((3136718746876250000661500 / 62768880008968458271647 : ℚ) ^ 2 : ℚ), by norm_num,
    by simpa using this⟩

end CslibFrontierTests.TIDA060021FourthOrder
