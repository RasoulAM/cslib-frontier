/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.Subexponential

/-!
# Integer-root complexity leveraging for sub-exponential circuit security

Provides pure `ℕ`/`ℝ≥0` complexity-leveraging calculus (zero `Real.rpow` edge cases): given a
sub-exponentially secure inner primitive at reciprocal exponent `d > 0` instantiated at a leveraged
security parameter `κ₂ λ ≥ (n λ + λ) ^ e` with `d < e`, any `2 ^ (n λ) * poly(n λ + λ)` advantage
loss and `poly(n λ + λ)` multiplicative and additive circuit-size overhead are absorbed into
`SubExpCircuitIndistinguishableWithExp d'` at the outer security parameter `λ` (for every `d' > 0`,
including `d' = 1`).

## Main results

* `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging`: full complexity
  leveraging lifting an inner `SubExpCircuitIndistinguishableWithExp d` primitive at
  `κ₂ λ ≥ (n λ + λ) ^ e` (`d < e`) across `2 ^ (n λ) * poly` advantage loss and `poly` circuit
  overhead to `SubExpCircuitIndistinguishableWithExp d'` at outer parameter `λ`.
* `Cslib.Crypto.SubExpCircuitIndistinguishableWithExp.of_pow_two_hybrid`: complexity leveraging
  combined directly with `CircuitIndistinguishableAt.hybrid_pow_two_of_bind_reduction` for
  `2 ^ (n λ)`-step hybrids whose inner challenge pair may vary per hop.
* `Cslib.Crypto.SubExpCircuitIndistinguishable.of_complexityLeveraging`: existential-exponent
  complexity-leveraging corollary.

## References

* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 3.2.
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean Filter
open scoped NNReal

/-! ### Elementary `ℕ`/`ℝ≥0` leveraging inequalities -/

/-- Pure `ℕ` circuit-size absorption: when `mulOverhead, addOverhead ≤ 2 ^ u`, `m ≤ u`, and
`1 ≤ u`, the transformed circuit size `mulOverhead * 2 ^ m + addOverhead` fits inside
`2 ^ (3 * u)`. -/
private theorem complexityLeveraging_size_le {u m mulOverhead addOverhead : ℕ}
    (hu : 1 ≤ u) (hm : m ≤ u) (hmul : mulOverhead ≤ 2 ^ u) (hadd : addOverhead ≤ 2 ^ u) :
    mulOverhead * 2 ^ m + addOverhead ≤ 2 ^ (3 * u) := by
  have h1 : mulOverhead * 2 ^ m ≤ 2 ^ u * 2 ^ u :=
    Nat.mul_le_mul hmul (Nat.pow_le_pow_right (by omega) hm)
  have h2 : addOverhead ≤ 2 ^ u * 2 ^ u :=
    hadd.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  calc mulOverhead * 2 ^ m + addOverhead
      ≤ 2 ^ u * 2 ^ u + 2 ^ u * 2 ^ u := Nat.add_le_add h1 h2
    _ = 2 ^ (2 * u + 1) := by
        rw [← pow_add, ← two_mul, show u + u = 2 * u by omega, pow_succ']
    _ ≤ 2 ^ (3 * u) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Pure `ℝ≥0` advantage absorption: when `n ≤ u`, `loss ≤ 2 ^ u`, and `m ≤ u`, the leveraged
loss `2 ^ n * loss * (2 ^ (3 * u))⁻¹` is at most `(2 ^ m)⁻¹`. -/
private theorem complexityLeveraging_adv_le {u n m loss : ℕ}
    (hn : n ≤ u) (hm : m ≤ u) (hloss : loss ≤ 2 ^ u) :
    ((2 : ℝ≥0) ^ n) * (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (3 * u))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
  have h2n : ((2 : ℝ≥0) ^ n) ≤ (2 : ℝ≥0) ^ u := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hn
  have hloss' : (loss : ℝ≥0) ≤ (2 : ℝ≥0) ^ u := by
    exact_mod_cast hloss
  have h2m : ((2 : ℝ≥0) ^ u)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hm)
  have hsplit : ((2 : ℝ≥0) ^ (3 * u)) = ((2 : ℝ≥0) ^ u * (2 : ℝ≥0) ^ u) * (2 : ℝ≥0) ^ u := by
    rw [← pow_add, ← pow_add, show u + u + u = 3 * u by omega]
  calc ((2 : ℝ≥0) ^ n) * (loss : ℝ≥0) * ((2 : ℝ≥0) ^ (3 * u))⁻¹
      ≤ ((2 : ℝ≥0) ^ u * (2 : ℝ≥0) ^ u) * ((2 : ℝ≥0) ^ (3 * u))⁻¹ := by gcongr
    _ = ((2 : ℝ≥0) ^ u)⁻¹ := by
        rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := h2m

/-! ### Complexity-leveraging theorems -/

/-- **Integer-root complexity leveraging**: given an inner primitive satisfying
`SubExpCircuitIndistinguishableWithExp d` instantiated at a leveraged security parameter
`κ₂ l ≥ (n l + l) ^ e` with `d < e`, any reduction incurring `2 ^ (n l) * loss l` advantage loss
and `mulOverhead l * S + addOverhead l` circuit-size overhead (with `mulOverhead`, `addOverhead`,
and `loss` bounded by a polynomially bounded function of `n l + l`) yields
`SubExpCircuitIndistinguishableWithExp d'` at the outer parameter `l` for every `0 < d'`. -/
theorem SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging
    {d e d' : ℕ} (he : d < e) (hd' : 0 < d')
    {n κ₂ innerWidth width mulOverhead addOverhead loss poly : ℕ → ℕ}
    {innerX innerY X Y : ℕ → PMF (List Bool)}
    (hinner : SubExpCircuitIndistinguishableWithExp d innerWidth innerX innerY)
    (hκ₂ : ∀ᶠ l in atTop, (n l + l) ^ e ≤ κ₂ l)
    (hX : ∀ l, ∀ bs ∈ (X l).support, bs.length ≤ width l)
    (hY : ∀ l, ∀ bs ∈ (Y l).support, bs.length ≤ width l)
    (hpoly : PolynomiallyBounded poly)
    (hmul : ∀ᶠ l in atTop, mulOverhead l ≤ poly (n l + l))
    (hadd : ∀ᶠ l in atTop, addOverhead l ≤ poly (n l + l))
    (hloss : ∀ᶠ l in atTop, loss l ≤ poly (n l + l))
    (hred : ∀ᶠ l in atTop, ∀ (S : ℕ) (ε : ℝ≥0),
      CircuitIndistinguishableAt (innerWidth (κ₂ l))
        (mulOverhead l * S + addOverhead l) ε (innerX (κ₂ l)) (innerY (κ₂ l)) →
      CircuitIndistinguishableAt (width l) S
        (((2 : ℝ≥0) ^ n l) * (loss l : ℝ≥0) * ε) (X l) (Y l)) :
    SubExpCircuitIndistinguishableWithExp d' width X Y := by
  obtain ⟨hd, -, -, hsecInner⟩ := hinner
  have hepos : 0 < e := lt_trans hd he
  have hu_top : Tendsto (fun l => n l + l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_add_left l (n l)) tendsto_id
  have hκ₂_top : Tendsto κ₂ atTop atTop :=
    tendsto_atTop_mono' atTop hκ₂ ((tendsto_pow_atTop hepos.ne').comp hu_top)
  have hinner_at := hκ₂_top.eventually hsecInner
  have hshift := hκ₂_top.eventually (Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 3 0)
  have hpoly2 := hu_top.eventually (by
    simpa only [Nat.div_one] using hpoly.subexponentiallyBounded.eventually_le_two_pow_div 1
      Nat.one_pos)
  refine ⟨hd', hX, hY, ?_⟩
  filter_upwards [hinner_at, hκ₂, hshift, hpoly2, hmul, hadd, hloss, hred, eventually_ge_atTop 1]
    with l hsec hlκ₂ hlshift hlpoly hlmul hladd hlloss hlred hl1 m hm
  set u := n l + l
  have hu1 : 1 ≤ u := by omega
  have hml : m ≤ l := (Nat.le_self_pow (Nat.ne_of_gt hd') m).trans hm
  have hmu : m ≤ u := by omega
  have hnu : n l ≤ u := Nat.le_add_right _ _
  have hM : (3 * u) ^ d ≤ κ₂ l := by
    simpa only [add_zero] using hlshift u ((Nat.pow_le_pow_right hu1 he).trans hlκ₂)
  have hsz : mulOverhead l * 2 ^ m + addOverhead l ≤ 2 ^ (3 * u) :=
    complexityLeveraging_size_le hu1 hmu (hlmul.trans hlpoly) (hladd.trans hlpoly)
  have hadv : ((2 : ℝ≥0) ^ n l) * (loss l : ℝ≥0) * ((2 : ℝ≥0) ^ (3 * u))⁻¹ ≤
      ((2 : ℝ≥0) ^ m)⁻¹ :=
    complexityLeveraging_adv_le hnu hmu (hlloss.trans hlpoly)
  have hstep := hlred (2 ^ m) ((2 : ℝ≥0) ^ (3 * u))⁻¹
    ((hsec (3 * u) hM).mono hsz le_rfl)
  exact hstep.mono le_rfl hadv

/-- **Complexity leveraging for `2 ^ (n l)`-step hybrids with per-hop randomized reductions**:
combines `CircuitIndistinguishableAt.hybrid_pow_two_of_bind_reduction` with integer-root
complexity leveraging when each hop `i < 2 ^ (n l)` reduces (with reduction circuit size at most
`redSize l ≤ poly (n l + l)`) to an inner pair `(A l i a, B l i a)` that is uniformly secure at
the leveraged parameter `κ₂ l ≥ (n l + l) ^ e` (`d < e`). -/
theorem SubExpCircuitIndistinguishableWithExp.of_pow_two_hybrid
    {α : Type*} {d e d' : ℕ} (he : d < e) (hd' : 0 < d')
    {n κ₂ width redSize poly : ℕ → ℕ}
    (H : ℕ → ℕ → PMF (List Bool)) (wA : ℕ → ℕ → ℕ)
    (μ : ℕ → ℕ → PMF α) (A B : ℕ → ℕ → α → PMF (List Bool))
    (f : ℕ → ℕ → α → List Bool → List Bool)
    (hκ₂ : ∀ᶠ l in atTop, (n l + l) ^ e ≤ κ₂ l)
    (hH0 : ∀ l, ∀ bs ∈ (H l 0).support, bs.length ≤ width l)
    (hHend : ∀ l, ∀ bs ∈ (H l (2 ^ n l)).support, bs.length ≤ width l)
    (hpoly : PolynomiallyBounded poly)
    (hredSize : ∀ᶠ l in atTop, redSize l ≤ poly (n l + l))
    (hH : ∀ᶠ l in atTop, ∀ i < 2 ^ n l,
      H l i = (μ l i).bind (fun a => (A l i a).map (f l i a)) ∧
      H l (i + 1) = (μ l i).bind (fun a => (B l i a).map (f l i a)))
    (hf : ∀ᶠ l in atTop, ∀ i < 2 ^ n l, ∀ a ∈ (μ l i).support,
      (∀ bs ∈ (A l i a).support, (f l i a bs).length ≤ width l) ∧
      (∀ bs ∈ (B l i a).support, (f l i a bs).length ≤ width l))
    (hR : ∀ᶠ l in atTop, ∀ i < 2 ^ n l, ∀ a ∈ (μ l i).support,
      ∃ R : Circuit signature (2 * wA l i + 1) (2 * width l + 1),
        R.size ≤ redSize l ∧
        (∀ bs ∈ (A l i a).support,
          R.eval interpretation (toFixedBitString (wA l i) bs) =
            toFixedBitString (width l) (f l i a bs)) ∧
        (∀ bs ∈ (B l i a).support,
          R.eval interpretation (toFixedBitString (wA l i) bs) =
            toFixedBitString (width l) (f l i a bs)))
    (hinner : ∀ᶠ l in atTop, ∀ M : ℕ, M ^ d ≤ κ₂ l →
      ∀ i < 2 ^ n l, ∀ a ∈ (μ l i).support,
        CircuitIndistinguishableAt (wA l i) (2 ^ M) ((2 : ℝ≥0) ^ M)⁻¹
          (A l i a) (B l i a)) :
    SubExpCircuitIndistinguishableWithExp d' width (fun l => H l 0) (fun l => H l (2 ^ n l)) := by
  have hepos : 0 < e := Nat.zero_lt_of_lt he
  have hu_top : Tendsto (fun l => n l + l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_add_left l (n l)) tendsto_id
  have hκ₂_top : Tendsto κ₂ atTop atTop :=
    tendsto_atTop_mono' atTop hκ₂ ((tendsto_pow_atTop hepos.ne').comp hu_top)
  have hshift := hκ₂_top.eventually (Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 3 0)
  have hpoly2 := hu_top.eventually (by
    simpa only [Nat.div_one] using hpoly.subexponentiallyBounded.eventually_le_two_pow_div 1
      Nat.one_pos)
  refine ⟨hd', hH0, hHend, ?_⟩
  filter_upwards [hκ₂, hshift, hpoly2, hredSize, hH, hf, hR, hinner, eventually_ge_atTop 1]
    with l hlκ₂ hlshift hlpoly hlredSz hlH hlf hlR hlinner hl1 m hm
  set u := n l + l
  have hu1 : 1 ≤ u := by omega
  have hml : m ≤ l := (Nat.le_self_pow (Nat.ne_of_gt hd') m).trans hm
  have hmu : m ≤ u := by omega
  have hnu : n l ≤ u := Nat.le_add_right _ _
  have hM : (3 * u) ^ d ≤ κ₂ l := by
    simpa only [add_zero] using hlshift u ((Nat.pow_le_pow_right hu1 he).trans hlκ₂)
  have hsz : 2 ^ m + redSize l ≤ 2 ^ (3 * u) := by
    have h1 := complexityLeveraging_size_le (mulOverhead := 1) hu1 hmu
      (Nat.one_le_pow u 2 (by omega)) (hlredSz.trans hlpoly)
    simpa only [one_mul] using h1
  have hadv : ((2 : ℝ≥0) ^ n l) * ((2 : ℝ≥0) ^ (3 * u))⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
    have h1 := complexityLeveraging_adv_le (loss := 1) hnu hmu (Nat.one_le_pow u 2 (by omega))
    simpa only [Nat.cast_one, mul_one] using h1
  have hhyb := CircuitIndistinguishableAt.hybrid_pow_two_of_bind_reduction
    (sizeBound := 2 ^ m) (redSize := redSize l) (ε := ((2 : ℝ≥0) ^ (3 * u))⁻¹)
    (H l) (n l) (wA l) (μ l) (A l) (B l) (f l) hlH hlf hlR
    (fun i hi a ha => (hlinner (3 * u) hM i hi a ha).mono hsz le_rfl)
  exact hhyb.mono le_rfl hadv

/-- Existential-exponent complexity-leveraging corollary. -/
theorem SubExpCircuitIndistinguishable.of_complexityLeveraging
    {d e : ℕ} (he : d < e)
    {n κ₂ innerWidth width mulOverhead addOverhead loss poly : ℕ → ℕ}
    {innerX innerY X Y : ℕ → PMF (List Bool)}
    (hinner : SubExpCircuitIndistinguishableWithExp d innerWidth innerX innerY)
    (hκ₂ : ∀ᶠ l in atTop, (n l + l) ^ e ≤ κ₂ l)
    (hX : ∀ l, ∀ bs ∈ (X l).support, bs.length ≤ width l)
    (hY : ∀ l, ∀ bs ∈ (Y l).support, bs.length ≤ width l)
    (hpoly : PolynomiallyBounded poly)
    (hmul : ∀ᶠ l in atTop, mulOverhead l ≤ poly (n l + l))
    (hadd : ∀ᶠ l in atTop, addOverhead l ≤ poly (n l + l))
    (hloss : ∀ᶠ l in atTop, loss l ≤ poly (n l + l))
    (hred : ∀ᶠ l in atTop, ∀ (S : ℕ) (ε : ℝ≥0),
      CircuitIndistinguishableAt (innerWidth (κ₂ l))
        (mulOverhead l * S + addOverhead l) ε (innerX (κ₂ l)) (innerY (κ₂ l)) →
      CircuitIndistinguishableAt (width l) S
        (((2 : ℝ≥0) ^ n l) * (loss l : ℝ≥0) * ε) (X l) (Y l)) :
    SubExpCircuitIndistinguishable width X Y :=
  (SubExpCircuitIndistinguishableWithExp.of_complexityLeveraging he Nat.one_pos hinner hκ₂
    hX hY hpoly hmul hadd hloss hred).subExp

end Cslib.Crypto
