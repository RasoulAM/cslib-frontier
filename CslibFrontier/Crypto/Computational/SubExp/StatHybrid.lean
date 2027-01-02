/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.SubExp.CloseToHybrid
import CslibFrontier.Crypto.Computational.SubExp.Hybrid
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Sub-exponential statistical and mixed computational-statistical hybrid combinators

Provides domain-independent combinators lifting statistical (`CloseTo`) closeness bounds and
mixed computational-plus-statistical polynomial-length hybrids into
`Cslib.Crypto.SubExpCircuitIndistinguishable` and
`Cslib.Crypto.SubExpCircuitIndistinguishableWithExp`.

## Main definitions

* `Cslib.Crypto.SubExp.SubExpTVErr`: sub-exponential total-variation decay predicate (`m ^ d ≤ κ`
  implies `tvErr κ ≤ 2 ^ (-m)`).

## Main results

* `Cslib.Crypto.SubExp.subExpTVErr_const_div_two_pow`, `.subExpTVErr_inv_two_pow`: exponential
  decay witnesses for `SubExpTVErr`.
* `Cslib.Crypto.SubExp.subExp_of_closeTo_exp`: lifts `CloseTo (X κ) (Y κ) (P κ / 2 ^ κ)` for
  polynomially bounded `P` to `SubExpCircuitIndistinguishableWithExp 2`.
* `Cslib.Crypto.SubExp.subExp_of_closeTo_poly_mul`: lifts `CloseTo (X κ) (Y κ) (P κ * err κ)`
  for polynomially bounded `P` and `SubExpTVErr err` to `SubExpCircuitIndistinguishable`.
* `Cslib.Crypto.SubExp.subExp_of_polyHybrid_stat`: lifts a polynomial-length hybrid alternating a
  computational hop (via a single `ComputableInPolyTime` transform) and an exponentially small
  statistical hop (`CloseTo (M κ j) (H κ (j + 1)) (P κ / 2 ^ κ)`) into
  `SubExpCircuitIndistinguishableWithExp (d + 2)`, delegating circuit compilation directly to
  `Cslib.Crypto.SubExp.subExp_of_polyHybrid`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 9.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Section 3.2.
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997], Section 4.
-/

public section

namespace Cslib.Crypto.SubExp

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Crypto
open Turing.MultiTapeTM Filter QuasipolynomiallyBounded
open scoped NNReal

/-- Sub-exponential decay predicate for a statistical total-variation error sequence `tvErr`. -/
@[expose] def SubExpTVErr (tvErr : ℕ → ℝ≥0) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ → tvErr κ ≤ ((2 : ℝ≥0) ^ m)⁻¹

/-- Every exponential decay `c / 2 ^ κ` satisfies `SubExpTVErr`. -/
theorem subExpTVErr_const_div_two_pow (c : ℕ) :
    SubExpTVErr (fun κ => (c : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
  refine ⟨2, by decide, ?_⟩
  filter_upwards [eventually_atTop.mpr ⟨max 4 (2 * c), fun κ hκ => hκ⟩] with κ hκ m hm
  have h2m : 2 * m ≤ κ := by
    rcases le_or_gt 2 m with h2 | hlt
    · nlinarith
    · omega
  have hcm : c + m ≤ κ := by omega
  have hc2 : (c : ℝ≥0) ≤ (2 : ℝ≥0) ^ c := by exact_mod_cast (Nat.lt_pow_self (by decide)).le
  have hpow : (2 : ℝ≥0) ^ (c + m) ≤ (2 : ℝ≥0) ^ κ := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hcm
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (c : ℝ≥0) * (2 : ℝ≥0) ^ m ≤ (2 : ℝ≥0) ^ c * (2 : ℝ≥0) ^ m := by gcongr
    _ = (2 : ℝ≥0) ^ (c + m) := (pow_add ..).symm
    _ ≤ (2 : ℝ≥0) ^ κ := hpow

/-- Pure exponential decay `(2 ^ κ)⁻¹` satisfies `SubExpTVErr`. -/
theorem subExpTVErr_inv_two_pow : SubExpTVErr (fun κ => ((2 : ℝ≥0) ^ κ)⁻¹) := by
  simpa only [Nat.cast_one, one_div] using subExpTVErr_const_div_two_pow 1

/-- Any two bounded-width ensembles whose `CloseTo` distance is eventually at most
`P κ / 2 ^ κ` for polynomially bounded `P` are `SubExpCircuitIndistinguishableWithExp 2`. -/
theorem subExp_of_closeTo_exp {width P : ℕ → ℕ} {X Y : ℕ → PMF (List Bool)}
    (hP : PolynomiallyBounded P)
    (hX : ∀ κ, ∀ bs ∈ (X κ).support, bs.length ≤ width κ)
    (hY : ∀ κ, ∀ bs ∈ (Y κ).support, bs.length ≤ width κ)
    (hclose : ∀ᶠ κ in atTop, CloseTo (X κ) (Y κ) (((P κ : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0))) :
    SubExpCircuitIndistinguishableWithExp 2 width X Y := by
  refine ⟨by decide, hX, hY, ?_⟩
  filter_upwards [hclose,
    (of_polynomiallyBounded hP).eventually_le_two_pow_nthRoot (r := 2) (by decide),
    eventually_atTop.mpr ⟨4, fun κ hκ => hκ⟩] with κ hcl hPκ hκ4 m hm
  have hr : m ≤ Nat.nthRoot 2 κ := (Nat.le_nthRoot_iff (by decide)).2 hm
  have h2r : 2 * Nat.nthRoot 2 κ ≤ κ := by
    have hsq := Nat.pow_nthRoot_le (n := 2) (a := κ) (Or.inl (by decide))
    rcases le_or_gt 2 (Nat.nthRoot 2 κ) with h2 | hlt
    · nlinarith
    · omega
  have hPbound : ((P κ : ℝ≥0) / (2 : ℝ≥0) ^ κ) ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
    have h1 : (P κ : ℝ≥0) ≤ (2 : ℝ≥0) ^ Nat.nthRoot 2 κ := by exact_mod_cast hPκ
    have h2 : (2 : ℝ≥0) ^ (Nat.nthRoot 2 κ + m) ≤ (2 : ℝ≥0) ^ κ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (P κ : ℝ≥0) * (2 : ℝ≥0) ^ m ≤ (2 : ℝ≥0) ^ Nat.nthRoot 2 κ * (2 : ℝ≥0) ^ m := by gcongr
      _ = (2 : ℝ≥0) ^ (Nat.nthRoot 2 κ + m) := (pow_add ..).symm
      _ ≤ (2 : ℝ≥0) ^ κ := h2
  exact (circuitIndistinguishableAt_of_closeTo (hX κ) (hY κ) hcl).mono le_rfl hPbound

/-- Any two bounded-width ensembles whose `CloseTo` distance is eventually at most `P κ * err κ`
where `P` is polynomially bounded and `err` decays sub-exponentially are
`SubExpCircuitIndistinguishable`. -/
theorem subExp_of_closeTo_poly_mul {width P : ℕ → ℕ} {err : ℕ → ℝ≥0} {X Y : ℕ → PMF (List Bool)}
    (hP : PolynomiallyBounded P) (herr : SubExpTVErr err)
    (hX : ∀ κ, ∀ bs ∈ (X κ).support, bs.length ≤ width κ)
    (hY : ∀ κ, ∀ bs ∈ (Y κ).support, bs.length ≤ width κ)
    (hclose : ∀ᶠ κ in atTop, CloseTo (X κ) (Y κ) (((P κ : ℝ≥0) * err κ : ℝ≥0))) :
    SubExpCircuitIndistinguishable width X Y := by
  obtain ⟨d, hd, hsec⟩ := herr
  refine ⟨d + 1, Nat.succ_pos d, hX, hY, ?_⟩
  filter_upwards [hclose, hsec, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le d 2 0,
    (of_polynomiallyBounded hP).eventually_le_two_pow_nthRoot (Nat.succ_pos d)]
    with κ hcl hκ hshift hPκ m hm
  set r := Nat.nthRoot (d + 1) κ
  have hmr : m ≤ r := (Nat.le_nthRoot_iff d.succ_ne_zero).2 hm
  have h2r : (2 * r) ^ d ≤ κ := by
    simpa using hshift r (Nat.pow_nthRoot_le (Or.inl d.succ_ne_zero))
  have hPbound : (P κ : ℝ≥0) * err κ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := by
    have h1 : (P κ : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast hPκ
    have h2 : err κ ≤ ((2 : ℝ≥0) ^ (2 * r))⁻¹ := hκ (2 * r) h2r
    have h3 : ((2 : ℝ≥0) ^ r)⁻¹ ≤ ((2 : ℝ≥0) ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hmr)
    calc (P κ : ℝ≥0) * err κ ≤ (2 : ℝ≥0) ^ r * ((2 : ℝ≥0) ^ (2 * r))⁻¹ := by gcongr
      _ = ((2 : ℝ≥0) ^ r)⁻¹ := by
          rw [two_mul, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ ((2 : ℝ≥0) ^ m)⁻¹ := h3
  exact (circuitIndistinguishableAt_of_closeTo (hX κ) (hY κ) hcl).mono le_rfl hPbound

private theorem hybrid_stat_err_le {d κ m hops P : ℕ} (hκ16 : 16 ≤ κ)
    (hmr : m ≤ Nat.nthRoot (d + 2) κ) (hhopsLe : hops ≤ 2 ^ Nat.nthRoot (d + 2) κ)
    (hPLe : P ≤ 2 ^ Nat.nthRoot (d + 2) κ) :
    (hops : ℝ≥0) *
        (((2 : ℝ≥0) ^ (2 * Nat.nthRoot (d + 2) κ + 2))⁻¹ + (P : ℝ≥0) / (2 : ℝ≥0) ^ κ) ≤
      ((2 : ℝ≥0) ^ m)⁻¹ := by
  set r := Nat.nthRoot (d + 2) κ
  have h3r : 3 * r + 2 ≤ κ := by
    have hpow := Nat.pow_nthRoot_le (n := d + 2) (a := κ) (Or.inl (Nat.succ_ne_zero _))
    have hsq : r ^ 2 ≤ r ^ (d + 2) := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr0) (by omega)
    rcases le_or_gt 4 r with h4 | hlt
    · nlinarith
    · omega
  have hstatLe : (P : ℝ≥0) / (2 : ℝ≥0) ^ κ ≤ ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ := by
    have h1 : (P : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast hPLe
    have h2 : (2 : ℝ≥0) ^ (3 * r + 2) ≤ (2 : ℝ≥0) ^ κ := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h3r
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (P : ℝ≥0) * (2 : ℝ≥0) ^ (2 * r + 2)
        ≤ (2 : ℝ≥0) ^ r * (2 : ℝ≥0) ^ (2 * r + 2) := by gcongr
      _ = (2 : ℝ≥0) ^ (3 * r + 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ≥0) ^ κ := h2
  have hhopsR : (hops : ℝ≥0) ≤ (2 : ℝ≥0) ^ r := by exact_mod_cast hhopsLe
  have hsum : ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ + (P : ℝ≥0) / (2 : ℝ≥0) ^ κ ≤
      ((2 : ℝ≥0) ^ (2 * r + 1))⁻¹ := by
    calc _ ≤ ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ + ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ := add_le_add le_rfl hstatLe
      _ = 2 * ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ := (two_mul _).symm
      _ = ((2 : ℝ≥0) ^ (2 * r + 1))⁻¹ := by
          rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  refine (mul_le_mul' hhopsR hsum).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    ← pow_add]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r + m ≤ 2 * r + 1)

private theorem length_of_bind_map_le {α : Type*} {w : ℕ} {μ : PMF α} {X : PMF (List Bool)}
    {F : α × List Bool → List Bool} {Y : PMF (List Bool)}
    (hY : Y = μ.bind fun a => X.map fun bs => F (a, bs))
    (hF : ∀ a ∈ μ.support, ∀ bs ∈ X.support, (F (a, bs)).length ≤ w) :
    ∀ bs ∈ Y.support, bs.length ≤ w := by
  intro bs hbs
  rw [hY] at hbs
  obtain ⟨a, ha, hbs1⟩ := (PMF.mem_support_bind_iff ..).mp hbs
  obtain ⟨bs', hbs', rfl⟩ := (PMF.mem_support_map_iff ..).mp hbs1
  exact hF a ha bs' hbs'

/-- Polynomial-length hybrid lifting with a combined computational hop (`H κ j -> M κ j`) and
exponentially small statistical hop (`CloseTo (M κ j) (H κ (j + 1)) (P κ / 2 ^ κ)`). Only the
final endpoint width bound `hHend` is required; all earlier widths `j < hops κ` are derived from
`hHM` and `hFlen`, and circuit compilation delegates directly to `subExp_of_polyHybrid`. -/
theorem subExp_of_polyHybrid_stat
    {α : Type*} {encAux : α ↪ List Bool} {d : ℕ}
    {wIn wOut hops auxMaxLen P : ℕ → ℕ}
    {A B : ℕ → PMF (List Bool)}
    (H M : ℕ → ℕ → PMF (List Bool)) (μ : ℕ → ℕ → PMF α)
    (F : α × List Bool → List Bool)
    (hF : ComputableInPolyTime F (encProd encAux encBits) encBits)
    (hinner : SubExpCircuitIndistinguishableWithExp d wIn A B)
    (hwIn : PolynomiallyBounded wIn) (hwOut : PolynomiallyBounded wOut)
    (hhops : PolynomiallyBounded hops) (hauxPoly : PolynomiallyBounded auxMaxLen)
    (hP : PolynomiallyBounded P)
    (hHend : ∀ κ, ∀ bs ∈ (H κ (hops κ)).support, bs.length ≤ wOut κ)
    (hauxLen : ∀ κ, ∀ j < hops κ, ∀ a ∈ (μ κ j).support, (encAux a).length ≤ auxMaxLen κ)
    (hHM : ∀ κ, ∀ j < hops κ,
      H κ j = (μ κ j).bind (fun a => (A κ).map fun bs => F (a, bs)) ∧
      M κ j = (μ κ j).bind (fun a => (B κ).map fun bs => F (a, bs)))
    (hFlen : ∀ κ, ∀ j < hops κ, ∀ a ∈ (μ κ j).support,
      (∀ bs ∈ (A κ).support, (F (a, bs)).length ≤ wOut κ) ∧
      (∀ bs ∈ (B κ).support, (F (a, bs)).length ≤ wOut κ))
    (hstat : ∀ κ, ∀ j < hops κ,
      CloseTo (M κ j) (H κ (j + 1)) (((P κ : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0))) :
    SubExpCircuitIndistinguishableWithExp (d + 2) wOut
      (fun κ => H κ 0) (fun κ => H κ (hops κ)) := by
  have hHlen (κ j : ℕ) (hj : j ≤ hops κ) : ∀ bs ∈ (H κ j).support, bs.length ≤ wOut κ :=
    hj.eq_or_lt.elim (· ▸ hHend κ) fun hlt =>
      length_of_bind_map_le (hHM κ j hlt).1 fun a ha => (hFlen κ j hlt a ha).1
  let advSet (κ j : ℕ) : Set ℝ≥0 :=
    { e | ∃ D : Circuit signature (2 * wOut κ + 1) 1,
      D.size ≤ 2 ^ Nat.nthRoot (d + 2) κ ∧ circuitDistinguishingAdvantage D (H κ j) (M κ j) = e }
  have hmax (κ : ℕ) (hpos : 0 < hops κ) :
      ∃ j : Fin (hops κ), ∀ i : Fin (hops κ), sSup (advSet κ i.val) ≤ sSup (advSet κ j.val) :=
    let ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (hops κ) => sSup (advSet κ i.val)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hpos⟩⟩)
    ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  let idx (κ : ℕ) : ℕ := if h : 0 < hops κ then (Classical.choose (hmax κ h)).val else 0
  let hops1 (κ : ℕ) : ℕ := if 0 < hops κ then 1 else 0
  let H1 (κ : ℕ) : ℕ → PMF (List Bool) | 0 => H κ (idx κ) | _ => M κ (idx κ)
  have hidxLt (κ : ℕ) (hpos : 0 < hops κ) : idx κ < hops κ := by
    simpa only [idx, hpos, ↓reduceDIte] using (Classical.choose (hmax κ hpos)).isLt
  have hposOf {κ j : ℕ} (hj : j < hops1 κ) : 0 < hops κ ∧ j = 0 := by
    dsimp only [hops1] at hj
    split_ifs at hj <;> omega
  obtain ⟨_, _, _, hsec1⟩ := subExp_of_polyHybrid (encAux := encAux) (d := d) (wIn := wIn)
    (wOut := wOut) (hops := hops1) (auxMaxLen := auxMaxLen) H1 (fun κ _ => μ κ (idx κ)) F hF
    hinner hwIn hwOut
    ((by fun_prop : PolynomiallyBounded fun _ => 1).mono
      (Eventually.of_forall fun κ => by grind))
    hauxPoly
    (fun κ => hHlen κ (idx κ) (if h : 0 < hops κ then (hidxLt κ h).le else by simp [idx, h]))
    (fun κ _ hj => hauxLen κ (idx κ) (hidxLt κ (hposOf hj).1))
    (fun κ _ hj => (hposOf hj).2 ▸ hHM κ (idx κ) (hidxLt κ (hposOf hj).1))
    (fun κ _ hj => hFlen κ (idx κ) (hidxLt κ (hposOf hj).1))
  refine ⟨Nat.succ_pos _, fun κ => hHlen κ 0 (Nat.zero_le _), hHend, ?_⟩
  filter_upwards [hsec1, Cslib.ForMathlib.Nat.eventually_mul_add_pow_le (d + 1) 2 2,
    (of_polynomiallyBounded hhops).eventually_le_two_pow_nthRoot (Nat.succ_pos _),
    (of_polynomiallyBounded hP).eventually_le_two_pow_nthRoot (Nat.succ_pos _),
    eventually_atTop.mpr ⟨16, fun _ h => h⟩] with κ hκ1 hshift hhopsLe hPLe hκ16 m hm
  by_cases hpos : 0 < hops κ
  · set r := Nat.nthRoot (d + 2) κ
    have hmr : m ≤ r := (Nat.le_nthRoot_iff (Nat.succ_ne_zero _)).2 hm
    have hidxSec := hκ1 (2 * r + 2) (hshift r (Nat.pow_nthRoot_le (Or.inl (Nat.succ_ne_zero _))))
    simp only [H1, hops1, hpos, ↓reduceIte] at hidxSec
    have hsupIdx : sSup (advSet κ (idx κ)) ≤ ((2 : ℝ≥0) ^ (2 * r + 2))⁻¹ :=
      csSup_le ⟨_, Circuit.wiring signature fun _ : Fin 1 => (0 : Fin (2 * wOut κ + 1)),
          Nat.zero_le _, rfl⟩ fun _ ⟨D, hDs, hDe⟩ =>
        hDe ▸ hidxSec.2.2 D (hDs.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    refine (CircuitIndistinguishableAt.hybrid (H κ) (hops κ) _ (hHlen κ 0 (Nat.zero_le _))
      fun j hj => ?_).mono le_rfl (hybrid_stat_err_le hκ16 hmr hhopsLe hPLe)
    have hMlen := length_of_bind_map_le (hHM κ j hj).2 fun a ha => (hFlen κ j hj a ha).2
    have hcomp : CircuitIndistinguishableAt (wOut κ) (2 ^ m) (((2 : ℝ≥0) ^ (2 * r + 2))⁻¹)
        (H κ j) (M κ j) :=
      ⟨hHlen κ j hj.le, hMlen, fun D hD =>
        (le_csSup (s := advSet κ j) ⟨1, fun _ ⟨_, _, h⟩ => h ▸ Game.advantage_le_one _ _⟩
            ⟨D, hD.trans (Nat.pow_le_pow_right (by decide) hmr), rfl⟩).trans
          ((by simpa only [idx, hpos, ↓reduceDIte] using
            Classical.choose_spec (hmax κ hpos) ⟨j, hj⟩ :
              sSup (advSet κ j) ≤ sSup (advSet κ (idx κ))).trans hsupIdx)⟩
    exact hcomp.trans (circuitIndistinguishableAt_of_closeTo hMlen (hHlen κ (j + 1) hj)
      (hstat κ j hj))
  · rw [show hops κ = 0 by omega]
    exact CircuitIndistinguishableAt.refl (hHlen κ 0 (Nat.zero_le _))

end Cslib.Crypto.SubExp
