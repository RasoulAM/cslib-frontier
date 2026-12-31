/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Dual
public import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables
public import CslibFrontier.Logics.Propositional.CSP.MaxCSP
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Håstad's 3-OR Dictator-vs.-No-Notables test for Max-E3-Sat

The predicates of **Max-E3-Sat** are the 8 logical OR functions on 3 literals
(`Logic.PL.CSP.e3SatArity`, `Logic.PL.CSP.e3SatSem`): a polarity tuple `p : Fin 3 → Bool` holds on
`[u, v, w]` when at least one literal matches (`MaxCSP.clauseSem (List.ofFn p) [u, v, w]`). Under
a randomized assignment `g : V → ℝ` whose values represent independent `±1` means, a 3-OR clause
holds with probability `1 - (1 - s₀ g u)(1 - s₁ g v)(1 - s₂ g w) / 8`, where `sⱼ = signVal (p j)`
(`Logic.PL.CSP.satProb_e3SatSem`).

Following [O'Donnell, Theorem 7.41 and Exercise 7.29][ODonnell2014], we realize Håstad's
`(7/8 + δ, 1)`-Dictator-vs.-No-Notables test directly as a finite uniform Max-E3-Sat instance
`Logic.PL.CSP.e3SatTest a q n` at rational parameter `a / q`. Each check samples:
- `x, y : Fin n → Bool` and digits `m : Fin n → Fin q`, setting `z i = !y i` when `m i < a`
  (probability `a / q`) and `z i = !(xor (x i) (y i))` otherwise (probability `1 - a / q`), so
  that every coordinate triple `(x i, y i, z i)` satisfies `OXR(x i, y i, z i)` deterministically;
- a clause selector `c : Bool` choosing uniformly between the two 3-OR clauses `u ∨ v ∨ w` and
  `u ∨ ¬v ∨ ¬w` whose average satisfaction is `1/2 + (1/2) · 1_OXR(u, v, w)`;
- folding signs `s₀, s₁, s₂ : Bool` querying `x + const s₀`, `y + const s₁`, `z + const s₂` and
  XORing the literal polarities by `(s₀, s₁, s₂)`, which automatically averages any randomized
  assignment `g` to its odd part `BitString.oddPart g`.

Every dictator `x ↦ x i` satisfies every single check of `e3SatTest a q n`, giving perfect
completeness `1` (`Logic.PL.CSP.satFraction_e3SatTest_dictator`). On any `g : (Fin n → Bool) → ℝ`,
the test's value equals the exact Fourier formula of [O'Donnell, (7.7)][ODonnell2014] applied to
`h = oddPart g` and halved onto `[1/2, 1]` (`Logic.PL.CSP.expectedSatFraction_e3SatTest`), yielding
the quantitative soundness bound `Logic.PL.CSP.expectedSatFraction_e3SatTest_le_of_notables` for
`0 < q` and `a ≤ q`. When `0 < a` and `a < q`, `max (1 - a / q) (a / q) < 1` gives a
`(7/8 + (a / q) / 8, 1)`-Dictator-vs.-No-Notables test
(`Logic.PL.CSP.isDictatorVsNoNotables_e3SatTest`). Choosing `1 / (k + 2) < 8 * δ` proves
**Theorem 7.41** (`Logic.PL.CSP.exists_isDictatorVsNoNotables_e3Sat`): for every `0 < δ < 1/8`,
there exists a `(7/8 + δ, 1)`-Dictator-vs.-No-Notables test using 3-OR predicates.

## Main definitions

* `Cslib.Logic.PL.CSP.e3SatArity`, `Cslib.Logic.PL.CSP.e3SatSem`: the 8 logical OR predicates on
  3 literals.
* `Cslib.Logic.PL.CSP.oxrThird`, `Cslib.Logic.PL.CSP.e3SatPolarity`,
  `Cslib.Logic.PL.CSP.e3SatCheck`, `Cslib.Logic.PL.CSP.e3SatTest`: Håstad's folded 3-OR test at
  rational parameter `a / q`.

## Main results

* `Cslib.Logic.PL.CSP.satProb_e3SatSem`: multilinear formula for a 3-OR clause under a randomized
  assignment.
* `Cslib.Logic.PL.CSP.wellFormed_e3SatTest`, `Cslib.Logic.PL.CSP.satFraction_e3SatTest_dictator`:
  well-formedness and perfect completeness `1` on dictators.
* `Cslib.Logic.PL.CSP.expectedSatFraction_e3SatTest`: exact Fourier expansion matching
  [O'Donnell, (7.7)][ODonnell2014].
* `Cslib.Logic.PL.CSP.expectedSatFraction_e3SatTest_le_of_notables`: quantitative soundness bound
  for any truncation degree `t` ([O'Donnell, Exercise 7.29(c)][ODonnell2014]).
* `Cslib.Logic.PL.CSP.isDictatorVsNoNotables_e3SatTest`,
  `Cslib.Logic.PL.CSP.exists_isDictatorVsNoNotables_e3Sat`: Theorem 7.41.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Logic.PL.CSP

open Finset Filter Topology Cslib.BitString
open scoped BigOperators

/-- The arity of the **Max-E3-Sat predicates** [O'Donnell, Theorem 7.41][ODonnell2014]: three. -/
@[expose] def e3SatArity (_ : Fin 3 → Bool) : ℕ := 3

/-- The **Max-E3-Sat predicate semantics** on 3 literals: polarity tuple `p : Fin 3 → Bool` holds
on `values` when at least one literal matches (`MaxCSP.clauseSem (List.ofFn p) values`). -/
@[expose] def e3SatSem (p : Fin 3 → Bool) (values : List Bool) : Bool :=
  MaxCSP.clauseSem (List.ofFn p) values

/-- **A 3-OR clause at a randomized assignment**: with independent signs of means `g u`, `g v`,
`g w`, the 3-OR clause `p` holds with probability
`1 - (1 - signVal (p 0) * g u) * (1 - signVal (p 1) * g v) * (1 - signVal (p 2) * g w) / 8`. -/
theorem satProb_e3SatSem {V : Type*} (g : V → ℝ) (p : Fin 3 → Bool) (u v w : V) :
    (⟨p, [u, v, w]⟩ : Constraint (Fin 3 → Bool) V).satProb e3SatSem g =
      1 - (1 - signVal (p 0) * g u) * (1 - signVal (p 1) * g v) *
        (1 - signVal (p 2) * g w) / 8 := by
  have hfalse (a : Fin 3 → Bool) :
      e3SatSem p (List.ofFn a) = false ↔ a = fun i => !p i := by
    simp only [e3SatSem, MaxCSP.clauseSem, List.ofFn_succ, List.ofFn_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, List.zip_cons_cons, List.zip_nil_right,
      List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
      and_true]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
      cases ha : a _ <;> cases hp : p _ <;> simp_all
  have hind (a : Fin 3 → Bool) :
      (if e3SatSem p (List.ofFn a) = true then (1 : ℝ) else 0) =
        1 - if a = fun i => !p i then 1 else 0 := by
    by_cases ha : a = fun i => !p i
    · rw [ite_eq_left ha, (hfalse a).mpr ha]
      norm_num
    · rw [ite_eq_right ha, Bool.eq_true_of_not_eq_false (mt (hfalse a).mp ha)]
      norm_num
  rw [Constraint.satProb_def]
  change ∑ a : Fin 3 → Bool, meanWeight (fun i : Fin 3 => g [u, v, w][i.val]) a * _ = _
  simp only [hind, mul_sub, mul_one, Finset.sum_sub_distrib, sum_meanWeight, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [meanWeight_def, Fin.prod_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, List.getElem_cons_zero, List.getElem_cons_succ, signVal_not]
  ring

/-- The third query string in Håstad's OXR test [O'Donnell, Exercise 7.29(b)][ODonnell2014] at
rational parameter `a / q`: at coordinate `i`, set `z i = !y i` when `m i < a` (probability
`a / q`, so `y i · z i = -1`) and `z i = !(xor (x i) (y i))` otherwise (probability `1 - a / q`,
so `x i · y i · z i = -1`). -/
@[expose] def oxrThird (a : ℕ) {n q : ℕ} (x y : Fin n → Bool) (m : Fin n → Fin q) :
    Fin n → Bool :=
  fun i => if (m i : ℕ) < a then !y i else !(xor (x i) (y i))

/-- Polarity pattern for the folded 3-OR check: `c = false` selects `u ∨ v ∨ w`, `c = true`
selects `u ∨ ¬v ∨ ¬w`, and `(s₀, s₁, s₂)` applies the folding negations to the three literals. -/
@[expose] def e3SatPolarity (c s₀ s₁ s₂ : Bool) : Fin 3 → Bool :=
  ![xor true s₀, xor (!c) s₁, xor (!c) s₂]

/-- A single 3-OR check of Håstad's folded Max-E3-Sat Dictator-vs.-No-Notables test
[O'Donnell, Theorem 7.41 and Exercise 7.29][ODonnell2014]. -/
@[expose] def e3SatCheck (a : ℕ) {n q : ℕ} (x y : Fin n → Bool) (m : Fin n → Fin q)
    (c s₀ s₁ s₂ : Bool) : Constraint (Fin 3 → Bool) (Fin n → Bool) :=
  ⟨e3SatPolarity c s₀ s₁ s₂,
    [x + fun _ => s₀, y + fun _ => s₁, oxrThird a x y m + fun _ => s₂]⟩

/-- **Håstad's 3-OR Dictator-vs.-No-Notables test** on `n` bits at rational parameter `a / q`,
as a finite Max-E3-Sat instance [O'Donnell, Theorem 7.41 and Exercise 7.29][ODonnell2014]. -/
noncomputable def e3SatTest (a q n : ℕ) : CSP (Fin 3 → Bool) (Fin n → Bool) :=
  (univ : Finset ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin q) ×
      Bool × Bool × Bool × Bool)).toList.map
    fun (x, y, m, c, s₀, s₁, s₂) => e3SatCheck a x y m c s₀ s₁ s₂

/-- Membership characterization for checks of `e3SatTest`. -/
theorem mem_e3SatTest {a q n : ℕ} {c : Constraint (Fin 3 → Bool) (Fin n → Bool)} :
    c ∈ e3SatTest a q n ↔
      ∃ (x y : Fin n → Bool) (m : Fin n → Fin q) (b s₀ s₁ s₂ : Bool),
        e3SatCheck a x y m b s₀ s₁ s₂ = c := by
  simp [e3SatTest]

/-- Every check of `e3SatTest` has arity 3 (`e3SatArity`). -/
theorem wellFormed_e3SatTest (a q n : ℕ) : (e3SatTest a q n).WellFormed e3SatArity := by
  intro c hc
  obtain ⟨x, y, m, b, s₀, s₁, s₂, rfl⟩ := mem_e3SatTest.1 hc
  rfl

/-- **Perfect completeness**: every dictator satisfies every check of `e3SatTest a q n`, so
dictators pass with probability `1` [O'Donnell, Theorem 7.41 and Exercise 7.29(b)][ODonnell2014]. -/
theorem satFraction_e3SatTest_dictator (a q : ℕ) {n : ℕ} (i : Fin n) :
    (e3SatTest a q n).satFraction e3SatSem (fun x => x i) = 1 := by
  by_cases hq : 0 < q
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    rw [e3SatTest, satFraction_map_toList _ _
      ⟨(0, 0, fun _ => ⟨0, hq⟩, false, false, false, false), mem_univ _⟩]
    suffices h : ∀ t : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin q) ×
        Bool × Bool × Bool × Bool,
        (e3SatCheck a t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1
          t.2.2.2.2.2.2).eval e3SatSem (fun x => x i) = true by
      simp [h]
    rintro ⟨x, y, m, c, s₀, s₁, s₂⟩
    simp only [Constraint.eval, e3SatCheck, e3SatSem, e3SatPolarity, oxrThird, MaxCSP.clauseSem,
      List.map_cons, List.map_nil, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      List.zip_cons_cons, List.zip_nil_right, List.any_cons, List.any_nil, Bool.or_false,
      Pi.add_apply, Bool.add_eq_xor]
    split_ifs <;> cases x i <;> cases y i <;> cases c <;> cases s₀ <;> cases s₁ <;> cases s₂ <;> rfl
  · have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
    subst hq0
    have hempty : IsEmpty ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Fin 0) ×
        Bool × Bool × Bool × Bool) :=
      ⟨fun t => Fin.elim0 (t.2.2.1 i)⟩
    have hnil : e3SatTest a 0 n = [] := by
      simp [e3SatTest, Finset.univ_eq_empty]
    rw [hnil, satFraction_nil]

private theorem expect_e3SatCheck_fold {a q n : ℕ} (g : (Fin n → Bool) → ℝ)
    (x y : Fin n → Bool) (m : Fin n → Fin q) :
    𝔼 c : Bool, 𝔼 s₀ : Bool, 𝔼 s₁ : Bool, 𝔼 s₂ : Bool,
        (e3SatCheck a x y m c s₀ s₁ s₂).satProb e3SatSem g =
      7 / 8 - oddPart g x / 8 - oddPart g y * oddPart g (oxrThird a x y m) / 8 -
        oddPart g x * oddPart g y * oddPart g (oxrThird a x y m) / 8 := by
  have hadd0 (w : Fin n → Bool) : (w + fun _ => false) = w := by
    ext i
    simp [Bool.add_eq_xor]
  have hadd1 (w : Fin n → Bool) : (w + fun _ => true) = fun i => !w i := by
    ext i
    simp [Bool.add_eq_xor]
  simp only [e3SatCheck, satProb_e3SatSem, e3SatPolarity, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_bool, Fintype.sum_bool,
    hadd0, hadd1, Bool.not_true, Bool.not_false, Bool.xor_true, Bool.xor_false,
    signVal_true, signVal_false, oddPart_apply]
  push_cast
  ring

private theorem expect_oxrThird_mul_mul {a q n : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (f₁ f₂ f₃ : (Fin n → Bool) → ℝ) :
    let δ : ℝ := (a : ℝ) / q
    𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool, 𝔼 m : Fin n → Fin q,
        f₁ x * f₂ y * f₃ (oxrThird a x y m) =
      ∑ S : Finset (Fin n), fourierCoeff f₂ S * fourierCoeff f₃ S *
        ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) *
          fourierCoeff f₁ J := by
  intro δ
  let mask (x P : Fin n → Bool) : Fin n → Bool := fun i => !x i || P i
  have hoxr (x y : Fin n → Bool) (m : Fin n → Fin q) :
      oxrThird a x y m = y + mask x (fun i => decide ((m i : ℕ) < a)) := by
    ext i
    simp only [oxrThird, mask, Pi.add_apply, Bool.add_eq_xor]
    split_ifs with h <;> cases x i <;> cases y i <;> simp [h]
  have hber (x : Fin n → Bool) (S : Finset (Fin n)) :
      bernoulliAverage δ (fun P => chi ℝ S (mask x P)) =
        ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) * chi ℝ J x := by
    have hchi (P : Fin n → Bool) :
        chi ℝ S (mask x P) = ∏ i : Fin n, if i ∈ S then signVal (!x i || P i) else 1 := by
      simp only [chi_eq_prod_signVal, mask, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [hchi]
    rw [bernoulliAverage_prod δ (fun i b => if i ∈ S then signVal (!x i || b) else 1)]
    have hcoord (i : Fin n) :
        ((1 - δ) * (if i ∈ S then signVal (!x i || false) else 1) +
          δ * (if i ∈ S then signVal (!x i || true) else 1)) =
        if i ∈ S then (-1 : ℝ) * ((1 - δ) * signVal (x i) + δ) else 1 := by
      split_ifs
      · simp only [Bool.or_false, Bool.or_true, signVal_not, signVal_true]
        ring
      · ring
    simp_rw [hcoord, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Finset.prod_mul_distrib, Finset.prod_const, ← chi_eq_prod_signVal]
    ring
  have hinner (x : Fin n → Bool) :
      𝔼 y : Fin n → Bool, 𝔼 m : Fin n → Fin q, f₁ x * f₂ y * f₃ (oxrThird a x y m) =
        ∑ S : Finset (Fin n), fourierCoeff f₂ S * fourierCoeff f₃ S *
          ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) *
            (f₁ x * chi ℝ J x) := by
    have hm (y : Fin n → Bool) :
        𝔼 m : Fin n → Fin q, f₁ x * f₂ y * f₃ (oxrThird a x y m) =
          bernoulliAverage δ fun P => f₁ x * f₂ y * f₃ (y + mask x P) := by
      simp_rw [hoxr]
      exact expect_fin_lt_eq_bernoulliAverage hq ha fun P => f₁ x * f₂ y * f₃ (y + mask x P)
    simp_rw [hm]
    rw [← bernoulliAverage_expect_comm Finset.univ δ
      (fun P y => f₁ x * f₂ y * f₃ (y + mask x P))]
    have hy (P : Fin n → Bool) :
        𝔼 y : Fin n → Bool, f₁ x * f₂ y * f₃ (y + mask x P) =
          ∑ S : Finset (Fin n), (f₁ x * fourierCoeff f₂ S * fourierCoeff f₃ S) *
            chi ℝ S (mask x P) := by
      simp_rw [mul_assoc, ← Finset.mul_expect, expect_mul_eq_sum_fourierCoeff_mul,
        fourierCoeff_comp_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hy, bernoulliAverage_sum, bernoulliAverage_const_mul, hber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun J _ => by ring
  simp_rw [hinner, Finset.expect_sum_comm, ← Finset.mul_expect, Finset.expect_sum_comm,
    ← Finset.mul_expect]
  rfl

/-- **Exact Fourier formula for Håstad's 3-OR test** [O'Donnell, (7.7)][ODonnell2014]: on any
real function `g`, writing `h = oddPart g` and `δ = a / q`, the test's value is
`7/8 - (1/8) Stab_{-δ}[h] - (1/8) ∑_S ĥ(S)² ∑_{J ⊆ S} (-1)^|S| (1 - δ)^|J| δ^|S \ J| ĥ(J)`.
Because `h = oddPart g` vanishes on even-cardinality sets, on every nonzero summand both `#S` and
`#J` are odd, so `(-1)^#S = (-1)^#J = -1`, matching O'Donnell's (7.7). -/
theorem expectedSatFraction_e3SatTest {a q n : ℕ} (hq : 0 < q) (ha : a ≤ q)
    (g : (Fin n → Bool) → ℝ) :
    let h := oddPart g
    let δ : ℝ := (a : ℝ) / q
    (e3SatTest a q n).expectedSatFraction e3SatSem g =
      7 / 8 - noiseStability (-δ) h / 8 -
        (∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
          ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) *
            fourierCoeff h J) / 8 := by
  intro h δ
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  rw [e3SatTest, expectedSatFraction_map_toList _ _
    ⟨(0, 0, fun _ => ⟨0, hq⟩, false, false, false, false), mem_univ _⟩]
  simp only [Fintype.expect_prod_type]
  simp_rw [expect_e3SatCheck_fold g]
  simp only [Finset.expect_sub_distrib, ← Finset.expect_div, Finset.expect_const,
    Finset.univ_nonempty]
  have h1 : 𝔼 x : Fin n → Bool, h x = 0 := by
    have h0 := fourierCoeff_oddPart g ∅
    simp only [Finset.card_empty, Nat.not_odd_zero, ↓reduceIte, fourierCoeff_empty] at h0
    exact h0
  have hpair : 𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool, 𝔼 m : Fin n → Fin q,
      h y * h (oxrThird a x y m) = noiseStability (-δ) h := by
    have hbase := expect_oxrThird_mul_mul hq ha (fun _ => (1 : ℝ)) h h
    simp only [one_mul] at hbase
    rw [hbase, noiseStability_eq_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_eq_single ∅ (fun J _ hJ => by
        simp [fourierCoeff, expect_chi, hJ]) (by simp)]
    simp only [Finset.card_empty, pow_zero, mul_one, Finset.sdiff_empty, fourierCoeff,
      chi_empty, Finset.expect_const, Finset.univ_nonempty, ← mul_pow, neg_one_mul]
    ring
  have htriple : 𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool, 𝔼 m : Fin n → Fin q,
      h x * h y * h (oxrThird a x y m) =
        ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
          ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) *
            fourierCoeff h J := by
    simpa only [sq] using expect_oxrThird_mul_mul hq ha h h h
  change 7 / 8 - (𝔼 x, h x) / 8 -
      (𝔼 x, 𝔼 y, 𝔼 m, h y * h (oxrThird a x y m)) / 8 -
      (𝔼 x, 𝔼 y, 𝔼 m, h x * h y * h (oxrThird a x y m)) / 8 = _
  rw [h1, hpair, htriple]
  ring

private theorem oxr_inner_le_large {n t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {h : (Fin n → Bool) → ℝ} (hparseval : ∑ J : Finset (Fin n), fourierCoeff h J ^ 2 ≤ 1)
    {S : Finset (Fin n)} (hSt : t < #S) :
    ∑ J ∈ S.powerset, ((1 - δ) ^ #J * δ ^ #(S \ J)) * |fourierCoeff h J| ≤
      √(max (1 - δ) δ ^ t) := by
  let w (J : Finset (Fin n)) : ℝ := (1 - δ) ^ #J * δ ^ #(S \ J)
  have hmax0 : 0 ≤ max (1 - δ) δ := le_max_of_le_right hδ
  have hw_le : ∑ J ∈ S.powerset, w J ^ 2 ≤ max (1 - δ) δ ^ t := by
    have hw2 : ∑ J ∈ S.powerset, w J ^ 2 = ((1 - δ) ^ 2 + δ ^ 2) ^ #S := by
      rw [← Finset.prod_const, Finset.prod_add]
      exact Finset.sum_congr rfl fun J _ => by
        simp only [w, mul_pow, Finset.prod_const, ← pow_mul, mul_comm 2]
    rw [hw2]
    exact (pow_le_pow_left₀ (by positivity)
      (by nlinarith [le_max_left (1 - δ) δ, le_max_right (1 - δ) δ]) #S).trans
      (pow_le_pow_of_le_one hmax0 (max_le (by linarith) hδ1) hSt.le)
  have hf_le : ∑ J ∈ S.powerset, |fourierCoeff h J| ^ 2 ≤ 1 := by
    simpa only [sq_abs] using
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans hparseval
  exact Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq S.powerset w _).trans
    ((mul_le_mul hw_le hf_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (pow_nonneg hmax0 _)).trans_eq (mul_one _)))

private theorem oxr_inner_le_small {n t : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε < 1) {g : (Fin n → Bool) → ℝ}
    (hinf : ∀ i, stableInfluence (1 - ε) i g ≤ ε) {S : Finset (Fin n)} (hSt : #S ≤ t) :
    ∑ J ∈ S.powerset, ((1 - δ) ^ #J * δ ^ #(S \ J)) * |fourierCoeff (oddPart g) J| ≤
      √(ε / (1 - ε) ^ t) := by
  have hw_sum : ∑ J ∈ S.powerset, (1 - δ) ^ #J * δ ^ #(S \ J) = 1 := by
    simpa only [Finset.prod_const, sub_add_cancel, one_pow] using
      (Finset.prod_add (fun _ => 1 - δ) (fun _ => δ) S).symm
  have hle (J : Finset (Fin n)) (hJ : J ∈ S.powerset) :
      |fourierCoeff (oddPart g) J| ≤ √(ε / (1 - ε) ^ t) := by
    by_cases hJ0 : J = ∅
    · rw [hJ0, fourierCoeff_oddPart]
      simp [Real.sqrt_nonneg]
    · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hJ0
      have hJt : #J - 1 ≤ t := Nat.sub_le_of_le_add
        ((Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans (hSt.trans (Nat.le_succ t)))
      have hodd_le : fourierCoeff (oddPart g) J ^ 2 ≤ fourierCoeff g J ^ 2 := by
        rw [fourierCoeff_oddPart]
        split_ifs <;> simp [sq_nonneg]
      have hsi : (1 - ε) ^ t * |fourierCoeff (oddPart g) J| ^ 2 ≤ ε := by
        rw [sq_abs]
        exact (mul_le_mul (pow_le_pow_of_le_one (by linarith) (by linarith) hJt) hodd_le
          (sq_nonneg _) (pow_nonneg (by linarith) _)).trans
          ((pow_mul_fourierCoeff_sq_le_stableInfluence (by linarith) hi g).trans (hinf i))
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (pow_pos (by linarith) t)).mpr (by linarith))
  calc ∑ J ∈ S.powerset, ((1 - δ) ^ #J * δ ^ #(S \ J)) * |fourierCoeff (oddPart g) J|
      ≤ ∑ J ∈ S.powerset, ((1 - δ) ^ #J * δ ^ #(S \ J)) * √(ε / (1 - ε) ^ t) :=
        Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hle J hJ)
          (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hδ _))
    _ = √(ε / (1 - ε) ^ t) := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Quantitative soundness bound for Håstad's 3-OR test**
[O'Donnell, Exercise 7.29(c)][ODonnell2014]: for `0 < q`, `a ≤ q`, any truncation degree `t`, and
any `g : (Fin n → Bool) → [-1, 1]` whose `(1 - ε)`-stable influences are at most `ε` (`0 ≤ ε < 1`),
`e3SatTest a q n` accepts `g` with probability at most
`7/8 + (a / q) / 8 + (√(max (1 - a / q) (a / q) ^ t) + √(ε / (1 - ε) ^ t)) / 8`. -/
theorem expectedSatFraction_e3SatTest_le_of_notables {a q n t : ℕ} (hq : 0 < q) (ha : a ≤ q)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {g : (Fin n → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1)
    (hinf : ∀ i, stableInfluence (1 - ε) i g ≤ ε) :
    let δ : ℝ := (a : ℝ) / q
    (e3SatTest a q n).expectedSatFraction e3SatSem g ≤
      7 / 8 + δ / 8 + (√(max (1 - δ) δ ^ t) + √(ε / (1 - ε) ^ t)) / 8 := by
  intro δ
  have hδ : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one (Nat.cast_pos.2 hq)).mpr (Nat.cast_le.mpr ha)
  rw [expectedSatFraction_e3SatTest hq ha]
  set h := oddPart g
  have hparseval : ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 ≤ 1 :=
    sum_fourierCoeff_sq_le_one_of_abs_le_one (fun x => by
      have h1 := abs_le.1 (hg x)
      have h2 := abs_le.1 (hg fun i => !x i)
      rw [abs_le]
      simp only [h, oddPart_apply]
      constructor <;> linarith) Finset.univ
  have hstab : -noiseStability (-δ) h ≤ δ := by
    rw [noiseStability_eq_sum, ← Finset.sum_neg_distrib]
    calc ∑ S : Finset (Fin n), -((-δ) ^ #S * fourierCoeff h S ^ 2)
        ≤ ∑ S : Finset (Fin n), δ * fourierCoeff h S ^ 2 := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS : Odd #S
          · have hpos : 1 ≤ #S := Nat.one_le_iff_ne_zero.mpr (fun h0 => by simp [h0] at hS)
            rw [neg_pow, hS.neg_one_pow, neg_one_mul, neg_mul, neg_neg]
            exact mul_le_mul_of_nonneg_right
              (by simpa only [pow_one] using pow_le_pow_of_le_one hδ hδ1 hpos) (sq_nonneg _)
          · simp [show fourierCoeff h S = 0 by simp [h, fourierCoeff_oddPart, hS]]
      _ ≤ δ := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hparseval hδ).trans_eq (mul_one _)
  have hthird : -(∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
        ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) * fourierCoeff h J) ≤
      √(max (1 - δ) δ ^ t) + √(ε / (1 - ε) ^ t) :=
    calc _ ≤ |∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
            ∑ J ∈ S.powerset, (-1 : ℝ) ^ #S * (1 - δ) ^ #J * δ ^ #(S \ J) * fourierCoeff h J| :=
          neg_le_abs _
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
            ∑ J ∈ S.powerset, ((1 - δ) ^ #J * δ ^ #(S \ J)) * |fourierCoeff h J| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun J _ => by
                rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (pow_nonneg (by linarith) _),
                  abs_of_nonneg (pow_nonneg hδ _)])) (sq_nonneg _))
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff h S ^ 2 *
            (√(max (1 - δ) δ ^ t) + √(ε / (1 - ε) ^ t)) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (by
            by_cases hSt : t < #S
            · exact (oxr_inner_le_large hδ hδ1 hparseval hSt).trans
                (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            · exact (oxr_inner_le_small hδ hδ1 hε hε1 hinf (Nat.le_of_not_lt hSt)).trans
                (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (sq_nonneg _)
      _ ≤ √(max (1 - δ) δ ^ t) + √(ε / (1 - ε) ^ t) := by
          rw [← Finset.sum_mul]
          exact (mul_le_mul_of_nonneg_right hparseval (by positivity)).trans_eq (one_mul _)
  linarith

private theorem tendsto_oxrErr {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun ε : ℝ => if ε < 1 then
        ⨅ t : ℕ, (√(ρ ^ t) + √(ε / (1 - ε) ^ t)) / 8 else 1)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hpow : Tendsto (fun t : ℕ => √(ρ ^ t) / 8) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp h0).div_const 8
  obtain ⟨t, ht⟩ := (hpow.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))).exists
  have hcont : ContinuousAt (fun ε : ℝ => (√(ρ ^ t) + √(ε / (1 - ε) ^ t)) / 8) 0 := by
    have hne : ((1 : ℝ) - 0) ^ t ≠ 0 := by norm_num
    exact (((continuousAt_const.add
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_id.div ((continuousAt_const.sub continuousAt_id).pow t) hne))).div_const 8))
  have hval : (√(ρ ^ t) + √((0 : ℝ) / (1 - 0) ^ t)) / 8 < η := by
    simp only [zero_div, Real.sqrt_zero, add_zero]
    linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (√(ρ ^ t) + √(ε / (1 - ε) ^ t)) / 8 < η :=
    tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto |>.eventually (gt_mem_nhds hval)
  filter_upwards [hev, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε_lt hε01
  rw [ite_eq_left hε01.2, Real.dist_eq, sub_zero]
  have hnn : 0 ≤ ⨅ k : ℕ, (√(ρ ^ k) + √(ε / (1 - ε) ^ k)) / 8 :=
    Real.iInf_nonneg fun k => by positivity
  rw [abs_of_nonneg hnn]
  exact (ciInf_le ⟨0, fun _ ⟨k, hk⟩ => hk ▸ by positivity⟩ t).trans_lt hε_lt

/-- **Håstad's 3-OR test is a Dictator-vs.-No-Notables test** [O'Donnell, Theorem 7.41 and
Exercise 7.29][ODonnell2014]: for `0 < a < q`, `e3SatTest a q` is a
`(7/8 + (a / q) / 8, 1)`-Dictator-vs.-No-Notables test using the Max-E3-Sat 3-OR predicates. -/
theorem isDictatorVsNoNotables_e3SatTest {a q : ℕ} (ha : 0 < a) (haq : a < q) :
    IsDictatorVsNoNotables e3SatArity e3SatSem (7 / 8 + (a : ℝ) / q / 8) 1 (e3SatTest a q) := by
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hδ : 0 < (a : ℝ) / q := div_pos (Nat.cast_pos.2 ha) hqR
  have hδ1 : (a : ℝ) / q < 1 := (div_lt_one hqR).mpr (Nat.cast_lt.mpr haq)
  refine ⟨inferInstance, by linarith, by linarith, le_rfl,
    fun n _ => wellFormed_e3SatTest a q n, fun n i => (satFraction_e3SatTest_dictator a q i).ge,
    fun ε => if ε < 1 then
      ⨅ t : ℕ, (√(max (1 - (a : ℝ) / q) ((a : ℝ) / q) ^ t) + √(ε / (1 - ε) ^ t)) / 8 else 1,
    tendsto_oxrErr (le_max_of_le_right hδ.le) (max_lt (by linarith) hδ1),
    fun ε hε _ n _ g hg hinf => ?_⟩
  dsimp only
  split_ifs with hε1
  · rw [← sub_le_iff_le_add']
    refine le_ciInf fun t => ?_
    linarith [expectedSatFraction_e3SatTest_le_of_notables (t := t) hq haq.le hε.le hε1 hg hinf]
  · have h1 := (expectedSatFraction_mem_Icc e3SatSem hg (e3SatTest a q n)).2
    linarith

/-- **Theorem 7.41** [O'Donnell, Theorem 7.41, p. 192][ODonnell2014]: for every `0 < δ < 1/8`,
there exists a `(7/8 + δ, 1)`-Dictator-vs.-No-Notables test using the Max-E3-Sat predicates
(logical OR functions on 3 literals). -/
theorem exists_isDictatorVsNoNotables_e3Sat {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) :
    ∃ T : ∀ n : ℕ, CSP (Fin 3 → Bool) (Fin n → Bool),
      IsDictatorVsNoNotables e3SatArity e3SatSem (7 / 8 + δ) 1 T := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < 8 * δ)
  have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 8 * δ :=
    (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hk
  refine ⟨e3SatTest 1 (k + 2),
    (isDictatorVsNoNotables_e3SatTest (a := 1) (q := k + 2) one_pos (by omega)).of_ge ?_
      (by linarith)⟩
  cast_linarith

end Cslib.Logic.PL.CSP
