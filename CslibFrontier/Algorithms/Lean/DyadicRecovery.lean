/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Foundations.Data.Rat.Reconstruction
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Rat.Floor
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Continued-fraction recovery from dyadic prefixes

[Arora and Barak][AroraBarak07], web draft 2007-01-08, Chapter 20, Exercise §11
(printed p. 432, PDF p. 448), asks for polynomial-time recovery of the unknown coprime pair
`j, r ≤ N` from the first `2 log N` bits of `j/r`. The draft leaves rounding implicit.
For positive `N`, `Nat.clog 2 (N ^ 2)` gives the ceiling of twice the base-two logarithm:
it is the least fractional bit count with dyadic cell width at most `1 / N ^ 2`.
We use half-open cells (terminating-zero expansions), with the integer part included in
the cell index for numbers at least one. The result encodes the reduced numerator and
denominator, available as `Rat.num` and `Rat.den`; the numerator may exceed `N`.
The original decoder uses `2 * Nat.clog 2 N` fractional bits.

The decoder tests the included left endpoint
directly. Every interior point with denominator at most `N` satisfies Legendre's strict bound
at the midpoint, even when the bound at the left endpoint fails.

At scale `M`, write `t = (2 * k + 1).size + (2 * M).size + 1` for the Euclidean step
budget. The search tests at most `t + 2` candidates. At scale `2 ^ bits` this is at most
`k.size + bits + 6`. Each convergent at index `i` takes `i + 1` quotients and `i` rational updates.
The machine evaluates the recurrence from the innermost quotient outwards. It recomputes
the Euclidean pair from the midpoint for each quotient, keeping a unary index and one
reduced rational in the outer loop. Each intermediate reduced numerator and denominator
has at most `(i + 1) * ((max (2 * k + 1) (2 * M)).size + 3)` bits. The certificate
also charges construction of the candidate list and the denominator and endpoint comparisons.

## Main definitions

* `Cslib.ForMathlib.Rat.recoverDyadicLogSq`: recovery using the ceiling of twice the base-two
  logarithm.
* `Cslib.ForMathlib.Rat.recoverDyadic`: recovery using twice the ceiling of the base-two logarithm.

## Main results

* `Cslib.ForMathlib.Rat.recoverDyadic_mem_cell`: every returned rational satisfies the cell and
  denominator tests.
* `Cslib.ForMathlib.Rat.recoverDyadic_eq_some`: recovery of any promised rational in the cell.
* `Rat.recoverDyadicLogSq_eq_some` and `Cslib.ForMathlib.Rat.recoverDyadicLogSq_mem_cell`:
  correctness for `recoverDyadicLogSq`.
* `Cslib.ForMathlib.Rat.recoverDyadic_polyTime` and `Rat.recoverDyadicLogSq_polyTime`: native
  polynomial-time certificates on binary inputs.
-/

public section

namespace Cslib.ForMathlib.Rat

open _root_.Rat Turing.MultiTapeTM.BinaryGcd

private def euclidConvergent : ℕ → ℕ × ℕ → ℚ
  | 0, p => (p.1 / p.2 : ℕ)
  | i + 1, p => (p.1 / p.2 : ℕ) + (euclidConvergent i (gcdStep p))⁻¹

private theorem euclidConvergent_zero_den (i a : ℕ) : euclidConvergent i (a, 0) = 0 := by
  induction i with
  | zero => simp [euclidConvergent]
  | succ i ih => simp [euclidConvergent, gcdStep, ih]

private theorem floor_nat_div_nat (a b : ℕ) : ⌊(a : ℝ) / b⌋ = (a / b : ℕ) := by
  rw [← Rat.cast_natCast (α := ℝ) a, ← Rat.cast_natCast (α := ℝ) b, ← Rat.cast_div,
    Rat.floor_cast, Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat]

private theorem euclidConvergent_eq (i a b : ℕ) :
    euclidConvergent i (a, b) = Real.convergent ((a : ℝ) / b) i := by
  induction i generalizing a b with
  | zero =>
    simp only [euclidConvergent, Real.convergent_zero, floor_nat_div_nat, Int.cast_natCast]
  | succ i ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · simp [euclidConvergent_zero_den]
    have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hfract : Int.fract ((a : ℝ) / b) = (a % b : ℕ) / (b : ℝ) := by
      rw [Int.fract, floor_nat_div_nat, Int.cast_natCast, eq_div_iff hb', sub_mul,
        div_mul_cancel₀ _ hb']
      linarith [show ((a % b : ℕ) : ℝ) + b * ((a / b : ℕ) : ℝ) = a by
        exact_mod_cast Nat.mod_add_div a b]
    simp only [euclidConvergent, gcdStep, hb, ite_false, Real.convergent_succ, floor_nat_div_nat,
      Int.cast_natCast, hfract, inv_div, ih]

private theorem euclidConvergent_stable (i extra : ℕ) (p : ℕ × ℕ)
    (h : (gcdStep^[i] p).2 = 0) : euclidConvergent (i + extra) p = euclidConvergent i p := by
  induction i generalizing p with
  | zero =>
    rcases p with ⟨a, b⟩
    obtain rfl : b = 0 := h
    simp [euclidConvergent_zero_den]
  | succ i ih =>
    rw [Function.iterate_succ_apply] at h
    rw [show i + 1 + extra = i + extra + 1 by omega, euclidConvergent, euclidConvergent, ih _ h]

private def cellCandidates (M k : ℕ) : List ℚ :=
  let midpoint := (2 * k + 1, 2 * M)
  (k : ℚ) / M :: (List.range (gcdCount midpoint + 1)).map
    (fun i => euclidConvergent i midpoint)

private theorem quotient_height_size (p : ℕ × ℕ) :
    ((p.1 / p.2 : ℕ) : ℚ).height.size ≤ (max p.1 p.2).size + 1 := by
  simp only [height_def, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  rcases le_or_gt 1 (p.1 / p.2) with h | h
  · rw [max_eq_left h]
    exact (Nat.size_le_size ((Nat.div_le_self _ _).trans (le_max_left _ _))).trans
      (Nat.le_add_right _ _)
  · rw [max_eq_right h.le, Nat.size_one]
    omega

private theorem euclidConvergent_height_size (i : ℕ) (p : ℕ × ℕ) :
    (euclidConvergent i p).height.size ≤ (i + 1) * ((max p.1 p.2).size + 3) := by
  induction i generalizing p with
  | zero =>
    simp only [euclidConvergent, Nat.zero_add, one_mul]
    have := quotient_height_size p
    omega
  | succ i ih =>
    have hquot := quotient_height_size p
    let q := euclidConvergent i (gcdStep p)
    have hinv : (q⁻¹).height = q.height := by by_cases hq : q = 0 <;> simp [hq, height_inv]
    have hq : q.height.size ≤ (i + 1) * ((max p.1 p.2).size + 3) :=
      (ih (gcdStep p)).trans
        (Nat.mul_le_mul_left (i + 1) (Nat.add_le_add_right
          (Nat.size_le_size (max_gcdStep_le p)) 3))
    change (((p.1 / p.2 : ℕ) : ℚ) + q⁻¹).height.size ≤ _
    have hadd : (((p.1 / p.2 : ℕ) : ℚ) + q⁻¹).height.size ≤
        2 + ((p.1 / p.2 : ℕ) : ℚ).height.size + q.height.size := by
      have := height_add_le ((p.1 / p.2 : ℕ) : ℚ) q⁻¹
      rw [hinv] at this
      nat_log
    rw [Nat.add_mul, one_mul]
    omega

private def inCell (N M k : ℕ) (q : ℚ) : Bool :=
  decide (q.den ≤ N ∧ (k : ℚ) / M ≤ q ∧ q < (k + 1 : ℚ) / M)

private def recoverInCell (N M k : ℕ) : Option ℚ :=
  (cellCandidates M k).find? (inCell N M k)

/-- Iterative Euclidean continued-fraction state `(a, b)` with convergent matrix
`[[pCurr, pPrev], [qCurr, qPrev]]` and step parity `even`. -/
private structure CFState where
  a : ℕ
  b : ℕ
  pPrev : ℕ
  qPrev : ℕ
  pCurr : ℕ
  qCurr : ℕ
  even : Bool

@[inline]
private def cfStep (st : CFState) : CFState :=
  let q := st.a / st.b
  ⟨st.b, st.a % st.b, st.pCurr, st.qCurr,
    q * st.pCurr + st.pPrev, q * st.qCurr + st.qPrev, !st.even⟩

private structure CFInv (M k : ℕ) (st : CFState) : Prop where
  q_pos : 0 < st.qCurr ∨ (st.qCurr = 0 ∧ st.qPrev = 1)
  ordered : 0 < st.qCurr → st.b ≤ st.a
  det : ((st.pCurr : ℤ) * st.qPrev - (st.pPrev : ℤ) * st.qCurr).natAbs = 1
  bezPrev : 2 * ((k : ℤ) * st.qPrev - (M : ℤ) * st.pPrev) + st.qPrev =
    (if st.even then 1 else -1) * st.a
  bezCurr : 2 * ((k : ℤ) * st.qCurr - (M : ℤ) * st.pCurr) + st.qCurr =
    -(if st.even then 1 else -1) * st.b

private def evalCF (st : CFState) (x : ℚ) : ℚ :=
  ((st.pCurr : ℚ) * x + st.pPrev) / ((st.qCurr : ℚ) * x + st.qPrev)

private theorem cfInv_coprime {M k : ℕ} {st : CFState} (hinv : CFInv M k st) :
    Nat.Coprime st.pCurr st.qCurr :=
  Nat.dvd_one.mp <| hinv.det ▸ Int.natCast_dvd.mp <|
    dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left ..)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)) _)

private theorem cfStep_inv {M k : ℕ} {st : CFState} (hinv : CFInv M k st) (hb : st.b ≠ 0) :
    CFInv M k (cfStep st) ∧ 0 < (cfStep st).qCurr ∧ st.qCurr ≤ (cfStep st).qCurr := by
  have hq : 0 < (cfStep st).qCurr ∧ st.qCurr ≤ (cfStep st).qCurr := by
    simp only [cfStep]
    rcases hinv.q_pos with hpos | ⟨hq0, hqp⟩
    · have := (Nat.one_le_div_iff (Nat.pos_of_ne_zero hb)).mpr (hinv.ordered hpos)
      exact ⟨by nlinarith, by nlinarith⟩
    · simp [hq0, hqp]
  refine ⟨⟨Or.inl hq.1, fun _ => (Nat.mod_lt st.a (Nat.pos_of_ne_zero hb)).le, ?_, ?_, ?_⟩,
    hq.1, hq.2⟩
  · refine hinv.det ▸ (Int.natAbs_neg _).symm ▸ congrArg Int.natAbs ?_
    push_cast [cfStep]
    ring
  · cases he : st.even <;> simpa [cfStep, he] using hinv.bezCurr
  · trans ((st.a / st.b : ℕ) : ℤ) * (-(if st.even then (1 : ℤ) else -1) * st.b) +
        (if st.even then (1 : ℤ) else -1) * ((st.a % st.b + st.b * (st.a / st.b) : ℕ) : ℤ)
    · rw [Nat.mod_add_div, ← hinv.bezCurr, ← hinv.bezPrev]
      push_cast [cfStep]
      ring
    · rcases Bool.eq_false_or_eq_true st.even with he | he <;>
        simp only [cfStep, he, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
        push_cast <;> ring

private def cfLoop (N : ℕ) {M k : ℕ} (st : CFState) (hinv : CFInv M k st)
    (hb : st.b ≠ 0) : Option ℚ :=
  let st' := cfStep st
  if st'.qCurr ≤ N then
    if hm : (if st.even then st'.b ≤ st'.qCurr else st'.b < st'.qCurr) then
      have hstep := cfStep_inv hinv hb
      some ⟨(st'.pCurr : ℤ), st'.qCurr, hstep.2.1.ne',
        (Int.natAbs_natCast st'.pCurr).symm ▸ cfInv_coprime hstep.1⟩
    else
      have hstep := cfStep_inv hinv hb
      have hr : st'.b ≠ 0 := fun h0 => by
        have hpos : 0 < st'.qCurr := hstep.2.1
        cases he : st.even <;> simp only [he, h0, Bool.false_eq_true, ↓reduceIte] at hm <;> omega
      cfLoop N st' hstep.1 hr
  else
    none
termination_by st.b
decreasing_by
  exact Nat.mod_lt st.a (Nat.pos_of_ne_zero hb)

private def recoverInCellImpl (N M k : ℕ) : Option ℚ :=
  if hM : M = 0 then
    none
  else
    let g := Nat.gcd k M
    let q0 := M / g
    if q0 ≤ N then
      have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      have hg : 0 < Nat.gcd k M := Nat.gcd_pos_of_pos_right k hMpos
      have hq0 : 0 < q0 := Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right k M)) hg
      some ⟨((k / g : ℕ) : ℤ), q0, hq0.ne',
        (Int.natAbs_natCast (k / g)).symm ▸ Nat.coprime_div_gcd_div_gcd hg⟩
    else
      cfLoop N (M := M) (k := k) ⟨2 * k + 1, 2 * M, 0, 1, 1, 0, true⟩
        ⟨Or.inr ⟨rfl, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0), rfl,
          by simp [Nat.cast_add, Nat.cast_mul], by simp [Nat.cast_mul]⟩
        (Nat.mul_ne_zero (by decide) hM)

private theorem ratMk_eq_div {p q : ℕ} (hq : q ≠ 0) (hcop : Nat.Coprime p q) :
    (⟨(p : ℤ), q, hq, (Int.natAbs_natCast p).symm ▸ hcop⟩ : ℚ) = (p : ℚ) / q := by
  simpa only [Int.cast_natCast] using (Rat.num_div_den ⟨p, q, hq, _⟩).symm

private theorem euclidConvergent_nonneg : ∀ (i : ℕ) (p : ℕ × ℕ), 0 ≤ euclidConvergent i p
  | 0, _ => Nat.cast_nonneg _
  | i + 1, _ => add_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (euclidConvergent_nonneg i _))

private theorem evalCF_zero (st : CFState) :
    evalCF st (euclidConvergent 0 (st.a, st.b)) = ((cfStep st).pCurr : ℚ) / (cfStep st).qCurr := by
  simp [evalCF, cfStep, euclidConvergent, mul_comm]

private theorem evalCF_euclidConvergent_succ {st : CFState} (hb : st.b ≠ 0) (i : ℕ) :
    evalCF st (euclidConvergent (i + 1) (st.a, st.b)) =
      if (cfStep st).b = 0 then evalCF st (euclidConvergent 0 (st.a, st.b))
      else evalCF (cfStep st) (euclidConvergent i ((cfStep st).a, (cfStep st).b)) := by
  simp only [euclidConvergent, gcdStep, hb, ↓reduceIte]
  split_ifs with hr
  · simp [show st.a % st.b = 0 from hr, euclidConvergent_zero_den]
  · have hdiv : (0 : ℚ) < (st.b / (st.a % st.b) : ℕ) := Nat.cast_pos.mpr <|
      Nat.div_pos (Nat.mod_lt st.a (Nat.pos_of_ne_zero hb)).le (Nat.pos_of_ne_zero hr)
    have hy : euclidConvergent i (st.b, st.a % st.b) ≠ 0 := ne_of_gt <| i.casesOn hdiv fun j =>
      add_pos_of_pos_of_nonneg hdiv (inv_nonneg.mpr (euclidConvergent_nonneg j _))
    push_cast [evalCF, cfStep]
    field

private theorem cf_den_ge {M k : ℕ} (j : ℕ) {st : CFState} (hinv : CFInv M k st)
    (hb : st.b ≠ 0) : st.qCurr ≤ (evalCF st (euclidConvergent j (st.a, st.b))).den := by
  obtain ⟨hinv', hqpos, hle⟩ := cfStep_inv hinv hb
  cases j with
  | zero => simpa only [evalCF_zero, ← ratMk_eq_div hqpos.ne' (cfInv_coprime hinv')] using hle
  | succ j =>
    rw [evalCF_euclidConvergent_succ hb]
    split_ifs with hr
    · simpa only [evalCF_zero, ← ratMk_eq_div hqpos.ne' (cfInv_coprime hinv')] using hle
    · exact hle.trans (cf_den_ge j hinv' hr)

private theorem inCell_cfStep {N M k : ℕ} (hM : 0 < M) {st : CFState}
    (hinv : CFInv M k st) (hb : st.b ≠ 0) :
    inCell N M k (evalCF st (euclidConvergent 0 (st.a, st.b))) =
      decide ((cfStep st).qCurr ≤ N ∧
        if st.even then (cfStep st).b ≤ (cfStep st).qCurr
        else (cfStep st).b < (cfStep st).qCurr) := by
  obtain ⟨hinv', hqpos, -⟩ := cfStep_inv hinv hb
  have hbez := congrArg (Int.cast (R := ℚ)) hinv'.bezCurr
  have hq0 : (0 : ℚ) < (cfStep st).qCurr := Nat.cast_pos.mpr hqpos
  have hb0 : (0 : ℚ) ≤ (cfStep st).b := Nat.cast_nonneg _
  rw [inCell, evalCF_zero, (congrArg Rat.den (ratMk_eq_div hqpos.ne' (cfInv_coprime hinv'))).symm,
    decide_eq_decide, div_le_div_iff₀ (Nat.cast_pos.mpr hM) hq0,
    div_lt_div_iff₀ hq0 (Nat.cast_pos.mpr hM)]
  cases he : st.even <;> simp only [show (cfStep st).even = !st.even from rfl, he, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_comm (M : ℤ), ← Nat.cast_le (α := ℚ),
    ← Nat.cast_lt (α := ℚ)] at hbez ⊢ <;> push_cast at hbez <;>
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => ⟨by linarith, by linarith⟩⟩

private theorem cfLoop_eq_find? {N M k n : ℕ} (hM : 0 < M) {st : CFState}
    (hinv : CFInv M k st) (hb : st.b ≠ 0) (hstop : (gcdStep^[n] (st.a, st.b)).2 = 0) :
    cfLoop N st hinv hb =
      ((List.range (n + 1)).map (fun i => evalCF st (euclidConvergent i (st.a, st.b)))).find?
        (inCell N M k) := by
  induction n generalizing st with
  | zero => exact absurd hstop hb
  | succ m ih =>
    simp only [Function.iterate_succ_apply, gcdStep, hb, ↓reduceIte] at hstop
    obtain ⟨hinv', hqpos, -⟩ := cfStep_inv hinv hb
    rw [List.range_succ_eq_map, List.map_cons, List.find?_cons, inCell_cfStep hM hinv hb, cfLoop]
    by_cases hle : (cfStep st).qCurr ≤ N
    · by_cases hm : if st.even then (cfStep st).b ≤ (cfStep st).qCurr
          else (cfStep st).b < (cfStep st).qCurr
      · simpa only [hle, hm, ↓reduceIte, ↓reduceDIte, and_self, decide_true, Option.some.injEq,
          evalCF_zero] using ratMk_eq_div hqpos.ne' (cfInv_coprime hinv')
      · have hr : (cfStep st).b ≠ 0 := fun h0 => by
          cases he : st.even <;> simp only [he, h0, Bool.false_eq_true, ↓reduceIte] at hm <;> omega
        simp only [hle, hm, ↓reduceIte, ↓reduceDIte, and_false, decide_false, List.map_map]
        exact (ih hinv' hr hstop).trans <| congrArg (List.find? _) <|
          (List.map_congr_left fun j _ => by
            simp only [Function.comp_apply, evalCF_euclidConvergent_succ hb, hr, ↓reduceIte]).symm
    · simp only [hle, ↓reduceIte, false_and, decide_false, List.map_map]
      refine (List.find?_eq_none.mpr fun x hx => ?_).symm
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      simp only [Function.comp_apply, evalCF_euclidConvergent_succ hb]
      split_ifs with hr
      · simp [inCell_cfStep hM hinv hb, hle]
      · exact fun h => hle ((cf_den_ge j hinv' hr).trans (of_decide_eq_true h).1)

@[local csimp]
private theorem recoverInCell_eq_recoverInCellImpl : @recoverInCell = @recoverInCellImpl := by
  funext N M k
  unfold recoverInCell recoverInCellImpl cellCandidates
  rcases eq_or_ne M 0 with rfl | hM
  · simpa only [↓reduceDIte] using List.find?_eq_none.mpr fun q _ => by simp [inCell]
  · have hMpos := Nat.pos_of_ne_zero hM
    have hg := Nat.gcd_pos_of_pos_right k hMpos
    have hq0 := Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right k M)) hg
    have hrat : (⟨((k / Nat.gcd k M : ℕ) : ℤ), M / Nat.gcd k M, hq0.ne',
        (Int.natAbs_natCast _).symm ▸ Nat.coprime_div_gcd_div_gcd hg⟩ : ℚ) = (k : ℚ) / M := by
      rw [ratMk_eq_div hq0.ne' (Nat.coprime_div_gcd_div_gcd hg),
        ← mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg.ne'), ← Nat.cast_mul, ← Nat.cast_mul,
        Nat.div_mul_cancel (Nat.gcd_dvd_left ..), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
    simp only [hM, ↓reduceDIte, List.find?_cons, inCell, (congrArg Rat.den hrat).symm, le_rfl,
      div_lt_div_of_pos_right (lt_add_one (k : ℚ)) (Nat.cast_pos.mpr hMpos), and_self, and_true]
    split_ifs with hle
    · simp only [hle, decide_true, hrat]
    · simpa only [hle, decide_false, evalCF, Nat.cast_one, one_mul, Nat.cast_zero, add_zero,
        zero_mul, zero_add, div_one] using (cfLoop_eq_find? (N := N) hMpos
        (st := ⟨2 * k + 1, 2 * M, 0, 1, 1, 0, true⟩) _ (Nat.mul_ne_zero (by decide) hM)
        (snd_iterate_gcdStep_gcdCount (2 * k + 1, 2 * M))).symm

/-- Recover a fraction of denominator at most `N` from the dyadic cell indexed by `k`.
For a number in `[0, 1)`, `k` is the natural represented by the first
`2 * Nat.clog 2 N` fractional bits, with leading zeros allowed. At a dyadic boundary, use the
expansion ending in zeros. More generally, add the integer part times the cell scale to `k`.
Return `none` when no fraction of denominator at most `N` lies in the cell. -/
def recoverDyadic (N k : ℕ) : Option ℚ :=
  recoverInCell N (2 ^ (2 * Nat.clog 2 N)) k

/-- Recover a reduced rational of denominator at most `N` using `Nat.clog 2 (N ^ 2)`
fractional bits. The index `k` uses the terminating-zero and integer-part conventions
of `recoverDyadic`. Return `none` if the cell contains no such rational. -/
def recoverDyadicLogSq (N k : ℕ) : Option ℚ :=
  recoverInCell N (2 ^ Nat.clog 2 (N ^ 2)) k

private theorem mem_cellCandidates {N M k : ℕ} {q : ℚ}
    (hM : 0 < M) (hscale : N ^ 2 ≤ M) (hq : q.den ≤ N)
    (hlo : (k : ℚ) / M ≤ q) (hhi : q < (k + 1 : ℚ) / M) :
    q ∈ cellCandidates M k := by
  rcases eq_or_lt_of_le hlo with heq | hlo
  · simp [cellCandidates, heq]
  let a := 2 * k + 1
  let b := 2 * M
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlor : (k : ℝ) / M < q := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).2 hlo
  have hhir : (q : ℝ) < (k + 1 : ℝ) / M := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).2 hhi
  have hsq : (q.den : ℝ) ^ 2 ≤ M := mod_cast (Nat.pow_le_pow_left hq 2).trans hscale
  have hmid : (a : ℝ) / b = (k : ℝ) / M + 1 / (2 * M) := by
    push_cast [a, b]
    field_simp
  have hhu : (k + 1 : ℝ) / M = (k : ℝ) / M + 2 * (1 / (2 * (M : ℝ))) := by field_simp
  have hclose : |(a : ℝ) / b - q| < 1 / (2 * (q.den : ℝ) ^ 2) :=
    (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq zero_le_two))
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hclose
  let p : ℕ × ℕ := (a, b)
  have hei : euclidConvergent i p = q := (euclidConvergent_eq i a b).trans hi.symm
  refine List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨min i (gcdCount p), List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right ..)), ?_⟩)
  rcases le_or_gt i (gcdCount p) with h | h
  · simpa only [min_eq_left h] using hei
  · rw [min_eq_right h.le, ← euclidConvergent_stable (gcdCount p) (i - gcdCount p) p
      (snd_iterate_gcdStep_gcdCount p), Nat.add_sub_of_le h.le]
    exact hei

private theorem eq_of_mem_cell {N M k : ℕ} {q r : ℚ} (hscale : N ^ 2 ≤ M)
    (hq : inCell N M k q = true) (hr : inCell N M k r = true) : q = r := by
  obtain ⟨hqd, hql, hqu⟩ := of_decide_eq_true hq
  obtain ⟨hrd, hrl, hru⟩ := of_decide_eq_true hr
  by_contra hne
  have hwidthRat : |q - r| < 1 / (M : ℚ) := by
    rw [add_div] at hqu hru
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hwidth : |(q : ℝ) - r| < 1 / (M : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_lt (K := ℝ)).2 hwidthRat
  exact (hwidth.trans_le (one_div_le_one_div_of_le
    (pow_pos (Nat.cast_pos.2 (q.den_pos.trans_le hqd)) _) (by exact_mod_cast hscale))).not_ge
    (one_div_sq_le_abs_sub_of_den_le hqd hrd hne)

private theorem recoverInCell_mem_cell {N M k : ℕ} {q : ℚ}
    (h : recoverInCell N M k = some q) :
    q.den ≤ N ∧ (k : ℚ) / M ≤ q ∧ q < (k + 1 : ℚ) / M := by
  rw [recoverInCell] at h
  simpa [inCell] using List.find?_some h

private theorem recoverInCell_eq_some {N M k : ℕ} {q : ℚ}
    (hM : 0 < M) (hscale : N ^ 2 ≤ M) (hq : q.den ≤ N)
    (hlo : (k : ℚ) / M ≤ q) (hhi : q < (k + 1 : ℚ) / M) :
    recoverInCell N M k = some q := by
  have hm := mem_cellCandidates hM hscale hq hlo hhi
  have hp : inCell N M k q = true := decide_eq_true ⟨hq, hlo, hhi⟩
  change (cellCandidates M k).find? (inCell N M k) = some q
  rcases he : (cellCandidates M k).find? (inCell N M k) with _ | r
  · exact (List.find?_eq_none.mp he q hm hp).elim
  · exact congrArg some (eq_of_mem_cell hscale (List.find?_some he) hp)

/-- A returned rational passes the denominator bound and both endpoint tests. -/
theorem recoverDyadic_mem_cell {N k : ℕ} {q : ℚ} (h : recoverDyadic N k = some q) :
    q.den ≤ N ∧ (k : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 N) ≤ q ∧
      q < (k + 1 : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 N) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    recoverInCell_mem_cell (M := 2 ^ (2 * Nat.clog 2 N)) h

/-- The decoder recovers any reduced rational of denominator at most `N` in the half-open
cell specified by the prefix. `Rat.num` and `Rat.den` give its reduced numerator and denominator. -/
theorem recoverDyadic_eq_some {N k : ℕ} {q : ℚ} (hq : q.den ≤ N)
    (hlo : (k : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 N) ≤ q)
    (hhi : q < (k + 1 : ℚ) / (2 : ℚ) ^ (2 * Nat.clog 2 N)) :
    recoverDyadic N k = some q := by
  have hscale : N ^ 2 ≤ 2 ^ (2 * Nat.clog 2 N) := by nat_log
  apply recoverInCell_eq_some (by positivity) hscale hq
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlo
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hhi

/-- A returned rational passes the denominator bound and both endpoint tests. -/
theorem recoverDyadicLogSq_mem_cell {N k : ℕ} {q : ℚ} (h : recoverDyadicLogSq N k = some q) :
    q.den ≤ N ∧ (k : ℚ) / (2 : ℚ) ^ Nat.clog 2 (N ^ 2) ≤ q ∧
      q < (k + 1 : ℚ) / (2 : ℚ) ^ Nat.clog 2 (N ^ 2) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    recoverInCell_mem_cell (M := 2 ^ Nat.clog 2 (N ^ 2)) h

/-- The decoder recovers any reduced rational of denominator at most `N` in the half-open
cell specified by the prefix. `Rat.num` and `Rat.den` give its reduced numerator and denominator. -/
theorem _root_.Rat.recoverDyadicLogSq_eq_some {N k : ℕ} {q : ℚ} (hq : q.den ≤ N)
    (hlo : (k : ℚ) / (2 : ℚ) ^ Nat.clog 2 (N ^ 2) ≤ q)
    (hhi : q < (k + 1 : ℚ) / (2 : ℚ) ^ Nat.clog 2 (N ^ 2)) :
    recoverDyadicLogSq N k = some q := by
  have hscale : N ^ 2 ≤ 2 ^ Nat.clog 2 (N ^ 2) := Nat.le_pow_clog (by decide) _
  apply recoverInCell_eq_some (by positivity) hscale hq
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlo
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hhi

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

section

attribute [local irreducible] encRat encNat encUnary

private abbrev encEuclidPair := encProd encNat encNat

private def convergentStep (p : ℕ × ℕ) (state : ℕ × ℚ) : ℕ × ℚ :=
  let j := state.1 - 1
  let r := gcdStep^[j] p
  (j, (r.1 / r.2 : ℕ) + state.2⁻¹)

private theorem convergentStep_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × (ℕ × ℚ) => convergentStep x.1 x.2)
      (encProd encEuclidPair (encProd encUnary encRat)) (encProd encUnary encRat) := by
  have := binary_gcdIterate
  have hr : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × ℚ) => gcdStep^[x.2.1 - 1] x.1)
      (encProd encEuclidPair (encProd encUnary encRat)) (encProd encNat encNat) := by
    polytime [encEuclidPair]
  polytime [convergentStep, encEuclidPair]

private theorem convergentStep_iterate (p : ℕ × ℕ) (i j : ℕ) (hj : j ≤ i) :
    (convergentStep p)^[j] (i, euclidConvergent 0 (gcdStep^[i] p)) =
      (i - j, euclidConvergent j (gcdStep^[i - j] p)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hsub : i - j = (i - (j + 1)).succ := by omega
    simp only [convergentStep, Nat.sub_sub, euclidConvergent]
    rw [← Function.iterate_succ_apply' gcdStep, ← hsub]

private theorem euclidConvergent_polyTime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => euclidConvergent x.2 x.1)
      (encProd encEuclidPair encUnary) encRat := by
  let input := encProd encEuclidPair encUnary
  let init (x : (ℕ × ℕ) × ℕ) := (x.2, euclidConvergent 0 (gcdStep^[x.2] x.1))
  have hinit : ComputableInPolyTime init input (encProd encUnary encRat) := by
    have := binary_gcdIterate
    polytime [init, input, encEuclidPair, euclidConvergent]
  have hbound : PolyBounded (fun x => (input x).length)
      (fun x => 2 * (input x).length +
        3 * ((input x).length + 1) * ((input x).length + 3) + 4) := by growth_poly
  have hloop := iterateWith (fst encEuclidPair encUnary) (snd _ _) hinit
    convergentStep_polyTime hbound (fun x j hj => by
      dsimp only [init]
      rw [convergentStep_iterate _ _ _ hj]
      let n := (input x).length
      have hi : x.2 ≤ n := by
        simpa only [encUnary_apply, List.length_replicate] using
          length_le_encProd_right encEuclidPair encUnary x
      have hp : (max x.1.1 x.1.2).size ≤ n := by
        have h : (encEuclidPair x.1).length ≤ n :=
          length_le_encProd_left encEuclidPair encUnary x
        simp only [encEuclidPair, length_encProd, encNat_apply, Nat.size_eq_bits_len] at h
        rcases max_choice x.1.1 x.1.2 with hmax | hmax <;> rw [hmax] <;> omega
      let q := euclidConvergent j (gcdStep^[x.2 - j] x.1)
      have hq : q.height.size ≤ (n + 1) * (n + 3) :=
        (euclidConvergent_height_size j _).trans (Nat.mul_le_mul
          (by omega) (Nat.add_le_add_right
            ((Nat.size_le_size (max_iterate_gcdStep_le x.1 _)).trans hp) 3))
      have hword : (encRat q).length ≤ 2 * q.height.size + q.height.size + 3 :=
        length_encRat_le q (le_max_left _ _) (le_max_right _ _)
      change (encProd encUnary encRat (x.2 - j, q)).length ≤
        2 * n + 3 * (n + 1) * (n + 3) + 4
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h3q : 3 * q.height.size ≤ 3 * (n + 1) * (n + 3) :=
        Nat.mul_assoc 3 _ _ ▸ Nat.mul_le_mul_left 3 hq
      omega)
  exact hloop.snd'.of_enc_eq fun x => by
    simp only [init, convergentStep_iterate _ _ _ le_rfl, Nat.sub_self, Function.iterate_zero, id]

private theorem midpointConvergents_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range (gcdCount p + 1)).map (fun i => euclidConvergent i p))
      encEuclidPair (encList encRat) := by
  have := euclidConvergent_polyTime
  polytime [gcdCount, encEuclidPair]

private theorem cellCandidates_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => cellCandidates p.1 p.2)
      encEuclidPair (encList encRat) := by
  have := midpointConvergents_polyTime
  polytime [cellCandidates, encEuclidPair]

private theorem recoverInCell_polyTime {scale : ℕ → ℕ}
    (hscale : ComputableInPolyTime scale encNat encNat) :
    ComputableInPolyTime (fun p : ℕ × ℕ => recoverInCell p.1 (scale p.1) p.2)
      encEuclidPair (encSilentOption encRat) := by
  have := cellCandidates_polyTime
  polytime [recoverInCell, inCell, encEuclidPair]

/-- Recover a reduced rational in polynomial time from the binary denominator bound and cell
index. The machine tests the included endpoint and the same midpoint convergents as
`recoverDyadic`, returning an optional signed binary numerator and binary denominator. -/
@[fun_prop]
theorem recoverDyadic_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => recoverDyadic p.1 p.2)
      (encProd encNat encNat) (encSilentOption encRat) :=
  recoverInCell_polyTime (scale := fun N => 2 ^ (2 * Nat.clog 2 N)) (by fun_prop)

/-- Polynomial-time recovery at the precision rounded after doubling, from the binary bound
and cell index to an optional reduced rational encoded as in `recoverDyadic_polyTime`. -/
@[fun_prop]
theorem _root_.Rat.recoverDyadicLogSq_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => recoverDyadicLogSq p.1 p.2)
      (encProd encNat encNat) (encSilentOption encRat) :=
  recoverInCell_polyTime (scale := fun N => 2 ^ Nat.clog 2 (N ^ 2)) (by fun_prop)

end

end Cslib.ForMathlib.Rat
