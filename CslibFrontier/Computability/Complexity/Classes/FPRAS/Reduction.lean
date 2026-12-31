/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPRAS
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Completeness
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence amplification, parsimonious reductions, and rational-output FPRAS

Shared infrastructure for building fully polynomial randomized approximation schemes
(`Cslib.Complexity.IsFPRAS`) and rational-output schemes (`Cslib.Complexity.IsRatFPRAS`):

1. **Median-of-runs confidence amplification (`medianBoost`, `IsFPRAS.of_threeQuarters`):**
   given a strict PPT estimator `A` that achieves `ApproxWithin (f x) p` with probability at least
   `3 / 4` (for `p > 0`), running `2 * (3 * t + 1)` independent trials, sorting the binary
   numerator-denominator pairs by total transitive cross-multiplication (`ratPairLe`), taking the
   middle element, and sanitizing zero denominators (`sanitizeRatPair`) yields an `IsFPRAS` with
   success probability at least `1 - (1 / 2) ^ t` ([JerrumValiantVazirani1986];
   [Chakrabarti2025], Section 2.4).
2. **Parsimonious closure (`IsFPRAS.of_parsimoniousReducible`, `FPRAS.of_parsimoniousReducible`):**
   if `f` reduces parsimoniously to `g` and `g` admits an FPRAS, then so does `f`.
3. **Rational-output FPRAS and row-denominator clearing (`ApproxWithinRat`, `IsRatFPRAS`,
   `IsRatFPRAS.of_rowScale_natFPRAS`):** extends `IsFPRAS` to rational targets `f : α → ℚ` with
   outputs in `ℚ` encoded by `encRat`, proves the real-parameter `(ε, δ)` guarantee
   (`IsRatFPRAS.approx`), lifts natural-valued `IsFPRAS` (`IsFPRAS.toIsRatFPRAS`), and lifts any
   `IsFPRAS` for `NatPermanent` (`encList (encList encNat)`) to an `IsRatFPRAS` for the permanent
   of nonnegative rational tables via polynomial-time row-denominator clearing (`scaleRatTable`).

## Main definitions

* `Cslib.Complexity.ratPairVal`, `Cslib.Complexity.ratPairLe`, `Cslib.Complexity.sanitizeRatPair`,
  `Cslib.Complexity.medianRatPair`, `Cslib.Complexity.medianBoost`: computable median helper and
  strict PPT `ProbComp` median-of-runs confidence amplification for binary `(num, den)` estimates.
* `Cslib.Complexity.ApproxWithinRat`, `Cslib.Complexity.IsRatFPRAS`: rational-output relative
  approximation and FPRAS predicate under `encRat`.
* `Cslib.Complexity.ratRowDen`, `Cslib.Complexity.ratTableDen`, `Cslib.Complexity.scaleRatRow`,
  `Cslib.Complexity.scaleRatTable`, `Cslib.Complexity.rowScaleRatFPRAS`: polynomial-time
  row-denominator clearing for nonnegative rational tables.

## Main results

* `Cslib.Complexity.IsFPRAS.of_threeQuarters`: median-of-runs amplification from `3 / 4` to
  `1 - (1 / 2) ^ t` in strict PPT.
* `Cslib.Complexity.IsFPRAS.of_parsimoniousReducible`,
  `Cslib.Complexity.FPRAS.of_parsimoniousReducible`: closure of `FPRAS` under parsimonious
  reductions.
* `Cslib.Complexity.IsRatFPRAS.approx`, `Cslib.Complexity.IsRatFPRAS.approx_of_nonneg`:
  real-parameter `(ε, δ)` guarantees for `IsRatFPRAS`.
* `Cslib.Complexity.IsFPRAS.toIsRatFPRAS`: lifting `IsFPRAS` to `IsRatFPRAS`.
* `Cslib.Complexity.permanent_tableMatrix_scaleRatTable`,
  `Cslib.Complexity.IsRatFPRAS.of_rowScale_natFPRAS`: row-denominator clearing permanent identity
  and `IsRatFPRAS` lift for nonnegative rational tables.

## References

* [M. R. Jerrum, L. G. Valiant, and V. V. Vazirani, *Random Generation of Combinatorial Structures
  from a Uniform Distribution*][JerrumValiantVazirani1986].
* [A. Chakrabarti, *Data Stream Algorithms*][Chakrabarti2025], Section 2.4.
* [M. Jerrum, A. Sinclair, and E. Vigoda, *A Polynomial-Time Approximation Algorithm for the
  Permanent of a Matrix with Nonnegative Entries*][JerrumSinclairVigoda2004], ECCC TR00-079.
* Builds directly on `CslibFrontier.Computability.Complexity.Problems.Permanent.Basic`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat`, and
  `CslibFrontier.Foundations.Data.Rat.ClearDenom` (Christian Reitwiessner),
  `PolyTime.Int.Binary` and `PolyTime.Nat.BinaryDiv` (Karn Seth), `PolyTime.List.Sort` (Sam),
  and `Probability.PMF.EventCalculus` (Renfei Zhou).
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Turing.MultiTapeTM

/-! ### Total transitive ordering and median of binary `(num, den)` pairs -/

section MedianBoost

/-- Real value `(num : ℝ) / den` of a binary numerator-denominator pair (totalized to `0` at
`den = 0`, matching Lean division). -/
noncomputable def ratPairVal (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) / (p.2 : ℝ)

/-- Unfolding of `ratPairVal` on a pair `p`. -/
theorem ratPairVal_eq (p : ℕ × ℕ) : ratPairVal p = (p.1 : ℝ) / (p.2 : ℝ) := by rfl

@[simp, scoped grind =]
theorem ratPairVal_apply (a b : ℕ) : ratPairVal (a, b) = (a : ℝ) / (b : ℝ) := by rfl

/-- Total, transitive binary cross-multiplication preorder on `ℕ × ℕ` matching `ratPairVal p ≤
ratPairVal q` everywhere, including when `p.2 = 0` or `q.2 = 0`. -/
def ratPairLe (p q : ℕ × ℕ) : Prop :=
  (if p.2 = 0 then 0 else p.1) * (if q.2 = 0 then 1 else q.2) ≤
    (if q.2 = 0 then 0 else q.1) * (if p.2 = 0 then 1 else p.2)

instance : DecidableRel ratPairLe := fun p q =>
  inferInstanceAs (Decidable
    ((if p.2 = 0 then 0 else p.1) * (if q.2 = 0 then 1 else q.2) ≤
      (if q.2 = 0 then 0 else q.1) * (if p.2 = 0 then 1 else p.2)))

/-- `ratPairLe p q` coincides with `ratPairVal p ≤ ratPairVal q` for all `p, q : ℕ × ℕ`. -/
theorem ratPairLe_iff (p q : ℕ × ℕ) : ratPairLe p q ↔ ratPairVal p ≤ ratPairVal q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  unfold ratPairLe ratPairVal
  rcases Nat.eq_zero_or_pos b with rfl | hb <;> rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · simp only [↓reduceIte, hd.ne', zero_mul, Nat.cast_zero, div_zero]
    exact iff_of_true (Nat.zero_le _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · simp only [hb.ne', ↓reduceIte, mul_one, zero_mul, Nat.le_zero, Nat.cast_zero, div_zero]
    have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
    rw [div_nonpos_iff]
    constructor
    · intro ha
      subst ha
      simp
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · linarith
      · have ha0 : (a : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg a)
        exact_mod_cast ha0
  · simp only [hb.ne', hd.ne', ↓reduceIte]
    have hb_r : (0 : ℝ) < b := by exact_mod_cast hb
    have hd_r : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_div_iff₀ hb_r hd_r]
    exact_mod_cast Iff.rfl

/-- Replace a degenerate zero denominator by `(0, 1)` without changing `ratPairVal`. -/
def sanitizeRatPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then (0, 1) else p

/-- Unfolding of `sanitizeRatPair`. -/
theorem sanitizeRatPair_eq (p : ℕ × ℕ) :
    sanitizeRatPair p = if p.2 = 0 then (0, 1) else p := by rfl

/-- `sanitizeRatPair` maps any zero-denominator pair to `(0, 1)`. -/
@[simp, scoped grind =]
theorem sanitizeRatPair_zero (a : ℕ) : sanitizeRatPair (a, 0) = (0, 1) := by rfl

/-- `sanitizeRatPair` fixes pairs with nonzero denominator. -/
@[simp, scoped grind =]
theorem sanitizeRatPair_of_ne_zero {p : ℕ × ℕ} (hp : p.2 ≠ 0) :
    sanitizeRatPair p = p := by
  simp [sanitizeRatPair_eq, hp]

/-- `sanitizeRatPair` always produces a positive denominator. -/
@[simp]
theorem sanitizeRatPair_snd_pos (p : ℕ × ℕ) : 0 < (sanitizeRatPair p).2 := by
  rw [sanitizeRatPair_eq]
  split_ifs with h
  · exact Nat.one_pos
  · exact Nat.pos_of_ne_zero h

/-- `sanitizeRatPair` preserves `ratPairVal` everywhere, including `p.2 = 0`. -/
@[simp, scoped grind =]
theorem ratPairVal_sanitizeRatPair (p : ℕ × ℕ) :
    ratPairVal (sanitizeRatPair p) = ratPairVal p := by
  rw [sanitizeRatPair_eq]
  split_ifs with h <;> simp [ratPairVal, h]

/-- Executable median of a list of binary `(num, den)` pairs: sort stably by `ratPairLe`, select
entry `xs.length / 2` (defaulting to `(0, 1)`), and sanitize zero denominators. -/
def medianRatPair (xs : List (ℕ × ℕ)) : ℕ × ℕ :=
  sanitizeRatPair (((xs.mergeSort fun p q => decide (ratPairLe p q))[xs.length / 2]?).getD (0, 1))

/-- Unfolding of `medianRatPair`. -/
theorem medianRatPair_eq (xs : List (ℕ × ℕ)) :
    medianRatPair xs =
      sanitizeRatPair
        (((xs.mergeSort fun p q => decide (ratPairLe p q))[xs.length / 2]?).getD (0, 1)) := by
  rfl

/-- `medianRatPair` always produces a positive denominator. -/
@[simp]
theorem medianRatPair_snd_pos (xs : List (ℕ × ℕ)) : 0 < (medianRatPair xs).2 :=
  sanitizeRatPair_snd_pos _

/-- If fewer than `r` entries of a length-`2 * r` list lie outside `[L, U]`, then
`ratPairVal (medianRatPair xs)` lies in `[L, U]`. -/
theorem medianRatPair_mem_Icc_of_countP_lt {xs : List (ℕ × ℕ)} {r : ℕ}
    (hlen : xs.length = 2 * r) {L U : ℝ} [DecidablePred fun q : ℕ × ℕ => ¬ (L ≤ ratPairVal q ∧
      ratPairVal q ≤ U)]
    (hbad : xs.countP (fun q => decide (¬ (L ≤ ratPairVal q ∧ ratPairVal q ≤ U))) < r) :
    L ≤ ratPairVal (medianRatPair xs) ∧ ratPairVal (medianRatPair xs) ≤ U := by
  let cmp : (ℕ × ℕ) → (ℕ × ℕ) → Bool := fun p q => decide (ratPairLe p q)
  have htr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := fun a b c hab hbc => by
    simp only [cmp, decide_eq_true_eq, ratPairLe_iff] at hab hbc ⊢
    exact hab.trans hbc
  have htot : ∀ a b, (cmp a b || cmp b a) = true := fun a b => by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq, ratPairLe_iff]
    exact le_total _ _
  set s := xs.mergeSort cmp
  have hperm : s.Perm xs := List.mergeSort_perm xs cmp
  have hslen : s.length = 2 * r := hperm.length_eq.trans hlen
  have hpw : s.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort htr htot xs
  have hmono : ∀ i j : Fin s.length, i.val ≤ j.val → ratPairVal s[i.val] ≤ ratPairVal s[j.val] := by
    intro i j hij
    rcases hij.eq_or_lt with hEq | hlt
    · have : i = j := Fin.ext hEq
      subst this
      exact le_rfl
    · have hrel := (List.pairwise_iff_getElem.mp hpw) i.val j.val i.isLt j.isLt hlt
      exact (ratPairLe_iff _ _).1 (of_decide_eq_true hrel)
  have hmid : xs.length / 2 = r := by omega
  have hrlt : r < s.length := by omega
  have hval : ratPairVal (medianRatPair xs) = ratPairVal s[r] := by
    simp only [medianRatPair_eq, ratPairVal_sanitizeRatPair, hmid]
    change ratPairVal ((s[r]?).getD (0, 1)) = _
    rw [List.getElem?_eq_getElem hrlt, Option.getD_some]
  let bad : ℕ × ℕ → Bool := fun q => decide (¬ (L ≤ ratPairVal q ∧ ratPairVal q ≤ U))
  let B : Finset (Fin s.length) := Finset.univ.filter fun i => bad s[i.val] = true
  have hBcard : B.card < r := by
    have hcount : s.countP bad = B.card := by
      conv_lhs => rw [← List.ofFn_getElem (xs := s)]
      exact List.countP_ofFn _ bad
    rw [← hcount, hperm.countP_eq]
    exact hbad
  have hex : ∀ a b : ℕ, b ≤ s.length → B.card < b - a →
      ∃ i : Fin s.length, a ≤ i.val ∧ i.val < b ∧
        (L ≤ ratPairVal s[i.val] ∧ ratPairVal s[i.val] ≤ U) := by
    intro a b hb hgap
    let f : Fin (b - a) → Fin s.length := fun j => ⟨a + j.val, by omega⟩
    have hinj : Function.Injective f := fun _ _ h => Fin.ext (by
      have := Fin.mk.inj h
      omega)
    have hcard : (Finset.univ.image f).card = b - a := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hnot : ¬ Finset.univ.image f ⊆ B := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨i, hiI, hiB⟩ := Finset.not_subset.mp hnot
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hiI
    refine ⟨f j, Nat.le_add_right a j.val, Nat.add_lt_of_lt_sub' j.isLt, ?_⟩
    simpa only [B, bad, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      not_not] using hiB
  obtain ⟨i, -, hilt, hi_good⟩ := hex 0 (r + 1) (by omega) (by omega)
  obtain ⟨j, hjge, -, hj_good⟩ := hex r (2 * r) (by omega) (by omega)
  rw [hval]
  exact ⟨hi_good.1.trans (hmono i ⟨r, hrlt⟩ (Nat.le_of_lt_succ hilt)),
    (hmono ⟨r, hrlt⟩ j hjge).trans hj_good.2⟩

/-- If fewer than `r` samples `v : Fin (2 * r) → ℕ × ℕ` fail `ApproxWithin target p`,
then `medianRatPair (List.ofFn v)` satisfies `ApproxWithin target p`. -/
theorem approxWithin_medianRatPair_of_card_lt {target p r : ℕ}
    {v : Fin (2 * r) → ℕ × ℕ} [DecidablePred fun q : ℕ × ℕ => ¬ ApproxWithin target p q.1 q.2]
    (hbad : (Finset.univ.filter fun i : Fin (2 * r) =>
      decide (¬ ApproxWithin target p (v i).1 (v i).2) = true).card < r) :
    ApproxWithin target p (medianRatPair (List.ofFn v)).1 (medianRatPair (List.ofFn v)).2 := by
  classical
  let L : ℝ := (target : ℝ) - (target : ℝ) / p
  let U : ℝ := (target : ℝ) + (target : ℝ) / p
  let bad : ℕ × ℕ → Bool := fun q => decide (¬ ApproxWithin target p q.1 q.2)
  have hle : (List.ofFn v).countP
      (fun q => decide (¬ (L ≤ ratPairVal q ∧ ratPairVal q ≤ U))) ≤ (List.ofFn v).countP bad :=
    List.countP_mono_left fun q _ hq => by
      simp only [bad, decide_eq_true_eq] at hq ⊢
      intro ⟨_, habs⟩
      rw [abs_le] at habs
      exact hq ⟨by
        dsimp [L, ratPairVal]
        linarith, by
        dsimp [U, ratPairVal]
        linarith⟩
  have hcard : (List.ofFn v).countP bad =
      (Finset.univ.filter fun i : Fin (2 * r) => bad (v i) = true).card :=
    List.countP_ofFn v bad
  have hmed := medianRatPair_mem_Icc_of_countP_lt (r := r) (L := L) (U := U)
    (List.length_ofFn) (lt_of_le_of_lt hle (hcard.symm ▸ hbad))
  refine ⟨medianRatPair_snd_pos _, abs_le.mpr ?_⟩
  change L ≤ ((medianRatPair (List.ofFn v)).1 : ℝ) / (medianRatPair (List.ofFn v)).2 ∧
    ((medianRatPair (List.ofFn v)).1 : ℝ) / (medianRatPair (List.ofFn v)).2 ≤ U at hmed
  constructor <;> dsimp only [L, U] at hmed <;> linarith

private theorem computableInPolyTime_sanitizeRatPair :
    ComputableInPolyTime sanitizeRatPair (encProd encNat encNat) (encProd encNat encNat) := by
  have hEq : sanitizeRatPair = fun p : ℕ × ℕ => if decide (p.2 ≤ 0) then (0, 1) else p := by
    funext p
    simp [sanitizeRatPair]
  rw [hEq]
  polytime

private theorem computableInPolyTime_ratPairLe :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (ratPairLe p.1 p.2))
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encBool := by
  have hEq : (fun p : (ℕ × ℕ) × (ℕ × ℕ) => decide (ratPairLe p.1 p.2)) =
      fun p => decide ((sanitizeRatPair p.1).1 * (sanitizeRatPair p.2).2 ≤
        (sanitizeRatPair p.2).1 * (sanitizeRatPair p.1).2) := by
    funext ⟨p, q⟩
    simp only [ratPairLe, sanitizeRatPair, apply_ite Prod.fst, apply_ite Prod.snd]
  rw [hEq]
  let encPair := encProd encNat encNat
  have hl := computableInPolyTime_sanitizeRatPair.comp (ComputableInPolyTime.fst encPair encPair)
  have hr := computableInPolyTime_sanitizeRatPair.comp (ComputableInPolyTime.snd encPair encPair)
  exact ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.binary_mul' hl.fst' hr.snd')
    (ComputableInPolyTime.binary_mul' hr.fst' hl.snd')

/-- Computing the median binary `(num, den)` pair of a framed list runs in polynomial time. -/
theorem computableInPolyTime_medianRatPair :
    ComputableInPolyTime medianRatPair
      (encList (encProd encNat encNat)) (encProd encNat encNat) := by
  let encPair := encProd encNat encNat
  have hsort : ComputableInPolyTime
      (fun xs : List (ℕ × ℕ) => xs.mergeSort fun p q => decide (ratPairLe p q))
      (encList encPair) (encList encPair) := by
    refine ComputableInPolyTime.mergeSortWithInput
      (r := fun (_ : List (ℕ × ℕ)) p q => ratPairLe p q)
      ComputableInPolyTime.id'
      (computableInPolyTime_ratPairLe.comp
        (g := fun q : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (q.1.2, q.2)) (by fun_prop))
      (fun _ a b c hab hbc => by
        rw [ratPairLe_iff] at hab hbc ⊢
        exact hab.trans hbc)
      (fun _ a b => by
        simp only [ratPairLe_iff]
        exact le_total _ _)
  have hidx : ComputableInPolyTime (fun xs : List (ℕ × ℕ) => xs.length / 2)
      (encList encPair) encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.length_list encPair)
  have hget : ComputableInPolyTime
      (fun xs : List (ℕ × ℕ) =>
        ((xs.mergeSort fun p q => decide (ratPairLe p q))[xs.length / 2]?).getD (0, 1))
      (encList encPair) encPair :=
    (ComputableInPolyTime.optionGetD encPair).comp
      ((ComputableInPolyTime.getElem? (encA := encPair) hsort hidx).prod
        (ComputableInPolyTime.const (0, 1)))
  exact computableInPolyTime_sanitizeRatPair.comp hget

/-- Strict PPT `ProbComp` median-of-runs confidence amplifier: run `2 * (3 * t + 1)` independent
trials of `A x p` and return their cross-multiplication median. -/
noncomputable def medianBoost {α : Type} (A : α → ℕ → ProbComp (ℕ × ℕ)) (x : α) (p t : ℕ) :
    ProbComp (ℕ × ℕ) :=
  medianRatPair <$> OracleComp.replicate (2 * (3 * t + 1)) (A x p)

/-- Unfolding of `medianBoost`. -/
theorem medianBoost_eq {α : Type} (A : α → ℕ → ProbComp (ℕ × ℕ)) (x : α) (p t : ℕ) :
    medianBoost A x p t =
      medianRatPair <$> OracleComp.replicate (2 * (3 * t + 1)) (A x p) := by rfl

/-- **Median-of-runs amplification to FPRAS** ([JerrumValiantVazirani1986];
[Chakrabarti2025], Section 2.4): any strict PPT `3 / 4`-accurate estimator `A x p` boosts via
`medianBoost A` to an `IsFPRAS` achieving accuracy `1 / p` with probability at least
`1 - (1 / 2) ^ t`. -/
theorem IsFPRAS.of_threeQuarters {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    {A : α → ℕ → ProbComp (ℕ × ℕ)}
    (hPPT : IsPPTOn (encProd enc encUnary) (encProd encNat encNat) (Function.uncurry A))
    (hacc : ∀ x p, 0 < p →
      (3 / 4 : ℝ) ≤ Pr[ProbComp.eval (A x p), {out | ApproxWithin (f x) p out.1 out.2}]) :
    IsFPRAS enc f (medianBoost A) := by
  refine ⟨?_, ?_⟩
  · have hcnt : ComputableInPolyTime (fun a : α × ℕ × ℕ => 2 * (3 * a.2.2 + 1))
        (encProd enc (encProd encUnary encUnary)) encUnary := by polytime
    exact ((hPPT.preprocess (prepare := fun a : α × ℕ × ℕ => (a.1, a.2.1))
      (by polytime)).replicate hcnt).map computableInPolyTime_medianRatPair
  · intro x p t hp
    classical
    set r := 3 * t + 1
    let good : ℕ × ℕ → Prop := fun q => ApproxWithin (f x) p q.1 q.2
    let bad : ℕ × ℕ → Bool := fun q => decide (¬ good q)
    have hfail_one : (((ProbComp.eval (A x p)).map bad) true).toReal ≤ 1 / 4 := by
      rw [PMF.map_decide_apply_true]
      have hcompl := PMF.toOuterMeasure_toReal_compl (ProbComp.eval (A x p)) {q | good q}
      have hgood : (3 / 4 : ℝ) ≤ ((ProbComp.eval (A x p)).toOuterMeasure {q | good q}).toReal :=
        hacc x p hp
      simpa only [Set.compl_ofPred] using (by linarith :
        ((ProbComp.eval (A x p)).toOuterMeasure {q | good q}ᶜ).toReal ≤ 1 / 4)
    have hsub : {v : Fin (2 * r) → ℕ × ℕ | ¬ good (medianRatPair (List.ofFn v))} ⊆
        (fun v i => bad (v i)) ⁻¹'
          {w : Fin (2 * r) → Bool | r ≤ (Finset.univ.filter fun i => w i = true).card} := by
      intro v hv
      change r ≤ (Finset.univ.filter fun i : Fin (2 * r) => bad (v i) = true).card
      by_contra! hlt
      exact hv (approxWithin_medianRatPair_of_card_lt (r := r) hlt)
    have hfail_med : ((ProbComp.eval (medianBoost A x p t)).toOuterMeasure
        {out | ¬ good out}).toReal ≤ (1 / 2 : ℝ) ^ t := by
      rw [medianBoost_eq, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      calc ((PMF.iid (ProbComp.eval (A x p)) (2 * r)).toOuterMeasure
              ((medianRatPair ∘ List.ofFn) ⁻¹' {out | ¬ good out})).toReal
          ≤ ((PMF.iid (ProbComp.eval (A x p)) (2 * r)).toOuterMeasure
              ((fun v i => bad (v i)) ⁻¹'
                {w | r ≤ (Finset.univ.filter fun i => w i = true).card})).toReal :=
            PMF.toOuterMeasure_toReal_mono _ hsub
        _ = ((PMF.iid ((ProbComp.eval (A x p)).map bad) (2 * r)).toOuterMeasure
              {w | r ≤ (Finset.univ.filter fun i => w i = true).card}).toReal := by
            rw [PMF.iid_map, PMF.toOuterMeasure_map_apply]
        _ ≤ (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) ^ r := PMF.iid_card_ge_le hfail_one (by norm_num) r
        _ = (3 / 4 : ℝ) ^ (3 * t + 1) := by
            congr 1
            norm_num
        _ ≤ (1 / 2 : ℝ) ^ t := by
            rw [pow_succ, pow_mul]
            have hcube : ((3 / 4 : ℝ) ^ 3) ^ t ≤ (1 / 2 : ℝ) ^ t :=
              pow_le_pow_left₀ (by positivity) (by norm_num) t
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ (3 / 4) ^ 3 by positivity) t]
    have hcompl := PMF.toOuterMeasure_toReal_compl (ProbComp.eval (medianBoost A x p t))
      {out | good out}
    simp only [Set.compl_ofPred] at hcompl
    change 1 - (1 / 2 : ℝ) ^ t ≤
      ((ProbComp.eval (medianBoost A x p t)).toOuterMeasure {out | good out}).toReal
    linarith

end MedianBoost

/-! ### Closure of `FPRAS` under parsimonious reductions -/

section Parsimonious

/-- Pulling back an `IsFPRAS` along a polynomial-time parsimonious reduction `r` produces an
`IsFPRAS` for `f`. -/
theorem IsFPRAS.of_parsimoniousReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ} {B : β → ℕ → ℕ → ProbComp (ℕ × ℕ)}
    {r : α → β} (hr : ComputableInPolyTime r encA encB) (heq : ∀ a, f a = g (r a))
    (hB : IsFPRAS encB g B) :
    IsFPRAS encA f (fun a p t => B (r a) p t) := by
  refine ⟨hB.1.preprocess (prepare := fun a : α × ℕ × ℕ => (r a.1, a.2)) ?_, fun a p t hp => ?_⟩
  · exact (hr.comp (ComputableInPolyTime.fst encA (encProd encUnary encUnary))).prod
      (ComputableInPolyTime.snd encA (encProd encUnary encUnary))
  · rw [heq a]
    exact hB.2 (r a) p t hp

/-- **`FPRAS` is closed under parsimonious reductions.** -/
theorem FPRAS.of_parsimoniousReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (hred : ParsimoniousReducible encA encB f g) (hg : g ∈ FPRAS encB) :
    f ∈ FPRAS encA := by
  obtain ⟨r, hr, heq⟩ := hred
  obtain ⟨B, hB⟩ := hg
  exact ⟨fun a p t => B (r a) p t, hB.of_parsimoniousReducible hr heq⟩

end Parsimonious

/-! ### Rational-output `ApproxWithinRat` / `IsRatFPRAS` and row-denominator clearing -/

section RatFPRAS

/-- A rational estimate `estimate : ℚ` is within relative error `1 / p` of `target : ℚ`:
`|(estimate : ℝ) - target| ≤ |(target : ℝ)| / p`. -/
def ApproxWithinRat (target : ℚ) (p : ℕ) (estimate : ℚ) : Prop :=
  |(estimate : ℝ) - target| ≤ |(target : ℝ)| / p

/-- Unfolding characterization of `ApproxWithinRat`. -/
theorem approxWithinRat_iff (target : ℚ) (p : ℕ) (estimate : ℚ) :
    ApproxWithinRat target p estimate ↔ |(estimate : ℝ) - target| ≤ |(target : ℝ)| / p := by rfl

/-- For nonnegative `target`, `ApproxWithinRat` simplifies `|(target : ℝ)|` to `(target : ℝ)`. -/
theorem approxWithinRat_iff_of_nonneg {target : ℚ} (ht : 0 ≤ target) (p : ℕ) (estimate : ℚ) :
    ApproxWithinRat target p estimate ↔ |(estimate : ℝ) - target| ≤ (target : ℝ) / p := by
  have htr : (0 : ℝ) ≤ (target : ℝ) := by exact_mod_cast ht
  rw [approxWithinRat_iff, abs_of_nonneg htr]

/-- A zero rational target must be approximated exactly. -/
theorem ApproxWithinRat.eq_zero {p : ℕ} {estimate : ℚ} (h : ApproxWithinRat 0 p estimate) :
    estimate = 0 := by
  rw [approxWithinRat_iff] at h
  simp only [Rat.cast_zero, sub_zero, abs_zero, zero_div, abs_nonpos_iff, Rat.cast_eq_zero] at h
  exact h

/-- A natural-pair relative approximation `ApproxWithin c p num den` yields a rational
approximation `ApproxWithinRat (c : ℚ) p (Rat.divInt num den)`. -/
theorem ApproxWithin.toApproxWithinRat {c p num den : ℕ} (h : ApproxWithin c p num den) :
    ApproxWithinRat (c : ℚ) p (Rat.divInt (num : ℤ) (den : ℤ)) := by
  rw [approxWithinRat_iff_of_nonneg (Nat.cast_nonneg c), Rat.divInt_eq_div]
  simpa using h.2

/-- **Rational-output fully polynomial randomized approximation scheme** for `f : α → ℚ` on
instances encoded by `enc`, outputting rational estimates in `encRat`. -/
def IsRatFPRAS {α : Type} (enc : α ↪ List Bool) (f : α → ℚ)
    (A : α → ℕ → ℕ → ProbComp ℚ) : Prop :=
  IsPPTOn (encProd enc (encProd encUnary encUnary)) encRat
      (Function.uncurry fun x => Function.uncurry (A x)) ∧
    ∀ x p t, 0 < p → 1 - (1 / 2 : ℝ) ^ t ≤
      Pr[ProbComp.eval (A x p t), {out | ApproxWithinRat (f x) p out}]

/-- Characterization of `IsRatFPRAS` exposing its runtime and accuracy obligations. -/
theorem isRatFPRAS_iff {α : Type} {enc : α ↪ List Bool} {f : α → ℚ}
    {A : α → ℕ → ℕ → ProbComp ℚ} :
    IsRatFPRAS enc f A ↔
      IsPPTOn (encProd enc (encProd encUnary encUnary)) encRat
        (Function.uncurry fun x => Function.uncurry (A x)) ∧
      ∀ x p t, 0 < p → 1 - (1 / 2 : ℝ) ^ t ≤
        Pr[ProbComp.eval (A x p t), {out | ApproxWithinRat (f x) p out}] := by rfl

/-- Real-parameter `(ε, δ)` guarantee for `IsRatFPRAS`. -/
theorem IsRatFPRAS.approx {α : Type} {enc : α ↪ List Bool} {f : α → ℚ}
    {A : α → ℕ → ℕ → ProbComp ℚ} (hA : IsRatFPRAS enc f A) (x : α)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ Pr[ProbComp.eval (A x ⌈ε⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊)),
      {out | |(out : ℝ) - f x| ≤ ε * |(f x : ℝ)|}] := by
  have hp : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.2 (inv_pos.2 hε)
  have hδ_le : (1 / 2 : ℝ) ^ Nat.clog 2 ⌈δ⁻¹⌉₊ ≤ δ := by
    rw [one_div_pow, one_div, inv_le_comm₀ (by positivity) hδ]
    exact (Nat.le_ceil δ⁻¹).trans (by exact_mod_cast Nat.le_pow_clog (by decide) ⌈δ⁻¹⌉₊)
  have hε_le : (1 : ℝ) / ⌈ε⁻¹⌉₊ ≤ ε := by
    rw [one_div, inv_le_comm₀ (by exact_mod_cast hp) hε]
    exact Nat.le_ceil ε⁻¹
  refine (sub_le_sub_left hδ_le 1).trans
    ((hA.2 x ⌈ε⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊) hp).trans
      (PMF.toOuterMeasure_toReal_mono _ fun out hout => ?_))
  rw [Set.mem_ofPred_eq, approxWithinRat_iff, div_eq_mul_one_div] at hout
  exact hout.trans (by nlinarith [abs_nonneg (f x : ℝ)])

/-- Real-parameter `(ε, δ)` guarantee for nonnegative rational targets. -/
theorem IsRatFPRAS.approx_of_nonneg {α : Type} {enc : α ↪ List Bool} {f : α → ℚ}
    {A : α → ℕ → ℕ → ProbComp ℚ} (hA : IsRatFPRAS enc f A) (x : α) (hx : 0 ≤ f x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    1 - δ ≤ Pr[ProbComp.eval (A x ⌈ε⁻¹⌉₊ (Nat.clog 2 ⌈δ⁻¹⌉₊)),
      {out | |(out : ℝ) - f x| ≤ ε * (f x : ℝ)}] := by
  simpa only [abs_of_nonneg (show (0 : ℝ) ≤ (f x : ℝ) by exact_mod_cast hx)] using
    hA.approx x hε hδ

/-- Any natural-counting `IsFPRAS` yields an `IsRatFPRAS` for `Nat.cast ∘ f` by converting its
binary `(num, den)` output via `Rat.divInt`. -/
theorem IsFPRAS.toIsRatFPRAS {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} (hA : IsFPRAS enc f A) :
    IsRatFPRAS enc (fun x => (f x : ℚ))
      (fun x p t => (fun out => Rat.divInt (out.1 : ℤ) (out.2 : ℤ)) <$> A x p t) := by
  refine ⟨?_, fun x p t hp => ?_⟩
  · have hconv : ComputableInPolyTime (fun out : ℕ × ℕ => Rat.divInt (out.1 : ℤ) (out.2 : ℤ))
        (encProd encNat encNat) encRat :=
      ComputableInPolyTime.rat_divInt'
        (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.fst encNat encNat))
        (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd encNat encNat))
    exact hA.1.map hconv
  · rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    refine (hA.2 x p t hp).trans (PMF.toOuterMeasure_toReal_mono _ fun out hout => ?_)
    exact hout.toApproxWithinRat

/-! ### Row-denominator clearing for nonnegative rational matrix permanents -/

/-- Product of all denominators in a rational row. -/
def ratRowDen (row : List ℚ) : ℕ :=
  (row.map Rat.den).prod

/-- Product of `ratRowDen` across all rows of a rational table. -/
def ratTableDen (A : List (List ℚ)) : ℕ :=
  (A.map ratRowDen).prod

/-- Scale a nonnegative rational row by `ratRowDen row` into a row of natural numbers. -/
def scaleRatRow (row : List ℚ) : List ℕ :=
  row.map fun q => q.num.toNat * (ratRowDen row / q.den)

/-- Scale every row of a nonnegative rational table by its row-denominator product into a natural
table. -/
def scaleRatTable (A : List (List ℚ)) : List (List ℕ) :=
  A.map scaleRatRow

/-- Unfolding of `ratRowDen` as the product of entry denominators. -/
theorem ratRowDen_eq (row : List ℚ) : ratRowDen row = (row.map Rat.den).prod := by rfl

/-- The empty rational row has denominator product `1`. -/
@[simp, scoped grind =]
theorem ratRowDen_nil : ratRowDen [] = 1 := by rfl

/-- Cons recurrence for `ratRowDen`. -/
@[simp, scoped grind =]
theorem ratRowDen_cons (q : ℚ) (row : List ℚ) :
    ratRowDen (q :: row) = q.den * ratRowDen row := by rfl

/-- Unfolding of `ratTableDen` as the product of `ratRowDen` across all rows. -/
theorem ratTableDen_eq (A : List (List ℚ)) : ratTableDen A = (A.map ratRowDen).prod := by rfl

/-- The empty rational table has total denominator product `1`. -/
@[simp, scoped grind =]
theorem ratTableDen_nil : ratTableDen [] = 1 := by rfl

/-- Cons recurrence for `ratTableDen`. -/
@[simp, scoped grind =]
theorem ratTableDen_cons (row : List ℚ) (A : List (List ℚ)) :
    ratTableDen (row :: A) = ratRowDen row * ratTableDen A := by rfl

/-- Unfolding of `scaleRatRow` as entrywise scaling by `ratRowDen row`. -/
theorem scaleRatRow_eq (row : List ℚ) :
    scaleRatRow row = row.map fun q => q.num.toNat * (ratRowDen row / q.den) := by rfl

/-- Scaling the empty rational row yields the empty natural row. -/
@[simp, scoped grind =]
theorem scaleRatRow_nil : scaleRatRow [] = [] := by rfl

/-- Scaling preserves row length. -/
@[simp, scoped grind =]
theorem length_scaleRatRow (row : List ℚ) : (scaleRatRow row).length = row.length :=
  List.length_map _

/-- Unfolding of `scaleRatTable` as mapping `scaleRatRow` over all rows. -/
theorem scaleRatTable_eq (A : List (List ℚ)) : scaleRatTable A = A.map scaleRatRow := by rfl

/-- Scaling the empty rational table yields the empty natural table. -/
@[simp, scoped grind =]
theorem scaleRatTable_nil : scaleRatTable [] = [] := by rfl

/-- Cons recurrence for `scaleRatTable`. -/
@[simp, scoped grind =]
theorem scaleRatTable_cons (row : List ℚ) (A : List (List ℚ)) :
    scaleRatTable (row :: A) = scaleRatRow row :: scaleRatTable A := by rfl

/-- Scaling preserves the number of rows. -/
@[simp, scoped grind =]
theorem length_scaleRatTable (A : List (List ℚ)) : (scaleRatTable A).length = A.length :=
  List.length_map _

/-- Every rational row has a strictly positive denominator product. -/
theorem ratRowDen_pos (row : List ℚ) : 0 < ratRowDen row := by
  induction row with
  | nil => simp
  | cons q rest ih =>
    rw [ratRowDen_cons]
    exact Nat.mul_pos q.den_pos ih

/-- Every rational table has a strictly positive total row-denominator product. -/
theorem ratTableDen_pos (A : List (List ℚ)) : 0 < ratTableDen A := by
  induction A with
  | nil => simp
  | cons row rest ih =>
    rw [ratTableDen_cons]
    exact Nat.mul_pos (ratRowDen_pos row) ih

/-- **Row-denominator clearing permanent identity**: for any nonnegative rational table `A`,
the permanent of `scaleRatTable A` equals `ratTableDen A * (tableMatrix A).permanent`. -/
theorem permanent_tableMatrix_scaleRatTable {A : List (List ℚ)}
    (hnonneg : ∀ row ∈ A, ∀ q ∈ row, 0 ≤ q) :
    (((tableMatrix (scaleRatTable A)).permanent : ℕ) : ℚ) =
      (ratTableDen A : ℚ) * (tableMatrix A).permanent := by
  have hrow_entry (i : Fin A.length) (j : Fin A.length) :
      ((tableMatrix (scaleRatTable A)
        (finCongr (length_scaleRatTable A).symm i)
        (finCongr (length_scaleRatTable A).symm j) : ℕ) : ℚ) =
      (ratRowDen A[i] : ℚ) * tableMatrix A i j := by
    rw [tableMatrix_apply, tableMatrix_apply, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    have hrow : (scaleRatTable A)[finCongr (length_scaleRatTable A).symm i] =
        scaleRatRow A[i] := by
      change (A.map scaleRatRow)[((finCongr (length_scaleRatTable A).symm i) : ℕ)] =
        scaleRatRow A[i.val]
      simp [List.getElem_map]
    rw [hrow]
    simp only [finCongr_apply, Fin.val_cast, scaleRatRow, List.getElem?_map]
    cases hq : A[i][j.val]? with
    | none => simp
    | some q =>
      have hq_mem : q ∈ A[i] := List.mem_of_getElem? hq
      have hq_nn : 0 ≤ q := hnonneg A[i] (List.getElem_mem _) q hq_mem
      have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        have h0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nn
        exact_mod_cast Int.toNat_of_nonneg h0
      have hdvd : q.den ∣ ratRowDen A[i] := List.dvd_prod (List.mem_map_of_mem hq_mem)
      simp only [Option.map_some, Option.getD_some, Nat.cast_mul, hnum]
      simpa only [Int.cast_mul, Int.cast_natCast] using (Rat.clearDenom_entry hdvd).symm
  have hprod_den : (∏ i : Fin A.length, (ratRowDen A[i] : ℚ)) = (ratTableDen A : ℚ) := by
    have h1 : (∏ i : Fin A.length, ratRowDen A[i]) = ratTableDen A := by
      rw [ratTableDen, ← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun k hk _ => by simp
    exact_mod_cast h1
  let e : Fin (scaleRatTable A).length ≃ Fin A.length := finCongr (length_scaleRatTable A)
  rw [Matrix.permanent, Matrix.permanent, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.permCongr e) (by simp) fun σ _ => ?_
  rw [Nat.cast_prod, ← hprod_den,
    ← Equiv.prod_comp (Equiv.permCongr e σ) (fun k => (ratRowDen A[k] : ℚ)),
    ← Finset.prod_mul_distrib]
  refine Fintype.prod_equiv e _ _ fun i => ?_
  have h1 : finCongr (length_scaleRatTable A).symm (Equiv.permCongr e σ (e i)) = σ i := by
    simp [Equiv.permCongr_apply, e]
  have h2 : finCongr (length_scaleRatTable A).symm (e i) = i := by simp [e]
  simpa only [h1, h2] using hrow_entry (Equiv.permCongr e σ (e i)) (e i)

private theorem computableInPolyTime_ratRowDen :
    ComputableInPolyTime ratRowDen (encList encRat) encNat := by
  unfold ratRowDen
  fun_prop

private theorem computableInPolyTime_ratTableDen :
    ComputableInPolyTime ratTableDen encRatMatrixRows encNat := by
  unfold ratTableDen
  exact ComputableInPolyTime.binary_prod.comp
    (ComputableInPolyTime.map computableInPolyTime_ratRowDen)

private theorem computableInPolyTime_scaleRatRow :
    ComputableInPolyTime scaleRatRow (encList encRat) (encList encNat) := by
  unfold scaleRatRow
  refine ComputableInPolyTime.mapWithInput ComputableInPolyTime.id' ?_
  have hden := computableInPolyTime_ratRowDen.comp
    (ComputableInPolyTime.fst (encList encRat) encRat)
  have hq := ComputableInPolyTime.snd (encList encRat) encRat
  have hnum : ComputableInPolyTime (fun p : List ℚ × ℚ => p.2.num.toNat)
      (encProd (encList encRat) encRat) encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_num.comp hq)
  have hqden : ComputableInPolyTime (fun p : List ℚ × ℚ => p.2.den)
      (encProd (encList encRat) encRat) encNat :=
    ComputableInPolyTime.rat_den.comp hq
  exact ComputableInPolyTime.binary_mul' hnum (ComputableInPolyTime.binary_div' hden hqden)

private theorem computableInPolyTime_scaleRatTable :
    ComputableInPolyTime scaleRatTable encRatMatrixRows (encList (encList encNat)) :=
  ComputableInPolyTime.map computableInPolyTime_scaleRatRow

/-- Lift a natural-table permanent FPRAS `B` to nonnegative rational tables by clearing each
row's denominators with `scaleRatTable` and dividing the estimate by `ratTableDen A`. -/
noncomputable def rowScaleRatFPRAS (B : List (List ℕ) → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (A : List (List ℚ)) (p t : ℕ) : ProbComp ℚ :=
  (fun out => Rat.divInt (out.1 : ℤ) ((out.2 * ratTableDen A : ℕ) : ℤ)) <$>
    B (scaleRatTable A) p t

/-- Unfolding of `rowScaleRatFPRAS`. -/
theorem rowScaleRatFPRAS_eq (B : List (List ℕ) → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (A : List (List ℚ)) (p t : ℕ) :
    rowScaleRatFPRAS B A p t =
      (fun out => Rat.divInt (out.1 : ℤ) ((out.2 * ratTableDen A : ℕ) : ℤ)) <$>
        B (scaleRatTable A) p t := by rfl

/-- **Row-denominator clearing lift (`NatPermanent` to nonnegative rational permanent)**: any
`IsFPRAS` for `(tableMatrix ·).permanent` on `encList (encList encNat)` (definitionally
`IsFPRAS encNatTable NatPermanent`) lifts via `rowScaleRatFPRAS` to an `IsRatFPRAS` on any
polynomial-time domain of nonnegative rational tables. -/
theorem IsRatFPRAS.of_rowScale_natFPRAS {α : Type} {enc : α ↪ List Bool}
    {toTable : α → List (List ℚ)}
    (htoTable : ComputableInPolyTime toTable enc encRatMatrixRows)
    (hnonneg : ∀ x, ∀ row ∈ toTable x, ∀ q ∈ row, 0 ≤ q)
    {B : List (List ℕ) → ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hB : IsFPRAS (encList (encList encNat)) (fun A => (tableMatrix A).permanent) B) :
    IsRatFPRAS enc (fun x => (tableMatrix (toTable x)).permanent)
      (fun x p t => rowScaleRatFPRAS B (toTable x) p t) := by
  refine ⟨?_, ?_⟩
  · let encIn := encProd enc (encProd encUnary encUnary)
    let encPair := encProd encNat encNat
    have hrun : IsPPTOn encIn encPair
        (fun a : α × ℕ × ℕ => B (scaleRatTable (toTable a.1)) a.2.1 a.2.2) :=
      hB.1.preprocess
        (((computableInPolyTime_scaleRatTable.comp htoTable).comp
          (ComputableInPolyTime.fst enc (encProd encUnary encUnary))).prod
          (ComputableInPolyTime.snd enc (encProd encUnary encUnary)))
    have hD : ComputableInPolyTime (fun q : (α × ℕ × ℕ) × (ℕ × ℕ) => ratTableDen (toTable q.1.1))
        (encProd encIn encPair) encNat :=
      (computableInPolyTime_ratTableDen.comp htoTable).comp
        ((ComputableInPolyTime.fst encIn encPair).fst')
    have hnum : ComputableInPolyTime (fun q : (α × ℕ × ℕ) × (ℕ × ℕ) => (q.2.1 : ℤ))
        (encProd encIn encPair) encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp ((ComputableInPolyTime.snd encIn encPair).fst')
    have hden : ComputableInPolyTime
        (fun q : (α × ℕ × ℕ) × (ℕ × ℕ) => ((q.2.2 * ratTableDen (toTable q.1.1) : ℕ) : ℤ))
        (encProd encIn encPair) encIntBin :=
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_mul' ((ComputableInPolyTime.snd encIn encPair).snd') hD)
    exact hrun.map_with (ComputableInPolyTime.rat_divInt' hnum hden)
  · intro x p t hp
    have hDpos : (0 : ℝ) < (ratTableDen (toTable x) : ℝ) := by
      exact_mod_cast ratTableDen_pos (toTable x)
    have hperm_q := permanent_tableMatrix_scaleRatTable (hnonneg x)
    have hperm_r : ((tableMatrix (scaleRatTable (toTable x))).permanent : ℝ) =
        (ratTableDen (toTable x) : ℝ) * ((tableMatrix (toTable x)).permanent : ℝ) := by
      exact_mod_cast hperm_q
    have hnn_perm : 0 ≤ (tableMatrix (toTable x)).permanent := by
      have hcast : (0 : ℚ) ≤ (ratTableDen (toTable x) : ℚ) * (tableMatrix (toTable x)).permanent :=
        hperm_q ▸ Nat.cast_nonneg _
      have hDq : (0 : ℚ) < (ratTableDen (toTable x) : ℚ) := by
        exact_mod_cast ratTableDen_pos (toTable x)
      exact nonneg_of_mul_nonneg_right hcast hDq
    simp only [rowScaleRatFPRAS_eq, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
    refine (hB.2 (scaleRatTable (toTable x)) p t hp).trans
      (PMF.toOuterMeasure_toReal_mono _ fun out hout => ?_)
    obtain ⟨_, hle⟩ := hout
    rw [Set.mem_preimage, Set.mem_ofPred_eq, approxWithinRat_iff_of_nonneg hnn_perm,
      Rat.divInt_eq_div]
    push_cast
    have hsub : (out.1 : ℝ) / ((out.2 : ℝ) * (ratTableDen (toTable x) : ℝ)) -
        ((tableMatrix (toTable x)).permanent : ℝ) =
        ((out.1 : ℝ) / (out.2 : ℝ) -
          (ratTableDen (toTable x) : ℝ) * ((tableMatrix (toTable x)).permanent : ℝ)) /
          (ratTableDen (toTable x) : ℝ) := by
      field_simp [hDpos.ne']
    rw [hsub, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    rw [hperm_r] at hle
    calc |(out.1 : ℝ) / (out.2 : ℝ) -
            (ratTableDen (toTable x) : ℝ) * ((tableMatrix (toTable x)).permanent : ℝ)|
        ≤ (ratTableDen (toTable x) : ℝ) * ((tableMatrix (toTable x)).permanent : ℝ) / p := hle
      _ = ((tableMatrix (toTable x)).permanent : ℝ) / p * (ratTableDen (toTable x) : ℝ) := by ring

end RatFPRAS

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness: `ratPairLe` and `sanitizeRatPair` handle zero denominators without breaking
transitivity or denominator positivity. -/
private example :
    ratPairLe (5, 0) (0, 1) ∧ ratPairLe (0, 1) (1, 2) ∧ ratPairLe (5, 0) (1, 2) ∧
    sanitizeRatPair (5, 0) = (0, 1) ∧ sanitizeRatPair (1, 2) = (1, 2) ∧
    0 < (sanitizeRatPair (5, 0)).2 := by
  refine ⟨?_, ?_, ?_, sanitizeRatPair_zero 5, sanitizeRatPair_of_ne_zero (by omega),
    sanitizeRatPair_snd_pos (5, 0)⟩ <;>
    norm_num [ratPairLe_iff]

/-- Boundary witness: `ApproxWithinRat` holds on a valid non-degenerate estimate, fails on an
inaccurate estimate, and forces exact zero on a zero target. -/
private example :
    ApproxWithinRat (1 / 2) 4 (5 / 8) ∧
    ¬ ApproxWithinRat (1 / 2) 4 1 ∧
    ∀ q : ℚ, ApproxWithinRat 0 2 q → q = 0 := by
  refine ⟨?_, ?_, fun q hq => hq.eq_zero⟩
  · rw [approxWithinRat_iff]
    norm_num
  · rw [approxWithinRat_iff]
    norm_num

/-- Non-vacuity witness for row-denominator clearing on a `2 × 2` nonnegative rational matrix. -/
private example :
    let A : List (List ℚ) := [[1 / 2, 1 / 3], [0, 3 / 4]]
    ratTableDen A = 24 ∧
    (((tableMatrix (scaleRatTable A)).permanent : ℕ) : ℚ) =
      (ratTableDen A : ℚ) * (tableMatrix A).permanent := by
  intro A
  refine ⟨by norm_num [A, ratTableDen_cons, ratTableDen_nil, ratRowDen_cons, ratRowDen_nil],
    permanent_tableMatrix_scaleRatTable ?_⟩
  intro row hrow q hq
  simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl <;> norm_num

end Cslib.Complexity
