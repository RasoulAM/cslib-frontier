/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.ModLowDegree
import CslibFrontier.Probability.Fooling.ModCompositePolyPRG.FourierGrowth.DerivativeStep
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modulus reduction, domain reduction, and modular Fourier growth bounds

Combines the algebraic derivative decomposition (`ModLowDegree`) and the one-step derivative-graded
Fourier bound (`DerivativeStep`) to establish the exponential-in-`k` level-`k` Fourier `L₁` growth
bounds for low-degree modular polynomials from Lee, Lovett, Nareddy, and Viola
[LeeLovettNareddyViola2026] (ECCC TR26-251, Section 1 Theorem 1.2 pp. 2-3 & Section 3
Lemmas 3.2-3.4 pp. 10-12):

1. **Modulus reduction (`levelOneNorm_modulus_reduction`):** inductively applies
   `levelOneNorm_step_le` `d` times to peel off `d` directional derivatives and invoke
   `iterDeriv_eq_const_add_mul_modLowDegree`, passing from modulus `m = p * m'` (`p = m.minFac`)
   to modulus `m'` with base `2 ^ d * B₀ + (2 ^ d - 1) * (p - 1)` (sharpening Lemma 3.3's
   `(p / (p - 1)) * p ^ d * B₀` for all `2 ≤ p`, `d : ℕ`, and `1 ≤ B₀`).
2. **Two-point domain reduction (`twoPointMap`, `levelOneNorm_twoPointMap_le`,
   `levelOneNorm_domain_reduction`):** lifts any `H : (ι → ZMod r) → ℂ` to `ι → ZMod p` (`2 ≤ p`)
   via the randomized two-point coordinate map `twoPointMap a b z = if z = 0 then a else b`
   (Lemma 3.4, pp. 11-12), proving
   `L_{1,k}(H) ≤ (p * (r - 1) / (p - 1)) ^ k * 𝔼_{u, v}[L_{1,k}(H ∘ Φ_{u, v})]` for arbitrary
   `r ≥ 1` (covering all `2 ≤ r ≤ m`). Composing with short-interval interpolation
   (`comp_coordwise_mem_modLowDegree`) for `2 ≤ p ≤ m.minFac` yields Lemma 3.2 (p. 10).
3. **Strong induction and Boolean specialization (`levelOneNorm_modLowDegree_le`,
   `levelOneNorm_bool_lowDegree_le`):** proves Theorem 1.2 (p. 3, pp. 10-11),
   `L_{1,k}(Poly(r, m, d)) ≤ (((r - 1) / m) * 2 ^ (m ^ 2 * d)) ^ k`, for all `m ≥ 1` and `r ≥ 1`
   (in particular all `2 ≤ r ≤ m`, prime or composite) by strong induction on `m`, then specializes
   to `r = 2` on the Boolean cube via `zmodChi_two_eq_chi`.

## Implementation notes

* The truncated coordinate embedding `truncMod` and its character sum `sum_stdAddChar_truncMod`
  are retained here for the PRG noise construction in `ModCompositePolyPRG.Generator`.
* The multi-coordinate averaging identity for `twoPointMap` (`zmodFourierCoeff_twoPointMap_avg`)
  uses a coordinatewise involution on `(ι → ZMod r) × (ι → ZMod r)` and `zmodPiChar_piecewise`,
  avoiding Fourier inversion and yielding `levelOneNorm_twoPointMap_le` directly.

## Main definitions

* `Cslib.Probability.ModCompositePolyPRG.truncMod`: truncated coordinate embedding
  `ZMod p → ZMod r`.
* `Cslib.Probability.ModCompositePolyPRG.twoPointMap`: two-point coordinate map
  `ZMod p → ZMod r` sending `0` to `a` and nonzero inputs to `b`.

## Main results

* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modulus_reduction`: Fourier modulus reduction
  from `m = p * m'` to `m'`, sharpening Lemma 3.3.
* `Cslib.Probability.ModCompositePolyPRG.sum_stdAddChar_truncMod`: character sum of `truncMod`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_twoPointMap_le`: two-point domain reduction
  for arbitrary complex-valued functions (Lemma 3.4).
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_domain_reduction`: Fourier domain reduction
  from arbitrary alphabet `r` to `p ≤ m.minFac` (Lemma 3.2).
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_modLowDegree_le`: general `L_{1,k}` Fourier
  growth bound `(((r - 1) / m) * 2 ^ (m ^ 2 * d)) ^ k` (Theorem 1.2).
* `Cslib.Probability.ModCompositePolyPRG.zmodChi_two_eq_chi`: agreement between `zmodPiChar` on
  `ZMod 2` and `Cslib.BitString.chi`.
* `Cslib.Probability.ModCompositePolyPRG.levelOneNorm_bool_lowDegree_le`: Boolean-cube Fourier
  growth bound `(2 ^ (m ^ 2 * d) / m) ^ k` for `lowDegree (ZMod m) ι d`.

## References

* [C. H. Lee, S. Lovett, T. Nareddy, E. Viola, *Pseudorandom Bits for Low-Degree Modular
  Polynomials*][LeeLovettNareddyViola2026], ECCC TR26-251 (2026).
-/

public section

namespace Cslib.Probability.ModCompositePolyPRG

open Finset Cslib.Fourier
open Cslib.BitString hiding fourierCoeff
open scoped BigOperators ComplexConjugate

/-! ### 1. Coordinate relabelling, nested splicing, and Fourier modulus reduction -/

private theorem sum_stdAddChar_mul (r : ℕ) [NeZero r] (a : ZMod r) :
    ∑ x : ZMod r, ZMod.stdAddChar (a * x) = if a = 0 then (r : ℂ) else 0 := by
  simpa only [mul_comm a, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar r)

private theorem iterAddDeriv_cast {G A : Type*} [AddCommMonoid G] [AddCommGroup A] {k₁ k₂ : ℕ}
    (h : k₁ = k₂) (y : Fin k₁ → G) (f : G → A) (x : G) :
    iterAddDeriv (y ∘ finCongr h.symm) f x = iterAddDeriv y f x := by
  subst h
  rfl

section NestedSplice

variable {ι : Type*} [DecidableEq ι]

/-- Relabelling coordinates by an equivalence preserves `levelL1`. -/
private theorem levelOneNorm_comp_equiv [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : ℕ) [NeZero r] (e : ι ≃ κ) (F : (κ → ZMod r) → ℂ) (k : ℕ) :
    levelL1 (fun x : ι → ZMod r => F (x ∘ e.symm)) k = levelL1 F k := by
  let ef : (ι → ZMod r) ≃+ (κ → ZMod r) :=
    { toFun x := x ∘ e.symm
      invFun y := y ∘ e
      left_inv x := funext fun i => by simp
      right_inv y := funext fun j => by simp
      map_add' _ _ := rfl }
  have hcoeff (α : ι → ZMod r) :
      fourierCoeff (fun x => F (x ∘ e.symm)) (zmodPiChar α) =
        fourierCoeff F (zmodPiChar (ef α)) := by
    refine (fourierCoeff_comp_addEquiv ef F (zmodPiChar α)).trans
      (congrArg _ <| DFunLike.ext _ _ fun y => ?_)
    simp only [AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom, zmodPiChar_apply]
    congr 1
    exact Fintype.sum_equiv e _ _ fun i => by
      change α i * y (e i) = α (e.symm (e i)) * y (e i)
      rw [e.symm_apply_apply]
  have hsupp (α : ι → ZMod r) : #(freqSupp (ef α)) = #(freqSupp α) := by
    refine Finset.card_bij (fun j _ => e.symm j) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro j hj
      have h : ef α j ≠ 0 := mem_freqSupp.1 hj
      exact mem_freqSupp.2 h
    · intro i hi
      refine ⟨e i, mem_freqSupp.2 ?_, e.symm_apply_apply i⟩
      change α (e.symm (e i)) ≠ 0
      simpa using mem_freqSupp.1 hi
  simp only [levelL1_eq_sum, Finset.sum_filter]
  exact Fintype.sum_equiv ef.toEquiv
    (fun α => if #(freqSupp α) = k then
      ‖fourierCoeff (fun x => F (x ∘ e.symm)) (zmodPiChar α)‖ else 0)
    (fun β => if #(freqSupp β) = k then ‖fourierCoeff F (zmodPiChar β)‖ else 0)
    fun α => by
      change _ = if #(freqSupp (ef α)) = k then ‖fourierCoeff F (zmodPiChar (ef α))‖ else 0
      rw [hcoeff α, hsupp α]

/-- Union of a restricted coordinate set `I` with a further subset `J` of its complement. -/
private def nestedSpliceFinset (I : Finset ι) (J : Finset {i // i ∉ I}) : Finset ι :=
  I ∪ J.map (Function.Embedding.subtype _)

private theorem mem_nestedSpliceFinset_of_notMem (I : Finset ι) (J : Finset {i // i ∉ I})
    {i : ι} (hI : i ∉ I) :
    i ∈ nestedSpliceFinset I J ↔ (⟨i, hI⟩ : {i // i ∉ I}) ∈ J := by
  simp [nestedSpliceFinset, hI]

/-- Equivalence identifying the complement of `J` inside `{i // i ∉ I}` with the complement of
`nestedSpliceFinset I J` inside `ι`. -/
private def nestedSpliceEquiv (I : Finset ι) (J : Finset {i // i ∉ I}) :
    {j : {i // i ∉ I} // j ∉ J} ≃ {i : ι // i ∉ nestedSpliceFinset I J} where
  toFun a :=
    ⟨a.val.val, fun h => a.property ((mem_nestedSpliceFinset_of_notMem I J a.val.property).1 h)⟩
  invFun b := ⟨⟨b.val, fun hI => b.property (mem_union_left _ hI)⟩,
    fun hJ => b.property ((mem_nestedSpliceFinset_of_notMem I J _).2 hJ)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end NestedSplice

private theorem levelOneNorm_stdAddChar_const_le {r m : ℕ} [NeZero r] [NeZero m]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    {c : ZMod m} (hP : ∀ x, P x = c) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ B ^ k := by
  have hconst : (fun x : ι → ZMod r => (ZMod.stdAddChar (P x) : ℂ)) = fun _ => ZMod.stdAddChar c :=
    funext fun x => by rw [hP x]
  rw [hconst, levelL1_const, AddChar.norm_apply]
  split_ifs with hk
  · simp [hk]
  · exact pow_nonneg hB k

/-- **Modulus reduction for Fourier growth** (sharpening Lemma 3.3 of
[LeeLovettNareddyViola2026], ECCC TR26-251, Section 3, p. 11):
for `m = p * m'` (`p = m.minFac`), if every `R ∈ modLowDegree p m' κ (d * (p - 1))`
(over any finite coordinate type `κ`) satisfies
`levelL1 (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k`, then every
`P ∈ modLowDegree p m ι d` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (2 ^ d * B₀ + (2 ^ d - 1) * (p - 1)) ^ k`.
For `2 ≤ p` and `1 ≤ B₀`, this base is at most `(p / (p - 1)) * p ^ d * B₀` as well as
`2 ^ d * p * B₀`. -/
theorem levelOneNorm_modulus_reduction.{u} {m p m' : ℕ} [NeZero m] [NeZero p] [NeZero m']
    (hp : p = m.minFac) (hmp : m = p * m') {d : ℕ} {B₀ : ℝ}
    (hbase : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (R : (κ → ZMod p) → ZMod m'),
      R ∈ modLowDegree p m' κ (d * (p - 1)) → ∀ k,
        levelL1 (fun x => ZMod.stdAddChar (R x)) k ≤ B₀ ^ k)
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod p) → ZMod m}
    (hP : P ∈ modLowDegree p m ι d) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
      (2 ^ d * B₀ + (2 ^ d - 1) * ((p : ℝ) - 1)) ^ k := by
  have hB₀ : 0 ≤ B₀ := (levelL1_nonneg (fun _ : PEmpty.{u + 1} → ZMod p => (1 : ℂ)) 1).trans
    (by simpa using hbase PEmpty.{u + 1} 0 (const_mem_modLowDegree _ _ _ _ 0) 1)
  let C (t : ℕ) : ℝ := 2 ^ t * B₀ + (2 ^ t - 1) * ((p : ℝ) - 1)
  have hC_nn (t : ℕ) : 0 ≤ C t :=
    add_nonneg (mul_nonneg (by positivity) hB₀)
      (mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by norm_num)))
        (sub_nonneg.2 (by exact_mod_cast NeZero.one_le (n := p))))
  by_cases hm : 2 ≤ m
  · have hind (t : ℕ) : t ≤ d → ∀ (I : Finset ι) (y : Fin (d - t) → ι → ZMod p) (z : ι → ZMod p)
        (w : I → ZMod p) (k : ℕ), levelL1 (fun x' : {i // i ∉ I} → ZMod p =>
          ZMod.stdAddChar (iterAddDeriv y P (spliceFinset I w x' + z))) k ≤ (C t) ^ k := by
      induction t with
      | zero =>
        intro _ I y z w k
        obtain ⟨c, R, hR, hReq⟩ := iterDeriv_eq_const_add_mul_modLowDegree hm hp hmp hP y z
        refine (congrArg (fun f => levelL1 f k) (funext fun x' => by
          rw [hReq, AddChar.map_add_eq_mul, stdAddChar_mul_liftMod hmp])).trans_le ?_
        rw [show C 0 = B₀ by simp [C], levelL1_const_mul, AddChar.norm_apply, one_mul]
        exact hbase {i // i ∉ I} _ (spliceFinset_mem_modLowDegree I w hR) k
      | succ t ih =>
        intro ht I y z w k
        rw [show C (t + 1) = ((p : ℝ) - 1) + 2 * C t by
          simp only [C, pow_succ']
          ring]
        refine levelOneNorm_step_le p _ (hC_nn t) (fun J u₁ u₂ δ s => ?_) k
        let I' := nestedSpliceFinset I J
        let eC := nestedSpliceEquiv I J
        let w' : I' → ZMod p := fun i => if hI : i.val ∈ I then w ⟨i.val, hI⟩
          else u₂ ⟨⟨i.val, hI⟩, (mem_nestedSpliceFinset_of_notMem I J hI).1 i.property⟩
        let Δy : ι → ZMod p := fun i => if hI : i ∈ I then 0
          else if hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J then u₁ ⟨⟨i, hI⟩, hJ⟩ - u₂ ⟨⟨i, hI⟩, hJ⟩
          else δ ⟨⟨i, hI⟩, hJ⟩
        let s' (x'' : {j : {i // i ∉ I} // j ∉ J} → ZMod p) := spliceFinset I' w' (x'' ∘ eC.symm)
        have hsp (x'') (i : ι) : spliceFinset I w (spliceFinset J u₂ x'') i = s' x'' i ∧
            spliceFinset I w (spliceFinset J u₁ (x'' + δ)) i = (s' x'' + Δy) i := by
          by_cases hI : i ∈ I
          · simp [s', spliceFinset, w', Δy, I', nestedSpliceFinset, hI]
          · by_cases hJ : (⟨i, hI⟩ : {i // i ∉ I}) ∈ J <;>
              simp [s', spliceFinset, w', Δy, eC, nestedSpliceEquiv, I', hI, hJ,
                mem_nestedSpliceFinset_of_notMem I J hI]
        have hlen : d - (t + 1) + 1 = d - t := by omega
        let y' : Fin (d - t) → ι → ZMod p := (Fin.cons Δy y) ∘ finCongr hlen.symm
        refine (congrArg (fun f => levelL1 f (2 * s)) (funext fun x'' => by
          rw [Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
            ← sub_eq_add_neg, funext fun i => (hsp x'' i).1, funext fun i => (hsp x'' i).2,
            add_right_comm, iterAddDeriv_cast hlen, iterAddDeriv_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, fwdDiff, s'])).trans_le
          ((levelOneNorm_comp_equiv p eC _ (2 * s)).trans_le (ih (by omega) I' y' z w' (2 * s)))
    let e0 : ι ≃ {i : ι // i ∉ (∅ : Finset ι)} :=
      ⟨fun i => ⟨i, notMem_empty i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    refine (congrArg (fun f => levelL1 f k) (funext fun x => congrArg ZMod.stdAddChar <| by
      rw [add_zero, iterAddDeriv_cast (Nat.sub_self d).symm Fin.elim0 P, iterAddDeriv_zero]
      exact congrArg P (funext fun i => by simp [spliceFinset, e0]))).trans_le
      ((levelOneNorm_comp_equiv p e0 _ k).trans_le
        (hind d le_rfl ∅ (Fin.elim0 ∘ finCongr (Nat.sub_self d)) 0
          (fun i => absurd i.property (notMem_empty _)) k))
  · have : Subsingleton (ZMod m) := Fintype.card_le_one_iff_subsingleton.1
      (by rw [ZMod.card, Nat.le_antisymm (by omega) (NeZero.one_le (n := m))])
    exact levelOneNorm_stdAddChar_const_le (fun x => Subsingleton.elim (P x) 0) (hC_nn d) k

/-! ### 2. Truncated embedding, two-point map, and Fourier domain reduction -/

/-- Truncated coordinate embedding `ZMod p → ZMod r` sending `u` with `u.val < r` to
`(u.val : ZMod r)` and `u` with `r ≤ u.val` to `0`. -/
@[expose] def truncMod (p r : ℕ) (u : ZMod p) : ZMod r :=
  if u.val < r then (u.val : ZMod r) else 0

/-- Sum of `ZMod.stdAddChar (a * truncMod p r u)` over `u : ZMod p` equals `p - r` for `a ≠ 0`
and `r ≤ p`. -/
theorem sum_stdAddChar_truncMod {p r : ℕ} [NeZero p] [NeZero r]
    (hrp : r ≤ p) {a : ZMod r} (ha : a ≠ 0) :
    ∑ u : ZMod p, ZMod.stdAddChar (a * truncMod p r u) = ((p - r : ℕ) : ℂ) := by
  let e : {u : ZMod p // u.val < r} ≃ ZMod r :=
    { toFun u := (u.val.val : ZMod r)
      invFun b := ⟨(b.val : ZMod p), by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp)]
        exact ZMod.val_lt b⟩
      left_inv u := Subtype.ext (ZMod.val_injective p (by
        rw [ZMod.val_natCast_of_lt ((ZMod.val_lt _).trans_le hrp),
          ZMod.val_natCast_of_lt u.property]))
      right_inv b := by
        simp only [ZMod.val_natCast_of_lt ((ZMod.val_lt b).trans_le hrp), ZMod.natCast_zmod_val] }
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod p)) (fun u => u.val < r)]
  -- The `u.val < r` slice sums over a complete residue system mod `r`, hence vanishes for `a ≠ 0`.
  have hlt : ∑ u : ZMod p with u.val < r, ZMod.stdAddChar (a * truncMod p r u) = 0 := by
    rw [← Finset.sum_coe_sort,
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun u => by simp)
        (fun u : {u : ZMod p // u ∈ univ.filter fun u : ZMod p => u.val < r} =>
          ZMod.stdAddChar (a * truncMod p r u.val))
        (fun u : {u : ZMod p // u.val < r} => ZMod.stdAddChar (a * truncMod p r u.val))
        (fun _ => rfl),
      Fintype.sum_equiv e _ (fun b => ZMod.stdAddChar (a * b))
        (fun u => by simp [truncMod, u.property, e]),
      sum_stdAddChar_mul, ite_eq_right ha]
  -- On the `p - r` truncated inputs `u.val ≥ r`, `truncMod p r u = 0` so each term equals `1`.
  have hge : ∑ u : ZMod p with ¬u.val < r, ZMod.stdAddChar (a * truncMod p r u) =
      ((p - r : ℕ) : ℂ) := by
    rw [sum_congr rfl fun u hu => by
        rw [truncMod, ite_eq_right (mem_filter.1 hu).2, mul_zero, AddChar.map_zero_eq_one],
      sum_const, nsmul_eq_mul, mul_one]
    have hcard_lt : #(univ.filter fun u : ZMod p => u.val < r) = r := by
      simpa only [Fintype.card_subtype, ZMod.card] using Fintype.card_congr e
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (ZMod p))) (fun u : ZMod p => u.val < r)
    rw [hcard_lt, card_univ, ZMod.card] at hadd
    have hcard_ge : #(univ.filter fun u : ZMod p => ¬u.val < r) = p - r := by omega
    rw [hcard_ge]
  rw [hlt, hge, zero_add]

/-- Two-point coordinate map `Φ_{a,b} : ZMod p → ZMod r` sending `0` to `a` and every nonzero
input to `b` (Section 3.1, Lemma 3.4 of [LeeLovettNareddyViola2026]). -/
@[expose] def twoPointMap {p r : ℕ} (a b : ZMod r) (z : ZMod p) : ZMod r :=
  if z = 0 then a else b

/-- Evaluating `twoPointMap a b` at `0` returns `a`. -/
@[simp, scoped grind =]
theorem twoPointMap_zero {p r : ℕ} (a b : ZMod r) : twoPointMap a b (0 : ZMod p) = a :=
  ite_eq_left rfl

/-- Evaluating `twoPointMap a b` at any nonzero `z` returns `b`. -/
@[simp, scoped grind =]
theorem twoPointMap_of_ne_zero {p r : ℕ} (a b : ZMod r) {z : ZMod p} (hz : z ≠ 0) :
    twoPointMap a b z = b :=
  ite_eq_right hz

/-- Averaging identity for the coordinatewise two-point map `twoPointMap`: when
`freqSupp β = freqSupp α`, averaging `(H ∘ Φ_{u, v})^(β) * conj(χ_α(u))` over all
`u, v : ι → ZMod r` recovers `p ^ (-#(freqSupp α)) * Ĥ(α)`. -/
private theorem zmodFourierCoeff_twoPointMap_avg {p r : ℕ} [NeZero p] [NeZero r]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : (ι → ZMod r) → ℂ) (α : ι → ZMod r) (β : ι → ZMod p)
    (hsupp : freqSupp β = freqSupp α) :
    (Fintype.card ((ι → ZMod r) × (ι → ZMod r)) : ℂ)⁻¹ *
      ∑ uv : (ι → ZMod r) × (ι → ZMod r),
        fourierCoeff (fun z : ι → ZMod p =>
          H (fun i => twoPointMap (uv.1 i) (uv.2 i) (z i))) (zmodPiChar β) *
          star (zmodPiChar α uv.1) =
      ((p : ℂ)⁻¹) ^ #(freqSupp α) * fourierCoeff H (zmodPiChar α) := by
  set S := freqSupp α
  have hinner (z : ι → ZMod p) : ∑ uv : (ι → ZMod r) × (ι → ZMod r),
        H (fun i => twoPointMap (uv.1 i) (uv.2 i) (z i)) * star (zmodPiChar α uv.1) =
      if ∀ i ∈ S, z i = 0 then
        (∑ x : ι → ZMod r, H x * star (zmodPiChar α x)) * (Fintype.card (ι → ZMod r) : ℂ)
      else 0 := by
    let J : Finset ι := univ.filter fun i : ι => z i = 0
    have hinv (f g : ι → ZMod r) : J.piecewise (J.piecewise f g) (J.piecewise g f) = f :=
      funext fun i => by by_cases hi : i ∈ J <;> simp [hi]
    let sw : Equiv.Perm ((ι → ZMod r) × (ι → ZMod r)) :=
      ⟨fun q => (J.piecewise q.1 q.2, J.piecewise q.2 q.1),
       fun q => (J.piecewise q.1 q.2, J.piecewise q.2 q.1),
       fun q => Prod.ext (hinv q.1 q.2) (hinv q.2 q.1),
       fun q => Prod.ext (hinv q.1 q.2) (hinv q.2 q.1)⟩
    rw [← Fintype.sum_equiv sw _ _ fun _ => rfl, Fintype.sum_prod_type]
    trans (∑ x : ι → ZMod r, H x * star (zmodPiChar (J.piecewise α 0) x)) *
        star (∑ y : ι → ZMod r, zmodPiChar (Jᶜ.piecewise α 0) y)
    · rw [star_sum, Finset.sum_mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        rw [show (fun i => twoPointMap ((sw (x, y)).1 i) ((sw (x, y)).2 i) (z i)) = x from
              funext fun i => by by_cases hz : z i = 0 <;> simp [sw, J, hz],
            show (sw (x, y)).1 = J.piecewise x y from rfl, zmodPiChar_piecewise, star_mul',
            mul_assoc]
    · rw [sum_zmodPiChar]
      have hiff : Jᶜ.piecewise α 0 = 0 ↔ ∀ i ∈ S, z i = 0 := by
        rw [← freqSupp_eq_empty, freqSupp_piecewise_zero, Finset.ext_iff]
        simp [S, J]
      by_cases h0 : ∀ i ∈ S, z i = 0
      · have hα : J.piecewise α 0 = α := funext fun i =>
          if hi : i ∈ J then Finset.piecewise_eq_of_mem _ _ _ hi
          else (Finset.piecewise_eq_of_notMem _ _ _ hi).trans
            (not_not.1 fun h => hi (mem_filter.2 ⟨mem_univ _, h0 i (mem_freqSupp.2 h)⟩)).symm
        rw [ite_eq_left (hiff.2 h0), ite_eq_left h0, hα, Complex.star_def, map_natCast]
      · rw [ite_eq_right (mt hiff.1 h0), ite_eq_right h0, star_zero, mul_zero]
  simp only [fourierCoeff_eq_inv_mul_sum, ← Complex.star_def]
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ (star (zmodPiChar β _)), ← Finset.sum_mul, hinner, ite_mul, zero_mul,
    ← Finset.sum_filter]
  let eZ : {z : ι → ZMod p // ∀ i ∈ S, z i = 0} ≃ ({i : ι // i ∉ S} → ZMod p) :=
    ⟨fun z j => z.val j.val, fun f => ⟨fun i => if h : i ∈ S then 0 else f ⟨i, h⟩,
        fun _ hi => dite_eq_left hi⟩,
      fun z => Subtype.ext (funext fun i => by by_cases h : i ∈ S <;> simp [h, z.property]),
      fun _ => funext fun j => dite_eq_right j.property⟩
  rw [sum_congr rfl fun z hz => by
      rw [zmodPiChar_apply, sum_eq_zero fun i _ => if hbi : β i = 0 then by simp [hbi]
          else by rw [(mem_filter.1 hz).2 i (hsupp ▸ mem_freqSupp.2 hbi), mul_zero],
        AddChar.map_zero_eq_one, star_one, mul_one],
    sum_const, nsmul_eq_mul,
    show #(univ.filter fun z : ι → ZMod p => ∀ i ∈ S, z i = 0) = p ^ (Fintype.card ι - #S) by
      rw [← Fintype.card_subtype, Fintype.card_congr eZ, Fintype.card_fun, ZMod.card,
        Fintype.card_subtype_compl, Fintype.card_coe]]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Nat.cast_mul, Nat.cast_pow, inv_pow]
  rw [show (p : ℂ) ^ Fintype.card ι = (p : ℂ) ^ (Fintype.card ι - #S) * (p : ℂ) ^ #S by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ S)]]
  field_simp [Nat.cast_ne_zero.2 (NeZero.ne p), Nat.cast_ne_zero.2 (NeZero.ne r)]

/-- **Two-point domain reduction for arbitrary functions** (Lemma 3.4 of
[LeeLovettNareddyViola2026], ECCC TR26-251, Section 3.1, pp. 11-12):
for every `2 ≤ p`, `r ≥ 1`, function `H : (ι → ZMod r) → ℂ`, and level `k`,
`levelL1 H k` is at most `(p * (r - 1) / (p - 1)) ^ k` times the average of
`levelL1 (fun z => H (fun i => twoPointMap (u i) (v i) (z i))) k` over `u, v : ι → ZMod r`. -/
theorem levelOneNorm_twoPointMap_le {p r : ℕ} [NeZero p] [NeZero r] (hp2 : 2 ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (H : (ι → ZMod r) → ℂ) (k : ℕ) :
    levelL1 H k ≤
      ((p : ℝ) * ((r : ℝ) - 1) / ((p : ℝ) - 1)) ^ k *
        ((Fintype.card ((ι → ZMod r) × (ι → ZMod r)) : ℝ)⁻¹ *
          ∑ uv : (ι → ZMod r) × (ι → ZMod r),
            levelL1 (fun z : ι → ZMod p =>
              H (fun i => twoPointMap (uv.1 i) (uv.2 i) (z i))) k) := by
  let G (uv : (ι → ZMod r) × (ι → ZMod r)) (z : ι → ZMod p) : ℂ :=
    H (fun i => twoPointMap (uv.1 i) (uv.2 i) (z i))
  let invN : ℝ := (Fintype.card ((ι → ZMod r) × (ι → ZMod r)) : ℝ)⁻¹
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by cast_linarith only [hp2]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (((p : ℝ) - 1) / (p : ℝ)) ^ k)
  rw [← mul_assoc, ← mul_pow, show ((p : ℝ) - 1) / p * (p * ((r : ℝ) - 1) / (p - 1)) =
      (r : ℝ) - 1 by field_simp [Nat.cast_ne_zero.2 (NeZero.ne p), hp1_pos.ne']]
  calc (((p : ℝ) - 1) / (p : ℝ)) ^ k * levelL1 H k
      = ∑ α with #(freqSupp α) = k, ∑ _β : ι → ZMod p with freqSupp _β = freqSupp α,
          ((p : ℝ)⁻¹) ^ k * ‖fourierCoeff H (zmodPiChar α)‖ := by
        rw [levelL1_eq_sum, Finset.mul_sum]
        refine sum_congr rfl fun α hα => ?_
        rw [sum_const, card_filter_freqSupp_eq, (mem_filter.1 hα).2, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ← mul_assoc, ← mul_pow, div_eq_mul_inv]
    _ ≤ ∑ α with #(freqSupp α) = k, ∑ β : ι → ZMod p with freqSupp β = freqSupp α,
          invN * ∑ uv, ‖fourierCoeff (G uv) (zmodPiChar β)‖ := by
        refine sum_le_sum fun α hα => sum_le_sum fun β hβ => ?_
        rw [← (mem_filter.1 hα).2, ← Complex.norm_natCast p, ← norm_inv, ← norm_pow, ← norm_mul,
          ← zmodFourierCoeff_twoPointMap_avg H α β (mem_filter.1 hβ).2, norm_mul, norm_inv,
          Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq
          (sum_congr rfl fun _ _ => by rw [norm_mul, norm_star, AddChar.norm_apply, mul_one]))
          (by positivity)
    _ = invN * ∑ uv, ∑ β : ι → ZMod p with #(freqSupp β) = k,
            ∑ _α : ι → ZMod r with freqSupp _α = freqSupp β,
              ‖fourierCoeff (G uv) (zmodPiChar β)‖ := by
        rw [sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm.trans (congrArg _ Finset.sum_comm),
          ← Finset.mul_sum, Finset.sum_comm]
        refine congrArg _ (sum_congr rfl fun uv _ => ?_)
        simp_rw [Finset.sum_filter, ite_sum_zero]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by
          by_cases h1 : #(freqSupp α) = k <;> by_cases h2 : freqSupp β = freqSupp α <;>
            simp [h1, h2, eq_comm]
    _ = ((r : ℝ) - 1) ^ k * (invN * ∑ uv, levelL1 (G uv) k) := by
        conv_rhs => rw [mul_left_comm, Finset.mul_sum]
        refine congrArg _ (sum_congr rfl fun uv _ => ?_)
        rw [levelL1_eq_sum, Finset.mul_sum]
        exact sum_congr rfl fun β hβ => by
          rw [sum_const, card_filter_freqSupp_eq, (mem_filter.1 hβ).2, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_sub (NeZero.one_le (n := r)), Nat.cast_one]

/-- **Domain reduction for Fourier growth** (Lemma 3.2 of [LeeLovettNareddyViola2026],
ECCC TR26-251, Section 3, p. 10, via Lemma 3.4, pp. 11-12):
if `2 ≤ p ≤ m.minFac`, `r ≥ 1`, and every `Q ∈ modLowDegree p m ι (d * (p - 1))`
satisfies `levelL1 (fun u => ZMod.stdAddChar (Q u)) k ≤ M`, then every
`P ∈ modLowDegree r m ι d` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (p * (r - 1) / (p - 1)) ^ k * M`. -/
theorem levelOneNorm_domain_reduction {m p r : ℕ} [NeZero m] [NeZero p] [NeZero r]
    (hp2 : 2 ≤ p) (hpm : p ≤ m.minFac) {d : ℕ} {M : ℝ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hupper : ∀ Q ∈ modLowDegree p m ι (d * (p - 1)),
      levelL1 (fun u => ZMod.stdAddChar (Q u)) k ≤ M)
    {P : (ι → ZMod r) → ZMod m} (hP : P ∈ modLowDegree r m ι d) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
      ((p : ℝ) * ((r : ℝ) - 1) / ((p : ℝ) - 1)) ^ k * M := by
  have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [NeZero.one_le (n := r)]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by cast_linarith only [hp2]
  have hcard_pos : (0 : ℝ) < Fintype.card ((ι → ZMod r) × (ι → ZMod r)) := by
    exact_mod_cast Fintype.card_pos
  refine (levelOneNorm_twoPointMap_le hp2 (fun x => ZMod.stdAddChar (P x)) k).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (Fintype.card ((ι → ZMod r) × (ι → ZMod r)) : ℝ)⁻¹ *
          ∑ uv : (ι → ZMod r) × (ι → ZMod r),
            levelL1 (fun z : ι → ZMod p =>
              ZMod.stdAddChar (P (fun i => twoPointMap (uv.1 i) (uv.2 i) (z i)))) k
      ≤ (Fintype.card ((ι → ZMod r) × (ι → ZMod r)) : ℝ)⁻¹ *
          ∑ _uv : (ι → ZMod r) × (ι → ZMod r), M :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun uv _ =>
          hupper _ (comp_coordwise_mem_modLowDegree hpm
            (fun i z => twoPointMap (uv.1 i) (uv.2 i) z) hP)) (by positivity)
    _ = M := by
        rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-! ### 3. Strong induction and Boolean-cube specialization -/

private theorem fourier_induction_base_le {p m' r d : ℕ}
    (hp2 : 2 ≤ p) (hm' : 1 ≤ m') (hr1 : 1 ≤ r) (hd1 : 1 ≤ d) (k : ℕ) :
    let B₀ : ℝ := if m' = 1 then 1
      else ((p : ℝ) - 1) / (m' : ℝ) * (2 : ℝ) ^ (m' ^ 2 * (d * (p - 1) * (p - 1)))
    ((p : ℝ) * ((r : ℝ) - 1) / ((p : ℝ) - 1)) ^ k *
        ((2 : ℝ) ^ (d * (p - 1)) * B₀ + ((2 : ℝ) ^ (d * (p - 1)) - 1) * ((p : ℝ) - 1)) ^ k ≤
      (((r : ℝ) - 1) / ((p * m' : ℕ) : ℝ) * (2 : ℝ) ^ ((p * m') ^ 2 * d)) ^ k := by
  intro B₀
  set d' := d * (p - 1)
  set E := m' ^ 2 * (d' * (p - 1))
  have hp_pos : (0 : ℝ) < p := by cast_linarith only [hp2]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by cast_linarith only [hp2]
  have hm'_pos : (0 : ℝ) < m' := by cast_linarith only [hm']
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [hr1]
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d' := one_le_pow₀ (by norm_num)
  have hp3 : (p : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * p) :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.lt_two_pow_self.le : (p : ℝ) ≤ (2 : ℝ) ^ p) 3).trans_eq
      (by rw [← pow_mul, mul_comm])
  rw [← mul_pow]
  rcases eq_or_lt_of_le hm' with rfl | hm'2
  · simp only [B₀, ↓reduceIte, mul_one]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by nlinarith)) ?_ k
    refine (mul_le_mul_of_nonneg_left
      (by nlinarith : _ ≤ (2 : ℝ) ^ d' * p) (by positivity)).trans ?_
    rw [show (p : ℝ) * ((r : ℝ) - 1) / ((p : ℝ) - 1) * ((2 : ℝ) ^ d' * p) =
        ((r : ℝ) - 1) / p * ((p : ℝ) ^ 3 / ((p : ℝ) - 1) * (2 : ℝ) ^ d') by field_simp]
    have hcoeff : (p : ℝ) ^ 3 / ((p : ℝ) - 1) ≤ (2 : ℝ) ^ (p ^ 2 - (p - 1)) := by
      rcases (by omega : p = 2 ∨ p = 3 ∨ 4 ≤ p) with rfl | rfl | hp4
      · norm_num
      · norm_num
      · exact ((div_le_self (by positivity) (by cast_linarith only [hp4])).trans hp3).trans
          (pow_le_pow_right₀ (by norm_num)
            (Nat.le_sub_of_add_le (by nlinarith [show p = (p - 1) + 1 by omega])))
    have hexp : p ^ 2 - (p - 1) + d * (p - 1) ≤ p ^ 2 * d := by
      nlinarith [Nat.mul_le_mul_left (p ^ 2 - (p - 1)) hd1,
        Nat.sub_add_cancel (by nlinarith [Nat.sub_le p 1] : p - 1 ≤ p ^ 2)]
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq
      (pow_add _ _ _).symm).trans (pow_le_pow_right₀ (by norm_num) hexp)) (by positivity)
  · simp only [B₀, ite_eq_right (by omega : m' ≠ 1)]
    let B : ℝ := ((p : ℝ) - 1) / (m' : ℝ) * (2 : ℝ) ^ E
    have hB : 1 ≤ B := by
      dsimp only [B]
      rw [div_mul_eq_mul_div, one_le_div hm'_pos]
      exact ((by exact_mod_cast Nat.lt_two_pow_self.le : (m' : ℝ) ≤ (2 : ℝ) ^ m').trans
        (pow_le_pow_right₀ (by norm_num) <| (by nlinarith : m' ≤ m' ^ 2).trans
          (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hd1 (by omega)) (by omega))))).trans
        (le_mul_of_one_le_left (by positivity) (by cast_linarith only [hp2]))
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by nlinarith)) ?_ k
    refine (mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ d' * (B - 1) + 1 by nlinarith) hp1_pos.le] :
        _ ≤ (2 : ℝ) ^ d' * p * B) (by positivity)).trans ?_
    rw [show (p : ℝ) * ((r : ℝ) - 1) / ((p : ℝ) - 1) * ((2 : ℝ) ^ d' * p * B) =
        ((r : ℝ) - 1) / ((p * m' : ℕ) : ℝ) * ((p : ℝ) ^ 3 * (2 : ℝ) ^ (d' + E)) by
      simp only [B, Nat.cast_mul, pow_add]
      field_simp]
    refine mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right hp3 (by positivity)).trans_eq
      (pow_add _ _ _).symm).trans (pow_le_pow_right₀ (by norm_num) ?_)) (by positivity)
    set q := p - 1
    dsimp only [d', E]
    rw [show p = q + 1 by omega, Nat.add_sub_cancel, show ((q + 1) * m') ^ 2 * d =
      m' ^ 2 * ((2 * q + 1) * d) + m' ^ 2 * (d * q * q) by ring]
    nlinarith [Nat.mul_le_mul_right ((2 * q + 1) * d) (by nlinarith : 4 ≤ m' ^ 2),
      show 1 ≤ q by omega]

/-- **Fourier growth for modular polynomials** (Theorem 1.2 of [LeeLovettNareddyViola2026],
ECCC TR26-251, Section 1 p. 3 & Section 3 pp. 10-11):
for every nonzero modulus `m`, nonzero alphabet size `r` (in particular all `2 ≤ r ≤ m`),
degree `d : ℕ`, level `k : ℕ`, and `P ∈ modLowDegree r m ι d`, the phase
`x ↦ ZMod.stdAddChar (P x)` satisfies
`levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤ (((r - 1) / m) * 2 ^ (m ^ 2 * d)) ^ k`. -/
theorem levelOneNorm_modLowDegree_le.{u} {m r : ℕ} [NeZero m] [NeZero r] {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m}
    (hP : P ∈ modLowDegree r m ι d) (k : ℕ) :
    levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
      (((r : ℝ) - 1) / (m : ℝ) * (2 : ℝ) ^ (m ^ 2 * d)) ^ k := by
  suffices ∀ (m : ℕ) [NeZero m] {r : ℕ} [NeZero r] {d : ℕ} {ι : Type u}
      [Fintype ι] [DecidableEq ι] {P : (ι → ZMod r) → ZMod m},
      P ∈ modLowDegree r m ι d → ∀ k, levelL1 (fun x => ZMod.stdAddChar (P x)) k ≤
        (((r : ℝ) - 1) / (m : ℝ) * (2 : ℝ) ^ (m ^ 2 * d)) ^ k from this m hP k
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro _ r _ d ι _ _ P hP k
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by cast_linarith only [NeZero.one_le (n := r)]
    have hbase_nn : 0 ≤ ((r : ℝ) - 1) / (m : ℝ) * (2 : ℝ) ^ (m ^ 2 * d) := by positivity
    by_cases hm : 2 ≤ m
    · rcases eq_or_ne d 0 with rfl | hd0
      · obtain ⟨c, hc⟩ := modLowDegree_zero_const hP
        exact levelOneNorm_stdAddChar_const_le hc hbase_nn k
      · set p := m.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp2 : 2 ≤ p := hp_prime.two_le
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        set m' := m / p
        have hmp : m = p * m' := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.minFac_le (by omega)) hp_prime.pos
        have : NeZero m' := ⟨by omega⟩
        let B₀ : ℝ := if m' = 1 then 1
          else ((p : ℝ) - 1) / (m' : ℝ) * (2 : ℝ) ^ (m' ^ 2 * (d * (p - 1) * (p - 1)))
        refine (levelOneNorm_domain_reduction hp2 le_rfl (fun Q hQ =>
          levelOneNorm_modulus_reduction.{u} (m := m) (p := p) (m' := m') (B₀ := B₀)
            rfl hmp (fun κ _ _ R hR s => by
              dsimp only [B₀]
              split_ifs with hm'1
              · have : Subsingleton (ZMod m') :=
                  Fintype.card_le_one_iff_subsingleton.1 (by rw [ZMod.card, hm'1])
                exact levelOneNorm_stdAddChar_const_le
                  (fun x => Subsingleton.elim (R x) 0) zero_le_one s
              · exact ih m' (by nlinarith) hR s) hQ k) hP).trans ?_
        simpa only [← hmp] using
          fourier_induction_base_le hp2 hm'_pos (NeZero.one_le (n := r)) (Nat.pos_of_ne_zero hd0) k
    · have hm1 : m = 1 := Nat.le_antisymm (by omega) (NeZero.one_le (n := m))
      subst hm1
      exact levelOneNorm_stdAddChar_const_le (fun x => Subsingleton.elim (P x) 0) hbase_nn k

/-- Boolean-cube character `chi ℂ S x` matches `zmodPiChar` under `Cslib.BitString.toZModSpace`. -/
theorem zmodChi_two_eq_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : ι → Bool) :
    zmodPiChar (fun i => if i ∈ S then (1 : ZMod 2) else 0) (toZModSpace ι x) = chi ℂ S x := by
  have h0 : (ZMod.stdAddChar (0 : ZMod 2) : ℂ) = 1 := ZMod.stdAddChar.map_zero_eq_one
  have h1 : (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
    have hsum := sum_stdAddChar_mul 2 (1 : ZMod 2)
    simp only [one_ne_zero, ↓reduceIte, one_mul] at hsum
    have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1), h0] at hsum
    linear_combination hsum
  rw [zmodPiChar_eq_prod, chi_eq_prod_univ]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, one_mul, toZModSpace_apply]
    cases hxi : x i
    · simp only [bitEquiv_symm_false, Bool.toNat_false, pow_zero]
      exact h0
    · simp only [bitEquiv_symm_true, Bool.toNat_true, pow_one]
      exact h1
  · simp [hi, h0]

/-- **Boolean-cube Fourier growth for degree-`d` mod-`m` polynomials** (Theorem 1.2 at `r = 2`
of [LeeLovettNareddyViola2026], ECCC TR26-251, Section 1 p. 3 & Section 3 pp. 10-11):
for every nonzero modulus `m` (prime or composite), degree `d`, level `k`, and
`P ∈ lowDegree (ZMod m) ι d`,
`∑_{|S| = k} ‖(2 ^ |ι|)⁻¹ ∑_x e_m(P(x)) χ_S(x)‖ ≤ (2 ^ (m ^ 2 * d) / m) ^ k`. -/
theorem levelOneNorm_bool_lowDegree_le.{u} {m : ℕ} [NeZero m] {d : ℕ}
    {ι : Type u} [Fintype ι] [DecidableEq ι] {P : (ι → Bool) → ZMod m}
    (hP : P ∈ lowDegree (ZMod m) ι d) (k : ℕ) :
    ∑ S : Finset ι with #S = k,
      ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ ≤
      ((2 : ℝ) ^ (m ^ 2 * d) / (m : ℝ)) ^ k := by
  have hP2 : (fun y : ι → ZMod 2 => P ((toZModSpace ι).symm y)) ∈ modLowDegree 2 m ι d :=
    mem_lowDegree_iff_comp_mem_modLowDegree.1 hP
  have hbound : levelL1 (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) k ≤
      ((2 : ℝ) ^ (m ^ 2 * d) / (m : ℝ)) ^ k := by
    refine (levelOneNorm_modLowDegree_le.{u} hP2 k).trans_eq ?_
    congr 1
    norm_num [div_eq_mul_inv, mul_comm]
  -- Identify `Finset ι` with `ι → ZMod 2` via indicator vectors.
  let ind : Finset ι ≃ (ι → ZMod 2) :=
    { toFun S i := if i ∈ S then 1 else 0
      invFun α := freqSupp α
      left_inv S := by
        ext i
        simp [freqSupp]
      right_inv α := by
        funext i
        simp only [mem_freqSupp]
        rcases h : (α i).val with _ | _ | _
        · simp [(ZMod.val_eq_zero _).1 h]
        · have h1 : α i = 1 := by
            rw [← ZMod.natCast_zmod_val (α i), h, Nat.cast_one]
          simp [h1]
        · have := ZMod.val_lt (α i)
          omega }
  have hcard_eq : (Fintype.card (ι → ZMod 2) : ℂ) = (2 : ℂ) ^ Fintype.card ι := by
    simp [Fintype.card_pi]
  have hterm (S : Finset ι) :
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x =
      fourierCoeff
        (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) (zmodPiChar (ind S)) := by
    rw [fourierCoeff_eq_inv_mul_sum, hcard_eq]
    simp_rw [← Complex.star_def]
    congr 1
    refine Fintype.sum_equiv (toZModSpace ι).toEquiv _ _ fun x => ?_
    change ZMod.stdAddChar (P x) * chi ℂ S x =
      ZMod.stdAddChar (P ((toZModSpace ι).symm (toZModSpace ι x))) *
        star (zmodPiChar (ind S) (toZModSpace ι x))
    rw [LinearEquiv.symm_apply_apply]
    have hchi_real : star (zmodPiChar (ind S) (toZModSpace ι x)) = chi ℂ S x := by
      change star (zmodPiChar (fun i => if i ∈ S then (1 : ZMod 2) else 0) (toZModSpace ι x)) = _
      rw [zmodChi_two_eq_chi, chi_eq_neg_one_pow_parityOn]
      cases parityOn S x <;> simp
    rw [hchi_real]
  have hsum_eq :
      ∑ S : Finset ι with #S = k,
        ‖((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ x : ι → Bool, ZMod.stdAddChar (P x) * chi ℂ S x‖ =
      levelL1 (fun y => ZMod.stdAddChar (P ((toZModSpace ι).symm y))) k := by
    simp only [levelL1_eq_sum, Finset.sum_filter]
    refine Fintype.sum_equiv ind _ _ fun S => ?_
    have hs : freqSupp (ind S) = S := ind.left_inv S
    rw [hs, hterm S]
  rw [hsum_eq]
  exact hbound

end Cslib.Probability.ModCompositePolyPRG
