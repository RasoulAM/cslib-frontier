/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Taylor
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Polynomial remainder codes

The message space `degreeLT F k` is identified with coefficient vectors by `degreeLTEquiv F k`.
Each symbol is a remainder modulo a degree-`m` polynomial, relabeled by an arbitrary bijection.
Agreement on several coordinates forces the product of the moduli to divide the difference.

## Main definitions

* `Cslib.Code.polynomialRemainder` is the polynomial Chinese remainder code.
* `Cslib.Code.derivativeCode` groups iterated ordinary derivatives at each evaluation point.

## Main results

* `Cslib.Code.polynomialRemainder_parameters` gives the rate and distance bound.
* `Cslib.Code.derivativeCode_parameters` and `Cslib.Code.frsEval_parameters` specialize them.

## References

* [GuruswamiRudraSudan2025, Exercises 5.18–5.21, pp. 108–110]
-/

public section

namespace Cslib.Code

open Polynomial Finset FoldedRSProximityGaps

variable {F ι β : Type*} [Field F] {k m : ℕ}

private theorem degree_card_mul_le {E : ι → F[X]} (hE : ∀ i, (E i).degree = m)
    (hc : Pairwise fun i j => IsCoprime (E i) (E j)) {p : F[X]} (hp : p ≠ 0)
    {s : Finset ι} (hd : ∀ i ∈ s, E i ∣ p) : #s * m ≤ p.natDegree := by
  have h := (degree_le_of_dvd (prod_dvd_of_coprime
    (fun _ _ _ _ hij => hc hij) hd) hp).trans degree_le_natDegree
  rw [degree_prod] at h
  simp only [hE, sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

private theorem dvd_sub_residue (p E : F[X]) : E ∣ p - p % E := by
  rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
  exact dvd_mul_right _ _

variable {E : ι → F[X]}

/-- Remainder with its strict degree bound, ready for a symbol bijection. -/
@[expose] noncomputable def polynomialResidue {q : F[X]} (hq : q.degree = m) (f : F[X]) :
    degreeLT F m :=
  ⟨f % q, mem_degreeLT.mpr
    ((degree_mod_lt _ (degree_ne_bot.mp (by rw [hq]; simp))).trans_eq hq)⟩

/-- Polynomial remainders with a separate symbol bijection for each coordinate. -/
@[expose] noncomputable def polynomialRemainder (k : ℕ) (hE : ∀ i, (E i).degree = m)
    (e : ι → (degreeLT F m ≃ β)) : Set (ι → β) :=
  Set.range fun f : degreeLT F k => fun i => e i (polynomialResidue (hE i) f.val)

private theorem card_degreeLT [Fintype F] (n : ℕ) :
    Nat.card (degreeLT F n) = Fintype.card F ^ n := by
  rw [Nat.card_congr (degreeLTEquiv F n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

/-- Polynomial remainder codes attain the block distance bound for any symbol bijections
[GuruswamiRudraSudan2025, Exercise 5.21(1)]. The degree cutoff may be as large as `n * m`. -/
theorem polynomialRemainder_parameters [Fintype ι] [Finite F] [Fintype β] [DecidableEq β]
    (hE : ∀ i, (E i).degree = m) (hc : Pairwise fun i j => IsCoprime (E i) (E j))
    (e : ι → (degreeLT F m ≃ β)) (hk : 0 < k) (hkn : k ≤ Fintype.card ι * m) :
    rate (polynomialRemainder k hE e) = k / ((Fintype.card ι : ℝ) * m) ∧
      ((Fintype.card ι - (k - 1) / m : ℕ) : ℕ∞) ≤
        minDist (polynomialRemainder k hE e) := by
  let := Fintype.ofFinite F
  have hn := Nat.pos_of_mul_pos_right (hk.trans_le hkn)
  have hm := Nat.pos_of_mul_pos_left (hk.trans_le hkn)
  unfold polynomialRemainder
  generalize henc : (fun f : degreeLT F k => fun i =>
    e i (polynomialResidue (hE i) f.val)) = enc
  have hdist (f g : degreeLT F k) (hfg : f ≠ g) :
      Fintype.card ι - (k - 1) / m ≤ hammingDist (enc f) (enc g) := by
    have hne : f.val - g.val ≠ 0 := sub_ne_zero.mpr fun h => hfg (Subtype.ext h)
    have hdeg := (natDegree_lt_iff_degree_lt hne).mpr
      (mem_degreeLT.mp ((degreeLT F k).sub_mem f.property g.property))
    have ha : #{i | enc f i = enc g i} ≤ (k - 1) / m := by
      refine (Nat.le_div_iff_mul_le hm).mpr
        ((degree_card_mul_le hE hc hne ?_).trans (by omega))
      intro i hi
      have he := (mem_filter.mp hi).2
      rw [← henc] at he
      have hmod : f.val % E i = g.val % E i := congrArg Subtype.val ((e i).injective he)
      simpa only [hmod, sub_sub_sub_cancel_right] using
        dvd_sub (dvd_sub_residue f.val (E i)) (dvd_sub_residue g.val (E i))
    have := card_filter_eq_add_hammingDist (enc f) (enc g)
    omega
  constructor
  · have hinj : Function.Injective enc := by
      intro f g heq
      by_contra hfg
      have h := hdist f g hfg
      rw [heq, hammingDist_self] at h
      have := (Nat.div_lt_iff_lt_mul hm).mpr (show k - 1 < Fintype.card ι * m by omega)
      omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
    have hβ := (Nat.card_congr (e i).symm).trans (card_degreeLT m)
    rw [Nat.card_eq_fintype_card] at hβ
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    rw [rate, Nat.card_range_of_injective hinj, card_degreeLT, hβ, Real.logb, Nat.cast_pow,
      Nat.cast_pow, Real.log_pow, Real.log_pow,
      mul_div_mul_right _ _ (Real.log_pos hq).ne', div_div, mul_comm (m : ℝ)]
  · refine le_minDist_iff.mpr ?_
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    exact_mod_cast hdist f g (fun h => hne (congrArg enc h))

private theorem exists_residue_equiv [Finite F] [Finite β] {q : F[X]} (hq : q.degree = m)
    (B : F[X] → β) (hcard : Nat.card β = Nat.card F ^ m)
    (hB : ∀ f g, B f = B g ↔ q ∣ f - g) :
    ∃ e : degreeLT F m ≃ β, ∀ f, e (polynomialResidue hq f) = B f := by
  let := Fintype.ofFinite F
  let := Finite.of_equiv (Fin m → F) (degreeLTEquiv F m).symm.toEquiv
  have hinj : Function.Injective (fun f : degreeLT F m => B f.val) := by
    intro f g h
    have hq0 := degree_ne_bot.mp (show q.degree ≠ ⊥ by rw [hq]; simp)
    have hmod (a : degreeLT F m) := (mod_eq_self_iff (p := a.val) hq0).mpr
      ((mem_degreeLT.mp a.property).trans_eq hq.symm)
    exact Subtype.ext (by simpa only [hmod] using mod_eq_of_dvd_sub ((hB _ _).mp h))
  refine ⟨Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [card_degreeLT, hcard, Nat.card_eq_fintype_card]⟩), fun f => ?_⟩
  exact ((hB _ _).mpr (dvd_sub_residue f q)).symm

/-- Linear moduli give the Reed–Solomon code by evaluating each residue at its node
[GuruswamiRudraSudan2025, Exercise 5.21(2)]. -/
theorem polynomialRemainder_eq_reedSolomon [Finite F] (α : ι → F) (k : ℕ) :
    ∃ e : ι → (degreeLT F 1 ≃ F),
      polynomialRemainder k (E := fun i => X - C (α i))
        (fun i => by simp) e = (reedSolomon α k : Set (ι → F)) := by
  have h (i : ι) := exists_residue_equiv (m := 1) (q := X - C (α i)) (by simp)
    (fun p => p.eval (α i)) (by simp) (fun f g => by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, sub_eq_zero])
  choose e he using h
  refine ⟨e, ?_⟩
  ext w
  simp only [polynomialRemainder, Set.mem_range, he, SetLike.mem_coe, mem_reedSolomon,
    Subtype.exists, mem_degreeLT, exists_prop]

/-- Ordinary iterated derivatives are factorial multiples of the coefficients of
`f(X + Z)` as a polynomial in `Z` [GuruswamiRudraSudan2025, Exercise 5.18(1)]. -/
theorem iterate_derivative_eq_factorial_smul (p : F[X]) (j : ℕ) :
    derivative^[j] p = j.factorial • (taylor X (p.map C)).coeff j := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, eval₂_C_X, ← factorial_smul_hasseDeriv]
  rfl

/-- Iteration at least the positive characteristic annihilates every polynomial
[GuruswamiRudraSudan2025, Exercise 5.18(2)]. -/
theorem iterate_derivative_eq_zero_of_char_le {c j : ℕ} [CharP F c] (hc : 0 < c)
    (hj : c ≤ j) (p : F[X]) : derivative^[j] p = 0 := by
  have h : (j.factorial : F) = 0 := (CharP.cast_eq_zero_iff F c _).mpr
    (Nat.dvd_factorial hc hj)
  rw [iterate_derivative_eq_factorial_smul, ← Nat.cast_smul_eq_nsmul F, h, zero_smul]

/-- Up to the characteristic, derivative vanishing is equivalent to divisibility by the
corresponding power of the linear factor [GuruswamiRudraSudan2025, Exercise 5.18(3)]. -/
theorem pow_dvd_iff_iterate_derivative_eq_zero {c : ℕ} [CharP F c] (hm : m ≤ c)
    (a : F) (p : F[X]) :
    (X - C a) ^ m ∣ p ↔ ∀ j < m, (derivative^[j] p).eval a = 0 := by
  rw [X_sub_C_pow_dvd_iff_taylor_coeff]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have := NeZero.of_pos (Nat.zero_le j |>.trans_lt (hj.trans_le hm))
  have h : (j.factorial : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F c,
      Nat.Prime.dvd_factorial (CharP.char_is_prime_of_pos F c).out]
    exact not_le.mpr (hj.trans_le hm)
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul F,
    eval_smul, smul_eq_mul, taylor_coeff, mul_eq_zero, or_iff_right h]

/-- At most `deg p / m` distinct points are common zeros of the first `m` ordinary derivatives,
including order zero [GuruswamiRudraSudan2025, Exercise 5.18(4)]. -/
theorem card_iterate_derivative_zeros_le {c : ℕ} [CharP F c] (hm : 0 < m) (hmc : m ≤ c)
    {p : F[X]} (hp : p ≠ 0) {s : Finset F}
    (hs : ∀ a ∈ s, ∀ j < m, (derivative^[j] p).eval a = 0) : #s ≤ p.natDegree / m :=
  (Nat.le_div_iff_mul_le hm).mpr (degree_card_mul_le (E := fun a => (X - C a) ^ m)
    (fun a => by simp [degree_pow]) (fun _ _ hab =>
      (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow)
    hp (fun a ha => (pow_dvd_iff_iterate_derivative_eq_zero hmc a p).mpr (hs a ha)))

/-- The ordinary derivative code as a linear subspace over the base field
[GuruswamiRudraSudan2025, Exercise 5.19(1)]. The order-zero entry is evaluation itself. -/
noncomputable def derivativeCode (α : ι → F) (k m : ℕ) : Submodule F (ι → Fin m → F) :=
  (degreeLT F k).map (LinearMap.pi fun i => LinearMap.pi fun j : Fin m =>
    (leval (α i)).comp (derivative ^ j.val))

/-- Membership by the message polynomial and its ordinary derivatives. -/
theorem mem_derivativeCode {α : ι → F} {w : ι → Fin m → F} :
    w ∈ derivativeCode α k m ↔ ∃ p : F[X], p.degree < k ∧
      (fun i (j : Fin m) => (derivative^[j.val] p).eval (α i)) = w := by
  simp only [derivativeCode, Submodule.mem_map, mem_degreeLT, funext_iff, LinearMap.pi_apply,
    LinearMap.comp_apply, pow_apply_eq_iterate, leval_apply]

/-- The derivative code is a polynomial remainder code with power moduli. Ordinary
derivatives give a bijective labeling for `m ≤ char F`, as in the parameter range of
Exercise 5.19 [GuruswamiRudraSudan2025, Exercise 5.21(3)]. -/
theorem polynomialRemainder_eq_derivativeCode [Finite F] {c : ℕ} [CharP F c]
    (hm : m ≤ c) (α : ι → F) (k : ℕ) :
    ∃ e : ι → (degreeLT F m ≃ (Fin m → F)),
      polynomialRemainder k (E := fun i => (X - C (α i)) ^ m)
        (fun i => by simp [degree_pow]) e = (derivativeCode α k m : Set (ι → Fin m → F)) := by
  have h (i : ι) := exists_residue_equiv (m := m) (q := (X - C (α i)) ^ m)
    (by simp [degree_pow]) (fun p (j : Fin m) => (derivative^[j.val] p).eval (α i))
    (by simp [Nat.card_fun]) (fun f g => by
      rw [pow_dvd_iff_iterate_derivative_eq_zero hm, funext_iff, Fin.forall_iff]
      simp only [← pow_apply_eq_iterate, map_sub, eval_sub, sub_eq_zero])
  choose e he using h
  refine ⟨e, ?_⟩
  ext w
  simp only [polynomialRemainder, Set.mem_range, he, SetLike.mem_coe, mem_derivativeCode,
    Subtype.exists, mem_degreeLT, exists_prop]

/-- Rate and block minimum distance of derivative codes
[GuruswamiRudraSudan2025, Exercise 5.19(2)]. Only the derivative orders need to lie below
the characteristic, and the cutoff may reach the total number of scalar positions. -/
theorem derivativeCode_parameters [Fintype F] [DecidableEq F] [Fintype ι]
    {c : ℕ} [CharP F c] (hm : m ≤ c) {α : ι → F} (hα : Function.Injective α)
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι * m) :
    rate (derivativeCode α k m : Set (ι → Fin m → F)) = k / ((Fintype.card ι : ℝ) * m) ∧
      ((Fintype.card ι - (k - 1) / m : ℕ) : ℕ∞) ≤
        minDist (derivativeCode α k m : Set (ι → Fin m → F)) := by
  obtain ⟨e, he⟩ := polynomialRemainder_eq_derivativeCode hm α k
  rw [← he]
  exact polynomialRemainder_parameters _ (fun _ _ hij =>
    (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hα.ne hij)))).pow) e hk hkn

/-- Folded evaluation is a coordinatewise bijective relabeling of remainders modulo
products of linear factors [GuruswamiRudraSudan2025, Exercise 5.21(4)], provided each
individual block has `m` distinct points. -/
theorem polynomialRemainder_eq_frsEval [Finite F] {γ : F} {α : ι → F}
    (h : ∀ i, Function.Injective fun j : Fin m => γ ^ j.val * α i) (k : ℕ) :
    ∃ e : ι → (degreeLT F m ≃ (Fin m → F)),
      polynomialRemainder k (E := fun i => ∏ j : Fin m, (X - C (γ ^ j.val * α i)))
        (fun i => by simp [degree_prod, -map_mul]) e =
          Set.range (fun p : degreeLT F k => fun i => frsEval m γ (α i) p.val) := by
  have hB (i : ι) (f g : F[X]) :
      frsEval m γ (α i) f = frsEval m γ (α i) g ↔
        (∏ j : Fin m, (X - C (γ ^ j.val * α i))) ∣ f - g := by
    have heval (a : F) : f.eval a = g.eval a ↔ X - C a ∣ f - g := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, sub_eq_zero]
    simp only [frsEval, funext_iff, heval]
    exact ⟨Fintype.prod_dvd_of_coprime fun _ _ hj =>
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((h i).ne hj))),
      fun hd j => dvd_trans (dvd_prod_of_mem (fun l : Fin m => X - C (γ ^ l.val * α i))
        (mem_univ j)) hd⟩
  choose e he using fun i => exists_residue_equiv (m := m)
    (q := ∏ j : Fin m, (X - C (γ ^ j.val * α i))) (by simp [degree_prod, -map_mul])
    (frsEval m γ (α i)) (by simp [Nat.card_fun]) (hB i)
  exact ⟨e, by simp only [polynomialRemainder, he]⟩

/-- Rate and distance of folded Reed–Solomon codes with distinct evaluation points
[GuruswamiRudraSudan2025, Exercise 5.20, corrected]. In addition to disjointness across
blocks in (5.4), we need distinct points within each block and `k ≤ n * m`. -/
theorem frsEval_parameters [Fintype F] [DecidableEq F] [Fintype ι] {γ : F} {α : ι → F}
    (h : Function.Injective fun x : ι × Fin m => γ ^ x.2.val * α x.1)
    (hk : 0 < k) (hkn : k ≤ Fintype.card ι * m) :
    let C := Set.range (fun p : degreeLT F k => fun i => frsEval m γ (α i) p.val)
    rate C = k / ((Fintype.card ι : ℝ) * m) ∧
      ((Fintype.card ι - (k - 1) / m : ℕ) : ℕ∞) ≤ minDist C := by
  have hinj (i : ι) : Function.Injective (fun j : Fin m => γ ^ j.val * α i) :=
    fun j l hj => congrArg Prod.snd (h (a₁ := (i, j)) (a₂ := (i, l)) hj)
  obtain ⟨e, he⟩ := polynomialRemainder_eq_frsEval hinj k
  dsimp only
  rw [← he]
  refine polynomialRemainder_parameters _ ?_ e hk hkn
  intro i i' hii
  refine IsCoprime.prod_left fun j _ => IsCoprime.prod_right fun l _ =>
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ?_))
  exact fun heq => hii (congrArg Prod.fst (h (a₁ := (i, j)) (a₂ := (i', l)) heq))

-- Three derivative symbols suffice for three coefficients over a field of order five.
private example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Fin 3 → ZMod 5 := fun b => b.val
    (2 : ℕ∞) ≤ minDist (derivativeCode α 3 2 : Set (Fin 3 → Fin 2 → ZMod 5)) ∧
      rate (derivativeCode α 3 2 : Set (Fin 3 → Fin 2 → ZMod 5)) = 1 / 2 := by
  intro _ α
  have hα : Function.Injective α := by decide
  have h := derivativeCode_parameters (c := 5) (m := 2) (k := 3) (by decide) hα
    (by decide) (by decide)
  norm_num at h
  exact h.symm

-- For γ = 1, the two blocks are disjoint singleton sets. X and zero differ on
-- one block, contradicting the claimed distance two for n = k = m = 2.
private example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Bool → ZMod 5 := fun b => if b then 1 else 0
    let enc := fun p : degreeLT (ZMod 5) 2 => fun i => frsEval 2 1 (α i) p.val
    (∀ i i' : Bool, i ≠ i' → ∀ j l : Fin 2,
      (1 : ZMod 5) ^ j.val * α i ≠ 1 ^ l.val * α i') ∧
        minDist (Set.range enc) < 2 := by
  intro _ α enc
  constructor
  · decide
  · let p : degreeLT (ZMod 5) 2 := ⟨X, mem_degreeLT.mpr (by norm_num)⟩
    have h : hammingDist (enc p) (enc 0) = 1 := by
      simp [hammingDist, enc, p, frsEval, α, Fintype.univ_bool, filter_insert, funext_iff]
    have hne : enc p ≠ enc 0 := by
      intro he
      rw [he, hammingDist_self] at h
      contradiction
    refine (minDist_le_hammingDist (Set.mem_range_self p) (Set.mem_range_self 0) hne).trans_lt ?_
    rw [h]
    norm_num

end Cslib.Code
