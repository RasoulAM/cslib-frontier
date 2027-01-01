/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BCHCode
public import CslibFrontier.Foundations.Data.Code.RootGenerator
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Code.BCHBound
import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.FieldTheory.Finite.CyclotomicCosets
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Cyclic codes and sets of root exponents

Let `α` have order `n` in an extension of the field `F` with `q` elements. A set `S` of exponents
prescribes the roots `α ^ s` of a cyclic code of length `n`. The code has the further roots
`α ^ (s * q ^ i)`, so its roots are given by the closure of `S` under multiplication by `q` modulo
`n`. This closure is computable. It gives the dimension of the code, decides equality of codes, and
counts the cyclic codes of each dimension.

## Main definitions

* `Cslib.Code.cosetClosure`: the union of the cyclotomic cosets that meet a set of exponents.

## Main results

* `Cslib.Code.finrank_cyclicCodeOfGen_rootGenerator`,
  `Cslib.Code.finrank_bchCode_eq_sub_card_cosetClosure`: the dimension.
* `Cslib.Code.BerlekampMasseyBCHForney.IsCyclicSubmodule.exists_eq_cyclicCodeOfGen_rootGenerator`:
  every cyclic code comes from a closed set.
* `Cslib.Code.ncard_isCyclicSubmodule_finrank_eq`: the number of cyclic codes of each dimension.
* `Cslib.Code.cyclicCodeOfGen_rootGenerator_eq_iff`: equality of codes.
* `Cslib.Code.le_minDist_cyclicCodeOfGen_rootGenerator`: the BCH bound.
* `Cslib.Code.cyclicCodeOfGen_rootGenerator_inf`,
  `Cslib.Code.comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff`: intersection and reversal.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §§8.3–8.4, pp. 247–253, and Problems 8.7,
  8.10 and 8.16, pp. 258–263][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial Finset BerlekampMasseyBCHForney

/-- The exponents below `n` that are congruent to `s * q ^ i` modulo `n` for some `s ∈ S`: the
union of the cyclotomic cosets that meet `S`. The exponents `i < n` reach the whole coset, since
there are only `n` residues. -/
@[expose] def cosetClosure (q n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun s => (range n).image fun i => s * q ^ i % n

/-- Membership in the closure, written out. -/
theorem mem_cosetClosure {q n : ℕ} {S : Finset ℕ} {j : ℕ} :
    j ∈ cosetClosure q n S ↔ ∃ s ∈ S, ∃ i < n, s * q ^ i % n = j := by
  simp [cosetClosure]

/-- The closure contains only exponents below `n`. -/
theorem lt_of_mem_cosetClosure {q n : ℕ} {S : Finset ℕ} {j : ℕ} (h : j ∈ cosetClosure q n S) :
    j < n := by
  obtain ⟨s, _, i, hi, rfl⟩ := mem_cosetClosure.mp h
  exact Nat.mod_lt _ (by omega)

/-- The closure contains the exponents it starts from. -/
theorem subset_cosetClosure {q n : ℕ} {S : Finset ℕ} (hS : ∀ s ∈ S, s < n) :
    S ⊆ cosetClosure q n S := fun s hs =>
  mem_cosetClosure.mpr ⟨s, hs, 0, by have := hS s hs; omega, by
    simpa using Nat.mod_eq_of_lt (hS s hs)⟩

/-- The closure is monotone. -/
theorem cosetClosure_mono {q n : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    cosetClosure q n S ⊆ cosetClosure q n T := biUnion_subset_biUnion_of_subset_left _ h

variable (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {α : E} {n : ℕ}

private theorem monic [DecidableEq E] (hn : 0 < n) (hα : orderOf α = n) (S : Finset ℕ) :
    (rootGenerator F (S.image (α ^ ·))).Monic :=
  rootGenerator_image_pow_monic F ((IsPrimitiveRoot.orderOf α).isIntegral (hα ▸ hn)) S _

private theorem dvd_X_pow [DecidableEq E] (hα : orderOf α = n) (S : Finset ℕ) :
    rootGenerator F (S.image (α ^ ·)) ∣ X ^ n - 1 :=
  rootGenerator_image_pow_dvd_X_pow_sub_one F (hα ▸ pow_orderOf_eq_one α) S _

private theorem rootSet_eq (hn : 0 < n) (hα : orderOf α = n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    g.rootSet E = {x | ∃ j < n, aeval (α ^ j) g = 0 ∧ α ^ j = x} := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hne : (X ^ n - 1 : F[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hn (1 : F)
  have : NeZero n := ⟨hn.ne'⟩
  ext x
  rw [mem_rootSet_of_ne (ne_zero_of_dvd_ne_zero hne hg)]
  refine ⟨fun hx => ?_, fun ⟨j, _, h, e⟩ => e ▸ h⟩
  have h1 : x ^ n = 1 := by
    obtain ⟨t, ht⟩ := hg
    have := congrArg (aeval x) ht
    rw [map_mul, hx, zero_mul] at this
    simpa [sub_eq_zero] using this
  obtain ⟨j, hj, rfl⟩ := hp.eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, hx, rfl⟩

private theorem eq_of_roots (hn : 0 < n) (hα : orderOf α = n) {g h : F[X]}
    (hg : g ∣ X ^ n - 1) (hh : h ∣ X ^ n - 1) (hgm : g.Monic) (hhm : h.Monic)
    (H : ∀ j < n, aeval (α ^ j) g = 0 ↔ aeval (α ^ j) h = 0) : g = h := by
  classical
  have hs := separable_and_splits_of_dvd_X_pow_sub_one hn hα hg
  have ht := separable_and_splits_of_dvd_X_pow_sub_one hn hα hh
  rw [← rootGenerator_rootSet F hgm hs.1 hs.2, ← rootGenerator_rootSet F hhm ht.1 ht.2]
  congr 1
  ext x
  rw [Set.mem_toFinset, Set.mem_toFinset, rootSet_eq F hn hα hg, rootSet_eq F hn hα hh]
  exact exists_congr fun j => and_congr_right fun hj => and_congr_left fun _ => H j hj

variable [Fintype F]

/-- The closure of `S` has the exponents of the conjugates of `α ^ s`, for `s ∈ S`. -/
theorem mem_cosetClosure_iff (hα : orderOf α = n) (S : Finset ℕ) {j : ℕ} (hj : j < n) :
    j ∈ cosetClosure (Fintype.card F) n S ↔ ∃ s ∈ S, IsConjRoot F (α ^ s) (α ^ j) := by
  have hn : 0 < n := by omega
  have hf : IsOfFinOrder α := orderOf_pos_iff.mp (hα ▸ hn)
  rw [mem_cosetClosure]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i, _, h⟩
    refine isConjRoot_of_aeval_eq_zero (((IsPrimitiveRoot.orderOf α).isIntegral (hα ▸ hn)).pow s) ?_
    have h1 : α ^ j = (α ^ s) ^ Fintype.card F ^ i := by
      rw [← pow_mul, hf.pow_eq_pow_iff_modEq, hα, ← h]
      exact Nat.mod_modEq _ _
    rw [h1]
    exact eval₂_pow_card_pow_eq_zero (algebraMap F E) (minpoly.aeval F _) i
  · intro h
    obtain ⟨i, hi, h⟩ := (isConjRoot_pow_iff_modEq hf).mp h
    refine ⟨i, hi.trans_le ?_, by rw [hα] at h; rw [h, Nat.mod_eq_of_lt hj]⟩
    have hd : minpoly F (α ^ s) ∣ X ^ n - 1 := minpoly.dvd _ _ (by
      have : (α ^ s) ^ n = 1 := by rw [pow_right_comm, ← hα, pow_orderOf_eq_one, one_pow]
      simp [this])
    have := finrank_cyclicCodeOfGen_add_natDegree hn hd
    omega

/-- The roots of the generator polynomial are the powers of `α` with exponents in the closure. -/
theorem aeval_rootGenerator_image_pow_eq_zero_iff [DecidableEq E]
    (hα : orderOf α = n) (S : Finset ℕ) {j : ℕ} (hj : j < n) :
    aeval (α ^ j) (rootGenerator F (S.image (α ^ ·))) = 0 ↔
      j ∈ cosetClosure (Fintype.card F) n S := by
  rw [aeval_rootGenerator_eq_zero_iff F _ (forall_mem_image.mpr fun _ _ =>
      ((IsPrimitiveRoot.orderOf α).isIntegral (by omega)).pow _),
    mem_cosetClosure_iff F hα S hj]
  simp only [exists_mem_image]

/-- The degree of the generator polynomial is the number of exponents in the closure. -/
theorem natDegree_rootGenerator_image_pow [DecidableEq E] (hn : 0 < n) (hα : orderOf α = n)
    (S : Finset ℕ) :
    (rootGenerator F (S.image (α ^ ·))).natDegree = #(cosetClosure (Fintype.card F) n S) := by
  classical
  have hd := dvd_X_pow F hα S
  have hs := separable_and_splits_of_dvd_X_pow_sub_one hn hα hd
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  rw [← card_rootSet_eq_natDegree hs.1 hs.2, ← Set.toFinset_card]
  have : (((rootGenerator F (S.image (α ^ ·))).rootSet E).toFinset) =
      (cosetClosure (Fintype.card F) n S).image (α ^ ·) := by
    ext x
    rw [Set.mem_toFinset, rootSet_eq F hn hα hd, mem_image]
    constructor
    · rintro ⟨j, hj, h, e⟩
      exact ⟨j, (aeval_rootGenerator_image_pow_eq_zero_iff F hα S hj).mp h, e⟩
    · rintro ⟨j, h, e⟩
      have hj : j < n := lt_of_mem_cosetClosure h
      exact ⟨j, hj, (aeval_rootGenerator_image_pow_eq_zero_iff F hα S hj).mpr h, e⟩
  rw [this, card_image_of_injOn]
  intro i hi j hj h
  exact hp.pow_inj (lt_of_mem_cosetClosure hi) (lt_of_mem_cosetClosure hj) h

/-- **The dimension of a cyclic code from its root exponents** ([Roth2006], §8.3, pp. 248–249). -/
theorem finrank_cyclicCodeOfGen_rootGenerator [DecidableEq E] (hα : orderOf α = n) (S : Finset ℕ) :
    Module.finrank F (cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·)))) =
      n - #(cosetClosure (Fintype.card F) n S) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Module.finrank_zero_of_subsingleton]
  rw [finrank_cyclicCodeOfGen n _ (monic F hn hα S).ne_zero,
    natDegree_rootGenerator_image_pow F hn hα S]

omit [Fintype F] in
/-- A BCH code is the cyclic code with the root exponents `b, …, b + δ - 2`. -/
theorem bchCode_eq_cyclicCodeOfGen_image [DecidableEq E] (b δ : ℕ) :
    bchCode F n α b δ =
      cyclicCodeOfGen n (rootGenerator F (((range (δ - 1)).image (b + ·)).image (α ^ ·))) := by
  rw [image_image, bchCode, bchRoots]
  simp only [Function.comp_def]
  congr!

/-- The dimension of a BCH code from the exponents `b, …, b + δ - 2`
([Roth2006], §8.4, pp. 250–251). -/
theorem finrank_bchCode_eq_sub_card_cosetClosure (hα : orderOf α = n) (b δ : ℕ) :
    Module.finrank F (bchCode F n α b δ) =
      n - #(cosetClosure (Fintype.card F) n ((range (δ - 1)).image (b + ·))) := by
  classical
  rw [← finrank_cyclicCodeOfGen_rootGenerator F hα, bchCode_eq_cyclicCodeOfGen_image]

/-- Every cyclic code of length `n` comes from a closed set of root exponents
([Roth2006], §8.3, pp. 248–249). -/
theorem BerlekampMasseyBCHForney.IsCyclicSubmodule.exists_eq_cyclicCodeOfGen_rootGenerator
    [DecidableEq E] (hα : orderOf α = n) {C : Submodule F (Fin n → F)}
    (hc : IsCyclicSubmodule C) :
    ∃ T : Finset ℕ, cosetClosure (Fintype.card F) n T = T ∧
      C = cyclicCodeOfGen n (rootGenerator F (T.image (α ^ ·))) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨∅, by simp [cosetClosure], Subsingleton.elim _ _⟩
  obtain ⟨g, ⟨hm, hd, rfl⟩, _⟩ := (isCyclicSubmodule_iff_existsUnique_monic_gen hn C).mp hc
  have hcl : cosetClosure (Fintype.card F) n {j ∈ range n | aeval (α ^ j) g = 0} =
      {j ∈ range n | aeval (α ^ j) g = 0} := by
    ext j
    by_cases hj : j < n
    · rw [mem_cosetClosure_iff F hα _ hj, mem_filter, mem_range]
      refine ⟨fun ⟨s, hs, h⟩ => ⟨hj, ?_⟩, fun h => ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, h.2⟩, rfl⟩⟩
      exact aeval_eq_zero_of_dvd_aeval_eq_zero (h ▸ minpoly.dvd _ _ (mem_filter.mp hs).2)
        (minpoly.aeval F _)
    · exact iff_of_false (hj <| lt_of_mem_cosetClosure ·)
        fun h => hj (mem_range.mp (mem_filter.mp h).1)
  refine ⟨_, hcl, congrArg _ (eq_of_roots F hn hα hd (dvd_X_pow F hα _) hm
    (monic F hn hα _) fun j hj => ?_)⟩
  rw [aeval_rootGenerator_image_pow_eq_zero_iff F hα _ hj, hcl, mem_filter, mem_range]
  exact ⟨fun h => ⟨hj, h⟩, And.right⟩

/-- Two sets of root exponents give the same cyclic code iff they have the same closure. -/
theorem cyclicCodeOfGen_rootGenerator_eq_iff [DecidableEq E] (hα : orderOf α = n) (S T : Finset ℕ) :
    cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·))) =
        cyclicCodeOfGen n (rootGenerator F (T.image (α ^ ·))) ↔
      cosetClosure (Fintype.card F) n S = cosetClosure (Fintype.card F) n T := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (Subsingleton.elim _ _) (by ext j; simp [cosetClosure])
  have hS := monic F hn hα S
  have hT := monic F hn hα T
  constructor
  · intro h
    have hg := ((isCyclicSubmodule_iff_existsUnique_monic_gen hn _).mp
        (isCyclicSubmodule_cyclicCodeOfGen (dvd_X_pow F hα S))).unique
        ⟨hS, dvd_X_pow F hα S, rfl⟩ ⟨hT, dvd_X_pow F hα T, h⟩
    ext j
    by_cases hj : j < n
    · rw [← aeval_rootGenerator_image_pow_eq_zero_iff F hα S hj, hg,
        aeval_rootGenerator_image_pow_eq_zero_iff F hα T hj]
    · exact iff_of_false (hj <| lt_of_mem_cosetClosure ·) (hj <| lt_of_mem_cosetClosure ·)
  · intro h
    refine congrArg _ (eq_of_roots F hn hα (dvd_X_pow F hα S) (dvd_X_pow F hα T) hS hT
      fun j hj => ?_)
    rw [aeval_rootGenerator_image_pow_eq_zero_iff F hα S hj, h,
      aeval_rootGenerator_image_pow_eq_zero_iff F hα T hj]

/-- **The number of cyclic codes of each dimension.** Let `R` have one exponent from each cyclotomic
coset modulo `n`. The cyclic codes of length `n` and dimension `k` correspond to the subsets of `R`
whose cosets have `n - k` elements together. [Roth2006] asks for such counts in Problems 8.7
and 8.16. -/
theorem ncard_isCyclicSubmodule_finrank_eq (hq : (Fintype.card F).Coprime n)
    {R : Finset ℕ} (hR : ∀ j < n, ∃ r ∈ R, j ∈ cosetClosure (Fintype.card F) n {r})
    (hR' : ∀ r ∈ R, r < n ∧ ∀ s ∈ R, r ∈ cosetClosure (Fintype.card F) n {s} → s = r) (k : ℕ) :
    {C : Submodule F (Fin n → F) | IsCyclicSubmodule C ∧ Module.finrank F C = k}.ncard =
      #{T ∈ R.powerset | #(cosetClosure (Fintype.card F) n T) + k = n} := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero fun h =>
    Fintype.one_lt_card.ne' (Nat.coprime_zero_right _ |>.mp (h ▸ hq))
  obtain ⟨α, hα⟩ : ∃ α : AlgebraicClosure F, orderOf α = n := by
    have : NeZero (n : F) := ⟨fun h => by
      obtain ⟨p, hp⟩ := CharP.exists F
      have hpp := CharP.char_is_prime F p
      have h1 := (CharP.cast_eq_zero_iff F p n).mp h
      have h2 := (CharP.cast_eq_zero_iff F p _).mp (Nat.cast_card_eq_zero F)
      exact Nat.not_coprime_of_dvd_of_dvd hpp.one_lt h2 h1 hq⟩
    have : NeZero (n : AlgebraicClosure F) :=
      ⟨by simpa using (algebraMap F (AlgebraicClosure F)).injective.ne (NeZero.ne (n : F))⟩
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) n
    exact ⟨ζ, h.eq_orderOf.symm⟩
  have hmem {T : Finset ℕ} (hT : T ⊆ R) {r : ℕ} (hr : r ∈ R) :
      r ∈ cosetClosure (Fintype.card F) n T ↔ r ∈ T := by
    rw [mem_cosetClosure_iff F hα T (hR' r hr).1]
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => ⟨r, h, rfl⟩⟩
    rwa [← (hR' r hr).2 s (hT hs) ((mem_cosetClosure_iff F hα _ (hR' r hr).1).mpr
      ⟨s, mem_singleton_self s, h⟩)]
  rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image
    (f := fun T : Finset ℕ => cyclicCodeOfGen n (rootGenerator F (T.image (α ^ ·))))]
  · congr 1
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_powerset]
    constructor
    · rintro ⟨hc, hk⟩
      obtain ⟨T, hT, rfl⟩ := hc.exists_eq_cyclicCodeOfGen_rootGenerator F hα
      have hcl : cosetClosure (Fintype.card F) n {r ∈ R | r ∈ T} = T := by
        refine Subset.antisymm ((cosetClosure_mono fun _ h => (mem_filter.mp h).2).trans hT.subset)
          fun j hj => ?_
        have hjn := lt_of_mem_cosetClosure (hT.symm ▸ hj)
        obtain ⟨r, hr, h⟩ := hR j hjn
        rw [mem_cosetClosure_iff F hα _ hjn] at h ⊢
        simp only [mem_singleton, exists_eq_left] at h
        refine ⟨r, mem_filter.mpr ⟨hr, ?_⟩, h⟩
        rw [← hT, mem_cosetClosure_iff F hα _ (hR' _ hr).1]
        exact ⟨j, hj, h.symm⟩
      refine ⟨_, ⟨filter_subset _ _, ?_⟩,
        (cyclicCodeOfGen_rootGenerator_eq_iff F hα _ _).mpr (hcl.trans hT.symm)⟩
      rw [finrank_cyclicCodeOfGen_rootGenerator F hα, hT] at hk
      have := card_le_card fun j (hj : j ∈ T) =>
        mem_range.mpr (lt_of_mem_cosetClosure (hT.symm ▸ hj))
      rw [card_range] at this
      rw [hcl]
      omega
    · rintro ⟨T, ⟨_, hT⟩, rfl⟩
      refine ⟨isCyclicSubmodule_cyclicCodeOfGen (dvd_X_pow F hα T), ?_⟩
      rw [finrank_cyclicCodeOfGen_rootGenerator F hα]
      omega
  · intro T hT U hU h
    rw [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hT hU
    have h := (cyclicCodeOfGen_rootGenerator_eq_iff F hα T U).mp h
    ext r
    by_cases hr : r ∈ R
    · rw [← hmem hT.1 hr, h, hmem hU.1 hr]
    · exact iff_of_false (fun h => hr (hT.1 h)) fun h => hr (hU.1 h)

/-- The BCH bound ([Roth2006], Proposition 8.7, p. 253) for an arithmetic progression of exponents
in the closure. -/
theorem le_minDist_cyclicCodeOfGen_rootGenerator [DecidableEq F] [DecidableEq E]
    (hα : orderOf α = n) (S : Finset ℕ) (b : ℕ) {a δ : ℕ} (ha : a.Coprime n)
    (h : ∀ j < δ - 1, (b + j * a) % n ∈ cosetClosure (Fintype.card F) n S) :
    (δ : ℕ∞) ≤ minDist (cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·))) :
      Set (Fin n → F)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_minDist_iff.mpr fun c _ d _ h => absurd (Subsingleton.elim c d) h
  refine le_minDist_cyclicCodeOfGen (algebraMap F E) hα _ b a δ ha fun j hj => ?_
  rw [← aeval_def, ← pow_mod_orderOf, hα,
    aeval_rootGenerator_image_pow_eq_zero_iff F hα S (Nat.mod_lt _ hn)]
  exact h j hj

omit [Fintype F] in
/-- A word is in the code iff its syndromes at the prescribed roots vanish. -/
theorem mem_cyclicCodeOfGen_rootGenerator_iff [DecidableEq E] (S : Finset ℕ) (c : Fin n → F) :
    c ∈ cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·))) ↔
      ∀ s ∈ S, ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 := by
  rw [mem_cyclicCodeOfGen_iff, rootGenerator_dvd_iff]
  simp [wordToPolyF, aeval_def, eval₂_monomial]

variable {F} in
/-- The words of a cyclic code vanish at each power of `α` with exponent in the closure. -/
theorem sum_mul_pow_eq_zero_of_mem_cosetClosure [DecidableEq E] (hα : α ^ n = 1) {S : Finset ℕ}
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·)))) {s : ℕ}
    (hs : s ∈ cosetClosure (Fintype.card F) n S) :
    ∑ i, algebraMap F E (c i) * (α ^ s) ^ i.val = 0 := by
  obtain ⟨s₀, hs₀, i, -, rfl⟩ := mem_cosetClosure.mp hs
  have h0 := (mem_cyclicCodeOfGen_rootGenerator_iff F S c).mp hc s₀ hs₀
  have h := Cslib.eval₂_pow_card_pow_eq_zero (algebraMap F E) (g := wordToPolyF c) (β := α ^ s₀)
    (by simpa [wordToPolyF, eval₂_finsetSum, eval₂_monomial] using h0) i
  rw [← pow_eq_pow_mod _ hα, pow_mul]
  simpa [wordToPolyF, eval₂_finsetSum, eval₂_monomial] using h

omit [Fintype F] in
/-- The intersection of two cyclic codes has both sets of roots. -/
theorem cyclicCodeOfGen_rootGenerator_inf [DecidableEq E] (S T : Finset ℕ) :
    cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·))) ⊓
        cyclicCodeOfGen n (rootGenerator F (T.image (α ^ ·))) =
      cyclicCodeOfGen n (rootGenerator F ((S ∪ T).image (α ^ ·))) := by
  ext c
  simp only [Submodule.mem_inf, mem_cyclicCodeOfGen_rootGenerator_iff, mem_union, or_imp,
    forall_and]

omit [Fintype F] in
/-- Reversing the words of a cyclic code negates the root exponents
([Roth2006], Problems 8.10 and 8.17). -/
theorem comp_rev_mem_cyclicCodeOfGen_rootGenerator_iff [DecidableEq E] (hα : α ^ n = 1)
    (S : Finset ℕ) (c : Fin n → F) :
    c ∘ Fin.rev ∈ cyclicCodeOfGen n (rootGenerator F (S.image (α ^ ·))) ↔
      c ∈ cyclicCodeOfGen n (rootGenerator F ((S.image fun s => n - s % n).image (α ^ ·))) := by
  simp only [mem_cyclicCodeOfGen_rootGenerator_iff, forall_mem_image]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hα0 : α ≠ 0 := by rintro rfl; simp [hn.ne'] at hα
  refine forall₂_congr fun s _ => ?_
  have hx : α ^ s * α ^ (n - s % n) = 1 := by
    rw [pow_eq_pow_mod s hα, ← pow_add, Nat.add_sub_cancel' (Nat.mod_lt _ hn).le, hα]
  have key : ∑ i, algebraMap F E ((c ∘ Fin.rev) i) * (α ^ s) ^ i.val =
      (α ^ s) ^ (n - 1) * ∑ i, algebraMap F E (c i) * (α ^ (n - s % n)) ^ i.val := by
    rw [← Equiv.sum_comp Fin.revPerm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : n - 1 = (Fin.rev i).val + i.val := by rw [Fin.val_rev]; omega
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [hi, pow_add, mul_left_comm, mul_assoc ((α ^ s) ^ _), ← mul_pow, hx, one_pow, mul_one]
  rw [key, mul_eq_zero, or_iff_right (pow_ne_zero _ (pow_ne_zero _ hα0))]

end Cslib.Code
