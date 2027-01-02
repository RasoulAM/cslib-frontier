/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.Code.LinearWords
public import CslibFrontier.Foundations.Data.Code.RandomKernels
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Code.SystematicParityCheckEnsemble
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Toeplitz search for generator and parity-check matrices

[GuruswamiRudraSudan2025, Exercises 4.6 and 4.7]. The machine enumerates
diagonal strings and checks the resulting matrices on all input words. In
generator mode it rules out light images of nonzero inputs. In parity-check
mode it writes the variable block T of the systematic matrix [T | I].
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Matrix Finset

variable {F X : Type} [Field F] [Fintype F] [DecidableEq F] {k n r : ℕ} {e : X ↪ List Bool}

private def width (full : Bool) (n k : ℕ) : ℕ :=
  if full then n*k else n+k-1

private def expand (full : Bool) (n k : ℕ) (a : List F) : List (List F) :=
  (List.range n).map fun i =>
    (List.range k).map fun j => a.getD (if full then j + k * i else i + (k - 1 - j)) 0

omit [Fintype F] [DecidableEq F] in
private theorem expand_eq (a : Fin (n + k - 1) → F) :
    expand false n k (List.ofFn a) = matrixWords (toeplitz a : Matrix (Fin n) (Fin k) F) := by
  rw [expand, List.map_range_eq_ofFn, matrixWords]
  congr 1
  funext i
  rw [List.map_range_eq_ofFn]
  congr 1
  funext j
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.getD_ofFn_of_lt _ (by omega)]
  rfl

omit [DecidableEq F] in
private theorem expand_poly (full : Bool) {n k : X → ℕ} {a : X → List F}
    (hn : ComputableInPolyTime n e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e (encList (encFinite F))) :
    ComputableInPolyTime (fun p => expand full (n p) (k p) (a p)) e (encCodeRows F) := by
  refine mapWithInput (unary_range' hn) ?_
  have hi := fst e encUnary
  refine mapWithInput (unary_range' (hk.comp hi)) ?_
  have hj := fst (encProd e encUnary) encUnary
  have hcol := hk.comp (hi.comp hj)
  refine listGetDWithInput (ha.comp (hi.comp hj)) ?_ 0
  cases full
  · exact unary_add.comp (hj.snd'.prod
      (unary_sub.comp ((unary_sub.comp (hcol.prod (const 1))).prod (snd _ _))))
  · exact unary_add.comp ((snd _ _).prod (unary_mul.comp (hcol.prod hj.snd')))

private def passes (check : Bool) (r : ℕ) (xs M : List (List F)) : Bool :=
  xs.all fun x => if decide (0 < wordWeight x) then
    if check then
      decide (r < wordWeight x + imageWeight M x)
    else decide (r < imageWeight M x)
  else true

private theorem passes_poly (check : Bool) {d : X → ℕ} {xs M : X → List (List F)}
    (hr : ComputableInPolyTime d e encUnary)
    (hx : ComputableInPolyTime xs e (encCodeRows F))
    (hM : ComputableInPolyTime M e (encCodeRows F)) :
    ComputableInPolyTime (fun p => passes check (d p) (xs p) (M p)) e encBool := by
  have hp := fst e (encList (encFinite F))
  have hw := wordWeight_polyTime (snd e (encList (encFinite F)))
  have hi := imageWeight_polyTime (hM.comp hp) (snd _ _)
  have hd := hr.comp hp
  cases check
  · simp only [passes, Bool.false_eq_true, ↓reduceIte]
    exact allWithInput hx (ComputableInPolyTime.ite (unary_lt' (const 0) hw)
      (unary_lt' hd hi) (const true))
  · simp only [passes, ↓reduceIte]
    exact allWithInput hx (ComputableInPolyTime.ite (unary_lt' (const 0) hw)
      (unary_lt' hd (unary_add.comp (hw.prod hi))) (const true))

private def candidates (full check : Bool) (n k r : ℕ) (xs as : List (List F)) :=
  (as.map (expand full n k)).filter (passes check r xs)

private noncomputable def search (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (full check : Bool) (n k r : ℕ) : List (List F) :=
  (candidates full check n k r (wordTable F k) (wordTable F (width full n k))).headD []

private theorem search_time (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (full check : Bool) :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p => search F full check p.height p.width p.threshold) encCodeSearch (encCodeRows F)
      (fun p => C * 2 ^ (D * (width full p.height p.width + p.width)) *
        ((encCodeSearch p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * (width full p.height p.width + p.width)) *
        ((encCodeSearch p).length + 1) ^ D) := by
  have hwidth : ComputableInPolyTime (fun p => width full p.height p.width)
      encCodeSearch encUnary := by
    have hu := encCodeSearch_height_polyTime id'
    have hv := (encCodeSearch_width_polyTime id')
    cases full
    · exact unary_sub.comp ((unary_add.comp (hu.prod hv)).prod (const 1))
    · exact unary_mul.comp (hu.prod hv)
  have hp := fst encCodeSearch encUnary
  have hpad := snd encCodeSearch encUnary
  have hn := encCodeSearch_height_polyTime hp
  have hk := encCodeSearch_width_polyTime hp
  have hr := encCodeSearch_threshold_polyTime hp
  have hw := unary_add.comp ((hwidth.comp hp).prod hk)
  have hi := unary_min.comp (hw.prod (unary_log_two.comp hpad))
  have hb : PolyBounded (fun p => (encProd encCodeSearch encUnary p).length)
      (fun p => 2 ^ min (width full p.1.height p.1.width + p.1.width) (Nat.log 2 p.2)) := by
    refine (hpad.polyBounded.add (.const 1)).mono fun p => ?_
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ?_
    by_cases h : p.2 = 0
    · simp [h]
    exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ _)
  have hxs := wordTable_polyTime F (unary_min.comp (hk.prod hi))
    (hb.mono fun _ => Nat.pow_le_pow_right (by decide) (min_le_right _ _))
  have ha := wordTable_polyTime F (unary_min.comp ((hwidth.comp hp).prod hi))
    (hb.mono fun _ => Nat.pow_le_pow_right (by decide) (min_le_right _ _))
  have hl := mapWithInput (f := fun p a => expand full p.1.height p.1.width a) ha
    (expand_poly full (hn.comp (fst _ _)) (hk.comp (fst _ _)) (snd _ _))
  have hgood := filterWithInput (test := fun p => passes check p.1.threshold
      (wordTable F (min p.1.width (min (width full p.1.height p.1.width + p.1.width)
        (Nat.log 2 p.2))))) hl
    (passes_poly check (hr.comp (fst _ _)) (hxs.comp (fst _ _)) (snd _ _))
  have ht := (headD (encA := encCodeRows F) []).comp hgood
  have hdim := unary_add.comp (hwidth.prod
    (encCodeSearch_width_polyTime id'))
  simpa only [Function.comp_def, Nat.log_pow (by decide : 1 < 2), min_self,
    min_eq_left (Nat.le_add_left _ _), min_eq_left (Nat.le_add_right _ _), search, candidates] using
    ht.exists_computableInO_pad hdim

private theorem search_spec (full check : Bool)
    (M : (Fin (width full n k) → F) → Matrix (Fin n) (Fin k) F)
    (hM : ∀ a, expand full n k (List.ofFn a) = matrixWords (M a))
    (P : Matrix (Fin n) (Fin k) F → Prop)
    (hp : ∀ G, passes check r (wordTable F k) (matrixWords G) = true ↔ P G)
    (hex : ∃ a, P (M a)) :
    ∃ G, search F full check n k r = matrixWords G ∧ P G := by
  let l := candidates full check n k r (wordTable F k) (wordTable F (width full n k))
  have hm (L : List (List F)) : L ∈ l ↔
      ∃ a, L = matrixWords (M a : Matrix (Fin n) (Fin k) F) ∧ P (M a) := by
    unfold l candidates
    rw [← map_ofFn_wordEnumeration F (width full n k), List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨⟨_, ha, rfl⟩, h⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      rw [hM] at h ⊢
      exact ⟨a, rfl, (hp _).mp h⟩
    · rintro ⟨a, rfl, h⟩
      exact ⟨⟨_, List.mem_map.mpr ⟨a, mem_wordEnumeration a, rfl⟩, hM a⟩, (hp _).mpr h⟩
  obtain ⟨a, ha⟩ := hex
  have hn := (hm _).mpr ⟨a, rfl, ha⟩
  have hh : l.headD [] ∈ l := by
    cases h : l with
    | nil => simp [h] at hn
    | cons => simp
  obtain ⟨b, he, hb⟩ := (hm _).mp hh
  exact ⟨_, he, hb⟩

omit [Field F] [DecidableEq F] in
private theorem exists_outside {m : ℕ} {p : (Fin m → F) → Prop} [DecidablePred p]
    (h : #{x | p x} < Fintype.card F ^ m) : ∃ x, ¬p x := by
  by_contra! he
  simp [he] at h

/-- Exhaustive search through all k by n generators, stored transposed. -/
noncomputable def exhaustiveGenerator (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k r : ℕ) := search F true false n k r

/-- Search only Toeplitz blocks. In parity-check mode the identity block
is implicit. An empty list is the fallback for impossible requests. -/
noncomputable def toeplitzSearch (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (check : Bool) (n k r : ℕ) := search F false check n k r

/-- Machine time for the direct exhaustive search [GuruswamiRudraSudan2025,
Exercise 4.6(i)]. The exponent n*k + k includes checking all messages. -/
theorem exhaustiveGenerator_computableInO (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p => exhaustiveGenerator F p.height p.width p.threshold) encCodeSearch (encCodeRows F)
      (fun p => C * 2 ^ (D * (p.height * p.width + p.width)) *
        ((encCodeSearch p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * (p.height * p.width + p.width)) *
        ((encCodeSearch p).length + 1) ^ D) :=
  search_time F true false

/-- Time and space for Toeplitz search are singly exponential in the sum of
the dimensions, times polynomial overhead for unary input. -/
theorem toeplitzSearch_computableInO (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (check : Bool) :
    ∃ C D : ℕ, ComputableInOWithOutput
      (fun p => toeplitzSearch F check p.height p.width p.threshold) encCodeSearch (encCodeRows F)
      (fun p => C * 2 ^ (D * (p.height + p.width - 1 + p.width)) *
        ((encCodeSearch p).length + 1) ^ D)
      (fun p => C * 2 ^ (D * (p.height + p.width - 1 + p.width)) *
        ((encCodeSearch p).length + 1) ^ D) :=
  search_time F false check

private theorem passes_generator (G : Matrix (Fin n) (Fin k) F) :
    passes false r (wordTable F k) (matrixWords G) = true ↔
      ∀ x, x ≠ 0 → r < hammingNorm (G *ᵥ x) := by
  rw [passes, ← map_ofFn_wordEnumeration]
  simp [List.all_eq_true, mem_wordEnumeration, wordWeight_ofFn, imageWeight_matrixWords,
    hammingNorm_pos_iff]
  grind

/-- The positive success probability in Theorem 4.2.1 supplies a witness for
the exhaustive search [GuruswamiRudraSudan2025, Exercise 4.6(i)]. -/
theorem exhaustiveGenerator_spec (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {δ : ℝ} (hδ : δ ∈ Set.Icc 0 (1 - 1 / (Fintype.card F : ℝ)))
    (hr : (r : ℝ) ≤ δ * n)
    (hk : (k : ℝ) ≤ n * (1 - Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F))) :
    ∃ G : Matrix (Fin n) (Fin k) F, exhaustiveGenerator F n k r = matrixWords G ∧
      ∀ x, x ≠ 0 → r < hammingNorm (G *ᵥ x) := by
  let M := fun a : Fin (n*k) → F => of fun i : Fin n => fun j : Fin k =>
    a (finProdFinEquiv (i,j))
  refine search_spec true false M ?_ _ passes_generator ?_
  · intro a
    rw [expand, List.map_range_eq_ofFn, matrixWords]
    congr 1
    funext i
    rw [List.map_range_eq_ofFn]
    congr 1
    funext j
    exact List.getD_ofFn a (finProdFinEquiv (i,j)) 0
  · have h := one_sub_rpow_lt_card_filter_le_hammingDist F (d := r+1) (t := 0)
      hδ hr (by simpa using hk) (k := k)
    simp only [neg_zero, Real.rpow_zero, sub_self] at h
    have hp := (div_pos_iff_of_pos_right (by positivity)).mp h
    obtain ⟨G, hG⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
    refine ⟨fun l => G (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l).1, ?_⟩
    intro x hx
    have he := (mem_filter.mp hG).2 x 0 hx
    rw [zero_vecMul, hammingDist_zero_right, ← transpose_transpose G, vecMul_transpose] at he
    simpa [M] using! he

/-- The returned matrix has k independent columns, and every nonzero
combination has weight above r [GuruswamiRudraSudan2025, Exercise 4.6]. -/
theorem toeplitzSearch_generator (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (h : Fintype.card F ^ k * (∑ i ∈ range (r + 1), n.choose i * (Fintype.card F - 1) ^ i)
      ≤ Fintype.card F ^ n) :
    ∃ G : Matrix (Fin n) (Fin k) F, toeplitzSearch F false n k r = matrixWords G ∧
      ∀ x, x ≠ 0 → r < hammingNorm (G *ᵥ x) := by
  refine search_spec false false toeplitz expand_eq _ passes_generator ?_
  · have hb := card_bad_toeplitz_lt (k := k) (t := 0) F h
    rw [pow_zero, mul_one] at hb
    simpa only [not_exists, not_and, not_le] using! exists_outside hb

/-- Systematic output for [GuruswamiRudraSudan2025, Exercise 4.7]. The machine
returns the k-column block T. The remaining n columns are the identity, so
the code has length k+n and dimension exactly k. -/
theorem toeplitzSearch_parityCheck (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (h : (∑ i ∈ range (r + 1), (k + n).choose i * (Fintype.card F - 1) ^ i)
      ≤ Fintype.card F ^ n) :
    ∃ T : Matrix (Fin n) (Fin k) F, toeplitzSearch F true n k r = matrixWords T ∧
      let C := parityCheckCode (T.fromCols (1 : Matrix (Fin n) (Fin n) F))
      Module.finrank F C = k ∧ (r : ℕ∞) < minDist (C : Set (Fin k ⊕ Fin n → F)) := by
  have hp (G : Matrix (Fin n) (Fin k) F) :
      passes true r (wordTable F k) (matrixWords G) = true ↔
        ∀ x, x ≠ 0 → r < hammingNorm x + hammingNorm (G *ᵥ x) := by
    rw [passes, ← map_ofFn_wordEnumeration]
    simp [List.all_eq_true, mem_wordEnumeration, wordWeight_ofFn, imageWeight_matrixWords,
      hammingNorm_pos_iff]
    grind
  obtain ⟨T, ht, hw⟩ :=
    search_spec false true toeplitz expand_eq _ hp (exists_toeplitz_weight_add F h)
  refine ⟨T, ht, finrank_parityCheckCode_systematic _, ?_⟩
  rw [lt_minDist_parityCheckCode_iff]
  intro x hx hx'
  rw [fromCols_mulVec, one_mulVec, ← eq_neg_iff_add_eq_zero] at hx'
  have hu : x ∘ Sum.inl ≠ 0 := by
    intro he
    rw [he, mulVec_zero, eq_comm, neg_eq_zero] at hx'
    apply hx
    funext i
    cases i with
    | inl j => exact congrFun he j
    | inr j => exact congrFun hx' j
  have hb := hw _ hu
  rw [hx'] at hb
  rw [hammingNorm_sum_type]
  simpa only [hammingNorm, Pi.neg_apply, neg_ne_zero, Function.comp_apply] using hb

end Cslib.Code
