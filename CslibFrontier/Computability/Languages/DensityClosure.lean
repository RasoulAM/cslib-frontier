/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.DensityCharacterization
public import CslibFrontier.Computability.Languages.RegularFactors
public import CslibFrontier.Computability.Languages.PrefixFractional
public import Cslib.Computability.Languages.LanguageHom

/-!
# Densities under operations on regular languages

Theorem 3.8 [Yu1997, §3.5, p. 81] lists how the order of the density of regular languages behaves
under operations. Let `L₁` and `L₂` have densities `Θ(nᵏ)` and `Θ(nˡ)`. The prefixes, the infixes
and the suffixes of `L₁` have density `Θ(nᵏ)` (parts (a)–(c)); `L₁ ∪ L₂` has density
`Θ(n^max(k,l))` (d); `L₁ ∩ L₂` has density `O(n^min(k,l))` (e); `L₁ L₂` has density `O(n^(k+l))`
(f); and a morphic image of `L₁` has density `O(nᵏ)` (g). Part (f) is misprinted: `a*` and `b*`
have density `Θ(1)` but `a* b*` has density `n + 1`, so the bound proved here is `O(n^(k+l+1))`.
For part (h), on `(1/m)(L₁) = {x₁ | x₁ ⋯ x_m ∈ L₁, |x₁| = ⋯ = |x_m|}`, the upper bound `O(nᵏ)`
is proved. The lower bound `Ω(nᵏ)` is false when `Θ` is read with its lower bound holding
infinitely often (as Theorem 3.10 must be read): `(1/2)(a (aa)*)` is empty. With `Θ` read at every
large length, it is proved here for every `k`.

Each `Θ` statement is split into its two halves. For (a)–(c) the upper bound needs regularity and
Theorem 3.6, as in the chapter's proof of (a): the prefixes (suffixes) of `x y₁* z₁ ⋯ y_m* z_m` lie
in a finite union of such languages with at most `m` stars. The lower bound holds at every length
because `L₁` is contained in its prefixes, infixes and suffixes. Parts (d)–(f) hold for all
languages over a finite alphabet, and so does the upper bound in (h); (g) holds for regular `L₁`,
again through Theorem 3.6.

The lower bound in (h) uses a decomposition of `L₁` into unambiguous members
`x y₁* z₁ ⋯ y_s* z_s y* z`, in which each word determines its exponents. If `L₁` has `Ω(nᵏ)` words
of length `m n`, a member with at least `k + 1` stars has a word of length `m n`. Changing the first
`s` exponents by multiples of `|y|` and compensating with the exponent of `y` gives `Ω(nˢ)` words of
length `m n` in which the part before `y*` ends by position `n`. Such words are determined by
their prefixes of length `n`, which lie in `(1/m)(L₁)`.

## Main results

* `Cslib.ForMathlib.Language.density_prefixes_of_isRegular`,
  `Cslib.ForMathlib.Language.density_suffixes_of_isRegular`,
  `Cslib.ForMathlib.Language.density_infixes_of_isRegular`: Theorem 3.8 (a)–(c).
* `Cslib.ForMathlib.Language.density_add`: Theorem 3.8 (d).
* `Cslib.ForMathlib.Language.density_inf_le`: Theorem 3.8 (e).
* `Cslib.ForMathlib.Language.density_mul_le_pow`: Theorem 3.8 (f), with the exponent `k + l + 1`;
  `Cslib.ForMathlib.Language.exists_isRegular_density_eq_one_add_one_le_density_mul` shows that
  the printed `O(n^(k+l))` is false.
* `Cslib.ForMathlib.Language.IsRegular.exists_density_image_le`: Theorem 3.8 (g).
* `Cslib.ForMathlib.Language.density_fractionalPart_le`: the upper bound of Theorem 3.8 (h).
* `Cslib.ForMathlib.Language.exists_isRegular_density_odd_eq_one_fractionalPart_eq_zero`: the
  lower bound of Theorem 3.8 (h) fails under the infinitely-often reading of `Θ`.
* `Cslib.ForMathlib.Language.pow_le_density_fractionalPart`: the lower bound of Theorem 3.8 (h)
  under the strict reading; `Cslib.ForMathlib.Language.one_le_density_fractionalPart` is the case
  `k = 0` for all languages.

## References

* [S. Yu, *Regular Languages*][Yu1997]
-/

public section

open scoped Computability

namespace Cslib.ForMathlib.Language

open Cslib.Combinatorics.Words Finset

variable {α : Type*}

/-! ### Prefixes and suffixes of star chains -/

/-- The chains `(x.drop i, l)`, or `(x.take i, [])` when `take` is set. -/
private def cuts (take : Bool) (x : List α) (l : List (List α × List α)) :
    List (List α × List (List α × List α)) :=
  (List.range (x.length + 1)).map fun i => if take then (x.take i, []) else (x.drop i, l)

private theorem mem_cuts {take : Bool} {x : List α} {l : List (List α × List α)} {i : ℕ}
    (hi : i ≤ x.length) :
    (if take then (x.take i, []) else (x.drop i, l)) ∈ cuts take x l :=
  List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩

private theorem length_le_of_mem_cuts {take : Bool} {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ cuts take x l) : q.2.length ≤ l.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  cases take <;> simp

/-- Chains covering the prefixes of the words of `x y₁* z₁ ⋯ y_m* z_m`. -/
private def prefChains : List α → List (List α × List α) → List (List α × List (List α × List α))
  | x, [] => cuts true x []
  | x, (y, z) :: l => cuts true x [] ++ (List.range y.length).map (fun j => (x, [(y, y.take j)])) ++
      (prefChains z l).map fun q => (x, (y, q.1) :: q.2)

/-- Chains covering the suffixes of the words of `x y₁* z₁ ⋯ y_m* z_m`. -/
private def sufChains : List α → List (List α × List α) → List (List α × List (List α × List α))
  | x, [] => cuts false x []
  | x, (y, z) :: l => cuts false x ((y, z) :: l) ++ cuts false y ((y, z) :: l) ++ sufChains z l

private theorem length_le_of_mem_prefChains {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ prefChains x l) : q.2.length ≤ l.length := by
  induction l generalizing x q with
  | nil => exact length_le_of_mem_cuts hq
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [prefChains, List.mem_append, List.mem_map] at hq
    rcases hq with (hq | ⟨j, -, rfl⟩) | ⟨q', hq', rfl⟩
    · exact (length_le_of_mem_cuts hq).trans (Nat.zero_le _)
    · simp
    · simpa using ih hq'

private theorem length_le_of_mem_sufChains {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ sufChains x l) : q.2.length ≤ l.length := by
  induction l generalizing x q with
  | nil => exact length_le_of_mem_cuts hq
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [sufChains, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact length_le_of_mem_cuts hq
    · exact length_le_of_mem_cuts hq
    · exact (ih hq).trans (Nat.le_succ _)

private theorem mem_starChain_nil {x w : List α} : w ∈ starChain x [] ↔ w = x := Iff.rfl

private theorem exists_mem_cuts_take {w a : List α} :
    ∃ q ∈ cuts true (w ++ a) [], w ∈ starChain q.1 q.2 :=
  ⟨_, mem_cuts (take := true) (i := w.length) (by simp), by simp [mem_starChain_nil]⟩

private theorem exists_mem_prefChains {x w r : List α} {l : List (List α × List α)}
    (h : w ++ r ∈ starChain x l) : ∃ q ∈ prefChains x l, w ∈ starChain q.1 q.2 := by
  induction l generalizing x w r with
  | nil => exact (mem_starChain_nil.1 h) ▸ exists_mem_cuts_take
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    obtain ⟨e, v, hv, he⟩ := mem_starChain_cons.1 h
    rw [List.append_assoc, List.append_eq_append_iff] at he
    simp only [prefChains, List.mem_append, List.mem_map, List.mem_range]
    rcases he with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
    · obtain ⟨q, hq, hw⟩ := exists_mem_cuts_take (w := w) (a := a)
      exact ⟨q, .inl (.inl hq), hw⟩
    rcases prefix_wordPow_append_cases hc.symm with ⟨e', j, hj, rfl⟩ | ⟨v', rfl, rfl⟩
    · exact ⟨_, .inl (.inr ⟨j, hj, rfl⟩),
        mem_starChain_cons.2 ⟨e', _, rfl, by simp [List.append_assoc]⟩⟩
    · obtain ⟨q, hq, hw⟩ := ih hv
      exact ⟨_, .inr ⟨q, hq, rfl⟩, mem_starChain_cons.2 ⟨e, _, hw, by simp [List.append_assoc]⟩⟩

private theorem exists_mem_sufChains {x w r : List α} {l : List (List α × List α)}
    (h : r ++ w ∈ starChain x l) : ∃ q ∈ sufChains x l, w ∈ starChain q.1 q.2 := by
  induction l generalizing x w r with
  | nil =>
    obtain rfl := mem_starChain_nil.1 h
    exact ⟨_, mem_cuts (take := false) (i := r.length) (by simp), by simp [mem_starChain_nil]⟩
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    obtain ⟨e, v, hv, he⟩ := mem_starChain_cons.1 h
    rw [List.append_assoc, List.append_eq_append_iff] at he
    simp only [sufChains, List.mem_append]
    rcases he with ⟨a, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · refine ⟨_, .inl (.inl (mem_cuts (take := false) (i := r.length) (by simp))), ?_⟩
      exact mem_starChain_cons.2 ⟨e, v, hv, by simp [List.append_assoc]⟩
    rcases suffix_wordPow_append_cases hc.symm with ⟨e', j, hj, rfl⟩ | ⟨v', rfl⟩
    · exact ⟨_, .inl (.inr (mem_cuts (take := false) hj)), mem_starChain_cons.2 ⟨e', v, hv, rfl⟩⟩
    · obtain ⟨q, hq, hw⟩ := ih hv
      exact ⟨q, .inr hq, hw⟩

/-! ### Covers by finitely many star chains -/

/-- `L` lies in a finite union of languages `x y₁* z₁ ⋯ y_j* z_j` with `j ≤ m`. -/
private def Covered (m : ℕ) (L : _root_.Language α) : Prop :=
  ∃ S : List (List α × List (List α × List α)), (∀ p ∈ S, p.2.length ≤ m) ∧
    ∀ w ∈ L, ∃ p ∈ S, w ∈ starChain p.1 p.2

private theorem exists_density_le_of_covered {k : ℕ} {L : _root_.Language α}
    (h : Covered (k + 1) L) : ∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.length, fun n => ?_⟩
  have hfin : {w | w ∈ ⨆ i : Fin S.length, starChain S[i].1 S[i].2 ∧ w.length = n}.Finite :=
    (Set.finite_iUnion fun i : Fin S.length => finite_setOf_mem_starChain S[i].1 S[i].2 n).subset
      fun w hw => by
        obtain ⟨i, hi⟩ := _root_.Language.mem_iSup.1 hw.1
        exact Set.mem_iUnion.2 ⟨i, hi, hw.2⟩
  refine (Set.ncard_le_ncard (fun w hw => ?_) hfin).trans ?_
  · obtain ⟨p, hp, hwp⟩ := hL w hw.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨_root_.Language.mem_iSup.2 ⟨⟨i, hi⟩, hwp⟩, hw.2⟩
  · simpa [density] using density_iSup_starChain_le (fun i : Fin S.length => S[i].1)
      (fun i => S[i].2) (fun i => hS _ (List.getElem_mem i.isLt)) n

private theorem covered_of_density_le [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) : Covered (k + 1) L := by
  obtain ⟨N, x, l, hl, rfl⟩ := (IsRegular.exists_density_le_iff hL k).1 ⟨C, hC⟩
  refine ⟨(List.finRange N).map fun i => (x i, l i), ?_, fun w hw => ?_⟩
  · simp only [List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨i, rfl⟩
    exact (hl i).le
  · obtain ⟨i, hi⟩ := _root_.Language.mem_iSup.1 hw
    exact ⟨(x i, l i), List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩

private theorem Covered.prefixes {m : ℕ} {L : _root_.Language α} (h : Covered m L) :
    Covered m (prefixes L) := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.flatMap fun p => prefChains p.1 p.2, fun q hq => ?_, fun w hw => ?_⟩
  · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact (length_le_of_mem_prefChains hq).trans (hS p hp)
  · obtain ⟨r, hr⟩ := mem_prefixes.1 hw
    obtain ⟨p, hp, hwr⟩ := hL _ hr
    obtain ⟨q, hq, hwq⟩ := exists_mem_prefChains hwr
    exact ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hwq⟩

private theorem Covered.suffixes {m : ℕ} {L : _root_.Language α} (h : Covered m L) :
    Covered m (suffixes L) := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.flatMap fun p => sufChains p.1 p.2, fun q hq => ?_, fun w hw => ?_⟩
  · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact (length_le_of_mem_sufChains hq).trans (hS p hp)
  · obtain ⟨r, hr⟩ := mem_suffixes.1 hw
    obtain ⟨p, hp, hwr⟩ := hL _ hr
    obtain ⟨q, hq, hwq⟩ := exists_mem_sufChains hwr
    exact ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hwq⟩

/-! ### Theorem 3.8 (a)–(c) -/

/-- Over a finite alphabet, a language has at most the density of any language containing it. -/
theorem density_mono [Finite α] {A B : _root_.Language α} (h : A ≤ B) (n : ℕ) :
    density A n ≤ density B n :=
  Set.ncard_le_ncard (fun _ hw => ⟨h hw.1, hw.2⟩) (finite_setOf_mem_length_eq B n)

/-- Over a finite alphabet, a letter map does not increase the density. -/
theorem density_map_le {β : Type*} [Finite α] (f : α → β) (L : _root_.Language α) (n : ℕ) :
    density (_root_.Language.map f L) n ≤ density L n := by
  refine (Set.ncard_le_ncard (t := List.map f '' {w | w ∈ L ∧ w.length = n}) ?_
    ((finite_setOf_mem_length_eq L n).image _)).trans
    (Set.ncard_image_le (finite_setOf_mem_length_eq L n))
  rintro _ ⟨⟨u, hu, rfl⟩, hn⟩
  exact ⟨u, ⟨hu, by simpa using hn⟩, rfl⟩

/-- **Theorem 3.8 (a)** [Yu1997, §3.5, p. 81]: the prefixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_prefixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (prefixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (prefixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).prefixes,
    density_mono fun w (hw : w ∈ L) => mem_prefixes.2 ⟨[], by simpa using hw⟩⟩

/-- **Theorem 3.8 (c)** [Yu1997, §3.5, p. 81]: the suffixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_suffixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (suffixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (suffixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).suffixes,
    density_mono fun _ hw => mem_suffixes.2 ⟨[], hw⟩⟩

/-- **Theorem 3.8 (b)** [Yu1997, §3.5, p. 81]: the infixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_infixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (infixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (infixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).prefixes.suffixes,
    density_mono fun w (hw : w ∈ L) => mem_infixes.2 ⟨[], [], by simpa using hw⟩⟩

/-! ### Theorem 3.8 (d)–(g) -/

/-- **Theorem 3.8 (d)** [Yu1997, §3.5, p. 81]: the density of a union is at most the sum of the
densities and, over a finite alphabet, at least each of them. -/
theorem density_add [Finite α] (A B : _root_.Language α) (n : ℕ) :
    density (A + B) n ≤ density A n + density B n ∧
      max (density A n) (density B n) ≤ density (A + B) n := by
  refine ⟨(Set.ncard_le_ncard (fun w hw => ?_) ((finite_setOf_mem_length_eq A n).union
    (finite_setOf_mem_length_eq B n))).trans (Set.ncard_union_le _ _),
    max_le (density_mono (fun w hw => ?_) n) (density_mono (fun w hw => ?_) n)⟩
  · rcases (_root_.Language.mem_add _ _ _).1 hw.1 with h | h
    exacts [.inl ⟨h, hw.2⟩, .inr ⟨h, hw.2⟩]
  · exact (_root_.Language.mem_add _ _ _).2 (.inl hw)
  · exact (_root_.Language.mem_add _ _ _).2 (.inr hw)

/-- **Theorem 3.8 (e)** [Yu1997, §3.5, p. 81]: over a finite alphabet, the density of an
intersection is at most each of the densities. -/
theorem density_inf_le [Finite α] (A B : _root_.Language α) (n : ℕ) :
    density (A ⊓ B) n ≤ min (density A n) (density B n) :=
  le_min (density_mono inf_le_left n) (density_mono inf_le_right n)

/-- **Theorem 3.8 (f), corrected** [Yu1997, §3.5, p. 81]: over a finite alphabet, the
concatenation of languages of densities `O(nᵏ)` and `O(nˡ)` has density `O(n^(k+l+1))`. The
chapter prints `O(n^(k+l))`, which is false by
`exists_isRegular_density_eq_one_add_one_le_density_mul`. -/
theorem density_mul_le_pow [Finite α] {A B : _root_.Language α} {k l C D : ℕ}
    (hA : ∀ n, density A n ≤ C * (n + 1) ^ k) (hB : ∀ n, density B n ≤ D * (n + 1) ^ l)
    (n : ℕ) : density (A * B) n ≤ C * D * (n + 1) ^ (k + l + 1) := by
  refine (density_mul_le (finite_setOf_mem_length_eq A) (finite_setOf_mem_length_eq B) n).trans ?_
  calc ∑ i ∈ range (n + 1), density A i * density B (n - i)
      ≤ ∑ _i ∈ range (n + 1), C * (n + 1) ^ k * (D * (n + 1) ^ l) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul
          ((hA i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (by have := Finset.mem_range.1 hi; omega) _)))
          ((hB _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    _ = C * D * (n + 1) ^ (k + l + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- The language `b*` has exactly one word of each length. -/
private theorem density_starChain_single (b : Bool) (n : ℕ) :
    density (starChain [] [([b], [])]) n = 1 := by
  refine le_antisymm (by simpa using density_starChain_le [] [([b], [])] n)
    ((Set.ncard_pos (finite_setOf_mem_length_eq _ n)).2 ⟨List.replicate n b, ?_, by simp⟩)
  exact mem_starChain_cons.2 ⟨n, [], rfl, by simp [wordPow]⟩

/-- The exponent `k + l + 1` in Theorem 3.8 (f) cannot be lowered to the printed `k + l`: the
regular languages `a*` and `b*` have density `1 = (n+1)⁰` at every length, but `a* b*` has `n + 1`
words of each length `n`. -/
theorem exists_isRegular_density_eq_one_add_one_le_density_mul :
    ∃ A B : _root_.Language Bool, A.IsRegular ∧ B.IsRegular ∧ (∀ n, density A n = 1) ∧
      (∀ n, density B n = 1) ∧ ∀ n, n + 1 ≤ density (A * B) n := by
  refine ⟨starChain [] [([true], [])], starChain [] [([false], [])], isRegular_starChain _ _,
    isRegular_starChain _ _, density_starChain_single true, density_starChain_single false,
    fun n => ?_⟩
  let f : ℕ → List Bool := fun i => List.replicate i true ++ List.replicate (n - i) false
  have hf : Set.InjOn f (range (n + 1) : Set ℕ) := fun i _ j _ h => by
    simpa [f, List.count_replicate] using congrArg (List.count true) h
  calc n + 1 = (f '' (range (n + 1) : Set ℕ)).ncard := by
        rw [hf.ncard_image, Set.ncard_coe_finset, card_range]
    _ ≤ _ := Set.ncard_le_ncard ?_ (finite_setOf_mem_length_eq _ n)
  rintro _ ⟨i, hi, rfl⟩
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  refine ⟨_root_.Language.mem_mul.2 ⟨_, mem_starChain_cons.2 ⟨i, [], rfl, ?_⟩, _,
    mem_starChain_cons.2 ⟨n - i, [], rfl, ?_⟩, rfl⟩, by simp [f]; omega⟩ <;> simp [wordPow]

/-- **Theorem 3.8 (h), upper bound** [Yu1997, §3.5, p. 81]: over a finite alphabet, if `L` has
density `O(nᵏ)`, then so has `(1/m)(L) = {x₁ | x₁ ⋯ xₘ ∈ L, |x₁| = ⋯ = |xₘ|}` for `m ≥ 1`. -/
theorem density_fractionalPart_le [Finite α] {L : _root_.Language α} {C k m : ℕ}
    (hL : ∀ n, density L n ≤ C * (n + 1) ^ k) (hm : 1 ≤ m) (n : ℕ) :
    density (fractionalPart 1 m L) n ≤ C * m ^ k * (n + 1) ^ k := by
  have hsub : {w | w ∈ fractionalPart 1 m L ∧ w.length = n} ⊆
      (fun w => w.take n) '' {w | w ∈ L ∧ w.length = m * n} := by
    rintro w ⟨hw, rfl⟩
    obtain ⟨l, hl, x, hx, hwx⟩ := mem_fractionalPart.1 hw
    refine ⟨w ++ x, ⟨hwx, ?_⟩, by simp⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.length_append, hx, hl]
    simp only [Nat.add_sub_cancel, one_mul]
    ring
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub ((finite_setOf_mem_length_eq L _).image _)
    _ ≤ density L (m * n) := Set.ncard_image_le (finite_setOf_mem_length_eq L _)
    _ ≤ C * (m * n + 1) ^ k := hL _
    _ ≤ C * (m * (n + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = C * m ^ k * (n + 1) ^ k := by rw [mul_pow, mul_assoc]

/-- The prefix of length `n` of a word of `L` of length `m n` is a word of `(1/m)(L)`. -/
private theorem take_mem_fractionalPart {L : _root_.Language α} {m n : ℕ} (hm : 1 ≤ m) {w : List α}
    (hw : w ∈ L) (hl : w.length = m * n) : w.take n ∈ fractionalPart 1 m L := by
  have htake : (w.take n).length = 1 * n := by
    rw [List.length_take, hl, one_mul]; exact min_eq_left (Nat.le_mul_of_pos_left n hm)
  exact mem_fractionalPart.2 ⟨n, htake, w.drop n,
    by rw [List.length_drop, hl, Nat.sub_mul, one_mul], by simpa using hw⟩

/-- The words of length `m n` of `L` split into a word of `(1/m)(L)` of length `n` and a suffix of
`L` of length `(m - 1) n`. -/
theorem density_mul_le_density_fractionalPart_mul [Finite α] (L : _root_.Language α) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    density L (m * n) ≤ density (fractionalPart 1 m L) n * density (suffixes L) ((m - 1) * n) := by
  refine (Set.ncard_le_ncard (fun w hw => ?_) ((finite_setOf_mem_length_eq _ n).image2 (· ++ ·)
    (finite_setOf_mem_length_eq _ _))).trans
    (Set.ncard_image2_le (finite_setOf_mem_length_eq _ n) (finite_setOf_mem_length_eq _ _))
  obtain ⟨hwL, hw⟩ := hw
  have hlen : (w.drop n).length = (m - 1) * n := by rw [List.length_drop, hw, Nat.sub_mul, one_mul]
  exact ⟨w.take n, ⟨take_mem_fractionalPart hm hwL hw, by
    rw [List.length_take, hw]; exact min_eq_left (Nat.le_mul_of_pos_left n hm)⟩, w.drop n,
    ⟨mem_suffixes.2 ⟨w.take n, by simpa using hwL⟩, hlen⟩, List.take_append_drop n w⟩

/-- **Theorem 3.8 (h), lower bound for `k = 0`** [Yu1997, §3.5, p. 81]: with `Θ(1)` read at every
large length, if `L` has a word of every length `n ≥ N`, then so has `(1/m)(L)`. -/
theorem one_le_density_fractionalPart [Finite α] {L : _root_.Language α} {m N : ℕ} (hm : 1 ≤ m)
    (hL : ∀ n, N ≤ n → 1 ≤ density L n) {n : ℕ} (hn : N ≤ n) :
    1 ≤ density (fractionalPart 1 m L) n := by
  have h := (hL (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm))).trans
    (density_mul_le_density_fractionalPart_mul L hm n)
  exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h

/-- **Theorem 3.8 (h), lower bound, source corrected** [Yu1997, §3.5, p. 81]: the printed
`Θ(nᵏ)` for `(1/m)(L₁)` fails when `ρ_{L₁}(n) = Θ(nᵏ)` is read with the lower bound holding
infinitely often. Theorem 3.10 requires this reading, and so does the closing sentence of p. 82
("either `ρ_R(n) = Θ(f(n))` for a polynomial `f`, or `ρ_R(n)` is of the order `2^Θ(n)`"), which
already fails for `(aa)*` under the strict reading. `a (aa)*` has density at most `1`, equal to `1`
at every odd length, so it is `Θ(1)` in that reading, but `(1/2)(a (aa)*)` is empty. -/
theorem exists_isRegular_density_odd_eq_one_fractionalPart_eq_zero :
    ∃ L : _root_.Language Unit, L.IsRegular ∧ (∀ n, density L n ≤ 1) ∧
      (∀ t, density L (2 * t + 1) = 1) ∧ fractionalPart 1 2 L = 0 := by
  refine ⟨starChain [()] [([(), ()], [])], isRegular_starChain _ _,
    fun n => by simpa using density_starChain_le [()] [([(), ()], [])] n, fun t => ?_, ?_⟩
  · refine le_antisymm (by simpa using density_starChain_le [()] [([(), ()], [])] (2 * t + 1))
      ((Set.ncard_pos (finite_setOf_mem_length_eq _ _)).2 ⟨[()] ++ wordPow [(), ()] t,
        mem_starChain_cons.2 ⟨t, [], rfl, by simp⟩, by simp [wordPow_length]; ring⟩)
  · ext w
    simp only [mem_fractionalPart, _root_.Language.notMem_zero, iff_false]
    rintro ⟨l, hl, x, hx, hwx⟩
    obtain ⟨e, v, hv, h⟩ := mem_starChain_cons.1 hwx
    have hv : v = [] := hv
    have := congrArg List.length h
    simp [wordPow_length, hv] at this hl hx
    omega

/-! ### Theorem 3.8 (h), lower bound for `k ≥ 1` -/

private theorem starChainWord_congr {x : List α} {l : List (List α × List α)} {e e' : ℕ → ℕ}
    (h : ∀ i < l.length, e i = e' i) : starChainWord x l e = starChainWord x l e' := by
  induction l generalizing x e e' with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [starChainWord]
    rw [h 0 (by simp), ih fun i hi => h (i + 1) (by simpa using hi)]

private theorem starChainWord_concat (x y z : List α) (l : List (List α × List α))
    (e : ℕ → ℕ) :
    starChainWord x (l ++ [(y, z)]) e = starChainWord x l e ++ wordPow y (e l.length) ++ z := by
  induction l generalizing x e with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y', z'⟩ := p
    simp only [List.cons_append, starChainWord, ih, List.length_cons, List.append_assoc]

/-- Words `u yᶠ z` and `u' yᶠ' z` of the same length with `|u|, |u'| ≤ n` and the same prefix of
length `n` are equal. -/
private theorem eq_of_take_eq {u u' y z : List α} {f f' n : ℕ} (hu : u.length ≤ n)
    (hu' : u'.length ≤ n) (hlen : u.length + f * y.length = u'.length + f' * y.length)
    (h : (u ++ wordPow y f ++ z).take n = (u' ++ wordPow y f' ++ z).take n) :
    u ++ wordPow y f ++ z = u' ++ wordPow y f' ++ z := by
  wlog hf : f' ≤ f generalizing u u' f f'
  · exact (this hu' hu hlen.symm h.symm (by omega)).symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hl : (u ++ wordPow y j).length = u'.length := by
    simp only [List.length_append, wordPow_length]
    rw [add_mul] at hlen
    omega
  have h' := congrArg (List.take u'.length) h
  simp only [List.take_take, min_eq_left hu', wordPow_add, List.append_assoc] at h'
  rw [← List.append_assoc, List.take_left' hl, List.take_left' rfl] at h'
  rw [← h', wordPow_add]
  simp only [List.append_assoc]

private theorem length_starChainWord_add_mul (x : List α) (l : List (List α × List α))
    (a b : ℕ → ℕ) (d : ℕ) : (starChainWord x l fun i => a i + d * b i).length =
      (starChainWord x l fun _ => 0).length + ∑ i : Fin l.length, a i * l[(i : ℕ)].1.length +
        d * ∑ i : Fin l.length, b i * l[(i : ℕ)].1.length := by
  rw [length_starChainWord, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

private theorem length_starChainWord_concat_mod (x y z : List α) (l : List (List α × List α))
    (e : ℕ → ℕ) : (starChainWord x (l ++ [(y, z)]) e).length =
      (starChainWord x l fun _ => 0).length +
        ∑ i : Fin l.length, e i % y.length * l[(i : ℕ)].1.length + y.length *
          (∑ i : Fin l.length, e i / y.length * l[(i : ℕ)].1.length + e l.length) + z.length := by
  have := length_starChainWord_add_mul x l (e · % y.length) (e · / y.length) y.length
  rw [show (fun i => e i % y.length + y.length * (e i / y.length)) = e from
    funext fun i => Nat.mod_add_div _ _] at this
  rw [starChainWord_concat, List.length_append, List.length_append, this, wordPow_length]
  ring

private theorem sum_mul_length_le (l : List (List α × List α)) {g : ℕ → ℕ} {R : ℕ}
    (h : ∀ i < l.length, g i ≤ R) : ∑ i : Fin l.length, g i * l[(i : ℕ)].1.length ≤
      R * ∑ i : Fin l.length, l[(i : ℕ)].1.length := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i i.isLt)

/-- Words of an unambiguous `x y₁* z₁ ⋯ y_s* z_s y* z` of length `N`: the exponents of `y₁, …, y_s`
range over residues modulo `|y|` plus `|y|` times `t ∈ {0, …, R}ˢ`, and `y*` takes up the rest. If
the part before `y*` of these words always ends by position `n`, their prefixes of length `n` are
distinct, so there are at least `(R + 1) ^ s` of them. -/
private theorem pow_le_ncard_take_of_le {x y z : List α} {l : List (List α × List α)}
    (hu : StarChainUnambiguous x (l ++ [(y, z)])) {e₀ : ℕ → ℕ} {n R : ℕ}
    (hn : n + z.length ≤ (starChainWord x (l ++ [(y, z)]) e₀).length)
    (hR : (starChainWord x l fun _ => 0).length +
      (R + 1) * (y.length * ∑ i : Fin l.length, l[(i : ℕ)].1.length) ≤ n) :
    (R + 1) ^ l.length ≤ ((·.take n) '' {w | w ∈ starChain x (l ++ [(y, z)]) ∧
      w.length = (starChainWord x (l ++ [(y, z)]) e₀).length}).ncard := by
  set d := y.length
  have hd : 0 < d := List.length_pos_iff.2 (by simpa using hu.ne_nil (i := l.length) (by simp))
  set W₁ := ∑ i : Fin l.length, l[(i : ℕ)].1.length
  set D₀ := (starChainWord x l fun _ => 0).length
  let σ : (ℕ → ℕ) → ℕ := fun g => ∑ i : Fin l.length, g i * l[(i : ℕ)].1.length
  have hσ : ∀ a b : ℕ → ℕ, (starChainWord x l fun i => a i + d * b i).length =
      D₀ + σ a + d * σ b := fun a b => length_starChainWord_add_mul x l a b d
  let r : ℕ → ℕ := fun i => e₀ i % d
  let q : ℕ → ℕ := fun i => e₀ i / d
  let T : (Fin l.length → Fin (R + 1)) → ℕ → ℕ := fun t i =>
    if h : i < l.length then t ⟨i, h⟩ else 0
  have hT : ∀ t, σ (T t) ≤ R * W₁ := fun t => sum_mul_length_le l fun i hi => by
    simpa [T, hi] using Nat.le_of_lt_succ (t ⟨i, hi⟩).isLt
  have hr : σ r ≤ d * W₁ := sum_mul_length_le l fun i _ => (Nat.mod_lt _ hd).le
  have hN : (starChainWord x (l ++ [(y, z)]) e₀).length =
      D₀ + σ r + d * (σ q + e₀ l.length) + z.length := length_starChainWord_concat_mod x y z l e₀
  let f : (Fin l.length → Fin (R + 1)) → ℕ := fun t => σ q + e₀ l.length - σ (T t)
  have hf : ∀ t, σ (T t) ≤ σ q + e₀ l.length := fun t =>
    Nat.le_of_mul_le_mul_left (by nlinarith [Nat.mul_le_mul_left d (hT t)]) hd
  let E : (Fin l.length → Fin (R + 1)) → ℕ → ℕ := fun t i =>
    if i < l.length then r i + d * T t i else f t
  have hE : ∀ t, starChainWord x (l ++ [(y, z)]) (E t) =
      (starChainWord x l fun i => r i + d * T t i) ++ wordPow y (f t) ++ z := fun t => by
    rw [starChainWord_concat, starChainWord_congr (e' := fun i => r i + d * T t i)
      fun i hi => by simp [E, hi]]
    simp [E]
  have hl' : ∀ t, (starChainWord x l fun i => r i + d * T t i).length + f t * d + z.length =
      (starChainWord x (l ++ [(y, z)]) e₀).length := fun t => by
    rw [hN, hσ, ← Nat.sub_add_cancel (hf t)]
    ring
  have hlen : ∀ t, (starChainWord x (l ++ [(y, z)]) (E t)).length =
      (starChainWord x (l ++ [(y, z)]) e₀).length := fun t => by
    rw [hE, List.length_append, List.length_append, wordPow_length, hl' t]
  have hU' : ∀ t, (starChainWord x l fun i => r i + d * T t i).length ≤ n := fun t => by
    nlinarith [hσ r (T t), Nat.mul_le_mul_left d (hT t)]
  have hinj : Function.Injective fun t => (starChainWord x (l ++ [(y, z)]) (E t)).take n := by
    intro t t' h
    simp only at h
    have hw : starChainWord x (l ++ [(y, z)]) (E t) = starChainWord x (l ++ [(y, z)]) (E t') := by
      have h₁ := hl' t
      have h₂ := hl' t'
      rw [hE, hE] at h ⊢
      exact eq_of_take_eq (hU' t) (hU' t') (show _ + f t * d = _ + f t' * d by omega) h
    exact funext fun i => Fin.ext (by simpa [E, T, i.isLt, hd.ne'] using hu _ _ hw i (by simp))
  calc (R + 1) ^ l.length =
        (Set.range fun t => (starChainWord x (l ++ [(y, z)]) (E t)).take n).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
          Nat.card_eq_fintype_card]
        simp
    _ ≤ _ := Set.ncard_le_ncard (by
          rintro _ ⟨t, rfl⟩
          exact ⟨_, ⟨starChainWord_mem _ _ _, hlen t⟩, rfl⟩)
        ((finite_setOf_mem_starChain _ _ _).image _)

/-- An unambiguous `x y₁* z₁ ⋯ y_m* z_m` with a word of length `N` has `Ω(n ^ (m - 1))` prefixes of
length `n` of its words of length `N`, as long as `N ≥ n + Z` for a constant `Z`. -/
private theorem exists_pow_le_ncard_take {x : List α} {l : List (List α × List α)}
    (hu : StarChainUnambiguous x l) :
    ∃ K Z, ∀ n N, n + Z ≤ N → (∃ w ∈ starChain x l, w.length = N) →
      (n + 1) ^ (l.length - 1) ≤
        K * ((·.take n) '' {w | w ∈ starChain x l ∧ w.length = N}).ncard := by
  have hpos : ∀ n N, (∃ w ∈ starChain x l, w.length = N) →
      1 ≤ ((·.take n) '' {w | w ∈ starChain x l ∧ w.length = N}).ncard := fun n N ⟨w, hw, hl⟩ =>
    (Set.ncard_pos ((finite_setOf_mem_starChain _ _ _).image _)).2 ⟨_, w, ⟨hw, hl⟩, rfl⟩
  rcases l.eq_nil_or_concat with rfl | ⟨l, ⟨y, z⟩, rfl⟩
  · exact ⟨1, 0, fun n N _ hw => by simpa using hpos n N hw⟩
  simp only [List.concat_eq_append] at hu hpos ⊢
  set d := y.length
  set W₁ := ∑ i : Fin l.length, l[(i : ℕ)].1.length
  set B := (starChainWord x l fun _ => 0).length + d * W₁ with hB
  refine ⟨(2 * B + 1) ^ l.length, z.length, fun n N hnN ⟨w₀, hw₀, hlen₀⟩ => ?_⟩
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  obtain ⟨e₀, rfl⟩ := exists_eq_starChainWord hw₀
  by_cases hn : n < B
  · calc (n + 1) ^ l.length ≤ (2 * B + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (hpos n N ⟨_, hw₀, hlen₀⟩)
  · set R := (n - B) / (d * W₁ + 1)
    have hR : R * (d * W₁ + 1) ≤ n - B := Nat.div_mul_le_self _ _
    have hR' : n - B < (R + 1) * (d * W₁ + 1) :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
    have hsub : n - B + B = n := Nat.sub_add_cancel (by omega)
    subst hlen₀
    refine (Nat.pow_le_pow_left (by nlinarith : n + 1 ≤ (2 * B + 1) * (R + 1)) _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (pow_le_ncard_take_of_le hu (by omega)
      (show _ + (R + 1) * (d * W₁) ≤ n by nlinarith))

/-- If a finite union of languages `x y₁* z₁ ⋯ y_m* z_m` has at least `(n + 1) ^ k / D` words of
length `n` for `k ≥ 1` and `n + 1 > D · N`, then a member with at least `k + 1` stars has a word of
length `n`. -/
private theorem exists_mem_starChain_of_pow_le {N : ℕ} {x : Fin N → List α}
    {l : Fin N → List (List α × List α)} {k D n : ℕ} (hk : 1 ≤ k)
    (hD : (n + 1) ^ k ≤ D * density (⨆ i, starChain (x i) (l i)) n) (hn : D * N < n + 1) :
    ∃ i, k + 1 ≤ (l i).length ∧ ∃ w ∈ starChain (x i) (l i), w.length = n := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  by_contra! hne
  have hle : ∀ i, density (starChain (x i) (l i)) n ≤ (n + 1) ^ k := fun i => by
    by_cases hi : k + 2 ≤ (l i).length
    · have he : {w | w ∈ starChain (x i) (l i) ∧ w.length = n} = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => hne i hi w hw.1 hw.2
      simp [density, he]
    · exact (density_starChain_le _ _ n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 := hD.trans (Nat.mul_le_mul_left D
    ((density_iSup_le _ n).trans (Finset.sum_le_sum fun i _ => hle i)))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ] at h1
  have := Nat.le_of_mul_le_mul_right (a := n + 1) (b := D * N) (c := (n + 1) ^ k) (by linarith)
    (by positivity)
  omega

/-- `(1/m)(L) = L` for `m ≤ 1`. -/
theorem fractionalPart_one_of_le_one (L : _root_.Language α) {m : ℕ} (hm : m ≤ 1) :
    fractionalPart 1 m L = L := by
  ext w
  simp only [mem_fractionalPart, one_mul, Nat.sub_eq_zero_of_le hm, zero_mul,
    List.length_eq_zero_iff]
  exact ⟨fun ⟨_, _, _, rfl, h⟩ => by simpa using h, fun h => ⟨_, rfl, [], rfl, by simpa using h⟩⟩

/-- **Theorem 3.8 (h), lower bound** [Yu1997, §3.5, p. 81], with `Θ` read at every large length:
if a regular language `L` over a finite alphabet has polynomially bounded density and at least
`(n + 1) ^ k / D` words of every length `n ≥ N`, then for every `m`
`(1/m)(L) = {x₁ | x₁ ⋯ xₘ ∈ L, |x₁| = ⋯ = |xₘ|}` has at least `(n + 1) ^ k / D'` words of every
large length `n`. The proof is original. -/
theorem pow_le_density_fractionalPart [Finite α] {L : _root_.Language α} (hL : L.IsRegular)
    (hp : PolynomiallyBounded (density L)) {k m D N : ℕ}
    (hD : ∀ n, N ≤ n → (n + 1) ^ k ≤ D * density L n) :
    ∃ D' N', ∀ n, N' ≤ n → (n + 1) ^ k ≤ D' * density (fractionalPart 1 m L) n := by
  rcases (by omega : m ≤ 1 ∨ 2 ≤ m) with hm1 | hm2
  · exact ⟨D, N, by simpa [fractionalPart_one_of_le_one L hm1] using hD⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, N, fun n hn => by
      simpa using one_le_density_fractionalPart (L := L) (N := N) (by omega)
        (fun n' hn' => Nat.pos_of_ne_zero fun h => by simpa [h] using hD n' hn') hn⟩
  obtain ⟨M, x, l, hu, rfl⟩ := IsRegular.exists_iSup_starChain_unambiguous hL hp
  choose K Z hKZ using fun i => exists_pow_le_ncard_take (hu i)
  refine ⟨univ.sup K, N + univ.sup Z + D * M + 1, fun n hn => ?_⟩
  have hmn : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  obtain ⟨i, hi, w, hw, hwl⟩ :=
    exists_mem_starChain_of_pow_le hk (hD (m * n) (by omega)) (by omega)
  have h1 := hKZ i n (m * n)
    (by have := Finset.le_sup (f := Z) (mem_univ i); nlinarith) ⟨w, hw, hwl⟩
  calc (n + 1) ^ k ≤ (n + 1) ^ ((l i).length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := h1
    _ ≤ univ.sup K * density (fractionalPart 1 m (⨆ i, starChain (x i) (l i))) n := by
      refine Nat.mul_le_mul (Finset.le_sup (mem_univ i))
        (Set.ncard_le_ncard ?_ (finite_setOf_mem_length_eq _ n))
      rintro _ ⟨v, ⟨hv, hvl⟩, rfl⟩
      exact ⟨take_mem_fractionalPart (by omega) (_root_.Language.mem_iSup.2 ⟨i, hv⟩) hvl, by
        rw [List.length_take, hvl, min_eq_left hmn]⟩

/-- The image of `x y₁* z₁ ⋯ y_m* z_m` under a morphism is a language of the same form. -/
private theorem image_starChain {β : Type*} (f : _root_.Language.Hom α β) (x : List α)
    (l : List (List α × List α)) :
    (starChain x l).image f = starChain (f x) (l.map fun p => (f p.1, f p.2)) := by
  induction l generalizing x with
  | nil => exact _root_.Language.image_singleton _ x
  | cons p l ih =>
    simp only [starChain, List.map_cons, _root_.Language.image_mul, _root_.Language.image_kstar,
      _root_.Language.image_singleton, ih]

/-- **Theorem 3.8 (g)** [Yu1997, §3.5, p. 81]: the image of a regular language of density
`O(nᵏ)` under a morphism has density `O(nᵏ)`. -/
theorem IsRegular.exists_density_image_le [Finite α] {β : Type*} {k C : ℕ}
    {L : _root_.Language α} (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k)
    (f : _root_.Language.Hom α β) : ∃ C', ∀ n, density (L.image f) n ≤ C' * (n + 1) ^ k := by
  obtain ⟨N, x, l, hl, rfl⟩ := (IsRegular.exists_density_le_iff hL k).1 ⟨C, hC⟩
  refine ⟨Fintype.card (Fin N), fun n => ?_⟩
  rw [_root_.Language.image_iSup]
  simp only [image_starChain]
  exact density_iSup_starChain_le _ _ (fun i => by simp [hl i]) n

end Cslib.ForMathlib.Language
