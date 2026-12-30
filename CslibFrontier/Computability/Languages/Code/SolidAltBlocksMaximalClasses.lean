/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SolidAltBlocksMaximalBinary
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RE
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.Dyck
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import CslibFrontier.Foundations.Data.List.Primrec
import Mathlib.Computability.Halting

/-!
# Maximal solid codes in `0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺`: finiteness, regularity, recursiveness, `C = PS`

Jürgensen and Konstantinidis relate the maximal solid codes `C ⊆ 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺` over
`X = {0, 1}` (Theorem 11.9, `SolidAltBlocksMaximalBinary.lean`) to the Chomsky hierarchy and to
prefix and suffix codes [JurgensenKonstantinidis1997, §11, pp. 594–595]:

* Theorem 11.10(1): `C` is finite iff it is of type `O` or `FF`;
* Theorem 11.10(2): `C` is regular iff it is of type `O`, `FF`, `IF` or `FI`; moreover, there are
  infinitely many infinite regular maximal solid codes in `0⁺1⁺0⁺1⁺`;
* Theorem 11.10(3): if `C` is context-free but not regular, then it is of type `II` (this is a
  restatement of (2)); moreover, there are infinitely many context-free non-regular maximal solid
  codes in `0⁺1⁺0⁺1⁺`;
* Theorem 11.10(4): for a code `C = {0^{φ(j)} 1^j 0^i 1^{γ(i)} | j, i > 0}` of type `II`, `φ` is
  recursive iff `γ` is recursive iff `C` is recursively enumerable iff `C` is recursive;
* Theorem 11.10(6): there is a maximal solid code in `0⁺1⁺0⁺1⁺` of type `II` and of the form
  of (4) that is not recursively enumerable;
* Theorem 11.11: if `C` is infinite, then `C = PS` with `P, S ⊆ 0⁺1⁺`, `P` a suffix code and `S`
  a prefix code, which are both infinite for type `II`, `P` finite and `S` infinite for type
  `IF`, and `P` infinite and `S` finite for type `FI`.

Here `0`, `1` are distinct letters `a`, `b`. Theorem 11.10(1) holds for every solid code of one of
the five types, maximal or not. Theorems 11.10(2), 11.10(4) and 11.11 are stated for any alphabet: a
code in `a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` that is maximal over a larger alphabet does not exist, so nothing is lost.
The examples of the "moreover" parts are `{a b^j a^i b^m | 0 < j < m, 0 < i}` (type `IF`, for
`m ≥ 2`) and `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` (type `II`, for `c ∈ ℕ`); the
source does not give examples. In Theorem 11.10(4), "recursive" is Mathlib's `Computable` for `φ`,
`γ : ℕ → ℕ` and `ComputablePred` for `C`, and "recursively enumerable" is `REPred`, over an alphabet
with a `Primcodable` instance. Theorem 11.10(5) (infinitely many context-sensitive, non-context-free
maximal solid codes) is not formalized: it needs a context-sensitive grammar or linear bounded
automaton for a code with a non-linear exponent `φ`, and the library has no closure of
context-sensitive languages under concatenation to build one from simpler parts.

The chapter gives no proofs (it refers to [55]); **the proofs in this file are original**. For
the types `II`, `IF`, `FI`, the monotonicity conditions of Theorem 11.9 give
`C = {a^{f₁(j)} b^j | j} · {a^i b^{g₁(i)} | i}`; the limit conditions make one factor regular
when its exponent is eventually constant, and for type `II` the unbounded values of `f₁` give
infinitely many residuals of `C`. For Theorem 11.10(4), Theorem 11.9 gives
`γ(i) ≤ l ↔ i < φ(l)`, so each of `φ`, `γ` is computed from the other by unbounded search; `C` is
decided by trying all `j, i` up to the length of the word; and from an enumeration of `C` the value
`φ(j)` is read off the first enumerated word of shape `(j, 1)`. For Theorem 11.10(6), `φ(j)` is
`2j + 1` plus one bit of the halting problem.

## Main results

* `Cslib.Language.finite_iff_of_nonExtendableType_holds`: Theorem 11.10(1).
* `Cslib.Language.isRegular_iff_of_maximal_isSolid`: Theorem 11.10(2).
* `Cslib.Language.infinite_setOf_maximal_isSolid_infinite_isRegular`: Theorem 11.10(2),
  "moreover".
* `Cslib.Language.infinite_setOf_maximal_isSolid_isContextFree_not_isRegular`: Theorem 11.10(3),
  "moreover".
* `Cslib.Language.tfae_computable_of_maximal_isSolid`: Theorem 11.10(4).
* `Cslib.Language.exists_maximal_isSolid_not_rePred`: Theorem 11.10(6).
* `Cslib.Language.exists_eq_image2_of_maximal_isSolid`: Theorem 11.11.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open List

variable {α : Type*} {a b : α} {C : Set (List α)}

section Classes

variable {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

private theorem finite_of_finite_shapes (hC : C ⊆ twoOrFourBlocks a b)
    (h₃ : UniqueWords a b C f g) (hN : (blockShapes a b C 1).Finite) : C.Finite := by
  refine ((subsingleton_code_zero (a := a) (b := b) (C := C) (f := f) (g := g)).finite.union
    (hN.image fun x => altBlockWord a b (f 1 x) [x 0, x 1] (g 1 x))).subset fun w hw => ?_
  rcases h₃.mem_code hC hw with h | ⟨x, hx, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, rfl⟩

/-- A code whose shapes in `N₁` have unbounded coordinate sums has words of unbounded length. -/
private theorem infinite_of_unbounded (h₃ : UniqueWords a b C f g)
    (hN : ∀ M, ∃ x ∈ blockShapes a b C 1, M < x 0 + x 1) : C.Infinite := fun hfin => by
  obtain ⟨M, hM⟩ := (hfin.image length).bddAbove
  obtain ⟨x, hx, hMx⟩ := hN M
  have := hM ⟨_, h₃.mem_one hx, rfl⟩
  simp only [altBlockWord, altBlocks_cons, altBlocks_nil, length_append, length_replicate,
    length_nil] at this
  omega

private theorem finite_setOf_left_lt_right_lt (m n : ℕ) :
    {x : Fin (2 * 1) → ℕ | 0 < x 0 ∧ x 0 < m ∧ 0 < x 1 ∧ x 1 < n}.Finite := by
  refine (Set.Finite.prod (Set.finite_lt_nat m) (Set.finite_lt_nat n)).image (fun p => ![p.1, p.2])
    |>.subset fun x hx => ⟨(x 0, x 1), ⟨hx.2.1, hx.2.2.2⟩, List.ofFn_inj.mp rfl⟩

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(1), p. 594]** A code
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of one of the types of Theorem 11.8, with `f`, `g` giving its words
(property (3) of Lemma 11.1), is finite iff it is of type `O` or `FF`. The source states this
for maximal solid codes over `{0, 1}`; here neither maximality nor the alphabet assumption is
needed (by Theorem 11.8, a maximal solid code has a type). The source refers to [55]; this
proof is original. -/
theorem finite_iff_of_nonExtendableType_holds (hC : C ⊆ twoOrFourBlocks a b)
    (h₃ : ∀ k, ∀ x ∈ blockShapes a b C k, C ∩ posPowWrap a (altBlocks b a (ofFn x)) b =
      {altBlockWord a b (f k x) (ofFn x) (g k x)})
    {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    C.Finite ↔ τ = .O ∨ τ = .FF := by
  cases τ with
  | O =>
    simp only [true_or, iff_true]
    exact finite_of_finite_shapes hC h₃ (by rw [hτ.2.1 1 le_rfl]; exact Set.finite_empty)
  | FF =>
    simp only [or_true, iff_true]
    exact finite_of_finite_shapes hC h₃
      (by rw [hτ.2.2.2.1]; exact finite_setOf_left_lt_right_lt _ _)
  | II =>
    simp only [reduceCtorEq, or_self, iff_false]
    exact infinite_of_unbounded h₃ fun M => ⟨![M + 1, 1], by rw [hτ.2.1]; simp, by simp⟩
  | IF =>
    simp only [reduceCtorEq, or_self, iff_false]
    obtain ⟨m, hm, hN, -⟩ := hτ.2.1
    exact infinite_of_unbounded h₃ fun M => ⟨![1, M + 1], by rw [hN]; simp [hm], by simp; omega⟩
  | FI =>
    simp only [reduceCtorEq, or_self, iff_false]
    obtain ⟨n, hn, hN, -⟩ := hτ.2.1
    exact infinite_of_unbounded h₃ fun M => ⟨![M + 1, 1], by rw [hN]; simp [hn], by simp⟩

/-- The type of `(N, f, g)` is determined by `N`: by whether `N₀` is nonempty, whether
`(1, 1) ∈ N₁`, and whether `N₁` contains all `(j, 1)` and all `(1, i)`. -/
private theorem NonExtendableType.sig_of_holds {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {τ : NonExtendableType} (h : τ.Holds N f g) :
    (Fin.elim0 ∈ N 0 ↔ τ = .O ∨ τ = .FF) ∧ (![1, 1] ∈ N 1 ↔ τ ≠ .O) ∧
      ((∀ M, ![M + 1, 1] ∈ N 1) ↔ τ = .II ∨ τ = .FI) ∧
      ((∀ M, ![1, M + 1] ∈ N 1) ↔ τ = .II ∨ τ = .IF) := by
  cases τ with
  | O => simp [h.1, h.2.1 1 le_rfl]
  | FF =>
    obtain ⟨h0, hf, hg, h1, -⟩ := h
    simp only [h0, h1]
    refine ⟨by simp, by simp [hf, hg], ⟨fun H => absurd (H (g 0 Fin.elim0)) (by simp), by simp⟩,
      ⟨fun H => absurd (H (f 0 Fin.elim0)) (by simp), by simp⟩⟩
  | II => simp [h.1, h.2.1]
  | IF =>
    obtain ⟨h0, ⟨m, hm, h1, -⟩, -⟩ := h
    simp only [h0, h1]
    exact ⟨by simp, by simp [hm], ⟨fun H => absurd (H m) (by simp), by simp⟩, by simp [hm]⟩
  | FI =>
    obtain ⟨h0, ⟨n, hn, h1, -⟩, -⟩ := h
    simp only [h0, h1]
    exact ⟨by simp, by simp [hn], by simp [hn], ⟨fun H => absurd (H n) (by simp), by simp⟩⟩

private theorem NonExtendableType.eq_of_holds {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {f' g' : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} {τ τ' : NonExtendableType} (h : τ.Holds N f g)
    (h' : τ'.Holds N f' g') : τ = τ' := by
  have s := NonExtendableType.sig_of_holds h
  have s' := NonExtendableType.sig_of_holds h'
  cases τ <;> cases τ' <;> simp_all

/-- For a maximal solid code `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` of type `τ`, there are `f`, `g` giving the
words of `C` (property (3) of Lemma 11.1) for which `(N, f, g)` is of type `τ`. -/
private theorem exists_uniqueWords_holds (hmax : Maximal IsSolid C)
    (hC : C ⊆ twoOrFourBlocks a b) {τ : NonExtendableType}
    (hτ : τ.Holds (blockShapes a b C) f g) :
    ∃ f₀ g₀, UniqueWords a b C f₀ g₀ ∧ τ.Holds (blockShapes a b C) f₀ g₀ := by
  obtain ⟨f₀, g₀, -, -, h₃, τ₀, hτ₀⟩ :=
    (maximal_isSolid_twoOrFourBlocks_iff (ne_of_maximal_isSolid hmax hC) hC).1
      ⟨⟨hmax.1, hC⟩, fun D hD hCD => hmax.2 hD.1 hCD⟩
  obtain rfl := NonExtendableType.eq_of_holds hτ hτ₀
  exact ⟨f₀, g₀, h₃, hτ₀⟩

private theorem eq_of_append_replicate_append_replicate (hab : a ≠ b) {t : List α}
    {p j p' j' : ℕ} (hp : 0 < p) (h : t ++ (replicate p a ++ replicate j b) =
      replicate p' a ++ replicate j' b) : j = j' ∧ p ≤ p' := by
  rcases append_eq_append_iff.mp h.symm with ⟨c, -, h₂⟩ | ⟨c, h₁, h₂⟩
  · have : a ∈ replicate j' b := by
      rw [h₂]
      exact mem_append_right _ (mem_append_left _ (mem_replicate.2 ⟨hp.ne', rfl⟩))
    exact absurd (eq_of_mem_replicate this) hab
  · obtain ⟨hl, -, hc⟩ := replicate_eq_append_iff.mp h₁
    rw [hc] at h₂
    obtain ⟨rfl, rfl⟩ := (replicate_append_replicate_inj hab).1 h₂
    exact ⟨rfl, by omega⟩

private theorem eq_of_replicate_append_replicate_append (hab : a ≠ b) {t : List α}
    {i γ i' γ' : ℕ} (hγ : 0 < γ) (h : (replicate i a ++ replicate γ b) ++ t =
      replicate i' a ++ replicate γ' b) : i = i' := by
  rcases append_eq_append_iff.mp h with ⟨c, h₁, -⟩ | ⟨c, h₁, h₂⟩
  · have : b ∈ replicate i' a := by
      rw [h₁]
      exact mem_append_left _ (mem_append_right _ (mem_replicate.2 ⟨hγ.ne', rfl⟩))
    exact absurd (eq_of_mem_replicate this).symm hab
  · obtain ⟨-, hc, -⟩ := replicate_eq_append_iff.mp h₂
    rw [hc] at h₁
    exact ((replicate_append_replicate_inj hab).1 h₁).1

private theorem infinite_prefixes_of_forall_mem (hab : a ≠ b)
    {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {f : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} {i : ℕ}
    (h : ∀ j, 0 < j → ![j, i] ∈ N 1) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => replicate (f 1 ![j + 1, i]) a ++ replicate (j + 1) b) ?_
    fun j => ⟨_, h (j + 1) j.succ_pos, rfl⟩
  intro j j' e
  have := ((replicate_append_replicate_inj hab).1 e).2
  omega

private theorem infinite_suffixes_of_forall_mem (hab : a ≠ b)
    {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)} {g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} {j : ℕ}
    (h : ∀ i, 0 < i → ![j, i] ∈ N 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun i : ℕ => replicate (i + 1) a ++ replicate (g 1 ![j, i + 1]) b) ?_
    fun i => ⟨_, h (i + 1) i.succ_pos, rfl⟩
  intro i i' e
  have := ((replicate_append_replicate_inj hab).1 e).1
  omega

private theorem finite_prefixes_of_forall_lt {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} (hmono : ShapeMapsMonotone N f g) {m i : ℕ}
    (hm : ∀ x ∈ N 1, x 0 < m) (hi : ∀ j, ∀ x ∈ N 1, x 0 = j → ![j, i] ∈ N 1) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b}.Finite := by
  refine ((Set.finite_lt_nat m).image
    fun j => replicate (f 1 ![j, i]) a ++ replicate j b).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz := hi _ x hx rfl
  refine ⟨x 0, hm x hx, ?_⟩
  simp only
  rw [le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))]

private theorem finite_suffixes_of_forall_lt {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ} (hmono : ShapeMapsMonotone N f g) {n j : ℕ}
    (hn : ∀ x ∈ N 1, x 1 < n) (hj : ∀ i, ∀ x ∈ N 1, x 1 = i → ![j, i] ∈ N 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b}.Finite := by
  refine ((Set.finite_lt_nat n).image
    fun i => replicate i a ++ replicate (g 1 ![j, i]) b).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hz := hj _ x hx rfl
  refine ⟨x 1, hn x hx, ?_⟩
  simp only
  rw [le_antisymm (hmono.2 _ hz x hx (by simp)) (hmono.2 x hx _ hz (by simp))]

/-- For types `II`, `IF`, `FI` of a maximal solid code, `C` is the product of the prefixes
`a^{f₁(j, ·)} b^j` and the suffixes `a^i b^{g₁(·, i)}` of its words. -/
private theorem eq_image2_of_shapeMapsMonotone (hC : C ⊆ twoOrFourBlocks a b)
    (h₃ : UniqueWords a b C f g) (hN₀ : blockShapes a b C 0 = ∅)
    (hmono : ShapeMapsMonotone (blockShapes a b C) f g)
    (hprod : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1,
      ![x 0, y 1] ∈ blockShapes a b C 1) :
    C = Set.image2 (· ++ ·)
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b}
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} := by
  ext w
  constructor
  · intro hw
    rcases h₃.mem_code hC hw with ⟨z, hz, -⟩ | ⟨x, hx, rfl⟩
    · rw [hN₀] at hz
      exact hz.elim
    · exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, by simp [append_assoc]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hz := hprod x hx y hy
    have hf : f 1 ![x 0, y 1] = f 1 x :=
      le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))
    have hg : g 1 ![x 0, y 1] = g 1 y :=
      le_antisymm (hmono.2 _ hz y hy (by simp)) (hmono.2 y hy _ hz (by simp))
    have := h₃.mem_one hz
    rw [hf, hg] at this
    simpa [append_assoc] using this

private theorem prefixes_suffixes_spec (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x)
    (h₃ : UniqueWords a b C f g) (hN₀ : blockShapes a b C 0 = ∅)
    (hmono : ShapeMapsMonotone (blockShapes a b C) f g)
    (hprod : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1,
      ![x 0, y 1] ∈ blockShapes a b C 1) :
    C = Set.image2 (· ++ ·)
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b}
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} ∧
    {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b} ⊆
      posPowAppend a b ∧
    {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} ⊆
      posPowAppend a b ∧
    IsSuffixFree
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b} ∧
    InformationTheory.IsPrefixFree
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b} := by
  refine ⟨eq_image2_of_shapeMapsMonotone hC h₃ hN₀ hmono hprod, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, _, (h₁ 1 x hx).1, (pos_of_mem_one hx).1, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, _, (pos_of_mem_one hx).2, (h₁ 1 x hx).2, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
    obtain ⟨e, -⟩ := eq_of_append_replicate_append_replicate hab (h₁ 1 x hx).1 ht
    rw [le_antisymm (hmono.1 x hx y hy e.le) (hmono.1 y hy x hx e.ge), e]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
    have e := eq_of_replicate_append_replicate_append hab (h₁ 1 x hx).2 ht
    rw [le_antisymm (hmono.2 x hx y hy e.le) (hmono.2 y hy x hx e.ge), e]

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.11, p. 595]** Let `C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` be
an infinite maximal solid code of type `τ` (that is, `(N, f, g)` is of type `τ` for some `f`,
`g`; the type is determined by the sets `N_k`). Then `C = PS`
for a suffix code `P ⊆ a⁺b⁺` and a prefix code `S ⊆ a⁺b⁺`, where `P` and `S` are infinite for
type `II`, `P` is finite and `S` infinite for type `IF`, and `P` is infinite and `S` finite for
type `FI`. The source assumes `X = {0, 1}`; the alphabet is arbitrary here (over a larger
alphabet no such `C` is maximal). The source refers to [55]; this proof is original. -/
theorem exists_eq_image2_of_maximal_isSolid (hC : C ⊆ twoOrFourBlocks a b)
    (hmax : Maximal IsSolid C) (hinf : C.Infinite) {τ : NonExtendableType}
    (hτ : τ.Holds (blockShapes a b C) f g) :
    ∃ P S : Set (List α), C = Set.image2 (· ++ ·) P S ∧ P ⊆ posPowAppend a b ∧
      S ⊆ posPowAppend a b ∧ IsSuffixFree P ∧ InformationTheory.IsPrefixFree S ∧
      (τ = .II → P.Infinite ∧ S.Infinite) ∧ (τ = .IF → P.Finite ∧ S.Infinite) ∧
      (τ = .FI → P.Infinite ∧ S.Finite) := by
  have hab := ne_of_maximal_isSolid hmax hC
  obtain ⟨f, g, h₃', hτ⟩ := exists_uniqueWords_holds hmax hC hτ
  have h₁ := h₃'.pos hab
  have hτ' := NonExtendableType.maximalHolds_of_maximal hmax hC h₃' hτ
  have hfin := finite_iff_of_nonExtendableType_holds hC h₃' hτ
  have hmono : ShapeMapsMonotone (blockShapes a b C) f g := by
    cases τ with
    | O => exact absurd (hfin.2 (Or.inl rfl)) hinf
    | FF => exact absurd (hfin.2 (Or.inr rfl)) hinf
    | II => exact hτ'.1
    | IF => exact hτ'.1
    | FI => exact hτ'.1
  cases τ with
  | O => exact absurd (hfin.2 (Or.inl rfl)) hinf
  | FF => exact absurd (hfin.2 (Or.inr rfl)) hinf
  | II =>
    obtain ⟨hN₀, hN₁, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hy.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, fun _ => ⟨?_, ?_⟩, by simp, by simp⟩
    · exact infinite_prefixes_of_forall_mem hab (i := 1) fun j hj => hN₁ ▸ ⟨hj, one_pos⟩
    · exact infinite_suffixes_of_forall_mem hab (j := 1) fun i hi => hN₁ ▸ ⟨one_pos, hi⟩
  | IF =>
    obtain ⟨hN₀, ⟨m, hm, hN₁, -⟩, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hx.2.1, hy.2.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, by simp, fun _ => ⟨?_, ?_⟩, by simp⟩
    · refine finite_prefixes_of_forall_lt hmono (m := m) (i := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.1
      · rintro _ x hx rfl
        exact ⟨hx.1, hx.2.1, one_pos⟩
    · exact infinite_suffixes_of_forall_mem hab (j := 1) fun i hi => hN₁ ▸ ⟨one_pos, hm, hi⟩
  | FI =>
    obtain ⟨hN₀, ⟨n, hn, hN₁, -⟩, -⟩ := hτ
    obtain ⟨e, hPs, hSs, hPf, hSf⟩ := prefixes_suffixes_spec hab hC h₁ h₃' hN₀ hmono
      (by rw [hN₁]; exact fun x hx y hy => ⟨hx.1, hy.2.1, hy.2.2⟩)
    refine ⟨_, _, e, hPs, hSs, hPf, hSf, by simp, by simp, fun _ => ⟨?_, ?_⟩⟩
    · exact infinite_prefixes_of_forall_mem hab (i := 1) fun j hj => hN₁ ▸ ⟨hj, one_pos, hn⟩
    · refine finite_suffixes_of_forall_lt hmono (n := n) (j := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.2
      · rintro _ x hx rfl
        exact ⟨one_pos, hx.2.1, hx.2.2⟩

end Classes

section PairCodes

/-- The code `{a^{φ(j)} b^j a^i b^{γ(i)} | R j i}` in `a⁺b⁺a⁺b⁺`. -/
private def pairCode (a b : α) (R : ℕ → ℕ → Prop) (φ γ : ℕ → ℕ) : Set (List α) :=
  {w | ∃ j i, R j i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)}

/-- The map `f` of `pairCode`: `f₁(j, i) = φ(j)`, and `1` elsewhere. -/
private def pairF (φ : ℕ → ℕ) : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ
  | 1, x => φ (x 0)
  | _, _ => 1

/-- The map `g` of `pairCode`: `g₁(j, i) = γ(i)`, and `1` elsewhere. -/
private def pairG (γ : ℕ → ℕ) : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ
  | 1, x => γ (x 1)
  | _, _ => 1

variable {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}

private theorem pairCode_subset (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j)
    (hγ : ∀ i, 0 < γ i) : pairCode a b R φ γ ⊆ twoOrFourBlocks a b := by
  rintro _ ⟨j, i, h, rfl⟩
  exact Or.inr ⟨_, _, _, _, hφ j, (hR j i h).1, (hR j i h).2, hγ i, rfl⟩

private theorem exists_of_altBlockWord_mem_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) {k : ℕ} {x : Fin (2 * k) → ℕ} (hx : ∀ t, 0 < x t)
    {m n : ℕ}
    (hw : altBlockWord a b m (ofFn x) n ∈ pairCode a b R φ γ) :
    ∃ j i, R j i ∧ m = φ j ∧ ofFn x = [j, i] ∧ n = γ i := by
  obtain ⟨j, i, h, e⟩ := hw
  have := altBlockWord_inj hab
    (fun z hz => by obtain ⟨t, rfl⟩ := mem_ofFn.mp hz; exact hx t) (by simp [hR j i h])
    ⟨k, by simp; omega⟩ ⟨1, rfl⟩ e
  exact ⟨j, i, h, this.1, this.2.1, this.2.2⟩

private theorem eq_one_of_mem_blockShapes_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) {k : ℕ} {x : Fin (2 * k) → ℕ}
    (hx : x ∈ blockShapes a b (pairCode a b R φ γ) k) : k = 1 := by
  obtain ⟨hpos, m, n, -, -, hw⟩ := mem_blockShapes_iff.1 hx
  obtain ⟨j, i, -, -, e, -⟩ := exists_of_altBlockWord_mem_pairCode hab hR hpos hw
  have := congrArg length e
  simp at this
  omega

private theorem mem_blockShapes_pairCode_one (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i)
    {x : Fin (2 * 1) → ℕ} : x ∈ blockShapes a b (pairCode a b R φ γ) 1 ↔ R (x 0) (x 1) := by
  constructor
  · intro hx
    obtain ⟨hpos, m, n, -, -, hw⟩ := mem_blockShapes_iff.1 hx
    obtain ⟨j, i, h, -, e, -⟩ := exists_of_altBlockWord_mem_pairCode hab hR hpos hw
    rw [ofFn_pair] at e
    simp only [cons.injEq, and_true] at e
    rwa [e.1, e.2]
  · intro h
    refine mem_blockShapes_iff.2 ⟨Fin.forall_fin_two.2 (hR _ _ h), _, _, hφ (x 0), hγ (x 1),
      ⟨x 0, x 1, h, by rw [ofFn_pair]⟩⟩

private theorem uniqueWords_pairCode (hab : a ≠ b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    UniqueWords a b (pairCode a b R φ γ) (pairF φ) (pairG γ) := by
  intro k x hx
  obtain rfl := eq_one_of_mem_blockShapes_pairCode hab hR hx
  have hR' := (mem_blockShapes_pairCode_one hab hR hφ hγ).1 hx
  ext w
  constructor
  · rintro ⟨hw, m, n, -, -, rfl⟩
    obtain ⟨j, i, -, rfl, e, rfl⟩ := exists_of_altBlockWord_mem_pairCode hab hR hx.1 hw
    rw [ofFn_pair] at e
    simp only [cons.injEq, and_true] at e
    change _ = altBlockWord a b (φ (x 0)) (ofFn x) (γ (x 1))
    rw [e.1, e.2]
  · rintro rfl
    exact ⟨⟨x 0, x 1, hR', by rw [ofFn_pair]; rfl⟩, _, _, hφ _, hγ _, rfl⟩

private theorem pairF_pos_pairG_pos (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    ∀ k, ∀ x : Fin (2 * k) → ℕ, 0 < pairF φ k x ∧ 0 < pairG γ k x
  | 0, _ => ⟨one_pos, one_pos⟩
  | 1, _ => ⟨hφ _, hγ _⟩
  | _ + 2, _ => ⟨one_pos, one_pos⟩

/-- Theorem 11.9 for `pairCode`: the conditions of the type `τ` make it a maximal solid code. -/
private theorem maximal_isSolid_pairCode (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b)
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i)
    {τ : NonExtendableType}
    (hτ : τ.Holds (blockShapes a b (pairCode a b R φ γ)) (pairF φ) (pairG γ))
    (hτ' : τ.MaximalHolds (blockShapes a b (pairCode a b R φ γ)) (pairF φ) (pairG γ)) :
    Maximal IsSolid (pairCode a b R φ γ) := by
  refine (maximal_isSolid_iff_of_subset_twoOrFourBlocks hab hX (pairCode_subset hR hφ hγ)).2
    ⟨pairF φ, pairG γ, fun k x _ => pairF_pos_pairG_pos hφ hγ k x,
      NonExtendableType.solidityCondition_of_maximalHolds hab hτ hτ',
      uniqueWords_pairCode hab hR hφ hγ, τ, hτ, hτ'⟩

end PairCodes

section Regular

/-- The words `c^i d^{h(i)}` with `i ≥ 1` form a regular language when `h` is eventually
constant. -/
private theorem isRegular_setOf_replicate_of_eventually_eq (c d : α) {h : ℕ → ℕ} {i₀ m : ℕ}
    (H : ∀ i, i₀ < i → h i = m) :
    Language.IsRegular
      ({v | ∃ i, 0 < i ∧ v = replicate i c ++ replicate (h i) d} : Language α) := by
  have e : ({v | ∃ i, 0 < i ∧ v = replicate i c ++ replicate (h i) d} : Language α) =
      (show Language α from (fun i => replicate i c ++ replicate (h i) d) '' Set.Ioc 0 i₀) +
        ({replicate (i₀ + 1) c} : Language α) * (show Language α from {w | ∀ x ∈ w, x = c}) *
          ({replicate m d} : Language α) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hii : i ≤ i₀
      · exact Or.inl ⟨i, ⟨hi, hii⟩, rfl⟩
      refine Or.inr ⟨_, ⟨_, rfl, replicate (i - (i₀ + 1)) c, fun x hx =>
        eq_of_mem_replicate hx, rfl⟩, _, rfl, ?_⟩
      dsimp only
      rw [H i (by omega), ← replicate_add, Nat.add_sub_cancel' (by omega)]
    · rintro (⟨i, ⟨hi, -⟩, rfl⟩ | ⟨_, ⟨_, rfl, w, hw, rfl⟩, _, rfl, rfl⟩)
      · exact ⟨i, hi, rfl⟩
      refine ⟨i₀ + 1 + w.length, by omega, ?_⟩
      dsimp only
      rw [H _ (by omega), eq_replicate_iff.2 ⟨rfl, hw⟩]
      simp only [length_replicate, replicate_add, append_assoc]
  rw [e]
  exact IsRegular.add (IsRegular.of_finite ((Set.finite_Ioc 0 i₀).image _))
    (IsRegular.mul (IsRegular.mul (IsRegular.singleton _) (IsRegular.setOf_forall_mem _))
      (IsRegular.singleton _))

/-- The words `c^{h(j)} d^j` with `j ≥ 1` form a regular language when `h` is eventually
constant. -/
private theorem isRegular_setOf_replicate_of_eventually_eq' (c d : α) {h : ℕ → ℕ} {j₀ n : ℕ}
    (H : ∀ j, j₀ < j → h j = n) :
    Language.IsRegular
      ({u | ∃ j, 0 < j ∧ u = replicate (h j) c ++ replicate j d} : Language α) := by
  have e : Language.reverse
      ({u | ∃ j, 0 < j ∧ u = replicate (h j) c ++ replicate j d} : Language α) =
      ({v | ∃ i, 0 < i ∧ v = replicate i d ++ replicate (h i) c} : Language α) := by
    ext u
    change (∃ j, 0 < j ∧ u.reverse = _) ↔ ∃ j, 0 < j ∧ u = _
    refine exists_congr fun j => and_congr_right fun _ => ?_
    rw [← reverse_inj, reverse_reverse, reverse_append, reverse_replicate, reverse_replicate]
  exact IsRegular.reverse_iff.1 (e ▸ isRegular_setOf_replicate_of_eventually_eq d c H)

private theorem eventually_eq_of_tendsto {h : ℕ → ℕ} {m : ℕ}
    (H : Filter.Tendsto h Filter.atTop (nhds m)) : ∃ i₀, ∀ i, i₀ < i → h i = m := by
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 (Filter.tendsto_pure.1 (nhds_discrete ℕ ▸ H))
  exact ⟨i₀, fun i hi => hi₀ i hi.le⟩

variable {f g : (k : ℕ) → (Fin (2 * k) → ℕ) → ℕ}

private theorem suffixes_eq {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    (hmono : ShapeMapsMonotone N f g) {j : ℕ} (hN : ∀ x ∈ N 1, ![j, x 1] ∈ N 1)
    (hN' : ∀ i, 0 < i → ![j, i] ∈ N 1) (hpos : ∀ x ∈ N 1, 0 < x 1) :
    {v | ∃ x ∈ N 1, v = replicate (x 1) a ++ replicate (g 1 x) b} =
      {v | ∃ i, 0 < i ∧ v = replicate i a ++ replicate (g 1 ![j, i]) b} := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hz := hN x hx
    refine ⟨x 1, hpos x hx, ?_⟩
    rw [le_antisymm (hmono.2 _ hz x hx (by simp)) (hmono.2 x hx _ hz (by simp))]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hN' i hi, by simp⟩

private theorem prefixes_eq {N : (k : ℕ) → Set (Fin (2 * k) → ℕ)}
    (hmono : ShapeMapsMonotone N f g) {i : ℕ} (hN : ∀ x ∈ N 1, ![x 0, i] ∈ N 1)
    (hN' : ∀ j, 0 < j → ![j, i] ∈ N 1) (hpos : ∀ x ∈ N 1, 0 < x 0) :
    {u | ∃ x ∈ N 1, u = replicate (f 1 x) a ++ replicate (x 0) b} =
      {u | ∃ j, 0 < j ∧ u = replicate (f 1 ![j, i]) a ++ replicate j b} := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hz := hN x hx
    refine ⟨x 0, hpos x hx, ?_⟩
    rw [le_antisymm (hmono.1 _ hz x hx (by simp)) (hmono.1 x hx _ hz (by simp))]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, hN' j hj, by simp⟩

/-- For type `II`, the code is not regular: the values `f₁(j, 1)` are unbounded, and distinct
values `v ≠ w` are distinguished by the suffix completing `a^v` to a word of `C`. -/
private theorem not_isRegular_of_tendsto (hab : a ≠ b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g)
    (hN : ∀ j, 0 < j → ![j, 1] ∈ blockShapes a b C 1)
    (htend : Filter.Tendsto (fun l => f 1 ![l, 1]) Filter.atTop Filter.atTop) :
    ¬ Language.IsRegular C := by
  have hR : (Set.range fun j : ℕ => f 1 ![j + 1, 1]).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
    obtain ⟨l₀, H⟩ := Filter.eventually_atTop.1 (htend.eventually_gt_atTop B)
    exact absurd (hB ⟨l₀, rfl⟩) (not_le.2 (H (l₀ + 1) (by omega)))
  have := hR.to_subtype
  have hv : ∀ v : Set.range fun j : ℕ => f 1 ![j + 1, 1], f 1 ![v.property.choose + 1, 1] = v :=
    fun v => v.property.choose_spec
  refine IsRegular.not_of_distinguishing (fun v : Set.range fun j : ℕ => f 1 ![j + 1, 1] =>
      replicate v a)
    (fun v => replicate (v.property.choose + 1) b ++ replicate 1 a ++
      replicate (g 1 ![v.property.choose + 1, 1]) b) (fun v => ?_) (fun v w hvw hw => ?_)
  · have hw := h₃.mem_one (hN (v.property.choose + 1) (by omega))
    rw [hv] at hw
    change _ ∈ (C : Set (List α))
    simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hw
  · have hj := hN (v.property.choose + 1) (by omega)
    replace hw : _ ∈ (C : Set (List α)) := hw
    have hw' : altBlockWord a b w [v.property.choose + 1, 1]
        (g 1 ![v.property.choose + 1, 1]) ∈ C := by
      simpa only [altBlockWord, altBlocks_cons, altBlocks_nil, append_assoc, append_nil]
        using hw
    have hpos : 0 < (w : ℕ) := by
      obtain ⟨j, hj⟩ := w.property
      exact hj ▸ (h₁ 1 _ (hN _ j.succ_pos)).1
    have e := (h₃.shape_four hab hpos (by omega) one_pos (h₁ 1 _ hj).2 hw').2.1
    rw [hv] at e
    exact hvw.ne' (Subtype.ext e)

/-- For types `II`, `IF`, `FI`, the code `C = PS` is regular if `P` and `S` are. -/
private theorem isRegular_of_image2 (hab : a ≠ b) (hC : C ⊆ twoOrFourBlocks a b)
    (h₁ : ∀ k, ∀ x ∈ blockShapes a b C k, 0 < f k x ∧ 0 < g k x) (h₃ : UniqueWords a b C f g)
    (hN₀ : blockShapes a b C 0 = ∅) (hmono : ShapeMapsMonotone (blockShapes a b C) f g)
    (hprod : ∀ x ∈ blockShapes a b C 1, ∀ y ∈ blockShapes a b C 1,
      ![x 0, y 1] ∈ blockShapes a b C 1)
    (hP : Language.IsRegular (show Language α from
      {u | ∃ x ∈ blockShapes a b C 1, u = replicate (f 1 x) a ++ replicate (x 0) b}))
    (hS : Language.IsRegular (show Language α from
      {v | ∃ x ∈ blockShapes a b C 1, v = replicate (x 1) a ++ replicate (g 1 x) b})) :
    Language.IsRegular C := by
  rw [(prefixes_suffixes_spec hab hC h₁ h₃ hN₀ hmono hprod).1]
  exact IsRegular.mul hP hS

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(2), p. 594]** Let
`C ⊆ a⁺b⁺ ∪ a⁺b⁺a⁺b⁺` be a maximal solid code of type `τ` (that is, `(N, f, g)` is of type `τ`
for some `f`, `g`; the type is determined by the sets `N_k`). Then `C` is regular if and only if
`τ ≠ II`. The source assumes `X = {0, 1}`; the alphabet is arbitrary here (over a larger
alphabet no such `C` is maximal). The source refers to [55]; this proof is original. -/
theorem isRegular_iff_of_maximal_isSolid (hC : C ⊆ twoOrFourBlocks a b)
    (hmax : Maximal IsSolid C) {τ : NonExtendableType} (hτ : τ.Holds (blockShapes a b C) f g) :
    Language.IsRegular C ↔ τ ≠ .II := by
  have hab := ne_of_maximal_isSolid hmax hC
  obtain ⟨f, g, h₃, hτ⟩ := exists_uniqueWords_holds hmax hC hτ
  have h₁ := h₃.pos hab
  have hτ' := NonExtendableType.maximalHolds_of_maximal hmax hC h₃ hτ
  have hfin := finite_iff_of_nonExtendableType_holds hC h₃ hτ
  cases τ with
  | O => exact iff_of_true (IsRegular.of_finite (hfin.2 (Or.inl rfl))) (by simp)
  | FF => exact iff_of_true (IsRegular.of_finite (hfin.2 (Or.inr rfl))) (by simp)
  | II =>
    refine iff_of_false (not_isRegular_of_tendsto hab h₁ h₃ (fun j hj => ?_)
      (hτ'.2.2.1 1 one_pos)) (by simp)
    rw [hτ.2.1]
    exact ⟨hj, one_pos⟩
  | IF =>
    obtain ⟨hmono, m, hN₁, -, htend⟩ := hτ'
    have hm : 1 < m := by
      obtain ⟨m', hm', hN₁', -⟩ := hτ.2.1
      have h11 : ![1, 1] ∈ blockShapes a b C 1 := hN₁' ▸ ⟨one_pos, hm', one_pos⟩
      rw [hN₁] at h11
      exact h11.2.1
    refine iff_of_true (isRegular_of_image2 hab hC h₁ h₃ hτ.1 hmono ?_ (IsRegular.of_finite ?_)
      ?_) (by simp)
    · rw [hN₁]
      exact fun x hx y hy => ⟨hx.1, hx.2.1, hy.2.2⟩
    · refine finite_prefixes_of_forall_lt hmono (m := m) (i := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.1
      · rintro _ x hx rfl
        exact ⟨hx.1, hx.2.1, one_pos⟩
    · rw [suffixes_eq hmono (j := 1) (by rw [hN₁]; exact fun x hx => ⟨one_pos, hm, hx.2.2⟩)
        (fun i hi => by rw [hN₁]; exact ⟨one_pos, hm, hi⟩) (by rw [hN₁]; exact fun x hx => hx.2.2)]
      exact isRegular_setOf_replicate_of_eventually_eq a b
        (eventually_eq_of_tendsto (htend 1 one_pos hm)).choose_spec
  | FI =>
    obtain ⟨hmono, n, hN₁, -, htend⟩ := hτ'
    have hn : 1 < n := by
      obtain ⟨n', hn', hN₁', -⟩ := hτ.2.1
      have h11 : ![1, 1] ∈ blockShapes a b C 1 := hN₁' ▸ ⟨one_pos, one_pos, hn'⟩
      rw [hN₁] at h11
      exact h11.2.2
    refine iff_of_true (isRegular_of_image2 hab hC h₁ h₃ hτ.1 hmono ?_ ?_
      (IsRegular.of_finite ?_)) (by simp)
    · rw [hN₁]
      exact fun x hx y hy => ⟨hx.1, hy.2.1, hy.2.2⟩
    · rw [prefixes_eq hmono (i := 1) (by rw [hN₁]; exact fun x hx => ⟨hx.1, one_pos, hn⟩)
        (fun j hj => by rw [hN₁]; exact ⟨hj, one_pos, hn⟩) (by rw [hN₁]; exact fun x hx => hx.1)]
      exact isRegular_setOf_replicate_of_eventually_eq' a b
        (eventually_eq_of_tendsto (htend 1 one_pos hn)).choose_spec
    · refine finite_suffixes_of_forall_lt hmono (n := n) (j := 1) ?_ ?_ <;> rw [hN₁]
      · exact fun x hx => hx.2.2
      · rintro _ x hx rfl
        exact ⟨one_pos, hx.2.1, hx.2.2⟩

end Regular

section RegularFamily

/-- The shapes of `pairCode` outside `N₁` are empty. -/
private theorem blockShapes_pairCode_eq_empty (hab : a ≠ b)
    {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) {k : ℕ} (hk : k ≠ 1) :
    blockShapes a b (pairCode a b R φ γ) k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hk (eq_one_of_mem_blockShapes_pairCode hab hR hx)

private theorem blockShapes_pairCode_one (hab : a ≠ b)
    {R : ℕ → ℕ → Prop} {φ γ : ℕ → ℕ}
    (hR : ∀ j i, R j i → 0 < j ∧ 0 < i) (hφ : ∀ j, 0 < φ j) (hγ : ∀ i, 0 < γ i) :
    blockShapes a b (pairCode a b R φ γ) 1 = {x | R (x 0) (x 1)} :=
  Set.ext fun _ => mem_blockShapes_pairCode_one hab hR hφ hγ

/-- The type-`IF` code `{a b^j a^i b^m | 0 < j < m, 0 < i}`. -/
private theorem IF_pairCode (hab : a ≠ b) {m : ℕ} (hm : 1 < m) :
    let C := pairCode a b (fun j i => 0 < j ∧ j < m ∧ 0 < i) (fun _ => 1) (fun _ => m)
    NonExtendableType.IF.Holds (blockShapes a b C) (pairF fun _ => 1) (pairG fun _ => m) ∧
    NonExtendableType.IF.MaximalHolds (blockShapes a b C) (pairF fun _ => 1)
      (pairG fun _ => m) := by
  have hR : ∀ j i : ℕ, (0 < j ∧ j < m ∧ 0 < i) → 0 < j ∧ 0 < i := fun j i h => ⟨h.1, h.2.2⟩
  have hN₁ := blockShapes_pairCode_one (a := a) (b := b) hab hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m))
  have hN := fun k => blockShapes_pairCode_eq_empty (a := a) (b := b) (φ := fun _ => 1)
    (γ := fun _ => m) (k := k) hab hR
  refine ⟨⟨hN 0 (by omega), ⟨m, hm, hN₁, ?_⟩, fun k hk => hN k (by omega)⟩,
    ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩, m, hN₁,
    fun x hx => ⟨⟨?_, fun l hl => ?_⟩, le_rfl⟩, fun _ _ _ => tendsto_const_nhds⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun i => i + 1)
      (fun i i' h => by simpa using h) fun i => ⟨![1, i + 1], ?_, rfl, rfl⟩
    rw [hN₁]
    exact ⟨one_pos, hm, i.succ_pos⟩
  · rw [hN₁] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1, one_pos⟩, hx.2.1⟩
  · rw [hN₁] at hl
    exact hl.1.2.2

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(2), "Moreover", p. 594]** Over the
alphabet `{a, b}`, there are infinitely many infinite regular maximal solid codes in `a⁺b⁺a⁺b⁺`,
for example the codes `{a b^j a^i b^m | 0 < j < m, 0 < i}` of type `IF` for `m ≥ 2`. The source
refers to [55]; this proof is original. -/
theorem infinite_setOf_maximal_isSolid_infinite_isRegular (hab : a ≠ b)
    (hX : ∀ c : α, c = a ∨ c = b) :
    {C : Set (List α) | Maximal IsSolid C ∧ C.Infinite ∧ Language.IsRegular C ∧
      ∀ w ∈ C, ∃ m j i n, 0 < m ∧ 0 < j ∧ 0 < i ∧ 0 < n ∧
        w = altBlockWord a b m [j, i] n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun m => pairCode a b (fun j i => 0 < j ∧ j < m + 2 ∧ 0 < i) (fun _ => 1)
      (fun _ => m + 2)) (fun m m' e => ?_) fun m => ?_
  · obtain ⟨j, i, ⟨hj, -, hi⟩, e'⟩ :=
      (Set.ext_iff.1 e (altBlockWord a b 1 [1, 1] (m + 2))).1
        ⟨1, 1, ⟨one_pos, by omega, one_pos⟩, rfl⟩
    have := (altBlockWord_inj hab (by simp) (by simp [hj, hi]) ⟨1, rfl⟩ ⟨1, rfl⟩ e').2.2
    simp only at this
    omega
  have hR : ∀ j i : ℕ, (0 < j ∧ j < m + 2 ∧ 0 < i) → 0 < j ∧ 0 < i :=
    fun j i h => ⟨h.1, h.2.2⟩
  have hC := pairCode_subset (a := a) (b := b) hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m + 2))
  obtain ⟨hτ, hτ'⟩ := IF_pairCode (a := a) (b := b) hab (m := m + 2) (by omega)
  have h₃ := uniqueWords_pairCode (a := a) (b := b) hab hR (fun _ => one_pos)
    (fun _ => (by omega : 0 < m + 2))
  have hmax := maximal_isSolid_pairCode hab hX hR (fun _ => one_pos) (fun _ => by omega) hτ hτ'
  refine ⟨hmax, fun hfin => ?_, (isRegular_iff_of_maximal_isSolid hC hmax hτ).2 (by simp), ?_⟩
  · simpa using (finite_iff_of_nonExtendableType_holds hC h₃ hτ).1 hfin
  · rintro _ ⟨j, i, h, rfl⟩
    exact ⟨_, _, _, _, one_pos, h.1, h.2.2, by dsimp only; omega, rfl⟩

end RegularFamily

section ContextFree

/-- The words `c^{k+n} d^{n+1}` form a context-free language: `c^k {cⁿdⁿ} d`. -/
private theorem isContextFree_shifted (c d : α) (k : ℕ) :
    Language.IsContextFree
      ({w | ∃ n, w = replicate (k + n) c ++ replicate (n + 1) d} : Language α) := by
  have e : ({w | ∃ n, w = replicate (k + n) c ++ replicate (n + 1) d} : Language α) =
      ({replicate k c} : Language α) *
        (show Language α from {w | ∃ n, w = replicate n c ++ replicate n d}) *
          ({[d]} : Language α) := by
    ext w
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, by
        simp only [replicate_add, replicate_succ', append_assoc]⟩
    · rintro ⟨_, ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩, _, rfl, rfl⟩
      exact ⟨n, by simp only [replicate_add, replicate_succ', append_assoc]⟩
  rw [e]
  exact IsContextFree.mul (IsContextFree.mul
    (Language.IsContextFree.of_finite (Set.finite_singleton _))
    (isContextFree_replicate_append_replicate c d))
    (Language.IsContextFree.of_finite (Set.finite_singleton _))

end ContextFree

section ContextFreeFamily

/-- A type-`II` instance of `pairCode`: for positive `φ`, `γ` with `γ(i) ≤ l ↔ i < φ(l)` for all
`i` and `l > 0` (that is, `γ(i) = min {l > 0 | i < φ(l)}`), the code
`{a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` satisfies the type-`II` conditions of Theorems 11.8
and 11.9. -/
private theorem II_pairCode_of_le_iff (hab : a ≠ b) {φ γ : ℕ → ℕ} (hφ : ∀ j, 0 < φ j)
    (hγ : ∀ i, 0 < γ i) (hgal : ∀ i l, 0 < l → (γ i ≤ l ↔ i < φ l)) :
    let C := pairCode a b (fun j i => 0 < j ∧ 0 < i) φ γ
    NonExtendableType.II.Holds (blockShapes a b C) (pairF φ) (pairG γ) ∧
    NonExtendableType.II.MaximalHolds (blockShapes a b C) (pairF φ) (pairG γ) := by
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hN₁ := blockShapes_pairCode_one (a := a) (b := b) hab hR hφ hγ
  have hN := fun k => blockShapes_pairCode_eq_empty (a := a) (b := b) (φ := φ) (γ := γ)
    (k := k) hab hR
  have hlt : ∀ i, i < φ (γ i) := fun i => (hgal i _ (hγ i)).1 le_rfl
  have hmono : ∀ l l', 0 < l → l ≤ l' → φ l ≤ φ l' := fun l l' hl h => by
    have := (hgal (φ l - 1) l' (by omega)).1
      (((hgal (φ l - 1) l hl).2 (by have := hφ l; omega)).trans h)
    omega
  refine ⟨⟨hN 0 (by omega), hN₁, fun k hk => hN k (by omega)⟩,
    ⟨fun x hx y _ h => ?_, fun x _ y _ h =>
      (hgal (x 1) (γ (y 1)) (hγ _)).2 (h.trans_lt (hlt _))⟩,
    fun x hx => ⟨?_, fun l hl => ?_⟩,
    fun i _ => Filter.tendsto_atTop.2 fun M => Filter.eventually_atTop.2 ⟨γ M, fun l hl =>
      (hlt M).le.trans (hmono _ _ (hγ M) hl)⟩,
    fun j _ => Filter.tendsto_atTop.2 fun M =>
      Filter.eventually_atTop.2 ⟨φ (M + 1), fun l hl => ?_⟩⟩
  · rw [hN₁] at hx
    exact hmono (x 0) (y 0) hx.1 h
  · rw [hN₁] at hx ⊢
    exact ⟨⟨hγ _, hx.2⟩, hlt _⟩
  · rw [hN₁] at hl
    exact (hgal (x 1) l hl.1.1).2 hl.2
  · by_contra! h
    change γ l < M at h
    have := (hgal l (M + 1) (by omega)).1 (by omega)
    omega

/-- The type-`II` code `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}`. -/
private theorem II_pairCode (hab : a ≠ b) (c : ℕ) :
    let C := pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c))
    NonExtendableType.II.Holds (blockShapes a b C) (pairF (· + c + 1))
      (pairG fun i => max 1 (i - c)) ∧
    NonExtendableType.II.MaximalHolds (blockShapes a b C) (pairF (· + c + 1))
      (pairG fun i => max 1 (i - c)) :=
  II_pairCode_of_le_iff hab (fun j => by show 0 < j + c + 1; omega)
    (fun _ => lt_of_lt_of_le one_pos (le_max_left _ _)) fun i l _ => by
      show max 1 (i - c) ≤ l ↔ i < l + c + 1
      omega

/-- The type-`II` code of `II_pairCode` is context-free: it is the product of
`{a^{c+2+n} b^{n+1}}` and `{a^i b | 0 < i ≤ c} ∪ {a^{c+1+n} b^{n+1}}`. -/
private theorem isContextFree_II_pairCode (a b : α) (c : ℕ) :
    Language.IsContextFree
      (pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c))) := by
  have e : pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c)) =
      Set.image2 (· ++ ·) {w | ∃ n, w = replicate (c + 2 + n) a ++ replicate (n + 1) b}
        ((fun i => replicate i a ++ [b]) '' Set.Ioc 0 c ∪
          {w | ∃ n, w = replicate (c + 1 + n) a ++ replicate (n + 1) b}) := by
    ext w
    simp only [pairCode, altBlockWord, altBlocks_cons, altBlocks_nil, append_nil, append_assoc,
      Set.mem_ofPred_eq, Set.mem_image2, Set.mem_union, Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
      refine ⟨_, ⟨j - 1, rfl⟩, replicate i a ++ replicate (max 1 (i - c)) b, ?_, ?_⟩
      · by_cases hic : i ≤ c
        · exact Or.inl ⟨i, ⟨hi, hic⟩, by rw [show max 1 (i - c) = 1 by omega]; rfl⟩
        · exact Or.inr ⟨i - c - 1, by
            rw [show c + 1 + (i - c - 1) = i by omega, show max 1 (i - c) = i - c - 1 + 1 by omega]⟩
      · rw [show c + 2 + (j - 1) = j + c + 1 by omega, show j - 1 + 1 = j by omega, append_assoc]
    · rintro ⟨_, ⟨n, rfl⟩, _, ⟨i, ⟨hi, hic⟩, rfl⟩ | ⟨n', rfl⟩, rfl⟩
      · refine ⟨n + 1, i, ⟨n.succ_pos, hi⟩, ?_⟩
        rw [show max 1 (i - c) = 1 by omega, show c + 2 + n = n + 1 + c + 1 by omega]
        simp only [append_assoc, replicate_one]
      · refine ⟨n + 1, c + 1 + n', ⟨n.succ_pos, by omega⟩, ?_⟩
        rw [show max 1 (c + 1 + n' - c) = n' + 1 by omega, show c + 2 + n = n + 1 + c + 1 by omega]
        simp only [append_assoc]
  rw [e]
  change Language.IsContextFree ((_ : Language α) * ((_ : Language α) + (_ : Language α)))
  exact IsContextFree.mul (isContextFree_shifted a b (c + 2)) (IsContextFree.add
    (Language.IsContextFree.of_finite ((Set.finite_Ioc 0 c).image _))
    (isContextFree_shifted a b (c + 1)))

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(3), "Moreover", p. 594]** Over the
alphabet `{a, b}`, there are infinitely many context-free, non-regular maximal solid codes in
`a⁺b⁺a⁺b⁺`, for example the codes `{a^{j+c+1} b^j a^i b^{max(1, i-c)} | 0 < j, 0 < i}` of type
`II` for `c ∈ ℕ`. The source refers to [55]; this proof is original. -/
theorem infinite_setOf_maximal_isSolid_isContextFree_not_isRegular (hab : a ≠ b)
    (hX : ∀ c : α, c = a ∨ c = b) :
    {C : Set (List α) | Maximal IsSolid C ∧ Language.IsContextFree C ∧ ¬ Language.IsRegular C ∧
      ∀ w ∈ C, ∃ m j i n, 0 < m ∧ 0 < j ∧ 0 < i ∧ 0 < n ∧
        w = altBlockWord a b m [j, i] n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun c => pairCode a b (fun j i => 0 < j ∧ 0 < i) (· + c + 1) (fun i => max 1 (i - c)))
    (fun c c' e => ?_) fun c => ?_
  · obtain ⟨j, i, ⟨hj, hi⟩, e'⟩ :=
      (Set.ext_iff.1 e (altBlockWord a b (1 + c + 1) [1, 1] (max 1 (1 - c)))).1
        ⟨1, 1, ⟨one_pos, one_pos⟩, rfl⟩
    have := altBlockWord_inj hab (by simp) (by simp [hj, hi]) ⟨1, rfl⟩ ⟨1, rfl⟩ e'
    simp only [cons.injEq, and_true] at this
    omega
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hφ : ∀ j, 0 < j + c + 1 := fun _ => by omega
  have hγ : ∀ i, 0 < max 1 (i - c) := fun _ => by omega
  have hC := pairCode_subset (a := a) (b := b) hR hφ hγ
  obtain ⟨hτ, hτ'⟩ := II_pairCode (a := a) (b := b) hab c
  have hmax := maximal_isSolid_pairCode hab hX hR hφ hγ hτ hτ'
  refine ⟨hmax, isContextFree_II_pairCode a b c, fun hreg => ?_, ?_⟩
  · exact (isRegular_iff_of_maximal_isSolid hC hmax hτ).1 hreg rfl
  · rintro _ ⟨j, i, h, rfl⟩
    exact ⟨_, _, _, _, hφ j, h.1, h.2, hγ i, rfl⟩

end ContextFreeFamily

section Recursive

/-- A solid code `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` has positive exponents, so it
lies in `a⁺b⁺a⁺b⁺`. If `φ(j) = 0`, the word for `(j, 1)` either begins and ends with `b`, or it is
`b^j a`, an infix of the word for `(j, 2)`; if `γ(i) = 0`, the word for `(1, i)` begins and ends
with `a`. -/
private theorem pos_of_isSolid {C : Set (List α)} {φ γ : ℕ → ℕ} (hC : IsSolid C)
    (hCφγ : ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)) :
    (∀ j i, 0 < j → 0 < i → 0 < φ j ∧ 0 < γ i) ∧ C ⊆ twoOrFourBlocks a b := by
  have hw : ∀ j i, 0 < j → 0 < i → replicate (φ j) a ++ replicate j b ++ replicate i a ++
      replicate (γ i) b ∈ C := fun j i hj hi => by
    simpa [altBlockWord] using (hCφγ _).2 ⟨j, i, hj, hi, rfl⟩
  have hφ : ∀ j, 0 < j → 0 < φ j := fun j hj => Nat.pos_of_ne_zero fun h0 => by
    have h1 := hw j 1 hj one_pos
    have h2 := hw j 2 hj two_pos
    rw [h0, replicate_zero, nil_append] at h1 h2
    rcases Nat.eq_zero_or_pos (γ 1) with hg | hg
    · rw [hg, replicate_zero, append_nil] at h1
      have := congrArg length (hC.2.1 _ h1 _ h2 ⟨[], a :: replicate (γ 2) b, by simp⟩)
      simp at this
    · exact hC.replicate_append_replicate_not_mem hj hg _ h1
  have hpos : ∀ j i, 0 < j → 0 < i → 0 < φ j ∧ 0 < γ i := fun j i hj hi =>
    ⟨hφ j hj, Nat.pos_of_ne_zero fun h0 => by
      have h1 := hw 1 i one_pos hi
      rw [h0, replicate_zero, append_nil] at h1
      exact hC.replicate_append_replicate_not_mem (hφ 1 one_pos) hi _ h1⟩
  refine ⟨hpos, fun w hw => ?_⟩
  obtain ⟨j, i, hj, hi, rfl⟩ := (hCφγ w).1 hw
  exact Or.inr ⟨_, j, i, _, (hpos j i hj hi).1, hj, hi, (hpos j i hj hi).2, rfl⟩

/-- For a maximal solid code `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}`, the exponents are
positive and `γ(i) ≤ l ↔ i < φ(l)` for `i, l > 0` (from Theorem 11.9, type `II`). -/
private theorem pos_and_le_iff_of_maximal_isSolid {C : Set (List α)} {φ γ : ℕ → ℕ}
    (hmax : Maximal IsSolid C)
    (hCφγ : ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)) :
    (∀ j, 0 < j → 0 < φ j ∧ 0 < γ j) ∧ ∀ i l, 0 < i → 0 < l → (γ i ≤ l ↔ i < φ l) := by
  obtain ⟨hpos, hC⟩ := pos_of_isSolid hmax.1 hCφγ
  have hab := ne_of_maximal_isSolid hmax hC
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hφ' : ∀ j, 0 < max 1 (φ j) := fun _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hγ' : ∀ i, 0 < max 1 (γ i) := fun _ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hm : ∀ n : ℕ, 0 < n → max 1 n = n := fun _ hn => max_eq_right hn
  have he : ∀ j i, 0 < j → 0 < i → altBlockWord a b (φ j) [j, i] (γ i) =
      altBlockWord a b (max 1 (φ j)) [j, i] (max 1 (γ i)) := fun j i hj hi => by
    rw [hm _ (hpos j i hj hi).1, hm _ (hpos j i hj hi).2]
  have hCe : C = pairCode a b (fun j i => 0 < j ∧ 0 < i) (fun j => max 1 (φ j))
      (fun i => max 1 (γ i)) := Set.ext fun w => (hCφγ w).trans
    ⟨fun ⟨j, i, hj, hi, e⟩ => ⟨j, i, ⟨hj, hi⟩, e.trans (he j i hj hi)⟩,
      fun ⟨j, i, ⟨hj, hi⟩, e⟩ => ⟨j, i, hj, hi, e.trans (he j i hj hi).symm⟩⟩
  rw [hCe] at hmax hC
  have hN₁ := blockShapes_pairCode_one (a := a) (b := b) hab hR hφ' hγ'
  have hN := fun k => blockShapes_pairCode_eq_empty (a := a) (b := b)
    (φ := fun j => max 1 (φ j)) (γ := fun i => max 1 (γ i)) (k := k) hab hR
  obtain ⟨⟨hmf, -⟩, hleast, -, -⟩ := NonExtendableType.maximalHolds_of_maximal hmax hC
    (uniqueWords_pairCode hab hR hφ' hγ')
    (τ := .II) ⟨hN 0 (by omega), hN₁, fun k hk => hN k (by omega)⟩
  refine ⟨fun j hj => ⟨(hpos j 1 hj one_pos).1, (hpos 1 j one_pos hj).2⟩, fun i l hi hl => ?_⟩
  have hx : ∀ j i, 0 < j → 0 < i → ![j, i] ∈ blockShapes a b (pairCode a b
      (fun j i => 0 < j ∧ 0 < i) (fun j => max 1 (φ j)) (fun i => max 1 (γ i))) 1 :=
    fun j i hj hi => by rw [hN₁]; exact ⟨hj, hi⟩
  have hL := hleast ![1, i] (hx 1 i one_pos hi)
  rw [← hm _ (hpos 1 i one_pos hi).2, ← hm _ (hpos l 1 hl one_pos).1]
  exact ⟨fun h => hL.1.2.trans_le (hmf _ hL.1.1 _ (hx l i hl hi) h),
    fun h => hL.2 ⟨hx l i hl hi, h⟩⟩

/-- A function that is, at each positive argument `n`, the least `m` with `F n m` for a
computable relation `F` is computable; the value at `0` is a constant. -/
private theorem computable_of_isLeast {F : ℕ → ℕ → Prop}
    (hF : ComputablePred fun p : ℕ × ℕ => F p.1 p.2) {f : ℕ → ℕ}
    (hf : ∀ n, 0 < n → IsLeast {m | F n m} (f n)) : Computable f := by
  have hg : Computable fun n => f (n + 1) :=
    Cslib.ForMathlib.Computable.of_isLeast (F := fun n m => F (n + 1) m)
      (hF.comp ((Computable.succ.comp Computable.fst).pair Computable.snd))
      fun n => hf (n + 1) n.succ_pos
  exact (Computable.nat_casesOn Computable.id (Computable.const (f 0))
    (hg.comp Computable.snd).to₂).of_eq fun n => by cases n <;> rfl

variable [Primcodable α]

/-- `altBlockWord a b m [j, i] n` is computable in `(m, j, i, n)`. -/
private theorem computable_altBlockWord (a b : α) :
    Computable fun q : (ℕ × ℕ) × ℕ × ℕ => altBlockWord a b q.1.1 [q.1.2, q.2.1] q.2.2 := by
  have hrep : ∀ c : α, Primrec fun n : ℕ => replicate n c := fun c =>
    Cslib.ForMathlib.Primrec.list_replicate.comp Primrec.id (Primrec.const c)
  refine Primrec.to_comp <| (Primrec.list_append.comp (Primrec.list_append.comp
    ((hrep a).comp (Primrec.fst.comp Primrec.fst)) (Primrec.list_append.comp
      ((hrep b).comp (Primrec.snd.comp Primrec.fst)) ((hrep a).comp (Primrec.fst.comp
        Primrec.snd)))) ((hrep b).comp (Primrec.snd.comp Primrec.snd))).of_eq fun q => ?_
  simp [altBlockWord]

/-- A code `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` with computable `φ`, `γ` is recursive:
a word is compared with the words for all `j, i` up to its length. -/
private theorem computablePred_mem_of_computable {C : Set (List α)} {φ γ : ℕ → ℕ}
    (hφc : Computable φ) (hγc : Computable γ)
    (hCφγ : ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)) :
    ComputablePred (· ∈ C) := by
  have key : ∀ w, w ∈ C ↔ ∃ j < w.length + 1, ∃ i < w.length + 1,
      0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i) := fun w => by
    rw [hCφγ]
    refine ⟨fun ⟨j, i, hj, hi, e⟩ => ⟨j, ?_, i, ?_, hj, hi, e⟩, fun ⟨j, _, i, _, h⟩ => ⟨j, i, h⟩⟩
    all_goals (simp [e, altBlockWord]; omega)
  have hq : ComputablePred fun r : (List α × ℕ) × ℕ => 0 < r.1.2 ∧ 0 < r.2 ∧
      r.1.1 = altBlockWord a b (φ r.1.2) [r.1.2, r.2] (γ r.2) :=
    Cslib.ForMathlib.ComputablePred.and
      (ComputablePred.nat_lt (Computable.const 0) (Computable.snd.comp Computable.fst))
      (Cslib.ForMathlib.ComputablePred.and
        (ComputablePred.nat_lt (Computable.const 0) Computable.snd)
        (ComputablePred.eq (Computable.fst.comp Computable.fst)
          ((computable_altBlockWord a b).comp
            (((hφc.comp (Computable.snd.comp Computable.fst)).pair
              (Computable.snd.comp Computable.fst)).pair
              (Computable.snd.pair (hγc.comp Computable.snd))))))
  have hj := Cslib.ForMathlib.ComputablePred.exists_lt (α := List α × ℕ)
    (p := fun q i => 0 < q.2 ∧ 0 < i ∧ q.1 = altBlockWord a b (φ q.2) [q.2, i] (γ i)) hq
    (f := fun q => q.1.length + 1)
    ((Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)).to_comp)
  exact (Cslib.ForMathlib.ComputablePred.exists_lt (α := List α)
    (p := fun w j => ∃ i < w.length + 1,
      0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)) hj
    (f := fun w => w.length + 1)
    ((Primrec.succ.comp Primrec.list_length).to_comp)).of_eq fun w => (key w).symm

/-- If a code `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` over distinct letters is recursively
enumerable, then `φ` is computable: `φ(j)` is read off the first enumerated word of shape
`(j, 1)`. -/
private theorem computable_of_rePred_mem (hab : a ≠ b) {C : Set (List α)} {φ γ : ℕ → ℕ}
    (hCφγ : ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i))
    (hre : REPred (· ∈ C)) : Computable φ := by
  obtain ⟨R, hR, hRC⟩ := REPred.exists_computablePred hre
  have hu : Computable Nat.unpair := Primrec.unpair.to_comp
  have hw : Computable fun p : ℕ × ℕ => p.2.unpair.1.unpair :=
    hu.comp (Computable.fst.comp (hu.comp Computable.snd))
  -- the search key `n` codes `((m, q), k)`: a word `a^m b^{j+1} a b^q` and a stage `k`
  have hT : ComputablePred fun p : ℕ × ℕ => R (altBlockWord a b p.2.unpair.1.unpair.1
      [p.1 + 1, 1] p.2.unpair.1.unpair.2) p.2.unpair.2 :=
    hR.comp (((computable_altBlockWord a b).comp
      (((Computable.fst.comp hw).pair (Computable.succ.comp Computable.fst)).pair
        ((Computable.const 1).pair (Computable.snd.comp hw)))).pair
      (Computable.snd.comp (hu.comp Computable.snd)))
  obtain ⟨c, hc, hcT⟩ := ComputablePred.computable_iff.1 hT
  have e : ∀ j n, c (j, n) = true ↔ R (altBlockWord a b n.unpair.1.unpair.1 [j + 1, 1]
      n.unpair.1.unpair.2) n.unpair.2 := fun j n => (iff_of_eq (congrFun hcT (j, n))).symm
  have hψ : Computable fun j => φ (j + 1) := by
    refine Partrec.of_eq_tot ((Partrec.rfind hc.to₂.partrec₂).map
      (Computable.fst.comp hw).to₂)
      fun j => ?_
    obtain ⟨k, hk⟩ := (hRC _).1 ((hCφγ _).2 ⟨j + 1, 1, j.succ_pos, one_pos, rfl⟩)
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := fun n => c (j, n))
      (m := Nat.pair (Nat.pair (φ (j + 1)) (γ 1)) k) ((e j _).2 (by simpa using hk))
    have hTn := (e j n).1 (by simpa using Nat.rfind_spec hn)
    refine Part.mem_map_iff _ |>.2 ⟨n, hn, ?_⟩
    obtain ⟨j', i', hj', hi', h⟩ := (hCφγ _).1 ((hRC _).2 ⟨_, hTn⟩)
    have := altBlockWord_inj hab (by simp) (by simp [hj', hi']) ⟨1, rfl⟩ ⟨1, rfl⟩ h
    simp only [cons.injEq, and_true] at this
    obtain ⟨h₁, ⟨rfl, -⟩, -⟩ := this
    exact h₁
  exact (Computable.nat_casesOn Computable.id (Computable.const (φ 0))
    (hψ.comp Computable.snd).to₂).of_eq fun j => by cases j <;> rfl

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(4), pp. 594–595]** Let
`C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}` be a maximal solid code. Solidity alone puts
`C` in `a⁺b⁺a⁺b⁺` (the exponents are positive), so `C` is of type `II`. The following are
equivalent: `φ` is computable (recursive), `γ` is computable, `C` is recursively enumerable, `C`
is recursive.

Only the values `φ(j)`, `γ(i)` for `j, i > 0` enter `C`; the values at `0` are arbitrary and do
not affect computability. The source refers to [55]; this proof is original. -/
theorem tfae_computable_of_maximal_isSolid {C : Set (List α)} {φ γ : ℕ → ℕ}
    (hmax : Maximal IsSolid C)
    (hCφγ : ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i)) :
    [Computable φ, Computable γ, REPred (· ∈ C), ComputablePred (· ∈ C)].TFAE := by
  have hab := ne_of_maximal_isSolid hmax (pos_of_isSolid hmax.1 hCφγ).2
  obtain ⟨hpos, hgal⟩ := pos_and_le_iff_of_maximal_isSolid hmax hCφγ
  have hγl : ∀ i, 0 < i → IsLeast {l | 0 < l ∧ i < φ l} (γ i) := fun i hi =>
    ⟨⟨(hpos i hi).2, (hgal i _ hi (hpos i hi).2).1 le_rfl⟩, fun l ⟨hl, h⟩ => (hgal i l hi hl).2 h⟩
  have hφl : ∀ j, 0 < j → IsLeast {i | 0 < i ∧ j < γ i} (φ j) := fun j hj =>
    ⟨⟨(hpos j hj).1, not_le.1 fun h => lt_irrefl _ ((hgal _ j (hpos j hj).1 hj).1 h)⟩,
      fun i ⟨hi, h⟩ => not_lt.1 fun h' => not_le.2 h ((hgal i j hi hj).2 h')⟩
  have hs : ∀ {f g : ℕ → ℕ}, Computable f → (∀ n, 0 < n → IsLeast {m | 0 < m ∧ n < f m} (g n)) →
      Computable g := fun h => computable_of_isLeast (Cslib.ForMathlib.ComputablePred.and
    (ComputablePred.nat_lt (Computable.const 0) Computable.snd)
    (ComputablePred.nat_lt Computable.fst (h.comp Computable.snd)))
  have h12 : Computable φ → Computable γ := fun h => hs h hγl
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := fun h => hs h hφl
  tfae_have 1 → 4 := fun hφc => computablePred_mem_of_computable hφc (h12 hφc) hCφγ
  tfae_have 4 → 3 := ComputablePred.to_re
  tfae_have 3 → 1 := computable_of_rePred_mem hab hCφγ
  tfae_finish

/-- **[JurgensenKonstantinidis1997, §11, Theorem 11.10(6), p. 595]** Over the alphabet `{a, b}`,
there is a maximal solid code in `a⁺b⁺a⁺b⁺` that is not recursively enumerable. As in the
standing assumption of Theorem 11.10(4)–(6), it is of type `II` (a condition on the sets `N_k`
only, so it holds for all `f`, `g`) and of the form `C = {a^{φ(j)} b^j a^i b^{γ(i)} | 0 < j, 0 < i}`
with positive `φ`, `γ` and `γ(i) = min {l > 0 | i < φ(l)}`. The source refers to [55]; this proof
is original: the code with
`φ(j) = 2j + 1 + [the program with index j halts on 0]` and `γ(i) = min {l > 0 | i < φ(l)}` is
maximal (Theorem 11.9), and by Theorem 11.10(4) it is r.e. only if `φ`, and with it the halting
problem, is computable. -/
theorem exists_maximal_isSolid_not_rePred (hab : a ≠ b) (hX : ∀ c : α, c = a ∨ c = b) :
    ∃ C : Set (List α), Maximal IsSolid C ∧ ¬ REPred (· ∈ C) ∧
      (∀ f g, NonExtendableType.II.Holds (blockShapes a b C) f g) ∧
      ∃ φ γ : ℕ → ℕ, (∀ j, 0 < φ j) ∧ (∀ i, 0 < γ i) ∧ (∀ i l, 0 < l → (γ i ≤ l ↔ i < φ l)) ∧
        ∀ w, w ∈ C ↔ ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (γ i) := by
  classical
  let s : ℕ → ℕ := fun n =>
    if ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom then 1 else 0
  have hs : ∀ n, s n ≤ 1 := fun n => by dsimp only [s]; split_ifs <;> omega
  let φ : ℕ → ℕ := fun j => 2 * j + 1 + s j
  have hmono : Monotone φ := fun j j' h => by
    have := hs j
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · dsimp only [φ]
      omega
  have hunb : ∀ i, ∃ l, 0 < l ∧ i < φ l := fun i => ⟨i + 1, by omega, by dsimp only [φ]; omega⟩
  have hφ : ∀ j, 0 < φ j := fun j => by dsimp only [φ]; omega
  have hγ : ∀ i, 0 < Nat.find (hunb i) := fun i => (Nat.find_spec (hunb i)).1
  have hR : ∀ j i : ℕ, (0 < j ∧ 0 < i) → 0 < j ∧ 0 < i := fun _ _ h => h
  have hgal : ∀ i l, 0 < l → (Nat.find (hunb i) ≤ l ↔ i < φ l) := fun i l hl =>
    ⟨fun h => (Nat.find_spec (hunb i)).2.trans_le (hmono h), fun h => Nat.find_min' _ ⟨hl, h⟩⟩
  obtain ⟨hτ, hτ'⟩ := II_pairCode_of_le_iff (a := a) (b := b) hab hφ hγ hgal
  have hmax := maximal_isSolid_pairCode hab hX hR hφ hγ hτ hτ'
  have hCφγ : ∀ w, w ∈ pairCode a b (fun j i => 0 < j ∧ 0 < i) φ (fun i => Nat.find (hunb i)) ↔
      ∃ j i, 0 < j ∧ 0 < i ∧ w = altBlockWord a b (φ j) [j, i] (Nat.find (hunb i)) := fun w =>
    ⟨fun ⟨j, i, h, e⟩ => ⟨j, i, h.1, h.2, e⟩, fun ⟨j, i, hj, hi, e⟩ => ⟨j, i, ⟨hj, hi⟩, e⟩⟩
  refine ⟨_, hmax, fun hre => ?_, fun _ _ => hτ, φ, _, hφ, hγ, hgal, hCφγ⟩
  have hφc : Computable φ := ((tfae_computable_of_maximal_isSolid hmax hCφγ).out 3 1).1 hre
  refine ComputablePred.halting_problem 0 ((ComputablePred.eq (hφc.comp Computable.encode)
    ((Primrec.nat_add.comp (Primrec.nat_double.comp Primrec.encode)
      (Primrec.const 2)).to_comp)).of_eq fun c => ?_)
  dsimp only [φ, s]
  rw [Denumerable.ofNat_encode]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by omega⟩
  · exact ⟨fun e => by omega, fun h' => absurd h' h⟩

end Recursive

/-- Non-vacuity of `infinite_setOf_maximal_isSolid_infinite_isRegular`: its hypotheses hold for
the alphabet `Bool`. -/
private example := infinite_setOf_maximal_isSolid_infinite_isRegular Bool.false_ne_true
  (fun c => by cases c <;> simp)

/-- Non-vacuity of `infinite_setOf_maximal_isSolid_isContextFree_not_isRegular`: its hypotheses
hold for the alphabet `Bool`. -/
private example :=
  infinite_setOf_maximal_isSolid_isContextFree_not_isRegular Bool.false_ne_true
    (fun c => by cases c <;> simp)

end Cslib.Language
