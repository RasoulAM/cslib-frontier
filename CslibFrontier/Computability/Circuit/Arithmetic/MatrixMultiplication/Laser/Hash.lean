/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import CslibFrontier.Tactic.FinsetCard

/-!
# The hashing step of the laser method

This file proves the combinatorial core of the hashing step of
[Coppersmith and Winograd][CoppersmithWinograd1990], §6, pp. 259–260, which gives
[Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.2, Lemma A.2 (stated there without proof
and credited to Davie–Stothers and to Le Gall's FOCS 2012 paper): from a family `C` of *compatible*
triples of block sequences and a subfamily `G ⊆ C` of *good* ones, a random linear hash into
`ZMod p` together with a 3-AP-free set `B ⊆ ZMod p` selects a subfamily `G' ⊆ G` that is a
*matching* (no compatible triple joins the blocks of two different members of `G'`) and is large:

`p · |G| · |B| ≤ p³ · |G'| + 3 D · |G| · |B|`,

where `D` bounds, for every good triple, the number of compatible triples that share its first,
second or third block sequence
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_matching`).

The triples are abstract: an element `τ` of the type `Ω` has three block sequences
`px τ : Fin n → I`, `py τ : Fin n → J`, `pz τ : Fin n → L`, and compatibility is the tightness
relation `a (px τ t) + b (py τ t) + c (pz τ t) = 0` at every position `t`.

## The hash

For weights `w : Fin n → ZMod p` and shifts `u, v : ZMod p`, with `p` an odd prime,

* `hx α = u + ∑_t w_t a(α_t)`, `hy β = v + ∑_t w_t b(β_t)`,
* `hz γ = (u + v − ∑_t w_t c(γ_t)) / 2`,

so that `hx + hy = 2 hz` on compatible triples ([Coppersmith and
Winograd][CoppersmithWinograd1990], p. 259, equation (6)). Since `B` is 3-AP-free, a compatible
triple whose three hashes lie in `B` has three equal hashes. The bound is the first-moment
computation of [Coppersmith and Winograd][CoppersmithWinograd1990], §6, done by counting the keys
`(w, u, v)` exactly: fixing `w` determines `u` and `v` from two hash values, and a nontrivial linear
equation in `w` has at most `p^{n-1}` solutions.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.exists_matching`: a large matching
  selected by hashing.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §6
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.2
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

open Finset

variable {p n : ℕ} [Fact p.Prime] {I J L : Type*}

/-- The first hash, `u + ∑_t w_t a(α_t)`. -/
private def hx (a : I → ℤ) (w : (Fin n → ZMod p) × ZMod p × ZMod p) (α : Fin n → I) : ZMod p :=
  w.2.1 + ∑ t, w.1 t * (a (α t) : ZMod p)

/-- The second hash, `v + ∑_t w_t b(β_t)`. -/
private def hy (b : J → ℤ) (w : (Fin n → ZMod p) × ZMod p × ZMod p) (β : Fin n → J) : ZMod p :=
  w.2.2 + ∑ t, w.1 t * (b (β t) : ZMod p)

/-- The third hash, `(u + v − ∑_t w_t c(γ_t)) / 2`. -/
private def hz (c : L → ℤ) (w : (Fin n → ZMod p) × ZMod p × ZMod p) (γ : Fin n → L) : ZMod p :=
  (w.2.1 + w.2.2 - ∑ t, w.1 t * (c (γ t) : ZMod p)) * 2⁻¹

/-- On a tight triple of sequences, `hx + hy = 2 hz` ([Coppersmith and
Winograd][CoppersmithWinograd1990], p. 259, equation (6)). -/
private theorem hx_add_hy (hp2 : p ≠ 2) {a : I → ℤ} {b : J → ℤ} {c : L → ℤ}
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) {α : Fin n → I} {β : Fin n → J} {γ : Fin n → L}
    (h : ∀ t, a (α t) + b (β t) + c (γ t) = 0) :
    hx a w α + hy b w β = 2 * hz c w γ := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hc : ∀ t, (c (γ t) : ZMod p) = -((a (α t) : ZMod p) + b (β t)) := fun t => by
    have := congrArg (fun z : ℤ => (z : ZMod p)) (h t)
    push_cast at this
    linear_combination this
  simp only [hx, hy, hz, hc]
  rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  simp only [mul_neg, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib]
  ring

/-- In a 3-AP-free set, `x + y = 2 z` forces `x = z` and `y = z`. -/
private theorem eq_of_threeAPFree {R : Type*} [CommRing R] {B : Set R} (hB : ThreeAPFree B)
    {x y z : R}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (h : x + y = 2 * z) : x = z ∧ y = z := by
  have hxz : x = z := hB hx hz hy (h.trans (two_mul z))
  refine ⟨hxz, ?_⟩
  subst hxz
  linear_combination h

/-- Fixing the weights and two hash values determines the key: exactly `p^n` keys have
`hx α = r` and `hy β = s`. -/
private theorem card_hx_hy (a : I → ℤ) (b : J → ℤ) (α : Fin n → I) (β : Fin n → J)
    (r s : ZMod p) :
    (univ.filter fun w : (Fin n → ZMod p) × ZMod p × ZMod p =>
      hx a w α = r ∧ hy b w β = s).card = p ^ n := by
  have hcard : (univ : Finset (Fin n → ZMod p)).card = p ^ n := by simp [ZMod.card]
  refine Eq.trans ?_ hcard
  refine card_nbij' Prod.fst
    (fun f => (f, r - ∑ t, f t * (a (α t) : ZMod p), s - ∑ t, f t * (b (β t) : ZMod p)))
    (fun _ _ => mem_univ _) (fun f _ => ?_) (fun w hw => ?_) (fun _ _ => rfl)
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    simp [hx, hy]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    simp only [hx, hy] at hw
    obtain ⟨f, u, v⟩ := w
    simp only at hw ⊢
    rw [← hw.1, ← hw.2]
    simp

/-- A set of keys on which `w` determines the key and satisfies a nontrivial linear equation has
at most `p^{n-1}` elements. -/
private theorem card_le_of_linear (E : Finset ((Fin n → ZMod p) × ZMod p × ZMod p))
    (d : Fin n → ZMod p) (e : ZMod p) (t₀ : Fin n) (hd : d t₀ ≠ 0)
    (hlin : ∀ w ∈ E, ∑ t, w.1 t * d t = e) (hdet : ∀ w ∈ E, ∀ w' ∈ E, w.1 = w'.1 → w = w') :
    E.card ≤ p ^ (n - 1) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) t₀.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hinj : Set.InjOn (fun w : (Fin (m + 1) → ZMod p) × ZMod p × ZMod p =>
      fun i : Fin m => w.1 (t₀.succAbove i)) E := by
    intro w hw w' hw' hww
    refine hdet w hw w' hw' (funext fun t => ?_)
    rcases Fin.eq_self_or_eq_succAbove t₀ t with ht | ⟨i, rfl⟩
    · rw [ht]
      have h1 := hlin w hw
      have h2 := hlin w' hw'
      rw [Fin.sum_univ_succAbove _ t₀] at h1 h2
      have hoff : ∀ i, w.1 (t₀.succAbove i) = w'.1 (t₀.succAbove i) :=
        fun i => congrFun hww i
      simp only [hoff] at h1
      have : (w.1 t₀ - w'.1 t₀) * d t₀ = 0 := by linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd)
    · exact congrFun hww i
  calc E.card ≤ (univ : Finset (Fin m → ZMod p)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    _ = p ^ (m + 1 - 1) := by simp [ZMod.card]

/-- Two keys with the same weights and the same two hash values on `α`, `β` are equal. -/
private theorem eq_of_hx_hy {a : I → ℤ} {b : J → ℤ} {α : Fin n → I} {β : Fin n → J}
    {w w' : (Fin n → ZMod p) × ZMod p × ZMod p} (h₁ : hx a w α = hx a w' α)
    (h₂ : hy b w β = hy b w' β) (h : w.1 = w'.1) : w = w' := by
  obtain ⟨f, u, v⟩ := w
  obtain ⟨f', u', v'⟩ := w'
  simp only [hx, hy] at h h₁ h₂
  subst h
  have hu : u = u' := by linear_combination h₁
  have hv : v = v' := by linear_combination h₂
  rw [hu, hv]

/-- The keys with `hx α = r`, `hy β = r`, `f w = r` and `g w = r`, where these four equations
force a nontrivial linear equation `∑_t w_t d_t = 0` (`d t₀ ≠ 0`), number at most `p^{n-1}`. -/
private theorem card_hx_hy_le_of_linear {a : I → ℤ} {b : J → ℤ} (α : Fin n → I) (β : Fin n → J)
    (r : ZMod p) (f g : (Fin n → ZMod p) × ZMod p × ZMod p → ZMod p) (d : Fin n → ZMod p)
    (t₀ : Fin n) (hd : d t₀ ≠ 0)
    (hf : ∀ w, hx a w α = r → hy b w β = r → f w = r → g w = r → ∑ t, w.1 t * d t = 0) :
    (univ.filter fun w : (Fin n → ZMod p) × ZMod p × ZMod p =>
      hx a w α = r ∧ hy b w β = r ∧ f w = r ∧ g w = r).card ≤ p ^ (n - 1) := by
  refine card_le_of_linear _ d 0 t₀ hd (fun w hw => ?_) (fun w hw w' hw' hww => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hf w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    exact eq_of_hx_hy (hw.1.trans hw'.1.symm) (hw.2.1.trans hw'.2.1.symm) hww

/-- If `(α, β) ≠ (α', β')`, at most `p^{n-1}` keys give all four hashes `hx α`, `hy β`, `hx α'`,
`hy β'` the value `r`. -/
private theorem card_hx_hy_hx_hy_le {a : I → ℤ} {b : J → ℤ}
    (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) {α α' : Fin n → I} {β β' : Fin n → J}
    (r : ZMod p) (h : α ≠ α' ∨ β ≠ β') :
    (univ.filter fun w : (Fin n → ZMod p) × ZMod p × ZMod p => hx a w α = r ∧ hy b w β = r ∧
      hx a w α' = r ∧ hy b w β' = r).card ≤ p ^ (n - 1) := by
  rcases h with h | h <;> obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp h
  · refine card_hx_hy_le_of_linear _ _ r _ _ (fun t => (a (α t) : ZMod p) - a (α' t)) t₀
      (sub_ne_zero.mpr fun h => ht₀ (ha h)) fun w h₁ _ h₃ _ => ?_
    simp only [hx, mul_sub, Finset.sum_sub_distrib] at h₁ h₃ ⊢
    linear_combination h₁ - h₃
  · refine card_hx_hy_le_of_linear _ _ r _ _ (fun t => (b (β t) : ZMod p) - b (β' t)) t₀
      (sub_ne_zero.mpr fun h => ht₀ (hb h)) fun w _ h₂ _ h₄ => ?_
    simp only [hy, mul_sub, Finset.sum_sub_distrib] at h₂ h₄ ⊢
    linear_combination h₂ - h₄

section Matching

variable {Ω : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq Ω]
  {a : I → ℤ} {b : J → ℤ} {c : L → ℤ} {px : Ω → Fin n → I} {py : Ω → Fin n → J}
  {pz : Ω → Fin n → L} {C G : Finset Ω} {B : Finset (ZMod p)}

/-- `τ'` is a partner of `τ`: a different triple sharing one of its three sequences. -/
private def IsPartner (px : Ω → Fin n → I) (py : Ω → Fin n → J) (pz : Ω → Fin n → L)
    (τ τ' : Ω) : Prop :=
  τ' ≠ τ ∧ (px τ' = px τ ∨ py τ' = py τ ∨ pz τ' = pz τ)

private instance (τ : Ω) : DecidablePred (IsPartner px py pz τ) := fun _ => by
  unfold IsPartner
  infer_instance

/-- The three hashes of `τ` under the key `w` lie in `B`. -/
private def HashInB (a : I → ℤ) (b : J → ℤ) (c : L → ℤ) (B : Finset (ZMod p))
    (px : Ω → Fin n → I) (py : Ω → Fin n → J) (pz : Ω → Fin n → L)
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) (τ : Ω) : Prop :=
  hx a w (px τ) ∈ B ∧ hy b w (py τ) ∈ B ∧ hz c w (pz τ) ∈ B

private instance (w : (Fin n → ZMod p) × ZMod p × ZMod p) :
    DecidablePred (HashInB a b c B px py pz w) := fun _ => by
  unfold HashInB
  infer_instance

/-- The good triples retained by the key `w`: `hx ∈ B` and `hy = hx`. -/
private def retained (a : I → ℤ) (b : J → ℤ) (B : Finset (ZMod p))
    (px : Ω → Fin n → I) (py : Ω → Fin n → J) (G : Finset Ω)
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) : Finset Ω :=
  G.filter fun τ => hx a w (px τ) ∈ B ∧ hy b w (py τ) = hx a w (px τ)

/-- The compatible partners of `τ` whose hashes under `w` lie in `B`. -/
private def bad (a : I → ℤ) (b : J → ℤ) (c : L → ℤ) (B : Finset (ZMod p))
    (px : Ω → Fin n → I) (py : Ω → Fin n → J) (pz : Ω → Fin n → L) (C : Finset Ω)
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) (τ : Ω) : Finset Ω :=
  C.filter fun τ' => IsPartner px py pz τ τ' ∧ HashInB a b c B px py pz w τ'

/-- The retained triples without bad partners. -/
private def kept (a : I → ℤ) (b : J → ℤ) (c : L → ℤ) (B : Finset (ZMod p))
    (px : Ω → Fin n → I) (py : Ω → Fin n → J) (pz : Ω → Fin n → L) (C G : Finset Ω)
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) : Finset Ω :=
  (retained a b B px py G w).filter fun τ => bad a b c B px py pz C w τ = ∅

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq Ω] in
/-- A retained compatible triple has three equal hashes. -/
private theorem hz_eq_of_mem_retained (hp2 : p ≠ 2) (hGC : G ⊆ C)
    (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    {w : (Fin n → ZMod p) × ZMod p × ZMod p} {τ : Ω} (hτ : τ ∈ retained a b B px py G w) :
    hz c w (pz τ) = hx a w (px τ) := by
  simp only [retained, mem_filter] at hτ
  have := hx_add_hy hp2 w (htight τ (hGC hτ.1))
  rw [hτ.2.2] at this
  exact mul_left_cancel₀ (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))
    (this.symm.trans (two_mul _).symm)

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq Ω] in
/-- A compatible triple with its three hashes in `B` has three equal hashes. -/
private theorem hashes_eq_of_hashInB (hp2 : p ≠ 2) (hB : ThreeAPFree (B : Set (ZMod p)))
    (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    {w : (Fin n → ZMod p) × ZMod p × ZMod p} {τ : Ω} (hτ : τ ∈ C)
    (hin : HashInB a b c B px py pz w τ) :
    hy b w (py τ) = hx a w (px τ) ∧ hz c w (pz τ) = hx a w (px τ) := by
  obtain ⟨h1, h3⟩ := eq_of_threeAPFree hB hin.1 hin.2.1 hin.2.2 (hx_add_hy hp2 w (htight τ hτ))
  exact ⟨h3.trans h1.symm, h1.symm⟩

/-- The kept families are matchings. -/
private theorem kept_isMatching (hp2 : p ≠ 2) (hGC : G ⊆ C)
    (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    (w : (Fin n → ZMod p) × ZMod p × ZMod p) :
    ∀ τ₁ ∈ kept a b c B px py pz C G w, ∀ τ₂ ∈ kept a b c B px py pz C G w,
      ∀ τ₃ ∈ kept a b c B px py pz C G w, ∀ ρ ∈ C, px ρ = px τ₁ → py ρ = py τ₂ →
        pz ρ = pz τ₃ → τ₁ = τ₂ ∧ τ₂ = τ₃ := by
  intro τ₁ h₁ τ₂ h₂ τ₃ h₃ ρ hρ e₁ e₂ e₃
  have r₁ := (mem_filter.mp (mem_filter.mp h₁).1).2
  have r₂ := (mem_filter.mp (mem_filter.mp h₂).1).2
  have hρB : HashInB a b c B px py pz w ρ := by
    refine ⟨e₁ ▸ r₁.1, e₂ ▸ r₂.2 ▸ r₂.1, ?_⟩
    have r₃ := (mem_filter.mp h₃).1
    rw [e₃, hz_eq_of_mem_retained hp2 hGC htight r₃]
    exact (mem_filter.mp r₃).2.1
  have key : ∀ τ ∈ kept a b c B px py pz C G w,
      (px ρ = px τ ∨ py ρ = py τ ∨ pz ρ = pz τ) → ρ = τ := by
    intro τ hτ hsh
    by_contra hne
    have hmem : ρ ∈ bad a b c B px py pz C w τ := mem_filter.mpr ⟨hρ, ⟨hne, hsh⟩, hρB⟩
    rw [(mem_filter.mp hτ).2] at hmem
    exact notMem_empty _ hmem
  have k₂ := key τ₂ h₂ (Or.inr (Or.inl e₂))
  exact ⟨(key τ₁ h₁ (Or.inl e₁)).symm.trans k₂, k₂.symm.trans (key τ₃ h₃ (Or.inr (Or.inr e₃)))⟩

/-- Each retained triple is kept unless it has a bad partner. -/
private theorem card_retained_le (w : (Fin n → ZMod p) × ZMod p × ZMod p) :
    (retained a b B px py G w).card ≤ (kept a b c B px py pz C G w).card +
      ∑ τ ∈ retained a b B px py G w, (bad a b c B px py pz C w τ).card := by
  calc (retained a b B px py G w).card = ∑ τ ∈ retained a b B px py G w, 1 := by simp
    _ ≤ ∑ τ ∈ retained a b B px py G w,
          ((if bad a b c B px py pz C w τ = ∅ then 1 else 0) +
            (bad a b c B px py pz C w τ).card) := by
        refine sum_le_sum fun τ _ => ?_
        by_cases h : bad a b c B px py pz C w τ = ∅
        · simp [h]
        · have := card_pos.mpr (ne_empty_iff_nonempty.mp h)
          simp only [h, ite_false, zero_add]
          omega
    _ = _ := by rw [sum_add_distrib, kept, card_filter]

omit [DecidableEq I] [DecidableEq J] [DecidableEq Ω] in
/-- The first moment of the retained triples: `∑_w |R_w| = |G| |B| p^n`. -/
private theorem sum_card_retained :
    ∑ w, (retained a b B px py G w).card = G.card * B.card * p ^ n := by
  have hτ : ∀ τ, (univ.filter fun w : (Fin n → ZMod p) × ZMod p × ZMod p =>
      hx a w (px τ) ∈ B ∧ hy b w (py τ) = hx a w (px τ)).card = B.card * p ^ n := by
    intro τ
    rw [card_eq_sum_card_fiberwise (f := fun w => hx a w (px τ)) (t := B)
      fun w hw => (mem_filter.mp hw).2.1, sum_congr rfl fun r hr => ?_, sum_const, smul_eq_mul]
    rw [← card_hx_hy a b (px τ) (py τ) r r]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h', h.trans h'⟩, fun ⟨h, h'⟩ => ⟨⟨h ▸ hr, h'.trans h.symm⟩, h⟩⟩
  simp only [retained, card_filter]
  rw [sum_comm, sum_congr rfl fun τ _ => by rw [← card_filter, hτ τ], sum_const, smul_eq_mul,
    mul_assoc]

/-- A partner pair is hit by at most `|B| p^{n-1}` keys. -/
private theorem card_keys_pair_le (hp2 : p ≠ 2) (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) (hB : ThreeAPFree (B : Set (ZMod p)))
    (hGC : G ⊆ C) (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    (hxy : ∀ τ ∈ C, ∀ τ' ∈ C, px τ = px τ' → py τ = py τ' → τ = τ')
    {τ τ' : Ω} (hτ : τ ∈ G) (hτ' : τ' ∈ C) (hsh : IsPartner px py pz τ τ') :
    (univ.filter fun w => τ ∈ retained a b B px py G w ∧
      τ' ∈ bad a b c B px py pz C w τ).card ≤ B.card * p ^ (n - 1) := by
  let E : ZMod p → Finset ((Fin n → ZMod p) × ZMod p × ZMod p) := fun r =>
    univ.filter fun w => hx a w (px τ) = r ∧ hy b w (py τ) = r ∧ hx a w (px τ') = r ∧
      hy b w (py τ') = r
  have hsub : (univ.filter fun w => τ ∈ retained a b B px py G w ∧
      τ' ∈ bad a b c B px py pz C w τ) ⊆ B.biUnion E := by
    intro w hw
    obtain ⟨hR, hBad⟩ := (mem_filter.mp hw).2
    have hR' := (mem_filter.mp hR).2
    obtain ⟨hy', hz'⟩ := hashes_eq_of_hashInB hp2 hB htight hτ' (mem_filter.mp hBad).2.2
    have hr : hx a w (px τ') = hx a w (px τ) := by
      rcases hsh.2 with h | h | h
      · rw [h]
      · rw [← hy', h, hR'.2]
      · rw [← hz', h, hz_eq_of_mem_retained hp2 hGC htight hR]
    exact mem_biUnion.mpr ⟨_, hR'.1, mem_filter.mpr ⟨mem_univ _, rfl, hR'.2, hr, hy'.trans hr⟩⟩
  have hne : px τ ≠ px τ' ∨ py τ ≠ py τ' := by
    by_contra! h
    exact hsh.1 (hxy τ' hτ' τ (hGC hτ) h.1.symm h.2.symm)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun r _ => card_hx_hy_hx_hy_le ha hb r hne

/-- A good triple has at most `3 D` partners. -/
private theorem card_partners_le {D : ℕ} {τ : Ω}
    (hDx : (C.filter fun τ' => px τ' = px τ).card ≤ D)
    (hDy : (C.filter fun τ' => py τ' = py τ).card ≤ D)
    (hDz : (C.filter fun τ' => pz τ' = pz τ).card ≤ D) :
    (C.filter (IsPartner px py pz τ)).card ≤ 3 * D := by
  have hsub : C.filter (IsPartner px py pz τ) ⊆ (C.filter fun τ' => px τ' = px τ) ∪
      ((C.filter fun τ' => py τ' = py τ) ∪ (C.filter fun τ' => pz τ' = pz τ)) := by
    intro τ' h
    obtain ⟨hC, -, hs⟩ := mem_filter.mp h
    simp only [mem_union, mem_filter]
    tauto
  finset_card

/-- `∑_{τ ∈ R_w} |Bad_w τ|` counts the pairs `(τ, τ')` with `τ ∈ R_w` and `τ' ∈ Bad_w τ`. -/
private theorem sum_card_bad_eq (w : (Fin n → ZMod p) × ZMod p × ZMod p) :
    ∑ τ ∈ retained a b B px py G w, (bad a b c B px py pz C w τ).card =
      ∑ τ ∈ G, ∑ τ' ∈ C, if τ ∈ retained a b B px py G w ∧
        τ' ∈ bad a b c B px py pz C w τ then 1 else 0 := by
  have hR : retained a b B px py G w = G.filter (· ∈ retained a b B px py G w) := by
    ext τ
    simp only [mem_filter, retained]
    tauto
  rw [hR, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  split_ifs with h
  · rw [card_eq_sum_ones, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext τ'
    simp only [mem_filter, bad, h]
    tauto
  · simp [h]

/-- The first moment of the bad partners. -/
private theorem sum_sum_card_bad_le (hp2 : p ≠ 2)
    (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) (hB : ThreeAPFree (B : Set (ZMod p)))
    (hGC : G ⊆ C) (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    (hxy : ∀ τ ∈ C, ∀ τ' ∈ C, px τ = px τ' → py τ = py τ' → τ = τ') {D : ℕ}
    (hD : ∀ τ ∈ G, (C.filter (IsPartner px py pz τ)).card ≤ 3 * D) :
    ∑ w, ∑ τ ∈ retained a b B px py G w, (bad a b c B px py pz C w τ).card ≤
      G.card * (3 * D * (B.card * p ^ (n - 1))) := by
  simp only [sum_card_bad_eq]
  rw [sum_comm]
  calc ∑ τ ∈ G, ∑ w, ∑ τ' ∈ C, (if τ ∈ retained a b B px py G w ∧
        τ' ∈ bad a b c B px py pz C w τ then 1 else 0)
      = ∑ τ ∈ G, ∑ τ' ∈ C, (univ.filter fun w => τ ∈ retained a b B px py G w ∧
          τ' ∈ bad a b c B px py pz C w τ).card :=
        sum_congr rfl fun τ _ => by
          rw [sum_comm]
          exact sum_congr rfl fun τ' _ => (card_filter _ _).symm
    _ ≤ ∑ τ ∈ G, ∑ τ' ∈ C, if IsPartner px py pz τ τ' then B.card * p ^ (n - 1) else 0 := by
        refine sum_le_sum fun τ hτ => sum_le_sum fun τ' hτ' => ?_
        split_ifs with h
        · exact card_keys_pair_le hp2 ha hb hB hGC htight hxy hτ hτ' h
        · refine le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun w _ hw => ?_))
          exact h (mem_filter.mp hw.2).2.1
    _ ≤ ∑ τ ∈ G, 3 * D * (B.card * p ^ (n - 1)) := sum_le_sum fun τ hτ => by
        rw [← sum_filter, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hD τ hτ)
    _ = _ := by rw [sum_const, smul_eq_mul]

end Matching

/-- **The hashing step of the laser method** ([Coppersmith and Winograd][CoppersmithWinograd1990],
§6, pp. 259–260; [Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.2, Lemma A.2). Let `p` be a
prime, `B ⊆ ZMod p` a 3-AP-free set, and `C` a finite family of triples of block sequences that
are tight for `a`, `b`, `c`, where `a` and `b` are injective modulo `p`, and a triple of `C` is
determined by its first two sequences. Let `G ⊆ C` be such that, for every `τ ∈ G`, at most `D`
members of `C` share the first (respectively second, third) sequence of `τ`. Then there is a
subfamily `G' ⊆ G` that is a matching for `C`, in the sense that a member of `C` whose three
sequences are those of `τ₁, τ₂, τ₃ ∈ G'` has `τ₁ = τ₂ = τ₃`, with
`p · |G| · |B| ≤ p³ · |G'| + 3 D · |G| · |B|`. -/
theorem exists_matching [DecidableEq I] [DecidableEq J] [DecidableEq L] {Ω : Type*}
    {a : I → ℤ} {b : J → ℤ} {c : L → ℤ}
    (ha : Function.Injective fun i => (a i : ZMod p))
    (hb : Function.Injective fun j => (b j : ZMod p)) (px : Ω → Fin n → I)
    (py : Ω → Fin n → J) (pz : Ω → Fin n → L) {C G : Finset Ω} (hGC : G ⊆ C)
    (htight : ∀ τ ∈ C, ∀ t, a (px τ t) + b (py τ t) + c (pz τ t) = 0)
    (hxy : ∀ τ ∈ C, ∀ τ' ∈ C, px τ = px τ' → py τ = py τ' → τ = τ')
    {B : Finset (ZMod p)} (hB : ThreeAPFree (B : Set (ZMod p))) {D : ℕ}
    (hDx : ∀ τ ∈ G, (C.filter fun τ' => px τ' = px τ).card ≤ D)
    (hDy : ∀ τ ∈ G, (C.filter fun τ' => py τ' = py τ).card ≤ D)
    (hDz : ∀ τ ∈ G, (C.filter fun τ' => pz τ' = pz τ).card ≤ D) :
    ∃ G' ⊆ G, (∀ τ₁ ∈ G', ∀ τ₂ ∈ G', ∀ τ₃ ∈ G', ∀ ρ ∈ C, px ρ = px τ₁ → py ρ = py τ₂ →
        pz ρ = pz τ₃ → τ₁ = τ₂ ∧ τ₂ = τ₃) ∧
      p * (G.card * B.card) ≤ p ^ 3 * G'.card + 3 * D * (G.card * B.card) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hG : ∀ τ ∈ G, ∀ τ' ∈ G, τ = τ' := fun τ h τ' h' =>
      hxy τ (hGC h) τ' (hGC h') (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    refine ⟨G, subset_rfl, fun τ₁ h₁ τ₂ h₂ τ₃ h₃ _ _ _ _ _ => ⟨hG _ h₁ _ h₂, hG _ h₂ _ h₃⟩, ?_⟩
    have hBp : B.card ≤ p := (card_le_univ B).trans (by simp [ZMod.card])
    calc p * (G.card * B.card) ≤ p ^ 2 * G.card := by
          nlinarith [Nat.mul_le_mul_left (p * G.card) hBp]
      _ ≤ p ^ 3 * G.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (by norm_num))
      _ ≤ _ := Nat.le_add_right _ _
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    rcases G.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
    · simp
    have hτC : τ ∈ C.filter fun τ' => px τ' = px τ := mem_filter.mpr ⟨hGC hτ, rfl⟩
    have hD : 1 ≤ D := (card_pos.mpr ⟨τ, hτC⟩).trans_le (hDx τ hτ)
    nlinarith [Nat.zero_le (G.card * B.card)]
  let G' := kept a b c B px py pz C G
  have htotal : G.card * B.card * p ^ n ≤
      ∑ w, (G' w).card + G.card * (3 * D * (B.card * p ^ (n - 1))) := by
    calc G.card * B.card * p ^ n = ∑ w, (retained a b B px py G w).card :=
          sum_card_retained.symm
      _ ≤ ∑ w, ((G' w).card + ∑ τ ∈ retained a b B px py G w,
            (bad a b c B px py pz C w τ).card) := sum_le_sum fun w _ => card_retained_le w
      _ ≤ _ := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left (sum_sum_card_bad_le hp2 ha hb hB hGC htight hxy
            fun τ hτ => card_partners_le (hDx τ hτ) (hDy τ hτ) (hDz τ hτ)) _
  have hcard : (univ : Finset ((Fin n → ZMod p) × ZMod p × ZMod p)).card = p ^ n * (p * p) := by
    simp [card_univ, Fintype.card_prod, ZMod.card]
  obtain ⟨w₀, -, hw₀⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun _ => p * (G.card * B.card)) (g := fun w => p ^ 3 * (G' w).card +
      3 * D * (G.card * B.card)) (by
    rw [sum_const, hcard, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, hcard, smul_eq_mul]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ] at htotal ⊢
    nlinarith [Nat.mul_le_mul_left (p * p * p) htotal])
  exact ⟨G' w₀, fun τ hτ => (mem_filter.mp (mem_filter.mp hτ).1).1,
    kept_isMatching hp2 hGC htight w₀, hw₀⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser
