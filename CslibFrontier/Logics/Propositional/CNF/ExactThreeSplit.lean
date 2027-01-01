/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ExactThree
public import CslibFrontier.Logics.Propositional.CNF.Tautology
public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Width-three and exact-width-three CNF splitting

Sharpens the clause-splitting construction `Cslib.Logic.PL.CNF.to3CNF` to establish
[O'Donnell, Exercise 7.11][ODonnell2014]:

1. **Exercise 7.11(a):** For any CNF `φ` of size `s` and width `w ≥ 3`, `φ.to3CNF` has at most
   `(w - 2) * s` clauses of width at most `3`, uses at most `(w - 3) * s` auxiliary variables
   `(i, j)` with `i < s` and `j < w - 3`, and satisfies the pointwise equivalence
   `φ.eval σ = true ↔ ∃ π, φ.to3CNF.eval (Sum.elim σ π) = true`
   (`CNF.length_to3CNF_le_of_width`, `CNF.card_auxVars_to3CNF_le`,
   `CNF.exists_widthThree_equiv`).
2. **Exercise 7.11(b):** Dropping tautological clauses (`CNF.isTautClause`) and duplicate literals
   (`List.dedup`) via `CNF.simplify`, splitting wide clauses via `CNF.to3CNF`, and padding clauses
   of width `< 3` with three fresh auxiliary variables `Fin 3` (`Clause.padExact3`,
   `CNF.toExactThreeDistinct`) yields a polynomial-time transformation
   (`CNF.isPolyTime_toExactThreeDistinct`) producing an equivalent exact-width-3 CNF with **three
   pairwise distinct variables per clause** (`CNF.isExactThreeDistinct_toExactThreeDistinct`), at
   most `(w - 2) * s + 7 * s` clauses, and at most `(w - 3) * s + 3` auxiliary variables
   (`CNF.exists_exactThreeDistinct_equiv`).

## Main definitions

* `Cslib.Logic.PL.CNF.simplify`: tautology deletion and duplicate-literal removal.
* `Cslib.Logic.PL.Clause.padExact3`: exact-3 distinct-variable padding of clauses of width `≤ 3`.
* `Cslib.Logic.PL.CNF.toExactThreeDistinct`: full width-`w` to exact-3 distinct-variable CNF split.

## Main results

* `Cslib.Logic.PL.CNF.length_to3CNF_le_of_width`, `Cslib.Logic.PL.CNF.card_auxVars_to3CNF_le`,
  `Cslib.Logic.PL.CNF.exists_widthThree_equiv`: Exercise 7.11(a).
* `Cslib.Logic.PL.CNF.isExactThreeDistinct_toExactThreeDistinct`,
  `Cslib.Logic.PL.CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct`,
  `Cslib.Logic.PL.CNF.length_toExactThreeDistinct_le`,
  `Cslib.Logic.PL.CNF.exists_exactThreeDistinct_equiv`,
  `Cslib.Logic.PL.CNF.isPolyTime_toExactThreeDistinct`: Exercise 7.11(b).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §7.5, Exercise 7.11, pp. 196–197.
-/

@[expose] public section

namespace Cslib.Logic.PL

open Turing.MultiTapeTM ComputableInPolyTime

variable {V W : Type*}

/-! ### Exercise 7.11(a): Clause count and auxiliary variable bounds for `to3CNF` -/

/-- Every clause of width at most `w` (`w ≥ 3`) splits into at most `w - 2` width-3 clauses, so
`φ.to3CNF` has at most `(w - 2) * φ.length` clauses. -/
theorem CNF.length_to3CNF_le_of_width {φ : CNF V} {w : ℕ} (hw : 3 ≤ w)
    (hwidth : ∀ c ∈ φ, c.length ≤ w) : φ.to3CNF.length ≤ (w - 2) * φ.length := by
  rw [CNF.length_to3CNF]
  induction φ with
  | nil => simp
  | cons c rest ih =>
    have hc : c.length ≤ w := hwidth c List.mem_cons_self
    have hrest := ih fun d hd => hwidth d (List.mem_cons_of_mem c hd)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Auxiliary indices occurring in `Clause.splitAux` lie strictly in `[j, j + rest.length - 2)`. -/
private theorem Clause.mem_vars_splitAux_inr_lt {i : ℕ} (j : ℕ) (carry : Literal (V ⊕ (ℕ × ℕ)))
    (rest : Clause (V ⊕ (ℕ × ℕ)))
    (hcarry : ∀ p, carry.1 = Sum.inr p → p.1 = i ∧ p.2 < j)
    (hrest : ∀ l ∈ rest, ∀ p, l.1 ≠ Sum.inr p) :
    ∀ p, Sum.inr p ∈ (Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest).vars →
      p.1 = i ∧ p.2 < j + (rest.length - 2) := by
  fun_induction Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest with
  | case1 j carry b c d rest' ih =>
    intro p hp
    obtain ⟨cl, hcl, s, hlit⟩ := CNF.mem_vars.1 hp
    rcases List.mem_cons.1 hcl with rfl | hcl
    · rcases List.mem_cons.1 hlit with h1 | h2
      · have h := hcarry p (congrArg Prod.fst h1.symm)
        exact ⟨h.1, by simp only [List.length_cons]; omega⟩
      · rcases List.mem_cons.1 h2 with h2 | h3
        · exact absurd (congrArg Prod.fst h2.symm) (hrest b List.mem_cons_self p)
        · rcases p with ⟨i', j'⟩
          have h := Sum.inr.inj (congrArg Prod.fst (List.mem_singleton.1 h3))
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, by simp only [List.length_cons]; omega⟩
    · have hrec := ih (fun q hq => by
          rcases q with ⟨i', j'⟩
          have h := Sum.inr.inj hq
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, by omega⟩)
        (fun l hl => hrest l (List.mem_cons_of_mem b hl))
        p (CNF.mem_vars.2 ⟨cl, hcl, s, hlit⟩)
      exact ⟨hrec.1, by simp only [List.length_cons] at hrec ⊢; omega⟩
  | case2 j carry rest' _ =>
    intro p hp
    obtain ⟨cl, hcl, _, hlit⟩ := CNF.mem_vars.1 hp
    rw [List.mem_singleton.1 hcl] at hlit
    rcases List.mem_cons.1 hlit with h1 | h2
    · have h := hcarry p (congrArg Prod.fst h1.symm)
      exact ⟨h.1, by omega⟩
    · exact absurd rfl (hrest (Sum.inr p, _) h2 p)

/-- Every auxiliary variable `Sum.inr (i, k)` occurring in `φ.to3CNF` has clause index
`i < φ.length` and chain index `k < (φ.getD i []).length - 3`. -/
theorem CNF.mem_vars_to3CNF_inr_lt {φ : CNF V} {p : ℕ × ℕ} (hp : Sum.inr p ∈ φ.to3CNF.vars) :
    p.1 < φ.length ∧ p.2 < (φ.getD p.1 []).length - 3 := by
  obtain ⟨d, hd, s, hlit⟩ := CNF.mem_vars.1 hp
  obtain ⟨⟨c, i⟩, hci, hd⟩ := List.mem_flatMap.1 hd
  rw [List.mem_zipIdx_iff_getElem?] at hci
  have hget : φ[i]? = some c := by simpa using hci
  have hi : i < φ.length := (List.getElem?_eq_some_iff.1 hget).1
  cases c with
  | nil =>
    simp only [Clause.relabel, List.map_nil, Clause.split3, List.mem_singleton] at hd
    subst d
    simp at hlit
  | cons a rest =>
    have hsplit : Sum.inr p ∈ (Clause.splitAux (fun k => Sum.inr (i, k)) 0
        (Prod.map Sum.inl id a) (Clause.relabel Sum.inl rest)).vars :=
      CNF.mem_vars.2 ⟨d, hd, s, hlit⟩
    have h := Clause.mem_vars_splitAux_inr_lt (i := i) 0 (Prod.map Sum.inl id a)
      (Clause.relabel Sum.inl rest) (fun _ hq => absurd hq (by simp))
      (fun l hl _ => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; simp) p hsplit
    have hgd : φ.getD p.1 [] = a :: rest := by
      rw [h.1, List.getD_eq_getElem?_getD, hget]
      rfl
    refine ⟨h.1.symm ▸ hi, ?_⟩
    have h2 : p.2 < rest.length - 2 := by simpa [Clause.length_relabel] using h.2
    rw [hgd, List.length_cons]
    omega

/-- Auxiliary variable `(i, k)` occurring in `φ.to3CNF` satisfies `i < φ.length ∧ k < w - 3`
whenever every clause of `φ` has width at most `w`. -/
theorem CNF.mem_vars_to3CNF_inr_lt_of_width {φ : CNF V} {w : ℕ}
    (hwidth : ∀ c ∈ φ, c.length ≤ w) {p : ℕ × ℕ} (hp : Sum.inr p ∈ φ.to3CNF.vars) :
    p.1 < φ.length ∧ p.2 < w - 3 := by
  have hlt := CNF.mem_vars_to3CNF_inr_lt hp
  have hmem : φ.getD p.1 [] ∈ φ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt.1]
    exact List.getElem_mem hlt.1
  have hcw := hwidth _ hmem
  exact ⟨hlt.1, by omega⟩

/-- **Exercise 7.11(a), auxiliary variable count:** if every clause of `φ` has width at most `w`,
then `φ.to3CNF` mentions at most `(w - 3) * φ.length` distinct auxiliary variables. -/
theorem CNF.card_auxVars_to3CNF_le {φ : CNF V} {w : ℕ} (hwidth : ∀ c ∈ φ, c.length ≤ w) :
    (φ.to3CNF.vars.filterMap Sum.getRight?).toFinset.card ≤ (w - 3) * φ.length := by
  have hsub : (φ.to3CNF.vars.filterMap Sum.getRight?).toFinset ⊆
      Finset.range φ.length ×ˢ Finset.range (w - 3) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filterMap] at hp
    rcases hp with ⟨x, hx, hxp⟩
    cases x with
    | inl _ => simp at hxp
    | inr q =>
      simp only [Sum.getRight?, Option.some.injEq] at hxp
      subst hxp
      have hlt := CNF.mem_vars_to3CNF_inr_lt_of_width hwidth hx
      exact Finset.mem_product.2 ⟨Finset.mem_range.2 hlt.1, Finset.mem_range.2 hlt.2⟩
  calc
    (φ.to3CNF.vars.filterMap Sum.getRight?).toFinset.card
      ≤ (Finset.range φ.length ×ˢ Finset.range (w - 3)).card := Finset.card_le_card hsub
    _ = (w - 3) * φ.length := by simp [Finset.card_product, Nat.mul_comm]

/-- Pointwise equivalence of `CNF.to3CNF`: `σ` satisfies `φ` iff `σ` extends to a satisfying
assignment of `φ.to3CNF`. -/
theorem CNF.eval_eq_true_iff_exists_eval_to3CNF (φ : CNF V) (σ : V → Bool) :
    φ.eval σ = true ↔ ∃ π : ℕ × ℕ → Bool, φ.to3CNF.eval (Sum.elim σ π) = true := by
  constructor
  · intro hσ
    exact ⟨fun p => Clause.eval σ ((φ.getD p.1 []).drop (p.2 + 2)),
      CNF.eval_to3CNF_to3CNFAssignment hσ⟩
  · rintro ⟨π, hπ⟩
    simpa [Function.comp_def] using CNF.eval_comp_inl_of_eval_to3CNF hπ

/-- **Width-3 CNF splitting** [O'Donnell, Exercise 7.11(a)][ODonnell2014].
Every CNF `φ` of size `s` and width `w ≥ 3` over variables `V` has a pointwise equivalent
width-3 CNF `φ'` of size at most `(w - 2) * s` using `ℓ ≤ (w - 3) * s` auxiliary variables. -/
theorem CNF.exists_widthThree_equiv {φ : CNF V} {w : ℕ} (hw : 3 ≤ w)
    (hwidth : ∀ c ∈ φ, c.length ≤ w) :
    ∃ (ℓ : ℕ) (φ' : CNF (V ⊕ Fin ℓ)),
      ℓ ≤ (w - 3) * φ.length ∧
      φ'.length ≤ (w - 2) * φ.length ∧
      (∀ c ∈ φ', c.length ≤ 3) ∧
      ∀ σ : V → Bool, φ.eval σ = true ↔ ∃ π : Fin ℓ → Bool, φ'.eval (Sum.elim σ π) = true := by
  let ℓ : ℕ := φ.length * (w - 3)
  by_cases hℓ : ℓ = 0
  · refine ⟨0, φ.relabel Sum.inl, Nat.zero_le _, ?_, ?_, ?_⟩
    · rw [CNF.relabel, List.length_map]
      calc φ.length = 1 * φ.length := (Nat.one_mul _).symm
        _ ≤ (w - 2) * φ.length := Nat.mul_le_mul_right _ (by omega)
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      have hdlen := hwidth d hd
      rcases Nat.mul_eq_zero.1 hℓ with hφ0 | hw3
      · exact absurd (List.eq_nil_of_length_eq_zero hφ0 ▸ hd) (by simp)
      · rw [Clause.length_relabel]
        omega
    · intro σ
      refine ⟨fun h => ⟨Fin.elim0, by simpa [CNF.eval_relabel, Function.comp_def] using h⟩,
        fun ⟨_, h⟩ => by simpa [CNF.eval_relabel, Function.comp_def] using h⟩
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ
    let e : Fin φ.length × Fin (w - 3) ≃ Fin ℓ := finProdFinEquiv
    let g : V ⊕ (ℕ × ℕ) → V ⊕ Fin ℓ :=
      Sum.elim Sum.inl fun p =>
        if h : p.1 < φ.length ∧ p.2 < w - 3 then .inr (e (⟨p.1, h.1⟩, ⟨p.2, h.2⟩))
        else .inr ⟨0, hℓpos⟩
    refine ⟨ℓ, φ.to3CNF.relabel g, (Nat.mul_comm _ _).le, ?_, ?_, ?_⟩
    · simpa [CNF.relabel] using CNF.length_to3CNF_le_of_width hw hwidth
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simpa [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF hd
    · intro σ
      rw [CNF.eval_eq_true_iff_exists_eval_to3CNF]
      constructor
      · rintro ⟨π, hπ⟩
        refine ⟨fun k => π ((e.symm k).1.val, (e.symm k).2.val), ?_⟩
        rw [CNF.eval_relabel]
        refine (CNF.eval_eq_true_iff _ _).2 fun d hd => ?_
        obtain ⟨⟨v | p, b⟩, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1
          ((CNF.eval_eq_true_iff _ _).1 hπ d hd)
        · exact (Clause.eval_eq_true_iff _ _).2 ⟨(.inl v, b), hl, he⟩
        · have hlt := CNF.mem_vars_to3CNF_inr_lt_of_width hwidth (CNF.mem_vars.2 ⟨d, hd, b, hl⟩)
          refine (Clause.eval_eq_true_iff _ _).2 ⟨(.inr p, b), hl, ?_⟩
          simpa [Literal.eval, g, hlt, Equiv.symm_apply_apply] using he
      · rintro ⟨π', hπ'⟩
        rw [CNF.eval_relabel] at hπ'
        refine ⟨fun p => if h : p.1 < φ.length ∧ p.2 < w - 3 then π' (e (⟨p.1, h.1⟩, ⟨p.2, h.2⟩))
          else π' ⟨0, hℓpos⟩, ?_⟩
        convert hπ' using 2
        funext x
        cases x with
        | inl v => rfl
        | inr p =>
          simp only [Function.comp_apply, g, Sum.elim_inr]
          split_ifs <;> rfl

/-! ### Clause simplification and distinct-variable preservation -/

/-- Simplify a CNF by dropping tautological clauses (`CNF.isTautClause`) and deduplicating
literals (`List.dedup`) in each remaining clause. -/
def CNF.simplify [DecidableEq V] (φ : CNF V) : CNF V :=
  (φ.filter fun c => !CNF.isTautClause c).map List.dedup

/-- Simplifying a CNF preserves evaluation on every assignment. -/
theorem CNF.eval_simplify [DecidableEq V] (φ : CNF V) (σ : V → Bool) :
    φ.simplify.eval σ = φ.eval σ := by
  refine Bool.eq_iff_iff.2 ?_
  simp only [CNF.simplify, CNF.eval_eq_true_iff, List.mem_map, List.mem_filter,
    forall_exists_index, and_imp]
  constructor
  · intro h c hc
    cases ht : CNF.isTautClause c with
    | true => exact CNF.eval_eq_true_of_isTautClause ht σ
    | false =>
      have h1 := h c.dedup c hc (by simp [ht]) rfl
      rwa [CNF.eval_dedup_clause] at h1
  · intro h _ c hc _ rfl
    rw [CNF.eval_dedup_clause]
    exact h c hc

theorem CNF.length_simplify_le [DecidableEq V] (φ : CNF V) : φ.simplify.length ≤ φ.length := by
  simpa [CNF.simplify] using List.length_filter_le (fun c : Clause V => !CNF.isTautClause c) φ

theorem CNF.length_le_of_mem_simplify [DecidableEq V] {φ : CNF V} {w : ℕ}
    (hwidth : ∀ c ∈ φ, c.length ≤ w) {c : Clause V} (hc : c ∈ φ.simplify) : c.length ≤ w := by
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.1 hc
  exact orig.dedup_sublist.length_le.trans (hwidth orig (List.mem_filter.1 horig).1)

theorem CNF.nodup_map_fst_of_mem_simplify [DecidableEq V] {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ.simplify) : (c.map Prod.fst).Nodup := by
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.1 hc
  have ht : CNF.isTautClause orig = false := by simpa using (List.mem_filter.1 horig).2
  exact CNF.nodup_map_fst_dedup_of_not_isTautClause ht

/-- `Clause.splitAux` preserves pairwise distinct variables within every emitted clause. -/
private theorem Clause.nodup_map_fst_splitAux {i : ℕ} (j : ℕ)
    (carry : Literal (V ⊕ (ℕ × ℕ))) (rest : Clause (V ⊕ (ℕ × ℕ)))
    (hcarry : (carry.1 ∉ rest.map Prod.fst) ∧ ∀ p, carry.1 = Sum.inr p → p.2 < j)
    (hrest_inl : ∀ l ∈ rest, ∀ p, l.1 ≠ Sum.inr p)
    (hrest : (rest.map Prod.fst).Nodup) :
    ∀ d ∈ Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest, (d.map Prod.fst).Nodup := by
  fun_induction Clause.splitAux (fun k => Sum.inr (i, k)) j carry rest with
  | case1 j carry b c d rest' ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · have hneb : carry.1 ≠ b.1 := fun h => hcarry.1 (h ▸ List.mem_cons_self)
      have hnej : carry.1 ≠ Sum.inr (i, j) := fun h => by
        have := hcarry.2 (i, j) h
        omega
      have hbnej : b.1 ≠ Sum.inr (i, j) := hrest_inl b List.mem_cons_self (i, j)
      simp [hneb, hnej, hbnej]
    · exact ih ⟨fun hm => by
          obtain ⟨l, hl, hle⟩ := List.mem_map.1 hm
          exact hrest_inl l (List.mem_cons_of_mem b hl) (i, j) hle,
        fun p hp => by
          have := congrArg Prod.snd (Sum.inr.inj hp)
          omega⟩
        (fun l hl => hrest_inl l (List.mem_cons_of_mem b hl))
        (List.nodup_cons.1 hrest).2 e he
  | case2 j carry rest' _ =>
    intro e he
    rw [List.mem_singleton.1 he]
    exact List.nodup_cons.2 ⟨hcarry.1, hrest⟩

/-- If every clause of `φ` has pairwise distinct variables, then so does every clause of
`φ.to3CNF`. -/
theorem CNF.nodup_map_fst_of_mem_to3CNF {φ : CNF V}
    (hnodup : ∀ c ∈ φ, (c.map Prod.fst).Nodup) {d : Clause (V ⊕ (ℕ × ℕ))}
    (hd : d ∈ φ.to3CNF) : (d.map Prod.fst).Nodup := by
  obtain ⟨⟨c, i⟩, hci, hd⟩ := List.mem_flatMap.1 hd
  have hc : c ∈ φ := List.mem_of_getElem? (by simpa using List.mem_zipIdx_iff_getElem?.1 hci)
  cases c with
  | nil =>
    simp only [Clause.relabel, List.map_nil, Clause.split3, List.mem_singleton] at hd
    subst hd
    simp
  | cons a rest =>
    have hnd := hnodup (a :: rest) hc
    have hmap : ((Clause.relabel (Sum.inl : V → V ⊕ (ℕ × ℕ)) (a :: rest)).map Prod.fst).Nodup := by
      have h : (Clause.relabel (Sum.inl : V → V ⊕ (ℕ × ℕ)) (a :: rest)).map Prod.fst =
          ((a :: rest).map Prod.fst).map Sum.inl := by
        simp [Clause.relabel, List.map_map, Function.comp_def]
      rw [h]
      exact hnd.map Sum.inl_injective
    rw [Clause.relabel, List.map_cons, List.map_cons, List.nodup_cons] at hmap
    exact Clause.nodup_map_fst_splitAux (i := i) 0 (Prod.map Sum.inl id a)
      (Clause.relabel Sum.inl rest)
      ⟨hmap.1, fun _ hp => absurd hp (by simp)⟩
      (fun l hl _ => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl; simp) hmap.2 d hd

/-- Every clause of `Clause.splitAux` emitted from a clause of width `≥ 3` has length `3`. -/
private theorem Clause.length_eq_three_of_mem_splitAux {fresh : ℕ → W} {j : ℕ}
    {carry : Literal W} {rest : Clause W} (h2 : 2 ≤ rest.length) :
    ∀ d ∈ Clause.splitAux fresh j carry rest, d.length = 3 := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest' ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · exact ih (by simp) e he
  | case2 j carry rest' hrest' =>
    intro e he
    rw [List.mem_singleton.1 he]
    match rest', h2, hrest' with
    | [_, _], _, _ => rfl
    | _ :: _ :: _ :: _, _, hrest' => exact absurd rfl (hrest' _ _ _ _)

/-! ### Exercise 7.11(b): Exact width-3 distinct-variable padding -/

/-- Pad a clause of width at most `3` to a list of clauses of exact width `3` using fresh dummy
variables `d0, d1, d2`, preserving truth on every assignment. -/
def Clause.padExact3 (d0 d1 d2 : W) : Clause W → CNF W
  | [] =>
    [[(d0, true), (d1, true), (d2, true)],
     [(d0, true), (d1, true), (d2, false)],
     [(d0, true), (d1, false), (d2, true)],
     [(d0, true), (d1, false), (d2, false)],
     [(d0, false), (d1, true), (d2, true)],
     [(d0, false), (d1, true), (d2, false)],
     [(d0, false), (d1, false), (d2, true)],
     [(d0, false), (d1, false), (d2, false)]]
  | [a] =>
    [[a, (d0, true), (d1, true)],
     [a, (d0, true), (d1, false)],
     [a, (d0, false), (d1, true)],
     [a, (d0, false), (d1, false)]]
  | [a, b] =>
    [[a, b, (d0, true)],
     [a, b, (d0, false)]]
  | c => [c]

/-- `Clause.padExact3` preserves evaluation on every assignment. -/
theorem Clause.eval_padExact3 (d0 d1 d2 : W) (c : Clause W) (τ : W → Bool) :
    (Clause.padExact3 d0 d1 d2 c).eval τ = c.eval τ := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · cases h0 : τ d0 <;> cases h1 : τ d1 <;> cases h2 : τ d2 <;>
      simp [Clause.padExact3, Clause.eval, CNF.eval, Literal.eval, h0, h1, h2]
  · cases h0 : τ d0 <;> cases h1 : τ d1 <;>
      simp [Clause.padExact3, Clause.eval, CNF.eval, Literal.eval, h0, h1]
  · cases h0 : τ d0 <;>
      simp [Clause.padExact3, Clause.eval, CNF.eval, Literal.eval, h0]
  · simp [Clause.padExact3, CNF.eval]

/-- `Clause.padExact3` produces clauses of exact width `3` with pairwise distinct variables when
`c` has length `≤ 3`, pairwise distinct variables, `d0, d1, d2` are pairwise distinct, and
`d0, d1` are fresh from `c` (`d2` only pads the empty clause, so it needs no freshness). -/
theorem Clause.isExactThreeDistinct_padExact3 {d0 d1 d2 : W} {c : Clause W}
    (hlen : c.length ≤ 3) (hnodup : (c.map Prod.fst).Nodup)
    (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2)
    (hd0 : d0 ∉ c.map Prod.fst) (hd1 : d1 ∉ c.map Prod.fst) :
    (Clause.padExact3 d0 d1 d2 c).IsExactThreeDistinct := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, _ | _⟩⟩⟩
  · intro cl hcl
    simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Clause.isExactThreeDistinct_iff.2 ⟨_, _, _, rfl, h01, h02, h12⟩
  · intro cl hcl
    have ha0 : a.1 ≠ d0 := fun h => hd0 (by simp [h])
    have ha1 : a.1 ≠ d1 := fun h => hd1 (by simp [h])
    simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl <;>
      exact Clause.isExactThreeDistinct_iff.2 ⟨_, _, _, rfl, ha0, ha1, h01⟩
  · intro cl hcl
    have hab : a.1 ≠ b.1 := by simpa using hnodup
    have ha0 : a.1 ≠ d0 := fun h => hd0 (by simp [h])
    have hb0 : b.1 ≠ d0 := fun h => hd0 (by simp [h])
    simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      exact Clause.isExactThreeDistinct_iff.2 ⟨_, _, _, rfl, hab, ha0, hb0⟩
  · intro cl hcl
    simp only [Clause.padExact3, List.mem_singleton] at hcl
    subst hcl
    exact ⟨rfl, hnodup⟩
  · simp only [List.length_cons] at hlen
    omega

/-- Upper bound on the clause count after padding a single clause of `to3CNF`. -/
private theorem Clause.length_flatMap_padExact3_split3 (d0 d1 d2 : W) (fresh : ℕ → W) (j : ℕ)
    (c : Clause W) :
    ((Clause.split3 fresh j c).flatMap (Clause.padExact3 d0 d1 d2)).length ≤
      max 1 (c.length - 2) + 7 := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩
  · simp [Clause.split3, Clause.padExact3]
  · simp [Clause.split3, Clause.splitAux, Clause.padExact3]
  · simp [Clause.split3, Clause.splitAux, Clause.padExact3]
  · have hlen3 : ∀ d ∈ Clause.split3 fresh j (a :: b :: e :: rest), d.length = 3 :=
      Clause.length_eq_three_of_mem_splitAux (by simp)
    have hmap : ((Clause.split3 fresh j (a :: b :: e :: rest)).flatMap
        (Clause.padExact3 d0 d1 d2)).length =
        (Clause.split3 fresh j (a :: b :: e :: rest)).length := by
      rw [List.length_flatMap]
      have h1 : (Clause.split3 fresh j (a :: b :: e :: rest)).map
          (fun d => (Clause.padExact3 d0 d1 d2 d).length) =
          (Clause.split3 fresh j (a :: b :: e :: rest)).map (fun _ => 1) := by
        refine List.map_congr_left fun d hd => ?_
        match d, hlen3 d hd with
        | [_, _, _], _ => rfl
      rw [h1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    rw [hmap, Clause.length_split3]
    omega

/-- Lift variables of `φ.to3CNF` (`V ⊕ (ℕ × ℕ)`) into `V ⊕ (Fin 3 ⊕ (ℕ × ℕ))`, reserving `Fin 3`
for the three padding variables. -/
def liftToExactThree (x : V ⊕ (ℕ × ℕ)) : V ⊕ (Fin 3 ⊕ (ℕ × ℕ)) :=
  Sum.elim Sum.inl (fun p => Sum.inr (Sum.inr p)) x

private theorem liftToExactThree_injective : Function.Injective (liftToExactThree (V := V)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [liftToExactThree]

/-- Convert an arbitrary CNF `φ` into a pointwise equivalent exact-width-3 CNF with pairwise
distinct variables per clause (`CNF.IsExactThreeDistinct`), introducing auxiliary variables in
`Fin 3 ⊕ (ℕ × ℕ)`. -/
def CNF.toExactThreeDistinct [DecidableEq V] (φ : CNF V) : CNF (V ⊕ (Fin 3 ⊕ (ℕ × ℕ))) :=
  (φ.simplify.to3CNF.relabel liftToExactThree).flatMap
    (Clause.padExact3 (.inr (.inl 0)) (.inr (.inl 1)) (.inr (.inl 2)))

/-- Every clause of `φ.toExactThreeDistinct` has exact width `3` and three distinct variables. -/
theorem CNF.isExactThreeDistinct_toExactThreeDistinct [DecidableEq V] (φ : CNF V) :
    φ.toExactThreeDistinct.IsExactThreeDistinct := by
  intro cl hcl
  obtain ⟨c, hc, hcl⟩ := List.mem_flatMap.1 hcl
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.1 hc
  have hlen : (orig.relabel liftToExactThree).length ≤ 3 := by
    simpa [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF horig
  have hnd : ((orig.relabel liftToExactThree).map Prod.fst).Nodup := by
    have hnd0 := CNF.nodup_map_fst_of_mem_to3CNF (fun _ h => CNF.nodup_map_fst_of_mem_simplify h)
      horig
    have hmap : (orig.relabel liftToExactThree).map Prod.fst =
        (orig.map Prod.fst).map liftToExactThree := by
      simp [Clause.relabel, List.map_map, Function.comp_def]
    rw [hmap]
    exact hnd0.map liftToExactThree_injective
  have hfresh (k : Fin 3) :
      Sum.inr (Sum.inl k) ∉ (orig.relabel liftToExactThree).map Prod.fst := by
    intro hm
    obtain ⟨l, hl, hlk⟩ := List.mem_map.1 hm
    obtain ⟨l', _, rfl⟩ := List.mem_map.1 hl
    cases h : l'.1 <;> simp [liftToExactThree, h] at hlk
  exact Clause.isExactThreeDistinct_padExact3 hlen hnd (by simp) (by simp) (by simp)
    (hfresh 0) (hfresh 1) cl hcl

/-- Pointwise equivalence of `CNF.toExactThreeDistinct`: `σ` satisfies `φ` iff `σ` extends to a
satisfying assignment of `φ.toExactThreeDistinct`. -/
theorem CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct [DecidableEq V] (φ : CNF V)
    (σ : V → Bool) :
    φ.eval σ = true ↔
      ∃ π : Fin 3 ⊕ (ℕ × ℕ) → Bool, φ.toExactThreeDistinct.eval (Sum.elim σ π) = true := by
  rw [← CNF.eval_simplify φ σ, CNF.eval_eq_true_iff_exists_eval_to3CNF]
  have hev (π : Fin 3 ⊕ (ℕ × ℕ) → Bool) :
      φ.toExactThreeDistinct.eval (Sum.elim σ π) =
        φ.simplify.to3CNF.eval (Sum.elim σ (π ∘ Sum.inr)) := by
    refine Bool.eq_iff_iff.2 ?_
    rw [CNF.toExactThreeDistinct, CNF.eval_flatMap_eq_true_iff]
    simp only [Clause.eval_padExact3, CNF.relabel, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Clause.eval_relabel, ← CNF.eval_eq_true_iff]
    have hcomp : Sum.elim σ π ∘ liftToExactThree = Sum.elim σ (π ∘ Sum.inr) := by
      funext x
      cases x <;> rfl
    rw [hcomp]
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨Sum.elim (fun _ => false) π, by simpa [hev, Function.comp_def] using hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π ∘ Sum.inr, (hev π).symm.trans hπ⟩

/-- `CNF.toExactThreeDistinct` preserves satisfiability. -/
theorem CNF.satisfiable_toExactThreeDistinct [DecidableEq V] (φ : CNF V) :
    φ.toExactThreeDistinct.Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ ∘ Sum.inl, (CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct φ _).2
      ⟨τ ∘ Sum.inr, ?_⟩⟩
    convert hτ using 2
    funext x
    cases x <;> rfl
  · rintro ⟨σ, hσ⟩
    obtain ⟨π, hπ⟩ := (CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct φ σ).1 hσ
    exact ⟨Sum.elim σ π, hπ⟩

private theorem Clause.map_relabel_splitAux {U : Type*} (f : W → U) (fresh : ℕ → W) (j : ℕ)
    (carry : Literal W) (rest : Clause W) :
    (Clause.splitAux fresh j carry rest).map (Clause.relabel f) =
      Clause.splitAux (f ∘ fresh) j (Prod.map f id carry) (rest.relabel f) := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest' ih =>
    simp only [List.map_cons, Clause.relabel, Clause.splitAux]
    exact congrArg (List.cons _) ih
  | case2 j carry rest' hrest' =>
    match rest', hrest' with
    | [], _ | [_], _ | [_, _], _ => simp [Clause.relabel, Clause.splitAux]
    | _ :: _ :: _ :: _, hrest' => exact absurd rfl (hrest' _ _ _ _)

private theorem Clause.map_relabel_split3 {U : Type*} (f : W → U) (fresh : ℕ → W) (j : ℕ)
    (c : Clause W) :
    (Clause.split3 fresh j c).map (Clause.relabel f) =
      Clause.split3 (f ∘ fresh) j (c.relabel f) := by
  cases c with
  | nil => rfl
  | cons a rest =>
    simpa [Clause.split3, Clause.relabel] using Clause.map_relabel_splitAux f fresh j a rest

/-- **Exercise 7.11(b), clause bound:** for width `w ≥ 3`, `φ.toExactThreeDistinct` has at most
`(w - 2) * φ.length + 7 * φ.length` clauses (`O(s)` increase over `(w - 2) * s`). -/
theorem CNF.length_toExactThreeDistinct_le [DecidableEq V] {φ : CNF V} {w : ℕ} (hw : 3 ≤ w)
    (hwidth : ∀ c ∈ φ, c.length ≤ w) :
    φ.toExactThreeDistinct.length ≤ (w - 2) * φ.length + 7 * φ.length := by
  let d0 : V ⊕ (Fin 3 ⊕ (ℕ × ℕ)) := .inr (.inl 0)
  let d1 : V ⊕ (Fin 3 ⊕ (ℕ × ℕ)) := .inr (.inl 1)
  let d2 : V ⊕ (Fin 3 ⊕ (ℕ × ℕ)) := .inr (.inl 2)
  have h1 : φ.toExactThreeDistinct.length ≤
      (w - 2) * φ.simplify.length + 7 * φ.simplify.length := by
    rw [CNF.toExactThreeDistinct, CNF.relabel, List.flatMap_map, CNF.to3CNF, List.flatMap_assoc,
      List.length_flatMap]
    have hsum : ∀ xs : List (Clause V × ℕ), (∀ p ∈ xs, p.1.length ≤ w) →
        (xs.map fun p => ((Clause.split3 (fun j => Sum.inr (p.2, j)) 0
            (p.1.relabel Sum.inl)).flatMap
            (fun d => Clause.padExact3 d0 d1 d2 (d.relabel liftToExactThree))).length).sum ≤
          (w - 2) * xs.length + 7 * xs.length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons p rest ih =>
        have hp : p.1.length ≤ w := hxs p List.mem_cons_self
        have hrest := ih fun q hq => hxs q (List.mem_cons_of_mem p hq)
        have hitem : ((Clause.split3 (fun j => Sum.inr (p.2, j)) 0 (p.1.relabel Sum.inl)).flatMap
            (fun d => Clause.padExact3 d0 d1 d2 (d.relabel liftToExactThree))).length ≤
            max 1 (p.1.length - 2) + 7 := by
          rw [← List.flatMap_map, Clause.map_relabel_split3]
          have h := Clause.length_flatMap_padExact3_split3 d0 d1 d2
            (liftToExactThree ∘ fun j => Sum.inr (p.2, j)) 0
            ((p.1.relabel Sum.inl).relabel liftToExactThree)
          simpa [Clause.length_relabel] using h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        omega
    have hzip := hsum φ.simplify.zipIdx fun p hp =>
      CNF.length_le_of_mem_simplify hwidth
        (List.mem_of_getElem? (by simpa using List.mem_zipIdx_iff_getElem?.1 hp))
    simpa [List.length_zipIdx, d0, d1, d2] using hzip
  have hs := CNF.length_simplify_le φ
  exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hs) (Nat.mul_le_mul_left _ hs))

/-- Every literal appearing in a clause of `Clause.padExact3 d₀ d₁ d₂ c` either uses one of the
dummy variables `d₀, d₁, d₂` or already belongs to `c`. -/
theorem Clause.mem_of_mem_padExact3 {d₀ d₁ d₂ : V} {c cl : Clause V} {l : Literal V}
    (hcl : cl ∈ Clause.padExact3 d₀ d₁ d₂ c) (hl : l ∈ cl) :
    l.1 = d₀ ∨ l.1 = d₁ ∨ l.1 = d₂ ∨ l ∈ c := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
       rcases hl with rfl | rfl | rfl <;> simp)
  · simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
       rcases hl with rfl | rfl | rfl <;> simp)
  · simp only [Clause.padExact3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
       rcases hl with rfl | rfl | rfl <;> simp)
  · simp only [Clause.padExact3, List.mem_singleton] at hcl
    exact Or.inr (Or.inr (Or.inr (hcl ▸ hl)))

/-- Every splitting variable `(i, j)` appearing in `φ.toExactThreeDistinct` already appears in
`φ.simplify.to3CNF`. -/
theorem CNF.mem_vars_to3CNF_of_mem_vars_toExactThreeDistinct [DecidableEq V] {φ : CNF V}
    {p : ℕ × ℕ} (hp : Sum.inr (Sum.inr p) ∈ φ.toExactThreeDistinct.vars) :
    Sum.inr p ∈ φ.simplify.to3CNF.vars := by
  obtain ⟨cl, hcl, b, hlit⟩ := CNF.mem_vars.1 hp
  obtain ⟨c, hc, hcl⟩ := List.mem_flatMap.1 hcl
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.1 hc
  have hinc := Clause.mem_of_mem_padExact3 hcl hlit
  simp only [Sum.inr.injEq, reduceCtorEq, false_or] at hinc
  obtain ⟨⟨v | q, b'⟩, hl', hl'eq⟩ := List.mem_map.1 hinc
  · simp [liftToExactThree] at hl'eq
  · simp only [Prod.map_apply, liftToExactThree, Sum.elim_inr, id_eq, Prod.mk.injEq,
      Sum.inr.injEq] at hl'eq
    exact hl'eq.1 ▸ CNF.mem_vars.2 ⟨orig, horig, b', hl'⟩

/-- **Exact width-3 distinct-variable CNF splitting** [O'Donnell, Exercise 7.11(b)][ODonnell2014].
Every CNF `φ` of size `s` and width `w ≥ 3` over variables `V` has a pointwise equivalent CNF `φ'`
of exact width `3` with pairwise distinct variables per clause (`IsExactThreeDistinct`), size at
most `(w - 2) * s + 7 * s`, and `ℓ ≤ (w - 3) * s + 3` auxiliary variables. -/
theorem CNF.exists_exactThreeDistinct_equiv {φ : CNF V} {w : ℕ} (hw : 3 ≤ w)
    (hwidth : ∀ c ∈ φ, c.length ≤ w) :
    ∃ (ℓ : ℕ) (φ' : CNF (V ⊕ Fin ℓ)),
      ℓ ≤ (w - 3) * φ.length + 3 ∧
      φ'.length ≤ (w - 2) * φ.length + 7 * φ.length ∧
      φ'.IsExactThreeDistinct ∧
      ∀ σ : V → Bool, φ.eval σ = true ↔ ∃ π : Fin ℓ → Bool, φ'.eval (Sum.elim σ π) = true := by
  classical
  let e : Fin 3 ⊕ (Fin φ.simplify.length × Fin (w - 3)) ≃ Fin (3 + φ.simplify.length * (w - 3)) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let m : Fin 3 ⊕ (ℕ × ℕ) → Fin 3 ⊕ (Fin φ.simplify.length × Fin (w - 3)) :=
    Sum.elim Sum.inl fun p =>
      if h : p.1 < φ.simplify.length ∧ p.2 < w - 3 then .inr (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
      else .inl 0
  let g := Sum.map (id : V → V) (e ∘ m)
  have hlt (p : ℕ × ℕ) (hp : Sum.inr (Sum.inr p) ∈ φ.toExactThreeDistinct.vars) :
      p.1 < φ.simplify.length ∧ p.2 < w - 3 :=
    CNF.mem_vars_to3CNF_inr_lt_of_width (fun _ h => CNF.length_le_of_mem_simplify hwidth h)
      (CNF.mem_vars_to3CNF_of_mem_vars_toExactThreeDistinct hp)
  refine ⟨3 + φ.simplify.length * (w - 3), φ.toExactThreeDistinct.relabel g, ?_, ?_, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_left (w - 3) (CNF.length_simplify_le φ)
    rw [Nat.mul_comm] at hm
    omega
  · simpa [CNF.relabel] using CNF.length_toExactThreeDistinct_le hw hwidth
  · intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨h3, hnd⟩ := CNF.isExactThreeDistinct_toExactThreeDistinct φ c hc
    refine ⟨by simpa [Clause.length_relabel] using h3, ?_⟩
    rw [show (c.relabel g).map Prod.fst = (c.map Prod.fst).map g by
      simp [Clause.relabel, List.map_map, Function.comp_def], List.nodup_map_iff_inj_on hnd]
    intro x hx y hy hxy
    have hvar {z} (hz : z ∈ c.map Prod.fst) : z ∈ φ.toExactThreeDistinct.vars := by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
      exact CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩
    rcases x with v₁ | k₁ | p₁ <;> rcases y with v₂ | k₂ | p₂ <;>
      simp only [g, Sum.map_inl, Sum.map_inr, id_eq, Function.comp_apply,
        Sum.inl.injEq, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq] at hxy
    · exact congrArg Sum.inl hxy
    · exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj hxy)
    · simp [m, hlt p₂ (hvar hy)] at hxy
    · simp [m, hlt p₁ (hvar hx)] at hxy
    · simp only [m, Sum.elim_inr, dite_eq_left (hlt p₁ (hvar hx)), dite_eq_left (hlt p₂ (hvar hy)),
        Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext hxy.1 hxy.2)
  · intro σ
    rw [CNF.eval_eq_true_iff_exists_eval_toExactThreeDistinct]
    constructor
    · rintro ⟨π, hπ⟩
      refine ⟨(Sum.elim (π ∘ .inl) fun ij => π (.inr (ij.1.val, ij.2.val))) ∘ e.symm, ?_⟩
      rw [CNF.eval_relabel]
      refine (CNF.eval_eq_true_iff _ _).2 fun cl hcl => ?_
      obtain ⟨⟨v | k | p, b⟩, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1
        ((CNF.eval_eq_true_iff _ _).1 hπ cl hcl)
      · exact (Clause.eval_eq_true_iff _ _).2 ⟨(.inl v, b), hl, he⟩
      · exact (Clause.eval_eq_true_iff _ _).2 ⟨(.inr (.inl k), b), hl,
          by simpa [Literal.eval, g, m, Equiv.symm_apply_apply] using he⟩
      · exact (Clause.eval_eq_true_iff _ _).2 ⟨(.inr (.inr p), b), hl,
          by simpa [Literal.eval, g, m, hlt p (CNF.mem_vars.2 ⟨cl, hcl, b, hl⟩),
            Equiv.symm_apply_apply] using he⟩
    · rintro ⟨π', hπ'⟩
      rw [CNF.eval_relabel] at hπ'
      refine ⟨π' ∘ e ∘ m, ?_⟩
      convert hπ' using 2
      funext x
      cases x <;> rfl

/-! ### Polynomial-time computability -/

variable {V' : Type}

/-- Checking whether a clause is a tautology (`CNF.isTautClause`) is computable in polynomial
time. -/
@[fun_prop]
theorem CNF.isPolyTime_isTautClause [DecidableEq V'] (enc : V' ↪ List Bool) :
    ComputableInPolyTime (CNF.isTautClause (V := V'))
      (encClause enc) encBool := by
  have heq : CNF.isTautClause (V := V') = fun c =>
      c.any fun l => c.any fun l' => decide (l' = (l.1, !l.2)) := by
    funext c
    refine Bool.eq_iff_iff.2 ?_
    simp only [CNF.isTautClause, List.any_eq_true, Std.Internal.Sat.Literal.negate]
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => ⟨_, of_decide_eq_true h, decide_eq_true rfl⟩,
       fun ⟨_, hl', h⟩ => decide_eq_true (of_decide_eq_true h ▸ hl')⟩
  rw [heq]
  fun_prop

/-- Simplifying a CNF formula is computable in polynomial time. -/
@[fun_prop]
theorem CNF.isPolyTime_simplify [DecidableEq V'] (enc : V' ↪ List Bool) :
    ComputableInPolyTime (CNF.simplify (V := V'))
      (encCNFOver enc) (encCNFOver enc) := by
  unfold CNF.simplify
  have hdedup : ComputableInPolyTime (List.dedup : Clause V' → Clause V')
      (encClause enc) (encClause enc) :=
    ComputableInPolyTime.dedup (id' (encIn := encClause enc))
  fun_prop

/-- Padding a clause of width `≤ 3` to exact width `3` is computable in polynomial time. -/
@[fun_prop]
theorem Clause.isPolyTime_padExact3 {W' : Type} (enc : W' ↪ List Bool) (d0 d1 d2 : W') :
    ComputableInPolyTime (Clause.padExact3 d0 d1 d2)
      (encClause enc) (encCNFOver enc) := by
  have heq : Clause.padExact3 d0 d1 d2 = fun c : Clause W' =>
      if c.length = 0 then
        [[(d0, true), (d1, true), (d2, true)],
         [(d0, true), (d1, true), (d2, false)],
         [(d0, true), (d1, false), (d2, true)],
         [(d0, true), (d1, false), (d2, false)],
         [(d0, false), (d1, true), (d2, true)],
         [(d0, false), (d1, true), (d2, false)],
         [(d0, false), (d1, false), (d2, true)],
         [(d0, false), (d1, false), (d2, false)]]
      else if c.length = 1 then
        let a := c.getD 0 (d0, true)
        [[a, (d0, true), (d1, true)],
         [a, (d0, true), (d1, false)],
         [a, (d0, false), (d1, true)],
         [a, (d0, false), (d1, false)]]
      else if c.length = 2 then
        let a := c.getD 0 (d0, true)
        let b := c.getD 1 (d0, true)
        [[a, b, (d0, true)],
         [a, b, (d0, false)]]
      else [c] := by
    funext c
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨e, rest⟩⟩⟩ <;> rfl
  rw [heq]
  simp_rw [List.getD_eq_getElem?_getD]
  fun_prop

private theorem isPolyTime_liftToExactThree (enc : V' ↪ List Bool) (encF : Fin 3 ↪ List Bool) :
    ComputableInPolyTime (liftToExactThree (V := V'))
      (encSum enc (encProd encUnary encUnary))
      (encSum enc (encSum encF (encProd encUnary encUnary))) := by
  unfold liftToExactThree
  fun_prop

/-- Exact-width-3 distinct-variable CNF splitting is computable in polynomial time. -/
@[fun_prop]
theorem CNF.isPolyTime_toExactThreeDistinct [DecidableEq V'] (enc : V' ↪ List Bool)
    (encF : Fin 3 ↪ List Bool) :
    ComputableInPolyTime (CNF.toExactThreeDistinct (V := V'))
      (encCNFOver enc)
      (encCNFOver (encSum enc (encSum encF (encProd encUnary encUnary)))) := by
  unfold CNF.toExactThreeDistinct
  have hrel := CNF.computableInPolyTime_relabel (isPolyTime_liftToExactThree enc encF)
  have hpad := Clause.isPolyTime_padExact3 (encSum enc (encSum encF (encProd encUnary encUnary)))
    (.inr (.inl 0)) (.inr (.inl 1)) (.inr (.inl 2))
  fun_prop

end Cslib.Logic.PL
