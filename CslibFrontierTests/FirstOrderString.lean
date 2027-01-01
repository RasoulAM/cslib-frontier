/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.FirstOrderString
import CslibFrontier.Computability.Complexity.Reduction.Nontrivial

/-! Concrete string-query instances and edge/boundary behavior (short inputs ignored per query,
`⊥` domain yielding empty output with `m = 0 < 2`, `0`-ary query with singleton output,
singleton domain via equality with numeric `max`), counting separation witness
`StringDomainReduces parityLang oddLengthLang` (with `toStringQuery oddLengthLang` definable in
`FO(≤, BIT)`), non-reducibility of `∅` to `univ`, and `exists_isDecidable_not_stringDomainReduces`
plus `≤ₘ` contrast instantiations for `{[]}`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.FirstOrderString

open Cslib.Logic.FO.Ordered Cslib.Complexity Turing.MultiTapeTM FirstOrder Language

abbrev w010 : List Bool := [false, true, false]
theorem hw010 : 2 ≤ w010.length := by decide

/-- Bit semantics and `eval_id` on a concrete word. -/
example : StringQuery.id.eval w010 hw010 = [false, true, false] ∧
    ¬Language.Structure.RelMap (M := ofString w010 hw010) stringBit1 ![(0 : Fin 3)] ∧
    Language.Structure.RelMap (M := ofString w010 hw010) stringBit1 ![(1 : Fin 3)] :=
  ⟨StringQuery.eval_id hw010, Bool.false_ne_true, rfl⟩

/-- Short words are sent to `[]` by `evalTotal`. -/
example : StringQuery.id.evalTotal [true] = [] ∧ StringQuery.id.evalTotal [] = [] :=
  ⟨StringQuery.evalTotal_of_lt_two _ (by decide), StringQuery.evalTotal_of_lt_two _ (by decide)⟩

/-- Boundary `m = 0`: `⊥` domain produces `[]` on every `|w| ≥ 2`. -/
def emptyQuery : StringQuery 2 := ⟨⊥, ⊤⟩

example {w : List Bool} (hw : 2 ≤ w.length) : emptyQuery.eval w hw = [] := by
  by_contra hc
  have hpos : 0 < emptyQuery.toDomainInterpretation.card (ofString w hw) := by
    rw [← StringQuery.length_eval]
    exact List.length_pos_iff.mpr hc
  exact Formula.realize_bot.mp (DomainInterpretation.realize_domain_unrank
    (I := emptyQuery.toDomainInterpretation) (M := ofString w hw) ⟨0, hpos⟩)

/-- Boundary `k = 0`: fixed-length with `φ₁ = ⊤` yields `[true]` regardless of `w`. -/
def constTrueQuery : StringQuery 0 := ⟨⊤, ⊤⟩

example {w : List Bool} (hw : 2 ≤ w.length) : constTrueQuery.eval w hw = [true] := by
  have hl : (constTrueQuery.eval w hw).length = 1 :=
    (constTrueQuery.length_eval_of_top rfl hw).trans (pow_zero _)
  refine List.ext_getElem (by simp [hl]) fun i hi hi' => ?_
  have hi0 : i = 0 := by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi'
    exact hi'
  subst hi0
  rw [List.getElem_cons_zero]
  let t : Fin (constTrueQuery.toDomainInterpretation.card (ofString w hw)) :=
    ⟨0, by simpa only [StringQuery.length_eval] using hi⟩
  exact (constTrueQuery.getElem_eval_eq_true_iff hw t).mpr (Formula.realize_top.mpr trivial)

/-- A query using canonical numeric `max` to pick the last input bit as singleton output domain. -/
def lastBitQuery : StringQuery 1 where
  domain := Term.equal (Term.var 0) (max stringLanguage)
  bit := StringQuery.id.bit

example : lastBitQuery.eval w010 hw010 = [false] := by
  let M := ofString w010 hw010
  have hd (x : Fin 1 → Fin M.size) :
      lastBitQuery.toDomainInterpretation.domain.Realize x ↔ x 0 = ⟨2, by decide⟩ := by
    change ((Term.var (0 : Fin 1)).equal (max stringLanguage)).Realize x ↔ _
    rw [Formula.realize_equal]
    rfl
  obtain ⟨hc, hu⟩ := DomainInterpretation.unrank_eq_of_strictMono
    (I := lastBitQuery.toDomainInterpretation) (M := M)
    (fun (_ : Fin 1) _ => (⟨2, by decide⟩ : Fin M.size))
    (fun _ => (hd _).mpr rfl)
    (fun x hx => ⟨0, funext fun j => by
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact ((hd x).mp hx).symm⟩)
    (fun a b hab => by omega)
  refine List.ext_getElem (by rw [StringQuery.length_eval, hc]; rfl) fun i hi hi' => ?_
  have hi0 : i = 0 := by
    simp only [List.length_singleton, Nat.lt_one_iff] at hi'
    exact hi'
  subst hi0
  rw [List.getElem_cons_zero, ← Bool.not_eq_true]
  let t : Fin (lastBitQuery.toDomainInterpretation.card M) := ⟨0, by rw [hc]; decide⟩
  rw [show (lastBitQuery.eval w010 hw010)[0] = true ↔ _ from
    lastBitQuery.getElem_eval_eq_true_iff hw010 t, hu t]
  change ¬ StringQuery.id.bit.Realize _
  rw [StringQuery.id, Formula.realize_rel]
  exact Bool.false_ne_true

/-- Non-reducibility witness: `∅` does not `StringDomainReduces`-reduce to `univ`. -/
example : ¬ StringDomainReduces ∅ Set.univ := fun h => by
  obtain ⟨_, _, I, hI⟩ := h.exists_query_reduces
  exact ((hI w010 hw010).mpr (Set.mem_univ _)).elim

/-- Instantiation: there is a decidable language not reducible to `{[]}` by `StringDomainReduces`,
but `≤ₘ`-reducible to `{[]}`. -/
example : ∃ D : Set (List Bool), IsDecidable D encBits ∧ ¬StringDomainReduces D {[]} ∧
    MappingReducible encBits encBits D ({[]} : Set (List Bool)) := by
  have he : IsDecidable ({[]} : Set (List Bool)) encBits :=
    recursivelyPresentable_P.isDecidable_of_mem (Set.finite_singleton _).mem_P
  obtain ⟨D, hD, hn⟩ := exists_isDecidable_not_stringDomainReduces he
  exact ⟨D, hD, hn, hD.mappingReducible_of_mem_notMem (b₁ := []) (b₀ := [true])
    rfl (by simp)⟩

/-- Parity language: bit strings with an odd number of `true` bits. -/
def parityLang : Set (List Bool) :=
  {w | w.count true % 2 = 1}

/-- Odd-length language: bit strings of odd length. -/
def oddLengthLang : Set (List Bool) :=
  {w | w.length % 2 = 1}

/-- Domain-compacting 1-ary query whose output length equals the number of `true` bits in `w`. -/
def countTrueQuery : StringQuery 1 :=
  ⟨StringQuery.id.bit, ⊤⟩

private theorem length_countTrueQuery_eval {w : List Bool} (hw : 2 ≤ w.length) :
    (countTrueQuery.eval w hw).length = w.count true := by
  classical
  rw [StringQuery.length_eval, DomainInterpretation.card, DomainInterpretation.domainRanks]
  have hdom (x : Fin 1 → ofString w hw) :
      countTrueQuery.toDomainInterpretation.domain.Realize x ↔
        w[(x 0).val]'(x 0).isLt = true := by
    simp only [countTrueQuery, StringQuery.domain_toDomainInterpretation, StringQuery.id,
      Formula.realize_rel]
    rfl
  have hbij : (Finset.univ.filter fun x : Fin ((ofString w hw).size ^ 1) =>
      countTrueQuery.toDomainInterpretation.domain.Realize (lexEquiv.symm x)).card =
      (Finset.univ.filter fun i : Fin w.length => w[i.val] = true).card := by
    refine Finset.card_bij (fun x _ => lexEquiv.symm x 0) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => ?_) (fun i hi => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hdom _).mp hx
    · refine lexEquiv.symm.injective (funext fun j => ?_)
      rw [Subsingleton.elim j 0]
      exact h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨lexEquiv (n := (ofString w hw).size) (k := 1) (fun _ : Fin 1 => i),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hdom]
        have h0 :
            lexEquiv.symm (lexEquiv (n := (ofString w hw).size) (k := 1) (fun _ : Fin 1 => i)) 0 =
              i :=
          congrFun (lexEquiv.symm_apply_apply (fun _ : Fin 1 => i)) 0
        rw [h0]
        exact hi
      · exact congrFun (lexEquiv.symm_apply_apply (fun _ : Fin 1 => i)) 0
  rw [hbij, List.count_eq_length_filter]
  have hcard : (Finset.univ.filter fun i : Fin w.length => w[i.val] = true).card =
      ((List.finRange w.length).filter fun i : Fin w.length => (w[i.val] == true)).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange w.length).filter _)]
    congr 1
    ext i
    simp
  rw [hcard]
  conv_rhs => rw [← List.map_getElem_finRange (l := w), List.filter_map]
  rw [List.length_map]
  rfl

/-- First-order sentence over `FO(≤, BIT)` defining odd-length bit strings (`¬ BIT(max, 0)`). -/
def oddLengthSentence : (language stringLanguage).Sentence :=
  (bit stringLanguage (max stringLanguage) (zero stringLanguage)).not

/-- Uncertified domain compaction counts: `PARITY` reduces to `ODD_LENGTH` under
`StringDomainReduces`, even though `toStringQuery oddLengthLang` is definable in `FO(≤, BIT)`. -/
example :
    StringDomainReduces parityLang oddLengthLang ∧
      ∀ M : Structure stringLanguage,
        M ∈ toStringQuery oddLengthLang ↔ oddLengthSentence.Realize M := by
  refine ⟨?_, ?_⟩
  · let f : List Bool → List Bool := fun w =>
      if hw : 2 ≤ w.length then countTrueQuery.eval w hw
      else if w = [true] then [true] else []
    refine ⟨f, ⟨1, Nat.one_pos, countTrueQuery, fun w hw => dite_eq_left hw⟩, fun w => ?_⟩
    by_cases hw : 2 ≤ w.length
    · simp only [f, dite_eq_left hw, parityLang, oddLengthLang, Set.mem_ofPred_eq,
        length_countTrueQuery_eval hw]
    · rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
      · simp [f, parityLang, oddLengthLang]
      · cases b <;> simp [f, parityLang, oddLengthLang]
      · exact absurd (by simp : 2 ≤ (b :: c :: w).length) hw
  · intro M
    simp only [toStringQuery, Set.mem_ofPred_eq, oddLengthLang, length_toString, oddLengthSentence,
      Sentence.Realize, Formula.realize_not, realize_bit, realize_max_val, realize_zero_val,
      Nat.testBit_zero, decide_eq_true_eq]
    have h2 := M.size_ge_two
    omega

end CslibFrontierTests.FirstOrderString
