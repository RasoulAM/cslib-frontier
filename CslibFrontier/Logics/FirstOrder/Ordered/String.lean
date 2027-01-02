/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Reduction.ManyOne
public import CslibFrontier.Logics.FirstOrder.Ordered.DomainInterpretation.Encoding

/-!
# Bit strings as ordered structures and string-to-string first-order queries

A bit string `w = b₀ b₁ … b_{ℓ−1}` of length `ℓ ≥ 2` determines a canonical ordered structure
`ofString w hw` over the unary string vocabulary `τ_s = ⟨S¹⟩` (`stringLanguage`), where `S` holds
at `i` iff `bᵢ = true`. Built-in `≤`, `BIT`, `0`, `1` and `max` are supplied by
`Ordered.language stringLanguage` and `Ordered.numericStructure` (successor, non-modular addition
and multiplication are definable via `Ordered.successor`, `Ordered.addition`,
`Ordered.multiplication` and `Ordered.arithToOrdered`, so first-order expressivity over
`language stringLanguage` is the same with or without them as primitives).

A string-to-string query of arity `k` (`StringQuery k`) is `(φ₀, φ₁)` with free variables in
`Fin k`; `I.eval w hw` lists the domain tuples `U_I(w) = {u̅ : A_w ⊨ φ₀(u̅)}` in lexicographic order
(through `DomainInterpretation.unrank` on `I.toDomainInterpretation`, first coordinate most
significant per `lexRank_lt_iff_lex`) and its `t`-th bit is `true` iff `φ₁` holds at the `t`-th
tuple. The fixed-length variant `|I(w)| = ℓ ^ k` is `φ₀ = ⊤` (`StringQuery.length_eval_of_top`).

Because outputs may have `0 ≤ m ≤ ℓ ^ k` of any `m` (including `m < 2`) and target `BIT` is not
required to be defined by the query (no `DomainInterpretation.Certificate`, cf. Remark 1.32 of
[Immerman1999] and `IsDomainMap` in `DomainInterpretation`), uncertified domain compaction can
count (for example reducing `PARITY` to `ODD_LENGTH`). Consequently `StringDomainReduces` strictly
contains classical `≤_fo`, is not transitive, and does not preserve `FO(≤, BIT)` or `AC⁰`
downward. Reflexivity (`StringDomainReduces.refl`) and complement closure
(`StringDomainReduces.compl`) hold via `StringQuery.id`, and every `IsStringDomainMap` remains
computable in deterministic logarithmic space.

## Main definitions

* `Cslib.Logic.FO.Ordered.stringLanguage`, `stringBit1`, `stringVocabulary`: `τ_s` and its table
  enumeration.
* `Cslib.Logic.FO.Ordered.encodeString`, `ofString`, `toString`, `toStringQuery`: `A_w` and its
  direct encoding/decoding bridges.
* `Cslib.Logic.FO.Ordered.StringQuery`, `StringQuery.eval`, `StringQuery.evalTotal`: `I(w)` and
  its totalized version (empty on short inputs).
* `Cslib.Logic.FO.Ordered.StringQuery.Reduces`, `IsStringDomainMap`, `StringDomainReduces`:
  uncertified domain-compaction string maps and reducibility on `ℓ ≥ 2` and on all words (via
  `ManyOneReducibleBy` with arbitrary short-word behavior).

## Main results

* `Cslib.Logic.FO.Ordered.StringQuery.length_eval_le_pow`, `getElem_eval_eq_true_iff`: shape and
  bit semantics of `I(w)`.
* `Cslib.Logic.FO.Ordered.StringQuery.evalTotal_eq_headD`: `evalTotal` is the relation table of
  the uncertified `encodedMap`, enabling the logspace transducer in
  `CslibFrontier.Computability.Complexity.Reduction.FirstOrderString`.
* `Cslib.Logic.FO.Ordered.StringQuery.eval_id`, `StringDomainReduces.refl`: `StringDomainReduces`
  is reflexive.

## References

* [N. Immerman, *Descriptive Complexity*][Immerman1999], Section 1.2 for word/binary structures
  and Provisos 1.14–1.15.
-/

public section

namespace Cslib.Logic.FO.Ordered

open FirstOrder Language

/-- Unary input symbols of the string vocabulary `τ_s`. -/
inductive StringRelation : ℕ → Type
  /-- `bit1 i` means `bᵢ = true`. -/
  | bit1 : StringRelation 1
  deriving DecidableEq

/-- The purely relational single-unary-relation language for bit strings (`τ_s`). -/
abbrev stringLanguage : Language where
  Functions _ := Empty
  Relations := StringRelation

/-- `bit1` (`S¹`) as a relation symbol of `stringLanguage`. -/
abbrev stringBit1 : stringLanguage.Relations 1 := .bit1

instance : stringLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- Finite instance for `stringLanguage` relations. -/
instance : Finite (Σ n, stringLanguage.Relations n) :=
  Finite.of_injective (fun _ : Σ n, stringLanguage.Relations n => ())
    fun ⟨_, .bit1⟩ ⟨_, .bit1⟩ _ => rfl

/-- The canonical `Vocabulary` enumerating `stringBit1`. -/
@[expose] def stringVocabulary : Vocabulary stringLanguage where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, stringBit1⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .bit1⟩ => rfl }

/-- View `w` directly as an `EncodedStructure`: universe `w.length` and single unary table `w`. -/
@[expose] def encodeString (w : List Bool) : EncodedStructure := ⟨w.length, [w]⟩

/-- Direct encodings are well formed for `stringVocabulary`. -/
theorem wellFormed_encodeString (w : List Bool) :
    stringVocabulary.WellFormed (encodeString w) :=
  ⟨rfl, fun ⟨i, hi⟩ => match i, hi with | 0, _ => (pow_one w.length).symm⟩

/-- `A_w`: canonical ordered string structure of `w` with `|w| ≥ 2` on `Fin w.length`, with
`S^{A_w} = {i | bᵢ = true}`. -/
@[expose] def ofString (w : List Bool) (hw : 2 ≤ w.length) : Structure stringLanguage where
  size := w.length
  size_ge_two := hw
  input :=
    { funMap := fun f => Empty.elim f
      RelMap := fun r x => match r with
        | .bit1 => w[(x 0).val]'(x 0).isLt = true }

@[simp] theorem size_ofString {w : List Bool} (hw : 2 ≤ w.length) :
    (ofString w hw).size = w.length := rfl

/-- `S` holds at `x 0` iff the corresponding bit of `w` is `true`. -/
@[simp] theorem relMap_stringBit1_ofString {w : List Bool} (hw : 2 ≤ w.length)
    (x : Fin 1 → ofString w hw) :
    Language.Structure.RelMap stringBit1 x ↔ w[(x 0).val]'(x 0).isLt = true :=
  Iff.rfl

/-- `S` in `decode (encodeString w)` reads the `(x 0)`-th bit, for any `w` including short ones. -/
theorem relMap_decode_encodeString (w : List Bool) (x : Fin 1 → Fin (encodeString w).card) :
    (stringVocabulary.decode (encodeString w)).RelMap stringBit1 x ↔
      w[(x 0).val]'(x 0).isLt = true := by
  change w.getD (tupleIndex x) false = true ↔ _
  have ht : tupleIndex x = (x 0).val := by simp [tupleIndex_apply]
  rw [ht, List.getD_eq_getElem _ _ (x 0).isLt]

/-- Decoding `encodeString w` recovers `ofString w hw`. -/
theorem decoded_encodeString {w : List Bool} (hw : 2 ≤ w.length) :
    decoded stringVocabulary (encodeString w) hw = ofString w hw := by
  refine Structure.ext rfl fun R x => ?_
  cases R
  exact relMap_decode_encodeString w x

open scoped Classical in
/-- Recover the bit string of an ordered string structure. -/
noncomputable def toString (M : Structure stringLanguage) : List Bool :=
  List.ofFn fun i : Fin M.size =>
    decide (Language.Structure.RelMap (M := M) stringBit1 ![i])

@[simp] theorem length_toString (M : Structure stringLanguage) :
    (toString M).length = M.size := by
  simp [toString]

theorem getElem_toString_eq_true_iff {M : Structure stringLanguage} (i : Fin M.size) :
    (toString M)[i.val]'(by simp) = true ↔
      Language.Structure.RelMap (M := M) stringBit1 ![i] := by
  simp [toString]

@[simp] theorem toString_ofString {w : List Bool} (hw : 2 ≤ w.length) :
    toString (ofString w hw) = w := by
  refine List.ext_getElem (by simp) fun i hi hi' => Bool.eq_iff_iff.mpr ?_
  simp only [toString, List.getElem_ofFn, decide_eq_true_eq]
  exact relMap_stringBit1_ofString hw _

theorem toString_decoded {a : EncodedStructure} (ha : stringVocabulary.WellFormed a)
    (hn : 2 ≤ a.card) : toString (decoded stringVocabulary a hn) = a.tables.headD [] := by
  have ht : (a.tables.getD 0 []).length = a.card := (ha.2 ⟨0, by decide⟩).trans (pow_one a.card)
  have hhd : a.tables.headD [] = a.tables.getD 0 [] := by
    cases a.tables <;> rfl
  rw [hhd]
  refine List.ext_getElem (by rw [length_toString, ht]; rfl) fun i hi hi' =>
    Bool.eq_iff_iff.mpr ?_
  simp only [toString, List.getElem_ofFn, decide_eq_true_eq]
  have hia : i < a.card := ht ▸ hi'
  change (a.tables.getD 0 []).getD (tupleIndex ![(⟨i, hia⟩ : Fin a.card)]) false = true ↔ _
  have hti : tupleIndex ![(⟨i, hia⟩ : Fin a.card)] = i := by simp [tupleIndex_apply]
  rw [hti, List.getD_eq_getElem _ _ hi']

/-- View a language of bit strings as an ordered query over `stringLanguage` (ignoring `< 2`). -/
@[expose] def toStringQuery (A : Set (List Bool)) : Query stringLanguage :=
  {M | toString M ∈ A}

theorem encodeString_mem_encodedLanguage_toStringQuery {A : Set (List Bool)} {w : List Bool}
    (hw : 2 ≤ w.length) :
    encodeString w ∈ (toStringQuery A).encodedLanguage stringVocabulary ↔ w ∈ A := by
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, wellFormed_encodeString, true_and]
  refine ⟨fun ⟨_, hm⟩ => ?_, fun hm => ⟨hw, ?_⟩⟩
  · rwa [decoded_encodeString hw, toStringQuery, Set.mem_ofPred_eq, toString_ofString] at hm
  · rw [decoded_encodeString hw, toStringQuery, Set.mem_ofPred_eq, toString_ofString]
    exact hm

/-! ### String queries -/

/-- A first-order string-to-string query of arity `k`: formulas over `language stringLanguage`
(input `S` plus built-in ordered numerics) with free variables in `Fin k` (corresponding to
`v₁, …, v_k`). Positivity of `k` is required at `IsStringDomainMap`/`StringDomainReduces` and
omitted here so that `0 ≤ |I(w)| ≤ ℓ ^ k` and non-reducibility cover `0`-ary queries uniformly. -/
structure StringQuery (k : ℕ) where
  /-- Domain formula `φ₀`. -/
  domain : (language stringLanguage).Formula (Fin k)
  /-- Bit formula `φ₁`. -/
  bit : (language stringLanguage).Formula (Fin k)

namespace StringQuery

variable {k : ℕ} (I : StringQuery k)

/-- View `I` as an (uncertified, not necessarily admissible) `DomainInterpretation` from
`stringLanguage` to itself; its `unrank` gives `U_I(w)` in lex order. -/
@[expose] def toDomainInterpretation : DomainInterpretation stringLanguage stringLanguage k where
  domain := I.domain
  rel := fun r => match r with
    | .bit1 => I.bit.relabel fun j => ((0 : Fin 1), j)

@[simp] theorem domain_toDomainInterpretation : I.toDomainInterpretation.domain = I.domain := rfl

private theorem realize_rel_stringBit1 {M : Structure stringLanguage}
    (v : Fin 1 × Fin k → M) :
    (I.toDomainInterpretation.rel stringBit1).Realize v ↔
      I.bit.Realize (fun j => v (0, j)) := by
  change (I.bit.relabel _).Realize v ↔ _
  rw [Formula.realize_relabel]
  rfl

open scoped Classical in
/-- Output word `I(w) ∈ {0, 1} ^ m` for `|w| ≥ 2`: for `m = |U_I(w)|`, bit `t` is `true` iff
`φ₁` holds at `u̅^{(t)}`. -/
noncomputable def eval (w : List Bool) (hw : 2 ≤ w.length) : List Bool :=
  List.ofFn fun t : Fin (I.toDomainInterpretation.card (ofString w hw)) =>
    decide (I.bit.Realize (I.toDomainInterpretation.unrank (ofString w hw) t))

@[simp] theorem length_eval {w : List Bool} (hw : 2 ≤ w.length) :
    (I.eval w hw).length = I.toDomainInterpretation.card (ofString w hw) := by
  simp [eval]

/-- Output bound `m ≤ ℓ ^ k`. -/
theorem length_eval_le_pow {w : List Bool} (hw : 2 ≤ w.length) :
    (I.eval w hw).length ≤ w.length ^ k := by
  rw [length_eval, DomainInterpretation.card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Fixed-length specialization: `φ₀ = ⊤` gives `|I(w)| = ℓ ^ k`. -/
theorem length_eval_of_top (hd : I.domain = ⊤) {w : List Bool} (hw : 2 ≤ w.length) :
    (I.eval w hw).length = w.length ^ k := by
  rw [length_eval, DomainInterpretation.card_of_forall, size_ofString]
  intro x
  rw [domain_toDomainInterpretation, hd]
  exact Formula.realize_top.mpr trivial

open scoped Classical in
/-- Bit `t` of `I(w)` is `true` iff `A_w ⊨ φ₁(u̅^{(t)})`. Together with
`DomainInterpretation.realize_domain_unrank`, `exists_unrank_eq` and
`lexRank_unrank_lt_lexRank_unrank_iff`, `unrank` enumerates `U_I(w)` in lex order. -/
theorem getElem_eval_eq_true_iff {w : List Bool} (hw : 2 ≤ w.length)
    (t : Fin (I.toDomainInterpretation.card (ofString w hw))) :
    (I.eval w hw)[t.val]'(by simp) = true ↔
      I.bit.Realize (I.toDomainInterpretation.unrank (ofString w hw) t) := by
  simp only [eval, List.getElem_ofFn, decide_eq_true_eq]

/-- Total `eval` as a `List Bool → List Bool` map; short inputs `|w| < 2` map to `[]`. -/
noncomputable def evalTotal (w : List Bool) : List Bool :=
  if hw : 2 ≤ w.length then I.eval w hw else []

@[simp] theorem evalTotal_of_two_le {w : List Bool} (hw : 2 ≤ w.length) :
    I.evalTotal w = I.eval w hw :=
  dite_eq_left hw

@[simp] theorem evalTotal_of_lt_two {w : List Bool} (hw : w.length < 2) :
    I.evalTotal w = [] :=
  dite_eq_right (Nat.not_le_of_lt hw)

/-- `evalTotal w` is the head table of `encodedMap (encodeString w)`. -/
theorem evalTotal_eq_headD (w : List Bool) :
    I.evalTotal w = (I.toDomainInterpretation.encodedMap stringVocabulary stringVocabulary
      (encodeString w)).tables.headD [] := by
  have hhd (a : EncodedStructure) :
      a.tables.headD [] = stringVocabulary.table a ⟨1, stringBit1⟩ := by
    rcases a with ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  rw [hhd]
  by_cases hw : 2 ≤ w.length
  · rw [evalTotal_of_two_le I hw]
    have ha := wellFormed_encodeString w
    have hwf : stringVocabulary.WellFormed
        (I.toDomainInterpretation.encodedMap stringVocabulary stringVocabulary (encodeString w)) :=
      (DomainInterpretation.wellFormed_encodedMap_iff _ _ _).mpr ⟨ha, hw⟩
    have hlen := Vocabulary.WellFormed.length_table _ hwf ⟨1, stringBit1⟩
    rw [DomainInterpretation.card_encodedMap _ _ _ ha hw, pow_one, decoded_encodeString hw] at hlen
    refine List.ext_getElem (by rw [length_eval, hlen]) fun i hi hi' =>
      Bool.eq_iff_iff.mpr ?_
    have hi'' : i < I.toDomainInterpretation.card (ofString w hw) := by
      simpa only [length_eval] using hi
    rw [show (I.eval w hw)[i] = true ↔ _ from I.getElem_eval_eq_true_iff hw ⟨i, hi''⟩]
    let t : Fin (I.toDomainInterpretation.card
        (decoded stringVocabulary (encodeString w) hw)) :=
      ⟨i, by rw [decoded_encodeString hw]; exact hi''⟩
    have htab := DomainInterpretation.table_encodedMap I.toDomainInterpretation stringVocabulary
      stringVocabulary ha hw stringBit1 (fun _ => t)
    have htup : tupleIndex (fun _ : Fin 1 => t) = i := by simp [tupleIndex_apply, t]
    rw [htup, List.getD_eq_getElem _ _ hi'] at htab
    rw [htab, I.realize_rel_stringBit1]
    have hM (M : Structure stringLanguage) (hM : M = ofString w hw)
        (hm : i < I.toDomainInterpretation.card M) :
        I.bit.Realize (I.toDomainInterpretation.unrank (ofString w hw) ⟨i, hi''⟩) ↔
          I.bit.Realize (I.toDomainInterpretation.unrank M ⟨i, hm⟩) := by
      subst hM
      rfl
    exact hM _ (decoded_encodeString hw) t.isLt
  · rw [evalTotal, dite_eq_right hw, DomainInterpretation.encodedMap_of_not_admissible _ _ _
      (fun h => hw h.2)]
    rfl

end StringQuery

/-- The identity `1`-ary query, copying each bit of the input (`φ₀ = ⊤`, `φ₁ = S(v₁)`). -/
@[expose] def StringQuery.id : StringQuery 1 where
  domain := ⊤
  bit := Relations.formula
    ((LHom.sumInl : stringLanguage →ᴸ language stringLanguage).onRelation stringBit1)
    (fun _ => Term.var 0)

@[simp] theorem StringQuery.eval_id {w : List Bool} (hw : 2 ≤ w.length) :
    StringQuery.id.eval w hw = w := by
  have hd : ∀ x : Fin 1 → Fin (ofString w hw).size,
      StringQuery.id.toDomainInterpretation.domain.Realize x := fun _ =>
    Formula.realize_top.mpr trivial
  have hc : StringQuery.id.toDomainInterpretation.card (ofString w hw) = w.length := by
    rw [DomainInterpretation.card_of_forall hd, pow_one, size_ofString]
  refine List.ext_getElem (by rw [length_eval, hc]) fun i hi hi' => Bool.eq_iff_iff.mpr ?_
  let t : Fin (StringQuery.id.toDomainInterpretation.card (ofString w hw)) := ⟨i, hc ▸ hi'⟩
  rw [show (StringQuery.id.eval w hw)[i] = true ↔ _ from
    StringQuery.id.getElem_eval_eq_true_iff hw t]
  have hbit (v : Fin 1 → ofString w hw) :
      StringQuery.id.bit.Realize v ↔ w[(v 0).val]'(v 0).isLt = true := by
    simp only [StringQuery.id, Formula.realize_rel]
    rfl
  rw [hbit]
  have hu : (StringQuery.id.toDomainInterpretation.unrank (ofString w hw) t 0).val = i := by
    have hr := DomainInterpretation.lexRank_unrank_of_forall hd t
    rw [lexRank_apply] at hr
    simpa [t] using hr
  simp only [hu]

/-! ### Reductions -/

/-- `I` reduces `A` to `B` on strings of length at least `2`. -/
@[expose] def StringQuery.Reduces {k : ℕ} (I : StringQuery k) (A B : Set (List Bool)) : Prop :=
  ∀ w (hw : 2 ≤ w.length), w ∈ A ↔ I.eval w hw ∈ B

/-- `f` computes some uncertified domain-compacting `StringQuery` of positive arity on all strings
of length at least `2` (short strings may be mapped arbitrarily by `f`, since `A_w` is defined for
`ℓ ≥ 2`). Because no `DomainInterpretation.Certificate` is required, this class strictly extends
certified first-order maps (matching `IsDomainMap`) and can count. -/
@[expose] def IsStringDomainMap (f : List Bool → List Bool) : Prop :=
  ∃ (k : ℕ) (_ : 0 < k) (I : StringQuery k), ∀ w (hw : 2 ≤ w.length), f w = I.eval w hw

/-- Uncertified domain-compaction reducibility on bit-string languages: some `IsStringDomainMap`
preserves membership for all `w ∈ {0, 1}*` (in particular all `|w| ≥ 2`). Because no
`DomainInterpretation.Certificate` is required, this relation strictly contains `≤_fo`, is not
transitive, and does not preserve `FO(≤, BIT)` or `AC⁰` downward. -/
@[expose] def StringDomainReduces (A B : Set (List Bool)) : Prop :=
  Complexity.ManyOneReducibleBy IsStringDomainMap A B

/-- A `StringDomainReduces` witness yields a positive-arity `I.Reduces A B`. -/
theorem StringDomainReduces.exists_query_reduces {A B : Set (List Bool)}
    (h : StringDomainReduces A B) :
    ∃ (k : ℕ) (_ : 0 < k) (I : StringQuery k), I.Reduces A B := by
  obtain ⟨f, ⟨k, hk, I, hf⟩, hAB⟩ := h
  exact ⟨k, hk, I, fun w hw => hf w hw ▸ hAB w⟩

/-- The identity function is an uncertified string domain map (witnessed by `StringQuery.id`). -/
theorem isStringDomainMap_id : IsStringDomainMap id :=
  ⟨1, Nat.one_pos, StringQuery.id, fun _ hw => (StringQuery.eval_id hw).symm⟩

/-- `StringDomainReduces` is reflexive. -/
@[refl]
theorem StringDomainReduces.refl (A : Set (List Bool)) : StringDomainReduces A A :=
  Complexity.ManyOneReducibleBy.refl isStringDomainMap_id A

/-- `StringDomainReduces` respects complements. -/
theorem StringDomainReduces.compl {A B : Set (List Bool)} (h : StringDomainReduces A B) :
    StringDomainReduces Aᶜ Bᶜ :=
  Complexity.ManyOneReducibleBy.compl h

end Cslib.Logic.FO.Ordered
