/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Logics.FirstOrder.Ordered.Reduction
public import CslibFrontier.Logics.FirstOrder.Ordered.String
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reduction
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Logics.FirstOrder.Encoding.LogSpace
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# No `R`-complete language under string domain-compaction or first-order reductions

Every fixed `StringQuery k` has `evalTotal` computable in deterministic logarithmic space
(`StringQuery.computableInLogSpace_evalTotal`), by encoding `w` to `encodeString w`, running the
uncertified domain-counting transducer of `DomainInterpretation.computableInLogSpace_encodedMap`,
and projecting out the unary table. Hence uncertified domain-compaction reducibility on bit strings
(`StringDomainReduces`, which strictly contains `≤_fo`, is non-transitive, and does not preserve
`FO(≤, BIT)` or `AC⁰` downward) still implies `≤ₘᴸ` and thus `≤ₘᵖ`.

By `exists_isDecidable_not_polyTimeReducible` (undelayed diagonalization over `transducerIndexed`
composed with a decider in
`CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Diagonal`), for every
decidable `C` there is a decidable `D` with `¬ StringDomainReduces D C`
(`exists_isDecidable_not_stringDomainReduces`), so `R` has no complete (or hard decidable) language
under `StringDomainReduces` (`not_exists_isDecidable_stringDomainComplete`), and hence none under
any narrower notion such as `≤_fo`. In fact cofinal disagreement with lower
`≤ₘᵖ`-cone members (`RecursivelyPresentable.exists_isDecidable_forall_exists_not_iff`) refutes
even `0`-ary queries and eventual `ℓ ≥ n₀` reductions simultaneously for `D`
(`exists_isDecidable_forall_not_eventually_reduces`). For arbitrary total computable reductions
`≤ₘ`, by contrast, `IsDecidable.mappingReducible_of_mem_notMem` applies.

The same cofinal diagonalization rules out `≤_fo`-complete decidable ordered queries for general
finite relational vocabularies under certified `Ordered.Reduces`
(`exists_isDecidable_not_reduces_query`), pulling target decidability back along a total decoder
for `encStructure`.

These non-completeness statements are standard diagonalization folklore with no cited named source
theorem (original arrangement reusing the native `FO ⊆ L` transducer in place of a standalone
uniform first-order syntax evaluator).

## Main results

* `Cslib.Logic.FO.Ordered.StringQuery.computableInLogSpace_evalTotal`: total query evaluation is
  logspace (hence polynomial-time).
* `Cslib.Logic.FO.Ordered.IsStringDomainMap.computableInLogSpace`,
  `StringDomainReduces.logSpaceReducible`: uncertified string domain-compaction reducibility
  implies `≤ₘᴸ` on bit strings.
* `Cslib.Logic.FO.Ordered.exists_isDecidable_forall_not_eventually_reduces`,
  `exists_isDecidable_not_stringDomainReduces`: for every decidable `C` there is a decidable `D`
  with `¬ StringDomainReduces D C`.
* `Cslib.Logic.FO.Ordered.not_exists_isDecidable_stringDomainComplete`: `R` has no complete
  bit-string language under `StringDomainReduces`.
* `Cslib.Logic.FO.Ordered.exists_isDecidable_not_reduces_query`: general-vocabulary ordered query
  non-hardness for decidable targets under `Reduces`.
-/

public section

namespace Cslib.Logic.FO.Ordered

open Turing.MultiTapeTM Cslib.Complexity FirstOrder Language

/-- **Total evaluation of a fixed string query is computable in logarithmic space**, hence always
halts on all inputs (outputting `I(w)` for `|w| ≥ 2` and `[]` for `|w| < 2`). -/
theorem StringQuery.computableInLogSpace_evalTotal {k : ℕ} (I : StringQuery k) :
    ComputableInLogSpace I.evalTotal encBits encBits := by
  have henc : ComputableInLogSpace encodeString encBits encStructure := by
    unfold encodeString
    fun_prop
  have htab : ComputableInLogSpace (fun a : EncodedStructure => a.tables.headD [])
      encStructure encBits := by
    fun_prop
  have heq : I.evalTotal = fun w =>
      (I.toDomainInterpretation.encodedMap stringVocabulary stringVocabulary
        (encodeString w)).tables.headD [] := funext I.evalTotal_eq_headD
  rw [heq]
  exact htab.comp ((I.toDomainInterpretation.computableInLogSpace_encodedMap _ _).comp henc)

/-- Every uncertified string domain map is logspace computable (short inputs are handled by
constants). -/
theorem IsStringDomainMap.computableInLogSpace {f : List Bool → List Bool}
    (hf : IsStringDomainMap f) :
    ComputableInLogSpace f encBits encBits := by
  obtain ⟨_, _, I, hfI⟩ := hf
  have heq : f = fun w =>
      if w.length ≤ 0 then f []
      else if w.length ≤ 1 then if w.headD false then f [true] else f [false]
      else I.evalTotal w := by
    funext w
    rcases w with _ | ⟨b, _ | ⟨c, w⟩⟩
    · simp
    · cases b <;> simp
    · have h2 : 2 ≤ (b :: c :: w).length := by simp
      simp [hfI _ h2]
  rw [heq]
  have := I.computableInLogSpace_evalTotal
  fun_prop

/-- Uncertified string domain-compaction reducibility implies `≤ₘᴸ` on bit-string languages. -/
theorem StringDomainReduces.logSpaceReducible {A B : Set (List Bool)}
    (h : StringDomainReduces A B) :
    LogSpaceReducible encBits encBits A B :=
  let ⟨f, hf, hAB⟩ := h
  ⟨f, hf.computableInLogSpace, hAB⟩

/-! ### Diagonalization -/

/-- For every decidable `C`, some decidable `D` is not reducible to `C` by any query `I` (of any
arity, including `0`) even for all sufficiently long strings; taking `n₀ = 0` rules out
`I.Reduces D C` on `ℓ ≥ 2`. -/
theorem exists_isDecidable_forall_not_eventually_reduces {C : Set (List Bool)}
    (hC : IsDecidable C encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧
      ∀ {k : ℕ} (I : StringQuery k) (n₀ : ℕ),
        ∃ w : List Bool, ∃ hw : 2 ≤ w.length,
          n₀ ≤ w.length ∧ ¬(w ∈ D ↔ I.eval w hw ∈ C) := by
  obtain ⟨D, hD, hcof⟩ :=
    (recursivelyPresentable_polyTimeReducible_le hC).exists_isDecidable_forall_exists_not_iff
  refine ⟨D, hD, fun I n₀ => ?_⟩
  have hpre : PolyTimeReducible encBits encBits (I.evalTotal ⁻¹' C) C :=
    ⟨I.evalTotal, I.computableInLogSpace_evalTotal.computableInPolyTime, fun _ => Iff.rfl⟩
  obtain ⟨w, hwn, hne⟩ := hcof _ hpre (n₀ + 2)
  have h2 : 2 ≤ w.length := by omega
  refine ⟨w, h2, by omega, ?_⟩
  simpa [I.evalTotal_of_two_le h2] using hne

/-- **For every `C ∈ R` there is `D ∈ R` with `¬ StringDomainReduces D C`.** Since
`StringDomainReduces` strictly contains `≤_fo`, this is strictly stronger than ruling out `≤_fo`. -/
theorem exists_isDecidable_not_stringDomainReduces {C : Set (List Bool)}
    (hC : IsDecidable C encBits) :
    ∃ D : Set (List Bool), IsDecidable D encBits ∧ ¬StringDomainReduces D C :=
  let ⟨D, hD, hn⟩ := exists_isDecidable_not_polyTimeReducible hC
  ⟨D, hD, fun h => hn h.logSpaceReducible.polyTimeReducible⟩

/-- **`R` has no complete language under `StringDomainReduces`.** -/
theorem not_exists_isDecidable_stringDomainComplete :
    ¬∃ C : Set (List Bool), IsDecidable C encBits ∧
      ∀ D : Set (List Bool), IsDecidable D encBits → StringDomainReduces D C := by
  rintro ⟨C, hC, hhard⟩
  obtain ⟨D, hD, hn⟩ := exists_isDecidable_not_stringDomainReduces hC
  exact hn (hhard D hD)

/-! ### General-vocabulary ordered query variant -/

private theorem isDecidable_encodedLanguage_toStringQuery {D : Set (List Bool)}
    (hD : IsDecidable D encBits) :
    IsDecidable ((toStringQuery D).encodedLanguage stringVocabulary) encStructure := by
  obtain ⟨f, hf, hfD⟩ := hD.exists_isComputable
  have hhd : ComputableInPolyTime (fun a : EncodedStructure => a.tables.headD [])
      encStructure encBits := by
    fun_prop
  have hok : ComputableInPolyTime
      (fun a : EncodedStructure => stringVocabulary.checkShape a && decide (2 ≤ a.card))
      encStructure encBool := by
    have : ComputableInPolyTime stringVocabulary.checkShape encStructure encBool := by fun_prop
    polytime
  have hfalse : IsComputable (fun _ : EncodedStructure => false) encStructure encBool :=
    (ComputableInPolyTime.const (encIn := encStructure) (encOut := encBool) false).isComputable
  refine isDecidable_iff.mpr ⟨_, IsComputable.ite hok.isComputable
    (hf.comp hhd.isComputable) hfalse, fun a => ?_⟩
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, Function.comp_apply,
    ← stringVocabulary.checkShape_eq_true_iff]
  by_cases hc : stringVocabulary.checkShape a = true ∧ 2 ≤ a.card
  · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, true_and, exists_true_left]
    change toString (decoded stringVocabulary a hc.2) ∈ D ↔ _
    rw [toString_decoded ((stringVocabulary.checkShape_eq_true_iff a).mp hc.1) hc.2, hfD]
  · have : (stringVocabulary.checkShape a && decide (2 ≤ a.card)) = false := by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hs : stringVocabulary.checkShape a = true
      · exact Or.inr fun h => hc ⟨hs, h⟩
      · exact Or.inl (Bool.eq_false_iff.mpr hs)
    simp only [this, Bool.false_eq_true, ↓reduceIte, iff_false, not_and, not_exists]
    intro hs h2 _
    exact hc ⟨hs, h2⟩

/-- For any finite relational target vocabulary and ordered query `K'` whose encoded language is
decidable, some ordered string query `K` with decidable encoded language does not `≤_fo`-reduce
to `K'` under certified `Ordered.Reduces`. Thus no decidable-encoded query on any vocabulary is
hard for decidable-encoded queries. -/
theorem exists_isDecidable_not_reduces_query {L' : Language} [L'.IsRelational]
    (v' : Vocabulary L') {K' : Query L'}
    (hK' : IsDecidable (K'.encodedLanguage v') encStructure) :
    ∃ K : Query stringLanguage,
      IsDecidable (K.encodedLanguage stringVocabulary) encStructure ∧ ¬Reduces K K' := by
  let dec : Decoder encStructure :=
    (Decoder.pair Decoder.unary (Decoder.list Decoder.bits)).map
      (fun p => ⟨p.1, p.2⟩) (fun a => (a.card, a.tables)) (fun _ => rfl) (fun _ => rfl)
  have hcb : IsDecidable (dec.decode ⁻¹' K'.encodedLanguage v') encBits :=
    hK'.of_mappingReducible ⟨dec.decode, dec.computableInPolyTime.isComputable, fun _ => Iff.rfl⟩
  obtain ⟨D, hD, hcof⟩ :=
    (recursivelyPresentable_polyTimeReducible_le hcb).exists_isDecidable_forall_exists_not_iff
  refine ⟨toStringQuery D, isDecidable_encodedLanguage_toStringQuery hD, fun hred => ?_⟩
  have henc : ComputableInPolyTime encodeString encBits encStructure := by
    unfold encodeString
    fun_prop
  have hid : PolyTimeReducible encStructure encBits (K'.encodedLanguage v')
      (dec.decode ⁻¹' K'.encodedLanguage v') :=
    ⟨encStructure, ComputableInPolyTime.of_eq fun _ => rfl,
      fun _ => by simp only [Set.mem_preimage, dec.decode_enc]⟩
  have hpre : PolyTimeReducible encBits encBits
      (encodeString ⁻¹' (toStringQuery D).encodedLanguage stringVocabulary)
      (dec.decode ⁻¹' K'.encodedLanguage v') :=
    PolyTimeReducible.trans ⟨encodeString, henc, fun _ => Iff.rfl⟩
      ((hred.logSpaceReducible stringVocabulary v').polyTimeReducible.trans hid)
  obtain ⟨w, hw, hne⟩ := hcof _ hpre 2
  exact hne (encodeString_mem_encodedLanguage_toStringQuery hw).symm

end Cslib.Logic.FO.Ordered
