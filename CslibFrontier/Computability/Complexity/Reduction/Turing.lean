/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.OneOne
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-time Turing reductions and the Turing bridge

A polynomial-time Turing reduction (Cook reduction) `A ≤ᵖ_T B` allows adaptive queries to an
oracle for `B` within polynomial time [Ladner, Lynch and Selman][LadnerLynchSelman1975],
[Arora and Barak, Section 3.4][AroraBarak09].

## Main definitions

* `Cslib.Complexity.PolyTimeTuringReducible`: polynomial-time Turing reducibility.
* `Cslib.Complexity.PolyTimeTuringHard`, `Cslib.Complexity.PolyTimeTuringComplete`: hardness and
  completeness under polynomial-time Turing reductions.
* `Cslib.Complexity.NPTuringHard`, `Cslib.Complexity.NPTuringComplete`: Turing hardness and
  completeness for `NP`.
* `Cslib.Complexity.coNPTuringHard`, `Cslib.Complexity.coNPTuringComplete`: Turing hardness and
  completeness for `coNP`.
* `Cslib.Complexity.PPTuringHard`, `Cslib.Complexity.PPTuringComplete`: Turing hardness and
  completeness for `PP`.
* `Cslib.Complexity.PSPACETuringHard`, `Cslib.Complexity.PSPACETuringComplete`: Turing hardness and
  completeness for `PSPACE`.

## Main results

* `Cslib.Complexity.PolyTimeTuringReducible.mem_PWithOracle_image`,
  `Cslib.Complexity.polyTimeTuringReducible_iff_mem_PWithOracle_of_range_mem_P`,
  `Cslib.Complexity.polyTimeTuringReducible_iff_mem_PWithOracle_of_decoder`: **the Turing bridge**,
  relating `A ≤ᵖ_T B` to `A ∈ P^(encB '' B)` (with full equivalence whenever `Set.range encB ∈ P`
  or `encB` has a total polynomial-time `Decoder`).
* `Cslib.Complexity.polyTimeTuringReducible_bits_iff_mem_PWithOracle`: for word languages,
  `A ≤ᵖ_T B ↔ A ∈ P^B`.
* `Cslib.Complexity.PolyTimeReducible.polyTimeTuringReducible`: many-one reductions are Turing
  reductions (`≤ₘ ⇒ ≤_T`).
* `Cslib.Complexity.PolyTimeOneOneReducible.polyTimeTuringReducible`: one-one reductions are Turing
  reductions (`≤₁ ⇒ ≤_T`).
* `Cslib.Complexity.computableInPolyTimeWithOracle_map_mem`,
  `Cslib.Complexity.computableInPolyTimeWithOracle_truthTableAnswers`: answering a polynomial-time
  batch of oracle queries in polynomial time relative to the oracle.
* `Cslib.Complexity.PolyTimeTruthTableReducible.polyTimeTuringReducible`,
  `Cslib.Complexity.PolyTimeKTruthTableReducible.polyTimeTuringReducible`,
  `Cslib.Complexity.PolyTimeBTTReducible.polyTimeTuringReducible`,
  `Cslib.Complexity.PolyTimePTTReducible.polyTimeTuringReducible`,
  `Cslib.Complexity.PolyTimeDTTReducible.polyTimeTuringReducible`,
  `Cslib.Complexity.PolyTimeCTTReducible.polyTimeTuringReducible`: truth-table, `k`-truth-table,
  bounded, positive, disjunctive, and conjunctive truth-table reductions are Turing reductions
  (`≤_tt, ≤_{k-tt}, ≤_btt, ≤_ptt, ≤_dtt, ≤_ctt ⇒ ≤_T`).
* `Cslib.Complexity.PolyTimeTuringReducible.refl`: reflexivity.
* `Cslib.Complexity.PolyTimeTuringReducible.mem_PWithOracle`: `P^O` is closed under Turing
  reductions for arbitrary encodings, by oracle substitution
  (`Cslib.Complexity.PWithOracle_subset_of_mem_PWithOracle`).
* `Cslib.Complexity.PolyTimeTuringReducible.trans`: transitivity of polynomial-time Turing
  reductions across arbitrary encodings (`≤_T ∘ ≤_T ⇒ ≤_T`).
* `Cslib.Complexity.PolyTimeReducible.trans_turing`: pre-composition with a many-one reduction
  (`≤ₘ ∘ ≤_T ⇒ ≤_T`).
* `Cslib.Complexity.PolyTimeTuringReducible.compl_left`,
  `Cslib.Complexity.PolyTimeTuringReducible.compl_right`: complementation of the source or target
  language.
* `Cslib.Complexity.PolyTimeTuringReducible.compl_self`: a language's complement Turing-reduces to
  the language itself (`Aᶜ ≤_T A`).
* `Cslib.Complexity.PolyTimeTuringReducible.mem_P`: `P` is closed under Turing reductions for
  arbitrary encodings.
* `Cslib.Complexity.PolyTimeHard.polyTimeTuringHard`: many-one hardness implies Turing hardness.
* `Cslib.Complexity.coNPHard.npTuringHard`, `Cslib.Complexity.NPHard.coNPTuringHard`: Turing
  hardness across complementation between `NP` and `coNP`.
* `Cslib.Complexity.PolyTimeHard.polyTimeTuringHard_of_turing`: transferring many-one hardness
  across a Turing reduction.
* `Cslib.Complexity.PolyTimeTuringHard.trans`: transferring Turing hardness across a Turing
  reduction; with membership in `NP` this is the Cook-reduction form of
  [Goldreich, Proposition 2.20][Goldreich2008].
* Hardness transfer to `P`:
  * `Cslib.Complexity.NPHard.P_eq_NP_of_turing_mem_P`: if an NP-hard problem Turing-reduces to a
    problem in `P`, then `P = NP`.
  * `Cslib.Complexity.PolyTimeHard.P_eq_PP_of_turing_mem_P`: if a PP-hard problem Turing-reduces
    to a problem in `P`, then `P = PP`.
  * `Cslib.Complexity.PSPACEHard.P_eq_PSPACE_of_turing_mem_P`: if a PSPACE-hard problem
    Turing-reduces to a problem in `P`, then `P = PSPACE`.
* `Cslib.Complexity.NPHard.NP_eq_coNP_of_turing_mem_NP_inter_coNP`: if an NP-hard problem
  Turing-reduces to a bit-string problem in `NP ∩ coNP`, then `NP = coNP`.

## References

* [R. E. Ladner, N. A. Lynch, A. L. Selman, *A comparison of polynomial time
  reducibilities*][LadnerLynchSelman1975]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2008]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β γ : Type}
variable {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encL : γ ↪ List Bool}
variable {A : Set α} {B : Set β} {L : Set γ}

/-- `A` is polynomial-time Turing reducible to `B` (`A ≤ᵖ_T B`): one deterministic polynomial-time
oracle program decides `A` against every oracle language agreeing with `B` on `Set.range encB`
[Ladner, Lynch and Selman][LadnerLynchSelman1975].

Quantifying over all admissible oracle languages matching `B` on encoded instances `encB b`
(matching `PromiseProblem.PolyTimeTuringReducible`) prevents off-range queries from leaking
`Set.range encB` on arbitrary encodings.

Query and resource conventions: an algorithm is represented by a single deterministic, adaptive
`WordQueryComp` program certified by `IsOraclePolyTimeOn`. The clock is polynomial in `|encA a|`,
with each query symbol costing one step, bounding both query length and the number of queries
via `IsOraclePolyTimeOn.query_bounds`. Oracle evaluation itself takes one step. -/
def PolyTimeTuringReducible (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α)
    (B : Set β) : Prop :=
  PolyTimeOracleProgram encA encBool
    (fun O => ∀ b, b ∈ B ↔ encB b ∈ O) (fun f => ∀ a, a ∈ A ↔ f a = true)

/-- Evaluating a polynomial-time Turing reduction against the image oracle `encB '' B` places `A`
in `P^(encB '' B)`. -/
theorem PolyTimeTuringReducible.mem_PWithOracle_image
    (h : PolyTimeTuringReducible encA encB A B) : A ∈ PWithOracle (encB '' B) encA :=
  h.exists_computableInPolyTimeWithOracle fun _ => encB.injective.mem_set_image.symm

/-- On bitstring languages with the default encoding `encBits`, `A ≤ᵖ_T B` is exactly `A ∈ P^B`. -/
theorem polyTimeTuringReducible_bits_iff_mem_PWithOracle {B : Set (List Bool)} :
    PolyTimeTuringReducible encA encBits A B ↔ A ∈ PWithOracle B encA := by
  constructor
  · intro h
    exact h.exists_computableInPolyTimeWithOracle (A := B) fun _ => Iff.rfl
  · rintro ⟨f, hf, hA⟩
    exact PolyTimeOracleProgram.of_computableInPolyTimeWithOracle hf fun O hO =>
      ⟨Set.ext fun w => (hO w).symm, hA⟩

open Classical in
/-- Every polynomial-time many-one reduction is a polynomial-time Turing reduction making a
single query to the oracle. -/
theorem PolyTimeReducible.polyTimeTuringReducible
    (h : PolyTimeReducible encA encB A B) : PolyTimeTuringReducible encA encB A B := by
  obtain ⟨f, hf, hAB⟩ := h
  exact PolyTimeOracleProgram.of_query (req := fun a => encB (f a)) hf.encoding_comp
    fun _ hO a => by
      rw [decide_eq_true_iff, ← hO (f a), hAB a]

/-- A one-one reduction is a polynomial-time Turing reduction. -/
theorem PolyTimeOneOneReducible.polyTimeTuringReducible
    (h : PolyTimeOneOneReducible encA encB A B) : PolyTimeTuringReducible encA encB A B :=
  h.polyTimeReducible.polyTimeTuringReducible

/-! ### Truth-table reductions are Turing reductions -/

/-- One step of `queryWords`: ask the first remaining word, and append whether its reply begins
with `true` to the accumulated answer word. -/
def queryWordsStep (s : List (List Bool) × List Bool) :
    WordQueryComp Unit (List (List Bool) × List Bool) :=
  if s.1.isEmpty then pure s else
    (fun reply => (s.1.tail, s.2 ++ [reply == [true]])) <$>
      (List.take 1 <$> OracleComp.query ((), s.1.headD []))

/-- Ask the oracle every word of the list, in order, and collect the one-bit answers. -/
def queryWords (words : List (List Bool)) : WordQueryComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate words.length queryWordsStep (words, [])

private theorem interpret_queryWordsStep (s : List (List Bool) × List Bool) :
    OracleComp.interpret ProbOracleComp.query (queryWordsStep s) =
      if s.1.isEmpty then pure s else
        (fun reply => (s.1.tail, s.2 ++ [reply == [true]])) <$>
          (List.take 1 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), s.1.headD [])) := by
  unfold queryWordsStep
  split <;> simp [OracleComp.interpret_map, OracleComp.interpret_query]

/-- Asking every word of a list and collecting the one-bit answers is strict oracle PPT: each step
pops one word from the framed list and appends one bit to the answer word, so the encoded state
never grows. -/
theorem isOraclePPTOn_queryWords :
    Probability.IsOraclePPTOn (encList encBits) encBits
      (fun words => OracleComp.interpret ProbOracleComp.query (queryWords words)) := by
  simp only [queryWords, OracleComp.interpret_map, OracleComp.interpret_iterate]
  refine Probability.IsOraclePPTOn.map (Probability.IsOraclePPTOn.iterate_of_bounded_growth
    (stateEncoding := encProd (encList encBits) encBits) (by fun_prop) (by fun_prop) ?_
    (growth := 0) ?_) (by fun_prop)
  · simp only [interpret_queryWordsStep]
    realize_ppt
  · intro state next hnext
    rw [interpret_queryWordsStep] at hnext
    obtain ⟨words, acc⟩ := state
    cases words with
    | nil => rw [OracleComp.eq_of_mem_supportWith_pure hnext]; simp
    | cons word words =>
      obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      enc_len [List.length_singleton, List.tail_cons, length_encList, List.map_cons, List.sum_cons]

open Classical in
private theorem interpret_id_queryWordsStep (O : Set (List Bool)) (word : List Bool)
    (words : List (List Bool)) (acc : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle O) (queryWordsStep (word :: words, acc)) =
      (words, acc ++ [decide (word ∈ O)]) := by
  simp only [queryWordsStep, List.isEmpty_cons, Bool.false_eq_true, ite_false]
  change (fun reply : List Bool => (words, acc ++ [reply == [true]]))
    (List.take 1 (languageOracle O ((), word))) = _
  rw [languageOracle_apply]
  cases decide (word ∈ O) <;> rfl

open Classical in
/-- Interpreting `queryWords words` against `languageOracle O` returns the list of membership
decisions `words.map (fun word => decide (word ∈ O))`. -/
theorem interpret_queryWords (O : Set (List Bool)) (words : List (List Bool)) :
    OracleComp.interpret (m := Id) (languageOracle O) (queryWords words) =
      words.map fun word => decide (word ∈ O) := by
  have key (words : List (List Bool)) : ∀ acc : List Bool,
      OracleComp.interpret (m := Id) (languageOracle O)
        (OracleComp.iterate words.length queryWordsStep (words, acc)) =
        ([], acc ++ words.map fun word => decide (word ∈ O)) := by
    induction words with
    | nil => intro acc; simp only [List.length_nil, List.map_nil, List.append_nil]; rfl
    | cons word words ih =>
      intro acc
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind]
      change OracleComp.interpret (m := Id) (languageOracle O)
        (OracleComp.iterate words.length queryWordsStep
          (OracleComp.interpret (m := Id) (languageOracle O)
            (queryWordsStep (word :: words, acc)))) = _
      simp [interpret_id_queryWordsStep, ih, List.append_assoc]
  rw [queryWords, OracleComp.interpret_map, key, List.nil_append]
  rfl

/-- Every oracle query made by `queryWords words` asks for a word in `words`. -/
theorem mem_queriesWith_queryWords
    (answer : (q : Unit × List Bool) → List Bool) (words : List (List Bool))
    {q : Unit × List Bool} (hq : q ∈ OracleComp.queriesWith answer (queryWords words)) :
    q.2 ∈ words := by
  have key : ∀ (ws : List (List Bool)) (acc : List Bool) {q : Unit × List Bool},
      q ∈ OracleComp.queriesWith answer (OracleComp.iterate ws.length queryWordsStep (ws, acc)) →
        q.2 ∈ ws := by
    intro ws
    induction ws with
    | nil =>
      intro acc q hq
      simp only [List.length_nil, OracleComp.iterate, OracleComp.queriesWith_pure,
        List.not_mem_nil] at hq
    | cons w rest ih =>
      intro acc q hq
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.queriesWith_bind] at hq
      rcases List.mem_append.mp hq with hq₁ | hq₂
      · simp only [queryWordsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, OracleComp.queriesWith_map, OracleComp.queriesWith_query,
          List.mem_singleton] at hq₁
        subst hq₁
        exact List.mem_cons_self
      · obtain ⟨b, hb⟩ : ∃ b, OracleComp.interpret (m := Id) answer
            (queryWordsStep (w :: rest, acc)) = (rest, acc ++ [b]) :=
          ⟨List.take 1 (answer ((), w)) == [true], rfl⟩
        rw [hb] at hq₂
        exact List.mem_cons_of_mem w (ih (acc ++ [b]) hq₂)
  unfold queryWords at hq
  rw [OracleComp.queriesWith_map] at hq
  exact key words [] hq

open Classical in
/-- Evaluating membership in `O` across a list of words is computable in polynomial time relative
to `O`. -/
theorem computableInPolyTimeWithOracle_map_mem (O : Set (List Bool)) :
    ComputableInPolyTimeWithOracle O
      (fun words : List (List Bool) => words.map fun word => decide (word ∈ O))
      (encList encBits) encBits :=
  ⟨queryWords, isOraclePPTOn_queryWords.isOraclePolyTimeOn, interpret_queryWords O⟩

/-- Computing the semantic answer word `truthTableAnswers (q ⁻¹' B) r` of a polynomial-time batch
of queries `(r, q)` is polynomial time relative to the encoded oracle language `encB '' B`. -/
theorem computableInPolyTimeWithOracle_truthTableAnswers {r : α → ℕ} {q : α × ℕ → β}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB) :
    ComputableInPolyTimeWithOracle (encB '' B) (truthTableAnswers (q ⁻¹' B) r) encA encBits := by
  classical
  have hbatch : ComputableInPolyTime
      (fun a => (List.range (r a)).map fun i => encB (q (a, i))) encA (encList encBits) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp hr) hq.encoding_comp
  have hq_mem := (computableInPolyTimeWithOracle_map_mem (encB '' B)).preprocess hbatch
  convert hq_mem using 2
  rw [truthTableAnswers_eq_map_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp

/-- **Every polynomial-time truth-table reduction is a polynomial-time Turing reduction**
(`≤_tt ⇒ ≤_T`) [Ladner, Lynch and Selman][LadnerLynchSelman1975]. -/
theorem PolyTimeTruthTableReducible.polyTimeTuringReducible
    (h : PolyTimeTruthTableReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A B := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hA⟩ := h
  have hbatch : ComputableInPolyTime
      (fun a => (List.range (r a)).map fun i => encB (q (a, i))) encA (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hr) hq.encoding_comp
  refine PolyTimeOracleProgram.of_program
    (((isOraclePPTOn_queryWords.preprocess hbatch).isOraclePolyTimeOn).map_with
      (f := fun a ans => d (a, ans)) hd) fun O hO a => ?_
  have hans : ((List.range (r a)).map fun i => encB (q (a, i))).map (fun w => decide (w ∈ O)) =
      truthTableAnswers (q ⁻¹' B) r a := by
    rw [truthTableAnswers_eq_map_range, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Set.mem_preimage, decide_eq_decide]
    exact (hO (q (a, i))).symm
  dsimp only
  rw [OracleComp.interpret_map, interpret_queryWords]
  change a ∈ A ↔ d (a, _) = true
  rw [hans]
  exact hA a

/-- Every `k`-truth-table reduction is a polynomial-time Turing reduction (`≤_{k-tt} ⇒ ≤_T`). -/
theorem PolyTimeKTruthTableReducible.polyTimeTuringReducible {k : ℕ}
    (h : PolyTimeKTruthTableReducible k encA encB A B) :
    PolyTimeTuringReducible encA encB A B :=
  h.polyTimeBTTReducible.polyTimeTruthTableReducible.polyTimeTuringReducible

/-- Every bounded truth-table reduction is a polynomial-time Turing reduction (`≤_btt ⇒ ≤_T`). -/
theorem PolyTimeBTTReducible.polyTimeTuringReducible
    (h : PolyTimeBTTReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A B :=
  h.polyTimeTruthTableReducible.polyTimeTuringReducible

/-- Every positive truth-table reduction is a polynomial-time Turing reduction (`≤_ptt ⇒ ≤_T`). -/
theorem PolyTimePTTReducible.polyTimeTuringReducible
    (h : PolyTimePTTReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A B :=
  h.polyTimeTruthTableReducible.polyTimeTuringReducible

/-- Every disjunctive truth-table reduction is a polynomial-time Turing reduction
(`≤_dtt ⇒ ≤_T`). -/
theorem PolyTimeDTTReducible.polyTimeTuringReducible
    (h : PolyTimeDTTReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A B :=
  h.polyTimeTruthTableReducible.polyTimeTuringReducible

/-- Every conjunctive truth-table reduction is a polynomial-time Turing reduction
(`≤_ctt ⇒ ≤_T`). -/
theorem PolyTimeCTTReducible.polyTimeTuringReducible
    (h : PolyTimeCTTReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A B :=
  h.polyTimeTruthTableReducible.polyTimeTuringReducible

/-! ### The Turing bridge -/

/-- **The Turing bridge for `P`-recognizable encodings**: when `Set.range encB ∈ P encBits`,
`A ≤ᵖ_T B` is equivalent to `A ∈ P^(encB '' B)`. Each query filters off-range words to `false`
using the polynomial-time range decider. -/
theorem polyTimeTuringReducible_iff_mem_PWithOracle_of_range_mem_P
    (hrange : Set.range encB ∈ P encBits) :
    PolyTimeTuringReducible encA encB A B ↔ A ∈ PWithOracle (encB '' B) encA := by
  classical
  refine ⟨PolyTimeTuringReducible.mem_PWithOracle_image, fun ⟨f, hf, hAf⟩ => ?_⟩
  obtain ⟨r, hr, hrrange⟩ := hrange
  have houter : PolyTimeOracleProgram encA encBool (· = encB '' B)
      (fun g => ∀ a, a ∈ A ↔ g a = true) :=
    PolyTimeOracleProgram.of_computableInPolyTimeWithOracle hf fun _ hO => ⟨hO, hAf⟩
  let inner : List Bool → WordQueryComp Unit Bool :=
    fun w => (fun b => r w && b) <$> queryBit w
  have hinner : IsOraclePolyTimeOn encBits encBool inner :=
    (isOraclePPTOn_queryBit ComputableInPolyTime.id').isOraclePolyTimeOn.map_with
      (f := fun w b => r w && b) (by fun_prop)
  refine houter.substOracle Decoder.bool hinner.isOraclePPTOn fun O hO => ?_
  ext w
  change OracleComp.interpret (m := Id) (languageOracle O) (inner w) = true ↔ w ∈ encB '' B
  rw [show OracleComp.interpret (m := Id) (languageOracle O) (inner w) =
      (r w && OracleComp.interpret (m := Id) (languageOracle O) (queryBit w)) from
    OracleComp.interpret_map ..]
  rw [interpret_queryBit, Bool.and_eq_true, decide_eq_true_eq, ← hrrange w]
  exact ⟨fun ⟨⟨b, hb⟩, hwO⟩ => ⟨b, (hO b).mpr (hb.symm ▸ hwO), hb⟩,
    fun ⟨b, hb, hbw⟩ => ⟨⟨b, hbw⟩, hbw ▸ (hO b).mp hb⟩⟩

/-- **The Turing bridge for encodings with a total polynomial-time decoder**: `A ≤ᵖ_T B` is
equivalent to `A ∈ P^(encB '' B)`. -/
theorem polyTimeTuringReducible_iff_mem_PWithOracle_of_decoder (D : Decoder encB) :
    PolyTimeTuringReducible encA encB A B ↔ A ∈ PWithOracle (encB '' B) encA :=
  polyTimeTuringReducible_iff_mem_PWithOracle_of_range_mem_P D.range_mem_P

/-! ### Transitivity, complementation, and closure of Turing reductions -/

/-- **`P` relative to an oracle is closed under polynomial-time Turing reductions** for arbitrary
encodings, by extending the clocked decider of `B` to all words and applying oracle substitution. -/
theorem PolyTimeTuringReducible.mem_PWithOracle {O : Set (List Bool)}
    (hAB : PolyTimeTuringReducible encA encB A B) (hB : B ∈ PWithOracle O encB) :
    A ∈ PWithOracle O encA := by
  obtain ⟨f, hf, hBf⟩ := hB
  obtain ⟨g, hg, hagree⟩ := hf.exists_bool_extension
  have hO : {w | g w = true} ∈ PWithOracle O encBits := ⟨g, hg, fun _ => Iff.rfl⟩
  have hA : A ∈ PWithOracle {w | g w = true} encA :=
    hAB.exists_computableInPolyTimeWithOracle fun b => by
      simpa only [Set.mem_ofPred_eq, hagree b] using hBf b
  exact PWithOracle_subset_of_mem_PWithOracle hO encA hA

/-- **Polynomial-time Turing reductions compose across arbitrary encodings (`≤_T ∘ ≤_T ⇒ ≤_T`).** -/
@[trans]
theorem PolyTimeTuringReducible.trans
    (hAB : PolyTimeTuringReducible encA encB A B)
    (hBL : PolyTimeTuringReducible encB encL B L) :
    PolyTimeTuringReducible encA encL A L := by
  obtain ⟨progB, hprogB, hBL_spec⟩ := hBL
  obtain ⟨progB', hprogB', hagree⟩ := hprogB.exists_reencoded encBits
  let inner : List Bool → WordQueryComp Unit Bool :=
    fun w => (fun r => r.headD false) <$> progB' w
  have hinner : IsOraclePolyTimeOn encBits encBool inner := hprogB'.map (by fun_prop)
  refine hAB.substOracle Decoder.bool hinner.isOraclePPTOn fun O hO b => ?_
  obtain ⟨g, hg, hBg⟩ := hBL_spec O hO
  change b ∈ B ↔ OracleComp.interpret (m := Id) (languageOracle O) (inner (encB b)) = true
  rw [show OracleComp.interpret (m := Id) (languageOracle O) (inner (encB b)) =
      (OracleComp.interpret (m := Id) (languageOracle O) (progB' (encB b))).headD false from
    OracleComp.interpret_map ..]
  rw [hagree b (encB b) rfl, hg b]
  cases hgb : g b <;> simp [hBg b, hgb]

/-- Every problem reduces to itself under polynomial-time Turing reductions. -/
@[refl]
theorem PolyTimeTuringReducible.refl (encA : α ↪ List Bool) (A : Set α) :
    PolyTimeTuringReducible encA encA A A :=
  (PolyTimeReducible.refl encA A).polyTimeTuringReducible

/-- Pre-composing a polynomial-time Turing reduction with a polynomial-time many-one reduction
yields a polynomial-time Turing reduction. -/
theorem PolyTimeReducible.trans_turing
    (hAL : PolyTimeReducible encA encL A L)
    (hLB : PolyTimeTuringReducible encL encB L B) :
    PolyTimeTuringReducible encA encB A B := by
  obtain ⟨g, hg, hAL⟩ := hAL
  obtain ⟨prog, hcert, hspec⟩ := hLB
  refine ⟨fun a => prog (g a), hcert.preprocess hg, fun O hO => ?_⟩
  obtain ⟨f, hf, hLf⟩ := hspec O hO
  exact ⟨fun a => f (g a), fun a => hf (g a), fun a => (hAL a).trans (hLf (g a))⟩

/-- Negating the boolean output of the decider reduces the complement `Aᶜ` to `B`. -/
theorem PolyTimeTuringReducible.compl_left
    (h : PolyTimeTuringReducible encA encB A B) :
    PolyTimeTuringReducible encA encB Aᶜ B :=
  h.map (g := (!·)) (by fun_prop) fun f hf a => by
    simp [Set.mem_compl_iff, hf a]

private theorem PolyTimeTuringReducible.compl_right_imp
    (h : PolyTimeTuringReducible encA encB A B) :
    PolyTimeTuringReducible encA encB A Bᶜ := by
  classical
  let inner : List Bool → WordQueryComp Unit Bool := fun w => (!·) <$> queryBit w
  have hinner : IsOraclePolyTimeOn encBits encBool inner :=
    (isOraclePPTOn_queryBit ComputableInPolyTime.id').isOraclePolyTimeOn.map (by fun_prop)
  refine h.substOracle Decoder.bool hinner.isOraclePPTOn fun O hO b => ?_
  change b ∈ B ↔ OracleComp.interpret (m := Id) (languageOracle O) (inner (encB b)) = true
  rw [show OracleComp.interpret (m := Id) (languageOracle O) (inner (encB b)) =
      !OracleComp.interpret (m := Id) (languageOracle O) (queryBit (encB b)) from
    OracleComp.interpret_map ..]
  rw [interpret_queryBit, Bool.not_eq_true', decide_eq_false_iff_not, ← hO b,
    Set.mem_compl_iff, not_not]

/-- Negating every oracle reply shows `A ≤ᵖ_T Bᶜ ↔ A ≤ᵖ_T B` unconditionally for arbitrary
encodings `encB`. -/
theorem PolyTimeTuringReducible.compl_right :
    PolyTimeTuringReducible encA encB A Bᶜ ↔ PolyTimeTuringReducible encA encB A B :=
  ⟨fun h => compl_compl B ▸ h.compl_right_imp, fun h => h.compl_right_imp⟩

/-- A language's complement is polynomial-time Turing reducible to the language itself. -/
theorem PolyTimeTuringReducible.compl_self (encA : α ↪ List Bool) (A : Set α) :
    PolyTimeTuringReducible encA encA Aᶜ A :=
  (PolyTimeTuringReducible.refl encA A).compl_left

/-- **`P` is closed under polynomial-time Turing reductions** for arbitrary encodings. -/
theorem PolyTimeTuringReducible.mem_P
    (h : PolyTimeTuringReducible encA encB A B) (hB : B ∈ P encB) : A ∈ P encA := by
  obtain ⟨f, hf, hBf⟩ := hB
  obtain ⟨g, hg, hagree⟩ := hf.exists_bool_extension
  have hO : {w | g w = true} ∈ P encBits := ⟨g, hg, fun _ => Iff.rfl⟩
  have hA : A ∈ PWithOracle {w | g w = true} encA :=
    h.exists_computableInPolyTimeWithOracle fun b => by
      simpa only [Set.mem_ofPred_eq, hagree b] using hBf b
  rwa [PWithOracle_eq_P hO encA] at hA

/-- `B` is hard for the class `C` under polynomial-time Turing reductions: every problem in `C`
Turing-reduces to `B`. -/
def PolyTimeTuringHard (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    (encB : β ↪ List Bool) (B : Set β) : Prop :=
  HardUnder (fun enc => PolyTimeTuringReducible enc encB) @C B

/-- `B` is complete for the class `C` under polynomial-time Turing reductions: it belongs to `C`
and is Turing-hard for `C`. -/
def PolyTimeTuringComplete (C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    (encB : β ↪ List Bool) (B : Set β) : Prop :=
  CompleteUnder (fun enc => PolyTimeTuringReducible enc encB) @C encB B

/-- Hardness for `NP` under polynomial-time Turing reductions. -/
abbrev NPTuringHard (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringHard @NP encB B

/-- Completeness for `NP` under polynomial-time Turing reductions. -/
abbrev NPTuringComplete (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringComplete @NP encB B

/-- Hardness for `coNP` under polynomial-time Turing reductions. -/
abbrev coNPTuringHard (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringHard @coNP encB B

/-- Completeness for `coNP` under polynomial-time Turing reductions. -/
abbrev coNPTuringComplete (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringComplete @coNP encB B

/-- Every `coNP`-hard problem is `NP`-hard under polynomial-time Turing reductions: to decide
`A ∈ NP`, query the `coNP`-hard oracle on the many-one reduction of `Aᶜ ∈ coNP` and negate the
answer. -/
theorem coNPHard.npTuringHard (hB : coNPHard encB B) : NPTuringHard encB B := by
  intro α enc A hA
  have hAc : Aᶜ ∈ coNP enc := by
    simpa only [coNP, Set.mem_ofPred_eq, compl_compl] using hA
  simpa only [compl_compl] using (hB enc Aᶜ hAc).polyTimeTuringReducible.compl_left

/-- Every `NP`-hard problem is `coNP`-hard under polynomial-time Turing reductions: to decide
`A ∈ coNP`, query the `NP`-hard oracle on the many-one reduction of `Aᶜ ∈ NP` and negate the
answer. -/
theorem NPHard.coNPTuringHard (hB : NPHard encB B) : coNPTuringHard encB B := by
  intro α enc A hA
  simpa only [compl_compl] using (hB enc Aᶜ hA).polyTimeTuringReducible.compl_left

/-- Hardness for `PP` under polynomial-time Turing reductions. -/
abbrev PPTuringHard (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringHard PP encB B

/-- Completeness for `PP` under polynomial-time Turing reductions. -/
abbrev PPTuringComplete (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringComplete PP encB B

/-- Hardness for `PSPACE` under polynomial-time Turing reductions. -/
abbrev PSPACETuringHard (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringHard @PSPACE encB B

/-- Completeness for `PSPACE` under polynomial-time Turing reductions. -/
abbrev PSPACETuringComplete (encB : β ↪ List Bool) (B : Set β) : Prop :=
  PolyTimeTuringComplete @PSPACE encB B

/-- Every problem hard for `C` under polynomial-time many-one reductions is also hard for `C`
under polynomial-time Turing reductions. -/
theorem PolyTimeHard.polyTimeTuringHard {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (h : PolyTimeHard C encB B) : PolyTimeTuringHard C encB B :=
  HardUnder.mono (fun _ _ hr => hr.polyTimeTuringReducible) h

/-- A problem that is Turing-reducible from a many-one hard problem is Turing-hard. -/
theorem PolyTimeHard.polyTimeTuringHard_of_turing {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (hL : PolyTimeHard C encL L) (hLB : PolyTimeTuringReducible encL encB L B) :
    PolyTimeTuringHard C encB B :=
  HardUnder.trans (fun _ _ hr h_t => hr.trans_turing h_t) hL hLB

/-- **Turing hardness transfers along Turing reductions**: if every problem of `C` Turing-reduces
to `B` and `B` Turing-reduces to `L`, then every problem of `C` Turing-reduces to `L`. With
`C = NP` and `L ∈ NP`, this is the Cook-reduction form of [Goldreich, Proposition 2.20]
[Goldreich2008] (draft `r1.pdf` of 30 December 2006, PDF p. 103, printed p. 78), generalized to
arbitrary target encodings `encB`. -/
theorem PolyTimeTuringHard.trans {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (hB : PolyTimeTuringHard C encB B)
    (hBL : PolyTimeTuringReducible encB encL B L) : PolyTimeTuringHard C encL L :=
  HardUnder.trans (fun _ _ hr h => hr.trans h) hB hBL

/-- **Hardness transfer to `P`**: if a problem hard for `C` under many-one reductions Turing-reduces
to a problem `B ∈ P encB`, then `C ⊆ P`. -/
theorem PolyTimeHard.subset_P_of_turing_mem_P
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (hL : PolyTimeHard C encL L)
    (hLB : PolyTimeTuringReducible encL encB L B) (hB : B ∈ P encB)
    {α : Type} (encA : α ↪ List Bool) : C encA ⊆ P encA :=
  fun A hA => (hL.polyTimeTuringHard_of_turing hLB encA A hA).mem_P hB

/-- **NP-hardness transfer**: if an NP-hard problem Turing-reduces to a problem in `P`, then
`P = NP`. -/
theorem NPHard.P_eq_NP_of_turing_mem_P
    (hL : NPHard encL L) (hLB : PolyTimeTuringReducible encL encB L B)
    (hB : B ∈ P encB) : P encBits = NP encBits :=
  Set.Subset.antisymm P_subset_NP (hL.subset_P_of_turing_mem_P hLB hB encBits)

/-- **PP-hardness transfer**: if a PP-hard problem Turing-reduces to a problem in `P`, then
`P = PP`. -/
theorem PolyTimeHard.P_eq_PP_of_turing_mem_P
    (hL : PolyTimeHard PP encL L) (hLB : PolyTimeTuringReducible encL encB L B)
    (hB : B ∈ P encB) : P encBits = PP encBits :=
  Set.Subset.antisymm P_subset_PP (hL.subset_P_of_turing_mem_P hLB hB encBits)

/-- **PSPACE-hardness transfer**: if a PSPACE-hard problem Turing-reduces to a problem in `P`,
then `P = PSPACE`. -/
theorem PSPACEHard.P_eq_PSPACE_of_turing_mem_P
    (hL : PSPACEHard encL L) (hLB : PolyTimeTuringReducible encL encB L B)
    (hB : B ∈ P encB) : P encBits = PSPACE encBits :=
  Set.Subset.antisymm P_subset_PSPACE (hL.subset_P_of_turing_mem_P hLB hB encBits)

/-- A problem that is Turing-hard for `C` and belongs to `P` forces `C ⊆ P`. -/
theorem PolyTimeTuringHard.subset_P_of_mem_P
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (hB_hard : PolyTimeTuringHard C encB B) (hB : B ∈ P encB)
    {α : Type} (encA : α ↪ List Bool) : C encA ⊆ P encA :=
  fun A hA => (hB_hard encA A hA).mem_P hB

/-- If an NP-Turing-hard problem is in `P`, then `P = NP`. -/
theorem NPTuringHard.P_eq_NP_of_mem_P
    (hB_hard : NPTuringHard encB B) (hB : B ∈ P encB) : P encBits = NP encBits :=
  Set.Subset.antisymm P_subset_NP (hB_hard.subset_P_of_mem_P hB encBits)

/-- If a PP-Turing-hard problem is in `P`, then `P = PP`. -/
theorem PPTuringHard.P_eq_PP_of_mem_P
    (hB_hard : PPTuringHard encB B) (hB : B ∈ P encB) : P encBits = PP encBits :=
  Set.Subset.antisymm P_subset_PP (hB_hard.subset_P_of_mem_P hB encBits)

/-- If a PSPACE-Turing-hard problem is in `P`, then `P = PSPACE`. -/
theorem PSPACETuringHard.P_eq_PSPACE_of_mem_P
    (hB_hard : PSPACETuringHard encB B) (hB : B ∈ P encB) : P encBits = PSPACE encBits :=
  Set.Subset.antisymm P_subset_PSPACE (hB_hard.subset_P_of_mem_P hB encBits)

/-- If an NP-hard problem Turing-reduces to a bit-string problem in `NP ∩ coNP`, then
`NP = coNP`. -/
theorem NPHard.NP_eq_coNP_of_turing_mem_NP_inter_coNP {B : Set (List Bool)}
    (hL : NPHard encL L) (hLB : PolyTimeTuringReducible encL encBits L B)
    (hB_np : B ∈ NP encBits) (hB_conp : B ∈ coNP encBits) :
    NP encBits = coNP encBits := by
  have hsub : NP encBits ⊆ coNP encBits := fun A hA =>
    (PWithOracle_subset_NP_inter_coNP hB_np hB_conp
      (polyTimeTuringReducible_bits_iff_mem_PWithOracle.mp
        (hL.polyTimeTuringHard_of_turing hLB encBits A hA))).2
  ext A
  exact ⟨fun hA => hsub hA, fun hA => by
    simpa only [mem_coNP, compl_compl] using hsub (mem_coNP.mp hA)⟩

/-- **Negative subtype witness:** under the subtype encoding for `H`, `Set.univ` belongs to `P`,
so no language `H ∉ P encBits` can Turing-reduce to `(Set.univ : Set {w // w ∈ H})`. -/
private example {H : Set (List Bool)} (hH : H ∉ P encBits) :
    ¬ PolyTimeTuringReducible encBits ⟨Subtype.val, Subtype.val_injective⟩ H
        (Set.univ : Set {w : List Bool // w ∈ H}) :=
  fun hred => hH (hred.mem_P univ_mem_P)

/-- **Positive typed-encoding witness:** right-complementation and the decoder Turing bridge hold
for typed encodings such as `encBool`. -/
private example (A : Set (List Bool)) (B : Set Bool) :
    (PolyTimeTuringReducible encBits encBool A Bᶜ ↔ PolyTimeTuringReducible encBits encBool A B) ∧
      (PolyTimeTuringReducible encBits encBool A B ↔ A ∈ PWithOracle (encBool '' B) encBits) :=
  ⟨PolyTimeTuringReducible.compl_right,
    polyTimeTuringReducible_iff_mem_PWithOracle_of_decoder Decoder.bool⟩

end Cslib.Complexity
