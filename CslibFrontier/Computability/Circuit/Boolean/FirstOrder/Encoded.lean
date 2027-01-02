/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.FirstOrder
public import CslibFrontier.Logics.FirstOrder.Encoding.Lexicographic
import CslibFrontier.Computability.Circuit.Formula.Composition
import CslibFrontier.Computability.Circuit.Simps

/-!
# First-order data complexity with arbitrary numerical predicates

Fix the question and vary the data. For example, to ask whether some edge `i → j` has
`i < j`, only the edge comes from the input. Once we know the number of vertices, each
comparison can be wired into the circuit as a constant. This works even for predicates
for which we have no algorithm.

We start with the purely relational vocabulary of [Libkin2004, p. 88]. A unary
relation used to name an element must be constrained by the sentence to hold of
exactly one element. The universe is numbered: the theorem applies to every numbering
and does not require the answer to be invariant under renumbering.

In [Libkin2004, (6.1)], the number of elements determines the total input length
injectively. An impossible length gets a circuit that always rejects. At a possible
length we must still check the header: a word can have the right length and even the
right edge, but start with the wrong bit. One final conjunction checks the header
literals and the answer of the model-checking formula in parallel.

## Main definitions

* `Cslib.Circuits.Boolean.ModelChecking.encodedLanguage`: the exact words for satisfying
  structures, in vocabulary order, with a unary header and lexicographic tables.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.encodedLanguage_mem_constDepthAt`: depth at most
  the number of syntax nodes plus one, for every input length.
* `Cslib.Circuits.Boolean.ModelChecking.encodedLanguage_mem_AC0`: nonuniform AC⁰ membership.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], equations (6.1)–(6.2),
  p. 88, and Theorem 6.4 and Corollary 6.5, p. 92.
-/

public section

namespace Cslib.Circuits.Boolean.ModelChecking

open FirstOrder FirstOrder.Language
open Cslib.Logic (Vocabulary)
open Cslib.Logic.FO (Atom atomStructure atomsOf_atomStructure)

private theorem foDepth_le_foSize {L : Language} {k : ℕ} (φ : L.BoundedFormula Empty k) :
    foDepth φ ≤ foSize φ := by
  induction φ with
  | falsum | equal | rel => exact le_rfl
  | imp φ ψ ihφ ihψ =>
    have := foSize_pos φ
    have := foSize_pos ψ
    rw [foDepth, foSize]
    omega
  | all φ ih => exact Nat.succ_le_succ ih

-- The first argument to AND checks the tables. The other n + 1 check the header.
private theorem with_header (n : ℕ) {t : ℕ} (F : Formula Unbounded.signature t) :
    ∃ G : Formula Unbounded.signature (n + 1 + t),
      (∀ y, G.eval Unbounded.interpretation y = true ↔
        (∀ i : Fin (n + 1), y (Fin.castAdd t i) = decide (i = Fin.last n)) ∧
          F.eval Unbounded.interpretation (y ∘ Fin.natAdd (n + 1)) = true) ∧
      G.depth ≤ max F.depth 1 + 1 ∧ G.size ≤ F.size + (n + 1) + 1 := by
  let check : Fin (n + 1) → Formula Unbounded.signature (n + 1 + t) := fun i =>
    let bit := Formula.input (σ := Unbounded.signature) (Fin.castAdd t i)
    if i = Fin.last n then bit else .gate .not ![bit]
  let body := F.rename (Fin.natAdd (n + 1))
  refine ⟨.gate (.and (n + 2)) (Fin.cons body check), fun y => ?_, ?_, ?_⟩
  · rw [eval_all_iff, Fin.forall_fin_succ, Fin.cons_zero, and_comm]
    refine and_congr (forall_congr' fun i => ?_) ?_
    · rw [Fin.cons_succ]
      by_cases hi : i = Fin.last n <;> simp [check, hi]
    · simp only [body, Formula.eval_rename]
  · apply depth_all_le
    rw [Fin.forall_fin_succ, Fin.cons_zero]
    refine ⟨by simp [body], fun i => ?_⟩
    rw [Fin.cons_succ]
    apply le_trans _ (le_max_right _ _)
    dsimp only [check]
    split <;> circuit_bound
  · have hc : ∀ i, (check i).size ≤ 1 := by
      intro i
      dsimp only [check]
      split <;> circuit_bound
    have hs : (∑ i, (check i).size) ≤ n + 1 := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (check i).size) 1 fun i _ => hc i
    rw [Formula.size_gate, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, body, Formula.size_rename]
    omega

variable {L K : Language} [L.IsRelational] [K.IsRelational]
  (v : Vocabulary L) (num : ∀ n, Atom K n → Bool) (φ : (L.sum K).Sentence)

/-- The words `0ⁿ1` followed by raw lexicographic tables of an `L`-structure satisfying
`φ` with numerical facts `num n`. Only the `L`-facts are input bits. The `K`-facts are
fixed for each cardinality, with no finiteness or computability requirement on `K`. -/
@[expose] def encodedLanguage : _root_.Language Bool :=
  {w | ∃ (n : ℕ) (x : Atom L n → Bool), w = v.encodeLex x ∧
    letI := atomStructure x
    letI := atomStructure (num n)
    Fin n ⊨ φ}

-- A possible length determines n, but not all words of that length have the right header.
private theorem mem_at_length {n : ℕ} (y : Fin (v.lexLength n) → Bool) :
    List.ofFn y ∈ encodedLanguage v num φ ↔
      (∀ i : Fin (n + 1), y (Fin.castAdd (∑ j, n ^ v.arity j) i) = decide (i = Fin.last n)) ∧
      (let x := y ∘ Fin.natAdd (n + 1) ∘ v.lexAtomEquiv n
       letI := atomStructure x
       letI := atomStructure (num n)
       Fin n ⊨ φ) := by
  constructor
  · rintro ⟨m, x, h, hx⟩
    have hlen := congrArg List.length h
    rw [List.length_ofFn, v.length_encodeLex] at hlen
    obtain rfl := v.strictMono_lexLength.injective hlen
    obtain ⟨hp, rfl⟩ := (v.ofFn_eq_encodeLex_iff y x).mp h
    exact ⟨hp, hx⟩
  · rintro ⟨hp, hx⟩
    exact ⟨n, _, (v.ofFn_eq_encodeLex_iff y _).mpr ⟨hp, rfl⟩, hx⟩

/-- **FO(All) in constant depth** [Libkin2004, Theorem 6.4]. The depth counts every
gate, including constants. The extra layer checks the prefix at the same time as it
checks the result of the sentence. The size bound is polynomial in the *word length*,
even for an empty vocabulary. -/
theorem encodedLanguage_mem_constDepthAt :
    encodedLanguage v num φ ∈ ConstDepthAt Unbounded.interpretation (foSize φ + 1) := by
  refine ⟨fun k => foSize φ * (k + 2) ^ foSize φ + k + 1, by fun_prop, fun k => ?_⟩
  suffices ∃ F : Formula Unbounded.signature k,
      F.Computes Unbounded.interpretation ((encodedLanguage v num φ).slice k) ∧
      F.depth ≤ foSize φ + 1 ∧ F.size ≤ foSize φ * (k + 2) ^ foSize φ + k + 1 by
    obtain ⟨F, hF, hd, hs⟩ := this
    exact ⟨F.toCircuit, hF.toCircuit, F.depth_toCircuit_le.trans hd, by simpa using hs⟩
  by_cases hk : ∃ n, k = v.lexLength n
  · obtain ⟨n, rfl⟩ := hk
    let spec := sumSpec (v.lexAtomEquiv n) (num n)
    obtain ⟨G, hG, hd, hs⟩ := with_header n (toUnbounded spec φ Fin.elim0)
    refine ⟨G, fun y => ?_, hd.trans ?_, hs.trans ?_⟩
    · rw [Bool.eq_iff_iff, hG, _root_.Language.slice_eq_true_iff, mem_at_length]
      refine and_congr_right fun _ => ?_
      let x := y ∘ Fin.natAdd (n + 1) ∘ v.lexAtomEquiv n
      let _ := atomStructure x
      let _ := atomStructure (num n)
      apply eval_toUnbounded_sentence
      intro l R t
      simpa only [atomsOf_atomStructure, x, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id] using
        specMatches_sumSpec (v.lexAtomEquiv n) (atomStructure x) (atomStructure (num n)) R t
    · exact Nat.succ_le_succ (max_le ((depth_toUnbounded_le spec φ _).trans
        (foDepth_le_foSize φ)) (foSize_pos φ))
    · have hn : n + 1 ≤ v.lexLength n := Nat.le_add_right _ _
      have hsize := size_toUnbounded_le spec φ Fin.elim0
      gcongr
      exact hsize.trans (by gcongr; omega)
  · refine ⟨constUnbounded false, fun y => ?_, by simp, by simp⟩
    rw [eval_constUnbounded, eq_comm, Bool.eq_false_iff, ne_eq, _root_.Language.slice_eq_true_iff]
    rintro ⟨n, x, h, _⟩
    exact hk ⟨n, by simpa only [List.length_ofFn, v.length_encodeLex] using congrArg List.length h⟩

/-- **Data complexity of FO(All)** [Libkin2004, Corollary 6.5]. Fix the sentence and
numerical predicates; only the encoded structure varies. No uniformity is asserted. -/
theorem encodedLanguage_mem_AC0 : encodedLanguage v num φ ∈ AC0 :=
  ConstDepth.mem_iff.mpr ⟨_, encodedLanguage_mem_constDepthAt v num φ⟩

end Cslib.Circuits.Boolean.ModelChecking
