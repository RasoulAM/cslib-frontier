/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
public import CslibFrontier.Foundations.Data.BitString.List.LeastBinary
public import CslibFrontier.Foundations.Data.BitString.List.WordCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.WordCode
import CslibFrontier.Tactic.PolyTime

/-!
# The first element of a set in `PH`, bit by bit

[Fortnow2026, Section 7.1] writes the least gap of length `n` as bits `β_n` and observes that
`{(1ⁿ, i) : β_n[i] = 1}` is in `PH`. Here the set is any `S ∈ PH` of strings and the strings
considered at scale `n` are those of length between `n` and `M n`. A string `u` is given by a
*word* of length `M n + 1`, its code `M n - |u|` zeros, a one, then `u`
(`Cslib.BitString.encodeWord`), and a word stands for what follows its first one
(`Cslib.BitString.decodeWord`). The *first* word, the one of least binary value, among the
words whose string is in `S` and has length at least `n`, is unique; its bits, after a flag that
says whether there is such a word, form the language `firstLang`.

## Main results

* `Cslib.Complexity.TwoQueries.firstLang_mem_PH`: `firstLang S M` is in `PH`.
* `Cslib.Complexity.TwoQueries.not_mem_firstLang`: with no candidate, all bits are `0`.
* `Cslib.Complexity.TwoQueries.mem_firstLang_iff`: the bits are the flag and the bits of the
  least candidate.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.BitString (decodeWord)

/-- **The words at scale `n`**: of length `M n + 1`, standing for a string of `S` of length at
least `n`. -/
def Cand (S : Set Str) (M : ℕ → ℕ) (n : ℕ) (w : Str) : Prop :=
  w.length = M n + 1 ∧ n ≤ (decodeWord w).length ∧ decodeWord w ∈ S

/-- **The bits of the first word**: `(n, i)` is in the language when some word at scale `n` is
the one of least value and `i = 0` (the flag), or bit `i - 1` of that word is `true`. -/
def firstLang (S : Set Str) (M : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {a | ∃ w, Cslib.BitString.IsLeastBinary (Cand S M a.1) w ∧
    (a.2 = 0 ∨ w.getD (a.2 - 1) false = true)}

section Semantics

variable {S : Set Str} {M : ℕ → ℕ} {n : ℕ}

/-- **The bits of the first word**: with `w₀` of least value among the words at scale `n`, the
pair `(n, i)` is in the language exactly when `i = 0` or bit `i - 1` of `w₀` is `true`. -/
theorem mem_firstLang_iff {w₀ : Str} (hw₀ : Cslib.BitString.IsLeastBinary (Cand S M n) w₀)
    (i : ℕ) : (n, i) ∈ firstLang S M ↔ i = 0 ∨ w₀.getD (i - 1) false = true := by
  simp only [firstLang, Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, hw, hbit⟩ => ?_, fun h => ⟨w₀, hw₀, h⟩⟩
  rwa [hw.unique (fun _ h => h.1) hw₀] at hbit

/-- **With no word at scale `n`, every bit is `0`.** -/
theorem not_mem_firstLang (h : ∀ w, ¬ Cand S M n w) (i : ℕ) : (n, i) ∉ firstLang S M := by
  simp only [firstLang, Set.mem_ofPred_eq, not_exists, not_and]
  exact fun w hw => (h w hw.1).elim

end Semantics

section Complexity

open Cslib.Complexity

variable {S : Set Str} {M : ℕ → ℕ}

/-- **The candidate words form a problem in `PH`** when `S` does and `M` is computable in
polynomial time in unary. -/
private theorem cand_mem_PH (hS : S ∈ PH encBits) (hM : ComputableInPolyTime M encUnary encUnary) :
    {x : ℕ × Str | Cand S M x.1 x.2} ∈ PH (encProd encUnary encBits) := by
  have hdec : ComputableInPolyTime (fun x : ℕ × Str => decodeWord x.2)
      (encProd encUnary encBits) encBits :=
    bitsDecodeWord.comp (snd _ _)
  have hguard : {x : ℕ × Str | x.2.length = M x.1 + 1 ∧
      x.1 ≤ (decodeWord x.2).length} ∈ P (encProd encUnary encBits) := by
    refine ⟨fun x => decide (x.2.length = M x.1 + 1) &&
      decide (x.1 ≤ (decodeWord x.2).length), ?_, fun x => by simp⟩
    have := hM
    have := hdec
    polytime
  have hpre : {x : ℕ × Str | decodeWord x.2 ∈ S} ∈ PH (encProd encUnary encBits) :=
    (show PolyTimeReducible (encProd encUnary encBits) encBits
      {x : ℕ × Str | decodeWord x.2 ∈ S} S from
      ⟨fun x => decodeWord x.2, hdec, fun _ => Iff.rfl⟩).mem_PH hS
  have := inter_mem_PH (P_subset_PH hguard) hpre
  convert this using 1
  ext x
  simp only [Cand, Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]

/-- **`firstLang` is in `PH`** [Fortnow2026, Theorem 15]: the quantifiers are an existential one
over the word of least value, and a universal one over the other candidates, whose test is
the test of `S` (in `PH`) and a comparison of binary values. -/
theorem firstLang_mem_PH (hS : S ∈ PH encBits) (hM : ComputableInPolyTime M encUnary encUnary) :
    firstLang S M ∈ PH (encProd encUnary encUnary) := by
  have hc := cand_mem_PH hS hM
  have h1 : {x : (ℕ × ℕ) × Str | Cand S M x.1.1 x.2} ∈
      PH (encProd (encProd encUnary encUnary) encBits) :=
    (show PolyTimeReducible (encProd (encProd encUnary encUnary) encBits)
      (encProd encUnary encBits) {x : (ℕ × ℕ) × Str | Cand S M x.1.1 x.2}
      {x : ℕ × Str | Cand S M x.1 x.2} from
      ⟨fun x => (x.1.1, x.2), by polytime, fun _ => Iff.rfl⟩).mem_PH hc
  have hN : ComputableInPolyTime (fun x : (ℕ × ℕ) × Str => M x.1.1 + 1)
      (encProd (encProd encUnary encUnary) encBits) encUnary := by
    have := hM
    polytime
  have h2 : {x : (ℕ × ℕ) × Str | ∀ w' : Str, w'.length = M x.1.1 + 1 → Cand S M x.1.1 w' →
      Cslib.BitString.binaryValue x.2 ≤ Cslib.BitString.binaryValue w'} ∈
      PH (encProd (encProd encUnary encUnary) encBits) := by
    have hcand' : {y : ((ℕ × ℕ) × Str) × Str | Cand S M y.1.1.1 y.2} ∈
        PH (encProd (encProd (encProd encUnary encUnary) encBits) encBits) :=
      (show PolyTimeReducible (encProd (encProd (encProd encUnary encUnary) encBits) encBits)
        (encProd encUnary encBits) {y : ((ℕ × ℕ) × Str) × Str | Cand S M y.1.1.1 y.2}
        {x : ℕ × Str | Cand S M x.1 x.2} from
        ⟨fun y => (y.1.1.1, y.2), by polytime, fun _ => Iff.rfl⟩).mem_PH hc
    have hle : {y : ((ℕ × ℕ) × Str) × Str |
        Cslib.BitString.binaryValue y.1.2 ≤ Cslib.BitString.binaryValue y.2} ∈
        P (encProd (encProd (encProd encUnary encUnary) encBits) encBits) := by
      refine ⟨fun y => decide (Cslib.BitString.binaryValue y.1.2 ≤
        Cslib.BitString.binaryValue y.2), ?_, fun y => by simp⟩
      have := ComputableInPolyTime.bitsBinaryValue
      polytime
    have hC : {y : ((ℕ × ℕ) × Str) × Str | Cand S M y.1.1.1 y.2 →
        Cslib.BitString.binaryValue y.1.2 ≤ Cslib.BitString.binaryValue y.2} ∈
        PH (encProd (encProd (encProd encUnary encUnary) encBits) encBits) := by
      convert union_mem_PH (compl_mem_PH hcand') (P_subset_PH hle) using 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    exact mem_PH_of_forall_length hN hC
  have h3 : {x : (ℕ × ℕ) × Str | x.1.2 = 0 ∨ x.2.getD (x.1.2 - 1) false = true} ∈
      PH (encProd (encProd encUnary encUnary) encBits) := by
    refine P_subset_PH ⟨fun x => decide (x.1.2 = 0) || x.2.getD (x.1.2 - 1) false, ?_,
      fun x => by simp⟩
    polytime
  have hN' : ComputableInPolyTime (fun a : ℕ × ℕ => M a.1 + 1)
      (encProd encUnary encUnary) encUnary := by
    have := hM
    polytime
  have hall := mem_PH_of_exists_length hN' (inter_mem_PH (inter_mem_PH h1 h2) h3)
  convert hall using 1
  ext a
  simp only [firstLang, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨w, ⟨hw, hmin⟩, hbit⟩
    exact ⟨w, hw.1, ⟨⟨hw, fun w' _ hw' => hmin w' hw'⟩, hbit⟩⟩
  · rintro ⟨w, -, ⟨⟨hw, hmin⟩, hbit⟩⟩
    exact ⟨w, ⟨hw, fun w' hw' => hmin w' hw'.1 hw'⟩, hbit⟩

end Complexity

end Cslib.Complexity.TwoQueries
