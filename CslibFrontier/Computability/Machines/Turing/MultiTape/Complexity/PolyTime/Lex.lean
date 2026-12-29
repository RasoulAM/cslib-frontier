/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.List.Lex
import CslibFrontier.Foundations.Data.List.Lex
import CslibFrontier.Tactic.PolyTime

/-!
# Lexicographic comparison of lists and bit strings in polynomial time

Mathlib's lexicographic order on lists (compare at the first differing position, with a proper
prefix coming first) is decidable in polynomial time on framed lists (`encList encA`) whenever
strict element comparison is polynomial-time, and in particular on raw bit strings (`encBits`,
with `false < true`).

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.list_lex_le`: `decide (x ≤ y)` for the lexicographic
  order on framed lists is polynomial-time given a polynomial-time strict element comparison.
* `Turing.MultiTapeTM.ComputableInPolyTime.list_lex_le_of_le`: `decide (x ≤ y)` on framed lists
  from a polynomial-time non-strict element comparison `≤`.
* `Turing.MultiTapeTM.ComputableInPolyTime.list_lex_le_unary`,
  `Turing.MultiTapeTM.ComputableInPolyTime.list_lex_le_list_unary`: lexicographic `≤` on unary
  `List ℕ` and `List (List ℕ)`.
* `Turing.MultiTapeTM.ComputableInPolyTime.bits_lex_le`: `decide (x ≤ y)` for the lexicographic
  order on bit strings is polynomial-time.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.ForMathlib.List (isPrefix_le cons_le_cons_iff')

/-- Lexicographic comparison: at the first position where `x` and `y` differ, compare those
entries; if they agree up to the shorter length, `x ≤ y` when `x` is no longer. -/
private def lexLe {α : Type} [LinearOrder α] (x y : List α) : Bool :=
  ((x.zip y).find? fun p => decide (p.1 ≠ p.2)).elim
    (decide (x.length ≤ y.length)) fun p => decide (p.1 < p.2)

private theorem lexLe_eq_decide {α : Type} [LinearOrder α] (x y : List α) :
    lexLe x y = decide (x ≤ y) := by
  induction x generalizing y with
  | nil => simp [lexLe, isPrefix_le List.nil_prefix]
  | cons a x ih =>
    cases y with
    | nil => simp [lexLe, not_le.mpr (show [] < a :: x from List.Lex.nil)]
    | cons b y =>
      rw [Bool.eq_iff_iff, decide_eq_true_iff, cons_le_cons_iff',
        ← decide_eq_true_iff (p := x ≤ y), ← ih y]
      simp only [lexLe, List.zip_cons_cons, List.find?_cons, List.length_cons,
        Nat.add_le_add_iff_right]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]

/-- **Lexicographic comparison of framed lists** is polynomial-time whenever strict comparison of
elements is polynomial-time. -/
theorem ComputableInPolyTime.list_lex_le {α : Type} [LinearOrder α] {encA : α ↪ List Bool}
    (hlt : ComputableInPolyTime (fun p : α × α => decide (p.1 < p.2))
      (encProd encA encA) encBool) :
    ComputableInPolyTime (fun p : List α × List α => decide (p.1 ≤ p.2))
      (encProd (encList encA) (encList encA)) encBool := by
  have hne : ComputableInPolyTime
      (fun q : (List α × List α) × (α × α) => decide (q.2.1 ≠ q.2.2))
      (encProd (encProd (encList encA) (encList encA)) (encProd encA encA)) encBool := by
    have heq := decide_eq' (snd (encProd (encList encA) (encList encA)) (encProd encA encA)).fst'
      (snd (encProd (encList encA) (encList encA)) (encProd encA encA)).snd'
    simpa only [ne_eq, _root_.decide_not, Function.comp_def] using bool_not.comp heq
  have hfind := findWithInput (test := fun _ (p : α × α) => decide (p.1 ≠ p.2))
    (zip encA encA) hne
  have hlen := unary_le.comp
    (((length_list encA).comp (fst (encList encA) (encList encA))).prod
      ((length_list encA).comp (snd (encList encA) (encList encA))))
  exact (optionElimWithInput (body := fun _ (p : α × α) => decide (p.1 < p.2))
    hfind hlen (hlt.comp (snd _ _))).of_enc_eq fun p =>
    congrArg encBool (lexLe_eq_decide p.1 p.2).symm

/-- **Lexicographic comparison of framed lists** is polynomial-time whenever non-strict element
comparison `≤` is polynomial-time. -/
theorem ComputableInPolyTime.list_lex_le_of_le {α : Type} [LinearOrder α] {encA : α ↪ List Bool}
    (hle : ComputableInPolyTime (fun p : α × α => decide (p.1 ≤ p.2))
      (encProd encA encA) encBool) :
    ComputableInPolyTime (fun p : List α × List α => decide (p.1 ≤ p.2))
      (encProd (encList encA) (encList encA)) encBool := by
  have hne : ComputableInPolyTime (fun p : α × α => decide (p.1 ≠ p.2))
      (encProd encA encA) encBool := by
    have heq := decide_eq' (fst encA encA) (snd encA encA)
    simpa only [ne_eq, _root_.decide_not, Function.comp_def] using bool_not.comp heq
  have hcmp : ComputableInPolyTime
      (fun p : α × α => decide (p.1 ≤ p.2) && decide (p.1 ≠ p.2))
      (encProd encA encA) encBool :=
    bool_and.comp (hle.prod hne)
  have hlt : ComputableInPolyTime
      (fun p : α × α => @decide (p.1 < p.2) (LinearOrder.toDecidableLT p.1 p.2))
      (encProd encA encA) encBool :=
    hcmp.of_enc_eq fun p => congrArg encBool <| by
      rw [Bool.eq_iff_iff, Bool.and_eq_true,
        @decide_eq_true_iff _ (LinearOrder.toDecidableLT p.1 p.2),
        decide_eq_true_eq, decide_eq_true_eq]
      exact lt_iff_le_and_ne
  exact list_lex_le hlt

/-- **Lexicographic comparison of unary `List ℕ`** is polynomial-time. -/
theorem ComputableInPolyTime.list_lex_le_unary :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => decide (p.1 ≤ p.2))
      (encProd (encList encUnary) (encList encUnary)) encBool :=
  list_lex_le unary_lt

/-- **Lexicographic comparison of unary `List (List ℕ)`** is polynomial-time. -/
theorem ComputableInPolyTime.list_lex_le_list_unary :
    ComputableInPolyTime (fun p : List (List ℕ) × List (List ℕ) => decide (p.1 ≤ p.2))
      (encProd (encList (encList encUnary)) (encList (encList encUnary))) encBool :=
  list_lex_le_of_le list_lex_le_unary

/-- **Lexicographic comparison of bit strings** is polynomial-time. -/
theorem ComputableInPolyTime.bits_lex_le :
    ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.1 ≤ p.2))
      (encProd encBits encBits) encBool :=
  (list_lex_le (of_finite _)).comp
    ((bitsToList.comp (fst encBits encBits)).prod (bitsToList.comp (snd encBits encBits)))

end Turing.MultiTapeTM
