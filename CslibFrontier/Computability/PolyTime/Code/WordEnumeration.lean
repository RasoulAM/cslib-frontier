/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.List.Sections
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Enumerating fixed-alphabet words on a multi-tape machine

Build all words by extending the current list by one letter per iteration.
All intermediate lists have polynomial encoded size when the number of binary
words of the requested length is polynomially bounded. Padding is constructed
by the machine, so an exponential enumeration needs only unary dimensions.
-/

public section

namespace Cslib.Code

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Parameters of a matrix search, in the orientation written by the machine. -/
structure CodeSearchParams where
  /-- Number of output rows. -/
  height : ℕ
  /-- Number of symbols in each output row. -/
  width : ℕ
  /-- Required distance for conditional generation, forbidden radius for exhaustive search. -/
  threshold : ℕ

/-- Unary dimensions followed by the unary threshold. -/
enc_structure encCodeSearch : CodeSearchParams where
  height : encUnary, width : encUnary, threshold : encUnary

-- encoded words unchanged
example (p : CodeSearchParams) :
    encCodeSearch p = encProd encUnary (encProd encUnary encUnary)
      (p.height, p.width, p.threshold) := rfl

/-- Rows in order, each a framed list of symbols from a fixed alphabet. -/
noncomputable abbrev encCodeRows (F : Type) [Fintype F] :=
  encList (encList (encFinite F))

variable {F X : Type} [Fintype F] {e : X ↪ List Bool}

/-- All length-n words, in the order induced by the finite alphabet enumeration. -/
noncomputable def wordTable (F : Type) [Fintype F] (n : ℕ) : List (List F) :=
  (List.replicate n (Finset.univ : Finset F).toList).sections

theorem mem_wordTable {w : List F} {n : ℕ} : w ∈ wordTable F n ↔ w.length = n := by
  constructor
  · intro h
    simpa using List.mem_sections_length h
  · induction w generalizing n with
    | nil => rintro rfl; simp [wordTable]
    | cons a l ih =>
      rintro rfl
      simp only [wordTable, List.length_cons, List.replicate_succ, List.sections,
        List.mem_flatMap, List.mem_map]
      exact ⟨l, ih rfl, a, by simp, rfl⟩

theorem length_wordTable (F : Type) [Fintype F] (n : ℕ) :
    (wordTable F n).length = Fintype.card F ^ n := by
  induction n with
  | zero => simp [wordTable]
  | succ n ih =>
    rw [wordTable, List.replicate_succ, List.sections, List.length_flatMap]
    simp only [List.length_map, Finset.length_toList, Finset.card_univ, List.map_const',
      List.sum_replicate, smul_eq_mul]
    rw [← wordTable, ih, pow_succ]

/-- For a fixed alphabet the enumeration is polynomial-time if 2^n is bounded
by a polynomial in the input length. -/
theorem wordTable_polyTime (F : Type) [Fintype F] {n : X → ℕ}
    (hn : ComputableInPolyTime n e encUnary)
    (hp : PolyBounded (fun x => (e x).length) (fun x => 2 ^ n x)) :
    ComputableInPolyTime (fun x => wordTable F (n x)) e (encCodeRows F) := by
  let A := (Finset.univ : Finset F).toList
  let step := fun l : List (List F) => l.flatMap fun w => A.map fun a => a :: w
  let E := encList (encFinite F)
  have hs : ComputableInPolyTime step (encList E) (encList E) :=
    flatMapWithInput (f := fun _ w => A.map fun a => a :: w) id'
      (mapWithInput (f := fun (p : List (List F) × List F) a => a :: p.2)
        (const A (encOut := E)) (cons' (snd _ _) (fst _ _).snd'))
  have he (j : ℕ) : step^[j] [[]] = wordTable F j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, wordTable, wordTable, List.replicate_succ,
        List.sections]
  simp_rw [← he]
  let q := Fintype.card F
  have hb := (hp.pow q).mul
    (((PolyBounded.const 2).mul (hn.polyBounded.mul (.const (2 * q + 1)))).add (.const 1))
  refine (iterate_spec (step := step) hn (const [[]]) hs
    (fun _ i l => l = wordTable F i) (fun _ => rfl) ?_ hb ?_).1
  · rintro x i _ hi rfl
    rw [wordTable, wordTable, List.replicate_succ, List.sections]
  · rintro x i _ hi rfl
    refine (length_encList_le E _ (b := n x * (2*q+1)) ?_).trans ?_
    · intro w hw
      refine (length_encList_le (encFinite F) w (b := q) ?_).trans
        (Nat.mul_le_mul_right _ ((mem_wordTable.mp hw).trans_le hi))
      exact fun a _ => (length_encFinite_lt a).le.trans (Nat.card_eq_fintype_card (α := F)).le
    · apply Nat.mul_le_mul_right
      rw [length_wordTable, ← pow_mul, mul_comm, pow_mul]
      exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le i).trans
        (Nat.pow_le_pow_right (by positivity) hi)

/-- Eliminate an exponential-size word enumeration from the input by
constructing the unary padding on the machine. The certified time and space
are singly exponential in the width times a polynomial in the input length. -/
theorem computableInO_of_wordTable {Y : Type} {out : Y ↪ List Bool}
    {n : X → ℕ} (hn : ComputableInPolyTime n e encUnary) {f : X → List (List F) → Y}
    (hf : ComputableInPolyTime (fun p : X × List (List F) => f p.1 p.2)
      (encProd e (encCodeRows F)) out) :
    ∃ C D : ℕ, ComputableInOWithOutput (fun a => f a (wordTable F (n a))) e out
      (fun a => C * 2 ^ (D * n a) * ((e a).length + 1) ^ D)
      (fun a => C * 2 ^ (D * n a) * ((e a).length + 1) ^ D) := by
  have hlog := unary_log_two.comp (snd e encUnary)
  have hb : PolyBounded (fun p => (encProd e encUnary p).length)
      (fun p => 2 ^ Nat.log 2 p.2) := by
    refine ((snd e encUnary).polyBounded.add (.const 1)).mono fun p => ?_
    by_cases h : p.2 = 0
    · simp [h]
    exact (Nat.pow_log_le_self 2 h).trans (Nat.le_succ _)
  have hp := hf.comp ((fst e encUnary).prod (wordTable_polyTime F hlog hb))
  simpa only [Function.comp_def, Nat.log_pow (by decide : 1 < 2)] using
    hp.exists_computableInO_pad hn

/-- The table as a list of actual length-indexed words. -/
noncomputable def wordEnumeration (F : Type) [Fintype F] (n : ℕ) : List (Fin n → F) :=
  (wordTable F n).pmap (fun w h => fun i => w.get (Fin.cast h.symm i))
    (fun _ hw => mem_wordTable.mp hw)

theorem map_ofFn_wordEnumeration (F : Type) [Fintype F] (n : ℕ) :
    (wordEnumeration F n).map List.ofFn = wordTable F n := by
  rw [wordEnumeration, List.map_pmap]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_pmap]
  exact (List.ofFn_congr (mem_wordTable.mp (List.getElem_mem hi'))
    (wordTable F n)[i].get).symm.trans (List.ofFn_get _)

theorem mem_wordEnumeration {n : ℕ} (x : Fin n → F) : x ∈ wordEnumeration F n := by
  have hx : List.ofFn x ∈ wordTable F n := mem_wordTable.mpr (List.length_ofFn)
  rw [← map_ofFn_wordEnumeration, List.mem_map] at hx
  obtain ⟨y, hy, he⟩ := hx
  exact List.ofFn_injective he ▸ hy

theorem nodup_wordEnumeration (F : Type) [Fintype F] (n : ℕ) :
    (wordEnumeration F n).Nodup := by
  classical
  apply List.dedup_eq_self.mp
  apply List.Sublist.eq_of_length_le (List.dedup_sublist _)
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have he : (wordEnumeration F n).dedup.toFinset = Finset.univ := by
    ext x
    simp [mem_wordEnumeration]
  rw [he, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← length_wordTable, ← map_ofFn_wordEnumeration, List.length_map]

end Cslib.Code
