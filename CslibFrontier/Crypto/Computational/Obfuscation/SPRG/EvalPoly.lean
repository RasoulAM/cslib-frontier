/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.IndicatorBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.SafeMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Obfuscation.SPRG.Defs
public import CslibFrontier.Crypto.Primitives.PRG.NC0
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Computable Möbius multilinearization of constant-locality `NC⁰` PRGs

Computes the exact multilinear `ℤ`-polynomial expansion and minimal influential-variable support of
each output coordinate of a constant-locality `NC⁰` PRG family `G : PRG.NC0PRGFamily` directly
from `G.eval`, with pure `ℕ` parity counts (`mobiusPosCount`, `mobiusNegCount`) suitable for
deterministic polynomial-time evaluation.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.kSubsets`, `sublistsUpTo`, `boundedPowerset`:
  computable descending-subset enumeration helpers.
* `Cslib.Crypto.Obfuscation.SPRG.truncEval`, `truncEvalBit`: prefix-truncated (zero-padded)
  coordinate evaluation of `G.eval n`.
* `Cslib.Crypto.Obfuscation.SPRG.mobiusPosCount`, `mobiusNegCount`, `MobiusTerm`, `encMobiusTerm`,
  `activeMonomials`, `depVars`, `modDiff`, `prgPolyEval`: computable Möbius multilinear expansion
  and minimal influential-variable support.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.activeMonomials_mem_spec`: every active monomial has length
  `≤ G.zDegree`, strictly decreasing indices `< n`, and nonzero Möbius coefficient.
* `Cslib.Crypto.Obfuscation.SPRG.depVars_card_le`: `(depVars G n j).card ≤ G.locality`.
* `Cslib.Crypto.Obfuscation.SPRG.prgPolyEval_bool`: exact agreement of `prgPolyEval` with
  `boolToZMod p (truncEval G n m σ j)` on all Boolean inputs `σ`.
* `Cslib.Crypto.Obfuscation.SPRG.prgPolyEval_eq_of_eq_on_depVars`: dependence of `prgPolyEval`
  only on coordinates in `depVars G n j`.
* `Cslib.Crypto.Obfuscation.SPRG.activeMonomials_poly`,
  `prgPolyEvalNat_cast`, `prgPolyEvalNat_poly`, `evalSparsePolyWord_spec`,
  `evalSparsePolyWord_poly`: polynomial-time Möbius and generic sparse-polynomial evaluation.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021], STOC 2021 (`arXiv:2008.09317v1`), Section 4 (pp. 10-19).
* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`
  (Christian Reitwiessner, Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib Cslib.Crypto Turing.MultiTapeTM Finset
open scoped BigOperators

/-- All strictly decreasing lists of length `k` with entries `< n`. -/
@[expose] def kSubsets : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | n, k + 1 => (List.range n).flatMap fun i => (kSubsets i k).map (i :: ·)

/-- All strictly decreasing lists of length `≤ d` with entries `< n`. -/
@[expose] def sublistsUpTo (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | d + 1 => sublistsUpTo n d ++ kSubsets n (d + 1)

/-- Depth-bounded powerset of `S` (exact powerset whenever `S.length ≤ d`). -/
@[expose] def boundedPowerset : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | d + 1, a :: rest =>
    let sub := boundedPowerset d rest
    sub ++ sub.map (a :: ·)

/-- Prefix-truncated (zero-padded) evaluation of `G.eval n` at output length `m`. -/
@[expose] def truncEval (G : PRG.NC0PRGFamily) (n m : ℕ) (σ : BitString n) : BitString m :=
  fun j => if hj : j.val < G.outLen n then G.eval n σ ⟨j.val, hj⟩ else false

/-- Word-level `j`-th output bit of `G.eval n` (`false` when `j ≥ G.outLen n`). -/
@[expose] def truncEvalBit (G : PRG.NC0PRGFamily) (n j : ℕ) (bits : List Bool) : Bool :=
  (List.ofFn (G.eval n (BitString.ofList n bits))).getD j false

/-- Even-parity Möbius count for monomial `S` at coordinate `j`. -/
@[expose] def mobiusPosCount (G : PRG.NC0PRGFamily) (n j : ℕ) (S : List ℕ) : ℕ :=
  ((boundedPowerset G.zDegree S).filter fun T =>
    truncEvalBit G n j (indicatorBits n T) && decide ((S.length - T.length) % 2 = 0)).length

/-- Odd-parity Möbius count for monomial `S` at coordinate `j`. -/
@[expose] def mobiusNegCount (G : PRG.NC0PRGFamily) (n j : ℕ) (S : List ℕ) : ℕ :=
  ((boundedPowerset G.zDegree S).filter fun T =>
    truncEvalBit G n j (indicatorBits n T) && decide ((S.length - T.length) % 2 = 1)).length

/-- One computable Möbius monomial `(vars, posCount, negCount)` with integer coefficient
`posCount - negCount`. -/
structure MobiusTerm where
  /-- Strictly decreasing variable indices `< n`. -/
  vars : List ℕ
  /-- Number of even-parity subsets evaluating to `true`. -/
  posCount : ℕ
  /-- Number of odd-parity subsets evaluating to `true`. -/
  negCount : ℕ

/-- Framed binary encoding of `MobiusTerm`. -/
enc_structure encMobiusTerm : MobiusTerm where
  vars : (encList encUnary), posCount : encUnary, negCount : encUnary

/-- Computable list of nonzero Möbius monomials of output bit `j` of `G.eval n`. -/
@[expose] def activeMonomials (G : PRG.NC0PRGFamily) (n j : ℕ) : List MobiusTerm :=
  ((sublistsUpTo n G.zDegree).map fun S =>
      ⟨S, mobiusPosCount G n j S, mobiusNegCount G n j S⟩).filter
    fun t => t.posCount != t.negCount

/-- Computable minimal influential-variable support of output bit `j` of `G.eval n`. -/
@[expose] def depVars (G : PRG.NC0PRGFamily) (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (activeMonomials G n j).any fun t => t.vars.contains i.val

/-- Pure `ℕ` residue `(pos - neg) mod p` in `[0, p)` for `0 < p`. -/
@[expose] def modDiff (p pos neg : ℕ) : ℕ :=
  (pos % p + (p - neg % p)) % p

/-- For `0 < p`, `modDiff p pos neg < p`. -/
theorem modDiff_lt {p : ℕ} (hp : 0 < p) (pos neg : ℕ) : modDiff p pos neg < p :=
  Nat.mod_lt _ hp

/-- Casting `modDiff p pos neg` into `ZMod p` equals `(pos : ZMod p) - neg` for `0 < p`. -/
theorem natCast_modDiff {p : ℕ} (hp : 0 < p) (pos neg : ℕ) :
    ((modDiff p pos neg : ℕ) : ZMod p) = (pos : ZMod p) - (neg : ZMod p) := by
  have hle : neg % p ≤ p := (Nat.mod_lt neg hp).le
  simp only [modDiff, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
  ring

/-- Computable multilinear polynomial evaluation of output bit `j` of `G` over `ZMod p`. -/
@[expose] def prgPolyEval (G : PRG.NC0PRGFamily) (p n j : ℕ) (x : Fin n → ZMod p) : ZMod p :=
  ((activeMonomials G n j).map fun t =>
    ((t.posCount : ZMod p) - (t.negCount : ZMod p)) *
      (t.vars.map fun i => if h : i < n then x ⟨i, h⟩ else 1).prod).sum

private theorem mem_kSubsets_iff :
    ∀ {k n : ℕ} {S : List ℕ},
      S ∈ kSubsets n k ↔ S.length = k ∧ S.Pairwise (· > ·) ∧ ∀ i ∈ S, i < n
  | 0, _, S => by
    simp only [kSubsets, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, -, -⟩; exact List.eq_nil_of_length_eq_zero hlen
  | k + 1, n, S => by
    simp only [kSubsets, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨i, hi, rest, hrest, rfl⟩
      obtain ⟨hlen, hpw, hlt⟩ := (mem_kSubsets_iff (k := k)).mp hrest
      refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨hlt, hpw⟩, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact hi
      · exact (hlt a hmem).trans hi
    · rintro ⟨hlen, hpw, hlt⟩
      cases S with
      | nil => simp at hlen
      | cons i rest =>
        obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
        exact ⟨i, hlt i List.mem_cons_self, rest,
          (mem_kSubsets_iff (k := k)).mpr ⟨by simpa using hlen, hpw', hgt⟩, rfl⟩

private theorem nodup_kSubsets : ∀ (k n : ℕ), (kSubsets n k).Nodup
  | 0, _ => by simp [kSubsets]
  | k + 1, n => by
    rw [kSubsets, List.nodup_flatMap]
    refine ⟨fun i _ => (nodup_kSubsets k i).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact List.nodup_range.imp fun {i j} hij => List.disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      exact hij (List.cons.inj heq).1.symm

private theorem mem_sublistsUpTo_iff :
    ∀ {d n : ℕ} {S : List ℕ},
      S ∈ sublistsUpTo n d ↔ S.length ≤ d ∧ S.Pairwise (· > ·) ∧ ∀ i ∈ S, i < n
  | 0, n, S => by
    simp only [sublistsUpTo, List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, -, -⟩; exact List.eq_nil_of_length_eq_zero hlen
  | d + 1, n, S => by
    rw [sublistsUpTo, List.mem_append, mem_sublistsUpTo_iff, mem_kSubsets_iff]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inr ⟨heq, h2, h3⟩
      · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, h2, h3⟩

private theorem nodup_sublistsUpTo : ∀ (d n : ℕ), (sublistsUpTo n d).Nodup
  | 0, _ => by simp [sublistsUpTo]
  | d + 1, n => by
    rw [sublistsUpTo, List.nodup_append]
    refine ⟨nodup_sublistsUpTo d n, nodup_kSubsets (d + 1) n, fun S h1 T h2 hEq => ?_⟩
    subst hEq
    have hle := (mem_sublistsUpTo_iff.mp h1).1
    have heq := (mem_kSubsets_iff.mp h2).1
    omega

private def listToFinset (n : ℕ) (S : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ∈ S

private theorem mem_listToFinset {n : ℕ} {S : List ℕ} {i : Fin n} :
    i ∈ listToFinset n S ↔ i.val ∈ S := by simp [listToFinset]

private theorem card_listToFinset {n : ℕ} {S : List ℕ} (hnd : S.Nodup)
    (hlt : ∀ a ∈ S, a < n) : (listToFinset n S).card = S.length := by
  induction S with
  | nil => simp [listToFinset]
  | cons a rest ih =>
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have haLt : a < n := hlt a List.mem_cons_self
    have hEq : listToFinset n (a :: rest) = insert ⟨a, haLt⟩ (listToFinset n rest) :=
      Finset.ext fun i => by simp [listToFinset, Fin.ext_iff]
    have hnot : (⟨a, haLt⟩ : Fin n) ∉ listToFinset n rest := by
      simpa [mem_listToFinset] using ha
    rw [hEq, Finset.card_insert_of_notMem hnot,
      ih hnd' (fun b hb => hlt b (List.mem_cons_of_mem a hb)), List.length_cons]

private theorem pairwise_gt_eq_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: t₁, b :: t₂, h1, h2, h => by
    obtain ⟨hgt1, hp1⟩ := List.pairwise_cons.mp h1
    obtain ⟨hgt2, hp2⟩ := List.pairwise_cons.mp h2
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha2
      · rfl
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | hb1
        · rfl
        · exact absurd ((hgt1 b hb1).trans (hgt2 a ha2)) (lt_irrefl b)
    subst hab
    refine congrArg (a :: ·) (pairwise_gt_eq_of_mem_iff hp1 hp2 fun x => ?_)
    have hx := h x
    by_cases hxa : x = a
    · subst hxa
      exact ⟨fun hm => absurd (hgt1 x hm) (lt_irrefl x), fun hm => absurd (hgt2 x hm) (lt_irrefl x)⟩
    · simpa [hxa] using hx

private theorem exists_descList_of_finset {n : ℕ} (F : Finset (Fin n)) :
    ∃ S : List ℕ, S.length = F.card ∧ S.Pairwise (· > ·) ∧ (∀ a ∈ S, a < n) ∧
      listToFinset n S = F := by
  let S := (List.range n).reverse.filter fun a => ∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ F
  have hmem (a : ℕ) : a ∈ S ↔ ∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ F := by
    simp only [S, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hpw : S.Pairwise (· > ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  have hlt : ∀ a ∈ S, a < n := fun a ha => ((hmem a).mp ha).1
  have hfin : listToFinset n S = F := Finset.ext fun i => by
    simp [mem_listToFinset, hmem, i.isLt]
  refine ⟨S, ?_, hpw, hlt, hfin⟩
  rw [← hfin, card_listToFinset (hpw.imp fun h => ne_of_gt h) hlt]

private theorem mem_boundedPowerset_iff :
    ∀ {d : ℕ} {S T : List ℕ}, S.length ≤ d →
      (T ∈ boundedPowerset d S ↔ T.Sublist S)
  | 0, [], T, _ => by simp [boundedPowerset]
  | 0, _ :: _, _, h => by simp at h
  | _ + 1, [], T, _ => by simp [boundedPowerset]
  | d + 1, a :: rest, T, h => by
    have hrest : rest.length ≤ d := by simpa using h
    simp only [boundedPowerset, List.mem_append, List.mem_map, mem_boundedPowerset_iff hrest]
    constructor
    · rintro (hsub | ⟨U, hU, rfl⟩)
      · exact hsub.cons a
      · exact hU.cons_cons a
    · intro hsub
      cases hsub with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

private theorem nodup_boundedPowerset :
    ∀ {d : ℕ} {S : List ℕ}, S.length ≤ d → S.Nodup → (boundedPowerset d S).Nodup
  | 0, [], _, _ => by simp [boundedPowerset]
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], _, _ => by simp [boundedPowerset]
  | d + 1, a :: rest, h, hnd => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hrest : rest.length ≤ d := by simpa using h
    rw [boundedPowerset, List.nodup_append]
    refine ⟨nodup_boundedPowerset hrest hnd',
      (nodup_boundedPowerset hrest hnd').map (fun _ _ eq => (List.cons.inj eq).2),
      fun T h1 T' h2 hEq => ?_⟩
    subst hEq
    obtain ⟨U, -, rfl⟩ := List.mem_map.mp h2
    exact ha (((mem_boundedPowerset_iff hrest).mp h1).subset List.mem_cons_self)

private theorem listToFinset_inj_of_pairwise {n : ℕ} {S₁ S₂ : List ℕ}
    (hp1 : S₁.Pairwise (· > ·)) (hp2 : S₂.Pairwise (· > ·))
    (hlt1 : ∀ a ∈ S₁, a < n) (hlt2 : ∀ a ∈ S₂, a < n)
    (heq : listToFinset n S₁ = listToFinset n S₂) : S₁ = S₂ :=
  pairwise_gt_eq_of_mem_iff hp1 hp2 fun a =>
    ⟨fun ha => mem_listToFinset.mp (heq ▸ mem_listToFinset.mpr
      (show (⟨a, hlt1 a ha⟩ : Fin n).val ∈ S₁ from ha)),
     fun ha => mem_listToFinset.mp (heq.symm ▸ mem_listToFinset.mpr
      (show (⟨a, hlt2 a ha⟩ : Fin n).val ∈ S₂ from ha))⟩

private theorem mobiusCount_diff_eq_sum (G : PRG.NC0PRGFamily) (n j : ℕ) (S : List ℕ)
    (L : List (List ℕ)) :
    ((L.filter fun T => truncEvalBit G n j (indicatorBits n T) &&
        decide ((S.length - T.length) % 2 = 0)).length : ℤ) -
    ((L.filter fun T => truncEvalBit G n j (indicatorBits n T) &&
        decide ((S.length - T.length) % 2 = 1)).length : ℤ) =
    (L.map fun T => if truncEvalBit G n j (indicatorBits n T) then
      if (S.length - T.length) % 2 = 0 then (1 : ℤ) else -1 else 0).sum := by
  induction L with
  | nil => simp
  | cons T rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one (S.length - T.length) with h0 | h1
    · cases hb : truncEvalBit G n j (indicatorBits n T) with
      | false => simp [h0, ← ih]
      | true => simp [h0, ← ih]; omega
    · cases hb : truncEvalBit G n j (indicatorBits n T) with
      | false => simp [h1, ← ih]
      | true => simp [h1, ← ih]; omega

private theorem mobiusCount_sub_eq_subsetMobius (G : PRG.NC0PRGFamily) (n j : ℕ) {S : List ℕ}
    (hS : S ∈ sublistsUpTo n G.zDegree) :
    (mobiusPosCount G n j S : ℤ) - (mobiusNegCount G n j S : ℤ) =
      BitString.subsetMobius
        (fun T : Finset (Fin n) =>
          BitString.bitVal ℤ (truncEvalBit G n j (List.ofFn fun i => decide (i ∈ T))))
        (listToFinset n S) := by
  obtain ⟨hlen, hpw, hlt⟩ := mem_sublistsUpTo_iff.mp hS
  have hnd : S.Nodup := hpw.imp fun h => ne_of_gt h
  rw [mobiusPosCount, mobiusNegCount, mobiusCount_diff_eq_sum, BitString.subsetMobius,
    ← List.sum_toFinset _ (nodup_boundedPowerset hlen hnd)]
  refine Finset.sum_bij (fun T _ => listToFinset n T)
    (fun T hT => Finset.mem_powerset.mpr fun i hi => mem_listToFinset.mpr
      (((mem_boundedPowerset_iff hlen).mp (List.mem_toFinset.mp hT)).subset
        (mem_listToFinset.mp hi)))
    (fun T₁ hT₁ T₂ hT₂ heq => by
      have hs1 := (mem_boundedPowerset_iff hlen).mp (List.mem_toFinset.mp hT₁)
      have hs2 := (mem_boundedPowerset_iff hlen).mp (List.mem_toFinset.mp hT₂)
      exact listToFinset_inj_of_pairwise (hpw.sublist hs1) (hpw.sublist hs2)
        (fun a ha => hlt a (hs1.subset ha)) (fun a ha => hlt a (hs2.subset ha)) heq)
    (fun U hU => by
      obtain ⟨T, -, hpwT, hltT, hfinT⟩ := exists_descList_of_finset U
      have hsub : T.Sublist S := by
        have hmemT : ∀ a ∈ T, a ∈ S := fun a ha =>
          mem_listToFinset.mp (Finset.mem_powerset.mp hU (hfinT ▸ mem_listToFinset.mpr
            (show (⟨a, hltT a ha⟩ : Fin n).val ∈ T from ha)))
        have hfilt : T = S.filter (fun a => a ∈ T) :=
          pairwise_gt_eq_of_mem_iff hpwT (hpw.filter _) fun a => by
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨fun ha => ⟨hmemT a ha, ha⟩, fun ha => ha.2⟩
        rw [hfilt]
        exact List.filter_sublist
      exact ⟨T, List.mem_toFinset.mpr ((mem_boundedPowerset_iff hlen).mpr hsub), hfinT⟩)
    (fun T hT => by
      have hsub := (mem_boundedPowerset_iff hlen).mp (List.mem_toFinset.mp hT)
      have hndT : T.Nodup := (hpw.sublist hsub).imp fun h => ne_of_gt h
      have hltT : ∀ a ∈ T, a < n := fun a ha => hlt a (hsub.subset ha)
      have hind : indicatorBits n T = List.ofFn (fun i : Fin n => decide (i ∈ listToFinset n T)) :=
        List.ext_getElem (by simp) fun i hi _ => by simp [mem_listToFinset]
      rw [hind, card_listToFinset hnd hlt, card_listToFinset hndT hltT, zsmul_eq_mul,
        BitString.bitVal]
      rcases Nat.mod_two_eq_zero_or_one (S.length - T.length) with h0 | h1
      · simp [h0, (Nat.even_iff.mpr h0).neg_one_pow]
      · simp [h1, (Nat.odd_iff.mpr h1).neg_one_pow])

private theorem subsetMobius_truncEvalBit_zero_of_gt_deg (G : PRG.NC0PRGFamily) (n j : ℕ)
    {S : Finset (Fin n)} (hgt : G.zDegree < S.card) :
    BitString.subsetMobius
      (fun T : Finset (Fin n) =>
        BitString.bitVal ℤ (truncEvalBit G n j (List.ofFn fun i => decide (i ∈ T)))) S = 0 := by
  by_cases hj : j < G.outLen n
  · have hmem := BitString.totalDegree_le_iff_mem_lowDegree.mp (G.hasZDegree n ⟨j, hj⟩)
    have hbit : ∀ σ : BitString n, truncEvalBit G n j (List.ofFn σ) = G.eval n σ ⟨j, hj⟩ :=
      fun σ => by simp [truncEvalBit, BitString.ofList_ofFn, List.getD_eq_getElem?_getD, hj]
    simp_rw [hbit]
    exact BitString.subsetMobius_eq_zero_of_mem_lowDegree hmem hgt
  · simp [BitString.subsetMobius, BitString.bitVal, truncEvalBit, List.getD_eq_getElem?_getD, hj]

/-- Every term `t ∈ activeMonomials G n j` has length `≤ G.zDegree`, strictly decreasing entries
`< n`, and `t.posCount ≠ t.negCount`. -/
theorem activeMonomials_mem_spec (G : PRG.NC0PRGFamily) (n j : ℕ) {t : MobiusTerm}
    (ht : t ∈ activeMonomials G n j) :
    t.vars.length ≤ G.zDegree ∧ t.vars.Pairwise (· > ·) ∧ (∀ i ∈ t.vars, i < n) ∧
      t.posCount ≠ t.negCount := by
  simp only [activeMonomials, List.mem_filter, List.mem_map, bne_iff_ne] at ht
  obtain ⟨⟨S, hS, rfl⟩, hne⟩ := ht
  obtain ⟨h1, h2, h3⟩ := mem_sublistsUpTo_iff.mp hS
  exact ⟨h1, h2, h3, hne⟩

/-- `depVars G n j` has cardinality at most `G.locality`. -/
theorem depVars_card_le (G : PRG.NC0PRGFamily) (n j : ℕ) :
    (depVars G n j).card ≤ G.locality := by
  obtain ⟨V, hVcard, hVdep⟩ : ∃ V : Finset (Fin n), V.card ≤ G.locality ∧
      ∀ x y : BitString n, (∀ k ∈ V, x k = y k) →
        truncEvalBit G n j (List.ofFn x) = truncEvalBit G n j (List.ofFn y) := by
    by_cases hj : j < G.outLen n
    · exact ⟨BitString.essVars (fun x => G.eval n x ⟨j, hj⟩), G.hasLocality n ⟨j, hj⟩,
        fun x y hxy => by
          simpa [truncEvalBit, BitString.ofList_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, hj] using
            BitString.eq_of_agree_on_essVars (fun x => G.eval n x ⟨j, hj⟩) hxy⟩
    · exact ⟨∅, Nat.zero_le _, fun _ _ _ => by simp [truncEvalBit, List.getD_eq_getElem?_getD, hj]⟩
  refine (Finset.card_le_card fun i hi => ?_).trans hVcard
  simp only [depVars, Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hi
  obtain ⟨t, ht, hiMem⟩ := hi
  simp only [activeMonomials, List.mem_filter, List.mem_map, bne_iff_ne] at ht
  obtain ⟨⟨S, hS, rfl⟩, hne⟩ := ht
  dsimp only at hne hiMem
  by_contra hiV
  have hmob := mobiusCount_sub_eq_subsetMobius G n j hS
  rw [← Finset.insert_erase (mem_listToFinset.mpr hiMem),
    BitString.subsetMobius_insert _ (Finset.notMem_erase i _)] at hmob
  have hdiff (T : Finset (Fin n)) :
      truncEvalBit G n j (List.ofFn fun k => decide (k ∈ insert i T)) =
        truncEvalBit G n j (List.ofFn fun k => decide (k ∈ T)) :=
    hVdep _ _ fun k hk => by simp [show k ≠ i from fun h' => hiV (h' ▸ hk)]
  simp only [BitString.subsetMobius, hdiff, sub_self, smul_zero, Finset.sum_const_zero] at hmob
  omega

private theorem prgPolyEval_eq_sum_sublistsUpTo (G : PRG.NC0PRGFamily) (p n j : ℕ)
    (x : Fin n → ZMod p) :
    prgPolyEval G p n j x =
      ((sublistsUpTo n G.zDegree).map fun S =>
        (((mobiusPosCount G n j S : ℤ) - (mobiusNegCount G n j S : ℤ) : ℤ) : ZMod p) *
          (S.map fun i => if h : i < n then x ⟨i, h⟩ else 1).prod).sum := by
  dsimp only [prgPolyEval, activeMonomials]
  generalize sublistsUpTo n G.zDegree = L
  induction L with
  | nil => simp
  | cons S rest ih =>
    simp only [List.map_cons, List.filter_cons, bne_iff_ne]
    by_cases heq : mobiusPosCount G n j S = mobiusNegCount G n j S <;> simp [heq, ih]

/-- On Boolean inputs embedded via `boolToZMod p`, `prgPolyEval` agrees identically with
`truncEval G n m`. -/
theorem prgPolyEval_bool (G : PRG.NC0PRGFamily) (p n m : ℕ) (σ : BitString n) (j : Fin m) :
    prgPolyEval G p n j.val (fun i => boolToZMod p (σ i)) =
      boolToZMod p (truncEval G n m σ j) := by
  have hbit : truncEvalBit G n j.val (List.ofFn σ) = truncEval G n m σ j := by
    simp only [truncEvalBit, truncEval, BitString.ofList_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
    split_ifs <;> rfl
  let g : BitString n → ℤ := fun x => BitString.bitVal ℤ (truncEvalBit G n j.val (List.ofFn x))
  have hinv := congrArg (Int.cast : ℤ → ZMod p)
    (congrFun (BitString.eq_sum_subsetMobius_smul_monomial g) σ)
  have hbool (b : Bool) : Int.cast (R := ZMod p) (BitString.bitVal ℤ b) = boolToZMod p b := by
    cases b <;> simp [BitString.bitVal, boolToZMod]
  simp only [g, hbit, hbool, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, BitString.monomial,
    Int.cast_sum] at hinv
  rw [hinv, prgPolyEval_eq_sum_sublistsUpTo, ← List.sum_toFinset _ (nodup_sublistsUpTo G.zDegree n)]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ
      ((sublistsUpTo n G.zDegree).toFinset.image (listToFinset n)))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hS' := List.mem_toFinset.mp hS
      obtain ⟨-, hpw, hlt⟩ := mem_sublistsUpTo_iff.mp hS'
      rw [mobiusCount_sub_eq_subsetMobius G n j.val hS', Int.cast_mul, Int.cast_prod]
      congr 1
      simp_rw [hbool]
      rw [← List.prod_toFinset _ (hpw.imp fun h => ne_of_gt h)]
      exact Finset.prod_bij (fun i _ => i.val)
        (fun i hi => List.mem_toFinset.mpr (mem_listToFinset.mp hi))
        (fun _ _ _ _ h => Fin.ext h)
        (fun a ha => ⟨⟨a, hlt a (List.mem_toFinset.mp ha)⟩,
          mem_listToFinset.mpr (List.mem_toFinset.mp ha), rfl⟩)
        (fun i _ => by simp [i.isLt])
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨-, hp1, hlt1⟩ := mem_sublistsUpTo_iff.mp (List.mem_toFinset.mp hS₁)
      obtain ⟨-, hp2, hlt2⟩ := mem_sublistsUpTo_iff.mp (List.mem_toFinset.mp hS₂)
      exact listToFinset_inj_of_pairwise hp1 hp2 hlt1 hlt2 heq
  · intro F _ hnot
    by_cases hdeg : F.card ≤ G.zDegree
    · obtain ⟨S, hlen, hpw, hlt, hfin⟩ := exists_descList_of_finset F
      exact absurd (Finset.mem_image.mpr ⟨S, List.mem_toFinset.mpr
        (mem_sublistsUpTo_iff.mpr ⟨hlen ▸ hdeg, hpw, hlt⟩), hfin⟩) hnot
    · rw [subsetMobius_truncEvalBit_zero_of_gt_deg G n j.val (lt_of_not_ge hdeg), zero_mul,
        Int.cast_zero]

/-- `prgPolyEval` depends only on coordinates in `depVars G n j`. -/
theorem prgPolyEval_eq_of_eq_on_depVars (G : PRG.NC0PRGFamily) (p n j : ℕ)
    {x y : Fin n → ZMod p} (h : ∀ i ∈ depVars G n j, x i = y i) :
    prgPolyEval G p n j x = prgPolyEval G p n j y := by
  dsimp only [prgPolyEval]
  congr 1
  refine List.map_congr_left fun t ht => congrArg _ (congrArg List.prod (List.map_congr_left ?_))
  intro a ha
  split_ifs with hlt
  · exact h ⟨a, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      List.any_eq_true.mpr ⟨t, ht, by simp [ha]⟩⟩)
  · rfl

/-! ### 2. Polynomial-time Möbius multilinearization and generic sparse-polynomial evaluation -/

/-- Encode a raw sparse monomial `(coeff, pubVars, privVars)` into the exact `encSparseTerm`
bit-string format. -/
@[expose] def encodeSparseTermWord (coeff : ℕ) (pubVars privVars : List ℕ) : List Bool :=
  encProd encIntBin (encProd (encList encNat) (encList encNat))
    (Int.ofNat coeff, (pubVars, privVars))

/-- For `coeff < p`, `encodeSparseTermWord` agrees identically with `encSparseTerm p`. -/
theorem encodeSparseTermWord_eq {p coeff : ℕ} (hc : coeff < p) (pubVars privVars : List ℕ) :
    encodeSparseTermWord coeff pubVars privVars =
      encSparseTerm p ⟨(coeff : ZMod p), pubVars, privVars⟩ := by
  have : NeZero p := ⟨(Nat.zero_le coeff |>.trans_lt hc).ne'⟩
  simp only [encodeSparseTermWord, encSparseTerm_apply, encSparseTermFields, PrimeLWE.encZMod,
    Function.Embedding.coeFn_mk, encProd_apply, ZMod.cast_eq_val, ZMod.val_natCast_of_lt hc]
  rfl

/-- Direct list-sum evaluation formula for `sparsePolyToMvPoly`. -/
theorem eval_sparsePolyToMvPoly {p nPub nPriv : ℕ} (pub : Fin nPub → ZMod p)
    (priv : Fin nPriv → ZMod p) (terms : List (SparseTerm p)) :
    MvPolynomial.eval (Sum.elim pub priv) (sparsePolyToMvPoly nPub nPriv terms) =
      (terms.map fun t => t.coeff *
        (t.pubVars.map fun i => if h : i < nPub then pub ⟨i, h⟩ else 1).prod *
        (t.privVars.map fun k => if h : k < nPriv then priv ⟨k, h⟩ else 1).prod).sum := by
  simp only [sparsePolyToMvPoly, map_list_sum, List.map_map, Function.comp_def]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [SparseTerm.toMvPoly, map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map,
    Function.comp_def]
  congr 1
  · congr 1
    exact congrArg List.prod (List.map_congr_left fun i _ => by split_ifs <;> simp)
  · exact congrArg List.prod (List.map_congr_left fun k _ => by split_ifs <;> simp)

private theorem kSubsets_poly :
    ∀ k : ℕ, ComputableInPolyTime (fun n => kSubsets n k) encUnary (encList (encList encUnary))
  | 0 => by unfold kSubsets; polytime
  | k + 1 => by
    have ih := kSubsets_poly k
    unfold kSubsets
    polytime

private theorem sublistsUpTo_poly :
    ∀ d : ℕ, ComputableInPolyTime (fun n => sublistsUpTo n d) encUnary (encList (encList encUnary))
  | 0 => by unfold sublistsUpTo; polytime
  | d + 1 => by
    have ih := sublistsUpTo_poly d
    have hk := kSubsets_poly (d + 1)
    unfold sublistsUpTo
    polytime

private theorem boundedPowerset_poly :
    ∀ d : ℕ, ComputableInPolyTime (boundedPowerset d) (encList encUnary)
      (encList (encList encUnary))
  | 0 => by
    change ComputableInPolyTime (fun _ => [[]]) (encList encUnary) (encList (encList encUnary))
    polytime
  | d + 1 => by
    have ih := boundedPowerset_poly d
    have hite : ComputableInPolyTime
        (fun l : List ℕ => if l.length == 0 then [[]] else
          boundedPowerset d (l.drop 1) ++ (boundedPowerset d (l.drop 1)).map (l.getD 0 0 :: ·))
        (encList encUnary) (encList (encList encUnary)) := by polytime
    refine hite.of_enc_eq fun l => congrArg (encList (encList encUnary)) ?_
    cases l <;> simp [boundedPowerset]

/-- `truncEvalBit G` is computable in polynomial time from unary `(n, j)` and bit list `bits`. -/
theorem truncEvalBit_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun ((n, j), bits) => truncEvalBit G n j bits)
      (encProd (encProd encUnary encUnary) encBits) encBool := by
  have heval := G.eval_poly
  unfold truncEvalBit
  polytime

private theorem mobiusParityCount_poly (G : PRG.NC0PRGFamily) (rem : ℕ) :
    ComputableInPolyTime
      (fun ((n, j), vars) =>
        ((boundedPowerset G.zDegree vars).filter fun T =>
          truncEvalBit G n j (indicatorBits n T) &&
            decide ((vars.length - T.length) % 2 = rem)).length)
      (encProd (encProd encUnary encUnary) (encList encUnary)) encUnary := by
  have hbp := boundedPowerset_poly G.zDegree
  have hind := computableInPolyTime_indicatorBits
  have htr := truncEvalBit_poly G
  polytime

/-- `activeMonomials G` is computable in polynomial time from unary `(n, j)`. -/
theorem activeMonomials_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun p : ℕ × ℕ => activeMonomials G p.1 p.2)
      (encProd encUnary encUnary) (encList encMobiusTerm) := by
  have hsub := sublistsUpTo_poly G.zDegree
  have hpos := mobiusParityCount_poly G 0
  have hneg := mobiusParityCount_poly G 1
  unfold activeMonomials mobiusPosCount mobiusNegCount
  polytime

/-- Pure `ℕ` evaluation of `prgPolyEval G p n j` at a residue list `xList` modulo `p`. -/
@[expose] def prgPolyEvalNat (G : PRG.NC0PRGFamily) (p n : ℕ) (xList : List ℕ) (j : ℕ) : ℕ :=
  (activeMonomials G n j).foldl (fun acc t =>
    let prod := t.vars.foldl (fun pr i => safeMod (pr * xList.getD i 1) p)
      (safeMod (modDiff p t.posCount t.negCount) p)
    safeMod (acc + prod) p) 0

private theorem foldl_mul_safeMod_cast {p : ℕ} (hp : 0 < p) (vs : List ℕ) (xs : List ℕ)
    (init : ℕ) :
    ((vs.foldl (fun acc i => safeMod (acc * xs.getD i 1) p) init : ℕ) : ZMod p) =
      (init : ZMod p) * (vs.map fun i => (xs.getD i 1 : ZMod p)).prod := by
  induction vs generalizing init with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, safeMod_eq_mod _ hp, ZMod.natCast_mod,
      Nat.cast_mul]
    ring

/-- Casting `prgPolyEvalNat` into `ZMod p` equals `prgPolyEval` whenever `n ≤ xList.length`. -/
theorem prgPolyEvalNat_cast (G : PRG.NC0PRGFamily) {p n : ℕ} (hp : 0 < p)
    (x : Fin n → ZMod p) (xList : List ℕ) (hlen : n ≤ xList.length)
    (hx : ∀ i : Fin n, (xList.getD i.val 0 : ZMod p) = x i) (j : ℕ) :
    (prgPolyEvalNat G p n xList j : ZMod p) = prgPolyEval G p n j x := by
  have : NeZero p := ⟨hp.ne'⟩
  have hget {i : ℕ} (hi : i < n) : (xList.getD i 1 : ZMod p) = x ⟨i, hi⟩ := by
    have hil : i < xList.length := hi.trans_le hlen
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil] using hx ⟨i, hi⟩
  have haux (acc : ℕ) (ts : List MobiusTerm) (hts : ∀ t ∈ ts, ∀ i ∈ t.vars, i < n) :
      ((ts.foldl (fun a t => safeMod (a + t.vars.foldl (fun pr i => safeMod (pr * xList.getD i 1) p)
        (safeMod (modDiff p t.posCount t.negCount) p)) p) acc : ℕ) : ZMod p) =
      (acc : ZMod p) + (ts.map fun t => ((t.posCount : ZMod p) - (t.negCount : ZMod p)) *
        (t.vars.map fun i => if h : i < n then x ⟨i, h⟩ else 1).prod).sum := by
    induction ts generalizing acc with
    | nil => simp
    | cons t rest ih =>
      rw [List.foldl_cons, ih _ (fun u hu => hts u (List.mem_cons_of_mem t hu)), List.map_cons,
        List.sum_cons, safeMod_eq_mod _ hp, ZMod.natCast_mod, Nat.cast_add,
        foldl_mul_safeMod_cast hp, safeMod_eq_mod _ hp, ZMod.natCast_mod, natCast_modDiff hp]
      have hprod : (t.vars.map fun i => (xList.getD i 1 : ZMod p)) =
          t.vars.map fun i => if h : i < n then x ⟨i, h⟩ else 1 :=
        List.map_congr_left fun i hi => by
          have hin := hts t List.mem_cons_self i hi
          rw [dite_eq_left hin, hget hin]
      rw [hprod]
      ring
  simpa [prgPolyEvalNat, prgPolyEval] using
    haux 0 (activeMonomials G n j) fun t ht => (activeMonomials_mem_spec G n j ht).2.2.1

/-- Input context for `prgPolyEvalNat`. -/
structure PrgPolyEvalArg where
  /-- Field modulus `p`. -/
  prime : ℕ
  /-- PRG seed length `n`. -/
  seedLen : ℕ
  /-- Input residue vector `xList`. -/
  xList : List ℕ
  /-- Output coordinate `j`. -/
  coord : ℕ

/-- Framed binary encoding of `PrgPolyEvalArg`. -/
enc_structure encPrgPolyEvalArg : PrgPolyEvalArg where
  prime : encNat, seedLen : encUnary, xList : (encList encNat), coord : encUnary

/-- `prgPolyEvalNat G` is computable in polynomial time. -/
theorem prgPolyEvalNat_poly (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime
      (fun a : PrgPolyEvalArg => prgPolyEvalNat G a.prime a.seedLen a.xList a.coord)
      encPrgPolyEvalArg encNat := by
  have hact := activeMonomials_poly G
  have hprodStep : ComputableInPolyTime
      (fun (((p, xl), acc), i) => safeMod (acc * xl.getD i 1) p)
      (encProd (encProd (encProd encNat (encList encNat)) encNat) encUnary) encNat := by
    polytime
  have hstep : ComputableInPolyTime
      (fun (((p, xl), acc), (t : MobiusTerm)) =>
        safeMod (acc + t.vars.foldl (fun pr i => safeMod (pr * xl.getD i 1) p)
          (safeMod (modDiff p t.posCount t.negCount) p)) p)
      (encProd (encProd (encProd encNat (encList encNat)) encNat) encMobiusTerm) encNat := by
    have hprod : ComputableInPolyTime
        (fun (((p, xl), (_ : ℕ)), (t : MobiusTerm)) =>
          t.vars.foldl (fun pr i => safeMod (pr * xl.getD i 1) p)
            (safeMod (modDiff p t.posCount t.negCount) p))
        (encProd (encProd (encProd encNat (encList encNat)) encNat) encMobiusTerm) encNat :=
      ComputableInPolyTime.foldlWith_nat_le
        (par := fun (((p, xl), (_ : ℕ)), (_ : MobiusTerm)) => (p, xl))
        (list := fun (((_, _), _), (t : MobiusTerm)) => t.vars)
        (init := fun (((p, _), _), (t : MobiusTerm)) =>
          safeMod (modDiff p t.posCount t.negCount) p)
        (bound := fun (((p, _), _), _) => p)
        (step := fun (par : ℕ × List ℕ) acc i => safeMod (acc * par.2.getD i 1) par.1)
        (by polytime) (by polytime) (by unfold modDiff; polytime) (by polytime) hprodStep
        (fun _ => safeMod_le _ _) (fun _ _ _ _ _ => safeMod_le _ _)
    polytime
  exact ComputableInPolyTime.foldlWith_nat_le
    (par := fun a : PrgPolyEvalArg => (a.prime, a.xList))
    (list := fun a : PrgPolyEvalArg => activeMonomials G a.seedLen a.coord)
    (init := fun _ => 0) (bound := fun a : PrgPolyEvalArg => a.prime)
    (step := fun (par : ℕ × List ℕ) acc (t : MobiusTerm) =>
      safeMod (acc + t.vars.foldl (fun pr i => safeMod (pr * par.2.getD i 1) par.1)
        (safeMod (modDiff par.1 t.posCount t.negCount) par.1)) par.1)
    (by polytime) (by polytime) (by polytime) (by polytime) hstep
    (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => safeMod_le _ _)

/-- Pure `ℕ` evaluation of one raw sparse term modulo `p`. -/
@[expose] def evalRawTermMod (p : ℕ) (pubList privList : List ℕ) (coeff : ℕ)
    (pubVars privVars : List ℕ) : ℕ :=
  let a := pubVars.foldl (fun acc i => safeMod (acc * pubList.getD i 1) p) (safeMod coeff p)
  privVars.foldl (fun acc k => safeMod (acc * privList.getD k 1) p) a

/-- Pure `ℕ` evaluation of an encoded `List (SparseTerm p)` word modulo `p`. -/
@[expose] def evalSparsePolyWord (p : ℕ) (pubList privList : List ℕ) (polyWord : List Bool) : ℕ :=
  (frames polyWord).foldl (fun acc tw =>
    let coeff := (decodeIntBin (undelimit tw) % (p : ℤ)).toNat
    let varsWord := dropDelimited tw
    let pubVars := (Decoder.list Decoder.nat).decode (undelimit varsWord)
    let privVars := (Decoder.list Decoder.nat).decode (dropDelimited varsWord)
    safeMod (acc + evalRawTermMod p pubList privList coeff pubVars privVars) p) 0

private theorem evalRawTermMod_sparseTerm_cast {p nPub nPriv : ℕ} (hp : 0 < p)
    (pub : Fin nPub → ZMod p) (priv : Fin nPriv → ZMod p) (t : SparseTerm p) :
    let pubList := List.ofFn fun i => (pub i).val
    let privList := List.ofFn fun k => (priv k).val
    let tw := encSparseTerm p t
    let coeff := (decodeIntBin (undelimit tw) % (p : ℤ)).toNat
    let pubVars := (Decoder.list Decoder.nat).decode (undelimit (dropDelimited tw))
    let privVars := (Decoder.list Decoder.nat).decode (dropDelimited (dropDelimited tw))
    ((evalRawTermMod p pubList privList coeff pubVars privVars : ℕ) : ZMod p) =
      t.coeff *
        (t.pubVars.map fun i => if h : i < nPub then pub ⟨i, h⟩ else 1).prod *
        (t.privVars.map fun k => if h : k < nPriv then priv ⟨k, h⟩ else 1).prod := by
  have : NeZero p := ⟨hp.ne'⟩
  intro pubList privList tw coeff pubVars privVars
  have hpub (i : ℕ) : (pubList.getD i 1 : ZMod p) = if h : i < nPub then pub ⟨i, h⟩ else 1 := by
    simp only [pubList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs with h <;> simp
  have hpriv (k : ℕ) :
      (privList.getD k 1 : ZMod p) = if h : k < nPriv then priv ⟨k, h⟩ else 1 := by
    simp only [privList, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    split_ifs with h <;> simp
  have hcoeff : (coeff : ZMod p) = t.coeff := by
    have hlt : t.coeff.val < p := ZMod.val_lt _
    have hmod : ((t.coeff.val : ℤ) % (p : ℤ)) = (t.coeff.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    simp only [coeff, tw, encSparseTerm_apply, encSparseTermFields, undelimit_encProd,
      PrimeLWE.encZMod, Function.Embedding.coeFn_mk, decodeIntBin_encIntBin, ZMod.cast_eq_val,
      hmod]
    exact ZMod.natCast_zmod_val t.coeff
  have hpu : pubVars = t.pubVars := by
    simp only [pubVars, tw, encSparseTerm_apply, encSparseTermFields, dropDelimited_encProd,
      undelimit_encProd, (Decoder.list Decoder.nat).decode_enc]
  have hpr : privVars = t.privVars := by
    simp only [privVars, tw, encSparseTerm_apply, encSparseTermFields, dropDelimited_encProd,
      (Decoder.list Decoder.nat).decode_enc]
  dsimp only [evalRawTermMod]
  rw [foldl_mul_safeMod_cast hp, foldl_mul_safeMod_cast hp, safeMod_eq_mod _ hp, ZMod.natCast_mod,
    hcoeff, hpu, hpr]
  simp only [hpub, hpriv]

/-- `evalSparsePolyWord` stays strictly below `p` and casts to `MvPolynomial.eval` of
`sparsePolyToMvPoly`. -/
theorem evalSparsePolyWord_spec {p nPub nPriv : ℕ} (hp : 0 < p)
    (pub : Fin nPub → ZMod p) (priv : Fin nPriv → ZMod p) (terms : List (SparseTerm p)) :
    let pubList := List.ofFn fun i => (pub i).val
    let privList := List.ofFn fun k => (priv k).val
    evalSparsePolyWord p pubList privList (encList (encSparseTerm p) terms) < p ∧
      ((evalSparsePolyWord p pubList privList (encList (encSparseTerm p) terms) : ℕ) : ZMod p) =
        MvPolynomial.eval (Sum.elim pub priv) (sparsePolyToMvPoly nPub nPriv terms) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro pubList privList
  rw [evalSparsePolyWord, frames_encList, eval_sparsePolyToMvPoly]
  have haux (acc : ℕ) (hacc : acc < p) (ts : List (SparseTerm p)) :
      let res := (ts.map (encSparseTerm p)).foldl (fun a tw =>
        let coeff := (decodeIntBin (undelimit tw) % (p : ℤ)).toNat
        let varsWord := dropDelimited tw
        safeMod (a + evalRawTermMod p pubList privList coeff
          ((Decoder.list Decoder.nat).decode (undelimit varsWord))
          ((Decoder.list Decoder.nat).decode (dropDelimited varsWord))) p) acc
      res < p ∧ (res : ZMod p) = (acc : ZMod p) + (ts.map fun t => t.coeff *
        (t.pubVars.map fun i => if h : i < nPub then pub ⟨i, h⟩ else 1).prod *
        (t.privVars.map fun k => if h : k < nPriv then priv ⟨k, h⟩ else 1).prod).sum := by
    induction ts generalizing acc with
    | nil => simp [hacc]
    | cons t rest ih =>
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      have hltStep :
          safeMod (acc + evalRawTermMod p pubList privList
            (decodeIntBin (undelimit (encSparseTerm p t)) % (p : ℤ)).toNat
            ((Decoder.list Decoder.nat).decode (undelimit (dropDelimited (encSparseTerm p t))))
            ((Decoder.list Decoder.nat).decode
              (dropDelimited (dropDelimited (encSparseTerm p t))))) p < p := by
        rw [safeMod_eq_mod _ hp]
        exact Nat.mod_lt _ hp
      obtain ⟨hlt, hcast⟩ := ih _ hltStep
      refine ⟨hlt, ?_⟩
      rw [hcast, safeMod_eq_mod _ hp, ZMod.natCast_mod, Nat.cast_add,
        evalRawTermMod_sparseTerm_cast hp pub priv t]
      ring
  simpa using haux 0 hp terms

/-- Evaluation context for `evalSparsePolyWord`. -/
structure EvalPolyCtx where
  /-- Field modulus `p`. -/
  prime : ℕ
  /-- Public seed residues `< p`. -/
  pubList : List ℕ
  /-- Private seed residues `< p`. -/
  privList : List ℕ

/-- Framed binary encoding of `EvalPolyCtx`. -/
enc_structure encEvalPolyCtx : EvalPolyCtx where
  prime : encNat, pubList : (encList encNat), privList : (encList encNat)

private structure RawTermEvalArg where
  ctx : EvalPolyCtx
  coeff : ℕ
  pubVars : List ℕ
  privVars : List ℕ

private enc_structure encRawTermEvalArg : RawTermEvalArg where
  ctx : encEvalPolyCtx, coeff : encNat, pubVars : (encList encNat), privVars : (encList encNat)

private theorem evalRawTermMod_poly :
    ComputableInPolyTime
      (fun a : RawTermEvalArg =>
        evalRawTermMod a.ctx.prime a.ctx.pubList a.ctx.privList a.coeff a.pubVars a.privVars)
      encRawTermEvalArg encNat := by
  have hmulStep : ComputableInPolyTime
      (fun (((p, xl), acc), i) => safeMod (acc * xl.getD i 1) p)
      (encProd (encProd (encProd encNat (encList encNat)) encNat) encNat) encNat := by
    polytime
  have hA : ComputableInPolyTime
      (fun a : RawTermEvalArg => a.pubVars.foldl
        (fun acc i => safeMod (acc * a.ctx.pubList.getD i 1) a.ctx.prime)
        (safeMod a.coeff a.ctx.prime)) encRawTermEvalArg encNat :=
    ComputableInPolyTime.foldlWith_nat_le
      (par := fun a : RawTermEvalArg => (a.ctx.prime, a.ctx.pubList))
      (list := RawTermEvalArg.pubVars)
      (init := fun a : RawTermEvalArg => safeMod a.coeff a.ctx.prime)
      (bound := fun a : RawTermEvalArg => a.ctx.prime)
      (step := fun (par : ℕ × List ℕ) acc i => safeMod (acc * par.2.getD i 1) par.1)
      (by polytime) (by polytime) (by polytime) (by polytime) hmulStep
      (fun _ => safeMod_le _ _) (fun _ _ _ _ _ => safeMod_le _ _)
  exact ComputableInPolyTime.foldlWith_nat_le
    (par := fun a : RawTermEvalArg => (a.ctx.prime, a.ctx.privList))
    (list := RawTermEvalArg.privVars)
    (init := fun a : RawTermEvalArg => a.pubVars.foldl
      (fun acc i => safeMod (acc * a.ctx.pubList.getD i 1) a.ctx.prime)
      (safeMod a.coeff a.ctx.prime))
    (bound := fun a : RawTermEvalArg => a.ctx.prime)
    (step := fun (par : ℕ × List ℕ) acc k => safeMod (acc * par.2.getD k 1) par.1)
    (by polytime) (by polytime) hA (by polytime) hmulStep
    (fun a => by
      have haux (l : List ℕ) (acc : ℕ) (hacc : acc ≤ a.ctx.prime) :
          l.foldl (fun c i => safeMod (c * a.ctx.pubList.getD i 1) a.ctx.prime) acc ≤
            a.ctx.prime := by
        induction l generalizing acc with
        | nil => exact hacc
        | cons _ _ ih => exact ih _ (safeMod_le _ _)
      exact haux _ _ (safeMod_le _ _)) (fun _ _ _ _ _ => safeMod_le _ _)

/-- `evalSparsePolyWord` is computable in polynomial time. -/
theorem evalSparsePolyWord_poly :
    ComputableInPolyTime
      (fun p : EvalPolyCtx × List Bool =>
        evalSparsePolyWord p.1.prime p.1.pubList p.1.privList p.2)
      (encProd encEvalPolyCtx encBits) encNat := by
  have hraw := evalRawTermMod_poly
  have hdec := (Decoder.list Decoder.nat).computableInPolyTime
  have hstep : ComputableInPolyTime
      (fun (((ctx : EvalPolyCtx), acc), tw) =>
        let coeff := (decodeIntBin (undelimit tw) % (ctx.prime : ℤ)).toNat
        let varsWord := dropDelimited tw
        safeMod (acc + evalRawTermMod ctx.prime ctx.pubList ctx.privList coeff
          ((Decoder.list Decoder.nat).decode (undelimit varsWord))
          ((Decoder.list Decoder.nat).decode (dropDelimited varsWord))) ctx.prime)
      (encProd (encProd encEvalPolyCtx encNat) encBits) encNat := by
    have hcoeff : ComputableInPolyTime
        (fun (((ctx : EvalPolyCtx), (_ : ℕ)), tw) =>
          (decodeIntBin (undelimit tw) % (ctx.prime : ℤ)).toNat)
        (encProd (encProd encEvalPolyCtx encNat) encBits) encNat :=
      ComputableInPolyTime.intBin_emodNat' (by polytime) (by polytime)
    have harg : ComputableInPolyTime
        (fun (((ctx : EvalPolyCtx), (_ : ℕ)), tw) =>
          RawTermEvalArg.mk ctx ((decodeIntBin (undelimit tw) % (ctx.prime : ℤ)).toNat)
            ((Decoder.list Decoder.nat).decode (undelimit (dropDelimited tw)))
            ((Decoder.list Decoder.nat).decode (dropDelimited (dropDelimited tw))))
        (encProd (encProd encEvalPolyCtx encNat) encBits) encRawTermEvalArg := by
      polytime
    have hterm := hraw.comp harg
    polytime
  exact ComputableInPolyTime.foldlWith_nat_le
    (par := fun p : EvalPolyCtx × List Bool => p.1)
    (list := fun p : EvalPolyCtx × List Bool => frames p.2)
    (init := fun _ => 0) (bound := fun p : EvalPolyCtx × List Bool => p.1.prime)
    (step := fun (ctx : EvalPolyCtx) acc tw =>
      let coeff := (decodeIntBin (undelimit tw) % (ctx.prime : ℤ)).toNat
      let varsWord := dropDelimited tw
      safeMod (acc + evalRawTermMod ctx.prime ctx.pubList ctx.privList coeff
        ((Decoder.list Decoder.nat).decode (undelimit varsWord))
        ((Decoder.list Decoder.nat).decode (dropDelimited varsWord))) ctx.prime)
    (by polytime) (by polytime) (by polytime) (by polytime) hstep
    (fun _ => Nat.zero_le _) (fun _ _ _ _ _ => safeMod_le _ _)

end Cslib.Crypto.Obfuscation.SPRG
