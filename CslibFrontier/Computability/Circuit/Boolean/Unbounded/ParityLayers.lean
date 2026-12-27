/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Alternating
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.CNF.TruthTable
import CslibFrontier.Logics.Propositional.Parity

/-!
# Parity by alternating layers

Group the variables into blocks, then take parity of the block parities.
For each block, share a single layer of gates between the tests for both
output signs. Each new gate rules out a wrong answer on any child block,
so no extra layer is needed to combine the tests.

## Main results

* `Cslib.Logic.PL.isLeast_parity_normal_forms` attains the lower bounds for DNF and CNF.
* `Cslib.Circuits.Boolean.Unbounded.Alternating.exists_parity` gives the depth-size upper bound.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.12, p. 108.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Cslib.Logic.PL Finset

variable {n m b k : ℕ} {a : Bool} {I : Type} [Fintype I]

/-- Exercise 4.12(a,b). The truth tables for parity and its complement attain
the matching DNF and CNF lower bounds on every positive number of bits. -/
theorem _root_.Cslib.Logic.PL.isLeast_parity_normal_forms (hn : 1 ≤ n) :
    IsLeast {s | ∃ D : DNF (Fin n), D.length = s ∧ ∀ x, D.eval x = parity n x} (2 ^ (n - 1)) ∧
    IsLeast {s | ∃ C : CNF (Fin n), C.length = s ∧ ∀ x, C.eval x = parity n x} (2 ^ (n - 1)) := by
  refine ⟨⟨⟨(CNF.ofTruthTable fun x => !parity n x).negate, ?_, ?_⟩, ?_⟩,
    ⟨⟨CNF.ofTruthTable (parity n), ?_, CNF.eval_ofTruthTable _⟩, ?_⟩⟩
  · simpa [CNF.negate, CNF.ofTruthTable] using card_filter_parity_eq_true hn
  · intro x
    rw [CNF.eval_negate, CNF.eval_ofTruthTable, Bool.not_not]
  · rintro _ ⟨D, rfl, hD⟩
    exact DNF.two_pow_le_length_of_eval_eq_parity hn hD
  · simpa [CNF.ofTruthTable] using card_filter_parity_eq_false hn
  · rintro _ ⟨C, rfl, hC⟩
    exact CNF.two_pow_le_length_of_eval_eq_parity hn hC

private theorem split_block (s : Finset (Fin n)) (hs : #s ≤ b * k) :
    ∃ B : Fin b → Finset (Fin n), (∀ j, #(B j) ≤ k) ∧
      ∀ x, parityOn s x = parity b (fun j => parityOn (B j) x) := by
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin b × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let f (i : ↥s) := (e i).1
  let B (j : Fin b) := (s.attach.filter fun i => f i = j).image Subtype.val
  have hu : univ.biUnion B = s := by
    unfold B
    rw [← biUnion_image, biUnion_filter_eq_of_maps_to (fun i _ => mem_univ (f i)),
      attach_image_val]
  have hd : (↑(univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint B := by
    intro i hi j hj hij
    exact (disjoint_image Subtype.val_injective).mpr
      (Set.pairwiseDisjoint_filter f _ s.attach hi hj hij)
  refine ⟨B, ?_, fun x => (congrArg (parityOn · x) hu).symm.trans (parityOn_biUnion hd x)⟩
  intro j
  refine card_image_le.trans ?_
  refine le_trans (card_le_card_of_injOn (fun i : ↥s => (e i).2)
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro i hi l hl h
  exact e.injective (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm) h)

-- Each sign of each block has a set of witnesses in the same layer.
private def Encodes (L : Layers n k a m) (S : I → Finset (Fin n)) : Prop :=
  ∀ i v, ∃ T : Finset (Fin m), ∀ x, parityOn (S i) x = v ↔ ∃ j ∈ T, L.eval x j = a

private theorem encode_bottom (S : I → Finset (Fin n)) (hs : ∀ i, #(S i) ≤ b) :
    ∃ (m : ℕ) (L : Layers n 1 true m), Encodes L S ∧ L.gates ≤ Fintype.card I * 2 ^ b := by
  classical
  let J := Σ i, ↥(S i).powerset
  let e := Fintype.equivFin J
  let src (j : J) : Term (Fin n) := (S j.1).toList.map fun i => (i, decide (i ∈ j.2.val))
  have hd (l) : ((src (e.symm l)).map Prod.fst).Nodup := by
    simp [src, List.map_map, Function.comp_def, nodup_toList]
  let L := Layers.bottom true (src ∘ e.symm) hd
  have he (x : BitString n) (j : J) :
      L.eval x (e j) = true ↔ {l ∈ S j.1 | x l = true} = j.2.val := by
    simp only [L, Layers.eval, Layers.combine, ↓reduceIte, Function.comp_apply,
      Equiv.symm_apply_apply]
    change Term.eval x (src j) = true ↔ _
    rw [Term.eval_eq_true_iff]
    simp only [src, List.mem_map, mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h
      ext l
      rw [mem_filter]
      exact ⟨fun ⟨hl, hx⟩ => of_decide_eq_true ((h l hl).symm.trans hx),
        fun hl => ⟨mem_powerset.mp j.2.property hl, (h l (mem_powerset.mp j.2.property hl)).trans
          (decide_eq_true hl)⟩⟩
    · intro h l hl
      rw [← h]
      simp [hl]
  refine ⟨_, L, ?_, ?_⟩
  · intro i v
    refine ⟨((S i).powerset.attach.filter fun t => decide (#t.val % 2 = 1) = v).image
      (fun t => e ⟨i, t⟩), fun x => ?_⟩
    simp only [mem_image, mem_filter, mem_attach, true_and, exists_exists_and_eq_and, he]
    exact ⟨fun h => ⟨⟨_, mem_powerset.mpr (filter_subset _ _)⟩, h, rfl⟩,
      fun ⟨t, ht, h⟩ => by unfold parityOn; rw [h]; exact ht⟩
  · change Fintype.card (Σ i, ↥(S i).powerset) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe, card_powerset]
    simpa using sum_le_sum (s := univ) fun i _ => Nat.pow_le_pow_right (by decide : 0 < 2) (hs i)

private theorem combine_iff (a : Bool) (f : Fin m → Bool) (T : Finset (Fin m)) :
    Layers.combine (!a) f T.toList = a ↔ ∃ j ∈ T, f j = a := by
  cases a <;> simp [Layers.combine]

private theorem encode_step {S : I → Finset (Fin n)} {B : I × Fin b → Finset (Fin n)}
    {L : Layers n k a m} (hL : Encodes L B)
    (hB : ∀ i x, parityOn (S i) x = parity b (fun j => parityOn (B (i, j)) x)) :
    ∃ (m' : ℕ) (L' : Layers n (k + 1) (!a) m'), Encodes L' S ∧
      L'.gates = L.gates + Fintype.card I * 2 ^ b := by
  classical
  choose T hT using hL
  let J := I × BitString b
  let e := Fintype.equivFin J
  let src (p : J) := univ.biUnion fun j => T (p.1, j) (!p.2 j)
  let L' := L.step (fun l => (src (e.symm l)).toList) (fun _ => nodup_toList _)
  have he (x : BitString n) (i : I) (y : BitString b) :
      L'.eval x (e (i, y)) = (!a) ↔ (fun j => parityOn (B (i, j)) x) = y := by
    rw [show L'.eval x (e (i, y)) = Layers.combine (!a) (L.eval x) (src (i, y)).toList by
      simp only [L', Layers.eval, Equiv.symm_apply_apply], Bool.eq_not_iff, Ne, combine_iff]
    simp only [src, mem_biUnion, mem_univ, true_and, ← exists_and_right]
    rw [exists_comm]
    simp only [← hT, Bool.eq_not_iff, not_exists, not_not, funext_iff]
  refine ⟨_, L', ?_, ?_⟩
  · intro i v
    refine ⟨(univ.filter fun y => parity b y = v).image fun y => e (i, y), fun x => ?_⟩
    simp only [mem_image, mem_filter, mem_univ, true_and, exists_exists_and_eq_and, he, hB]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, h⟩ => h.symm ▸ hy⟩
  · simp [L', Layers.gates, J]

private theorem encode_blocks (hb : 1 ≤ b) (d : ℕ) (S : I → Finset (Fin n))
    (hs : ∀ i, #(S i) ≤ b ^ (d + 1)) :
    ∃ (a : Bool) (m : ℕ) (L : Layers n (d + 1) a m), Encodes L S ∧
      L.gates ≤ Fintype.card I * (d + 1) * b ^ d * 2 ^ b := by
  induction d generalizing I with
  | zero =>
    obtain ⟨m, L, hL, hg⟩ := encode_bottom S (b := b) (by simpa using hs)
    exact ⟨true, m, L, hL, by simpa using hg⟩
  | succ d ih =>
    choose B hc he using fun i => split_block (S i) ((hs i).trans_eq (pow_succ' b (d + 1)))
    obtain ⟨a, m, L, hL, hg⟩ := ih (fun p : I × Fin b => B p.1 p.2) (fun p => hc p.1 p.2)
    obtain ⟨m', L', hL', hg'⟩ := encode_step (S := S) hL he
    refine ⟨_, _, L', hL', ?_⟩
    rw [hg']
    rw [Fintype.card_prod, Fintype.card_fin] at hg
    have hpow := Nat.one_le_pow (d + 1) b hb
    calc
      _ ≤ Fintype.card I * b * (d + 1) * b ^ d * 2 ^ b +
          Fintype.card I * b ^ (d + 1) * 2 ^ b :=
        Nat.add_le_add hg (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpow))
      _ = _ := by ring

private theorem parity_circuit (hb : 1 ≤ b) (d : ℕ) (hn : n ≤ b ^ (d + 1)) :
    ∃ C : Alternating n (d + 2), (∀ x, C.eval x = parity n x) ∧
      C.size ≤ (d + 1) * b ^ d * 2 ^ b := by
  obtain ⟨a, m, L, hL, hg⟩ := encode_blocks hb d (fun _ : Unit => (univ : Finset (Fin n)))
    (by simpa using hn)
  obtain ⟨T, hT⟩ := hL () a
  let C : Alternating n (d + 2) :=
    ⟨by omega, !a, L.step (fun _ => T.toList) (fun _ => nodup_toList _)⟩
  refine ⟨C, fun x => ?_, by simpa [C, Alternating.size, Layers.gates] using hg⟩
  have he : C.eval x = a ↔ parity n x = a := (combine_iff a (L.eval x) T).trans (hT x).symm
  revert he
  cases C.eval x <;> cases parity n x <;> cases a <;> simp

private theorem empty_layers (d : ℕ) (a : Bool) :
    ∃ L : Layers n (d + 1) a 0, L.gates = 0 := by
  induction d generalizing a with
  | zero => exact ⟨.bottom a Fin.elim0 (fun i => i.elim0), rfl⟩
  | succ d ih =>
    obtain ⟨L, hL⟩ := ih (!a)
    suffices ∃ M : Layers n (d + 2) (!(!a)) 0, M.gates = 0 by
      rw [Bool.not_not] at this
      exact this
    exact ⟨.step L Fin.elim0 (fun i => i.elim0), hL⟩

/-- Exercise 4.12(c,d). For depth `d + 2` the size is at most
`(d + 1) 2^(d+1) n^(1−1/(d+1)) 2^(n^(1/(d+1)))`. In particular `d = 1`
gives depth three with size at most `8 √n 2^√n`. -/
theorem Alternating.exists_parity (n d : ℕ) :
    ∃ C : Alternating n (d + 2), (∀ x, C.eval x = parity n x) ∧
      (C.size : ℝ) ≤ (d + 1 : ℝ) * 2 ^ (d + 1) * (n : ℝ) ^ (1 - (d + 1 : ℝ)⁻¹) *
        (2 : ℝ) ^ ((n : ℝ) ^ (d + 1 : ℝ)⁻¹) := by
  by_cases hn : n = 0
  · subst n
    obtain ⟨L, hL⟩ := empty_layers (n := 0) d true
    let C : Alternating 0 (d + 2) := ⟨by omega, false, L.step (fun _ => []) (by simp)⟩
    exact ⟨C, fun x => by simp [C, eval, Layers.eval, Layers.combine, parity, parityOn],
      by simp only [C, size, Layers.gates, Nat.add_sub_cancel, hL, Nat.cast_zero]; positivity⟩
  let r := (n : ℝ) ^ (d + 1 : ℝ)⁻¹
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr : 1 ≤ r := Real.one_le_rpow hn' (by positivity)
  have hb : 1 ≤ ⌈r⌉₊ := by exact_mod_cast hr.trans (Nat.le_ceil r)
  have hpow : r ^ (d + 1) = (n : ℝ) := by
    simpa [r] using Real.rpow_inv_natCast_pow (x := (n : ℝ)) (by positivity)
      (Nat.succ_ne_zero d)
  have hcap : n ≤ ⌈r⌉₊ ^ (d + 1) := by
    exact_mod_cast hpow.symm.le.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil r) (d + 1))
  obtain ⟨C, he, hc⟩ := parity_circuit hb d hcap
  refine ⟨C, he, ?_⟩
  have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ r)).le
  have hpoly : r ^ d = (n : ℝ) ^ (1 - (d + 1 : ℝ)⁻¹) := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    field_simp
    ring
  have H : (C.size : ℝ) ≤ (d + 1 : ℝ) * (⌈r⌉₊ : ℝ) ^ d * 2 ^ ⌈r⌉₊ := by exact_mod_cast hc
  refine H.trans ?_
  calc
    _ ≤ (d + 1 : ℝ) * (2 * r) ^ d * (2 : ℝ) ^ (r + 1) := by
      rw [← Real.rpow_natCast 2 ⌈r⌉₊]
      gcongr
      · linarith
      · norm_num
    _ = _ := by
      rw [mul_pow, hpoly, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), pow_succ]
      unfold r
      ring

end Cslib.Circuits.Boolean.Unbounded
