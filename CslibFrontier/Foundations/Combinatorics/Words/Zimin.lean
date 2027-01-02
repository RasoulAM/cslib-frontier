/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import CslibFrontier.Foundations.Combinatorics.Words.Avoidability

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Zimin's Theorem and the Bean–Ehrenfeucht–McNulty Characterization

This module establishes the equivalence of four conditions characterizing unavoidable word patterns
([BeanEhrenfeuchtMcNulty1979, Theorem 3.22, pp. 284–285]; [Zimin1984, Theorem 1];
[Sapir2014, Theorem 2.5.14]): a finite pattern `w : List A` with `k = w.toFinset.card` distinct
occurring letters is unavoidable if and only if the `k`-th canonical Zimin word
`ziminWord w.toFinset.card` reflects `w`, if and only if `w` reduces to `[]` by iteratively
deleting free sets (`Cslib.Word.IsFreeSetReducible`), if and only if `w` reduces to `[]` by
iteratively deleting free letters and identifying distinct occurring letters
(`Cslib.Word.IsBEMReducible`).

Note the formalization conventions relative to the classical literature:
* Both `IsFreeSetReducible` and `IsBEMReducible` stop at the empty word `[]` (including the empty
  pattern, where `w.toFinset.card = 0` and `ziminWord 0 = []`) rather than at a 1-letter word
  (equivalent on nonempty words via one final free deletion of the remaining singleton).
* Pattern reflection (`Reflects`) uses a non-erasing substitution on letters occurring in the
  pattern together with contiguous factor containment (`<:+:`).

To establish necessity (`IsUnavoidable w → Reflects (ziminWord w.toFinset.card) w`) constructively
under standard Lean axioms, we iterate a `q`-uniform affine-line block morphism over `Fin q × Fin q`
for `q = w.length + 2`, project along a boundary-safe coordinate slot found by pigeonhole, lift
reflection in `ziminWord k₀` across deleted non-occurring-slot letters via rainbow-padded Zimin
words to obtain free-set reducibility, and then tighten the Zimin-word index to `w.toFinset.card`
by induction along free-set deletion steps. As corollaries we deduce that every nonempty
unavoidable pattern admits a free letter and that every unavoidable pattern over `r` letters has
length at most `2 ^ r - 1`.

## Main results

* `Cslib.Word.isUnavoidable_iff_reflects_ziminWord`: **Zimin's Theorem** — `w` is unavoidable iff
  `ziminWord w.toFinset.card` reflects `w`.
* `Cslib.Word.isUnavoidable_iff_isFreeSetReducible`: **Zimin–Sapir Theorem** — `w` is unavoidable
  iff `w` reduces to `[]` by iteratively deleting free sets.
* `Cslib.Word.IsFreeSet.isUnavoidable_of_deleteLetters` /
  `Cslib.Word.IsFreeLetter.isUnavoidable_of_deleteLetter`: deleting a free set or free letter
  reflects unavoidability backwards.
* `Cslib.Word.isUnavoidable_iff_isBEMReducible`: **Bean–Ehrenfeucht–McNulty Theorem** — `w` is
  unavoidable iff `w` reduces to `[]` by deleting free letters and identifying occurring letters.
* `Cslib.Word.IsUnavoidable.exists_isFreeLetter`: every nonempty unavoidable pattern has at least
  one free letter.
* `Cslib.Word.IsUnavoidable.length_le_two_pow_card_sub_one`: every unavoidable pattern whose
  letters lie in `s : Finset A` has length at most `2 ^ s.card - 1`.
-/

public section

namespace Cslib.Word

section AffineDesubstitution

variable {A : Type*}

private theorem range_prefix_range {a b : ℕ} (h : a ≤ b) : List.range a <+: List.range b :=
  List.prefix_iff_eq_take.mpr (by rw [List.length_range, List.take_range, Nat.min_eq_left h])

private def affineBlock {q : ℕ} (hq : 0 < q) (p : Fin q × Fin q) : List (Fin q × Fin q) :=
  (List.finRange q).map fun j ↦ (j, ⟨(p.1.val * j.val + p.2.val) % q, Nat.mod_lt _ hq⟩)

private theorem length_affineBlock {q : ℕ} (hq : 0 < q) (p : Fin q × Fin q) :
    (affineBlock hq p).length = q := by
  simp [affineBlock]

private theorem getElem_affineBlock {q : ℕ} (hq : 0 < q) (p : Fin q × Fin q) {r : ℕ}
    (hr : r < (affineBlock hq p).length) :
    (affineBlock hq p)[r] = (⟨r, by simpa [length_affineBlock] using hr⟩,
      ⟨(p.1.val * r + p.2.val) % q, Nat.mod_lt _ hq⟩) := by
  simp [affineBlock]

/-- The slots (first coordinates) of `affineBlock hq p` run through `0, 1, …, q - 1`. -/
private theorem map_slot_affineBlock {q : ℕ} (hq : 0 < q) (p : Fin q × Fin q) :
    (affineBlock hq p).map (fun x ↦ x.1.val) = List.range q :=
  List.ext_getElem (by simp [affineBlock]) (by simp [affineBlock])

private theorem add_mod_sub_cancel_left {q x c : ℕ} (hx : x < q) (hc : c < q) :
    ((x + c) % q + q - x) % q = c := by
  by_cases hlt : x + c < q
  · rw [Nat.mod_eq_of_lt hlt, show x + c + q - x = q + c by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  · have hmod : (x + c) % q = x + c - q := by
      conv_lhs => rw [show x + c = q + (x + c - q) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show x + c - q + q - x = c by omega, Nat.mod_eq_of_lt hc]

private def recoverPair {q : ℕ} (hq : 0 < q) (j₀ : ℕ) (y₀ y₁ : Fin q) : Fin q × Fin q :=
  let aVal := (y₁.val + q - y₀.val) % q
  let bVal := (y₀.val + q - (aVal * j₀) % q) % q
  (⟨aVal, Nat.mod_lt _ hq⟩, ⟨bVal, Nat.mod_lt _ hq⟩)

private theorem recoverPair_spec {q : ℕ} (hq : 0 < q) {j₀ : ℕ} (p : Fin q × Fin q) :
    recoverPair hq j₀
      ⟨(p.1.val * j₀ + p.2.val) % q, Nat.mod_lt _ hq⟩
      ⟨(p.1.val * (j₀ + 1) + p.2.val) % q, Nat.mod_lt _ hq⟩ = p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  set y₀ := (a * j₀ + b) % q
  set y₁ := (a * (j₀ + 1) + b) % q
  have hy₀ : y₀ < q := Nat.mod_lt _ hq
  have hstep : y₁ = (y₀ + a) % q := by
    have hmul : a * (j₀ + 1) + b = (a * j₀ + b) + a := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
    dsimp [y₁, y₀]
    simp [hmul, Nat.add_mod]
  have ha_rec : (y₁ + q - y₀) % q = a :=
    hstep ▸ add_mod_sub_cancel_left hy₀ ha
  set d := (a * j₀) % q
  have hd : d < q := Nat.mod_lt _ hq
  have hy₀_d : y₀ = (d + b) % q := by
    dsimp [y₀, d]
    simp [Nat.add_mod]
  have hb_rec : (y₀ + q - d) % q = b :=
    hy₀_d ▸ add_mod_sub_cancel_left hd hb
  ext <;> simp [recoverPair, y₀, y₁, ha_rec, d, hb_rec]

private def extractBlocks {q : ℕ} (hq : 0 < q) (j₀ : ℕ) :
    List (Fin q × Fin q) → List (Fin q × Fin q)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
    if x.1.val = j₀ then recoverPair hq j₀ x.2 y.2 :: extractBlocks hq j₀ (y :: rest)
    else extractBlocks hq j₀ (y :: rest)

section extractBlocks

variable {q : ℕ} (hq : 0 < q) (j₀ : ℕ)

private theorem extractBlocks_cons_of_ne {x : Fin q × Fin q} (hx : x.1.val ≠ j₀)
    (l : List (Fin q × Fin q)) : extractBlocks hq j₀ (x :: l) = extractBlocks hq j₀ l := by
  cases l <;> simp [extractBlocks, hx]

/-- `extractBlocks` only records pairs whose left letter lies in slot `j₀`. -/
private theorem extractBlocks_eq_nil_iff :
    ∀ l : List (Fin q × Fin q), extractBlocks hq j₀ l = [] ↔ l.IsChain (fun x _ ↦ x.1.val ≠ j₀)
  | [] | [_] => by simp [extractBlocks]
  | x :: y :: l => by
    rw [List.isChain_cons_cons, ← extractBlocks_eq_nil_iff (y :: l)]
    by_cases hx : x.1.val = j₀ <;> simp [extractBlocks, hx]

private theorem extractBlocks_append_of_forall_ne {u : List (Fin q × Fin q)}
    (hu : ∀ x ∈ u, x.1.val ≠ j₀) (v : List (Fin q × Fin q)) :
    extractBlocks hq j₀ (u ++ v) = extractBlocks hq j₀ v := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [List.forall_mem_cons] at hu
    rw [List.cons_append, extractBlocks_cons_of_ne hq j₀ hu.1, ih hu.2]

private theorem extractBlocks_append_of_getLast_ne :
    ∀ (u v : List (Fin q × Fin q)), (∀ hu : u ≠ [], (u.getLast hu).1.val ≠ j₀) →
      extractBlocks hq j₀ (u ++ v) = extractBlocks hq j₀ u ++ extractBlocks hq j₀ v
  | [], _, _ => rfl
  | [x], _, hx => extractBlocks_cons_of_ne hq j₀ (hx (List.cons_ne_nil _ _)) _
  | x :: y :: us, v, hne => by
    have ih := extractBlocks_append_of_getLast_ne (y :: us) v
      (fun h ↦ List.getLast_cons h ▸ hne (List.cons_ne_nil _ _))
    simp only [List.cons_append] at ih ⊢
    simp only [extractBlocks, ih]
    split_ifs <;> rfl

private theorem extractBlocks_suffix_cons (x : Fin q × Fin q) :
    ∀ l, extractBlocks hq j₀ l <:+ extractBlocks hq j₀ (x :: l)
  | [] => List.nil_suffix
  | y :: l => by
    simp only [extractBlocks]
    split_ifs
    exacts [List.suffix_cons _ _, List.suffix_refl _]

private theorem extractBlocks_suffix_append (u v : List (Fin q × Fin q)) :
    extractBlocks hq j₀ v <:+ extractBlocks hq j₀ (u ++ v) := by
  induction u with
  | nil => exact List.suffix_refl _
  | cons x u ih => exact ih.trans (extractBlocks_suffix_cons hq j₀ x _)

private theorem extractBlocks_flatMap_append {α : Type*} (φ : α → List (Fin q × Fin q))
    (v : List (Fin q × Fin q)) :
    ∀ l : List α, (∀ z ∈ l, ∀ h : φ z ≠ [], ((φ z).getLast h).1.val ≠ j₀) →
      extractBlocks hq j₀ (l.flatMap φ ++ v) =
        l.flatMap (fun z ↦ extractBlocks hq j₀ (φ z)) ++ extractBlocks hq j₀ v
  | [], _ => rfl
  | z :: l, h => by
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc,
      extractBlocks_append_of_getLast_ne hq j₀ _ _ h.1, extractBlocks_flatMap_append φ v l h.2,
      List.append_assoc]

end extractBlocks

private theorem extractBlocks_affineBlock {q : ℕ} (hq : 0 < q) {j₀ : ℕ} (hj₀ : j₀ + 1 < q)
    (p : Fin q × Fin q) : extractBlocks hq j₀ (affineBlock hq p) = [p] := by
  have hlen := length_affineBlock hq p
  have hnil : extractBlocks hq j₀ ((affineBlock hq p).drop (j₀ + 1 + 1)) = [] := by
    simpa [extractBlocks] using extractBlocks_append_of_forall_ne hq j₀ (fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      simp only [getElem_affineBlock]; omega) []
  rw [← List.take_append_drop j₀ (affineBlock hq p), extractBlocks_append_of_forall_ne hq j₀
      (fun x hx ↦ ?_), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  · rw [extractBlocks, ite_eq_left (by simp [getElem_affineBlock]),
      extractBlocks_cons_of_ne hq j₀ (by simp only [getElem_affineBlock]; omega), hnil,
      getElem_affineBlock, getElem_affineBlock, recoverPair_spec]
  · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hx
    simp only [getElem_affineBlock]; omega

private theorem getLast_affineBlock_ne {q : ℕ} (hq : 0 < q) {j₀ : ℕ} (hj₀ : j₀ + 1 < q)
    (p : Fin q × Fin q) (hne : affineBlock hq p ≠ []) :
    ((affineBlock hq p).getLast hne).1.val ≠ j₀ := by
  rw [List.getLast_eq_getElem, getElem_affineBlock]
  simp only [length_affineBlock]
  omega

private theorem extractBlocks_flatMap_affineBlock {q : ℕ} (hq : 0 < q) {j₀ : ℕ} (hj₀ : j₀ + 1 < q)
    (W : List (Fin q × Fin q)) :
    extractBlocks hq j₀ (W.flatMap (affineBlock hq)) = W := by
  simpa [extractBlocks_affineBlock hq hj₀, extractBlocks] using
    extractBlocks_flatMap_append hq j₀ (affineBlock hq) [] W
      (fun p _ ↦ getLast_affineBlock_ne hq hj₀ p)

/-- Consecutive letters of an iterated affine block occupy cyclically consecutive slots. -/
private theorem isChain_flatMap_affineBlock {q : ℕ} (hq : 0 < q) (W : List (Fin q × Fin q)) :
    (W.flatMap (affineBlock hq)).IsChain
      (fun x y ↦ x.1.val + 1 = q ∧ y.1.val = 0 ∨ y.1.val = x.1.val + 1) := by
  rw [← List.isChain_map (fun x : Fin q × Fin q ↦ x.1.val)
    (R := fun a b ↦ a + 1 = q ∧ b = 0 ∨ b = a + 1), List.map_flatMap]
  simp only [map_slot_affineBlock]
  induction W with
  | nil => simp
  | cons p W ih =>
    refine List.IsChain.append ((List.isChain_range _ _).mpr fun _ _ ↦ Or.inr rfl) ih ?_
    cases W
    · simp
    · simp [List.getLast?_range, List.head?_range]; omega

private def rainbowPad (r : ℕ) (Z : List ℕ) : List ℕ :=
  Z.flatMap (fun m ↦ List.range r ++ [m + r]) ++ List.range r

/-- In `rainbowPad (r + 1) Z` with `r > 0`, the letter `0` is always followed by `1` and `1` is
always preceded by `0`. -/
private theorem isChain_rainbowPad_succ {r : ℕ} (hr : 0 < r) (Z : List ℕ) :
    (rainbowPad (r + 1) Z).IsChain (fun x y ↦ (x = 0 → y = 1) ∧ (y = 1 → x = 0)) := by
  induction Z with
  | nil => simp [rainbowPad, List.isChain_range]
  | cons m Z ih =>
    rw [rainbowPad, List.flatMap_cons, List.append_assoc, ← rainbowPad]
    refine List.IsChain.append (List.IsChain.append ((List.isChain_range _ _).mpr
      fun _ _ ↦ by omega) (.singleton _) ?_) ih ?_
    · simp [List.getLast?_range]; omega
    · cases Z <;> simp [rainbowPad, List.head?_range]

private theorem pair_in_rainbowPad_succ {r : ℕ} (hr : 0 < r) (Z : List ℕ) {x y : ℕ}
    (hxy : [x, y] <:+: rainbowPad (r + 1) Z) :
    (x = 0 → y = 1) ∧ (y = 1 → x = 0) := by
  have h := (isChain_rainbowPad_succ hr Z).infix hxy
  rwa [List.isChain_pair] at h

private theorem reflects_ziminWord_rainbowPad (r k : ℕ) :
    Reflects (ziminWord (k + r)) (rainbowPad r (ziminWord k)) := by
  induction r with
  | zero => simpa [rainbowPad] using Reflects.refl (ziminWord k)
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      simpa [rainbowPad, ziminWord_succ_eq_flatMap] using Reflects.refl (ziminWord (k + 1))
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      let W := rainbowPad (r + 1) (ziminWord k)
      have h0_free : IsFreeSet W ({0} : Set ℕ) := by
        rw [isFreeSet_iff]
        intro x hx y hy hchain
        simp only [Set.mem_singleton_iff] at hx hy
        subst hx hy
        rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, h0b, hb0⟩
        have hb_all : ∀ u : ℕ, Relation.ReflTransGen (SameRightNeighbor W) 0 u → u = 0 := by
          intro u hu
          induction hu with
          | refl => rfl
          | @tail u₁ u₂ _ hstep ihb =>
            subst ihb
            rcases sameRightNeighbor_iff.mp hstep with ⟨c, h0c, huc⟩
            have hc1 := (pair_in_rainbowPad_succ hr_pos (ziminWord k) h0c).1 rfl
            exact (pair_in_rainbowPad_succ hr_pos (ziminWord k) huc).2 hc1
        have hb_eq : b = 0 := hb_all b h0b
        subst hb_eq
        have h01 := (pair_in_rainbowPad_succ hr_pos (ziminWord k) hb0).1 rfl
        omega
      have hdel_range : deleteLetters ({0} : Set ℕ) (List.range (r + 1)) =
          (List.range r).map (· + 1) := by
        rw [List.range_succ_eq_map, deleteLetters_cons_of_mem (Set.mem_singleton_self 0),
          deleteLetters_eq_self (by simp)]
      have hdel_eq : deleteLetters ({0} : Set ℕ) W = (rainbowPad r (ziminWord k)).map (· + 1) := by
        simp [W, rainbowPad, deleteLetters_flatMap, hdel_range, List.map_flatMap,
          deleteLetters_cons_of_not_mem, Nat.add_assoc]
      have href_map : Reflects (ziminWord (k + r)) ((rainbowPad r (ziminWord k)).map (· + 1)) :=
        (Reflects.of_injective_map (fun _ _ h ↦ Nat.succ.inj h) _).trans ih
      rw [← hdel_eq] at href_map
      have hsucc := h0_free.reflects_ziminWord_succ href_map
      simpa [Nat.add_assoc] using hsucc

/-- One desubstitution step of the necessity proof of Zimin's theorem: if a pattern `β` of length
`≤ q - 2` is reflected by the affine-block image of `W`, then reflection is pulled back to `W`
along a slot `j₀` that ends no image block, and the induction hypothesis for `W` is lifted to `β`
through `rainbowPad`. -/
private theorem reflects_flatMap_affineBlock_imp {q : ℕ} (hq2 : 2 ≤ q)
    (W : List (Fin q × Fin q)) {β : List A} (hβ_len : β.length + 2 ≤ q)
    (href : Reflects (W.flatMap (affineBlock (by omega : 0 < q))) β)
    (hIH : ∀ γ : List A, γ.length ≤ β.length → Reflects W γ → ∃ k, Reflects (ziminWord k) γ) :
    ∃ k : ℕ, Reflects (ziminWord k) β := by
  classical
  have hq : 0 < q := by omega
  by_cases hβ0 : β = []
  · subst hβ0; exact ⟨0, reflects_nil _⟩
  rcases reflects_iff.mp href with ⟨φ, hφ, hinf⟩
  -- Choose a slot `j₀ < q - 1` in which no image `φ z` ends.
  let badSlots : Finset ℕ :=
    (β.attach.map fun ⟨z, hz⟩ ↦ ((φ z).getLast (hφ z hz)).1.val).toFinset
  have hcard : badSlots.card < (Finset.range (q - 1)).card :=
    (List.toFinset_card_le _).trans_lt (by simp; omega)
  obtain ⟨j₀, hj₀_lt, hj₀_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hj₀_lt
  have hj₀ : j₀ + 1 < q := by omega
  have hlast_ne : ∀ z (hz : z ∈ β), ((φ z).getLast (hφ z hz)).1.val ≠ j₀ :=
    fun z hz heq ↦ hj₀_not_mem (by simpa [badSlots] using ⟨z, hz, heq⟩)
  -- Desubstitute along `j₀`; the letters `X` whose image reads no block are deleted.
  let X : Set A := {z | extractBlocks hq j₀ (φ z) = []}
  have hE_flat : ∀ v, extractBlocks hq j₀ (β.flatMap φ ++ v) =
      (deleteLetters X β).flatMap (extractBlocks hq j₀ ∘ φ) ++ extractBlocks hq j₀ v := by
    intro v
    rw [extractBlocks_flatMap_append hq j₀ φ v β (fun z hz _ ↦ hlast_ne z hz),
      flatMap_deleteLetters]
    congr 1
    refine List.flatMap_congr fun z _ ↦ ?_
    split_ifs with hzX
    exacts [hzX, rfl]
  have href_W : Reflects W (deleteLetters X β) := by
    refine reflects_iff.mpr ⟨extractBlocks hq j₀ ∘ φ, fun z hz ↦ (mem_deleteLetters.mp hz).2, ?_⟩
    rcases hinf with ⟨pre, suf, hps⟩
    have h := extractBlocks_suffix_append hq j₀ pre (β.flatMap φ ++ suf)
    rw [← List.append_assoc, hps, extractBlocks_flatMap_affineBlock hq hj₀, hE_flat] at h
    exact (List.prefix_append _ _).isInfix.trans h.isInfix
  obtain ⟨k₀, hk₀⟩ := hIH (deleteLetters X β) (length_deleteLetters_le X β) href_W
  rcases reflects_iff.mp hk₀ with ⟨θ, hθ, hθ_inf⟩
  -- Rotate the slots so that `j₀` becomes the top slot `q - 1`.
  let pos : Fin q → ℕ := fun j ↦ if j₀ < j.val then j.val - (j₀ + 1) else j.val + q - (j₀ + 1)
  have hpos_le : ∀ j, pos j ≤ q - 1 := fun j ↦ by
    have := j.isLt; simp only [pos]; split_ifs <;> omega
  have hpos_lt : ∀ j : Fin q, j.val ≠ j₀ → pos j < q - 1 := fun j hj ↦ by
    have := j.isLt; simp only [pos]; split_ifs <;> omega
  have hpos_step : ∀ x y : Fin q × Fin q, [x, y] <:+: W.flatMap (affineBlock hq) →
      x.1.val ≠ j₀ → pos y.1 = pos x.1 + 1 := by
    intro x y hxy hne
    have := List.isChain_pair.mp ((isChain_flatMap_affineBlock hq W).infix hxy)
    have := x.1.isLt
    simp only [pos]
    split_ifs <;> omega
  have hφ_sub : ∀ z ∈ β, φ z <:+: W.flatMap (affineBlock hq) := by
    intro z hz
    rcases List.append_of_mem hz with ⟨s₁, s₂, rfl⟩
    exact List.IsInfix.trans ⟨s₁.flatMap φ, s₂.flatMap φ, by simp⟩ hinf
  have hX_le : ∀ z (hz : z ∈ β), z ∈ X →
      pos ((φ z).head (hφ z hz)).1 ≤ pos ((φ z).getLast (hφ z hz)).1 := by
    intro z hz hzX
    have hch : (φ z).IsChain (fun x y ↦ pos x.1 ≤ pos y.1) :=
      List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun x y l₁ l₂ h ↦ by
        have hxy : [x, y] <:+: φ z := ⟨l₁, l₂, by simp [h]⟩
        have hne := List.isChain_pair.mp (((extractBlocks_eq_nil_iff hq j₀ _).mp hzX).infix hxy)
        have := hpos_step x y (hxy.trans (hφ_sub z hz)) hne
        omega
    have h := (List.relationReflTransGen_of_exists_isChain _ hch (hφ z hz)).lift
      (p := (· ≤ ·)) (fun x : Fin q × Fin q ↦ pos x.1) fun _ _ h ↦ h
    rwa [Relation.reflTransGen_eq_self] at h
  -- Lift `θ` to `β` through `rainbowPad (q - 1)`: each image is trimmed to start in the slot where
  -- `φ z` starts and to stop in the slot where `φ z` ends.
  let R := List.range (q - 1)
  let g : ℕ → List ℕ := fun m ↦ R ++ [m + (q - 1)]
  let aFn : A → ℕ := fun z ↦ if hz : z ∈ β then pos ((φ z).head (hφ z hz)).1 else 0
  let bFn : A → ℕ := fun z ↦ if hz : z ∈ β then pos ((φ z).getLast (hφ z hz)).1 else 0
  let φ₀ : A → List ℕ := fun z ↦ if z ∈ X then [] else (θ z).flatMap g
  let ψ : A → List ℕ := fun z ↦ (φ₀ z ++ List.range (bFn z + 1)).drop (aFn z)
  have hfull : ∀ z ∈ β, List.range (aFn z) <+: φ₀ z ++ List.range (bFn z + 1) ∧
      aFn z < (φ₀ z ++ List.range (bFn z + 1)).length := by
    intro z hz
    have ha : aFn z ≤ q - 1 := by simp only [aFn, hz, ↓reduceDIte]; exact hpos_le _
    by_cases hzX : z ∈ X
    · have hab : aFn z ≤ bFn z := by simpa [aFn, bFn, hz] using hX_le z hz hzX
      simp only [φ₀, hzX, ↓reduceIte, List.nil_append, List.length_range]
      exact ⟨range_prefix_range (by omega), by omega⟩
    · obtain ⟨m₀, ms, h_eq⟩ := List.exists_cons_of_ne_nil (hθ z (mem_deleteLetters.mpr ⟨hz, hzX⟩))
      simp only [φ₀, hzX, ↓reduceIte, h_eq, List.flatMap_cons, g, List.append_assoc]
      exact ⟨(range_prefix_range ha).trans (List.prefix_append _ _), by simp [R]; omega⟩
  have hletter : ∀ z ∈ β, List.range (aFn z) ++ ψ z = φ₀ z ++ List.range (bFn z + 1) := by
    intro z hz
    have h := List.prefix_iff_eq_append.mp (hfull z hz).1
    rwa [List.length_range] at h
  have hadj : ∀ y z : A, [y, z] <:+: β → List.range (bFn y + 1) = List.range (aFn z) := by
    intro y z hyz
    have hyw : y ∈ β := hyz.subset (by simp)
    have hzw : z ∈ β := hyz.subset (by simp)
    have hpair_W : [(φ y).getLast (hφ y hyw), (φ z).head (hφ z hzw)] <:+:
        W.flatMap (affineBlock hq) := by
      have h1 : φ y ++ φ z <:+: β.flatMap φ := by
        simpa [List.flatMap_cons, List.flatMap_nil] using hyz.flatMap φ
      exact ((pair_getLast_head_infix _ _).trans h1).trans hinf
    simp only [bFn, aFn, hyw, hzw, ↓reduceDIte, hpos_step _ _ hpair_W (hlast_ne y hyw)]
  have htel := flatMap_telescoping β hβ0 (δR := fun z ↦ List.range (aFn z))
    (δL := fun z ↦ List.range (bFn z + 1)) (ψ := ψ) (φ₀ := φ₀) hletter hadj
  have hflat_θ : β.flatMap φ₀ = ((deleteLetters X β).flatMap θ).flatMap g := by
    rw [List.flatMap_assoc, flatMap_deleteLetters]
  rw [hflat_θ] at htel
  have href_rainbow : Reflects (rainbowPad (q - 1) (ziminWord k₀)) β := by
    refine reflects_iff.mpr ⟨ψ, fun z hz ↦ ?_, ?_⟩
    · simp only [ψ, ne_eq, List.drop_eq_nil_iff, not_le]
      exact (hfull z hz).2
    rcases hθ_inf with ⟨l₁, l₂, hlZ⟩
    obtain ⟨suf, hsuf⟩ : List.range (bFn (β.getLast hβ0) + 1) <+: l₂.flatMap g ++ R := by
      have hb : bFn (β.getLast hβ0) < q - 1 := by
        simp only [bFn, List.getLast_mem hβ0, ↓reduceDIte]
        exact hpos_lt _ (hlast_ne _ (List.getLast_mem hβ0))
      refine (range_prefix_range hb).trans ?_
      cases l₂ <;> simp [g, R, List.append_assoc]
    refine ⟨l₁.flatMap g ++ List.range (aFn (β.head hβ0)), suf, ?_⟩
    rw [List.append_assoc (l₁.flatMap g), htel, rainbowPad, ← hlZ]
    simp only [g, R, List.flatMap_append, List.append_assoc] at hsuf ⊢
    rw [← hsuf]
  exact ⟨k₀ + (q - 1), href_rainbow.trans (reflects_ziminWord_rainbowPad (q - 1) k₀)⟩

private def affineWord {q : ℕ} (hq : 0 < q) : ℕ → List (Fin q × Fin q)
  | 0 => [(⟨0, hq⟩, ⟨0, hq⟩)]
  | m + 1 => (affineWord hq m).flatMap (affineBlock hq)

private theorem length_affineWord {q : ℕ} (hq : 0 < q) (m : ℕ) :
    (affineWord hq m).length = q ^ m := by
  induction m with
  | zero => simp [affineWord]
  | succ m ih =>
    rw [affineWord, List.length_flatMap_of_forall_length_eq (fun p _ ↦ length_affineBlock hq p),
      ih, Nat.pow_succ]

/-- Intermediate necessity step via affine desubstitution: every unavoidable pattern is reflected
by some canonical Zimin word `ziminWord k`. -/
private theorem exists_reflects_ziminWord_of_isUnavoidable {w : List A} (hw : IsUnavoidable w) :
    ∃ k : ℕ, Reflects (ziminWord k) w := by
  let q := w.length + 2
  have hq2 : 2 ≤ q := by omega
  have hq : 0 < q := by omega
  obtain ⟨N, hN⟩ := hw.exists_length_forall_reflects (B := Fin q × Fin q)
  have hpow : N ≤ q ^ N := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < q))
  have href_N : Reflects (affineWord hq N) w := hN _ (by rw [length_affineWord]; exact hpow)
  have hind : ∀ (m : ℕ) (β : List A), β.length ≤ w.length →
      Reflects (affineWord hq m) β → ∃ k : ℕ, Reflects (ziminWord k) β := by
    intro m
    induction m with
    | zero =>
      intro β _ href₀
      have hlen := href₀.length_le
      simp only [affineWord, List.length_singleton] at hlen
      match β with
      | [] => exact ⟨0, reflects_nil _⟩
      | [a] =>
        exact ⟨1, reflects_iff.mpr
          ⟨fun _ ↦ [0], fun _ _ ↦ List.cons_ne_nil _ _, ⟨[], [], by simp [ziminWord_succ]⟩⟩⟩
      | _ :: _ :: _ =>
        simp only [List.length_cons] at hlen
        omega
    | succ m ihm =>
      intro β hβ href_m
      exact reflects_flatMap_affineBlock_imp hq2 (affineWord hq m) (by omega) href_m
        (fun γ hγ ↦ ihm γ (Nat.le_trans hγ hβ))
  exact hind N w (Nat.le_refl _) href_N

/-- **Zimin–Sapir Theorem** ([Zimin1984, Theorem 1]; [Sapir2014, Theorem 2.5.14]): a pattern
`w : List A` is unavoidable if and only if `w` reduces to `[]` by iteratively deleting free sets.

Here `IsFreeSetReducible` terminates at the empty word `[]` (including the empty pattern) rather
than at a single-letter word as in [Sapir2014, Theorem 2.5.14]; for nonempty words the two
stopping conventions are equivalent by one final deletion of the remaining singleton. -/
theorem isUnavoidable_iff_isFreeSetReducible {w : List A} :
    IsUnavoidable w ↔ IsFreeSetReducible w :=
  ⟨fun hw ↦
    let ⟨_, hk⟩ := exists_reflects_ziminWord_of_isUnavoidable hw
    hk.isFreeSetReducible_of_ziminWord,
  fun hfs ↦ by
    classical
    exact (hfs.reflects_ziminWord_of_subset w.toFinset
      (fun _ ↦ List.mem_toFinset.mpr)).isUnavoidable (isUnavoidable_ziminWord _)⟩

/-- **Zimin's Theorem** ([Zimin1984, Theorem 1]; [Sapir2014, Theorem 2.5.14]): a pattern
`w : List A` with `k = w.toFinset.card` distinct occurring letters is unavoidable if and only if
the `k`-th canonical Zimin word `ziminWord w.toFinset.card` reflects `w`.

For the empty pattern `w = []`, `w.toFinset.card = 0` and `ziminWord 0 = []`, so both sides hold
trivially; reflection (`Reflects`) uses a non-erasing substitution on letters occurring in `w` and
contiguous factor containment. -/
theorem isUnavoidable_iff_reflects_ziminWord [DecidableEq A] {w : List A} :
    IsUnavoidable w ↔ Reflects (ziminWord w.toFinset.card) w :=
  isUnavoidable_iff_isFreeSetReducible.trans isFreeSetReducible_iff_reflects_ziminWord

/-- Deleting a free set reflects unavoidability backwards: if `X` is a free set for `w` and
`deleteLetters X w` is unavoidable, then `w` is unavoidable. -/
theorem IsFreeSet.isUnavoidable_of_deleteLetters {w : List A} {X : Set A} (hX : IsFreeSet w X)
    (hdel : IsUnavoidable (deleteLetters X w)) : IsUnavoidable w :=
  isUnavoidable_iff_isFreeSetReducible.mpr
    (IsFreeSetReducible.delete_freeSet hX (isUnavoidable_iff_isFreeSetReducible.mp hdel))

/-- Deleting a free letter reflects unavoidability backwards: if
`x` is a free letter for `w` and `deleteLetter x w` is unavoidable, then `w` is unavoidable.
-/
theorem IsFreeLetter.isUnavoidable_of_deleteLetter {w : List A} {x : A} (hx : IsFreeLetter w x)
    (hdel : IsUnavoidable (deleteLetter x w)) : IsUnavoidable w := by
  rw [deleteLetter_eq_deleteLetters] at hdel
  exact ((isFreeLetter_iff_singleton_isFreeSet.mp hx).2).isUnavoidable_of_deleteLetters hdel

private theorem isFreeSet_identifyLetters_of_mem {w : List A} {X : Set A} (hX : IsFreeSet w X)
    {x y : A} (hx : x ∈ X) (hy : y ∈ X) :
    IsFreeSet (identifyLetters x y w) X := by
  classical
  let f : A → A := fun a ↦ if a = x then y else a
  have hf_eq : identifyLetters x y w = w.map f := identifyLetters_eq_map x y w
  have hfX : ∀ a : A, f a ∈ X ↔ a ∈ X := by
    intro a
    by_cases hax : a = x
    · subst hax; simp [f, hx, hy]
    · simp [f, hax]
  have hf_id : ∀ a c : A, c ∉ X → f a = c → a = c := by
    intro a c hcX hfac
    by_cases hax : a = x
    · subst hax
      simp only [f, ↓reduceIte] at hfac
      subst hfac
      exact absurd hy hcX
    · simpa [f, hax] using hfac
  have hpair_lift : ∀ u' v' : A, [u', v'] <:+: w.map f →
      ∃ u v : A, f u = u' ∧ f v = v' ∧ [u, v] <:+: w := by
    intro u' v' h
    obtain ⟨l, hl, hmap⟩ := List.infix_map_iff.mp h
    rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨_, _⟩⟩⟩ <;>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
        and_true] at hmap
    exact ⟨u, v, hmap.1.symm, hmap.2.symm, hl⟩
  rw [hf_eq, isFreeSet_iff]
  intro x₀ hx₀ z_end hz_end hchain
  rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b', hxb', hb'z⟩
  have hinv : ∀ u' : A, Relation.ReflTransGen (SameRightNeighbor (w.map f)) x₀ u' →
      u' ∈ X ∨ (u' ∉ X ∧ ∃ x₁ ∈ X, Relation.ReflTransGen (SameRightNeighbor w) x₁ u') := by
    intro u' hu'
    induction hu' with
    | refl => exact Or.inl hx₀
    | @tail u₁' u₂' _ hstep ihu =>
      by_cases hu₂X : u₂' ∈ X
      · exact Or.inl hu₂X
      · rcases sameRightNeighbor_iff.mp hstep with ⟨c', hu₁c', hu₂c'⟩
        obtain ⟨u₁, c₁, hfu₁, hfc₁, hu₁c_w⟩ := hpair_lift u₁' c' hu₁c'
        obtain ⟨u₂, c₂, hfu₂, hfc₂, hu₂c_w⟩ := hpair_lift u₂' c' hu₂c'
        by_cases hc'X : c' ∈ X
        · have hc₁X : c₁ ∈ X := (hfX c₁).mp (hfc₁.trans (Eq.refl c') ▸ hc'X)
          rcases ihu with hu₁'X | ⟨hu₁'nX, x₁, hx₁X, hpath⟩
          · have hu₁X : u₁ ∈ X := (hfX u₁).mp (hfu₁ ▸ hu₁'X)
            exact False.elim ((isFreeSet_iff.mp hX) u₁ hu₁X c₁ hc₁X
              (hasAlternatingChain_of_pair_infix hu₁c_w))
          · have hu₁_eq : u₁ = u₁' := hf_id u₁ u₁' hu₁'nX hfu₁
            subst hu₁_eq
            exact absurd (hasAlternatingChain_iff_reflTransGen.mpr ⟨u₁, hpath, hu₁c_w⟩)
              ((isFreeSet_iff.mp hX) x₁ hx₁X c₁ hc₁X)
        · have hc₁_eq : c₁ = c' := hf_id c₁ c' hc'X hfc₁
          have hc₂_eq : c₂ = c' := hf_id c₂ c' hc'X hfc₂
          have hu₂_eq : u₂ = u₂' := hf_id u₂ u₂' hu₂X hfu₂
          rw [hc₁_eq] at hu₁c_w
          rw [hc₂_eq, hu₂_eq] at hu₂c_w
          rcases ihu with hu₁'X | ⟨hu₁'nX, x₁, hx₁X, hpath⟩
          · have hu₁X : u₁ ∈ X := (hfX u₁).mp (hfu₁ ▸ hu₁'X)
            exact Or.inr ⟨hu₂X, u₁, hu₁X,
              Relation.ReflTransGen.single (sameRightNeighbor_iff.mpr ⟨c', hu₁c_w, hu₂c_w⟩)⟩
          · have hu₁_eq : u₁ = u₁' := hf_id u₁ u₁' hu₁'nX hfu₁
            rw [hu₁_eq] at hu₁c_w
            exact Or.inr ⟨hu₂X, x₁, hx₁X,
              hpath.tail (sameRightNeighbor_iff.mpr ⟨c', hu₁c_w, hu₂c_w⟩)⟩
  obtain ⟨b₀, z₀, hfb₀, hfz₀, hbz_w⟩ := hpair_lift b' z_end hb'z
  have hz₀X : z₀ ∈ X := (hfX z₀).mp (hfz₀ ▸ hz_end)
  rcases hinv b' hxb' with hb'X | ⟨hb'nX, x₁, hx₁X, hpath⟩
  · have hb₀X : b₀ ∈ X := (hfX b₀).mp (hfb₀ ▸ hb'X)
    exact (isFreeSet_iff.mp hX) b₀ hb₀X z₀ hz₀X (hasAlternatingChain_of_pair_infix hbz_w)
  · have hb₀_eq : b₀ = b' := hf_id b₀ b' hb'nX hfb₀
    subst hb₀_eq
    exact (isFreeSet_iff.mp hX) x₁ hx₁X z₀ hz₀X
      (hasAlternatingChain_iff_reflTransGen.mpr ⟨b₀, hpath, hbz_w⟩)

private theorem isBEMReducible_of_freeSet_cover :
    ∀ (L : List A) {w : List A} {X : Set A},
      IsFreeSet w X → (∀ a ∈ w, a ∈ X → a ∈ L) →
      IsBEMReducible (deleteLetters X w) → IsBEMReducible w
  | [], w, X, _, hcov, hred => by
    have heq : deleteLetters X w = w :=
      deleteLetters_eq_self (fun a haw haX ↦ (List.not_mem_nil (hcov a haw haX)).elim)
    rwa [heq] at hred
  | x :: ls, w, X, hX, hcov, hred => by
    classical
    by_cases hxw : x ∈ w ∧ x ∈ X
    · rcases hxw with ⟨hx_in_w, hx_in_X⟩
      by_cases hex : ∃ y ∈ w, y ∈ X ∧ y ≠ x
      · rcases hex with ⟨y, hy_in_w, hy_in_X, hyx⟩
        let w' := identifyLetters x y w
        have hdel_aux : ∀ u : List A, deleteLetters X (identifyLetters x y u) =
            deleteLetters X u := by
          intro u
          induction u with
          | nil => simp
          | cons a as iha =>
            by_cases hax : a = x
            · subst hax
              rw [identifyLetters_cons_eq, deleteLetters_cons_of_mem hy_in_X,
                deleteLetters_cons_of_mem hx_in_X, iha]
            · rw [identifyLetters_cons_ne hax]
              by_cases haX : a ∈ X
              · rw [deleteLetters_cons_of_mem haX, deleteLetters_cons_of_mem haX, iha]
              · rw [deleteLetters_cons_of_not_mem haX, deleteLetters_cons_of_not_mem haX, iha]
        have hdel_eq : deleteLetters X w' = deleteLetters X w := hdel_aux w
        have hcov' : ∀ a ∈ w', a ∈ X → a ∈ ls := by
          intro a haw' haX
          dsimp only [w'] at haw'
          rw [identifyLetters_eq_map] at haw'
          rcases List.mem_map.mp haw' with ⟨b, hbw, rfl⟩
          by_cases hbx : b = x
          · subst hbx
            simp only [↓reduceIte]
            have hyl := hcov y hy_in_w hy_in_X
            rcases List.mem_cons.mp hyl with rfl | hyls
            · exact absurd rfl hyx
            · exact hyls
          · simp only [hbx, ↓reduceIte] at haX ⊢
            have hbl := hcov b hbw haX
            rcases List.mem_cons.mp hbl with rfl | hbls
            · exact absurd rfl hbx
            · exact hbls
        have hX' : IsFreeSet w' X := isFreeSet_identifyLetters_of_mem hX hx_in_X hy_in_X
        rw [← hdel_eq] at hred
        exact IsBEMReducible.identify_letters hx_in_w hy_in_w hyx.symm
          (isBEMReducible_of_freeSet_cover ls hX' hcov' hred)
      · push Not at hex
        have hdel_single : deleteLetters X w = deleteLetter x w := by
          have haux : ∀ u : List A, (∀ a ∈ u, a ∈ w) →
              deleteLetters X u = deleteLetter x u := by
            intro u hu
            induction u with
            | nil => simp
            | cons a as iha =>
              by_cases haX : a ∈ X
              · have hax : a = x := hex a (hu a (by simp)) haX
                subst hax
                rw [deleteLetters_cons_of_mem hx_in_X, deleteLetter_cons_eq,
                  iha (fun b hb ↦ hu b (by simp [hb]))]
              · have hax : a ≠ x := fun h ↦ haX (h ▸ hx_in_X)
                rw [deleteLetters_cons_of_not_mem haX, deleteLetter_cons_ne hax,
                  iha (fun b hb ↦ hu b (by simp [hb]))]
          exact haux w (fun _ ha ↦ ha)
        rw [hdel_single] at hred
        exact IsBEMReducible.delete_freeLetter (hX.isFreeLetter hx_in_X hx_in_w) hred
    · have hcov_ls : ∀ a ∈ w, a ∈ X → a ∈ ls := by
        intro a haw haX
        rcases List.mem_cons.mp (hcov a haw haX) with rfl | hals
        · exact absurd ⟨haw, haX⟩ hxw
        · exact hals
      exact isBEMReducible_of_freeSet_cover ls hX hcov_ls hred

/-- **Bean–Ehrenfeucht–McNulty Theorem** ([BeanEhrenfeuchtMcNulty1979, Theorem 3.22, pp. 284–285]):
a pattern `w : List A` is unavoidable if and only if `w` reduces to `[]` by iteratively deleting a
free letter or identifying two distinct letters occurring in `w`.

Here `IsBEMReducible` terminates at the empty word `[]` (including the empty pattern) rather than
at a word of length `1` as in [BeanEhrenfeuchtMcNulty1979, Theorem 3.22]; for nonempty words the
two stopping conventions are equivalent by one final free-letter deletion of the singleton.
Pattern avoidance (`IsUnavoidable`) uses non-erasing substitutions on occurring letters and
contiguous factor containment. -/
theorem isUnavoidable_iff_isBEMReducible {w : List A} :
    IsUnavoidable w ↔ IsBEMReducible w := by
  constructor
  · intro hw
    have hfs := isUnavoidable_iff_isFreeSetReducible.mp hw
    clear hw
    induction hfs with
    | nil => exact IsBEMReducible.nil
    | @delete_freeSet u X hX _ ih =>
      exact isBEMReducible_of_freeSet_cover u hX (fun a hau _ ↦ hau) ih
  · intro hbem
    induction hbem with
    | nil => exact isUnavoidable_nil
    | delete_freeLetter hx _ ih => exact hx.isUnavoidable_of_deleteLetter ih
    | identify_letters _ _ _ _ ih => exact (reflects_identifyLetters _ _ _).isUnavoidable ih

/-- Every nonempty unavoidable pattern has at least one free letter. -/
theorem IsUnavoidable.exists_isFreeLetter {w : List A} (hw : IsUnavoidable w) (hne : w ≠ []) :
    ∃ x : A, IsFreeLetter w x := by
  have hfs := isUnavoidable_iff_isFreeSetReducible.mp hw
  clear hw
  induction hfs with
  | nil => exact absurd rfl hne
  | @delete_freeSet u X hX _ ih =>
    by_cases hex : ∃ x ∈ u, x ∈ X
    · rcases hex with ⟨x, hxu, hxX⟩
      exact ⟨x, hX.isFreeLetter hxX hxu⟩
    · push Not at hex
      have heq : deleteLetters X u = u := deleteLetters_eq_self hex
      rw [heq] at ih
      exact ih hne

/-- Every unavoidable pattern `w : List A` whose letters belong to a finite set `s : Finset A` has
length at most `2 ^ s.card - 1` (matching [BeanEhrenfeuchtMcNulty1979, Theorem 3.13, p. 280]). -/
theorem IsUnavoidable.length_le_two_pow_card_sub_one {w : List A} (hw : IsUnavoidable w)
    (s : Finset A) (hs : ∀ a ∈ w, a ∈ s) : w.length ≤ 2 ^ s.card - 1 := by
  simpa only [length_ziminWord] using
    ((isUnavoidable_iff_isFreeSetReducible.mp hw).reflects_ziminWord_of_subset s hs).length_le

/-- Over a `[Fintype A]` alphabet, every unavoidable pattern `w : List A` has length at most
`2 ^ Fintype.card A - 1`. -/
theorem IsUnavoidable.length_le_two_pow_fintypeCard_sub_one [Fintype A] {w : List A}
    (hw : IsUnavoidable w) : w.length ≤ 2 ^ Fintype.card A - 1 :=
  hw.length_le_two_pow_card_sub_one Finset.univ (fun a _ ↦ Finset.mem_univ a)

end AffineDesubstitution

end Cslib.Word
