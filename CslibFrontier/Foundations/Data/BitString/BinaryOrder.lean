/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Order.PiLex
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Fin.ResidueCount
import CslibFrontier.Foundations.Data.List.OfFnPositions

/-!
# Numeric order on most-significant-first bit strings

Reversing the coordinates of `BitString.equivFin` puts the most significant bit first, so
lexicographic comparison agrees with numeric comparison on values that fit the width.

Likewise, `card_filter_binaryValue_mod_eq` counts words with a given remainder by counting
integers in the interval represented by the words.
-/

public section

namespace Cslib.BitString

open scoped Finset

/-- Write the `w`-bit representation of `x` with its most significant bit at index zero.
The coordinates reverse `equivFin`, so for `x < 2 ^ w` this has the same bits as
`binaryWord w x`. For `x ≥ 2 ^ w`, the value is clamped to `2 ^ w - 1` (all ones). -/
def highBits (w x : ℕ) : BitString w :=
  (equivFin w).symm ⟨min x (2 ^ w - 1), (min_le_right _ _).trans_lt
    (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)⟩ ∘ Fin.rev

/-- An in-range input has its binary digits in reverse coordinate order. -/
theorem highBits_apply_testBit {w x : ℕ} (hx : x < 2 ^ w) (i : Fin w) :
    highBits w x i = x.testBit i.rev := by
  unfold highBits
  rw [Function.comp_apply, equivFin_symm_apply]
  have h : x ≤ 2 ^ w - 1 := by omega
  rw [Fin.val_mk, min_eq_left h]

/-- Reading the unsigned value of a word back most significant bit first reverses its bits. -/
theorem highBits_equivFin {w : ℕ} (x : BitString w) :
    highBits w (equivFin w x) = x ∘ Fin.rev := by
  funext j
  rw [highBits_apply_testBit (equivFin w x).isLt, ← equivFin_symm_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Read most significant bit first, `highBits w x` has value `x` clamped to `2 ^ w - 1`. -/
theorem binaryValue_ofFn_highBits (w x : ℕ) :
    binaryValue (List.ofFn (highBits w x)) = min x (2 ^ w - 1) := by
  unfold highBits
  change binaryValue (List.ofFn fun i => (equivFin w).symm ⟨min x (2 ^ w - 1), _⟩ i.rev) = _
  rw [← Cslib.ForMathlib.List.reverse_ofFn, binaryValue_reverse_ofFn, Equiv.apply_symm_apply]

/-- Within the indicated width, numeric order agrees with lexicographic order on the words. -/
theorem strictMono_highBits (w : ℕ) :
    StrictMono (fun i : Fin (2 ^ w) => toLex (highBits w i.val)) := by
  intro i j hij
  have hlt : i.val < j.val := hij
  have h := (binaryValue_lt_iff_lt (x := List.ofFn (highBits w i))
    (y := List.ofFn (highBits w j)) (by simp)).mp
      (by simpa only [binaryValue_ofFn_highBits, min_eq_left (Nat.le_sub_one_of_lt i.isLt),
        min_eq_left (Nat.le_sub_one_of_lt j.isLt)] using hlt)
  rcases List.lt_iff_exists.mp h with ⟨_, hlen⟩ | ⟨p, hi, _, heq, hp⟩
  · simp at hlen
  · exact ⟨⟨p, by simpa using hi⟩, fun q hq => by simpa using heq q hq, by simpa using hp⟩

/-- For words fitting in the chosen width, the big-endian representation reflects equality. -/
theorem highBits_eq_iff {w u v : ℕ} (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    highBits w u = highBits w v ↔ u = v :=
  ⟨fun h => congrArg Fin.val ((strictMono_highBits w).injective
    (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) (congrArg toLex h)), fun h => h ▸ rfl⟩

/-- Reading a `w`-bit word most significant bit first and taking its remainder modulo `m` gives
each residue one word per complete block of `m`, and one more in the final partial block. -/
theorem card_filter_binaryValue_mod_eq {w m i : ℕ} (hi : i < m) :
    #{r : BitString w | binaryValue (List.ofFn r) % m = i} =
      2 ^ w / m + if i < 2 ^ w % m then 1 else 0 := by
  rw [← ForMathlib.Fin.card_filter_mod_eq (n := 2 ^ w) hi]
  symm
  let e := (equivFin w).symm.trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool))
  refine Finset.card_equiv e fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have he : e x = highBits w x.val := by
    funext j
    exact (equivFin_symm_apply x j.rev).trans (highBits_apply_testBit x.isLt j).symm
  rw [he, binaryValue_ofFn_highBits, min_eq_left (Nat.le_sub_one_of_lt x.isLt)]

end Cslib.BitString
