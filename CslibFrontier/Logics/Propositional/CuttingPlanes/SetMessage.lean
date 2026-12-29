/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.HelperGraph
public import CslibFrontier.Logics.Propositional.CuttingPlanes.RankTransfer
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Copying the rank of an unordered vertex set

A single link per binary digit suffices. Both private computations interpret
the common code as a fixed-weight set, reducing out-of-range words modulo
the number of sets. At the minimal bit length one subtraction suffices.
`set_edge_equal` derives agreement of the induced edge bits by cutting
planes without enumerating the possible messages.
-/

namespace Cslib.Logic.PL.CuttingPlanes.Local
open BitString BitString.Graph Circuits Circuits.Clique Finset
noncomputable section

variable {n k c : ℕ}

/-- The fixed-weight messages of length n. -/
public abbrev KSet (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- Binary length needed for the rank. -/
@[expose] public def digits (n k : ℕ) := Nat.clog 2 (n.choose k)

/-- The binary encoding of a set. -/
@[expose] public def encode (S : KSet n k) : BitString (digits n k) :=
  BitString.indexBits (subsetEquiv n k S)

/-- All input words, including unused codes, decode to sets of the right size. -/
@[expose] public def decode (hk : k ≤ n) (w : BitString (digits n k)) : KSet n k :=
  (subsetEquiv n k).symm ⟨(BitString.equivFin _ w).val % n.choose k,
    Nat.mod_lt _ (Nat.choose_pos hk)⟩

@[simp] public theorem decode_encode (hk : k ≤ n) (S : KSet n k) :
    decode hk (encode S) = S := by
  have rank : (BitString.equivFin _ (encode S)).val = (subsetEquiv n k S).val :=
    congrArg Fin.val ((BitString.equivFin _).apply_symm_apply _)
  apply (subsetEquiv n k).injective
  simp only [decode, Equiv.apply_symm_apply, rank]
  exact Fin.ext (Nat.mod_eq_of_lt (subsetEquiv n k S).isLt)

-- Three vertices have three two-sets but four two-bit words. The unused
-- word `3` wraps around and decodes to the set of rank `0`.
private example : subsetEquiv 3 2 (decode (by decide)
    ((BitString.equivFin (digits 3 2)).symm ⟨3, by unfold digits; decide⟩)) = ⟨0, by decide⟩ := by
  simp [decode]

private theorem reduce_once {b : ℕ} (hb : 0 < b) (w : BitString (Nat.clog 2 b)) :
    ((BitString.equivFin _ w).val : ℤ) - b * (decide (b ≤ (BitString.equivFin _ w).val)).toInt =
      ((BitString.equivFin _ w).val % b : ℕ) := by
  have := (BitString.equivFin _ w).isLt.trans_le
    (Nat.pow_clog_le_mul (by decide : 1 < 2) hb.ne')
  by_cases h : b ≤ (BitString.equivFin _ w).val
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp [h, Int.ofNat_sub h]
  · simp [h, Nat.mod_eq_of_lt (lt_of_not_ge h)]

variable (D : Pick n k → KSet n k)

private theorem rank_equal (hk : k ≤ n) (c : ℕ) :
    Equal (system c (encode ∘ D)) sample (2 * (3 + digits n k * 5) + 9)
      (fun q => (rankCombination (indicatorList (D q).val) : ℤ))
      (fun y : Side n c (digits n k) =>
        (rankCombination (indicatorList (decode hk y.word).val) : ℤ)) := by
  let send := encode ∘ D
  have h := message_equal c send
  have ok := complete c send
  have cmp := h.test ok (n.choose k)
    (fun q => decide (n.choose k ≤ (BitString.equivFin _ (send q)).val))
    (fun y => decide (n.choose k ≤ (BitString.equivFin _ y.word).val)) (by simp) (by simp)
  have reduce := h.sub (cmp.scale ok (n.choose k))
  have eq (w : BitString (digits n k)) : (BitString.equivFin _ w).val % n.choose k =
      rankCombination (indicatorList (decode hk w).val) := by
    rw [indicatorList, ← val_subsetEquiv (decode hk w), decode, Equiv.apply_symm_apply]
  have red (w : BitString (digits n k)) :
      ((BitString.equivFin _ w).val : ℤ) - n.choose k *
        (decide (n.choose k ≤ (BitString.equivFin _ w).val)).toInt =
      (rankCombination (indicatorList (decode hk w).val) : ℤ) :=
    (reduce_once (Nat.choose_pos hk) w).trans (congrArg Nat.cast (eq w))
  simp only [red] at reduce
  simpa only [send, Function.comp_apply, decode_encode] using
    (reduce.mono (by omega : _ ≤ 2 * (3 + digits n k * 5) + 9))

/-- Number of lines allowed for a single membership comparison. -/
@[expose] public def bitCost (n k : ℕ) := 6 + 2 * (2 * (3 + digits n k * 5) + 9) + readCost n

private theorem bit_equal (hk : k ≤ n) (c : ℕ) (i : Fin n) :
    Equal (system c (encode ∘ D)) sample (bitCost n k)
      (fun q => (decide (i ∈ (D q).val)).toInt)
      (fun y : Side n c (digits n k) => (decide (i ∈ (decode hk y.word).val)).toInt) := by
  have ok := complete c (encode ∘ D)
  let x := fun q => indicatorList (D q).val
  let y := fun z : Side n c (digits n k) => indicatorList (decode hk z.word).val
  have eq : Equal (system c (encode ∘ D)) sample 3 (fun q => ((x q).count true : ℤ))
      (fun z => ((y z).count true : ℤ)) := by
    have card (u : KSet n k) : #u.val = k := u.property
    simp only [Equal, x, y, count_true_indicatorList, card, sub_self]
    exact ⟨Fact.zero ok, Fact.zero ok⟩
  have rank := rank_equal D hk c
  let r := 2 * (3 + digits n k * 5) + 9
  have sol := eq.save (t := r + (r + readCost n))
    (j := fun a => ((x a)[i.val]?.getD false).toInt)
    (k := fun b => ((y b)[i.val]?.getD false).toInt) (by
      intro Δ sub wt
      apply (rank.weaken sub).save
      intro Θ inc rk
      exact rank_read (ok.mono (sub.trans inc)) x y (by simp [x]) (by simp [y])
        (wt.weaken inc) rk i)
  have mem (S : Finset (Fin n)) :
      (indicatorList S)[i.val]?.getD false = decide (i ∈ S) := by
    rw [← List.getD_eq_getElem?_getD, getD_indicatorList]
  simp only [x, y, mem] at sol
  exact sol.mono (by
    unfold bitCost r
    omega)

/-- Both sides agree on any requested edge of the encoded complete graph. -/
public theorem set_edge_equal (hk : k ≤ n) (c : ℕ) (e : Fin (edgeCount n)) :
    Equal (system c (encode ∘ D)) sample (2 * bitCost n k + 6)
      (fun q => (ofFinset (D q).val e).toInt)
      (fun y : Side n c (digits n k) => (ofFinset (decode hk y.word).val e).toInt) := by
  let E := (edgeEquiv n).symm e
  obtain ⟨i, j, _, ends⟩ := card_eq_two.mp (Sym2.card_toFinset_of_not_isDiag E.val E.property)
  have both (S : Finset (Fin n)) :
      ofFinset S e = true ↔ 2 ≤ (decide (i ∈ S)).toInt + (decide (j ∈ S)).toInt := by
    rw [← (edgeEquiv n).apply_symm_apply e, ofFinset_edgeEquiv, decide_eq_true_iff]
    change E.val.toFinset ⊆ S ↔ _
    rw [ends]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [insert_subset_iff, hi, hj]
  have sum := (bit_equal D hk c i).add (bit_equal D hk c j)
  exact (sum.test (complete c (encode ∘ D)) 2 (fun q => ofFinset (D q).val e)
    (fun y => ofFinset (decode hk y.word).val e) (fun _ => both _) (fun _ => both _)).mono
    (by omega)

end
end Cslib.Logic.PL.CuttingPlanes.Local
