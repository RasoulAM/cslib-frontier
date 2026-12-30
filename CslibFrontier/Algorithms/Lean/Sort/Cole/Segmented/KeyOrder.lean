/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Positions
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Segmented.Blocks
public import Mathlib.Data.Set.Card

/-!
# Stable order in a packed segment

The predecessor detects duplicate payloads. The rank in an initial payload
class counts smaller slot numbers, and the first and next links give cyclic
successors on any retained prefix.
-/

public section

namespace Cslib.Algorithms.Cole.Segmented.Segments

open Links Finset

variable {D R i j x : ℕ} {f g v : ℕ → ℕ}

/-- The sortable key at a slot. -/
@[expose] def code (D R : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ := encode D R (v i) i

/-- The root list as a set, independent of how the segment was laid out. -/
def keys (D R : ℕ) (g v : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  ((range D).filter fun j => g j = g i).image (code D R v)

theorem mem_keys : x ∈ keys D R g v i ↔ ∃ j < D, g j = g i ∧ code D R v j = x := by
  simp [keys, and_assoc]

theorem keys_eq (H : Segments D R f g) (v : ℕ → ℕ) (hi : i < D) :
    (H.layout v).all R ((H.layout v).node R i) = keys D R g v i := by
  ext x
  rw [Layout.keys_root _ hi, mem_keys]
  rfl

theorem keys_same (eq : g j = g i) : keys D R g v j = keys D R g v i := by rw [keys, eq, keys]

theorem mem_code (hi : i < D) : code D R v i ∈ keys D R g v i :=
  mem_keys.2 ⟨i, hi, rfl, rfl⟩

theorem code_pos (hi : i < D) : 0 < code D R v i := by
  have h := Nat.mul_pos ((Nat.two_pow_pos R).trans_le (Nat.le_add_right _ (v i)))
    (Nat.zero_lt_of_lt hi)
  exact h.trans_le (Nat.le_add_right _ _)

theorem slot (hx : x ∈ keys D R g v i) :
    x % D < D ∧ g (x % D) = g i ∧ code D R v (x % D) = x := by
  obtain ⟨j, hj, he, rfl⟩ := mem_keys.1 hx
  rw [show code D R v j % D = j from encode_mod hj _ _]
  exact ⟨hj, he, rfl⟩

theorem nonzero (hx : x ∈ keys D R g v i) : x ≠ 0 := by
  obtain ⟨j, hj, _, rfl⟩ := mem_keys.1 hx
  exact (code_pos hj).ne'

theorem code_lt (hi : i < D) (hj : j < D) :
    code D R v i < code D R v j ↔ v i < v j ∨ v i = v j ∧ i < j := encode_lt hi hj ..

/-- Key immediately preceding a slot, or zero. -/
@[expose] def before (D R : ℕ) (g v : ℕ → ℕ) (i : ℕ) : ℕ :=
  prev (keys D R g v i) (code D R v i)

/-- First key at the root. -/
@[expose] def head (D R : ℕ) (g v : ℕ → ℕ) (i : ℕ) : ℕ := next (keys D R g v i) 0

/-- Next key at the root, or zero. -/
@[expose] def after (D R : ℕ) (g v : ℕ → ℕ) (i : ℕ) : ℕ :=
  next (keys D R g v i) (code D R v i)

/-- Position counting up from zero. -/
@[expose] def ordinal (D R : ℕ) (g v : ℕ → ℕ) (i : ℕ) : ℕ :=
  (keys D R g v i).orderedRank (code D R v i)

theorem ordinal_lt (hi : i < D) : ordinal D R g v i < D :=
  (Cslib.ForMathlib.Finset.orderedRank_lt_card (mem_code hi)).trans_le
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _)))

theorem head_pos (hi : i < D) : 0 < head D R g v i :=
  (next_bound (mem_code hi) (code_pos hi)).1

theorem ordinal_eq (hi : i < D) :
    let j := head D R g v i % D
    ordinal D R g v i =
      count (keys D R g v j) (code D R v j) - count (keys D R g v i) (code D R v i) := by
  have hm := (next_mem (head_pos (R := R) (g := g) (v := v) hi).ne').1
  obtain ⟨_, hg, he⟩ := slot hm
  dsimp only
  rw [head, keys_same hg, he, count, ite_eq_left hm, count, ite_eq_left (mem_code hi), remaining,
    remaining, rank_next (head_pos hi).ne']
  have eq : (keys D R g v i).orderedRank 1 = 0 := by
    rw [orderedRank, filter_false_of_mem (fun x hx => Nat.not_lt.2
      (Nat.one_le_of_lt (Nat.pos_of_ne_zero (nonzero hx)))), card_empty]
  rw [eq, Nat.sub_zero, Nat.sub_sub_self (orderedRank_le_card ..)]
  rfl

/-- An adjacent comparison detects every slot other than the first of its class. -/
theorem duplicate (hi : i < D) :
    before D R g v i ≠ 0 ∧ v (before D R g v i % D) = v i ↔
      ∃ j < D, g j = g i ∧ v j = v i ∧ j < i := by
  let y := before D R g v i
  have le : y ≤ code D R v i - 1 := cut_le _ _
  have lt : y < code D R v i := by have := code_pos (R := R) (v := v) hi; omega
  constructor
  · rintro ⟨hy, eq⟩
    obtain ⟨hj, hg, he⟩ := slot (cut_mem hy)
    have lt := lt_of_eq_of_lt he lt
    exact ⟨_, hj, hg, eq, ((code_lt hj hi).1 lt).resolve_left eq.not_lt |>.2⟩
  · rintro ⟨j, hj, hg, eq, hji⟩
    have small := (code_lt (R := R) hj hi).2 (Or.inr ⟨eq, hji⟩)
    have mem : code D R v j ∈ keys D R g v i := mem_keys.2 ⟨_, hj, hg, rfl⟩
    have low : code D R v j ≤ y := le_cut mem (Nat.le_sub_one_of_lt small)
    have nz : y ≠ 0 := (lt_of_lt_of_le (code_pos hj) low).ne'
    obtain ⟨hk, _, he⟩ := slot (cut_mem nz)
    have l := (code_lt hk hi).1 (lt_of_eq_of_lt he lt)
    have u := mt (code_lt (R := R) hk hj).2 (not_lt_of_ge (low.trans_eq he.symm))
    exact ⟨nz, le_antisymm (l.elim (·.le) (·.1.le))
      (by rw [← eq]; exact le_of_not_gt fun h => u (Or.inl h))⟩

/-- In the initial class, rank counts the earlier slots of that class. -/
theorem ordinal_zero (hi : i < D) (hv : v i = 0) :
    ordinal D R g v i =
      {j : Fin D | g j = g i ∧ v j = 0 ∧ j.val < i}.ncard := by
  let B := (keys D R g v i).filter (· < code D R v i)
  change B.card = _
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun (j : Fin D) _ => code D R v j)
  · rintro j ⟨hg, hvj, lt⟩
    exact mem_filter.2 ⟨mem_keys.2 ⟨_, j.isLt, hg, rfl⟩,
      (code_lt j.isLt hi).2 (Or.inr ⟨hvj.trans hv.symm, lt⟩)⟩
  · intro a b _ _ eq
    have he := congrArg (· % D) eq
    exact Fin.ext ((encode_mod a.isLt R (v a)).symm.trans
      (he.trans (encode_mod b.isLt R (v b))))
  · intro y hy
    obtain ⟨hm, lt⟩ := mem_filter.1 hy
    obtain ⟨j, hj, hg, rfl⟩ := mem_keys.1 hm
    obtain ⟨hvj, hji⟩ := ((code_lt hj hi).1 lt).resolve_left (by rw [hv]; omega)
    exact ⟨⟨j, hj⟩, ⟨hg, hvj.trans hv, hji⟩, rfl⟩

theorem ordinal_mono (hg : g j = g i) (hv : v j = v i) (le : j ≤ i) :
    ordinal D R g v j ≤ ordinal D R g v i := by
  rw [ordinal, ordinal, keys_same hg, code, code, hv]
  exact orderedRank_mono _ (Nat.add_le_add_left le _)

/-- A selected prefix of the initial class, within each segment. -/
@[expose] def Prefix (D : ℕ) (g v : ℕ → ℕ) (keep : ℕ → Prop) : Prop :=
  ∀ i < D, keep i → v i = 0 ∧ ∀ j < D, g j = g i → v j = 0 → j < i → keep j

/-- The next selected slot, or the sentinel if the next key is absent or unselected. -/
@[expose] def higher (D R : ℕ) (g v : ℕ → ℕ) (keep : ℕ → Prop) [DecidablePred keep]
    (i : ℕ) : ℕ :=
  if after D R g v i ≠ 0 ∧ keep (after D R g v i % D) then after D R g v i % D else D

variable {keep : ℕ → Prop} [DecidablePred keep]

private theorem initial_le (hi : i < D) (hx : x ∈ keys D R g v i) (zero : v i = 0)
    (le : x ≤ code D R v i) : v (x % D) = 0 ∧ x % D ≤ i := by
  rcases le.eq_or_lt with rfl | lt
  · simpa only [code, encode_mod hi] using And.intro zero (le_refl i)
  obtain ⟨hj, _, he⟩ := slot hx
  obtain ⟨eq, ht⟩ := ((code_lt hj hi).1 (he.trans_lt lt)).resolve_left (by omega)
  exact ⟨eq.trans zero, ht.le⟩

theorem Prefix.head_least (H : Prefix D g v keep) (hi : i < D) (hp : keep i) :
    IsLeast ((fun j => if keep j then j else D) '' {j | j < D ∧ g j = g i})
      (head D R g v i % D) := by
  have hn := next_bound (mem_code (g := g) (v := v) (R := R) hi) (code_pos hi)
  have hm := (next_mem hn.1.ne').1
  obtain ⟨hj, hg, _⟩ := slot hm
  obtain ⟨zero, le⟩ := initial_le hi hm (H i hi hp).1 hn.2
  have selected : keep (head D R g v i % D) :=
    le.eq_or_lt.elim (fun he => by rwa [head, he]) ((H i hi hp).2 _ hj hg zero)
  refine ⟨⟨_, ⟨hj, hg⟩, ite_eq_left selected⟩, ?_⟩
  rintro _ ⟨k, ⟨hk, he⟩, rfl⟩
  dsimp only
  split
  · rename_i h
    have mem := (mem_code (R := R) (v := v) (g := g) hk)
    rw [keys_same he] at mem
    have lb := (next_bound mem (code_pos hk)).2
    have hm' : head D R g v i ∈ keys D R g v k := by rw [keys_same he]; exact hm
    exact (initial_le hk hm' (H k hk h).1 lb).2
  exact hj.le

omit [DecidablePred keep] in
private theorem Prefix.exists_next (H : Prefix D g v keep) (hi : i < D) (hp : keep i)
    (hj : j < D) (hg : g j = g i) (hlt : i < j) (hq : keep j) :
    after D R g v i ≠ 0 ∧ keep (after D R g v i % D) ∧ after D R g v i % D ≤ j := by
  have hv := (H i hi hp).1.trans (H j hj hq).1.symm
  have mem : code D R v j ∈ keys D R g v i := mem_keys.2 ⟨_, hj, hg, rfl⟩
  obtain ⟨lt, le⟩ := next_bound mem ((code_lt hi hj).2 (Or.inr ⟨hv, hlt⟩))
  have ne := (Nat.zero_lt_of_lt lt).ne'
  have hm := (next_mem ne).1
  obtain ⟨hk, he, _⟩ := slot hm
  have hm' : after D R g v i ∈ keys D R g v j := by rw [keys_same hg]; exact hm
  obtain ⟨zero, lb⟩ := initial_le hj hm' (H j hj hq).1 le
  refine ⟨ne, ?_, lb⟩
  rcases lb.eq_or_lt with eq | less
  · rwa [eq]
  exact (H j hj hq).2 _ hk (he.trans hg.symm) zero less

theorem Prefix.higher_least (H : Prefix D g v keep) (hi : i < D) (hp : keep i) :
    IsLeast ((fun j => if i < j ∧ keep j then j else D) '' {j | j < D ∧ g j = g i})
      (higher D R g v keep i) := by
  constructor
  · unfold higher
    split
    · rename_i sel
      obtain ⟨hm, lt⟩ := next_mem sel.1
      obtain ⟨hj, hg, he⟩ := slot hm
      have hv := (H i hi hp).1.trans (H _ hj sel.2).1.symm
      have above := ((code_lt hi hj).1 (lt.trans_eq he.symm)).resolve_left hv.not_lt
      exact ⟨_, ⟨hj, hg⟩, ite_eq_left ⟨above.2, sel.2⟩⟩
    · exact ⟨i, ⟨hi, rfl⟩, ite_eq_right fun h => (lt_irrefl i h.1)⟩
  · rintro _ ⟨j, ⟨hj, hg⟩, rfl⟩
    dsimp only
    split
    · rename_i sel
      obtain ⟨hne, hj', le⟩ := H.exists_next (R := R) hi hp hj hg sel.1 sel.2
      rwa [higher, ite_eq_left ⟨hne, hj'⟩]
    · unfold higher
      split
      · rename_i sel
        exact (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)).le
      exact le_rfl

end Cslib.Algorithms.Cole.Segmented.Segments
