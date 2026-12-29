/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.CubicBipartite
public import CslibFrontier.GameTheory.Debate.SAT.Switch
import CslibFrontier.GameTheory.Debate.SAT.OrderedSwitch
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.FieldTheory.Finiteness

/-!
# Counting ordered switches

`switchCount_bounds` bounds the number of switches that raise or lower the corank of a
balanced cubic graph. The comparison of successive corank classes uses the lower bound
on switches down and the upper bound on switches back up [HeckettCostaWaldchen2026,
Appendix A.7].

The lower estimate requires positive corank and counts only balanced targets. The upper
estimate also counts targets that fail balance. The corank of a square matrix here is its
size minus its rank.

## Main definitions

* `switchCount`

## Main results

* `switchCount_bounds`

## References

* [HeckettCostaWaldchen2026, A.7, Lemma A.7, p. 39]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset Matrix
noncomputable section

variable {N : ℕ}

variable (G : Fin N → Fin N → Prop)

open Classical in
/-- `switchCount G P` counts the ordered pairs of edges of `G` that form a switch satisfying
`P`. -/
@[expose] def switchCount (P : Switch G → Prop) : ℕ :=
  #{p : (Fin N × Fin N) × (Fin N × Fin N) |
    ∃ s : Switch G, ((s.i, s.a), (s.j, s.b)) = p ∧ P s}

variable {G : Fin N → Fin N → Prop} [∀ i a, Decidable (G i a)]

private abbrev Edge (N : ℕ) := Fin N × Fin N
private abbrev Two (N : ℕ) := Edge N × Edge N

private def edges (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)] : Finset (Edge N) :=
  {p | G p.1 p.2}

private theorem deg (hd : CubicBipartite G) (i : Fin N) :
    #{p ∈ edges G | p.1 = i} = 3 ∧ #{p ∈ edges G | p.2 = i} = 3 := by
  have h : {p ∈ edges G | p.1 = i} = {i} ×ˢ (univ.filter (G i)) := by
    ext ⟨a, b⟩
    simp [edges]
    grind
  have h' : {p ∈ edges G | p.2 = i} = (univ.filter (fun a => G a i)) ×ˢ {i} := by
    ext ⟨a, b⟩
    simp [edges]
    grind
  have hdeg := (cubicBipartite_iff_card_filter G).mp hd
  rw [h, h', card_product, card_product, card_singleton, hdeg.1, hdeg.2]
  decide

private theorem edges_card (hd : CubicBipartite G) : #(edges G) = 3 * N := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  simp [fun i => (deg hd i).1, mul_comm]

private theorem pairs_bound {E : Finset (Edge N)} {u v : Edge N → Fin N}
    (hu : ∀ i, #{p ∈ E | u p = i} = 3) (hv : ∀ i, #{p ∈ E | v p = i} = 3)
    (A : Finset (Edge N)) :
    #{p ∈ E ×ˢ E | (u p.1, v p.2) ∈ A} ≤ 9 * #A := by
  refine card_le_mul_card_image_of_maps_to
    (f := fun p : Two N => (u p.1, v p.2)) (fun p hp => (mem_filter.mp hp).2) _ ?_
  rintro ⟨i, a⟩ _
  apply le_trans (b := #({p ∈ E | u p = i} ×ˢ {p ∈ E | v p = a}))
  · apply card_le_card
    intro p hp
    simp only [mem_product, mem_filter, Prod.mk.injEq] at hp ⊢
    tauto
  · simp [hu, hv]

-- Each failed test on a pair of endpoints rules out at most nine ordered edge pairs
-- per forbidden endpoint pair. Use this both for occupied cross edges and for ties.
private theorem exclude_two {E : Finset (Edge N)} {S D : Finset (Two N)}
    {u v w z : Edge N → Fin N} {A B : Finset (Edge N)}
    (hu : ∀ i, #{p ∈ E | u p = i} = 3) (hv : ∀ i, #{p ∈ E | v p = i} = 3)
    (hw : ∀ i, #{p ∈ E | w p = i} = 3) (hz : ∀ i, #{p ∈ E | z p = i} = 3)
    (hs : S ⊆ E ×ˢ E)
    (h : ∀ p ∈ S, (u p.1, v p.2) ∉ A → (w p.1, z p.2) ∉ B → p ∈ D) :
    #S ≤ #D + (9 * #A + 9 * #B) := by
  let X := {p ∈ E ×ˢ E | (u p.1, v p.2) ∈ A}
  let Y := {p ∈ E ×ˢ E | (w p.1, z p.2) ∈ B}
  have hc : S ⊆ D ∪ (X ∪ Y) := by
    intro p hp
    simp only [X, Y, mem_union, mem_filter, hs hp, true_and]
    have := h p hp
    tauto
  exact ((card_le_card hc).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (pairs_bound hu hv A) (pairs_bound hw hz B))) _)

private def Untied (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)]
    (p : Two N) : Prop :=
  (p.1.1, p.2.1) ∉ tiedPairs (LinearMap.ker (parityCoeffMatrix G)ᵀ.mulVecLin) ∧
  (p.1.2, p.2.2) ∉ tiedPairs (LinearMap.ker (parityCoeffMatrix G).mulVecLin)

open Classical in
private def freePairs (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)] :=
  {p ∈ edges G ×ˢ edges G | Untied G p}

private def Good (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)]
    (s : Switch G) : Prop :=
  CubicBipartite s.switched ∧ BalancedMatrix (parityCoeffMatrix s.switched) ∧
    (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1

private theorem missing (hd : CubicBipartite G) (hb : BalancedMatrix (parityCoeffMatrix G)) :
    #(freePairs G) ≤ switchCount G (Good G) + 54 * N := by
  classical
  let E := edges G
  let D : Finset (Two N) := {p | ∃ s : Switch G, ((s.i, s.a), (s.j, s.b)) = p ∧ Good G s}
  have hr i := (deg hd i).1
  have hc i := (deg hd i).2
  change #(freePairs G) ≤ #D + 54 * N
  refine (exclude_two (D := D) (A := E) (B := E.image Prod.swap) hr hc hc hr
    (filter_subset _ _) ?_).trans ?_
  · rintro ⟨⟨i, a⟩, j, b⟩ hp h h'
    obtain ⟨hed, h₁, h₂⟩ := mem_filter.mp hp
    simp only [mem_product, E, edges, mem_filter, mem_univ, true_and] at hed h
    have hj : ¬ G j a := fun hj =>
      h' (mem_image.mpr ⟨(j, a), by simpa [E, edges] using hj, rfl⟩)
    let s : Switch G := ⟨i, j, a, b, hed.1, hed.2, h, hj⟩
    simp only [tiedPairs, mem_filter, mem_univ, true_and, not_forall, exists_prop] at h₁ h₂
    obtain ⟨_, hk, _, hbal⟩ := s.lower h₁ h₂
    exact mem_filter.mpr ⟨mem_univ _, s, rfl, s.cubic hd, hbal hb, hk⟩
  · have hE : #E = 3 * N := edges_card hd
    have : #(E.image Prod.swap) ≤ #E := card_image_le
    omega

private theorem nullity (M : Matrix (Fin N) (Fin N) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = N - M.rank := by
  have h := M.rank_add_finrank_ker_mulVecLin
  rw [Fintype.card_fin] at h
  omega

private theorem ties (hd : CubicBipartite G) (hb : BalancedMatrix (parityCoeffMatrix G)) :
    let k := N - (parityCoeffMatrix G).rank
    9 * (1 - 2 * (1 / 100 + (99 / 100) / 2 ^ k)) * (N : ℚ) ^ 2 ≤ #(freePairs G) := by
  classical
  have hr i := (deg hd i).1
  have hc i := (deg hd i).2
  have h := exclude_two (A := tiedPairs (LinearMap.ker (parityCoeffMatrix G)ᵀ.mulVecLin))
    (B := tiedPairs (LinearMap.ker (parityCoeffMatrix G).mulVecLin)) (D := freePairs G)
    hr hr hc hc (Subset.refl _) (fun _ hp ha hb => mem_filter.mpr ⟨hp, ha, hb⟩)
  rw [card_product, edges_card hd] at h
  have hn := Nat.cast_le (α := ℚ) |>.mpr h
  push_cast at hn
  have hl := hb.2.tiedPairs_bound
  have ht := hb.1.tiedPairs_bound
  simp only [nullity, rank_transpose] at hl ht
  dsimp only
  linarith only [hn, hl, ht]

private theorem balanced (hd : CubicBipartite G) (hb : BalancedMatrix (parityCoeffMatrix G))
    (hk : 1 ≤ N - (parityCoeffMatrix G).rank) :
    441 / 200 * (N : ℚ) ^ 2 ≤ #(freePairs G) := by
  classical
  have ht : 0 < Module.finrank (ZMod 2) (LinearMap.ker (parityCoeffMatrix G)ᵀ.mulVecLin) := by
    simpa only [nullity, rank_transpose] using Nat.lt_of_succ_le hk
  rw [← nullity] at hk
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp ht
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have h := separated_pairs (E := edges G) (fun i => (deg hd i).1) (fun i => (deg hd i).2)
    (hb.2 w.val w.property (fun h => hw (Subtype.ext h)))
    (hb.1 x.val x.property (fun h => hx (Subtype.ext h)))
  refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hp, h₁, h₂⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp, fun ht => h₁ ?_, fun ht => h₂ ?_⟩
  · exact (mem_filter.mp ht).2 w.val w.property
  · exact (mem_filter.mp ht).2 x.val x.property

private theorem row_odd (hd : CubicBipartite G) (i : Fin N) (y : Fin N → ZMod 2)
    (hy : (parityCoeffMatrix G *ᵥ y) i = 1) :
    #{a ∈ univ.filter (G i) | y a ≠ 0} = 1 ∨ #{a ∈ univ.filter (G i) | y a ≠ 0} = 3 := by
  have ho : Odd #{a ∈ univ.filter (G i) | y a ≠ 0} := by
    rw [← ZMod.natCast_eq_one_iff_odd, ← Cslib.ForMathlib.sum_zmodTwo_eq_card_filter]
    simpa only [mulVec, dotProduct, parityCoeffMatrix, of_apply, ite_mul, one_mul,
      zero_mul, ← sum_filter] using hy
  have ht := card_filter_le (univ.filter (G i)) (fun a => y a ≠ 0)
  rw [((cubicBipartite_iff_card_filter G).mp hd).1] at ht
  obtain ⟨k, hk⟩ := ho
  omega

private theorem opposite {S T : Finset (Fin N)} (y : Fin N → ZMod 2)
    (hS : #S = 3) (hT : #T = 3)
    (hs : #{a ∈ S | y a ≠ 0} = 1 ∨ #{a ∈ S | y a ≠ 0} = 3)
    (ht : #{a ∈ T | y a ≠ 0} = 1 ∨ #{a ∈ T | y a ≠ 0} = 3) :
    #{p ∈ S ×ˢ T | y p.1 ≠ y p.2} ≤ 6 := by
  have he (x z : ZMod 2) : (x ≠ z) = ((x ≠ 0) = (z = 0)) := by
    rcases ZMod.eq_zero_or_one z with rfl | rfl <;> simp [ZMod.ne_one_iff_eq_zero]
  have ha := card_filter_add_card_filter_not (s := S) fun a => y a ≠ 0
  have hb := card_filter_add_card_filter_not (s := T) fun a => y a = 0
  change _ + #{a ∈ T | y a ≠ 0} = _ at hb
  simp only [not_ne_iff] at ha
  have hfilter : {p ∈ S ×ˢ T | y p.1 ≠ y p.2} =
      {p ∈ S ×ˢ T | (y p.1 ≠ 0) = (y p.2 = 0)} := by
    ext p
    rw [mem_filter, mem_filter, he (y p.1) (y p.2)]
  rw [hfilter]
  rw [filter_product_card S T (fun a => y a ≠ 0) (fun b => y b = 0)]
  simp only [not_ne_iff]
  change _ * _ + _ * #{a ∈ T | y a ≠ 0} ≤ 6
  rcases hs with h | h <;> rcases ht with h' | h' <;> rw [h, h'] <;> omega

private def rises (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)]
    (s : Switch G) : Prop :=
  (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank

open Classical in
private def upSet (G : Fin N → Fin N → Prop) [∀ i a, Decidable (G i a)] : Finset (Two N) :=
  {p | ∃ s : Switch G, ((s.i, s.a), (s.j, s.b)) = p ∧ rises G s}

private def rowsOf (p : Two N) := (p.1.1, p.2.1)

private theorem rising_fibre (hd : CubicBipartite G) (i j : Fin N) :
    #{p ∈ upSet G | rowsOf p = (i, j)} ≤ 6 := by
  classical
  let S := {p ∈ upSet G | rowsOf p = (i, j)}
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨hp, hrow⟩ := mem_filter.mp hp
    obtain ⟨s, rfl, hs⟩ := (mem_filter.mp hp).2
    change (s.i, s.j) = (i, j) at hrow
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrow
    obtain ⟨y, hy⟩ := (s.raise hs).2.1
    have hi := row_odd hd s.i y (by rw [hy]; simp [unitPair, s.rows])
    have hj := row_odd hd s.j y (by rw [hy]; simp [unitPair, s.rows.symm])
    have hdeg := (cubicBipartite_iff_card_filter G).mp hd
    refine le_trans ?_ (opposite y (hdeg.1 s.i) (hdeg.1 s.j) hi hj)
    apply card_le_card_of_injOn (fun p => (p.1.2, p.2.2))
    · intro p hp
      obtain ⟨hp, hr⟩ := mem_filter.mp hp
      obtain ⟨t, rfl, ht⟩ := (mem_filter.mp hp).2
      change (t.i, t.j) = (s.i, s.j) at hr
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hr
      have hsep := (t.raise ht).2.2 y (by rw [h₁, h₂]; exact hy)
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, h₁ ▸ t.ia⟩, mem_filter.mpr ⟨mem_univ _, h₂ ▸ t.jb⟩⟩, hsep⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ hp ⟨⟨e, f⟩, g, h⟩ hq he
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      simp only [rowsOf, Prod.mk.injEq] at hp' hq' he ⊢
      grind
  · change #S ≤ _
    simp [not_nonempty_iff_eq_empty.mp hn]

private theorem rise_bound (hd : CubicBipartite G) (hb : BalancedMatrix (parityCoeffMatrix G)) :
    let k := N - (parityCoeffMatrix G).rank
    (switchCount G (rises G) : ℚ) ≤ 6 * (1 / 100 + (99 / 100) / 2 ^ k) * N ^ 2 := by
  dsimp only
  classical
  let M := parityCoeffMatrix G
  have hc : #(upSet G) ≤ 6 * #(tiedPairs (LinearMap.ker Mᵀ.mulVecLin)) := by
    refine card_le_mul_card_image_of_maps_to (f := rowsOf) ?_ _ (fun p _ => rising_fibre hd p.1 p.2)
    intro p hp
    obtain ⟨s, rfl, hs⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, (s.raise hs).1⟩
  have hr := hb.2.tiedPairs_bound
  rw [nullity, rank_transpose] at hr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℚ) ≤ 6))
  change (#(upSet G) : ℚ) ≤ _
  exact_mod_cast hc

variable (G)

/-- For a balanced cubic graph of corank `k`, at most `6 * f * N ^ 2` ordered switches raise
corank, where `f = 1 / 100 + (99 / 100) / 2 ^ k`. If `k` is positive, at least
`2 * N ^ 2 * max (441 / 400) (9 / 2 * (1 - 2 * f)) - 54 * N` switches lead to a balanced cubic
graph of corank `k - 1` [HeckettCostaWaldchen2026, Appendix A.7]. -/
theorem switchCount_bounds (hd : CubicBipartite G) (hb : BalancedMatrix (parityCoeffMatrix G)) :
    let k := N - (parityCoeffMatrix G).rank
    let f := (1 : ℚ) / 100 + (99 / 100) / 2 ^ k
    let down := switchCount G fun s =>
      CubicBipartite s.switched ∧ BalancedMatrix (parityCoeffMatrix s.switched) ∧
        (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1
    let up := switchCount G fun s =>
      (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank
    (1 ≤ k → 2 * (N : ℚ) ^ 2 * max (441 / 400) (9 / 2 * (1 - 2 * f)) - 54 * N ≤ down) ∧
      (up : ℚ) ≤ 6 * f * N ^ 2 := by
  dsimp only
  refine ⟨fun hk => ?_, rise_bound hd hb⟩
  have hm : (#(freePairs G) : ℚ) ≤ switchCount G (Good G) + (54 : ℚ) * N := by
    exact_mod_cast missing hd hb
  unfold Good at hm
  rw [mul_max_of_nonneg _ _ (by positivity), ← max_sub_sub_right, max_le_iff]
  constructor
  · linarith [balanced hd hb hk]
  · linarith [ties hd hb]

section

variable [NeZero N]

-- Reflect the rows so that the example with offsets 0, 1 and 4 is symmetric.
private abbrev sample (N : ℕ) [NeZero N] (i a : Fin N) :=
  i + a = 0 ∨ i + a = 1 ∨ i + a = 4

private theorem sample_symm (N : ℕ) [NeZero N] :
    (parityCoeffMatrix (sample N))ᵀ = parityCoeffMatrix (sample N) := by
  ext i a
  simp only [transpose_apply, parityCoeffMatrix, of_apply, sample, add_comm a i]

private theorem sample_row (hn : 4 < N) (x : Fin N → ZMod 2) (i : Fin N) :
    #{a | sample N (-i) a} = 3 ∧
      (parityCoeffMatrix (sample N) *ᵥ x) (-i) = x i + (x (i + 1) + x (i + 4)) := by
  have hf : univ.filter (sample N (-i)) = {i, i + 1, i + 4} := by
    ext
    simp [sample, neg_add_eq_iff_eq_add]
  have h4 : (4 : Fin N).val = 4 := Nat.mod_eq_of_lt hn
  have h1 : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (show 1 < N by omega)
  have h0 : (0 : Fin N).val = 0 := rfl
  have ha : i ∉ ({i + 1, i + 4} : Finset _) := by
    simp only [mem_insert, mem_singleton, left_eq_add]
    omega
  have hb : i + 1 ∉ ({i + 4} : Finset _) := by
    simp only [mem_singleton, add_right_inj]
    omega
  simp only [mulVec, dotProduct, parityCoeffMatrix, of_apply, ite_mul, one_mul, zero_mul,
    ← sum_filter, hf, card_insert_of_notMem ha, card_insert_of_notMem hb, card_singleton,
    sum_insert ha, sum_insert hb, sum_singleton, and_self]

-- The first four entries determine a kernel vector by the row equations.
private def period (a b c d : ZMod 2) : Fin 15 → ZMod 2 :=
  let e := a + b
  let f := b + c
  let g := c + d
  let h := d + e
  let i := e + f
  let j := f + g
  let k := g + h
  let l := h + i
  ![a, b, c, d, e, f, g, h, i, j, k, l, i + j, j + k, k + l]

private theorem period_step (a b c d : ZMod 2) (i : Fin 15) :
    period a b c d (i + 4) = period a b c d i + period a b c d (i + 1) := by
  decide +revert +kernel

open scoped Fin.CommRing

private theorem generated (hn : 4 < N) (x : Fin N → ZMod 2)
    (hx : x ∈ LinearMap.ker (parityCoeffMatrix (sample N)).mulVecLin) (i : ℕ) :
    x i = period (x 0) (x 1) (x 2) (x 3) i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | i + 4 =>
      change parityCoeffMatrix (sample N) *ᵥ x = 0 at hx
      have he := congrFun hx (-(i : Fin N))
      rw [(sample_row hn x i).2, ← add_assoc, Pi.zero_apply, CharTwo.add_eq_zero] at he
      simp only [Nat.cast_add, Nat.cast_ofNat]
      rw [← he, period_step, ih i (by omega)]
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (period (x 0) (x 1) (x 2) (x 3) i + ·) (ih (i + 1) (by omega))

private theorem sample_cubic (hn : 4 < N) : CubicBipartite (sample N) := by
  have h (i : Fin N) : #{a | sample N i a} = 3 := by
    simpa only [neg_neg] using (sample_row hn 0 (-i)).1
  refine (cubicBipartite_iff_card_filter _).mpr ⟨h, fun a => ?_⟩
  simpa only [sample, add_comm a] using h a

private theorem sample_balance (hn : 4 < N)
    (hw : ∀ a b c d, let w := hammingNorm (fun i : Fin N => period a b c d i.val)
      w = 0 ∨ (45 * N ≤ 100 * w ∧ 100 * w ≤ 55 * N)) :
    BalancedMatrix (parityCoeffMatrix (sample N)) := by
  rw [BalancedMatrix, sample_symm, and_self]
  intro x hx hn'
  have h : (fun i : Fin N => period (x 0) (x 1) (x 2) (x 3) i.val) = x := by
    ext i
    simpa using (generated hn x hx i.val).symm
  specialize hw (x 0) (x 1) (x 2) (x 3)
  dsimp only at hw
  rw [h] at hw
  exact hw.resolve_left (hammingNorm_ne_zero_iff.mpr hn')

private theorem period_mem (a b c d : ZMod 2) :
    period a b c d ∈ LinearMap.ker (parityCoeffMatrix (sample 15)).mulVecLin := by
  change parityCoeffMatrix (sample 15) *ᵥ _ = 0
  funext i
  obtain ⟨i, rfl⟩ := neg_surjective i
  rw [(sample_row (by decide) _ i).2, ← add_assoc, period_step, Pi.zero_apply,
    CharTwo.add_eq_zero]

private theorem sample_rank : (parityCoeffMatrix (sample 15)).rank = 11 := by
  let K := LinearMap.ker (parityCoeffMatrix (sample 15)).mulVecLin
  let e : K ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := {
    toFun := fun x => (x.val 0, x.val 1, x.val 2, x.val 3)
    invFun := fun (a, b, c, d) => ⟨period a b c d, period_mem a b c d⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      simpa using (generated (by decide) x.val x.property i.val).symm
    right_inv := fun _ => rfl }
  let : Fintype K := Fintype.ofFinite K
  have h := Fintype.card_congr e
  rw [Module.card_eq_pow_finrank (K := ZMod 2)] at h
  simp only [Fintype.card_prod, ZMod.card] at h
  have hd : Module.finrank (ZMod 2) K = 4 := Nat.pow_right_injective (by decide : 1 < 2) h
  have hr := (parityCoeffMatrix (sample 15)).rank_add_finrank_ker_mulVecLin
  rw [Fintype.card_fin, hd] at hr
  omega

-- Corank four gives a strictly positive lower bound on balanced rank gains.
private example :
    let G := sample 15
    let down := switchCount G fun s =>
      CubicBipartite s.switched ∧ BalancedMatrix (parityCoeffMatrix s.switched) ∧
        (parityCoeffMatrix s.switched).rank = (parityCoeffMatrix G).rank + 1
    let up := switchCount G fun s =>
      (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank
    29565 / 32 ≤ (down : ℚ) ∧ (up : ℚ) ≤ 3105 / 32 := by
  have hb : BalancedMatrix (parityCoeffMatrix (sample 15)) :=
    sample_balance (by decide) (by decide +kernel)
  have h := switchCount_bounds _ (sample_cubic (by decide)) hb
  dsimp only at h ⊢
  rw [sample_rank] at h ⊢
  exact ⟨le_trans (by norm_num [max_def]) (h.1 (by decide)), h.2.trans (by norm_num)⟩

-- Rank losses can leave the balanced family. The new kernel contains a word of weight eight.
private example :
    let G := sample 30
    CubicBipartite G ∧ BalancedMatrix (parityCoeffMatrix G) ∧
      ∃ s : Switch G, (parityCoeffMatrix s.switched).rank < (parityCoeffMatrix G).rank ∧
        ¬ BalancedMatrix (parityCoeffMatrix s.switched) := by
  let s : Switch (sample 30) := ⟨0, 15, 0, 15, by decide, by decide, by decide, by decide⟩
  refine ⟨sample_cubic (by decide), sample_balance (by decide) (by decide +kernel), s, ?_⟩
  let y : Fin 30 → ZMod 2 := fun i =>
    if i ∈ ({4, 7, 8, 10, 12, 13, 14, 15} : Finset (Fin 30)) then 1 else 0
  have hw : hammingNorm y = 8 := by decide +revert +kernel
  have hy : parityCoeffMatrix s.switched *ᵥ y = 0 := by
    have ha : parityCoeffMatrix (sample 30) *ᵥ y = unitPair s.i s.j := by
      funext i
      obtain ⟨i, rfl⟩ := neg_surjective i
      rw [(sample_row (by decide) y i).2]
      decide +revert +kernel
    rw [s.matrix, add_mulVec, ha, vecMulVec_mulVec]
    have he : unitPair s.a s.b ⬝ᵥ y = 1 := by decide +revert +kernel
    rw [he, MulOpposite.op_one, one_smul]
    funext a
    simp only [Pi.add_apply, Pi.zero_apply, CharTwo.add_eq_zero]
  have ht : (parityCoeffMatrix s.switched)ᵀ *ᵥ y = 0 := by
    rw [s.matrix, transpose_add, sample_symm, transpose_vecMulVec]
    rw [s.matrix] at hy
    exact hy
  have hr := (s.reverse.lower ⟨y, ht, by decide +revert⟩ ⟨y, hy, by decide +revert⟩).2.1
  have he : parityCoeffMatrix s.reverse.switched = parityCoeffMatrix (sample 30) := by
    congr 1
    exact s.reverse_switched
  rw [he] at hr
  refine ⟨by omega, fun h => ?_⟩
  have := (h.1 y hy (hammingNorm_ne_zero_iff.mp (by omega))).1
  omega

end

end

end Cslib.GameTheory.Debate.SAT
