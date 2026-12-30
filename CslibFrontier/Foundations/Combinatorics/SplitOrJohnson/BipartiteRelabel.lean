/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SplitOrJohnson.Bipartite

import CslibFrontier.Foundations.Data.Nat.PowClog
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Split-or-Johnson: Choice-Tree Cost and Ambient Relabeling

Establishes the intermediate canonical choice-tree specification for `bsoj` under the integer
threshold `t` and disjoint nonempty cell interface `(V₁, V₂; A)` (liveness, explicit root-to-leaf
path-count bound, valid reachable leaves, and ambient `Equiv.Perm` equivariance). The full
Helfgott-Bajpai-Dona Proposition 5.7 endpoint (chosen-output/subgroup construction with index bound
and relative canonicity over an abstract bipartite graph, together with executable
quasipolynomial-time node expansion and certification) remains open in `#23324` for the downstream
Babai algorithmic track; source registration awaits both that bridge and a separate primary-source
review.

1. **Quasipolynomial root-to-leaf path count (`bsoj_count_le`)**: unconditionally under `|V₂| ≤ t`
   and `|V₁| ≤ 2 * t`, `(bsoj t V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 t + 2) ^ 2)`.
2. **Intermediate choice-tree theorem (`bipartite_split_or_johnson_choiceTree`)**: combines
   `bsoj_valid` and `bsoj_count_le` under the disjoint nonempty cell and integer threshold
   interface.
3. **Ambient `Equiv.Perm` equivariance (`bipartite_split_or_johnson_relabel`)**: relabeling the
   input `(V₁, V₂; A)` by `σ : Equiv.Perm α` relabels the choice tree (`ChoiceTree.act σ`) as a
   literal tree equality, delegating the coherent branch to `cohSoj_relabel` from `Coherent.lean`,
   with reachability and ambient-automorphism corollaries.
4. **Non-vacuity and equivariance witnesses**: concrete instances for `Fin 0`, a twin-rich
   bipartite graph on `Fin 4 ⊕ Fin 3` with a nontrivial permutation equivariance witness, and the
   Johnson graph `J(5, 2)` embedded in `JohnsonVertex 5 2 ⊕ Fin 5`.

## Main definitions and results

* `pow_arity_le`, `bsoj_count_le`, `bipartite_split_or_johnson_choiceTree`: polynomial `v ^ arity`
  bound, explicit root-to-leaf path-count bound `2 ^ (128 * (Nat.clog 2 t + 2) ^ 2)`, and assembled
  choice-tree specification (liveness, path-count bound, and valid reachable leaves).
* `twinPart_smul`, `bipartite_split_or_johnson_relabel`,
  `bipartite_split_or_johnson_reach_relabel`, `bipartite_split_or_johnson_act_of_aut`: ambient
  `Equiv.Perm` relabeling equivariance and reachability/automorphism corollaries.
* `bsoj_cells_subset`: Johnson-leaf cell containment in `V₂.biUnion id`.

## References

* Adapted from Troy Lee ([Lee2026GraphIso]), `https://github.com/troyjlee/graph-iso-lean`
  (Apache-2.0, commit `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`),
  [BipartiteCount.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteCount.lean),
  [Bipartite.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Bipartite.lean),
  [Relabel.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/Relabel.lean),
  [BipRelabelAux.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipRelabelAux.lean),
  and
  [BipartiteRelabel.lean](https://github.com/troyjlee/graph-iso-lean/blob/70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a/lean/GraphIso/SplitJohnson/BipartiteRelabel.lean).
  Modified per Apache-2.0 Section 4(b): reused `DesignLemma.lean`
  (`ColoredPartition.ofColoring_relabel`, `skel1_comp_equiv`, `skel2_comp_equiv`,
  `cls1_comp_equiv`, `designGood_comp_equiv_iff`), `cohSoj_relabel` from `Coherent.lean`,
  unified polymorphic `relab2` from `ChoiceTree.lean`, `Equiv.imageFinset`,
  `isTwin_comp_equiv_iff`, `wlNat_natural`, `Nat.pow_clog_lt_mul`, and `Multiset.lists_coe`;
  dropped the unused `t < V₁.card` hypothesis from `bipartite_split_or_johnson_choiceTree`;
  privatized internal cost, relabeling, and witness-termination helpers; and added
  `bsoj_cells_subset`, reachability/automorphism corollaries, and concrete non-vacuity, Johnson,
  and equivariance witnesses.
* László Babai, *Graph Isomorphism in Quasipolynomial Time*, `arXiv:1512.03547v2` (2016) and
  [Babai2017GraphIsomorphism], Section 7.
* Harald Andrés Helfgott, Jitendra Bajpai, and Daniele Dona, *Graph isomorphisms in
  quasi-polynomial time*, `arXiv:1710.04574v1` (2017), Section 5.2 (Proposition 5.7).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SplitOrJohnson

open Finset Pointwise Cslib.Combinatorics.CoherentConfig Cslib.ForMathlib.SimpleGraph

/-! ### Quasipolynomial multiplicative cost (`bsoj_count_le`) -/

section Cost

variable {α : Type*} [DecidableEq α]

private def bsojLevel (v : ℕ) : ℕ := if v ≤ 1 then 0 else bsojLevel (2 * v / 3) + 1
termination_by v
decreasing_by omega

private theorem bsojLevel_of_le_one {v : ℕ} (h : v ≤ 1) : bsojLevel v = 0 := by
  rw [bsojLevel, ite_eq_left h]

private theorem bsojLevel_of_two_le {v : ℕ} (h : 2 ≤ v) :
    bsojLevel v = bsojLevel (2 * v / 3) + 1 := by
  rw [bsojLevel, ite_eq_right (by omega)]

private theorem bsojLevel_mono {a b : ℕ} (hab : a ≤ b) : bsojLevel a ≤ bsojLevel b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    by_cases ha : a ≤ 1
    · rw [bsojLevel_of_le_one ha]
      exact Nat.zero_le _
    · rw [bsojLevel_of_two_le (by omega : 2 ≤ a), bsojLevel_of_two_le (by omega : 2 ≤ b)]
      exact Nat.succ_le_succ (ih (2 * b / 3) (by omega) (by omega))

private theorem bsojLevel_le_of_le_pow : ∀ k v : ℕ, v ≤ 2 ^ k → bsojLevel v ≤ 2 * k + 1
  | 0, v, hv => by rw [bsojLevel_of_le_one (by simpa using hv)]; omega
  | k + 1, v, hv => by
    have h := bsojLevel_le_of_le_pow k (v / 2) (by rw [pow_succ] at hv; omega)
    by_cases hv1 : v ≤ 1
    · rw [bsojLevel_of_le_one hv1]; omega
    · rw [bsojLevel_of_two_le (by omega)]
      by_cases hx : 2 * v / 3 ≤ 1
      · rw [bsojLevel_of_le_one hx]; omega
      · rw [bsojLevel_of_two_le (by omega)]
        have := bsojLevel_mono (show 2 * (2 * v / 3) / 3 ≤ v / 2 by omega)
        omega

private theorem pow_self_le {x K : ℕ} (hK : 1 ≤ K) (hx : x ^ 2 ≤ 27 * K ^ 3) :
    x ^ x ≤ 2 ^ (94 * K ^ 2) := by
  set q := Nat.sqrt K + 1
  have hr2 := Nat.sqrt_le' K
  have hKq : K < q ^ 2 := Nat.lt_succ_sqrt' K
  have hr1 : 1 ≤ Nat.sqrt K := Nat.sqrt_pos.mpr hK
  have hq2 : q ^ 2 ≤ 4 * K := by dsimp [q]; nlinarith
  have h8 : x < 8 * q ^ 3 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    (by have := Nat.pow_lt_pow_left hKq (show 3 ≠ 0 by omega); nlinarith)
  have hpow : x ≤ 2 ^ (3 * q + 3) := by
    have := Nat.pow_lt_pow_left q.lt_two_pow_self (show 3 ≠ 0 by omega)
    have : 2 ^ (3 * q + 3) = 8 * (2 ^ q) ^ 3 := by ring
    omega
  have h5 : 5 * x ≤ 26 * K * q := (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp (by nlinarith)
  exact (Nat.pow_le_pow_left hpow x).trans <|
    (pow_mul 2 _ x).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- Polynomial upper bound `v ^ arity v s n ≤ 64 * t ^ 12` under `2 ≤ v ≤ t` and `n ≤ 2 * t`. -/
theorem pow_arity_le {v s n t : ℕ} (hv : 2 ≤ v) (hvt : v ≤ t) (hn : n ≤ 2 * t) :
    v ^ arity v s n ≤ 64 * t ^ 12 := by
  have hj : v ^ Nat.clog v n ≤ 2 * t ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp; nlinarith
    · have := Nat.pow_clog_lt_mul (by omega : 1 < v) hn0; nlinarith
  calc v ^ arity v s n ≤ v ^ (6 * Nat.clog v n) :=
        Nat.pow_le_pow_right (by omega) (by rw [arity_eq]; exact min_le_right _ _)
    _ = (v ^ Nat.clog v n) ^ 6 := by rw [mul_comm, pow_mul]
    _ ≤ (2 * t ^ 2) ^ 6 := Nat.pow_le_pow_left hj 6
    _ = 64 * t ^ 12 := by ring

private theorem count_cohCont_le {t B : ℕ} {V₁ V₁' C₁ : Finset α}
    {rc : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hB : 1 ≤ B) (hC₁ : C₁.card ≤ 2 * t)
    (hrc : ∀ W₁ W₂ A', W₁.card ≤ 2 * t → (rc W₁ W₂ A').count ≤ B)
    {o : Option (CohOut (α ⊕ Finset α))}
    (ho : ∀ W₁ W₂ A', o = some (.bip W₁ W₂ A') → W₁ ⊆ C₁.map ⟨Sum.inl, Sum.inl_injective⟩) :
    (cohCont t V₁ V₁' C₁ rc o).count ≤ B := by
  match o with
  | none =>
    rw [cohCont_none]
    exact hB
  | some (.part _) =>
    rw [cohCont_part]
    exact hB
  | some (.bip W₁ W₂ A') =>
    have hW : W₁.toLeft.card ≤ 2 * t :=
      (Nat.le_add_right _ _).trans ((card_toLeft_add_card_toRight (u := W₁)).le.trans
        ((card_le_card (ho W₁ W₂ A' rfl)).trans (by rw [card_map]; exact hC₁)))
    rw [cohCont_bip]
    split_ifs <;> [exact hB; simpa only [count_withPiece] using hrc _ _ _ hW]

private theorem count_dlCont_le {t : ℕ} {V₁ V₁' : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} {d : ℕ} (W : (Fin d → V₂) → ℕ)
    {rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α} {B : ℕ}
    (hB : 1 ≤ B) (hV₁' : V₁'.card ≤ 2 * t) (hv : V₂.card ≤ t)
    (hrec : ∀ V₁'' V₂'' A'', V₁''.card ≤ 2 * t → 3 * V₂''.card ≤ 2 * V₂.card →
      (rec V₁'' V₂'' A'').count ≤ B) (x : List V₂) :
    (dlCont t V₁ V₁' V₂ A W rec x).count ≤ (t + 1) * B := by
  have hB' : B ≤ (t + 1) * B := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  have hsh (V₁'' : Finset α) (V₂'' : Finset (Finset α)) (A'' : α → Finset α → Bool)
      (h : V₁''.card ≤ 2 * t) : (shrink V₂ rec V₁'' V₂'' A'').count ≤ B := by
    rw [shrink_eq]; split_ifs with hs <;> [exact hrec _ _ _ h hs; exact hB]
  rw [dlCont_eq]
  split_ifs
  · simpa only [count_withPiece] using (hsh _ _ _ hV₁').trans hB'
  · rw [contB_eq]
    dsimp only
    split_ifs
    · simpa only [count_withPiece] using (hsh _ _ _ hV₁').trans hB'
    · exact hB.trans hB'
    · simpa only [count_withPiece] using (hsh _ _ _ hV₁').trans hB'
    · refine (ChoiceTree.count_bind_le (B := B) (ChoiceTree.allLeaves_trans (fun _ => rfl)
        ((cohSoj_bip_subset _ _ _).mono fun _ ho => count_cohCont_le hB
          ((card_filter_le _ _).trans hV₁') (fun _ _ _ h => hsh _ _ _ h)
          fun W₁ W₂ A' h => (ho W₁ W₂ A' h).1))).trans <| Nat.mul_le_mul_right _ <|
        (ChoiceTree.count_trans (fun _ => rfl) _).trans_le ((count_cohSoj_le _ _ _).trans ?_)
      rw [card_map]
      exact max_le (Nat.succ_pos t) ((card_filter_le _ _).trans (hv.trans (Nat.le_succ t)))

private def bsojStepFactor (t : ℕ) : ℕ := 64 * (t + 1) ^ 13

private def bsojBaseBound (t : ℕ) : ℕ := Nat.sqrt (27 * Nat.clog 2 (2 * t) ^ 3)

private def bsojCountBudget (t v : ℕ) : ℕ :=
  bsojStepFactor t ^ bsojLevel v * bsojBaseBound t ^ bsojBaseBound t

private theorem one_le_pow_self (n : ℕ) : 1 ≤ n ^ n := by
  cases n with
  | zero => simp
  | succ n => exact Nat.one_le_pow _ _ (Nat.succ_pos n)

private theorem one_le_bsojCountBudget (t v : ℕ) : 1 ≤ bsojCountBudget t v :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
    (pow_ne_zero _ (by unfold bsojStepFactor; positivity))
    (Nat.one_le_iff_ne_zero.mp (one_le_pow_self _)))

private theorem bsojCountBudget_mono (t : ℕ) {v w : ℕ} (h : v ≤ w) :
    bsojCountBudget t v ≤ bsojCountBudget t w :=
  Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by unfold bsojStepFactor; positivity) (bsojLevel_mono h))

private theorem count_bstep_le {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool}
    {rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hv : V₂.card ≤ t) (h₁ : V₁.card ≤ 2 * t)
    (hrec : ∀ V₁' V₂' A', V₁'.card ≤ 2 * t →
      (rec V₁' V₂' A').count ≤ bsojCountBudget t (min V₂'.card V₂.card)) :
    (bstep t V₁ V₂ A rec).count ≤ bsojCountBudget t V₂.card := by
  have h1F := one_le_bsojCountBudget t V₂.card
  rw [bstep_eq]
  dsimp only
  split_ifs with hd hJ hb hS
  · exact h1F
  · refine (ChoiceTree.count_node_le (B := 1) _ _ fun _ _ => le_rfl).trans <| by
      rw [mul_one]
      refine (card_enums_le V₂).trans (le_trans ?_
        (Nat.le_mul_of_pos_left _ (pow_pos (by unfold bsojStepFactor; positivity) _)))
      have hvb : V₂.card ≤ bsojBaseBound t := Nat.le_sqrt'.mpr ((isBase_iff t V₂.card).mp hb)
      rcases Nat.eq_zero_or_pos V₂.card with h0 | h0
      · simpa [h0] using one_le_pow_self (bsojBaseBound t)
      · exact (Nat.pow_le_pow_left hvb _).trans (Nat.pow_le_pow_right (by omega) hvb)
  · rw [count_withPiece]
    exact (hrec _ _ _ ((card_le_card fun _ hx => (mem_tfDeg.mp hx).1).trans h₁)).trans
      (bsojCountBudget_mono t (min_le_right _ _))
  · have hv2 : 2 ≤ V₂.card := by
      by_contra h2
      have ht1 : 1 < 2 * t := by
        by_contra h0
        exact hb ((isBase_iff t V₂.card).mpr (by rw [show V₂.card = 0 by omega]; simp))
      have := Nat.one_le_pow 3 _ (Nat.clog_pos (by norm_num : 1 < 2) ht1)
      exact hb ((isBase_iff t V₂.card).mpr (by nlinarith))
    have hV₁' : (tfDeg V₁ V₂ A ((bigDegs t V₁ V₂ A).min' hd)).card ≤ 2 * t :=
      (card_le_card fun _ hx => (mem_tfDeg.mp hx).1).trans h₁
    refine (ChoiceTree.count_node_le _ _ fun _ _ =>
      count_dlCont_le (B := bsojCountBudget t (2 * V₂.card / 3)) _ (one_le_bsojCountBudget _ _)
        hV₁' hv (fun _ _ _ h1'' h3 => (hrec _ _ _ h1'').trans
          (bsojCountBudget_mono t (by omega))) _).trans ?_
    refine (Nat.mul_le_mul_right (m := 64 * t ^ 12) _
      (card_image_le.trans ((card_filter_le _ _).trans
        ((card_listsLt_le _ (by simpa [Fintype.card_coe] using hv2) _).trans
          (by rw [card_univ, Fintype.card_coe]; exact pow_arity_le hv2 hv hV₁'))))).trans ?_
    rw [bsojCountBudget, bsojCountBudget, bsojLevel_of_two_le hv2, pow_succ' (bsojStepFactor t),
      mul_assoc (bsojStepFactor t), ← mul_assoc (64 * t ^ 12)]
    have h12 : 64 * t ^ 12 * (t + 1) ≤ bsojStepFactor t := by
      rw [bsojStepFactor]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ t) 12))).trans_eq (by rw [mul_assoc, ← pow_succ])
    exact Nat.mul_le_mul_right _ h12
  · exact h1F

/-- **Quasipolynomial multiplicative cost of Bipartite Split-or-Johnson**: unconditionally under
`|V₂| ≤ t` and `|V₁| ≤ 2 * t`, `bsoj t V₁ V₂ A` has at most `2 ^ (128 * (Nat.clog 2 t + 2) ^ 2)`
paths. -/
theorem bsoj_count_le {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (hv : V₂.card ≤ t) (h₁ : V₁.card ≤ 2 * t) :
    (bsoj t V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 t + 2) ^ 2) := by
  have hind : (bsoj t V₁ V₂ A).count ≤ bsojCountBudget t V₂.card := by
    induction hn : V₂.card using Nat.strong_induction_on generalizing V₁ V₂ A with
    | _ n ih =>
      rw [bsoj_eq, ← hn]
      refine count_bstep_le hv h₁ fun V₁' V₂' A' h₁' => ?_
      split_ifs with hlt
      · rw [min_eq_left hlt.le]; exact ih _ (hn ▸ hlt) (by omega) h₁' rfl
      · exact one_le_bsojCountBudget _ _
  refine hind.trans ((bsojCountBudget_mono t hv).trans ?_)
  have htL : t ≤ 2 ^ Nat.clog 2 t := Nat.le_pow_clog (by norm_num) t
  have hL' : Nat.clog 2 (2 * t) ≤ Nat.clog 2 t + 1 :=
    Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  have hcv : bsojBaseBound t ^ 2 ≤ 27 * (Nat.clog 2 t + 1) ^ 3 :=
    (Nat.sqrt_le' _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL' 3))
  generalize Nat.clog 2 t = L at htL hcv ⊢
  have hM : bsojStepFactor t ≤ 2 ^ (13 * L + 19) := by
    have : t + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega
    calc bsojStepFactor t = 64 * (t + 1) ^ 13 := rfl
      _ ≤ 64 * (2 ^ (L + 1)) ^ 13 := by gcongr
      _ = 2 ^ (13 * L + 19) := by ring
  calc bsojCountBudget t t
      ≤ (2 ^ (13 * L + 19)) ^ (2 * L + 1) * 2 ^ (94 * (L + 1) ^ 2) :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right
          Nat.one_le_two_pow (bsojLevel_le_of_le_pow L t htL))) (pow_self_le (by omega) hcv)
    _ = 2 ^ ((13 * L + 19) * (2 * L + 1) + 94 * (L + 1) ^ 2) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (128 * (L + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- Intermediate canonical choice-tree specification for `bsoj`: under the integer threshold `t`
and disjoint nonempty cell interface `(V₁, V₂; A)` with `|V₂| ≤ t`, `|V₁| ≤ 2 * t`, and every twin
class of `V₁` having size at most `t`, the choice tree `bsoj t V₁ V₂ A` is live, has at most
`2 ^ (128 * (Nat.clog 2 t + 2) ^ 2)` root-to-leaf paths, and every reachable leaf satisfies
`ValidOut V₁ t` (either an admissible colored `t`-partition of `V₁` or a valid cell-based Johnson
embedding in `V₁` on more than `t` points). Ambient `Equiv.Perm` equivariance is proved separately
in `bipartite_split_or_johnson_relabel`. The full Helfgott-Bajpai-Dona Proposition 5.7 endpoint
(chosen-output/subgroup construction with index bound and relative canonicity over an abstract
bipartite graph) remains open in `#23324` for the downstream Babai algorithmic track. -/
theorem bipartite_split_or_johnson_choiceTree {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (hcells : ∀ s ∈ V₂, s.Nonempty)
    (hdisj : ∀ s ∈ V₂, ∀ s' ∈ V₂, s ≠ s' → Disjoint s s') (hv : V₂.card ≤ t)
    (h₁ : V₁.card ≤ 2 * t) (htw : ∀ x ∈ V₁, (bipTwinClass V₁ V₂ A x).card ≤ t) :
    (bsoj t V₁ V₂ A).Live ∧ (bsoj t V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 t + 2) ^ 2) ∧
      (bsoj t V₁ V₂ A).AllLeaves (ValidOut V₁ t) := by
  obtain ⟨hl, ha⟩ := bsoj_valid ⟨hcells, hdisj, hv, h₁, htw⟩
  exact ⟨hl, bsoj_count_le hv h₁, ha⟩

end Cost

/-! ### Pointwise `MulAction` helpers -/

section GenericRelabel

variable {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]

private def smulImageEquiv (g : G) (S : Finset X) : S ≃ ↥(g • S) :=
  ((MulAction.toPerm g).imageFinset S).trans
    (Equiv.subtypeEquivRight fun _ => by rw [smul_finset_def]; rfl)

private theorem map_smulImageEquiv_subtype (g : G) (S : Finset X) (T : Finset S) :
    (T.map (smulImageEquiv g S).toEmbedding).map (Function.Embedding.subtype _) =
      g • T.map (Function.Embedding.subtype _) := by
  rw [map_map, smul_finset_eq_map_toPerm g (T.map _), map_map]
  exact congrArg T.map (Function.Embedding.ext fun _ => rfl)

private theorem filter_univ_equiv {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ)
    {p : γ → Prop} {p' : δ → Prop} [DecidablePred p] [DecidablePred p']
    (h : ∀ u, p' (e u) ↔ p u) :
    univ.filter p' = (univ.filter p).map e.toEmbedding := by
  rw [← map_univ_equiv e, filter_map]
  exact congrArg (map e.toEmbedding) (filter_congr fun u _ => h u)

private theorem ite_eq_app {γ : Sort*} {c c' : Prop} [Decidable c] [Decidable c'] (f : γ → γ)
    {a b a' b' : γ} (h : c ↔ c') (ha : c' → a = f a') (hb : ¬ c' → b = f b') :
    (if c then a else b) = f (if c' then a' else b') := by
  by_cases hc : c'
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]; exact ha hc
  · rw [ite_eq_right (fun h' => hc (h.mp h')), ite_eq_right hc]; exact hb hc

end GenericRelabel

/-! ### Step relabeling for `bstep` and `dlCont` -/

section StepRelabel

variable {α : Type*} [DecidableEq α]

@[local simp] private theorem deg_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (x : α) : deg (σ • V₂) (relab2 σ A) (σ • x) = deg V₂ A x := by
  rw [deg_eq, deg_eq, card_filter_smul_finset]
  simp only [relab2_smul]

@[local simp] private theorem nbr_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (x : α) : nbr (σ • V₂) (relab2 σ A) (σ • x) = σ • nbr V₂ A x := by
  ext s
  rw [mem_nbr, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_nbr, relab2_apply, inv_smul_smul]

@[local simp] private theorem tw_smul (σ : Equiv.Perm α) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (x : α) :
    tw (σ • V₁) (σ • V₂) (relab2 σ A) (σ • x) = tw V₁ V₂ A x := by
  rw [tw_eq, tw_eq, bipTwinClass_smul σ V₁ V₂ (relab2_smul σ A), card_smul_finset]

@[local simp] private theorem tfDeg_smul (σ : Equiv.Perm α) (V₁ : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (d : ℕ) :
    tfDeg (σ • V₁) (σ • V₂) (relab2 σ A) d = σ • tfDeg V₁ V₂ A d := by
  ext x
  rw [mem_tfDeg, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_tfDeg,
    ← tw_smul σ V₁ V₂ A (σ⁻¹ • x), ← deg_smul σ V₂ A (σ⁻¹ • x), smul_inv_smul]

/-- `twinPart` commutes with permutation relabeling. -/
theorem twinPart_smul (σ : Equiv.Perm α) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) :
    twinPart (σ • V₁) (σ • V₂) (relab2 σ A) = σ • twinPart V₁ V₂ A := by
  refine ColoredPartition.ext (funext fun x => ?_) (funext fun x => ?_) <;>
    rw [← smul_inv_smul σ x]
  · simp only [twinPart_col, smul_coloredPartition_col, inv_smul_smul, tw_smul, deg_smul]
  · simp only [twinPart_blk, smul_coloredPartition_blk, inv_smul_smul, tw_smul, deg_smul,
      tfDeg_smul, bipTwinClass_smul σ V₁ V₂ (relab2_smul σ A)]
    split_ifs <;> rfl

@[local simp] private theorem bigDegs_smul (σ : Equiv.Perm α) (t : ℕ) (V₁ : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) :
    bigDegs t (σ • V₁) (σ • V₂) (relab2 σ A) = bigDegs t V₁ V₂ A := by
  ext d
  simp only [mem_bigDegs, exists_mem_smul_finset, deg_smul, tfDeg_smul, card_smul_finset]

private theorem smul_choice_map_inr (σ : Equiv.Perm α) (l : List (Finset α)) :
    σ • (⟨l.map Sum.inr⟩ : Choice α) = ⟨(l.map (σ • ·)).map Sum.inr⟩ := by
  ext
  simp only [Choice.smul_entries, List.map_map]
  rfl

@[local simp] private theorem enums_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α)) :
    enums (σ • V₂) = σ • enums V₂ := by
  have hval : (σ • V₂).val = V₂.val.map (σ • ·) := by
    rw [smul_finset_def, image_val_of_injOn fun _ _ _ _ h => smul_left_cancel σ h]
  ext c
  rw [← inv_smul_mem_iff, mem_enums, mem_enums, hval]
  refine ⟨fun ⟨l, hl, e⟩ => ⟨l.map (σ⁻¹ • ·), ?_, e ▸ smul_choice_map_inr σ⁻¹ l⟩,
    fun ⟨l, hl, hc⟩ => ⟨l.map (σ • ·), by rw [hl, Multiset.map_coe], by
      rw [← smul_inv_smul σ c, hc]; exact smul_choice_map_inr σ l⟩⟩
  rw [← Multiset.map_coe, ← hl, Multiset.map_map]
  simp

@[local simp] private theorem fOf_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) (d₁ : ℕ) (x : α) :
    fOf (σ • V₂) (relab2 σ A) d₁ (σ • x) = σ • fOf V₂ A d₁ x := by
  rw [fOf_eq, fOf_eq, card_smul_finset, nbr_smul]
  split_ifs
  · rw [smul_finset_sdiff]
  · rfl

@[local simp] private theorem image_fOf_smul (σ : Equiv.Perm α) (V₁ : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (d₁ : ℕ) :
    (σ • V₁).image (fOf (σ • V₂) (relab2 σ A) d₁) = σ • V₁.image (fOf V₂ A d₁) := by
  rw [image_smul_finset]
  simpa only [fOf_smul] using image_smul_comp σ V₁ (fOf V₂ A d₁)

private theorem daryCol_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    (H : Finset (Finset (Finset α))) (d : ℕ) (y : Fin d → V₂) :
    daryCol (σ • V₂) (σ • H) d (⇑(smulImageEquiv σ V₂) ∘ y) = daryCol V₂ H d y := by
  rw [daryCol_eq, daryCol_eq,
    show (univ.image fun i => ((⇑(smulImageEquiv σ V₂) ∘ y) i).val) =
      σ • univ.image fun i => (y i).val from image_smul_comp σ univ fun i => (y i).val,
    card_smul_finset, card_filter_smul_finset]
  simp only [smul_finset_subset_smul_finset_iff]

private theorem bigTwins_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α)) {d : ℕ}
    (cd : (Fin d → V₂) → ℕ) (cd' : (Fin d → ↥(σ • V₂)) → ℕ)
    (hcd : ∀ y, cd' (⇑(smulImageEquiv σ V₂) ∘ y) = cd y) :
    bigTwins (σ • V₂) cd' = σ • bigTwins V₂ cd := by
  let e := smulImageEquiv σ V₂
  rw [bigTwins_eq, bigTwins_eq]
  have htw (u w : V₂) : IsTwin cd' (e u) (e w) ↔ IsTwin cd u w := by
    rw [← isTwin_comp_equiv_iff cd' e,
      show (fun x : Fin d → V₂ => cd' (⇑e ∘ x)) = cd from funext hcd]
  have hcnt (u : V₂) : (univ.filter fun w => IsTwin cd' (e u) w).card =
      (univ.filter fun w => IsTwin cd u w).card := by
    rw [← card_map e.toEmbedding]
    exact congrArg card (filter_univ_equiv e (fun w => htw u w))
  rw [filter_univ_equiv e (p := fun u : V₂ =>
      V₂.card < 2 * (univ.filter fun w => IsTwin cd u w).card)
    (fun u => by rw [hcnt, card_smul_finset]), map_smulImageEquiv_subtype]

@[local simp] private theorem pickSide_smul (σ : Equiv.Perm α) (V₁ : Finset α)
    (V₂ S : Finset (Finset α)) (A : α → Finset α → Bool) :
    pickSide (σ • V₁) (σ • V₂) (σ • S) (relab2 σ A) = σ • pickSide V₁ V₂ S A := by
  rw [pickSide_eq, pickSide_eq]
  have hc : (∀ x ∈ σ • V₁, 2 * (bipTwinClass (σ • V₁) (σ • S) (relab2 σ A) x).card <
      (σ • V₁).card + 2) ↔ ∀ x ∈ V₁, 2 * (bipTwinClass V₁ S A x).card < V₁.card + 2 := by
    simp only [forall_mem_smul_finset, card_smul_finset]
    exact forall₂_congr fun x _ => by
      rw [bipTwinClass_smul σ V₁ S (relab2_smul σ A), card_smul_finset]
  exact ite_eq_app (σ • ·) hc (fun _ => rfl) (fun _ => smul_finset_sdiff.symm)

private theorem nodeSet_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α)) {d : ℕ}
    (W : (Fin d → V₂) → ℕ) (W' : (Fin d → ↥(σ • V₂)) → ℕ)
    (hW : ∀ y, W' (⇑(smulImageEquiv σ V₂) ∘ y) = W y) (t₂ : ℕ) :
    ((listsLt (univ : Finset ↥(σ • V₂)) d).filter (DesignGood W' t₂)).image
        (fun x => (⟨x.map fun u => (.inr u.val : α ⊕ Finset α)⟩ : Choice α)) =
      σ • ((listsLt (univ : Finset V₂) d).filter (DesignGood W t₂)).image
        (fun x => (⟨x.map fun u => (.inr u.val : α ⊕ Finset α)⟩ : Choice α)) := by
  let e := smulImageEquiv σ V₂
  have hlists : listsLt (univ : Finset ↥(σ • V₂)) d =
      (listsLt (univ : Finset V₂) d).image (List.map e) :=
    Finset.ext fun x' => by
      simp only [mem_listsLt, mem_univ, implies_true, and_true, mem_image]
      exact ⟨fun h => ⟨x'.map e.symm, by simpa using h, by rw [List.map_map]; simp⟩,
        fun ⟨x, hx, he⟩ => he ▸ by simpa using hx⟩
  rw [hlists, filter_image, image_image, ← image_smul_comp]
  refine congrArg₂ image (funext fun x => Choice.ext (by
      simp only [Function.comp_apply, Choice.smul_entries, List.map_map]
      exact List.map_congr_left fun _ _ => rfl))
    (filter_congr fun x _ => ?_)
  rw [← designGood_comp_equiv_iff W' t₂ e x,
    show (fun y => W' (⇑e ∘ y)) = W from funext hW]

@[local simp] private theorem decodeV₂_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    (ch : Choice α) :
    decodeV₂ (σ • V₂) (σ • ch) = (decodeV₂ V₂ ch).map (smulImageEquiv σ V₂) := by
  rw [decodeV₂_eq, decodeV₂_eq, choiceCells_smul, List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · _) (funext fun s => ?_)
  by_cases hs : s ∈ V₂
  · have hs' : σ • s ∈ σ • V₂ := smul_mem_smul_finset hs
    simp only [Function.comp_apply, hs, hs', dite_true, Option.map_some]; rfl
  · have hs' : σ • s ∉ σ • V₂ := fun h => hs ((smul_mem_smul_finset_iff σ).mp h)
    simp only [Function.comp_apply, hs, hs', dite_false, Option.map_none]

private theorem shrink_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α))
    {rec rec' : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrec : ∀ a b c, rec' (σ • a) (σ • b) (relab2 σ c) = (rec a b c).act σ)
    (a : Finset α) (b : Finset (Finset α)) (c : α → Finset α → Bool) :
    shrink (σ • V₂) rec' (σ • a) (σ • b) (relab2 σ c) = (shrink V₂ rec a b c).act σ := by
  rw [shrink_eq, shrink_eq, card_smul_finset, card_smul_finset]
  split_ifs
  · exact hrec a b c
  · rfl

private theorem code_smul (σ : Equiv.Perm α) (A : α → Finset α → Bool)
    {Y Y' : Finset α → Finset α → ℕ} (hY : ∀ s s', Y' (σ • s) (σ • s') = Y s s')
    (a b : α ⊕ Finset α) : code (relab2 σ A) Y' (σ • a) (σ • b) = code A Y a b := by
  cases a <;> cases b <;>
    simp only [Sum.smul_inl, Sum.smul_inr, code_eq, Sum.elim_inl, Sum.elim_inr, relab2_smul, hY]

private theorem extCells_smul (σ : Equiv.Perm α) (V₂ : Finset (Finset α)) {Y : V₂ → V₂ → ℕ}
    {Y' : ↥(σ • V₂) → ↥(σ • V₂) → ℕ}
    (hY : ∀ u v, Y' (smulImageEquiv σ V₂ u) (smulImageEquiv σ V₂ v) = Y u v)
    (s s' : Finset α) : extCells (σ • V₂) Y' (σ • s) (σ • s') = extCells V₂ Y s s' := by
  rw [extCells_eq, extCells_eq]
  by_cases h : s ∈ V₂ ∧ s' ∈ V₂
  · have h' : σ • s ∈ σ • V₂ ∧ σ • s' ∈ σ • V₂ :=
      ⟨smul_mem_smul_finset h.1, smul_mem_smul_finset h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    exact hY ⟨s, h.1⟩ ⟨s', h.2⟩
  · have h' : ¬ (σ • s ∈ σ • V₂ ∧ σ • s' ∈ σ • V₂) := by
      rwa [smul_mem_smul_finset_iff, smul_mem_smul_finset_iff]
    rw [dite_eq_right h', dite_eq_right h]

private def headQ (ch : Choice α) : α ⊕ Finset α := ch.entries.headD (.inr ∅)

private theorem headQ_smul (σ : Equiv.Perm α) (c' : Choice α) :
    headQ (σ⁻¹ • c') = (MulAction.toPerm σ : Equiv.Perm (α ⊕ Finset α))⁻¹ • headQ c' := by
  cases h : c'.entries with
  | nil =>
    simp only [headQ, Choice.smul_entries, h, List.map_nil, List.headD_nil]
    change Sum.inr (∅ : Finset α) = σ⁻¹ • (Sum.inr (∅ : Finset α) : α ⊕ Finset α)
    rw [Sum.smul_inr, smul_finset_empty]
  | cons q l =>
    simp only [headQ, Choice.smul_entries, h, List.map_cons, List.headD_cons]; rfl

private theorem map_inl_smul (σ : Equiv.Perm α) (C : Finset α) :
    (σ • C).map ⟨Sum.inl, Sum.inl_injective⟩ =
      (MulAction.toPerm σ : Equiv.Perm (α ⊕ Finset α)) •
        C.map (⟨Sum.inl, Sum.inl_injective⟩ : α ↪ α ⊕ Finset α) := by
  simp only [map_eq_image, smul_finset_def, image_image]
  exact image_congr fun _ _ => rfl

private theorem map_inr_smul (σ : Equiv.Perm α) (C : Finset (Finset α)) :
    (σ • C).map ⟨Sum.inr, Sum.inr_injective⟩ =
      (MulAction.toPerm σ : Equiv.Perm (α ⊕ Finset α)) •
        C.map (⟨Sum.inr, Sum.inr_injective⟩ : Finset α ↪ α ⊕ Finset α) := by
  simp only [map_eq_image, smul_finset_def, image_image]
  exact image_congr fun _ _ => rfl

private theorem cohCont_smul (σ : Equiv.Perm α) (t : ℕ) (V₁ V₁' C₁ : Finset α)
    {rc rc' : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrc : ∀ a b c, rc' (σ • a) (σ • b) (relab2 σ c) = (rc a b c).act σ)
    (o : Option (CohOut (α ⊕ Finset α))) :
    cohCont t (σ • V₁) (σ • V₁') (σ • C₁) rc'
        ((MulAction.toPerm σ : Equiv.Perm (α ⊕ Finset α)) • o) =
      (cohCont t V₁ V₁' C₁ rc o).act σ := by
  set μ : Equiv.Perm (α ⊕ Finset α) := MulAction.toPerm σ
  have hμ (B : Finset (α ⊕ Finset α)) : μ • B = σ • B := by
    rw [smul_finset_def, smul_finset_def]
    exact image_congr fun _ _ => rfl
  have htoL (B : Finset (α ⊕ Finset α)) : (μ • B).toLeft = σ • B.toLeft := Finset.ext fun _ => by
    rw [hμ, mem_toLeft, ← inv_smul_mem_iff, ← inv_smul_mem_iff, mem_toLeft, Sum.smul_inl]
  have hcell (B : Finset (α ⊕ Finset α)) : cellOf (μ • B) = σ • cellOf B := Finset.ext fun _ => by
    simp only [mem_cellOf, ← inv_smul_mem_iff, hμ, Sum.smul_inr]
    exact ⟨fun ⟨s, hs, ha⟩ => ⟨σ⁻¹ • s, hs, smul_mem_smul_finset ha⟩,
      fun ⟨s, hs, ha⟩ => ⟨σ • s, by rwa [inv_smul_smul], inv_smul_mem_iff.mp ha⟩⟩
  rcases o with _ | p | ⟨W₁, W₂, A'⟩
  · simp only [Option.smul_none, cohCont_none, ChoiceTree.act_leaf]
  · have hP : (⟨fun x => (μ • p).col (.inl x), fun x => ((μ • p).blk (.inl x)).toLeft⟩ :
        ColoredPartition α ℕ) = σ • ⟨fun x => p.col (.inl x), fun x => (p.blk (.inl x)).toLeft⟩ :=
      ColoredPartition.ext (funext fun _ => by simp only [smul_coloredPartition_col]; rfl)
        (funext fun x => by
          simp only [smul_coloredPartition_blk, htoL]
          exact congrArg (σ • ·.toLeft) (congrArg p.blk (Sum.smul_inl σ⁻¹ x)))
    simp only [Option.smul_some, CohOut.smul_part, cohCont_part, ChoiceTree.act_leaf, Sum.smul_inl,
      hP, ← smul_finset_sdiff, ← addPiece_smul]
  · simp only [Option.smul_some, CohOut.smul_bip, cohCont_bip, htoL, card_smul_finset]
    split_ifs with hc
    · simp only [ChoiceTree.act_leaf, Option.smul_some, Sum.smul_inl,
        ofColoring_smul σ W₁.toLeft (fun _ => rfl), ← smul_finset_sdiff, ← addPiece_smul]
    · have hA : (fun x s => decide (∃ B ∈ μ • W₂, cellOf B = s ∧
          relab2 μ A' (.inl x) B = true)) =
          relab2 σ fun x s => decide (∃ B ∈ W₂, cellOf B = s ∧ A' (.inl x) B = true) :=
        funext fun x => funext fun s => Bool.eq_iff_iff.mpr (by
          simp only [relab2_apply, decide_eq_true_eq]
          exact ⟨fun ⟨B, hB, hc, hA'⟩ => let ⟨B₀, hB₀, hBe⟩ := mem_smul_finset.mp hB
              ⟨B₀, hB₀, by rw [← hc, ← hBe, hcell, inv_smul_smul],
                by rwa [← hBe, inv_smul_smul] at hA'⟩,
            fun ⟨B₀, hB₀, hc, hA'⟩ => ⟨μ • B₀, smul_mem_smul_finset hB₀,
              by rw [hcell, hc, smul_inv_smul], by rwa [inv_smul_smul]⟩⟩)
      have himg : (μ • W₂).image cellOf = σ • W₂.image cellOf := by
        rw [image_smul_finset]
        simpa only [hcell] using image_smul_comp σ W₂ cellOf
      simp only [withPiece_act, ← hrc, hA, himg, smul_finset_sdiff]

private theorem contB_relabel (σ : Equiv.Perm α) (t : ℕ) (V₁ V₁' : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool)
    {rc rc' : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrc : ∀ a b c, rc' (σ • a) (σ • b) (relab2 σ c) = (rc a b c).act σ)
    {cQ cQ' : α ⊕ Finset α → α ⊕ Finset α → ℕ}
    (hcQ : ∀ a b, cQ' (σ • a) (σ • b) = cQ a b) :
    contB t (σ • V₁) (σ • V₁') (σ • V₂) (relab2 σ A) rc' cQ' =
      (contB t V₁ V₁' V₂ A rc cQ).act σ := by
  have hcR (s : Finset α) : cQ' (.inr (σ • s)) (.inr (σ • s)) = _ := hcQ (.inr s) (.inr s)
  have hcL (y : α) : cQ' (.inl (σ • y)) (.inl (σ • y)) = _ := hcQ (.inl y) (.inl y)
  rw [contB_eq, contB_eq]
  simp only [forall_mem_smul_finset, card_smul_finset, card_filter_smul_finset, hcR, hcL]
  by_cases hb1 : ∀ s ∈ V₂,
      (V₂.filter fun s' => cQ (.inr s') (.inr s') = cQ (.inr s) (.inr s)).card ≤ 2 * V₂.card / 3
  · simp only [ite_eq_left hb1]
    rw [show selThird (σ • V₂) (fun s => cQ' (.inr s) (.inr s)) =
        σ • selThird V₂ (fun s => cQ (.inr s) (.inr s)) by
      rw [smul_finset_eq_map_toPerm σ V₂, selThird_map _ _ _ _ hcR, ← smul_finset_eq_map_toPerm],
      pickSide_smul, ← smul_finset_sdiff, hrc, withPiece_act]
  · simp only [ite_eq_right hb1]
    set p₂ : Finset α → Prop := fun s => 2 * V₂.card / 3 < (V₂.filter fun s' =>
      cQ (.inr s') (.inr s') = cQ (.inr s) (.inr s)).card
    set p₁ : α → Prop := fun y => t < (V₁'.filter fun y' =>
      cQ (.inl y') (.inl y') = cQ (.inl y) (.inl y)).card
    rw [filter_smul_eq σ V₂ (q := p₂) (fun _ => by simp only [hcR, p₂]),
      filter_smul_eq σ V₁' (q := p₁) (fun _ => by simp only [hcL, p₁])]
    generalize V₂.filter p₂ = C₂
    generalize V₁'.filter p₁ = C₁
    simp only [smul_finset_eq_empty, forall_mem_smul_finset, ← Sum.smul_inl, ← Sum.smul_inr, hcQ]
    split_ifs
    · rw [ofColoring_smul σ V₁' hcL, ← smul_finset_sdiff, ← addPiece_smul]; rfl
    · rw [← smul_finset_sdiff, ← smul_finset_sdiff, hrc, withPiece_act]
    · let μ : Equiv.Perm (α ⊕ Finset α) := MulAction.toPerm σ
      have hrel : cQ' = relab2 μ cQ := funext fun a => funext fun b => by
        rw [← smul_inv_smul μ a, ← smul_inv_smul μ b, relab2_smul]; exact hcQ _ _
      have key := ChoiceTree.trans_bind_act (C' := Choice α) μ σ (f := fun q => ⟨[q]⟩) (r := headQ)
        (fun _ => rfl) (headQ_smul σ) (cohCont_smul σ t V₁ V₁' C₁ hrc)
        (cohSoj (C₁.map ⟨Sum.inl, Sum.inl_injective⟩) (C₂.map ⟨Sum.inr, Sum.inr_injective⟩) cQ)
      rwa [← cohSoj_relabel, ← map_inl_smul, ← map_inr_smul, ← hrel] at key

private theorem dlCont_relabel (σ : Equiv.Perm α) (t : ℕ) (V₁ V₁' : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) {d : ℕ} (W : (Fin d → V₂) → ℕ)
    (W' : (Fin d → ↥(σ • V₂)) → ℕ)
    (hW : ∀ y, W' (⇑(smulImageEquiv σ V₂) ∘ y) = W y)
    {rec rec' : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrec : ∀ a b c, rec' (σ • a) (σ • b) (relab2 σ c) = (rec a b c).act σ) (x : List V₂) :
    dlCont t (σ • V₁) (σ • V₁') (σ • V₂) (relab2 σ A) W' rec' (x.map (smulImageEquiv σ V₂)) =
      (dlCont t V₁ V₁' V₂ A W rec x).act σ := by
  let e := smulImageEquiv σ V₂
  have hrc := shrink_smul σ V₂ hrec
  have hWfun : (fun y => W' (⇑e ∘ y)) = W := funext hW
  have hcls (u : V₂) : (cls1 W' (x.map e) (e u)).card = (cls1 W x u).card := by
    rw [← cls1_comp_equiv W' e x u, hWfun, card_map]
  rw [dlCont_eq, dlCont_eq, card_smul_finset]
  refine ite_eq_app (ChoiceTree.act σ)
    ⟨fun h u => hcls u ▸ h _, fun h u' => let ⟨u, hu⟩ := e.surjective u'; hu ▸ hcls u ▸ h u⟩
    (fun _ => ?_) (fun _ => contB_relabel σ t V₁ V₁' V₂ A hrc fun a b => by
      rw [map_inl_smul, map_inr_smul]
      change cohOn (σ • _ ∪ σ • _) _ _ _ = _
      rw [← smul_finset_union]
      exact cohOn_smul σ _ (code_smul σ A (extCells_smul σ V₂ fun u v => by
        rw [← skel2_comp_equiv W' e x u v, hWfun])) a b)
  rw [show selThird (univ : Finset ↥(σ • V₂)) (skel1 W' (x.map e)) =
      (selThird univ (skel1 W x)).map e.toEmbedding by
    rw [← selThird_map univ (skel1 W x) (skel1 W' (x.map e)) e.toEmbedding fun u => by
        rw [Equiv.coe_toEmbedding, ← skel1_comp_equiv W' e x u, hWfun], map_univ_equiv],
    map_smulImageEquiv_subtype, pickSide_smul, ← smul_finset_sdiff, hrc, withPiece_act]

private theorem bstep_relabel (σ : Equiv.Perm α) (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool)
    {rec rec' : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrec : ∀ a b c, rec' (σ • a) (σ • b) (relab2 σ c) = (rec a b c).act σ) :
    bstep t (σ • V₁) (σ • V₂) (relab2 σ A) rec' = (bstep t V₁ V₂ A rec).act σ := by
  rw [bstep_eq, bstep_eq]
  simp only [bigDegs_smul, card_smul_finset]
  by_cases h : (bigDegs t V₁ V₂ A).Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    set d₁ := (bigDegs t V₁ V₂ A).min' h
    simp only [tfDeg_smul, card_smul_finset]
    by_cases hJ : (tfDeg V₁ V₂ A d₁).card = V₂.card.choose (sOf V₂.card d₁)
    · rw [ite_eq_left hJ, ite_eq_left hJ, show fOf (σ • V₂) (relab2 σ A) d₁ =
        fun v => σ • fOf V₂ A d₁ (σ⁻¹ • v) from funext fun v => by
          rw [← fOf_smul σ V₂ A d₁ (σ⁻¹ • v), smul_inv_smul]]
      rfl
    · rw [ite_eq_right hJ, ite_eq_right hJ]
      by_cases hb : IsBase t V₂.card
      · simp only [ite_eq_left hb, ChoiceTree.act_node, enums_smul]
        exact congrArg (ChoiceTree.node _) (funext fun e => by
          rw [← smul_inv_smul σ e]
          simp only [ChoiceTree.act_leaf, Option.smul_some, Sum.smul_inl, inv_smul_smul,
            choiceCells_smul, ofColoring_smul σ V₁ (nbrCode_smul σ A _)])
      · simp only [ite_eq_right hb, image_fOf_smul]
        generalize_proofs hp
        set d' := arity (σ • V₂).card (sOf (σ • V₂).card
            ((bigDegs t (σ • V₁) (σ • V₂) (relab2 σ A)).min' hp))
          (tfDeg (σ • V₁) (σ • V₂) (relab2 σ A)
            ((bigDegs t (σ • V₁) (σ • V₂) (relab2 σ A)).min' hp)).card
        have hd_eq : d' = arity V₂.card (sOf V₂.card d₁) (tfDeg V₁ V₂ A d₁).card := by
          simp only [d', d₁, bigDegs_smul, tfDeg_smul, card_smul_finset]
        clear_value d'
        subst hd_eq
        generalize (tfDeg V₁ V₂ A d₁).image (fOf V₂ A d₁) = H
        generalize arity V₂.card (sOf V₂.card d₁) (tfDeg V₁ V₂ A d₁).card = d
        have hcd := daryCol_smul σ V₂ H d
        rw [bigTwins_smul σ V₂ _ _ hcd]
        simp only [smul_finset_nonempty]
        split_ifs
        · rw [pickSide_smul, ← smul_finset_sdiff, hrec, withPiece_act]
        · let e := smulImageEquiv σ V₂
          have hW (y : Fin d → V₂) := (wlNat_natural e (daryCol (σ • V₂) (σ • H) d) y).symm.trans
            (congrArg (fun f => wlNat f y) (funext hcd))
          simp only [ChoiceTree.act_node]
          exact congrArg₂ ChoiceTree.node (nodeSet_smul σ V₂ _ _ hW _) (funext fun ch => by
            rw [← smul_inv_smul σ ch, inv_smul_smul, decodeV₂_smul]
            exact dlCont_relabel σ t V₁ _ V₂ A _ _ hW hrec _)
  · rw [dite_eq_right h, dite_eq_right h]
    simp only [ChoiceTree.act_leaf, Option.smul_some, Sum.smul_inl, twinPart_smul]

/-- **Bipartite Split-or-Johnson is canonical**: relabeling the input bipartite graph by
`σ : Equiv.Perm α` relabels the choice tree by `ChoiceTree.act σ`. -/
theorem bipartite_split_or_johnson_relabel (σ : Equiv.Perm α) (t : ℕ) (V₁ : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) :
    bsoj t (σ • V₁) (σ • V₂) (relab2 σ A) = (bsoj t V₁ V₂ A).act σ := by
  induction hn : V₂.card using Nat.strong_induction_on generalizing V₁ V₂ A with
  | _ n ih =>
    rw [bsoj_eq t (σ • V₁), bsoj_eq t V₁]
    exact bstep_relabel σ t V₁ V₂ A fun a b c => ite_eq_app (ChoiceTree.act σ)
      (by rw [card_smul_finset, card_smul_finset]) (fun hb => ih b.card (hn ▸ hb) a b c rfl)
      (fun _ => rfl)

/-- Reachability equivariance of `bsoj` under `Equiv.Perm α`. -/
theorem bipartite_split_or_johnson_reach_relabel (σ : Equiv.Perm α) (t : ℕ) (V₁ : Finset α)
    (V₂ : Finset (Finset α)) (A : α → Finset α → Bool) (o : Option (SplitJohnsonOut α)) :
    (bsoj t (σ • V₁) (σ • V₂) (relab2 σ A)).Reach (σ • o) ↔ (bsoj t V₁ V₂ A).Reach o := by
  rw [bipartite_split_or_johnson_relabel, ChoiceTree.reach_act]

/-- Ambient permutations fixing `V₁`, `V₂`, and the entire ambient adjacency function
`A : α → Finset α → Bool` fix the choice tree `bsoj t V₁ V₂ A`. Here `hA : relab2 σ A = A` assumes
preservation of `A` on all of `α × Finset α`, not merely on `V₁ × V₂`, because `CellJohnson`
records store `embed` on ambient vertices as well. -/
theorem bipartite_split_or_johnson_act_of_aut {σ : Equiv.Perm α} {t : ℕ} {V₁ : Finset α}
    {V₂ : Finset (Finset α)} {A : α → Finset α → Bool} (h₁ : σ • V₁ = V₁) (h₂ : σ • V₂ = V₂)
    (hA : relab2 σ A = A) : (bsoj t V₁ V₂ A).act σ = bsoj t V₁ V₂ A := by
  rw [← bipartite_split_or_johnson_relabel, h₁, h₂, hA]

end StepRelabel

/-! ### Cell containment and termination helpers -/

section Corollaries

variable {α : Type*} [DecidableEq α]

private theorem allLeaves_withPiece_cells (D U : Finset α) {T : SplitJohnsonTree α}
    (hT : T.AllLeaves fun o => ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ U) :
    (withPiece D T).AllLeaves fun o => ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ U := by
  refine ChoiceTree.allLeaves_bind (hT.mono fun o ho => ?_)
  rcases o with _ | _ | J'
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
  · intro J hJ
    rw [addPieceOut_inr] at hJ
    exact ho J hJ

private theorem cohCont_cells_subset {t : ℕ} {V₁ V₁' C₁ : Finset α} {V₂ : Finset (Finset α)}
    {rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrec : ∀ {V₁'' V₂'' A''}, V₂''.biUnion id ⊆ V₂.biUnion id → (rec V₁'' V₂'' A'').AllLeaves
      fun o => ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id)
    {o : Option (CohOut (α ⊕ Finset α))}
    (ho : ∀ W₁ W₂ A', o = some (.bip W₁ W₂ A') →
      ∀ B ∈ W₂, B ⊆ V₂.map ⟨Sum.inr, Sum.inr_injective⟩) :
    (cohCont t V₁ V₁' C₁ rec o).AllLeaves fun o' =>
      ∀ J, o' = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id := by
  match o with
  | none =>
    rw [cohCont_none]
    rintro _ ⟨⟩
  | some (.part _) =>
    rw [cohCont_part]
    rintro _ ⟨⟩
  | some (.bip W₁ W₂ A') =>
    rw [cohCont_bip]
    split_ifs
    · rintro _ ⟨⟩
    · exact allLeaves_withPiece_cells _ _ (allLeaves_withPiece_cells _ _
        (allLeaves_withPiece_cells _ _ (hrec fun _ ha => by
          obtain ⟨_, hs, has⟩ := mem_biUnion.mp ha
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hs
          obtain ⟨_, hs', has'⟩ := mem_cellOf.mp has
          obtain ⟨s₀, hs₀, e⟩ := mem_map.mp (ho W₁ W₂ A' rfl B hB hs')
          exact mem_biUnion.mpr ⟨s₀, hs₀, Sum.inr_injective e ▸ has'⟩)))

private theorem bstep_cells_subset {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool}
    {rec : Finset α → Finset (Finset α) → (α → Finset α → Bool) → SplitJohnsonTree α}
    (hrec : ∀ {V₁' V₂' A'}, V₂'.biUnion id ⊆ V₂.biUnion id →
      (rec V₁' V₂' A').AllLeaves fun o =>
        ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id) :
    (bstep t V₁ V₂ A rec).AllLeaves fun o =>
      ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id := by
  have hps {W₁ : Finset α} {S : Finset (Finset α)} (hS : S ⊆ V₂) :
      (pickSide W₁ V₂ S A).biUnion id ⊆ V₂.biUnion id := by
    rw [pickSide_eq]
    split_ifs
    · exact biUnion_subset_biUnion_of_subset_left id hS
    · exact biUnion_subset_biUnion_of_subset_left id sdiff_subset
  have hsh {V₁' V₂' A'} (hU : V₂'.biUnion id ⊆ V₂.biUnion id) :
      (shrink V₂ rec V₁' V₂' A').AllLeaves fun o =>
        ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id := by
    rw [shrink_eq]
    split_ifs
    · exact hrec hU
    · rintro _ ⟨⟩
  rw [bstep_eq]
  by_cases hd : (bigDegs t V₁ V₂ A).Nonempty
  swap
  · rw [dite_eq_right hd]
    rintro _ ⟨⟩
  rw [dite_eq_left hd]
  dsimp only
  split_ifs with hJ hb hS
  · rintro J ⟨⟩ a ha
    exact subset_biUnion_of_mem id ha
  · rintro _ _ _ ⟨⟩
  · exact allLeaves_withPiece_cells _ _ (hrec (hps fun _ hs => by
      rw [bigTwins_eq] at hs
      exact let ⟨u, _, e⟩ := mem_map.mp hs; e ▸ u.property))
  · intro _ _
    dsimp only
    rw [dlCont_eq]
    split_ifs
    · exact allLeaves_withPiece_cells _ _ (hsh (hps fun _ hs =>
        let ⟨w, _, e⟩ := mem_map.mp hs; e ▸ w.property))
    · rw [contB_eq]
      dsimp only
      split_ifs
      · exact allLeaves_withPiece_cells _ _ (hsh (hps (selThird_subset _ _)))
      · rintro _ ⟨⟩
      · exact allLeaves_withPiece_cells _ _
          (hsh (biUnion_subset_biUnion_of_subset_left id sdiff_subset))
      · refine ChoiceTree.allLeaves_bind (ChoiceTree.allLeaves_trans (fun _ => rfl)
          ((cohSoj_bip_subset _ _ _).mono fun o ho => ?_))
        exact cohCont_cells_subset hsh fun W₁ W₂ A' he B hB =>
          ((ho W₁ W₂ A' he).2 B hB).trans (map_subset_map.mpr (filter_subset _ _))

/-- Every Johnson embedding produced by `bsoj t V₁ V₂ A` has all of its ideal-point cells
contained in `V₂.biUnion id`, linking every Johnson leaf directly to the input cell family `V₂`. -/
theorem bsoj_cells_subset (t : ℕ) (V₁ : Finset α) (V₂ : Finset (Finset α))
    (A : α → Finset α → Bool) :
    (bsoj t V₁ V₂ A).AllLeaves fun o =>
      ∀ J, o = some (.inr J) → ∀ a ∈ J.cells, a ⊆ V₂.biUnion id := by
  induction hn : V₂.card using Nat.strong_induction_on generalizing V₁ V₂ A with
  | _ n ih =>
    rw [bsoj_eq]
    refine bstep_cells_subset fun hU => ?_
    split_ifs with hlt
    · exact (ih _ (hn ▸ hlt) _ _ _ rfl).mono fun _ ho J hJ a ha => (ho J hJ a ha).trans hU
    · rintro _ ⟨⟩

/-- When `bigDegs t V₁ V₂ A = ∅`, `bsoj` terminates immediately with `twinPart V₁ V₂ A`. -/
private theorem bsoj_twinPart_of_no_bigDegs {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : bigDegs t V₁ V₂ A = ∅) :
    bsoj t V₁ V₂ A = .leaf (some (.inl (twinPart V₁ V₂ A))) := by
  rw [bsoj_eq, bstep_eq, dite_eq_right (not_nonempty_iff_eq_empty.mpr h)]

/-- When the least large degree `d₁` hits `|V₂|.choose (sOf |V₂| d₁)`, `bsoj` terminates
immediately with the raw `CellJohnson` branch leaf on `tfDeg V₁ V₂ A d₁`. -/
private theorem bsoj_johnson_of_full {t : ℕ} {V₁ : Finset α} {V₂ : Finset (Finset α)}
    {A : α → Finset α → Bool} (h : (bigDegs t V₁ V₂ A).Nonempty)
    (hJ : (tfDeg V₁ V₂ A ((bigDegs t V₁ V₂ A).min' h)).card =
      V₂.card.choose (sOf V₂.card ((bigDegs t V₁ V₂ A).min' h))) :
    bsoj t V₁ V₂ A = .leaf (some (.inr
      ⟨tfDeg V₁ V₂ A ((bigDegs t V₁ V₂ A).min' h), V₂,
        sOf V₂.card ((bigDegs t V₁ V₂ A).min' h),
        fOf V₂ A ((bigDegs t V₁ V₂ A).min' h)⟩)) := by
  rw [bsoj_eq, bstep_eq, dite_eq_left h]
  dsimp only
  rw [ite_eq_left hJ]

end Corollaries

/-! ### Non-vacuity, Johnson, and equivariance witnesses -/

section Witnesses

private example :
    let V₁ : Finset (Fin 0) := ∅
    let V₂ : Finset (Finset (Fin 0)) := ∅
    let A : Fin 0 → Finset (Fin 0) → Bool := fun _ _ => false
    (bsoj 0 V₁ V₂ A).Live ∧ (bsoj 0 V₁ V₂ A).count = 1 ∧
      (bsoj 0 V₁ V₂ A).AllLeaves (ValidOut V₁ 0) := by
  intro V₁ V₂ A
  have hmain := bipartite_split_or_johnson_choiceTree (t := 0) (V₁ := V₁) (V₂ := V₂) (A := A)
    (by simp [V₂]) (by simp [V₂]) (by simp [V₂]) (by simp [V₁]) (by simp [V₁])
  have hcnt : (bsoj 0 V₁ V₂ A).count = 1 := by
    rw [bsoj_twinPart_of_no_bigDegs (by ext d; simp [V₁])]
    rfl
  exact ⟨hmain.1, hcnt, hmain.2.2⟩

private example :
    let V₁ : Finset (Fin 2 ⊕ Fin 1) := (univ : Finset (Fin 2)).map ⟨Sum.inl, Sum.inl_injective⟩
    let V₂ : Finset (Finset (Fin 2 ⊕ Fin 1)) := {{Sum.inr 0}}
    let A : Fin 2 ⊕ Fin 1 → Finset (Fin 2 ⊕ Fin 1) → Bool := fun x s => match x with
      | .inl 0 => decide (Sum.inr 0 ∈ s)
      | _ => false
    (bsoj 1 V₁ V₂ A).Live ∧ (bsoj 1 V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 1 + 2) ^ 2) ∧
      (bsoj 1 V₁ V₂ A).AllLeaves (ValidOut V₁ 1) := by
  intro V₁ V₂ A
  refine bipartite_split_or_johnson_choiceTree (t := 1) (V₁ := V₁) (V₂ := V₂) (A := A)
    (by simp [V₂]) (by simp [V₂]) (by decide) (by decide) fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  have htw : bipTwinClass V₁ V₂ A (.inl i) = {.inl i} := by
    refine Finset.ext fun y => ?_
    simp only [mem_bipTwinClass, V₁, V₂, mem_map, mem_univ, true_and, mem_singleton,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨j, e⟩, hall⟩ => by
        subst e
        have h0 := hall {Sum.inr 0} rfl
        fin_cases i <;> fin_cases j <;> simp [A] at h0 ⊢,
      fun e => ⟨⟨i, e.symm⟩, fun _ hs => by rw [e, hs]⟩⟩
  dsimp only [Function.Embedding.coeFn_mk]
  rw [htw, card_singleton]

private example :
    let V₁ : Finset (Fin 4 ⊕ Fin 3) := (univ : Finset (Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩
    let V₂ : Finset (Finset (Fin 4 ⊕ Fin 3)) := (univ : Finset (Fin 3)).image fun i => {Sum.inr i}
    let A : Fin 4 ⊕ Fin 3 → Finset (Fin 4 ⊕ Fin 3) → Bool := fun x s => match x with
      | .inl i => decide (Sum.inr (⟨i.val % 2, by omega⟩ : Fin 3) ∈ s)
      | .inr _ => false
    let σ : Equiv.Perm (Fin 4 ⊕ Fin 3) := Equiv.swap (.inl 0) (.inl 2)
    (bsoj 3 V₁ V₂ A).Live ∧ (bsoj 3 V₁ V₂ A).count ≤ 2 ^ (128 * (Nat.clog 2 3 + 2) ^ 2) ∧
      (bsoj 3 V₁ V₂ A).AllLeaves (ValidOut V₁ 3) ∧
      bsoj 3 V₁ V₂ A = .leaf (some (.inl (twinPart V₁ V₂ A))) ∧
      bsoj 3 (σ • V₁) (σ • V₂) (relab2 σ A) = (bsoj 3 V₁ V₂ A).act σ := by
  intro V₁ V₂ A σ
  have htw (x : Fin 4 ⊕ Fin 3) (hx : x ∈ V₁) : (bipTwinClass V₁ V₂ A x).card = 2 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    have hset : bipTwinClass V₁ V₂ A (.inl i) =
        (univ.filter fun j : Fin 4 => j.val % 2 = i.val % 2).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      refine Finset.ext fun y => ?_
      simp only [mem_bipTwinClass, V₁, V₂, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨j, e⟩, hall⟩ => ⟨j, by
          have h1 := hall {Sum.inr ⟨i.val % 2, by omega⟩} (mem_image_of_mem _ (mem_univ _))
          simpa [A, ← e, Fin.ext_iff] using h1.symm, e⟩,
        fun ⟨j, hj, e⟩ => ⟨⟨j, e⟩, fun s hs =>
          let ⟨k, _, hk⟩ := mem_image.mp hs; by simp [← e, ← hk, A, hj]⟩⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hset, card_map]
    fin_cases i <;> decide
  have hno : bigDegs 3 V₁ V₂ A = ∅ := eq_empty_iff_forall_notMem.mpr fun d hd => by
    have hcard := (mem_bigDegs.mp hd).2
    have hemp : tfDeg V₁ V₂ A d = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨hx₁, hxtw, _⟩ := mem_tfDeg.mp hx
      have := htw x hx₁
      rw [tw_eq] at hxtw
      omega
    rw [hemp, card_empty] at hcard
    omega
  have hmain := bipartite_split_or_johnson_choiceTree (t := 3) (V₁ := V₁) (V₂ := V₂) (A := A)
    (fun _ ha => by obtain ⟨_, _, rfl⟩ := mem_image.mp ha; exact singleton_nonempty _)
    (fun _ ha _ hb hne => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp ha
      obtain ⟨_, _, rfl⟩ := mem_image.mp hb
      exact disjoint_singleton.mpr fun h => hne (by rw [h]))
    (by decide) (by decide) fun x hx => by rw [htw x hx]; omega
  exact ⟨hmain.1, hmain.2.1, hmain.2.2, bsoj_twinPart_of_no_bigDegs hno,
    bipartite_split_or_johnson_relabel σ 3 V₁ V₂ A⟩

private example :
    let V₁ : Finset (JohnsonVertex 5 2 ⊕ Fin 5) := univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let V₂ : Finset (Finset (JohnsonVertex 5 2 ⊕ Fin 5)) :=
      (univ : Finset (Fin 5)).image fun i => {Sum.inr i}
    let A : JohnsonVertex 5 2 ⊕ Fin 5 → Finset (JohnsonVertex 5 2 ⊕ Fin 5) → Bool := fun q s =>
      match q with
      | .inl v => decide (∃ i ∈ v.val, s = {Sum.inr i})
      | .inr _ => false
    ∃ J, bsoj 6 V₁ V₂ A = .leaf (some (.inr J)) ∧ IsCellJohnson V₁ 6 J ∧
      (∀ a ∈ J.cells, a ⊆ V₂.biUnion id) ∧
      Nonempty (JohnsonEmbedding J.carrier (fun u v => (J.embed u \ J.embed v).card)
        J.cells.card J.subsetSize) := by
  intro V₁ V₂ A
  have hinj : Function.Injective (fun i : Fin 5 =>
      ({Sum.inr i} : Finset (JohnsonVertex 5 2 ⊕ Fin 5))) :=
    fun _ _ h => Sum.inr_injective (singleton_injective h)
  have hcardV₁ : V₁.card = 10 := by
    simp only [V₁, card_map, card_univ, JohnsonVertex, Fintype.card_finset_len, Fintype.card_fin]
    rfl
  have hcardV₂ : V₂.card = 5 := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hdeg (v : JohnsonVertex 5 2) : deg V₂ A (.inl v) = 2 := by
    have hnbr : (V₂.filter fun s => A (.inl v) s = true) = v.val.image fun i => {Sum.inr i} :=
      Finset.ext fun _ => by
        simp only [V₂, mem_filter, mem_image, mem_univ, true_and, A, decide_eq_true_eq]
        exact ⟨fun ⟨_, i, hi, hs⟩ => ⟨i, hi, hs.symm⟩, fun ⟨i, hi, hs⟩ => ⟨⟨i, hs⟩, i, hi, hs.symm⟩⟩
    rw [deg_eq, hnbr, card_image_of_injective _ hinj, v.property]
  have htw (v : JohnsonVertex 5 2) : bipTwinClass V₁ V₂ A (.inl v) = {.inl v} := by
    refine Subset.antisymm (fun _ hq => ?_)
      (singleton_subset_iff.mpr (self_mem_bipTwinClass (mem_map_of_mem _ (mem_univ v))))
    obtain ⟨hq₁, hq₂⟩ := mem_bipTwinClass.mp hq
    obtain ⟨w, _, rfl⟩ := mem_map.mp hq₁
    refine mem_singleton.mpr (congrArg Sum.inl (Subtype.ext (Finset.ext fun i => ?_)))
    simpa [A, hinj.eq_iff] using (hq₂ {Sum.inr i} (mem_image_of_mem _ (mem_univ i))).symm
  have htf : tfDeg V₁ V₂ A 2 = V₁ := Finset.ext fun _ => by
    simp only [mem_tfDeg, and_iff_left_iff_imp]
    intro hq
    obtain ⟨v, _, rfl⟩ := mem_map.mp hq
    exact ⟨by simp only [Function.Embedding.coeFn_mk, tw_eq, htw, card_singleton], hdeg v⟩
  have hbig : bigDegs 6 V₁ V₂ A = {2} := Finset.ext fun d => by
    simp only [mem_bigDegs, mem_singleton]
    refine ⟨fun ⟨⟨_, hq, hd⟩, _⟩ => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := mem_map.mp hq
      exact hd.symm.trans (hdeg v)
    · rintro rfl
      refine ⟨⟨.inl ⟨{0, 1}, by decide⟩, mem_map_of_mem _ (mem_univ _), hdeg _⟩, ?_⟩
      rw [htf, hcardV₁]
      decide
  have hne : (bigDegs 6 V₁ V₂ A).Nonempty := hbig ▸ singleton_nonempty 2
  have hJ : (tfDeg V₁ V₂ A ((bigDegs 6 V₁ V₂ A).min' hne)).card =
      V₂.card.choose (sOf V₂.card ((bigDegs 6 V₁ V₂ A).min' hne)) := by
    rw [show (bigDegs 6 V₁ V₂ A).min' hne = 2 by simp [hbig], htf, hcardV₁, hcardV₂, sOf_eq]
    decide
  have heq := bsoj_johnson_of_full hne hJ
  have hval := (bipartite_split_or_johnson_choiceTree (t := 6) (V₁ := V₁) (V₂ := V₂) (A := A)
    (fun _ ha => let ⟨_, _, e⟩ := mem_image.mp ha
      e ▸ singleton_nonempty _)
    (fun _ ha _ hb hne => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp ha
      obtain ⟨_, _, rfl⟩ := mem_image.mp hb
      exact disjoint_singleton.mpr fun h => hne (by rw [h]))
    (by omega) (by omega) (fun _ hq => by
      obtain ⟨_, _, rfl⟩ := mem_map.mp hq
      simpa only [Function.Embedding.coeFn_mk, htw, card_singleton] using (by decide : 1 ≤ 6))).2.2
  have hcells := bsoj_cells_subset 6 V₁ V₂ A
  rw [heq] at hval hcells
  exact ⟨_, heq, hval, hcells _ rfl, hval.toJohnsonEmbedding⟩

end Witnesses

end Cslib.Combinatorics.SplitOrJohnson
