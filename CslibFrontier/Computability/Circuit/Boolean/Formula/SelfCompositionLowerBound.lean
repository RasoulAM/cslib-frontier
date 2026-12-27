/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Foundations.Data.BitString.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.Formula.Counting
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Computability.Circuit.Boolean.Spira
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.BitString.EssentialVars
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Basic
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaf-Size Lower Bounds for Random Self-Composition

Question 7.4 of [ChukhinKulikovMihajlinSmal2026] asks how lower bounds for the 1-out-of-`k` KW
game or for dense restrictions can be used for ordinary composition `f ⋄ g`. Motivated by it,
this module proves leaf-size lower bounds for the self-composition `g ⋄ g`
(`BooleanFunction.blockCompose g g`) of a random `g`.

* **Section 1** extracts a sensitive edge from every non-constant block under an arbitrary
  restriction (`Cslib.Circuits.Boolean.formulaSize_le_formulaSize_blockCompose_comp_fill`) and
  derives the worst-case bound `n * formulaSize f ≤ formulaSize (f ⋄ g)` whenever `g` depends on
  all `n` coordinates (`Cslib.Circuits.Boolean.mul_formulaSize_le_formulaSize_blockCompose`).
* **Section 2** bounds the average over uniform `g` of the probability that a block of a random
  restriction `R_p` makes `g` constant.
* **Section 3** combines all-row survival with Håstad's quadratic shrinkage ([Hastad1998], via
  `Hastad.expected_formulaSize_restrict_le`) and a count of functions with a cheap cut
  decomposition (`card_formulaSize_le`). For any `ε > 0` and all large `n`, at least a `1 - ε`
  fraction of `g : BooleanFunction n` satisfy: whenever `Φ_top.bind ψ` computes `g ⋄ g` and the
  top formula `Φ_top` has depth `p_cut ≤ n - 10 * ⌈log₂ n⌉`, the cut subformulas `ψ r` (not
  necessarily distinct) have total leaf size at least `n ^ 2 * 2 ^ n / (log₂ n) ^ 5`. The cut
  `p_cut = 0` with one part gives the same bound on `formulaSize (g ⋄ g)`.

**Scope note.** These results are original; [Hastad1998] is used for `p ^ 2` shrinkage. Question
7.4 itself remains open and is not claimed here.

## Main results

* `Cslib.Circuits.Boolean.formulaSize_le_formulaSize_blockCompose_comp_fill`: outer projection
  under any restriction leaving all `m` inner blocks non-constant.
* `Cslib.Circuits.Boolean.mul_formulaSize_le_formulaSize_blockCompose`: multiplicative bound
  `n * formulaSize f ≤ formulaSize (f ⋄ g)` when `g` depends on every coordinate, tight for
  `g = AND_n`.
* `Cslib.Circuits.Boolean.selfComposition_cutSharing_leafSize_lower_bound_density`: with density
  `1 - ε`, every cut of `g ⋄ g` below a shallow top formula has total leaf size at least
  `n ^ 2 * 2 ^ n / (log₂ n) ^ 5`.
* `Cslib.Circuits.Boolean.selfComposition_formulaSize_lower_bound_density`: with density `1 - ε`,
  `formulaSize (g ⋄ g) ≥ n ^ 2 * 2 ^ n / (log₂ n) ^ 5`.

## References

* [N. Chukhin, A. S. Kulikov, I. Mihajlin and A. V. Smal, *Solving One of Many Instances is
  Almost as Hard as Solving One*][ChukhinKulikovMihajlinSmal2026], Question 7.4
  (`arXiv:2611.36230v1`, Section 7, p. 23, PDF p. 24; STOC submission 865).
* [J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*, SIAM J. Comput. 27(1),
  48–64 (1998)][Hastad1998], Theorem 7.1 (author's PDF p. 9).
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad Cslib.BitString
open Finset Filter Function

/-! ### Section 1: Sensitive edges under restrictions and the multiplicative bound -/

private theorem eval_flip_edge {n : ℕ} (g : BooleanFunction n) (x₀ : BitString n) (j : Fin n)
    (hdiff : g (update x₀ j false) ≠ g (update x₀ j true)) (b : Bool) :
    g (update x₀ j (b ^^ g (update x₀ j false))) = b := by
  cases h0 : g (update x₀ j false) <;> cases h1 : g (update x₀ j true) <;> cases b <;>
    simp_all

private theorem block_fill {m n : ℕ}
    (ρ : PartialAssignment (Fin (m * n))) (w : BitString (m * n)) (i : Fin m) :
    BitString.block (ρ.fill w) i =
      PartialAssignment.fill (BitString.block ρ i) (BitString.block w i) := rfl

private theorem exists_blockCompose_edge_subst {m n : ℕ}
    (g : BooleanFunction n) (ρ : PartialAssignment (Fin (m * n)))
    (hsurv : ∀ i : Fin m, ∃ u v : BitString n,
      g (PartialAssignment.fill (BitString.block ρ i) u) ≠
        g (PartialAssignment.fill (BitString.block ρ i) v)) :
    ∃ σ : Fin (m * n) → Formula signature m,
      (∀ u, (σ u).leafSize ≤ 1) ∧
      ∀ (f : BooleanFunction m) (z : BitString m),
        BooleanFunction.blockCompose f g (ρ.fill fun u => (σ u).eval interpretation z) = f z := by
  classical
  have hrow (i : Fin m) : ∃ (j : Fin n) (y₀ : BitString n),
      g (PartialAssignment.fill (BitString.block ρ i) (update y₀ j false)) ≠
        g (PartialAssignment.fill (BitString.block ρ i) (update y₀ j true)) := by
    obtain ⟨u, v, huv⟩ := hsurv i
    let h : BitString n → Bool := fun x => g (PartialAssignment.fill (BitString.block ρ i) x)
    obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty (s := essVars h) fun he =>
      huv (eq_of_agree_on_essVars h fun j hj => by simp [he] at hj)
    obtain ⟨y, hy⟩ := (mem_essVars_iff h j).mp hj
    refine ⟨j, y, fun heq => hy ?_⟩
    have hself : update y j (y j) = y := update_eq_self j y
    cases hyj : y j <;> rw [hyj] at hself <;> simp only [h, Bool.not_false, Bool.not_true]
    · rwa [hself] at heq
    · rw [hself] at heq
      exact heq.symm
  choose j_fn y_fn hy_diff using hrow
  let r : Fin m → Bool := fun i =>
    g (PartialAssignment.fill (BitString.block ρ i) (update (y_fn i) (j_fn i) false))
  let σ : Fin (m * n) → Formula signature m := fun u =>
    let p := finProdFinEquiv.symm u
    if p.2 = j_fn p.1 then (if r p.1 then (Formula.input p.1).not else Formula.input p.1)
    else Formula.const (y_fn p.1 p.2)
  refine ⟨σ, ?_, ?_⟩
  · intro u
    dsimp only [σ]
    split_ifs <;> simp [Formula.not, Formula.const]
  · intro f z
    rw [BooleanFunction.blockCompose_apply]
    congr 1 with i : 1
    rw [block_fill]
    have hblk : BitString.block (fun u => (σ u).eval interpretation z) i =
        update (y_fn i) (j_fn i) (z i ^^ r i) := by
      funext b
      simp only [BitString.block_apply, σ, Equiv.symm_apply_apply]
      by_cases hb : b = j_fn i
      · subst hb
        cases r i <;> simp [update]
      · simp [hb, update]
    rw [hblk]
    exact eval_flip_edge (fun x => g (PartialAssignment.fill (BitString.block ρ i) x))
      (y_fn i) (j_fn i)
      (hy_diff i) (z i)

/-- Under any restriction `ρ` leaving all `m` inner blocks non-constant,
`L(f) ≤ L((f ⋄ g) ∘ ρ.fill)`. -/
theorem formulaSize_le_formulaSize_blockCompose_comp_fill {m n : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n) (ρ : PartialAssignment (Fin (m * n)))
    (hsurv : ∀ i : Fin m, ∃ u v : BitString n,
      g (PartialAssignment.fill (BitString.block ρ i) u) ≠
        g (PartialAssignment.fill (BitString.block ρ i) v)) :
    formulaSize f ≤ formulaSize (BooleanFunction.blockCompose f g ∘ ρ.fill) := by
  obtain ⟨σ, hσ_leaf, hσ_eval⟩ := exists_blockCompose_edge_subst g ρ hsurv
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose f g ∘ ρ.fill)
  have hcomp : (F.bind σ).Computes interpretation f := fun z => by
    rw [Formula.eval_bind, hF, comp_apply, hσ_eval f z]
  exact (formulaSize_le hcomp).trans ((F.leafSize_bind_le hσ_leaf).trans hFL.le)

/-- Multiplicative leaf-size lower bound `n * L(f) ≤ L(f ⋄ g)` whenever `g` depends on every
coordinate `j : Fin n`. It is tight for `g = AND_n`. -/
theorem mul_formulaSize_le_formulaSize_blockCompose {m n : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n)
    (hess : ∀ j : Fin n, ∃ x : BitString n, g (update x j false) ≠ g (update x j true)) :
    n * formulaSize f ≤ formulaSize (BooleanFunction.blockCompose f g) := by
  classical
  choose x hx using hess
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose f g)
  let colBits : Fin n → Finset (Fin (m * n)) := fun j =>
    Finset.univ.filter fun u => (finProdFinEquiv.symm u).2 = j
  have hcol_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint colBits :=
    fun j₁ _ j₂ _ hj => Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
      hj (((Finset.mem_filter.mp hu₁).2).symm.trans (Finset.mem_filter.mp hu₂).2)
  have hcol_le (j : Fin n) : formulaSize f ≤ F.leafSizeIn (colBits j) := by
    let ρ := PartialAssignment.outside (colBits j) fun u => x j (finProdFinEquiv.symm u).2
    have hrow (i : Fin m) (c : Bool) :
        PartialAssignment.fill (BitString.block ρ i) (fun _ => c) = update (x j) j c := by
      funext b
      simp only [ρ, colBits, BitString.block_apply, PartialAssignment.outside,
        PartialAssignment.fill, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply]
      by_cases hb : b = j
      · subst hb
        simp
      · simp [hb]
    refine (formulaSize_le_formulaSize_blockCompose_comp_fill f g ρ fun i =>
      ⟨fun _ => false, fun _ => true, by rw [hrow i false, hrow i true]; exact hx j⟩).trans ?_
    exact (formulaSize_comp_fill_le_leafSizeIn hF ρ).trans_eq (by simp [ρ])
  calc
    n * formulaSize f = ∑ _j : Fin n, formulaSize f := by simp
    _ ≤ ∑ j : Fin n, F.leafSizeIn (colBits j) := Finset.sum_le_sum fun j _ => hcol_le j
    _ ≤ F.leafSize := F.sum_leafSizeIn_le_leafSize hcol_disj
    _ = formulaSize (BooleanFunction.blockCompose f g) := hFL

/-! ### Section 2: Row survival under random restrictions -/

private def rowConst {n : ℕ} (g : BooleanFunction n) : Finset (PartialAssignment (Fin n)) :=
  Finset.univ.filter fun ρ₁ => ∀ u v : BitString n, g (ρ₁.fill u) = g (ρ₁.fill v)

/-- Under `R_p` each block of an `m × n` restriction is itself distributed as `R_p`. -/
private theorem rpProb_block_mem {m n : ℕ} (p : ℝ) (i : Fin m)
    (E : Finset (PartialAssignment (Fin n))) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (m * n)) =>
      BitString.block ρ i ∈ E) = rpProb p E := by
  classical
  let emb : Fin n ↪ Fin (m * n) :=
    ⟨fun j => finProdFinEquiv (i, j), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  have h := sum_rpWeight_mul_comp_embedding p emb fun q => if q ∈ E then (1 : ℝ) else 0
  have hb (ρ : PartialAssignment (Fin (m * n))) : ρ ∘ emb = BitString.block ρ i := rfl
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, hb] at h
  simpa only [rpProb, rpWeight, Finset.sum_filter] using h

private theorem rpProb_exists_rowConst_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : BooleanFunction n) :
    rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
        ∃ i : Fin n, BitString.block ρ i ∈ rowConst g) ≤
      (n : ℝ) * rpProb p (rowConst g) := by
  let ev : Fin n → Finset (PartialAssignment (Fin (n * n))) := fun i =>
    Finset.univ.filter fun ρ => BitString.block ρ i ∈ rowConst g
  have hsub :
      (Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
          ∃ i : Fin n, BitString.block ρ i ∈ rowConst g) ⊆ Finset.univ.biUnion ev := by
    intro ρ hρ
    rcases (Finset.mem_filter.mp hρ).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  calc
    rpProb p _ ≤ rpProb p (Finset.univ.biUnion ev) := rpProb_mono hp0 hp1 hsub
    _ ≤ ∑ i : Fin n, rpProb p (ev i) := rpProb_biUnion_le hp0 hp1 Finset.univ ev
    _ = ∑ _i : Fin n, rpProb p (rowConst g) :=
        Finset.sum_congr rfl fun i _ => rpProb_block_mem p i (rowConst g)
    _ = (n : ℝ) * rpProb p (rowConst g) := by simp

private theorem rpExpect_half_pow_free {n : ℕ} (p : ℝ) :
    rpExpect (n := n) p (fun ρ₁ => (1 / 2 : ℝ) ^ ρ₁.free.card) = (1 - p / 2) ^ n := by
  simpa only [rpExpect, Finset.univ_inter, Finset.card_univ, Fintype.card_fin,
    show 1 - p + p * (1 / 2) = 1 - p / 2 by ring] using
    sum_rpWeight_mul_pow_card_inter_free p (1 / 2) (Finset.univ : Finset (Fin n))

private theorem card_filter_rowConst_le {n : ℕ} (ρ₁ : PartialAssignment (Fin n)) :
    (Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card ≤
      2 * 2 ^ (2 ^ n - 2 ^ ρ₁.free.card) := by
  classical
  let agreeSet : Finset (BitString n) := Finset.univ.filter fun x => ρ₁.Agrees x
  have hagree_card : agreeSet.card = 2 ^ ρ₁.free.card := SubcubePartition.card_filter_agrees ρ₁
  have hsub :
      (Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g) ⊆
        (Finset.univ : Finset (Bool × (↥agreeSetᶜ → Bool))).image
          fun pair : Bool × (↥agreeSetᶜ → Bool) => fun x =>
            if hx : x ∈ agreeSet then pair.1 else pair.2 ⟨x, Finset.mem_compl.mpr hx⟩ := by
    intro g hg
    have hconst : ∀ u v : BitString n, g (ρ₁.fill u) = g (ρ₁.fill v) := by
      simpa [rowConst, Finset.mem_filter] using hg
    refine Finset.mem_image.mpr ⟨(g (ρ₁.fill (fun _ => false)),
      fun x => g x.val), Finset.mem_univ _, funext fun x => ?_⟩
    by_cases hx : x ∈ agreeSet
    · have hfill : ρ₁.fill x = x := (ρ₁.agrees_iff_fill_eq).mp (Finset.mem_filter.mp hx).2
      simp only [hx, ↓reduceDIte]
      rw [← hfill, hconst x (fun _ => false)]
    · simp only [hx, ↓reduceDIte]
  refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Finset.card_compl, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, hagree_card]

private theorem sum_rpProb_rowConst_le {n k₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n) ≤
      (2 : ℝ) ^ (k₀ + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
  have hswap :
      ∑ g : BooleanFunction n, rpProb p (rowConst g) =
        ∑ ρ₁ : PartialAssignment (Fin n), rpWeight p ρ₁ *
          ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) := by
    simp only [rpProb, Finset.card_filter, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one,
      ← Finset.sum_filter]
    exact Finset.sum_comm' (fun _ _ => by simp)
  have hpt (ρ₁ : PartialAssignment (Fin n)) :
      ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
          (2 : ℝ) ^ (2 ^ n) ≤
        (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
    have hdiv : ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
        (2 : ℝ) ^ (2 ^ n) ≤ 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
      have hle : 2 ^ ρ₁.free.card ≤ 2 ^ n :=
        Nat.pow_le_pow_right two_pos (by simpa using Finset.card_le_univ ρ₁.free)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (2 * (2 : ℝ) ^ (2 ^ n - 2 ^ ρ₁.free.card)) * (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
            gcongr; exact_mod_cast card_filter_rowConst_le ρ₁
        _ = 2 * (2 : ℝ) ^ (2 ^ n) := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    refine hdiv.trans ?_
    by_cases hk : ρ₁.free.card ≤ k₀
    · have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        norm_cast
        have hp : 2 ^ (ρ₁.free.card + 1) ≤ 2 ^ (k₀ + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        simpa [pow_succ, Nat.mul_comm] using hp
      have hle2 : 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) ≤ 2 :=
        div_le_self (by norm_num) (by exact_mod_cast Nat.one_le_two_pow)
      linarith [hle2, h2, show (0 : ℝ) ≤ 2 / (2 : ℝ) ^ (2 ^ k₀) by positivity]
    · have hk' : k₀ ≤ ρ₁.free.card := Nat.le_of_not_ge hk
      have hmono : (2 : ℝ) ^ (2 ^ k₀) ≤ (2 : ℝ) ^ (2 ^ ρ₁.free.card) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk')
      have h2 : 2 / (2 : ℝ) ^ (2 ^ ρ₁.free.card) ≤ 2 / (2 : ℝ) ^ (2 ^ k₀) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hmono
      linarith [h2, show (0 : ℝ) ≤ (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card by positivity]
  calc
    (∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n)
        = rpExpect p (fun ρ₁ =>
            ((Finset.univ.filter fun g : BooleanFunction n => ρ₁ ∈ rowConst g).card : ℝ) /
              (2 : ℝ) ^ (2 ^ n)) := by
          rw [hswap, div_eq_inv_mul, Finset.mul_sum, rpExpect]
          refine Finset.sum_congr rfl fun ρ₁ _ => by ring
    _ ≤ rpExpect p (fun ρ₁ => (2 : ℝ) ^ (k₀ + 1) * (1 / 2 : ℝ) ^ ρ₁.free.card +
          2 / (2 : ℝ) ^ (2 ^ k₀)) := rpExpect_mono hp0 hp1 hpt
    _ = (2 : ℝ) ^ (k₀ + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k₀) := by
          rw [rpExpect_add, rpExpect_const_mul, rpExpect_half_pow_free, rpExpect_const]

/-! ### Section 3: Shrinkage, counting and cut decompositions -/

private theorem eventually_good_survival_count :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let p := 4 * Real.log (n : ℝ) / (n : ℝ)
      0 < p ∧ p ≤ 1 / 5 ∧
      ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (136 / ε)
  filter_upwards [eventually_ge_atTop 16,
    Nat.eventually_add_mul_log_le (a := 0) (c := 25) (b := 2) one_lt_two,
    Nat.eventually_add_mul_log_le (a := K) (c := K) (b := 2) one_lt_two]
    with n hn16 hlog_le hlin_K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp0 : 0 < p := div_pos (by positivity) hn_pos
  have hlog_le_clog : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) :=
    Real.log_le_of_le_two_pow hn_pos (by exact_mod_cast Nat.le_pow_clog one_lt_two n)
  have hclog_nat : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hclog_nat
  have hlog4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
  have hp15 : p ≤ 1 / 5 := by
    dsimp only [p]
    rw [div_le_iff₀ hn_pos]
    have hadd : (25 * (Nat.log 2 n : ℝ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 25 * Nat.log 2 n ≤ n)
    nlinarith [hlog_le_clog, hclog_le, show (4 : ℝ) ≤ (Nat.log 2 n : ℝ) by exact_mod_cast hlog4]
  have hp1 : p ≤ 1 := by linarith
  let m0 := 4 * Nat.clog 2 n + 4
  let k0 := Nat.clog 2 m0
  have havg := sum_rpProb_rowConst_le (n := n) (k₀ := k0) hp0.le hp1
  have hm0_le : m0 ≤ 2 ^ k0 := Nat.le_pow_clog one_lt_two m0
  have hk0_le : 2 ^ k0 ≤ 2 * m0 := Nat.pow_clog_le_mul one_lt_two (by dsimp [m0]; omega)
  have hpow_n : (1 - p / 2) ^ n ≤ 1 / (n : ℝ) ^ 2 := by
    have hp2_le : p / 2 ≤ 1 := by linarith
    have hlog_eq : 2 * Real.log (n : ℝ) ≤ (n : ℝ) * (p / 2) := by
      dsimp [p]; field_simp; norm_num
    have hexp_le := Real.one_sub_pow_le_exp hp2_le hlog_eq
    calc (1 - p / 2) ^ n ≤ Real.exp (-((2 : ℕ) * Real.log (n : ℝ))) := mod_cast hexp_le
      _ = 1 / (n : ℝ) ^ 2 := by rw [Real.exp_neg_natCast_mul_log 2 hn_pos, one_div]
  have hpow_k0 : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 ^ k0) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog one_lt_two n
    calc (n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ Nat.clog 2 n) ^ 4 := by gcongr
      _ = (2 : ℝ) ^ (4 * Nat.clog 2 n) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2 : ℝ) ^ (2 ^ k0) := by gcongr <;> [norm_num; omega]
  have hn_avg : (n : ℝ) * ((∑ g : BooleanFunction n, rpProb p (rowConst g)) / (2 : ℝ) ^ (2 ^ n)) ≤
      (4 * (m0 : ℝ) + 2) / (n : ℝ) := by
    have hpow_nonneg : 0 ≤ (1 - p / 2) ^ n := pow_nonneg (by linarith) n
    have hk0_real : (2 : ℝ) ^ (k0 + 1) ≤ 4 * (m0 : ℝ) := by
      rw [pow_succ]; exact_mod_cast (by omega : 2 ^ k0 * 2 ≤ 4 * m0)
    have hmul_fst : (2 : ℝ) ^ (k0 + 1) * (1 - p / 2) ^ n ≤ (4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul hk0_real hpow_n hpow_nonneg (by positivity)
    have hmul_snd : 2 / (2 : ℝ) ^ (2 ^ k0) ≤ 2 / (n : ℝ) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_k0
    calc (n : ℝ) * _ ≤ (n : ℝ) * ((2 : ℝ) ^ (k0 + 1) * (1 - p / 2) ^ n + 2 / (2 : ℝ) ^ (2 ^ k0)) :=
          mul_le_mul_of_nonneg_left havg hn_pos.le
      _ ≤ (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 4) := by gcongr
      _ ≤ (4 * (m0 : ℝ) + 2) / (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hsq : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        have h3 : 2 / (n : ℝ) ^ 4 ≤ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        calc (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 4)
            ≤ (n : ℝ) * ((4 * (m0 : ℝ)) * (1 / (n : ℝ) ^ 2) + 2 / (n : ℝ) ^ 2) := by gcongr
          _ = (4 * (m0 : ℝ) + 2) / (n : ℝ) := by field_simp [hn_pos.ne']
  have hK_eps : 2 * ((4 * (m0 : ℝ) + 2) / (n : ℝ)) ≤ ε / 2 := by
    have hm0 : 4 * (m0 : ℝ) + 2 ≤ 34 * ((Nat.log 2 n : ℝ) + 1) := by
      exact_mod_cast (by dsimp only [m0]; omega : 4 * m0 + 2 ≤ 34 * (Nat.log 2 n + 1))
    have hKn : (K : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ n := by
      exact_mod_cast (by linarith : K * (Nat.log 2 n + 1) ≤ n)
    have hKε : 136 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    rw [mul_div_assoc', div_le_div_iff₀ hn_pos two_pos]
    nlinarith [mul_le_mul_of_nonneg_left hKn hε.le,
      mul_lt_mul_of_pos_right hKε (by positivity : (0 : ℝ) < (Nat.log 2 n : ℝ) + 1)]
  have hmarkov := (Finset.card_nsmul_le_sum (Finset.univ.filter fun g : BooleanFunction n =>
      (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)) (fun g => (n : ℝ) * rpProb p (rowConst g))
      (1 / 2) fun g hg => (Finset.mem_filter.mp hg).2.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
      mul_nonneg hn_pos.le (rpProb_nonneg hp0.le hp1 _))
  rw [nsmul_eq_mul, ← Finset.mul_sum] at hmarkov
  refine ⟨hp0, hp15, ?_⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  calc ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ)
      ≤ 2 * ((n : ℝ) * ∑ g : BooleanFunction n, rpProb p (rowConst g)) := by linarith
    _ = (2 * ((n : ℝ) * ((∑ g : BooleanFunction n, rpProb p (rowConst g)) /
          (2 : ℝ) ^ (2 ^ n)))) * (2 : ℝ) ^ (2 ^ n) := by field_simp [h2n_pos.ne']
    _ ≤ (2 * ((4 * (m0 : ℝ) + 2) / (n : ℝ))) * (2 : ℝ) ^ (2 ^ n) := by gcongr
    _ ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by gcongr

/-- A count of at most `2 ^ (2 ^ n - m)` is at most an `ε / 2` fraction of the `n`-bit functions
once `2 / ε ≤ 2 ^ m`. -/
private theorem cast_le_half_eps_of_le_pow {n m c : ℕ} {ε : ℝ} (hε : 0 < ε) (hm : m ≤ 2 ^ n)
    (hc : c ≤ 2 ^ (2 ^ n - m)) (hεm : 2 / ε ≤ (2 : ℝ) ^ m) :
    (c : ℝ) ≤ ε / 2 * (2 : ℝ) ^ (2 ^ n) := by
  have hcm : (c : ℝ) * 2 ^ m ≤ 2 ^ (2 ^ n) := by
    exact_mod_cast (Nat.mul_le_mul_right _ hc).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hm])
  have h1 : 1 ≤ ε / 2 * (2 : ℝ) ^ m := by
    rw [div_le_iff₀ hε] at hεm
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hcm (by positivity : (0 : ℝ) ≤ ε / 2)]

/-- `log₂ n` is at most one more than its floor. -/
private theorem logb_le_natLog_add_one {n : ℕ} (hn : (0 : ℝ) < n) :
    Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  exact (Real.logb_le_logb_of_le one_lt_two hn hpow.le).trans_eq <| by
    simpa [Nat.cast_add, Nat.cast_one] using Real.logb_two_pow (Nat.log 2 n + 1)

private theorem div_logb_le_natDiv {n : ℕ}
    (hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (h2n_big : (1000 : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤
      ((2 ^ n / (8 * (Nat.log 2 n + 4)) : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hlog_lb; norm_num at hlog_lb
    · exact_mod_cast Nat.pos_of_ne_zero hn0
  let a := Real.logb 2 (n : ℝ)
  have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) hlog_lb
  have hlog_nat : (Nat.log 2 n : ℝ) ≤ a := Real.natLog_le_logb n 2
  have ha_lt : a ≤ (Nat.log 2 n : ℝ) + 1 := logb_le_natLog_add_one hn_pos
  let d := 8 * (Nat.log 2 n + 4)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_le : (d : ℝ) ≤ 9 * a := by
    dsimp only [d]
    cast_linarith [hlog_nat, hlog_lb]
  have hlt_nat : 2 ^ n < (2 ^ n / d + 1) * d := by
    calc 2 ^ n < d * (2 ^ n / d + 1) := Nat.lt_mul_div_succ (2 ^ n) (by positivity)
      _ = (2 ^ n / d + 1) * d := Nat.mul_comm _ _
  have hlt_real : (2 ^ n : ℝ) < ((2 ^ n / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
    cast_linarith [hlt_nat]
  have hlt : (2 ^ n : ℝ) / (d : ℝ) - 1 < ((2 ^ n / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; linarith
  have h1 : (2 ^ n : ℝ) / (9 * a) ≤ (2 ^ n : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
  have hdiff : (2 : ℝ) ^ n / (9 * a) - (2 : ℝ) ^ n / (10 * a) = (2 : ℝ) ^ n / (90 * a) := by
    field_simp; ring
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n / (90 * a) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    linarith [h2n_big, ha_lt, show (0 : ℝ) ≤ (Nat.log 2 n : ℝ) by positivity]
  linarith [hlt, h1, hdiff, hge1]

private theorem shrinkage_algebra_for_sum {n : ℕ} {p S_leaf S_cnt T_val : ℝ}
    (hp0 : 0 < p)
    (hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hp_bound : p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ))
    (hT_ge : (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤ T_val)
    (hSleaf_nonneg : 0 ≤ S_leaf) (hS_nonneg : 0 ≤ S_cnt)
    (hT_le_sum : T_val / 2 ≤
      12000 * p ^ 2 * S_leaf * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
      2 * p * Real.sqrt (S_cnt * S_leaf))
    (hS_small : S_cnt ≤ T_val / 4) :
    ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤ S_leaf := by
  let a := Real.logb 2 (n : ℝ)
  have ha1 : 1 ≤ a := le_trans (by norm_num) hlog_lb
  have ha_pos : 0 < a := by linarith
  have hsqrt_a : 1 ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha1
  have habs : 2 * p * Real.sqrt (S_cnt * S_leaf) ≤ p ^ 2 * S_leaf + S_cnt := by
    have hsq : 0 ≤ (p * Real.sqrt S_leaf - Real.sqrt S_cnt) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (S_cnt * S_leaf) = Real.sqrt S_cnt * Real.sqrt S_leaf :=
      Real.sqrt_mul hS_nonneg S_leaf
    nlinarith [hsq, hmul, Real.sq_sqrt hS_nonneg, Real.sq_sqrt hSleaf_nonneg]
  have hquad : p ^ 2 * S_leaf ≤ p ^ 2 * S_leaf * a * Real.sqrt a :=
    (le_mul_of_one_le_right (by positivity) ha1).trans
      (le_mul_of_one_le_right (by positivity) hsqrt_a)
  have hquarter : (2 : ℝ) ^ n / (40 * a) ≤ 12001 * p ^ 2 * S_leaf * a * Real.sqrt a := by
    have : (2 : ℝ) ^ n / (40 * a) = ((2 : ℝ) ^ n / (10 * a)) / 4 := by ring
    linarith [hT_le_sum, hS_small, habs, hquad, hT_ge, this]
  have hp_sq : 12001 * p ^ 2 * S_leaf * a * Real.sqrt a ≤
      192016 * a ^ 3 * Real.sqrt a * S_leaf / (n : ℝ) ^ 2 := by
    calc 12001 * p ^ 2 * S_leaf * a * Real.sqrt a
        ≤ 12001 * (4 * a / (n : ℝ)) ^ 2 * S_leaf * a * Real.sqrt a := by gcongr
      _ = 192016 * a ^ 3 * Real.sqrt a * S_leaf / (n : ℝ) ^ 2 := by ring
  have hsqrt_big : (10 ^ 7 : ℝ) ≤ Real.sqrt a := by
    have h14 : ((10 ^ 7 : ℝ)) ^ 2 ≤ a := by linarith [hlog_lb]
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 ^ 7)] using Real.sqrt_le_sqrt h14
  have hmul_big : 40 * 192016 * a ^ 4 * Real.sqrt a ≤ a ^ 5 := by
    have hprod : 40 * 192016 ≤ Real.sqrt a := le_trans (by norm_num) hsqrt_big
    calc 40 * 192016 * a ^ 4 * Real.sqrt a
        ≤ Real.sqrt a * a ^ 4 * Real.sqrt a := by gcongr
      _ = a ^ 4 * (Real.sqrt a * Real.sqrt a) := by ring
      _ = a ^ 4 * a := by rw [Real.mul_self_sqrt ha_pos.le]
      _ = a ^ 5 := by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hlog_lb; norm_num at hlog_lb
    · exact_mod_cast Nat.pos_of_ne_zero hn0
  have hscaled : (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (40 * 192016 * a ^ 4 * Real.sqrt a) * S_leaf := by
    have hdiv_le := hquarter.trans hp_sq
    rw [div_le_div_iff₀ (mul_pos (by norm_num) ha_pos) (sq_pos_of_pos hn_pos)] at hdiv_le
    nlinarith [hdiv_le]
  rw [div_le_iff₀ (pow_pos ha_pos 5)]
  have hmul_comm : (40 * 192016 * a ^ 4 * Real.sqrt a) * S_leaf ≤ S_leaf * a ^ 5 := by
    rw [mul_comm S_leaf]
    exact mul_le_mul_of_nonneg_right hmul_big hSleaf_nonneg
  exact hscaled.trans hmul_comm

/-- If every row of `g ⋄ g` stays non-constant with probability at least `1 / 2`, a nonnegative
quantity that is at least `c` whenever all rows survive has expectation at least `c / 2`. -/
private theorem half_le_rpExpect_of_all_rows_survive {n : ℕ} {p c : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (g : BooleanFunction n) (hbad : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2)
    {f : PartialAssignment (Fin (n * n)) → ℝ} (hf0 : ∀ ρ, 0 ≤ f ρ)
    (hf : ∀ ρ, (∀ i : Fin n, ∃ u v : BitString n,
      g (PartialAssignment.fill (BitString.block ρ i) u) ≠
        g (PartialAssignment.fill (BitString.block ρ i) v)) → c ≤ f ρ) :
    c / 2 ≤ rpExpect p f := by
  let bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (n * n)) =>
    ∃ i : Fin n, BitString.block ρ i ∈ rowConst g
  have hsum : rpProb p badᶜ + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight p)
  have hgood : (1 / 2 : ℝ) ≤ rpProb p badᶜ := by
    linarith [(rpProb_exists_rowConst_le hp0 hp1 g).trans hbad]
  have hind : ∀ ρ, c * (if ρ ∈ badᶜ then 1 else 0) ≤ f ρ := fun ρ => by
    split_ifs with hρ
    · refine (mul_one c).trans_le (hf ρ fun i => ?_)
      by_contra! hcon
      exact Finset.mem_compl.mp hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩⟩)
    · exact (mul_zero c).trans_le (hf0 ρ)
  rcases le_total c 0 with hc | hc
  · exact (div_nonpos_of_nonpos_of_nonneg hc zero_le_two).trans
      (Finset.sum_nonneg fun ρ _ => mul_nonneg (rpWeight_nonneg hp0 hp1 ρ) (hf0 ρ))
  calc c / 2 ≤ c * rpProb p badᶜ := by nlinarith
    _ = rpExpect p fun ρ => c * if ρ ∈ badᶜ then 1 else 0 := by
      rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ rpExpect p f := rpExpect_mono hp0 hp1 hind

private theorem expected_formulaSize_bound_clean {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn16 : 16 ≤ n) (hp_low : 1 ≤ p * (n : ℝ))
    (ψ : Formula signature m) :
    rpExpect p (fun ρ => (formulaSize (ψ.eval interpretation ∘ ρ.fill) : ℝ)) ≤
      12000 * p ^ 2 * (ψ.leafSize : ℝ) * Real.logb 2 (n : ℝ) *
        Real.sqrt (Real.logb 2 (n : ℝ)) +
      2 * p * Real.sqrt (ψ.leafSize : ℝ) := by
  have h1p_le : 1 / p ≤ (n : ℝ) := by
    rw [div_le_iff₀ hp0]; linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hmax : max 2 (min (1 / p) (ψ.leafSize : ℝ)) ≤ (n : ℝ) :=
    max_le hn2 ((min_le_left _ _).trans h1p_le)
  have hM_bound : Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ))) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hmax
  have hlogn_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
  refine (expected_formulaSize_restrict_le hp0 hp1 ψ).trans ?_
  have hsqrt_le : Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ)))) ≤
      Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hM_bound
  have hmul1 : 12000 * p ^ 2 * (ψ.leafSize : ℝ) *
        Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ))) *
        Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (ψ.leafSize : ℝ)))) ≤
      12000 * p ^ 2 * (ψ.leafSize : ℝ) * Real.logb 2 (n : ℝ) *
        Real.sqrt (Real.logb 2 (n : ℝ)) := by
    have hcoeff : 0 ≤ 12000 * p ^ 2 * (ψ.leafSize : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hM_bound hcoeff) hsqrt_le
      (Real.sqrt_nonneg _) (mul_nonneg hcoeff hlogn_nonneg)
  linarith [hmul1]

private theorem filter_compl_density_le {n : ℕ} {ε : ℝ}
    {bad1 bad2 target : Finset (BooleanFunction n)}
    (h1 : (bad1.card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n))
    (h2 : (bad2.card : ℝ) ≤ (ε / 2) * (2 : ℝ) ^ (2 ^ n))
    (hcompl : (bad1 ∪ bad2)ᶜ ⊆ target) :
    (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤ (target.card : ℝ) := by
  have hbad : ((bad1 ∪ bad2).card : ℝ) ≤ ε * (2 : ℝ) ^ (2 ^ n) := by
    have hle : ((bad1 ∪ bad2).card : ℝ) ≤ (bad1.card : ℝ) + (bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le bad1 bad2
    linarith
  have htot : ((bad1 ∪ bad2)ᶜ.card : ℝ) + ((bad1 ∪ bad2).card : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
    have hnat : (bad1 ∪ bad2)ᶜ.card + (bad1 ∪ bad2).card = Fintype.card (BooleanFunction n) :=
      Finset.card_compl_add_card _
    exact_mod_cast hnat.trans (by simp [Fintype.card_bool])
  have hsub : ((bad1 ∪ bad2)ᶜ.card : ℝ) ≤ (target.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hcompl
  linarith

private theorem eventually_shrinkage_regime (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let p := 4 * Real.log (n : ℝ) / (n : ℝ)
      256 ≤ n ∧ 0 < p ∧ p ≤ 1 ∧
      (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ) ∧
      1 ≤ p * (n : ℝ) ∧
      1000 * (Nat.log 2 n + 4) ≤ 2 ^ n ∧
      ((Finset.univ.filter fun g : BooleanFunction n =>
          (1 / 2 : ℝ) < (n : ℝ) * rpProb p (rowConst g)).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  obtain ⟨K14, hK14⟩ := exists_nat_gt (10 ^ 14 : ℝ)
  filter_upwards [eventually_good_survival_count ε hε, eventually_ge_atTop 256,
    Nat.eventually_le_log K14 one_lt_two,
    Nat.eventually_add_mul_log_le (a := 4000) (c := 1000) (b := 2) one_lt_two]
    with n hsurv_all hn256 hlog_K14 h2n_log_le
  rcases hsurv_all with ⟨hp0, hp15, hsurv_bad⟩
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lb : (10 ^ 14 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    hK14.le.trans ((by exact_mod_cast hlog_K14 : (K14 : ℝ) ≤ _).trans (Real.natLog_le_logb n 2))
  have hp_bound : p ≤ 4 * Real.logb 2 (n : ℝ) / (n : ℝ) := by
    dsimp only [p]
    rw [Real.logb]
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_one.le
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle : Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      le_div_self (Real.log_nonneg h1n) hlog2_pos hlog2
    gcongr
  have hp_low : 1 ≤ p * (n : ℝ) := by
    dsimp only [p]
    rw [div_mul_cancel₀ _ hn_pos.ne']
    have : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      (_root_.Cslib.ForMathlib.Real.one_lt_log_of_three_le
        (by exact_mod_cast (by omega : 3 ≤ n))).le
    linarith
  have h2n_big : 1000 * (Nat.log 2 n + 4) ≤ 2 ^ n :=
    (by omega : 1000 * (Nat.log 2 n + 4) ≤ n).trans Nat.lt_two_pow_self.le
  exact ⟨hn256, hp0, by linarith, hlog_lb, hp_bound, hp_low, h2n_big, hsurv_bad⟩

private def usedInputs {σ : Signature} {n : ℕ} : Formula σ n → Finset (Fin n)
  | .input i => {i}
  | .gate _ args => Finset.univ.biUnion fun j => usedInputs (args j)

private theorem card_usedInputs_le_leafSize {σ : Signature} {n : ℕ} (F : Formula σ n) :
    (usedInputs F).card ≤ F.leafSize := by
  induction F with
  | input i => simp [usedInputs]
  | gate op args ih =>
    simp only [usedInputs, Formula.leafSize_gate]
    exact (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun j _ => ih j)

private def compressFormula {σ : Signature} {S S' : ℕ} {U : Finset (Fin S)} (e : U ≃ Fin S') :
    (F : Formula σ S) → (usedInputs F ⊆ U) → Formula σ S'
  | .input i, hU => .input (e ⟨i, hU (Finset.mem_singleton_self i)⟩)
  | .gate op args, hU =>
    .gate op fun j => compressFormula e (args j)
      (fun _x hx => hU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩))

private theorem leafSize_compressFormula {σ : Signature} {S S' : ℕ} {U : Finset (Fin S)}
    (e : U ≃ Fin S') (F : Formula σ S) (hU : usedInputs F ⊆ U) :
    (compressFormula e F hU).leafSize = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    simp only [compressFormula, Formula.leafSize_gate]
    exact Finset.sum_congr rfl fun j _ => ih j _

private theorem eval_compressFormula_bind {σ : Signature} {S S' m : ℕ} {U : Finset (Fin S)}
    (e : U ≃ Fin S') (I : Interpretation σ Bool) (F : Formula σ S) (hU : usedInputs F ⊆ U)
    (ψ : Fin S → Formula σ m) (x : Fin m → Bool) :
    ((compressFormula e F hU).bind fun r' => ψ (e.symm r').val).eval I x =
      (F.bind ψ).eval I x := by
  induction F with
  | input i => simp [compressFormula, e.symm_apply_apply]
  | gate op args ih =>
    simp only [compressFormula, Formula.gate_bind, Formula.eval_gate]
    congr 1; funext j; exact ih j _

private def cutThreshold (n : ℕ) : ℕ :=
  2 ^ n / (8 * (Nat.log 2 n + 4))

private def CutRepresentable (n T : ℕ) (g : BooleanFunction n) : Prop :=
  ∃ (p_cut S : ℕ) (f_top : BooleanFunction S) (ψ : Fin S → BooleanFunction n),
    p_cut ≤ n - 10 * Nat.clog 2 n ∧ S ≤ 2 ^ p_cut ∧ formulaSize f_top ≤ 2 ^ p_cut ∧
      (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧ g = fun z => f_top (fun r => ψ r z)

/-- Removing `10 ⌈log₂ n⌉` levels from `n` leaves room for a factor `n ^ 10`. -/
private theorem two_pow_mul_pow_ten_le {n P : ℕ} (h20 : 20 * Nat.log 2 n ≤ n) (hn : 16 ≤ n)
    (hP : P ≤ n - 10 * Nat.clog 2 n) : 2 ^ P * n ^ 10 ≤ 2 ^ n := by
  have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
  have hlog4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 4 ≤ n)
  calc 2 ^ P * n ^ 10 ≤ 2 ^ (n - 10 * Nat.clog 2 n) * 2 ^ (10 * Nat.clog 2 n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hP)
          ((Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 10).trans_eq
            (by rw [← pow_mul, Nat.mul_comm]))
    _ = 2 ^ n := by rw [← pow_add]; congr 1; omega

open Classical in
/-- Counting top formulas, leaf budgets and cut functions bounds the functions with a cut
decomposition into at most `2 ^ P` parts of total leaf size at most `T`. -/
private theorem card_cutRepresentable_le (n P T : ℕ) :
    (Finset.univ.filter fun g : BooleanFunction n =>
      ∃ (S : ℕ) (f_top : BooleanFunction S) (ψ : Fin S → BooleanFunction n),
        S ≤ 2 ^ P ∧ formulaSize f_top ≤ 2 ^ P ∧ (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧
          g = fun z => f_top (fun r => ψ r z)).card ≤
      (2 ^ P + 1) * ((2 * 2 ^ P + 3) ^ (2 * 2 ^ P) * (T + 1) ^ (2 ^ P) *
        (2 * n + 3) ^ (2 * T + 2 * 2 ^ P)) := by
  let g_of_S (S : ℕ) := Finset.univ.filter fun g : BooleanFunction n =>
    ∃ f_top : BooleanFunction S, ∃ ψ : Fin S → BooleanFunction n,
      formulaSize f_top ≤ 2 ^ P ∧ (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧
      g = fun z => f_top (fun r => ψ r z)
  have hcard_S (S : ℕ) (hSP : S ≤ 2 ^ P) :
      (g_of_S S).card ≤
        (2 * 2 ^ P + 3) ^ (2 * 2 ^ P) * (T + 1) ^ S * (2 * n + 3) ^ (2 * T + 2 * S) := by
    let FtopFin := Finset.univ.filter fun f : BooleanFunction S => formulaSize f ≤ 2 ^ P
    let SFin := Finset.univ.filter fun s : Fin S → Fin (T + 1) =>
      (∑ r : Fin S, (s r).val) ≤ T
    have hsub : g_of_S S ⊆ FtopFin.biUnion fun f_top => SFin.biUnion fun s =>
        (Fintype.piFinset fun r : Fin S =>
          Finset.univ.filter fun u : BooleanFunction n =>
            formulaSize u ≤ (s r).val + 1).image fun ψ z => f_top (fun r => ψ r z) := by
      intro g hg
      rcases (Finset.mem_filter.mp hg).2 with ⟨f_top, ψ, hfP, hψT, rfl⟩
      let s : Fin S → Fin (T + 1) := fun r => ⟨formulaSize (ψ r), Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans hψT)⟩
      exact Finset.mem_biUnion.mpr ⟨f_top, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfP⟩, Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψT⟩, Finset.mem_image.mpr
          ⟨ψ, Fintype.mem_piFinset.mpr fun r => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Nat.le_succ _⟩, rfl⟩⟩⟩
    have hftop_card : FtopFin.card ≤ (2 * 2 ^ P + 3) ^ (2 * 2 ^ P) :=
      (card_formulaSize_le S (2 ^ P) Nat.one_le_two_pow).trans
        (Nat.pow_le_pow_left (by omega) _)
    have hsfin_card : SFin.card ≤ (T + 1) ^ S := (Finset.card_le_univ SFin).trans_eq (by simp)
    have hinner (f_top : BooleanFunction S) :
        (SFin.biUnion fun s =>
          (Fintype.piFinset fun r : Fin S =>
            Finset.univ.filter fun u : BooleanFunction n =>
              formulaSize u ≤ (s r).val + 1).image fun ψ z => f_top (fun r => ψ r z)).card ≤
          (T + 1) ^ S * (2 * n + 3) ^ (2 * T + 2 * S) := by
      refine (Finset.card_biUnion_le).trans ?_
      refine (Finset.sum_le_card_nsmul SFin _ ((2 * n + 3) ^ (2 * T + 2 * S)) fun s hs => ?_).trans
        (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hsfin_card)
      refine (Finset.card_image_le).trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ r : Fin S, (Finset.univ.filter fun u : BooleanFunction n =>
              formulaSize u ≤ (s r).val + 1).card
          ≤ ∏ r : Fin S, (2 * n + 3) ^ (2 * (s r).val + 2) :=
            Finset.prod_le_prod fun r _ =>
              (card_formulaSize_le n ((s r).val + 1) (Nat.succ_pos _)).trans_eq (by ring)
        _ = (2 * n + 3) ^ (∑ r : Fin S, (2 * (s r).val + 2)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 * n + 3) ^ (2 * T + 2 * S) := by
            refine Nat.pow_le_pow_right (by omega) ?_
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_comm S 2]
            have hs_sum : ∑ r : Fin S, (s r).val ≤ T := (Finset.mem_filter.mp hs).2
            omega
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    have houter := (Finset.sum_le_card_nsmul FtopFin _
      ((T + 1) ^ S * (2 * n + 3) ^ (2 * T + 2 * S)) fun f_top _ => hinner f_top).trans
      (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hftop_card)
    simpa only [Nat.mul_assoc] using houter
  have hsub : (Finset.univ.filter fun g : BooleanFunction n =>
      ∃ (S : ℕ) (f_top : BooleanFunction S) (ψ : Fin S → BooleanFunction n),
        S ≤ 2 ^ P ∧ formulaSize f_top ≤ 2 ^ P ∧ (∑ r : Fin S, formulaSize (ψ r)) ≤ T ∧
          g = fun z => f_top (fun r => ψ r z)) ⊆ (Finset.range (2 ^ P + 1)).biUnion g_of_S := by
    intro g hg
    obtain ⟨S, f_top, ψ, hS, hf, hψ, hgeq⟩ := (Finset.mem_filter.mp hg).2
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_top, ψ, hf, hψ, hgeq⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_).trans
    (by rw [Finset.card_range, smul_eq_mul])
  have hS : S ≤ 2 ^ P := Nat.lt_succ_iff.mp (Finset.mem_range.mp hS)
  exact (hcard_S S hS).trans (by gcongr)

open Classical in
private theorem eventually_cut_counting_threshold :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ((Finset.univ.filter fun g : BooleanFunction n =>
          CutRepresentable n (cutThreshold n) g).card : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (2 ^ n) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (max 256 (Nat.clog 2 K + 2)),
    Nat.eventually_add_mul_log_le (a := 0) (c := 20) (b := 2) one_lt_two]
    with n hnK hlog_le
  have hn256 : 256 ≤ n := (le_max_left _ _).trans hnK
  let P := n - 10 * Nat.clog 2 n
  let T := cutThreshold n
  have h2P_small : 100 * (n + 2) * 2 ^ P ≤ 2 ^ n := by
    have h10 : 100 * (n + 2) ≤ n ^ 10 := (by nlinarith : 100 * (n + 2) ≤ n ^ 2).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
    calc 100 * (n + 2) * 2 ^ P ≤ 2 ^ P * n ^ 10 := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h10
      _ ≤ 2 ^ n := two_pow_mul_pow_ten_le (by omega) (by omega) le_rfl
  have htotal :
      (Finset.univ.filter fun g : BooleanFunction n => CutRepresentable n T g).card ≤
        (2 ^ P + 1) * ((2 * 2 ^ P + 3) ^ (2 * 2 ^ P) * (T + 1) ^ (2 ^ P) *
          (2 * n + 3) ^ (2 * T + 2 * 2 ^ P)) := by
    refine (Finset.card_le_card fun g hg => ?_).trans (card_cutRepresentable_le n P T)
    obtain ⟨p_cut, S, f_top, ψ, hp, hS, hf, hψ, hgeq⟩ := (Finset.mem_filter.mp hg).2
    have hpow : 2 ^ p_cut ≤ 2 ^ P := Nat.pow_le_pow_right two_pos hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, f_top, ψ, hS.trans hpow, hf.trans hpow,
      hψ, hgeq⟩
  have halph1 : 2 * 2 ^ P + 3 ≤ 2 ^ (n + 2) := by
    have : 2 ^ P ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 * 2 ^ P + 3 ≤ 4 * 2 ^ n := by omega
      _ = 2 ^ (n + 2) := by rw [pow_add]; ring
  have halph2 : T + 1 ≤ 2 ^ (n + 1) := by
    have : T ≤ 2 ^ n := Nat.div_le_self _ _
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc T + 1 ≤ 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [pow_succ']
  have halph3 : 2 * n + 3 ≤ 2 ^ (Nat.log 2 n + 3) := by nat_log
  have h2T_exp : (Nat.log 2 n + 3) * (2 * T) ≤ 2 ^ n / 4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc (Nat.log 2 n + 3) * (2 * T) * 4
        ≤ (Nat.log 2 n + 4) * (2 * T) * 4 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right (2 * T) (by omega))
      _ = T * (8 * (Nat.log 2 n + 4)) := by ring
      _ ≤ 2 ^ n := by
          dsimp only [T, cutThreshold]
          exact Nat.div_mul_le_self _ _
  have hrem_exp : P + 1 + (n + 2) * (2 * 2 ^ P) + (n + 1) * 2 ^ P +
      (Nat.log 2 n + 3) * (2 * 2 ^ P) ≤ 2 ^ n / 8 := by
    have hlog3 : Nat.log 2 n + 3 ≤ n + 2 := by omega
    have h1 : P + 1 ≤ (n + 2) * 2 ^ P :=
      Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hbig : (P + 1 + (n + 2) * (2 * 2 ^ P) + (n + 1) * 2 ^ P +
        (Nat.log 2 n + 3) * (2 * 2 ^ P)) * 8 ≤ 100 * (n + 2) * 2 ^ P := by
      nlinarith [Nat.mul_le_mul_right (2 * 2 ^ P) hlog3,
        Nat.mul_le_mul_right (2 ^ P) (Nat.le_succ (n + 1))]
    exact hbig.trans h2P_small
  have hpow_tot :
      (2 ^ P + 1) * ((2 * 2 ^ P + 3) ^ (2 * 2 ^ P) * (T + 1) ^ (2 ^ P) *
        (2 * n + 3) ^ (2 * T + 2 * 2 ^ P)) ≤ 2 ^ (2 ^ n / 4 + 2 ^ n / 8) := by
    have h2P1 : 2 ^ P + 1 ≤ 2 ^ (P + 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
      omega
    calc (2 ^ P + 1) * ((2 * 2 ^ P + 3) ^ (2 * 2 ^ P) * (T + 1) ^ (2 ^ P) *
          (2 * n + 3) ^ (2 * T + 2 * 2 ^ P))
        ≤ 2 ^ (P + 1) * ((2 ^ (n + 2)) ^ (2 * 2 ^ P) * (2 ^ (n + 1)) ^ (2 ^ P) *
          (2 ^ (Nat.log 2 n + 3)) ^ (2 * T + 2 * 2 ^ P)) := by gcongr
      _ = 2 ^ ((P + 1 + (n + 2) * (2 * 2 ^ P) + (n + 1) * 2 ^ P +
            (Nat.log 2 n + 3) * (2 * 2 ^ P)) + (Nat.log 2 n + 3) * (2 * T)) := by
          simp only [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (2 ^ n / 4 + 2 ^ n / 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2n_big : 100 * (n + 2) ≤ 2 ^ n :=
    (Nat.le_mul_of_pos_right (100 * (n + 2)) (Nat.one_le_two_pow : 0 < 2 ^ P)).trans h2P_small
  have hK_pow : K ≤ 2 ^ (n - 1) :=
    (Nat.le_pow_clog one_lt_two K).trans (Nat.pow_le_pow_right (by decide)
      (by have := (le_max_right _ _).trans hnK; omega))
  exact cast_le_half_eps_of_le_pow hε ((Nat.sub_le n 1).trans Nat.lt_two_pow_self.le)
    ((htotal.trans hpow_tot).trans (Nat.pow_le_pow_right two_pos (by omega)))
    (hK.le.trans (by exact_mod_cast hK_pow))

private theorem rpExpect_cut_leafSum_lb {n S' : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : BooleanFunction n) (hbad : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2)
    (hnot_cut : ¬ CutRepresentable n (cutThreshold n) g)
    {p_cut : ℕ} (hp_cut : p_cut ≤ n - 10 * Nat.clog 2 n) (hS' : S' ≤ 2 ^ p_cut)
    (Φ_top' : Formula signature S') (hltop : Φ_top'.leafSize ≤ 2 ^ p_cut)
    (ψ' : Fin S' → Formula signature (n * n))
    (hcomp : (Φ_top'.bind ψ').Computes interpretation (BooleanFunction.blockCompose g g)) :
    ((cutThreshold n : ℝ) / 2) ≤
      rpExpect p (fun ρ =>
        ∑ r' : Fin S', (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) := by
  refine half_le_rpExpect_of_all_rows_survive hp0 hp1 g hbad
    (fun _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    fun (ρ : PartialAssignment (Fin (n * n))) hsurv => ?_
  obtain ⟨σ, hσ_leaf, hσ_eval⟩ := exists_blockCompose_edge_subst g ρ hsurv
  classical
  choose F_r hF_r hFL_r using fun r' : Fin S' =>
    exists_computes_leafSize_eq ((ψ' r').eval interpretation ∘ ρ.fill)
  let ψ_res : Fin S' → Formula signature n := fun r' => (F_r r').bind σ
  have htop_eval : g = fun z =>
      (Φ_top'.eval interpretation) (fun r' => (ψ_res r').eval interpretation z) := by
    funext z
    have hsub : ∀ r', (ψ_res r').eval interpretation z =
        (ψ' r').eval interpretation (ρ.fill fun u => (σ u).eval interpretation z) := by
      intro r'
      dsimp only [ψ_res]
      rw [Formula.eval_bind, hF_r]
      rfl
    simp_rw [hsub]
    rw [← Formula.eval_bind, hcomp, hσ_eval]
  have hle_sum : ∑ r' : Fin S', formulaSize ((ψ_res r').eval interpretation) ≤
      ∑ r' : Fin S', formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) :=
    Finset.sum_le_sum fun r' _ =>
      (formulaSize_le (fun _ => rfl)).trans
        (((F_r r').leafSize_bind_le hσ_leaf).trans (hFL_r r').le)
  by_contra! hlt
  exact hnot_cut ⟨p_cut, S', Φ_top'.eval interpretation, fun r' => (ψ_res r').eval interpretation,
    hp_cut, hS', (formulaSize_le (fun _ => rfl)).trans hltop,
    hle_sum.trans (by exact_mod_cast hlt.le), htop_eval⟩

open Classical in
/-- **Cut-subformula sharing leaf-sum lower bound for random self-composition.**
For any `ε > 0`, eventually at least a `1 - ε` fraction of `g : BooleanFunction n` satisfy:
for every cut depth `p_cut ≤ n - 10 * ⌈log₂ n⌉`, any top formula `Φ_top : Formula signature S`
with `Φ_top.depthWith binaryCost ≤ p_cut`, and any cut subformulas
`ψ : Fin S → Formula signature (n * n)`
such that `Φ_top.bind ψ` computes `g ⋄ g`, the sum of cut-subformula leaf sizes is at least
`n ^ 2 * 2 ^ n / (log₂ n) ^ 5`. -/
theorem selfComposition_cutSharing_leafSize_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ∀ (p_cut S : ℕ) (Φ_top : Formula signature S) (ψ : Fin S → Formula signature (n * n)),
              p_cut ≤ n - 10 * Nat.clog 2 n →
              Φ_top.depthWith binaryCost ≤ p_cut →
              (Φ_top.bind ψ).Computes interpretation (BooleanFunction.blockCompose g g) →
              ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
                ∑ r : Fin S, ((ψ r).leafSize : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [eventually_shrinkage_regime ε hε, eventually_cut_counting_threshold ε hε,
    Nat.eventually_add_mul_log_le (a := 0) (c := 20) (b := 2) one_lt_two]
    with n hreg hcut_all hlog20
  rcases hreg with ⟨hn256, hp0, hp1, hlog_lb, hp_bound, hp_low, h2n_big, hsurv_bad⟩
  let p : ℝ := 4 * Real.log (n : ℝ) / (n : ℝ)
  have h2n_big_real : (1000 : ℝ) * ((Nat.log 2 n : ℝ) + 4) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast h2n_big
  refine filter_compl_density_le hsurv_bad hcut_all fun g hg => ?_
  rw [Finset.mem_compl, Finset.mem_union, not_or] at hg
  have hg1 : (n : ℝ) * rpProb p (rowConst g) ≤ 1 / 2 := by
    by_contra hlt; push Not at hlt
    exact hg.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hg2 : ¬ CutRepresentable n (cutThreshold n) g := fun hc =>
    hg.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p_cut S Φ_top ψ hp_cut hd_top hcomp => ?_⟩
  let U := usedInputs Φ_top
  let S' := Fintype.card U
  let e := Fintype.equivFin U
  let Φ_top' := compressFormula e Φ_top (Finset.Subset.rfl)
  let ψ' : Fin S' → Formula signature (n * n) := fun r' => ψ (e.symm r').val
  have hltop : Φ_top.leafSize ≤ 2 ^ p_cut :=
    (leafSize_le_two_pow_depthWith_binaryCost Φ_top).trans
      (Nat.pow_le_pow_right (by decide) hd_top)
  have hS' : S' ≤ 2 ^ p_cut := by
    have hcard_eq : S' = U.card := Fintype.card_coe U
    exact hcard_eq ▸ (card_usedInputs_le_leafSize Φ_top).trans hltop
  have hltop' : Φ_top'.leafSize ≤ 2 ^ p_cut := (leafSize_compressFormula e Φ_top _).symm ▸ hltop
  have hcomp' : (Φ_top'.bind ψ').Computes interpretation (BooleanFunction.blockCompose g g) := by
    intro x
    rw [eval_compressFormula_bind]
    exact hcomp x
  have hlb := rpExpect_cut_leafSum_lb hp0.le hp1 g hg1 hg2 hp_cut hS' Φ_top' hltop' ψ' hcomp'
  have hsum_expect : rpExpect p (fun ρ => ∑ r' : Fin S',
        (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) =
      ∑ r' : Fin S',
        rpExpect p (fun ρ => (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) := by
    unfold rpExpect
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hub_each : ∀ r' : Fin S',
      rpExpect p (fun ρ => (formulaSize ((ψ' r').eval interpretation ∘ ρ.fill) : ℝ)) ≤
        12000 * p ^ 2 * ((ψ' r').leafSize : ℝ) * Real.logb 2 (n : ℝ) *
          Real.sqrt (Real.logb 2 (n : ℝ)) + 2 * p * Real.sqrt ((ψ' r').leafSize : ℝ) :=
    fun r' => expected_formulaSize_bound_clean hp0 hp1 (by omega) hp_low (ψ' r')
  let sumLeaf' : ℝ := ∑ r' : Fin S', ((ψ' r').leafSize : ℝ)
  have hcs : (∑ r' : Fin S', Real.sqrt ((ψ' r').leafSize : ℝ)) ≤
      Real.sqrt ((S' : ℝ) * sumLeaf') := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin S')))
      (f := fun r' => Real.sqrt ((ψ' r').leafSize : ℝ))
    simpa only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (Nat.cast_nonneg _)] using hsq
  have hT_le : (cutThreshold n : ℝ) / 2 ≤
      12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
        2 * p * Real.sqrt ((S' : ℝ) * sumLeaf') := by
    calc (cutThreshold n : ℝ) / 2 ≤ _ := hlb.trans_eq hsum_expect
      _ ≤ _ := Finset.sum_le_sum fun r' _ => hub_each r'
      _ = 12000 * p ^ 2 * sumLeaf' * Real.logb 2 (n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ)) +
            2 * p * ∑ r' : Fin S', Real.sqrt ((ψ' r').leafSize : ℝ) := by
          dsimp only [sumLeaf']
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hS_small : (S' : ℝ) ≤ (cutThreshold n : ℝ) / 4 := by
    have hS'_le_div : S' * n ^ 10 ≤ 2 ^ n :=
      (Nat.mul_le_mul_right _ hS').trans (two_pow_mul_pow_ten_le (by omega) (by omega) hp_cut)
    have hdiv_le : 4 * S' ≤ cutThreshold n := by
      dsimp only [cutThreshold]
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      have hmul : 4 * (8 * (Nat.log 2 n + 4)) ≤ n ^ 10 := by
        have hlog_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
        have hsq : 4 * (8 * (n + 4)) ≤ n ^ 2 := by nlinarith
        calc 4 * (8 * (Nat.log 2 n + 4)) ≤ 4 * (8 * (n + 4)) := by omega
          _ ≤ n ^ 2 := hsq
          _ ≤ n ^ 10 := Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 2 ≤ 10)
      calc 4 * S' * (8 * (Nat.log 2 n + 4)) = S' * (4 * (8 * (Nat.log 2 n + 4))) := by ring
        _ ≤ S' * n ^ 10 := Nat.mul_le_mul_left S' hmul
        _ ≤ 2 ^ n := hS'_le_div
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by linarith : S' * 4 ≤ cutThreshold n)
  have hT_ge : (2 : ℝ) ^ n / (10 * Real.logb 2 (n : ℝ)) ≤ (cutThreshold n : ℝ) :=
    div_logb_le_natDiv hlog_lb h2n_big_real
  have hSleaf_lb := shrinkage_algebra_for_sum
    (n := n) (p := p) (S_leaf := sumLeaf') (S_cnt := (S' : ℝ)) (T_val := (cutThreshold n : ℝ))
    hp0 hlog_lb hp_bound hT_ge
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) hT_le hS_small
  have hsum_le_orig : sumLeaf' ≤ ∑ r : Fin S, ((ψ r).leafSize : ℝ) := by
    have heq_u : sumLeaf' = ∑ u ∈ U, ((ψ u).leafSize : ℝ) :=
      (Fintype.sum_equiv e.symm _ (fun u : U => ((ψ u).leafSize : ℝ)) fun _ => rfl).trans
        (Finset.sum_coe_sort U fun u => ((ψ u).leafSize : ℝ))
    rw [heq_u]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      fun r _ _ => Nat.cast_nonneg _
  exact hSleaf_lb.trans hsum_le_orig

open Classical in
/-- **Leaf-size lower bound for random self-composition.** For any `ε > 0`, eventually at least
a `1 - ε` fraction of `g : BooleanFunction n` satisfy `L(g ⋄ g) ≥ n ^ 2 * 2 ^ n / (log₂ n) ^ 5`.
This is the one-part cut `Φ_top = Formula.input 0` of
`selfComposition_cutSharing_leafSize_lower_bound_density`. -/
theorem selfComposition_formulaSize_lower_bound_density :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (2 : ℝ) ^ (2 ^ n) ≤
        ((Finset.univ.filter fun g : BooleanFunction n =>
            ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) / (Real.logb 2 (n : ℝ)) ^ 5 ≤
              (formulaSize (BooleanFunction.blockCompose g g) : ℝ)).card : ℝ) := by
  intro ε hε
  filter_upwards [selfComposition_cutSharing_leafSize_lower_bound_density ε hε] with n hdens
  refine hdens.trans (Nat.cast_le.mpr (Finset.card_le_card fun g hg => ?_))
  rw [Finset.mem_filter] at hg ⊢
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (BooleanFunction.blockCompose g g)
  refine ⟨Finset.mem_univ _, ?_⟩
  simpa [hFL] using hg.2 0 1 (Formula.input 0) (fun _ => F) (Nat.zero_le _) (by simp) hF

end Cslib.Circuits.Boolean
