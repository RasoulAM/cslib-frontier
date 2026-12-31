/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.Basic
public import CslibFrontier.Computability.PCP.KPlayerGame.Bridges
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Player cloning and refutability for `k`-player nonlocal games

This module formalizes the **player-cloning transformation** and **refutability** framework from
the unrefereed ECCC preprint [Mittal, TR26-372, Section 3.1 and Appendix A][Mittal2026] (exposing
a proof by Gemini, 2026):

1. **Single-step player cloning (`KPlayerGame.clone`)**: given a game `G : KPlayerGame P Q A`, a
   subset of shared players `J : Set P`, and a multiplicity `L : ℕ`, `G.clone J L` draws the
   marginal question tuple on `J` and then `L` independent conditional copies of `G`'s question
   tuple given `J`. Acceptance requires every copy to accept in `G` and all `L` copies of every
   shared player `i ∈ J` to output the same answer.
2. **Core cloning properties (`Mittal2026`, Lemma 3.2)**:
   - Jensen lower bound `G.value ^ L ≤ (G.clone J L).value` (`pow_value_le_value_clone`).
   - Exact support characterization `mem_support_clone_iff`.
   - Exact commutativity with parallel repetition `(G.pow n).clone J L = (G.clone J L).pow n`
     (`clone_pow_eq_pow_clone`, `value_clone_pow`).
3. **Iterated cloning transforms and refutability (`CloningTransform`, `IsRefutable`)**: an
   inductive `CloningTransform P C` tracks the copy index type `C`, copy count `T ≥ 1`, and
   closed-form pairwise player-agreement equivalence relation `agree`. Any refutable game
   (admitting a cloning transform with an unsatisfiable supported question tuple `y`) enjoys
   exponential parallel-repetition decay `(G.pow n).value ≤ Real.exp (-c * n)` with explicit rate
   `c = μ_H(y) / T > 0` (`value_pow_le_exp_of_unsat_apply`, `exists_exp_decay_of_isRefutable`).
4. **Explicit 3-step anti-correlation refutation (`Mittal2026`, Appendix A, Proposition A.2)**:
   executing three `L = 2` cloning steps on `antiCorrelationGame 3` yields an unsatisfiable
   supported query of exact probability `1 / 27` across `T = 8` copies, proving
   `((antiCorrelationGame 3).pow n).value ≤ Real.exp (-(n : ℝ) / 216)` for all `n : ℕ`.

## Main definitions

* `Cslib.PCP.KPlayerGame.clone`: single-step player cloning `D_J^(L)(G)`.
* `Cslib.PCP.KPlayerGame.CloningTransform`: inductive iterated player-cloning transformation.
* `Cslib.PCP.KPlayerGame.CloningTransform.copyCount`,
  `Cslib.PCP.KPlayerGame.CloningTransform.agree`,
  `Cslib.PCP.KPlayerGame.CloningTransform.apply`: copy count, player-agreement relation, and game
  action of a cloning transform.
* `Cslib.PCP.KPlayerGame.IsRefutable`: existence of a cloning transform producing an unsatisfiable
  supported question tuple.

## Main results

* `Cslib.PCP.KPlayerGame.pow_value_le_value_clone`,
  `Cslib.PCP.KPlayerGame.mem_support_clone_iff`,
  `Cslib.PCP.KPlayerGame.clone_pow_eq_pow_clone`: Lemma 3.2 of `Mittal2026`.
* `Cslib.PCP.KPlayerGame.value_pow_le_exp_of_unsat_apply`,
  `Cslib.PCP.KPlayerGame.exists_exp_decay_of_isRefutable`,
  `Cslib.PCP.KPlayerGame.value_lt_one_of_isRefutable`: exponential parallel-repetition decay from
  refutability.
* `Cslib.PCP.KPlayerGame.isRefutable_antiCorrelationGame_three`,
  `Cslib.PCP.KPlayerGame.value_pow_antiCorrelationGame_three_le_exp`: explicit 3-step `L = 2`
  refutation of `antiCorrelationGame 3` with decay `exp (-n / 216)` (`Mittal2026`, Prop. A.2).

## References

* [K. Mittal, *Exponential Parallel Repetition for All Multiplayer Games: An Exposition*,
  unrefereed ECCC preprint TR26-372 (2026), exposing a proof by Gemini (2026)][Mittal2026]
* [J. Holmgren, L. Yang, *The Parallel Repetition of Non-Signaling Games: Counterexamples and a
  Dichotomy*][HolmgrenYang2019]
* Builds on discrete probability infrastructure in `CslibFrontier.Probability.PMF.*` authored by
  Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Samuel Schlesinger, and Renfei Zhou.
-/

public section

namespace Cslib.PCP.KPlayerGame

open scoped BigOperators ENNReal

universe u v w

variable {P : Type u} {Q : P → Type v} {A : P → Type w}

/-! ### Single-step player cloning (`Mittal2026`, Section 3.1, Definition 3.1 & Lemma 3.2) -/

/-- The **single-step player-cloning transformation** `G.clone J L` (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.1, Definition 3.1][Mittal2026]): sample the marginal questions for
players in `J`, draw `L` independent conditional copies of `G`'s question tuple agreeing on `J`,
and accept iff every copy accepts in `G` and all `L` copies of each player `i ∈ J` give the same
answer. -/
noncomputable def clone (G : KPlayerGame P Q A) (J : Set P) (L : ℕ) :
    KPlayerGame (Fin L × P) (fun p => Q p.2) (fun p => A p.2) where
  questions :=
    (G.questions.map fun q (i : {i // i ∈ J}) => q i.val).bind fun qJ =>
      (Probability.PMF.iid
        (Probability.PMF.conditionalSnd
          (G.questions.map fun q => (fun i : {i // i ∈ J} => q i.val, q)) qJ) L).map
        fun qs (p : Fin L × P) => qs p.1 p.2
  accepts x a :=
    (∀ ℓ : Fin L, G.accepts (fun i => x (ℓ, i)) (fun i => a (ℓ, i))) ∧
      (∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → a (ℓ₁, i) = a (ℓ₂, i))

/-- Question distribution of the cloned game `G.clone J L`. -/
@[scoped grind =]
theorem clone_questions (G : KPlayerGame P Q A) (J : Set P) (L : ℕ) :
    (G.clone J L).questions =
      (G.questions.map fun q (i : {i // i ∈ J}) => q i.val).bind fun qJ =>
        (Probability.PMF.iid
          (Probability.PMF.conditionalSnd
            (G.questions.map fun q => (fun i : {i // i ∈ J} => q i.val, q)) qJ) L).map
          fun qs (p : Fin L × P) => qs p.1 p.2 := by
  rw [clone]

/-- Acceptance predicate of the cloned game `G.clone J L`. -/
@[simp]
theorem clone_accepts (G : KPlayerGame P Q A) (J : Set P) (L : ℕ)
    (x : ∀ p : Fin L × P, Q p.2) (a : ∀ p : Fin L × P, A p.2) :
    (G.clone J L).accepts x a ↔
      (∀ ℓ : Fin L, G.accepts (fun i => x (ℓ, i)) (fun i => a (ℓ, i))) ∧
        (∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → a (ℓ₁, i) = a (ℓ₂, i)) := by
  rw [clone]

/-- Every single-copy marginal of `G.clone J L` recovers the original question law `G.questions`. -/
theorem clone_questions_map_copy (G : KPlayerGame P Q A) (J : Set P) {L : ℕ} (ℓ : Fin L) :
    (G.clone J L).questions.map (fun x i => x (ℓ, i)) = G.questions := by
  rw [clone_questions, PMF.map_bind]
  have hcopy (qJ : ∀ i : {i // i ∈ J}, Q i.val) :
      ((Probability.PMF.iid
        (Probability.PMF.conditionalSnd
          (G.questions.map fun q => (fun i : {i // i ∈ J} => q i.val, q)) qJ) L).map
        fun qs (p : Fin L × P) => qs p.1 p.2).map (fun x i => x (ℓ, i)) =
      Probability.PMF.conditionalSnd
        (G.questions.map fun q => (fun i : {i // i ∈ J} => q i.val, q)) qJ := by
    rw [PMF.map_comp]
    exact Probability.PMF.iid_map_eval _ ℓ
  simp_rw [hcopy]
  have h := Probability.PMF.bind_pure_eq_bind_conditionalSnd_map G.questions
    (fun q (i : {i // i ∈ J}) => q i.val) (fun _ => id)
  simp only [id_eq, PMF.bind_pure, PMF.map_id] at h
  exact h.symm

/-- Pointwise mass formula for the cloned question distribution `(G.clone J L).questions` for any
positive multiplicity `1 ≤ L`. -/
theorem clone_questions_apply (G : KPlayerGame P Q A) (J : Set P) {L : ℕ} (hL : 1 ≤ L)
    (x : ∀ p : Fin L × P, Q p.2) :
    (G.clone J L).questions x =
      open scoped Classical in
      if ∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → x (ℓ₁, i) = x (ℓ₂, i) then
        (G.questions.map fun q (i : {i // i ∈ J}) => q i.val) (fun i => x (⟨0, hL⟩, i.val)) *
          ∏ ℓ : Fin L, (G.questions (fun i => x (ℓ, i)) /
            (G.questions.map fun q (i : {i // i ∈ J}) => q i.val) (fun i => x (⟨0, hL⟩, i.val)))
      else 0 := by
  classical
  let res : (∀ i : P, Q i) → ∀ i : {i // i ∈ J}, Q i.val := fun q i => q i.val
  let μJ := G.questions.map res
  let K (qJ : ∀ i : {i // i ∈ J}, Q i.val) :=
    Probability.PMF.conditionalSnd (G.questions.map fun q => (res q, q)) qJ
  have hinj : Function.Injective (fun (qs : Fin L → ∀ i : P, Q i) (p : Fin L × P) => qs p.1 p.2) :=
    fun _ _ h => funext fun ℓ => funext fun i => congrFun h (ℓ, i)
  have hmap (qJ : ∀ i : {i // i ∈ J}, Q i.val) :
      ((Probability.PMF.iid (K qJ) L).map fun qs (p : Fin L × P) => qs p.1 p.2) x =
        ∏ ℓ : Fin L, K qJ (fun i => x (ℓ, i)) := by
    simpa only [Probability.PMF.iid_apply] using
      Cslib.Probability.PMF.map_apply_of_injective (Probability.PMF.iid (K qJ) L) hinj
        (fun ℓ i => x (ℓ, i))
  have hzero (qJ : ∀ i : {i // i ∈ J}, Q i.val) (ℓ : Fin L)
      (hne : res (fun i => x (ℓ, i)) ≠ qJ) :
      μJ qJ * ∏ r : Fin L, K qJ (fun i => x (r, i)) = 0 := by
    by_cases hμ : μJ qJ = 0
    · rw [hμ, zero_mul]
    · have hK0 : K qJ (fun i => x (ℓ, i)) = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          hne (Probability.PMF.eq_of_mem_support_conditionalSnd_map G.questions res hμ hm)
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hK0, mul_zero]
  rw [clone_questions, PMF.bind_apply]
  change (∑' qJ, μJ qJ *
      ((Probability.PMF.iid (K qJ) L).map fun qs (p : Fin L × P) => qs p.1 p.2) x) = _
  simp_rw [hmap]
  split_ifs with hagree
  · let x₀ : ∀ i : {i // i ∈ J}, Q i.val := fun i => x (⟨0, hL⟩, i.val)
    rw [tsum_eq_single x₀ fun qJ hqJ => hzero qJ ⟨0, hL⟩ (Ne.symm hqJ)]
    by_cases hμ : μJ x₀ = 0
    · dsimp only [μJ, x₀, res] at hμ ⊢
      rw [hμ, zero_mul, zero_mul]
    · refine congrArg (μJ x₀ * ·) (Finset.prod_congr rfl fun ℓ _ => ?_)
      rw [Probability.PMF.conditionalSnd_map_prodMk_apply G.questions res hμ]
      have hres : res (fun i => x (ℓ, i)) = x₀ := funext fun i => hagree ℓ ⟨0, hL⟩ i.val i.property
      simp [res, x₀, hres]
  · refine tsum_eq_zero_iff.mpr fun qJ => ?_
    push Not at hagree
    obtain ⟨ℓ₁, ℓ₂, i, hi, hne⟩ := hagree
    by_cases h1 : res (fun j => x (ℓ₁, j)) = qJ
    · exact hzero qJ ℓ₂ fun h2 => hne (congrFun (h1.trans h2.symm) ⟨i, hi⟩)
    · exact hzero qJ ℓ₁ h1

/-- **Support characterization of player cloning** (`Mittal2026`, Section 3.1, Lemma 3.2(ii)):
a tuple `x` lies in `(G.clone J L).questions.support` iff every copy lies in
`G.questions.support` and all copies agree on the shared players `J`. -/
theorem mem_support_clone_iff (G : KPlayerGame P Q A) (J : Set P) (L : ℕ)
    (x : ∀ p : Fin L × P, Q p.2) :
    x ∈ (G.clone J L).questions.support ↔
      (∀ ℓ : Fin L, (fun i => x (ℓ, i)) ∈ G.questions.support) ∧
        (∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → x (ℓ₁, i) = x (ℓ₂, i)) := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨y, hy⟩ := (G.clone J 0).questions.support_nonempty
    have hxy : x = y := funext fun p => Fin.elim0 p.1
    exact ⟨fun _ => ⟨fun ℓ => Fin.elim0 ℓ, fun ℓ₁ => Fin.elim0 ℓ₁⟩, fun _ => hxy ▸ hy⟩
  rw [PMF.mem_support_iff, G.clone_questions_apply J hL x]
  split_ifs with hagree
  · set μJ := G.questions.map fun q (i : {i // i ∈ J}) => q i.val
    set x₀ : ∀ i : {i // i ∈ J}, Q i.val := fun i => x (⟨0, hL⟩, i.val)
    constructor
    · intro hne
      refine ⟨fun ℓ => ?_, hagree⟩
      rw [PMF.mem_support_iff]
      intro h0
      exact hne (by rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [h0]), mul_zero])
    · rintro ⟨hsupp, _⟩
      have hμ0 : μJ x₀ ≠ 0 := by
        have hle := Probability.PMF.le_map_apply G.questions
          (fun q (i : {i // i ∈ J}) => q i.val) (fun i => x (⟨0, hL⟩, i))
        exact fun h => (PMF.mem_support_iff _ _).mp (hsupp ⟨0, hL⟩) (le_antisymm (h ▸ hle) bot_le)
      exact mul_ne_zero hμ0 (Finset.prod_ne_zero_iff.mpr fun ℓ _ =>
        ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp (hsupp ℓ), PMF.apply_ne_top _ _⟩)
  · simp [hagree]

private theorem pow_tsum_toReal_mul_le {α : Type*} (μ : PMF α) {g : α → ℝ}
    (hnn : ∀ a, 0 ≤ g a) (hle1 : ∀ a, g a ≤ 1) (L : ℕ) :
    (∑' a, (μ a).toReal * g a) ^ L ≤ ∑' a, (μ a).toReal * g a ^ L := by
  cases L with
  | zero => simp [Probability.PMF.tsum_toReal]
  | succ k =>
    set e := ∑' a, (μ a).toReal * g a
    have he_nn : 0 ≤ e := Probability.PMF.tsum_toReal_mul_nonneg μ fun a _ => hnn a
    rcases he_nn.eq_or_lt with he0 | he
    · rw [← he0, zero_pow (Nat.succ_ne_zero k)]
      exact Probability.PMF.tsum_toReal_mul_nonneg μ fun a _ => pow_nonneg (hnn a) _
    · have hg : Summable fun a => (μ a).toReal * g a :=
        Probability.PMF.summable_toReal_mul_of_abs_le μ g (C := 1) fun a _ => by
          simpa only [abs_of_nonneg (hnn a)] using hle1 a
      have hgpow : Summable fun a => (μ a).toReal * -(g a ^ (k + 1)) :=
        Probability.PMF.summable_toReal_mul_of_abs_le μ (fun a => -(g a ^ (k + 1))) (C := 1)
          fun a _ => by
            simpa only [abs_neg, abs_of_nonneg (pow_nonneg (hnn a) _)] using
              pow_le_one₀ (hnn a) (hle1 a)
      have haff := Probability.PMF.tsum_toReal_mul_le_affine_of_support μ
        (a := (k : ℝ) * e ^ (k + 1)) (b := -((k + 1 : ℕ) : ℝ) * e ^ k) hgpow hg fun a _ => by
          have hb := one_add_mul_le_pow (a := g a / e - 1)
            (by linarith [div_nonneg (hnn a) he.le]) (k + 1)
          have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg he.le (k + 1))
          have hl : (1 + ((k + 1 : ℕ) : ℝ) * (g a / e - 1)) * e ^ (k + 1) =
              -((k : ℝ) * e ^ (k + 1) + -((k + 1 : ℕ) : ℝ) * e ^ k * g a) := by
            field_simp [he.ne']
            push_cast
            ring
          have hr : (1 + (g a / e - 1)) ^ (k + 1) * e ^ (k + 1) = g a ^ (k + 1) := by
            rw [add_sub_cancel, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ he.ne')]
          linarith
      simp only [mul_neg, tsum_neg] at haff
      linarith [show (k : ℝ) * e ^ (k + 1) + -((k + 1 : ℕ) : ℝ) * e ^ k * e = -(e ^ (k + 1)) by
        push_cast
        ring]

private theorem toOuterMeasure_bind_toReal_tsum {α β : Type*} (μ : PMF α) (K : α → PMF β)
    (S : Set β) :
    ((μ.bind K).toOuterMeasure S).toReal =
      ∑' a, (μ a).toReal * ((K a).toOuterMeasure S).toReal := by
  rw [PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp only [ENNReal.toReal_mul]

/-- Replicating a deterministic strategy `f` across all `L` copies wins `G.clone J L` with
probability at least `G.winProb f ^ L`, by Jensen's inequality for `x ↦ x ^ L`. -/
theorem pow_winProb_le_winProb_clone (G : KPlayerGame P Q A) (J : Set P) (L : ℕ)
    (f : ∀ i : P, Q i → A i) :
    G.winProb f ^ L ≤ (G.clone J L).winProb fun p => f p.2 := by
  let res : (∀ i : P, Q i) → ∀ i : {i // i ∈ J}, Q i.val := fun q i => q i.val
  let μJ := G.questions.map res
  let K (qJ : ∀ i : {i // i ∈ J}, Q i.val) :=
    Probability.PMF.conditionalSnd (G.questions.map fun q => (res q, q)) qJ
  let E : Set (∀ i : P, Q i) := {q | G.accepts q fun i => f i (q i)}
  let E' : Set (∀ p : Fin L × P, Q p.2) := {x | (G.clone J L).accepts x fun p => f p.2 (x p)}
  have hcond (qJ : ∀ i : {i // i ∈ J}, Q i.val) (hμ : μJ qJ ≠ 0) :
      (((Probability.PMF.iid (K qJ) L).map fun qs (p : Fin L × P) => qs p.1 p.2).toOuterMeasure
        E').toReal = ((K qJ).toOuterMeasure E).toReal ^ L := by
    rw [PMF.toOuterMeasure_map_apply, ← ENNReal.toReal_pow]
    congr 1
    have hset : (fun (qs : Fin L → ∀ i : P, Q i) (p : Fin L × P) => qs p.1 p.2) ⁻¹' E' ∩
        (Probability.PMF.iid (K qJ) L).support =
        {qs : Fin L → ∀ i : P, Q i | ∀ ℓ : Fin L, qs ℓ ∈ E} ∩
          (Probability.PMF.iid (K qJ) L).support := by
      ext qs
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, E', E, clone_accepts,
        Probability.PMF.mem_support_iid_iff]
      refine and_congr_left fun hsupp => and_iff_left fun ℓ₁ ℓ₂ i hi => congrArg (f i) ?_
      have h1 := Probability.PMF.eq_of_mem_support_conditionalSnd_map G.questions res hμ (hsupp ℓ₁)
      have h2 := Probability.PMF.eq_of_mem_support_conditionalSnd_map G.questions res hμ (hsupp ℓ₂)
      exact (congrFun h1 ⟨i, hi⟩).trans (congrFun h2 ⟨i, hi⟩).symm
    rw [← PMF.toOuterMeasure_apply_inter_support, hset, PMF.toOuterMeasure_apply_inter_support,
      Probability.PMF.toOuterMeasure_iid_forall]
  have hG : G.winProb f = ∑' qJ, (μJ qJ).toReal * ((K qJ).toOuterMeasure E).toReal := by
    have hlaw : G.questions = μJ.bind K := by
      have h := Probability.PMF.bind_pure_eq_bind_conditionalSnd_map G.questions res fun _ => id
      simpa only [id_eq, PMF.bind_pure, PMF.map_id] using h
    rw [winProb_eq, hlaw, toOuterMeasure_bind_toReal_tsum]
  have hC : (G.clone J L).winProb (fun p => f p.2) =
      ∑' qJ, (μJ qJ).toReal * ((K qJ).toOuterMeasure E).toReal ^ L := by
    rw [winProb_eq, clone_questions, toOuterMeasure_bind_toReal_tsum]
    refine tsum_congr fun qJ => ?_
    by_cases hμ : μJ qJ = 0
    · change (μJ qJ).toReal * _ = (μJ qJ).toReal * _
      simp [hμ]
    · exact congrArg ((μJ qJ).toReal * ·) (hcond qJ hμ)
  rw [hG, hC]
  exact pow_tsum_toReal_mul_le μJ (fun _ => ENNReal.toReal_nonneg)
    (fun qJ => Probability.PMF.toOuterMeasure_toReal_le_one (K qJ) E) L

/-- **Jensen lower bound for player cloning** (`Mittal2026`, Section 3.1, Lemma 3.2(i)):
`G.value ^ L ≤ (G.clone J L).value` for every game `G`, shared set `J`, and `L : ℕ`. -/
theorem pow_value_le_value_clone (G : KPlayerGame P Q A) (J : Set P) (L : ℕ) :
    G.value ^ L ≤ (G.clone J L).value := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h1 : (G.clone J 0).winProb (fun p => Fin.elim0 p.1) = 1 :=
      ((G.clone J 0).winProb_eq_one_iff _).mpr fun _ _ =>
        (G.clone_accepts J 0 _ _).mpr ⟨fun ℓ => Fin.elim0 ℓ, fun ℓ => Fin.elim0 ℓ⟩
    simpa only [pow_zero] using h1 ▸ (G.clone J 0).winProb_le_value _
  · simpa [Real.rpow_natCast] using
      (Real.le_rpow_inv_iff_of_pos G.value_nonneg (G.clone J L).value_nonneg
        (Nat.cast_pos.mpr hL)).mp <|
        G.value_le (Real.rpow_nonneg (G.clone J L).value_nonneg _) fun f =>
          (Real.le_rpow_inv_iff_of_pos (G.winProb_nonneg f) (G.clone J L).value_nonneg
            (Nat.cast_pos.mpr hL)).mpr <| by
            simpa [Real.rpow_natCast] using
              (G.pow_winProb_le_winProb_clone J L f).trans ((G.clone J L).winProb_le_value _)

scoped grind_pattern pow_value_le_value_clone => (G.clone J L).value

private theorem pi_transpose_apply {I : Type*} [Finite I] {X : I → Type*} [∀ i, Finite (X i)]
    (μ : PMF (∀ i : I, X i)) (n : ℕ) (z : ∀ i : I, Fin n → X i) :
    ((Probability.PMF.pi fun _ : Fin n => μ).map fun q i r => q r i) z =
      ∏ r : Fin n, μ (fun i => z i r) := by
  have hinj : Function.Injective (fun (q : Fin n → ∀ i : I, X i) i r => q r i) :=
    fun _ _ h => funext fun r => funext fun i => congrFun (congrFun h i) r
  have h := Cslib.Probability.PMF.map_apply_of_injective
    (Probability.PMF.pi fun _ : Fin n => μ) hinj (fun r i => z i r)
  simpa only [Probability.PMF.pi_apply] using h

/-- **Exact commutativity of player cloning with parallel repetition** (`Mittal2026`, Section 3.1,
Lemma 3.2(iii)): `(G.pow n).clone J L = (G.clone J L).pow n`. -/
theorem clone_pow_eq_pow_clone [Finite P] [∀ i, Finite (Q i)] (G : KPlayerGame P Q A)
    (J : Set P) (L n : ℕ) :
    (G.pow n).clone J L = (G.clone J L).pow n := by
  classical
  ext x a
  · rcases Nat.eq_zero_or_pos L with rfl | hL
    · have hsub : Subsingleton (∀ p : Fin 0 × P, Fin n → Q p.2) :=
        ⟨fun _ _ => funext fun p => Fin.elim0 p.1⟩
      have h1 (μ : PMF (∀ p : Fin 0 × P, Fin n → Q p.2)) : μ x = 1 := by
        simpa [tsum_fintype, Subsingleton.elim _ x] using μ.tsum_coe
      rw [h1, h1]
    · have hmarg (qJ : ∀ i : {i // i ∈ J}, Fin n → Q i.val) :
          ((G.pow n).questions.map fun q (i : {i // i ∈ J}) => q i.val) qJ =
            ∏ r : Fin n, (G.questions.map fun q (i : {i // i ∈ J}) => q i.val)
              (fun i => qJ i r) := by
        have heq : (G.pow n).questions.map (fun q (i : {i // i ∈ J}) => q i.val) =
            (Probability.PMF.pi fun _ : Fin n =>
              G.questions.map fun q (i : {i // i ∈ J}) => q i.val).map fun q i r => q r i := by
          rw [pow_questions, PMF.map_comp, Probability.PMF.pi_map, PMF.map_comp]
          rfl
        rw [heq, pi_transpose_apply]
      rw [clone_questions_apply (G.pow n) J hL x, pow_questions (G.clone J L) n,
        pi_transpose_apply]
      simp_rw [clone_questions_apply G J hL]
      have hagree_iff :
          (∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → x (ℓ₁, i) = x (ℓ₂, i)) ↔
            ∀ r : Fin n, ∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → x (ℓ₁, i) r = x (ℓ₂, i) r :=
        ⟨fun h r ℓ₁ ℓ₂ i hi => congrFun (h ℓ₁ ℓ₂ i hi) r,
          fun h ℓ₁ ℓ₂ i hi => funext fun r => h r ℓ₁ ℓ₂ i hi⟩
      by_cases hagree : ∀ (ℓ₁ ℓ₂ : Fin L) (i : P), i ∈ J → x (ℓ₁, i) = x (ℓ₂, i)
      · rw [ite_eq_left hagree]
        have hagree' := hagree_iff.mp hagree
        rw [hmarg, Finset.prod_congr rfl fun r _ => ite_eq_left (hagree' r),
          Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        rw [pow_questions G n, pi_transpose_apply,
          ENNReal.prod_div_distrib_of_ne_top (fun r _ => PMF.apply_ne_top _ _)]
      · rw [ite_eq_right hagree]
        obtain ⟨r₀, hr₀⟩ := not_forall.mp (mt hagree_iff.mpr hagree)
        exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)).symm
  · simp only [clone_accepts, pow_accepts, funext_iff]
    exact ⟨fun ⟨h1, h2⟩ r => ⟨fun ℓ => h1 ℓ r, fun ℓ₁ ℓ₂ i hi => h2 ℓ₁ ℓ₂ i hi r⟩,
      fun h => ⟨fun ℓ r => (h r).1 ℓ, fun ℓ₁ ℓ₂ i hi r => (h r).2 ℓ₁ ℓ₂ i hi⟩⟩

/-- Player cloning commutes with parallel repetition at the level of classical value
(`Mittal2026`, Section 3.1, Lemma 3.2(iii)). -/
@[simp, scoped grind =]
theorem value_clone_pow [Finite P] [∀ i, Finite (Q i)] (G : KPlayerGame P Q A)
    (J : Set P) (L n : ℕ) :
    ((G.pow n).clone J L).value = ((G.clone J L).pow n).value :=
  congrArg KPlayerGame.value (G.clone_pow_eq_pow_clone J L n)

/-! ### Iterated player cloning (`CloningTransform`) and refutability -/

/-- An **iterated player-cloning transformation** on player set `P`, indexed by its copy index
type `C : Type`. Each `.step` clones with multiplicity `L ≥ 1` while fixing the subset
`J : Set (C × P)` of current players. -/
inductive CloningTransform (P : Type u) : Type → Type (max (u + 1) 1) where
  /-- The identity cloning transformation (one copy `Unit`). -/
  | id : CloningTransform P Unit
  /-- One player-cloning step fixing `J` with multiplicity `L ≥ 1`. -/
  | step {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ) (hL : 1 ≤ L) :
      CloningTransform P (Fin L × C)

namespace CloningTransform

/-- Total number of copies of the base game produced by `Φ`. -/
def copyCount : {C : Type} → CloningTransform P C → ℕ
  | _, .id => 1
  | _, .step Φ _ L _ => L * Φ.copyCount

/-- Copy count of `CloningTransform.id`. -/
@[simp, scoped grind =]
theorem copyCount_id : (CloningTransform.id (P := P)).copyCount = 1 := by
  rw [copyCount]

/-- Copy count of `CloningTransform.step`. -/
@[simp, scoped grind =]
theorem copyCount_step {C : Type} (Φ : CloningTransform P C) (J : Set (C × P))
    (L : ℕ) (hL : 1 ≤ L) :
    (Φ.step J L hL).copyCount = L * Φ.copyCount := by
  rw [copyCount]

/-- Every cloning transform produces at least one copy (`1 ≤ Φ.copyCount`). -/
theorem copyCount_pos {C : Type} (Φ : CloningTransform P C) : 1 ≤ Φ.copyCount := by
  induction Φ with
  | id => exact le_rfl
  | step Φ _ L hL ih => exact Nat.mul_pos hL ih

scoped grind_pattern copyCount_pos => Φ.copyCount

/-- The copy index type `C` of any cloning transform is finite. -/
theorem finiteCopy {C : Type} (Φ : CloningTransform P C) : Finite C := by
  induction Φ with
  | id => infer_instance
  | step _ _ _ _ ih =>
    have := ih
    infer_instance

/-- The copy index type `C` of any cloning transform is nonempty. -/
theorem nonemptyCopy {C : Type} (Φ : CloningTransform P C) : Nonempty C := by
  induction Φ with
  | id => exact ⟨()⟩
  | step _ _ L hL ih => exact ⟨(⟨0, hL⟩, Classical.choice ih)⟩

/-- Pairwise **player-agreement relation** induced by `Φ`: `Φ.agree i c₁ c₂` holds iff copies `c₁`
and `c₂` are forced to share player `i` (receiving the same question and outputting the same
answer). -/
def agree : {C : Type} → CloningTransform P C → P → C → C → Prop
  | _, .id, _, _, _ => True
  | _, .step Φ J _ _, i, (ℓ₁, c₁), (ℓ₂, c₂) =>
      Φ.agree i c₁ c₂ ∧ (ℓ₁ = ℓ₂ ∨ ∃ c, Φ.agree i c₁ c ∧ (c, i) ∈ J)

/-- Agreement relation for `CloningTransform.id`. -/
@[simp]
theorem agree_id (i : P) (c₁ c₂ : Unit) :
    (CloningTransform.id (P := P)).agree i c₁ c₂ ↔ True := by
  rw [agree]

/-- Agreement relation for `CloningTransform.step`. -/
@[simp]
theorem agree_step {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ) (hL : 1 ≤ L)
    (i : P) (p₁ p₂ : Fin L × C) :
    (Φ.step J L hL).agree i p₁ p₂ ↔
      Φ.agree i p₁.2 p₂.2 ∧ (p₁.1 = p₂.1 ∨ ∃ c, Φ.agree i p₁.2 c ∧ (c, i) ∈ J) := by
  rcases p₁ with ⟨ℓ₁, c₁⟩
  rcases p₂ with ⟨ℓ₂, c₂⟩
  rw [agree]

/-- `Φ.agree i` is reflexive. -/
theorem agree_refl {C : Type} (Φ : CloningTransform P C) (i : P) (c : C) : Φ.agree i c c := by
  induction Φ with
  | id =>
    rw [agree_id]
    trivial
  | step Φ _ _ _ ih =>
    rw [agree_step]
    exact ⟨ih c.2, Or.inl rfl⟩

/-- `Φ.agree i` is transitive. -/
theorem agree_trans {C : Type} (Φ : CloningTransform P C) {i : P} {c₁ c₂ c₃ : C}
    (h₁ : Φ.agree i c₁ c₂) (h₂ : Φ.agree i c₂ c₃) : Φ.agree i c₁ c₃ := by
  induction Φ with
  | id =>
    rw [agree_id]
    trivial
  | step Φ _ _ _ ih =>
    rcases c₁ with ⟨ℓ₁, a⟩
    rcases c₂ with ⟨ℓ₂, b⟩
    rcases c₃ with ⟨ℓ₃, c⟩
    rw [agree_step] at h₁ h₂ ⊢
    refine ⟨ih h₁.1 h₂.1, ?_⟩
    rcases h₁.2 with rfl | ⟨d, hd, hJ⟩
    · rcases h₂.2 with rfl | ⟨d, hd, hJ⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨d, ih h₁.1 hd, hJ⟩
    · exact Or.inr ⟨d, hd, hJ⟩

/-- `Φ.agree i` is symmetric. -/
theorem agree_symm {C : Type} (Φ : CloningTransform P C) {i : P} {c₁ c₂ : C}
    (h : Φ.agree i c₁ c₂) : Φ.agree i c₂ c₁ := by
  induction Φ with
  | id =>
    rw [agree_id]
    trivial
  | step Φ _ _ _ ih =>
    rcases c₁ with ⟨ℓ₁, d₁⟩
    rcases c₂ with ⟨ℓ₂, d₂⟩
    rw [agree_step] at h ⊢
    exact ⟨ih h.1, h.2.imp Eq.symm fun ⟨c, hc, hJ⟩ => ⟨c, Φ.agree_trans (ih h.1) hc, hJ⟩⟩

/-- Apply a cloning transform `Φ` to a game `G : KPlayerGame P Q A`, producing a game on player
set `C × P`. -/
noncomputable def apply (G : KPlayerGame P Q A) :
    {C : Type} → CloningTransform P C → KPlayerGame (C × P) (fun p => Q p.2) (fun p => A p.2)
  | _, .id =>
      { questions := G.questions.map fun q p => q p.2
        accepts := fun x a => G.accepts (fun i => x ((), i)) (fun i => a ((), i)) }
  | _, .step Φ J L _ =>
      { questions := ((Φ.apply G).clone J L).questions.map fun q ⟨⟨ℓ, c⟩, i⟩ => q (ℓ, (c, i))
        accepts := fun x a =>
          ((Φ.apply G).clone J L).accepts
            (fun ⟨ℓ, c, i⟩ => x ((ℓ, c), i)) (fun ⟨ℓ, c, i⟩ => a ((ℓ, c), i)) }

/-- Question law of `CloningTransform.id.apply G`. -/
@[scoped grind =]
theorem apply_id_questions (G : KPlayerGame P Q A) :
    ((CloningTransform.id (P := P)).apply G).questions =
      G.questions.map fun q (p : Unit × P) => q p.2 := by
  rw [apply]

/-- Acceptance predicate of `CloningTransform.id.apply G`. -/
@[simp]
theorem apply_id_accepts (G : KPlayerGame P Q A)
    (x : ∀ p : Unit × P, Q p.2) (a : ∀ p : Unit × P, A p.2) :
    ((CloningTransform.id (P := P)).apply G).accepts x a ↔
      G.accepts (fun i => x ((), i)) (fun i => a ((), i)) := by
  rw [apply]

/-- Question law of `(Φ.step J L hL).apply G`. -/
@[scoped grind =]
theorem apply_step_questions {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ)
    (hL : 1 ≤ L) (G : KPlayerGame P Q A) :
    ((Φ.step J L hL).apply G).questions =
      ((Φ.apply G).clone J L).questions.map
        fun q ⟨⟨ℓ, c⟩, i⟩ => q (ℓ, (c, i)) := by
  rw [apply]

/-- Acceptance predicate of `(Φ.step J L hL).apply G`. -/
@[simp]
theorem apply_step_accepts {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ)
    (hL : 1 ≤ L) (G : KPlayerGame P Q A)
    (x : ∀ p : (Fin L × C) × P, Q p.2) (a : ∀ p : (Fin L × C) × P, A p.2) :
    ((Φ.step J L hL).apply G).accepts x a ↔
      ((Φ.apply G).clone J L).accepts
        (fun ⟨ℓ, c, i⟩ => x ((ℓ, c), i)) (fun ⟨ℓ, c, i⟩ => a ((ℓ, c), i)) := by
  rw [apply]

/-- Pointwise mass formula for `CloningTransform.id.apply G`. -/
theorem apply_id_questions_apply (G : KPlayerGame P Q A) (x : ∀ p : Unit × P, Q p.2) :
    ((CloningTransform.id (P := P)).apply G).questions x = G.questions (fun i => x ((), i)) := by
  rw [apply_id_questions]
  exact Cslib.Probability.PMF.map_apply_of_injective G.questions
    (fun q₁ q₂ h => funext fun i => congrFun h ((), i)) (fun i => x ((), i))

/-- Pointwise mass formula for `(Φ.step J L hL).apply G`. -/
theorem apply_step_questions_apply {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ)
    (hL : 1 ≤ L) (G : KPlayerGame P Q A) (x : ∀ p : (Fin L × C) × P, Q p.2) :
    ((Φ.step J L hL).apply G).questions x =
      ((Φ.apply G).clone J L).questions (fun ⟨ℓ, c, i⟩ => x ((ℓ, c), i)) := by
  let f : (∀ p : Fin L × (C × P), Q p.2.2) → ∀ p : (Fin L × C) × P, Q p.2 :=
    fun q ⟨⟨ℓ, c⟩, i⟩ => q (ℓ, (c, i))
  have hx : f (fun ⟨ℓ, c, i⟩ => x ((ℓ, c), i)) = x := funext fun ⟨⟨ℓ, c⟩, i⟩ => rfl
  have hmap := Cslib.Probability.PMF.map_apply_of_injective (f := f)
    ((Φ.apply G).clone J L).questions
    (fun q₁ q₂ h => funext fun ⟨ℓ, c, i⟩ => congrFun h ((ℓ, c), i))
    (fun ⟨ℓ, c, i⟩ => x ((ℓ, c), i))
  rw [apply_step_questions, ← hx]
  exact hmap

private theorem step_copy_agree_iff {C : Type} (Φ : CloningTransform P C) (J : Set (C × P))
    (L : ℕ) (hL : 1 ≤ L) {V : P → Type*} (v : ∀ p : (Fin L × C) × P, V p.2)
    (R : Fin L × C → Prop) :
    ((∀ ℓ : Fin L, (∀ c : C, R (ℓ, c)) ∧
        ∀ (i : P) (c₁ c₂ : C), Φ.agree i c₁ c₂ → v ((ℓ, c₁), i) = v ((ℓ, c₂), i)) ∧
      ∀ (ℓ₁ ℓ₂ : Fin L) (p : C × P), p ∈ J → v ((ℓ₁, p.1), p.2) = v ((ℓ₂, p.1), p.2)) ↔
    (∀ c : Fin L × C, R c) ∧
      ∀ (i : P) (c₁ c₂ : Fin L × C), (Φ.step J L hL).agree i c₁ c₂ → v (c₁, i) = v (c₂, i) := by
  constructor
  · rintro ⟨hcopy, hJ⟩
    refine ⟨fun ⟨ℓ, c⟩ => (hcopy ℓ).1 c, fun i ⟨ℓ₁, c₁⟩ ⟨ℓ₂, c₂⟩ hstep => ?_⟩
    rw [agree_step] at hstep
    rcases hstep.2 with rfl | ⟨c, hc, hci⟩
    · exact (hcopy ℓ₁).2 i c₁ c₂ hstep.1
    · exact ((hcopy ℓ₁).2 i c₁ c hc).trans
        ((hJ ℓ₁ ℓ₂ (c, i) hci).trans
          ((hcopy ℓ₂).2 i c c₂ (Φ.agree_trans (Φ.agree_symm hc) hstep.1)))
  · rintro ⟨hcopy, hagree⟩
    refine ⟨fun ℓ => ⟨fun c => hcopy (ℓ, c), fun i c₁ c₂ h =>
        hagree i (ℓ, c₁) (ℓ, c₂) ((agree_step Φ J L hL i _ _).mpr ⟨h, Or.inl rfl⟩)⟩,
      fun ℓ₁ ℓ₂ ⟨c, i⟩ hci => hagree i (ℓ₁, c) (ℓ₂, c)
        ((agree_step Φ J L hL i _ _).mpr
          ⟨Φ.agree_refl i c, Or.inr ⟨c, Φ.agree_refl i c, hci⟩⟩)⟩

/-- Exact support characterization of `(Φ.apply G).questions`: every copy lies in
`G.questions.support` and copies related by `Φ.agree i` receive the same question for player `i`. -/
theorem mem_support_apply_iff {C : Type} (Φ : CloningTransform P C) (G : KPlayerGame P Q A)
    (x : ∀ p : C × P, Q p.2) :
    x ∈ (Φ.apply G).questions.support ↔
      (∀ c : C, (fun i => x (c, i)) ∈ G.questions.support) ∧
        (∀ (i : P) (c₁ c₂ : C), Φ.agree i c₁ c₂ → x (c₁, i) = x (c₂, i)) := by
  induction Φ with
  | id =>
    rw [PMF.mem_support_iff, apply_id_questions_apply, ← PMF.mem_support_iff]
    exact ⟨fun h => ⟨fun () => h, fun _ () () _ => rfl⟩, fun h => h.1 ()⟩
  | step Φ J L hL ih =>
    rw [PMF.mem_support_iff, apply_step_questions_apply, ← PMF.mem_support_iff,
      mem_support_clone_iff]
    simp_rw [ih]
    exact Φ.step_copy_agree_iff J L hL x fun c => (fun i => x (c, i)) ∈ G.questions.support

/-- Exact acceptance characterization of `Φ.apply G`: every copy accepts in `G` and copies related
by `Φ.agree i` output the same answer for player `i`. -/
theorem apply_accepts_iff {C : Type} (Φ : CloningTransform P C) (G : KPlayerGame P Q A)
    (x : ∀ p : C × P, Q p.2) (a : ∀ p : C × P, A p.2) :
    (Φ.apply G).accepts x a ↔
      (∀ c : C, G.accepts (fun i => x (c, i)) (fun i => a (c, i))) ∧
        (∀ (i : P) (c₁ c₂ : C), Φ.agree i c₁ c₂ → a (c₁, i) = a (c₂, i)) := by
  induction Φ with
  | id =>
    rw [apply_id_accepts]
    exact ⟨fun h => ⟨fun () => h, fun _ () () _ => rfl⟩, fun h => h.1 ()⟩
  | step Φ J L hL ih =>
    rw [apply_step_accepts, clone_accepts]
    simp_rw [ih]
    exact Φ.step_copy_agree_iff J L hL a fun c => G.accepts (fun i => x (c, i)) (fun i => a (c, i))

/-- `CloningTransform.id.apply G` preserves the classical value of `G`. -/
@[simp, scoped grind =]
theorem value_apply_id (G : KPlayerGame P Q A) :
    ((CloningTransform.id (P := P)).apply G).value = G.value := by
  let e : (∀ p : Unit × P, Q p.2 → A p.2) ≃ (∀ i : P, Q i → A i) :=
    { toFun := fun f i => f ((), i)
      invFun := fun g p => g p.2
      left_inv := fun _ => funext fun ⟨(), _⟩ => rfl
      right_inv := fun _ => rfl }
  have hwin (f : ∀ p : Unit × P, Q p.2 → A p.2) :
      ((CloningTransform.id (P := P)).apply G).winProb f = G.winProb (e f) := by
    rw [winProb_eq, apply_id_questions, PMF.toOuterMeasure_map_apply, winProb_eq]
    rfl
  simp only [value_eq, hwin]
  exact e.iSup_congr fun _ => rfl

/-- `(Φ.step J L hL).apply G` has the same classical value as `(Φ.apply G).clone J L`. -/
@[simp, scoped grind =]
theorem value_apply_step {C : Type} (Φ : CloningTransform P C) (J : Set (C × P)) (L : ℕ)
    (hL : 1 ≤ L) (G : KPlayerGame P Q A) :
    ((Φ.step J L hL).apply G).value = ((Φ.apply G).clone J L).value := by
  let e : (∀ p : (Fin L × C) × P, Q p.2 → A p.2) ≃ (∀ p : Fin L × (C × P), Q p.2.2 → A p.2.2) :=
    { toFun := fun f p => f ((p.1, p.2.1), p.2.2)
      invFun := fun g p => g (p.1.1, (p.1.2, p.2))
      left_inv := fun _ => funext fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun _ => funext fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hwin (f : ∀ p : (Fin L × C) × P, Q p.2 → A p.2) :
      ((Φ.step J L hL).apply G).winProb f = ((Φ.apply G).clone J L).winProb (e f) := by
    rw [winProb_eq, apply_step_questions, PMF.toOuterMeasure_map_apply, winProb_eq]
    rfl
  simp only [value_eq, hwin]
  exact e.iSup_congr fun _ => rfl

/-- Iterated Jensen lower bound: `G.value ^ Φ.copyCount ≤ (Φ.apply G).value`. -/
theorem pow_value_le_value_apply {C : Type} (Φ : CloningTransform P C) (G : KPlayerGame P Q A) :
    G.value ^ Φ.copyCount ≤ (Φ.apply G).value := by
  induction Φ with
  | id => simp
  | step Φ J L _ ih =>
    rw [copyCount_step, mul_comm, pow_mul, value_apply_step]
    exact (pow_le_pow_left₀ (pow_nonneg G.value_nonneg _) ih L).trans
      ((Φ.apply G).pow_value_le_value_clone J L)

/-- Every cloning transform commutes exactly with `n`-fold parallel repetition. -/
theorem apply_pow_eq_pow_apply [Finite P] [∀ i, Finite (Q i)] {C : Type}
    (Φ : CloningTransform P C) [Finite C] (G : KPlayerGame P Q A) (n : ℕ) :
    Φ.apply (G.pow n) = (Φ.apply G).pow n := by
  revert ‹Finite C›
  induction Φ with
  | id =>
    intro _
    ext x a
    · simp only [apply_id_questions, pow_questions, Probability.PMF.pi_map, PMF.map_comp]
      rfl
    · simp only [apply_id_accepts, pow_accepts]
  | step Φ J L hL ih =>
    intro _
    have := Φ.finiteCopy
    have hih := ih
    ext x a
    · simp only [apply_step_questions, hih, (Φ.apply G).clone_pow_eq_pow_clone J L n,
        pow_questions, Probability.PMF.pi_map, PMF.map_comp]
      rfl
    · simp only [apply_step_accepts, hih, (Φ.apply G).clone_pow_eq_pow_clone J L n, pow_accepts]

end CloningTransform

/-! ### Refutability and exponential parallel-repetition decay -/

/-- A game `G` is **refutable** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.1][Mittal2026]) if some iterated player-cloning transform `Φ`
produces a game `Φ.apply G` possessing an unsatisfiable supported question tuple `y`. -/
def IsRefutable (G : KPlayerGame P Q A) : Prop :=
  ∃ (C : Type) (Φ : CloningTransform P C) (y : ∀ p : C × P, Q p.2),
    y ∈ (Φ.apply G).questions.support ∧ ∀ a : ∀ p : C × P, A p.2, ¬ (Φ.apply G).accepts y a

/-- Defining equivalence for `KPlayerGame.IsRefutable`. -/
theorem isRefutable_iff (G : KPlayerGame P Q A) :
    G.IsRefutable ↔
      ∃ (C : Type) (Φ : CloningTransform P C) (y : ∀ p : C × P, Q p.2),
        y ∈ (Φ.apply G).questions.support ∧ ∀ a : ∀ p : C × P, A p.2, ¬ (Φ.apply G).accepts y a :=
  Iff.rfl

/-- **Explicit-rate exponential parallel-repetition decay from a refuting cloning transform**:
if `y` is unsatisfiable in `Φ.apply G`, then
`(G.pow n).value ≤ Real.exp (-(((Φ.apply G).questions y).toReal / Φ.copyCount) * n)` for all
`n : ℕ`. -/
theorem value_pow_le_exp_of_unsat_apply [Finite P] [∀ i, Finite (Q i)] (G : KPlayerGame P Q A)
    {C : Type} (Φ : CloningTransform P C) {y : ∀ p : C × P, Q p.2}
    (hunsat : ∀ a : ∀ p : C × P, A p.2, ¬ (Φ.apply G).accepts y a) (n : ℕ) :
    (G.pow n).value ≤ Real.exp (-(((Φ.apply G).questions y).toReal / (Φ.copyCount : ℝ)) * n) := by
  have := Φ.finiteCopy
  have hT_pos : (0 : ℝ) < Φ.copyCount := Nat.cast_pos.mpr Φ.copyCount_pos
  have hT_ne : Φ.copyCount ≠ 0 := Nat.pos_iff_ne_zero.mp Φ.copyCount_pos
  have hpow : (G.pow n).value ^ Φ.copyCount ≤
      Real.exp (-(((Φ.apply G).questions y).toReal / (Φ.copyCount : ℝ)) * n) ^ Φ.copyCount := by
    calc (G.pow n).value ^ Φ.copyCount
        ≤ (Φ.apply (G.pow n)).value := Φ.pow_value_le_value_apply (G.pow n)
      _ = ((Φ.apply G).pow n).value := by rw [Φ.apply_pow_eq_pow_apply G n]
      _ ≤ Real.exp (-((Φ.apply G).questions y).toReal * n) :=
          (Φ.apply G).value_pow_le_exp_of_unsat hunsat n
      _ = Real.exp (-(((Φ.apply G).questions y).toReal / (Φ.copyCount : ℝ)) * n) ^ Φ.copyCount := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp [hT_pos.ne']
  exact le_of_pow_le_pow_left₀ hT_ne (Real.exp_nonneg _) hpow

/-- **Refutability implies exponential parallel-repetition decay** (`Mittal2026`, Section 3.1):
every refutable finite game `G` satisfies `(G.pow n).value ≤ Real.exp (-c * n)` for an explicit
constant `c > 0` and all `n : ℕ`. -/
theorem exists_exp_decay_of_isRefutable [Finite P] [∀ i, Finite (Q i)] (G : KPlayerGame P Q A)
    (href : G.IsRefutable) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (G.pow n).value ≤ Real.exp (-c * n) := by
  obtain ⟨C, Φ, y, hy, hunsat⟩ := href
  refine ⟨((Φ.apply G).questions y).toReal / (Φ.copyCount : ℝ),
    div_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _))
      (Nat.cast_pos.mpr Φ.copyCount_pos),
    fun n => G.value_pow_le_exp_of_unsat_apply Φ hunsat n⟩

/-- Every refutable game has classical value strictly less than `1`. -/
theorem value_lt_one_of_isRefutable (G : KPlayerGame P Q A) (href : G.IsRefutable) :
    G.value < 1 := by
  obtain ⟨C, Φ, y, hy, hunsat⟩ := href
  have hy_pos : 0 < ((Φ.apply G).questions y).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _)
  have hval : (Φ.apply G).value ≤ 1 - ((Φ.apply G).questions y).toReal :=
    (Φ.apply G).value_le (sub_nonneg.mpr (Probability.PMF.toReal_apply_le_one _ _)) fun f =>
      (Φ.apply G).winProb_le_one_sub_of_not_accepts f (hunsat _)
  have hpow_lt : G.value ^ Φ.copyCount < 1 :=
    (Φ.pow_value_le_value_apply G).trans_lt (hval.trans_lt (by linarith))
  exact lt_of_not_ge fun hge => hpow_lt.not_ge (one_le_pow₀ hge)

/-! ### Explicit 3-step `L = 2` refutation of `antiCorrelationGame 3` (`Mittal2026`, Prop. A.2) -/

section AntiCorrelationThree

private abbrev AC3Copy1 := Fin 2 × Unit
private abbrev AC3Copy2 := Fin 2 × AC3Copy1
private abbrev AC3Copy3 := Fin 2 × AC3Copy2

private def ac3J1 : Set (Unit × Fin 3) := {((), 0)}
private def ac3J2 : Set (AC3Copy1 × Fin 3) := {((0, ()), 1), ((1, ()), 1)}
private def ac3J3 : Set (AC3Copy2 × Fin 3) := {((0, (1, ())), 1), ((0, (0, ())), 2)}

private def ac3Transform1 : CloningTransform (Fin 3) AC3Copy1 :=
  CloningTransform.id.step ac3J1 2 (by decide)

private def ac3Transform2 : CloningTransform (Fin 3) AC3Copy2 :=
  ac3Transform1.step ac3J2 2 (by decide)

private def ac3Transform3 : CloningTransform (Fin 3) AC3Copy3 :=
  ac3Transform2.step ac3J3 2 (by decide)

private def ac3Q1 (ℓ0 ℓ1 : Fin 3) : AC3Copy1 × Fin 3 → Bool := fun ⟨⟨c1, ()⟩, i⟩ =>
  antiCorrelationQuestion (if c1 = 0 then ℓ0 else ℓ1) i

private def ac3Query2A : AC3Copy2 × Fin 3 → Bool := fun ⟨⟨c2, c1⟩, i⟩ =>
  if c2 = 0 then ac3Q1 0 0 (c1, i) else ac3Q1 2 2 (c1, i)

private def ac3Query2B : AC3Copy2 × Fin 3 → Bool := fun ⟨⟨_, c1⟩, i⟩ =>
  ac3Q1 1 2 (c1, i)

private def ac3Query3 : AC3Copy3 × Fin 3 → Bool := fun ⟨⟨c3, c2⟩, i⟩ =>
  if c3 = 0 then ac3Query2A (c2, i) else ac3Query2B (c2, i)

private theorem ac3_inv3_add_inv6 : (3 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add]

private theorem clone_two_questions_apply {P : Type*} {Q : P → Type*}
    {A : P → Type*} (G : KPlayerGame P Q A) (J : Set P)
    (q : ∀ p : Fin 2 × P, Q p.2) (hag : ∀ p ∈ J, q (0, p) = q (1, p))
    {m r : ℝ≥0∞}
    (hm : (G.questions.map fun r (i : {i // i ∈ J}) => r i.val)
      (fun i => q (0, i.val)) = m) (hm0 : m ≠ 0)
    (hr : G.questions (fun i => q (0, i)) * G.questions (fun i => q (1, i)) = r * m) :
    (G.clone J 2).questions q = r := by
  classical
  have hagree : ∀ (a c : Fin 2) (p : P), p ∈ J → q (a, p) = q (c, p) := by
    intro a c p hp
    fin_cases a <;> fin_cases c
    · rfl
    · exact hag p hp
    · exact (hag p hp).symm
    · rfl
  have hmtop : m ≠ ⊤ := hm ▸ PMF.apply_ne_top _ _
  rw [clone_questions_apply G J (by decide), ite_eq_left hagree, Fin.prod_univ_two,
    show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hm]
  simp only [ENNReal.div_eq_inv_mul]
  calc m * ((m⁻¹ * G.questions fun i => q (0, i)) * (m⁻¹ * G.questions fun i => q (1, i)))
      = m * m⁻¹ * (m⁻¹ * (G.questions (fun i => q (0, i)) * G.questions (fun i => q (1, i)))) := by
          ring
    _ = 1 * (m⁻¹ * (r * m)) := by rw [ENNReal.mul_inv_cancel hm0 hmtop, hr]
    _ = r * (m * m⁻¹) := by ring
    _ = r := by rw [ENNReal.mul_inv_cancel hm0 hmtop, mul_one]

private theorem ac3_step1_apply (ℓ0 ℓ1 : Fin 3)
    (hag : antiCorrelationQuestion ℓ0 0 = antiCorrelationQuestion ℓ1 0) :
    (ac3Transform1.apply (antiCorrelationGame 3)).questions (ac3Q1 ℓ0 ℓ1) =
      if ℓ0 = 0 then (3 : ℝ≥0∞)⁻¹ else (6 : ℝ≥0∞)⁻¹ := by
  classical
  let G0 := CloningTransform.id.apply (antiCorrelationGame 3)
  have hmarg0 (b : Bool) :
      (G0.questions.map fun q (i : {i // i ∈ ac3J1}) => q i.val) (fun _ => b) =
        if b then (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ else (3 : ℝ≥0∞)⁻¹ := by
    have heq : (G0.questions.map fun q (i : {i // i ∈ ac3J1}) => q i.val) =
        (Probability.PMF.uniformOfFintype (Fin 3)).map
          fun ℓ (_ : {i // i ∈ ac3J1}) => antiCorrelationQuestion ℓ 0 := by
      rw [show G0 = CloningTransform.id.apply (antiCorrelationGame 3) from rfl,
        CloningTransform.apply_id_questions, antiCorrelationGame_questions,
        PMF.map_comp, PMF.map_comp]
      congr 1
      funext ℓ ⟨p, hp⟩
      rcases hp with rfl
      rfl
    rw [heq, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    have hconst (x : Bool) : ((fun _ : {i // i ∈ ac3J1} => b) = fun _ => x) ↔ b = x :=
      ⟨fun h => congrFun h ⟨((), 0), rfl⟩, fun h => funext fun _ => h⟩
    simp only [hconst, antiCorrelationQuestion_apply, Probability.PMF.uniformOfFintype_apply,
      Fintype.card_fin]
    cases b
    · simp
    · simp only [ne_eq, Fin.isValue, Fin.reduceEq, not_false_eq_true, decide_true, ↓reduceIte,
        not_true_eq_false, decide_false, Bool.true_eq_false, zero_add]
      exact (two_mul (3 : ℝ≥0∞)⁻¹).symm
  have hm : (G0.questions.map fun r (i : {i // i ∈ ac3J1}) => r i.val)
      (fun i => ac3Q1 ℓ0 ℓ1 ((0, i.val.1), i.val.2)) =
        if antiCorrelationQuestion ℓ0 0 then (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ else (3 : ℝ≥0∞)⁻¹ := by
    convert hmarg0 (antiCorrelationQuestion ℓ0 0) using 2
    funext ⟨p, hp⟩
    rcases hp with rfl
    rfl
  rw [ac3Transform1, CloningTransform.apply_step_questions_apply]
  refine clone_two_questions_apply G0 ac3J1 (fun p => ac3Q1 ℓ0 ℓ1 ((p.1, p.2.1), p.2.2))
    (fun p hp => by
      rcases hp with rfl
      exact hag) hm (by split_ifs <;> simp) ?_
  rw [show (fun i : Unit × Fin 3 => ac3Q1 ℓ0 ℓ1 ((0, i.1), i.2)) =
      fun p => antiCorrelationQuestion ℓ0 p.2 from funext fun ⟨(), _⟩ => rfl,
    show (fun i : Unit × Fin 3 => ac3Q1 ℓ0 ℓ1 ((1, i.1), i.2)) =
      fun p => antiCorrelationQuestion ℓ1 p.2 from funext fun ⟨(), _⟩ => rfl,
    CloningTransform.apply_id_questions_apply, CloningTransform.apply_id_questions_apply,
    antiCorrelationGame_questions_apply, antiCorrelationGame_questions_apply]
  by_cases h0 : ℓ0 = 0
  · subst h0
    simp [antiCorrelationQuestion_apply]
  · have hq0 : antiCorrelationQuestion ℓ0 0 = true := by
      simp [antiCorrelationQuestion_apply, Ne.symm h0]
    rw [hq0, ite_eq_right (fun h => absurd h h0), ite_eq_left rfl,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num

private theorem ac3_G1_map_apply {β : Type*} (f : (AC3Copy1 × Fin 3 → Bool) → β) (b : β) :
    ((ac3Transform1.apply (antiCorrelationGame 3)).questions.map f) b =
      open scoped Classical in
      (if b = f (ac3Q1 0 0) then (3 : ℝ≥0∞)⁻¹ else 0) +
      (if b = f (ac3Q1 1 1) then (6 : ℝ≥0∞)⁻¹ else 0) +
      (if b = f (ac3Q1 1 2) then (6 : ℝ≥0∞)⁻¹ else 0) +
      (if b = f (ac3Q1 2 1) then (6 : ℝ≥0∞)⁻¹ else 0) +
      (if b = f (ac3Q1 2 2) then (6 : ℝ≥0∞)⁻¹ else 0) := by
  classical
  let G1 := ac3Transform1.apply (antiCorrelationGame 3)
  let S : Finset (AC3Copy1 × Fin 3 → Bool) :=
    {ac3Q1 0 0, ac3Q1 1 1, ac3Q1 1 2, ac3Q1 2 1, ac3Q1 2 2}
  have hsub : ∀ q : AC3Copy1 × Fin 3 → Bool, q ∉ S → G1.questions q = 0 := fun q hq => by
    by_contra hne
    have hmem : q ∈ G1.questions.support := (PMF.mem_support_iff _ _).mpr hne
    rw [CloningTransform.mem_support_apply_iff] at hmem
    obtain ⟨ℓ0, h0⟩ := (mem_support_antiCorrelationGame_iff 3 _).mp (hmem.1 (0, ()))
    obtain ⟨ℓ1, h1⟩ := (mem_support_antiCorrelationGame_iff 3 _).mp (hmem.1 (1, ()))
    have hag := hmem.2 0 (0, ()) (1, ()) ⟨trivial, Or.inr ⟨(), trivial, rfl⟩⟩
    rw [congrFun h0 0, congrFun h1 0] at hag
    have hqeq : q = ac3Q1 ℓ0 ℓ1 := funext fun ⟨⟨c1, ()⟩, i⟩ => by
      fin_cases c1
      · exact congrFun h0 i
      · exact congrFun h1 i
    subst hqeq
    fin_cases ℓ0 <;> fin_cases ℓ1 <;> simp [S, antiCorrelationQuestion_apply] at hag hq
  rw [PMF.map_apply, tsum_fintype, ← Finset.sum_subset (Finset.subset_univ S)
    fun q _ hq => by
      rw [ite_eq_right_iff]
      exact fun _ => hsub q hq]
  have hne_q (a b c d : Fin 3) (h : (a, b) ≠ (c, d)) : ac3Q1 a b ≠ ac3Q1 c d := fun heq => h <| by
    have h0 : antiCorrelationQuestion a = antiCorrelationQuestion c :=
      funext fun i => congrFun heq ((0, ()), i)
    have h1 : antiCorrelationQuestion b = antiCorrelationQuestion d :=
      funext fun i => congrFun heq ((1, ()), i)
    exact Prod.ext (antiCorrelationQuestion_injective h0) (antiCorrelationQuestion_injective h1)
  have h1 : ac3Q1 0 0 ∉ ({ac3Q1 1 1, ac3Q1 1 2, ac3Q1 2 1, ac3Q1 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_q 0 0 1 1 (by decide), hne_q 0 0 1 2 (by decide),
      hne_q 0 0 2 1 (by decide), hne_q 0 0 2 2 (by decide)⟩
  have h2 : ac3Q1 1 1 ∉ ({ac3Q1 1 2, ac3Q1 2 1, ac3Q1 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_q 1 1 1 2 (by decide), hne_q 1 1 2 1 (by decide), hne_q 1 1 2 2 (by decide)⟩
  have h3 : ac3Q1 1 2 ∉ ({ac3Q1 2 1, ac3Q1 2 2} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_q 1 2 2 1 (by decide), hne_q 1 2 2 2 (by decide)⟩
  have h4 : ac3Q1 2 1 ∉ ({ac3Q1 2 2} : Finset _) := by
    simpa only [Finset.mem_singleton] using hne_q 2 1 2 2 (by decide)
  simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_singleton]
  change (if b = f (ac3Q1 0 0) then G1.questions (ac3Q1 0 0) else 0) + _ = _
  rw [show G1.questions (ac3Q1 0 0) = 3⁻¹ by simpa using ac3_step1_apply 0 0 rfl,
    show G1.questions (ac3Q1 1 1) = 6⁻¹ by simpa using ac3_step1_apply 1 1 rfl,
    show G1.questions (ac3Q1 1 2) = 6⁻¹ by
      simpa using ac3_step1_apply 1 2 (by simp [antiCorrelationQuestion_apply]),
    show G1.questions (ac3Q1 2 1) = 6⁻¹ by
      simpa using ac3_step1_apply 2 1 (by simp [antiCorrelationQuestion_apply]),
    show G1.questions (ac3Q1 2 2) = 6⁻¹ by simpa using ac3_step1_apply 2 2 rfl]
  abel

private theorem ac3_step2_masses :
    let G2 := ac3Transform2.apply (antiCorrelationGame 3)
    G2.questions ac3Query2A = (9 : ℝ≥0∞)⁻¹ ∧
    G2.questions ac3Query2B = (6 : ℝ≥0∞)⁻¹ := by
  classical
  let G1 := ac3Transform1.apply (antiCorrelationGame 3)
  have hcheck (a b c d : Fin 3) :
      ((fun i : {i // i ∈ ac3J2} => ac3Q1 a b i.val) = fun i => ac3Q1 c d i.val) ↔
        (antiCorrelationQuestion a 1 = antiCorrelationQuestion c 1 ∧
          antiCorrelationQuestion b 1 = antiCorrelationQuestion d 1) :=
    ⟨fun h => ⟨congrFun h ⟨((0, ()), 1), Or.inl rfl⟩, congrFun h ⟨((1, ()), 1), Or.inr rfl⟩⟩,
      fun ⟨h0, h1⟩ => funext fun ⟨p, hp⟩ => by rcases hp with rfl | rfl <;> assumption⟩
  have hmarg_TT : (G1.questions.map fun q (i : {i // i ∈ ac3J2}) => q i.val)
      (fun i => ac3Q1 0 0 i.val) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ac3_G1_map_apply]
    simp only [hcheck, antiCorrelationQuestion_apply, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, decide_true, not_true_eq_false, decide_false, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte, add_zero]
    exact ac3_inv3_add_inv6
  have hmarg_FT : (G1.questions.map fun q (i : {i // i ∈ ac3J2}) => q i.val)
      (fun i => ac3Q1 1 2 i.val) = (6 : ℝ≥0∞)⁻¹ := by
    rw [ac3_G1_map_apply]
    simp only [hcheck, antiCorrelationQuestion_apply, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, decide_true, not_true_eq_false, decide_false, Bool.true_eq_false,
      Bool.false_eq_true, and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add]
  have hm00 : G1.questions (ac3Q1 0 0) = (3 : ℝ≥0∞)⁻¹ := by simpa using ac3_step1_apply 0 0 rfl
  have hm22 : G1.questions (ac3Q1 2 2) = (6 : ℝ≥0∞)⁻¹ := by simpa using ac3_step1_apply 2 2 rfl
  have hm12 : G1.questions (ac3Q1 1 2) = (6 : ℝ≥0∞)⁻¹ := by
    simpa using ac3_step1_apply 1 2 (by simp [antiCorrelationQuestion_apply])
  constructor
  · rw [ac3Transform2, CloningTransform.apply_step_questions_apply]
    refine clone_two_questions_apply G1 ac3J2 (fun p => ac3Query2A ((p.1, p.2.1), p.2.2))
      (fun p hp => by rcases hp with rfl | rfl <;>
        simp [ac3Query2A, ac3Q1, antiCorrelationQuestion_apply]) hmarg_TT (by simp) ?_
    rw [show (fun i => ac3Query2A ((0, i.1), i.2)) = ac3Q1 0 0 from rfl,
      show (fun i => ac3Query2A ((1, i.1), i.2)) = ac3Q1 2 2 from rfl, hm00, hm22,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  · rw [ac3Transform2, CloningTransform.apply_step_questions_apply]
    refine clone_two_questions_apply G1 ac3J2 (fun p => ac3Query2B ((p.1, p.2.1), p.2.2))
      (fun _ _ => rfl) hmarg_FT (by simp) ?_
    rw [show (fun i => ac3Query2B ((0, i.1), i.2)) = ac3Q1 1 2 from rfl,
      show (fun i => ac3Query2B ((1, i.1), i.2)) = ac3Q1 1 2 from rfl, hm12]

private theorem ac3_step3_mass :
    (ac3Transform3.apply (antiCorrelationGame 3)).questions ac3Query3 = (27 : ℝ≥0∞)⁻¹ := by
  classical
  let G1 := ac3Transform1.apply (antiCorrelationGame 3)
  let G2 := ac3Transform2.apply (antiCorrelationGame 3)
  obtain ⟨hm2A, hm2B⟩ := ac3_step2_masses
  let proj (q : AC3Copy1 × Fin 3 → Bool) (i : {i // i ∈ ac3J3}) : Bool := q (i.val.1.2, i.val.2)
  have hmarg2 : (G2.questions.map fun q (i : {i // i ∈ ac3J3}) => q i.val)
      (fun i => ac3Query2A i.val) = (2 : ℝ≥0∞)⁻¹ := by
    have hcopy0 : G2.questions.map (fun x (p : AC3Copy1 × Fin 3) => x ((0, p.1), p.2)) =
        G1.questions := by
      rw [show G2 = ac3Transform2.apply (antiCorrelationGame 3) from rfl, ac3Transform2,
        CloningTransform.apply_step_questions, PMF.map_comp]
      exact G1.clone_questions_map_copy ac3J2 0
    have hfac : (G2.questions.map fun q (i : {i // i ∈ ac3J3}) => q i.val) =
        G1.questions.map proj := by
      rw [← hcopy0, PMF.map_comp]
      congr 1
      funext q ⟨p, hp⟩
      rcases hp with rfl | rfl <;> rfl
    have hcheck (a b : Fin 3) :
        ((fun i : {i // i ∈ ac3J3} => ac3Query2A i.val) = proj (ac3Q1 a b)) ↔
          (antiCorrelationQuestion b 1 = true ∧ antiCorrelationQuestion a 2 = true) :=
      ⟨fun h => ⟨by simpa [proj, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply] using
            (congrFun h ⟨((0, (1, ())), 1), Or.inl rfl⟩).symm,
          by simpa [proj, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply] using
            (congrFun h ⟨((0, (0, ())), 2), Or.inr rfl⟩).symm⟩,
        fun ⟨h1, h2⟩ => funext fun ⟨p, hp⟩ => by
          rcases hp with rfl | rfl
          · simpa [proj, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply] using h1.symm
          · simpa [proj, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply] using h2.symm⟩
    rw [hfac, ac3_G1_map_apply]
    simp only [hcheck, antiCorrelationQuestion_apply, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true,
      and_self, and_false, false_and, ↓reduceIte, add_zero]
    exact ac3_inv3_add_inv6
  rw [ac3Transform3, CloningTransform.apply_step_questions_apply]
  refine clone_two_questions_apply G2 ac3J3 (fun p => ac3Query3 ((p.1, p.2.1), p.2.2))
    (fun p hp => by rcases hp with rfl | rfl <;>
      simp [ac3Query3, ac3Query2A, ac3Query2B, ac3Q1, antiCorrelationQuestion_apply])
    hmarg2 (by simp) ?_
  rw [show (fun i => ac3Query3 ((0, i.1), i.2)) = ac3Query2A from rfl,
    show (fun i => ac3Query3 ((1, i.1), i.2)) = ac3Query2B from rfl, hm2A, hm2B,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

private theorem ac3_step3_unsat :
    ∀ a : AC3Copy3 × Fin 3 → Fin 2,
      ¬ (ac3Transform3.apply (antiCorrelationGame 3)).accepts ac3Query3 a := by
  intro a hacc
  rw [CloningTransform.apply_accepts_iff] at hacc
  obtain ⟨hcopy, hagree⟩ := hacc
  have hne (c : AC3Copy3) (i j : Fin 3)
      (h : i ≠ j ∧ ac3Query3 (c, i) = true ∧ ac3Query3 (c, j) = true) :
      a (c, i) ≠ a (c, j) :=
    (antiCorrelationGame_accepts 3 _ _).mp (hcopy c) i j h.1 h.2.1 h.2.2
  have he1 : a ((0, (0, (0, ()))), 1) ≠ a ((0, (0, (0, ()))), 2) :=
    hne _ 1 2 (by simp [ac3Query3, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply])
  have he2 : a ((0, (1, (0, ()))), 0) ≠ a ((0, (1, (0, ()))), 1) :=
    hne _ 0 1 (by simp [ac3Query3, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply])
  have he3 : a ((0, (1, (1, ()))), 0) ≠ a ((0, (1, (1, ()))), 1) :=
    hne _ 0 1 (by simp [ac3Query3, ac3Query2A, ac3Q1, antiCorrelationQuestion_apply])
  have he4 : a ((1, (0, (1, ()))), 0) ≠ a ((1, (0, (1, ()))), 1) :=
    hne _ 0 1 (by simp [ac3Query3, ac3Query2B, ac3Q1, antiCorrelationQuestion_apply])
  have he5 : a ((1, (0, (0, ()))), 0) ≠ a ((1, (0, (0, ()))), 2) :=
    hne _ 0 2 (by simp [ac3Query3, ac3Query2B, ac3Q1, antiCorrelationQuestion_apply])
  have hg1 : a ((0, (0, (0, ()))), 1) = a ((0, (1, (0, ()))), 1) :=
    hagree 1 _ _ (by simp [ac3Transform3, ac3Transform2, ac3Transform1, ac3J2])
  have hg2 : a ((0, (1, (0, ()))), 0) = a ((0, (1, (1, ()))), 0) :=
    hagree 0 _ _ (by simp [ac3Transform3, ac3Transform2, ac3Transform1, ac3J1])
  have hg3 : a ((0, (1, (1, ()))), 1) = a ((1, (0, (1, ()))), 1) :=
    hagree 1 _ _ (by
      simp only [ac3Transform3, ac3Transform2, ac3Transform1, CloningTransform.agree_step,
        CloningTransform.agree_id, true_and, ac3J2, ac3J3]
      exact ⟨⟨Or.inl trivial, Or.inr ⟨(1, ()), Or.inl rfl, Or.inr rfl⟩⟩,
        Or.inr ⟨(0, (1, ())), ⟨Or.inl rfl, Or.inr ⟨(1, ()), Or.inl rfl, Or.inr rfl⟩⟩, Or.inl rfl⟩⟩)
  have hg4 : a ((1, (0, (1, ()))), 0) = a ((1, (0, (0, ()))), 0) :=
    hagree 0 _ _ (by simp [ac3Transform3, ac3Transform2, ac3Transform1, ac3J1])
  have hg5 : a ((1, (0, (0, ()))), 2) = a ((0, (0, (0, ()))), 2) :=
    hagree 2 _ _ (by
      simp only [ac3Transform3, ac3Transform2, ac3Transform1, CloningTransform.agree_step,
        CloningTransform.agree_id, true_and, ac3J3]
      exact ⟨⟨Or.inl trivial, Or.inl trivial⟩,
        Or.inr ⟨(0, (0, ())), ⟨Or.inl rfl, Or.inl rfl⟩, Or.inr rfl⟩⟩)
  rw [hg1, ← hg5] at he1
  rw [hg2] at he2
  rw [hg3] at he3
  rw [hg4] at he4
  omega

/-- The three-player anti-correlation game is refutable via three `L = 2` player-cloning steps
(unrefereed ECCC preprint [Mittal, TR26-372, Appendix A, Proposition A.2][Mittal2026]). -/
theorem isRefutable_antiCorrelationGame_three : (antiCorrelationGame 3).IsRefutable :=
  ⟨AC3Copy3, ac3Transform3, ac3Query3,
    (PMF.mem_support_iff _ _).mpr (by
      rw [ac3_step3_mass]
      norm_num),
    ac3_step3_unsat⟩

/-- **Explicit exponential parallel-repetition decay for `antiCorrelationGame 3`** (unrefereed
ECCC preprint [Mittal, TR26-372, Appendix A, Proposition A.2][Mittal2026]): for all `n : ℕ`,
`((antiCorrelationGame 3).pow n).value ≤ Real.exp (-(n : ℝ) / 216)`. -/
theorem value_pow_antiCorrelationGame_three_le_exp (n : ℕ) :
    ((antiCorrelationGame 3).pow n).value ≤ Real.exp (-(n : ℝ) / 216) := by
  have h := (antiCorrelationGame 3).value_pow_le_exp_of_unsat_apply ac3Transform3
    ac3_step3_unsat n
  rw [ac3_step3_mass] at h
  have hrate : -(((27 : ℝ≥0∞)⁻¹).toReal / (ac3Transform3.copyCount : ℝ)) * (n : ℝ) =
      -(n : ℝ) / 216 := by
    simp only [ac3Transform3, ac3Transform2, ac3Transform1, CloningTransform.copyCount_step,
      CloningTransform.copyCount_id, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
    ring
  simpa only [hrate] using h

end AntiCorrelationThree

/-! ### Inline non-vacuity and boundary witnesses -/

section BoundaryWitnesses

/-- Boundary witness at `k = 0` players, infinite player/question types (`P = ℕ, Q _ = ℕ`),
`L = 0` cloning, `n = 0` and `n = 216` repetitions of `antiCorrelationGame 3`, and
`CloningTransform.id`. -/
private example :
    let G0 : KPlayerGame (Fin 0) (fun _ => Bool) (fun _ => Bool) :=
      { questions := PMF.pure Fin.elim0, accepts := fun _ _ => False }
    let Ginf : KPlayerGame ℕ (fun _ => ℕ) (fun _ => Bool) :=
      { questions := PMF.pure fun _ => 0, accepts := fun _ _ => False }
    G0.IsRefutable ∧
    (G0.clone ∅ 0).value = 1 ∧
    Ginf.value ^ 2 ≤ (Ginf.clone ∅ 2).value ∧
    Ginf.value < 1 ∧
    ((antiCorrelationGame 3).pow 0).value ≤ Real.exp (-(0 : ℕ) / 216) ∧
    ((antiCorrelationGame 3).pow 216).value ≤ Real.exp (-1) := by
  intro G0 Ginf
  have hinfRef : Ginf.IsRefutable :=
    ⟨Unit, CloningTransform.id, fun _ => 0,
      (CloningTransform.mem_support_apply_iff _ _ _).mpr
        ⟨fun () => by simp [Ginf], fun _ _ _ _ => rfl⟩,
      fun a h => ((CloningTransform.apply_accepts_iff _ _ _ _).mp h).1 ()⟩
  refine ⟨⟨Unit, CloningTransform.id, fun p => Fin.elim0 p.2,
      (CloningTransform.mem_support_apply_iff _ _ _).mpr
        ⟨fun () => by simp [G0], fun i => Fin.elim0 i⟩,
      fun a h => ((CloningTransform.apply_accepts_iff _ _ _ _).mp h).1 ()⟩,
    le_antisymm (G0.clone ∅ 0).value_le_one (by simpa using G0.pow_value_le_value_clone ∅ 0),
    Ginf.pow_value_le_value_clone ∅ 2, Ginf.value_lt_one_of_isRefutable hinfRef,
    value_pow_antiCorrelationGame_three_le_exp 0, ?_⟩
  simpa [show -((216 : ℕ) : ℝ) / 216 = -1 by norm_num] using
    value_pow_antiCorrelationGame_three_le_exp 216

end BoundaryWitnesses

end Cslib.PCP.KPlayerGame
