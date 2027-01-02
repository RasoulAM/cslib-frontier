/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.TimeSpaceBNS
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for general and oblivious (BNS) branching program time–space tradeoffs
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpace

open Cslib.BranchingPrograms Matrix Cslib.ForMathlib.Matrix

/-- A 2-query branching program on `Fin 2 → Bool` has `evalTime = 2`, `RunsInTime 2`, and is
oblivious over horizon `2`. -/
theorem twoStep_evalTime_runsInTime_oblivious :
    let nodes : BranchingProgram.Nodes (Fin 2) Bool 4 :=
      .node (.node (.node (.node .empty (.sink false)) (.sink true))
        (.branch 1 (fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)))
        (.branch 0 (fun b => if b then ⟨2, by decide⟩ else ⟨0, by decide⟩))
    let P : BranchingProgram (Fin 2) Bool := { nodes := nodes, start := ⟨3, by decide⟩ }
    P.evalTime (fun _ => true) = 2 ∧ P.RunsInTime 2 ∧ P.IsOblivious 2 := by
  intro nodes P
  have hcanon (x : Fin 2 → Bool) : x = fun i => if i = 0 then x 0 else x 1 := by
    ext i; fin_cases i <;> rfl
  refine ⟨by decide, fun x => ?_, ?_⟩
  · rw [hcanon x]
    cases x 0 <;> cases x 1 <;> decide
  · refine ⟨fun t => if t.val = 0 then 0 else 1, fun x t ht i next hstep => ?_⟩
    rw [hcanon x] at hstep
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h0 | rfl
    · have : t = 0 := Nat.lt_one_iff.mp h0
      subst this
      cases hstep
      rfl
    · cases hx0 : x 0 <;> simp only [hx0] at hstep
      · cases hstep
      · cases hstep
        rfl

/-- Concrete `quadFormZMod` evaluation and `cauchyMatrix_blockRank_eq` for `p = 5`, `m = 2`. -/
theorem cauchyMatrix_5_2_check :
    let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    quadFormZMod (cauchyMatrix 5 2) ![1, 2] = false ∧
      (cauchyMatrix 5 2 + (cauchyMatrix 5 2)ᵀ).blockRank
        ({0} : Set (Fin 2)) ({1} : Set (Fin 2)) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_⟩
  · have h1 : (1 : ZMod 5)⁻¹ = 1 := inv_one
    have h2 : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right rfl
    have h3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right rfl
    simp only [quadFormZMod, cauchyMatrix, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      decide_eq_false_iff_not]
    norm_num [h1, h2, h3]
    intro h
    have hv : (21 : ZMod 5).val = (0 : ZMod 5).val := congrArg ZMod.val h
    change 1 = 0 at hv
    exact Nat.one_ne_zero hv
  · simpa using cauchyMatrix_blockRank_eq (p := 5) (m := 2) (s := 1) (by decide) (by decide)
      {0} {1} (by decide) (by decide)

/-- Applying `quadForm_sublinear_time_impossible` to `x₀ * x₁` over `ZMod 2` (`m = 2, s = 1`)
rules out `RunsInTime 0` for any `BranchingProgram (Fin 2) Bool` computing it. -/
theorem and_not_runsInTime_zero (P : BranchingProgram (Fin 2) Bool)
    (hP : ∀ x, P.eval x = Cslib.BitString.quadForm !![0, 1; 0, 0] x) :
    ¬ P.RunsInTime 0 := by
  refine quadForm_sublinear_time_impossible (m := 2) (s := 1) !![0, 1; 0, 0] (by decide)
    (fun A B hAB hA hB => ?_) P hP
  have hsum : A.card + B.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact (Finset.card_le_univ (A ∪ B)).trans (by decide)
  have hA1 : A.card = 1 := by omega
  have hB1 : B.card = 1 := by omega
  rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp hB1 with ⟨b, rfl⟩
  have hab : a ≠ b := Finset.disjoint_singleton.mp hAB
  have hr1 : ∀ {u v : Fin 2}, u ≠ v →
      (!![0, 1; 0, 0] + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).blockRank
        ({u} : Set (Fin 2)) ({v} : Set (Fin 2)) = 1 := by
    intro u v huv
    rw [Matrix.blockRank_eq_rank]
    have hsub : ((!![0, 1; 0, 0] +
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))ᵀ).submatrix
        (Subtype.val : ({u} : Set (Fin 2)) → Fin 2)
        (Subtype.val : ({v} : Set (Fin 2)) → Fin 2)).reindex
        (Equiv.Set.singleton u) (Equiv.Set.singleton v) =
        (1 : Matrix Unit Unit (ZMod 2)) := by
      ext ⟨⟩ ⟨⟩
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
    rw [← Matrix.rank_reindex (Equiv.Set.singleton u) (Equiv.Set.singleton v), hsub,
      Matrix.rank_one]
    simp
  simpa using le_of_eq (hr1 hab).symm

/-- Concrete evaluation of `Cslib.ForMathlib.Matrix.zmodChar` at composite modulus `p = 4`
(`[NeZero 4]`): `zmodChar 4 1 = I`, `zmodChar 4 2 = -1`, and zero-divisor character orthogonality
at `c = 2`. -/
theorem zmodChar_four_check :
    zmodChar 4 1 = Complex.I ∧
      zmodChar 4 2 = -1 ∧
      ∑ a : ZMod 4, zmodChar 4 (a * 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zmodChar_eq_exp]
    conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
    congr 1
    rw [show (1 : ZMod 4).val = 1 from rfl]
    push_cast
    ring
  · rw [zmodChar_eq_exp, ← Complex.exp_pi_mul_I]
    congr 1
    rw [show (2 : ZMod 4).val = 2 from rfl]
    push_cast
    ring
  · rw [sum_zmodChar]
    exact ite_eq_right fun h => absurd h (by decide)

end CslibFrontierTests.Computability.BranchingProgram.TimeSpace

namespace CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS

open Cslib.BranchingPrograms Cslib.Communication

/-- Concrete width-2, length-2 `ObliviousBP` computing XOR on `Fin 2 → Bool`, together with its
`BranchingProgram` size and semantic bridge checks. -/
theorem xor_obliviousBP_bridge_check :
    let P : ObliviousBP (Fin 2) Bool 2 2 :=
      { var := id
        step := fun _ b s => if b then ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else s
        start := ⟨0, by decide⟩
        accept := fun s => s.val == 1 }
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      P.toBranchingProgram.size = 6 ∧
      ∀ x, P.toBranchingProgram.eval x = P.eval x := by
  intro P
  refine ⟨by decide, by decide, by decide, ?_, P.eval_toBranchingProgram⟩
  exact P.size_toBranchingProgram

/-- Concrete 2-instruction `MonoidProgram` computing XOR over `Function.End (Fin 2)` and its bridge
check via `ObliviousBP.ofMonoidProgram`. -/
theorem ofMonoidProgram_check :
    let flip : Function.End (Fin 2) := fun s => ⟨(s.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    let M : MonoidProgram (Fin 2) Bool (Function.End (Fin 2)) :=
      FreeMonoid.of (Instruction.cond 0 flip 1) * FreeMonoid.of (Instruction.cond 1 flip 1)
    let P := ObliviousBP.ofMonoidProgram M (0 : Fin 2) (fun s => s.val == 1)
    P.eval ![false, false] = false ∧
      P.eval ![true, false] = true ∧
      P.eval ![true, true] = false ∧
      ∀ x, P.eval x = ((M.eval x (0 : Fin 2)).val == 1) := by
  intro flip M P
  refine ⟨?_, ?_, ?_, ObliviousBP.eval_ofMonoidProgram M 0 _⟩
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide
  · rw [ObliviousBP.eval_ofMonoidProgram]
    decide

/-- Boundary and non-degeneracy checks for `labeledGIPSlice` and `labeledGIPLang_mem_P`:
small slices (`n = 4`) always reject, while `n = 50` embeds `2`-party `NOF.gip` on `1`-bit blocks
with both accepting and rejecting inputs. -/
theorem labeledGIPSlice_and_mem_P_check :
    (labeledGIPLang : Set (List Bool)) ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits ∧
      (∀ z : Cslib.BitString 4, labeledGIPSlice 4 z = false) ∧
      ∃ z₁ z₀ : Cslib.BitString 50,
        labeledGIPSlice 50 z₁ = true ∧ labeledGIPSlice 50 z₀ = false := by
  refine ⟨labeledGIPLang_mem_P, fun z => ?_, ?_⟩
  · have hbw : labeledGIPBitWidth 4 = 3 := by decide
    simp only [labeledGIPSlice, hbw]
    split_ifs with h
    · omega
    · rfl
  · let X : Fin 2 → Finset (Fin 50) := fun j => {⟨j.val, by omega⟩}
    let β (j : Fin 2) : Fin 1 ≃ X j :=
      { toFun := fun _ => ⟨⟨j.val, by omega⟩, Finset.mem_singleton_self _⟩
        invFun := fun _ => 0
        left_inv := fun r => Fin.ext (by omega)
        right_inv := fun a => Subtype.ext (Finset.mem_singleton.mp a.property).symm }
    have hdisj : Pairwise fun j₁ j₂ : Fin 2 => Disjoint (X j₁) (X j₂) := by
      intro j₁ j₂ hne
      simp only [X, Finset.disjoint_singleton]
      intro heq
      exact hne (Fin.ext (congrArg (Fin.val : Fin 50 → ℕ) heq))
    have hX_half : ∀ (j : Fin 2), ∀ i ∈ X j, i.val < 50 / 2 := by
      intro j i hi
      rw [Finset.mem_singleton.mp hi]
      dsimp only
      omega
    have hbw50 : labeledGIPBitWidth 50 = 6 := by decide
    obtain ⟨z, hz⟩ := exists_bg_labeledGIPSlice_eq_gip (k := 2) (n := 50) (m := 1)
      (by decide) X β hdisj hX_half (by decide) (by decide) (by decide) (by rw [hbw50]; decide)
    refine ⟨embedPartyBlocks X β z (fun _ _ => true),
      embedPartyBlocks X β z (fun _ _ => false), ?_, ?_⟩
    · rw [hz, NOF.gip_fin_two]
      decide
    · rw [hz, NOF.gip_fin_two]
      decide

/-- Non-vacuous concrete application of `bns_obliviousBP_timeSpace_tradeoff` at `n = 64, T = 16`:
no width-1 oblivious branching program of length `16` computes `labeledGIPSlice 64`. -/
theorem bns_obliviousBP_rules_out_width_one (P : ObliviousBP (Fin 64) Bool 1 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_obliviousBP_timeSpace_tradeoff (by decide) P hP (by decide) (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_branchingProgram_timeSpace_tradeoff` at
`n = 64, T = 16`: no size-1 oblivious `BranchingProgram` of time `16` computes
`labeledGIPSlice 64`. -/
theorem bns_branchingProgram_rules_out_size_one (P : BranchingProgram (Fin 64) Bool)
    (hsize : P.size = 1) (hrun : P.RunsInTime 16) (hobl : P.IsOblivious 16) :
    ¬ ∀ x : Cslib.BitString 64, P.eval x = labeledGIPSlice 64 x := by
  intro hP
  have h := bns_branchingProgram_timeSpace_tradeoff P hrun hobl hP (by decide) (by decide)
  have hbw : labeledGIPBitWidth 64 = 7 := by decide
  simp only [hbw, hsize, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Non-vacuous concrete application of `bns_randomizedObliviousBP_timeSpace_tradeoff` at
`n = 2048, T = 512`: no width-1 fixed-schedule randomized oblivious BP of length `512` solves
`labeledGIPSlice 2048` with error at most `1 / 3`. -/
theorem bns_randomizedObliviousBP_rules_out_width_one
    (R : RandomizedObliviousBP (Fin 2048) Bool 1 512) :
    ¬ R.Solves (1 / 3) (labeledGIPSlice 2048) := by
  intro hR
  have h := bns_randomizedObliviousBP_timeSpace_tradeoff (by decide) R hR (by decide) (by decide)
  have hbw : labeledGIPBitWidth 2048 = 12 := by decide
  simp only [hbw, Nat.clog_one_right, mul_zero] at h
  norm_num at h

/-- Sharp header-fit threshold: at `n = 18` (`T = 0`), `8 * d ≤ n / 2` passes while
`2 * labeledGIPBitWidth 18 = 10 > 9 = 18 - 18 / 2` fails `hfit_bw`; at `n = 19`, both hold. -/
example :
    8 * max 1 (2 * 0 / (18 / 2)) ≤ 18 / 2 ∧
    ¬ (2 * labeledGIPBitWidth 18 ≤ 18 - 18 / 2) ∧
    8 * max 1 (2 * 0 / (19 / 2)) ≤ 19 / 2 ∧
    2 * labeledGIPBitWidth 19 ≤ 19 - 19 / 2 := by
  decide

private theorem labeledGIPBitWidth_two_pow {k : ℕ} (hk : 1 ≤ k) :
    labeledGIPBitWidth (2 ^ k) = k + 1 := by
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hhalf : 2 ^ k / 2 = 2 ^ (k - 1) := by
    rw [h2k, Nat.mul_div_cancel _ (by decide)]
  have hpow : 2 ^ (k - 1) + 1 ≤ 2 ^ k := by
    have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hclog : Nat.clog 2 (2 ^ k / 2 + 1) = k := by
    rw [hhalf]
    refine le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).mpr hpow) ?_
    have hlt := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (Nat.lt_add_one (2 ^ (k - 1)))
    omega
  simp only [labeledGIPBitWidth, hclog]

/-- Concrete single-pass (`r = 1`, `n = 2 ^ 20`, `T = n`) witness for
`bns_obliviousBP_timeSpace_tradeoff` and `bns_randomizedObliviousBP_timeSpace_tradeoff`:
with `d = 4 = 4 * r`, `bw = 21`, and `m = 4992`, both inequalities force non-trivial
`1 ≤ Nat.clog 2 W` (i.e. `2 ≤ W`). -/
theorem bns_onePass_pow20_forces_clog_ge_one {W : ℕ} (hW : 1 ≤ W) :
    (∀ P : ObliviousBP (Fin (2 ^ 20)) Bool W (2 ^ 20),
      (∀ x : Cslib.BitString (2 ^ 20), P.eval x = labeledGIPSlice (2 ^ 20) x) →
      1 ≤ Nat.clog 2 W) ∧
    (∀ R : RandomizedObliviousBP (Fin (2 ^ 20)) Bool W (2 ^ 20),
      R.Solves (1 / 3) (labeledGIPSlice (2 ^ 20)) →
      1 ≤ Nat.clog 2 W) := by
  have hbw : labeledGIPBitWidth (2 ^ 20) = 21 := labeledGIPBitWidth_two_pow (by decide)
  have hD : 8 * max 1 (2 * 2 ^ 20 / (2 ^ 20 / 2)) ≤ 2 ^ 20 / 2 := by norm_num
  have hfit : 2 * labeledGIPBitWidth (2 ^ 20) ≤ 2 ^ 20 - 2 ^ 20 / 2 := by
    rw [hbw]
    norm_num
  refine ⟨fun P hP => ?_, fun R hR => ?_⟩
  · have h := bns_obliviousBP_timeSpace_tradeoff hW P hP hD hfit
    dsimp only at h
    rw [hbw] at h
    norm_num at h
    omega
  · have h := bns_randomizedObliviousBP_timeSpace_tradeoff hW R hR hD hfit
    dsimp only at h
    rw [hbw] at h
    norm_num at h
    omega

/-- Trivial `W = 1` boundary witness at `n = 2 ^ 100`, `T = 20 * 2 ^ 100` (`r = 20`): because
`d = 4 * r = 80`, the exponential factor `4 ^ (d + 1) = 4 ^ 81 = 2 ^ 162` swamps `2 * m ≤ 2 ^ 100`
(even though `0 < m` and `4 ^ r = 2 ^ 40 ≪ 2 ^ 100`), so the randomized BNS inequality holds
trivially at `W = 1`. -/
theorem bns_r20_pow100_trivial_width_one_boundary :
    let n := 2 ^ 100
    let T := 20 * 2 ^ 100
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    d = 80 ∧ 8 * d ≤ n / 2 ∧ 2 * bw ≤ n - n / 2 ∧ 0 < m ∧
      2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 1 + 2) := by
  intro n T d bw m
  have hbw : bw = 101 := labeledGIPBitWidth_two_pow (by decide)
  have hd : d = 80 := by norm_num [d, T, n]
  have hm_pos : 0 < m := by
    dsimp only [m]
    rw [hd, hbw]
    exact lt_min (Nat.div_pos (by norm_num [n]) (by decide))
      (Nat.div_pos (by norm_num [n]) (by decide))
  have hm_le : 2 * m ≤ n := by
    have h1 : m ≤ n / 2 := (min_le_left _ _).trans (Nat.div_le_self _ _)
    omega
  refine ⟨hd, ?_, ?_, hm_pos, ?_⟩
  · rw [hd]
    norm_num [n]
  · rw [hbw]
    norm_num [n]
  · rw [hd, Nat.clog_one_right]
    exact lt_of_le_of_lt hm_le (by norm_num [n])

/-- Positive concrete parameter witness strictly below `T = (1 / 8) * n * log_2 n`: at
`n = 2 ^ 36`, `T = 2 * 2 ^ 36` (`r = 2`, `d = 8`, `8 * T < n * Nat.clog 2 n`), both
`bns_obliviousBP_timeSpace_tradeoff` and `bns_randomizedObliviousBP_timeSpace_tradeoff` force
`4 ≤ Nat.clog 2 W` and hence `9 ≤ W`. -/
theorem bns_twoPass_pow36_forces_width_ge_nine {W : ℕ} (hW : 1 ≤ W) :
    8 * (2 * 2 ^ 36) < 2 ^ 36 * Nat.clog 2 (2 ^ 36) ∧
    (∀ P : ObliviousBP (Fin (2 ^ 36)) Bool W (2 * 2 ^ 36),
      (∀ x : Cslib.BitString (2 ^ 36), P.eval x = labeledGIPSlice (2 ^ 36) x) →
      9 ≤ W) ∧
    (∀ R : RandomizedObliviousBP (Fin (2 ^ 36)) Bool W (2 * 2 ^ 36),
      R.Solves (1 / 3) (labeledGIPSlice (2 ^ 36)) →
      9 ≤ W) := by
  have hbw : labeledGIPBitWidth (2 ^ 36) = 37 := labeledGIPBitWidth_two_pow (by decide)
  have hD : 8 * max 1 (2 * (2 * 2 ^ 36) / (2 ^ 36 / 2)) ≤ 2 ^ 36 / 2 := by norm_num
  have hfit : 2 * labeledGIPBitWidth (2 ^ 36) ≤ 2 ^ 36 - 2 ^ 36 / 2 := by
    rw [hbw]
    norm_num
  have hlt_thresh : 8 * (2 * 2 ^ 36) < 2 ^ 36 * Nat.clog 2 (2 ^ 36) := by
    rw [Nat.clog_pow 2 36 one_lt_two]
    norm_num
  have hwidth_of_clog (hclog : 3 < Nat.clog 2 W) : 9 ≤ W := by
    have hpow := (Nat.lt_clog_iff_pow_lt one_lt_two).mp hclog
    omega
  refine ⟨hlt_thresh, fun P hP => ?_, fun R hR => ?_⟩
  · have h := bns_obliviousBP_timeSpace_tradeoff hW P hP hD hfit
    dsimp only at h
    rw [hbw] at h
    norm_num at h
    exact hwidth_of_clog (by omega)
  · have h := bns_randomizedObliviousBP_timeSpace_tradeoff hW R hR hD hfit
    dsimp only at h
    rw [hbw] at h
    norm_num at h
    exact hwidth_of_clog (by omega)

/-- Boundary witness at `r = 1` (`n = 256`, `T = 256`), where `8 * T = n * Nat.clog 2 n`
(the `T = (1 / 8) * n * log_2 n` threshold): both hypotheses hold with `d = 4`, `bw = 9`,
`m = 1`, and both the deterministic and randomized BNS inequalities allow `W = 2`. -/
theorem bns_threshold_256_allows_width_two :
    let n := 256
    let T := 256
    let d := max 1 (2 * T / (n / 2))
    let bw := labeledGIPBitWidth n
    let m := min ((n / 2) / (4 * d * (d + 1))) ((n - n / 2 - 2 * bw) / ((d + 1) * bw))
    8 * T = n * Nat.clog 2 n ∧
      d = 4 ∧ 8 * d ≤ n / 2 ∧ 2 * bw ≤ n - n / 2 ∧ m = 1 ∧
      2 * m ≤ 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 2) ∧
      2 * m < 4 ^ (d + 1) * ((4 * d ^ 2 + 1) * Nat.clog 2 2 + 2) := by
  decide

end CslibFrontierTests.Computability.BranchingProgram.TimeSpaceBNS
