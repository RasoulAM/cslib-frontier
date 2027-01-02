/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.BavcVole
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FAEST v3 BAVC Opening Completeness and Exact Expected-Sum Bound (Footnote 4)

Builds directly on `CslibFrontier.Crypto.Protocols.FAEST.BavcVole` (`FaestBavcParams`, `posInTree`,
`markedSet`, `copathSiblings`, `tOpenAccepted`, `card_copathSiblings_eq`) to prove the concrete
VOLE-IHAT (`FAEST-EM-128f`) BAVC completeness bounds from [Katz2026MOLE], Section 4.6 and
Footnote 4, without floating-point approximations.

## Main definitions

* `em128fChalParams`, `em128fBavcParams`: concrete `FAEST-EM-128f` parameters (`λ = 128`,
  `τ = 17`, `w_grind = 8`, `n_Δ = 120`, `L = 2304`, `T = 105`).
* `Em128fCondChal`, `embedEm128fCondChal`: conditioned challenge space `δ₀ = δ₁`
  (`Fin 128 × (Fin 15 → Fin 128)`) and its embedding into 17-vector decoded challenges.
* `em128fCopathCard`, `em128fExpectedSDenom`, `em128fExpectedCopathCond`: co-path subtree-seed
  count `S`, denominator `128^16`, and exact conditional expectation `E[S | δ₀ = δ₁]`.
* `em128fOpeningAccepted`, `em128fOpeningSuccessProb`: combined 8-bit grinding and `S ≤ 105`
  opening acceptance predicate on `BitString 128` and its exact acceptance fraction `p`.

## Main results

* `card_copathSiblings_add_tau_eq`: exact OneTree identity `S + τ = J + 1` relating co-path
  sibling count `S` and marked internal node count `J`.
* `em128f_cond_sum_copath_lt`, `em128f_expectedCopath_cond_lt_101`: kernel-verified exact
  expectation bound `E[S | δ₀ = δ₁] < 101` via 1-based binary-prefix ancestry and `decide +kernel`
  over `ℕ`.
* `em128f_cond_tOpenAccepted_card_ge`, `em128f_cond_tOpenAccepted_prob_ge`: Markov lower bound
  `Pr[S ≤ 105 | δ₀ = δ₁] ≥ 1 - 101 / 106 = 5 / 106`.
* `em128f_openingSuccessProb_ge`, `em128f_openingSuccessProb_gt`,
  `em128f_counterExhaustion_le_exp`: full 128-bit acceptance lower bound
  `p ≥ 2⁻⁸ · 2⁻⁸ · (1 - 101 / 106) > 2⁻²¹` and counter-exhaustion bound
  `(1 - p) ^ (2 ^ 32) ≤ exp (-2^11)`.

## References

* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE], Section 4.6 and Footnote 4.
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], BAVC and OneTree
  opening specifications.
* [A. Flamini et al., *Issuer-Hiding BBS-Based Anonymous Credentials without Policy
  Keys*][FlaminiEtAl2026], background issuer-hiding anonymous credentials context.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Crypto.FAEST
open scoped BigOperators

/-! ### 1. Concrete `FAEST-EM-128f` BAVC Parameters -/

/-- `FAEST-EM-128f` challenge-splitting parameters (`λ = 128`, `τ = 17`, `w_grind = 8`). -/
@[expose] def em128fChalParams : ChallengeParams where
  securityBits := 128
  repetitions := 17
  grindingBits := 8
  grindingBits_le := by decide
  repetitions_pos := by decide
  repetitions_le := by decide

/-- `FAEST-EM-128f` BAVC parameters used in VOLE-IHAT (`τ = 17`, `λ_raw = 120`, `T = 105`). -/
@[expose] def em128fBavcParams : FaestBavcParams where
  chal := em128fChalParams
  tOpen := 105

/-- `FAEST-EM-128f` uses `τ = 17` VOLE repetitions. -/
@[simp] theorem em128fBavcParams_tau : em128fBavcParams.tau = 17 := rfl

/-- `FAEST-EM-128f` caps the BAVC co-path opening at `T = 105` subtree seeds. -/
@[simp] theorem em128fBavcParams_tOpen : em128fBavcParams.tOpen = 105 := rfl

private theorem em128fBavcParams_treeDepth_zero :
    em128fBavcParams.treeDepth 0 = 8 := by decide

private theorem em128fBavcParams_treeDepth_pos {i : ℕ} (hi : 0 < i) :
    em128fBavcParams.treeDepth i = 7 := by
  have hnot : ¬ (i < 1) := by omega
  simp [FaestBavcParams.treeDepth, ChallengeParams.blockWidth, em128fBavcParams,
    em128fChalParams, ChallengeParams.largeCount, ChallengeParams.nonGrindingBits,
    ChallengeParams.largeWidth, hnot]

private theorem em128f_posInTree_lt_128 (i : Fin 17)
    (j : Fin (2 ^ em128fBavcParams.treeDepth i.val)) (hj : j.val < 128) :
    posInTree em128fBavcParams i j = 2303 + 17 * j.val + i.val := by
  have hL : em128fBavcParams.totalLeavesL = 2304 := by decide
  have hld : em128fBavcParams.largeDepth = 8 := rfl
  simp [posInTree, hL, hld, hj]

/-! ### 2. Exact OneTree Co-Path Identity `S + τ = J + 1` and 1-Based Binary-Prefix Ancestry -/

/-- Exact relation between co-path sibling count `S` and marked internal node count `J`:
`S + τ = J + 1` (rephrasing `FAEST.card_copathSiblings_eq` for Footnote 4). -/
theorem card_copathSiblings_add_tau_eq (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
    let J := (M.filter fun x => x.val < p.totalLeavesL - 1).card
    (copathSiblings p.totalLeavesL M).card + p.tau = J + 1 := by
  intro M J
  have hcl := isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta)
  have hid := card_challengedLeafSet p iDelta ▸
    card_copathSiblings_eq hcl (challengedLeafSet_nonempty p iDelta)
  have hsplit := Finset.card_filter_add_card_filter_not (s := M)
    (p := fun x : Fin (2 * p.totalLeavesL - 1) => x.val < p.totalLeavesL - 1)
  have hleaves : (M.filter fun x => ¬ x.val < p.totalLeavesL - 1) = challengedLeafSet p iDelta := by
    ext x
    simp only [Finset.mem_filter, Nat.not_lt]
    exact ⟨fun h => (hcl.leafMem x h.2).mp h.1,
      fun hx => ⟨(hcl.leafMem x (hcl.leavesOnly x hx)).mpr hx, hcl.leavesOnly x hx⟩⟩
  rw [hleaves, card_challengedLeafSet] at hsplit
  dsimp only [M, J] at hid hsplit ⊢
  omega

private theorem em128f_copath_add_sixteen_eq_internal
    (iDelta : ∀ i : Fin 17, Fin (2 ^ em128fBavcParams.treeDepth i.val)) :
    let M := markedSet 2304 (challengedLeafSet em128fBavcParams iDelta)
    let J := (M.filter fun x => x.val < 2303).card
    (copathSiblings 2304 M).card + 16 = J := by
  intro M J
  have h := card_copathSiblings_add_tau_eq em128fBavcParams iDelta
  change (copathSiblings 2304 M).card + 17 = J + 1 at h
  omega

/-- Direct 1-based binary-prefix characterization of `markedSet L S`: a node `v` is marked iff
`(s + 1) / 2^d = v + 1` for some leaf `s ∈ S` and depth difference `d`. -/
private theorem mem_markedSet_iff_exists_div {L : ℕ} {S : Finset (Fin (2 * L - 1))}
    (hS : ∀ x ∈ S, L - 1 ≤ x.val) (v : Fin (2 * L - 1)) :
    v ∈ markedSet L S ↔ ∃ s ∈ S, ∃ d : ℕ, (s.val + 1) / 2 ^ d = v.val + 1 := by
  have hcl := isMarkedClosure_markedSet hS
  suffices hrec : ∀ k (u : Fin (2 * L - 1)), 2 * L - 1 - u.val = k →
      (u ∈ markedSet L S ↔ ∃ s ∈ S, ∃ d : ℕ, (s.val + 1) / 2 ^ d = u.val + 1) from hrec _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu_eq
    by_cases hv : u.val < L - 1
    · have hlt1 : 2 * L - 1 - (2 * u.val + 1) < k := by omega
      have hlt2 : 2 * L - 1 - (2 * u.val + 2) < k := by omega
      rw [hcl.internalMem u hv, ih _ hlt1 ⟨2 * u.val + 1, by omega⟩ rfl,
        ih _ hlt2 ⟨2 * u.val + 2, by omega⟩ rfl]
      have hstep (s : Fin (2 * L - 1)) (hs : s ∈ S) :
          ((∃ d, (s.val + 1) / 2 ^ d = 2 * u.val + 2) ∨
           (∃ d, (s.val + 1) / 2 ^ d = 2 * u.val + 3)) ↔
          ∃ d, (s.val + 1) / 2 ^ d = u.val + 1 := by
        have hleaf := hS s hs
        refine ⟨fun h => h.elim (fun ⟨d, hd⟩ => ⟨d + 1, by
            rw [pow_succ, ← Nat.div_div_eq_div_mul, hd]
            omega⟩) (fun ⟨d, hd⟩ => ⟨d + 1, by
            rw [pow_succ, ← Nat.div_div_eq_div_mul, hd]
            omega⟩), fun ⟨d, hd⟩ => ?_⟩
        cases d with
        | zero =>
          simp only [pow_zero, Nat.div_one] at hd
          omega
        | succ d =>
          rw [pow_succ, ← Nat.div_div_eq_div_mul] at hd
          exact (show (s.val + 1) / 2 ^ d = 2 * u.val + 2 ∨
              (s.val + 1) / 2 ^ d = 2 * u.val + 3 by omega).imp
            (fun h => ⟨d, h⟩) (fun h => ⟨d, h⟩)
      exact ⟨fun h => h.elim (fun ⟨s, hs, h1⟩ => ⟨s, hs, (hstep s hs).mp (.inl h1)⟩)
          (fun ⟨s, hs, h2⟩ => ⟨s, hs, (hstep s hs).mp (.inr h2)⟩),
        fun ⟨s, hs, hd⟩ => ((hstep s hs).mpr hd).imp (fun h1 => ⟨s, hs, h1⟩)
          (fun h2 => ⟨s, hs, h2⟩)⟩
    · rw [hcl.leafMem u (Nat.not_lt.mp hv)]
      refine ⟨fun hmem => ⟨u, hmem, 0, by simp⟩, fun ⟨s, hs, d, hd⟩ => ?_⟩
      cases d with
      | zero =>
        simp only [pow_zero, Nat.div_one] at hd
        exact (Fin.ext (by omega : u.val = s.val)) ▸ hs
      | succ d =>
        have hpow : 2 ≤ 2 ^ (d + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos d)
        have hmul : (u.val + 1) * 2 ≤ s.val + 1 :=
          (Nat.mul_le_mul_left _ hpow).trans (hd ▸ Nat.div_mul_le_self _ _)
        have hs_lt := s.isLt
        omega

/-! ### 3. Closed-Form Two-Interval Counting and Kernel-Verified Footnote 4 Bound -/

/-- Exact floor binary log `⌊log₂ u⌋` for `1 ≤ u < 4096` (loop-free for fast kernel reduction). -/
private def bitLen11 (u : ℕ) : ℕ :=
  if u < 2 then 0 else if u < 4 then 1 else if u < 8 then 2 else if u < 16 then 3
  else if u < 32 then 4 else if u < 64 then 5 else if u < 128 then 6 else if u < 256 then 7
  else if u < 512 then 8 else if u < 1024 then 9 else if u < 2048 then 10 else 11

private theorem bitLen11_spec {u : ℕ} (h1 : 1 ≤ u) (h2 : u < 4096) :
    2 ^ bitLen11 u ≤ u ∧ u < 2 ^ (bitLen11 u + 1) ∧ bitLen11 u ≤ 11 := by
  unfold bitLen11
  split_ifs <;> omega

private theorem exists_div_two_pow_iff {u y b L : ℕ}
    (hu1 : 2 ^ b ≤ u) (hu2 : u < 2 ^ (b + 1)) (hy1 : 2 ^ L ≤ y) (hy2 : y < 2 ^ (L + 1)) :
    (∃ d : ℕ, y / 2 ^ d = u) ↔ u * 2 ^ (L - b) ≤ y ∧ y < (u + 1) * 2 ^ (L - b) := by
  constructor
  · rintro ⟨d, hd⟩
    have hlo : u * 2 ^ d ≤ y := hd ▸ Nat.div_mul_le_self y (2 ^ d)
    have hhi : y < (u + 1) * 2 ^ d := by
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hmod := Nat.div_add_mod y (2 ^ d)
      have hlt := Nat.mod_lt y hpos
      rw [Nat.add_mul, one_mul, ← hd, Nat.mul_comm]
      omega
    have hbd_le : 2 ^ (b + d) ≤ y := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right (2 ^ d) hu1).trans hlo
    have hbd_lt : y < 2 ^ (b + d + 1) :=
      hhi.trans_le ((Nat.mul_le_mul_right (2 ^ d) hu2).trans_eq (by
        rw [← pow_add, show b + 1 + d = b + d + 1 by omega]))
    have h1 : b + d < L + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hbd_le hy2)
    have h2 : L < b + d + 1 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hy1 hbd_lt)
    have heq : d = L - b := by omega
    subst heq
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < 2 ^ (L - b) := Nat.two_pow_pos _
    exact ⟨L - b, le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hhi))
      ((Nat.le_div_iff_mul_le hpos).mpr hlo)⟩

private def em128fLeaf (i : Fin 17) (j : Fin 128) : Fin 4607 :=
  ⟨2303 + 17 * j.val + i.val, by omega⟩

private def countProg128 (base lo hi : ℕ) : ℕ :=
  if lo < hi then
    let a := min 128 (if lo ≤ base then 0 else (lo - base + 16) / 17)
    let b := min 128 (if hi ≤ base then 0 else (hi - base + 16) / 17)
    b - a
  else 0

private theorem countProg128_eq_card (base lo hi : ℕ) :
    countProg128 base lo hi =
      (Finset.univ.filter fun j : Fin 128 =>
        lo ≤ base + 17 * j.val ∧ base + 17 * j.val < hi).card := by
  unfold countProg128
  by_cases hlt : lo < hi
  · rw [ite_eq_left hlt]
    let a := min 128 (if lo ≤ base then 0 else (lo - base + 16) / 17)
    let b := min 128 (if hi ≤ base then 0 else (hi - base + 16) / 17)
    have hbound (bound : ℕ) (j : Fin 128) :
        bound ≤ base + 17 * j.val ↔
          min 128 (if bound ≤ base then 0 else (bound - base + 16) / 17) ≤ j.val := by
      have hj := j.isLt
      split_ifs <;> omega
    have hfilt :
        (Finset.univ.filter fun j : Fin 128 => lo ≤ base + 17 * j.val ∧ base + 17 * j.val < hi) =
        Finset.univ.filter fun j : Fin 128 => a ≤ j.val ∧ j.val < b := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, b, hbound lo j, ← not_le,
        hbound hi j]
    have hb128 : b ≤ 128 := Nat.min_le_left _ _
    rw [hfilt, ← Nat.card_Ico a b]
    exact (Finset.card_bij (fun (j : Fin 128) _ => j.val)
      (fun j hj => Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb128⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩, rfl⟩)).symm
  · rw [ite_eq_right hlt]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    omega

private def em128fVecCount (v : Fin 2303) (i : Fin 17) : ℕ :=
  let u := v.val + 1
  let bl := bitLen11 u
  let s1 := 11 - bl
  let s2 := 12 - bl
  countProg128 (2304 + i.val) (max 2304 (u * 2 ^ s1)) (min 4096 ((u + 1) * 2 ^ s1)) +
    countProg128 (2304 + i.val) (max 4096 (u * 2 ^ s2)) (min 4608 ((u + 1) * 2 ^ s2))

private def em128fPairCount (v : Fin 2303) : ℕ :=
  let u := v.val + 1
  let bl := bitLen11 u
  let s1 := 11 - bl
  let s2 := 12 - bl
  let lo1 := max 2304 (u * 2 ^ s1)
  let hi1 := min 4096 ((u + 1) * 2 ^ s1)
  let lo2 := max 4096 (u * 2 ^ s2)
  let hi2 := min 4608 ((u + 1) * 2 ^ s2)
  (if lo1 < hi1 then countProg128 2304 (lo1 - 1) hi1 else 0) +
    (if lo2 < hi2 then countProg128 2304 (lo2 - 1) hi2 else 0)

private theorem exists_div_two_pow_fin13 {y u : ℕ} (hy : y < 4608) (hu : 0 < u) :
    (∃ d : Fin 13, y / 2 ^ d.val = u) ↔ ∃ d : ℕ, y / 2 ^ d = u := by
  refine ⟨fun ⟨d, hd⟩ => ⟨d.val, hd⟩, fun ⟨d, hd⟩ => ?_⟩
  have hd13 : d < 13 := by
    by_contra hge
    have hpow : 4608 ≤ 2 ^ d :=
      (by decide : 4608 ≤ 2 ^ 13).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hz : y / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
    omega
  exact ⟨⟨d, hd13⟩, hd⟩

private theorem exists_div_em128fLeaf_iff (v : Fin 2303) (i : Fin 17) (j : Fin 128) :
    let u := v.val + 1
    let bl := bitLen11 u
    let s1 := 11 - bl
    let s2 := 12 - bl
    let y := 2304 + i.val + 17 * j.val
    (∃ d : Fin 13, ((em128fLeaf i j).val + 1) / 2 ^ d.val = u) ↔
      (max 2304 (u * 2 ^ s1) ≤ y ∧ y < min 4096 ((u + 1) * 2 ^ s1)) ∨
      (max 4096 (u * 2 ^ s2) ≤ y ∧ y < min 4608 ((u + 1) * 2 ^ s2)) := by
  intro u bl s1 s2 y
  have hv := v.isLt
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨hu1, hu2, _⟩ := bitLen11_spec (u := u) (by omega) (by omega)
  have hy_eq : (em128fLeaf i j).val + 1 = y := by
    simp only [em128fLeaf, y]
    omega
  rw [hy_eq, exists_div_two_pow_fin13 (by omega) (by omega)]
  by_cases hy4096 : y < 4096
  · have hno2 : ¬ (max 4096 (u * 2 ^ s2) ≤ y ∧ y < min 4608 ((u + 1) * 2 ^ s2)) := by omega
    rw [or_iff_left hno2, exists_div_two_pow_iff hu1 hu2 (L := 11) (by omega) (by omega)]
    simp only [max_le_iff, lt_min_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h1⟩, ⟨hy4096, h2⟩⟩, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩⟩
  · have hno1 : ¬ (max 2304 (u * 2 ^ s1) ≤ y ∧ y < min 4096 ((u + 1) * 2 ^ s1)) := by omega
    rw [or_iff_right hno1, exists_div_two_pow_iff hu1 hu2 (L := 12) (by omega) (by omega)]
    simp only [max_le_iff, lt_min_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩⟩

private theorem em128fVecCount_eq_card (v : Fin 2303) (i : Fin 17) :
    em128fVecCount v i =
      (Finset.univ.filter fun j : Fin 128 =>
        ∃ d : Fin 13, ((em128fLeaf i j).val + 1) / 2 ^ d.val = v.val + 1).card := by
  unfold em128fVecCount
  dsimp only
  rw [countProg128_eq_card, countProg128_eq_card, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_div_em128fLeaf_iff]
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    omega

private theorem em128fPairCount_eq_card (v : Fin 2303) :
    em128fPairCount v =
      (Finset.univ.filter fun j : Fin 128 =>
        (∃ d : Fin 13, ((em128fLeaf ⟨0, by decide⟩ j).val + 1) / 2 ^ d.val = v.val + 1) ∨
        (∃ d : Fin 13, ((em128fLeaf ⟨1, by decide⟩ j).val + 1) / 2 ^ d.val = v.val + 1)).card := by
  let u := v.val + 1
  let lo1 := max 2304 (u * 2 ^ (11 - bitLen11 u))
  let hi1 := min 4096 ((u + 1) * 2 ^ (11 - bitLen11 u))
  let lo2 := max 4096 (u * 2 ^ (12 - bitLen11 u))
  let hi2 := min 4608 ((u + 1) * 2 ^ (12 - bitLen11 u))
  have hterm (lo hi : ℕ) :
      (if lo < hi then countProg128 2304 (lo - 1) hi else 0) =
        (Finset.univ.filter fun j : Fin 128 =>
          lo < hi ∧ lo - 1 ≤ 2304 + 17 * j.val ∧ 2304 + 17 * j.val < hi).card := by
    split_ifs with h
    · rw [countProg128_eq_card]
      exact congrArg Finset.card (Finset.filter_congr fun _ _ => by simp [h])
    · simp [h]
  change (if lo1 < hi1 then countProg128 2304 (lo1 - 1) hi1 else 0) +
      (if lo2 < hi2 then countProg128 2304 (lo2 - 1) hi2 else 0) = _
  rw [hterm lo1 hi1, hterm lo2 hi2, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_div_em128fLeaf_iff]
    have : 2304 ≤ lo1 ∧ 4096 ≤ lo2 ∧ hi1 ≤ 4096 ∧ 2304 + 17 * j.val ≠ 4095 :=
      ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.min_le_left _ _, by omega⟩
    dsimp only [lo1, hi1, lo2, hi2, u] at this ⊢
    omega
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    have : hi1 ≤ 4096 ∧ 4096 ≤ lo2 := ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩
    omega

private def countProg128Fast (base lo hi : ℕ) : ℕ :=
  if lo < hi then
    let a := if lo ≤ base then 0 else let q := (lo - base + 16) / 17; if q < 128 then q else 128
    let b := if hi ≤ base then 0 else let q := (hi - base + 16) / 17; if q < 128 then q else 128
    b - a
  else 0

private theorem countProg128Fast_eq (base lo hi : ℕ) :
    countProg128Fast base lo hi = countProg128 base lo hi := by
  unfold countProg128Fast countProg128
  dsimp only
  split_ifs <;> omega

private def em128fVecProdFast (lo1 hi1 lo2 hi2 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    let base := 2306 + n
    let c := countProg128Fast base lo1 hi1 + countProg128Fast base lo2 hi2
    em128fVecProdFast lo1 hi1 lo2 hi2 n (acc * (128 - c))

private theorem em128fVecProdFast_eq (lo1 hi1 lo2 hi2 : ℕ) :
    ∀ (n acc : ℕ),
      em128fVecProdFast lo1 hi1 lo2 hi2 n acc =
        acc * ∏ k : Fin n,
          (128 - (countProg128 (2306 + k.val) lo1 hi1 + countProg128 (2306 + k.val) lo2 hi2))
  | 0, acc => by simp [em128fVecProdFast]
  | n + 1, acc => by
    rw [em128fVecProdFast, em128fVecProdFast_eq, countProg128Fast_eq, countProg128Fast_eq,
      Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

private def em128fNodeTermFast (v : ℕ) : ℕ :=
  let u := v + 1
  let bl := bitLen11 u
  let p1 := Nat.pow 2 (11 - bl)
  let p2 := p1 * 2
  let lo1 := let x := u * p1; if x < 2304 then 2304 else x
  let hi1 := let x := (u + 1) * p1; if x < 4096 then x else 4096
  let lo2 := let x := u * p2; if x < 4096 then 4096 else x
  let hi2 := let x := (u + 1) * p2; if x < 4608 then x else 4608
  let cp :=
    (if lo1 < hi1 then countProg128Fast 2304 (lo1 - 1) hi1 else 0) +
    (if lo2 < hi2 then countProg128Fast 2304 (lo2 - 1) hi2 else 0)
  em128fVecProdFast lo1 hi1 lo2 hi2 15 (128 - cp)

private theorem em128fNodeTermFast_eq (v : Fin 2303) :
    em128fNodeTermFast v.val =
      (128 - em128fPairCount v) *
        ∏ k : Fin 15, (128 - em128fVecCount v ⟨k.val + 2, by omega⟩) := by
  have hv := v.isLt
  obtain ⟨_, _, hbl⟩ := bitLen11_spec (u := v.val + 1) (by omega) (by omega)
  have hmax (a b : ℕ) : (if b < a then a else b) = max a b := by split_ifs <;> omega
  have hmin (a b : ℕ) : (if b < a then b else a) = min a b := by split_ifs <;> omega
  have hp1 : Nat.pow 2 (11 - bitLen11 (v.val + 1)) = 2 ^ (11 - bitLen11 (v.val + 1)) := rfl
  have hp2 : Nat.pow 2 (11 - bitLen11 (v.val + 1)) * 2 = 2 ^ (12 - bitLen11 (v.val + 1)) := by
    change 2 ^ (11 - bitLen11 (v.val + 1)) * 2 = _
    rw [← pow_succ, show 11 - bitLen11 (v.val + 1) + 1 = 12 - bitLen11 (v.val + 1) by omega]
  unfold em128fNodeTermFast em128fPairCount
  dsimp only
  rw [em128fVecProdFast_eq, hp2, hp1]
  simp only [countProg128Fast_eq, hmax, hmin]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => ?_)
  simp only [em128fVecCount, show 2306 + k.val = 2304 + (k.val + 2) by omega]

private def em128fSumNodesFast : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => em128fSumNodesFast n (acc + em128fNodeTermFast n)

private theorem em128fSumNodesFast_eq :
    ∀ (n acc : ℕ), em128fSumNodesFast n acc = acc + ∑ v : Fin n, em128fNodeTermFast v.val
  | 0, acc => by simp [em128fSumNodesFast]
  | n + 1, acc => by
    rw [em128fSumNodesFast, em128fSumNodesFast_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Exact denominator `128 ^ 16` for Footnote 4's conditional expectation `E[S | δ₀ = δ₁]`. -/
@[expose] def em128fExpectedSDenom : ℕ := Nat.pow 128 16

private theorem em128fExpectedSDenom_eq : em128fExpectedSDenom = Nat.pow 128 16 := rfl

private theorem em128f_sumNodesFast_gt :
    2186 * Nat.pow 128 16 < em128fSumNodesFast 2303 0 := by
  decide +kernel

/-! ### 4. Conditioned Probability Space (`δ₀ = δ₁`), Exact Expectation, and Markov Bound -/

/-- Conditioned challenge space for `δ₀ = δ₁`: common index `j₀₁ : Fin 128` for vectors `0, 1`
together with independent `15` indices in `Fin 128` for vectors `2 .. 16`. -/
abbrev Em128fCondChal : Type := Fin 128 × (Fin 15 → Fin 128)

/-- Embed a conditioned challenge `(j₀₁, rest)` into the full `17`-vector `FAEST-EM-128f` decoded
challenge space. -/
@[expose] def embedEm128fCondChal (c : Em128fCondChal) :
    ∀ i : Fin 17, Fin (2 ^ em128fBavcParams.treeDepth i.val) := fun i =>
  if h0 : i.val = 0 then
    ⟨c.1.val, by
      have hdep : em128fBavcParams.treeDepth i.val = 8 := by
        rw [h0]
        exact em128fBavcParams_treeDepth_zero
      rw [hdep]
      omega⟩
  else if h1 : i.val = 1 then
    ⟨c.1.val, by
      have hdep : em128fBavcParams.treeDepth i.val = 7 := em128fBavcParams_treeDepth_pos (by omega)
      rw [hdep]
      exact c.1.isLt⟩
  else
    ⟨(c.2 ⟨i.val - 2, by omega⟩).val, by
      have hdep : em128fBavcParams.treeDepth i.val = 7 := em128fBavcParams_treeDepth_pos (by omega)
      rw [hdep]
      exact (c.2 ⟨i.val - 2, by omega⟩).isLt⟩

private theorem embedEm128fCondChal_injective : Function.Injective embedEm128fCondChal := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ heq
  have hj : j₁ = j₂ := Fin.ext <| by
    have h0 := congrArg Fin.val (congrFun heq ⟨0, by decide⟩)
    simpa [embedEm128fCondChal] using h0
  refine Prod.ext hj (funext fun k => Fin.ext ?_)
  have hk := congrArg Fin.val (congrFun heq ⟨k.val + 2, by omega⟩)
  simpa [embedEm128fCondChal] using hk

private theorem posInTreeFin_embedEm128fCondChal (c : Em128fCondChal) (i : Fin 17) :
    posInTreeFin em128fBavcParams i (embedEm128fCondChal c i) =
      if i.val = 0 then em128fLeaf ⟨0, by decide⟩ c.1
      else if i.val = 1 then em128fLeaf ⟨1, by decide⟩ c.1
      else em128fLeaf i (c.2 ⟨i.val - 2, by omega⟩) := by
  apply Fin.ext
  dsimp only [posInTreeFin]
  have hlt : (embedEm128fCondChal c i).val < 128 := by
    dsimp only [embedEm128fCondChal]
    split_ifs <;> simp
  rw [em128f_posInTree_lt_128 i _ hlt]
  dsimp only [embedEm128fCondChal, em128fLeaf]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · rfl

/-- Number of co-path subtree seeds `S(iDelta)` for a decoded `FAEST-EM-128f` challenge. -/
@[expose] def em128fCopathCard
    (iDelta : ∀ i : Fin 17, Fin (2 ^ em128fBavcParams.treeDepth i.val)) : ℕ :=
  (copathSiblings 2304 (markedSet 2304 (challengedLeafSet em128fBavcParams iDelta))).card

private theorem em128f_mem_markedSet_iff
    (iDelta : ∀ i : Fin 17, Fin (2 ^ em128fBavcParams.treeDepth i.val))
    (v : Fin 4607) :
    v ∈ markedSet 2304 (challengedLeafSet em128fBavcParams iDelta) ↔
      ∃ i : Fin 17,
        ∃ d : Fin 13, ((posInTreeFin em128fBavcParams i (iDelta i)).val + 1) / 2 ^ d.val =
          v.val + 1 := by
  have h := mem_markedSet_iff_exists_div (challengedLeafSet_leaves em128fBavcParams iDelta) v
  change v ∈ markedSet 2304 (challengedLeafSet em128fBavcParams iDelta) ↔
    ∃ s ∈ challengedLeafSet em128fBavcParams iDelta, ∃ d : ℕ, (s.val + 1) / 2 ^ d = v.val + 1 at h
  rw [h]
  simp only [challengedLeafSet, Finset.mem_image, Finset.mem_univ, true_and]
  have hL : em128fBavcParams.totalLeavesL = 2304 := by decide
  have hlt (k : Fin 17) : (posInTreeFin em128fBavcParams k (iDelta k)).val + 1 < 4608 := by
    have hk := (posInTreeFin em128fBavcParams k (iDelta k)).isLt
    omega
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hd⟩ => ⟨a, (exists_div_two_pow_fin13 (hlt a) (by omega)).mpr hd⟩,
    fun ⟨i, hd⟩ => ⟨_, ⟨i, rfl⟩, (exists_div_two_pow_fin13 (hlt i) (by omega)).mp hd⟩⟩

private theorem card_filter_not_fin128 (P : Fin 128 → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin 128 => ¬ P j).card = 128 - (Finset.univ.filter P).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 128))) (p := P)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem card_condChal_unmarked (v : Fin 2303) :
    let v' : Fin 4607 := ⟨v.val, by omega⟩
    (Finset.univ.filter fun c : Em128fCondChal =>
      v' ∉ markedSet 2304 (challengedLeafSet em128fBavcParams (embedEm128fCondChal c))).card =
      (128 - em128fPairCount v) *
        ∏ k : Fin 15, (128 - em128fVecCount v ⟨k.val + 2, by omega⟩) := by
  intro v'
  let hit (i : Fin 17) (j : Fin 128) : Prop :=
    ∃ d : Fin 13, ((em128fLeaf i j).val + 1) / 2 ^ d.val = v.val + 1
  let P0 : Fin 128 → Prop := fun j => ¬ (hit ⟨0, by decide⟩ j ∨ hit ⟨1, by decide⟩ j)
  let Pk : Fin 15 → Fin 128 → Prop := fun k j => ¬ hit ⟨k.val + 2, by omega⟩ j
  have hfilt :
      (Finset.univ.filter fun c : Em128fCondChal =>
        v' ∉ markedSet 2304 (challengedLeafSet em128fBavcParams (embedEm128fCondChal c))) =
      (Finset.univ.filter P0) ×ˢ
        (Fintype.piFinset fun k : Fin 15 => Finset.univ.filter (Pk k)) := by
    ext ⟨j0, rest⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Fintype.mem_piFinset, em128f_mem_markedSet_iff, not_exists, P0, Pk, hit, not_or, v']
    refine ⟨fun h => ⟨⟨by simpa [posInTreeFin_embedEm128fCondChal] using h ⟨0, by decide⟩,
      by simpa [posInTreeFin_embedEm128fCondChal] using h ⟨1, by decide⟩⟩,
      fun k => by simpa [posInTreeFin_embedEm128fCondChal] using h ⟨k.val + 2, by omega⟩⟩,
      fun ⟨⟨h0, h1⟩, hrest⟩ i => ?_⟩
    rw [posInTreeFin_embedEm128fCondChal]
    split_ifs with hi0 hi1
    · exact h0
    · exact h1
    · simpa [show (⟨(i.val - 2) + 2, by omega⟩ : Fin 17) = i from
        Fin.ext (Nat.sub_add_cancel (by omega))] using hrest ⟨i.val - 2, by omega⟩
  rw [hfilt, Finset.card_product, Fintype.card_piFinset, card_filter_not_fin128,
    em128fPairCount_eq_card v]
  exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun k _ => by
    rw [card_filter_not_fin128, em128fVecCount_eq_card v])

private theorem card_em128fCondChal : Fintype.card Em128fCondChal = em128fExpectedSDenom := by
  simp only [Em128fCondChal, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, em128fExpectedSDenom]
  change 128 * 128 ^ 15 = 128 ^ 16
  ring

private theorem sum_add_const_of_eq {β : Type*} [Fintype β] (f g : β → ℕ) (k : ℕ)
    (h : ∀ b, f b + k = g b) :
    (∑ b : β, f b) + Fintype.card β * k = ∑ b : β, g b := by
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset β)) rfl fun b _ => h b
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
  exact hs

private theorem sum_filter_add_not_eq {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → Prop) [∀ a b, Decidable (Q a b)] :
    (∑ a : α, (Finset.univ.filter fun b : β => Q a b).card) +
    (∑ a : α, (Finset.univ.filter fun b : β => ¬ Q a b).card) =
    Fintype.card α * Fintype.card β := by
  rw [← Finset.sum_add_distrib]
  calc ∑ a : α, ((Finset.univ.filter fun b : β => Q a b).card +
          (Finset.univ.filter fun b : β => ¬ Q a b).card)
      = ∑ _a : α, Fintype.card β :=
          Finset.sum_congr rfl fun a _ => by
            rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    _ = Fintype.card α * Fintype.card β := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private def em128fCondCopathCard (c : Em128fCondChal) : ℕ :=
  em128fCopathCard (embedEm128fCondChal c)

private def em128fIsMarked (v : Fin 2303) (c : Em128fCondChal) : Prop :=
  (⟨v.val, by omega⟩ : Fin 4607) ∈
    markedSet 2304 (challengedLeafSet em128fBavcParams (embedEm128fCondChal c))

private instance (v : Fin 2303) (c : Em128fCondChal) : Decidable (em128fIsMarked v c) :=
  inferInstanceAs (Decidable ((⟨v.val, by omega⟩ : Fin 4607) ∈
    markedSet 2304 (challengedLeafSet em128fBavcParams (embedEm128fCondChal c))))

private def em128fMarkedInternalCard (c : Em128fCondChal) : ℕ :=
  ((markedSet 2304 (challengedLeafSet em128fBavcParams
    (embedEm128fCondChal c))).filter fun x => x.val < 2303).card

private theorem em128f_cond_sum_add_16 :
    (∑ c : Em128fCondChal, em128fCondCopathCard c) + Fintype.card Em128fCondChal * 16 =
      ∑ c : Em128fCondChal, em128fMarkedInternalCard c :=
  sum_add_const_of_eq em128fCondCopathCard em128fMarkedInternalCard 16
    fun c => em128f_copath_add_sixteen_eq_internal (embedEm128fCondChal c)

private theorem em128f_sumNodesFast_eq_unmarked :
    em128fSumNodesFast 2303 0 =
      ∑ v : Fin 2303, (Finset.univ.filter fun c : Em128fCondChal => ¬ em128fIsMarked v c).card := by
  have aux0 : em128fSumNodesFast 2303 0 = ∑ v : Fin 2303, em128fNodeTermFast v.val := by
    rw [em128fSumNodesFast_eq, zero_add]
  refine aux0.trans (Finset.sum_congr rfl fun v _ => ?_)
  refine (em128fNodeTermFast_eq v).trans ((card_condChal_unmarked v).symm.trans ?_)
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

private theorem em128f_sum_markedInternal_eq :
    (∑ c : Em128fCondChal, em128fMarkedInternalCard c) =
      ∑ v : Fin 2303, (Finset.univ.filter fun c : Em128fCondChal => em128fIsMarked v c).card := by
  have hrewrite (c : Em128fCondChal) :
      em128fMarkedInternalCard c =
      (Finset.univ.filter fun v : Fin 2303 => em128fIsMarked v c).card := by
    dsimp only [em128fMarkedInternalCard]
    refine (Finset.card_bij (fun (v : Fin 2303) _ => (⟨v.val, by omega⟩ : Fin 4607))
      (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, v.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 4607)) h))
      (fun x hx => ⟨⟨x.val, (Finset.mem_filter.mp hx).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩,
        Fin.ext rfl⟩)).symm
  simp_rw [hrewrite, Finset.card_filter]
  exact Finset.sum_comm

private theorem em128f_cond_sum_aux {C J M U F A B D E : ℕ}
    (h1 : C + B * 16 = J) (h2 : J = M) (h3 : M + U = A * B) (hA : A = 2303)
    (hF : F = U) (hB : B = D) (hE : E = D) (hgt : 2186 * D < F) : C < 101 * E := by
  subst hA
  omega

private theorem em128f_cond_sum_copath_lt_aux :
    (∑ c : Em128fCondChal, em128fCondCopathCard c) < 101 * em128fExpectedSDenom :=
  em128f_cond_sum_aux em128f_cond_sum_add_16 em128f_sum_markedInternal_eq
    (sum_filter_add_not_eq em128fIsMarked) (Fintype.card_fin 2303) em128f_sumNodesFast_eq_unmarked
    (card_em128fCondChal.trans em128fExpectedSDenom_eq) em128fExpectedSDenom_eq
    em128f_sumNodesFast_gt

/-- Exact integer sum bound over the conditioned challenge space `δ₀ = δ₁`:
`∑ c, em128fCopathCard (embed c) < 101 * 128^16`. -/
theorem em128f_cond_sum_copath_lt :
    (∑ c : Em128fCondChal, em128fCopathCard (embedEm128fCondChal c)) <
      101 * em128fExpectedSDenom := by
  have heq : (∑ c : Em128fCondChal, em128fCopathCard (embedEm128fCondChal c)) =
      ∑ c : Em128fCondChal, em128fCondCopathCard c :=
    Finset.sum_congr rfl fun _ _ => rfl
  exact heq ▸ em128f_cond_sum_copath_lt_aux

/-- Exact conditional expected number of subtree seeds `E[S | δ₀ = δ₁]` for `FAEST-EM-128f`. -/
@[expose] noncomputable def em128fExpectedCopathCond : ℝ :=
  (∑ c : Em128fCondChal, (em128fCopathCard (embedEm128fCondChal c) : ℝ)) /
    (Fintype.card Em128fCondChal : ℝ)

private theorem card_em128fCondChal_real :
    (Fintype.card Em128fCondChal : ℝ) = (em128fExpectedSDenom : ℝ) ∧
      (0 : ℝ) < (em128fExpectedSDenom : ℝ) := by
  refine ⟨by exact_mod_cast card_em128fCondChal, ?_⟩
  have hpos : (0 : ℕ) < em128fExpectedSDenom := by
    rw [em128fExpectedSDenom_eq]
    change 0 < 128 ^ 16
    positivity
  exact_mod_cast hpos

/-- **Footnote 4 exact expectation bound**: `E[S | δ₀ = δ₁] < 101` over `FAEST-EM-128f`. -/
theorem em128f_expectedCopath_cond_lt_101 : em128fExpectedCopathCond < 101 := by
  obtain ⟨hcard, hpos⟩ := card_em128fCondChal_real
  rw [em128fExpectedCopathCond, ← Nat.cast_sum, hcard, div_lt_iff₀ hpos]
  exact_mod_cast em128f_cond_sum_copath_lt

private theorem markov_nat_filter_lt {α : Type*} [Fintype α] (f : α → ℕ) (P : α → Prop)
    [DecidablePred P] (M T S D : ℕ) (hMT : M ≤ T) (hbad : ∀ a, ¬ P a → T ≤ f a)
    (hsum : (∑ a : α, f a) = S) (hcard : Fintype.card α = D) (hlt : S < M * D) :
    (T - M) * D < T * (Finset.univ.filter P).card := by
  have hmarkov : T * (Finset.univ.filter fun a : α => ¬ P a).card ≤ S := by
    rw [← hsum]
    calc T * (Finset.univ.filter fun a : α => ¬ P a).card
        = ∑ _a ∈ Finset.univ.filter (fun a : α => ¬ P a), T := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : α => ¬ P a), f a :=
            Finset.sum_le_sum fun a ha => hbad a (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a : α, f a := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (p := P)
  rw [Finset.card_univ, hcard] at hsplit
  have hsub : T * (Finset.univ.filter P).card + T * (Finset.univ.filter fun a : α => ¬ P a).card =
      T * D := by rw [← mul_add, hsplit]
  have hmul : (T - M) * D + M * D = T * D := by rw [← add_mul, Nat.sub_add_cancel hMT]
  omega

private def em128fCondAccepted (c : Em128fCondChal) : Prop :=
  tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true

private instance (c : Em128fCondChal) : Decidable (em128fCondAccepted c) :=
  inferInstanceAs (Decidable (tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true))

/-- **Markov's inequality on `S ≤ 105` given `δ₀ = δ₁`**: at least `5 / 106` of the conditioned
challenge space satisfies `tOpenAccepted em128fBavcParams = true`. -/
theorem em128f_cond_tOpenAccepted_card_ge :
    5 * em128fExpectedSDenom <
      106 * (Finset.univ.filter fun c : Em128fCondChal =>
        tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true).card := by
  have haux :
      5 * em128fExpectedSDenom < 106 * (Finset.univ.filter em128fCondAccepted).card := by
    refine markov_nat_filter_lt em128fCondCopathCard em128fCondAccepted
      101 106 (∑ c : Em128fCondChal, em128fCondCopathCard c)
      em128fExpectedSDenom (by decide) ?_ rfl card_em128fCondChal em128f_cond_sum_copath_lt_aux
    intro c hnot
    have h105 : ¬ em128fCondCopathCard c ≤ 105 := by
      intro hle
      apply hnot
      change tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true
      unfold tOpenAccepted
      rw [decide_eq_true_eq]
      exact hle
    omega
  have heq : (Finset.univ.filter em128fCondAccepted).card =
      (Finset.univ.filter fun c : Em128fCondChal =>
        tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  exact heq ▸ haux

/-- Conditional probability lower bound `Pr[S ≤ 105 | δ₀ = δ₁] ≥ 1 - 101 / 106 = 5 / 106`. -/
theorem em128f_cond_tOpenAccepted_prob_ge :
    (1 : ℝ) - 101 / 106 ≤
      ((Finset.univ.filter fun c : Em128fCondChal =>
        tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true).card : ℝ) /
      (Fintype.card Em128fCondChal : ℝ) := by
  obtain ⟨hcard, hpos⟩ := card_em128fCondChal_real
  have hlt : (5 : ℝ) * (em128fExpectedSDenom : ℝ) <
      106 * ((Finset.univ.filter fun c : Em128fCondChal =>
        tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true).card : ℝ) := by
    exact_mod_cast em128f_cond_tOpenAccepted_card_ge
  rw [hcard, le_div_iff₀ hpos]
  linarith

/-! ### 5. Full 128-Bit Opening Acceptance Probability `p > 2⁻²¹` -/

/-- Combined FAEST-EM-128f opening predicate on a 128-bit challenge hash `y`: passes both the
8-bit zero-grinding test (`decodeAllChallenge = some iDelta`) and the `S ≤ 105` co-path cap
(`tOpenAccepted em128fBavcParams iDelta = true`). -/
@[expose] def em128fOpeningAccepted (y : BitString 128) : Bool :=
  match decodeAllChallenge em128fChalParams y with
  | some iDelta => tOpenAccepted em128fBavcParams iDelta
  | none => false

/-- Exact fraction `p ∈ ℝ` of 128-bit strings passing both `FAEST-EM-128f` opening tests. -/
@[expose] noncomputable def em128fOpeningSuccessProb : ℝ :=
  ((Finset.univ.filter fun y : BitString 128 => em128fOpeningAccepted y = true).card : ℝ) /
    (2 ^ 128 : ℝ)

private def packEm128fChal
    (iDelta : ∀ i : Fin em128fChalParams.repetitions, Fin (2 ^ em128fChalParams.blockWidth i.val)) :
    BitString em128fChalParams.securityBits :=
  fun k =>
    if hk0 : k.val < 8 then
      let i0 : Fin em128fChalParams.repetitions := ⟨0, by decide⟩
      (BitString.equivFin 8).symm
        (Fin.cast (by decide) (iDelta i0)) ⟨k.val, hk0⟩
    else if hk1 : k.val < 120 then
      let i : Fin em128fChalParams.repetitions := ⟨(k.val - 8) / 7 + 1, by
        change (k.val - 8) / 7 + 1 < 17
        omega⟩
      let r : Fin 7 := ⟨(k.val - 8) % 7, by omega⟩
      have hdep : em128fChalParams.blockWidth i.val = 7 :=
        em128fBavcParams_treeDepth_pos (Nat.succ_pos _)
      (BitString.equivFin 7).symm (Fin.cast (by rw [hdep]) (iDelta i)) r
    else false

private theorem grindingAccepted_packEm128fChal
    (iDelta : ∀ i : Fin em128fChalParams.repetitions, Fin (2 ^ em128fChalParams.blockWidth i.val)) :
    grindingAccepted em128fChalParams (packEm128fChal iDelta) = true := by
  rw [grindingAccepted_eq_true_iff]
  intro j
  have hge : ¬ (120 + j.val < 8) := by omega
  have hge1 : ¬ (120 + j.val < 120) := by omega
  simp [packEm128fChal, em128fChalParams, ChallengeParams.nonGrindingBits, hge, hge1]

private theorem equivFin_apply_symm_cast {w w' : ℕ} (hw : w = w')
    (x : Fin (2 ^ w)) (b : BitString w)
    (hb : ∀ j : Fin w, b j =
      (BitString.equivFin w').symm (Fin.cast (by rw [hw]) x)
        ⟨j.val, by rw [← hw]; exact j.isLt⟩) :
    BitString.equivFin w b = x := by
  subst hw
  have hfun : b = (BitString.equivFin w).symm x := funext fun j => hb j
  rw [hfun, Equiv.apply_symm_apply]

private theorem decodeAllChallenge_packEm128fChal
    (iDelta : ∀ i : Fin em128fChalParams.repetitions, Fin (2 ^ em128fChalParams.blockWidth i.val)) :
    decodeAllChallenge em128fChalParams (packEm128fChal iDelta) = some iDelta := by
  rw [decodeAllChallenge_eq_some _ _ (grindingAccepted_packEm128fChal iDelta)]
  congr 1
  funext i
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0
    subst hi
    refine equivFin_apply_symm_cast (by decide : em128fChalParams.blockWidth 0 = 8)
      (iDelta ⟨0, by decide⟩) _ fun j => ?_
    have hj : j.val < 8 := j.isLt
    have hlt8 : em128fChalParams.blockOffset 0 + j.val < 8 := by
      simpa [ChallengeParams.blockOffset_zero] using hj
    rw [challengeBlock_apply, packEm128fChal, dite_eq_left hlt8]
    exact congrArg ((BitString.equivFin 8).symm _)
      (Fin.ext (by simp [ChallengeParams.blockOffset_zero]))
  · have hdep : em128fChalParams.blockWidth i.val = 7 :=
      em128fBavcParams_treeDepth_pos (Nat.pos_of_ne_zero hi0)
    have hoff : em128fChalParams.blockOffset i.val = 8 + (i.val - 1) * 7 := by
      simp [ChallengeParams.blockOffset, em128fChalParams, ChallengeParams.largeCount,
        ChallengeParams.nonGrindingBits, ChallengeParams.largeWidth, show ¬ (i.val < 1) by omega]
    refine equivFin_apply_symm_cast hdep (iDelta i) _ fun j => ?_
    have hj : j.val < 7 := hdep ▸ j.isLt
    have hi17 : i.val < 17 := i.isLt
    rw [challengeBlock_apply, packEm128fChal]
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hsub : em128fChalParams.blockOffset i.val + j.val - 8 = j.val + 7 * (i.val - 1) := by omega
    have hq : (em128fChalParams.blockOffset i.val + j.val - 8) / 7 + 1 = i.val := by
      rw [hsub, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hj]
      omega
    refine congrArg₂ (fun x y => (BitString.equivFin 7).symm x y)
      (Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun k => (iDelta k).val) (Fin.ext hq :
          (⟨(em128fChalParams.blockOffset i.val + j.val - 8) / 7 + 1, by
            change (em128fChalParams.blockOffset i.val + j.val - 8) / 7 + 1 < 17
            omega⟩ : Fin em128fChalParams.repetitions) = i)))
      (Fin.ext (by simp [hsub, Nat.mod_eq_of_lt hj]))

private theorem card_filter_le_of_inj {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (g : α → β)
    (hginj : Function.Injective g) (hPQ : ∀ a, P a → Q (g a)) :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card := by
  refine Finset.card_le_card_of_injOn g (fun a ha => ?_) (fun _ _ _ _ h => hginj h)
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hPQ a (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2⟩)

private theorem nat_to_real_opening_bound {D M N : ℕ}
    (h1 : 5 * D < 106 * M) (h2 : M ≤ N) (h3 : D = 2 ^ 112) :
    (5 : ℝ) * (2 ^ 112 : ℝ) ≤ 106 * (N : ℝ) := by
  have hnat : 5 * 2 ^ 112 ≤ 106 * N := by
    rw [← h3]
    exact (Nat.le_of_lt h1).trans (Nat.mul_le_mul_left 106 h2)
  exact_mod_cast hnat

/-- **Section 4.6 / Footnote 4 concrete completeness lower bound**:
`p ≥ 2⁻⁸ · 2⁻⁸ · (1 - 101 / 106)`. -/
theorem em128f_openingSuccessProb_ge :
    (2 : ℝ)⁻¹ ^ 8 * (2 : ℝ)⁻¹ ^ 8 * (1 - 101 / 106) ≤ em128fOpeningSuccessProb := by
  let f : Em128fCondChal → BitString 128 := fun c => packEm128fChal (embedEm128fCondChal c)
  have hdec_f (c : Em128fCondChal) :
      decodeAllChallenge em128fChalParams (f c) = some (embedEm128fCondChal c) :=
    decodeAllChallenge_packEm128fChal (embedEm128fCondChal c)
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hdec := congrArg (decodeAllChallenge em128fChalParams) heq
    rw [hdec_f c₁, hdec_f c₂] at hdec
    exact embedEm128fCondChal_injective (Option.some.inj hdec)
  have hcard_le :
      (Finset.univ.filter fun c : Em128fCondChal =>
        tOpenAccepted em128fBavcParams (embedEm128fCondChal c) = true).card ≤
      (Finset.univ.filter fun y : BitString 128 => em128fOpeningAccepted y = true).card :=
    card_filter_le_of_inj _ _ f hinj fun c hacc => by
      simp only [em128fOpeningAccepted, hdec_f c]
      exact hacc
  have hden : em128fExpectedSDenom = 2 ^ 112 := by
    rw [em128fExpectedSDenom_eq]
    change 128 ^ 16 = 2 ^ 112
    norm_num
  have hcombR := nat_to_real_opening_bound em128f_cond_tOpenAccepted_card_ge hcard_le hden
  rw [em128fOpeningSuccessProb, le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ 128 : ℝ))]
  linarith

/-- **Section 4.6 headline parameter bound**: `em128fOpeningSuccessProb > 2⁻²¹`. -/
theorem em128f_openingSuccessProb_gt : (2 : ℝ)⁻¹ ^ 21 < em128fOpeningSuccessProb := by
  have hge := em128f_openingSuccessProb_ge
  have hnum : (2 : ℝ)⁻¹ ^ 21 < (2 : ℝ)⁻¹ ^ 8 * (2 : ℝ)⁻¹ ^ 8 * (1 - 101 / 106) := by norm_num
  exact lt_of_lt_of_le hnum hge

private theorem em128fOpeningSuccessProb_le_one : em128fOpeningSuccessProb ≤ 1 := by
  rw [em128fOpeningSuccessProb, div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun y : BitString 128 => em128fOpeningAccepted y = true).card ≤
      2 ^ 128 := by
    calc (Finset.univ.filter fun y : BitString 128 => em128fOpeningAccepted y = true).card
        ≤ (Finset.univ : Finset (BitString 128)).card := Finset.card_filter_le _ _
      _ = 2 ^ 128 := by rw [Finset.card_univ, BitString.card]
  exact_mod_cast hle

/-- **Section 4.6 concrete VOLE-IHAT completeness bound**: for `FAEST-EM-128f` with `2^32` counter
trials, `(1 - p) ^ (2 ^ 32) ≤ exp (-2^11)`. -/
theorem em128f_counterExhaustion_le_exp :
    (1 - em128fOpeningSuccessProb) ^ (2 ^ 32) ≤ Real.exp (-(2 ^ 11 : ℝ)) := by
  have hp_gt := em128f_openingSuccessProb_gt
  have hp_le := em128fOpeningSuccessProb_le_one
  have hnonneg : 0 ≤ 1 - em128fOpeningSuccessProb := by linarith
  have hexp1 : 1 - em128fOpeningSuccessProb ≤ Real.exp (-em128fOpeningSuccessProb) := by
    linarith [Real.add_one_le_exp (-em128fOpeningSuccessProb)]
  calc (1 - em128fOpeningSuccessProb) ^ (2 ^ 32)
      ≤ (Real.exp (-em128fOpeningSuccessProb)) ^ (2 ^ 32) :=
        pow_le_pow_left₀ hnonneg hexp1 _
    _ = Real.exp ((2 ^ 32 : ℕ) * (-em128fOpeningSuccessProb)) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp (-(2 ^ 11 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hmul : (2 ^ 11 : ℝ) < (2 ^ 32 : ℕ) * em128fOpeningSuccessProb := by
          have : (2 ^ 11 : ℝ) = (2 ^ 32 : ℕ) * ((2 : ℝ)⁻¹ ^ 21) := by norm_num
          rw [this]
          exact mul_lt_mul_of_pos_left hp_gt (by positivity)
        linarith

end Cslib.Crypto.AnonymousToken.VoleVitH
