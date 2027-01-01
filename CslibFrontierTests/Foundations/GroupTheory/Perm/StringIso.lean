/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces
import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

/-!
# Boundary and Non-Vacuity Witnesses for `StringIso` and `AltQuotient.Interfaces`

Concrete boundary, module-usability, and falsification witnesses validating the contracts in
`CslibFrontier.Foundations.GroupTheory.Perm.StringIso` and
`CslibFrontier.Foundations.GroupTheory.Perm.AltQuotient.Interfaces`:

* Degenerate domains `Fin 0` and `Fin 1`: total behavior of `iso`, `aut`, `IsoAnswer`, and
  non-isomorphic single-letter strings.
* Nontrivial permutation coset witness on `Fin 3` (`x = ![0, 0, 1]`, `y = ![1, 0, 0]`): verifies
  a concrete isomorphism `swap 0 2`, a nontrivial automorphism `swap 0 1 ∈ aut`, exclusion of a
  non-matching permutation `1 ∉ iso`, and exact `IsoAnswer.IsCorrect` coset representation.
* Non-isomorphic strings witness on `Fin 3` (`![0, 0, 1]` vs `![0, 1, 1]`): `iso = ∅` and
  `IsoAnswer.empty` is correct.
* Window restriction with nontrivial `pointwiseStab` kernel, block-system kernel decomposition,
  and module-boundary checks for `branchSubgroup`, `combineBranches`, `IsLeftTransversal`,
  `IsBlockPartition`, and `PermutesBlocks`.
* Small-domain positive and falsification witnesses for `AltQuotientIso` and `TransitivityBound`:
  `altQuotientIso_succ` and `transitivityBound_id` alongside concrete counterexamples
  `¬ AltQuotientIso (fun _ => 2)` (`⊤ ≤ Perm (Fin 3)` surjecting onto `alternatingGroup (Fin 2)`)
  and `¬ TransitivityBound (fun _ => 0)` (the 4-cycle subgroup on `Fin 4`).

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), accompanying the source files
  lean/GraphIso/Semantics/StringIso.lean and lean/GraphIso/AltQuot/Interfaces.lean.
  Modifications (Apache-2.0 Section 4(b)): written as fresh lightweight boundary and falsification
  witnesses for `CslibFrontierTests` without heavy kernel-evaluation sweeps.
-/

namespace Cslib.GroupTheory.StringIso.Tests

open Equiv Cslib.GroupTheory.StringIso Cslib.GroupTheory.Perm.AltQuotient
open scoped Pointwise Cslib.GroupTheory.StringIso

/-! ### 1. Degenerate `n = 0` (`Fin 0`) and `n = 1` (`Fin 1`) boundary witnesses -/

example (x y : Fin 0 → ℕ) :
    iso Set.univ (1 : Perm (Fin 0)) ⊤ x y = (1 : Perm (Fin 0)) • ((⊤ : Subgroup (Perm (Fin 0))) :
      Set (Perm (Fin 0))) ∧
      IsoAnswer.IsCorrect (IsoAnswer.ofCoset (1 : Perm (Fin 0)) ⊤) Set.univ 1 ⊤ x y := by
  have hiso : iso Set.univ (1 : Perm (Fin 0)) ⊤ x y =
      (1 : Perm (Fin 0)) • ((⊤ : Subgroup (Perm (Fin 0))) : Set (Perm (Fin 0))) :=
    iso_of_isEmpty
  exact ⟨hiso, IsoAnswer.isCorrect_iff.2 (by rw [IsoAnswer.denote_ofCoset, hiso])⟩

example :
    IsoAnswer.IsCorrect (IsoAnswer.ofCoset (1 : Perm (Fin 1)) ⊤) Set.univ 1 ⊤
      (![42] : Fin 1 → ℕ) ![42] ∧
      IsoAnswer.IsCorrect (IsoAnswer.empty : IsoAnswer (Fin 1)) Set.univ 1 ⊤
        (![0] : Fin 1 → ℕ) ![1] := by
  refine ⟨IsoAnswer.isCorrect_iff.2 ?_, IsoAnswer.isCorrect_empty ?_⟩
  · rw [IsoAnswer.denote_ofCoset]
    ext g
    simp only [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_top, mem_iso, true_and, true_iff,
      matches_iff]
    intro u _
    have hg : g u = u := Subsingleton.elim _ _
    rw [hg]
  · ext g
    simp only [Set.mem_empty_iff_false, iff_false, mem_iso, not_and, matches_iff]
    intro _ hm
    have h0 := hm 0 trivial
    have hg : g 0 = 0 := Subsingleton.elim _ _
    rw [hg] at h0
    revert h0
    decide

/-! ### 2. Nontrivial permutation coset and non-isomorphic string witnesses on `Fin 3` -/

example :
    let x : Fin 3 → ℕ := ![0, 0, 1]
    let y : Fin 3 → ℕ := ![1, 0, 0]
    let τ : Perm (Fin 3) := Equiv.swap 0 2
    let s : Perm (Fin 3) := Equiv.swap 0 1
    let H : Subgroup (Perm (Fin 3)) := Subgroup.closure {s}
    τ ∈ iso Set.univ 1 ⊤ x y ∧
      (1 : Perm (Fin 3)) ∉ iso Set.univ 1 ⊤ x y ∧
      s ∈ aut (isInvariant_univ (⊤ : Subgroup (Perm (Fin 3)))) x ∧
      s ≠ 1 ∧
      IsoAnswer.IsCorrect (IsoAnswer.ofCoset τ H) Set.univ 1 ⊤ x y := by
  intro x y τ s H
  have hτ : τ ∈ iso Set.univ 1 ⊤ x y := by
    rw [mem_iso]
    refine ⟨Subgroup.mem_top _, matches_iff.2 fun u _ => ?_⟩
    fin_cases u <;> decide
  have h1 : (1 : Perm (Fin 3)) ∉ iso Set.univ 1 ⊤ x y := by
    rw [mem_iso]
    intro h
    have h0 := matches_iff.1 h.2 0 trivial
    revert h0
    decide
  have hs : s ∈ aut (isInvariant_univ (⊤ : Subgroup (Perm (Fin 3)))) x := by
    rw [mem_aut]
    refine ⟨Subgroup.mem_top _, matches_iff.2 fun u _ => ?_⟩
    fin_cases u <;> decide
  have hsne : s ≠ 1 := by
    intro h
    have h0 : s 0 = (1 : Perm (Fin 3)) 0 := congrArg (fun p => p 0) h
    revert h0
    decide
  have hHeq : H = aut (isInvariant_univ (⊤ : Subgroup (Perm (Fin 3)))) x := by
    refine le_antisymm ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 hs)) fun g hg => ?_
    have hm := matches_iff.1 ((mem_aut _).1 hg).2
    have hg2 : g 2 = 2 := by
      have h2 : x 2 = x (g 2) := hm 2 trivial
      generalize g 2 = v at h2 ⊢
      revert h2
      fin_cases v <;> decide
    have h01 : g 0 ≠ g 1 := fun h => absurd (g.injective h) (by decide)
    have h02 : g 0 ≠ 2 := fun h => absurd (g.injective (h.trans hg2.symm)) (by decide)
    have h12 : g 1 ≠ 2 := fun h => absurd (g.injective (h.trans hg2.symm)) (by decide)
    have hpair : (g 0 = 0 ∧ g 1 = 1) ∨ (g 0 = 1 ∧ g 1 = 0) := by
      generalize g 0 = a at h01 h02 ⊢
      generalize g 1 = b at h01 h12 ⊢
      revert h01 h02 h12
      fin_cases a <;> fin_cases b <;> decide
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hgid : g = 1 := Equiv.ext fun u => by
        fin_cases u
        · exact h0
        · exact h1
        · exact hg2
      exact hgid ▸ H.one_mem
    · have hgs : g = s := Equiv.ext fun u => by
        fin_cases u
        · exact h0
        · exact h1
        · exact hg2
      exact hgs ▸ Subgroup.subset_closure (Set.mem_singleton_self s)
  refine ⟨hτ, h1, hs, hsne, ?_⟩
  rw [hHeq]
  exact IsoAnswer.isCorrect_ofCoset_aut (isInvariant_univ ⊤) hτ

example :
    iso Set.univ (1 : Perm (Fin 3)) ⊤ (![0, 0, 1] : Fin 3 → ℕ) ![0, 1, 1] = ∅ ∧
      IsoAnswer.IsCorrect (IsoAnswer.empty : IsoAnswer (Fin 3)) Set.univ 1 ⊤
        (![0, 0, 1] : Fin 3 → ℕ) ![0, 1, 1] := by
  have hempty : iso Set.univ (1 : Perm (Fin 3)) ⊤ (![0, 0, 1] : Fin 3 → ℕ) ![0, 1, 1] = ∅ := by
    ext g
    simp only [Set.mem_empty_iff_false, iff_false, mem_iso, not_and]
    intro _ hm
    have hval : ∀ u : Fin 3, (![0, 1, 1] : Fin 3 → ℕ) u = 0 → u = 0 := by
      intro u
      fin_cases u <;> decide
    have h00 : g 0 = 0 := hval (g 0) (matches_iff.1 hm 0 trivial).symm
    have h10 : g 1 = 0 := hval (g 1) (matches_iff.1 hm 1 trivial).symm
    exact absurd (g.injective (h00.trans h10.symm)) (by decide)
  exact ⟨hempty, IsoAnswer.isCorrect_empty hempty⟩

/-! ### 3. Block-system, stabilizer, and downstream module-boundary checks on `Fin 4` -/

example :
    let B₀ : Set (Fin 4) := {0, 1}
    let B₁ : Set (Fin 4) := {2, 3}
    let bs : List (Set (Fin 4)) := [B₀, B₁]
    IsBlockPartition Set.univ bs ∧
      Equiv.swap (2 : Fin 4) 3 ∈ pointwiseStab ⊤ B₀ ∧
      Equiv.swap (2 : Fin 4) 3 ∈ blockKernel ⊤ bs ∧
      Equiv.swap (0 : Fin 4) 2 ∉ blockKernel ⊤ bs := by
  intro B₀ B₁ bs
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext u
    simp only [bs, seqUnion_cons, seqUnion_nil, Set.union_empty, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_univ, iff_true, B₀, B₁]
    fin_cases u <;> decide
  · intro B hB
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact ⟨0, Set.mem_insert_self 0 _⟩
    · exact ⟨2, Set.mem_insert_self 2 _⟩
  · refine List.pairwise_cons.2 ⟨fun B hB => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at hB
    subst hB
    rw [Set.disjoint_iff]
    intro u ⟨h0, h1⟩
    simp only [B₀, B₁, Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
    fin_cases u <;> revert h0 h1 <;> decide
  · rw [mem_pointwiseStab]
    refine ⟨Subgroup.mem_top _, fun u hu => ?_⟩
    simp only [B₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> decide
  · rw [mem_blockKernel]
    refine ⟨Subgroup.mem_top _, fun B hB u => ?_⟩
    simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · simp only [B₀, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases u <;> decide
    · simp only [B₁, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases u <;> decide
  · rw [mem_blockKernel]
    intro h
    have h0 := (h.2 B₀ List.mem_cons_self 0).2 (Set.mem_insert_self 0 _)
    simp only [B₀, Equiv.swap_apply_left, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    revert h0
    decide

example {Ω α : Type*} (τ : Perm Ω) (H G K : Subgroup (Perm Ω)) {W V : Set Ω} {bs : List (Set Ω)}
    (hbs : IsBlockPartition W bs) (hpb : PermutesBlocks G bs)
    {ι : Type*} {r : ι → Perm Ω} (hr : IsLeftTransversal G K r) (hK : K ≤ blockKernel G bs)
    {σ : Perm Ω} {x y : Ω → α}
    (h₁ : IsoAnswer.IsCorrect (IsoAnswer.ofCoset τ H) W σ G x y) (hV : IsInvariant G V) :
    IsoAnswer.combineBranches ([IsoAnswer.empty, IsoAnswer.ofCoset τ H] : List (IsoAnswer Ω)) =
        IsoAnswer.ofCoset τ (IsoAnswer.branchSubgroup τ [⟨τ, H⟩]) ∧
      IsoAnswer.branchSubgroup τ [⟨τ, H⟩] ≤ H ∧
      IsInvariant H V ∧
      bs.Nodup ∧
      IsInvariant G (seqUnion bs) ∧
      ((blockKernel G bs).subgroupOf G).Normal ∧
      (∀ g ∈ G, ∃! i, g ∈ r i • (K : Set (Perm Ω))) ∧
      (iso W σ G x y = ⋃ i, iso (seqUnion bs) (σ * r i) K x y ∧
        ∀ B ∈ bs, IsInvariant K B) := by
  refine ⟨?_, ?_, h₁.isInvariant_of_ofCoset hV, hbs.nodup, hpb.isInvariant_seqUnion,
    hpb.normal_blockKernel hbs, fun _ hg => hr.existsUnique_mem hg,
    iso_eq_iUnion_of_blockKernel hbs.cover hr.toIsLeftCover hK σ x y⟩
  · rw [IsoAnswer.combineBranches_cons_empty, IsoAnswer.combineBranches_cons_ofCoset,
      IsoAnswer.successes_nil]
  · rw [IsoAnswer.branchSubgroup_le_iff]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · simp only [List.mem_singleton] at hc
      subst hc
      exact le_rfl
    · simp only [List.mem_singleton] at hc
      subst hc
      rw [inv_mul_cancel]
      exact H.one_mem

/-! ### 4. Small-domain sanity and falsification witnesses for `AltQuotient` interfaces -/

/-- Positive and falsification witnesses for `AltQuotientIso`: `altQuotientIso_succ` holds, while
`⊤ ≤ Perm (Fin 3)` is preprimitive of order `6` and surjects non-injectively onto the trivial
group `alternatingGroup (Fin 2)`, refuting `AltQuotientIso (fun _ => 2)`. -/
example : AltQuotientIso (fun n => n + 1) ∧ ¬ AltQuotientIso (fun _ => 2) := by
  refine ⟨altQuotientIso_succ, fun hK => ?_⟩
  have htr : MulAction.IsPretransitive (⊤ : Subgroup (Perm (Fin 3))) (Fin 3) :=
    ⟨fun a b => ⟨⟨Equiv.swap a b, Subgroup.mem_top _⟩, Equiv.swap_apply_left a b⟩⟩
  have hprim : MulAction.IsPreprimitive (⊤ : Subgroup (Perm (Fin 3))) (Fin 3) :=
    { toIsPretransitive := htr
      isTrivialBlock_of_isBlock := fun {B} hB => by
        rw [MulAction.isBlock_iff_smul_eq_or_disjoint] at hB
        by_cases hsub : B.Subsingleton
        · exact Or.inl hsub
        · refine Or.inr (Set.eq_univ_of_forall fun z => ?_)
          rw [Set.not_subsingleton_iff] at hsub
          obtain ⟨x, hx, y, hy, hxy⟩ := hsub
          by_cases hzx : z = x
          · exact hzx ▸ hx
          · by_cases hzy : z = y
            · exact hzy ▸ hy
            · let g : (⊤ : Subgroup (Perm (Fin 3))) := ⟨Equiv.swap y z, Subgroup.mem_top _⟩
              have hx_mem : x ∈ g • B ∩ B := by
                refine ⟨⟨x, hx, ?_⟩, hx⟩
                change Equiv.swap y z x = x
                exact Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hzx)
              rcases hB g with heq | hdisj
              · rw [← heq]
                exact ⟨y, hy, Equiv.swap_apply_left y z⟩
              · exact False.elim (Set.disjoint_iff.1 hdisj hx_mem) }
  let φ : (⊤ : Subgroup (Perm (Fin 3))) →* alternatingGroup (Fin 2) := 1
  have hsurj : Function.Surjective φ := fun q => by
    refine ⟨1, ?_⟩
    have hcard : Fintype.card (alternatingGroup (Fin 2)) = 1 := by
      rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
    have : Subsingleton (alternatingGroup (Fin 2)) :=
      Fintype.card_le_one_iff_subsingleton.1 hcard.le
    exact Subsingleton.elim _ _
  have hinj := hK.injective_of_surjective (Fin 3) ⊤ hprim (Fin 2) φ hsurj (by decide)
  have hswap : (⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_top _⟩ :
      (⊤ : Subgroup (Perm (Fin 3)))) = 1 := hinj rfl
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = (1 : Perm (Fin 3)) 0 :=
    congrArg (fun p : (⊤ : Subgroup (Perm (Fin 3))) => (p : Perm (Fin 3)) 0) hswap
  revert h0
  decide

/-- Positive and falsification witnesses for `TransitivityBound`: `transitivityBound_id` holds,
while the 4-cycle subgroup of `Perm (Fin 4)` is 1-transitive and does not contain
`alternatingGroup (Fin 4)`, refuting `TransitivityBound (fun _ => 0)`. -/
example : TransitivityBound id ∧ ¬ TransitivityBound (fun _ => 0) := by
  refine ⟨transitivityBound_id, fun hT => ?_⟩
  let c : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  let G : Subgroup (Perm (Fin 4)) := Subgroup.zpowers c
  have htrans : MulAction.IsMultiplyPretransitive G (Fin 4) 1 := by
    refine ⟨fun x y => ?_⟩
    have hx : ∀ u : Fin 4, ∃ k : ℤ, (c ^ k) 0 = u := fun u => by
      fin_cases u
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    obtain ⟨k₁, hk₁⟩ := hx (x 0)
    obtain ⟨k₂, hk₂⟩ := hx (y 0)
    refine ⟨⟨c ^ (k₂ - k₁), Subgroup.mem_zpowers_iff.2 ⟨k₂ - k₁, rfl⟩⟩, ?_⟩
    ext i
    fin_cases i
    simp only [smul_apply, Subgroup.smul_def, Perm.smul_def]
    change ((c ^ (k₂ - k₁)) (x 0) : ℕ) = (y 0 : ℕ)
    apply congrArg Fin.val
    rw [← hk₁, zpow_sub, Perm.mul_apply,
      show (c ^ k₁)⁻¹ ((c ^ k₁) 0) = 0 from Equiv.symm_apply_apply (c ^ k₁) 0, hk₂]
  have hnotA : ¬ alternatingGroup (Fin 4) ≤ G := by
    intro hle
    have hcardG : Nat.card G ≤ 4 := by
      have hpow : c ^ 4 = 1 := by decide
      have hdvd : orderOf c ∣ 4 := orderOf_dvd_of_pow_eq_one hpow
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by decide) hdvd
    have hcardA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
      decide
    have hcard_le : Nat.card (alternatingGroup (Fin 4)) ≤ Nat.card G :=
      Subgroup.card_le_of_le hle
    omega
  have h1le0 := hT.le_bound (Fin 4) G 1 (by decide) htrans hnotA
  omega

end Cslib.GroupTheory.StringIso.Tests
