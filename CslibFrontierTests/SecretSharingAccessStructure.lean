/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Designs
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Privacy
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.SingletonView
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.TwoOutOfN
import Mathlib.Tactic.NormNum
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.AllOutOfR
import CslibFrontier.Crypto.Protocols.SecretSharing.ImperfectRandomness.FieldOps

/-!
# Tests for General Access-Structure Secret Sharing and Distribution Designs

Concrete, non-vacuous checks exercising:
1. Monotone access structures (`AccessStructure`), duals, `IsNontrivial`, `inter`, `union`,
   minimal coalitions, and a non-monotone counterexample.
2. Shamir `(2, 3)` and `(3, 4)` instances over `ZMod 5` (`shamirUniformAccessScheme`,
   `shamirPaddedAccessScheme`), including concrete reconstruction, `PerfectlyCorrect`, `shareDist`,
   `SourceClass.map`/`flat`, `restrictSecret`, `mapShare`, `relabelParty`, uniform unauthorized
   views, vanishing mutual information, posterior privacy, zero conditional entropy on authorized
   sets, and upstream `Cslib.Crypto.Protocols.SecretSharing.Scheme` bridges.
3. Distribution-design composition (`ThresholdDesign.toTwoTwo`, `shamirToTwoTwo`,
   `DistributionDesign.comp`) from `(2, 3)` and `(3, 4)` Shamir schemes to `(2, 2)`, plus
   non-existence of `(2, 3, 2, 2)`, `(3, 3, 2, 2)`, `(4, 4, 2, 2)`, and `(3, 5, 2, 2)` designs.
4. Additive `3`-out-of-`3` secret sharing over `ZMod 4`, a finite `ZMod 3` `2`-out-of-`2`
   source-dependent scheme (`taggedPadScheme`) whose unauthorized marginal views genuinely vary
   with the chosen source `q`, `δ`-statistical privacy under design composition, and a leaky
   counterexample with positive mutual information.
-/

namespace CslibFrontierTests.SecretSharingAccessStructure

open Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Monotone access structures and non-monotone counterexample -/

def graphAccess3 : AccessStructure (Fin 3) :=
  AccessStructure.ofSets {{0, 1}, {1, 2}}

example : graphAccess3.authorized {0, 1} := ⟨{0, 1}, by simp, Finset.Subset.rfl⟩
example : graphAccess3.authorized {0, 1, 2} := ⟨{0, 1}, by simp, by decide⟩
example : ¬ graphAccess3.authorized {0, 2} := by
  rintro ⟨b, (rfl | rfl), hsub⟩ <;> revert hsub <;> decide
example : ¬ graphAccess3.authorized {1} := by
  rintro ⟨b, (rfl | rfl), hsub⟩ <;> revert hsub <;> decide

example : graphAccess3.IsMinimalAuthorized {0, 1} := by
  refine ⟨⟨{0, 1}, by simp, Finset.Subset.rfl⟩, fun t ht ⟨b, hb, hbs⟩ => ?_⟩
  rcases hb with rfl | rfl
  · have hlt := Finset.card_lt_card ht
    have hle := Finset.card_le_card hbs
    omega
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := ht.1 (hbs (by decide))
    revert h2; decide

example : ¬ graphAccess3.IsMinimalAuthorized {0, 1, 2} := by
  intro ⟨_, hmin⟩
  exact hmin {0, 1} (by decide) ⟨{0, 1}, by simp, Finset.Subset.rfl⟩

example : (AccessStructure.threshold (Fin 3) 2).dual = AccessStructure.threshold (Fin 3) 2 := by
  ext s
  rw [AccessStructure.dual_authorized_iff, AccessStructure.threshold_authorized_iff,
    AccessStructure.threshold_authorized_iff, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_univ, Fintype.card_fin]
  omega

example : (AccessStructure.threshold (Fin 4) 2).dual = AccessStructure.threshold (Fin 4) 3 := by
  ext s
  rw [AccessStructure.dual_authorized_iff, AccessStructure.threshold_authorized_iff,
    AccessStructure.threshold_authorized_iff, Finset.card_sdiff_of_subset (Finset.subset_univ s),
    Finset.card_univ, Fintype.card_fin]
  omega

example : ¬ Monotone (fun s : Finset (Fin 3) => s.card = 2) := by
  intro hm
  have h12 : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1, 2} := by decide
  have h : ({0, 1, 2} : Finset (Fin 3)).card = 2 := hm h12 (by decide)
  revert h; decide

example : graphAccess3.IsNontrivial := by
  refine ⟨?_, ⟨{0, 1}, by simp, by decide⟩⟩
  rintro ⟨b, (rfl | rfl), hsub⟩ <;> revert hsub <;> decide

example :
    ((AccessStructure.threshold (Fin 3) 2).inter (AccessStructure.ofSets {{0, 1}})).authorized
      {0, 1, 2} :=
  ⟨by decide, ⟨{0, 1}, by simp, by decide⟩⟩

example :
    ¬ ((AccessStructure.threshold (Fin 3) 2).inter (AccessStructure.ofSets {{0, 1}})).authorized
      {0, 2} := by
  rintro ⟨_, b, hb, hsub⟩
  rw [Set.mem_singleton_iff.mp hb] at hsub
  revert hsub; decide

example :
    ((AccessStructure.threshold (Fin 3) 2).union (AccessStructure.ofSets {{2}})).authorized
      {2} :=
  Or.inr ⟨{2}, by simp, Finset.Subset.rfl⟩

example :
    ¬ ((AccessStructure.threshold (Fin 3) 2).union (AccessStructure.ofSets {{2}})).authorized
      {0} := by
  rintro (h | ⟨b, hb, hsub⟩)
  · revert h; decide
  · rw [Set.mem_singleton_iff.mp hb] at hsub
    revert hsub; decide

/-! ### 2. Shamir instances, mutual information, and upstream bridges -/

def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

def params4 : Params (ZMod 5) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

def r3 : Randomness params3 := ![2]
def r4 : Randomness params4 := ![1, 3]

noncomputable def priorZMod5 : PMF (ZMod 5) :=
  (coin ⟨1 / 4, by norm_num⟩).map fun b => if b then (1 : ZMod 5) else 0

example :
    (shamirUniformAccessScheme params3).reconstruct {0, 1}
      ((shamirUniformAccessScheme params3).view {0, 1} r3 3) = (3 : ZMod 5) :=
  (shamirUniformAccessScheme params3).reconstruct_view_eq_secret r3 3 (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide)

example :
    (shamirUniformAccessScheme params3).viewDist
        (uniformOfFintype (Randomness params3)) {0} 3 =
      uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 5) :=
  shamirUniform_viewDist_eq params3 (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) 3

example :
    mutualInfo (jointSecretView (uniformOfFintype (Randomness params3))
      (shamirUniformAccessScheme params3).share {0} priorZMod5) = 0 :=
  shamirUniform_mutualInfo_eq_zero params3 (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) priorZMod5

example :
    conditionalEntropy ((jointSecretView (uniformOfFintype (Randomness params3))
      (shamirUniformAccessScheme params3).share {0, 1} priorZMod5).map Prod.swap) = 0 :=
  (shamirUniformAccessScheme params3).conditionalEntropy_secret_given_view_eq_zero _ (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) priorZMod5

example :
    mutualInfo (jointSecretView (uniformOfFintype (Randomness params3))
      (shamirUniformAccessScheme params3).share {0, 1} priorZMod5) =
      entropy priorZMod5 :=
  (shamirUniformAccessScheme params3).mutualInfo_authorized_eq_entropy _ (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) priorZMod5

example (v : (({0} : Finset (Fin 3)) → ZMod 5))
    (hv : v ∈ (priorZMod5.bind ((shamirUniformAccessScheme params3).viewDist
      (uniformOfFintype (Randomness params3)) {0})).support) :
    (shamirUniformAccessScheme params3).posteriorSecretDist
      (uniformOfFintype (Randomness params3)) {0} priorZMod5 v hv = priorZMod5 :=
  (shamirUniformAccessScheme params3).perfectlyPrivate _ (Set.mem_singleton_self _) {0} (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) priorZMod5 v hv

example :
    ((AccessScheme.ofCslibScheme (Shamir.scheme params3)).toCslibScheme
      (Set.mem_singleton_self _)).gen = uniformOfFintype (Randomness params3) :=
  rfl

example :
    PerfectlyCorrect (shamirUniformAccessScheme params3).access
      (shamirUniformAccessScheme params3).share
      (shamirUniformAccessScheme params3).reconstruct :=
  (shamirUniformAccessScheme params3).perfectlyCorrect

example :
    ((shamirUniformAccessScheme params3).shareDist
      (uniformOfFintype (Randomness params3)) 3).map (fun v (i : ({0} : Finset (Fin 3))) =>
        v i.val) = uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 5) := by
  rw [AccessScheme.shareDist, PMF.map_comp]
  exact shamirUniform_viewDist_eq params3 (by
    simp only [shamirUniformAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide) 3

example :
    uniformOfFintype (Randomness params3) ∈ SourceClass.flat (Randomness params3) :=
  ⟨Finset.univ, Finset.univ_nonempty, by
    ext x
    simp [uniformOfFintype_apply, uniformOfFinset_apply]⟩

noncomputable def shamirBoolScheme :=
  (shamirUniformAccessScheme params3).restrictSecret
    (fun b => if b then (1 : ZMod 5) else 0) (fun z => decide (z = 1))
    (fun b => by cases b <;> decide)

example :
    shamirBoolScheme.reconstruct {0, 1} (shamirBoolScheme.view {0, 1} r3 true) = true :=
  shamirBoolScheme.reconstruct_view_eq_secret r3 true (by
    simp only [shamirBoolScheme, AccessScheme.restrictSecret, shamirUniformAccessScheme_access,
      shamirAccessStructure, AccessStructure.threshold_authorized_iff]
    decide)

noncomputable def shamirShiftedShareScheme :=
  (shamirUniformAccessScheme params3).mapShare (fun i => Equiv.addRight (i.val : ZMod 5))

example :
    shamirShiftedShareScheme.reconstruct {0, 1}
      (shamirShiftedShareScheme.view {0, 1} r3 3) = (3 : ZMod 5) :=
  shamirShiftedShareScheme.reconstruct_view_eq_secret r3 3 (by
    simp only [shamirShiftedShareScheme, AccessScheme.mapShare, shamirUniformAccessScheme_access,
      shamirAccessStructure, AccessStructure.threshold_authorized_iff]
    decide)

noncomputable def shamirSwappedPartyScheme :=
  (shamirUniformAccessScheme params3).relabelParty (Equiv.swap (0 : Fin 3) 2)

example :
    shamirSwappedPartyScheme.access.authorized {0, 1} := by
  simp only [shamirSwappedPartyScheme, AccessScheme.relabelParty, shamirUniformAccessScheme_access,
    shamirAccessStructure, AccessStructure.threshold_authorized_iff, Finset.card_map]
  decide

/-! ### 3. Shamir with auxiliary-key padding (unused `Aux` component) -/

noncomputable def paddedSourceFalse : PMF (Randomness params3 × Bool) :=
  (uniformOfFintype (Randomness params3)).map (·, false)

noncomputable def paddedSourceBiased : PMF (Randomness params3 × Bool) :=
  (uniformOfFintype (Randomness params3)).bind fun r =>
    (coin ⟨1 / 4, by norm_num⟩).map (r, ·)

theorem paddedSourceFalse_mem : paddedSourceFalse ∈ shamirPaddedSources params3 Bool := by
  have hfst : paddedSourceFalse.map Prod.fst = uniformOfFintype (Randomness params3) := by
    simp only [paddedSourceFalse, PMF.map_comp]
    exact PMF.map_id _
  change paddedSourceFalse.map Prod.fst ∈ SourceClass.translationInvariant (Randomness params3)
  rw [hfst]
  exact SourceClass.uniformOfFintype_mem_translationInvariant (Randomness params3)

theorem paddedSourceBiased_mem : paddedSourceBiased ∈ shamirPaddedSources params3 Bool :=
  bind_mem_shamirPaddedSources
    (SourceClass.uniformOfFintype_mem_translationInvariant (Randomness params3)) _

example :
    uniformOfFintype (Randomness params3) ∈
      SourceClass.map Prod.fst (shamirPaddedSources params3 Bool) :=
  ⟨paddedSourceBiased, paddedSourceBiased_mem, by
    simpa only [paddedSourceBiased] using map_fst_bind_pair _ _⟩

theorem paddedSourceFalse_ne_paddedSourceBiased : paddedSourceFalse ≠ paddedSourceBiased := by
  intro h
  have hnot : (r3, true) ∉ paddedSourceFalse.support := by
    simp [paddedSourceFalse, PMF.support_map]
  have hin : (r3, true) ∈ paddedSourceBiased.support := by
    simp only [paddedSourceBiased, PMF.support_bind, Set.mem_iUnion, PMF.support_map,
      Set.mem_image, mem_support_uniformOfFintype]
    have hcoin : true ∈ (coin ⟨1 / 4, by norm_num⟩).support := by
      rw [PMF.mem_support_iff, coin_apply]
      norm_num
    exact ⟨r3, trivial, true, hcoin, rfl⟩
  rw [h] at hnot
  exact hnot hin

example :
    (shamirPaddedAccessScheme params3 Bool).reconstruct {0, 2}
      ((shamirPaddedAccessScheme params3 Bool).view {0, 2} (r3, true) 3) = (3 : ZMod 5) :=
  (shamirPaddedAccessScheme params3 Bool).reconstruct_view_eq_secret (r3, true) 3 (by
    simp only [shamirPaddedAccessScheme_access, shamirAccessStructure,
      AccessStructure.threshold_authorized_iff]
    decide)

example :
    (shamirPaddedAccessScheme params3 Bool).viewDist paddedSourceBiased {2} 1 =
      (shamirPaddedAccessScheme params3 Bool).viewDist paddedSourceBiased {2} 4 :=
  (shamirPaddedAccessScheme params3 Bool).viewDist_eq_of_not_authorized
    paddedSourceBiased_mem (by
      simp only [shamirPaddedAccessScheme_access, shamirAccessStructure,
        AccessStructure.threshold_authorized_iff]
      decide) 1 4

/-! ### 4. ACOR22 distribution-design composition and non-existence -/

noncomputable def shamir3ToTwoTwo := shamirToTwoTwo params3 (by decide)
noncomputable def shamir4ToTwoTwo := shamirToTwoTwo params4 (by decide)

example :
    shamir4ToTwoTwo.reconstruct {0, 1}
      (shamir4ToTwoTwo.view {0, 1} r4 4) = (4 : ZMod 5) :=
  shamir4ToTwoTwo.reconstruct_view_eq_secret r4 4 (by
    simp only [shamir4ToTwoTwo, shamirToTwoTwo_access, AccessStructure.threshold_authorized_iff]
    decide)

example : ¬ shamir4ToTwoTwo.access.authorized {0} := by
  simp only [shamir4ToTwoTwo, shamirToTwoTwo_access, AccessStructure.threshold_authorized_iff]
  decide

example : ¬ shamir4ToTwoTwo.access.authorized {1} := by
  simp only [shamir4ToTwoTwo, shamirToTwoTwo_access, AccessStructure.threshold_authorized_iff]
  decide

example :
    shamir4ToTwoTwo.viewDist (uniformOfFintype (Randomness params4)) {0} 1 =
      shamir4ToTwoTwo.viewDist (uniformOfFintype (Randomness params4)) {0} 4 :=
  shamir4ToTwoTwo.viewDist_eq_of_not_authorized
    (SourceClass.uniformOfFintype_mem_translationInvariant _) (by
      simp only [shamir4ToTwoTwo, shamirToTwoTwo_access, AccessStructure.threshold_authorized_iff]
      decide) 1 4

example :
    mutualInfo (jointSecretView (uniformOfFintype (Randomness params4))
      shamir4ToTwoTwo.share {0} priorZMod5) = 0 :=
  shamir4ToTwoTwo.mutualInfo_view_eq_zero
    (SourceClass.uniformOfFintype_mem_translationInvariant _) (by
      simp only [shamir4ToTwoTwo, shamirToTwoTwo_access, AccessStructure.threshold_authorized_iff]
      decide) priorZMod5

example :
    (DistributionDesign.comp (ThresholdDesign.toTwoTwo (n' := 4) (by decide) (by decide))
      (DistributionDesign.id (AccessStructure.threshold (Fin 4) 3))).assign 0 = {0, 1} := by
  ext i
  fin_cases i <;> decide

example : ¬ Nonempty (ThresholdDesign 2 3 2 2) :=
  not_nonempty_iff.mpr not_exists_design_2_3_2_2

example : ¬ Nonempty (ThresholdDesign 3 3 2 2) :=
  not_nonempty_iff.mpr (not_exists_design_r_r_2_2 (by decide))

example : ¬ Nonempty (ThresholdDesign 4 4 2 2) :=
  not_nonempty_iff.mpr (not_exists_design_r_r_2_2 (by decide))

example : ¬ Nonempty (ThresholdDesign 3 5 2 2) :=
  not_nonempty_iff.mpr (no_thresholdDesign_two_two (by decide) (by decide) (by decide))

/-! ### 5. Additive sharing over `ZMod 4` and non-uniform source-dependent marginals -/

example : (fun j : Fin 3 => additiveShare (![1, 2] : Fin 2 → ZMod 4) 3 j) = ![1, 2, 0] := by
  ext j
  fin_cases j <;> decide

example :
    (additiveUniformAccessScheme 2 (ZMod 4)).reconstruct Finset.univ
      ((additiveUniformAccessScheme 2 (ZMod 4)).view Finset.univ ![1, 2] 3) = (3 : ZMod 4) :=
  (additiveUniformAccessScheme 2 (ZMod 4)).reconstruct_view_eq_secret ![1, 2] 3 (by
    simp only [additiveUniformAccessScheme_access, additiveAccessStructure_authorized_iff])

example :
    (additiveUniformAccessScheme 2 (ZMod 4)).viewDist (uniformOfFintype (Fin 2 → ZMod 4))
        {0, 2} 1 =
      uniformOfFintype (({0, 2} : Finset (Fin 3)) → ZMod 4) :=
  additiveUniform_viewDist_eq 2 (ZMod 4) (by
    simp only [additiveAccessStructure_authorized_iff]
    decide) 1

noncomputable def additive3ToTwoTwo := additiveToTwoTwo 2 (ZMod 4) (by decide)

example :
    additive3ToTwoTwo.reconstruct {0, 1}
      (additive3ToTwoTwo.view {0, 1} ![1, 2] 3) = (3 : ZMod 4) :=
  additive3ToTwoTwo.reconstruct_view_eq_secret ![1, 2] 3 (by
    simp only [additive3ToTwoTwo, additiveToTwoTwo_access,
      AccessStructure.threshold_authorized_iff]
    decide)

/-- A concrete finite 2-out-of-2 source-dependent scheme over `ZMod 3` where party `0`'s
unauthorized view distribution genuinely depends on which source `P ∈ sources` is chosen, while
remaining independent of the secret for every `P ∈ sources`. -/
def taggedPadShare (k : Bool × ZMod 3) (m : ZMod 3) : Fin 2 → ZMod 3 ⊕ ZMod 3
  | 0 => if k.1 then .inr k.2 else .inl k.2
  | 1 => .inl (m - k.2)

def taggedPadReconstruct (s : Finset (Fin 2)) (v : (i : s) → ZMod 3 ⊕ ZMod 3) : ZMod 3 :=
  if hs : (0 : Fin 2) ∈ s ∧ (1 : Fin 2) ∈ s then
    Sum.elim id id (v ⟨0, hs.1⟩) + Sum.elim id id (v ⟨1, hs.2⟩)
  else 0

noncomputable def taggedPadSource (q : PMF Bool) : PMF (Bool × ZMod 3) :=
  q.bind fun b => (uniformOfFintype (ZMod 3)).map (b, ·)

noncomputable def taggedPadScheme :
    AccessScheme (ZMod 3) (Bool × ZMod 3) (Fin 2) (fun _ => ZMod 3 ⊕ ZMod 3) where
  access := AccessStructure.threshold (Fin 2) 2
  sources := { P | ∃ q : PMF Bool, P = taggedPadSource q }
  share := taggedPadShare
  reconstruct := taggedPadReconstruct
  correct k m s hs := by
    have hcard := s.card_le_univ
    rw [Fintype.card_fin] at hcard
    have hs2 : 2 ≤ s.card := by simpa only [AccessStructure.threshold_authorized_iff] using hs
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by rw [Fintype.card_fin]; omega)
    have h01 : (0 : Fin 2) ∈ s ∧ (1 : Fin 2) ∈ s := by rw [hs_univ]; exact ⟨by simp, by simp⟩
    simp only [taggedPadReconstruct, h01, taggedPadShare]
    cases k.1 <;> simp [add_sub_cancel]
  view_indist P hP s hs m₀ m₁ := by
    obtain ⟨q, rfl⟩ := hP
    have hlt : s.card < 2 := by simpa using hs
    have hsub : s = ∅ ∨ s = {0} ∨ s = {1} := by
      have : s.card = 0 ∨ s.card = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rcases hsub with rfl | rfl | rfl
    · have hfun (m : ZMod 3) :
          (fun k (i : (∅ : Finset (Fin 2))) => taggedPadShare k m i.val) =
            fun _ i => (Finset.notMem_empty i.val i.property).elim := by
        ext k i; exact (Finset.notMem_empty i.val i.property).elim
      simp only [AccessStructure.viewDistOf, hfun]
    · have hfun (m : ZMod 3) :
          (fun k (i : ({0} : Finset (Fin 2))) => taggedPadShare k m i.val) =
            fun k _ => if k.1 then .inr k.2 else .inl k.2 := by
        ext k i
        have hi : i.val = 0 := Finset.mem_singleton.mp i.property
        simp [hi, taggedPadShare]
      simp only [AccessStructure.viewDistOf, hfun]
    · have hfun (m : ZMod 3) :
          AccessStructure.viewDistOf (taggedPadSource q) taggedPadShare {1} m =
            (uniformOfFintype (ZMod 3)).map fun x _ => .inl x := by
        simp only [AccessStructure.viewDistOf, taggedPadSource, PMF.map_bind, PMF.map_comp]
        have hinner : ∀ b : Bool,
            (uniformOfFintype (ZMod 3)).map (fun k (i : ({1} : Finset (Fin 2))) =>
              taggedPadShare (b, k) m i.val) =
              (uniformOfFintype (ZMod 3)).map fun x _ => .inl x := by
          intro b
          have hcomp :
              (fun k (i : ({1} : Finset (Fin 2))) => taggedPadShare (b, k) m i.val) =
                (fun x (_ : ({1} : Finset (Fin 2))) => Sum.inl x) ∘
                  (fun k => m - k) := by
            ext k i
            have hi : i.val = 1 := Finset.mem_singleton.mp i.property
            simp [hi, taggedPadShare]
          rw [hcomp, ← PMF.map_comp]
          rw [uniformOfFintype_map_sub_left m]
        simp_rw [Function.comp_def] at hinner ⊢
        have hbind :
            (q.bind fun b => (uniformOfFintype (ZMod 3)).map
              (fun x (i : ({1} : Finset (Fin 2))) => taggedPadShare (b, x) m i.val)) =
              q.bind fun _ => (uniformOfFintype (ZMod 3)).map fun x _ => .inl x :=
          congrArg q.bind (funext hinner)
        exact hbind.trans (PMF.bind_const q _)
      rw [hfun m₀, hfun m₁]

example :
    taggedPadScheme.viewDist (taggedPadSource (PMF.pure false)) {0} 0 ≠
      taggedPadScheme.viewDist (taggedPadSource (PMF.pure true)) {0} 0 := by
  intro h
  let v : (({0} : Finset (Fin 2)) → ZMod 3 ⊕ ZMod 3) := fun _ => .inl 0
  have hin :
      v ∈ (taggedPadScheme.viewDist (taggedPadSource (PMF.pure false)) {0} 0).support := by
    simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, taggedPadSource, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, PMF.support_map, Set.mem_image,
      mem_support_uniformOfFintype, true_and]
    refine ⟨0, ?_⟩
    ext i
    have hi : i.val = 0 := Finset.mem_singleton.mp i.property
    simp [v, taggedPadScheme, taggedPadShare, hi]
  have hnot :
      v ∉ (taggedPadScheme.viewDist (taggedPadSource (PMF.pure true)) {0} 0).support := by
    simp only [AccessScheme.viewDist, AccessStructure.viewDistOf, taggedPadSource, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, PMF.support_map, Set.mem_image,
      mem_support_uniformOfFintype, true_and, not_exists]
    intro k hk
    have hk0 := congrFun hk ⟨0, Finset.mem_singleton_self 0⟩
    simp [v, taggedPadScheme, taggedPadShare] at hk0
  rw [h] at hin
  exact hnot hin

/-! ### 6. Statistical `δ`-privacy and leaky negative counterexample -/

example :
    let d := ThresholdDesignOn.toTwoTwo (Fin 3) (t' := 2) (by decide) (by decide)
    StatisticallyPrivate (AccessStructure.threshold (Fin 2) 2)
      (shamirAccessScheme params3).sources
      (fun k secret (i : Fin 2) (j : d.assign i) =>
        (shamirAccessScheme params3).share k secret j.val)
      (1 / 4 : NNReal) :=
  StatisticallyPrivate.composeDesign
    (ThresholdDesignOn.toTwoTwo (Fin 3) (t' := 2) (by decide) (by decide))
    ((shamirAccessScheme params3).statisticallyPrivate (1 / 4 : NNReal))

def leakyShare (k : ZMod 3) (m : ZMod 3) : Fin 2 → ZMod 3
  | 0 => k
  | 1 => m

private theorem leakyView_zero :
    AccessStructure.viewDistOf (uniformOfFintype (ZMod 3)) leakyShare {1} 0
      (fun _ => (0 : ZMod 3)) = 1 := by
  simp only [AccessStructure.viewDistOf, PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.univ)]
  · have hsum : ∀ a : ZMod 3, (fun _ : ({1} : Finset (Fin 2)) => (0 : ZMod 3)) =
        fun i => leakyShare a 0 i.val := by
      intro a; ext i
      have hi : i.val = 1 := Finset.mem_singleton.mp i.property
      simp [hi, leakyShare]
    rw [Finset.sum_congr (g := fun a => (uniformOfFintype (ZMod 3)) a) rfl
      fun a _ => by simp only [hsum a, ↓reduceIte]]
    simpa using (uniformOfFintype (ZMod 3)).tsum_coe
  · intro a ha; exact absurd (Finset.mem_univ a) ha

private theorem leakyView_one :
    AccessStructure.viewDistOf (uniformOfFintype (ZMod 3)) leakyShare {1} 1
      (fun _ => (0 : ZMod 3)) = 0 := by
  simp only [AccessStructure.viewDistOf, PMF.map_apply]
  rw [tsum_eq_zero_iff]
  intro a
  have hne : (fun _ : ({1} : Finset (Fin 2)) => (0 : ZMod 3)) ≠
      fun i => leakyShare a 1 i.val := by
    intro heq
    have := congrFun heq ⟨1, Finset.mem_singleton_self 1⟩
    simp [leakyShare] at this
  simp only [hne, ↓reduceIte]

example :
    ¬ ViewIndist (AccessStructure.threshold (Fin 2) 2)
      {uniformOfFintype (ZMod 3)} leakyShare := by
  intro h
  have h1 := h (uniformOfFintype (ZMod 3)) (Set.mem_singleton_self _) {1} (by decide) 0 1
  have h0 := congrArg (fun p => p (fun _ => (0 : ZMod 3))) h1
  rw [leakyView_zero, leakyView_one] at h0
  exact one_ne_zero h0

example :
    0 < mutualInfo (jointSecretView (uniformOfFintype (ZMod 3)) leakyShare {1}
      (uniformOfFintype (ZMod 3))) := by
  by_contra hle
  have h0 : mutualInfo (jointSecretView (uniformOfFintype (ZMod 3)) leakyShare {1}
      (uniformOfFintype (ZMod 3))) = 0 :=
    le_antisymm (not_lt.mp hle) (mutualInfo_nonneg _)
  have hind := (mutualInfo_eq_zero_iff _).mp h0
  rw [map_fst_jointSecretView _ leakyShare] at hind
  have h00 := congrArg (fun p => p (0, fun _ => (0 : ZMod 3))) hind
  have h10 := congrArg (fun p => p (1, fun _ => (0 : ZMod 3))) hind
  change ((uniformOfFintype (ZMod 3)).bind fun a =>
      (AccessStructure.viewDistOf (uniformOfFintype (ZMod 3)) leakyShare {1} a).bind fun b =>
        PMF.pure (a, b)) (0, fun _ => (0 : ZMod 3)) =
    ((uniformOfFintype (ZMod 3)).bind fun a =>
      ((jointSecretView (uniformOfFintype (ZMod 3)) leakyShare {1}
        (uniformOfFintype (ZMod 3))).map Prod.snd).bind fun b => PMF.pure (a, b))
      (0, fun _ => (0 : ZMod 3)) at h00
  change ((uniformOfFintype (ZMod 3)).bind fun a =>
      (AccessStructure.viewDistOf (uniformOfFintype (ZMod 3)) leakyShare {1} a).bind fun b =>
        PMF.pure (a, b)) (1, fun _ => (0 : ZMod 3)) =
    ((uniformOfFintype (ZMod 3)).bind fun a =>
      ((jointSecretView (uniformOfFintype (ZMod 3)) leakyShare {1}
        (uniformOfFintype (ZMod 3))).map Prod.snd).bind fun b => PMF.pure (a, b))
      (1, fun _ => (0 : ZMod 3)) at h10
  rw [bind_pair_apply, bind_pair_apply] at h00 h10
  have heq : (uniformOfFintype (ZMod 3) 0) = (uniformOfFintype (ZMod 3) 1) := by
    simp [uniformOfFintype_apply]
  have hne : (uniformOfFintype (ZMod 3) 0) ≠ 0 := by simp [uniformOfFintype_apply]
  have hview := (ENNReal.mul_right_inj hne (PMF.apply_ne_top _ _)).mp
    (h00.trans ((heq ▸ h10).symm))
  rw [leakyView_zero, leakyView_one] at hview
  exact one_ne_zero hview

end CslibFrontierTests.SecretSharingAccessStructure

/-! ### Two-party source boundaries -/

section

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
open scoped Cslib.Probability.PMF

namespace CslibFrontierTests.ImperfectRandomness

private abbrev V4 := GaloisField 2 2
noncomputable local instance : Fintype V4 := Fintype.ofFinite _
noncomputable local instance : DecidableEq V4 := Classical.decEq _

private theorem card_v4 : Fintype.card V4 = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  norm_num

example : (keys (∅ : Finset V4)).card = 8 := by
  classical
  rw [card_keys, Finset.card_empty, card_v4]

example : (keys (Finset.univ : Finset V4)).card = 4 := by
  classical
  rw [card_keys, Finset.card_univ, card_v4]

/-- The two-element field cannot supply the required third slope. -/
example : ¬∃ α : ZMod 2, α ≠ 0 ∧ α ≠ 1 := by decide

-- With no parties, even a vacuous singleton hypothesis yields the same empty view.
example :
    AccessStructure.viewDistOf (PMF.pure ()) (fun (_ : Unit) (m : Bool) (_ : Fin 0) => m)
        ∅ false =
      AccessStructure.viewDistOf (PMF.pure ()) (fun (_ : Unit) (m : Bool) (_ : Fin 0) => m)
        ∅ true :=
  AccessStructure.viewDistOf_eq_of_card_le_one _ _ _ (by decide) _ _ fun j _ => Fin.elim0 j

-- Party true sees the secret, but the singleton coalition at false has a different share type.
private def dependentShare (_ : Unit) (m : Bool) : (j : Bool) → (if j then Bool else Unit) :=
  fun j => match j with
  | false => ()
  | true => m

example :
    AccessStructure.viewDistOf (PMF.pure ()) dependentShare {false} false =
      AccessStructure.viewDistOf (PMF.pure ()) dependentShare {false} true := by
  apply AccessStructure.viewDistOf_eq_of_card_le_one _ _ _ (by decide)
  intro j hj
  obtain rfl : j = false := Finset.mem_singleton.mp hj
  rfl

-- Concrete executable evaluation of `shareCircuit` and `reconstructCircuit` over `ZMod 5`
-- (`α = 2`, secret `m = 3`, index `i = 4`, plus non-trivial inverse `α = 3`, `m = 3`, `i = 1`).
example :
    let I := Cslib.Circuits.arithInterpretation (ZMod 5)
    let sc (br : Option Branch) := (shareCircuit (2 : ZMod 5) br).eval I ![3, 4]
    let rc (t₁ t₂ : Bool) (x y : ZMod 5) := (reconstructCircuit (2 : ZMod 5) t₁ t₂).eval I ![x, y] 0
    (sc (some .central) 0 = 2 ∧ sc (some .central) 1 = 1) ∧
    (sc (some .left) 0 = 2 ∧ sc (some .left) 1 = 4 ∧ rc false true 2 4 = 3) ∧
    (sc (some .right) 0 = 4 ∧ sc (some .right) 1 = 1 ∧ rc true false 4 1 = 3) ∧
    (sc none 0 = 2 ∧ sc none 1 = 1) ∧
    rc true true 4 1 = 0 ∧
    ((shareCircuit (3 : ZMod 5) (some .central)).eval I ![3, 1] 0 = 4 ∧
     (shareCircuit (3 : ZMod 5) (some .central)).eval I ![3, 1] 1 = 1) := by
  decide

example :
    let I := Cslib.Circuits.arithInterpretation (ZMod 5)
    (reconstructCircuit (2 : ZMod 5) false false).eval I ![2, 1] 0 = 3 ∧
      (reconstructCircuit (3 : ZMod 5) false false).eval I ![4, 1] 0 = 3 := by
  have h2 : ((2 : ZMod 5) - 1)⁻¹ = 1 := by
    rw [show (2 : ZMod 5) - 1 = 1 by decide, inv_one]
  have h3 : ((3 : ZMod 5) - 1)⁻¹ = 3 := by
    rw [show (3 : ZMod 5) - 1 = 2 by decide]
    exact inv_eq_of_mul_eq_one_right (by decide)
  dsimp only [reconstructCircuit]
  rw [h2, h3]
  decide

-- Unified literal-bit Theorem 1.1 instance at `b = 2`: sharing (`shareC`) and reconstruction
-- (`recC`) each run in `≤ 3` field operations and compose to round-trip every 2-bit message on
-- every 4-bit key.
example :
    ∃ (scheme : AccessScheme (Fin 2 → Bool) (Fin 4 → Bool) Bool (fun _ => Fin 3 → Bool))
      (em : V4 ≃ (Fin 2 → Bool))
      (shareC : Option Branch → Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature V4) 2 2)
      (recC : Bool → Bool → Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature V4) 2 1),
      (∀ br, (shareC br).innerSize ≤ 3) ∧
      (∀ t₁ t₂, (recC t₁ t₂).innerSize ≤ 3) ∧
      ∀ k m,
        let pk := (encodePaddedKey em).symm k
        let out := (shareC pk.branch).eval (Cslib.Circuits.arithInterpretation V4)
          ![em.symm m, pk.index]
        let s₀ := encodeShare em (tagShare (shareTags pk.branch).1 (out 0))
        let s₁ := encodeShare em (tagShare (shareTags pk.branch).2 (out 1))
        scheme.share k m false = s₀ ∧ scheme.share k m true = s₁ ∧
        em ((recC (s₀ 0) (s₁ 0)).eval (Cslib.Circuits.arithInterpretation V4)
          ![em.symm (Fin.tail s₀), em.symm (Fin.tail s₁)] 0) = m := by
  obtain ⟨_, scheme, em, shareC, recC, hacc, _, _, _, _, hshC, hrecC, hsh, hrec⟩ :=
    binary_string_separation_with_field_ops 2 (by decide)
  refine ⟨scheme, em, shareC, recC, hshC, hrecC, fun k m => ?_⟩
  obtain ⟨h0, h1⟩ := hsh k m
  have hcorr := scheme.correct k m Finset.univ (by rw [hacc]; simp)
  rw [hrec, h0, h1] at hcorr
  exact ⟨h0, h1, hcorr⟩

end CslibFrontierTests.ImperfectRandomness

end

/-! ### Odd-source extraction boundaries -/

section

open Finset Cslib.Probability
open scoped Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness

namespace CslibFrontierTests.OddSources

private def small : Finset (Fin 3) := {0}
private def large : Finset (Fin 3) := {1, 2}

private theorem small_ne : small.Nonempty := by decide
private theorem small_compl_ne : (univ \ small).Nonempty := by decide
private theorem large_ne : large.Nonempty := by decide
private theorem large_compl_ne : (univ \ large).Nonempty := by decide

-- A half-index choice gives three keys and true probability exactly 1/3.
example : (OddSources.keys small ({0} : Finset (Fin 2))).card = 3 := by decide

example : (((OddSources.source small small_ne small_compl_ne ({0} : Finset (Fin 2))).map
    (fun k => decide (k.index ∈ ({0} : Finset (Fin 2))))) true).toReal = 1 / 3 := by
  rw [OddSources.source_index_probability]
  norm_num [OddSources.indexCount, small, Fin.sum_univ_succ, OddSources.card_keys]

-- The larger class can equally well be the class selected inside T.
example : (((OddSources.source large large_ne large_compl_ne ({0} : Finset (Fin 2))).map
    (fun k => decide (k.index ∈ ({0} : Finset (Fin 2))))) true).toReal = 2 / 3 := by
  rw [OddSources.source_index_probability]
  norm_num [OddSources.indexCount, large, Fin.sum_univ_succ, OddSources.card_keys]

-- Matching all-source bounds and attained equality in the reversed orientation.
example : ∃ g : Fin 4 → Bool,
    (∀ T, dist ((OddSources.source large large_ne large_compl_ne T).map (fun k => g k.index))
      (PMF.uniformOfFintype Bool) ≤ (1 : ℝ) / 6) ∧
    (∃ T, dist ((OddSources.source large large_ne large_compl_ne T).map (fun k => g k.index))
      (PMF.uniformOfFintype Bool) = (1 : ℝ) / 6) := by
  obtain ⟨g, _, hu, T, ht⟩ := OddSources.exists_tight_index_extractor
    (I := Fin 4) large large_ne large_compl_ne 1 (Or.inr (by decide)) (by decide)
  exact ⟨g, by norm_num at hu; exact hu, T, by norm_num at ht; exact ht⟩

-- A singleton index has no balanced bit and cannot attain the even-index upper bound.
example (g : Fin 1 → Bool) :
    dist ((source (∅ : Finset (Fin 1))).map (fun k => g k.index))
      (PMF.uniformOfFintype Bool) = (1 : ℝ) / 2 := by
  have he : (fun k : Key (Fin 1) => g k.index) = fun _ => g 0 := by
    funext k
    rw [Fin.eq_zero k.index]
  rw [he]
  have hm := PMF.map_const (source (∅ : Finset (Fin 1))) (g 0)
  rw [← Function.const_def] at hm
  rw [hm, PMF.dist_uniformOfFintype_bool]
  cases hg : g 0 <;> norm_num [PMF.pure_apply]

-- All three ambient branches are present across the two extreme original sources.
example : keys (univ : Finset (Fin 4)) ∪ keys ∅ = univ := by
  ext ⟨b, i⟩
  cases b <;> simp

-- Even branch cardinality permits perfect extraction on every source in this class.
example : ∃ ext : OddSources.Key (Bool × Bool) (Fin 1) → Bool, ∀ T : Finset (Fin 1),
    dist ((OddSources.source ({(false, false), (false, true)} : Finset (Bool × Bool))
      (by decide) (by decide) T).map ext) (PMF.uniformOfFintype Bool) = 0 := by
  refine ⟨fun k => k.branch.2, ?_⟩
  intro T
  rw [PMF.dist_uniformOfFintype_bool, PMF.map_apply_toReal,
    ← (OddSources.productEquiv (Bool × Bool) (Fin 1)).sum_comp]
  fin_cases T <;>
    norm_num [OddSources.source, OddSources.productEquiv, PMF.uniformOfFinset_apply,
      OddSources.card_keys, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_succ]

end CslibFrontierTests.OddSources

end

/-! ### Two-out-of-n sharing boundaries -/

section

open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.TwoOutOfN
open Cslib.Probability Finset
open scoped Cslib.Probability.PMF

namespace TwoOutOfNTests

/-- The four-element binary field used by the boundary clients. -/
private abbrev V := GaloisField 2 2
noncomputable local instance : Fintype V := Fintype.ofFinite _
noncomputable local instance : DecidableEq V := Classical.decEq _

private theorem field_card : Fintype.card V = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  norm_num

private theorem slope_exists : ∃ α : Fin 3 → V, Function.Injective α ∧ ∀ j, α j ≠ 0 :=
  exists_slopes (by rw [field_card]; decide)

private noncomputable def α : Fin 3 → V := Classical.choose slope_exists
private theorem slope_injective : Function.Injective α := (Classical.choose_spec slope_exists).1
private theorem slope_nonzero : ∀ j, α j ≠ 0 := (Classical.choose_spec slope_exists).2

-- An actual literal-bit scheme reconstructs from parties 0 and 2 at n=3, b=2.
example : ∃ scheme : AccessScheme (Fin 2 → Bool) (Key 3 V) (Fin 3) (fun _ => Fin 3 → Bool),
    ∀ m k, scheme.reconstruct {0, 2} (fun i => scheme.share k m i.val) = m := by
  obtain ⟨scheme, haccess, _, _, _, _, _, _⟩ := binary_theorem4_1 3 2 (by decide) (by decide)
  refine ⟨scheme, fun m k => scheme.correct k m {0, 2} ?_⟩
  rw [haccess, AccessStructure.threshold_authorized_iff]
  decide

-- Only the owning side party sees a tag; both other parties receive ordinary shares.
example (m i : V) : share α 1 m ⟨.inr 1, i⟩ = .inr i ∧
    share α 0 m ⟨.inr 1, i⟩ = .inl (α 0 * i + m) ∧
    share α 2 m ⟨.inr 1, i⟩ = .inl (α 2 * i + m) := by
  simp [share, OddSources.taggedAffine]

-- The duplicated central branches are distinct keys with identical complete sharing outputs.
example (m i : V) : (⟨.inl 0, i⟩ : Key 3 V) ≠ ⟨.inl 1, i⟩ ∧
    view α univ m ⟨.inl 0, i⟩ = view α univ m ⟨.inl 1, i⟩ := by
  constructor
  · simp
  · rfl

-- The full authorized coalition is not private: its reconstruction separates 0 and 1.
example (T : Finset V) :
    (source (by decide : 2 ≤ 3) T).map (view α univ 0) ≠
      (source (by decide : 2 ≤ 3) T).map (view α univ 1) := by
  obtain ⟨rec, hr⟩ := authorized_correctness slope_injective univ (by decide)
  intro h
  have hh := congrArg (fun p => PMF.map rec p) h
  have hc (m : V) : rec ∘ view α univ m = Function.const _ m := funext (hr m)
  rw [PMF.map_comp, PMF.map_comp, hc, hc, PMF.map_const, PMF.map_const] at hh
  have he := congrArg (fun p : PMF V => p 0) hh
  simp at he

-- Extremal source choices attain both support bounds, without dropping any branch choices.
example : (OddSources.keys (central 3) (∅ : Finset V)).card = 12 ∧
    (OddSources.keys (central 3) (univ : Finset V)).card = 8 ∧
    Fintype.card (Key 3 V) = 20 := by
  simp [card_keys (by decide : 2 ≤ 3), field_card, card_key (by decide : 2 ≤ 3)]

-- The tag probabilities also check the actual PMF laws at both extremal choices.
example : (((source (by decide : 2 ≤ 3) (∅ : Finset V)).map (share α 1 0))
    (.inr 0)).toReal = 1 / 12 := by
  rw [share_apply_inr (by decide) α slope_nonzero]
  norm_num [card_keys (by decide : 2 ≤ 3), field_card]

example : (((source (by decide : 2 ≤ 3) (univ : Finset V)).map (share α 1 0))
    (.inr 0)).toReal = 0 := by
  rw [share_apply_inr (by decide) α slope_nonzero]
  simp

example : (((source (by decide : 2 ≤ 3) (univ : Finset V)).map (share α 1 0))
    (.inl 0)).toReal = 1 / 4 := by
  rw [share_apply_inl (by decide) α slope_nonzero]
  norm_num [card_keys (by decide : 2 ≤ 3), field_card]

example : ¬ (central 1).Nonempty := by simp [central]

end TwoOutOfNTests

end

/-! ### All-out-of-r sharing boundaries -/

section

open scoped Cslib.Probability.PMF
open Finset Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness
open AllOutOfR

open Cslib.Crypto.Protocols.SecretSharing

namespace CslibFrontierTests.AllOutOfR

private abbrev V := GaloisField 2 3
noncomputable local instance : Fintype V := Fintype.ofFinite _
noncomputable local instance : DecidableEq V := Classical.decEq _

private theorem card_v : Fintype.card V = 8 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  norm_num

example : Fintype.card (AllOutOfR.Branch 1) = 3 ∧
    (oddBranches 1).card = 2 ∧ (univ \ oddBranches 1).card = 1 := by
  norm_num [card_branch, card_oddBranches, card_evenBranches]

example : Fintype.card (AllOutOfR.Branch 2) = 7 ∧
    (oddBranches 2).card = 4 ∧ (univ \ oddBranches 2).card = 3 := by
  norm_num [card_branch, card_oddBranches, card_evenBranches]

/-- Empty and full index sets attain the exact support-size endpoints. -/
example : (OddSources.keys (oddBranches 2) (∅ : Finset (Index V 2))).card = 192 := by
  rw [AllOutOfR.card_keys]
  simp [Index, card_v]

example : (OddSources.keys (oddBranches 2) (univ : Finset (Index V 2))).card = 256 := by
  rw [AllOutOfR.card_keys]
  simp [Index, card_v]

example (u : Index V 2) : pad u 0 = u 0 ∧ pad u 1 = u 1 ∧
    pad u 2 = u 0 + u 1 := by
  change pad u (0 : Fin 2).castSucc = u 0 ∧
    pad u (1 : Fin 2).castSucc = u 1 ∧ pad u (Fin.last 2) = u 0 + u 1
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · rfl
  · rw [pad_last, Fin.sum_univ_two]

/-- One party has no nonempty even branch: the threshold assumption is essential. -/
example : univ \ oddBranches 0 = ∅ := by
  apply card_eq_zero.mp
  norm_num [card_evenBranches]

/-- For coefficients supplied by the actual basis construction, the full joint view
of distinct messages is different, including on the smallest source. -/
example : ∃ γ : Fin 3 → V, ∀ T : Finset (Index V 2),
    (AllOutOfR.source (by decide : 1 ≤ 2) T).map (share γ 0) ≠
      (AllOutOfR.source (by decide : 1 ≤ 2) T).map (share γ 1) := by
  obtain ⟨γ, hγ⟩ := exists_coefficients (n := 2) (b := 3) (by decide)
  exact ⟨γ, fun T => full_view_not_private hγ _ zero_ne_one⟩

open scoped Classical in
/-- The r=2 specialization has the paper's sharp 1/6 constant as well. -/
example :
    let W := GaloisField 2 2
    let : Fintype W := Fintype.ofFinite _
    ∃ g : Index W 1 → (Fin 1 → Bool),
      (∀ T, dist ((AllOutOfR.source (by decide : 1 ≤ 1) T).map (fun k => g k.index))
        (PMF.uniformOfFintype (Fin 1 → Bool)) ≤ (1 : ℝ) / 6) ∧
      (∃ T, dist ((AllOutOfR.source (by decide : 1 ≤ 1) T).map (fun k => g k.index))
        (PMF.uniformOfFintype (Fin 1 → Bool)) = (1 : ℝ) / 6) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, g, _, hu, ht⟩ :=
    binary_separation 1 2 (by decide) (by decide)
  exact ⟨g, by norm_num at hu; exact hu, by norm_num at ht; exact ht⟩

end CslibFrontierTests.AllOutOfR

end
