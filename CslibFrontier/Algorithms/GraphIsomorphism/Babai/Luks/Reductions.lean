/-
Copyright (c) 2026 Troy Lee, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.MaxBlocks
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.CosetStep
import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option -- shake: keep
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable Single-Step Luks Reduction Combinators for String Isomorphism

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It builds the concrete single-step Luks reduction combinators on top
of `Contracts.lean`, `Sims.{Ops,PolyTime,CosetStep}`, and `Luks.MaxBlocks`, proving exact
preservation of `Cslib.GroupTheory.StringIso.IsoAnswer.IsCorrect` (`IsValidAnswer`) and
unconditional preservation of `gens.length ≤ deg ^ 2` in `Turing.MultiTapeTM.ComputableInPolyTime`:
pointwise-fixed base case (`baseAnswer`), sequential orbit/window splitting (`withWindow`,
`seqNextInstance`, `seqSplitOrbits`), subgroup branching (`BranchCover`, `branchInstance`,
`branchInstances`, batch `combineBranchAnswers`, incremental `mergeBranchAnswer`), domain
restriction/lifting (`windowReindex`, `restrictPerm`, `restrictGroup`, `restrictInstance`,
`liftRestrictedAnswer`), and block-kernel / preprimitive quotient actions (`blockActionPerm`,
`blockActionGroup`, `blockKernelGroup`, `blockKernelReduction_spec`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.encOptionIsoCoset`, `encOptionIsoCosetList`,
  `IsValidAnswer`, `baseAnswer`, `withWindow`, `seqNextInstance`, `seqSplitOrbits`: framed
  optional-coset encodings, concrete answer validity, base-case solver, and sequential splitting.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.branchInstance`, `branchInstances`, `BranchCover`,
  `someCosets`, `rawBranchGens`, `combineBranchAnswers`, `mergeBranchAnswer`: subgroup branching,
  batch combination, and incremental DFS-trampoline merging.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.windowReindex`, `restrictPerm`, `restrictGroup`,
  `restrictStr`, `restrictInstance`, `liftRestrictedAnswer`, `blockActionPerm`, `blockActionGroup`,
  `extendPermByBlocks`, `truncPerm`, `blockKernelGroup`: domain restriction/lifting, quotient block
  action, and extended-degree block kernel constructions.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.baseAnswer_autGens_length_le`,
  `fixesPointwise_of_length_le_one`, `baseAnswer_isValidAnswer`, `withWindow_valid`,
  `seqNextInstance_valid`, `seqCombine_none`, `seqCombine_some`, `seqCombine_list`,
  `seqSplitOrbits_spec`: base-case cap/soundness and sequential orbit/window splitting soundness.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.branchInstance_valid`, `branchInstances_valid`,
  `branchCover_cosetReps`, `branchCover_cosetRepsBounded`,
  `combineBranchAnswers_isValidAnswer`, `foldl_mergeBranchAnswer_isValidAnswer`: subgroup branching,
  `Sims.cosetReps`/`Sims.cosetRepsBounded` bridges, and batch/incremental soundness.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.restrictInstance_valid`,
  `restrictInstance_solutionSet`, `liftRestrictedAnswer_isValidAnswer`,
  `toSubgroupAt_blockActionGroup`, `toSubgroupAt_blockKernelGroup`, `blockKernelReduction_spec`:
  domain restriction/lifting and block-kernel/quotient action reductions.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.computableInPolyTime_baseAnswer`,
  `computableInPolyTime_seqSplitOrbits`, `computableInPolyTime_branchInstances`,
  `computableInPolyTime_combineBranchAnswers`, `computableInPolyTime_mergeBranchAnswer`,
  `computableInPolyTime_restrictInstance`, `computableInPolyTime_liftRestrictedAnswer`,
  `computableInPolyTime_blockActionGroup`, `computableInPolyTime_blockKernelGroup`: native
  `Turing.MultiTapeTM.ComputableInPolyTime` certificates.

## References

* Adapted from Troy Lee's Apache-2.0 Lean 4 formalization [Lee2026GraphIso]
  (`https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`), specifically
  lean/GraphIso/Reductions/Sequential.lean, lean/GraphIso/Reductions/Subgroup.lean,
  lean/GraphIso/Reductions/Restriction.lean, lean/GraphIso/Reductions/RestrictionData.lean,
  lean/GraphIso/Reductions/Blocks.lean, and lean/GraphIso/Reductions/BlockAction.lean.
  Modifications (Apache-2.0 Section 4(b)): built natively on `Contracts.lean`, `Sims.Ops`/
  `Sims.PolyTime`/`Sims.CosetStep`, and `Luks.MaxBlocks` using list-based `FinPerm`/`PermGroupGen`
  instead of `Array`-based `PermData`/`WinData` and custom PHOAS programs; enforced the
  Schreier-Sims cap `gens.length ≤ deg ^ 2` unconditionally via `Sims.generate` and `Sims.kernel`;
  added the incremental DFS-trampoline merger `mergeBranchAnswer` and `BranchCover` bridges to
  `Sims.cosetReps` and `Sims.cosetRepsBounded`; and certified every executable combinator in native
  `Turing.MultiTapeTM.ComputableInPolyTime`.
* [Babai2017GraphIsomorphism]: Luks-style string-isomorphism reductions
  (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: permutation-group actions, restrictions, blocks, and kernels.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Luks

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open scoped Pointwise Cslib.GroupTheory.StringIso

/-- Framed silent-option encoding of an optional concrete solution coset `Option IsoCoset`. -/
abbrev encOptionIsoCoset : Option IsoCoset ↪ List Bool := encSilentOption encIsoCoset

/-- Framed list encoding of branch answers `List (Option IsoCoset)`. -/
abbrev encOptionIsoCosetList : List (Option IsoCoset) ↪ List Bool := encList encOptionIsoCoset

/-! ### 1. Valid concrete answers and pointwise-fixed base case -/

/-- `ans` is a valid concrete solution to `I`: any returned `IsoCoset` has degree `I.deg`,
satisfies `IsoCoset.Valid` (including `autGens.gens.length ≤ deg ^ 2`), and decodes via
`IsoCoset.toIsoAnswer` to a correct `StringIso.IsoAnswer`. -/
def IsValidAnswer (I : StringIsoInstance) (hI : I.Valid) (ans : Option IsoCoset) : Prop :=
  ∃ h : ∀ c, ans = some c → c.deg = I.deg ∧ c.Valid,
    (IsoCoset.toIsoAnswer ans h).IsCorrect I.windowSet (I.repPerm hI) (I.groupSubgroup hI)
      I.firstFn I.secondFn

section AnswerBase

variable {I : StringIsoInstance} {hI : I.Valid}

/-- Pointwise characterization of `IsValidAnswer`. -/
theorem isValidAnswer_iff {ans : Option IsoCoset} :
    IsValidAnswer I hI ans ↔
      (ans = none → I.solutionSet hI = ∅) ∧
        ∀ c, ans = some c →
          ∃ (hdeg : c.deg = I.deg) (hc : c.Valid),
            I.solutionSet hI = (c.toPermCoset hdeg hc).denote :=
  ⟨fun ⟨h, hcorr⟩ =>
      let ⟨hnone, hsome⟩ := (StringIsoInstance.isCorrect_toIsoAnswer_iff hI h).1 hcorr
      ⟨hnone, fun c hc => ⟨(h c hc).1, (h c hc).2, hsome c hc⟩⟩,
   fun ⟨hnone, hsome⟩ =>
      ⟨fun c hc => ⟨(hsome c hc).1, (hsome c hc).2.1⟩,
        (StringIsoInstance.isCorrect_toIsoAnswer_iff hI _).2
          ⟨hnone, fun c hc => (hsome c hc).2.2⟩⟩⟩

/-- `none` is a valid answer iff `I.solutionSet hI = ∅`. -/
theorem isValidAnswer_none_iff : IsValidAnswer I hI none ↔ I.solutionSet hI = ∅ :=
  isValidAnswer_iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ hc => by cases hc⟩⟩

/-- `some c` is a valid answer iff `c` has degree `I.deg`, is valid, and denotes `I.solutionSet`. -/
theorem isValidAnswer_some_iff {c : IsoCoset} :
    IsValidAnswer I hI (some c) ↔
      ∃ (hdeg : c.deg = I.deg) (hc : c.Valid),
        I.solutionSet hI = (c.toPermCoset hdeg hc).denote :=
  isValidAnswer_iff.trans
    ⟨fun h => h.2 c rfl, fun h => ⟨(fun hn => by cases hn), fun _ hc => Option.some.inj hc ▸ h⟩⟩

/-- Every valid nonempty concrete answer obeys the Schreier-Sims cap `≤ I.deg ^ 2`. -/
theorem IsValidAnswer.autGens_length_le {c : IsoCoset} (h : IsValidAnswer I hI (some c)) :
    c.autGens.gens.length ≤ I.deg ^ 2 :=
  let ⟨hdeg, hc, _⟩ := isValidAnswer_some_iff.1 h
  hdeg ▸ hc.autGens_length_le

/-- The automorphism subgroup of a valid nonempty answer lies inside `I.groupSubgroup hI`. -/
theorem IsValidAnswer.subgroup_le {c : IsoCoset} (h : IsValidAnswer I hI (some c))
    (hdeg : c.deg = I.deg) (hc : c.Valid) :
    c.autGens.toSubgroupAt (hc.autGens_deg.trans hdeg) hc.autGens_valid ≤ I.groupSubgroup hI :=
  let ⟨_, hcorr⟩ := h
  (IsoCoset.toIsoAnswer_some _ ▸ hcorr).subgroup_le

end AnswerBase

/-- Base-case solver for a pointwise-fixed window: check `I.matchesPerm I.cosetRep` and return
the Schreier-Sims compressed coset if it matches. -/
@[expose] def baseAnswer (I : StringIsoInstance) : Option IsoCoset :=
  if I.matchesPerm I.cosetRep then some ⟨I.deg, I.cosetRep, Sims.generate ⟨I.deg, I.group.gens⟩⟩
  else none

/-- Unconditional Schreier-Sims generator cap on `baseAnswer` for arbitrary inputs. -/
theorem baseAnswer_autGens_length_le {I : StringIsoInstance}
    {c : IsoCoset} (hc : baseAnswer I = some c) : c.autGens.gens.length ≤ I.deg ^ 2 := by
  unfold baseAnswer at hc
  split_ifs at hc
  exact Option.some.inj hc ▸ Sims.generate_gens_length_le _

/-- Any invariant window of length at most `1` is fixed pointwise. -/
theorem fixesPointwise_of_length_le_one {I : StringIsoInstance} (hI : I.Valid)
    (hle : I.window.length ≤ 1) :
    StringIso.FixesPointwise (I.groupSubgroup hI) I.windowSet :=
  StringIso.fixesPointwise_iff.2 fun g hg u hu => by
    have hgu : (g u).val ∈ I.window := hI.isInvariant_windowSet.apply_mem hg hu
    change u.val ∈ I.window at hu
    match hw : I.window with
    | [] => exact absurd (hw ▸ hu) List.not_mem_nil
    | [_] =>
      exact Fin.ext ((List.mem_singleton.1 (hw ▸ hgu)).trans (List.mem_singleton.1 (hw ▸ hu)).symm)
    | _ :: _ :: _ =>
      exact absurd (hw ▸ hle) (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

/-- **Base-case soundness:** when `I.groupSubgroup hI` fixes `I.windowSet` pointwise,
`baseAnswer I` is a valid concrete answer for `I`. -/
theorem baseAnswer_isValidAnswer {I : StringIsoInstance} (hI : I.Valid)
    (hfix : StringIso.FixesPointwise (I.groupSubgroup hI) I.windowSet) :
    IsValidAnswer I hI (baseAnswer I) := by
  unfold baseAnswer
  by_cases hm : I.matchesPerm I.cosetRep = true
  · rw [ite_eq_left hm, isValidAnswer_some_iff]
    have hGeq : (⟨I.deg, I.group.gens⟩ : PermGroupGen) = I.group :=
      PermGroupGen.ext hI.group_deg.symm rfl
    have hmat : StringIso.Matches I.windowSet (I.repPerm hI) I.firstFn I.secondFn :=
      (StringIsoInstance.matchesPerm_eq_true_iff hI.window_lt hI.cosetRep_deg
        hI.cosetRep_valid).1 hm
    refine ⟨rfl, ⟨hI.cosetRep_deg, hI.cosetRep_valid, Sims.generate_deg _,
      hGeq.symm ▸ Sims.generate_valid hI.group_valid, Sims.generate_gens_length_le _⟩, ?_⟩
    rw [StringIsoInstance.solutionSet, StringIso.iso_of_fixesPointwise_of_matches hfix hmat]
    simp only [IsoCoset.toPermCoset, StringIso.PermCoset.denote, StringIsoInstance.repPerm,
      StringIsoInstance.groupSubgroup]
    exact congrArg (fun S : Subgroup (Perm (Fin I.deg)) =>
      (I.cosetRep.toPermAt hI.cosetRep_deg hI.cosetRep_valid) • (S : Set (Perm (Fin I.deg))))
      ((Sims.toSubgroupAt_generate (G := ⟨I.deg, I.group.gens⟩) rfl
        (hGeq.symm ▸ hI.group_valid)).trans (by
          rw [PermGroupGen.toSubgroupAt_eq_closure, PermGroupGen.toSubgroupAt_eq_closure])).symm
  · rw [ite_eq_right hm, isValidAnswer_none_iff]
    exact StringIso.iso_of_fixesPointwise_of_not_matches hfix fun h =>
      hm ((StringIsoInstance.matchesPerm_eq_true_iff hI.window_lt
        hI.cosetRep_deg hI.cosetRep_valid).2 h)

/-! ### 2. Sequential window reduction -/

/-- Replace the window of `I` by `w`, keeping strings, coset shift, and ambient group unchanged. -/
@[expose] def withWindow (I : StringIsoInstance) (w : List ℕ) : StringIsoInstance :=
  ⟨I.deg, I.firstStr, I.secondStr, w, I.cosetRep, I.group⟩

/-- Build the second sub-instance of a sequential reduction on `w₂` from a nonempty answer `c₁`. -/
@[expose] def seqNextInstance (I : StringIsoInstance) (w₂ : List ℕ) (c₁ : IsoCoset) :
    StringIsoInstance := ⟨I.deg, I.firstStr, I.secondStr, w₂, c₁.rep, c₁.autGens⟩

/-- Partition `I.window` into its `I.group`-orbits using `Sims.orbits`. -/
@[expose] def seqSplitOrbits (I : StringIsoInstance) : List (List ℕ) := Sims.orbits I.group I.window

private theorem window_invariant_of_isInvariant {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hlt : ∀ u ∈ w, u < n)
    (hinv : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    ∀ g ∈ G.gens, ∀ u ∈ w, g.applyNat u ∈ w := fun g hg u hu => by
  have hmem := hinv.apply_mem (G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg) (u := ⟨u, hlt u hu⟩) hu
  simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using hmem

section SequentialProofs

variable {I : StringIsoInstance} (hI : I.Valid)

/-- `withWindow I w` is valid whenever `w` is duplicate-free, `< I.deg`, and `I.group`-invariant. -/
theorem withWindow_valid {w : List ℕ} (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < I.deg)
    (hinv : StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ w}) :
    (withWindow I w).Valid :=
  ⟨hI.firstStr_length, hI.secondStr_length, hnd, hlt, hI.cosetRep_deg, hI.cosetRep_valid,
    hI.group_deg, hI.group_valid, hI.group_gens_length_le,
    window_invariant_of_isInvariant hI.group_deg hI.group_valid hlt hinv⟩

/-- **Sequential reduction (empty first window):** if `w₁` has no solution, neither does `I`. -/
theorem seqCombine_none {w₁ w₂ : List ℕ}
    (hcov : I.windowSet = {i : Fin I.deg | i.val ∈ w₁} ∪ {i : Fin I.deg | i.val ∈ w₂})
    (h₁ : (withWindow I w₁).Valid) (hans₁ : IsValidAnswer (withWindow I w₁) h₁ none) :
    IsValidAnswer I hI none :=
  isValidAnswer_none_iff.2 (by
    rw [StringIsoInstance.solutionSet, hcov]
    exact StringIso.iso_union_of_eq_empty (isValidAnswer_none_iff.1 hans₁))

/-- `seqNextInstance I w₂ c₁` is valid (preserving `gens.length ≤ I.deg ^ 2`) whenever `c₁` is a
valid answer on `w₁` and `w₂` is duplicate-free, `< I.deg`, and `I.group`-invariant. -/
theorem seqNextInstance_valid {w₁ w₂ : List ℕ} (h₁ : (withWindow I w₁).Valid) {c₁ : IsoCoset}
    (hans₁ : IsValidAnswer (withWindow I w₁) h₁ (some c₁))
    (hnd₂ : w₂.Nodup) (hlt₂ : ∀ u ∈ w₂, u < I.deg)
    (hinv₂ : StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ w₂}) :
    (seqNextInstance I w₂ c₁).Valid := by
  obtain ⟨hdeg, hc₁, -⟩ := isValidAnswer_some_iff.1 hans₁
  exact ⟨hI.firstStr_length, hI.secondStr_length, hnd₂, hlt₂, hc₁.rep_deg.trans hdeg,
    hc₁.rep_valid, hc₁.autGens_deg.trans hdeg, hc₁.autGens_valid, hdeg ▸ hc₁.autGens_length_le,
    window_invariant_of_isInvariant (hc₁.autGens_deg.trans hdeg) hc₁.autGens_valid hlt₂
      (hinv₂.mono (hans₁.subgroup_le hdeg hc₁))⟩

/-- **Sequential reduction (nonempty first window):** a valid answer on `seqNextInstance I w₂ c₁`
is a valid answer on `I`. -/
theorem seqCombine_some {w₁ w₂ : List ℕ}
    (hcov : I.windowSet = {i : Fin I.deg | i.val ∈ w₁} ∪ {i : Fin I.deg | i.val ∈ w₂})
    (h₁ : (withWindow I w₁).Valid) {c₁ : IsoCoset}
    (hans₁ : IsValidAnswer (withWindow I w₁) h₁ (some c₁))
    (h₂ : (seqNextInstance I w₂ c₁).Valid) {ans₂ : Option IsoCoset}
    (hans₂ : IsValidAnswer (seqNextInstance I w₂ c₁) h₂ ans₂) : IsValidAnswer I hI ans₂ :=
  let ⟨_, hcorr₁⟩ := hans₁
  let ⟨hval₂, hcorr₂⟩ := hans₂
  ⟨hval₂, hcov ▸ (IsoCoset.toIsoAnswer_some _ ▸ hcorr₁).union_ofCoset hcorr₂⟩

/-- **Orbit-splitting specification:** `seqSplitOrbits I` partitions `I.window` into nonempty
duplicate-free `I.group`-invariant transitive windows, each yielding a valid `withWindow`
sub-instance. -/
theorem seqSplitOrbits_spec :
    (seqSplitOrbits I).flatten.Perm I.window ∧
      ∀ o ∈ seqSplitOrbits I,
        o ≠ [] ∧ o.Nodup ∧ (∀ u ∈ o, u < I.deg) ∧
        StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ o} ∧
        StringIso.IsTransitiveOn (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ o} ∧
        (withWindow I o).Valid := by
  obtain ⟨hperm, horb⟩ := Sims.isOrbitPartition_iff.1
    (Sims.orbits_spec hI.group_deg hI.group_valid hI.window_nodup hI.window_lt
      hI.isInvariant_windowSet)
  refine ⟨hperm, fun o ho => ?_⟩
  obtain ⟨hne, hmem⟩ := horb o ho
  have hnd : o.Nodup := (List.nodup_flatten.1 (hperm.nodup_iff.2 hI.window_nodup)).1 o ho
  have hlt : ∀ u ∈ o, u < I.deg := fun u hu =>
    hI.window_lt u (hperm.mem_iff.1 (List.mem_flatten.2 ⟨o, ho, hu⟩))
  have hinv : StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ o} :=
    StringIso.isInvariant_iff.2 fun g hg u hu =>
      let ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil o hne
      let ⟨⟨k, hk⟩, hk'⟩ := MulAction.mem_orbit_iff.1 ((hmem ⟨u₀, hlt u₀ hu₀⟩ hu₀ u.val).1 hu).2
      (hmem ⟨u₀, hlt u₀ hu₀⟩ hu₀ (g u).val).2
        ⟨(g u).isLt, MulAction.mem_orbit_iff.2 ⟨⟨g * k, Subgroup.mul_mem _ hg hk⟩, congrArg g hk'⟩⟩
  have htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ o} :=
    StringIso.isTransitiveOn_iff.2 fun u hu v hv =>
      let ⟨⟨g, hg⟩, hgv⟩ := MulAction.mem_orbit_iff.1 ((hmem u hu v.val).1 hv).2
      ⟨g, hg, hgv⟩
  exact ⟨hne, hnd, hlt, hinv, htr, withWindow_valid hI hnd hlt hinv⟩

end SequentialProofs

private theorem foldl_seq_none (solve : StringIsoInstance → Option IsoCoset)
    (I : StringIsoInstance) : ∀ l : List (List ℕ),
      l.foldl (fun acc w => acc.bind fun c => solve (seqNextInstance I w c)) none = none
  | [] => rfl
  | _ :: tl => foldl_seq_none solve I tl

/-- **Multi-window sequential fold:** folding a single-window solver that is valid on all
sub-instances of `I` with windows in `ws` and subgroups `≤ I.groupSubgroup hI` across duplicate-free
`I.group`-invariant sub-windows covering `I.window` produces a valid answer for `I`. -/
theorem seqCombine_list {solve : StringIsoInstance → Option IsoCoset}
    {I : StringIsoInstance} (hI : I.Valid) {ws : List (List ℕ)}
    (hcov : ∀ u : Fin I.deg, u.val ∈ I.window ↔ u.val ∈ ws.flatten)
    (hws : ∀ w ∈ ws, w.Nodup ∧ (∀ u ∈ w, u < I.deg) ∧
      StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ w})
    (hsolve : ∀ (J : StringIsoInstance) (hJ : J.Valid) (hdeg : J.deg = I.deg),
      J.firstStr = I.firstStr → J.secondStr = I.secondStr → J.window ∈ ws →
      J.group.toSubgroupAt (hJ.group_deg.trans hdeg) hJ.group_valid ≤ I.groupSubgroup hI →
      IsValidAnswer J hJ (solve J)) :
    IsValidAnswer I hI
      (ws.foldl (fun acc w => acc.bind fun c => solve (seqNextInstance I w c))
        (some ⟨I.deg, I.cosetRep, I.group⟩)) := by
  induction ws generalizing I with
  | nil =>
    have hwin : I.windowSet = ∅ := Set.eq_empty_iff_forall_notMem.2 fun u hu => by
      simpa only [List.flatten_nil, List.not_mem_nil] using (hcov u).1 hu
    rw [List.foldl_nil, isValidAnswer_some_iff]
    refine ⟨rfl, ⟨hI.cosetRep_deg, hI.cosetRep_valid, hI.group_deg, hI.group_valid,
      hI.group_gens_length_le⟩, ?_⟩
    rw [StringIsoInstance.solutionSet, hwin, StringIso.iso_empty_window]
    rfl
  | cons w ws ih =>
    obtain ⟨hnd, hlt, hinv⟩ := hws w List.mem_cons_self
    have hws' := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    have h₁ := withWindow_valid hI hnd hlt hinv
    have hsol₁ := hsolve (withWindow I w) h₁ rfl rfl rfl List.mem_cons_self le_rfl
    have hsplit : I.windowSet =
        {i : Fin I.deg | i.val ∈ w} ∪ {i : Fin I.deg | i.val ∈ ws.flatten.dedup} := Set.ext fun u =>
      by simp only [StringIsoInstance.windowSet, Set.mem_union, Set.mem_ofPred_eq, hcov u,
        List.flatten_cons, List.mem_append, List.mem_dedup]
    simp only [List.foldl_cons, Option.bind_some]
    change IsValidAnswer I hI
      (ws.foldl (fun acc w' => acc.bind fun c => solve (seqNextInstance I w' c))
        (solve (withWindow I w)))
    rcases hs : solve (withWindow I w) with _ | c₁
    · rw [foldl_seq_none]
      exact seqCombine_none hI hsplit h₁ (hs ▸ hsol₁)
    · have hlt' : ∀ u ∈ ws.flatten.dedup, u < I.deg := fun u hu =>
        let ⟨w', hw', hu'⟩ := List.mem_flatten.1 (List.mem_dedup.1 hu)
        (hws' w' hw').2.1 u hu'
      have hinv' : StringIso.IsInvariant (I.groupSubgroup hI)
          {i : Fin I.deg | i.val ∈ ws.flatten.dedup} := StringIso.isInvariant_iff.2 fun g hg u hu =>
        let ⟨w', hw', hu'⟩ := List.mem_flatten.1 (List.mem_dedup.1 hu)
        List.mem_dedup.2 (List.mem_flatten.2 ⟨w', hw', (hws' w' hw').2.2.apply_mem hg hu'⟩)
      have h₂ := seqNextInstance_valid hI h₁ (hs ▸ hsol₁) (List.nodup_dedup _) hlt' hinv'
      obtain ⟨hdeg₁, hc₁, -⟩ := isValidAnswer_some_iff.1 (hs ▸ hsol₁)
      have hsub₁ := (hs ▸ hsol₁).subgroup_le hdeg₁ hc₁
      have hih := ih (I := seqNextInstance I ws.flatten.dedup c₁) h₂
        (fun _ => List.mem_dedup)
        (fun w' hw' => ⟨(hws' w' hw').1, (hws' w' hw').2.1, (hws' w' hw').2.2.mono hsub₁⟩)
        (fun J hJ hdeg hf hs' hw' hsub =>
          hsolve J hJ hdeg hf hs' (List.mem_cons_of_mem _ hw') (hsub.trans hsub₁))
      exact seqCombine_some hI hsplit h₁ (hs ▸ hsol₁) h₂
        (by simpa only [seqNextInstance,
          (IsoCoset.ext hdeg₁.symm rfl rfl : (⟨I.deg, c₁.rep, c₁.autGens⟩ : IsoCoset) = c₁)]
          using hih)

/-! ### 3. Subgroup-branching reduction (batch and incremental DFS trampoline) -/

/-- Branch sub-instance replacing `I`'s ambient coset `σ • G` with `(σ * r) • K`. -/
@[expose] def branchInstance (I : StringIsoInstance) (K : PermGroupGen) (r : FinPerm) :
    StringIsoInstance := ⟨I.deg, I.firstStr, I.secondStr, I.window, I.cosetRep.comp r, K⟩

/-- Build branch sub-instances for representatives `rs`, compressing `K` once via `Sims.generate`
so every branch obeys `gens.length ≤ deg ^ 2`. -/
@[expose] def branchInstances (I : StringIsoInstance) (K : PermGroupGen) (rs : List FinPerm) :
    List StringIsoInstance := rs.map (branchInstance I (Sims.generate K))

/-- Valid subgroup-branching cover: `K ≤ I.group` obeys `gens.length ≤ I.deg ^ 2`, and `rs` is a
list of valid degree-`I.deg` permutations forming a left cover of `I.group` by `K`. -/
structure BranchCover (I : StringIsoInstance) (hI : I.Valid) (K : PermGroupGen)
    (rs : List FinPerm) : Prop where
  /-- Degree of `K` equals `I.deg`. -/
  K_deg : K.deg = I.deg
  /-- Every generator of `K` is valid. -/
  K_valid : K.Valid
  /-- Schreier-Sims generator cap on `K`. -/
  K_gens_length_le : K.gens.length ≤ I.deg ^ 2
  /-- `K` generates a subgroup of `I.groupSubgroup hI`. -/
  K_le : K.toSubgroupAt K_deg K_valid ≤ I.groupSubgroup hI
  /-- Every representative in `rs` is valid of degree `I.deg`. -/
  reps_valid : ∀ r ∈ rs, r.deg = I.deg ∧ r.Valid
  /-- `rs` forms a left cover of `I.groupSubgroup hI` by `K`. -/
  cover : StringIso.IsLeftCover (I.groupSubgroup hI) (K.toSubgroupAt K_deg K_valid)
    fun i : Fin rs.length =>
      rs[i.val].toPermAt (reps_valid rs[i.val] (List.getElem_mem i.isLt)).1
        (reps_valid rs[i.val] (List.getElem_mem i.isLt)).2

section BranchCoverAPI

variable {I : StringIsoInstance} {K : PermGroupGen}

/-- `branchInstance I K r` is valid whenever `K ≤ I.groupSubgroup hI` is valid with `≤ I.deg ^ 2`
generators and `r` is valid of degree `I.deg`. -/
theorem branchInstance_valid (hI : I.Valid) (hK_deg : K.deg = I.deg) (hK : K.Valid)
    (hK_len : K.gens.length ≤ I.deg ^ 2) (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI)
    {r : FinPerm} (hr_deg : r.deg = I.deg) (hr : r.Valid) :
    (branchInstance I K r).Valid :=
  ⟨hI.firstStr_length, hI.secondStr_length, hI.window_nodup, hI.window_lt,
    (FinPerm.comp_deg _ _).trans hI.cosetRep_deg,
    FinPerm.comp_valid (hI.cosetRep_deg.trans hr_deg.symm) hI.cosetRep_valid hr,
    hK_deg, hK, hK_len,
    window_invariant_of_isInvariant hK_deg hK hI.window_lt (hI.isInvariant_windowSet.mono hK_le)⟩

/-- Every sub-instance produced by `branchInstances I K rs` is valid (with `≤ I.deg ^ 2`
generators), without requiring an a priori generator-count bound on `K`. -/
theorem branchInstances_valid (hI : I.Valid) (hK_deg : K.deg = I.deg) (hK : K.Valid)
    (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI)
    {rs : List FinPerm} (hrs : ∀ r ∈ rs, r.deg = I.deg ∧ r.Valid)
    {J : StringIsoInstance} (hJ : J ∈ branchInstances I K rs) : J.Valid := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hJ
  have hgen := Sims.toSubgroupAt_generate hK_deg hK
  exact branchInstance_valid hI ((Sims.generate_deg K).trans hK_deg) (Sims.generate_valid hK)
    (hK_deg ▸ Sims.generate_gens_length_le K) (hgen.symm ▸ hK_le) (hrs r hr).1 (hrs r hr).2

/-- Every indexed branch sub-instance of a `BranchCover` is valid. -/
theorem BranchCover.branch_valid {hI : I.Valid} {rs : List FinPerm}
    (hbc : BranchCover I hI K rs) (i : Fin rs.length) :
    (branchInstance I K rs[i.val]).Valid :=
  branchInstance_valid hI hbc.K_deg hbc.K_valid hbc.K_gens_length_le hbc.K_le
    (hbc.reps_valid _ (List.getElem_mem i.isLt)).1 (hbc.reps_valid _ (List.getElem_mem i.isLt)).2

/-- **Direct bridge to `Sims.cosetReps`:** `Sims.cosetReps I.group K` forms a `BranchCover`. -/
theorem branchCover_cosetReps (hI : I.Valid) (hK_deg : K.deg = I.deg) (hK : K.Valid)
    (hK_len : K.gens.length ≤ I.deg ^ 2) (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI) :
    BranchCover I hI K (Sims.cosetReps I.group K) :=
  ⟨hK_deg, hK, hK_len, hK_le, Sims.cosetReps_valid hI.group_deg hI.group_valid,
    (Sims.cosetReps_isLeftTransversal hI.group_deg hI.group_valid hK_deg hK hK_le).toIsLeftCover⟩

/-- **Direct bridge to `Sims.cosetRepsBounded`:** `Sims.cosetRepsBounded (Sims.generate I.group)
K bound` forms a `BranchCover` whenever `[G : K] ≤ bound`. -/
theorem branchCover_cosetRepsBounded (hI : I.Valid) (hK_deg : K.deg = I.deg) (hK : K.Valid)
    (hK_len : K.gens.length ≤ I.deg ^ 2) (hK_le : K.toSubgroupAt hK_deg hK ≤ I.groupSubgroup hI)
    {bound : ℕ}
    (hbound : Nat.card (I.groupSubgroup hI) / Nat.card (K.toSubgroupAt hK_deg hK) ≤ bound) :
    BranchCover I hI K (Sims.cosetRepsBounded (Sims.generate I.group) K bound) :=
  ⟨hK_deg, hK, hK_len, hK_le,
    Sims.cosetRepsBounded_valid ((Sims.generate_deg I.group).trans hI.group_deg)
      (Sims.generate_valid hI.group_valid),
    (Sims.cosetRepsBounded_generate_isLeftTransversal hI.group_deg hI.group_valid hK_deg hK hK_le
      hbound).toIsLeftCover⟩

end BranchCoverAPI

/-- Extract all nonempty concrete cosets from a list of optional branch answers. -/
@[expose] def someCosets (answers : List (Option IsoCoset)) : List IsoCoset :=
  answers.flatMap fun oc => oc.elim [] fun c => [c]

/-- Uncompressed generating set combining branch automorphism generators and representative
differences `c₀.rep⁻¹ * c.rep`. -/
@[expose] def rawBranchGens (c₀ : IsoCoset) (cs : List IsoCoset) : List FinPerm :=
  (c₀ :: cs).flatMap (fun c => c.autGens.gens) ++ cs.map fun c => c₀.rep.inv.comp c.rep

/-- Combine a list of branch answers into a single Schreier-Sims compressed `Option IsoCoset` with
at most `n ^ 2` generators. -/
@[expose] def combineBranchAnswers (n : ℕ) (answers : List (Option IsoCoset)) : Option IsoCoset :=
  match someCosets answers with
  | [] => none
  | c₀ :: cs => some ⟨n, c₀.rep, Sims.generate ⟨n, rawBranchGens c₀ cs⟩⟩

/-- Unconditional Schreier-Sims generator cap on `combineBranchAnswers`. -/
theorem combineBranchAnswers_autGens_length_le {n : ℕ} {answers : List (Option IsoCoset)}
    {c : IsoCoset} (hc : combineBranchAnswers n answers = some c) :
    c.autGens.gens.length ≤ n ^ 2 := by
  unfold combineBranchAnswers at hc
  cases hsc : someCosets answers with
  | nil => exact absurd (hsc ▸ hc) (by simp)
  | cons _ _ => exact Option.some.inj (hsc ▸ hc) ▸ Sims.generate_gens_length_le _

/-- **Incremental DFS-trampoline branch merger:** merge one newly finished branch answer `next` into
the running accumulator `acc`, compressing via `Sims.generate` so `autGens.gens.length ≤ n ^ 2`. -/
@[expose] def mergeBranchAnswer (n : ℕ) (acc next : Option IsoCoset) : Option IsoCoset :=
  match acc, next with
  | none, none => none
  | none, some b => some ⟨n, b.rep, Sims.generate ⟨n, b.autGens.gens⟩⟩
  | some a, none => some ⟨n, a.rep, Sims.generate ⟨n, a.autGens.gens⟩⟩
  | some a, some b =>
    some ⟨n, a.rep, Sims.generate ⟨n, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩⟩

/-- Unconditional Schreier-Sims generator cap on `mergeBranchAnswer`. -/
theorem mergeBranchAnswer_autGens_length_le {n : ℕ} {acc next : Option IsoCoset} {c : IsoCoset}
    (hc : mergeBranchAnswer n acc next = some c) : c.autGens.gens.length ≤ n ^ 2 := by
  cases acc <;> cases next <;>
    simp only [mergeBranchAnswer, Option.some.injEq, reduceCtorEq] at hc
  all_goals exact hc ▸ Sims.generate_gens_length_le _

section BranchProofs

private theorem toPermAt_inv_comp {n : ℕ} {a b : FinPerm} (had : a.deg = n) (hav : a.Valid)
    (hbd : b.deg = n) (hbv : b.Valid) :
    ∃ (hd : (a.inv.comp b).deg = n) (hv : (a.inv.comp b).Valid),
      (a.inv.comp b).toPermAt hd hv = (a.toPermAt had hav)⁻¹ * b.toPermAt hbd hbv :=
  have hd := (FinPerm.inv_deg a).trans had
  ⟨(FinPerm.comp_deg _ _).trans hd,
    FinPerm.comp_valid (hd.trans hbd.symm) (FinPerm.inv_valid hav) hbv,
    by rw [FinPerm.toPermAt_comp hd hbd (FinPerm.inv_valid hav) hbv, FinPerm.toPermAt_inv had hav]⟩

private def decodeCosets (n : ℕ) : (cs : List IsoCoset) →
    (∀ c ∈ cs, c.deg = n ∧ c.Valid) → List (StringIso.PermCoset (Fin n))
  | [], _ => []
  | c :: cs, h =>
    c.toPermCoset (h c List.mem_cons_self).1 (h c List.mem_cons_self).2 ::
      decodeCosets n cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

private theorem decodeCosets_eq_of_eq {n : ℕ} {l₁ l₂ : List IsoCoset} :
    l₁ = l₂ → ∀ h₁ h₂, decodeCosets n l₁ h₁ = decodeCosets n l₂ h₂
  | rfl, _, _ => rfl

private theorem mem_decodeCosets_iff {n : ℕ} (cs : List IsoCoset)
    (h : ∀ c ∈ cs, c.deg = n ∧ c.Valid) (pc : StringIso.PermCoset (Fin n)) :
    pc ∈ decodeCosets n cs h ↔ ∃ c, ∃ hc : c ∈ cs, pc = c.toPermCoset (h c hc).1 (h c hc).2 := by
  induction cs with
  | nil => exact ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, hc, _⟩ => absurd hc List.not_mem_nil⟩
  | cons c tl ih =>
    simp only [decodeCosets, List.mem_cons, ih]
    exact ⟨fun h => h.elim (fun h => ⟨c, Or.inl rfl, h⟩) fun ⟨c', hc', h⟩ => ⟨c', Or.inr hc', h⟩,
      fun ⟨c', hc', h⟩ => hc'.elim (fun hc' => Or.inl (hc' ▸ h)) fun hc' => Or.inr ⟨c', hc', h⟩⟩

private def decodeAnswers (n : ℕ) : (l : List (Option IsoCoset)) →
    (∀ c ∈ someCosets l, c.deg = n ∧ c.Valid) → List (StringIso.IsoAnswer (Fin n))
  | [], _ => []
  | none :: tl, h => StringIso.IsoAnswer.empty :: decodeAnswers n tl h
  | some c :: tl, h =>
    let hc := h c List.mem_cons_self
    StringIso.IsoAnswer.ofCoset (c.toPermCoset hc.1 hc.2).rep (c.toPermCoset hc.1 hc.2).group ::
      decodeAnswers n tl fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

private theorem decodeAnswers_length {n : ℕ} :
    ∀ (l : List (Option IsoCoset)) (h : ∀ c ∈ someCosets l, c.deg = n ∧ c.Valid),
      (decodeAnswers n l h).length = l.length
  | [], _ => rfl
  | none :: tl, h => congrArg Nat.succ (decodeAnswers_length tl h)
  | some _ :: tl, _ => congrArg Nat.succ (decodeAnswers_length tl _)

private theorem decodeAnswers_getElem {n : ℕ} :
    ∀ (l : List (Option IsoCoset)) (h : ∀ c ∈ someCosets l, c.deg = n ∧ c.Valid) (i : ℕ)
      (hi : i < l.length) (hv : ∀ c, l[i] = some c → c.deg = n ∧ c.Valid),
      (decodeAnswers n l h)[i]'(decodeAnswers_length l h ▸ hi) = IsoCoset.toIsoAnswer l[i] hv
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | none :: _, _, 0, _, _ => (IsoCoset.toIsoAnswer_none _).symm
  | some _ :: _, _, 0, _, _ => (IsoCoset.toIsoAnswer_some _).symm
  | none :: tl, h, i + 1, hi, hv => decodeAnswers_getElem tl h i (Nat.lt_of_succ_lt_succ hi) hv
  | some _ :: tl, _, i + 1, hi, hv => decodeAnswers_getElem tl _ i (Nat.lt_of_succ_lt_succ hi) hv

private theorem successes_decodeAnswers {n : ℕ} :
    ∀ (l : List (Option IsoCoset)) (h : ∀ c ∈ someCosets l, c.deg = n ∧ c.Valid),
      StringIso.IsoAnswer.successes (decodeAnswers n l h) = decodeCosets n (someCosets l) h
  | [], _ => StringIso.IsoAnswer.successes_nil
  | none :: tl, h =>
    (StringIso.IsoAnswer.successes_cons_empty _).trans (successes_decodeAnswers tl h)
  | some _ :: tl, _ =>
    (StringIso.IsoAnswer.successes_cons_ofCoset _ _ _).trans
      (congrArg (_ :: ·) (successes_decodeAnswers tl _))

private theorem rawBranchGens_valid {n : ℕ} {c₀ : IsoCoset} {cs : List IsoCoset}
    (hall : ∀ c ∈ c₀ :: cs, c.deg = n ∧ c.Valid) :
    (⟨n, rawBranchGens c₀ cs⟩ : PermGroupGen).Valid := fun g hg =>
  (List.mem_append.1 hg).elim
    (fun hg => let ⟨c, hc, hgc⟩ := List.mem_flatMap.1 hg
      ⟨((hall c hc).2.autGens_valid g hgc).1.trans ((hall c hc).2.autGens_deg.trans (hall c hc).1),
        ((hall c hc).2.autGens_valid g hgc).2⟩)
    fun hg =>
      let ⟨c, hc, hgc⟩ := List.mem_map.1 hg
      let ⟨h0d, h0v⟩ := hall c₀ List.mem_cons_self
      let ⟨hcd, hcv⟩ := hall c (List.mem_cons_of_mem _ hc)
      let ⟨hd, hv, _⟩ := toPermAt_inv_comp (h0v.rep_deg.trans h0d) h0v.rep_valid
        (hcv.rep_deg.trans hcd) hcv.rep_valid
      hgc ▸ ⟨hd, hv⟩

private theorem toSubgroupAt_rawBranchGens {n : ℕ} {c₀ : IsoCoset} {cs : List IsoCoset}
    (hall : ∀ c ∈ c₀ :: cs, c.deg = n ∧ c.Valid) :
    (⟨n, rawBranchGens c₀ cs⟩ : PermGroupGen).toSubgroupAt rfl (rawBranchGens_valid hall) =
      StringIso.IsoAnswer.branchSubgroup
        (c₀.rep.toPermAt ((hall c₀ List.mem_cons_self).2.rep_deg.trans
            (hall c₀ List.mem_cons_self).1) (hall c₀ List.mem_cons_self).2.rep_valid)
        (decodeCosets n (c₀ :: cs) hall) := by
  obtain ⟨h0d, h0v⟩ := hall c₀ List.mem_cons_self
  refine le_antisymm ?_ (StringIso.IsoAnswer.branchSubgroup_le_iff.2 ⟨?_, ?_⟩)
  · rw [PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, StringIso.IsoAnswer.branchSubgroup_eq_closure]
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.1 hg
      exact Subgroup.subset_closure (Or.inl (Set.mem_iUnion₂.2
        ⟨c.toPermCoset (hall c hc).1 (hall c hc).2, (mem_decodeCosets_iff _ hall _).2 ⟨c, hc, rfl⟩,
          c.autGens.mem_toSubgroupAt_of_mem_gens
            ((hall c hc).2.autGens_deg.trans (hall c hc).1) (hall c hc).2.autGens_valid hgc⟩))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      obtain ⟨hcd, hcv⟩ := hall c (List.mem_cons_of_mem _ hc)
      obtain ⟨_, _, heq⟩ := toPermAt_inv_comp (h0v.rep_deg.trans h0d) h0v.rep_valid
        (hcv.rep_deg.trans hcd) hcv.rep_valid
      exact Subgroup.subset_closure (Or.inr ⟨c.toPermCoset hcd hcv,
        (mem_decodeCosets_iff _ hall _).2 ⟨c, List.mem_cons_of_mem _ hc, rfl⟩, heq⟩)
  · intro pc hpc
    obtain ⟨c, hc, rfl⟩ := (mem_decodeCosets_iff _ hall pc).1 hpc
    rw [IsoCoset.toPermCoset, PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g, hgc, rfl⟩
    exact PermGroupGen.mem_toSubgroupAt_of_mem_gens rfl (rawBranchGens_valid hall)
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hgc⟩))
  · intro pc hpc
    obtain ⟨c, hc, rfl⟩ := (mem_decodeCosets_iff _ hall pc).1 hpc
    rcases List.mem_cons.1 hc with rfl | hc'
    · dsimp only [IsoCoset.toPermCoset]
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _
    · obtain ⟨hcd, hcv⟩ := hall c (List.mem_cons_of_mem _ hc')
      obtain ⟨_, _, heq⟩ := toPermAt_inv_comp (h0v.rep_deg.trans h0d) h0v.rep_valid
        (hcv.rep_deg.trans hcd) hcv.rep_valid
      exact heq ▸ PermGroupGen.mem_toSubgroupAt_of_mem_gens rfl (rawBranchGens_valid hall)
        (g := c₀.rep.inv.comp c.rep) (List.mem_append_right _ (List.mem_map.2 ⟨c, hc', rfl⟩))

variable {I : StringIsoInstance} {hI : I.Valid} {K : PermGroupGen} {rs : List FinPerm}
  {answers : List (Option IsoCoset)}

private theorem someCosets_valid_of_answers (hbc : BranchCover I hI K rs)
    (hlen : answers.length = rs.length)
    (hans : ∀ i : Fin rs.length, IsValidAnswer (branchInstance I K rs[i.val]) (hbc.branch_valid i)
      answers[i.val]) :
    ∀ c ∈ someCosets answers, c.deg = I.deg ∧ c.Valid := fun c hc => by
  obtain ⟨oc, hoc, hcoc⟩ := List.mem_flatMap.1 hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hoc
  rcases hget : answers[j] with _ | c'
  · exact absurd (hget ▸ hcoc) List.not_mem_nil
  · rw [hget, Option.elim_some, List.mem_singleton] at hcoc
    subst hcoc
    obtain ⟨hdeg, hcv, -⟩ := isValidAnswer_some_iff.1 (hget ▸ hans ⟨j, hlen ▸ hj⟩)
    exact ⟨hdeg, hcv⟩

private theorem decode_combineBranches (hbc : BranchCover I hI K rs)
    (hlen : answers.length = rs.length)
    (hans : ∀ i : Fin rs.length, IsValidAnswer (branchInstance I K rs[i.val]) (hbc.branch_valid i)
      answers[i.val]) :
    (StringIso.IsoAnswer.combineBranches
      (decodeAnswers I.deg answers (someCosets_valid_of_answers hbc hlen hans))).IsCorrect
      I.windowSet (I.repPerm hI) (I.groupSubgroup hI) I.firstFn I.secondFn := by
  have hall := someCosets_valid_of_answers hbc hlen hans
  let reps : List (Perm (Fin I.deg)) := List.ofFn fun i : Fin rs.length =>
    rs[i.val].toPermAt (hbc.reps_valid _ (List.getElem_mem i.isLt)).1
      (hbc.reps_valid _ (List.getElem_mem i.isLt)).2
  have hlen_r : reps.length = rs.length := List.length_ofFn
  have hcovP : StringIso.IsLeftCover (I.groupSubgroup hI) (K.toSubgroupAt hbc.K_deg hbc.K_valid)
      fun i : Fin reps.length => reps[i] :=
    ⟨fun i => by
      simpa only [reps, Fin.getElem_fin, List.getElem_ofFn] using
        hbc.cover.mem ⟨i.val, hlen_r ▸ i.isLt⟩,
     fun g hg => let ⟨j, hj⟩ := hbc.cover.cover g hg
      ⟨⟨j.val, hlen_r.symm ▸ j.isLt⟩, by
        simpa only [reps, Fin.getElem_fin, List.getElem_ofFn] using hj⟩⟩
  refine StringIso.IsoAnswer.IsCorrect.combineBranches hI.isInvariant_windowSet hcovP hbc.K_le
    ((decodeAnswers_length answers hall).trans (hlen.trans hlen_r.symm)) fun i => ?_
  have hi : i.val < rs.length := hlen_r ▸ i.isLt
  obtain ⟨hval, hcorr⟩ := hans ⟨i.val, hi⟩
  simp only [reps, Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn,
    decodeAnswers_getElem answers hall i.val (hlen.symm ▸ hi) hval]
  have hrep : I.repPerm hI * rs[i.val].toPermAt (hbc.reps_valid _ (List.getElem_mem hi)).1
      (hbc.reps_valid _ (List.getElem_mem hi)).2 =
      (branchInstance I K rs[i.val]).repPerm (hbc.branch_valid ⟨i.val, hi⟩) :=
    (FinPerm.toPermAt_comp hI.cosetRep_deg (hbc.reps_valid _ (List.getElem_mem hi)).1
      hI.cosetRep_valid (hbc.reps_valid _ (List.getElem_mem hi)).2).symm
  rwa [hrep]

/-- **Subgroup-branching soundness (batch):** given a `BranchCover` and valid branch answers,
`combineBranchAnswers I.deg answers` is a valid answer for `I` (with `gens.length ≤ I.deg ^ 2`). -/
theorem combineBranchAnswers_isValidAnswer (hbc : BranchCover I hI K rs)
    (hlen : answers.length = rs.length)
    (hans : ∀ i : Fin rs.length, IsValidAnswer (branchInstance I K rs[i.val]) (hbc.branch_valid i)
      answers[i.val]) :
    IsValidAnswer I hI (combineBranchAnswers I.deg answers) := by
  have hall := someCosets_valid_of_answers hbc hlen hans
  have hcomb := decode_combineBranches hbc hlen hans
  have hsucc := successes_decodeAnswers answers hall
  unfold combineBranchAnswers
  rcases hsc : someCosets answers with _ | ⟨c₀, cs⟩
  · rw [StringIso.IsoAnswer.combineBranches_of_successes_nil
      (hsucc.trans (decodeCosets_eq_of_eq hsc hall fun _ h => absurd h List.not_mem_nil)),
      StringIso.IsoAnswer.isCorrect_iff, StringIso.IsoAnswer.denote_empty] at hcomb
    exact isValidAnswer_none_iff.2 hcomb.symm
  · have hall' : ∀ c ∈ c₀ :: cs, c.deg = I.deg ∧ c.Valid := fun c hc => hall c (hsc.symm ▸ hc)
    have hraw_v := rawBranchGens_valid hall'
    obtain ⟨h0d, h0v⟩ := hall' c₀ List.mem_cons_self
    rw [isValidAnswer_some_iff]
    refine ⟨rfl, ⟨h0v.rep_deg.trans h0d, h0v.rep_valid, Sims.generate_deg _,
      Sims.generate_valid hraw_v, Sims.generate_gens_length_le _⟩, ?_⟩
    rw [StringIso.IsoAnswer.combineBranches_of_successes_cons
      (hsucc.trans (decodeCosets_eq_of_eq hsc hall hall') :
        StringIso.IsoAnswer.successes (decodeAnswers I.deg answers hall) = c₀.toPermCoset h0d h0v ::
          decodeCosets I.deg cs fun c hc => hall' c (List.mem_cons_of_mem _ hc)),
      StringIso.IsoAnswer.isCorrect_iff, StringIso.IsoAnswer.denote_ofCoset] at hcomb
    rw [StringIsoInstance.solutionSet, ← hcomb]
    exact congrArg (fun S : Subgroup (Perm (Fin I.deg)) =>
        (c₀.toPermCoset h0d h0v).rep • (S : Set (Perm (Fin I.deg))))
      ((Sims.toSubgroupAt_generate rfl hraw_v).trans (toSubgroupAt_rawBranchGens hall')).symm

private theorem toSubgroupAt_recompress {n : ℕ} {a : IsoCoset} (had : a.deg = n) (hav : a.Valid) :
    ∃ (hv : (⟨n, a.rep, Sims.generate ⟨n, a.autGens.gens⟩⟩ : IsoCoset).Valid),
      (⟨n, a.rep, Sims.generate ⟨n, a.autGens.gens⟩⟩ : IsoCoset).toPermCoset rfl hv =
        a.toPermCoset had hav := by
  have hg : (⟨n, a.autGens.gens⟩ : PermGroupGen).Valid := fun g hg =>
    ⟨(hav.autGens_valid g hg).1.trans (hav.autGens_deg.trans had), (hav.autGens_valid g hg).2⟩
  refine ⟨⟨hav.rep_deg.trans had, hav.rep_valid, Sims.generate_deg _, Sims.generate_valid hg,
      Sims.generate_gens_length_le _⟩, StringIso.PermCoset.ext rfl ?_⟩
  change (Sims.generate ⟨n, a.autGens.gens⟩).toSubgroupAt _ _ = _
  rw [Sims.toSubgroupAt_generate rfl hg, PermGroupGen.toSubgroupAt_eq_closure,
    IsoCoset.toPermCoset, PermGroupGen.toSubgroupAt_eq_closure]

private theorem toSubgroupAt_mergePair {n : ℕ} {a b : IsoCoset}
    (had : a.deg = n) (hav : a.Valid) (hbd : b.deg = n) (hbv : b.Valid) :
    ∃ hg : (⟨n, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩ : PermGroupGen).Valid,
      (Sims.generate ⟨n, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩).toSubgroupAt
          (Sims.generate_deg _) (Sims.generate_valid hg) =
        (a.toPermCoset had hav).group ⊔ (b.toPermCoset hbd hbv).group ⊔
          Subgroup.closure {(a.toPermCoset had hav).rep⁻¹ * (b.toPermCoset hbd hbv).rep} := by
  have hall : ∀ c ∈ ([a, b] : List IsoCoset), c.deg = n ∧ c.Valid := fun c hc =>
    (List.mem_cons.1 hc).elim (fun h => h ▸ ⟨had, hav⟩) fun h => List.mem_singleton.1 h ▸ ⟨hbd, hbv⟩
  have hgens : rawBranchGens a [b] =
      a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep] := by
    simp only [rawBranchGens, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil]
  have hg : (⟨n, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩ :
      PermGroupGen).Valid := hgens ▸ rawBranchGens_valid hall
  refine ⟨hg, (Sims.toSubgroupAt_generate (G := ⟨n, _⟩) rfl hg).trans ?_⟩
  have hcast : (⟨n, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩ :
      PermGroupGen).toSubgroupAt rfl hg =
      (⟨n, rawBranchGens a [b]⟩ : PermGroupGen).toSubgroupAt rfl (rawBranchGens_valid hall) := by
    simp only [← hgens]
  rw [hcast, toSubgroupAt_rawBranchGens hall, show decodeCosets n [a, b] hall =
      [a.toPermCoset had hav] ++ [b.toPermCoset hbd hbv] from rfl,
    StringIso.IsoAnswer.branchSubgroup_append_singleton]
  exact congrArg (fun S => S ⊔ (b.toPermCoset hbd hbv).group ⊔
    Subgroup.closure {(a.toPermCoset had hav).rep⁻¹ * (b.toPermCoset hbd hbv).rep})
    (StringIso.IsoAnswer.branchSubgroup_singleton (a.toPermCoset had hav))

private def MergeInv (n : ℕ) (acc : Option IsoCoset) (pref : List (StringIso.PermCoset (Fin n))) :
    Prop :=
  match pref with
  | [] => acc = none
  | c₀ :: cs =>
    ∃ c, acc = some c ∧ ∃ (hdeg : c.deg = n) (hcv : c.Valid),
      (c.toPermCoset hdeg hcv).rep = c₀.rep ∧
      (c.toPermCoset hdeg hcv).group = StringIso.IsoAnswer.branchSubgroup c₀.rep (c₀ :: cs)

private theorem mergeInv_step_none {n : ℕ} {acc : Option IsoCoset}
    {pref : List (StringIso.PermCoset (Fin n))} (hacc : MergeInv n acc pref) :
    MergeInv n (mergeBranchAnswer n acc none) pref := by
  rcases pref with _ | ⟨c₀, cs⟩
  · cases show acc = none from hacc
    rfl
  · obtain ⟨a, rfl, had, hav, hrep, hgrp⟩ := hacc
    obtain ⟨hv, hpc⟩ := toSubgroupAt_recompress had hav
    exact ⟨_, rfl, rfl, hv, (congrArg StringIso.PermCoset.rep hpc).trans hrep,
      (congrArg StringIso.PermCoset.group hpc).trans hgrp⟩

private theorem mergeInv_step_some {n : ℕ} {acc : Option IsoCoset}
    {pref : List (StringIso.PermCoset (Fin n))} (hacc : MergeInv n acc pref)
    {b : IsoCoset} (hbd : b.deg = n) (hbv : b.Valid) :
    MergeInv n (mergeBranchAnswer n acc (some b)) (pref ++ [b.toPermCoset hbd hbv]) := by
  rcases pref with _ | ⟨c₀, cs⟩
  · cases show acc = none from hacc
    obtain ⟨hv, hpc⟩ := toSubgroupAt_recompress hbd hbv
    exact ⟨_, rfl, rfl, hv, congrArg StringIso.PermCoset.rep hpc,
      (congrArg StringIso.PermCoset.group hpc).trans
        (StringIso.IsoAnswer.branchSubgroup_singleton _).symm⟩
  · obtain ⟨a, rfl, had, hav, hrep, hgrp⟩ := hacc
    obtain ⟨hg, hpair⟩ := toSubgroupAt_mergePair had hav hbd hbv
    refine ⟨_, rfl, rfl, ⟨hav.rep_deg.trans had, hav.rep_valid, Sims.generate_deg _,
      Sims.generate_valid hg, Sims.generate_gens_length_le _⟩, hrep, ?_⟩
    change (Sims.generate _).toSubgroupAt _ _ = _
    rw [hpair, hrep, hgrp]
    exact (StringIso.IsoAnswer.branchSubgroup_append_singleton c₀.rep (c₀ :: cs)
      (b.toPermCoset hbd hbv)).symm

private theorem foldl_mergeInv {n : ℕ} :
    ∀ (l : List (Option IsoCoset)) (acc : Option IsoCoset)
      (pref : List (StringIso.PermCoset (Fin n)))
      (hall : ∀ c ∈ someCosets l, c.deg = n ∧ c.Valid), MergeInv n acc pref →
      MergeInv n (l.foldl (mergeBranchAnswer n) acc) (pref ++ decodeCosets n (someCosets l) hall)
  | [], _, _, _, hinv => by
    simpa only [List.foldl_nil, someCosets, List.flatMap_nil, decodeCosets, List.append_nil]
      using hinv
  | none :: tl, acc, pref, hall, hinv =>
    foldl_mergeInv tl (mergeBranchAnswer n acc none) pref hall (mergeInv_step_none hinv)
  | some b :: tl, acc, pref, hall, hinv => by
    have hbv := hall b List.mem_cons_self
    simpa only [List.foldl_cons, someCosets, List.flatMap_cons, Option.elim_some,
      List.singleton_append, decodeCosets, List.append_assoc] using
      foldl_mergeInv tl (mergeBranchAnswer n acc (some b)) (pref ++ [b.toPermCoset hbv.1 hbv.2])
        (fun c hc => hall c (List.mem_cons_of_mem _ hc)) (mergeInv_step_some hinv hbv.1 hbv.2)

/-- **Incremental DFS-trampoline branch soundness:** folding `mergeBranchAnswer I.deg` over
branch answers of a `BranchCover` gives a valid answer for `I` while keeping
`gens.length ≤ I.deg ^ 2` at every intermediate fold step. -/
theorem foldl_mergeBranchAnswer_isValidAnswer (hbc : BranchCover I hI K rs)
    (hlen : answers.length = rs.length)
    (hans : ∀ i : Fin rs.length, IsValidAnswer (branchInstance I K rs[i.val]) (hbc.branch_valid i)
      answers[i.val]) : IsValidAnswer I hI (answers.foldl (mergeBranchAnswer I.deg) none) := by
  have hbatch := combineBranchAnswers_isValidAnswer hbc hlen hans
  have hall := someCosets_valid_of_answers hbc hlen hans
  have hfold := foldl_mergeInv answers none [] hall rfl
  rw [List.nil_append] at hfold
  unfold combineBranchAnswers at hbatch
  rcases hsc : someCosets answers with _ | ⟨c₀, cs⟩
  · rw [hsc] at hbatch
    have hdec : decodeCosets I.deg (someCosets answers) hall = [] :=
      decodeCosets_eq_of_eq hsc hall fun _ h => absurd h List.not_mem_nil
    rw [hdec, MergeInv] at hfold
    rwa [hfold]
  · rw [hsc] at hbatch
    have hall' : ∀ c ∈ c₀ :: cs, c.deg = I.deg ∧ c.Valid := fun c hc => hall c (hsc.symm ▸ hc)
    rw [decodeCosets_eq_of_eq hsc hall hall', decodeCosets] at hfold
    obtain ⟨c, hfc, hcd, hcv, hrep, hgrp⟩ := hfold
    obtain ⟨_, hbv, heq⟩ := isValidAnswer_some_iff.1 hbatch
    rw [hfc, isValidAnswer_some_iff]
    exact ⟨hcd, hcv, heq.trans (congrArg StringIso.PermCoset.denote
      (StringIso.PermCoset.ext hrep.symm
        (((Sims.toSubgroupAt_generate rfl (rawBranchGens_valid hall')).trans
          (toSubgroupAt_rawBranchGens hall')).trans hgrp.symm)))⟩

end BranchProofs

/-! ### 4. Orbit / domain restriction and lifting -/

private theorem toSubgroupAt_map_eq_range {n m : ℕ} {G : PermGroupGen}
    (hG_deg : G.deg = n) (hG : G.Valid) (φ : G.toSubgroupAt hG_deg hG →* Perm (Fin m))
    (f : FinPerm → FinPerm)
    (hf : ∀ g (hg : g ∈ G.gens), ∃ (hd : (f g).deg = m) (hv : (f g).Valid),
      (f g).toPermAt hd hv =
        φ ⟨g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2,
          G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg⟩) :
    ∃ hraw : (⟨m, G.gens.map f⟩ : PermGroupGen).Valid,
      (⟨m, G.gens.map f⟩ : PermGroupGen).toSubgroupAt rfl hraw = φ.range := by
  have hraw : (⟨m, G.gens.map f⟩ : PermGroupGen).Valid := fun g' hg' => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    exact ⟨(hf g hg).1, (hf g hg).2.1⟩
  refine ⟨hraw, ?_⟩
  rw [PermGroupGen.toSubgroupAt_eq_closure]
  set S : Set (Perm (Fin n)) := {σ | ∃ (g : FinPerm) (hg : g ∈ G.gens),
    σ = g.toPermAt ((hG g hg).1.trans hG_deg) (hG g hg).2}
  have htop : Subgroup.closure (((↑) : G.toSubgroupAt hG_deg hG → Perm (Fin n)) ⁻¹' S) = ⊤ :=
    (G.toSubgroupAt_eq_closure hG_deg hG).symm ▸ Subgroup.closure_closure_coe_preimage
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  refine congrArg Subgroup.closure (Set.ext fun π => ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hg', h⟩ => let ⟨g, hg, he⟩ := List.mem_map.1 hg'
      ⟨⟨_, G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg⟩, ⟨g, hg, rfl⟩,
        (hf g hg).2.2.symm.trans (he ▸ h.symm)⟩,
    fun ⟨⟨_, _⟩, ⟨g, hg, rfl⟩, h⟩ => ⟨f g, List.mem_map.2 ⟨g, hg, rfl⟩, h.symm.trans
      (hf g hg).2.2.symm⟩⟩

/-- Reindexing equivalence `Fin w.length ≃ {i : Fin n | i.val ∈ w}` in list order. -/
def windowReindex {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n) :
    Fin w.length ≃ {i : Fin n | i.val ∈ w} where
  toFun j := ⟨⟨w[j.val], hlt _ (List.getElem_mem j.isLt)⟩, List.getElem_mem j.isLt⟩
  invFun u := ⟨w.idxOf u.val.val, List.idxOf_lt_length_of_mem u.property⟩
  left_inv j := Fin.ext (hnd.idxOf_getElem j.val j.isLt)
  right_inv u := Subtype.ext (Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem u.property)))

/-- Evaluation formula for `windowReindex` as `w[j.val]`. -/
@[simp, scoped grind =] theorem windowReindex_val {n : ℕ} {w : List ℕ} (hnd : w.Nodup)
    (hlt : ∀ u ∈ w, u < n) (j : Fin w.length) :
    ((windowReindex hnd hlt j : Fin n) : ℕ) = w[j.val] := by rfl

/-- Concrete restriction of `p` to the ordered window `w`: `j ↦ w.idxOf (p.applyNat w[j])`. -/
@[expose] def restrictPerm (w : List ℕ) (p : FinPerm) : FinPerm :=
  ⟨w.length, w.map fun u => w.idxOf (p.applyNat u)⟩

/-- Degree of `restrictPerm w p` equals `w.length`. -/
@[simp, scoped grind =] theorem restrictPerm_deg (w : List ℕ) (p : FinPerm) :
    (restrictPerm w p).deg = w.length := rfl

/-- Restricted generating set on `Fin w.length`, compressed by `Sims.generate` to `≤ w.length ^ 2`.
-/
@[expose] def restrictGroup (w : List ℕ) (G : PermGroupGen) : PermGroupGen :=
  Sims.generate ⟨w.length, G.gens.map (restrictPerm w)⟩

/-- Degree of `restrictGroup w G` equals `w.length`. -/
@[simp, scoped grind =] theorem restrictGroup_deg (w : List ℕ) (G : PermGroupGen) :
    (restrictGroup w G).deg = w.length := Sims.generate_deg _

/-- Unconditional Schreier-Sims generator cap on `restrictGroup`. -/
theorem restrictGroup_gens_length_le (w : List ℕ) (G : PermGroupGen) :
    (restrictGroup w G).gens.length ≤ w.length ^ 2 := Sims.generate_gens_length_le _

/-- Restrict a symbol list `s` to the positions listed in `w`. -/
@[expose] def restrictStr (w s : List ℕ) : List ℕ := w.map fun u => s.getD u 0

/-- Restrict a normalized `StringIsoInstance` onto `Fin I.window.length` with full window
`List.range I.window.length` and Schreier-Sims compressed `restrictGroup`. -/
@[expose] def restrictInstance (I : StringIsoInstance) : StringIsoInstance :=
  ⟨I.window.length, restrictStr I.window I.firstStr,
    restrictStr I.window I.normalizeCoset.secondStr, List.range I.window.length,
    FinPerm.id I.window.length, restrictGroup I.window I.group⟩

/-- Lift a restricted answer on `Fin I.window.length` back to `Fin I.deg` via `Sims.lift`,
`Sims.kernel`, and `Sims.generate`, preserving `autGens.gens.length ≤ I.deg ^ 2`. -/
@[expose] def liftRestrictedAnswer (I : StringIsoInstance) (ans' : Option IsoCoset) :
    Option IsoCoset :=
  ans'.map fun c' => ⟨I.deg, I.cosetRep.comp (Sims.lift I.group I.window c'.rep),
    Sims.generate ⟨I.deg,
      c'.autGens.gens.map (Sims.lift I.group I.window) ++ (Sims.kernel I.group I.window).gens⟩⟩

/-- Unconditional Schreier-Sims generator cap on `liftRestrictedAnswer`. -/
theorem liftRestrictedAnswer_autGens_length_le {I : StringIsoInstance} {ans' : Option IsoCoset}
    {c : IsoCoset} (hc : liftRestrictedAnswer I ans' = some c) :
    c.autGens.gens.length ≤ I.deg ^ 2 := by
  cases ans' <;> simp only [liftRestrictedAnswer, Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at hc
  exact hc ▸ Sims.generate_gens_length_le _

section RestrictionProofs

/-- `restrictPerm w p` is valid whenever `p` is valid of degree `n` and leaves `w` invariant. -/
theorem restrictPerm_valid {n : ℕ} {w : List ℕ} (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) (hmap : ∀ u ∈ w, p.applyNat u ∈ w) :
    (restrictPerm w p).Valid := by
  refine ⟨by simp only [restrictPerm, List.length_map], hnd.map_on fun u hu v hv heq => ?_,
    fun y hy => ?_⟩
  · have hpa : p.applyNat u = p.applyNat v := by
      have hcongr := congrArg (fun k => w.getD k 0) heq
      rwa [List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem (hmap u hu)),
        List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem (hmap v hv)),
        List.getElem_idxOf, List.getElem_idxOf] at hcongr
    exact congrArg Fin.val ((p.toPermAt hp_deg hp).injective (a₁ := ⟨u, hlt u hu⟩)
      (a₂ := ⟨v, hlt v hv⟩) (Fin.ext (by simpa only [FinPerm.toPermAt_apply] using hpa)))
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
    exact List.idxOf_lt_length_of_mem (hmap u hu)

/-- `restrictPerm w p` denotes `StringIso.restrictHom hW (windowReindex hnd hlt) ⟨p, hpG⟩`. -/
theorem toPermAt_restrictPerm {n : ℕ} {G : Subgroup (Perm (Fin n))} {w : List ℕ}
    (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant G {i : Fin n | i.val ∈ w})
    {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid) (hpG : p.toPermAt hp_deg hp ∈ G)
    (hv : (restrictPerm w p).Valid) :
    (restrictPerm w p).toPermAt (restrictPerm_deg w p) hv =
      StringIso.restrictHom hW (windowReindex hnd hlt) ⟨p.toPermAt hp_deg hp, hpG⟩ := by
  symm
  rw [StringIso.restrictHom_eq_iff]
  intro j
  apply Fin.ext
  have hmem : p.applyNat w[j.val] ∈ w := by
    have h := hW.apply_mem hpG (u := ⟨w[j.val], hlt _ (List.getElem_mem j.isLt)⟩)
      (List.getElem_mem j.isLt)
    simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply] using h
  rw [FinPerm.toPermAt_apply, windowReindex_val, windowReindex_val,
    ← List.getD_eq_getElem w 0 ((restrictPerm w p).toPermAt (restrictPerm_deg w p) hv j).isLt,
    FinPerm.toPermAt_apply]
  have hrp : (restrictPerm w p).applyNat j.val = w.idxOf (p.applyNat w[j.val]) := by
    rw [restrictPerm, FinPerm.applyNat,
      List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt), List.getElem_map]
  rw [hrp, List.getD_eq_getElem w 0 (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]

private theorem restrictGroup_raw_spec {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    ∃ hraw : (⟨w.length, G.gens.map (restrictPerm w)⟩ : PermGroupGen).Valid,
      (⟨w.length, G.gens.map (restrictPerm w)⟩ : PermGroupGen).toSubgroupAt rfl hraw =
        (StringIso.restrictHom hW (windowReindex hnd hlt)).range :=
  toSubgroupAt_map_eq_range hG_deg hG (StringIso.restrictHom hW (windowReindex hnd hlt))
    (restrictPerm w) fun g hg =>
      let hv := restrictPerm_valid hnd hlt ((hG g hg).1.trans hG_deg) (hG g hg).2
        (window_invariant_of_isInvariant hG_deg hG hlt hW g hg)
      ⟨rfl, hv, toPermAt_restrictPerm hnd hlt hW _ _ _ hv⟩

/-- `restrictGroup w G` is valid whenever `w` is duplicate-free, `< n`, and `G`-invariant. -/
theorem restrictGroup_valid {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroup w G).Valid :=
  Sims.generate_valid (restrictGroup_raw_spec hG_deg hG hnd hlt hW).1

/-- `restrictGroup w G` generates `(StringIso.restrictHom hW (windowReindex hnd hlt)).range`. -/
theorem toSubgroupAt_restrictGroup {n : ℕ} {G : PermGroupGen} {w : List ℕ}
    (hG_deg : G.deg = n) (hG : G.Valid) (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant (G.toSubgroupAt hG_deg hG) {i : Fin n | i.val ∈ w}) :
    (restrictGroup w G).toSubgroupAt (restrictGroup_deg w G)
        (restrictGroup_valid hG_deg hG hnd hlt hW) =
      (StringIso.restrictHom hW (windowReindex hnd hlt)).range := by
  obtain ⟨hraw, heq⟩ := restrictGroup_raw_spec hG_deg hG hnd hlt hW
  exact (Sims.toSubgroupAt_generate (G := ⟨w.length, G.gens.map (restrictPerm w)⟩) rfl hraw).trans
    heq

/-- `restrictInstance I` is valid (with `≤ I.window.length ^ 2` generators) when `I` is valid. -/
theorem restrictInstance_valid {I : StringIsoInstance} (hI : I.Valid) :
    (restrictInstance I).Valid where
  firstStr_length := by simp only [restrictInstance, restrictStr, List.length_map]
  secondStr_length := by simp only [restrictInstance, restrictStr, List.length_map]
  window_nodup := List.nodup_range
  window_lt := fun _ hu => List.mem_range.1 hu
  cosetRep_deg := FinPerm.id_deg _
  cosetRep_valid := FinPerm.id_valid _
  group_deg := restrictGroup_deg _ _
  group_valid := restrictGroup_valid hI.group_deg hI.group_valid hI.window_nodup hI.window_lt
    hI.isInvariant_windowSet
  group_gens_length_le := restrictGroup_gens_length_le _ _
  window_invariant := fun g hg u hu => by
    have hv := restrictGroup_valid hI.group_deg hI.group_valid hI.window_nodup hI.window_lt
      hI.isInvariant_windowSet g hg
    exact List.mem_range.2 ((hv.2.applyNat_lt ((List.mem_range.1 hu).trans_eq
      (hv.1.trans (restrictGroup_deg _ _)).symm)).trans_eq (hv.1.trans (restrictGroup_deg _ _)))

/-- Exact solution-set characterization of `restrictInstance I` via `StringIso.restrictHom`. -/
theorem restrictInstance_solutionSet {I : StringIsoInstance} (hI : I.Valid) :
    (restrictInstance I).solutionSet (restrictInstance_valid hI) =
      StringIso.iso Set.univ 1
        (StringIso.restrictHom hI.isInvariant_windowSet
          (windowReindex hI.window_nodup hI.window_lt)).range
        (fun j => I.firstFn (windowReindex hI.window_nodup hI.window_lt j))
        (fun j => I.secondFn (I.repPerm hI (windowReindex hI.window_nodup hI.window_lt j))) := by
  have hwin : (restrictInstance I).windowSet = Set.univ :=
    Set.ext fun j => iff_true_intro (List.mem_range.2 j.isLt)
  have hfn₁ : (restrictInstance I).firstFn =
      fun j => I.firstFn (windowReindex hI.window_nodup hI.window_lt j) := funext fun j => by
    change (I.window.map fun u => I.firstStr.getD u 0).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt), List.getElem_map]
    rfl
  have hfn₂ : (restrictInstance I).secondFn =
      fun j => I.secondFn (I.repPerm hI (windowReindex hI.window_nodup hI.window_lt j)) :=
    funext fun j => by
      change (I.window.map fun u => I.normalizeTarget.getD u 0).getD j.val 0 = _
      rw [List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt), List.getElem_map]
      change ((List.range I.deg).map fun i =>
        I.secondStr.getD (I.cosetRep.applyNat i) 0).getD I.window[j.val] 0 = _
      rw [List.getD_eq_getElem _ _ (((List.length_map _).trans List.length_range).symm ▸
          hI.window_lt _ (List.getElem_mem j.isLt)),
        List.getElem_map, List.getElem_range, StringIsoInstance.secondFn,
        StringIsoInstance.repPerm, FinPerm.toPermAt_apply]
      rfl
  rw [StringIsoInstance.solutionSet, hwin,
    show (restrictInstance I).repPerm (restrictInstance_valid hI) = 1 from FinPerm.toPermAt_id _,
    show (restrictInstance I).groupSubgroup (restrictInstance_valid hI) = _ from
      toSubgroupAt_restrictGroup hI.group_deg hI.group_valid hI.window_nodup hI.window_lt
        hI.isInvariant_windowSet,
    hfn₁, hfn₂]
  rfl

private theorem mapsWindowBy_iff_restrictHom {n : ℕ} {G : Subgroup (Perm (Fin n))} {w : List ℕ}
    (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < n)
    (hW : StringIso.IsInvariant G {i : Fin n | i.val ∈ w})
    {r π' : FinPerm} (hr_deg : r.deg = n) (hr : r.Valid) (hrG : r.toPermAt hr_deg hr ∈ G)
    (hπ_deg : π'.deg = w.length) (hπ : π'.Valid) :
    Sims.MapsWindowBy w r π' ↔
      StringIso.restrictHom hW (windowReindex hnd hlt) ⟨r.toPermAt hr_deg hr, hrG⟩ =
        π'.toPermAt hπ_deg hπ := by
  rw [StringIso.restrictHom_eq_iff, Sims.mapsWindowBy_iff]
  have hpt (j : Fin w.length) :
      ((r.toPermAt hr_deg hr (windowReindex hnd hlt j) : Fin n) : ℕ) = r.applyNat (w.getD j.val 0) ∧
      ((windowReindex hnd hlt (π'.toPermAt hπ_deg hπ j) : Fin n) : ℕ) =
        w.getD (π'.applyNat j.val) 0 :=
    ⟨by rw [FinPerm.toPermAt_apply, windowReindex_val, List.getD_eq_getElem w 0 j.isLt],
     by rw [windowReindex_val, ← List.getD_eq_getElem w 0 (π'.toPermAt hπ_deg hπ j).isLt,
       FinPerm.toPermAt_apply]⟩
  exact ⟨fun h j => Fin.ext ((hpt j).1.trans ((h j.val j.isLt).trans (hpt j).2.symm)),
    fun h j hj => (hpt ⟨j, hj⟩).1.symm.trans ((congrArg Fin.val (h ⟨j, hj⟩)).trans (hpt ⟨j, hj⟩).2)⟩

private theorem lift_of_mem_range {I : StringIsoInstance} (hI : I.Valid) {π' : FinPerm}
    (hπ_deg : π'.deg = I.window.length) (hπ : π'.Valid)
    (hmem : π'.toPermAt hπ_deg hπ ∈
      (StringIso.restrictHom hI.isInvariant_windowSet
        (windowReindex hI.window_nodup hI.window_lt)).range) :
    ∃ (hdeg : (Sims.lift I.group I.window π').deg = I.deg)
      (hv : (Sims.lift I.group I.window π').Valid)
      (hG : (Sims.lift I.group I.window π').toPermAt hdeg hv ∈ I.groupSubgroup hI),
      StringIso.restrictHom hI.isInvariant_windowSet
        (windowReindex hI.window_nodup hI.window_lt) ⟨_, hG⟩ = π'.toPermAt hπ_deg hπ := by
  obtain ⟨⟨r, hrG⟩, hrr⟩ := hmem
  have hrp_eq : (FinPerm.ofEquivPerm r).toPermAt rfl (FinPerm.ofEquivPerm_valid r) = r :=
    (FinPerm.toPermAt_rfl _ _).trans (FinPerm.toEquivPerm_ofEquivPerm r)
  have hrpG : (FinPerm.ofEquivPerm r).toPermAt rfl (FinPerm.ofEquivPerm_valid r) ∈
      I.groupSubgroup hI := hrp_eq.symm ▸ hrG
  obtain ⟨hd, hv, hG, hmap'⟩ := Sims.lift_spec hI.group_deg hI.group_valid hI.window_nodup
    hI.window_lt rfl (FinPerm.ofEquivPerm_valid r) hrpG
    ((mapsWindowBy_iff_restrictHom hI.window_nodup hI.window_lt hI.isInvariant_windowSet
      rfl (FinPerm.ofEquivPerm_valid r) hrpG hπ_deg hπ).2
      ((Subtype.ext hrp_eq : (⟨_, hrpG⟩ : I.groupSubgroup hI) = ⟨r, hrG⟩) ▸ hrr))
  exact ⟨hd, hv, hG, (mapsWindowBy_iff_restrictHom hI.window_nodup hI.window_lt
    hI.isInvariant_windowSet hd hv hG hπ_deg hπ).1 hmap'⟩

private theorem liftRestricted_subgroup_eq {I : StringIsoInstance} (hI : I.Valid) {c' : IsoCoset}
    (hlift : ∀ (g' : FinPerm) (_ : g' ∈ c'.autGens.gens),
      (Sims.lift I.group I.window g').deg = I.deg ∧ (Sims.lift I.group I.window g').Valid) :
    let raw : PermGroupGen := ⟨I.deg,
      c'.autGens.gens.map (Sims.lift I.group I.window) ++ (Sims.kernel I.group I.window).gens⟩
    let L : Set (Perm (Fin I.deg)) :=
      {σ | ∃ (g' : FinPerm) (hg' : g' ∈ c'.autGens.gens),
        σ = (Sims.lift I.group I.window g').toPermAt (hlift g' hg').1 (hlift g' hg').2}
    ∃ hraw : raw.Valid,
      (Sims.generate raw).toSubgroupAt (Sims.generate_deg raw) (Sims.generate_valid hraw) =
        Subgroup.closure L ⊔ StringIso.pointwiseStab (I.groupSubgroup hI) I.windowSet := by
  set ker := Sims.kernel I.group I.window
  have hker_deg : ker.deg = I.deg := (Sims.kernel_deg I.group I.window).trans hI.group_deg
  have hker_v : ker.Valid := Sims.kernel_valid hI.group_valid I.window
  have hraw : (⟨I.deg, c'.autGens.gens.map (Sims.lift I.group I.window) ++ ker.gens⟩ :
      PermGroupGen).Valid := fun _ hg => (List.mem_append.1 hg).elim
    (fun hg =>
      let ⟨g', hg', h⟩ := List.mem_map.1 hg
      h ▸ hlift g' hg')
    fun hg => ⟨(hker_v _ hg).1.trans hker_deg, (hker_v _ hg).2⟩
  refine ⟨hraw, ?_⟩
  rw [Sims.toSubgroupAt_generate rfl hraw, StringIsoInstance.groupSubgroup,
    StringIsoInstance.windowSet,
    ← Sims.toSubgroupAt_kernel hI.group_deg hI.group_valid hI.window_nodup hI.window_lt]
  refine le_antisymm ((PermGroupGen.toSubgroupAt_eq_closure _ rfl hraw).symm ▸
      (Subgroup.closure_le _).2 fun _ ⟨_, hg, hσ⟩ => hσ ▸ (List.mem_append.1 hg).elim
        (fun hg => let ⟨g', hg', h⟩ := List.mem_map.1 hg
          Subgroup.mem_sup_left (Subgroup.subset_closure ⟨g', hg', h.symm ▸ rfl⟩))
        fun hg => Subgroup.mem_sup_right (ker.mem_toSubgroupAt_of_mem_gens hker_deg hker_v hg))
    (sup_le ((Subgroup.closure_le _).2 fun _ ⟨g', hg', h⟩ => h ▸
        PermGroupGen.mem_toSubgroupAt_of_mem_gens rfl hraw
          (List.mem_append_left _ (List.mem_map.2 ⟨g', hg', rfl⟩)))
      ((PermGroupGen.toSubgroupAt_eq_closure ker hker_deg hker_v).symm ▸
        (Subgroup.closure_le _).2 fun _ ⟨_, hg, h⟩ => h ▸
          PermGroupGen.mem_toSubgroupAt_of_mem_gens rfl hraw (List.mem_append_right _ hg)))

/-- **Restriction and lifting soundness:** lifting a valid answer on `restrictInstance I` via
`liftRestrictedAnswer I` produces a valid answer on `I` (with `autGens.gens.length ≤ I.deg ^ 2`). -/
theorem liftRestrictedAnswer_isValidAnswer {I : StringIsoInstance} (hI : I.Valid)
    {ans' : Option IsoCoset}
    (hans' : IsValidAnswer (restrictInstance I) (restrictInstance_valid hI) ans') :
    IsValidAnswer I hI (liftRestrictedAnswer I ans') := by
  have hsol_eq := restrictInstance_solutionSet hI
  set e := windowReindex hI.window_nodup hI.window_lt
  rcases ans' with _ | c'
  · exact isValidAnswer_none_iff.2 (StringIso.iso_eq_empty_of_restrict hI.isInvariant_windowSet e
      (I.repPerm hI) (hsol_eq ▸ isValidAnswer_none_iff.1 hans'))
  · obtain ⟨hdeg', hc', heq'⟩ := isValidAnswer_some_iff.1 hans'
    obtain ⟨hτd, hτv, hτG, hτr⟩ := lift_of_mem_range hI (hc'.rep_deg.trans hdeg') hc'.rep_valid
      (StringIso.mem_iso_one.1 (hsol_eq.symm.trans heq' ▸
        (c'.toPermCoset hdeg' hc').rep_mem_denote)).1
    have hsub_le : c'.autGens.toSubgroupAt (hc'.autGens_deg.trans hdeg') hc'.autGens_valid ≤
        (StringIso.restrictHom hI.isInvariant_windowSet e).range :=
      toSubgroupAt_restrictGroup hI.group_deg hI.group_valid hI.window_nodup hI.window_lt
        hI.isInvariant_windowSet ▸ hans'.subgroup_le hdeg' hc'
    have hlift := fun (g' : FinPerm) (hg' : g' ∈ c'.autGens.gens) =>
      lift_of_mem_range hI ((hc'.autGens_valid g' hg').1.trans (hc'.autGens_deg.trans hdeg'))
        (hc'.autGens_valid g' hg').2 (hsub_le (c'.autGens.mem_toSubgroupAt_of_mem_gens
          (hc'.autGens_deg.trans hdeg') hc'.autGens_valid hg'))
    obtain ⟨hraw_v, hgen_eq⟩ := liftRestricted_subgroup_eq hI fun g' hg' =>
      ⟨(hlift g' hg').1, (hlift g' hg').2.1⟩
    rw [liftRestrictedAnswer, Option.map_some, isValidAnswer_some_iff]
    refine ⟨rfl, ⟨(FinPerm.comp_deg _ _).trans hI.cosetRep_deg,
      FinPerm.comp_valid (hI.cosetRep_deg.trans hτd.symm) hI.cosetRep_valid hτv,
      Sims.generate_deg _, Sims.generate_valid hraw_v, Sims.generate_gens_length_le _⟩, ?_⟩
    let L : Set (Perm (Fin I.deg)) := {σ | ∃ (g' : FinPerm) (hg' : g' ∈ c'.autGens.gens),
      σ = (Sims.lift I.group I.window g').toPermAt (hlift g' hg').1 (hlift g' hg').2.1}
    have hL_im : Subgroup.closure {π | ∃ l, ∃ hl : l ∈ I.groupSubgroup hI, l ∈ L ∧
        StringIso.restrictHom hI.isInvariant_windowSet e ⟨l, hl⟩ = π} =
        c'.autGens.toSubgroupAt (hc'.autGens_deg.trans hdeg') hc'.autGens_valid :=
      (c'.autGens.toSubgroupAt_eq_closure _ _).symm ▸ congrArg Subgroup.closure (Set.ext fun _ =>
        ⟨fun ⟨_, _, ⟨g', hg', rfl⟩, h⟩ => ⟨g', hg', h.symm.trans (hlift g' hg').2.2.2⟩,
         fun ⟨g', hg', h⟩ => ⟨_, (hlift g' hg').2.2.1, ⟨g', hg', rfl⟩,
          (hlift g' hg').2.2.2.trans h.symm⟩⟩)
    rw [StringIsoInstance.solutionSet, StringIso.iso_eq_of_restrict hI.isInvariant_windowSet e
      (I.repPerm hI) (hsol_eq.symm.trans heq') hτG hτr (L := L)
      (fun _ ⟨g', hg', h⟩ => h ▸ (hlift g' hg').2.2.1) hL_im, ← hgen_eq]
    exact congrArg (fun σ : Perm (Fin I.deg) => σ • ((Sims.generate _).toSubgroupAt
        (Sims.generate_deg _) (Sims.generate_valid hraw_v) : Set (Perm (Fin I.deg))))
      (FinPerm.toPermAt_comp hI.cosetRep_deg hτd hI.cosetRep_valid hτv).symm

end RestrictionProofs

/-! ### 5. Block-kernel and preprimitive quotient action reduction -/

/-- Induced concrete permutation on block indices `Fin bs.length`. -/
@[expose] def blockActionPerm (bs : List (List ℕ)) (p : FinPerm) : FinPerm :=
  ⟨bs.length, (blockReps bs).map fun r => blockIndexOf bs (p.applyNat r)⟩

/-- Degree of `blockActionPerm bs p` equals `bs.length`. -/
@[simp, scoped grind =] theorem blockActionPerm_deg (bs : List (List ℕ)) (p : FinPerm) :
    (blockActionPerm bs p).deg = bs.length := rfl

/-- Schreier-Sims compressed generating set for the quotient block action on `Fin bs.length`. -/
@[expose] def blockActionGroup (bs : List (List ℕ)) (G : PermGroupGen) : PermGroupGen :=
  Sims.generate ⟨bs.length, G.gens.map (blockActionPerm bs)⟩

/-- Degree of `blockActionGroup bs G` equals `bs.length`. -/
@[simp, scoped grind =] theorem blockActionGroup_deg (bs : List (List ℕ)) (G : PermGroupGen) :
    (blockActionGroup bs G).deg = bs.length := Sims.generate_deg _

/-- Unconditional Schreier-Sims generator cap on `blockActionGroup`. -/
theorem blockActionGroup_gens_length_le (bs : List (List ℕ)) (G : PermGroupGen) :
    (blockActionGroup bs G).gens.length ≤ bs.length ^ 2 := Sims.generate_gens_length_le _

/-- Extend `p` of degree `n` to degree `n + bs.length` by appending its shifted block action. -/
@[expose] def extendPermByBlocks (n : ℕ) (bs : List (List ℕ)) (p : FinPerm) : FinPerm :=
  ⟨n + bs.length, p.img ++ (blockActionPerm bs p).img.map (n + ·)⟩

/-- Truncate an extended permutation `p` back to degree `n` on `[0, n)`. -/
@[expose] def truncPerm (n : ℕ) (p : FinPerm) : FinPerm := ⟨n, (List.range n).map p.applyNat⟩

/-- Compute the Schreier-Sims compressed block kernel `StringIso.blockKernel G (blockSets G.deg bs)`
via extended-degree `Sims.kernel` on `[G.deg, G.deg + bs.length)`, truncation, and `Sims.generate`.
-/
@[expose] def blockKernelGroup (G : PermGroupGen) (bs : List (List ℕ)) : PermGroupGen :=
  let extK := Sims.kernel ⟨G.deg + bs.length, G.gens.map (extendPermByBlocks G.deg bs)⟩
    ((List.range bs.length).map (G.deg + ·))
  Sims.generate ⟨G.deg, extK.gens.map (truncPerm G.deg)⟩

/-- Degree of `blockKernelGroup G bs` equals `G.deg`. -/
@[simp, scoped grind =] theorem blockKernelGroup_deg (G : PermGroupGen) (bs : List (List ℕ)) :
    (blockKernelGroup G bs).deg = G.deg := Sims.generate_deg _

/-- Unconditional Schreier-Sims generator cap on `blockKernelGroup`. -/
theorem blockKernelGroup_gens_length_le (G : PermGroupGen) (bs : List (List ℕ)) :
    (blockKernelGroup G bs).gens.length ≤ G.deg ^ 2 := Sims.generate_gens_length_le _

section BlockSubgroupProofs

variable {n : ℕ} {G : Subgroup (Perm (Fin n))} {pts : List ℕ} {bs : List (List ℕ)}
  (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
  (hpb : StringIso.PermutesBlocks G (blockSets n bs))

/-- `blockActionPerm bs p` equals `FinPerm.ofEquivPerm (blockHom ... ⟨p, hpG⟩)` for `p ∈ G`. -/
theorem blockActionPerm_eq_ofEquivPerm {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid)
    (hpG : p.toPermAt hp_deg hp ∈ G) :
    blockActionPerm bs p =
      FinPerm.ofEquivPerm (blockHom hnd hlt hbs hpb ⟨p.toPermAt hp_deg hp, hpG⟩) := by
  refine FinPerm.ext rfl (List.ext_getElem
    (by simp only [blockActionPerm, FinPerm.ofEquivPerm, blockReps, List.length_map,
      List.length_ofFn]) fun t _ ht₂ => ?_)
  have ht : t < bs.length := by simpa only [FinPerm.ofEquivPerm, List.length_ofFn] using ht₂
  have htr : t < (blockReps bs).length := by simpa only [blockReps, List.length_map] using ht
  have hr : (blockReps bs).getD t 0 < n := hlt _ (mem_of_block hbs ht (blockReps_mem hbs ht))
  simp only [blockActionPerm, FinPerm.ofEquivPerm, List.getElem_map, List.getElem_ofFn,
    blockHom_apply]
  unfold blockMap
  rw [dite_eq_left hr, FinPerm.toPermAt_apply]
  exact congrArg (fun r => blockIndexOf bs (p.applyNat r)) (List.getD_eq_getElem _ _ htr).symm

include hnd hlt hbs hpb in
/-- `blockActionPerm bs p` is valid whenever `p` denotes an element of `G` permuting `bs`. -/
theorem blockActionPerm_valid {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid)
    (hpG : p.toPermAt hp_deg hp ∈ G) : (blockActionPerm bs p).Valid :=
  blockActionPerm_eq_ofEquivPerm hnd hlt hbs hpb hp_deg hp hpG ▸ FinPerm.ofEquivPerm_valid _

/-- `blockActionPerm bs p` denotes `blockHom hnd hlt hbs hpb ⟨p, hpG⟩`. -/
theorem toPermAt_blockActionPerm {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid)
    (hpG : p.toPermAt hp_deg hp ∈ G) (hv : (blockActionPerm bs p).Valid) :
    (blockActionPerm bs p).toPermAt (blockActionPerm_deg bs p) hv =
      blockHom hnd hlt hbs hpb ⟨p.toPermAt hp_deg hp, hpG⟩ := Equiv.ext fun t => Fin.ext <| by
  rw [FinPerm.toPermAt_apply, blockActionPerm_eq_ofEquivPerm hnd hlt hbs hpb hp_deg hp hpG,
    FinPerm.ofEquivPerm_applyNat]

private def extendFun {k : ℕ} (g : Perm (Fin n)) (τ : Perm (Fin k)) (x : Fin (n + k)) :
    Fin (n + k) :=
  if h : x.val < n then Fin.castAdd k (g ⟨x.val, h⟩) else Fin.natAdd n (τ ⟨x.val - n, by omega⟩)

private theorem extendFun_comp {k : ℕ} (g g' : Perm (Fin n)) (τ τ' : Perm (Fin k))
    (x : Fin (n + k)) : extendFun g τ (extendFun g' τ' x) = extendFun (g * g') (τ * τ') x :=
  Fin.ext <| by
    by_cases hx : x.val < n
    · simp only [extendFun, hx, ↓reduceDIte, Fin.val_castAdd, (g' ⟨x.val, hx⟩).isLt, Fin.eta,
        Perm.mul_apply]
    · simp only [extendFun, hx, ↓reduceDIte, Fin.val_natAdd,
        show ¬ n + (τ' ⟨x.val - n, by omega⟩).val < n by omega, Nat.add_sub_cancel_left, Fin.eta,
        Perm.mul_apply]

private theorem extendFun_one {k : ℕ} (x : Fin (n + k)) :
    extendFun (1 : Perm (Fin n)) (1 : Perm (Fin k)) x = x :=
  Fin.ext <| by
    by_cases hx : x.val < n <;>
      simp only [extendFun, hx, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd, Perm.coe_one, id_eq]
    omega

private def extendBlockHom : G →* Perm (Fin (n + bs.length)) where
  toFun g :=
    { toFun := extendFun (g : Perm (Fin n)) (blockHom hnd hlt hbs hpb g)
      invFun := extendFun (g : Perm (Fin n))⁻¹ (blockHom hnd hlt hbs hpb g)⁻¹
      left_inv x := by rw [extendFun_comp, inv_mul_cancel, inv_mul_cancel, extendFun_one]
      right_inv x := by rw [extendFun_comp, mul_inv_cancel, mul_inv_cancel, extendFun_one] }
  map_one' := Equiv.ext fun x => Fin.ext <| by
    change (extendFun ((1 : G) : Perm (Fin n)) (blockHom hnd hlt hbs hpb 1) x).val = x.val
    rw [Subgroup.coe_one, map_one, extendFun_one]
  map_mul' g h := Equiv.ext fun x => Fin.ext <| by
    change (extendFun ((g * h : G) : Perm (Fin n)) (blockHom hnd hlt hbs hpb (g * h)) x).val = _
    rw [Subgroup.coe_mul, map_mul]
    exact congrArg Fin.val (extendFun_comp (g : Perm (Fin n)) (h : Perm (Fin n))
      (blockHom hnd hlt hbs hpb g) (blockHom hnd hlt hbs hpb h) x).symm

private theorem extendBlockHom_lt (g : G) {x : Fin (n + bs.length)} (hx : x.val < n) :
    (extendBlockHom hnd hlt hbs hpb g x).val = ((g : Perm (Fin n)) ⟨x.val, hx⟩).val := by
  simp only [extendBlockHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, extendFun, hx,
    ↓reduceDIte, Fin.val_castAdd]

private theorem extendBlockHom_ge (g : G) {x : Fin (n + bs.length)} (hx : n ≤ x.val) :
    (extendBlockHom hnd hlt hbs hpb g x).val =
      n + (blockHom hnd hlt hbs hpb g ⟨x.val - n, by omega⟩).val := by
  simp only [extendBlockHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, extendFun,
    Nat.not_lt.2 hx, ↓reduceDIte, Fin.val_natAdd]

private theorem extendBlockHom_injective : Function.Injective (extendBlockHom hnd hlt hbs hpb) :=
  fun g h hgh => Subtype.ext (Equiv.ext fun y => Fin.ext (by
    have hv := congrArg (fun π : Perm (Fin (n + bs.length)) => (π (Fin.castAdd bs.length y)).val)
      hgh
    rw [extendBlockHom_lt hnd hlt hbs hpb g y.isLt,
      extendBlockHom_lt hnd hlt hbs hpb h y.isLt] at hv
    simpa only [Fin.val_castAdd, Fin.eta] using hv))

private theorem extendPermByBlocks_eq_ofEquivPerm {p : FinPerm} (hp_deg : p.deg = n) (hp : p.Valid)
    (hpG : p.toPermAt hp_deg hp ∈ G) :
    extendPermByBlocks n bs p =
      FinPerm.ofEquivPerm (extendBlockHom hnd hlt hbs hpb ⟨p.toPermAt hp_deg hp, hpG⟩) := by
  have hba := blockActionPerm_eq_ofEquivPerm hnd hlt hbs hpb hp_deg hp hpG
  have hlenp : p.img.length = n := hp.1.trans hp_deg
  have hlenba : (blockActionPerm bs p).img.length = bs.length :=
    by rw [hba, FinPerm.ofEquivPerm, List.length_ofFn]
  refine FinPerm.ext rfl (List.ext_getElem
    (by simp only [extendPermByBlocks, FinPerm.ofEquivPerm, List.length_append, List.length_map,
      List.length_ofFn, hlenp, hlenba]) fun i _ hi₂ => ?_)
  have hi : i < n + bs.length := by simpa only [FinPerm.ofEquivPerm, List.length_ofFn] using hi₂
  simp only [extendPermByBlocks, FinPerm.ofEquivPerm, List.getElem_ofFn]
  by_cases hin : i < n
  · rw [List.getElem_append_left (hlenp.symm ▸ hin),
      extendBlockHom_lt hnd hlt hbs hpb _ (x := ⟨i, hi⟩) hin, FinPerm.toPermAt_apply,
      FinPerm.applyNat, List.getD_eq_getElem _ _ (hlenp.symm ▸ hin)]
  · have hge := Nat.le_of_not_lt hin
    rw [List.getElem_append_right (hlenp.symm ▸ hge), List.getElem_map,
      extendBlockHom_ge hnd hlt hbs hpb _ (x := ⟨i, hi⟩) hge]
    simp only [hlenp, hba, FinPerm.ofEquivPerm, List.getElem_ofFn]

private theorem truncPerm_extendBlockHom {p : FinPerm} (hp_deg : p.deg = n + bs.length)
    (hp : p.Valid) {g : G} (heq : p.toPermAt hp_deg hp = extendBlockHom hnd hlt hbs hpb g) :
    truncPerm n p = FinPerm.ofEquivPerm (g : Perm (Fin n)) := by
  refine FinPerm.ext rfl (List.ext_getElem
    (by simp only [truncPerm, FinPerm.ofEquivPerm, List.length_map, List.length_range,
      List.length_ofFn]) fun i _ hi₂ => ?_)
  have hi : i < n := by simpa only [FinPerm.ofEquivPerm, List.length_ofFn] using hi₂
  simp only [truncPerm, FinPerm.ofEquivPerm, List.getElem_map, List.getElem_range,
    List.getElem_ofFn]
  have hact := congrArg (fun π : Perm (Fin (n + bs.length)) => (π ⟨i, by omega⟩).val) heq
  rwa [FinPerm.toPermAt_apply, extendBlockHom_lt hnd hlt hbs hpb g hi] at hact

private theorem mem_pointwiseStab_extendBlockHom (π : Perm (Fin (n + bs.length))) :
    π ∈ StringIso.pointwiseStab (extendBlockHom hnd hlt hbs hpb).range
        {i : Fin (n + bs.length) | i.val ∈ (List.range bs.length).map (n + ·)} ↔
      ∃ g : G, (g : Perm (Fin n)) ∈ StringIso.blockKernel G (blockSets n bs) ∧
        extendBlockHom hnd hlt hbs hpb g = π := by
  rw [StringIso.mem_pointwiseStab]
  have hmem_pts (x : Fin (n + bs.length)) :
      x.val ∈ (List.range bs.length).map (n + ·) ↔ n ≤ x.val := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨fun ⟨_, _, ht⟩ => by omega, fun h => ⟨x.val - n, by omega, by omega⟩⟩
  refine ⟨fun ⟨⟨g, hg⟩, hfix⟩ => ?_, fun ⟨g, hgK, hg⟩ => ?_⟩
  · subst hg
    refine ⟨g, (blockHom_eq_one_iff hnd hlt hbs hpb g).1 (Equiv.ext fun t => Fin.ext ?_), rfl⟩
    have hx := congrArg Fin.val (hfix (Fin.natAdd n t) ((hmem_pts _).2 (Nat.le_add_right n t.val)))
    rw [extendBlockHom_ge hnd hlt hbs hpb g (Nat.le_add_right n t.val)] at hx
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, Fin.eta, Perm.coe_one, id_eq] at hx ⊢
    omega
  · subst hg
    refine ⟨⟨g, rfl⟩, fun x hx => Fin.ext ?_⟩
    rw [extendBlockHom_ge hnd hlt hbs hpb g ((hmem_pts x).1 hx),
      (blockHom_eq_one_iff hnd hlt hbs hpb g).2 hgK, Perm.coe_one, id_eq]
    have hge := (hmem_pts x).1 hx
    dsimp only
    omega

end BlockSubgroupProofs

section BlockGroupProofs

variable {n : ℕ} {G : PermGroupGen} {pts : List ℕ} {bs : List (List ℕ)}

private theorem blockActionGroup_raw_spec (hG_deg : G.deg = n) (hG : G.Valid)
    (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    ∃ hraw : (⟨bs.length, G.gens.map (blockActionPerm bs)⟩ : PermGroupGen).Valid,
      (⟨bs.length, G.gens.map (blockActionPerm bs)⟩ : PermGroupGen).toSubgroupAt rfl hraw =
        (blockHom hnd hlt hbs hpb).range :=
  toSubgroupAt_map_eq_range hG_deg hG (blockHom hnd hlt hbs hpb) (blockActionPerm bs) fun g hg =>
    let hv := blockActionPerm_valid hnd hlt hbs hpb ((hG g hg).1.trans hG_deg) (hG g hg).2
      (G.mem_toSubgroupAt_of_mem_gens hG_deg hG hg)
    ⟨rfl, hv, toPermAt_blockActionPerm hnd hlt hbs hpb _ _ _ hv⟩

/-- `blockActionGroup bs G` is valid whenever `G` permutes `bs`. -/
theorem blockActionGroup_valid (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    (blockActionGroup bs G).Valid :=
  Sims.generate_valid (blockActionGroup_raw_spec hG_deg hG hnd hlt hbs hpb).1

/-- `blockActionGroup bs G` generates `(blockHom hnd hlt hbs hpb).range`. -/
theorem toSubgroupAt_blockActionGroup (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    (blockActionGroup bs G).toSubgroupAt (blockActionGroup_deg bs G)
        (blockActionGroup_valid hG_deg hG hnd hlt hbs hpb) =
      (blockHom hnd hlt hbs hpb).range := by
  obtain ⟨hraw, heq⟩ := blockActionGroup_raw_spec hG_deg hG hnd hlt hbs hpb
  exact (Sims.toSubgroupAt_generate (G := ⟨bs.length, G.gens.map (blockActionPerm bs)⟩) rfl
    hraw).trans heq

private theorem extendGroup_spec (hG : G.Valid) (hnd : pts.Nodup) (hlt : ∀ p ∈ pts, p < G.deg)
    (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt rfl hG) (blockSets G.deg bs)) :
    let extG : PermGroupGen := ⟨G.deg + bs.length, G.gens.map (extendPermByBlocks G.deg bs)⟩
    ∃ hextG_v : extG.Valid,
      extG.toSubgroupAt rfl hextG_v = (extendBlockHom hnd hlt hbs hpb).range :=
  toSubgroupAt_map_eq_range rfl hG (extendBlockHom hnd hlt hbs hpb) (extendPermByBlocks G.deg bs)
    fun g hg => by
      have heq := extendPermByBlocks_eq_ofEquivPerm hnd hlt hbs hpb (hG g hg).1 (hG g hg).2
        (G.mem_toSubgroupAt_of_mem_gens rfl hG hg)
      have hdeg : (extendPermByBlocks G.deg bs g).deg = G.deg + bs.length := rfl
      refine ⟨hdeg, heq ▸ FinPerm.ofEquivPerm_valid _, Equiv.ext fun i => Fin.ext ?_⟩
      rw [FinPerm.toPermAt_apply, heq, FinPerm.ofEquivPerm_applyNat]

private theorem preimage_of_mem_closure_extK (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < G.deg) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt rfl hG) (blockSets G.deg bs))
    {extK : PermGroupGen} (hextK_deg : extK.deg = G.deg + bs.length) (hextK_v : extK.Valid)
    (hraw : (⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).Valid)
    (hgen_pre : ∀ l (hl : l ∈ extK.gens), ∃ g : G.toSubgroupAt rfl hG,
      extendBlockHom hnd hlt hbs hpb g =
        l.toPermAt ((hextK_v l hl).1.trans hextK_deg) (hextK_v l hl).2 ∧
      truncPerm G.deg l = FinPerm.ofEquivPerm (g : Perm (Fin G.deg)))
    {x : Perm (Fin (G.deg + bs.length))} (hx : x ∈ extK.toSubgroupAt hextK_deg hextK_v) :
    ∃ y : G.toSubgroupAt rfl hG,
      (y : Perm (Fin G.deg)) ∈
        (⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).toSubgroupAt rfl hraw ∧
      extendBlockHom hnd hlt hbs hpb y = x := by
  have hle : extK.toSubgroupAt hextK_deg hextK_v ≤
      (((⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).toSubgroupAt rfl hraw).comap
        (G.toSubgroupAt rfl hG).subtype).map (extendBlockHom hnd hlt hbs hpb) := by
    rw [PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨y, hyl, htr⟩ := hgen_pre l hl
    have hk : truncPerm G.deg l ∈ extK.gens.map (truncPerm G.deg) := List.mem_map.2 ⟨l, hl, rfl⟩
    have heq : (truncPerm G.deg l).toPermAt (hraw _ hk).1 (hraw _ hk).2 = y :=
      Equiv.ext fun i => Fin.ext (by rw [FinPerm.toPermAt_apply, htr, FinPerm.ofEquivPerm_applyNat])
    have hy : (y : Perm (Fin G.deg)) ∈ _ :=
      heq ▸ PermGroupGen.mem_toSubgroupAt_of_mem_gens rfl hraw hk
    exact Subgroup.mem_map.2 ⟨y, hy, hyl⟩
  exact Subgroup.mem_map.1 (hle hx)

private theorem blockKernelGroup_raw_spec (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    let extG : PermGroupGen := ⟨G.deg + bs.length, G.gens.map (extendPermByBlocks G.deg bs)⟩
    let extK := Sims.kernel extG ((List.range bs.length).map (G.deg + ·))
    ∃ hraw : (⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).Valid,
      (⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).toSubgroupAt hG_deg hraw =
        StringIso.blockKernel (G.toSubgroupAt hG_deg hG) (blockSets n bs) := by
  subst hG_deg
  dsimp only
  set extG : PermGroupGen := ⟨G.deg + bs.length, G.gens.map (extendPermByBlocks G.deg bs)⟩
  set wB : List ℕ := (List.range bs.length).map (G.deg + ·)
  set extK := Sims.kernel extG wB
  obtain ⟨hextG_v, hextG_sub⟩ := extendGroup_spec hG hnd hlt hbs hpb
  have hextK_v : extK.Valid := Sims.kernel_valid hextG_v wB
  have hextK_sub : extK.toSubgroupAt (Sims.kernel_deg extG wB) hextK_v =
      StringIso.pointwiseStab (extendBlockHom hnd hlt hbs hpb).range
        {i : Fin (G.deg + bs.length) | i.val ∈ wB} :=
    (Sims.toSubgroupAt_kernel rfl hextG_v (List.nodup_range.map fun _ _ => Nat.add_left_cancel)
      fun _ hu => let ⟨_, ht, h⟩ := List.mem_map.1 hu
        h ▸ Nat.add_lt_add_left (List.mem_range.1 ht) G.deg).trans (hextG_sub ▸ rfl)
  have hgen_pre (l) (hl : l ∈ extK.gens) : ∃ g : G.toSubgroupAt rfl hG,
      (g : Perm (Fin G.deg)) ∈ StringIso.blockKernel (G.toSubgroupAt rfl hG) (blockSets G.deg bs) ∧
      extendBlockHom hnd hlt hbs hpb g =
        l.toPermAt ((hextK_v l hl).1.trans (Sims.kernel_deg extG wB)) (hextK_v l hl).2 ∧
      truncPerm G.deg l = FinPerm.ofEquivPerm (g : Perm (Fin G.deg)) := by
    obtain ⟨g, hgK, hgl⟩ := (mem_pointwiseStab_extendBlockHom hnd hlt hbs hpb _).1
      (hextK_sub ▸ extK.mem_toSubgroupAt_of_mem_gens (Sims.kernel_deg extG wB) hextK_v hl)
    exact ⟨g, hgK, hgl, truncPerm_extendBlockHom hnd hlt hbs hpb _ (hextK_v l hl).2 hgl.symm⟩
  have hraw : (⟨G.deg, extK.gens.map (truncPerm G.deg)⟩ : PermGroupGen).Valid := fun _ hk =>
    let ⟨l, hl, hkl⟩ := List.mem_map.1 hk
    let ⟨_, _, _, htr⟩ := hgen_pre l hl
    (hkl ▸ htr).symm ▸ ⟨FinPerm.ofEquivPerm_deg _, FinPerm.ofEquivPerm_valid _⟩
  refine ⟨hraw, le_antisymm ?_ fun g hgK => ?_⟩
  · rw [PermGroupGen.toSubgroupAt_eq_closure, Subgroup.closure_le]
    rintro _ ⟨_, hk, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
    obtain ⟨g, hgK, -, htr⟩ := hgen_pre l hl
    exact (Equiv.ext fun i => Fin.ext
      (by rw [FinPerm.toPermAt_apply, htr, FinPerm.ofEquivPerm_applyNat]) :
      (truncPerm G.deg l).toPermAt (hraw _ hk).1 (hraw _ hk).2 = g).symm ▸ hgK
  · obtain ⟨y, hy, hyE⟩ := preimage_of_mem_closure_extK hG hnd hlt hbs hpb (Sims.kernel_deg extG wB)
      hextK_v hraw
      (fun l hl =>
        let ⟨g', _, hgl, htr⟩ := hgen_pre l hl
        ⟨g', hgl, htr⟩)
      (hextK_sub.symm ▸ (mem_pointwiseStab_extendBlockHom hnd hlt hbs hpb _).2
        ⟨⟨g, StringIso.blockKernel_le _ _ hgK⟩, hgK, rfl⟩)
    have hyeq : (y : Perm (Fin G.deg)) = g :=
      congrArg Subtype.val (extendBlockHom_injective hnd hlt hbs hpb hyE)
    rwa [hyeq] at hy

/-- `blockKernelGroup G bs` is valid whenever `G` permutes `bs`. -/
theorem blockKernelGroup_valid (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    (blockKernelGroup G bs).Valid :=
  Sims.generate_valid (blockKernelGroup_raw_spec hG_deg hG hnd hlt hbs hpb).1

/-- `blockKernelGroup G bs` generates
`StringIso.blockKernel (G.toSubgroupAt hG_deg hG) (blockSets n bs)`. -/
theorem toSubgroupAt_blockKernelGroup (hG_deg : G.deg = n) (hG : G.Valid) (hnd : pts.Nodup)
    (hlt : ∀ p ∈ pts, p < n) (hbs : IsBlockList pts bs)
    (hpb : StringIso.PermutesBlocks (G.toSubgroupAt hG_deg hG) (blockSets n bs)) :
    (blockKernelGroup G bs).toSubgroupAt ((blockKernelGroup_deg G bs).trans hG_deg)
        (blockKernelGroup_valid hG_deg hG hnd hlt hbs hpb) =
      StringIso.blockKernel (G.toSubgroupAt hG_deg hG) (blockSets n bs) := by
  obtain ⟨hraw, heq⟩ := blockKernelGroup_raw_spec hG_deg hG hnd hlt hbs hpb
  exact (Sims.toSubgroupAt_generate
    (G := ⟨G.deg, (Sims.kernel ⟨G.deg + bs.length, G.gens.map (extendPermByBlocks G.deg bs)⟩
      ((List.range bs.length).map (G.deg + ·))).gens.map (truncPerm G.deg)⟩) hG_deg hraw).trans heq

end BlockGroupProofs

/-- **End-to-end block-kernel / quotient action reduction:** for a valid transitive `I` with
`2 ≤ I.window.length`, `bs := maxBlocks I.deg I.group I.window` gives a preprimitive quotient
`Q := blockActionGroup bs I.group` (`Q.gens.length ≤ bs.length ^ 2`) and block kernel
`K := blockKernelGroup I.group bs` (`K.gens.length ≤ I.deg ^ 2`) with
`Nat.card Q * Nat.card K = Nat.card G` and every block `b ∈ bs` duplicate-free and `K`-invariant. -/
theorem blockKernelReduction_spec {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) :
    let bs := maxBlocks I.deg I.group I.window
    let Q := blockActionGroup bs I.group
    let K := blockKernelGroup I.group bs
    IsBlockList I.window bs ∧ StringIso.PermutesBlocks (I.groupSubgroup hI) (blockSets I.deg bs) ∧
    ∃ (hQv : Q.Valid) (hKv : K.Valid),
      2 ≤ bs.length ∧ (∀ b ∈ bs, b.length * bs.length = I.window.length) ∧
      Q.gens.length ≤ bs.length ^ 2 ∧ K.gens.length ≤ I.deg ^ 2 ∧
      MulAction.IsPreprimitive (Q.toSubgroupAt (blockActionGroup_deg bs I.group) hQv)
        (Fin bs.length) ∧
      Nat.card (Q.toSubgroupAt (blockActionGroup_deg bs I.group) hQv) *
          Nat.card (K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv) =
        Nat.card (I.groupSubgroup hI) ∧
      K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv ≤
        I.groupSubgroup hI ∧
      ∀ b ∈ bs, b.Nodup ∧ (∀ u ∈ b, u < I.deg) ∧
        StringIso.IsInvariant
          (K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv)
          {i : Fin I.deg | i.val ∈ b} := by
  dsimp only
  set bs := maxBlocks I.deg I.group I.window
  obtain ⟨hbs, hpb, hlen, hmul, hprim⟩ := maxBlocks_spec hI.group_deg hI.group_valid
    hI.window_nodup hI.window_lt hI.isInvariant_windowSet htr htwo
  have hQeq := toSubgroupAt_blockActionGroup hI.group_deg hI.group_valid hI.window_nodup
    hI.window_lt hbs hpb
  have hKeq := toSubgroupAt_blockKernelGroup hI.group_deg hI.group_valid hI.window_nodup
    hI.window_lt hbs hpb
  obtain ⟨hperm, -⟩ := isBlockList_iff.1 hbs
  refine ⟨hbs, hpb, blockActionGroup_valid hI.group_deg hI.group_valid hI.window_nodup
    hI.window_lt hbs hpb, blockKernelGroup_valid hI.group_deg hI.group_valid hI.window_nodup
    hI.window_lt hbs hpb, hlen, hmul, blockActionGroup_gens_length_le bs I.group,
    hI.group_deg ▸ blockKernelGroup_gens_length_le I.group bs, hQeq.symm ▸ hprim,
    hQeq.symm ▸ hKeq.symm ▸ card_range_mul_card_blockKernel hI.window_nodup hI.window_lt hbs hpb,
    hKeq.symm ▸ StringIso.blockKernel_le _ _, fun b hb =>
      ⟨(List.nodup_flatten.1 (hperm.nodup_iff.2 hI.window_nodup)).1 b hb,
       fun u hu => hI.window_lt u (hperm.mem_iff.1 (List.mem_flatten.2 ⟨b, hb, hu⟩)),
       hKeq.symm ▸ StringIso.isInvariant_of_le_blockKernel le_rfl (List.mem_map.2 ⟨b, hb, rfl⟩)⟩⟩

/-! ### 6. Native `MultiTapeTM` polynomial-time certificates -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}
  {I : γ → StringIsoInstance} {w s w₂ : γ → List ℕ} {c₁ c₀ : γ → IsoCoset}
  {K G : γ → PermGroupGen} {r p : γ → FinPerm} {rs : γ → List FinPerm}
  {answers : γ → List (Option IsoCoset)} {cs : γ → List IsoCoset}
  {n : γ → ℕ} {acc next ans' : γ → Option IsoCoset} {bs : γ → List (List ℕ)}

/-- `baseAnswer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_baseAnswer
    (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => baseAnswer (I x)) encIn encOptionIsoCoset :=
  (by polytime : ComputableInPolyTime (fun x => (I x).matchesPerm (I x).cosetRep) encIn encBool)
    |>.ite' (by fun_prop : ComputableInPolyTime (fun x =>
      some ⟨(I x).deg, (I x).cosetRep, Sims.generate ⟨(I x).deg, (I x).group.gens⟩⟩)
      encIn encOptionIsoCoset) (const none)

/-- `withWindow` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_withWindow
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hw : ComputableInPolyTime w encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => withWindow (I x) (w x)) encIn encStringIsoInstance := by
  polytime [withWindow]

/-- `seqNextInstance` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_seqNextInstance
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hw₂ : ComputableInPolyTime w₂ encIn (encList encUnary))
    (hc₁ : ComputableInPolyTime c₁ encIn encIsoCoset) :
    ComputableInPolyTime (fun x => seqNextInstance (I x) (w₂ x) (c₁ x))
      encIn encStringIsoInstance := by polytime [seqNextInstance]

/-- `seqSplitOrbits` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_seqSplitOrbits
    (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => seqSplitOrbits (I x)) encIn encBlockList :=
  by polytime [seqSplitOrbits]

/-- `branchInstance` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_branchInstance
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hr : ComputableInPolyTime r encIn encFinPerm) :
    ComputableInPolyTime (fun x => branchInstance (I x) (K x) (r x))
      encIn encStringIsoInstance := by polytime [branchInstance]

/-- `branchInstances` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_branchInstances
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hK : ComputableInPolyTime K encIn encPermGroupGen)
    (hrs : ComputableInPolyTime rs encIn (encList encFinPerm)) :
    ComputableInPolyTime (fun x => branchInstances (I x) (K x) (rs x))
      encIn (encList encStringIsoInstance) := by polytime [branchInstances]

/-- `someCosets` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_someCosets
    (ha : ComputableInPolyTime answers encIn encOptionIsoCosetList) :
    ComputableInPolyTime (fun x => someCosets (answers x)) encIn (encList encIsoCoset) :=
  flatMapWithInput ha
    (optionElimWithInput (body := fun (_ : γ × Option IsoCoset) (c : IsoCoset) => [c])
      (snd encIn encOptionIsoCoset) (const []) (by polytime))

/-- `rawBranchGens` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_rawBranchGens
    (hc₀ : ComputableInPolyTime c₀ encIn encIsoCoset)
    (hcs : ComputableInPolyTime cs encIn (encList encIsoCoset)) :
    ComputableInPolyTime (fun x => rawBranchGens (c₀ x) (cs x)) encIn (encList encFinPerm) := by
  polytime [rawBranchGens]

/-- `combineBranchAnswers` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_combineBranchAnswers
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime answers encIn encOptionIsoCosetList) :
    ComputableInPolyTime (fun x => combineBranchAnswers (n x) (answers x))
      encIn encOptionIsoCoset := by
  have hhead : ComputableInPolyTime (fun x => (someCosets (answers x)).head?)
      encIn encOptionIsoCoset := (head? encIsoCoset).comp (computableInPolyTime_someCosets ha)
  have hbody : ComputableInPolyTime (fun p : γ × IsoCoset => some (IsoCoset.mk (n p.1) p.2.rep
      (Sims.generate (PermGroupGen.mk (n p.1)
        (rawBranchGens p.2 (someCosets (answers p.1)).tail)))))
      (encProd encIn encIsoCoset) encOptionIsoCoset := by polytime
  exact (optionElimWithInput (body := fun x c₀ => some (IsoCoset.mk (n x) c₀.rep
      (Sims.generate (PermGroupGen.mk (n x) (rawBranchGens c₀ (someCosets (answers x)).tail)))))
    hhead (const none) hbody).of_enc_eq fun x => by
      unfold combineBranchAnswers
      cases someCosets (answers x) <;> rfl

/-- `mergeBranchAnswer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_mergeBranchAnswer
    (hn : ComputableInPolyTime n encIn encUnary)
    (hacc : ComputableInPolyTime acc encIn encOptionIsoCoset)
    (hnext : ComputableInPolyTime next encIn encOptionIsoCoset) :
    ComputableInPolyTime (fun x => mergeBranchAnswer (n x) (acc x) (next x))
      encIn encOptionIsoCoset := by
  let re (m : ℕ) (c : IsoCoset) : Option IsoCoset :=
    some ⟨m, c.rep, Sims.generate ⟨m, c.autGens.gens⟩⟩
  let pair (m : ℕ) (a b : IsoCoset) : Option IsoCoset :=
    some ⟨m, a.rep, Sims.generate ⟨m, a.autGens.gens ++ b.autGens.gens ++ [a.rep.inv.comp b.rep]⟩⟩
  have hnone : ComputableInPolyTime (fun x => (next x).elim none (re (n x)))
      encIn encOptionIsoCoset := optionElimWithInput hnext (const none) (by polytime)
  have hsome : ComputableInPolyTime
      (fun p : γ × IsoCoset => (next p.1).elim (re (n p.1) p.2) (pair (n p.1) p.2))
      (encProd encIn encIsoCoset) encOptionIsoCoset :=
    optionElimWithInput (hnext.comp (fst encIn encIsoCoset)) (by polytime) (by polytime)
  exact (optionElimWithInput (body := fun x a => (next x).elim (re (n x) a) (pair (n x) a))
    hacc hnone hsome).of_enc_eq fun x => by
      unfold mergeBranchAnswer
      cases acc x <;> cases next x <;> rfl

/-- `restrictPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictPerm
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => restrictPerm (w x) (p x)) encIn encFinPerm :=
  encFinPerm_mk_polyTime (by polytime)
    (mapWithInput hw (idxOfWithInput (hw.comp (fst encIn encUnary))
      (FinPerm.computableInPolyTime_applyNat (hp.comp (fst encIn encUnary)) (snd encIn encUnary))))

/-- `restrictGroup` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictGroup
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => restrictGroup (w x) (G x)) encIn encPermGroupGen := by
  polytime [restrictGroup]

/-- `restrictStr` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictStr
    (hw : ComputableInPolyTime w encIn (encList encUnary))
    (hs : ComputableInPolyTime s encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => restrictStr (w x) (s x)) encIn (encList encUnary) := by
  polytime [restrictStr]

/-- `restrictInstance` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_restrictInstance
    (hI : ComputableInPolyTime I encIn encStringIsoInstance) :
    ComputableInPolyTime (fun x => restrictInstance (I x)) encIn encStringIsoInstance := by
  polytime [restrictInstance]

/-- `liftRestrictedAnswer` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_liftRestrictedAnswer
    (hI : ComputableInPolyTime I encIn encStringIsoInstance)
    (hans' : ComputableInPolyTime ans' encIn encOptionIsoCoset) :
    ComputableInPolyTime (fun x => liftRestrictedAnswer (I x) (ans' x))
      encIn encOptionIsoCoset := optionMapWithInput hans' (by polytime)

/-- `blockActionPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blockActionPerm
    (hbs : ComputableInPolyTime bs encIn encBlockList)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => blockActionPerm (bs x) (p x)) encIn encFinPerm := by
  polytime [blockActionPerm]

/-- `blockActionGroup` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blockActionGroup
    (hbs : ComputableInPolyTime bs encIn encBlockList)
    (hG : ComputableInPolyTime G encIn encPermGroupGen) :
    ComputableInPolyTime (fun x => blockActionGroup (bs x) (G x)) encIn encPermGroupGen := by
  polytime [blockActionGroup]

/-- `extendPermByBlocks` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extendPermByBlocks
    (hn : ComputableInPolyTime n encIn encUnary)
    (hbs : ComputableInPolyTime bs encIn encBlockList)
    (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => extendPermByBlocks (n x) (bs x) (p x)) encIn encFinPerm := by
  polytime [extendPermByBlocks]

/-- `truncPerm` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_truncPerm
    (hn : ComputableInPolyTime n encIn encUnary) (hp : ComputableInPolyTime p encIn encFinPerm) :
    ComputableInPolyTime (fun x => truncPerm (n x) (p x)) encIn encFinPerm := by
  polytime [truncPerm]

/-- `blockKernelGroup` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_blockKernelGroup
    (hG : ComputableInPolyTime G encIn encPermGroupGen)
    (hbs : ComputableInPolyTime bs encIn encBlockList) :
    ComputableInPolyTime (fun x => blockKernelGroup (G x) (bs x)) encIn encPermGroupGen := by
  polytime [blockKernelGroup]

end PolyTime

end Cslib.Algorithms.GraphIsomorphism.Babai.Luks
