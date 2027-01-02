/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Contracts
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.MaxBlocks
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.Reductions
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Luks.Trampoline
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.PermRep
public import CslibFrontier.Algorithms.GraphIsomorphism.Babai.Sims.Ops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Foundations.GroupTheory.Perm.StringIso
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Cardinal.Finite

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option -- shake: keep
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.GroupTheory.Perm.NilpotentPrimitive
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# End-to-End Luks String Isomorphism Solver and Polynomial Time on Nilpotent Groups

This module is an **intermediate prerequisite step** toward Babai's quasipolynomial graph
isomorphism algorithm (`https://github.com/cslib-community/cslib-frontier/issues/23324`;
[Babai2017GraphIsomorphism]). It validates `Luks.Trampoline` end-to-end via the concrete Luks
dispatcher `luksDispatch` and total executable solver `luksSolve`:

* **Nilpotent block-kernel index (`blockKernel_index_eq_of_nilpotent`):** combines
  `Cslib.GroupTheory.Perm.card_eq_of_isPreprimitive_of_isNilpotent` with `blockKernelReduction_spec`
  to show that on any valid nilpotent instance with a nonempty transitive window, the maximal
  block-system kernel `K` has exact index `[G : K] = bs.length` in `G`.
* **Concrete Luks dispatcher and total solver (`luksDispatch`, `luksEval`, `luksSolve`):**
  `ComputableInPolyTime` dispatcher over `baseAnswer`, `seqSplitOrbits`, `maxBlocks`, and
  `blockKernelGroup`, with exact soundness (`luksSolve_isValidAnswer`) and unfolding equations.
* **Unified `MultiTapeTM` certification (`exists_computableInTimeAndSpace_luksSolve`):** one
  `iterateWhile` multi-tape Turing machine computes `luksSolve` in strict polynomial time and space
  on all nilpotent valid instances (and malformed inputs), with an explicit factorial-exponential
  fallback bound on arbitrary valid instances.
* **Direct `ComputableInPolyTime` certificate (`computableInPolyTime_luksSolve_nilpotent`):**
  specializes the unified machine to `NilpotentStringIsoInstance` (covering `p`-groups, `2`-groups,
  and abelian groups via `IsPGroup.isNilpotent` and `CommGroup.isNilpotent`).

## Main definitions

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.luksDispatch`, `luksEval`, `luksSolve`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.NilpotentStringIsoInstance` and
  `encNilpotentStringIsoInstance`.

## Main results

* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.blockKernel_index_eq_of_nilpotent`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.computableInPolyTime_luksDispatch`,
  `luksDispatch_done_genCap`, `luksSolve_invalid`, `luksSolve_isValidAnswer`,
  `luksSolve_autGens_length_le`, `luksSolve_base`, `luksSolve_seq`, `luksSolve_cosetBranch`.
* `Cslib.Algorithms.GraphIsomorphism.Babai.Luks.exists_runsTo_luksSolve_nilpotent`,
  `exists_runsTo_luksSolve_general`, `exists_computableInTimeAndSpace_luksSolve`,
  `computableInPolyTime_luksSolve_nilpotent`.

## References

* Pure-native `Turing.MultiTapeTM` `iterateWhile` solver and nilpotent-group complexity proof built
  on `Luks.Trampoline`, `Luks.Reductions`, and `Luks.MaxBlocks` (which adapt single-step Luks
  reductions from Troy Lee's (@troyjlee) Apache-2.0 Lean 4 formalization [Lee2026GraphIso],
  `https://github.com/troyjlee/graph-iso-lean`, license: Apache-2.0, commit
  `70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a`; no external code is copied in this module).
* [Babai2017GraphIsomorphism]: string-isomorphism framework and Luks's group-theoretic recursion
  (`https://github.com/cslib-community/cslib-frontier/issues/23324`).
* [DixonMortimer1996]: primitive permutation groups, nilpotent actions, and block systems.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.Babai.Luks

open Equiv Turing.MultiTapeTM ComputableInPolyTime Cslib.GroupTheory
open scoped Cslib.Algorithms.GraphIsomorphism.Babai.Sims Nat

/-! ### 1. Concrete Luks dispatcher, total solver, and orbit/block structure -/

/-- Concrete Luks reduction dispatcher for `trampolineStep`: solves windows of size `≤ 1` directly
with `baseAnswer`, splits intransitive windows sequentially into orbits via `seqSplitOrbits`, and
launches incremental coset-BFS branching over the maximal block-system kernel on transitive windows
of size `≥ 2`. -/
@[expose] def luksDispatch (I : StringIsoInstance) : DispatchAction :=
  if I.window.length ≤ 1 then .done (baseAnswer I)
  else match seqSplitOrbits I with
    | [] => .done (baseAnswer I)
    | [_] => .cosetBranch (blockKernelGroup I.group (maxBlocks I.deg I.group I.window))
    | o :: os => .seq ⟨o, os⟩

/-- `luksDispatch` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_luksDispatch :
    ComputableInPolyTime luksDispatch encStringIsoInstance encDispatchAction := by
  have h1 : ComputableInPolyTime (fun I : StringIsoInstance => decide (I.window.length ≤ 1))
      encStringIsoInstance encBool := by polytime
  have h0 : ComputableInPolyTime
      (fun I : StringIsoInstance => decide ((seqSplitOrbits I).length = 0))
      encStringIsoInstance encBool := by polytime
  have heq1 : ComputableInPolyTime
      (fun I : StringIsoInstance => decide ((seqSplitOrbits I).length = 1))
      encStringIsoInstance encBool := by polytime
  have hdone : ComputableInPolyTime
      (fun I : StringIsoInstance => DispatchAction.done (baseAnswer I))
      encStringIsoInstance encDispatchAction := by polytime
  have hcos : ComputableInPolyTime
      (fun I : StringIsoInstance =>
        DispatchAction.cosetBranch (blockKernelGroup I.group (maxBlocks I.deg I.group I.window)))
      encStringIsoInstance encDispatchAction := by polytime
  have hseq : ComputableInPolyTime
      (fun I : StringIsoInstance =>
        DispatchAction.seq ⟨(seqSplitOrbits I).getD 0 [], (seqSplitOrbits I).tail⟩)
      encStringIsoInstance encDispatchAction := by polytime
  exact (h1.ite' hdone (h0.ite' hdone (heq1.ite' hcos hseq))).of_enc_eq fun I => by
    unfold luksDispatch
    by_cases hw : I.window.length ≤ 1
    · simp only [hw, decide_true, ↓reduceIte]
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hs : seqSplitOrbits I with
      | nil => simp only [List.length_nil, decide_true, ↓reduceIte]
      | cons o tl =>
        cases tl with
        | nil => simp only [List.length_cons, List.length_nil, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
        | cons o' os' =>
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_eq_right, List.getD_cons_zero, List.tail_cons]

/-- Every `.done` action returned by `luksDispatch` satisfies `GenCapCoset`. -/
theorem luksDispatch_done_genCap (I : StringIsoInstance) (ans : Option IsoCoset)
    (hd : luksDispatch I = .done ans) : GenCapCoset ans := by
  have hans : ans = baseAnswer I := by
    unfold luksDispatch at hd
    split_ifs at hd
    · exact (DispatchAction.done.inj hd).symm
    · cases hs : seqSplitOrbits I with
      | nil =>
        rw [hs] at hd
        exact (DispatchAction.done.inj hd).symm
      | cons o tl => cases tl <;> rw [hs] at hd <;> cases hd
  intro c hc
  subst hans
  have hlen := baseAnswer_autGens_length_le hc
  unfold baseAnswer at hc
  split_ifs at hc
  cases hc
  simpa only [Sims.generate_deg] using hlen

/-- Fuel-indexed recursive Luks string-isomorphism solver matching `luksDispatch` on valid
instances. -/
@[expose] def luksEval : ℕ → StringIsoInstance → Option IsoCoset
  | 0, I => baseAnswer I
  | fuel + 1, I =>
    if I.window.length ≤ 1 then baseAnswer I
    else match seqSplitOrbits I with
      | [] => baseAnswer I
      | [_] =>
        let K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
        let reps := Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !
        (reps.map fun r => luksEval fuel (branchInstance I K r)).foldl
          (mergeBranchAnswer I.deg) none
      | o :: os =>
        os.foldl (fun acc w => acc.bind fun c => luksEval fuel (seqNextInstance I w c))
          (luksEval fuel (withWindow I o))

/-- Total executable Luks string-isomorphism solver: returns `none` on malformed instances and
evaluates `luksEval (2 * I.window.length + 1) I` on valid instances. -/
@[expose] def luksSolve (I : StringIsoInstance) : Option IsoCoset :=
  if I.isValid then luksEval (2 * I.window.length + 1) I else none

/-- `luksSolve` returns `none` on every invalid `StringIsoInstance`. -/
theorem luksSolve_invalid {I : StringIsoInstance} (hI : ¬ I.Valid) : luksSolve I = none :=
  ite_eq_right fun h => hI ((StringIsoInstance.isValid_eq_true_iff I).1 h)

private theorem seqSplitOrbits_singleton_iff {I : StringIsoInstance} (hI : I.Valid)
    (htwo : 2 ≤ I.window.length) :
    (∃ o, seqSplitOrbits I = [o]) ↔ StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet := by
  obtain ⟨hperm, horb⟩ := seqSplitOrbits_spec hI
  constructor
  · rintro ⟨o, ho⟩
    have hset : I.windowSet = {i : Fin I.deg | i.val ∈ o} := Set.ext fun i =>
      (by simpa only [ho, List.flatten_singleton] using hperm : o.Perm I.window).mem_iff.symm
    exact hset ▸ (horb o (ho ▸ List.mem_cons_self)).2.2.2.2.1
  · intro htr
    cases hs : seqSplitOrbits I with
    | nil =>
      have hlen := hperm.length_eq
      rw [hs, List.flatten_nil, List.length_nil] at hlen
      omega
    | cons o₁ tl =>
      cases tl with
      | nil => exact ⟨o₁, rfl⟩
      | cons o₂ rest =>
        exfalso
        have ho₁ := horb o₁ (hs ▸ List.mem_cons_self)
        have ho₂ := horb o₂ (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨u₁, hu₁⟩ := List.exists_mem_of_ne_nil o₁ ho₁.1
        obtain ⟨u₂, hu₂⟩ := List.exists_mem_of_ne_nil o₂ ho₂.1
        obtain ⟨g, hg, hgu⟩ := StringIso.isTransitiveOn_iff.1 htr ⟨u₁, ho₁.2.2.1 u₁ hu₁⟩
          (hperm.mem_iff.1 (List.mem_flatten.2 ⟨o₁, hs ▸ List.mem_cons_self, hu₁⟩))
          ⟨u₂, ho₂.2.2.1 u₂ hu₂⟩
          (hperm.mem_iff.1
            (List.mem_flatten.2 ⟨o₂, hs ▸ List.mem_cons_of_mem _ List.mem_cons_self, hu₂⟩))
        have hu₂_o₁ : u₂ ∈ o₁ := by
          simpa only [Set.mem_ofPred_eq, hgu] using
            ho₁.2.2.2.1.apply_mem hg (u := ⟨u₁, ho₁.2.2.1 u₁ hu₁⟩) hu₁
        have hnd := hperm.nodup_iff.2 hI.window_nodup
        rw [hs, List.flatten_cons, List.nodup_append] at hnd
        exact hnd.2.2 u₂ hu₂_o₁ u₂ (List.mem_flatten.2 ⟨o₂, List.mem_cons_self, hu₂⟩) rfl

private theorem seqSplitOrbits_mem_length_lt {I : StringIsoInstance} (hI : I.Valid)
    {o₁ o₂ : List ℕ} {rest : List (List ℕ)} (hs : seqSplitOrbits I = o₁ :: o₂ :: rest)
    {w : List ℕ} (hw : w ∈ o₁ :: o₂ :: rest) : 1 ≤ w.length ∧ w.length < I.window.length := by
  obtain ⟨hperm, horb⟩ := seqSplitOrbits_spec hI
  have hsum : ((o₁ :: o₂ :: rest).map List.length).sum = I.window.length := by
    rw [← List.length_flatten, ← hs, hperm.length_eq]
  have hpos : ∀ u ∈ o₁ :: o₂ :: rest, 1 ≤ u.length := fun u hu =>
    Nat.pos_of_ne_zero (List.length_pos_iff.2 (horb u (hs ▸ hu)).1).ne'
  have h1 := hpos o₁ List.mem_cons_self
  have h2 := hpos o₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hpos w hw, hsum ▸ ?_⟩
  rcases List.mem_cons.1 hw with rfl | hw'
  · simp only [List.map_cons, List.sum_cons]; omega
  · rcases List.mem_cons.1 hw' with rfl | hw''
    · simp only [List.map_cons, List.sum_cons]; omega
    · have hle : w.length ≤ (rest.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨w, hw'', rfl⟩)
      simp only [List.map_cons, List.sum_cons]; omega

private theorem branch_not_transitive {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) {r : FinPerm} (hr_deg : r.deg = I.deg) (hr : r.Valid) :
    let bs := maxBlocks I.deg I.group I.window
    let K := blockKernelGroup I.group bs
    ∃ (_ : K.Valid) (hJ : (branchInstance I K r).Valid),
      ¬ StringIso.IsTransitiveOn ((branchInstance I K r).groupSubgroup hJ)
        (branchInstance I K r).windowSet := by
  dsimp only
  obtain ⟨hbs, -, _, hKv, h2bs, -, -, hKlen, -, -, hKle, hbinv⟩ :=
    blockKernelReduction_spec hI htr htwo
  have hJ := branchInstance_valid hI
    ((blockKernelGroup_deg I.group (maxBlocks I.deg I.group I.window)).trans hI.group_deg)
    hKv hKlen hKle hr_deg hr
  obtain ⟨hpermB, hneB⟩ := isBlockList_iff.1 hbs
  refine ⟨hKv, hJ, fun htrJ => ?_⟩
  rcases hbs_c : maxBlocks I.deg I.group I.window with _ | ⟨B₁, _ | ⟨B₂, _⟩⟩
  · rw [hbs_c] at h2bs; simp only [List.length_nil] at h2bs; omega
  · rw [hbs_c] at h2bs; simp only [List.length_cons, List.length_nil] at h2bs; omega
  · obtain ⟨u₁, hu₁⟩ := List.exists_mem_of_ne_nil B₁ (hneB B₁ (hbs_c ▸ List.mem_cons_self))
    obtain ⟨u₂, hu₂⟩ :=
      List.exists_mem_of_ne_nil B₂ (hneB B₂ (hbs_c ▸ List.mem_cons_of_mem _ List.mem_cons_self))
    have hB₁ := hbinv B₁ (hbs_c ▸ List.mem_cons_self)
    have hB₂ := hbinv B₂ (hbs_c ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨g, hg, hgu⟩ := StringIso.isTransitiveOn_iff.1 htrJ ⟨u₁, hB₁.2.1 u₁ hu₁⟩
      (hpermB.mem_iff.1 (List.mem_flatten.2 ⟨B₁, hbs_c ▸ List.mem_cons_self, hu₁⟩))
      ⟨u₂, hB₂.2.1 u₂ hu₂⟩
      (hpermB.mem_iff.1
        (List.mem_flatten.2 ⟨B₂, hbs_c ▸ List.mem_cons_of_mem _ List.mem_cons_self, hu₂⟩))
    dsimp only [branchInstance] at g hg hgu
    have hu₂B₁ : u₂ ∈ B₁ := by
      have h1 := hB₁.2.2.apply_mem hg (u := ⟨u₁, hB₁.2.1 u₁ hu₁⟩) hu₁
      have hval : (g ⟨u₁, hB₁.2.1 u₁ hu₁⟩).val = u₂ := congrArg Fin.val hgu
      rw [← hval]
      exact h1
    have hnd := hpermB.nodup_iff.2 hI.window_nodup
    rw [hbs_c, List.flatten_cons, List.nodup_append] at hnd
    exact hnd.2.2 u₂ hu₂B₁ u₂ (List.mem_flatten.2 ⟨B₂, List.mem_cons_self, hu₂⟩) rfl

private theorem branch_orbits_in_blocks {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) {r : FinPerm} (hr_deg : r.deg = I.deg) (hr : r.Valid) :
    let bs := maxBlocks I.deg I.group I.window
    let K := blockKernelGroup I.group bs
    ∃ (_ : K.Valid) (_ : (branchInstance I K r).Valid),
      (∃ o₁ o₂ rest, seqSplitOrbits (branchInstance I K r) = o₁ :: o₂ :: rest) ∧
      ∀ o ∈ seqSplitOrbits (branchInstance I K r),
        1 ≤ o.length ∧ ∀ b ∈ bs, o.length ≤ b.length := by
  classical
  obtain ⟨hbs, -, _, _, h2bs, hbmul, -, -, -, -, -, hbinv⟩ := blockKernelReduction_spec hI htr htwo
  obtain ⟨hKv, hJ, hnot_tr⟩ := branch_not_transitive hI htr htwo hr_deg hr
  obtain ⟨hpermO, horbO⟩ := seqSplitOrbits_spec hJ
  refine ⟨hKv, hJ, ?_, fun o ho => ?_⟩
  · rcases hs : seqSplitOrbits (branchInstance I _ r) with _ | ⟨o₁, _ | ⟨o₂, rest⟩⟩
    · have hlen := hpermO.length_eq
      rw [hs] at hlen
      simp only [List.flatten_nil, List.length_nil, branchInstance] at hlen; omega
    · exact absurd ((seqSplitOrbits_singleton_iff hJ htwo).1 ⟨o₁, hs⟩) hnot_tr
    · exact ⟨o₁, o₂, rest, rfl⟩
  · obtain ⟨hneO, hndO, hltO, -, htrO, -⟩ := horbO o ho
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil o hneO
    obtain ⟨B, hB, huB⟩ := List.mem_flatten.1 ((isBlockList_iff.1 hbs).1.mem_iff.2
      (hpermO.mem_iff.1 (List.mem_flatten.2 ⟨o, ho, hu⟩)))
    have hleB : o.length ≤ B.length := by
      simpa only [List.toFinset_card_of_nodup hndO, List.toFinset_card_of_nodup (hbinv B hB).1]
        using Finset.card_le_card (s := o.toFinset) (t := B.toFinset) fun v hv => by
          obtain ⟨g, hg, hgv⟩ := StringIso.isTransitiveOn_iff.1 htrO ⟨u, hltO u hu⟩ hu
            ⟨v, hltO v (List.mem_toFinset.1 hv)⟩ (List.mem_toFinset.1 hv)
          exact List.mem_toFinset.2 ((show (g ⟨u, hltO u hu⟩).val = v from congrArg Fin.val hgv) ▸
            (hbinv B hB).2.2.apply_mem hg (u := ⟨u, hltO u hu⟩) huB)
    exact ⟨Nat.pos_of_ne_zero (List.length_pos_iff.2 hneO).ne', fun b hb =>
      (Nat.eq_of_mul_eq_mul_right (by omega) ((hbmul B hB).trans (hbmul b hb).symm)) ▸ hleB⟩

private theorem blockKernel_block_params {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) :
    let bs := maxBlocks I.deg I.group I.window
    ∃ B₀ ∈ bs, 1 ≤ B₀.length ∧ B₀.length * bs.length = I.window.length ∧
      bs.length ≤ I.window.length := by
  dsimp only
  obtain ⟨hbs, -, _, _, h2bs, hbmul, -, -, -, -, -, -⟩ := blockKernelReduction_spec hI htr htwo
  obtain ⟨B₀, hB₀⟩ := List.exists_mem_of_ne_nil (maxBlocks I.deg I.group I.window)
    (fun h => by rw [h] at h2bs; simp at h2bs)
  have hb_pos : 1 ≤ B₀.length :=
    Nat.pos_of_ne_zero (List.length_pos_iff.2 ((isBlockList_iff.1 hbs).2 B₀ hB₀)).ne'
  have hmul := hbmul B₀ hB₀
  exact ⟨B₀, hB₀, hb_pos, hmul, by nlinarith⟩

private theorem blockKernel_index_le_factorial {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) :
    let bs := maxBlocks I.deg I.group I.window
    let K := blockKernelGroup I.group bs
    ∀ (hKv : K.Valid),
      Nat.card (I.groupSubgroup hI) /
        Nat.card (K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv) ≤
      bs.length ! ∧ bs.length ! ≤ I.window.length ! := by
  dsimp only
  obtain ⟨-, -, hQv, hKv', -, -, -, -, -, hcard, -, -⟩ := blockKernelReduction_spec hI htr htwo
  obtain ⟨-, -, -, -, hbs_le⟩ := blockKernel_block_params hI htr htwo
  intro hKv
  have hQ_le : Nat.card ((blockActionGroup (maxBlocks I.deg I.group I.window) I.group).toSubgroupAt
      (blockActionGroup_deg _ I.group) hQv) ≤ (maxBlocks I.deg I.group I.window).length ! := by
    calc Nat.card _ ≤ Nat.card (Perm (Fin (maxBlocks I.deg I.group I.window).length)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = (maxBlocks I.deg I.group I.window).length ! := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hdiv : Nat.card (I.groupSubgroup hI) /
      Nat.card ((blockKernelGroup I.group (maxBlocks I.deg I.group I.window)).toSubgroupAt
        ((blockKernelGroup_deg I.group _).trans hI.group_deg) hKv) =
      Nat.card ((blockActionGroup (maxBlocks I.deg I.group I.window) I.group).toSubgroupAt
        (blockActionGroup_deg _ I.group) hQv) := by
    rw [← hcard, Nat.mul_div_cancel _ Nat.card_pos]
  exact ⟨hdiv ▸ hQ_le, Nat.factorial_le hbs_le⟩

/-- On a valid nilpotent `StringIsoInstance` with a nonempty transitive window, the maximal
block-system kernel `K` has exact index `[G : K] = bs.length` in `G`. -/
theorem blockKernel_index_eq_of_nilpotent {I : StringIsoInstance} (hI : I.Valid)
    [Group.IsNilpotent (I.groupSubgroup hI)]
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (hone : 1 ≤ I.window.length) :
    let bs := maxBlocks I.deg I.group I.window
    let K := blockKernelGroup I.group bs
    ∀ (hKv : K.Valid),
      Nat.card (I.groupSubgroup hI) /
        Nat.card (K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv) =
      bs.length := by
  dsimp only
  by_cases htwo : 2 ≤ I.window.length
  · obtain ⟨hbs, hpb, hQv, _, h2bs, -, -, -, hprim, hcard, -, -⟩ :=
      blockKernelReduction_spec hI htr htwo
    intro hKv
    have hQeq := toSubgroupAt_blockActionGroup hI.group_deg hI.group_valid hI.window_nodup
      hI.window_lt hbs hpb
    let f := blockHom hI.window_nodup hI.window_lt hbs hpb
    have hfnil : Group.IsNilpotent f.range :=
      Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    have : Group.IsNilpotent
        ((blockActionGroup (maxBlocks I.deg I.group I.window) I.group).toSubgroupAt
          (blockActionGroup_deg _ I.group) hQv) := hQeq.symm ▸ hfnil
    have : Nonempty (Fin (maxBlocks I.deg I.group I.window).length) := ⟨⟨0, by omega⟩⟩
    have hQcard := Cslib.GroupTheory.Perm.card_eq_of_isPreprimitive_of_isNilpotent
      ((blockActionGroup (maxBlocks I.deg I.group I.window) I.group).toSubgroupAt
        (blockActionGroup_deg _ I.group) hQv) hprim
    rw [← hcard, Nat.mul_div_cancel _ Nat.card_pos, hQcard, Nat.card_fin]
  · intro hKv
    have ⟨u, hw⟩ : ∃ u, I.window = [u] := by
      rcases hwin : I.window with _ | ⟨u, _ | ⟨v, tl⟩⟩
      · simp only [hwin, List.length_nil] at hone; omega
      · exact ⟨u, rfl⟩
      · simp only [hwin, List.length_cons] at htwo; omega
    have hu : u < I.deg := hI.window_lt u (hw ▸ List.mem_cons_self)
    have hbs_eq : maxBlocks I.deg I.group I.window = [[u]] := by
      simp only [hw, maxBlocks, maxLabels, List.foldl_cons, List.foldl_nil, maxBlocksStep,
        ↓reduceIte, blocksOf, leaders, discreteLabels_getD hu, List.filter_cons, decide_true,
        List.filter_nil, List.map_cons, List.map_nil]
    have hbs : IsBlockList I.window (maxBlocks I.deg I.group I.window) :=
      isBlockList_iff.2 ⟨by rw [hbs_eq, hw, List.flatten_singleton],
        fun b hb => by rw [hbs_eq, List.mem_singleton] at hb; simp [hb]⟩
    have hset : blockSets I.deg (maxBlocks I.deg I.group I.window) = [I.windowSet] := by
      rw [hbs_eq]
      simp only [blockSets, List.map_cons, List.map_nil, StringIsoInstance.windowSet, hw]
    have hpb : StringIso.PermutesBlocks (I.groupSubgroup hI)
        (blockSets I.deg (maxBlocks I.deg I.group I.window)) :=
      StringIso.permutesBlocks_iff.2 fun g hg B hB => by
        rw [hset] at hB ⊢
        rw [List.mem_singleton] at hB
        exact ⟨I.windowSet, List.mem_cons_self,
          fun x hx => hI.isInvariant_windowSet.apply_mem hg (hB ▸ hx)⟩
    have hkeq : StringIso.blockKernel (I.groupSubgroup hI)
        (blockSets I.deg (maxBlocks I.deg I.group I.window)) = I.groupSubgroup hI :=
      le_antisymm (StringIso.blockKernel_le _ _) fun g hg =>
        StringIso.mem_blockKernel.2 ⟨hg, fun B hB x => by
          rw [hset, List.mem_singleton] at hB
          subst hB
          exact ⟨fun hgx => by
              simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
                hI.isInvariant_windowSet.apply_mem ((I.groupSubgroup hI).inv_mem hg) hgx,
            fun hx => hI.isInvariant_windowSet.apply_mem hg hx⟩⟩
    have hsub := (toSubgroupAt_blockKernelGroup hI.group_deg hI.group_valid hI.window_nodup
      hI.window_lt hbs hpb).trans hkeq
    rw [show (blockKernelGroup I.group (maxBlocks I.deg I.group I.window)).toSubgroupAt _ hKv =
        I.groupSubgroup hI from hsub, Nat.div_self Nat.card_pos, hbs_eq, List.length_singleton]

private theorem blockKernel_branchCover {I : StringIsoInstance} (hI : I.Valid)
    (htr : StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet)
    (htwo : 2 ≤ I.window.length) :
    let K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
    BranchCover I hI K (Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !) := by
  dsimp only
  set bs := maxBlocks I.deg I.group I.window
  set K := blockKernelGroup I.group bs
  have hK : ∃ hKv : K.Valid, K.gens.length ≤ I.deg ^ 2 ∧
      K.toSubgroupAt ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hKv ≤
        I.groupSubgroup hI := by
    obtain ⟨-, -, _, hKv, -, -, -, hKlen, -, -, hKle, -⟩ := blockKernelReduction_spec hI htr htwo
    exact ⟨hKv, hKlen, hKle⟩
  have hidx := blockKernel_index_le_factorial hI htr htwo hK.choose
  exact branchCover_cosetRepsBounded hI
    ((blockKernelGroup_deg I.group bs).trans hI.group_deg) hK.choose hK.choose_spec.1
    hK.choose_spec.2 (hidx.1.trans hidx.2)

/-! ### 2. Soundness, fuel independence, and recursive equations for `luksSolve` -/

open Classical in
private noncomputable def minFuel (I : StringIsoInstance) (hI : I.Valid) : ℕ :=
  if StringIso.IsTransitiveOn (I.groupSubgroup hI) I.windowSet then 2 * I.window.length + 1
  else 2 * I.window.length

private theorem minFuel_le (I : StringIsoInstance) (hI : I.Valid) :
    minFuel I hI ≤ 2 * I.window.length + 1 := by
  unfold minFuel
  split_ifs <;> omega

private theorem seqFold_sound_and_eq {s₁ s₂ : StringIsoInstance → Option IsoCoset} :
    ∀ (ws : List (List ℕ)) (I : StringIsoInstance) (hI : I.Valid),
      (∀ u : Fin I.deg, u.val ∈ I.window ↔ u.val ∈ ws.flatten) →
      (∀ w ∈ ws, w.Nodup ∧ (∀ u ∈ w, u < I.deg) ∧
        StringIso.IsInvariant (I.groupSubgroup hI) {i : Fin I.deg | i.val ∈ w}) →
      (∀ J (hJ : J.Valid), J.deg = I.deg → J.window ∈ ws →
        IsValidAnswer J hJ (s₁ J) ∧ s₁ J = s₂ J) →
      IsValidAnswer I hI
        (ws.foldl (fun a w => a.bind fun c => s₁ (seqNextInstance I w c))
          (some ⟨I.deg, I.cosetRep, I.group⟩)) ∧
      ws.foldl (fun a w => a.bind fun c => s₁ (seqNextInstance I w c))
          (some ⟨I.deg, I.cosetRep, I.group⟩) =
        ws.foldl (fun a w => a.bind fun c => s₂ (seqNextInstance I w c))
          (some ⟨I.deg, I.cosetRep, I.group⟩)
  | [], I, hI, hcov, _, _ => by
    have hwin : I.windowSet = ∅ := Set.eq_empty_iff_forall_notMem.2 fun u hu => by
      simpa only [List.flatten_nil, List.not_mem_nil] using (hcov u).1 hu
    refine ⟨?_, rfl⟩
    rw [List.foldl_nil, isValidAnswer_some_iff]
    exact ⟨rfl, ⟨hI.cosetRep_deg, hI.cosetRep_valid, hI.group_deg, hI.group_valid,
      hI.group_gens_length_le⟩, by rw [StringIsoInstance.solutionSet, hwin,
        StringIso.iso_empty_window]; rfl⟩
  | w :: ws, I, hI, hcov, hws, hsub => by
    obtain ⟨hnd, hlt, hinv⟩ := hws w List.mem_cons_self
    have hws' := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    have h₁ := withWindow_valid hI hnd hlt hinv
    obtain ⟨hsol₁, heq₁⟩ := hsub (withWindow I w) h₁ rfl List.mem_cons_self
    have hsplit : I.windowSet =
        {i : Fin I.deg | i.val ∈ w} ∪ {i : Fin I.deg | i.val ∈ ws.flatten.dedup} := Set.ext fun u =>
      by simp only [StringIsoInstance.windowSet, Set.mem_union, Set.mem_ofPred_eq, hcov u,
        List.flatten_cons, List.mem_append, List.mem_dedup]
    simp only [List.foldl_cons, Option.bind_some]
    change IsValidAnswer I hI
        (ws.foldl (fun a w' => a.bind fun c => s₁ (seqNextInstance I w' c)) (s₁ (withWindow I w))) ∧
      ws.foldl (fun a w' => a.bind fun c => s₁ (seqNextInstance I w' c)) (s₁ (withWindow I w)) =
        ws.foldl (fun a w' => a.bind fun c => s₂ (seqNextInstance I w' c)) (s₂ (withWindow I w))
    rw [← heq₁]
    rcases hs : s₁ (withWindow I w) with _ | c₁
    · have hnone (s : StringIsoInstance → Option IsoCoset) : ∀ l : List (List ℕ),
          l.foldl (fun a w' => a.bind fun c => s (seqNextInstance I w' c)) none = none := fun l =>
        by induction l with | nil => rfl | cons _ _ ih => exact ih
      rw [hnone s₁, hnone s₂]
      exact ⟨seqCombine_none hI hsplit h₁ (hs ▸ hsol₁), rfl⟩
    · have h₂ := seqNextInstance_valid hI h₁ (hs ▸ hsol₁) (List.nodup_dedup _)
        (fun u hu => let ⟨w', hw', hu'⟩ := List.mem_flatten.1 (List.mem_dedup.1 hu)
          (hws' w' hw').2.1 u hu')
        (StringIso.isInvariant_iff.2 fun g hg u hu =>
          let ⟨w', hw', hu'⟩ := List.mem_flatten.1 (List.mem_dedup.1 hu)
          List.mem_dedup.2 (List.mem_flatten.2 ⟨w', hw', (hws' w' hw').2.2.apply_mem hg hu'⟩))
      obtain ⟨hdeg₁, hc₁, -⟩ := isValidAnswer_some_iff.1 (hs ▸ hsol₁)
      obtain ⟨hih_val, hih_eq⟩ := seqFold_sound_and_eq ws (seqNextInstance I ws.flatten.dedup c₁) h₂
        (fun _ => List.mem_dedup)
        (fun w' hw' => ⟨(hws' w' hw').1, (hws' w' hw').2.1,
          (hws' w' hw').2.2.mono ((hs ▸ hsol₁).subgroup_le hdeg₁ hc₁)⟩)
        (fun J hJ hJd hJw => hsub J hJ hJd (List.mem_cons_of_mem _ hJw))
      have hc₁_eq : (⟨I.deg, c₁.rep, c₁.autGens⟩ : IsoCoset) = c₁ :=
        IsoCoset.ext hdeg₁.symm rfl rfl
      simp only [seqNextInstance, hc₁_eq] at hih_val hih_eq
      exact ⟨seqCombine_some hI hsplit h₁ (hs ▸ hsol₁) h₂ hih_val, hih_eq⟩

private theorem luksEval_sound_and_fuelIndep (m : ℕ) :
    ∀ (I : StringIsoInstance) (hI : I.Valid), minFuel I hI ≤ m →
      IsValidAnswer I hI (luksEval (minFuel I hI) I) ∧
      ∀ fuel, minFuel I hI ≤ fuel → luksEval fuel I = luksEval (minFuel I hI) I := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro I hI hm
  by_cases hw : I.window.length ≤ 1
  · have hb : ∀ f, luksEval f I = baseAnswer I := fun
      | 0 => rfl | f + 1 => by simp only [luksEval, hw, ↓reduceIte]
    exact ⟨hb _ ▸ baseAnswer_isValidAnswer hI (fixesPointwise_of_length_le_one hI hw),
      fun f _ => (hb f).trans (hb _).symm⟩
  · have htwo : 2 ≤ I.window.length := by omega
    obtain ⟨hperm, horb⟩ := seqSplitOrbits_spec hI
    rcases hs : seqSplitOrbits I with _ | ⟨o₁, _ | ⟨o₂, rest⟩⟩
    · exact absurd
        (by simpa only [hs, List.flatten_nil, List.length_nil] using hperm.length_eq) (by omega)
    · have htr := (seqSplitOrbits_singleton_iff hI htwo).1 ⟨o₁, hs⟩
      have hmfI : minFuel I hI = 2 * I.window.length + 1 := by simp only [minFuel, htr, ↓reduceIte]
      set K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
      have hbc := blockKernel_branchCover hI htr htwo
      set reps := Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !
      have hbr (i : Fin reps.length) :
          let J := branchInstance I K reps[i.val]
          IsValidAnswer J (hbc.branch_valid i) (luksEval (2 * I.window.length) J) ∧
            ∀ f, 2 * I.window.length ≤ f → luksEval f J = luksEval (2 * I.window.length) J := by
        have hrv := hbc.reps_valid _ (List.getElem_mem i.isLt)
        obtain ⟨_, _, hnt⟩ := branch_not_transitive hI htr htwo hrv.1 hrv.2
        have hmfJ : minFuel (branchInstance I K reps[i.val]) (hbc.branch_valid i) =
            2 * I.window.length := ite_eq_right fun h => absurd h hnt
        simpa only [hmfJ] using ih (minFuel (branchInstance I K reps[i.val]) (hbc.branch_valid i))
          (by linarith [hmfJ]) (branchInstance I K reps[i.val]) (hbc.branch_valid i) le_rfl
      rw [hmfI]
      constructor
      · simpa only [luksEval, hw, ↓reduceIte, hs] using foldl_mergeBranchAnswer_isValidAnswer hbc
          (List.length_map _) fun i => by simpa only [List.getElem_map] using (hbr i).1
      · rintro (_ | f') hf
        · omega
        · simp only [luksEval, hw, ↓reduceIte, hs]
          exact congrArg (List.foldl (mergeBranchAnswer I.deg) none)
            (List.ext_getElem (by simp only [List.length_map]) fun j hj _ => by
              simpa only [List.getElem_map] using
                (hbr ⟨j, by simpa only [List.length_map] using hj⟩).2 f' (by omega))
    · have hmfI : minFuel I hI = 2 * I.window.length := ite_eq_right fun ht =>
        ((seqSplitOrbits_singleton_iff hI htwo).2 ht).elim fun _ ho =>
          List.cons_ne_nil _ _ (List.cons.inj (hs.symm.trans ho)).2
      have hsf (f : ℕ) (hf : 2 * I.window.length - 1 ≤ f) :=
        seqFold_sound_and_eq (s₁ := luksEval f) (s₂ := luksEval (2 * I.window.length - 1))
          (o₁ :: o₂ :: rest) I hI (fun u => (hs ▸ hperm).mem_iff.symm)
          (fun w hw' => (fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩) (horb w (hs ▸ hw')))
          fun J hJ _ hJw => by
            have hlt := (seqSplitOrbits_mem_length_lt hI hs hJw).2
            have hmfJ := minFuel_le J hJ
            obtain ⟨hsJ, hiJ⟩ := ih (minFuel J hJ) (by omega) J hJ le_rfl
            exact ⟨(hiJ f (by omega)).symm ▸ hsJ,
              (hiJ f (by omega)).trans (hiJ (2 * I.window.length - 1) (by omega)).symm⟩
      rw [show minFuel I hI = (2 * I.window.length - 1) + 1 by omega]
      refine ⟨by simpa only [luksEval, hw, ↓reduceIte, hs, List.foldl_cons, Option.bind_some,
        seqNextInstance, withWindow] using (hsf _ le_rfl).1,
        fun
          | 0, hf => absurd hf (by omega)
          | f' + 1, hf => by
            simpa only [luksEval, hw, ↓reduceIte, hs, List.foldl_cons, Option.bind_some,
              seqNextInstance, withWindow] using (hsf f' (by omega)).2⟩

private theorem luksSolve_eq_luksEval {I : StringIsoInstance} (hI : I.Valid) {f : ℕ}
    (hf : minFuel I hI ≤ f) : luksSolve I = luksEval f I := by
  unfold luksSolve
  rw [ite_eq_left ((StringIsoInstance.isValid_eq_true_iff I).2 hI)]
  have hi := (luksEval_sound_and_fuelIndep (minFuel I hI) I hI le_rfl).2
  exact (hi _ (minFuel_le I hI)).trans (hi f hf).symm

/-- **End-to-end soundness of `luksSolve`:** on every valid `StringIsoInstance`, `luksSolve I`
computes the exact string-isomorphism coset with `autGens.gens.length ≤ I.deg ^ 2`. -/
theorem luksSolve_isValidAnswer {I : StringIsoInstance} (hI : I.Valid) :
    IsValidAnswer I hI (luksSolve I) := by
  rw [luksSolve_eq_luksEval hI le_rfl]
  exact (luksEval_sound_and_fuelIndep (minFuel I hI) I hI le_rfl).1

/-- Unconditional Schreier-Sims generator cap on `luksSolve`. -/
theorem luksSolve_autGens_length_le {I : StringIsoInstance} {c : IsoCoset}
    (hc : luksSolve I = some c) : c.autGens.gens.length ≤ I.deg ^ 2 := by
  by_cases hI : I.Valid
  · exact (hc ▸ luksSolve_isValidAnswer hI).autGens_length_le
  · rw [luksSolve_invalid hI] at hc
    cases hc

/-- Base-case unfolding equation of `luksSolve` on valid windows of size `≤ 1`. -/
theorem luksSolve_base {I : StringIsoInstance} (hI : I.Valid) (hw : I.window.length ≤ 1) :
    luksSolve I = baseAnswer I := by
  rw [luksSolve_eq_luksEval hI (minFuel_le I hI)]
  simp only [luksEval, hw, ↓reduceIte]

/-- Orbit-splitting unfolding equation of `luksSolve` on intransitive valid windows. -/
theorem luksSolve_seq {I : StringIsoInstance} (hI : I.Valid)
    {o₁ o₂ : List ℕ} {rest : List (List ℕ)} (hs : seqSplitOrbits I = o₁ :: o₂ :: rest) :
    luksSolve I =
      (o₂ :: rest).foldl (fun acc w => acc.bind fun c => luksSolve (seqNextInstance I w c))
        (luksSolve (withWindow I o₁)) := by
  have hnot1 : ¬ I.window.length ≤ 1 := by
    have := seqSplitOrbits_mem_length_lt hI hs List.mem_cons_self
    omega
  obtain ⟨hperm, horb⟩ := seqSplitOrbits_spec hI
  have heq := (seqFold_sound_and_eq (s₁ := luksEval (2 * I.window.length)) (s₂ := luksSolve)
    (o₁ :: o₂ :: rest) I hI (fun u => (hs ▸ hperm).mem_iff.symm)
    (fun w hw => let h := horb w (hs ▸ hw); ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
    fun J hJ _ hJw => by
      have hlt := (seqSplitOrbits_mem_length_lt hI hs hJw).2
      have hmf := minFuel_le J hJ
      have hsr := luksSolve_eq_luksEval hJ (by omega : minFuel J hJ ≤ 2 * I.window.length)
      exact ⟨hsr ▸ luksSolve_isValidAnswer hJ, hsr.symm⟩).2
  rw [luksSolve_eq_luksEval hI (minFuel_le I hI)]
  simpa only [luksEval, hnot1, ↓reduceIte, hs, List.foldl_cons, Option.bind_some,
    seqNextInstance, withWindow] using heq

/-- Coset-branching unfolding equation of `luksSolve` on transitive valid windows of size `≥ 2`. -/
theorem luksSolve_cosetBranch {I : StringIsoInstance} (hI : I.Valid)
    (htwo : 2 ≤ I.window.length) {o : List ℕ} (hs : seqSplitOrbits I = [o]) :
    let K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
    let reps := Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !
    luksSolve I =
      (reps.map fun r => luksSolve (branchInstance I K r)).foldl
        (mergeBranchAnswer I.deg) none := by
  have hnot1 : ¬ I.window.length ≤ 1 := by omega
  have htr := (seqSplitOrbits_singleton_iff hI htwo).1 ⟨o, hs⟩
  set K := blockKernelGroup I.group (maxBlocks I.deg I.group I.window)
  have hbc := blockKernel_branchCover hI htr htwo
  set reps := Sims.cosetRepsBounded (Sims.generate I.group) K I.window.length !
  rw [luksSolve_eq_luksEval hI (minFuel_le I hI)]
  simp only [luksEval, hnot1, ↓reduceIte, hs, K]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map]) fun j hj _ => ?_
  simp only [List.getElem_map]
  have hjr : j < reps.length := by simpa only [List.length_map] using hj
  obtain ⟨_, _, hnt⟩ := branch_not_transitive hI htr htwo
    (hbc.reps_valid _ (List.getElem_mem hjr)).1 (hbc.reps_valid _ (List.getElem_mem hjr)).2
  have hmfJ : minFuel (branchInstance I K reps[j]) (hbc.branch_valid ⟨j, hjr⟩) =
      2 * I.window.length := ite_eq_right fun h => absurd h hnt
  exact (luksSolve_eq_luksEval (hbc.branch_valid ⟨j, hjr⟩) hmfJ.le).symm

/-! ### 3. Uniform monomial bit-length bounds on valid instances and trampoline frames -/

private theorem length_encFinPerm_le {n : ℕ} {p : FinPerm} (hd : p.deg = n) (hv : p.Valid) :
    (encFinPerm p).length ≤ 4 * (n + 1) ^ 2 := by
  have himg := length_encList_le encUnary p.img (b := n) fun x hx => by
    have := hv.2.2 x hx; enc_len
  rw [hv.1, hd] at himg
  have hlen : (encFinPerm p).length = 2 * p.deg + 1 + (encList encUnary p.img).length := by
    enc_len [encFinPerm_apply, encFinPermFields]
  nlinarith [show (n + 1) ^ 2 = (n + 1) * (n + 1) by ring]

private theorem length_encPermGroupGen_le {n : ℕ} {G : PermGroupGen} (hd : G.deg = n) (hv : G.Valid)
    (hlen : G.gens.length ≤ n ^ 2) : (encPermGroupGen G).length ≤ 12 * (n + 1) ^ 4 := by
  have hgs := (length_encList_le encFinPerm G.gens (b := 4 * (n + 1) ^ 2) fun g hg =>
    length_encFinPerm_le ((hv g hg).1.trans hd) (hv g hg).2).trans
    (Nat.mul_le_mul_right _ hlen)
  have hge : (encPermGroupGen G).length = 2 * G.deg + 1 + (encList encFinPerm G.gens).length := by
    enc_len [encPermGroupGen_apply, encPermGroupGenFields]
  have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : n ^ 2 * (2 * (4 * (n + 1) ^ 2) + 1) ≤ (n + 1) ^ 2 * (9 * (n + 1) ^ 2) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have h4 : (n + 1) ^ 2 * (9 * (n + 1) ^ 2) = 9 * (n + 1) ^ 4 := by ring
  have h5 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  omega

private theorem retStateBound_le (n : ℕ) : retStateBound n ≤ 50 * (n + 1) ^ 4 := by
  dsimp only [retStateBound]
  have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hP : 2 * n + 1 + n * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
  have hsq : n ^ 2 * (2 * (2 * n + 1 + n * (2 * n + 1)) + 1) ≤ 7 * (n + 1) ^ 4 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : n ≤ n + 1) 2)
      (by omega : 2 * (2 * n + 1 + n * (2 * n + 1)) + 1 ≤ 7 * (n + 1) ^ 2)).trans_eq (by ring)
  have h24 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h14 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) _
  omega

private def strEncLen (I : StringIsoInstance) : ℕ :=
  (encList encUnary I.firstStr).length + (encList encUnary I.secondStr).length

private theorem length_encStringIsoInstance_eq (I : StringIsoInstance) :
    (encStringIsoInstance I).length =
      2 * I.deg + 1 + (2 * (encList encUnary I.firstStr).length + 1 +
        (2 * (encList encUnary I.secondStr).length + 1 +
          (2 * (encList encUnary I.window).length + 1 +
            (2 * (encFinPerm I.cosetRep).length + 1 + (encPermGroupGen I.group).length)))) := by
  enc_len [encStringIsoInstance_apply, encStringIsoInstanceFields]

private theorem length_encStringIsoInstance_le {n S : ℕ} {I : StringIsoInstance} (hI : I.Valid)
    (hn : I.deg = n) (hS : strEncLen I ≤ S) :
    (encStringIsoInstance I).length ≤ 40 * (n + S + 1) ^ 4 := by
  have hw := (length_encList_le encUnary I.window (b := n) fun u hu => by
    have := hI.window_lt u hu; enc_len).trans
    (Nat.mul_le_mul_right _ (hn ▸ List.length_le_of_nodup_lt hI.window_nodup hI.window_lt))
  have hr := length_encFinPerm_le (hI.cosetRep_deg.trans hn) hI.cosetRep_valid
  have hg := length_encPermGroupGen_le (hI.group_deg.trans hn) hI.group_valid
    (hn ▸ hI.group_gens_length_le)
  have he := length_encStringIsoInstance_eq I
  have h1 : (n + 1) ^ 2 ≤ (n + S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h2 : (n + 1) ^ 4 ≤ (n + S + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h3 : n * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
  have h4 : n + S + 1 ≤ (n + S + 1) ^ 4 := Nat.le_self_pow (by decide) _
  unfold strEncLen at hS; omega

private theorem deg_and_strs_le_length_enc (I : StringIsoInstance) :
    I.deg ≤ (encStringIsoInstance I).length ∧ strEncLen I ≤ (encStringIsoInstance I).length := by
  have he := length_encStringIsoInstance_eq I
  unfold strEncLen; omega

private theorem length_encBlockList_le {n : ℕ} {bs : List (List ℕ)} (hlen : bs.length ≤ n)
    (hmem : ∀ b ∈ bs, b.Nodup ∧ ∀ u ∈ b, u < n) :
    (encBlockList bs).length ≤ 7 * (n + 1) ^ 3 := by
  have hb := (length_encList_le (encList encUnary) bs (b := n * (2 * n + 1)) fun b hb =>
    (length_encList_le encUnary b (b := n) fun u hu => by
      have := (hmem b hb).2 u hu; enc_len).trans (Nat.mul_le_mul_right _
        (List.length_le_of_nodup_lt (hmem b hb).1 (hmem b hb).2))).trans
    (Nat.mul_le_mul_right _ hlen)
  have h1 : n * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : n * (2 * (n * (2 * n + 1)) + 1) ≤ (n + 1) * (7 * (n + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (n + 1) * (7 * (n + 1) ^ 2) = 7 * (n + 1) ^ 3 := by ring
  unfold encBlockList; omega

private theorem cosetStepSlack_le {n : ℕ} {G : PermGroupGen} (hd : G.deg = n) (hv : G.Valid) :
    Sims.cosetStepSlack (Sims.generate G) ≤ 6000 * (n + 1) ^ 10 := by
  have hG' : (encPermGroupGen (Sims.generate G)).length ≤ 12 * (n + 1) ^ 4 :=
    length_encPermGroupGen_le ((Sims.generate_deg G).trans hd) (Sims.generate_valid hv)
      (hd ▸ Sims.generate_gens_length_le G)
  have hgl : (Sims.generate G).gens.length ≤ (n + 1) ^ 2 :=
    (hd ▸ Sims.generate_gens_length_le G).trans (Nat.pow_le_pow_left (by omega) 2)
  have hp4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hL2 : (encPermGroupGen (Sims.generate G)).length *
        (2 * (encPermGroupGen (Sims.generate G)).length + 1) ≤
      12 * (n + 1) ^ 4 * (25 * (n + 1) ^ 4) := Nat.mul_le_mul hG' (by omega)
  have h8 : 12 * (n + 1) ^ 4 * (25 * (n + 1) ^ 4) = 300 * (n + 1) ^ 8 := by ring
  have h48 : (n + 1) ^ 4 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h18 : 1 ≤ (n + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
  unfold Sims.cosetStepSlack
  exact (Nat.mul_le_mul hgl (by omega : _ ≤ 6000 * (n + 1) ^ 8)).trans_eq (by ring)

private theorem exists_cosetStart_enc_length_le :
    ∃ c₀ d₀ : ℕ, 10 ≤ d₀ ∧ ∀ n G K, G.deg = n → G.Valid → G.gens.length ≤ n ^ 2 →
      K.deg = n → K.Valid → K.gens.length ≤ n ^ 2 →
      (Sims.encCosetTrampoline (Sims.CosetTrampoline.init G K)).length ≤ c₀ * (n + 1) ^ d₀ := by
  have hcomp : ComputableInPolyTime
      (fun p : PermGroupGen × PermGroupGen => Sims.CosetTrampoline.init p.1 p.2)
      (encProd encPermGroupGen encPermGroupGen) Sims.encCosetTrampoline := by polytime
  obtain ⟨c, d, hle⟩ := hcomp.polyBounded_length.exists_le
  refine ⟨c * 38 ^ d, max 10 (4 * d), le_max_left _ _, fun n G K hGd hGv hGl hKd hKv hKl => ?_⟩
  have hG := length_encPermGroupGen_le hGd hGv hGl
  have hK := length_encPermGroupGen_le hKd hKv hKl
  have h14 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hp : (encProd encPermGroupGen encPermGroupGen (G, K)).length + 1 ≤ 38 * (n + 1) ^ 4 := by
    have : (encProd encPermGroupGen encPermGroupGen (G, K)).length =
        2 * (encPermGroupGen G).length + 1 + (encPermGroupGen K).length := by enc_len
    omega
  exact (hle (G, K)).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left hp d)).trans
    ((by rw [mul_pow, ← pow_mul]; ring : c * (38 * (n + 1) ^ 4) ^ d =
      c * 38 ^ d * (n + 1) ^ (4 * d)).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))))

private theorem pow_le_monomial {a b c d : ℕ} (h1 : a ≤ b) (h2 : c ≤ d) (hb : 1 ≤ b) :
    a ^ c ≤ b ^ d :=
  (Nat.pow_le_pow_left h1 c).trans (Nat.pow_le_pow_right hb h2)

private def modeBound (c₀ d₀ n S idxMax : ℕ) : ℕ :=
  (13000 + 2 * c₀) * (idxMax + 1) * (n + S + 1) ^ d₀

private def frameBound (n S idxMax : ℕ) : ℕ :=
  400 * (idxMax + 1) * (n + S + 1) ^ 4

private theorem length_encState_eval_le {c₀ d₀ n S idxMax : ℕ} (hd₀ : 10 ≤ d₀)
    {J : StringIsoInstance} (hJ : J.Valid) (hn : J.deg = n) (hS : strEncLen J ≤ S) :
    (encTrampolineState ⟨.eval J, []⟩).length ≤ modeBound c₀ d₀ n S idxMax := by
  have he : (encTrampolineState ⟨.eval J, []⟩).length =
      2 * ((encStringIsoInstance J).length + 1) + 1 := by
    enc_len [encTrampolineState_apply, encTrampolineStateFields, encTrampolineMode_apply,
      encTrampolineMode_toSum, encTrampolineModePayload]
  linarith [length_encStringIsoInstance_le hJ hn hS, Nat.one_le_pow d₀ (n + S + 1) (by omega),
    Nat.pow_le_pow_right (show 1 ≤ n + S + 1 by omega) (show 4 ≤ d₀ by omega),
    show 13000 * (n + S + 1) ^ d₀ ≤ modeBound c₀ d₀ n S idxMax from
      Nat.mul_le_mul_right _ (by nlinarith)]

private theorem length_encState_ret_le {c₀ d₀ n S idxMax : ℕ} (hd₀ : 10 ≤ d₀)
    {oc : Option IsoCoset} (hoc : ∀ c, oc = some c → c.deg = n ∧ c.Valid) :
    (encTrampolineState ⟨.ret oc, []⟩).length ≤ modeBound c₀ d₀ n S idxMax := by
  linarith [length_encTrampolineState_ret_le hoc, retStateBound_le n,
    pow_le_monomial (show n + 1 ≤ n + S + 1 by omega) (show 4 ≤ d₀ by omega) (by omega),
    show 13000 * (n + S + 1) ^ d₀ ≤ modeBound c₀ d₀ n S idxMax from
      Nat.mul_le_mul_right _ (by nlinarith)]

private theorem length_encState_coset_le {c₀ d₀ n S idxMax : ℕ} (hd₀ : 10 ≤ d₀)
    {J : StringIsoInstance} (hJ : J.Valid) (hn : J.deg = n) (hS : strEncLen J ≤ S)
    {K : PermGroupGen} (hKd : K.deg = n) (hKv : K.Valid) (hKl : K.gens.length ≤ n ^ 2)
    (hStart : (Sims.encCosetTrampoline (Sims.CosetTrampoline.init J.group K)).length ≤
      c₀ * (n + 1) ^ d₀)
    {idx : ℕ} (hidx : idx ≤ idxMax) :
    (encTrampolineState ⟨.coset ⟨J, K, Sims.CosetTrampoline.init J.group K⟩, []⟩).length +
      2 * (idx * Sims.cosetStepSlack (Sims.generate J.group)) ≤
    modeBound c₀ d₀ n S idxMax := by
  have hmul := Nat.mul_le_mul (show idx ≤ idxMax + 1 by omega)
    ((cosetStepSlack_le (hJ.group_deg.trans hn) hJ.group_valid).trans (Nat.mul_le_mul_left 6000
      (pow_le_monomial (show n + 1 ≤ n + S + 1 by omega) hd₀ (by omega))))
  have he : (encTrampolineState ⟨.coset ⟨J, K, Sims.CosetTrampoline.init J.group K⟩, []⟩).length =
      2 * (2 * (encStringIsoInstance J).length + 1 + (2 * (encPermGroupGen K).length + 1 +
        (Sims.encCosetTrampoline (Sims.CosetTrampoline.init J.group K)).length) + 2) + 1 := by
    enc_len [encTrampolineState_apply, encTrampolineStateFields, encTrampolineMode_apply,
      encTrampolineMode_toSum, encTrampolineModePayload, encCosetFrame_apply, encCosetFrameFields]
  nlinarith [Nat.one_le_pow d₀ (n + S + 1) (by omega), length_encStringIsoInstance_le hJ hn hS,
    length_encPermGroupGen_le hKd hKv hKl, Nat.pow_le_pow_left (show n + 1 ≤ n + S + 1 by omega) 4,
    Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (show n + 1 ≤ n + S + 1 by omega) d₀),
    Nat.pow_le_pow_right (show 1 ≤ n + S + 1 by omega) (show 4 ≤ d₀ by omega),
    show (12000 * (idxMax + 1) + (2 * c₀ + 1000)) * (n + S + 1) ^ d₀ ≤
      modeBound c₀ d₀ n S idxMax from Nat.mul_le_mul_right _ (by nlinarith)]

private theorem length_encFrame_seq_le {n S idxMax : ℕ} {J : StringIsoInstance} (hJ : J.Valid)
    (hn : J.deg = n) (hS : strEncLen J ≤ S) {suf : List (List ℕ)} (hlen : suf.length ≤ n)
    (hmem : ∀ b ∈ suf, b.Nodup ∧ ∀ u ∈ b, u < n) :
    2 * (encStackFrame (.seq ⟨J, suf⟩)).length + 1 ≤ frameBound n S idxMax := by
  have he : (encStackFrame (.seq ⟨J, suf⟩)).length =
      2 * (encStringIsoInstance J).length + 1 + (encBlockList suf).length + 1 := by
    enc_len [encStackFrame_apply, encStackFrame_toSum, encStackFramePayload,
      encSeqFrame_apply, encSeqFrameFields]
  linarith [length_encStringIsoInstance_le hJ hn hS, length_encBlockList_le hlen hmem,
    pow_le_monomial (show n + 1 ≤ n + S + 1 by omega) (by decide : 3 ≤ 4) (by omega),
    Nat.one_le_pow 4 (n + S + 1) (by omega),
    show 400 * (n + S + 1) ^ 4 ≤ frameBound n S idxMax from Nat.mul_le_mul_right _ (by nlinarith)]

private theorem length_encFrame_branch_le {n S idxMax : ℕ} {J : StringIsoInstance} (hJ : J.Valid)
    (hn : J.deg = n) (hS : strEncLen J ≤ S) {K : PermGroupGen} (hKd : K.deg = n) (hKv : K.Valid)
    (hKl : K.gens.length ≤ n ^ 2) {suf : List FinPerm}
    (hsl : suf.length ≤ idxMax) (hmem : ∀ r ∈ suf, r.deg = n ∧ r.Valid) :
    2 * (encStackFrame (.branch ⟨J, K, suf, none⟩)).length + 1 + retStateBound n ≤
      frameBound n S idxMax := by
  have h14 : 1 ≤ (n + S + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have h24 := pow_le_monomial (show n + 1 ≤ n + S + 1 by omega) (by decide : 2 ≤ 4) (by omega)
  have hrm := (length_encList_le encFinPerm suf (b := 4 * (n + 1) ^ 2) fun r hr =>
    length_encFinPerm_le (hmem r hr).1 (hmem r hr).2).trans (Nat.mul_le_mul hsl (by omega :
      2 * (4 * (n + 1) ^ 2) + 1 ≤ 9 * (n + S + 1) ^ 4))
  have he : (encStackFrame (.branch ⟨J, K, suf, none⟩)).length =
      2 * (encStringIsoInstance J).length + 1 + (2 * (encPermGroupGen K).length + 1 +
        (2 * (encList encFinPerm suf).length + 1)) + 2 := by
    enc_len [encStackFrame_apply, encStackFrame_toSum, encStackFramePayload,
      encBranchFrame_apply, encBranchFrameFields]
  nlinarith [length_encStringIsoInstance_le hJ hn hS, retStateBound_le n,
    Nat.pow_le_pow_left (show n + 1 ≤ n + S + 1 by omega) 4, length_encPermGroupGen_le hKd hKv hKl,
    show (360 + 40 * idxMax) * (n + S + 1) ^ 4 ≤ frameBound n S idxMax from
      Nat.mul_le_mul_right _ (by nlinarith)]

private theorem modeFrame_add_le {c₀ d₀ : ℕ} (hd₀ : 10 ≤ d₀) (I : StringIsoInstance)
    (hI : I.Valid) (idx : ℕ) :
    modeBound c₀ d₀ I.deg (strEncLen I) idx +
      2 * I.window.length * frameBound I.deg (strEncLen I) idx ≤
    (13800 + 2 * c₀) * 2 ^ d₀ * (idx + 1) * ((encStringIsoInstance I).length + 1) ^ d₀ := by
  set L := (encStringIsoInstance I).length
  have ⟨hdegL, hstrL⟩ := deg_and_strs_le_length_enc I
  have hw := List.length_le_of_nodup_lt hI.window_nodup hI.window_lt
  have hfr : 2 * I.window.length * frameBound I.deg (strEncLen I) idx ≤
      800 * (idx + 1) * (I.deg + strEncLen I + 1) ^ d₀ := by
    unfold frameBound
    have h1 : 2 * I.window.length * (400 * (idx + 1) * (I.deg + strEncLen I + 1) ^ 4) ≤
        2 * (I.deg + strEncLen I + 1) * (400 * (idx + 1) * (I.deg + strEncLen I + 1) ^ 4) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (I.deg + strEncLen I + 1) * (400 * (idx + 1) * (I.deg + strEncLen I + 1) ^ 4) =
        800 * (idx + 1) * (I.deg + strEncLen I + 1) ^ 5 := by ring
    exact (h1.trans_eq h2).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (show 5 ≤ d₀ by omega)))
  have hpow2 : (I.deg + strEncLen I + 1) ^ d₀ ≤ 2 ^ d₀ * (L + 1) ^ d₀ :=
    (mul_pow 2 (L + 1) d₀) ▸
      Nat.pow_le_pow_left (show I.deg + strEncLen I + 1 ≤ 2 * (L + 1) by omega) d₀
  have h1 : (13800 + 2 * c₀) * (idx + 1) * (I.deg + strEncLen I + 1) ^ d₀ ≤
      (13800 + 2 * c₀) * 2 ^ d₀ * (idx + 1) * (L + 1) ^ d₀ :=
    (Nat.mul_le_mul_left ((13800 + 2 * c₀) * (idx + 1)) hpow2).trans_eq (by ring)
  unfold modeBound
  nlinarith

/-! ### 4. Unified parametric `RunsTo` complexity analysis (nilpotent and general) -/

private theorem seqNextInstance_valid_of_le {J : StringIsoInstance} (hJ : J.Valid) {w : List ℕ}
    (hnd : w.Nodup) (hlt : ∀ u ∈ w, u < J.deg)
    (hinv : StringIso.IsInvariant (J.groupSubgroup hJ) {i : Fin J.deg | i.val ∈ w})
    {c : IsoCoset} (hd : c.deg = J.deg) (hv : c.Valid)
    (hle : c.autGens.toSubgroupAt (hv.autGens_deg.trans hd) hv.autGens_valid ≤ J.groupSubgroup hJ) :
    (seqNextInstance J w c).Valid :=
  ⟨hJ.firstStr_length, hJ.secondStr_length, hnd, hlt, hv.rep_deg.trans hd, hv.rep_valid,
    hv.autGens_deg.trans hd, hv.autGens_valid, hd ▸ hv.autGens_length_le, fun g hg u hu => by
      simpa only [Set.mem_ofPred_eq, FinPerm.toPermAt_apply, seqNextInstance] using
        (hinv.mono hle).apply_mem (c.autGens.mem_toSubgroupAt_of_mem_gens
          (hv.autGens_deg.trans hd) hv.autGens_valid hg) (u := ⟨u, hlt u hu⟩) hu⟩

private theorem luksSolve_runsTo_seq_helper {c₀ d₀ N S idxMax : ℕ} (hd₀ : 10 ≤ d₀)
    {P : Subgroup (Perm (Fin N)) → Prop} (hP_le : ∀ {H G}, H ≤ G → P G → P H)
    {T : ℕ → ℕ} {J : StringIsoInstance} (hJ : J.Valid) (hN : J.deg = N) (hS : strEncLen J ≤ S)
    (hPJ : P (hN ▸ J.groupSubgroup hJ)) (htwo : 2 ≤ J.window.length)
    {o₁ o₂ : List ℕ} {rest : List (List ℕ)} (hs : seqSplitOrbits J = o₁ :: o₂ :: rest)
    (hih : ∀ J' (hJ' : J'.Valid) (hN' : J'.deg = N),
      J'.window.length < J.window.length → strEncLen J' ≤ S →
      P (hN' ▸ J'.groupSubgroup hJ') →
      ∃ r ≤ T J'.window.length,
        RunsTo luksDispatch J' (luksSolve J') r
          (modeBound c₀ d₀ N S idxMax + 2 * J'.window.length * frameBound N S idxMax)) :
    let ws := (o₁ :: o₂ :: rest).map List.length
    ws.sum = J.window.length ∧
    ∃ r ≤ 1 + ws.length + (ws.map T).sum,
      RunsTo luksDispatch J (luksSolve J) r
        (modeBound c₀ d₀ N S idxMax + (2 * J.window.length - 1) * frameBound N S idxMax) := by
  dsimp only
  obtain ⟨hperm, horb⟩ := seqSplitOrbits_spec hJ
  have hsum : ((o₁ :: o₂ :: rest).map List.length).sum = J.window.length := by
    rw [← List.length_flatten, ← hs, hperm.length_eq]
  refine ⟨hsum, ?_⟩
  have hdisp : luksDispatch J = .seq ⟨o₁, o₂ :: rest⟩ := by
    simp only [luksDispatch, show ¬ J.window.length ≤ 1 by omega, ↓reduceIte, hs]
  let BSub := modeBound c₀ d₀ N S idxMax + 2 * (J.window.length - 1) * frameBound N S idxMax
  let Good (c : IsoCoset) : Prop := ∃ (hd : c.deg = J.deg) (hv : c.Valid),
    c.autGens.toSubgroupAt (hv.autGens_deg.trans hd) hv.autGens_valid ≤ J.groupSubgroup hJ
  have h0_lt := (seqSplitOrbits_mem_length_lt hJ hs List.mem_cons_self).2
  have h0_v := (horb o₁ (hs ▸ List.mem_cons_self)).2.2.2.2.2
  obtain ⟨r₀, hr₀, hrun₀⟩ := hih (withWindow J o₁) h0_v hN h0_lt hS hPJ
  have hsub : ∀ w ∈ o₂ :: rest, ∀ c, Good c →
      (∃ r ≤ T w.length, RunsTo luksDispatch (seqNextInstance J w c)
          (luksSolve (seqNextInstance J w c)) r BSub) ∧
        ∀ c', luksSolve (seqNextInstance J w c) = some c' → Good c' :=
    fun w hw c ⟨hd, hv, hle⟩ => by
      have hw_lt := (seqSplitOrbits_mem_length_lt hJ hs (List.mem_cons_of_mem _ hw)).2
      have hwo := horb w (hs ▸ List.mem_cons_of_mem _ hw)
      have hJw := seqNextInstance_valid_of_le hJ hwo.2.1 hwo.2.2.1 hwo.2.2.2.1 hd hv hle
      obtain ⟨rw, hrw, hrunw⟩ := hih (seqNextInstance J w c) hJw hN hw_lt hS
        (hP_le (by subst hN; exact hle) hPJ)
      refine ⟨⟨rw, hrw, hrunw.mono (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by dsimp only [seqNextInstance]; omega)) _)⟩, fun c' hc' =>
          let ⟨hd', hcv', _⟩ := isValidAnswer_some_iff.1 (hc' ▸ luksSolve_isValidAnswer hJw)
          ⟨hd', hcv', ((hc' ▸ luksSolve_isValidAnswer hJw).subgroup_le hd' hcv').trans hle⟩⟩
  have hBF : 2 * (encStackFrame (.seq ⟨J, o₂ :: rest⟩)).length + 1 ≤ frameBound N S idxMax := by
    have h1 := List.length_le_sum_of_one_le ((o₁ :: o₂ :: rest).map List.length) fun x hx =>
      let ⟨u, hu, heq⟩ := List.mem_map.1 hx; heq ▸ (seqSplitOrbits_mem_length_lt hJ hs hu).1
    rw [List.length_map, hsum] at h1
    have hleN := h1.trans (hN ▸ List.length_le_of_nodup_lt hJ.window_nodup hJ.window_lt)
    exact length_encFrame_seq_le hJ hN hS (by simp only [List.length_cons] at hleN ⊢; omega)
      fun b hb => let ho := horb b (hs ▸ List.mem_cons_of_mem _ hb)
        ⟨ho.2.1, fun u hu => hN ▸ ho.2.2.1 u hu⟩
  obtain ⟨r, hr, hrun⟩ := RunsTo.seq (solve := luksSolve) (Good := Good)
    (rMax := fun w => T w.length) (BSub := BSub) hdisp
    ⟨r₀, hr₀, hrun₀.mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by dsimp only [withWindow]; omega)) _)⟩
    (fun c hc => let ⟨hd, hv, _⟩ := isValidAnswer_some_iff.1 (hc ▸ luksSolve_isValidAnswer h0_v)
      ⟨hd, hv, (hc ▸ luksSolve_isValidAnswer h0_v).subgroup_le hd hv⟩) hsub
  rw [List.sum_map_add (f := fun w : List ℕ => T w.length) (g := fun _ => 1),
    List.map_const', List.sum_const_nat, mul_one] at hr
  have hmap_eq : (List.map T ((o₁ :: o₂ :: rest).map List.length)).sum =
      T o₁.length + (List.map (fun w : List ℕ => T w.length) (o₂ :: rest)).sum := by
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
  refine ⟨r, by rw [hmap_eq]; simp only [List.length_map, List.length_cons] at hr ⊢; omega, ?_⟩
  rw [luksSolve_seq hJ hs]
  refine hrun.mono (max_le ((length_encState_eval_le hd₀ hJ hN hS).trans (Nat.le_add_right _ _)) ?_)
  dsimp only [BSub]
  calc modeBound c₀ d₀ N S idxMax + 2 * (J.window.length - 1) * frameBound N S idxMax +
        (2 * (encStackFrame (.seq ⟨J, o₂ :: rest⟩)).length + 1)
      ≤ modeBound c₀ d₀ N S idxMax + 2 * (J.window.length - 1) * frameBound N S idxMax +
        frameBound N S idxMax := Nat.add_le_add_left hBF _
    _ = modeBound c₀ d₀ N S idxMax + (2 * J.window.length - 1) * frameBound N S idxMax := by
        rw [Nat.add_assoc, ← Nat.add_one_mul,
          show 2 * (J.window.length - 1) + 1 = 2 * J.window.length - 1 by omega]

private theorem cosetRepsBounded_generate_length_eq {J : StringIsoInstance} (hJ : J.Valid)
    {K : PermGroupGen} {bound : ℕ} (hKdeg : K.deg = J.deg) (hKv : K.Valid)
    (hKle : K.toSubgroupAt hKdeg hKv ≤ J.groupSubgroup hJ)
    (hbd : Nat.card (J.groupSubgroup hJ) / Nat.card (K.toSubgroupAt hKdeg hKv) ≤ bound) :
    (Sims.cosetRepsBounded (Sims.generate J.group) K bound).length =
      Nat.card (J.groupSubgroup hJ) / Nat.card (K.toSubgroupAt hKdeg hKv) := by
  have hG' := Sims.toSubgroupAt_generate hJ.group_deg hJ.group_valid
  simpa only [StringIsoInstance.groupSubgroup, hG'] using
    Sims.cosetRepsBounded_length_eq_index ((Sims.generate_deg _).trans hJ.group_deg)
      (Sims.generate_valid hJ.group_valid) hKdeg hKv
      (by simpa only [StringIsoInstance.groupSubgroup, hG'] using hKle)
      (by simpa only [StringIsoInstance.groupSubgroup, hG'] using hbd)

private theorem luksSolve_runsTo_parametric {c₀ d₀ N S idxMax : ℕ} (hd₀ : 10 ≤ d₀)
    (hStart : ∀ G K, G.deg = N → G.Valid → G.gens.length ≤ N ^ 2 →
      K.deg = N → K.Valid → K.gens.length ≤ N ^ 2 →
      (Sims.encCosetTrampoline (Sims.CosetTrampoline.init G K)).length ≤ c₀ * (N + 1) ^ d₀)
    {P : Subgroup (Perm (Fin N)) → Prop} (hP_le : ∀ {H G}, H ≤ G → P G → P H)
    {idxCap : ℕ → ℕ} {T : ℕ → ℕ} {branchMax : ℕ → ℕ → ℕ} (hT_base : ∀ w ≤ 1, 1 ≤ T w)
    (hT_seq : ∀ ws : List ℕ, 2 ≤ ws.length → (∀ x ∈ ws, 1 ≤ x) →
      1 + ws.length + (ws.map T).sum ≤ T ws.sum)
    (hT_br : ∀ k b : ℕ, ∀ ws : List ℕ, 2 ≤ k → 1 ≤ b → (∀ x ∈ ws, 1 ≤ x ∧ x ≤ b) →
      ws.sum = k * b → 1 + ws.length + (ws.map T).sum ≤ branchMax k b)
    (hT_trans : ∀ k b : ℕ, 2 ≤ k → 1 ≤ b →
      2 + idxCap k + idxCap k * (branchMax k b + 1) ≤ T (k * b))
    (hIdx_le : ∀ k ≤ N, idxCap k ≤ idxMax)
    (hP_idx : ∀ {J : StringIsoInstance} (hJ : J.Valid) (hN : J.deg = N),
      P (hN ▸ J.groupSubgroup hJ) → StringIso.IsTransitiveOn (J.groupSubgroup hJ) J.windowSet →
      2 ≤ J.window.length →
      let bs := maxBlocks J.deg J.group J.window
      let K := blockKernelGroup J.group bs
      ∀ (hKv : K.Valid), Nat.card (J.groupSubgroup hJ) /
        Nat.card (K.toSubgroupAt ((blockKernelGroup_deg J.group bs).trans hJ.group_deg) hKv) ≤
        idxCap bs.length) (w : ℕ) :
    ∀ (J : StringIsoInstance) (hJ : J.Valid) (hN : J.deg = N),
      J.window.length = w → strEncLen J ≤ S → P (hN ▸ J.groupSubgroup hJ) →
      ∃ r ≤ T w, RunsTo luksDispatch J (luksSolve J) r
        (modeBound c₀ d₀ N S idxMax + 2 * w * frameBound N S idxMax) := by
  induction w using Nat.strong_induction_on with | ind w ih =>
  intro J hJ hN hw_eq hS hPJ
  by_cases hw1 : w ≤ 1
  · have hsol := luksSolve_base hJ (hw_eq ▸ hw1)
    exact ⟨1, hT_base w hw1, hsol.symm ▸ (RunsTo.done (by
      simp only [luksDispatch, hw_eq, hw1, ↓reduceIte] : luksDispatch J = .done _)).mono
      (max_le ((length_encState_eval_le hd₀ hJ hN hS).trans (Nat.le_add_right _ _))
        ((length_encState_ret_le hd₀ fun c hc =>
          let ⟨hd, hv, _⟩ := isValidAnswer_some_iff.1 (hc ▸ hsol ▸ luksSolve_isValidAnswer hJ)
          ⟨hd.trans hN, hv⟩).trans (Nat.le_add_right _ _)))⟩
  · have htwo : 2 ≤ J.window.length := by omega
    have hih := fun J' hJ' hN' hlt hS' hPJ' => ih _ (hw_eq ▸ hlt) J' hJ' hN' rfl hS' hPJ'
    rcases hs : seqSplitOrbits J with _ | ⟨o₁, _ | ⟨o₂, rest⟩⟩
    · exact absurd (by simpa only [hs, List.flatten_nil, List.length_nil] using
        (seqSplitOrbits_spec hJ).1.length_eq) (by omega)
    · have htr := (seqSplitOrbits_singleton_iff hJ htwo).1 ⟨o₁, hs⟩
      obtain ⟨-, -, _, hKv, h2bs, -, -, hKlen, -, -, hKle, -⟩ :=
        blockKernelReduction_spec hJ htr htwo
      obtain ⟨B₀, hB₀, hb_pos, hbk0, hk_le⟩ := blockKernel_block_params hJ htr htwo
      set bs := maxBlocks J.deg J.group J.window
      set K := blockKernelGroup J.group bs
      have hKdeg : K.deg = J.deg := (blockKernelGroup_deg J.group bs).trans hJ.group_deg
      have hKcap : capGroup K = K := capGroup_eq_of_le (hKdeg.symm ▸ hKlen)
      obtain ⟨hif₁, hif₂⟩ := blockKernel_index_le_factorial hJ htr htwo hKv
      have hif := hif₁.trans hif₂
      have hidx_P := hP_idx hJ hN hPJ htr htwo hKv
      have hidx_max := hidx_P.trans (hIdx_le bs.length
        (hk_le.trans (hN ▸ List.length_le_of_nodup_lt hJ.window_nodup hJ.window_lt)))
      obtain ⟨r, hr, hrun⟩ := RunsTo.cosetBranch (dispatch := luksDispatch) (solve := luksSolve)
        (K := K) (rMax := branchMax bs.length B₀.length)
        (BSub := modeBound c₀ d₀ N S idxMax + (2 * J.window.length - 1) * frameBound N S idxMax)
        hJ hKdeg hKv hKle (by simp only [luksDispatch, hw_eq, hw1, ↓reduceIte, hs, K, bs]) hif
        fun rep hrep => by
          rw [hKcap] at hrep ⊢
          have hrv := Sims.cosetRepsBounded_valid ((Sims.generate_deg J.group).trans hJ.group_deg)
            (Sims.generate_valid hJ.group_valid) rep hrep
          obtain ⟨-, hJr, ⟨u₁, u₂, us, hus⟩, hu_in⟩ :=
            branch_orbits_in_blocks hJ htr htwo hrv.1 hrv.2
          obtain ⟨hsum_r, t, ht, hrun_r⟩ := luksSolve_runsTo_seq_helper (c₀ := c₀) (d₀ := d₀)
            (idxMax := idxMax) hd₀ hP_le hJr hN hS (hP_le (by subst hN; exact hKle) hPJ) htwo
            hus hih
          exact ⟨⟨t, ht.trans (hT_br bs.length B₀.length ((u₁ :: u₂ :: us).map List.length) h2bs
              hb_pos (fun x hx => let ⟨u, hu, heq⟩ := List.mem_map.1 hx
                heq ▸ ⟨(hu_in u (hus ▸ hu)).1, (hu_in u (hus ▸ hu)).2 B₀ hB₀⟩)
              (by rw [hsum_r, branchInstance, ← hbk0, Nat.mul_comm])), hrun_r⟩,
            fun c hc => let ⟨hd, hcv, _⟩ :=
              isValidAnswer_some_iff.1 (hc ▸ luksSolve_isValidAnswer hJr)
              ⟨hd, hcv⟩⟩
      have hcos_le := length_encState_coset_le hd₀ hJ hN hS (hKdeg.trans hN) hKv (hN ▸ hKlen)
        (hStart J.group K (hJ.group_deg.trans hN) hJ.group_valid (hN ▸ hJ.group_gens_length_le)
          (hKdeg.trans hN) hKv (hN ▸ hKlen)) hidx_max
      have hbr_le := length_encFrame_branch_le hJ hN hS (hKdeg.trans hN) hKv (hN ▸ hKlen)
        ((cosetRepsBounded_generate_length_eq hJ hKdeg hKv hKle hif).le.trans hidx_max)
        fun r hr =>
          let hv := Sims.cosetRepsBounded_valid ((Sims.generate_deg _).trans hJ.group_deg)
            (Sims.generate_valid hJ.group_valid) r hr
          ⟨hv.1.trans hN, hv.2⟩
      have h2 := ((Nat.mul_comm bs.length B₀.length).trans (hbk0.trans hw_eq)) ▸
        hT_trans bs.length B₀.length h2bs hb_pos
      refine ⟨r, by linarith [Nat.mul_le_mul_right (branchMax bs.length B₀.length + 1) hidx_P],
        (luksSolve_cosetBranch hJ htwo hs).symm ▸ (hKcap ▸ hrun).mono
          (max_le ((length_encState_eval_le hd₀ hJ hN hS).trans (Nat.le_add_right _ _))
            (max_le (hcos_le.trans (Nat.le_add_right _ _)) (by
              rw [hN, show 2 * w * frameBound N S idxMax =
                (2 * J.window.length - 1) * frameBound N S idxMax + frameBound N S idxMax from by
                  rw [← Nat.add_one_mul, show 2 * J.window.length - 1 + 1 = 2 * w by omega]]
              omega)))⟩
    · obtain ⟨hsum, r, hr, hrun⟩ := luksSolve_runsTo_seq_helper hd₀ hP_le hJ hN hS hPJ htwo hs hih
      have hseq := hT_seq ((o₁ :: o₂ :: rest).map List.length)
        (by simp only [List.length_map, List.length_cons]; omega) fun x hx =>
        (fun ⟨u, hu, heq⟩ => heq ▸ (seqSplitOrbits_mem_length_lt hJ hs hu).1) (List.mem_map.1 hx)
      exact ⟨r, hr.trans (by rwa [hsum, hw_eq] at hseq),
        hrun.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)⟩

private theorem sum_cube_add_le : ∀ ws : List ℕ, (∀ x ∈ ws, 1 ≤ x) →
    (ws.map (· ^ 3)).sum + 6 * (ws.length - 1) ≤ ws.sum ^ 3
  | [], _ => by decide
  | [a], _ => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil, Nat.sub_self, mul_zero, le_refl]
  | a :: b :: tl, hpos => by
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ih := sum_cube_add_le (b :: tl) fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hsum_pos : 1 ≤ (b :: tl).sum := by simp only [List.sum_cons]; omega
    have hcube : a ^ 3 + (b :: tl).sum ^ 3 + 6 ≤ (a + (b :: tl).sum) ^ 3 := by
      have : 1 ≤ a * (b :: tl).sum := by nlinarith
      nlinarith [show (a + (b :: tl).sum) ^ 3 =
        a ^ 3 + (b :: tl).sum ^ 3 + 3 * (a * (b :: tl).sum) * (a + (b :: tl).sum) by ring]
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih hcube ⊢; omega

private theorem eight_mul_le_sixteen_pow : ∀ x : ℕ, 1 ≤ x → 8 * x ≤ 16 ^ x
  | 0, h => by omega
  | 1, _ => by decide
  | x + 2, _ => by
    have ih := eight_mul_le_sixteen_pow (x + 1) (by omega)
    rw [pow_succ]; omega

private theorem mem_le_sum_sub_one {ws : List ℕ} (h2 : 2 ≤ ws.length) (hpos : ∀ x ∈ ws, 1 ≤ x)
    {x : ℕ} (hx : x ∈ ws) : x ≤ ws.sum - 1 := by
  have h1 : 1 ≤ (ws.erase x).sum := by
    have hne : (ws.erase x).length ≠ 0 := by rw [List.length_erase_of_mem hx]; omega
    obtain ⟨y, hy⟩ :=
      List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hne))
    exact (hpos y (List.mem_of_mem_erase hy)).trans (List.le_sum_of_mem hy)
  have hsum := List.sum_erase hx
  omega

/-- **Polynomial trampoline step and state-width certificate on nilpotent groups:** every valid
nilpotent `StringIsoInstance` terminates under `luksDispatch` in at most
`8 * I.window.length ^ 3 + 1` steps with polynomially bounded state width. -/
theorem exists_runsTo_luksSolve_nilpotent :
    ∃ C D, ∀ {I : StringIsoInstance} (hI : I.Valid), Group.IsNilpotent (I.groupSubgroup hI) →
      ∃ r ≤ 8 * I.window.length ^ 3 + 1,
        RunsTo luksDispatch I (luksSolve I) r (C * ((encStringIsoInstance I).length + 1) ^ D) := by
  obtain ⟨c₀, d₀, hd₀, hStart⟩ := exists_cosetStart_enc_length_le
  refine ⟨(13800 + 2 * c₀) * 2 ^ d₀, d₀ + 1, fun {I} hI hN => ?_⟩
  let T (w : ℕ) : ℕ := 8 * w ^ 3 + 1
  let BMax (k b : ℕ) : ℕ := 1 + 2 * (k * b) + 8 * b ^ 2 * (k * b)
  obtain ⟨r, hr, hrun⟩ := luksSolve_runsTo_parametric (c₀ := c₀) (d₀ := d₀) (N := I.deg)
    (S := strEncLen I) (idxMax := I.deg) hd₀ (hStart I.deg) (P := fun G => Group.IsNilpotent G)
    (fun hle hG =>
      letI := hG
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle)).1 inferInstance)
    (idxCap := id) (T := T) (branchMax := BMax)
    (fun _ _ => by dsimp only [T]; omega)
    (fun ws h2 hpos => by
      have hcu := sum_cube_add_le ws hpos
      dsimp only [T]
      rw [List.sum_map_add (f := fun x => 8 * x ^ 3) (g := fun _ => 1),
        List.sum_map_mul_left, List.map_const', List.sum_const_nat, mul_one]; omega)
    (fun k b ws _ _ hmem hsum => by
      have hlen : ws.length ≤ k * b :=
        hsum ▸ List.length_le_sum_of_one_le ws fun x hx => (hmem x hx).1
      have hcu : (ws.map (· ^ 3)).sum ≤ b ^ 2 * (k * b) := by
        rw [← hsum]
        have h := List.sum_le_sum (l := ws) (f := (· ^ 3)) (g := fun x => b ^ 2 * x) fun x hx => by
          have := Nat.pow_le_pow_left (hmem x hx).2 2; nlinarith
        rwa [List.sum_map_mul_left (f := fun x => x), List.map_id'] at h
      dsimp only [BMax, T]
      rw [List.sum_map_add (f := fun x => 8 * x ^ 3) (g := fun _ => 1),
        List.sum_map_mul_left, List.map_const', List.sum_const_nat, mul_one]; nlinarith)
    (fun k b hk hb => by
      dsimp only [T, BMax, id]
      have hw2 : 2 ≤ k * b := by nlinarith
      have h2b : 2 * b ≤ k * b := by nlinarith
      have hkb : k ≤ k * b := by nlinarith
      have h1 : 8 * k * b ^ 2 * (k * b) ≤ 4 * (k * b) ^ 3 := by
        have : 8 * k * b ^ 2 * (k * b) = 4 * (2 * b) * (k * b) ^ 2 := by ring
        nlinarith
      have hq1 : 2 * (k * b) ≤ (k * b) ^ 2 := by nlinarith
      have hq2 : 4 * (k * b) ^ 2 ≤ 2 * (k * b) ^ 3 := by nlinarith
      have h2 : 2 + 3 * k + 2 * k * (k * b) ≤ 4 * (k * b) ^ 3 := by nlinarith
      have h3 : 2 + k + k * (1 + 2 * (k * b) + 8 * b ^ 2 * (k * b) + 1) =
          2 + 3 * k + 2 * k * (k * b) + 8 * k * b ^ 2 * (k * b) := by ring
      omega)
    (fun _ hk => hk)
    (fun {J} hJ hN' hPJ htr htwo hKv => by
      rcases J with ⟨d, f, s, w, r', g⟩; dsimp only at hN'; subst hN'
      let J' : StringIsoInstance := ⟨I.deg, f, s, w, r', g⟩
      have : Group.IsNilpotent (J'.groupSubgroup hJ) := hPJ
      exact (blockKernel_index_eq_of_nilpotent hJ htr (by omega) hKv).le)
    I.window.length I hI rfl rfl le_rfl hN
  have hdegL := (deg_and_strs_le_length_enc I).1
  refine ⟨r, hr, hrun.mono ((modeFrame_add_le hd₀ I hI I.deg).trans ?_)⟩
  rw [pow_succ']
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega : I.deg + 1 ≤
    (encStringIsoInstance I).length + 1))).trans_eq (by ring)

/-- **General trampoline step and state-width fallback certificate:** every valid
`StringIsoInstance` terminates under `luksDispatch` in at most
`(I.window.length !) ^ 2 * 16 ^ I.window.length` steps with state width bounded by
`C * (I.deg ! + 1) * ((encStringIsoInstance I).length + 1) ^ D`. -/
theorem exists_runsTo_luksSolve_general :
    ∃ C D, ∀ {I : StringIsoInstance}, I.Valid →
      ∃ r ≤ (I.window.length !) ^ 2 * 16 ^ I.window.length,
        RunsTo luksDispatch I (luksSolve I) r
          (C * (I.deg ! + 1) * ((encStringIsoInstance I).length + 1) ^ D) := by
  obtain ⟨c₀, d₀, hd₀, hStart⟩ := exists_cosetStart_enc_length_le
  refine ⟨(13800 + 2 * c₀) * 2 ^ d₀, d₀, fun {I} hI => ?_⟩
  let T (w : ℕ) : ℕ := (w !) ^ 2 * 16 ^ w
  let BMax (k b : ℕ) : ℕ := 1 + k * b + k * b * T b
  have hT_mono : ∀ {a b : ℕ}, a ≤ b → T a ≤ T b := fun h =>
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.factorial_le h) 2) (Nat.pow_le_pow_right (by omega) h)
  have hT_pos : ∀ w, 1 ≤ T w := fun w =>
    Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos w)) (Nat.pow_pos (by omega))
  obtain ⟨r, hr, hrun⟩ := luksSolve_runsTo_parametric (c₀ := c₀) (d₀ := d₀) (N := I.deg)
    (S := strEncLen I) (idxMax := I.deg !) hd₀ (hStart I.deg) (P := fun _ => True)
    (fun _ _ => trivial) (idxCap := Nat.factorial) (T := T) (branchMax := BMax)
    (fun w _ => hT_pos w)
    (fun ws h2 hpos => by
      have hlen := List.length_le_sum_of_one_le ws hpos
      have hsum_le := (List.sum_map_le_length_mul fun x hx =>
        hT_mono (mem_le_sum_sub_one h2 hpos hx)).trans (Nat.mul_le_mul_right _ hlen)
      have hstep : 16 * ws.sum * T (ws.sum - 1) ≤ T ws.sum := by
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (show ws.sum ≠ 0 by omega)
        rw [hu, Nat.succ_sub_one]
        dsimp only [T]
        rw [Nat.factorial_succ u, mul_pow, pow_succ 16 u]
        exact (Nat.mul_le_mul_right _ (by nlinarith : 16 * u.succ ≤ 16 * (u + 1) ^ 2)).trans_eq
          (by ring)
      nlinarith [hT_pos (ws.sum - 1)])
    (fun k b ws _ _ hmem hsum => by
      have hlen : ws.length ≤ k * b :=
        hsum ▸ List.length_le_sum_of_one_le ws fun x hx => (hmem x hx).1
      have hsm := (List.sum_map_le_length_mul fun x hx => hT_mono (hmem x hx).2).trans
        (Nat.mul_le_mul_right _ hlen)
      exact Nat.add_le_add (Nat.add_le_add_left hlen 1) hsm)
    (fun k b hk hb => by
      have hkf : 2 ≤ k ! := (by decide : 2 ≤ 2 !).trans (Nat.factorial_le hk)
      have hTb : 16 ≤ T b := (by decide : 16 ≤ T 1).trans (hT_mono hb)
      have hpre : 2 + k ! + k ! * (BMax k b + 1) ≤ 4 * (k * b) * k ! * T b := by
        have hkt : 32 ≤ k * b * T b := by nlinarith [show 2 ≤ k * b by nlinarith]
        dsimp only [BMax]
        nlinarith [Nat.mul_le_mul_left k ! (Nat.mul_le_mul_left (k * b) hTb),
          Nat.mul_le_mul_left k ! hkt, show k ! * (k * b * T b) = (k * b) * k ! * T b by ring]
      have hpow : 4 * (k * b) ≤ 16 ^ ((k - 1) * b) := by
        nlinarith [eight_mul_le_sixteen_pow ((k - 1) * b) (Nat.mul_pos (by omega) hb),
          Nat.mul_le_mul_right b (show k ≤ 2 * (k - 1) by omega)]
      have hfac2 : (k !) ^ 2 * (b !) ^ 2 ≤ ((k * b) !) ^ 2 :=
        (mul_pow k ! b ! 2) ▸ Nat.pow_le_pow_left (if hb1 : b = 1 then
          hb1 ▸ by simp only [Nat.factorial_one, mul_one, le_refl]
        else (Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add k b)).trans
          (Nat.factorial_le (by nlinarith [show 2 ≤ b by omega]))) 2
      have hexp : 16 ^ ((k - 1) * b) * 16 ^ b = 16 ^ (k * b) := by
        rw [← pow_add, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      exact hpre.trans ((Nat.mul_le_mul (Nat.mul_le_mul hpow (by nlinarith)) le_rfl).trans
        ((by ring : 16 ^ ((k - 1) * b) * (k !) ^ 2 * ((b !) ^ 2 * 16 ^ b) =
          ((k !) ^ 2 * (b !) ^ 2) * (16 ^ ((k - 1) * b) * 16 ^ b)).le.trans
          (hexp ▸ Nat.mul_le_mul_right _ hfac2))))
    (fun _ hk => Nat.factorial_le hk)
    (fun hJ _ _ htr htwo hKv => (blockKernel_index_le_factorial hJ htr htwo hKv).1)
    I.window.length I hI rfl rfl le_rfl trivial
  exact ⟨r, hr, hrun.mono (modeFrame_add_le hd₀ I hI (I.deg !))⟩

/-! ### 5. Unified `iterateWhile` `MultiTapeTM` and `ComputableInPolyTime` certificates -/

private theorem pow_bound_BTot {C D d₁ M L : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) :
    (C * M * (L + 1) ^ D + L + 1) ^ d₁ ≤ (C + 1) ^ d₁ * M ^ d₁ * (L + 1) ^ (D * d₁) := by
  have hLD : L + 1 ≤ (L + 1) ^ D := Nat.le_self_pow (by omega) (L + 1)
  have h1 : C * M * (L + 1) ^ D + L + 1 ≤ (C + 1) * M * (L + 1) ^ D := by nlinarith
  exact (Nat.pow_le_pow_left h1 d₁).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul])

private theorem pow_bound_unified {c₁ C D d₁ r M F L : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (hF : 1 ≤ F)
    (hr : r + 1 ≤ 10 * M ^ 2 * F * (L + 1) ^ 3) :
    c₁ * (r + 1) * (C * M * (L + 1) ^ D + L + 1) ^ d₁ ≤
    c₁ * 10 * (C + 1) ^ d₁ * (M * F * (L + 1)) ^ (D * d₁ + 3) := by
  have hB := pow_bound_BTot (C := C) (D := D) (d₁ := d₁) (M := M) (L := L) hD hM
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hB).trans ?_
  rw [show c₁ * (10 * M ^ 2 * F * (L + 1) ^ 3) * ((C + 1) ^ d₁ * M ^ d₁ * (L + 1) ^ (D * d₁)) =
      c₁ * 10 * (C + 1) ^ d₁ * (M ^ (2 + d₁) * F ^ 1 * (L + 1) ^ (D * d₁ + 3)) by
        rw [pow_add, pow_add, pow_one]; ring, mul_pow, mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right hM (by nlinarith)) (Nat.pow_le_pow_right hF (by omega))) le_rfl)

open Classical in
/-- **Unified `iterateWhile` `MultiTapeTM` certification for `luksSolve`:** a single deterministic
binary multi-tape Turing machine computes `luksSolve` on all `StringIsoInstance` inputs, running in
strict polynomial time and space on all nilpotent valid instances (and malformed inputs), and in an
explicit factorial-exponential fallback bound on arbitrary valid instances. -/
theorem exists_computableInTimeAndSpace_luksSolve :
    ∃ c d, ComputableInTimeAndSpace luksSolve encStringIsoInstance encOptionIsoCoset
      (fun I =>
        c * (if hI : I.Valid then
              if Group.IsNilpotent (I.groupSubgroup hI) then
                ((encStringIsoInstance I).length + 1) ^ d
              else
                ((I.deg ! + 1) * 16 ^ I.deg * ((encStringIsoInstance I).length + 1)) ^ d
            else ((encStringIsoInstance I).length + 1) ^ d))
      (fun I =>
        c * (if hI : I.Valid then
              if Group.IsNilpotent (I.groupSubgroup hI) then
                ((encStringIsoInstance I).length + 1) ^ d
              else
                ((I.deg ! + 1) * ((encStringIsoInstance I).length + 1)) ^ d
            else ((encStringIsoInstance I).length + 1) ^ d)) := by
  obtain ⟨C₁, D₁, hNil⟩ := exists_runsTo_luksSolve_nilpotent
  obtain ⟨C₂, D₂, hGen⟩ := exists_runsTo_luksSolve_general
  set C := max C₁ C₂
  set D := max D₁ D₂ + 1
  let M (I : StringIsoInstance) : ℕ :=
    if hI : I.Valid then if Group.IsNilpotent (I.groupSubgroup hI) then 1 else I.deg ! + 1 else 1
  let F (I : StringIsoInstance) : ℕ :=
    if hI : I.Valid then if Group.IsNilpotent (I.groupSubgroup hI) then 1 else 16 ^ I.deg else 1
  let BTot (I : StringIsoInstance) : ℕ := C * M I * ((encStringIsoInstance I).length + 1) ^ D
  have hM1 (I : StringIsoInstance) : 1 ≤ M I := by dsimp only [M]; split_ifs <;> omega
  have hF1 (I : StringIsoInstance) : 1 ≤ F I := by
    dsimp only [F]; split_ifs <;> [exact le_rfl; exact Nat.one_le_pow _ _ (by omega); exact le_rfl]
  have hex : ∀ I (hI : I.Valid),
      ∃ r, r + 1 ≤ 10 * M I ^ 2 * F I * ((encStringIsoInstance I).length + 1) ^ 3 ∧
        RunsTo luksDispatch I (luksSolve I) r (BTot I) := fun I hI => by
    set L := (encStringIsoInstance I).length
    have hdegL := (deg_and_strs_le_length_enc I).1
    have hw := List.length_le_of_nodup_lt hI.window_nodup hI.window_lt
    have hL3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    by_cases hN : Group.IsNilpotent (I.groupSubgroup hI)
    · obtain ⟨r, hr, hrun⟩ := hNil hI hN
      refine ⟨r, by
          simp only [M, F, hI, hN, ↓reduceDIte, ↓reduceIte, one_pow, mul_one]
          linarith [Nat.pow_le_pow_left (show I.window.length ≤ L + 1 by omega) 3],
        by simpa only [BTot, M, hI, hN, ↓reduceDIte, ↓reduceIte, mul_one] using (hrun.mono
          (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (by omega))))⟩
    · obtain ⟨r, hr, hrun⟩ := hGen hI
      have hP1 : 1 ≤ 16 ^ I.deg := Nat.one_le_pow _ _ (by omega)
      have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.factorial_le hw).trans
        (Nat.le_succ _)) 2) (Nat.pow_le_pow_right (by omega : 1 ≤ 16) hw)
      have h2 : 1 ≤ (I.deg ! + 1) ^ 2 * 16 ^ I.deg := Nat.mul_pos (Nat.pow_pos (by omega)) hP1
      refine ⟨r, by simp only [M, F, hI, hN, ↓reduceDIte, ↓reduceIte]; nlinarith,
        by simpa only [BTot, M, hI, hN, ↓reduceDIte, ↓reduceIte] using (hrun.mono
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_max_right _ _))
            (Nat.pow_le_pow_right (by omega) (by omega))))⟩
  choose r hr_bd hrun using hex
  let rTot (I : StringIsoInstance) : ℕ := if hI : I.Valid then r I hI else 0
  obtain ⟨c₁, d₁, htm⟩ := exists_computableInTimeAndSpace_trampoline
    computableInPolyTime_luksDispatch (r := rTot) (B := BTot) (fun _ hI => luksSolve_invalid hI)
    (fun I hI => by simpa only [rTot, hI, ↓reduceDIte] using hrun I hI)
  have hD : 1 ≤ D := by omega
  refine ⟨c₁ * 10 * (C + 1) ^ d₁, D * d₁ + 3, ComputableInTimeAndSpace.mono htm
    (fun I => ?_) (fun I => ?_)⟩
  · have hrTot : rTot I + 1 ≤ 10 * M I ^ 2 * F I * ((encStringIsoInstance I).length + 1) ^ 3 := by
      by_cases hI : I.Valid
      · simpa only [rTot, hI, ↓reduceDIte] using hr_bd I hI
      · simp only [rTot, M, F, hI, ↓reduceDIte, zero_add, one_pow, mul_one]
        linarith [Nat.one_le_pow 3 ((encStringIsoInstance I).length + 1) (by omega)]
    have h := pow_bound_unified (c₁ := c₁) (C := C) (D := D) (d₁ := d₁) hD (hM1 I) (hF1 I) hrTot
    dsimp only [BTot, M, F] at h ⊢
    split_ifs at h ⊢ <;> simpa only [one_mul, mul_one] using h
  · have h0 : 0 + 1 ≤ 10 * M I ^ 2 * 1 * ((encStringIsoInstance I).length + 1) ^ 3 := by
      have h1 : 1 ≤ M I ^ 2 := Nat.one_le_pow _ _ (hM1 I)
      have h2 : 1 ≤ ((encStringIsoInstance I).length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h := pow_bound_unified (c₁ := c₁) (C := C) (D := D) (d₁ := d₁) hD (hM1 I) le_rfl h0
    dsimp only [BTot, M] at h ⊢
    split_ifs at h ⊢ <;> simpa only [zero_add, one_mul, mul_one] using h

/-- Subtype of `StringIsoInstance` whose valid instances have nilpotent ambient group. -/
abbrev NilpotentStringIsoInstance : Type :=
  { I : StringIsoInstance // ∀ hI : I.Valid, Group.IsNilpotent (I.groupSubgroup hI) }

/-- Encoding of `NilpotentStringIsoInstance` inherited from `encStringIsoInstance`. -/
abbrev encNilpotentStringIsoInstance : NilpotentStringIsoInstance ↪ List Bool :=
  Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encStringIsoInstance

/-- **Direct `ComputableInPolyTime` theorem on nilpotent string-isomorphism instances:**
`luksSolve` runs in strict polynomial time and space on all `NilpotentStringIsoInstance` inputs. -/
theorem computableInPolyTime_luksSolve_nilpotent :
    ComputableInPolyTime (fun I : NilpotentStringIsoInstance => luksSolve I.val)
      encNilpotentStringIsoInstance encOptionIsoCoset := by
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ := exists_computableInTimeAndSpace_luksSolve
  refine ⟨fun n => c * (n + 1) ^ d, fun n => c * (n + 1) ^ d,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c, d, fun _ => le_rfl⟩, k, State, hfin, tm, fun I => ?_⟩
  have h := htm I.val
  by_cases hI : I.val.Valid
  · have hN := I.property hI
    simpa only [encNilpotentStringIsoInstance, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, hI, hN, ↓reduceDIte, ↓reduceIte] using h
  · simpa only [encNilpotentStringIsoInstance, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, hI, ↓reduceDIte] using h

end Cslib.Algorithms.GraphIsomorphism.Babai.Luks
