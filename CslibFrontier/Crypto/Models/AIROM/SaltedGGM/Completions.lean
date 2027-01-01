/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Probability.Product.Resample

/-!
# Product Completion Helpers for Salted GGM Hybrids

Internal helper module supplying independent product-distribution completion lemmas for partial
tables of seeds and optional seed pairs, used by
`CslibFrontier.Crypto.Models.AIROM.SaltedGGM.Hybrids`.
-/

namespace Cslib.Crypto.AIROM.SaltedGGM

open Cslib.Probability

/-- Read the `b`-branch optional seed from a pair of optional seeds. -/
@[expose] public def getOpt {Seed : Type} (o : Option Seed × Option Seed) (b : Bool) :
    Option Seed :=
  if b then o.2 else o.1

/-- Write `some v` to the `b`-branch of a pair of optional seeds. -/
@[expose] public def setOpt {Seed : Type} (o : Option Seed × Option Seed) (b : Bool) (v : Seed) :
    Option Seed × Option Seed :=
  if b then (o.1, some v) else (some v, o.2)

section Completions

variable {Seed : Type} [Fintype Seed] [Nonempty Seed]

private noncomputable def sampleMissing : Option Seed → PMF Seed
  | some v => PMF.pure v
  | none => PMF.uniformOfFintype Seed

/-- Complete a partial map `alpha -> Option Seed` by sampling missing entries uniformly. -/
public noncomputable def completeMap {α : Type} [Fintype α]
    (m : α → Option Seed) : PMF (α → Seed) :=
  Probability.PMF.pi fun p => sampleMissing (m p)

private noncomputable def optPmf : Option Seed × Option Seed → PMF (Option (Seed × Seed))
  | (none, none) => PMF.pure none
  | (some v0, none) => (PMF.uniformOfFintype Seed).map fun v1 => some (v0, v1)
  | (none, some v1) => (PMF.uniformOfFintype Seed).map fun v0 => some (v0, v1)
  | (some v0, some v1) => PMF.pure (some (v0, v1))

/-- Complete a table of branch-wise optional seeds into a table of optional seed pairs. -/
public noncomputable def completeOpt {i : ℕ} (m : BitString i → Option Seed × Option Seed) :
    PMF (BitString i → Option (Seed × Seed)) :=
  Probability.PMF.pi fun p => optPmf (m p)

/-- Completing the all-`none` map yields the uniform distribution on total maps. -/
public theorem completeMap_none {α : Type} [Fintype α] [DecidableEq α] :
    completeMap (Seed := Seed) (fun _ : α => none) = PMF.uniformOfFintype (α → Seed) := by
  change Probability.PMF.pi (fun _ : α => PMF.uniformOfFintype Seed) = _
  rw [Probability.PMF.pi_uniformOfFintype]

/-- Sampling a missing coordinate uniformly and completing agrees with completing directly. -/
public theorem completeMap_bind_update_none {α : Type} [Fintype α] [DecidableEq α]
    (m : α → Option Seed) {p : α} (hp : m p = none) :
    ((PMF.uniformOfFintype Seed).bind fun v => completeMap (Function.update m p (some v))) =
      completeMap m := by
  have h1 (v : Seed) :
      completeMap (Function.update m p (some v)) =
        Probability.PMF.pi (Function.update (fun q => sampleMissing (m q)) p (PMF.pure v)) := by
    unfold completeMap
    congr 1
    funext q
    by_cases hq : q = p <;> simp [hq, sampleMissing]
  have h2 := Probability.PMF.bind_pi_function_update
    (fun q => sampleMissing (m q)) p (PMF.uniformOfFintype Seed) PMF.pure
  rw [PMF.bind_pure] at h2
  have h1' : ((PMF.uniformOfFintype Seed).bind fun v =>
      completeMap (Function.update m p (some v))) =
      Probability.PMF.pi (Function.update (fun q => sampleMissing (m q)) p
        (PMF.uniformOfFintype Seed)) := by
    rw [← h2]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    rw [h1 v, Probability.PMF.pi_update_pure]
    rfl
  rw [h1']
  exact congrArg Probability.PMF.pi (Function.update_eq_self_iff.mpr (by simp [hp, sampleMissing]))

/-- Support functions of `completeMap m` agree with every defined entry of `m`. -/
public theorem completeMap_support_of_some {α : Type} [Fintype α]
    (m : α → Option Seed) (p : α) (u : Seed) (hm : m p = some u)
    {f : α → Seed} (hf : f ∈ (completeMap m).support) :
    f p = u := by
  simp only [completeMap, PMF.mem_support_iff, Probability.PMF.pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hf
  simpa [hm, sampleMissing, PMF.pure_apply] using hf p

/-- Completing the all-`(none, none)` table produces the point mass on `fun _ => none`. -/
public theorem completeOpt_all_none {i : ℕ} :
    completeOpt (Seed := Seed) (fun _ : BitString i => (none, none)) =
      PMF.pure (fun _ => none) := by
  change Probability.PMF.pi (fun _ : BitString i => PMF.pure none) = _
  exact Probability.PMF.pi_pure _

/-- Updating an empty entry `(none, none)` at branch `b` with `v` samples the sibling uniformly. -/
public theorem completeOpt_update_none_eq {i : ℕ}
    (m : BitString i → Option Seed × Option Seed) (p : BitString i) (b : Bool)
    (hmp : m p = (none, none)) (v : Seed) :
    completeOpt (Function.update m p (setOpt (m p) b v)) =
      (PMF.uniformOfFintype Seed).bind fun w =>
        (completeOpt m).map fun c =>
          Function.update c p (some (if b then (w, v) else (v, w))) := by
  have hl : completeOpt (Function.update m p (setOpt (m p) b v)) =
      Probability.PMF.pi (Function.update (fun q => optPmf (m q)) p
        ((PMF.uniformOfFintype Seed).map fun w => some (if b then (w, v) else (v, w)))) := by
    unfold completeOpt
    congr 1
    funext q
    by_cases hq : q = p
    · subst hq
      cases b <;> simp [setOpt, hmp, optPmf]
    · simp [hq]
  have h2 := Probability.PMF.bind_pi_function_update (fun q => optPmf (m q)) p
    ((PMF.uniformOfFintype Seed).map fun w => some (if b then (w, v) else (v, w))) PMF.pure
  rw [PMF.bind_map] at h2
  rw [hl]
  refine (PMF.bind_pure _).symm.trans (h2.symm.trans ?_)
  simp only [Function.comp_def]
  rfl

/-- Sampling a missing branch when its sibling is already set agrees with completing directly. -/
public theorem completeOpt_bind_update_some_other {i : ℕ}
    (m : BitString i → Option Seed × Option Seed) (p : BitString i) (b : Bool) (w : Seed)
    (hmp : m p = if b then (some w, none) else (none, some w)) :
    ((PMF.uniformOfFintype Seed).bind fun v =>
      completeOpt (Function.update m p (setOpt (m p) b v))) = completeOpt m := by
  have h1 (v : Seed) :
      completeOpt (Function.update m p (setOpt (m p) b v)) =
        Probability.PMF.pi (Function.update (fun q => optPmf (m q)) p
          (PMF.pure (some (if b then (w, v) else (v, w))))) := by
    unfold completeOpt
    congr 1
    funext q
    by_cases hq : q = p
    · subst hq
      cases b <;> simp [setOpt, hmp, optPmf]
    · simp [hq]
  simp_rw [h1, Probability.PMF.pi_update_pure]
  have h2 := Probability.PMF.bind_pi_function_update (fun q => optPmf (m q)) p
    ((PMF.uniformOfFintype Seed).map fun v => some (if b then (w, v) else (v, w))) PMF.pure
  rw [PMF.bind_map, PMF.bind_pure] at h2
  refine h2.trans (congrArg Probability.PMF.pi (Function.update_eq_self_iff.mpr ?_))
  cases b <;> simp [hmp, optPmf]

/-- Support tables of `completeOpt m` preserve every defined branch entry of `m`. -/
public theorem completeOpt_support_of_getOpt_some {i : ℕ}
    (m : BitString i → Option Seed × Option Seed) (p : BitString i) (b : Bool) (v : Seed)
    (h : getOpt (m p) b = some v) {c : BitString i → Option (Seed × Seed)}
    (hc : c ∈ (completeOpt m).support) :
    ∃ pair, c p = some pair ∧ (if b then pair.2 else pair.1) = v := by
  simp only [completeOpt, PMF.mem_support_iff, Probability.PMF.pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hc
  have hp := hc p
  cases hmp : m p with
  | mk o0 o1 =>
    rw [hmp] at h hp
    cases b
    · simp only [getOpt, Bool.false_eq_true, ↓reduceIte] at h
      subst h
      cases o1 with
      | none =>
        simp only [optPmf, PMF.map_apply, tsum_fintype] at hp
        by_contra hno
        exact hp (Finset.sum_eq_zero fun v1 _ => by
          split_ifs with heq
          · exact absurd ⟨(v, v1), heq, rfl⟩ hno
          · rfl)
      | some v1 =>
        simp only [optPmf, PMF.pure_apply] at hp
        exact ⟨(v, v1), by by_contra hne; simp [hne] at hp, rfl⟩
    · simp only [getOpt, ↓reduceIte] at h
      subst h
      cases o0 with
      | none =>
        simp only [optPmf, PMF.map_apply, tsum_fintype] at hp
        by_contra hno
        exact hp (Finset.sum_eq_zero fun v0 _ => by
          split_ifs with heq
          · exact absurd ⟨(v0, v), heq, rfl⟩ hno
          · rfl)
      | some v0 =>
        simp only [optPmf, PMF.pure_apply] at hp
        exact ⟨(v0, v), by by_contra hne; simp [hne] at hp, rfl⟩

/-- Support tables of `completeOpt m` map `(none, none)` entries to `none`. -/
public theorem completeOpt_support_of_none {i : ℕ}
    (m : BitString i → Option Seed × Option Seed) (p : BitString i)
    (hmp : m p = (none, none)) {c : BitString i → Option (Seed × Seed)}
    (hc : c ∈ (completeOpt m).support) :
    c p = none := by
  simp only [completeOpt, PMF.mem_support_iff, Probability.PMF.pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hc
  simpa [hmp, optPmf, PMF.pure_apply] using hc p

/-- Support tables of `completeOpt m` map `(some v0, some v1)` entries to `some (v0, v1)`. -/
public theorem completeOpt_support_of_full {i : ℕ}
    (m : BitString i → Option Seed × Option Seed) (p : BitString i) (v0 v1 : Seed)
    (hmp : m p = (some v0, some v1)) {c : BitString i → Option (Seed × Seed)}
    (hc : c ∈ (completeOpt m).support) :
    c p = some (v0, v1) := by
  simp only [completeOpt, PMF.mem_support_iff, Probability.PMF.pi_apply,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hc
  simpa [hmp, optPmf, PMF.pure_apply] using hc p

end Completions

end Cslib.Crypto.AIROM.SaltedGGM
