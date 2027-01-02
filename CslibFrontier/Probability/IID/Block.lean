/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Probability.IID

/-!
# Block decomposition of independent draws

Splitting `k * m` independent draws from `μ` into `k` consecutive blocks of length `m` via
`Cslib.BitString.block` gives `k` independent draws of `Cslib.Probability.PMF.iid μ m`
(`Cslib.Probability.PMF.iid_map_block`). Similarly, splitting `a + b` independent draws into their
prefix of length `a` and suffix of length `b` gives two independent draws (`iid_map_split`,
`iid_bind_split`, `iid_add_eq_bind_append`).

## Main results

* `Cslib.Probability.PMF.iid_map_block`: cutting `iid μ (k * m)` into `k` blocks of length `m`
  produces `iid (iid μ m) k`.
* `Cslib.Probability.PMF.iid_map_split`, `Cslib.Probability.PMF.iid_bind_split`,
  `Cslib.Probability.PMF.iid_add_eq_bind_append`: splitting `iid μ (a + b)` into independent
  blocks of sizes `a` and `b`.
-/

public section

namespace Cslib.Probability.PMF

variable {α : Type*}

/-- Splitting `k * m` independent draws from `μ` into `k` blocks of size `m` gives `k`
independent draws of `iid μ m`. -/
theorem iid_map_block (μ : PMF α) (k m : ℕ) :
    (iid μ (k * m)).map (BitString.block (α := α) (m := k) (k := m)) =
      iid (iid μ m) k := by
  ext B
  change ((iid μ (k * m)).map (BitString.blocksEquiv (α := α) (m := k) (k := m))) B = _
  rw [map_equiv_apply, iid_apply, iid_apply]
  have hprod :
      ∏ p : Fin (k * m), μ ((BitString.blocksEquiv (α := α) (m := k) (k := m)).symm B p) =
        ∏ jl : Fin k × Fin m, μ (B jl.1 jl.2) :=
    Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  rw [hprod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [iid_apply]

/-- Splitting `a + b` independent draws from `μ` into their prefix of length `a` and suffix of
length `b` yields two independent i.i.d. draws. -/
theorem iid_map_split (μ : PMF α) (a b : ℕ) :
    (iid μ (a + b)).map (fun x => (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)) =
      (iid μ a).bind fun x => (iid μ b).map fun y => (x, y) := by
  ext ⟨x, y⟩
  let e : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) :=
    { toFun := fun z => (z ∘ Fin.castAdd b, z ∘ Fin.natAdd a)
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => funext <|
        Fin.addCases (fun i => Fin.append_left _ _ i) (fun j => Fin.append_right _ _ j)
      right_inv := fun p => Prod.ext
        (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2)) }
  change ((iid μ (a + b)).map e) (x, y) = _
  rw [map_equiv_apply, iid_apply]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  rw [bind_map_prodMk_apply, iid_apply, iid_apply]

/-- Binding `a + b` independent draws from `μ` through a kernel depending on the prefix of length
`a` and suffix of length `b` factors into two independent `iid` binds. -/
theorem iid_bind_split {β : Type*} (μ : PMF α) (a b : ℕ)
    (f : (Fin a → α) → (Fin b → α) → PMF β) :
    ((iid μ (a + b)).bind fun x => f (x ∘ Fin.castAdd b) (x ∘ Fin.natAdd a)) =
      (iid μ a).bind fun x => (iid μ b).bind fun y => f x y := by
  have hm : ((iid μ (a + b)).bind fun x => f (x ∘ Fin.castAdd b) (x ∘ Fin.natAdd a)) =
      ((iid μ (a + b)).map fun x => (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)).bind
        fun p => f p.1 p.2 :=
    (PMF.bind_map (iid μ (a + b))
      (fun x => (x ∘ Fin.castAdd b, x ∘ Fin.natAdd a)) (fun p => f p.1 p.2)).symm
  rw [hm, iid_map_split, PMF.bind_bind]
  refine congrArg (iid μ a).bind (funext fun x => ?_)
  rw [PMF.bind_map]
  rfl

/-- Drawing `a + b` independent samples from `μ` equals drawing `a` and `b` independent samples
and concatenating them with `Fin.append`. -/
theorem iid_add_eq_bind_append (μ : PMF α) (a b : ℕ) :
    iid μ (a + b) = (iid μ a).bind fun x => (iid μ b).map fun y => Fin.append x y := by
  have h := iid_bind_split μ a b fun x y => PMF.pure (Fin.append x y)
  have hcomp : (fun z : Fin (a + b) → α =>
      PMF.pure (Fin.append (z ∘ Fin.castAdd b) (z ∘ Fin.natAdd a))) = PMF.pure :=
    funext fun z => congrArg PMF.pure <| funext <|
      Fin.addCases (fun i => Fin.append_left _ _ i) (fun j => Fin.append_right _ _ j)
  rw [hcomp, PMF.bind_pure] at h
  exact h.trans (congrArg (iid μ a).bind (funext fun x => PMF.bind_pure_comp (Fin.append x) _))

end Cslib.Probability.PMF
