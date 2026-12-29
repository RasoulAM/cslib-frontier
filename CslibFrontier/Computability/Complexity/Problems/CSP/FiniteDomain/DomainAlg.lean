/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

/-!
# Induced domain WNU algebras for multi-sorted finite-domain CSPs

This module provides `Cslib.Complexity.FinCSP.MultiSortedCSP.domWNUAlg`, equipping each variable
subdomain `I.domSet d x.val` of a `MultiSortedCSP` carrying an idempotent `m`-ary polymorphism
`w : (Fin m → Fin d) → Fin d` (`[NeZero m]`) with the induced single-operation idempotent algebra
`IdemAlg (IdemAlg.wnuSig m) (I.domSet d x.val)`.

## Main definitions

* `Cslib.Complexity.FinCSP.MultiSortedCSP.domWNUAlg`: induced `IdemAlg (wnuSig m)` on the
  variable subdomain `I.domSet d x.val` from an idempotent polymorphism `w` of `I`.
-/

public section

namespace Cslib.Complexity.FinCSP

/-- Induced `IdemAlg (wnuSig m)` on the subdomain `I.domSet d x.val` of variable `x` from an
idempotent polymorphism `w` of `I`. -/
@[expose] def MultiSortedCSP.domWNUAlg {m : ℕ} [NeZero m] (I : MultiSortedCSP) (d : ℕ)
    (w : (Fin m → Fin d) → Fin d) (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (x : Fin I.numVars) :
    Cslib.Logic.Polymorphism.IdemAlg (Cslib.Logic.Polymorphism.IdemAlg.wnuSig m)
      (I.domSet d x.val) :=
  Cslib.Logic.Polymorphism.IdemAlg.wnuAlg m
    (fun a => ⟨w (fun k => (a k).val), hpoly.1 x.val x.isLt _ fun k => (a k).property⟩)
    (fun a => Subtype.ext (hw_idem a.val))

end Cslib.Complexity.FinCSP

end
