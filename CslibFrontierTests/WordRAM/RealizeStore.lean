/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Realize
import CslibFrontier.Tactic.RealizeStore

/-!
# Regression tests for `CslibFrontier.Tactic.RealizeStore`

Focused positive and negative (`#guard_msgs`) tests for the zero-work `Store.Realizes` extension of
`realize`:

1. Lifting a `Basis.exact` `Store.Realizes.growBy` certificate into `Basis.standard` along a local
   `Basis.Simulates.exactStandard` witness (`mapSimulates` branch).
2. Non-tail `Store.shrink`, closing the continuation domain directly against the closed-form
   `AddressSpace.pop?` next store without unfolding `Store.spec`.
3. Native `<` and `>` branch guards (including staging a non-live `0` operand on `>`).
4. Fall-through to flat `Realizes` and `RealizesBounded` goals when `RealizeStore` is imported.
5. Negative `#guard_msgs` checks verifying `no_fallback` preserves `RealizeStore`'s own diagnostics
   on nonzero local work, unsupported `Store.Op.len`, and input-dependent ports.
-/

public section

namespace CslibFrontierTests.WordRAM.RealizeStore

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure.WordRAM.AddressSpace

/-- Single fully resizable port signature used by the regression tests. -/
abbrev testRwSig : AddressSpaceSig Unit := fun _ => .readWrite .full

/-! ### Positive tests -/

/-- A local `Basis.Simulates.exactStandard` witness lifts `Store.Realizes.growBy` from
`Basis.exact` to `Basis.standard`. -/
theorem test_growBy_mapSimulates_standard :
    Store.Realizes testRwSig .standard (fun n : ℕ => Store.growBy () rfl n)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [Basis.Simulates.exactStandard, Store.Realizes.growBy (σ := testRwSig) () rfl]

/-- Non-tail `Store.shrink` exposes the closed-form `pop?` next store so `realize` closes the
continuation's domain hypothesis at reducible transparency. -/
theorem test_shrink_non_tail (k : ℕ → Store.Prog testRwSig ℕ)
    (P : AddressSpaceStore Unit → Prop)
    (hk : Store.Realizes testRwSig .exact k WordEncoding.encode WordEncoding.encode
      (fun _ _ s => P s) (fun _ _ => 0)) :
    Store.Realizes testRwSig .exact
      (fun n : ℕ => do
        Store.shrink () rfl
        k n)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ s => P (Function.update s () ((s ()).pop?.getD (s ()))))
      (fun _ _ => 0) := by
  realize

/-- Native `<` and `>` guards (including a staged `0` operand on `>`) lower through `realize`. -/
theorem test_branch_lt_gt :
    Store.Realizes testRwSig .exact
      (fun d : ℕ × ℕ =>
        if d.1 < d.2 then pure d.1
        else if d.1 > 0 then pure d.2
        else pure 0)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- `realize` falls through to flat `Realizes` goals when `RealizeStore` is imported. -/
theorem test_fallthrough_realizes :
    Realizes .exact (fun n : ℕ => Memory.read n)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- `realize` falls through to flat `RealizesBounded` goals when `RealizeStore` is imported. -/
theorem test_fallthrough_realizesBounded :
    RealizesBounded .exact (fun n : ℕ => Memory.read n)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-! ### Negative tests (`#guard_msgs`, `no_fallback`) -/

/-- error: realize: `Store.Realizes` requires zero local work, got -/
#guard_msgs (error, substring := true) in
example :
    Store.Realizes testRwSig .exact (fun n : ℕ => pure n)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 1) := by
  realize

/-- error: realize: unsupported store operation -/
#guard_msgs (error, substring := true) in
example :
    Store.Realizes testRwSig .exact
      (fun _ : Unit => PFunctor.FreeM.lift (P := ⟨Store.Op testRwSig, Store.Op.Result⟩) (.len ()))
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- error: realize: store port must be static, independent of the input -/
#guard_msgs (error, substring := true) in
example :
    Store.Realizes (fun _ : ℕ => .readWrite .full) .exact
      (fun d : ℕ => Store.read d d)
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- error: realize: `Store.onPort` port must be static -/
#guard_msgs (error, substring := true) in
example :
    Store.Realizes (fun _ : ℕ => .readWrite .full) .exact
      (fun d : ℕ => Store.onPort d rfl (Memory.read d))
      WordEncoding.encode WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

end CslibFrontierTests.WordRAM.RealizeStore

end
