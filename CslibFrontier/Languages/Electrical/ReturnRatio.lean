/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.GainMarginCertificate
import CslibFrontier.Tactic.SumRing

/-!
# Loops named in a netlist: the return ratio of a controlled source

The loop gain of a circuit depends on where the loop is broken. This module names the loop by a
controlled source, a `G` (VCCS) or `E` (VCVS) element, and uses Bode's **return ratio** with
respect to it: replace the dependent quantity `k v_c` of the source (its current, or its voltage)
by an independent test input `x`, and measure the controlling voltage `v_c = φ_cp - φ_cn` that the
circuit returns; the return ratio is `T = -k v_c / x`, so that `1 + T` is the return difference
and `T` is the loop gain `L` of the margin checks for a negative-feedback loop.

## The loop netlist

`Cslib.Electrical.Netlist.loopNetlist c b` is the transformation of the netlist `c`: the branch
`b` (0-based) becomes an independent source of the same kind and orientation, a current source for
a `G` element and a voltage source for an `E` element, driven by a new input port, numbered
`c.inputs`, and with value `0`; every other independent source keeps its input port and gets the
value `0` (the return ratio is a small-signal quantity, and then `z₀ = 0` is an operating point).
The probe `Netlist.loopProbe c b` is `-v_c = φ_cn - φ_cp`, and `Netlist.loopGain c b` is the value
`k` of the element (siemens for `G`, dimensionless for `E`).

A certificate `Cslib.Electrical.LoopCert` is an index-one decoupling of the modified nodal
equations of the loop netlist with the input data of its realization, as in
`Cslib.Electrical.Text.NetlistCert` but without a Lyapunov matrix: the open loop need not be
stable (a type II phase-locked loop has a double pole at `s = 0`). `LoopCert.check` accepts it for
a well-formed netlist whose branch `b` is a controlled source. The **return ratio**
`Netlist.returnRatio c b cert s` is `k` times the transfer function of the checked realization
`(c.loopNetlist b).sparseRealization cert.dec cert.real [c.loopProbe b]` from the test input to
the probe, at `s`. Acceptance gives, through
`Cslib.Electrical.Netlist.isTrajectoryOn_iff_sparseRealization`, that this realization describes
exactly the Kirchhoff trajectories of the loop netlist (`LoopCert.isTrajectoryOn_iff`).

## The loop gain of the margin checks

`LoopCert.loopLTI cert c b` is a single-input, single-output rational model
(`Cslib.LinearAlgebra.RatLTI`) with the state matrix of the decoupling, the test input's column of
the input matrix, and the probe's rows scaled by `k`. Its transfer function **is** the return
ratio, for every `s` (`LoopCert.transferFunction_loopLTI`). So the phase- and gain-margin checks
of `CslibFrontier.Algorithms.LinearAlgebra.MarginCertificate` and
`CslibFrontier.Algorithms.LinearAlgebra.GainMarginCertificate`, run on `loopLTI` with
`decide +kernel`, are statements about the return ratio of the named element: rewrite with
`LoopCert.transferFunction_loopLTI` and apply the margin theorems of those modules to `loopLTI`.

`Cslib.Electrical.Text.loopText s name cert` reads the netlist text `s`, finds the element called
`name` (exact spelling) and checks `cert` for it (`Text.exists_parse_of_loopText`).

## Main definitions

* `Cslib.Electrical.Netlist.loopNetlist`, `Netlist.loopProbe`, `Netlist.loopGain`.
* `Cslib.Electrical.LoopCert`, `LoopCert.check`, `LoopCert.loopLTI`.
* `Cslib.Electrical.Netlist.returnRatio`.
* `Cslib.Electrical.Text.loopText`.

## Main results

* `Cslib.Electrical.LoopCert.transferFunction_loopLTI`: the loop gain of the margin checks is the
  return ratio.
* `Cslib.Electrical.LoopCert.isTrajectoryOn_iff`: the realization of the return ratio is checked
  against the Kirchhoff semantics of the loop netlist.
-/

public section

open Matrix Mathlib.Tactic.Matrix Complex Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace Element

/-- The element that replaces the controlled source at which the loop is broken: an independent
source of the same kind, with value `0` and the input port `k`. Other elements are unchanged. -/
@[expose] def openLoop (k : ℕ) : Element → Element
  | vccs _ _ _ => currentSource 0 (some k)
  | vcvs _ _ _ => voltageSource 0 (some k)
  | e => e

/-- An independent source with its value set to `0` (its input port is kept); other elements are
unchanged. -/
@[expose] def zeroSource : Element → Element
  | voltageSource _ input => voltageSource 0 input
  | currentSource _ input => currentSource 0 input
  | e => e

/-- Whether the element is a controlled source (`G` or `E`). -/
@[expose] def isControlled : Element → Bool
  | vccs _ _ _ => true
  | vcvs _ _ _ => true
  | _ => false

/-- The value `k` of a controlled source (`0` for other elements). -/
@[expose] def gain : Element → ℚ
  | vccs g _ _ => g
  | vcvs μ _ _ => μ
  | _ => 0

end Element

namespace Netlist

/-- The branches with branch `b` opened at the input port `k` (`Element.openLoop`) and every other
independent source set to `0`. -/
@[expose] def openBranches (k : ℕ) : ℕ → List Branch → List Branch
  | _, [] => []
  | 0, br :: brs =>
    { br with elem := br.elem.openLoop k } ::
      brs.map fun br => { br with elem := br.elem.zeroSource }
  | b + 1, br :: brs => { br with elem := br.elem.zeroSource } :: openBranches k b brs

/-- `openBranches` changes the branches position by position. -/
theorem openBranches_eq_mapIdx (k : ℕ) : ∀ (b : ℕ) (l : List Branch),
    openBranches k b l = l.mapIdx fun j br =>
      { br with elem := if j = b then br.elem.openLoop k else br.elem.zeroSource }
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, br :: brs => by
    simp only [openBranches, List.mapIdx_cons, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, List.cons.injEq, true_and]
    exact List.ext_getElem (by simp) (by simp)
  | b + 1, br :: brs => by simp [openBranches, List.mapIdx_cons, openBranches_eq_mapIdx k b brs]

variable (c : Netlist) (b : ℕ)

/-- **The loop netlist** of the controlled source `b`: the source replaced by an independent source
of value `0` driven by the new input port `c.inputs`, and the other independent sources set to
`0`. -/
@[expose] def loopNetlist : Netlist where
  nodes := c.nodes
  inputs := c.inputs + 1
  branches := openBranches c.inputs b c.branches

/-- The probe of the loop: `-v_c = φ_cn - φ_cp` for the control nodes of branch `b`. -/
@[expose] def loopProbe : Probe := .voltage (c.branch b).elem.stamp.cn (c.branch b).elem.stamp.cp

/-- The value `k` of the controlled source `b`. -/
@[expose] def loopGain : ℚ := (c.branch b).elem.gain

end Netlist

/-- An untrusted certificate for the return ratio of a controlled source: a structured index-one
decoupling of the modified nodal equations of the loop netlist and the input data of its
realization. -/
structure LoopCert where
  /-- The structured index-one decoupling of the loop netlist's equations. -/
  dec : SparseDecouplingCert
  /-- The input data of the realization. -/
  real : SparseRealizationCert

namespace LoopCert

variable (cert : LoopCert) (c : Netlist) (b : ℕ)

/-- **The check of a loop certificate**: branch `b` is a controlled source, the netlist and the
loop netlist are well formed, and the decoupling, the realization data and the operating point
`0` are accepted for the loop netlist. -/
@[expose] def check : Bool :=
  (c.branch b).elem.isControlled && decide (b < c.branches.length) && c.check &&
    (c.loopNetlist b).check &&
    cert.dec.check (c.loopNetlist b).size (c.loopNetlist b).eSparse (c.loopNetlist b).fSparse &&
    cert.real.check cert.dec (c.loopNetlist b).size (c.loopNetlist b).eSparse
      (c.loopNetlist b).fSparse (c.loopNetlist b).gSparse &&
    isEquilibriumSparse (c.loopNetlist b).size (c.loopNetlist b).fSparse (c.loopNetlist b).bList
      (List.replicate (c.loopNetlist b).size 0)

/-- **The loop gain as a rational model**: the state matrix of the decoupling, the column of the
test input, and the probe's rows scaled by the value `k` of the source. -/
@[expose] def loopLTI : RatLTI cert.dec.k 1 1 where
  A := cert.dec.A
  B := (List.range cert.dec.k).map fun r => [sparseGet (cert.real.B.getD r []) c.inputs]
  C := [(List.range cert.dec.k).map fun col => c.loopGain b * sparseGet
    ((SparseRealizationCert.outputRows cert.dec
      ((c.loopNetlist b).probeSparse [c.loopProbe b])).getD 0 []) col]
  D := [[c.loopGain b * sparseGet
    ((cert.real.feedthroughRows cert.dec
      ((c.loopNetlist b).probeSparse [c.loopProbe b])).getD 0 []) c.inputs]]

end LoopCert

namespace Netlist

/-- **The return ratio** of the controlled source `b` at `s`: `k` times the transfer function of the
checked realization of the loop netlist from the test input to `-v_c`. -/
@[expose] noncomputable def returnRatio (c : Netlist) (b : ℕ) (cert : LoopCert) (s : ℂ) : ℂ :=
  (c.loopGain b : ℂ) *
    ((c.loopNetlist b).sparseRealization cert.dec cert.real [c.loopProbe b]).transferFunction s
      ⟨0, Nat.zero_lt_one⟩ (Fin.last c.inputs)

end Netlist

/-- The `(0, 0)` entry of the transfer function of a system whose state matrix is that of `S`, whose
input column is column `j` of `S`, and whose output row and feedthrough are row `i` of `S` scaled by
`κ`, is `κ` times the entry `(i, j)` of the transfer function of `S`. -/
private theorem transferFunction_select {k m p : ℕ} (S : LTISystem (Fin k) (Fin m) (Fin p))
    (T : LTISystem (Fin k) (Fin 1) (Fin 1)) (κ : ℝ) (i : Fin p) (j : Fin m) (hA : T.A = S.A)
    (hB : ∀ r, T.B r 0 = S.B r j) (hC : ∀ r, T.C 0 r = κ * S.C i r)
    (hD : T.D 0 0 = κ * S.D i j) (s : ℂ) :
    T.transferFunction s 0 0 = κ * S.transferFunction s i j := by
  sum_ring [LTISystem.transferFunction, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
    hA, hB, hC, hD, map_mul, show (algebraMap ℝ ℂ) κ = (κ : ℂ) from rfl]

namespace LoopCert

variable {cert : LoopCert} {c : Netlist} {b : ℕ}

/-- **The loop gain of the margin checks is the return ratio**, at every `s`. -/
theorem transferFunction_loopLTI (s : ℂ) :
    (cert.loopLTI c b).toSystem.transferFunction s 0 0 = c.returnRatio b cert s := by
  rw [Netlist.returnRatio]
  have := transferFunction_select
    ((c.loopNetlist b).sparseRealization cert.dec cert.real [c.loopProbe b])
    (cert.loopLTI c b).toSystem (c.loopGain b) ⟨0, Nat.zero_lt_one⟩ (Fin.last c.inputs) rfl
    (fun r => ?_) (fun r => ?_) ?_ s
  · rw [this]; push_cast; rfl
  · simp [RatLTI.toSystem, loopLTI, Netlist.sparseRealization, ofSparse_apply,
      List.getD_eq_getElem?_getD, r.is_lt, Netlist.loopNetlist]
  · simp [RatLTI.toSystem, loopLTI, Netlist.sparseRealization, ofSparse_apply,
      List.getD_eq_getElem?_getD, r.is_lt]
  · simp [RatLTI.toSystem, loopLTI, Netlist.sparseRealization, ofSparse_apply,
      Netlist.loopNetlist]

/-- The facts that an accepted loop certificate gives about the loop netlist. -/
theorem check_spec (h : cert.check c b = true) :
    (c.branch b).elem.isControlled = true ∧ b < c.branches.length ∧ c.check = true ∧
      (c.loopNetlist b).check = true ∧
      cert.dec.check (c.loopNetlist b).size (c.loopNetlist b).eSparse
        (c.loopNetlist b).fSparse = true ∧
      cert.real.check cert.dec (c.loopNetlist b).size (c.loopNetlist b).eSparse
        (c.loopNetlist b).fSparse (c.loopNetlist b).gSparse = true ∧
      isEquilibriumSparse (c.loopNetlist b).size (c.loopNetlist b).fSparse (c.loopNetlist b).bList
        (List.replicate (c.loopNetlist b).size 0) = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **The realization of the return ratio is checked against the circuit.** For an accepted loop
certificate, on a time set with unique derivatives and for every input signal of the loop netlist
(its original input ports and the test input), `(φ, i)` is a Kirchhoff trajectory of the loop
netlist exactly when it is reconstructed from the state `x = Uᵢ₁ z` of the realization used by
`Netlist.returnRatio` and `x` solves `ẋ = A x + B u`. -/
theorem isTrajectoryOn_iff (h : cert.check c b = true) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {u : ℝ → Fin (c.loopNetlist b).inputs → ℝ} {φ : ℝ → Fin (c.loopNetlist b).nodes → ℝ}
    {i : ℝ → Fin (c.loopNetlist b).branches.length → ℝ} :
    (c.loopNetlist b).IsTrajectoryOn u φ i s ↔
      (∀ t ∈ s, Fin.append (φ t) (i t) =
          realOfList (c.loopNetlist b).size (List.replicate (c.loopNetlist b).size 0) +
          realOfSparse (c.loopNetlist b).size cert.dec.k cert.dec.stateRows *ᵥ
            (realOfSparse cert.dec.k (c.loopNetlist b).size cert.dec.Uᵢ *ᵥ
              (Fin.append (φ t) (i t) -
                realOfList (c.loopNetlist b).size (List.replicate (c.loopNetlist b).size 0))) -
          realOfSparse (c.loopNetlist b).size (c.loopNetlist b).inputs
            (cert.real.inputRows cert.dec) *ᵥ u t) ∧
      ((c.loopNetlist b).sparseRealization cert.dec cert.real [c.loopProbe b]).IsSolutionOn u
        (fun t => realOfSparse cert.dec.k (c.loopNetlist b).size cert.dec.Uᵢ *ᵥ
          (Fin.append (φ t) (i t) -
            realOfList (c.loopNetlist b).size (List.replicate (c.loopNetlist b).size 0))) s := by
  obtain ⟨-, -, -, hc, hd, he, hz⟩ := check_spec h
  exact Netlist.isTrajectoryOn_iff_sparseRealization hc hd he hz [c.loopProbe b] hs

end LoopCert

namespace Text

/-- **The loop checker for netlist text**: whether `s` parses, has an element called `name`, and
`cert` is accepted for the return ratio of that element. -/
@[expose] def loopText (s name : String) (cert : LoopCert) : Bool :=
  match parse s with
  | .ok P => match P.branchNames.idxOf? name.toList with
    | some b => cert.check P.netlist b
    | none => false
  | .error _ => false

/-- **The netlist of an accepted loop text**: `s` parses to `P`, the element `name` is its branch
`b`, and `cert` is accepted for the return ratio of that branch. -/
theorem exists_parse_of_loopText {s name : String} {cert : LoopCert}
    (h : loopText s name cert = true) :
    ∃ P b, parse s = .ok P ∧ P.branchNames.idxOf? name.toList = some b ∧
      cert.check P.netlist b = true := by
  unfold loopText at h
  split at h
  · next P hP =>
    split at h
    · next b hb => exact ⟨P, b, hP, hb, h⟩
    · simp at h
  · simp at h

end Text

end Cslib.Electrical
