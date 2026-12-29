/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.HardCore.Holenstein
import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Tournament
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.Minimax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimax distribution-over-circuits leakage simulation

Provides an independent minimax distribution-over-circuits formulation of non-uniform leakage
simulation, inspired by the auxiliary-input simulation lemma of Chen, Chung, and Liao
(EUROCRYPT 2018) and its application in Jain, Lin, and Sahai (STOC 2021, Theorem 2.1): for any
joint distribution `μ : PMF (BitString w × BitString ell)` emitting `ell` bits of leakage alongside
a `w`-bit string `X`, any distinguisher circuit size bound `s`, and any error tolerance `ε > 0`,
there exists a finitely supported distribution over deterministic De Morgan circuits
`sim : RandomizedCircuitSim w ell` whose circuits each have size
`O(2 ^ ell * (ell / ε ^ 2) * (s + 1))` (and `O((s + 1) / ε ^ 2)` at `ell = 1`) such that
`(X, Z)` and `(X, sim(X))` are `CircuitIndistinguishableAt (w + ell) s ε`.

## Scope

This module is an independent minimax formulation and intermediate step, not a verbatim
formalization of Chen, Chung, and Liao (EUROCRYPT 2018) or Jain, Lin, and Sahai (STOC 2021,
Theorem 2.1). In particular:

* **Simulator model**: `RandomizedCircuitSim w ell` models a randomized simulator as a finitely
  supported `PMF` over deterministic De Morgan circuits of size at most `S` (produced directly by
  von Neumann minimax, with arbitrary real probability weights and no bound on support cardinality
  or random-tape complexity). This is strictly weaker than a single size-`≤ S` De Morgan circuit
  `h(x, U)` evaluated on uniform random coins `U`, which would additionally require discretizing or
  sampling the minimax distribution inside bounded-size circuitry.
* **Sufficiency for hybrid transfer**: the distribution-over-circuits model already suffices for
  non-uniform hybrid distinguisher transfer
  (`RandomizedCircuitSim.circuitIndistinguishableAt_jointWordDist`,
  `exists_leakageSim_of_indistinguishable`, `exists_leakageSim_bit_of_indistinguishable`), because
  every circuit distinguisher's advantage against a `PMF` mixture of circuits averages linearly
  over the support (`CircuitIndistinguishableAt.bind_of_support`).

## Proof architecture

The proof combines existing library components with zero duplication of minimax, Hoeffding, smooth
boosting round counts, or circuit synthesis:

1. **Zero-sum minimax (`Cslib.Probability.PMF.exists_forall_sum_mul_le`)**: over the finite spaces
   of truth tables realized by size-`≤ s + 1` distinguishers (closing under output negation to
   remove the absolute value) and size-`≤ S` simulators, finding a distribution-over-circuits
   simulator reduces to finding a single deterministic circuit `C` of size `≤ S` against any
   distribution `ν` over distinguishers.
2. **Empirical argmax circuit (`populationCountCircuit` + `tournamentCircuit`)**: given `k`
   distinguishers `E_0, …, E_{k-1}` drawn i.i.d. from `ν`, hard-wire each candidate leakage string
   `z : BitString ell` via `substituteCircuit` and `delimitExactSub`, count disapprovals
   `!(E_i(x, z))` in linear size via `populationCountCircuit k`, attach `wordConstCircuit w z` as
   payload, and select a minimum-key (maximum-approval) `z` via `tournamentCircuit`.
3. **Sub-Gaussian maximum bound (`HasBoundedDifferences.sum_pi_mul_exp_le` +
   `Holenstein.bregmanRounds`)**: using
   `k = leakageSimRounds ell ε` (`bregmanRounds ((2 : ℝ) ^ ell)⁻¹ (2 * ε)`) and the bounded-
   differences MGF bound across the `2 ^ ell` candidate strings,
   `two_mul_log_lt_sq_mul_bregmanRounds` implies that the expected empirical maximization error is
   at most `ε`, so averaging extracts a deterministic best-response circuit of size at most
   `leakageSimSize ell s k`.

## Main definitions

* `Cslib.Crypto.SubExp.jointPairWord`: concatenates `(x, z) : BitString w × BitString ell` as a
  `(w + ell)`-bit list `List.ofFn (Fin.append x z)`.
* `Cslib.Crypto.SubExp.jointLeakageDist`: word distribution of a joint `(X, Z)` law.
* `Cslib.Crypto.SubExp.RandomizedCircuitSim`: finitely supported `PMF` over deterministic De Morgan
  circuits of bounded size (arbitrary real weights, unbounded support size), with `evalDist`,
  `jointDist`, and `jointWordDist`.
* `Cslib.Crypto.SubExp.leakageSimRounds`: sample count `bregmanRounds ((2 : ℝ) ^ ell)⁻¹ (2 * ε)`.
* `Cslib.Crypto.SubExp.leakageSimSize`: explicit De Morgan gate bound for the simulator circuits.

## Main results

* `Cslib.Crypto.SubExp.leakageSimRounds_zero`, `Cslib.Crypto.SubExp.one_le_leakageSimRounds`,
  `Cslib.Crypto.SubExp.leakageSimRounds_le`, `Cslib.Crypto.SubExp.leakageSimSize_le_linear`,
  `Cslib.Crypto.SubExp.leakageSimSize_rounds_le`,
  `Cslib.Crypto.SubExp.leakageSimSize_one_rounds_le`: explicit quantitative round and gate-count
  bounds.
* `Cslib.Crypto.SubExp.exists_leakageSim`: minimax distribution-over-circuits leakage simulation
  lemma for arbitrary joint distributions `μ : PMF (BitString w × BitString ell)`.
* `Cslib.Crypto.SubExp.exists_leakageSim_det`: specialization to deterministic `ell`-bit leakage
  `f : BitString w → BitString ell`.
* `Cslib.Crypto.SubExp.exists_leakageSim_bit`, `Cslib.Crypto.SubExp.exists_leakageSim_bit_det`:
  clean `ell = 1` specializations for 1-bit (`Bool`) leakage.
* `Cslib.Crypto.SubExp.RandomizedCircuitSim.circuitIndistinguishableAt_jointWordDist`: transferring
  circuit indistinguishability from `X, Y` to `(X, sim(X)), (Y, sim(Y))` at additive cost
  `sim.sizeBound + 2`.
* `Cslib.Crypto.SubExp.exists_leakageSim_of_indistinguishable`,
  `Cslib.Crypto.SubExp.exists_leakageSim_bit_of_indistinguishable`: ready-to-use hybrid corollaries
  replacing `(X, Z)` by `(Y, sim(Y))` when `X` and `Y` are circuit-indistinguishable.

## References

* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [T. Holenstein, *Key Agreement from Weak Bit Agreement*][Holenstein2005], Lemma 2.1
* [B. Barak, M. Hardt, S. Kale, *The Uniform Hardcore Lemma via Approximate Bregman
  Projections*][BarakHardtKale2009], Theorem 1.1
* Inspired by Y.-H. Chen, K.-M. Chung, J.-J. Liao, *On the Complexity of Simulating Auxiliary
  Input*, EUROCRYPT 2018, and its hybrid-transfer application in A. Jain, H. Lin, A. Sahai,
  *Indistinguishability Obfuscation from Well-Founded Assumptions*, STOC 2021, Theorem 2.1 (see
  `## Scope` for the simulator-model difference).
-/

public section

namespace Cslib.Crypto.SubExp

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Finset
open scoped NNReal

/-! ### Joint word encoding and randomized circuit simulators -/

/-- Concatenate a `w`-bit main string and an `ell`-bit leakage string into a single `(w + ell)`-bit
list via `Fin.append`. -/
@[expose] def jointPairWord {w ell : ℕ} (p : BitString w × BitString ell) : List Bool :=
  List.ofFn (Fin.append p.1 p.2)

/-- `jointPairWord` always produces a list of exact length `w + ell`. -/
@[simp, scoped grind =]
theorem length_jointPairWord {w ell : ℕ} (p : BitString w × BitString ell) :
    (jointPairWord p).length = w + ell := by
  simp [jointPairWord]

/-- `jointPairWord (x, z)` equals `List.ofFn x ++ List.ofFn z`. -/
@[scoped grind =]
theorem jointPairWord_eq_append {w ell : ℕ} (p : BitString w × BitString ell) :
    jointPairWord p = List.ofFn p.1 ++ List.ofFn p.2 := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_jointPairWord] at hi
  simp only [jointPairWord, List.getElem_ofFn]
  by_cases hw : i < w
  · rw [List.getElem_append_left (by simp [hw]), List.getElem_ofFn]
    simpa only [Fin.castAdd_mk] using Fin.append_left p.1 p.2 ⟨i, hw⟩
  · rw [List.getElem_append_right (by
      rw [List.length_ofFn]
      omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hsub : i - w < ell := by omega
    have hcast : (⟨i, hi⟩ : Fin (w + ell)) = Fin.natAdd w ⟨i - w, hsub⟩ := Fin.ext (by
      simp only [Fin.val_natAdd]
      omega)
    rw [hcast, Fin.append_right]

/-- For 1-bit leakage encoded as `fun _ : Fin 1 => b`, `jointPairWord` appends `[b]`. -/
@[simp]
theorem jointPairWord_bit {w : ℕ} (x : BitString w) (b : Bool) :
    jointPairWord (x, fun _ : Fin 1 => b) = List.ofFn x ++ [b] := by
  rw [jointPairWord_eq_append]
  simp [List.ofFn_succ]

/-- Word distribution of a joint `(X, Z)` distribution over `BitString w × BitString ell`. -/
@[expose] noncomputable def jointLeakageDist {w ell : ℕ}
    (μ : PMF (BitString w × BitString ell)) : PMF (List Bool) :=
  μ.map jointPairWord

/-- Every word in the support of `jointLeakageDist μ` has length `w + ell`. -/
theorem length_of_mem_support_jointLeakageDist {w ell : ℕ}
    (μ : PMF (BitString w × BitString ell)) {bs : List Bool}
    (hbs : bs ∈ (jointLeakageDist μ).support) : bs.length = w + ell := by
  obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
  exact length_jointPairWord p

/-- A non-uniform distribution-over-circuits simulator mapping `w`-bit inputs to `ell`-bit
leakage strings: a finitely supported `PMF` (`law`) over deterministic De Morgan circuits of size
at most `sizeBound`, with arbitrary real probability weights and no bound on support cardinality.
This is weaker than a single size-`≤ sizeBound` circuit `h(x, U)` evaluated on uniform random
coins `U`, while remaining sufficient for non-uniform hybrid distinguisher transfer
(`circuitIndistinguishableAt_jointWordDist`). -/
structure RandomizedCircuitSim (w ell : ℕ) where
  /-- Distribution over deterministic De Morgan simulator circuits. -/
  law : PMF (Circuit signature w ell)
  /-- Finiteness of the simulator circuit support. -/
  finite_support : law.support.Finite
  /-- Uniform gate-count upper bound for every circuit in the support. -/
  sizeBound : ℕ
  /-- Every circuit in `law.support` has size at most `sizeBound`. -/
  size_le : ∀ C ∈ law.support, C.size ≤ sizeBound

namespace RandomizedCircuitSim

/-- Output leakage distribution of `sim` on a fixed input `x : BitString w`. -/
@[expose] noncomputable def evalDist {w ell : ℕ} (sim : RandomizedCircuitSim w ell)
    (x : BitString w) : PMF (BitString ell) :=
  sim.law.map fun C => C.eval interpretation x

/-- Joint distribution `(X, sim(X))` over `BitString w × BitString ell`. -/
@[expose] noncomputable def jointDist {w ell : ℕ} (sim : RandomizedCircuitSim w ell)
    (X : PMF (BitString w)) : PMF (BitString w × BitString ell) :=
  X.bind fun x => (sim.evalDist x).map fun z => (x, z)

/-- Encoded word distribution of `(X, sim(X))` over `List Bool`. -/
@[expose] noncomputable def jointWordDist {w ell : ℕ} (sim : RandomizedCircuitSim w ell)
    (X : PMF (BitString w)) : PMF (List Bool) :=
  jointLeakageDist (sim.jointDist X)

/-- Sampling `x ← X` then `C ← sim.law` gives the same word distribution as sampling `C ← sim.law`
first and mapping `X` through `x ↦ jointPairWord (x, C(x))`. -/
theorem jointWordDist_eq_bind_law {w ell : ℕ} (sim : RandomizedCircuitSim w ell)
    (X : PMF (BitString w)) :
    sim.jointWordDist X =
      sim.law.bind fun C => X.map fun x => jointPairWord (x, C.eval interpretation x) := by
  simp only [jointWordDist, jointLeakageDist, jointDist, evalDist, PMF.map, Function.comp_def,
    PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm X sim.law _

/-- Every word in the support of `sim.jointWordDist X` has length `w + ell`. -/
theorem length_of_mem_support_jointWordDist {w ell : ℕ} (sim : RandomizedCircuitSim w ell)
    (X : PMF (BitString w)) {bs : List Bool}
    (hbs : bs ∈ (sim.jointWordDist X).support) : bs.length = w + ell :=
  length_of_mem_support_jointLeakageDist (sim.jointDist X) hbs

end RandomizedCircuitSim

/-! ### Round count and De Morgan circuit-size bounds -/

/-- Sample count `⌈2 log (2 ^ ell) / (2 ε) ^ 2⌉ + 1` for leakage simulation, reusing
`Cslib.Circuits.Boolean.bregmanRounds` directly at density `2 ^ (-ell)` and bias `2 * ε`. -/
noncomputable def leakageSimRounds (ell : ℕ) (ε : ℝ≥0) : ℕ :=
  bregmanRounds ((2 : ℝ) ^ ell)⁻¹ (2 * (ε : ℝ))

/-- Zero leakage (`ell = 0`) needs only a single sample round. -/
@[simp, scoped grind =]
theorem leakageSimRounds_zero (ε : ℝ≥0) : leakageSimRounds 0 ε = 1 := by
  simp [leakageSimRounds, bregmanRounds]

/-- `leakageSimRounds` is always at least `1`. -/
theorem one_le_leakageSimRounds (ell : ℕ) (ε : ℝ≥0) : 1 ≤ leakageSimRounds ell ε :=
  one_le_bregmanRounds _ _

/-- Quantitative upper bound `leakageSimRounds ell ε ≤ ell * log 2 / (2 * ε ^ 2) + 2`. -/
theorem leakageSimRounds_le (ell : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    (leakageSimRounds ell ε : ℝ) ≤ (ell : ℝ) * Real.log 2 / (2 * (ε : ℝ) ^ 2) + 2 := by
  have hδ0 : (0 : ℝ) < ((2 : ℝ) ^ ell)⁻¹ := by positivity
  have hδ1 : ((2 : ℝ) ^ ell)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_two_pow)
  have hε2 : (0 : ℝ) < 2 * (ε : ℝ) := by positivity
  have h := bregmanRounds_le hδ0 hδ1 hε2
  rw [one_div, inv_inv, Real.log_pow] at h
  refine h.trans_eq ?_
  have hεne : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hε.ne'
  field_simp [hεne]

/-- Explicit De Morgan gate bound for the empirical-argmax simulator circuits built from `k`
distinguisher samples of size at most `s + 1` on `ell`-bit leakage. -/
@[expose] def leakageSimSize (ell s k : ℕ) : ℕ :=
  2 ^ ell * (k * (s + 4) + 463 * (k + 1) + 2) +
    (2 ^ ell - 1) * (8 * (Nat.clog 2 (k + 1) + 1) + 3 * ell + 2)

/-- Clean linear-in-`s` upper bound on `leakageSimSize`:
`leakageSimSize ell s k ≤ 2 ^ ell * (k * (s + 475) + 3 * ell + 483)`. -/
theorem leakageSimSize_le_linear (ell s k : ℕ) :
    leakageSimSize ell s k ≤ 2 ^ ell * (k * (s + 475) + 3 * ell + 483) := by
  have hclog : Nat.clog 2 (k + 1) ≤ k + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hsub : 2 ^ ell - 1 ≤ 2 ^ ell := Nat.sub_le _ _
  have h2 : (2 ^ ell - 1) * (8 * (Nat.clog 2 (k + 1) + 1) + 3 * ell + 2) ≤
      2 ^ ell * (8 * k + 3 * ell + 18) :=
    Nat.mul_le_mul hsub (by omega)
  have h1 : 2 ^ ell * (k * (s + 4) + 463 * (k + 1) + 2) + 2 ^ ell * (8 * k + 3 * ell + 18) =
      2 ^ ell * (k * (s + 475) + 3 * ell + 483) := by
    rw [← Nat.mul_add]
    congr 1
    ring
  unfold leakageSimSize
  omega

/-- Explicit real upper bound `O(2 ^ ell * (ell / ε ^ 2) * (s + 1))` on the simulator circuit size
when `k = leakageSimRounds ell ε`. -/
theorem leakageSimSize_rounds_le (ell s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    (leakageSimSize ell s (leakageSimRounds ell ε) : ℝ) ≤
      (2 : ℝ) ^ ell *
        (((ell : ℝ) * Real.log 2 / (2 * (ε : ℝ) ^ 2) + 2) * ((s : ℝ) + 475) +
          3 * (ell : ℝ) + 483) := by
  have hlin : (leakageSimSize ell s (leakageSimRounds ell ε) : ℝ) ≤
      (2 : ℝ) ^ ell *
        ((leakageSimRounds ell ε : ℝ) * ((s : ℝ) + 475) + 3 * (ell : ℝ) + 483) := by
    exact_mod_cast leakageSimSize_le_linear ell s (leakageSimRounds ell ε)
  refine hlin.trans ?_
  have hk := leakageSimRounds_le ell hε
  gcongr

/-- Explicit real upper bound `O((s + 1) / ε ^ 2)` on the simulator circuit size for 1-bit leakage
(`ell = 1`). -/
theorem leakageSimSize_one_rounds_le (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    (leakageSimSize 1 s (leakageSimRounds 1 ε) : ℝ) ≤
      (Real.log 2 / (ε : ℝ) ^ 2 + 4) * ((s : ℝ) + 475) + 972 := by
  have h := leakageSimSize_rounds_le 1 s hε
  refine h.trans_eq ?_
  have hεne : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hε.ne'
  simp only [pow_one, Nat.cast_one, one_mul, mul_one]
  field_simp [hεne]
  ring

/-! ### Framed-input substitutions and indistinguishability transfer -/

private def fixLeakSub {w ell : ℕ} (z : BitString ell)
    (j : Fin (2 * (w + ell) + 1)) : Fin w ⊕ Bool :=
  (delimitExactSub (w + ell) j).elim (appendInputs z) Sum.inr

private theorem toFixedBitString_jointPairWord_eq_substitute {w ell : ℕ}
    (x : BitString w) (z : BitString ell) :
    toFixedBitString (w + ell) (jointPairWord (x, z)) = substitute (fixLeakSub z) x := by
  rw [jointPairWord, toFixedBitString_ofFn_eq_substitute, ← substitute_appendInputs z x,
    ← substitute_bind]
  rfl

private def frameJointCircuit {w ell : ℕ} (C : Circuit signature w ell) :
    Circuit signature (2 * w + 1) (2 * (w + ell) + 1) :=
  ((substituteCircuit (delimitExactSub (w + ell))).comp ((Circuit.id signature w).append C)).comp
    (Circuit.wiring signature fun i : Fin w => ⟨2 * i.val + 1, by omega⟩)

private theorem size_frameJointCircuit {w ell : ℕ} (C : Circuit signature w ell) :
    (frameJointCircuit C).size = C.size + 2 := by
  simp only [frameJointCircuit, Circuit.id, Circuit.size_comp, size_substituteCircuit,
    Circuit.size_append, Circuit.size_wiring]
  omega

private theorem eval_frameJointCircuit {w ell : ℕ} (C : Circuit signature w ell)
    (x : BitString w) :
    (frameJointCircuit C).eval interpretation (toFixedBitString w (List.ofFn x)) =
      toFixedBitString (w + ell) (jointPairWord (x, C.eval interpretation x)) := by
  have hwire :
      (Circuit.wiring signature fun i : Fin w => (⟨2 * i.val + 1, by omega⟩ : Fin (2 * w + 1))).eval
        interpretation (toFixedBitString w (List.ofFn x)) = x := by
    funext i
    simp [toFixedBitString_odd, List.getD_eq_getElem?_getD]
  simp only [frameJointCircuit, Circuit.id, Circuit.eval_comp, hwire, Circuit.eval_append,
    Circuit.eval_wiring, Function.comp_id, eval_substituteCircuit,
    ← toFixedBitString_ofFn_eq_substitute, jointPairWord]

/-- **Indistinguishability transfer across a randomized circuit simulator**: if `X` and `Y` are
`(s + sim.sizeBound + 2, δ)`-circuit-indistinguishable, then `(X, sim(X))` and `(Y, sim(Y))` are
`(s, δ)`-circuit-indistinguishable. -/
theorem RandomizedCircuitSim.circuitIndistinguishableAt_jointWordDist {w ell s : ℕ} {δ : ℝ≥0}
    (sim : RandomizedCircuitSim w ell) {X Y : PMF (BitString w)}
    (hXY : CircuitIndistinguishableAt w (s + sim.sizeBound + 2) δ
      (X.map List.ofFn) (Y.map List.ofFn)) :
    CircuitIndistinguishableAt (w + ell) s δ (sim.jointWordDist X) (sim.jointWordDist Y) := by
  rw [sim.jointWordDist_eq_bind_law X, sim.jointWordDist_eq_bind_law Y]
  refine CircuitIndistinguishableAt.bind_of_support sim.law _ _ fun C hC => ?_
  let f : List Bool → List Bool := fun bs =>
    jointPairWord (BitString.ofList w bs, C.eval interpretation (BitString.ofList w bs))
  have hmap (P : PMF (BitString w)) :
      P.map (fun x => jointPairWord (x, C.eval interpretation x)) = (P.map List.ofFn).map f := by
    rw [PMF.map_comp]
    refine congrArg P.map (funext fun x => ?_)
    simp [f, BitString.ofList_ofFn]
  rw [hmap X, hmap Y]
  refine CircuitIndistinguishableAt.map_circuit (overhead := sim.sizeBound + 2)
    (frameJointCircuit C) (by
      rw [size_frameJointCircuit]
      exact Nat.add_le_add_right (sim.size_le C hC) 2)
    (fun _ _ => (length_jointPairWord _).le) (fun _ _ => (length_jointPairWord _).le)
    (fun bs hbs => ?_) (fun bs hbs => ?_) (hXY.mono (by omega) le_rfl)
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simpa [f, BitString.ofList_ofFn] using eval_frameJointCircuit C x
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hbs
    simpa [f, BitString.ofList_ofFn] using eval_frameJointCircuit C x

/-! ### Empirical-argmax best-response circuit via `populationCountCircuit` and tournaments -/

private def notGate : Circuit signature 1 1 :=
  Circuit.oneGate Op.not id

private def scoreNegCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (z : BitString ell) :
    Circuit signature w k :=
  Circuit.pi fun i => notGate.comp ((E i).comp (substituteCircuit (fixLeakSub z)))

private theorem eval_scoreNegCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (z : BitString ell)
    (x : BitString w) (i : Fin k) :
    (scoreNegCircuit E z).eval interpretation x i =
      !((E i).eval interpretation (toFixedBitString (w + ell) (jointPairWord (x, z))) 0) := by
  simp [scoreNegCircuit, notGate, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_oneGate,
    interpretation, eval_substituteCircuit, toFixedBitString_jointPairWord_eq_substitute]

private theorem size_scoreNegCircuit_le {w ell s k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (hE : ∀ i, (E i).size ≤ s + 1)
    (z : BitString ell) :
    (scoreNegCircuit E z).size ≤ k * (s + 4) := by
  rw [scoreNegCircuit, Circuit.size_pi]
  calc ∑ i : Fin k, (notGate.comp ((E i).comp (substituteCircuit (fixLeakSub z)))).size
      ≤ ∑ _ : Fin k, (s + 4) := Finset.sum_le_sum fun i _ => by
        simp only [notGate, Circuit.size_comp, Circuit.size_oneGate, size_substituteCircuit]
        have := hE i
        omega
    _ = k * (s + 4) := by simp

private def leafCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (idx : Fin (2 ^ ell)) :
    Circuit signature w ((Nat.clog 2 (k + 1) + 1) + ell) :=
  let z := (BitString.equivFin ell).symm idx
  ((populationCountCircuit k).comp (scoreNegCircuit E z)).append (wordConstCircuit w z)

private theorem size_leafCircuit_le {w ell s k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (hE : ∀ i, (E i).size ≤ s + 1)
    (idx : Fin (2 ^ ell)) :
    (leafCircuit E idx).size ≤ k * (s + 4) + 463 * (k + 1) + 2 := by
  simp only [leafCircuit, Circuit.size_append, Circuit.size_comp, size_wordConstCircuit]
  have h1 := size_populationCountCircuit_le k
  have h2 := size_scoreNegCircuit_le E hE ((BitString.equivFin ell).symm idx)
  omega

private theorem val_recordKey_eval_leafCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (idx : Fin (2 ^ ell))
    (x : BitString w) :
    let z := (BitString.equivFin ell).symm idx
    (BitString.equivFin (Nat.clog 2 (k + 1) + 1)
        (BitString.recordKey ((leafCircuit E idx).eval interpretation x)) : ℕ) =
      #{i : Fin k |
        (E i).eval interpretation
          (toFixedBitString (w + ell) (jointPairWord (x, z))) 0 = false} := by
  intro z
  have hkey : BitString.recordKey ((leafCircuit E idx).eval interpretation x) =
      (populationCountCircuit k).eval interpretation
        ((scoreNegCircuit E z).eval interpretation x) := by
    funext j
    simp [leafCircuit, BitString.recordKey, BitString.fstBits, Circuit.eval_append,
      Circuit.eval_comp, z]
  rw [hkey, val_eval_populationCountCircuit]
  simp only [BitString.weight, eval_scoreNegCircuit, Bool.not_eq_true']

private theorem sndBits_eval_leafCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (idx : Fin (2 ^ ell))
    (x : BitString w) :
    BitString.sndBits ((leafCircuit E idx).eval interpretation x) =
      (BitString.equivFin ell).symm idx := by
  funext j
  simp [leafCircuit, BitString.sndBits, Circuit.eval_append, eval_wordConstCircuit]

private def argmaxCircuit {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) : Circuit signature w ell :=
  have hpow : (2 ^ ell - 1) + 1 = 2 ^ ell := Nat.sub_add_cancel Nat.one_le_two_pow
  (Circuit.wiring signature (Fin.natAdd (Nat.clog 2 (k + 1) + 1))).comp
    (tournamentCircuit (Nat.clog 2 (k + 1) + 1) ell fun i =>
      leafCircuit E (Fin.cast hpow i))

private theorem size_argmaxCircuit_le {w ell s k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (hE : ∀ i, (E i).size ≤ s + 1) :
    (argmaxCircuit E).size ≤ leakageSimSize ell s k := by
  have hpow : (2 ^ ell - 1) + 1 = 2 ^ ell := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [argmaxCircuit, Circuit.size_comp, Circuit.size_wiring, add_zero, size_tournamentCircuit,
    leakageSimSize]
  refine Nat.add_le_add_right ?_ _
  calc ∑ i : Fin ((2 ^ ell - 1) + 1), (leafCircuit E (Fin.cast hpow i)).size
      ≤ ∑ _ : Fin ((2 ^ ell - 1) + 1), (k * (s + 4) + 463 * (k + 1) + 2) :=
        Finset.sum_le_sum fun i _ => size_leafCircuit_le E hE _
    _ = ((2 ^ ell - 1) + 1) * (k * (s + 4) + 463 * (k + 1) + 2) := by simp
    _ = 2 ^ ell * (k * (s + 4) + 463 * (k + 1) + 2) := by rw [hpow]

private theorem argmaxCircuit_maximizes {w ell k : ℕ}
    (E : Fin k → Circuit signature (2 * (w + ell) + 1) 1) (x : BitString w) (z : BitString ell) :
    #{i : Fin k |
        (E i).eval interpretation
          (toFixedBitString (w + ell) (jointPairWord (x, z))) 0 = true} ≤
      #{i : Fin k |
        (E i).eval interpretation
          (toFixedBitString (w + ell)
            (jointPairWord (x, (argmaxCircuit E).eval interpretation x))) 0 = true} := by
  have hpow : (2 ^ ell - 1) + 1 = 2 ^ ell := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨i, hi, hle⟩ := exists_eval_tournamentCircuit
    (leaves := fun i : Fin ((2 ^ ell - 1) + 1) => leafCircuit E (Fin.cast hpow i)) x
  have hwin : (argmaxCircuit E).eval interpretation x =
      (BitString.equivFin ell).symm (Fin.cast hpow i) := funext fun r => by
    simp only [argmaxCircuit, Circuit.eval_comp, Circuit.eval_wiring, hi]
    exact congrFun (sndBits_eval_leafCircuit E (Fin.cast hpow i) x) r
  have hkey := Fin.le_iff_val_le_val.mp (hle (Fin.cast hpow.symm (BitString.equivFin ell z)))
  rw [val_recordKey_eval_leafCircuit, val_recordKey_eval_leafCircuit, ← hwin] at hkey
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply] at hkey
  have hsplit (y : BitString ell) :
      #{l : Fin k | (E l).eval interpretation
          (toFixedBitString (w + ell) (jointPairWord (x, y))) 0 = true} +
        #{l : Fin k | (E l).eval interpretation
          (toFixedBitString (w + ell) (jointPairWord (x, y))) 0 = false} = k := by
    simpa [Bool.not_eq_true] using card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      fun l => (E l).eval interpretation
        (toFixedBitString (w + ell) (jointPairWord (x, y))) 0 = true
  linarith [hsplit z, hsplit ((argmaxCircuit E).eval interpretation x)]

/-! ### Sub-Gaussian empirical-maximum bound via `BoundedDifferences` and `bregmanRounds` -/

private theorem sum_pi_emp_eq_mean {α : Type*} [Fintype α] (ν : PMF α) {k : ℕ} (hk : 1 ≤ k)
    (h : α → Bool) :
    let π : PMF (Fin k → α) := Probability.PMF.pi fun _ : Fin k => ν
    let mean : ℝ := ∑ a, (ν a).toReal * if h a then 1 else 0
    ∑ fvec, (π fvec).toReal * ((∑ i : Fin k, if h (fvec i) then (1 : ℝ) else 0) / k) = mean := by
  intro π mean
  have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_pi_mul_sum_div (fun _ : Fin k => ν) (fun _ a => if h a then (1 : ℝ) else 0) k]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  exact mul_div_cancel_left₀ _ hkpos

private theorem sum_pi_max_sub_le {α : Type*} [Fintype α] (ν : PMF α) (ell : ℕ)
    (h : α → BitString ell → Bool) {ε : ℝ≥0} (hε : 0 < ε) :
    let k := leakageSimRounds ell ε
    let π : PMF (Fin k → α) := Probability.PMF.pi fun _ : Fin k => ν
    let mean (z : BitString ell) : ℝ := ∑ a, (ν a).toReal * if h a z then 1 else 0
    let maxDev (fvec : Fin k → α) : ℝ :=
      Finset.univ.sup' Finset.univ_nonempty fun z =>
        (∑ i : Fin k, if h (fvec i) z then (1 : ℝ) else 0) / k - mean z
    ∑ fvec, (π fvec).toReal * maxDev fvec ≤ (ε : ℝ) := by
  intro k π mean maxDev
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (one_le_leakageSimRounds ell ε)
  let t : ℝ := 4 * (k : ℝ) * (ε : ℝ)
  have htpos : 0 < t := mul_pos (mul_pos (by norm_num) hkpos) (NNReal.coe_pos.mpr hε)
  let emp (fvec : Fin k → α) (z : BitString ell) : ℝ :=
    (∑ i : Fin k, if h (fvec i) z then (1 : ℝ) else 0) / k
  have hexp :=
    calc Real.exp (t * ∑ fvec, (π fvec).toReal * maxDev fvec)
        ≤ ∑ fvec, (π fvec).toReal * Real.exp (t * maxDev fvec) := by
          simpa only [Finset.mul_sum, smul_eq_mul, mul_left_comm t] using convexOn_exp.map_sum_le
            (fun _ _ => ENNReal.toReal_nonneg) (Probability.PMF.sum_toReal π)
            (fun _ _ => Set.mem_univ _)
      _ ≤ ∑ fvec, (π fvec).toReal * ∑ z, Real.exp (t * (emp fvec z - mean z)) :=
          Finset.sum_le_sum fun fvec _ => mul_le_mul_of_nonneg_left
            (let ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
              (fun z => emp fvec z - mean z)
            (congrArg (fun u => Real.exp (t * u)) hz₀).trans_le <|
              Finset.single_le_sum (f := fun z => Real.exp (t * (emp fvec z - mean z)))
                (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ z₀)) ENNReal.toReal_nonneg
      _ = ∑ z, ∑ fvec, (π fvec).toReal * Real.exp (t * (emp fvec z - mean z)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _z : BitString ell, Real.exp (t ^ 2 / (8 * k)) := Finset.sum_le_sum fun z _ => by
          have hmgf := ((hasBoundedDifferences_sum_of_mem_Icc
            (score := fun (_ : Fin k) (a : α) => if h a z then (1 : ℝ) else 0)
            (a := fun _ => (0 : ℝ)) (b := fun _ => 1)
            (fun _ a => by cases h a z <;> simp)).div_const (Nat.cast_nonneg k)).sum_pi_mul_exp_le
            (fun _ => ν) t
          rw [sum_pi_emp_eq_mean ν (one_le_leakageSimRounds ell ε) (fun a => h a z)] at hmgf
          refine hmgf.trans_eq (congrArg Real.exp ?_)
          simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
      _ = (2 : ℝ) ^ ell * Real.exp (t ^ 2 / (8 * k)) := by simp
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hrounds : 2 * Real.log ((2 : ℝ) ^ ell) < (2 * (ε : ℝ)) ^ 2 * k := by
    simpa only [one_div, inv_inv, k, leakageSimRounds] using
      two_mul_log_lt_sq_mul_bregmanRounds (δ' := ((2 : ℝ) ^ ell)⁻¹) (ε := 2 * (ε : ℝ))
        (by positivity)
  dsimp only [t] at hlog ⊢
  have ht2 : (4 * (k : ℝ) * ε) ^ 2 / (8 * k) = 2 * (k : ℝ) * (ε : ℝ) ^ 2 := by
    field_simp [hkpos.ne']
    ring
  exact le_of_mul_le_mul_left (by nlinarith) htpos

/-! ### Finite-game minimax reduction and distribution-over-circuits leakage simulation -/

private abbrev DistFn (w ell s : ℕ) :=
  { f : BitString (w + ell) → Bool //
      ∃ E : Circuit signature (2 * (w + ell) + 1) 1, E.size ≤ s + 1 ∧
        ∀ x z, f (Fin.append x z) =
          E.eval interpretation (toFixedBitString (w + ell) (jointPairWord (x, z))) 0 }

private abbrev SimFn (w ell S : ℕ) :=
  { g : BitString w → BitString ell //
      ∃ C : Circuit signature w ell, C.size ≤ S ∧ C.eval interpretation = g }

private noncomputable def leakagePayoff {w ell s S : ℕ}
    (μ : PMF (BitString w × BitString ell)) (g : SimFn w ell S) (f : DistFn w ell s) : ℝ :=
  ∑ p : BitString w × BitString ell,
    (μ p).toReal *
      ((if f.val (Fin.append p.1 p.2) then (1 : ℝ) else 0) -
        (if f.val (Fin.append p.1 (g.val p.1)) then (1 : ℝ) else 0))

private noncomputable def simOfSamples {w ell s k : ℕ} (fvec : Fin k → DistFn w ell s) :
    SimFn w ell (leakageSimSize ell s k) :=
  ⟨(argmaxCircuit fun i => (fvec i).property.choose).eval interpretation,
    argmaxCircuit fun i => (fvec i).property.choose,
    size_argmaxCircuit_le (fun i => (fvec i).property.choose)
      (fun i => (fvec i).property.choose_spec.1),
    rfl⟩

open Classical in
private theorem simOfSamples_pointwise_le {w ell s k : ℕ} (ν : PMF (DistFn w ell s))
    (fvec : Fin k → DistFn w ell s) (p : BitString w × BitString ell) :
    let mean (z : BitString ell) : ℝ :=
      ∑ f : DistFn w ell s, (ν f).toReal * if f.val (Fin.append p.1 z) then 1 else 0
    let emp (z : BitString ell) : ℝ :=
      (∑ i : Fin k, if (fvec i).val (Fin.append p.1 z) then (1 : ℝ) else 0) / k
    let maxDev : ℝ := Finset.univ.sup' Finset.univ_nonempty fun z => emp z - mean z
    mean p.2 - mean ((simOfSamples fvec).val p.1) ≤ (mean p.2 - emp p.2) + maxDev := by
  intro mean emp maxDev
  have hcard := argmaxCircuit_maximizes (fun i => (fvec i).property.choose) p.1 p.2
  have hmax : emp p.2 ≤ emp ((simOfSamples fvec).val p.1) := by
    simp only [emp, simOfSamples, fun i z => (fvec i).property.choose_spec.2 p.1 z,
      Finset.sum_boole]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg k)
  have hleMax : emp ((simOfSamples fvec).val p.1) - mean ((simOfSamples fvec).val p.1) ≤ maxDev :=
    Finset.le_sup' (f := fun z => emp z - mean z) (Finset.mem_univ _)
  linarith

open Classical in
private theorem exists_bestResponse_le {w ell s : ℕ} (μ : PMF (BitString w × BitString ell))
    {ε : ℝ≥0} (hε : 0 < ε) (ν : PMF (DistFn w ell s)) :
    ∃ g : SimFn w ell (leakageSimSize ell s (leakageSimRounds ell ε)),
      ∑ f : DistFn w ell s, (ν f).toReal * leakagePayoff μ g f ≤ (ε : ℝ) := by
  let k := leakageSimRounds ell ε
  let π : PMF (Fin k → DistFn w ell s) := Probability.PMF.pi fun _ : Fin k => ν
  let mean (x : BitString w) (z : BitString ell) : ℝ :=
    ∑ f : DistFn w ell s, (ν f).toReal * if f.val (Fin.append x z) then 1 else 0
  obtain ⟨fvec, -, hfvec⟩ := Probability.PMF.exists_mem_support_sum_mul_le π
    (fun fvec => -(∑ f : DistFn w ell s, (ν f).toReal * leakagePayoff μ (simOfSamples fvec) f))
  simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hfvec
  refine ⟨simOfSamples fvec, hfvec.trans ?_⟩
  have hrew (fvec : Fin k → DistFn w ell s) :
      ∑ f : DistFn w ell s, (ν f).toReal * leakagePayoff μ (simOfSamples fvec) f =
        ∑ p, (μ p).toReal * (mean p.1 p.2 - mean p.1 ((simOfSamples fvec).val p.1)) := by
    simp_rw [leakagePayoff, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (ν _).toReal, ← Finset.mul_sum,
        ← mul_sub, mean]
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ p, ∑ fvec, (π fvec).toReal *
          ((μ p).toReal * (mean p.1 p.2 - mean p.1 ((simOfSamples fvec).val p.1)))
      ≤ ∑ p, (μ p).toReal * (ε : ℝ) := Finset.sum_le_sum fun p _ => by
        simp_rw [mul_left_comm (π _).toReal, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun fvec _ =>
          mul_le_mul_of_nonneg_left (simOfSamples_pointwise_le ν fvec p)
            ENNReal.toReal_nonneg).trans ?_) ENNReal.toReal_nonneg
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, Probability.PMF.sum_toReal π, one_mul]
        rw [sum_pi_emp_eq_mean ν (one_le_leakageSimRounds ell ε)
          (fun f => f.val (Fin.append p.1 p.2)), sub_self, zero_add]
        exact sum_pi_max_sub_le ν ell (fun f z => f.val (Fin.append p.1 z)) hε
    _ = (ε : ℝ) := by rw [← Finset.sum_mul, Probability.PMF.sum_toReal μ, one_mul]

private theorem map_true_toReal_eq_sum {α : Type*} [Fintype α] (P : PMF α) (f : α → Bool) :
    ((P.map f) true).toReal = ∑ a, (P a).toReal * if f a then 1 else 0 := by
  rw [Probability.PMF.map_apply_toReal]
  exact Finset.sum_congr rfl fun a _ => by cases f a <;> simp

open Classical in
private theorem sim_true_toReal_eq_sum {w ell S : ℕ}
    (μ : PMF (BitString w × BitString ell)) (σ : PMF (SimFn w ell S))
    (D : Circuit signature (2 * (w + ell) + 1) 1) :
    let law : PMF (Circuit signature w ell) := σ.map fun g => g.property.choose
    let simDist : PMF (List Bool) :=
      law.bind fun C => (μ.map Prod.fst).map fun x => jointPairWord (x, C.eval interpretation x)
    ((simDist.map fun bs => D.eval interpretation (toFixedBitString (w + ell) bs) 0) true).toReal =
      ∑ g : SimFn w ell S, (σ g).toReal *
        ∑ p : BitString w × BitString ell, (μ p).toReal *
          if D.eval interpretation
              (toFixedBitString (w + ell) (jointPairWord (p.1, g.val p.1))) 0 then 1 else 0 := by
  intro law simDist
  have hdist :
      simDist.map (fun bs => D.eval interpretation (toFixedBitString (w + ell) bs) 0) =
        σ.bind fun g => μ.map fun p =>
          D.eval interpretation
            (toFixedBitString (w + ell) (jointPairWord (p.1, g.val p.1))) 0 := by
    simp only [simDist, law, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    exact congrArg σ.bind (funext fun g => congrArg μ.map (funext fun p => by
      rw [g.property.choose_spec.2]))
  rw [hdist, Probability.PMF.bind_apply_toReal]
  exact Finset.sum_congr rfl fun g _ => congrArg _ (map_true_toReal_eq_sum μ _)

private theorem leakageSimSize_ge_two (ell s k : ℕ) : 2 ≤ leakageSimSize ell s k := by
  have hpow : 1 ≤ 2 ^ ell := Nat.one_le_two_pow
  have h1 : 2 ≤ k * (s + 4) + 463 * (k + 1) + 2 := by omega
  have h2 : 2 ≤ 2 ^ ell * (k * (s + 4) + 463 * (k + 1) + 2) := by
    simpa only [one_mul] using Nat.mul_le_mul hpow h1
  exact h2.trans (Nat.le_add_right _ _)

private theorem not_circuit_map_true_toReal {w : ℕ} (P : PMF (List Bool))
    (D : Circuit signature (2 * w + 1) 1) :
    ((P.map fun bs =>
        (notGate.comp D).eval interpretation (toFixedBitString w bs) 0) true).toReal =
      1 - ((P.map fun bs => D.eval interpretation (toFixedBitString w bs) 0) true).toReal := by
  let g : Game := P.map fun bs => D.eval interpretation (toFixedBitString w bs) 0
  have heq : (P.map fun bs => (notGate.comp D).eval interpretation (toFixedBitString w bs) 0) =
      g.map Bool.not := by
    rw [PMF.map_comp]
    exact congrArg P.map (funext fun _ => by simp [notGate, interpretation])
  rw [heq, ← Game.coe_succProbability, Game.succProbability_not, Game.failProbability_eq,
    NNReal.coe_sub (Game.succProbability_le_one g), NNReal.coe_one, Game.coe_succProbability]

open Classical in
private theorem oneSide_le_of_minimax {w ell s S : ℕ} {ε : ℝ≥0}
    (μ : PMF (BitString w × BitString ell)) (σ : PMF (SimFn w ell S))
    (hσ : ∀ f : DistFn w ell s, ∑ g : SimFn w ell S, (σ g).toReal * leakagePayoff μ g f ≤ (ε : ℝ))
    (sim : RandomizedCircuitSim w ell)
    (hlaw : sim.law = σ.map fun g => g.property.choose)
    (E : Circuit signature (2 * (w + ell) + 1) 1) (hE : E.size ≤ s + 1) :
    (((jointLeakageDist μ).map fun bs =>
        E.eval interpretation (toFixedBitString (w + ell) bs) 0) true).toReal -
      (((sim.jointWordDist (μ.map Prod.fst)).map fun bs =>
        E.eval interpretation (toFixedBitString (w + ell) bs) 0) true).toReal ≤ (ε : ℝ) := by
  let fE : DistFn w ell s :=
    ⟨fun y => E.eval interpretation (toFixedBitString (w + ell) (List.ofFn y)) 0,
      E, hE, fun _ _ => rfl⟩
  have hreal :
      (((jointLeakageDist μ).map fun bs =>
          E.eval interpretation (toFixedBitString (w + ell) bs) 0) true).toReal =
        ∑ p : BitString w × BitString ell, (μ p).toReal *
          if fE.val (Fin.append p.1 p.2) then 1 else 0 := by
    rw [jointLeakageDist, PMF.map_comp, map_true_toReal_eq_sum]
    rfl
  have hsim :
      (((sim.jointWordDist (μ.map Prod.fst)).map fun bs =>
          E.eval interpretation (toFixedBitString (w + ell) bs) 0) true).toReal =
        ∑ g : SimFn w ell S, (σ g).toReal *
          ∑ p : BitString w × BitString ell, (μ p).toReal *
            if fE.val (Fin.append p.1 (g.val p.1)) then 1 else 0 := by
    rw [sim.jointWordDist_eq_bind_law, hlaw]
    exact sim_true_toReal_eq_sum μ σ E
  have hdiff :
      ∑ g : SimFn w ell S, (σ g).toReal * leakagePayoff μ g fE =
        (∑ p : BitString w × BitString ell, (μ p).toReal *
          if fE.val (Fin.append p.1 p.2) then 1 else 0) -
        ∑ g : SimFn w ell S, (σ g).toReal *
          ∑ p : BitString w × BitString ell, (μ p).toReal *
            if fE.val (Fin.append p.1 (g.val p.1)) then 1 else 0 := by
    simp_rw [leakagePayoff, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Probability.PMF.sum_toReal σ, one_mul]
  rw [hreal, hsim, ← hdiff]
  exact hσ fE

/-- **Minimax leakage simulation lemma (distribution-over-circuits model)** (inspired by Chen,
Chung, and Liao 2018 and Jain, Lin, and Sahai 2021, Theorem 2.1): for every joint distribution
`μ : PMF (BitString w × BitString ell)` over a `w`-bit string `X` and `ell`-bit leakage `Z`, every
distinguisher circuit size bound `s`, and every `ε > 0`, there exists a finitely supported `PMF`
over deterministic De Morgan circuits `sim : RandomizedCircuitSim w ell` of per-circuit size at
most `leakageSimSize ell s (leakageSimRounds ell ε)` (which is
`O(2 ^ ell * (ell / ε ^ 2) * (s + 1))`) such that `(X, Z)` and `(X, sim(X))` are
`CircuitIndistinguishableAt (w + ell) s ε`. Because `sim` is a distribution over circuits with
arbitrary real weights and unbounded support size rather than a single coin-fed circuit `h(x, U)`,
this is an independent minimax formulation rather than a verbatim single-circuit simulator
bound. -/
theorem exists_leakageSim {w ell : ℕ} (μ : PMF (BitString w × BitString ell))
    (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ sim : RandomizedCircuitSim w ell,
      sim.sizeBound = leakageSimSize ell s (leakageSimRounds ell ε) ∧
      CircuitIndistinguishableAt (w + ell) s ε
        (jointLeakageDist μ) (sim.jointWordDist (μ.map Prod.fst)) := by
  classical
  let S := leakageSimSize ell s (leakageSimRounds ell ε)
  have : Nonempty (SimFn w ell S) :=
    ⟨⟨fun _ _ => false, wordConstCircuit w (fun _ => false),
      by simpa [size_wordConstCircuit] using leakageSimSize_ge_two ell s (leakageSimRounds ell ε),
      funext fun x => eval_wordConstCircuit _ x⟩⟩
  obtain ⟨σ, hσ⟩ := Probability.PMF.exists_forall_sum_mul_le (leakagePayoff (s := s) (S := S) μ)
    (exists_bestResponse_le μ hε)
  let sim : RandomizedCircuitSim w ell :=
    { law := σ.map fun g => g.property.choose
      finite_support := (PMF.support_map _ _).symm ▸ (Set.toFinite σ.support).image _
      sizeBound := S
      size_le := fun _ hC =>
        let ⟨g, _, h⟩ := (PMF.mem_support_map_iff _ _ _).mp hC
        h ▸ g.property.choose_spec.1 }
  refine ⟨sim, rfl, fun bs hbs => (length_of_mem_support_jointLeakageDist μ hbs).le,
    fun bs hbs => (sim.length_of_mem_support_jointWordDist (μ.map Prod.fst) hbs).le,
    fun D hDsize => ?_⟩
  have hpos := oneSide_le_of_minimax μ σ hσ sim rfl D (by omega)
  have hneg := oneSide_le_of_minimax μ σ hσ sim rfl (notGate.comp D)
    (by simpa [notGate] using Nat.add_le_add_right hDsize 1)
  rw [not_circuit_map_true_toReal, not_circuit_map_true_toReal] at hneg
  rw [← NNReal.coe_le_coe, coe_circuitDistinguishingAdvantage]
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- **Deterministic-leakage specialization (distribution-over-circuits model)**: for any
distribution `X : PMF (BitString w)` and arbitrary (possibly computationally unbounded) `ell`-bit
leakage function `f : BitString w → BitString ell`, there exists a finitely supported
distribution-over-circuits simulator `sim : RandomizedCircuitSim w ell` of per-circuit size at most
`leakageSimSize ell s (leakageSimRounds ell ε)` whose joint output `(X, sim(X))` is
`CircuitIndistinguishableAt (w + ell) s ε`-close to `(X, f(X))`. -/
theorem exists_leakageSim_det {w ell : ℕ} (X : PMF (BitString w))
    (f : BitString w → BitString ell) (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ sim : RandomizedCircuitSim w ell,
      sim.sizeBound = leakageSimSize ell s (leakageSimRounds ell ε) ∧
      CircuitIndistinguishableAt (w + ell) s ε
        (X.map fun x => jointPairWord (x, f x)) (sim.jointWordDist X) := by
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim (X.map fun x => (x, f x)) s hε
  have hfst : (X.map fun x => (x, f x)).map Prod.fst = X := by
    rw [PMF.map_comp]
    exact PMF.map_id X
  rw [jointLeakageDist, PMF.map_comp, hfst] at hind
  exact ⟨sim, hsize, hind⟩

private theorem jointWordDist_bit_eq {w : ℕ} (sim : RandomizedCircuitSim w 1)
    (X : PMF (BitString w)) :
    sim.jointWordDist X =
      X.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0] := by
  simp only [RandomizedCircuitSim.jointWordDist, jointLeakageDist,
    RandomizedCircuitSim.jointDist, RandomizedCircuitSim.evalDist, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  refine congrArg X.bind (funext fun x => congrArg sim.law.map (funext fun C => ?_))
  have h1 : C.eval interpretation x = fun _ : Fin 1 => C.eval interpretation x 0 :=
    funext fun i => congrArg (C.eval interpretation x) (Subsingleton.elim i 0)
  conv_lhs => rw [h1]
  exact jointPairWord_bit x _

/-- **1-bit leakage specialization (`ell = 1`, joint distribution)**: for any joint distribution
`μ : PMF (BitString w × Bool)` (such as a `(X, flag)` leakage pair), there exists a finitely
supported distribution-over-circuits simulator `sim : RandomizedCircuitSim w 1` of per-circuit size
at most `leakageSimSize 1 s (leakageSimRounds 1 ε)` (`O((s + 1) / ε ^ 2)`) such that `(X, flag)`
and `(X, sim(X))` are `CircuitIndistinguishableAt (w + 1) s ε`. -/
theorem exists_leakageSim_bit {w : ℕ} (μ : PMF (BitString w × Bool))
    (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ sim : RandomizedCircuitSim w 1,
      sim.sizeBound = leakageSimSize 1 s (leakageSimRounds 1 ε) ∧
      CircuitIndistinguishableAt (w + 1) s ε
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        ((μ.map Prod.fst).bind fun x =>
          sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  let μ1 : PMF (BitString w × BitString 1) := μ.map fun p => (p.1, fun _ : Fin 1 => p.2)
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim μ1 s hε
  have hreal : jointLeakageDist μ1 = μ.map fun p => List.ofFn p.1 ++ [p.2] := by
    simp only [jointLeakageDist, μ1, PMF.map_comp, Function.comp_def, jointPairWord_bit]
  have hfst : μ1.map Prod.fst = μ.map Prod.fst := by
    simp only [μ1, PMF.map_comp, Function.comp_def]
  rw [hreal, hfst, jointWordDist_bit_eq] at hind
  exact ⟨sim, hsize, hind⟩

/-- **1-bit deterministic leakage specialization (`ell = 1`)**: for any `X : PMF (BitString w)` and
any Boolean predicate `f : BitString w → Bool`, there exists a finitely supported
distribution-over-circuits simulator `sim : RandomizedCircuitSim w 1` of per-circuit size at most
`leakageSimSize 1 s (leakageSimRounds 1 ε)` such that `(X, f(X))` and `(X, sim(X))` are
`CircuitIndistinguishableAt (w + 1) s ε`. -/
theorem exists_leakageSim_bit_det {w : ℕ} (X : PMF (BitString w)) (f : BitString w → Bool)
    (s : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ sim : RandomizedCircuitSim w 1,
      sim.sizeBound = leakageSimSize 1 s (leakageSimRounds 1 ε) ∧
      CircuitIndistinguishableAt (w + 1) s ε
        (X.map fun x => List.ofFn x ++ [f x])
        (X.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_bit (X.map fun x => (x, f x)) s hε
  have hfst : (X.map fun x => (x, f x)).map Prod.fst = X := by
    rw [PMF.map_comp]
    exact PMF.map_id X
  rw [PMF.map_comp, hfst] at hind
  exact ⟨sim, hsize, hind⟩

/-- **Hybrid replacement corollary (arbitrary `ell`)**: if the main distribution
`X = μ.map Prod.fst` is `(s + leakageSimSize ell s (leakageSimRounds ell ε) + 2, δ)`-circuit-
indistinguishable from `Y`, then `(X, Z)` is `(s, ε + δ)`-circuit-indistinguishable from
`(Y, sim(Y))` for some distribution-over-circuits simulator `sim : RandomizedCircuitSim w ell` of
per-circuit size at most `leakageSimSize ell s (leakageSimRounds ell ε)`. -/
theorem exists_leakageSim_of_indistinguishable {w ell s : ℕ} {ε δ : ℝ≥0} (hε : 0 < ε)
    (μ : PMF (BitString w × BitString ell)) (Y : PMF (BitString w))
    (hXY : CircuitIndistinguishableAt w (s + leakageSimSize ell s (leakageSimRounds ell ε) + 2) δ
      ((μ.map Prod.fst).map List.ofFn) (Y.map List.ofFn)) :
    ∃ sim : RandomizedCircuitSim w ell,
      sim.sizeBound = leakageSimSize ell s (leakageSimRounds ell ε) ∧
      CircuitIndistinguishableAt (w + ell) s (ε + δ)
        (jointLeakageDist μ) (sim.jointWordDist Y) := by
  obtain ⟨sim, hsize, hsim⟩ := exists_leakageSim μ s hε
  refine ⟨sim, hsize, hsim.trans (sim.circuitIndistinguishableAt_jointWordDist ?_)⟩
  rwa [hsize]

/-- **1-bit hybrid replacement corollary (`ell = 1`)**: if `X = μ.map Prod.fst` is
`(s + leakageSimSize 1 s (leakageSimRounds 1 ε) + 2, δ)`-circuit-indistinguishable from `Y`, then
`(X, flag)` is `(s, ε + δ)`-circuit-indistinguishable from `(Y, sim(Y))`. -/
theorem exists_leakageSim_bit_of_indistinguishable {w s : ℕ} {ε δ : ℝ≥0} (hε : 0 < ε)
    (μ : PMF (BitString w × Bool)) (Y : PMF (BitString w))
    (hXY : CircuitIndistinguishableAt w (s + leakageSimSize 1 s (leakageSimRounds 1 ε) + 2) δ
      ((μ.map Prod.fst).map List.ofFn) (Y.map List.ofFn)) :
    ∃ sim : RandomizedCircuitSim w 1,
      sim.sizeBound = leakageSimSize 1 s (leakageSimRounds 1 ε) ∧
      CircuitIndistinguishableAt (w + 1) s (ε + δ)
        (μ.map fun p => List.ofFn p.1 ++ [p.2])
        (Y.bind fun x => sim.law.map fun C => List.ofFn x ++ [C.eval interpretation x 0]) := by
  let μ1 : PMF (BitString w × BitString 1) := μ.map fun p => (p.1, fun _ : Fin 1 => p.2)
  have hfst : μ1.map Prod.fst = μ.map Prod.fst := by simp [μ1, PMF.map_comp, Function.comp_def]
  obtain ⟨sim, hsize, hind⟩ := exists_leakageSim_of_indistinguishable hε μ1 Y (by rwa [hfst])
  have hreal : jointLeakageDist μ1 = μ.map fun p => List.ofFn p.1 ++ [p.2] := by
    simp only [jointLeakageDist, μ1, PMF.map_comp, Function.comp_def, jointPairWord_bit]
  rw [hreal, jointWordDist_bit_eq] at hind
  exact ⟨sim, hsize, hind⟩

end Cslib.Crypto.SubExp
