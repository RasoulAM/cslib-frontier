/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Circuit.Quantum.Measurement
import CslibFrontier.Computability.Circuit.Quantum.MultiBitFromPPT
import CslibFrontier.Computability.Circuit.Quantum.Staged
import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Quantum.Measurement.Readout
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Map

/-!
# Zero-error quantum polynomial time

`ZQP` uses the ordinary uniform circuit model of `BQP`, but gives the final measurement three
outcomes: accept, reject, or abstain. A legal family has at least two qubits. Its first two bits
hold a conclusive flag and the answer. For every input, the correct answer has probability at
least `1 / 2`, and the wrong answer has probability exactly zero.

This is the zero-error convention of [Buhrman and de Wolf][BuhrmanDeWolf2003ZeroError],
arXiv v2, Section 2, pp. 2–3, with a different wire layout and opposite flag polarity. The results
below are direct arguments for the library's fixed Hadamard, NOT, CNOT and Toffoli gate set. They
do not identify this exact model with the source's algebraic-amplitude model, or with an
expected-time quantum machine.

## Main definitions

* `Cslib.Quantum.UniformCircuitFamily.zeroErrorDist`: the joint readout, decoded as `Option Bool`.
* `Cslib.Complexity.ZQP`: the class of languages with a uniform zero-error circuit family.

## Main results

* `Cslib.Complexity.ZPP_subset_ZQP`: generate the classical random seed with Hadamards and
  compute both output bits reversibly from that same seed, preserving the full three-outcome law.
* `Cslib.Complexity.ZQP_subset_BQP`: default to rejection on abstention, then amplify the
  resulting `(1 / 2, 0)` gap.

## References

* [H. Buhrman, R. de Wolf, *Quantum Zero-Error Algorithms Cannot be Composed*]
  [BuhrmanDeWolf2003ZeroError]
* [H. Nishimura, M. Ozawa, *Computational Complexity of Uniform Quantum Circuit Families and
  Quantum Turing Machines*][NishimuraOzawa2002Uniform], Section 5, for the distinct machine and
  circuit conventions.
-/

open Finset

namespace Cslib.Quantum.UniformCircuitFamily

private def zeroErrorReadout {w : ℕ} (y : Fin w → Bool) : Option Bool :=
  if readBit y 0 then some (readBit y 1) else none

/-- Read the first two qubits of a family's final measurement. On a register of width at least
two, the first bit says whether the second bit is a conclusive answer. -/
public noncomputable def zeroErrorDist (F : UniformCircuitFamily) (x : List Bool) :
    PMF (Option Bool) :=
  measureOut (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
    (inputState (F.width x.length) x)) (Circuit.norm_run _ _) zeroErrorReadout

/-- The mass of a decoded outcome is the Born probability of its set of basis outcomes. -/
public theorem zeroErrorDist_apply (F : UniformCircuitFamily) (x : List Bool) (b : Option Bool) :
    F.zeroErrorDist x b = ENNReal.ofReal (measureProb
      (Circuit.run (Circuit.ofCodes (F.width x.length) (F.gates x.length))
        (inputState (F.width x.length) x))
      {y | (if readBit y 0 then some (readBit y 1) else none) = b}) :=
  measureOut_eq_ofReal_measureProb _ _ _ _

end Cslib.Quantum.UniformCircuitFamily

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

public section

/-- Zero-error quantum polynomial time in the library's ordinary fixed-gate uniform model.
A conclusive answer must be correct, and its probability is at least one half. -/
def ZQP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, (∀ n, 2 ≤ F.width n) ∧ ∀ a,
    (a ∈ A → 1 / 2 ≤ (F.zeroErrorDist (enc a) (some true)).toReal ∧
      F.zeroErrorDist (enc a) (some false) = 0) ∧
    (a ∉ A → 1 / 2 ≤ (F.zeroErrorDist (enc a) (some false)).toReal ∧
      F.zeroErrorDist (enc a) (some true) = 0)}

theorem mem_ZQP {A : Set α} :
    A ∈ ZQP enc ↔ ∃ F : UniformCircuitFamily, (∀ n, 2 ≤ F.width n) ∧ ∀ a,
      (a ∈ A → 1 / 2 ≤ (F.zeroErrorDist (enc a) (some true)).toReal ∧
        F.zeroErrorDist (enc a) (some false) = 0) ∧
      (a ∉ A → 1 / 2 ≤ (F.zeroErrorDist (enc a) (some false)).toReal ∧
        F.zeroErrorDist (enc a) (some true) = 0) :=
  Iff.rfl

end

open GateCode UniformCircuitFamily

private def decodeAnswer (b : List Bool) : Option Bool :=
  if b.getD 0 false then some (b.getD 1 false) else none

/-- One uniform quantum circuit family realizes exactly the joint zero-error readout of a
polynomial-time classical verifier on a uniform seed. No correctness or error hypothesis about
the verifier is needed for this distributional identity. -/
private theorem exists_zeroErrorDist_eq_of_polyTime {V : α × List Bool → Option Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) (encSilentOption encBool))
    (p : Polynomial ℕ) :
    ∃ F : UniformCircuitFamily, (∀ n, 2 ≤ F.width n) ∧ ∀ a,
      F.zeroErrorDist (enc a) =
        (Probability.PMF.uniformOfFintype (Fin (p.eval (enc a).length) → Bool)).map
          (fun r => V (a, List.ofFn r)) := by
  let output : Option Bool → List Bool
    | none => [false, false]
    | some b => [true, b]
  have hout : ComputableInPolyTime output (encSilentOption encBool) encBits := .of_finite _
  have hc' : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
    hc'.comp ComputableInPolyTime.id'.encoding_comp
  have hP := (Probability.IsPPTOn.of_seeded hc hV).map hout
  obtain ⟨W, hW, hW_eval⟩ := hP.exists_extension ComputableInPolyTime.id' (fun _ => rfl)
  obtain ⟨F, hw, hF⟩ := exists_uniformCircuitFamily_of_isPPTOn hW
    (outLen := fun _ => 2) (.const 2)
  refine ⟨F, hw, fun a => ?_⟩
  let x := enc a
  have hread :
      F.zeroErrorDist x =
        ((Circuit.measure (Circuit.ofCodes (F.width x.length) (F.gates x.length))
          (inputState (F.width x.length) x)).map
          (fun y => List.ofFn fun i : Fin 2 => readBit y i.val)).map decodeAnswer := by
    rw [PMF.map_comp]
    rfl
  rw [hread, hF, hW_eval, ProbComp.eval_map, ProbComp.eval_map, BitString.eval_sampleList,
    BitString.uniformList, PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_apply]
  cases V (a, List.ofFn r) <;> rfl

private theorem zeroErrorDist_conditions {V : α × List Bool → Option Bool} {A : Set α}
    {a : α} {m : ℕ} {b : Bool}
    (h : ∀ r : Fin m → Bool, ∀ c, V (a, List.ofFn r) = some c → (c = true ↔ a ∈ A))
    (hb : b = true ↔ a ∈ A)
    (hcount : 2 ^ m ≤ 2 * acceptCount (fun x => (V x).isSome) a m) :
    let μ := (Probability.PMF.uniformOfFintype (Fin m → Bool)).map (fun r => V (a, List.ofFn r))
    1 / 2 ≤ (μ (some b)).toReal ∧ μ (some (!b)) = 0 := by
  classical
  have heq (r : Fin m → Bool) (c : Bool) (hr : V (a, List.ofFn r) = some c) : c = b :=
    Bool.eq_iff_iff.mpr ((h r c hr).trans hb.symm)
  have hfilter :
      (univ.filter fun r : Fin m → Bool => V (a, List.ofFn r) = some b).card =
        acceptCount (fun x => (V x).isSome) a m := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    exact ⟨fun hr => ⟨b, hr⟩, fun ⟨c, hr⟩ => (heq r c hr) ▸ hr⟩
  have hnone (r : Fin m → Bool) : V (a, List.ofFn r) ≠ some (!b) := by
    intro hr
    have := heq r (!b) hr
    cases b <;> contradiction
  have hlaw : (Probability.PMF.uniformOfFintype (Fin m → Bool)).map
      (fun r => V (a, List.ofFn r)) = (BitString.uniformList m).map (fun r => V (a, r)) := by
    rw [BitString.uniformList, PMF.map_comp]
    rfl
  dsimp only
  rw [hlaw, BitString.uniformList_map_apply, BitString.uniformList_map_apply, hfilter]
  constructor
  · rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rw [le_div_iff₀ (by positivity)]
    have hreal : (2 : ℝ) ^ m ≤ 2 * (acceptCount (fun x => (V x).isSome) a m : ℝ) := by
      exact_mod_cast hcount
    linarith
  · simp [hnone]

/-- **`ZPP ⊆ ZQP`**: the exact fair-seed simulation retains both the conclusive flag and the
answer, so it preserves zero probability of a wrong answer. -/
public theorem ZPP_subset_ZQP : ZPP enc ⊆ ZQP enc := by
  intro A hA
  obtain ⟨p, V, hV, h⟩ := mem_ZPP.mp hA
  obtain ⟨F, hwidth, hlaw⟩ := exists_zeroErrorDist_eq_of_polyTime hV p
  refine mem_ZQP.mpr ⟨F, hwidth, fun a => ?_⟩
  rw [hlaw]
  exact ⟨fun ha => zeroErrorDist_conditions (h a).1 (iff_of_true rfl ha) (h a).2,
    fun ha => zeroErrorDist_conditions (h a).1 (iff_of_false Bool.false_ne_true ha) (h a).2⟩

private def conclusiveCodes (w : ℕ) : List GateCode :=
  [⟨false, w, [0, 1]⟩] ++ swapCodes w

private theorem isClassical_conclusiveCodes {w : ℕ} (hw : 2 ≤ w) :
    IsClassical (w + 1) (conclusiveCodes w) := by
  refine IsClassical.append.mpr ⟨?_, isClassical_swapCodes (by omega) (by omega)⟩
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨rfl, wellFormed_toffoli (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)⟩

private def conclusiveFamily (F : UniformCircuitFamily) (hw : ∀ n, 2 ≤ F.width n) :
    UniformCircuitFamily where
  width n := F.width n + 1
  gates n := F.gates n ++ conclusiveCodes (F.width n)
  computableInPolyTime_width := by have := F.computableInPolyTime_width; fun_prop
  computableInPolyTime_gates := by
    have := F.computableInPolyTime_gates
    have := F.computableInPolyTime_width
    fun_prop [conclusiveCodes, swapCodes, swapWireCodes]
  le_width n := (F.le_width n).trans (Nat.le_succ _)
  width_pos _ := Nat.succ_pos _
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact (F.wellFormed n g hg).mono (Nat.le_succ _)
    · exact (isClassical_conclusiveCodes (hw n) g hg).2

private theorem readBit_conclusiveCodes {w : ℕ} (hw : 2 ≤ w) (y : Fin (w + 1) → Bool)
    (hy : readBit y w = false) :
    readBit (classicalRun (conclusiveCodes w) y) 0 =
      (readBit y 0 && readBit y 1) := by
  rw [conclusiveCodes, classicalRun_append,
    readBit_classicalRun_swapCodes (by omega) (by omega), classicalRun_cons, classicalRun_nil,
    readBit_classicalStep]
  simp [hy]

private theorem acceptProb_conclusiveFamily (F : UniformCircuitFamily)
    (hw : ∀ n, 2 ≤ F.width n) (x : List Bool) :
    (conclusiveFamily F hw).acceptProb x = (F.zeroErrorDist x (some true)).toReal := by
  classical
  let w := F.width x.length
  have hw' : 2 ≤ w := hw _
  let h0 : 0 + w ≤ w + 1 := by omega
  let e := blockEmb 0 h0
  let X := inputState (w + 1) x
  let out (y : Fin (w + 1) → Bool) := y ⟨0, Nat.succ_pos w⟩
  let C := Circuit.ofCodes (w + 1) (F.gates x.length ++ conclusiveCodes w)
  let μ := Circuit.measure (Circuit.ofCodes w (F.gates x.length)) (inputState w x)
  have hacc : (conclusiveFamily F hw).acceptProb x = ((C.measure X).map out true).toReal := by
    change measureProb (C.run X) (accepting (w + 1)) =
      (measureOut (C.run X) (C.norm_run X) out true).toReal
    rw [measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
    congr 1
    ext y
    simp only [mem_accepting (Nat.succ_pos w), Finset.mem_filter, Finset.mem_univ, true_and, out]
  have he (y : Fin w → Bool) {i : ℕ} (hi : i < w) :
      readBit (glue e y X) i = readBit y i := by
    rw [readBit_glue_blockEmb h0, dite_eq_left (by omega), readBit_of_lt _ hi]
    exact congrArg y (Fin.ext (Nat.sub_zero i))
  have hzero (y : Fin w → Bool) : readBit (glue e y X) w = false := by
    rw [readBit_glue_blockEmb h0, dite_eq_right (by omega)]
    exact readBit_inputState_of_le (F.le_width _)
  have hpost (y : Fin w → Bool) :
      out (classicalRun (conclusiveCodes w) (glue e y X)) = true ↔
        zeroErrorReadout y = some true := by
    change (classicalRun (conclusiveCodes w) (glue e y X)) ⟨0, Nat.succ_pos w⟩ = true ↔ _
    rw [← readBit_fin (classicalRun (conclusiveCodes w) (glue e y X)) ⟨0, Nat.succ_pos w⟩,
      readBit_conclusiveCodes hw' _ (hzero y),
      he y (i := 0) (by omega), he y (i := 1) (by omega), zeroErrorReadout]
    cases readBit y 0 <;> cases readBit y 1 <;> decide
  rw [hacc]
  change (((Circuit.ofCodes (w + 1) (F.gates x.length ++ conclusiveCodes w)).measure X).map
    out true).toReal = _
  rw [measure_run_append_classical _ _ (isClassical_conclusiveCodes hw'),
    measure_ofCodes_of_width_le (Nat.le_succ w) (F.wellFormed x.length),
    PMF.map_comp, PMF.map_comp]
  congr 1
  change (μ.map (fun y => out (classicalRun (conclusiveCodes w) (glue e y X)))) true =
    (μ.map zeroErrorReadout) (some true)
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun y => ?_
  rw [eq_comm (a := true), eq_comm (a := some true), hpost y]

/-- **`ZQP ⊆ BQP`**: accept only the conclusive `true` outcome, then amplify the gap between
at least `1 / 2` on members and exactly `0` on nonmembers. -/
public theorem ZQP_subset_BQP : ZQP enc ⊆ BQP enc := by
  intro A hA
  obtain ⟨F, hw, hF⟩ := mem_ZQP.mp hA
  refine mem_BQP_of_gap (s := 0) (c := 1 / 2) (by norm_num) (conclusiveFamily F hw) fun a => ?_
  rw [acceptProb_conclusiveFamily]
  exact ⟨fun ha => ((hF a).1 ha).1, fun ha => by rw [((hF a).2 ha).2, ENNReal.toReal_zero]⟩

-- A single verifier has exactly half success on `[true]` and certainty on the empty input.
private example : ∃ F : UniformCircuitFamily, (∀ n, 2 ≤ F.width n) ∧
    (F.zeroErrorDist [true] (some true)).toReal = 1 / 2 ∧
    F.zeroErrorDist [true] (some false) = 0 ∧
    F.zeroErrorDist [] = PMF.pure (some false) := by
  let V (p : List Bool × List Bool) :=
    if p.2.getD 0 true then some (p.1.getD 0 false) else none
  have hV : ComputableInPolyTime V (encProd encBits encBits) (encSilentOption encBool) := by
    dsimp [V]
    fun_prop
  obtain ⟨F, hw, hF⟩ := exists_zeroErrorDist_eq_of_polyTime hV Polynomial.X
  have hdist (x : List Bool) (m : ℕ) (hm : Polynomial.X.eval (encBits x).length = m) :
      F.zeroErrorDist x =
        (Probability.PMF.uniformOfFintype (Fin m → Bool)).map (fun r => V (x, List.ofFn r)) := by
    subst m
    exact hF x
  let f (r : Bool) : Option Bool := if r then some true else none
  have hyes : F.zeroErrorDist [true] = (Probability.PMF.uniformOfFintype Bool).map f := by
    rw [hdist [true] 1 (by simp)]
    rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool),
      PMF.map_comp]
    congr 1
  refine ⟨F, hw, ?_, ?_, ?_⟩
  · rw [hyes]
    have hf : Function.Injective f := by decide
    change ((Probability.PMF.uniformOfFintype Bool).map f (f true)).toReal = 1 / 2
    rw [Probability.PMF.map_apply_of_injective _ hf, Probability.PMF.uniformOfFintype_apply]
    norm_num
  · rw [hyes, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨r, _, h⟩
    cases r <;> simp [f] at h
  · rw [hdist [] 0 (by simp)]
    have hzero : (fun r : Fin 0 → Bool => V ([], List.ofFn r)) =
        Function.const _ (some false) := funext fun _ => by simp [V]
    rw [hzero, PMF.map_const]

private example : ({true} : Set Bool) ∈ ZQP encBool := by
  apply ZPP_subset_ZQP
  refine mem_ZPP.mpr ⟨0, fun p => some p.1, ?_, ?_⟩
  · exact (ComputableInPolyTime.optionSome encBool).comp (.fst encBool encBits)
  · intro a
    simp [acceptCount_zero]

end Cslib.Complexity
