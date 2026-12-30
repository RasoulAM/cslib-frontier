/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DeferredRounds
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.BitString

import CslibFrontier.Computability.Complexity.Classes.BQP.Sampling
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Hadamard-Coin Deferred Rounds and Zero-Oracle Quantum Circuit Lowering

General uniform quantum-circuit compilation utilities in `Cslib.Quantum`:

1. **Width-padding invariance (`measure_ofCodes_of_width_le`):** widening a circuit's register
   leaves the prefix measurement law unchanged and fixes the extra wires at their initial bits.
2. **Hadamard-coin deferred rounds (`exists_deferredRoundsPostCircuit_hadamard_eval`):** prepares a
   uniform classical coin block in superposition with `hadamardCodes`, executes `K` deferred
   quantum oracle rounds with reversible classical pre- and post-processing, and matches the
   classical coin-averaged deferred-rounds law without saving classical coins outside the circuit.
3. **Zero-oracle lowering (`zeroOracleHeadBit_eq_lowerOracle`,
   `exists_probComp_eval_eq_zeroOracleHeadBit`):** strips `.query` instructions from any
   `UniformOracleCircuitFamily` evaluated against the all-zero XOR oracle, lowers its phase gates
   to `{H, NOT, CNOT, Toffoli}` (`GateCode`), and realizes its first-bit decision law exactly as a
   dyadic `ProbComp Bool`.

## Main definitions

* `Cslib.Quantum.lowerOracleGates`, `Cslib.Quantum.lowerOracleOutOff`: `{H, NOT, CNOT, Toffoli}`
  gate list and output wire offset lowering an `OracleCircuitDescription` against the zero oracle.

## Main results

* `Cslib.Quantum.measure_ofCodes_of_width_le`: widening a register preserves `Circuit.measure` via
  `glue (blockEmb 0 _)`.
* `Cslib.Quantum.measure_run_hadamard_append_of_preserves_block`: Hadamard coin preparation
  commutes with any circuit preserving the coin block in the computational basis.
* `Cslib.Quantum.exists_deferredRoundsPostCircuit_hadamard_eval`: polynomial-time uniform
  Hadamard-coin deferred-rounds post-processing circuit family with zero saved classical coins.
* `Cslib.Quantum.computableInPolyTime_lowerOracle_pair`,
  `Cslib.Quantum.zeroOracleHeadBit_eq_lowerOracle`,
  `Cslib.Quantum.exists_probComp_eval_eq_zeroOracleHeadBit`: polynomial-time zero-oracle lowering
  and exact dyadic `ProbComp Bool` realization of any `UniformOracleCircuitFamily` first-bit law.

## References

* [M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum
  Information*][NielsenChuang2010], Section 4.4 (Principle of deferred measurement).
* [D. Boneh et al., *Random Oracles in a Quantum World*][BonehEtAl2012], §2.1, p. 7 (native
  quantum oracle circuit model).
-/

public section

namespace Cslib.Quantum

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open Cslib.Quantum.GateCode Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal

/-! ### 1. Register Widening and Hadamard-Coin Deferred Rounds -/

/-- Widening a circuit's register preserves `Circuit.measure` on the prefix `0 .. w₁ - 1` and
leaves wires `w₁ .. w₂ - 1` fixed at their initial basis bits. -/
theorem measure_ofCodes_of_width_le {w₁ w₂ : ℕ} (hle : w₁ ≤ w₂)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₁) (x : Fin w₂ → Bool) :
    Circuit.measure (Circuit.ofCodes w₂ gs) x =
      (Circuit.measure (Circuit.ofCodes w₁ gs)
        (x ∘ blockEmb 0 (by omega : 0 + w₁ ≤ w₂))).map
        fun z => glue (blockEmb 0 (by omega : 0 + w₁ ≤ w₂)) z x := by
  have h0 : 0 + w₁ ≤ w₂ := by omega
  set e := blockEmb 0 h0
  have hmap : Circuit.ofCodes w₂ gs = Circuit.mapWires e (Circuit.ofCodes w₁ gs) := by
    have h := Circuit.ofCodes_map_shift h0 hgs
    rwa [show GateCode.shift 0 = id from funext GateCode.shift_zero, List.map_id] at h
  have hrun : (Circuit.ofCodes w₂ gs).run x =
      embedState e x ((Circuit.ofCodes w₁ gs).run (x ∘ e)) := by
    rw [Circuit.run, Circuit.run, hmap]
    conv_lhs => rw [← glue_self e x]
    rw [← embedState_ket, Circuit.eval_mapWires_embedState]
  ext y
  rw [Circuit.measure_apply, hrun, embedState_apply, PMF.map_apply, tsum_fintype]
  by_cases hA : AgreeOff e y x
  · rw [ite_eq_left hA, Finset.sum_eq_single (y ∘ e)
      (fun z _ hne => by rw [ite_eq_right fun h => hne (by rw [h, glue_comp])])
      (fun h => (h (Finset.mem_univ _)).elim),
      ite_eq_left (glue_comp_of_agreeOff hA).symm, Circuit.measure_apply]
  · rw [ite_eq_right hA, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun z _ => by
      rw [ite_eq_right fun h => hA fun j hj => by rw [h, glue_of_not e z x hj]]

/-- Preparing `p` fresh zero wires with `hadamardCodes` before any quantum circuit `G` that
preserves that `p`-qubit block in the computational basis implements a uniform classical coin
mixture over `Fin p → Bool`. -/
theorem measure_run_hadamard_append_of_preserves_block
    {W o p : ℕ} (ho : o + p ≤ W) {G : List GateCode}
    (X : Fin W → Bool) (hX : ∀ i : Fin p, X (blockEmb o ho i) = false)
    (hpres : ∀ (r : Fin p → Bool) (Z : Fin W → Bool),
      ((Circuit.ofCodes W G).run (glue (blockEmb o ho) r X)).ofLp Z ≠ 0 →
      ∀ i : Fin p, Z (blockEmb o ho i) = r i) :
    Circuit.measure (Circuit.ofCodes W (hadamardCodes o p ++ G)) X =
      (PMF.uniformOfFintype (Fin p → Bool)).bind fun r =>
        Circuit.measure (Circuit.ofCodes W G) (glue (blockEmb o ho) r X) := by
  have hrun : Circuit.run (Circuit.ofCodes W (hadamardCodes o p ++ G)) X =
      ∑ r : Fin p → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p •
        (Circuit.ofCodes W G).run (glue (blockEmb o ho) r X) := by
    rw [Circuit.run, Circuit.ofCodes_append, Circuit.eval_append, eval_hadamardCodes_ket ho X hX,
      map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, Circuit.run]
  ext Z
  let rZ : Fin p → Bool := fun i => Z (blockEmb o ho i)
  have hzero (r : Fin p → Bool) (hne : r ≠ rZ) :
      ((Circuit.ofCodes W G).run (glue (blockEmb o ho) r X)).ofLp Z = 0 := by
    by_contra h0
    exact hne (funext fun i => (hpres r Z h0 i).symm)
  rw [Circuit.measure_apply, hrun, PMF.bind_apply, tsum_fintype]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Circuit.measure_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [Finset.sum_eq_single rZ (fun r _ hne => by simp [hzero r hne])
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single rZ (fun r _ hne => by simp [hzero r hne])
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [norm_mul, mul_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow, ← pow_mul,
    mul_comm p 2, pow_mul, Real.sq_sqrt zero_le_two,
    ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg zero_le_two p)),
    ENNReal.ofReal_inv_of_pos (pow_pos zero_lt_two p), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]

private theorem le_deferredRoundsWidth (off : ℕ) (rs : List DeferredRound) :
    off ≤ deferredRoundsWidth off rs := by
  induction rs generalizing off with
  | nil => exact le_rfl
  | cons a l ih => exact (Nat.le_add_right off a.width).trans (ih (off + a.width))

private theorem deferredRounds_post_preserves_block {W initLen coinLen outLen : ℕ}
    {rs : List DeferredRound} {postCodes : List GateCode}
    {qR : (i : Fin rs.length) → (Fin W → Bool) → Fin (rs[i]).width → Bool}
    (hv : DeferredRoundsValid W (initLen + coinLen) rs qR)
    (hout : deferredRoundsWidth (initLen + coinLen) rs + outLen ≤ W)
    (hpost : IsClassical W postCodes) (postFn : List Bool → List Bool)
    (hPostKet : ∀ (x : BitString (deferredRoundsWidth (initLen + coinLen) rs))
      (y : BitString outLen),
      (Circuit.ofCodes W postCodes).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList outLen (postFn (List.ofFn x))))))
    (rawWord : List Bool) (hraw : rawWord.length = initLen)
    (hcoin : initLen + coinLen ≤ W) (r : Fin coinLen → Bool) (Z : Fin W → Bool)
    (hZ : ((Circuit.ofCodes W (deferredRoundsCodes (initLen + coinLen) rs ++ postCodes)).run
      (glue (blockEmb initLen hcoin) r (inputState W rawWord))).ofLp Z ≠ 0) :
    ∀ i : Fin coinLen, Z (blockEmb initLen hcoin i) = r i := by
  have hlen : (rawWord ++ List.ofFn r).length = initLen + coinLen := by simp [hraw]
  have hzero : ZeroFrom (initLen + coinLen) (inputState W (rawWord ++ List.ofFn r)) :=
    zeroFrom_iff_readBit.mpr fun j hj => readBit_inputState_of_le (hlen ▸ hj)
  rw [glue_blockEmb_inputState hcoin rawWord hraw r, Circuit.run, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_ofCodes_apply hpost] at hZ
  set Y := classicalUnrun postCodes Z
  have hYz : ZeroFrom (deferredRoundsWidth (initLen + coinLen) rs) Y :=
    zeroFrom_of_eval_deferredRoundsCodes hv (fun X hX => by
      have hEq : X = inputState W (rawWord ++ List.ofFn r) :=
        Classical.byContradiction fun hne => hX (by simp [ket_apply, hne])
      exact hEq ▸ hzero) Y hZ
  have hYsupp : Y ∈ (evalDeferredRoundsPMF W (initLen + coinLen) rs qR hv
      (PMF.pure (inputState W (rawWord ++ List.ofFn r)))).support := by
    rw [← measure_run_deferredRoundsCodes hv hzero, PMF.mem_support_iff, Circuit.measure_apply]
    exact (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hZ))).ne'
  have hYpref := evalDeferredRoundsPMF_preserves_inputState_prefix rs qR hv le_rfl hlen Y hYsupp
  have hZY := (classicalRun_classicalUnrun hpost Z).symm.trans
    (classicalRun_eq_glue_of_xor hout hpost hPostKet Y hYz)
  have hoff_ge := le_deferredRoundsWidth (initLen + coinLen) rs
  intro i
  rw [hZY, glue_of_not _ _ _ fun j hj => by
    have hval := congrArg Fin.val hj
    simp only [blockEmb_apply_val] at hval
    omega]
  have hread := congrArg (fun l : List Bool => l.getD (initLen + i.val) false) hYpref
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    show initLen + i.val < initLen + coinLen by omega, ↓reduceDIte, Option.getD_some,
    List.getElem?_append_right (by omega : rawWord.length ≤ initLen + i.val), hraw,
    Nat.add_sub_cancel_left, i.isLt] at hread
  rw [← readBit_of_lt Y (blockEmb initLen hcoin i).isLt]
  simpa only [blockEmb_apply_val, Nat.add_comm] using hread

/-- Polynomial-time uniform deferred-rounds post-processing circuit family whose `coinLen s`
classical random coins are prepared directly in superposition via `hadamardCodes`, eliminating
saved classical coins while exposing `initLen s + coinLen s ≤ outOff s`. -/
theorem exists_deferredRoundsPostCircuit_hadamard_eval {σ : Type} {enc : σ ↪ List Bool}
    {initLen coinLen K outLen : σ → ℕ} {rW : σ → ℕ → ℕ} {rOrc : σ → ℕ → List GateCode}
    {prepFn : σ → ℕ → List Bool → List Bool} {postFn : σ → List Bool → List Bool}
    (hinit : ComputableInPolyTime initLen enc encUnary)
    (hcoin : ComputableInPolyTime coinLen enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hrW : ComputableInPolyTime (fun p : σ × ℕ => rW p.1 p.2) (encProd enc encUnary) encUnary)
    (hrOrc : ComputableInPolyTime (fun p : σ × ℕ => rOrc p.1 p.2)
      (encProd enc encUnary) (encList encGateCode))
    (houtLen : ComputableInPolyTime outLen enc encUnary)
    (hprepFn : ComputableInPolyTime (fun p : (σ × ℕ) × List Bool => prepFn p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encBits) encBits)
    (hpostFn : ComputableInPolyTime (fun p : σ × List Bool => postFn p.1 p.2)
      (encProd enc encBits) encBits)
    (horcWF : ∀ s i, i < K s → ∀ g ∈ rOrc s i, g.WellFormed (rW s i)) :
    ∃ (wU outOff : σ → ℕ) (gU : σ → List GateCode),
      ComputableInPolyTime wU enc encUnary ∧
      ComputableInPolyTime outOff enc encUnary ∧
      ComputableInPolyTime gU enc (encList encGateCode) ∧
      (∀ s, initLen s + coinLen s ≤ outOff s) ∧
      (∀ s, outOff s + outLen s ≤ wU s) ∧
      (∀ s, ∀ g ∈ gU s, g.WellFormed (wU s)) ∧
      ∀ {ρ τ : Type} (s : σ) (secLen : ℕ) (rOut : ℕ → ℕ)
        (decodeResp : List Bool → τ) (decodeOut : List Bool → ρ),
        (∀ bs, decodeResp (bs.take secLen) = decodeResp bs) →
        (∀ bs, decodeOut (List.ofFn (BitString.ofList (outLen s) bs)) = decodeOut bs) →
        (∀ i < K s, rOut i + secLen ≤ rW s i) →
        ∀ (rawWord : List Bool), rawWord.length = initLen s →
        ∀ (roundIn : List Bool → ℕ → List Bool),
          (∀ (coins : List Bool), coins.length = coinLen s →
            ∀ i < K s, ∀ bs : List Bool, bs.take (initLen s + coinLen s) = rawWord ++ coins →
              BitString.ofList (rW s i) (prepFn s i bs) = inputState (rW s i) (roundIn coins i)) →
          ∀ (postMap : List Bool → List τ → ρ),
            (∀ (coins : List Bool), coins.length = coinLen s →
              ∀ bs : List Bool, bs.take (initLen s + coinLen s) = rawWord ++ coins →
                decodeOut (postFn s bs) = postMap coins ((List.range (K s)).map fun j =>
                  decodeResp (bs.drop
                    (deferredRoundOffset (initLen s + coinLen s) (rW s) j + rOut j)))) →
            (Circuit.measure (Circuit.ofCodes (wU s) (gU s)) (inputState (wU s) rawWord)).map
                (fun bits => decodeOut ((List.ofFn bits).drop (outOff s))) =
              (BitString.uniformList (coinLen s)).bind fun coins =>
                (Fin.foldlM (K s) (fun acc i =>
                  ((Circuit.measure (Circuit.ofCodes (rW s i.val) (rOrc s i.val))
                    (inputState (rW s i.val) (roundIn coins i.val))).map fun bits =>
                      decodeResp ((List.ofFn bits).drop (rOut i.val))).map fun x => acc ++ [x])
                  []).map (postMap coins) := by
  obtain ⟨wU, wPrep, prepCodes, wPost, postCodes, hwU, houtOff, hgCore, hpref_le, hout_le,
      hwPost_le, hwPrep_le, hlePrep, hclsPrep, hPrepKet, hclsPost, hPostKet, hwfCore⟩ :=
    exists_deferredRoundsPostCircuit (unary_add' hinit hcoin) hK hrW hrOrc houtLen hprepFn hpostFn
      horcWF
  refine ⟨wU, fun s => deferredRoundOffset (initLen s + coinLen s) (rW s) (K s),
    fun s => hadamardCodes (initLen s) (coinLen s) ++ deferredRoundsCodes (initLen s + coinLen s)
      (deferredRoundsRange (K s) (rW s) (fun i => prepCodes (s, i)) (rOrc s)) ++ postCodes s,
    hwU, houtOff,
    ((listAppend encGateCode).comp
      ((computableInPolyTime_hadamardCodes hinit hcoin).prod hgCore)).of_enc_eq
        fun s => by simp [List.append_assoc],
    fun s => Nat.le_add_right _ _, hout_le,
    fun s g hg => (List.mem_append.mp (List.append_assoc _ _ _ ▸ hg)).elim
      (fun h => wellFormed_hadamardCodes (hpref_le s) g h) (hwfCore s g),
    fun s _ rOut decR decO hdR hdOList hrOut rawWord hrawLen roundIn hprep postMap hpost => ?_⟩
  have hzeroH (i : Fin (coinLen s)) :
      inputState (wU s) rawWord (blockEmb (initLen s) (hpref_le s) i) = false := by
    have := readBit_inputState_of_le (m := wU s) (x := rawWord)
      (c := (blockEmb (initLen s) (hpref_le s) i).val) (by simp [hrawLen])
    rwa [readBit_of_lt _ (blockEmb (initLen s) (hpref_le s) i).isLt] at this
  have hdw := deferredRoundsWidth_range (initLen s + coinLen s) (K s) (rW s)
    (fun i => prepCodes (s, i)) (rOrc s)
  have hv := deferredRoundsValid_of_range (prepFn := prepFn s)
    (Nat.le_of_add_right_le (hout_le s)) (hwPrep_le s) (fun i _ => hlePrep s i)
    (fun i _ => hclsPrep s i) (hPrepKet s) (horcWF s)
  dsimp only at hout_le hPostKet
  have hpres := deferredRounds_post_preserves_block hv (hdw.symm ▸ hout_le s)
    ((hclsPost s).mono (hwPost_le s)) (postFn s) (hdw ▸ hPostKet s) rawWord hrawLen (hpref_le s)
  dsimp only
  rw [List.append_assoc,
    measure_run_hadamard_append_of_preserves_block (hpref_le s) _ hzeroH hpres,
    BitString.uniformList, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  rw [glue_blockEmb_inputState (hpref_le s) rawWord hrawLen r]
  exact measure_run_deferredRoundsRange_post_eq decR decO hdR hdOList (hout_le s) hrOut hv
    ((hclsPost s).mono (hwPost_le s)) (hPostKet s) (rawWord ++ List.ofFn r)
    (by simp [hrawLen]) (roundIn (List.ofFn r))
    (hprep (List.ofFn r) List.length_ofFn) (postMap (List.ofFn r))
    (hpost (List.ofFn r) List.length_ofFn)

/-! ### 2. Zero-Oracle Lowering and Dyadic `ProbComp` Bridge -/

/-- Lower an `OracleCircuitDescription` against the all-zero XOR oracle to `{H, NOT, CNOT, Toffoli}`
on `d.width + 1` qubits (using an empty circuit when `d.outputWidth = 0`). -/
@[expose] def lowerOracleGates (d : OracleCircuitDescription) : List GateCode :=
  if 0 < d.outputWidth then
    PhaseGateCode.toRealCodes d.width (OracleCircuit.stripOracleQueries d.instructions)
  else []

/-- Output qubit wire index of `lowerOracleGates d` on `d.width + 1` qubits (`0` when
`0 < d.outputWidth`, otherwise the untouched zero wire `d.width`). -/
@[expose] def lowerOracleOutOff (d : OracleCircuitDescription) : ℕ :=
  if 0 < d.outputWidth then 0 else d.width

/-- `lowerOracleOutOff d` is always strictly less than `d.width + 1`. -/
theorem lowerOracleOutOff_lt (d : OracleCircuitDescription) :
    lowerOracleOutOff d < d.width + 1 := by
  unfold lowerOracleOutOff
  split_ifs <;> omega

/-- `lowerOracleGates d` is well-formed on `d.width + 1` qubits whenever `d` is well-formed. -/
theorem wellFormed_lowerOracleGates {s : OracleInputSize} {d : OracleCircuitDescription}
    (hd : d.WellFormed s) :
    ∀ g ∈ lowerOracleGates d, g.WellFormed (d.width + 1) := by
  unfold lowerOracleGates
  split_ifs
  · exact PhaseGateCode.wellFormed_toRealCodes
      (OracleCircuit.wellFormed_stripOracleQueries hd.instructions)
  · intro _ hg
    exact (List.not_mem_nil hg).elim

/-- Polynomial-time certificates for the width, lowered gate list, and output wire offset of a
`UniformOracleCircuitFamily` against the all-zero XOR oracle. -/
theorem computableInPolyTime_lowerOracle_pair (F : UniformOracleCircuitFamily) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (F.description p.1 p.2).width + 1)
        (encProd encUnary encUnary) encUnary ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => lowerOracleGates (F.description p.1 p.2))
        (encProd encUnary encUnary) (encList encGateCode) ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => lowerOracleOutOff (F.description p.1 p.2))
        (encProd encUnary encUnary) encUnary := by
  open scoped OracleInputSize OracleCircuitDescription in
  have hmk : ComputableInPolyTime (fun p : ℕ × ℕ => OracleInputSize.mk p.1 p.2)
      (encProd encUnary encUnary) encOracleInputSize := by fun_prop
  have hdesc : ComputableInPolyTime (fun p : ℕ × ℕ => F.description p.1 p.2)
      (encProd encUnary encUnary) encOracleCircuitDescription :=
    F.computableInPolyTime_description.comp hmk
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => (F.description p.1 p.2).width)
      (encProd encUnary encUnary) encUnary := by fun_prop
  have ho : ComputableInPolyTime (fun p : ℕ × ℕ => (F.description p.1 p.2).outputWidth)
      (encProd encUnary encUnary) encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun p : ℕ × ℕ => (F.description p.1 p.2).instructions)
      (encProd encUnary encUnary) (encList encOracleGateCode) := by fun_prop
  exact ⟨unary_add' hw (const 1),
    ite_decide (unary_lt' (const 0) ho)
      (PhaseGateCode.computableInPolyTime_toRealCodes hw
        (OracleCircuit.computableInPolyTime_stripOracleQueries hi)) (const []),
    ite_decide (unary_lt' (const 0) ho) (const 0) hw⟩

private theorem measureProb_lowerOracle_eq (F : UniformOracleCircuitFamily) (κ : ℕ)
    (x : List Bool) :
    let d := F.description κ x.length
    let word := encProd encUnary encBits (κ, x)
    measureProb (Circuit.eval (OracleCircuit.toCircuit d.width
        (fun (_ : Fin d.queryWidth → Bool) (_ : Fin d.responseWidth) => false) d.instructions)
        (ket (inputState d.width (word ++ List.ofFn fun _ : Fin d.quantumInputWidth => false))))
        (Finset.univ.filter fun y =>
          (List.ofFn fun i : Fin d.outputWidth =>
            y (Fin.castLEEmb (F.wellFormed κ x.length).output_le i)).headD false = true) =
      measureProb (Circuit.run (Circuit.ofCodes (d.width + 1) (lowerOracleGates d))
          (inputState (d.width + 1) word))
        (Finset.univ.filter fun y => y ⟨lowerOracleOutOff d, lowerOracleOutOff_lt d⟩ = true) := by
  intro d word
  have hd := F.wellFormed κ x.length
  have hle : word.length ≤ d.width := by
    have := hd.input_le
    simp only [d, word, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate] at this ⊢
    omega
  by_cases hout : 0 < d.outputWidth
  · have hpos : 0 < d.width := lt_of_lt_of_le hout hd.output_le
    have hfilt : (Finset.univ.filter fun y : Fin d.width → Bool =>
        (List.ofFn fun i : Fin d.outputWidth => y (Fin.castLEEmb hd.output_le i)).headD false =
          true) = accepting d.width := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accepting hpos,
        List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn, hout, ↓reduceDIte,
        Option.getD_some]
      exact Iff.of_eq (congrArg (fun i => y i = true) (Fin.ext rfl))
    rw [hfilt, List.ofFn_const, inputState_append_replicate_false,
      OracleCircuit.eval_toCircuit_zero_oracle, ← Circuit.run,
      show lowerOracleGates d =
        PhaseGateCode.toRealCodes d.width (OracleCircuit.stripOracleQueries d.instructions) from
          ite_eq_left hout,
      ← PhaseGateCode.measureProb_run_toRealCodes
        (OracleCircuit.wellFormed_stripOracleQueries hd.instructions) hle (accepting d.width)]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_accepting hpos, Fin.init,
      lowerOracleOutOff, hout, ↓reduceIte]
    exact Iff.of_eq (congrArg (fun i => z i = true) (Fin.ext rfl))
  · have hout0 : d.outputWidth = 0 := by omega
    have hbit : inputState (d.width + 1) word ⟨d.width, by omega⟩ = false := by
      have := readBit_inputState_of_le (m := d.width + 1) (x := word) (c := d.width) hle
      rwa [readBit_of_lt _ (by omega : d.width < d.width + 1)] at this
    rw [show (Finset.univ.filter fun y : Fin d.width → Bool =>
        (List.ofFn fun i : Fin d.outputWidth => y (Fin.castLEEmb hd.output_le i)).headD false =
          true) = ∅ by ext y; simp [hout0], measureProb, Finset.sum_empty]
    simp only [lowerOracleGates, lowerOracleOutOff, hout, ↓reduceIte, Circuit.ofCodes_nil,
      Circuit.run, Circuit.eval_nil, measureProb, ket_apply]
    symm
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : y ≠ inputState (d.width + 1) word := fun h => by
      have hy1 := (Finset.mem_filter.mp hy).2
      rw [h, hbit] at hy1
      exact Bool.noConfusion hy1
    simp [hne]

/-- The first-bit decision law of a `UniformOracleCircuitFamily` on zero quantum input against the
all-zero XOR oracle equals the lowered `{H, NOT, CNOT, Toffoli}` measurement law at
`lowerOracleOutOff`. -/
theorem zeroOracleHeadBit_eq_lowerOracle (F : UniformOracleCircuitFamily) (κ : ℕ) (x : List Bool) :
    let d := F.description κ x.length
    (F.output κ x (fun _ _ => false) (ket fun _ => false) (norm_ket _)).map
        (fun output => output.headD false) =
      (Circuit.measure (Circuit.ofCodes (d.width + 1) (lowerOracleGates d))
          (inputState (d.width + 1) (encProd encUnary encBits (κ, x)))).map
        (fun y => y ⟨lowerOracleOutOff d, lowerOracleOutOff_lt d⟩) := by
  intro d
  apply Cslib.Probability.PMF.ext_bool
  rw [UniformOracleCircuitFamily.output_ket, measureOut, PMF.map_comp]
  change (measureOut _ _ _ true) = _
  rw [measureOut_eq_ofReal_measureProb, PMF.map_apply, tsum_fintype]
  dsimp only [Function.comp_apply]
  rw [measureProb_lowerOracle_eq F κ x, measureProb,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Circuit.measure_apply, eq_comm (a := true)]
  rfl

/-- Exact dyadic `ProbComp Bool` realization of any `UniformOracleCircuitFamily` first-bit decision
law against the all-zero XOR oracle. -/
theorem exists_probComp_eval_eq_zeroOracleHeadBit (F : UniformOracleCircuitFamily) :
    ∃ D : ℕ → List Bool → ProbComp Bool,
      ∀ κ word, ProbComp.eval (D κ word) =
        (F.output κ word (fun _ _ => false) (ket fun _ => false) (norm_ket _)).map
          (fun output => output.headD false) := by
  refine ⟨fun κ word =>
      let d := F.description κ word.length
      (fun bits => bits.getD (lowerOracleOutOff d) false) <$>
        Cslib.Complexity.QuantumContraction.sampleOutput (lowerOracleGates d)
          (List.ofFn (inputState (d.width + 1) (encProd encUnary encBits (κ, word)))),
    fun κ word => ?_⟩
  set d := F.description κ word.length
  let x := inputState (d.width + 1) (encProd encUnary encBits (κ, word))
  have hgs : ∀ g ∈ lowerOracleGates d, g.WellFormed (List.ofFn x).length := by
    simpa only [List.length_ofFn] using wellFormed_lowerOracleGates (F.wellFormed κ word.length)
  have hrew : ∀ (n : ℕ), n = d.width + 1 →
      (Circuit.measure (Circuit.ofCodes n (lowerOracleGates d))
        (inputState n (List.ofFn x))).map List.ofFn =
      (Circuit.measure (Circuit.ofCodes (d.width + 1) (lowerOracleGates d)) x).map List.ofFn := by
    rintro _ rfl
    congr 2
    funext i
    rw [inputState, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  rw [ProbComp.eval_map, Cslib.Complexity.QuantumContraction.eval_sampleOutput hgs,
    hrew _ List.length_ofFn, PMF.map_comp, zeroOracleHeadBit_eq_lowerOracle F κ word]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  have hlt : lowerOracleOutOff (F.description κ word.length) < (List.ofFn y).length := by
    simpa only [List.length_ofFn] using lowerOracleOutOff_lt d
  dsimp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_ofFn]

end Cslib.Quantum
