/-
Copyright (c) 2026 Samuel Schlesinger, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Copying computational-basis labels

The CNOT block-copy circuit XORs one block into another. When the destination is fresh and left
untouched, it records a basis label: distinct labels give disjoint final measurement outcomes.
Thus `Circuit.measureProb_copyBasisWitness` evaluates the copied circuit's acceptance as a
mixture, and `basisMixture_bounds` transfers bounds on basis witnesses to unit witnesses.
-/

public section

namespace Cslib.Quantum

open Finset GateCode Turing.MultiTapeTM

/-- A `k`-qubit CNOT block copy XORing wires `src .. src + k - 1` into `dst .. dst + k - 1`. -/
@[expose] def copyBlockCodes (src dst k : ℕ) : List GateCode :=
  (List.range k).map fun j => ⟨false, dst + j, [src + j]⟩

/-- Gate count of `copyBlockCodes`. -/
@[simp, scoped grind =] theorem length_copyBlockCodes (src dst k : ℕ) :
    (copyBlockCodes src dst k).length = k := by
  simp [copyBlockCodes]

/-- `copyBlockCodes` is a well-formed classical circuit on disjoint wire blocks below `W`. -/
theorem isClassical_copyBlockCodes {src dst k W : ℕ}
    (hsrc : src + k ≤ W) (hdst : dst + k ≤ W) (hdisj : dst + k ≤ src ∨ src + k ≤ dst) :
    IsClassical W (copyBlockCodes src dst k) :=
  isClassical_cnotCopy (fun j => dst + j) (fun j => src + j)
    (fun _ hj => by omega) (fun _ hj => by omega) (fun _ hj => by omega)

/-- Bitwise action of `copyBlockCodes`: wires `dst + j` (`j < k`) receive `dst + j ⊕ src + j`,
and all other wires are unchanged. -/
theorem readBit_classicalRun_copyBlockCodes {src dst k W : ℕ}
    (hdst : dst + k ≤ W) (hdisj : dst + k ≤ src ∨ src + k ≤ dst) (X : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyBlockCodes src dst k) X) p =
      if dst ≤ p ∧ p < dst + k then readBit X p ^^ readBit X (src + (p - dst))
      else readBit X p := by
  unfold copyBlockCodes
  obtain ⟨h1, h2⟩ := readBit_classicalRun_cnotCopy (m := W) (k := k)
    (fun j => dst + j) (fun j => src + j) (fun _ hj => by omega)
    (fun _ _ _ _ h => by omega) (fun _ hi _ hj => by omega) X
  split_ifs with hp
  · have := h1 (p - dst) (by omega)
    simpa only [Nat.add_sub_cancel' hp.1] using this
  · exact h2 p fun j hj => by omega

/-- Polynomial-time generation of `copyBlockCodes`. -/
@[fun_prop]
theorem computableInPolyTime_copyBlockCodes {γ : Type} {enc : γ ↪ List Bool}
    {src dst k : γ → ℕ} (hsrc : ComputableInPolyTime src enc encUnary)
    (hdst : ComputableInPolyTime dst enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun c => copyBlockCodes (src c) (dst c) (k c))
      enc (encList encGateCode) := by
  polytime [copyBlockCodes]

private theorem copyWitnessBasis_spec {W w : ℕ} (x : List Bool) (hw : x.length + w ≤ W)
    (z : Fin w → Bool) :
    let X := classicalRun (copyBlockCodes x.length W w)
      (glue (blockEmb x.length (hw.trans (Nat.le_add_right W w))) z (inputState (W + w) x))
    (X ∘ Fin.castLEEmb (Nat.le_add_right W w) = inputState W (x ++ List.ofFn z)) ∧
      ∀ j : Fin w, X (blockEmb W le_rfl j) = z j := by
  let N := W + w
  have hW : W ≤ N := Nat.le_add_right W w
  let witness : Fin w ↪ Fin N := blockEmb x.length (hw.trans hW)
  let label : Fin w ↪ Fin N := blockEmb W le_rfl
  let X := classicalRun (copyBlockCodes x.length W w) (glue witness z (inputState N x))
  constructor
  · funext j
    have hj := j.isLt
    change X (Fin.castLEEmb hW j) = _
    rw [← readBit_fin X (Fin.castLEEmb hW j)]
    change readBit (classicalRun (copyBlockCodes x.length W w) (glue witness z (inputState N x)))
      (j : ℕ) = _
    rw [readBit_classicalRun_copyBlockCodes (show W + w ≤ N from le_rfl) (Or.inr hw),
      ite_eq_right (by omega), glue_blockEmb_inputState _ _ rfl,
      readBit_of_lt _ (hj.trans_le hW)]
    rfl
  · intro j
    have hj := j.isLt
    have hdisj (i : Fin w) : witness i ≠ label j := by
      intro hi
      have hv := congrArg Fin.val hi
      simp only [witness, label, blockEmb_apply_val] at hv
      have := i.isLt
      omega
    change X (label j) = _
    rw [← readBit_fin X (label j)]
    change readBit (classicalRun (copyBlockCodes x.length W w) (glue witness z (inputState N x)))
      ((j : ℕ) + W) = _
    rw [readBit_classicalRun_copyBlockCodes (show W + w ≤ N from le_rfl) (Or.inr hw),
      ite_eq_left (by omega), show x.length + ((j : ℕ) + W - W) = (j : ℕ) + x.length by omega]
    change (readBit _ (label j).val ^^ readBit _ (witness j).val) = _
    rw [readBit_fin, readBit_fin, glue_of_not _ _ _ hdisj, glue_apply_emb]
    have hz : inputState N x (label j) = false :=
      List.getD_eq_default _ _ (by simp only [label, blockEmb_apply_val]; omega)
    rw [hz, Bool.false_xor]

/-- Copy the witness's basis label into fresh wires, then run `C` only on the original register.
Measuring qubit zero gives the mixture of the original circuit's basis-witness probabilities.
At width zero there is no accepting outcome, so both sides are zero. -/
theorem Circuit.measureProb_copyBasisWitness {W w : ℕ} (C : Circuit W) (x : List Bool)
    (hw : x.length + w ≤ W) (ψ : Qubits w) :
    measureProb
      (Circuit.eval
        (Circuit.ofCodes (W + w) (copyBlockCodes x.length W w) ++
          C.mapWires (Fin.castLEEmb (Nat.le_add_right W w)))
        (embedState (blockEmb x.length (hw.trans (Nat.le_add_right W w))) (inputState (W + w) x) ψ))
      (accepting (W + w)) =
      ∑ z, ‖ψ.ofLp z‖ ^ 2 *
        measureProb (C.eval (embedState (blockEmb x.length hw) (inputState W x) (ket z)))
          (accepting W) := by
  classical
  by_cases hW0 : W = 0
  · have hw0 : w = 0 := by omega
    subst W
    subst w
    have hempty : accepting 0 = ∅ := by
      ext y
      simp [accepting, onesAt]
    change measureProb _ (accepting 0) = _
    simp only [hempty, measureProb, sum_empty, mul_zero, sum_const_zero]
  have hpos : 0 < W := Nat.pos_of_ne_zero hW0
  let N := W + w
  have hW : W ≤ N := Nat.le_add_right W w
  let witness : Fin w ↪ Fin N := blockEmb x.length (hw.trans hW)
  let active : Fin W ↪ Fin N := Fin.castLEEmb hW
  let label : Fin w ↪ Fin N := blockEmb W le_rfl
  let X (z : Fin w → Bool) :=
    classicalRun (copyBlockCodes x.length W w) (glue witness z (inputState N x))
  let branch (z : Fin w → Bool) :=
    C.eval (embedState (blockEmb x.length hw) (inputState W x) (ket z))
  have hdistinct (z z' : Fin w → Bool) (h : AgreeOff active (X z) (X z')) : z = z' := by
    funext j
    rw [← (copyWitnessBasis_spec x hw z).2 j, ← (copyWitnessBasis_spec x hw z').2 j]
    exact h (label j) fun i hi => by
      have hv := congrArg Fin.val hi
      simp only [active, label, Fin.castLEEmb_apply, Fin.val_castLE, blockEmb_apply_val] at hv
      have := i.isLt
      omega
  have hprefix (z : Fin w → Bool) :
      (Circuit.ofCodes N (copyBlockCodes x.length W w)).eval
          (ket (glue witness z (inputState N x))) = ket (X z) :=
    Circuit.eval_ofCodes_ket (isClassical_copyBlockCodes (hw.trans hW) le_rfl (Or.inr hw)) _
  have hbranch (z : Fin w → Bool) :
      (C.mapWires active).eval (ket (X z)) = embedState active (X z) (branch z) := by
    conv_lhs => rw [← glue_self active (X z), ← embedState_ket]
    rw [Circuit.eval_mapWires_embedState]
    dsimp only [branch]
    rw [(copyWitnessBasis_spec x hw z).1, embedState_ket, glue_blockEmb_inputState _ _ rfl]
  change measureProb (Circuit.eval (Circuit.ofCodes N (copyBlockCodes x.length W w) ++
    C.mapWires active) (embedState witness (inputState N x) ψ)) (accepting N) =
    ∑ z, ‖ψ.ofLp z‖ ^ 2 * measureProb (branch z) (accepting W)
  rw [Circuit.eval_append, embedState_eq_sum, map_sum, map_sum]
  simp only [map_smul, hprefix, hbranch, measureProb_sum_embedState active X hdistinct,
    measureProb_embedState_accepting hpos (hpos.trans_le hW) active rfl]

private example (ψ : Qubits 0) :
    measureProb
      ((Circuit.ofCodes 0 (copyBlockCodes 0 0 0)).eval
        (embedState (blockEmb 0 le_rfl) (inputState 0 []) ψ))
      (accepting 0) = 0 := by
  have h := Circuit.measureProb_copyBasisWitness (w := 0) ([] : Circuit 0) [] (by decide) ψ
  simp only [Circuit.mapWires_nil, List.append_nil] at h
  exact h.trans (by simp [accepting, onesAt, measureProb])

/-- A squared-amplitude mixture preserves completeness on basis witnesses and soundness on all
unit witnesses. The size equality allows the mixture to use a register whose width is presented
differently from the width of the basis proofs. -/
theorem basisMixture_bounds {w w' : ℕ} (h : w' = w)
    {p : Qubits w → ℝ} {q : Qubits w' → ℝ} {c s : ℝ} {P : Prop}
    (hmix : ∀ ψ, q ψ = ∑ z : Fin w → Bool, ‖ψ.ofLp (z ∘ Fin.cast h)‖ ^ 2 * p (ket z))
    (hp : (P → ∃ z : Fin w → Bool, c ≤ p (ket z)) ∧
      (¬P → ∀ z : Fin w → Bool, p (ket z) ≤ s)) :
    (P → ∃ ψ : Qubits w', ‖ψ‖ = 1 ∧ c ≤ q ψ) ∧
      (¬P → ∀ ψ : Qubits w', ‖ψ‖ = 1 → q ψ ≤ s) := by
  subst w'
  change (∀ ψ, q ψ = ∑ z, ‖ψ.ofLp z‖ ^ 2 * p (ket z)) at hmix
  refine ⟨fun hP => ?_, fun hP ψ hψ => ?_⟩
  · obtain ⟨z, hz⟩ := hp.1 hP
    refine ⟨ket z, norm_ket _, ?_⟩
    rw [hmix, sum_eq_single z (fun y _ hne => by simp [hne]) (by simp)]
    simpa using hz
  · rw [hmix]
    calc
      _ ≤ ∑ z, ‖ψ.ofLp z‖ ^ 2 * s :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hp.2 hP z) (sq_nonneg _)
      _ = s := by rw [← sum_mul, ← EuclideanSpace.norm_sq_eq, hψ, one_pow, one_mul]

end Cslib.Quantum
