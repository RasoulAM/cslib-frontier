/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.MCSP.Multi
import CslibFrontier.Computability.MCSP.Multi.NP
import CslibFrontier.Computability.MCSP.MultiNPHard.Reduction
import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Computability.MCSP.MultiNPHard.WindowCount
import Mathlib.Tactic.FinCases

/-! # Multi-MCSP, Set-Cover reduction, and window template tests -/

namespace CslibFrontierTests.MultiMCSP

open Cslib Cslib.Circuits Cslib.MultiMCSP Turing.MultiTapeTM

/-! ### Table bits and the encoding -/

/-- Two components on one input, with threshold `1`. -/
def twoInst : MultiMCSP.Instance := ⟨1, 2, 1, ![![false, true], ![true, false]]⟩

/-- The table bits list component `0`, then component `1`. -/
example : twoInst.tableBits = [false, true, true, false] := by decide

/-- The encoding is `n`, `m` and `s` in unary, each framed, then the table bits. -/
example : encInstance twoInst =
    delimit [true] ++ (delimit [true, true] ++ (delimit [true] ++ [false, true, true, false])) := by
  decide

/-- Its length is `2n + 2m + 2s + 3 + m · 2^n = 2 + 4 + 2 + 3 + 4`. -/
example : (encInstance twoInst).length = 15 := by
  rw [length_encInstance]
  rfl

example : twoInst.Positive := by decide

/-! ### Membership -/

/-- The projection `y ↦ y₀` on one input, as one component, with threshold `0`. -/
def projInst : MultiMCSP.Instance := ⟨1, 1, 0, fun _ => MCSP.truthTable 1 fun y => y 0⟩

/-- An input wire computes the projection without gates, over every basis. -/
example {σ : Signature} (I : Interpretation σ Bool) : projInst ∈ MultiMCSP I := by
  rw [mem_iff_exists_program_wires]
  exact ⟨0, .empty, le_rfl, fun _ => ⟨.input (0 : Fin 1),
    funext fun y => (congrFun ((MCSP.truthTable 1).symm_apply_apply fun y => y 0) y).symm⟩⟩

/-- Threshold `0` is not positive: `projInst` lies outside Definition 1 proper. -/
example : ¬ projInst.Positive := by decide

/-- Negation on one input, as one component, with threshold `s`. -/
def notInst (s : ℕ) : MultiMCSP.Instance := ⟨1, 1, s, fun _ => MCSP.truthTable 1 fun y => !y 0⟩

/-- Negation needs a gate over every basis: without gates every wire is an input. -/
theorem notInst_zero_not_mem {σ : Signature} (I : Interpretation σ Bool) :
    notInst 0 ∉ MultiMCSP I := by
  rw [mem_iff_exists_program_wires]
  rintro ⟨g, p, hg, hw⟩
  obtain rfl : g = 0 := Nat.le_zero.1 hg
  obtain ⟨w, hw⟩ := hw (0 : Fin 1)
  cases w with
  | gate i => exact i.elim0
  | input j =>
    rw [Program.wireFunction_input] at hw
    have h := congrFun hw fun _ => false
    simp [notInst] at h

/-- The one-gate negation circuit over the constant-free basis. -/
def notCircuit : Circuit Boolean.DeMorgan.signature 1 1 :=
  ⟨Program.empty.gate ⟨.not, ![Wire.input 0]⟩, fun _ => Wire.gate 0⟩

theorem notCircuit_computes :
    notCircuit.Computes Boolean.DeMorgan.interpretation (notInst 1).function := by
  intro x
  funext i
  change _ = (MCSP.truthTable 1).symm (MCSP.truthTable 1 fun y => !y 0) x
  rw [Equiv.symm_apply_apply]
  exact Program.eval_gate_last Program.empty _ _ x

/-- One gate suffices for negation over every De Morgan basis, through its NOT gate. -/
example {σ : Signature} (I : Interpretation σ Bool) [Boolean.DeMorganBasis I] :
    notInst 1 ∈ MultiMCSP I :=
  mem_iff_exists_circuit.2
    ⟨notCircuit.mapOp (Boolean.DeMorganBasis.hom (I := I)), notCircuit_computes.mapOp, le_rfl⟩

/-! ### Constants and the two bases -/

/-- The constant `true` on zero inputs, as one component, with threshold `s`. -/
def constInst (s : ℕ) : MultiMCSP.Instance := ⟨0, 1, s, fun _ _ => true⟩

/-- Without constants and without inputs nothing is computable, at any threshold. -/
theorem constInst_not_mem (s : ℕ) : constInst s ∉ MultiMCSP Boolean.DeMorgan.interpretation := by
  intro h
  have htop : ecomplexity Boolean.DeMorgan.interpretation (constInst s).function = ⊤ :=
    Boolean.DeMorgan.ecomplexity_eq_top (m := 1) Nat.one_pos _
  have h' := mem_iff.1 h
  rw [htop] at h'
  exact absurd h' (by simp [constInst])

/-- With constants, one constant gate computes it. -/
example : constInst 1 ∈ MultiMCSP Boolean.interpretation :=
  mem_iff_exists_circuit.2
    ⟨⟨Program.empty.gate ⟨.const true, ![]⟩, fun _ => Wire.gate 0⟩, fun _ => funext fun _ => rfl,
      le_rfl⟩

/-- The constant-free basis is not complete. -/
example : ¬ Boolean.DeMorgan.interpretation.IsComplete := Boolean.DeMorgan.not_isComplete

/-! ### One output -/

/-- A single-output MCSP instance read through `ofMCSP`: the projection is in MCSP. -/
example : (⟨1, MCSP.truthTable 1 fun y => y 0, 0⟩ : MCSP.Instance) ∈ MCSP := by
  refine ofMCSP_mem_iff.1 (mem_iff_exists_program_wires.2 ?_)
  exact ⟨0, .empty, le_rfl, fun _ => ⟨.input (0 : Fin 1),
    funext fun y => (congrFun ((MCSP.truthTable 1).symm_apply_apply fun y => y 0) y).symm⟩⟩

/-! ### Membership in NP -/

/-- Multi-output MCSP over the constant-free basis of Definition 1 is in `NP`. -/
example : MultiMCSP Boolean.DeMorgan.interpretation ∈ Complexity.NP encInstance := mem_NP

/-- So is the library variant over cslib's basis with constants. -/
example : MultiMCSP Boolean.interpretation ∈ Complexity.NP encInstance := mem_NP_boolean

/-- With components, the verifier enumerates all `2 ^ n` inputs; with none, only the empty one. -/
example : testArity 3 2 = 3 := testArity_of_pos (by decide)

example : testArity 3 0 = 0 := testArity_zero 3

/-- The certificate of the one-gate negation circuit, at threshold `1`, has
`certLength 1 1 + 1 · (1 + 1) = 10 + 2` bits. -/
example : (multiCertificate 1 (notCircuit.mapOp Boolean.DeMorgan.toBoolean)).length = 12 :=
  (length_multiCertificate _ (by simp [notCircuit])).trans rfl

/-- The constant-free verifier accepts that certificate, with any padding. -/
example (extra : List Bool) :
    verifier (notInst 1, multiCertificate 1 (notCircuit.mapOp Boolean.DeMorgan.toBoolean) ++
      extra) = true :=
  verifier_multiCertificate_append notCircuit_computes (by simp [notCircuit, notInst]) extra

/-- The verifier over cslib's basis accepts it too. -/
example (extra : List Bool) :
    booleanVerifier (notInst 1,
      multiCertificate 1 (notCircuit.mapOp Boolean.DeMorgan.toBoolean) ++ extra) = true :=
  booleanVerifier_multiCertificate_append notCircuit_computes.mapOp
    (by simp [notCircuit, notInst]) extra

/-- No certificate makes the verifier accept negation with no gate. -/
example (w : List Bool) : booleanVerifier (notInst 0, w) = false := by
  by_contra h
  obtain ⟨c, hc, hs, -⟩ := exists_circuit_of_booleanVerifier (Bool.not_eq_false _ ▸ h)
  exact notInst_zero_not_mem _ (mem_iff_exists_circuit.2 ⟨c, hc, hs⟩)

/-- No certificate makes the constant-free verifier accept a constant, whatever the threshold. -/
example (s : ℕ) (w : List Bool) : verifier (constInst s, w) = false := by
  by_contra h
  exact constInst_not_mem s (mem_iff_exists_circuit.2
    (exists_circuit_of_verifier (Bool.not_eq_false _ ▸ h)))

/-- `accepts` rejects an empty output-wire list when `m > 0`. -/
example : accepts 1 2 [true, true, true, true] [] [] = false := by decide

/-- `accepts` rejects a truncated output-wire list even when the leading component matches. -/
example : accepts 1 2 [false, true, true, true] [] [0] = false := by decide

/-- `accepts` rejects an oversized output-wire list even when all `m` components match. -/
example : accepts 1 2 [false, true, false, true] [] [0, 0, 0] = false := by decide

/-- `accepts` rejects non-empty output wires when `m = 0`. -/
example : accepts 1 0 [] [] [0] = false := by decide

/-- `accepts` accepts a valid output-wire list of exact length `m = 2`. -/
example : accepts 1 2 [false, true, false, true] [] [0, 0] = true := by decide

/-- `accepts` accepts a valid two-output circuit with one negation gate. -/
example : accepts 1 2 twoInst.tableBits [(.not, [0])] [0, 1] = true := by decide

end CslibFrontierTests.MultiMCSP

namespace CslibFrontierTests.MultiMCSPReduction

open Cslib Cslib.Circuits Cslib.Complexity Cslib.MultiMCSP Cslib.MultiMCSP.Reduction Finset

/-! ### Parameters -/

/-- The sets `{0}` and `{1}` on the ground list `[0, 1]`. -/
private def S₀ : SetSystem := ⟨[0, 1], [[0], [1]]⟩

example : bound S₀ = 8 := by decide

example : arity S₀ = 24 := by
  rw [arity, show bound S₀ = 2 ^ 3 by decide, Nat.size_pow]

/-! ### Positions -/

/-- The ground list `[5, 5, 7]` repeats `5`; the sets are `{5}` and `{7, 9}`. -/
private def S₁ : SetSystem := ⟨[5, 5, 7], [[5], [7, 9]]⟩

/-- Set `0` holds the positions `0` and `1` of the repeated element `5`. -/
example : residues S₁ ⟨0, by decide⟩ = {0, 1} := by decide

/-- Set `1` holds the position of `7`; its element `9` is not in the ground list and is ignored. -/
example : residues S₁ ⟨1, by decide⟩ = {2} := by decide

/-- Both sets cover the positions, hence cover `S₁`. -/
example : S₁.IsCover univ :=
  (forall_residues_iff S₁ univ).mp (by decide)

/-- Set `1` alone misses position `0`, so it does not cover `S₁`. -/
example : ¬ S₁.IsCover {⟨1, by decide⟩} := by
  rw [← forall_residues_iff]
  decide

/-! ### The empty ground list -/

example (k : ℕ) (r : List Bool) : reduce (⟨⟨[], [[0]]⟩, k⟩, r) = fallback :=
  reduce_of_ground_eq_nil rfl r

example : fallback.Positive := reduce_positive (⟨⟨[], []⟩, 0⟩, [])

/-! ### Completeness -/

private theorem S₀_yes : (⟨S₀, 2⟩ : SetCoverInstance) ∈ (GapSetCover 3).yes := by
  have hC : S₀.IsCover univ := (forall_residues_iff S₀ univ).mp (by decide)
  have hopt := SetSystem.optCoverSize_le hC
  simp only [card_univ, Fintype.card_fin] at hopt
  exact mem_yes_iff.mpr ⟨⟨univ, hC⟩, hopt⟩

example (r : List Bool) : reduce (⟨S₀, 2⟩, r) ∈ MultiMCSP Boolean.DeMorgan.interpretation :=
  reduce_mem_of_yes S₀_yes r

example (r : List Bool) : reduce (⟨S₀, 2⟩, r) ∈ MultiMCSP Boolean.interpretation :=
  reduce_mem_of_yes S₀_yes r

/-! ### Soundness -/

/-- The singletons `{0}, {1}, {2}` on the ground list `[0, 1, 2]`. -/
private def S₂ : SetSystem := ⟨[0, 1, 2], [[0], [1], [2]]⟩

private theorem S₂_no : (⟨S₂, 1⟩ : SetCoverInstance) ∈ (GapSetCover 3).no := by
  have hC : S₂.IsCover univ := (forall_residues_iff S₂ univ).mp (by decide)
  have hcov : S₂.Coverable := ⟨univ, hC⟩
  -- Every cover uses all three sets.
  have hopt : 3 ≤ S₂.optCoverSize := (SetSystem.le_optCoverSize_iff hcov).mpr fun C hC => by
    rw [← forall_residues_iff] at hC
    revert C
    decide
  exact mem_no_iff.mpr ⟨hcov, hopt, Nat.one_pos⟩

open scoped Classical in
example : 3 * #{T : Fin (2 ^ arity S₂) → Bool |
    ofTable S₂ 1 T ∈ MultiMCSP Boolean.DeMorgan.interpretation} ≤ 2 ^ 2 ^ arity S₂ :=
  three_mul_card_ofTable_mem_le S₂_no

end CslibFrontierTests.MultiMCSPReduction

namespace CslibFrontierTests.MultiMCSPWindow

open Cslib Cslib.Circuits Cslib.MultiMCSP.Window Finset

/-! ### Layout -/

example : gateCount 2 1 = 15 := by
  rw [gateCount_eq]
  norm_num

example : (Gate.equivFin 2 1 (.window 0 3) : ℕ) = 14 := by
  rw [Gate.val_equivFin_window]
  rfl

example : (Gate.equivFin 2 1 (.grid 1 1) : ℕ) = 6 := by
  rw [Gate.val_equivFin_grid]
  rfl

/-! ### Gate values -/

/-- Two windows on four inputs: the even inputs and the odd inputs. -/
private def A : Fin 2 → Finset (Fin (2 ^ 2)) := ![{0, 2}, {1, 3}]

/-- The table accepting the inputs `1` and `2`. -/
private def T : Fin (2 ^ 2) → Bool := ![false, true, true, false]

/-- The prefix conjunction `grid 2 1` recognizes the input `2 = 0b10`, read least significant bit
first. -/
example : value A T (.grid 2 1) ![false, true] = true := by
  rw [value_grid]
  decide

example : value A T (.grid 2 1) ![true, true] = false := by
  rw [value_grid]
  decide

/-- The input `2` is in window `0`, at most `3` and accepted by `T`. -/
example : value A T (.window 0 3) ((BitString.equivFin 2).symm 2) = true := by
  rw [value_window, Equiv.apply_symm_apply]
  decide

/-- The input `2` is not at most `1`. -/
example : value A T (.window 0 1) ((BitString.equivFin 2).symm 2) = false := by
  rw [value_window, Equiv.apply_symm_apply]
  decide

/-- The input `1` is accepted by `T` but lies outside window `0`. -/
example : value A T (.window 0 (lastIdx 2)) ((BitString.equivFin 2).symm 1) = false := by
  rw [value_window_last, Equiv.apply_symm_apply]
  decide

/-! ### Locality -/

/-- Flipping `T` at the odd inputs does not change the gates of the even window. -/
example (κ : Gate 2 2) (hκ : κ.set = some 0) :
    value A T κ = value A ![false, false, true, true] κ := by
  refine value_congr A κ fun i hi y hy => ?_
  rw [hκ, Option.some_inj] at hi
  subst hi
  revert y
  decide

/-! ### Exact cost and completeness -/

/-- The two windows cover the four inputs, so `T` costs one OR gate beyond the template. -/
example : ecomplexity Boolean.interpretation
      (fun x => Fin.append (template A T x) (single (tableFun T) x)) ≤
      ((#(nonInputComponents (template A T)) + 1 : ℕ) : ℕ∞) :=
  ecomplexity_append_le A T univ (by decide)

/-! ### Both directions for lifted windows -/

/-- The set system `{{0}, {1}}` on the residues modulo two. -/
private def S : Fin 2 → Finset ℕ := ![{0}, {1}]

example : lift 2 2 (S 0) = {0, 2} := by
  decide

/-- Completeness: both sets cover the residues, so every table costs at most the count plus one. -/
example (T : Fin (2 ^ 6) → Bool) :
    ecomplexity Boolean.DeMorgan.interpretation
      (fun x => Fin.append (template (fun i => lift 6 2 (S i)) T x) (single (tableFun T) x)) ≤
      ((#(nonInputComponents (template (fun i => lift 6 2 (S i)) T)) + 1 : ℕ) : ℕ∞) :=
  ecomplexity_append_le _ T univ (lift_cover (by norm_num) S univ (by decide))

/-- Soundness: no single set covers the residues, so at most a third of the tables cost at most
the count plus zero. -/
example : 3 * #{T : Fin (2 ^ 6) → Bool |
      ecomplexity Boolean.DeMorgan.interpretation
        (fun x => Fin.append (template (fun i => lift 6 2 (S i)) T x) (single (tableFun T) x)) ≤
        ((#(nonInputComponents (template (fun i => lift 6 2 (S i)) T)) + 0 : ℕ) : ℕ∞)} ≤
      2 ^ (2 ^ 6) := by
  classical
  convert three_mul_card_cheap_lift_le (I := Boolean.DeMorgan.interpretation) (p := 6) (N := 2)
    (by norm_num) S 0 (fun B hB => ?_) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- A set of at most one of the two sets misses some residue.
  rcases card_le_one_iff_subset_singleton.mp hB with ⟨i, hi⟩
  refine ⟨1 - (i : ℕ), by omega, fun j hj => ?_⟩
  rw [mem_singleton.mp (hi hj)]
  fin_cases i <;> decide

/-- The singletons `{0}, {1}, {2}` on the residues modulo three. -/
private def S₃ : Fin 3 → Finset ℕ := ![{0}, {1}, {2}]

/-- Soundness at `ℓ = 1`: no two singletons cover the three residues, so at most a third of the
tables cost at most the count plus one. -/
example : 3 * #{T : Fin (2 ^ 9) → Bool |
      ecomplexity Boolean.DeMorgan.interpretation
        (fun x => Fin.append (template (fun i => lift 9 3 (S₃ i)) T x) (single (tableFun T) x)) ≤
        ((#(nonInputComponents (template (fun i => lift 9 3 (S₃ i)) T)) + 1 : ℕ) : ℕ∞)} ≤
      2 ^ (2 ^ 9) :=
  three_mul_card_cheap_lift_le (I := Boolean.DeMorgan.interpretation) (by norm_num) S₃ 1
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CslibFrontierTests.MultiMCSPWindow
