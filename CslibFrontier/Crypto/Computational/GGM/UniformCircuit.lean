/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Crypto.Computational.GGM.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NC0
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform polynomial-time GGM expansion circuits

Compiles the length-doubling generator `G.doublingGen κ₂` of any `PRG.NC0PRGFamily` and
multi-query evaluations of the Goldreich-Goldwasser-Micali tree (`GGM.evalBits`) into uniform
polynomial-time De Morgan circuits (`doublingCirc`, `ggmExpandCircuit`) over
`Cslib.Circuits.Boolean.signature`. Query indices are encoded into `BitString depth` via
`BitString.equivFin` (`queryBits`).

## Main definitions

* `Cslib.Crypto.GGM.queryBits`: canonical little-endian `BitString depth` encoding of a query
  index modulo `2 ^ depth` via `BitString.equivFin`.
* `Cslib.Crypto.GGM.doublingCirc`: uniform polynomial-size De Morgan circuit computing
  `G.doublingGen κ₂`.
* `Cslib.Crypto.GGM.ggmExpandCircuit`: uniform De Morgan circuit evaluating `Q` indexed queries of
  `GGM.evalBits (G.doublingGen κ₂)` from a single `κ₂`-bit seed.

## Main results

* `Cslib.Crypto.GGM.queryBits_injective`: distinct indices below `2 ^ depth` map to distinct
  `queryBits`.
* `Cslib.Crypto.GGM.eval_doublingCirc`, `exists_poly_size_doublingCirc`,
  `computableInPolyTime_code_doublingCirc`: exact evaluation, polynomial gate count, and uniform
  polynomial-time code generation for `doublingCirc`.
* `Cslib.Crypto.GGM.eval_ggmExpandCircuit`, `size_ggmExpandCircuit`,
  `computableInPolyTime_code_ggmExpandCircuit`: exact block evaluation, gate-count formula, and
  uniform polynomial-time code generation for `ggmExpandCircuit`.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986], Sec. 3.2.
* Builds on existing `cslib-frontier` modules (https://github.com/cslib-community/cslib-frontier,
  Apache-2.0, commit `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth), and `CslibFrontier/Foundations/Data/BitString/Binary.lean`
  (Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.Crypto.GGM

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto
open Turing Turing.MultiTapeTM

/-! ### Canonical little-endian query index bits via `BitString.equivFin` -/

/-- Canonical little-endian `BitString depth` representation of `q % 2 ^ depth` via
`BitString.equivFin`. -/
@[expose] def queryBits (depth q : ℕ) : BitString depth :=
  (BitString.equivFin depth).symm ⟨q % 2 ^ depth, Nat.mod_lt _ (Nat.two_pow_pos depth)⟩

/-- Distinct indices below `2 ^ depth` yield distinct `queryBits`. -/
theorem queryBits_injective {depth q₁ q₂ : ℕ} (h₁ : q₁ < 2 ^ depth) (h₂ : q₂ < 2 ^ depth)
    (heq : queryBits depth q₁ = queryBits depth q₂) : q₁ = q₂ := by
  have hfin := congrArg Fin.val ((BitString.equivFin depth).symm.injective heq)
  simpa only [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using hfin

private theorem queryBits_apply (depth q : ℕ) (i : Fin depth) :
    queryBits depth q i = (((q / 2 ^ i.val) % 2) == 1) := by
  rw [queryBits, BitString.equivFin_symm_apply, Fin.val_mk, Nat.testBit_mod_two_pow,
    decide_eq_true i.isLt, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  cases Nat.mod_two_eq_zero_or_one (q / 2 ^ i.val) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem tail_queryBits (depth q : ℕ) :
    Fin.tail (queryBits (depth + 1) q) = queryBits depth (q / 2) := funext fun i => by
  simp only [Fin.tail, queryBits_apply, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul,
    Nat.mul_comm 2]

/-! ### Uniform circuit compilation of `G.doublingGen` -/

private structure DoublingBitInput where
  idx : ℕ
  seed : List Bool
  hidx : idx < 2 * seed.length

private def encDoublingBitInput : DoublingBitInput ↪ List Bool :=
  ⟨fun q => (List.replicate q.idx true ++ List.replicate (2 * q.seed.length - q.idx) false) ++
      q.seed, by
    rintro ⟨i₁, s₁, h₁⟩ ⟨i₂, s₂, h₂⟩ h
    have hslen : s₁.length = s₂.length := by
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_replicate] at hl
      omega
    have hp (i : ℕ) (s : List Bool) (hi : i < 2 * s.length) :
        (List.replicate i true ++ List.replicate (2 * s.length - i) false).length =
          2 * s.length := by simp; omega
    have hs : s₁ = s₂ := by
      have hd := congrArg (List.drop (2 * s₁.length)) h
      rwa [List.drop_left' (hp i₁ s₁ h₁), List.drop_left' (hslen ▸ hp i₂ s₂ h₂)] at hd
    have hi : i₁ = i₂ := by
      have ht := congrArg (fun l => (l.take (2 * s₁.length)).count true) h
      rw [List.take_left' (hp i₁ s₁ h₁), List.take_left' (hslen ▸ hp i₂ s₂ h₂)] at ht
      simpa [List.count_append, List.count_replicate] using ht
    subst hs hi; rfl⟩

private theorem encDoublingBitInput_apply (q : DoublingBitInput) :
    encDoublingBitInput q =
      (List.replicate q.idx true ++ List.replicate (2 * q.seed.length - q.idx) false) ++
        q.seed := rfl

open ComputableInPolyTime in
private theorem computableInPolyTime_evalDoublingBit (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun q : DoublingBitInput => (G.doublingWord q.seed).getD q.idx false)
      encDoublingBitInput encBool := by
  have hraw : ComputableInPolyTime (fun q : DoublingBitInput => encDoublingBitInput q)
      encDoublingBitInput encBits := (id' (encIn := encDoublingBitInput)).of_enc_eq fun _ => rfl
  have h2k : ComputableInPolyTime
      (fun q : DoublingBitInput => 2 * ((encDoublingBitInput q).length / 3))
      encDoublingBitInput encUnary := by
    have hdiv := (unary_div_const 3).comp (length_bits.comp hraw)
    polytime
  have hpre (q : DoublingBitInput) :
      (List.replicate q.idx true ++ List.replicate (2 * q.seed.length - q.idx) false).length =
        2 * q.seed.length ∧ 2 * ((encDoublingBitInput q).length / 3) = 2 * q.seed.length := by
    have := q.hidx
    simp only [encDoublingBitInput_apply, List.length_append, List.length_replicate]
    omega
  have hidx : ComputableInPolyTime (fun q : DoublingBitInput => q.idx)
      encDoublingBitInput encUnary :=
    (bitsCountWithInput (bitsTakeWithInput hraw h2k) (.const true)).of_enc_eq fun q => by
      congr 1
      rw [(hpre q).2, encDoublingBitInput_apply, List.take_left' (hpre q).1]
      simp [List.count_append, List.count_replicate]
  have hseed : ComputableInPolyTime (fun q : DoublingBitInput => q.seed)
      encDoublingBitInput encBits :=
    (bitsDropWithInput hraw h2k).of_enc_eq fun q => by
      congr 1
      rw [(hpre q).2, encDoublingBitInput_apply, List.drop_left' (hpre q).1]
  exact (bitsGetD false).comp ((G.computableInPolyTime_doublingWord.comp hseed).prod hidx)

private structure DoublingTM (G : PRG.NC0PRGFamily) where
  k : ℕ
  C : ℕ
  d : ℕ
  State : Type
  [fin : Fintype State]
  [dec : DecidableEq State]
  tm : MultiTapeTM k Bool State
  eval_eq : ∀ q : DoublingBitInput,
    (Tableau.circuit tm (encDoublingBitInput q).length
      (Cslib.Complexity.CircuitValue.timeBound C d (encDoublingBitInput q).length)).eval
      interpretation (fun i => (encDoublingBitInput q)[i]) 0 =
    (G.doublingWord q.seed).getD q.idx false
  code_poly : ComputableInPolyTime (fun w => (Tableau.circuit tm w
    (Cslib.Complexity.CircuitValue.timeBound C d w)).code) encUnary encCode
  size_poly : PolynomiallyBounded (fun w => (Tableau.circuit tm w
    (Cslib.Complexity.CircuitValue.timeBound C d w)).size)

private theorem exists_doublingTM (G : PRG.NC0PRGFamily) : Nonempty (DoublingTM G) := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := computableInPolyTime_evalDoublingBit G
  have := Fintype.ofFinite State; classical
  obtain ⟨C, d, hbd⟩ := polynomiallyBounded_iff_le.mp ht
  refine ⟨⟨k, C, d, State, tm,
    Cslib.Complexity.CircuitValue.eval_tableau_of_computesFun tm C d htm hbd,
    Cslib.Complexity.CircuitValue.computableInPolyTime_tableauCode tm C d, ?_⟩⟩
  have hsz (w : ℕ) : (Tableau.circuit tm w (Cslib.Complexity.CircuitValue.timeBound C d w)).size =
      Tableau.numGates k State (Cslib.Complexity.CircuitValue.timeBound C d w) := by
    rw [← Circuit.length_code_fst, Tableau.code_circuit, Tableau.gates, List.length_map,
      List.length_range]
  simpa only [hsz] using
    Cslib.Complexity.CircuitValue.polynomiallyBounded_numGates_timeBound (k := k) (State := State)
      C d

private def doublingBitSub (κ₂ j : ℕ) : Fin (3 * κ₂) → Fin κ₂ ⊕ Bool := fun i =>
  if i.val < 2 * κ₂ then .inr (decide (i.val < j))
  else .inl ⟨i.val - 2 * κ₂, by have := i.isLt; omega⟩

/-- Uniform De Morgan circuit evaluating `G.doublingGen κ₂ : BitString κ₂ → BitString (2 * κ₂)`. -/
noncomputable def doublingCirc (G : PRG.NC0PRGFamily) (κ₂ : ℕ) :
    Circuit signature κ₂ (2 * κ₂) :=
  let u := Classical.choice (exists_doublingTM G)
  letI := u.fin
  letI := u.dec
  let tab := Tableau.circuit u.tm (3 * κ₂)
    (Cslib.Complexity.CircuitValue.timeBound u.C u.d (3 * κ₂))
  Circuit.pi fun j : Fin (2 * κ₂) => tab.comp (substituteCircuit (doublingBitSub κ₂ j.val))

/-- Exact evaluation of `doublingCirc G κ₂`. -/
@[simp, scoped grind =]
theorem eval_doublingCirc (G : PRG.NC0PRGFamily) (κ₂ : ℕ) (seed : BitString κ₂) :
    (doublingCirc G κ₂).eval interpretation seed = G.doublingGen κ₂ seed := by
  let u := Classical.choice (exists_doublingTM G)
  let tab (w : ℕ) := @Tableau.circuit u.k u.State u.fin u.dec u.tm w
    (Cslib.Complexity.CircuitValue.timeBound u.C u.d w)
  funext j
  let q : DoublingBitInput := ⟨j.val, List.ofFn seed, by simp [j.isLt]⟩
  have hlen : (encDoublingBitInput q).length = 3 * κ₂ := by
    simp only [encDoublingBitInput_apply, q, List.length_append, List.length_replicate,
      List.length_ofFn]
    omega
  have hvec : (fun i : Fin (encDoublingBitInput q).length => (encDoublingBitInput q)[i]) =
      ((substituteCircuit (doublingBitSub κ₂ j.val)).eval interpretation seed) ∘ Fin.cast hlen :=
    funext fun i => by
      rw [Function.comp_apply, eval_substituteCircuit]
      simp only [substitute, doublingBitSub, Fin.val_cast]
      have hpre : (List.replicate j.val true ++
          List.replicate (2 * (List.ofFn seed).length - j.val) false).length = 2 * κ₂ := by
        simp only [List.length_append, List.length_replicate, List.length_ofFn]
        omega
      change ((List.replicate j.val true ++ List.replicate (2 * (List.ofFn seed).length - j.val)
        false) ++ List.ofFn seed)[i.val]'(by simpa [encDoublingBitInput_apply, q] using i.isLt) = _
      by_cases h1 : i.val < 2 * κ₂
      · simp only [h1, ↓reduceIte, Sum.elim_inr, id_eq]
        rw [List.getElem_append_left (by omega)]
        by_cases h2 : i.val < j.val
        · simp only [h2, decide_true]
          rw [List.getElem_append_left (by simp [h2])]
          simp
        · simp only [h2, decide_false]
          rw [List.getElem_append_right (by simp; omega)]
          simp
      · simp only [h1, ↓reduceIte, Sum.elim_inl]
        rw [List.getElem_append_right (by omega)]
        simp
  have htr {w₁ w₂ : ℕ} (hw : w₁ = w₂) (v : BitString w₂) :
      (tab w₂).eval interpretation v 0 = (tab w₁).eval interpretation (v ∘ Fin.cast hw) 0 := by
    subst hw
    rfl
  have hqLen : j.val < (G.doublingWord q.seed).length := by
    dsimp only [q]
    rw [← G.ofFn_doublingGen]
    simp [j.isLt]
  have hev : (doublingCirc G κ₂).eval interpretation seed j =
      (tab (encDoublingBitInput q).length).eval interpretation
        (fun i => (encDoublingBitInput q)[i]) 0 := by
    simp only [doublingCirc, Circuit.eval_pi, Circuit.eval_comp, hvec]
    exact htr hlen _
  rw [hev, u.eval_eq q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqLen,
    Option.getD_some]
  simp only [q, ← G.ofFn_doublingGen, List.getElem_ofFn]

/-- Polynomial gate-count bound for `doublingCirc G κ₂`. -/
theorem exists_poly_size_doublingCirc (G : PRG.NC0PRGFamily) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧ ∀ κ₂, (doublingCirc G κ₂).size ≤ p κ₂ := by
  let u := Classical.choice (exists_doublingTM G)
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp u.size_poly
  refine ⟨fun κ₂ => 2 * κ₂ * (2 + c * (3 * κ₂ + 1) ^ d), by fun_prop,
    fun _ _ _ => by dsimp only; gcongr, fun κ₂ => ?_⟩
  simp only [doublingCirc, Circuit.size_pi, Circuit.size_comp, size_substituteCircuit]
  exact (Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (hcd (3 * κ₂)) 2).trans (by simp)

open Circuit ComputableInPolyTime in
/-- Uniform polynomial-time code generation for `doublingCirc G`. -/
theorem computableInPolyTime_code_doublingCirc (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun κ₂ : ℕ => (doublingCirc G κ₂).code) encUnary encCode := by
  let u := Classical.choice (exists_doublingTM G)
  let encK := encWithFinUnary encUnary (fun κ₂ => 2 * κ₂)
  have hq0 := computableInPolyTime_withFinUnary_fst (id' (encIn := encK))
  have hj0 := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encK))
  have htab : ComputableCircuitCode (fun q : Σ κ₂ : ℕ, Fin (2 * κ₂) => @Tableau.circuit u.k u.State
      u.fin u.dec u.tm (3 * q.1) (Cslib.Complexity.CircuitValue.timeBound u.C u.d (3 * q.1)))
      encK encOp :=
    computableCircuitCode_of_computableInPolyTime (u.code_poly.comp (by polytime))
  have hwire : ComputableCircuitCode
      (fun q : Σ κ₂ : ℕ, Fin (2 * κ₂) => substituteCircuit (doublingBitSub q.1 q.2.val))
      encK encOp := by
    refine computableCircuitCode_of_computableInPolyTime
      (computableInPolyTime_substituteCircuit (by polytime) ?_)
    simp only [toNat_outputs_substituteCircuit, doublingBitSub,
      apply_ite (Sum.elim Fin.val _), Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq]
    let encI := encWithFinUnary encK (fun q => 3 * q.1)
    have hq1 := computableInPolyTime_withFinUnary_fst (id' (encIn := encI))
    have hi1 := computableInPolyTime_withFinUnary_val_binary (id' (encIn := encI))
    have hkb := unary_to_binary.comp (hq0.comp hq1)
    have hjb := hj0.comp hq1
    polytime
  exact (computableCircuitCode_pi (unary_to_binary.comp id') (by polytime)
    (computableCircuitCode_comp (unary_to_binary.comp hq0) htab hwire)).computableInPolyTime

/-! ### Uniform multi-query GGM expansion circuit (`ggmExpandCircuit`) -/

private def ggmSelectCirc (κ₂ : ℕ) (b : Bool) : Circuit signature (2 * κ₂) κ₂ :=
  Circuit.wiring signature fun i : Fin κ₂ =>
    ⟨if b then κ₂ + i.val else i.val, by cases b <;> dsimp <;> omega⟩

private noncomputable def ggmStepCirc (G : PRG.NC0PRGFamily) (κ₂ : ℕ) (b : Bool) :
    Circuit signature κ₂ κ₂ :=
  (ggmSelectCirc κ₂ b).comp (doublingCirc G κ₂)

private theorem size_foldl_comp {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) :
    (steps.foldl (fun acc s => s.comp acc) init).size = init.size + (steps.map Circuit.size).sum :=
  match steps with
  | [] => by simp
  | s :: ss => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, size_foldl_comp, Circuit.size_comp]
    omega

private theorem eval_foldl_comp {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) (x : BitString W_in) :
    (steps.foldl (fun acc s => s.comp acc) init).eval interpretation x =
      steps.foldl (fun v s => s.eval interpretation v) (init.eval interpretation x) :=
  match steps with
  | [] => rfl
  | s :: ss => by
    simp only [List.foldl_cons, eval_foldl_comp, Circuit.eval_comp]

private theorem code_foldl_comp {W_in W : ℕ} (init : Circuit signature W_in W)
    (steps : List (Circuit signature W W)) :
    (steps.foldl (fun acc s => s.comp acc) init).code =
      (steps.map Circuit.code).foldl (fun acc sc => Circuit.compCode W_in sc acc) init.code :=
  match steps with
  | [] => rfl
  | s :: ss => by
    simp only [List.foldl_cons, List.map_cons, code_foldl_comp, Circuit.code_comp]

private noncomputable def ggmQueryCirc (G : PRG.NC0PRGFamily) (κ₂ depth qIdx : ℕ) :
    Circuit signature κ₂ κ₂ :=
  ((List.range depth).map fun r => ggmStepCirc G κ₂ (((qIdx / 2 ^ r) % 2) == 1)).foldl
    (fun acc s => s.comp acc) (Circuit.id signature κ₂)

private theorem eval_ggmQueryCirc (G : PRG.NC0PRGFamily) (κ₂ : ℕ) :
    ∀ (depth qIdx : ℕ) (seed : BitString κ₂),
      (ggmQueryCirc G κ₂ depth qIdx).eval interpretation seed =
        GGM.evalBits (G.doublingGen κ₂) seed (queryBits depth qIdx)
  | 0, _, _ => by simp [ggmQueryCirc, GGM.evalBits]
  | depth + 1, qIdx, seed => by
    have hsel (b : Bool) (y : BitString (2 * κ₂)) :
        (ggmSelectCirc κ₂ b).eval interpretation y = BitString.block y (finTwoEquiv.symm b) :=
      funext fun i => by
        simp only [ggmSelectCirc, Circuit.eval_wiring, Function.comp_apply, BitString.block_apply]
        cases b <;>
          exact congrArg y (Fin.ext (by simp [finProdFinEquiv, finTwoEquiv, Nat.add_comm]))
    have hshift : (List.range (depth + 1)).map (fun r =>
        ggmStepCirc G κ₂ (((qIdx / 2 ^ r) % 2) == 1)) =
        (ggmStepCirc G κ₂ (((qIdx / 2 ^ 0) % 2) == 1)) ::
          ((List.range depth).map fun r =>
            ggmStepCirc G κ₂ ((((qIdx / 2) / 2 ^ r) % 2) == 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      exact congrArg _ (List.map_congr_left fun r _ => by
        simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm 2])
    rw [ggmQueryCirc, eval_foldl_comp, hshift, List.foldl_cons, Circuit.eval_wiring,
      Function.comp_id, ggmStepCirc, Circuit.eval_comp, eval_doublingCirc, hsel, GGM.evalBits_succ,
      tail_queryBits, ← eval_ggmQueryCirc G κ₂ depth (qIdx / 2)]
    simp [ggmQueryCirc, eval_foldl_comp, queryBits_apply]

private theorem size_ggmQueryCirc (G : PRG.NC0PRGFamily) (κ₂ depth qIdx : ℕ) :
    (ggmQueryCirc G κ₂ depth qIdx).size = depth * (doublingCirc G κ₂).size := by
  simp [ggmQueryCirc, ggmStepCirc, ggmSelectCirc, size_foldl_comp, List.map_map, Function.comp_def,
    List.map_const', List.sum_replicate]

/-- Uniform GGM expansion circuit evaluating `GGM.evalBits (G.doublingGen κ₂)` on `Q` queries
`queryBits depth 0, ..., queryBits depth (Q - 1)`. -/
noncomputable def ggmExpandCircuit (G : PRG.NC0PRGFamily) (κ₂ depth Q : ℕ) :
    Circuit signature κ₂ (Q * κ₂) :=
  Circuit.pi fun idx : Fin (Q * κ₂) =>
    (Circuit.wiring signature fun _ : Fin 1 => ⟨idx.val % κ₂, Nat.mod_lt _
      (Nat.pos_of_ne_zero fun h0 => by have := idx.isLt; simp [h0] at this)⟩).comp
      (ggmQueryCirc G κ₂ depth (idx.val / κ₂))

/-- Exact evaluation of `ggmExpandCircuit`, matching `GGM.evalBits` block-by-block. -/
@[simp, scoped grind =]
theorem eval_ggmExpandCircuit (G : PRG.NC0PRGFamily) (κ₂ depth Q : ℕ) (seed : BitString κ₂) :
    (ggmExpandCircuit G κ₂ depth Q).eval interpretation seed =
      (BitString.blocksEquiv (m := Q) (k := κ₂)).symm fun j : Fin Q =>
        GGM.evalBits (G.doublingGen κ₂) seed (queryBits depth j.val) := by
  apply BitString.blocksEquiv.injective
  funext j r
  rw [Equiv.apply_symm_apply]
  change (ggmExpandCircuit G κ₂ depth Q).eval interpretation seed (finProdFinEquiv (j, r)) = _
  have hκ : 0 < κ₂ := Nat.pos_of_ne_zero fun h0 => by have := r.isLt; omega
  simp only [ggmExpandCircuit, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring,
    Function.comp_apply, eval_ggmQueryCirc, finProdFinEquiv, Equiv.coe_fn_mk]
  have hd : (r.val + κ₂ * j.val) / κ₂ = j.val := by
    rw [Nat.add_comm, Nat.mul_add_div hκ, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hm : (r.val + κ₂ * j.val) % κ₂ = r.val := by
    rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp only [hd, hm]

/-- Exact gate count of `ggmExpandCircuit`. -/
@[simp, scoped grind =]
theorem size_ggmExpandCircuit (G : PRG.NC0PRGFamily) (κ₂ depth Q : ℕ) :
    (ggmExpandCircuit G κ₂ depth Q).size = Q * κ₂ * (depth * (doublingCirc G κ₂).size) := by
  simp [ggmExpandCircuit, size_ggmQueryCirc]

open Circuit ComputableInPolyTime in
private theorem computableCircuitCode_ggmSelectCirc :
    ComputableCircuitCode (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      ggmSelectCirc p.1.1.1 (((p.1.2 / 2 ^ p.2) % 2) == 1))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encOp := by
  let encQr := encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
  have hkp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encQr encUnary := by
    polytime
  refine computableCircuitCode_wiring hkp ?_
  let encI := encWithFinUnary encQr (fun p => p.1.1.1)
  have hq1 := computableInPolyTime_withFinUnary_fst (.id' (encIn := encI))
  have hi1 := computableInPolyTime_withFinUnary_val_binary (.id' (encIn := encI))
  have hkb1 := unary_to_binary.comp (hkp.comp hq1)
  have hqb1 := unary_to_binary.comp ((by polytime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) encQr encUnary).comp hq1)
  have hrb1 := unary_to_binary.comp ((by polytime :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) encQr encUnary).comp hq1)
  have hbit : ComputableInPolyTime
      (fun x : Σ p : ((ℕ × ℕ) × ℕ) × ℕ, Fin p.1.1.1 => (((x.1.1.2 / 2 ^ x.1.2) % 2) == 1))
      encI encBool :=
    (binary_pos.comp (binary_and' (binary_shiftRight' hqb1 hrb1) (.const 1))).of_enc_eq fun x =>
      congrArg encBool <| by
        simp only [Function.comp_apply, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        rcases Nat.mod_two_eq_zero_or_one (x.1.1.2 / 2 ^ x.1.2) with h | h <;> simp [h]
  exact (hbit.ite (binary_add' hkb1 hi1) hi1).of_enc_eq fun x => by
    cases (((x.1.1.2 / 2 ^ x.1.2) % 2) == 1) <;> rfl

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_foldl_comp {α : Type} {enc : α ↪ List Bool}
    {W_in W : α → ℕ}
    {init : (a : α) → Circuit signature (W_in a) (W a)}
    {steps : (a : α) → List (Circuit signature (W a) (W a))}
    (hWin : ComputableInPolyTime W_in enc encNat)
    (hinit : ComputableInPolyTime (fun a => (init a).code) enc Boolean.encCode)
    (hsteps : ComputableInPolyTime (fun a => (steps a).map Circuit.code) enc
      (encList Boolean.encCode))
    {M : α → ℕ} (hM : PolyBounded (fun a => (enc a).length) M)
    (hbound : ∀ a, W_in a + W a + (init a).size + ((steps a).map Circuit.size).sum ≤ M a) :
    ComputableInPolyTime
      (fun a => ((steps a).foldl (fun acc s => s.comp acc) (init a)).code) enc Boolean.encCode :=
  (foldlWith (step := fun w acc sc => Circuit.compCode w sc acc)
    hWin hsteps hinit (by polytime) (polyBounded_encCode_bound hM) fun a i _ => by
      rw [← List.map_take, ← code_foldl_comp]
      have h1 := congrArg List.sum (List.take_append_drop i ((steps a).map Circuit.size))
      rw [List.sum_append, ← List.map_take] at h1
      have := hbound a
      have hlen := length_encCode_le (((steps a).take i).foldl (fun acc s => s.comp acc) (init a))
      rw [size_foldl_comp] at hlen
      exact hlen.trans (by gcongr <;> omega)).of_enc_eq fun a =>
    congrArg Boolean.encCode (code_foldl_comp (init a) (steps a))

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_code_ggmQueryCirc (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (ggmQueryCirc G q.1.1 q.1.2 q.2).code)
      (encProd (encProd encUnary encUnary) encUnary) encCode := by
  let encQ := encProd (encProd encUnary encUnary) encUnary
  let encQr := encProd encQ encUnary
  have hk : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encUnary := by polytime
  have hkp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encQr encUnary := by
    polytime
  have hsteps := mapWithInput (f := fun (q : (ℕ × ℕ) × ℕ) (r : ℕ) =>
      (ggmStepCirc G q.1.1 (((q.2 / 2 ^ r) % 2) == 1)).code)
    (range.comp (by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encUnary))
    (computableCircuitCode_comp (unary_to_binary.comp hkp) computableCircuitCode_ggmSelectCirc
      (computableCircuitCode_of_computableInPolyTime
        ((computableInPolyTime_code_doublingCirc G).comp hkp))).computableInPolyTime
  obtain ⟨pG, hpG, _, hszG⟩ := exists_poly_size_doublingCirc G
  obtain ⟨cG, dG, hcdG⟩ := polynomiallyBounded_iff_le.mp hpG
  refine computableInPolyTime_foldl_comp
    (steps := fun q : (ℕ × ℕ) × ℕ => (List.range q.1.2).map fun r =>
      ggmStepCirc G q.1.1 (((q.2 / 2 ^ r) % 2) == 1))
    (unary_to_binary.comp hk) (computableCircuitCode_id hk).computableInPolyTime
    (hsteps.of_enc_eq fun q => congrArg (encList Boolean.encCode) (by simp))
    (M := fun q => 2 * q.1.1 + q.1.2 * (cG * (q.1.1 + 1) ^ dG) + 1)
    (PolyBounded.of_forall_le (3 + cG) (dG + 1) fun q => by
      have hlen : q.1.1 ≤ (encQ q).length ∧ q.1.2 ≤ (encQ q).length :=
        ⟨by enc_len [encQ], by enc_len [encQ]⟩
      have h1 : q.1.2 * (q.1.1 + 1) ^ dG ≤ ((encQ q).length + 1) ^ (dG + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) dG)
      nlinarith [Nat.mul_le_mul_left cG h1,
        Nat.le_self_pow (by omega : dG + 1 ≠ 0) ((encQ q).length + 1)])
    fun q => by
      simp only [ggmStepCirc, ggmSelectCirc, Circuit.id, size_wiring, List.map_map,
        Function.comp_def, size_comp, List.map_const', List.sum_replicate, List.length_range,
        smul_eq_mul, add_zero]
      have := Nat.mul_le_mul_left q.1.2 ((hszG q.1.1).trans (hcdG q.1.1))
      omega

open Circuit ComputableInPolyTime in
/-- Uniform polynomial-time code generation for `ggmExpandCircuit G` in
`(1^κ₂, 1^depth, 1^Q)`. -/
theorem computableInPolyTime_code_ggmExpandCircuit (G : PRG.NC0PRGFamily) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (ggmExpandCircuit G q.1.1 q.1.2 q.2).code)
      (encProd (encProd encUnary encUnary) encUnary) encCode := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  let encF := encWithFinUnary encIn (fun q => q.2 * q.1.1)
  have hq0 := computableInPolyTime_withFinUnary_fst (id' (encIn := encF))
  have hiU := computableInPolyTime_withFinUnary_val (id' (encIn := encF))
  have hk0 : ComputableInPolyTime (fun p : Σ q : (ℕ × ℕ) × ℕ, Fin (q.2 * q.1.1) => p.1.1.1)
      encF encUnary := by polytime
  have hd0 : ComputableInPolyTime (fun p : Σ q : (ℕ × ℕ) × ℕ, Fin (q.2 * q.1.1) => p.1.1.2)
      encF encUnary := by polytime
  have hsel : ComputableCircuitCode (fun p : Σ q : (ℕ × ℕ) × ℕ, Fin (q.2 * q.1.1) =>
      wiring signature fun _ : Fin 1 => ⟨p.2.val % p.1.1.1, Nat.mod_lt _
        (Nat.pos_of_ne_zero fun h0 => by have := p.2.isLt; simp [h0] at this)⟩) encF encOp :=
    computableCircuitCode_wiring (const 1)
      (unary_to_binary.comp ((unary_mod.comp (hiU.prod hk0)).comp
        (computableInPolyTime_withFinUnary_fst
          (id' (encIn := encWithFinUnary encF (fun _ => 1))))))
  have hqry := computableCircuitCode_of_computableInPolyTime (σ := signature) (encOp := encOp)
    (c := fun p : Σ q : (ℕ × ℕ) × ℕ, Fin (q.2 * q.1.1) =>
      ggmQueryCirc G p.1.1.1 p.1.1.2 (p.2.val / p.1.1.1))
    ((computableInPolyTime_code_ggmQueryCirc G).comp ((hk0.prod hd0).prod (unary_div' hiU hk0)))
  exact (computableCircuitCode_pi (unary_to_binary.comp (by polytime :
      ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encIn encUnary)) (by polytime)
    (computableCircuitCode_comp (unary_to_binary.comp hk0) hsel hqry)).computableInPolyTime

end Cslib.Crypto.GGM
