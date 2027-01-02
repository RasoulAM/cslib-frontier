/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree.Native
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.HomomorphicDFA
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.Native

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Homomorphic DFA Evaluation

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the two homomorphic
DFA evaluators in `CslibFrontier.Crypto.Computational.RLWE.TFHE.HomomorphicDFA`:

1. **Reverse-order RGSW `CMuxTree` DFA (`rgswDFAEvalResidues`)**: initializes layer `L` with
   trivial RLWE residue pairs (`([], [])` when `d = 0`), folds over `stream.reverse` tabulating
   each state row via `cmuxTreeResidues` (reused from `RLWE.CMuxTree.Native`), and returns state
   `q₀`. Holds under the sufficient non-collapse guard `L ≠ 0 → k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 →
   0 < q` (matching `cmuxTreeResidues_eq`, with no `Odd q` requirement).
2. **Half-torus transition lookup table (`lweDFATransitionLUTResidues`)**: computes the length-`d`
   residue list of `testPoly (lweDFATransitionLUT d q step)` unconditionally for all `d`, `q`,
   `numStates`, and `A`.
3. **Forward bootstrapped LWE DFA (`lweDFAEvalResidues`)**: derives `n := bk.length`,
   `numStates := step.length`, and `A := (step.headD []).length`, initializes the trivial state-`q₀`
   ciphertext, and folds `stream` with affine shift `A • ct_st + sym + q / (2 * P_tot)` into
   `pbsResidues` (reused from `TFHE.Native`). Agreement is unconditional (at `q = 0`, both sides
   collapse to the length-`n` zero ciphertext; no `Odd q` requirement).
4. **Uniform polynomial-time witnesses**: uses unary `encUnary` only for ring degree `d`; `q`,
   `b`, `b_g`, `b_ks`, `ℓ`, `ℓ_br`, `ℓ_ks`, `step`, `q₀`, `out`, keys, and ciphertext/stream lists
   are all binary (`encNat` / `encList`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing machine
witnesses for `TFHE.rgswDFAEval`, `TFHE.lweDFATransitionLUT`, and `TFHE.lweDFAEval`. Noise
sampling, probabilistic bounds, nondeterministic automata, and security claims are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.encDFATable`: binary encoding of a DFA transition table.
* `Cslib.Crypto.RLWE.TFHE.rgswDFAEvalResidues`: native reverse-order RGSW `CMuxTree` DFA evaluator.
* `Cslib.Crypto.RLWE.TFHE.lweDFATransitionLUTResidues`: native half-torus transition lookup table.
* `Cslib.Crypto.RLWE.TFHE.lweDFAEvalResidues`: native forward bootstrapped LWE DFA evaluator.

## Main results

* `Cslib.Crypto.RLWE.TFHE.rgswDFAEvalResidues_eq`: exact agreement with `TFHE.rgswDFAEval` under
  `L ≠ 0 → k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.TFHE.lweDFATransitionLUTResidues_eq`: unconditional agreement with
  `polyResidues (testPoly (TFHE.lweDFATransitionLUT d q step)).coeffs`.
* `Cslib.Crypto.RLWE.TFHE.lweDFAEvalResidues_eq`: unconditional agreement with `TFHE.lweDFAEval`.
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_rgswDFAEvalResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweDFATransitionLUTResidues`,
  `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_lweDFAEvalResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine witnesses.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Packed Homomorphic Operations
  and Efficient Circuit Bootstrapping for TFHE*][ChillottiGamaGeorgievaIzabachene2017], Advances in
  Cryptology – ASIACRYPT 2017, Lecture Notes in Computer Science, vol. 10624, pp. 377–408, Springer,
  2017.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Homomorphic DFA Operations -/

/-- Native reverse-order RGSW `CMuxTree` DFA evaluator realizing `TFHE.rgswDFAEval`, reusing
`cmuxTreeResidues` from `RLWE.CMuxTree.Native`. Returns `([], [])` when `d = 0`. -/
@[expose] def rgswDFAEvalResidues (d q b ℓ : ℕ)
    (step : List (List ℕ)) (q₀ : ℕ) (out : List ℕ)
    (stream : List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))) :
    List ℕ × List ℕ :=
  let defZ := (List.replicate d 0, List.replicate d 0)
  let initLayer := out.map fun v =>
    if d = 0 then ([], [])
    else (List.replicate d 0, (v % q) :: List.replicate (d - 1) 0)
  let finalLayer := stream.reverse.foldl
    (fun cur sel =>
      step.map fun row =>
        cmuxTreeResidues d q b ℓ sel (row.map fun next => cur.getD next defZ))
    initLayer
  finalLayer.getD q₀ defZ

/-- Native length-`d` test-polynomial residue list realizing
`polyResidues (testPoly (TFHE.lweDFATransitionLUT d q step)).coeffs`. -/
@[expose] def lweDFATransitionLUTResidues (d q : ℕ) (step : List (List ℕ)) : List ℕ :=
  let numStates := step.length
  let A := (step.headD []).length
  let total := numStates * A
  let pTot := 2 * total
  (List.range d).map fun x =>
    let idx := x * total / d
    if idx < total then
      let row := step.getD (idx / A) []
      let next := row.getD (idx % A) 0
      (next * (q / pTot)) % q
    else 0

/-- Native forward bootstrapped LWE DFA evaluator realizing `TFHE.lweDFAEval`, deriving
`n := bk.length`, `numStates := step.length`, and `A := (step.headD []).length` and reusing
`pbsResidues` from `TFHE.Native`. -/
@[expose] def lweDFAEvalResidues (d q b_g b_ks ℓ_br ℓ_ks : ℕ)
    (step : List (List ℕ)) (q₀ : ℕ)
    (bk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (stream : List (List ℕ × ℕ)) : List ℕ × ℕ :=
  let n := bk.length
  let numStates := step.length
  let A := (step.headD []).length
  let pTot := 2 * (numStates * A)
  let lut := lweDFATransitionLUTResidues d q step
  let ct₀ := (List.replicate n 0, (q₀ * (q / pTot)) % q)
  stream.foldl
    (fun ct_st sym =>
      let mask := (List.range n).map fun i =>
        (A * (ct_st.1.getD i 0 % q) + sym.1.getD i 0 % q) % q
      let body := (A * (ct_st.2 % q) + sym.2 % q + q / (2 * pTot)) % q
      pbsResidues d q b_g b_ks ℓ_br ℓ_ks bk ksk lut (mask, body))
    ct₀

/-! ### 2. Exact Semantic Equivalences -/

private theorem rgswTriv_eq {d q : ℕ} (v : ZMod q) :
    (if d = 0 then ([], []) else (List.replicate d 0, (v.val % q) :: List.replicate (d - 1) 0)) =
      ctResidues (⟨0, algebraMap (ZMod q) (Negacyclic (ZMod q) d) v⟩ : Ciphertext d q) := by
  have hv : v.val % q = v.val := by
    cases q with
    | zero => exact Nat.mod_zero _
    | succ q => exact Nat.mod_eq_of_lt (ZMod.val_lt v)
  cases d with
  | zero => simp [ctResidues, polyResidues]
  | succ d =>
    apply Prod.ext
    · simp [ctResidues, polyResidues, List.replicate_succ]
    · refine List.ext_getElem (by simp [ctResidues, polyResidues]) fun i hi _ => ?_
      cases i with
      | zero => simp [ctResidues, polyResidues, Negacyclic.coeffs_algebraMap, hv]
      | succ i => simp [ctResidues, polyResidues, Negacyclic.coeffs_algebraMap]

/-- `rgswDFAEvalResidues` agrees with `ctResidues (TFHE.rgswDFAEval ...)` whenever
`L ≠ 0 → k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q` (requiring no `Odd q`). -/
theorem rgswDFAEvalResidues_eq {numStates d q ℓ k L : ℕ} (b : ℕ)
    (hq : L ≠ 0 → k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q)
    (step : Fin numStates → Fin (2 ^ k) → Fin numStates) (q₀ : Fin numStates)
    (out : Fin numStates → ZMod q) (stream : Fin L → Fin k → RGSWCiphertext d q ℓ) :
    rgswDFAEvalResidues d q b ℓ
        (List.ofFn fun st => List.ofFn fun sym => (step st sym).val) q₀.val
        (List.ofFn fun st => (out st).val)
        (List.ofFn fun t => List.ofFn fun lvl => rgswResidues (stream t lvl)) =
      ctResidues (rgswDFAEval b step q₀ out stream) := by
  let defZ := (List.replicate d 0, List.replicate d 0)
  let stepR := List.ofFn fun st => List.ofFn fun sym => (step st sym).val
  let layerFn (cur : List (List ℕ × List ℕ))
      (sel : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))) :=
    stepR.map fun row => cmuxTreeResidues d q b ℓ sel (row.map fun next => cur.getD next defZ)
  let vecInit : Vector (Ciphertext d q) numStates :=
    Vector.ofFn fun st => ⟨0, algebraMap (ZMod q) (Negacyclic (ZMod q) d) (out st)⟩
  let vecStep (cur : Vector (Ciphertext d q) numStates) (idx : Fin L) :=
    let sel := stream ⟨L - 1 - idx.val, by omega⟩
    Vector.ofFn fun st =>
      materializeCiphertext (cmuxTree b ℓ k sel fun sym => cur.get (step st sym))
  have hfold (t : ℕ) (ht : t ≤ L) :
      ((List.ofFn fun i : Fin t =>
          List.ofFn fun lvl => rgswResidues (stream ⟨L - 1 - i.val, by omega⟩ lvl)).foldl
        layerFn (List.ofFn fun st => ctResidues (vecInit.get st))) =
      List.ofFn fun st => ctResidues
        ((Fin.foldl t (fun cur (i : Fin t) => vecStep cur ⟨i.val, i.isLt.trans_le ht⟩)
          vecInit).get st) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last, ih (Nat.le_of_succ_le ht)]
      refine List.ext_getElem (by simp [layerFn, stepR]) fun st hst _ => ?_
      have hstN : st < numStates := by simpa [layerFn, stepR] using hst
      have hrow : (List.ofFn fun sym : Fin (2 ^ k) => (step ⟨st, hstN⟩ sym).val).map
          (fun next => (List.ofFn fun s : Fin numStates =>
            ctResidues ((Fin.foldl t (fun cur (i : Fin t) =>
              vecStep cur ⟨i.val, by omega⟩) vecInit).get s)).getD next defZ) =
          List.ofFn fun sym => ctResidues ((Fin.foldl t (fun cur (i : Fin t) =>
            vecStep cur ⟨i.val, by omega⟩) vecInit).get (step ⟨st, hstN⟩ sym)) :=
        List.ext_getElem (by simp) fun sym hsym _ => by
          have hs : sym < 2 ^ k := by simpa using hsym
          simp [List.getD_eq_getElem?_getD, (step ⟨st, hstN⟩ ⟨sym, hs⟩).isLt]
      simp only [layerFn, stepR, List.getElem_map, List.getElem_ofFn, hrow]
      dsimp only [vecStep]
      rw [Vector.get_ofFn, materializeCiphertext_eq]
      exact cmuxTreeResidues_eq (fun hk => hq (by omega) hk) _ _
  have hrev : (List.ofFn fun t : Fin L =>
      List.ofFn fun lvl => rgswResidues (stream t lvl)).reverse =
      List.ofFn fun i : Fin L =>
        List.ofFn fun lvl => rgswResidues (stream ⟨L - 1 - i.val, by omega⟩ lvl) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp [List.getElem_reverse]
  have hinit : ((List.ofFn fun st : Fin numStates => (out st).val).map fun v =>
      if d = 0 then ([], []) else (List.replicate d 0, (v % q) :: List.replicate (d - 1) 0)) =
      List.ofFn fun st => ctResidues (vecInit.get st) :=
    List.ext_getElem (by simp) fun st _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, vecInit]
      rw [Vector.get_ofFn, rgswTriv_eq]
  unfold rgswDFAEvalResidues rgswDFAEval
  dsimp only
  rw [hinit, hrev, hfold L le_rfl]
  simp [List.getD_eq_getElem?_getD, q₀.isLt, vecInit, vecStep]

/-- `lweDFATransitionLUTResidues` agrees unconditionally with
`polyResidues (testPoly (TFHE.lweDFATransitionLUT d q step)).coeffs`. -/
theorem lweDFATransitionLUTResidues_eq {numStates A : ℕ} (d q : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) :
    lweDFATransitionLUTResidues d q
        (List.ofFn fun st => List.ofFn fun a => (step st a).val) =
      polyResidues (testPoly (lweDFATransitionLUT d q step)).coeffs := by
  let stepR := List.ofFn fun st => List.ofFn fun a => (step st a).val
  cases d with
  | zero => simp [lweDFATransitionLUTResidues, polyResidues]
  | succ d =>
    have hA : numStates ≠ 0 → (stepR.headD []).length = A := fun hN => by
      have hpos : 0 < numStates := Nat.pos_of_ne_zero hN
      simp [stepR, List.headD_eq_head?_getD, List.head?_eq_getElem?, hpos]
    refine List.ext_getElem (by simp [lweDFATransitionLUTResidues, polyResidues]) fun x hx _ => ?_
    have hxd : x < d + 1 := by simpa [lweDFATransitionLUTResidues] using hx
    have : NeZero (2 * (d + 1)) := ⟨by omega⟩
    have hxval : ((x : ℕ) : ZMod (2 * (d + 1))).val = x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    by_cases hN : numStates = 0
    · subst hN
      simp [lweDFATransitionLUTResidues, lweDFATransitionLUT, halfTorusBucketLUT,
        coeffs_testPoly, polyResidues, ← List.replicate_succ, List.getElem_replicate]
    · have hA' : ((List.ofFn fun st : Fin numStates =>
          List.ofFn fun a : Fin A => (step st a).val).headD []).length = A := hA hN
      simp only [lweDFATransitionLUTResidues, polyResidues, coeffs_testPoly,
        lweDFATransitionLUT, halfTorusBucketLUT, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, Nat.succ_ne_zero, ↓reduceIte, hxval, show x < d + 1 from hxd,
        List.length_ofFn, hA']
      by_cases hcond : x * (numStates * A) / (d + 1) < numStates * A
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        have hAne : A ≠ 0 := fun h0 => by
          subst h0
          simp at hcond
        have hAp : 0 < A := Nat.pos_of_ne_zero hAne
        have hstLt : x * (numStates * A) / (d + 1) / A < numStates :=
          (Nat.div_lt_iff_lt_mul hAp).mpr (by simpa only [mul_comm] using hcond)
        have haLt : x * (numStates * A) / (d + 1) % A < A := Nat.mod_lt _ hAp
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hstLt, ↓reduceDIte,
          Option.getD_some, haLt]
        cases q with
        | zero => simp [hcond, hAne]
        | succ q =>
          simp only [hcond, hAne, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
          exact (ZMod.val_natCast (n := q + 1) _).symm
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        exact ZMod.val_zero.symm

/-- `lweDFAEvalResidues` agrees unconditionally with `lweCtResidues (TFHE.lweDFAEval ...)` (no
`0 < q` or `Odd q` requirement; at `q = 0` both sides collapse to the zero ciphertext). -/
theorem lweDFAEvalResidues_eq {numStates A d q ℓ_br ℓ_ks n L : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (step : Fin numStates → Fin A → Fin numStates) (q₀ : Fin numStates)
    (bk : Fin n → RGSWCiphertext d q ℓ_br) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (stream : Fin L → LWECiphertext n q) :
    lweDFAEvalResidues d q b_g b_ks ℓ_br ℓ_ks
        (List.ofFn fun st => List.ofFn fun a => (step st a).val) q₀.val
        (bkResidues bk) (lweKSKResidues ksk)
        (List.ofFn fun t => lweCtResidues (stream t)) =
      lweCtResidues (lweDFAEval b_g b_ks step q₀ bk ksk stream) := by
  let P_tot := 2 * (numStates * A)
  let stepR := List.ofFn fun st => List.ofFn fun a => (step st a).val
  have hA : (stepR.headD []).length = A := by
    simp [stepR, List.headD_eq_head?_getD, List.head?_eq_getElem?, q₀.pos]
  let resStep (c s : List ℕ × ℕ) := pbsResidues d q b_g b_ks ℓ_br ℓ_ks (bkResidues bk)
    (lweKSKResidues ksk) (lweDFATransitionLUTResidues d q stepR)
    ((List.range n).map fun i => (A * (c.1.getD i 0 % q) + s.1.getD i 0 % q) % q,
     (A * (c.2 % q) + s.2 % q + q / (2 * P_tot)) % q)
  let algStep (c s : LWECiphertext n q) := materializeLWECt (pbs b_g b_ks bk ksk
    (lweDFATransitionLUT d q step) (materializeLWECt
      ⟨fun i => (A : ZMod q) * c.mask i + s.mask i,
        (A : ZMod q) * c.body + s.body + ((q / (2 * P_tot) : ℕ) : ZMod q)⟩))
  have hfold (t : ℕ) (ht : t ≤ L) :
      ((List.ofFn fun i : Fin t => lweCtResidues (stream ⟨i.val, i.isLt.trans_le ht⟩)).foldl
        resStep (List.replicate n 0, (q₀.val * (q / P_tot)) % q)) =
      lweCtResidues (Fin.foldl t
        (fun ct (i : Fin t) => algStep ct (stream ⟨i.val, i.isLt.trans_le ht⟩))
        ⟨0, ((q₀.val * (q / P_tot) : ℕ) : ZMod q)⟩) := by
    induction t with
    | zero => cases q with
      | zero => simp [lweCtResidues, polyResidues_zero]
      | succ q =>
        simp only [List.ofFn_zero, List.foldl_nil, Fin.foldl_zero, lweCtResidues, polyResidues_zero]
        exact Prod.ext rfl (ZMod.val_natCast (n := q + 1) _).symm
    | succ t ih =>
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last, ih (Nat.le_of_succ_le ht)]
      cases q with
      | zero =>
        have hl0 : lweDFATransitionLUT d 0 step = fun _ => 0 :=
          funext fun _ => by simp [lweDFATransitionLUT, halfTorusBucketLUT]
        simp [resStep, algStep, hl0, materializeLWECt_eq, pbs_zero_lut_eq, pbsResidues_q_zero,
          lweCtResidues, polyResidues_zero]
      | succ q =>
        have : NeZero (q + 1) := ⟨Nat.succ_ne_zero q⟩
        have hpair (c s : LWECiphertext n (q + 1)) :
            ((List.range n).map fun i => (A * ((lweCtResidues c).1.getD i 0 % (q + 1)) +
              (lweCtResidues s).1.getD i 0 % (q + 1)) % (q + 1),
             (A * ((lweCtResidues c).2 % (q + 1)) + (lweCtResidues s).2 % (q + 1) +
              (q + 1) / (2 * P_tot)) % (q + 1)) =
            lweCtResidues (materializeLWECt ⟨fun i => (A : ZMod (q + 1)) * c.mask i + s.mask i,
              (A : ZMod (q + 1)) * c.body + s.body + (((q + 1) / (2 * P_tot) : ℕ) : ZMod _)⟩) :=
          Prod.ext (List.ext_getElem (by simp [materializeLWECt_eq, lweCtResidues, polyResidues])
            fun i hi _ => by simp [materializeLWECt_eq, lweCtResidues, polyResidues,
              List.getD_eq_getElem?_getD, (by simpa using hi : i < n), ZMod.val_add, ZMod.val_mul,
              ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)])
            (by simp [materializeLWECt_eq, lweCtResidues, ZMod.val_add, ZMod.val_mul,
              ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)])
        dsimp only [resStep, algStep]
        rw [hpair, lweDFATransitionLUTResidues_eq d (q + 1) step]
        simp only [materializeLWECt_eq]
        exact pbsResidues_eq b_g b_ks bk ksk _ _
  dsimp only [lweDFAEvalResidues, lweDFAEval]
  rw [show (bkResidues bk).length = n by simp [bkResidues],
    show stepR.length = numStates by simp [stepR], hA]
  exact hfold L le_rfl

/-! ### 3. Uniform Polynomial-Time Turing Machine Witnesses -/

/-- Binary encoding of a DFA transition table (`state ↦ symbol ↦ nextState`). -/
abbrev encDFATable : List (List ℕ) ↪ List Bool := encList (encList encNat)

private theorem encLWECt_bound_le {n q : ℕ} {ct : List ℕ × ℕ}
    (hl : ct.1.length ≤ n) (hm : ∀ v ∈ ct.1, v ≤ q) (hb : ct.2 ≤ q) :
    (encLWECtResidues ct).length ≤
      2 * (n * (2 * (encNat q).length + 1)) + 1 + (encNat q).length := by
  have h1 := Nat.mul_le_mul_left 2
    (length_encList_le_mul encNat hl fun v hv => length_encNat_mono (hm v hv))
  have h2 := length_encNat_mono hb
  have h3 : (encLWECtResidues ct).length ≤
      2 * (encList encNat ct.1).length + 1 + (encNat ct.2).length := by enc_len [encLWECtResidues]
  exact h3.trans (Nat.add_le_add (Nat.add_le_add_right h1 1) h2)

private theorem rgswTriv_enc_le {d q v : ℕ} {out : List ℕ} (hv : v ∈ out) :
    (encCtResidues (if d = 0 then ([], [])
      else (List.replicate d 0, (v % q) :: List.replicate (d - 1) 0))).length ≤
      3 * (d * (2 * (encNat q).length + 1)) +
        2 * ((encList encNat out).length + (encNat q).length) + 4 := by
  by_cases hd : d = 0
  · simp only [hd, ↓reduceIte, encCtResidues, encProd_apply, List.length_append,
      length_delimit, encList_nil, List.length_nil]
    omega
  · have hrep (m : ℕ) (hm : m ≤ d) := length_encList_le_mul encNat (l := List.replicate m 0)
      (n := d) (b := (encNat q).length) (by simpa using hm) fun _ hr =>
        List.eq_of_mem_replicate hr ▸ length_encNat_mono (Nat.zero_le _)
    have h0 := hrep d le_rfl
    have htail := hrep (d - 1) (Nat.sub_le d 1)
    have hmod : (encNat (v % q)).length ≤ (encList encNat out).length + (encNat q).length :=
      match q with
      | 0 => by
        have := length_two_encElem_le_encList encNat hv
        simp only [Nat.mod_zero]
        omega
      | q' + 1 => (length_encNat_mono (Nat.mod_lt v (Nat.succ_pos q')).le).trans
          (Nat.le_add_left _ _)
    have hp : (encCtResidues (List.replicate d 0, (v % q) :: List.replicate (d - 1) 0)).length ≤
        2 * (encList encNat (List.replicate d 0)).length + 1 + (2 * (encNat (v % q)).length + 1 +
          (encList encNat (List.replicate (d - 1) 0)).length) := by
      enc_len [encCtResidues, encList_cons]
    simp only [hd, ↓reduceIte]
    omega

private theorem rgswDFALayer_ppt :
    let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) encDFATable
    ComputableInPolyTime (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × List (List ℕ)) ×
        List (List ℕ × List ℕ)) × List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) =>
      p.1.1.2.map fun row => cmuxTreeResidues p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.2
        (row.map fun next => p.1.2.getD next
          (List.replicate p.1.1.1.1.1 0, List.replicate p.1.1.1.1.1 0)))
      (encProd (encProd encP (encList encCtResidues)) (encList encRGSWResidues))
      (encList encCtResidues) := by
  let encS := encProd (encProd (encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    encDFATable) (encList encCtResidues)) (encList encRGSWResidues)
  let encR := encProd encS (encList encNat)
  have hdefE : ComputableInPolyTime (fun e : _ =>
      (List.replicate e.1.1.1.1.1.1.1 0, List.replicate e.1.1.1.1.1.1.1 0))
      (encProd encR encNat) encCtResidues := by realize_ppt
  have hgetE : ComputableInPolyTime (fun e : _ => e.1.1.1.2.getD e.2
      (List.replicate e.1.1.1.1.1.1.1 0, List.replicate e.1.1.1.1.1.1.1 0))
      (encProd encR encNat) encCtResidues := (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetElem?_binary_with (by realize_ppt) (by realize_ppt))
    hdefE).of_enc_eq fun _ => congrArg encCtResidues (List.getD_eq_getElem?_getD ..).symm
  have hmapR := ComputableInPolyTime.mapWith hgetE .id' (ComputableInPolyTime.snd _ _)
  have hcmuxR : ComputableInPolyTime (fun r : _ => cmuxTreeResidues r.1.1.1.1.1.1 r.1.1.1.1.1.2
      r.1.1.1.1.2.1 r.1.1.1.1.2.2 r.1.2 (r.2.map fun next => r.1.1.2.getD next
        (List.replicate r.1.1.1.1.1.1 0, List.replicate r.1.1.1.1.1.1 0))) encR encCtResidues :=
    computableInPolyTime_cmuxTreeResidues
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hmapR
  exact ComputableInPolyTime.mapWith hcmuxR .id'
    (by realize_ppt : ComputableInPolyTime (fun p : _ => p.1.1.2) encS encDFATable)

/-- `rgswDFAEvalResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, `step`, `q₀`, `out`, and `stream`. -/
@[fun_prop]
theorem computableInPolyTime_rgswDFAEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ q₀ : α → ℕ} {step : α → List (List ℕ)} {out : α → List ℕ}
    {stream : α → List (List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hstep : ComputableInPolyTime step enc encDFATable)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hout : ComputableInPolyTime out enc (encList encNat))
    (hstream : ComputableInPolyTime stream enc (encList (encList encRGSWResidues))) :
    ComputableInPolyTime (fun x => rgswDFAEvalResidues (d x) (q x) (b x) (ℓ x)
      (step x) (q₀ x) (out x) (stream x)) enc encCtResidues := by
  let B x := 3 * (d x * (2 * (encNat (q x)).length + 1)) +
    2 * ((encList encNat (out x)).length + (encNat (q x)).length) + 4
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hoB := hout.polyBounded_length
  have hsB := hstep.polyBounded_length
  have hdefZ : ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by realize_ppt
  have hinit := ComputableInPolyTime.mapWith (by realize_ppt : ComputableInPolyTime
      (fun p : α × ℕ => if d p.1 = 0 then ([], [])
        else (List.replicate (d p.1) 0, (p.2 % q p.1) :: List.replicate (d p.1 - 1) 0))
      (encProd enc encNat) encCtResidues) .id' hout
  have hrev := (ComputableInPolyTime.listReverse (encList encRGSWResidues)).comp hstream
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) encDFATable
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := encP)
    (encA := encList encRGSWResidues) (encL := encList (encList encRGSWResidues))
    (encB := encList encCtResidues) (par := fun x => (((d x, q x), (b x, ℓ x)), step x))
    (list := fun x => (stream x).reverse)
    (init := fun x => (out x).map fun v => if d x = 0 then ([], [])
      else (List.replicate (d x) 0, (v % q x) :: List.replicate (d x - 1) 0))
    (step := fun (((d', q'), (b', ℓ')), stp) cur sel => stp.map fun row =>
      cmuxTreeResidues d' q' b' ℓ' sel
        (row.map fun next => cur.getD next (List.replicate d' 0, List.replicate d' 0)))
    (by realize_ppt) hrev hinit rgswDFALayer_ppt
    (fun x cur => cur.length ≤ max (out x).length (step x).length ∧
      ∀ c ∈ cur, (encCtResidues c).length ≤ B x)
    (fun x => ⟨by simp, fun c hc => (List.mem_map.mp hc).elim fun _ ⟨hv, h⟩ =>
      h ▸ rgswTriv_enc_le hv⟩)
    (fun x cur sel _ ⟨_, hcur⟩ => ⟨by simp, fun c hc => by
      have hB : B x = 3 * (d x * (2 * (encNat (q x)).length + 1)) +
          2 * ((encList encNat (out x)).length + (encNat (q x)).length) + 4 := rfl
      obtain ⟨row, _, rfl⟩ := List.mem_map.mp hc
      refine cmuxTreeResidues_enc_le (d x) (q x) (b x) (ℓ x) (B x) sel _ (fun a ha => ?_) (by omega)
      obtain ⟨next, _, rfl⟩ := List.mem_map.mp ha
      rw [List.getD_eq_getElem?_getD]
      cases hget : cur[next]? with
      | some a' => exact hcur a' (List.mem_of_getElem? hget)
      | none =>
        have h1 := length_encList_le_mul encNat (l := List.replicate (d x) 0) (n := d x)
          (b := (encNat (q x)).length) (by simp) fun _ hr =>
            List.eq_of_mem_replicate hr ▸ length_encNat_mono (Nat.zero_le _)
        have hp : (encCtResidues (List.replicate (d x) 0, List.replicate (d x) 0)).length ≤
            2 * (encList encNat (List.replicate (d x) 0)).length + 1 +
              (encList encNat (List.replicate (d x) 0)).length := by enc_len [encCtResidues]
        rw [Option.getD_none]
        omega⟩)
    (size := fun x => max (out x).length (step x).length * (2 * B x + 1))
    (by growth_poly) (fun x cur ⟨hlen, hbd⟩ => length_encList_le_mul encCtResidues hlen hbd)
  exact (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetElem?_binary_with hfold hq₀) hdefZ).of_enc_eq fun x =>
      congrArg encCtResidues (List.getD_eq_getElem?_getD ..).symm

/-- `lweDFATransitionLUTResidues` is computable in uniform polynomial time with unary `d` and binary
`q` and `step`. -/
@[fun_prop]
theorem computableInPolyTime_lweDFATransitionLUTResidues {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {step : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hstep : ComputableInPolyTime step enc encDFATable) :
    ComputableInPolyTime (fun x => lweDFATransitionLUTResidues (d x) (q x) (step x))
      enc (encList encNat) := by
  unfold lweDFATransitionLUTResidues
  let encQ := encProd enc encNat
  have hstep1 := hstep.comp (ComputableInPolyTime.fst enc encNat)
  have hq1 := hq.comp (ComputableInPolyTime.fst enc encNat)
  have hnil : ComputableInPolyTime (fun _ : α × ℕ => ([] : List ℕ)) encQ (encList encNat) := by
    realize_ppt
  have hzero : ComputableInPolyTime (fun _ : α × ℕ => 0) encQ encNat := by realize_ppt
  have hA := (ComputableInPolyTime.length_list_binary encNat).comp
    (ComputableInPolyTime.listHeadDWithInput hstep1 hnil)
  have hnum := (ComputableInPolyTime.length_list_binary (encList encNat)).comp hstep1
  have htot := ComputableInPolyTime.binary_mul.comp (hnum.prod hA)
  have hidx := ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.snd enc encNat).prod htot))
    (by realize_ppt : ComputableInPolyTime (fun p : α × ℕ => d p.1) encQ encNat)
  have hrow := (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetElem?_binary_with hstep1
      (ComputableInPolyTime.binary_div' hidx hA)) hnil).of_enc_eq fun _ =>
        congrArg (encList encNat) List.getD_eq_getElem?_getD.symm
  have hnext := (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetElem?_binary_with hrow
      (ComputableInPolyTime.binary_mod' hidx hA)) hzero).of_enc_eq fun _ =>
        congrArg encNat List.getD_eq_getElem?_getD.symm
  have htwo : ComputableInPolyTime (fun _ : α × ℕ => 2) encQ encNat := by realize_ppt
  have hthen := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul.comp
    (hnext.prod (ComputableInPolyTime.binary_div' hq1
      (ComputableInPolyTime.binary_mul.comp (htwo.prod htot))))) hq1
  have hval : ComputableInPolyTime (fun p : α × ℕ =>
      let total := (step p.1).length * ((step p.1).headD []).length
      let A := ((step p.1).headD []).length
      let idx := p.2 * total / d p.1
      if idx < total then
        (((step p.1).getD (idx / A) []).getD (idx % A) 0 * (q p.1 / (2 * total))) % q p.1
      else 0) encQ encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hidx htot) hthen hzero).of_enc_eq
      fun p => by
        by_cases h1 : p.2 * ((step p.1).length * ((step p.1).head?.getD []).length) / d p.1 <
            (step p.1).length * ((step p.1).head?.getD []).length
        · simp [h1]
        · simp [h1]
  exact ComputableInPolyTime.mapWith hval ComputableInPolyTime.id'
    (ComputableInPolyTime.range_binary.comp hd)

/-- `lweDFAEvalResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b_g`, `b_ks`, `ℓ_br`, `ℓ_ks`, `step`, `q₀`, `bk`, `ksk`, and `stream`. -/
@[fun_prop]
theorem computableInPolyTime_lweDFAEvalResidues {α : Type} {enc : α ↪ List Bool}
    {d q b_g b_ks ℓ_br ℓ_ks q₀ : α → ℕ} {step : α → List (List ℕ)}
    {bk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {stream : α → List (List ℕ × ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb_g : ComputableInPolyTime b_g enc encNat)
    (hb_ks : ComputableInPolyTime b_ks enc encNat)
    (hℓ_br : ComputableInPolyTime ℓ_br enc encNat)
    (hℓ_ks : ComputableInPolyTime ℓ_ks enc encNat)
    (hstep : ComputableInPolyTime step enc encDFATable)
    (hq₀ : ComputableInPolyTime q₀ enc encNat)
    (hbk : ComputableInPolyTime bk enc encBKResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hstream : ComputableInPolyTime stream enc (encList encLWECtResidues)) :
    ComputableInPolyTime
      (fun x => lweDFAEvalResidues (d x) (q x) (b_g x) (b_ks x) (ℓ_br x) (ℓ_ks x)
        (step x) (q₀ x) (bk x) (ksk x) (stream x))
      enc encLWECtResidues := by
  let lut x := lweDFATransitionLUTResidues (d x) (q x) (step x)
  let B x := 2 * ((bk x).length * (2 * (encNat (q x)).length + 1)) + 1 + (encNat (q x)).length
  have hqB := hq.polyBounded_length
  have hnB : PolyBounded (fun x => (enc x).length) (fun x => (bk x).length) := by
    simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => (bk x).length) enc encUnary
        ).polyBounded_length
  have hlut : ComputableInPolyTime lut enc (encList encNat) :=
    computableInPolyTime_lweDFATransitionLUTResidues hd hq hstep
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encProd (encProd encNat encNat) (encProd (encProd encNat encNat) (encProd encBKResidues
      (encProd encLWEKSKResidues (encList encNat)))))
  have hfold := ComputableInPolyTime.foldlWith_inv (encP := encP)
    (encA := encLWECtResidues) (encL := encList encLWECtResidues) (encB := encLWECtResidues)
    (par := fun x =>
      let aSz := ((step x).headD []).length
      let pTot := 2 * ((step x).length * aSz)
      (((d x, q x), (b_g x, b_ks x)),
        ((ℓ_br x, ℓ_ks x), ((aSz, pTot), (bk x, (ksk x, lut x))))))
    (list := stream)
    (init := fun x => (List.replicate (bk x).length 0,
      (q₀ x * (q x / (2 * ((step x).length * ((step x).headD []).length)))) % q x))
    (step := fun (((d', q'), (bg, bks)), ((lbr, lks), ((aSz, pTot), (bk', (ksk', lut')))))
        ct sym =>
      let mask := (List.range bk'.length).map fun i =>
        (aSz * (ct.1.getD i 0 % q') + sym.1.getD i 0 % q') % q'
      let body := (aSz * (ct.2 % q') + sym.2 % q' + q' / (2 * pTot)) % q'
      pbsResidues d' q' bg bks lbr lks bk' ksk' lut' (mask, body))
    (by realize_ppt) hstream (by realize_ppt) (by realize_ppt)
    (fun x ct => ct.1.length ≤ (bk x).length ∧ (∀ v ∈ ct.1, v ≤ q x) ∧ ct.2 ≤ q x)
    (fun x => by
      refine ⟨by simp, fun v hv => by simp [List.eq_of_mem_replicate hv], ?_⟩
      cases hqx : q x with
      | zero => simp
      | succ q' => exact (Nat.mod_lt _ (Nat.succ_pos q')).le)
    (fun x _ _ _ _ => by
      cases hqx : q x with
      | zero =>
        dsimp only
        rw [pbsResidues_q_zero]
        exact ⟨by simp, fun v hv => by simp [List.eq_of_mem_replicate hv], by simp⟩
      | succ q' =>
        refine ⟨by simp [pbsResidues, lweKeySwitchResidues], fun v hv => ?_, ?_⟩
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by
            simpa only [pbsResidues, lweKeySwitchResidues] using hv)
          exact (Nat.mod_lt _ (Nat.succ_pos q')).le
        · have hpos : (0 : ℤ) < ((q' + 1 : ℕ) : ℤ) := by omega
          unfold pbsResidues lweKeySwitchResidues
          exact ((Int.toNat_lt (Int.emod_nonneg _ hpos.ne')).mpr (Int.emod_lt_of_pos _ hpos)).le)
    (size := B) (by growth_poly) (fun x _ ⟨h1, h2, h3⟩ => encLWECt_bound_le h1 h2 h3)
  exact hfold

/-! ### 4. Closed Non-Degenerate, Boundary, and Separation Witnesses -/

-- Active 3-state binary mod-3 DFA witness: `rgswDFAEvalResidues` (`d = 2, q = 16, b = 2, ℓ = 2,
-- k = 1, L = 3` on `110₂ = 6` -> `([13, 12], [1, 13])` and `101₂ = 5` -> `([13, 9], [15, 5])`),
-- `lweDFATransitionLUTResidues` (`d = 6, q = 17` -> `[0, 1, 2, 0, 1, 2]`), and `lweDFAEvalResidues`
-- (`d = 4, n = 1, q = 25` -> `([7], 1)`).
private def dfaMod3Trans : Fin 3 → Fin 2 → Fin 3 :=
  fun st a => ⟨(2 * st.val + a.val) % 3, by omega⟩

private def dfaActiveRGSW (m : ℕ) : RGSWCiphertext 2 16 2 :=
  ⟨fun j => ⟨Negacyclic.ofCoeffs ![j.val + 1, m + 2], Negacyclic.ofCoeffs ![3, j.val + m + 1]⟩,
   fun j => ⟨Negacyclic.ofCoeffs ![2, j.val + m + 3], Negacyclic.ofCoeffs ![j.val + 4, 5]⟩⟩

private def dfaActiveBK : Fin 1 → RGSWCiphertext 4 25 2 :=
  ![⟨![⟨Negacyclic.ofCoeffs ![1, 2, 0, 1], Negacyclic.ofCoeffs ![3, 1, 2, 4]⟩,
       ⟨Negacyclic.ofCoeffs ![2, 1, 1, 0], Negacyclic.ofCoeffs ![1, 3, 2, 2]⟩],
     ![⟨Negacyclic.ofCoeffs ![2, 0, 1, 3], Negacyclic.ofCoeffs ![4, 2, 1, 1]⟩,
       ⟨Negacyclic.ofCoeffs ![1, 2, 0, 2], Negacyclic.ofCoeffs ![3, 1, 4, 2]⟩]⟩]

private def dfaActiveKSK : LWEKeySwitchKey 4 1 25 2 :=
  ⟨![![⟨![1], 2⟩, ⟨![1], 3⟩], ![⟨![2], 3⟩, ⟨![2], 4⟩],
     ![⟨![3], 1⟩, ⟨![2], 2⟩], ![⟨![1], 4⟩, ⟨![3], 1⟩]]⟩

private example :
    let stepR := List.ofFn fun st : Fin 3 => List.ofFn fun a : Fin 2 => (dfaMod3Trans st a).val
    let out : Fin 3 → ZMod 16 := ![1, 3, 5]
    let str6 : Fin 3 → Fin 1 → RGSWCiphertext 2 16 2 :=
      ![fun _ => dfaActiveRGSW 1, fun _ => dfaActiveRGSW 1, fun _ => dfaActiveRGSW 0]
    let str5 : Fin 3 → Fin 1 → RGSWCiphertext 2 16 2 :=
      ![fun _ => dfaActiveRGSW 1, fun _ => dfaActiveRGSW 0, fun _ => dfaActiveRGSW 1]
    let lweStr : Fin 2 → LWECiphertext 1 25 := ![⟨![1], 5⟩, ⟨![3], 4⟩]
    let mkR m := ([([1, m + 2], [3, m + 1]), ([2, m + 2], [3, m + 2])],
      [([2, m + 3], [4, 5]), ([2, m + 4], [5, 5])])
    let bkR := [([([1, 2, 0, 1], [3, 1, 2, 4]), ([2, 1, 1, 0], [1, 3, 2, 2])],
      [([2, 0, 1, 3], [4, 2, 1, 1]), ([1, 2, 0, 2], [3, 1, 4, 2])])]
    let kskR := [[([1], 2), ([1], 3)], [([2], 3), ([2], 4)],
      [([3], 1), ([2], 2)], [([1], 4), ([3], 1)]]
    lweDFATransitionLUTResidues 6 17 stepR = [0, 1, 2, 0, 1, 2] ∧
      rgswDFAEvalResidues 2 16 2 2 stepR 0 [1, 3, 5] [[mkR 1], [mkR 1], [mkR 0]] =
        ([13, 12], [1, 13]) ∧
      rgswDFAEvalResidues 2 16 2 2 stepR 0 [1, 3, 5] [[mkR 1], [mkR 0], [mkR 1]] =
        ([13, 9], [15, 5]) ∧
      rgswDFAEvalResidues 2 16 2 2 stepR 0 (List.ofFn fun s => (out s).val)
          (List.ofFn fun t => List.ofFn fun lvl => rgswResidues (str6 t lvl)) =
        ctResidues (rgswDFAEval 2 dfaMod3Trans ⟨0, by decide⟩ out str6) ∧
      lweDFAEvalResidues 4 25 2 2 2 2 stepR 0 bkR kskR [([1], 5), ([3], 4)] = ([7], 1) ∧
      lweDFAEvalResidues 4 25 2 2 2 2 stepR 0 (bkResidues dfaActiveBK)
          (lweKSKResidues dfaActiveKSK) (List.ofFn fun t => lweCtResidues (lweStr t)) =
        lweCtResidues (lweDFAEval 2 2 dfaMod3Trans ⟨0, by decide⟩ dfaActiveBK dfaActiveKSK
          lweStr) ∧
      (∀ t, List.ofFn (fun lvl => rgswResidues (str6 t lvl)) =
        [[mkR 1], [mkR 1], [mkR 0]].getD t.val []) ∧
      (∀ t, List.ofFn (fun lvl => rgswResidues (str5 t lvl)) =
        [[mkR 1], [mkR 0], [mkR 1]].getD t.val []) ∧
      bkResidues dfaActiveBK = bkR ∧ lweKSKResidues dfaActiveKSK = kskR := by
  intro stepR out str6 str5 lweStr mkR bkR kskR
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    rgswDFAEvalResidues_eq (k := 1) 2 (fun _ _ _ _ _ => by decide) dfaMod3Trans ⟨0, by decide⟩
      out str6,
    by decide +kernel,
    lweDFAEvalResidues_eq 2 2 dfaMod3Trans ⟨0, by decide⟩ dfaActiveBK dfaActiveKSK lweStr,
    fun t => by fin_cases t <;> decide +kernel,
    fun t => by fin_cases t <;> decide +kernel,
    by decide +kernel, by decide +kernel⟩

-- Degenerate and zero-collapse boundaries (`L = 0`, `k = 0`, `d = 0`, `b = 0`, `ℓ = 0`, `A = 0`,
-- `q = 0`, `q = 1`).
private example :
    let zstep : Fin 2 → Fin 2 → Fin 2 := fun _ _ => 0
    let zout : Fin 2 → ZMod 0 := ![5, 7]
    let zsel : Fin 1 → Fin 1 → RGSWCiphertext 1 0 1 := fun _ _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zbk : Fin 1 → RGSWCiphertext 1 0 1 := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zksk : LWEKeySwitchKey 1 1 0 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    let zbk1 : Fin 1 → RGSWCiphertext 1 1 1 := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let zksk1 : LWEKeySwitchKey 1 1 1 1 := ⟨fun _ _ => ⟨0, 0⟩⟩
    rgswDFAEvalResidues 1 0 1 1 [[0, 0], [0, 0]] 0 [5, 7] [] = ([0], [5]) ∧
      rgswDFAEvalResidues 0 0 1 1 [[0, 0], [0, 0]] 0 [5, 7] [] = ([], []) ∧
      rgswDFAEvalResidues 1 0 1 1 [[0], [0]] 0 [5, 7] [[]] = ([0], [5]) ∧
      rgswDFAEvalResidues 1 0 0 1 [[0, 0], [0, 0]] 0 [5, 7] [[([], [])]] =
        ctResidues (rgswDFAEval (k := 1) 0 zstep ⟨0, by decide⟩ zout zsel) ∧
      lweDFATransitionLUTResidues 0 0 [[0, 0]] = [] ∧
      lweDFATransitionLUTResidues 2 0 [[], []] = [0, 0] ∧
      lweDFAEvalResidues 1 0 1 1 1 1 [[0, 0], [0, 0]] 0 (bkResidues zbk) (lweKSKResidues zksk)
          [([1], 2)] = ([0], 0) ∧
      lweDFAEvalResidues 1 1 1 1 1 1 [[0, 0], [0, 0]] 0 (bkResidues zbk1) (lweKSKResidues zksk1)
          [([0], 0)] = ([0], 0) := by
  intro zstep zout zsel zbk zksk zbk1 zksk1
  exact ⟨by decide, by decide, by decide,
    rgswDFAEvalResidues_eq (k := 1) 0 (fun _ _ _ hb => absurd rfl hb) zstep ⟨0, by decide⟩
      zout zsel,
    by decide, by decide, by decide, by decide⟩

-- Separation counterexample backing `L ≠ 0 → k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q` in
-- `rgswDFAEvalResidues_eq` (`L = k = d = b = ℓ = 1, q = 0`).
private example :
    let step : Fin 2 → Fin 2 → Fin 2 := fun _ _ => 0
    let out : Fin 2 → ZMod 0 := ![1, 0]
    let sel : Fin 1 → Fin 1 → RGSWCiphertext 1 0 1 := fun _ _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    rgswDFAEvalResidues 1 0 1 1 [[0, 0], [0, 0]] 0 [1, 0]
        (List.ofFn fun t => List.ofFn fun lvl => rgswResidues (sel t lvl)) ≠
      ctResidues (rgswDFAEval 1 step ⟨0, by decide⟩ out sel) := by
  intro step out sel h
  have hlen := congrArg (fun p => p.2.length) h
  simp [rgswDFAEvalResidues, cmuxTreeResidues, ctResidues, polyResidues] at hlen

end Cslib.Crypto.RLWE.TFHE
