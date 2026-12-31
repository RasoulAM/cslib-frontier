/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.NativeParams
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative.PolyTime

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for TFHE Radix Select, Equality, Multiplication, and Division

Umbrella module re-exporting the native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for the multi-limb
radix-`B` selection, comparison, equality, multiplication, and restoring radix-`2 ^ w` division
operations in `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMul` and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixDiv`, together with the composed
evaluation-to-phase pipeline (`tfheRadixMulDivPhaseResidues`):

* `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative.Core`: the 11 component
  native definitions and the 11 exact `*_eq` theorems (with `2 ≤ B` on `mask`, `eq`, `mulLimb`,
  `mulMod`, and `mul`, and `n` derived from `A.headD` on `tfheRadixDivModResidues`).
* `CslibFrontier.Crypto.Computational.RLWE.TFHE.RadixMulDivNative.PolyTime`: the 11 component
  `@[fun_prop]` `ComputableInPolyTime` witnesses (unary `d`, `ℓ_out`, `n` only on
  `tfheRadixEqResidues` and `tfheRadixMulModResidues`, and `m` on `tfheRadixMulModResidues`;
  binary `q`, `B`, `w`, `b_*`, `ℓ_br`, `ℓ_ks`, `ℓ_pf`, keys, and ciphertexts).
* This module defines `TFHERadixMulDivPhases`, `encTFHERadixMulDivPhases`, and
  `tfheRadixMulDivPhaseResidues` (deriving `n` from `s.length`), proves
  `tfheRadixMulDivPhaseResidues_eq` and `computableInPolyTime_tfheRadixMulDivPhaseResidues`, and
  adds concrete active nonzero-mask witnesses, degenerate boundary agreements (including `q = 0`,
  `B = 1`, and even `q < 2 * B`), and `Odd q` separation examples (`q = 6`, `b_pf = 2`) for all 12
  operations.

## Scope

Noise bounds, failure probabilities, signed multiplication/division, and security claims belong to
separate modules. The composed pipeline and its component theorems are collected in
`CslibFrontierResults.Entries.TFHERadixMulDivNative`.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.TFHERadixMulDivPhases`: output phase record for `max`, `min`, `eq`,
  `mul`, and `divMod`.
* `Cslib.Crypto.RLWE.TFHE.encTFHERadixMulDivPhases`: framed binary encoding of
  `TFHERadixMulDivPhases` via `enc_structure`.
* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulDivPhaseResidues`: composed native evaluation-to-phase
  pipeline deriving `n` from `s.length`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.tfheRadixMulDivPhaseResidues_eq`: exact phase agreement with
  `tfheRadixMax`, `tfheRadixMin`, `tfheRadixEq`, `tfheRadixMul`, and `tfheRadixDivMod` under the
  component `Odd q` guards (no separate `0 < q` guard).
* `Cslib.Crypto.RLWE.TFHE.computableInPolyTime_tfheRadixMulDivPhaseResidues`: uniform `@[fun_prop]`
  polynomial-time witness with unary `d` and `TFHECircuitBootParams.ellOut`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology – ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3–33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology – CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75–92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Composed Phase Pipeline -/

/-- Native phase outputs of the composed radix `max`, `min`, `eq`, `mul`, and `divMod`
pipeline. -/
@[ext] structure TFHERadixMulDivPhases where
  /-- Exact phases of `tfheRadixMax`. -/
  maxPhases : List ℕ
  /-- Exact phases of `tfheRadixMin`. -/
  minPhases : List ℕ
  /-- Exact phase of `tfheRadixEq`. -/
  eqPhase : ℕ
  /-- Exact phases of `tfheRadixMul`. -/
  mulPhases : List ℕ
  /-- Exact phases of the quotient limbs of `tfheRadixDivMod`. -/
  divQuotPhases : List ℕ
  /-- Exact phases of the remainder limbs of `tfheRadixDivMod`. -/
  divRemPhases : List ℕ
  deriving DecidableEq

/-- Binary encoding of `TFHERadixMulDivPhases` via `enc_structure`. -/
enc_structure encTFHERadixMulDivPhases : TFHERadixMulDivPhases where
  maxPhases : (encList encNat), minPhases : (encList encNat), eqPhase : encNat,
  mulPhases : (encList encNat), divQuotPhases : (encList encNat), divRemPhases : (encList encNat)

/-- Composed native radix `max`, `min`, `eq`, `mul`, and `divMod` evaluation followed by
`lwePhaseResidues`. Derives mask dimension `n` from `s.length`. -/
@[expose] def tfheRadixMulDivPhaseResidues (d q B w : ℕ) (p : TFHECircuitBootParams)
    (cbk : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)))
    (ksk : List (List (List ℕ × ℕ)))
    (A C : List (List ℕ × ℕ)) (s : List ℕ) : TFHERadixMulDivPhases :=
  let n := s.length
  let mx := tfheRadixMaxResidues d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A C
  let mn := tfheRadixMinResidues d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A C
  let eq := tfheRadixEqResidues n d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A C
  let ml := tfheRadixMulResidues d q B p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A C
  let dv := tfheRadixDivModResidues d q w p.bBr p.bKs p.bPf p.bOut
    p.ellBr p.ellKs p.ellPf p.ellOut cbk ksk A C
  ⟨mx.map (lwePhaseResidues q s), mn.map (lwePhaseResidues q s),
    lwePhaseResidues q s eq, ml.map (lwePhaseResidues q s),
    dv.1.map (lwePhaseResidues q s), dv.2.map (lwePhaseResidues q s)⟩

private theorem mulDiv_q_zero_masks {n d ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (cbk : CircuitBootKey n d 0 ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n 0 ℓ_ks)
    (A C : Fin k → LWECiphertext n 0) :
    (∀ ct_b (X Y : Fin k → LWECiphertext n 0) i,
      ((tfheRadixSelect B b_br b_ks b_pf b_out ℓ_out cbk ksk ct_b X Y).get i).mask = 0) ∧
    (tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C).mask = 0 ∧
    (∀ i, ((tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A C).get i).mask = 0) ∧
    (∀ i, ((tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A C).1.get i).mask = 0) ∧
    (∀ i, ((tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A C).2.get i).mask = 0) := by
  have hl (M : ℕ) (g : ℕ → ℕ) : radixLUT M d 0 g = fun _ => 0 := funext fun _ => by simp [radixLUT]
  have hlc (M v : ℕ) : lweConst (n := n) M 0 v = ⟨0, 0⟩ := by simp [lweConst]
  have hadd {m : ℕ} (M : ℕ) (X Y : Fin m → LWECiphertext n 0) (c : LWECiphertext n 0) (j) :
      (tfheRadixAdd M b_br b_ks b_pf b_out ℓ_out cbk ksk X Y c).1 j = ⟨0, 0⟩ :=
    Nat.rec (fun _ _ _ j => j.elim0) (fun _ ih _ _ _ => Fin.lastCases
      (by simp [tfheRadixAdd, materializeLWECt_eq, hl, fullDomainPBS_zero_lut])
      (fun j => by simp [tfheRadixAdd, ih])) m X Y c j
  refine ⟨fun _ _ _ _ => by simp [tfheRadixSelect, materializeLWECt_eq, hl, fullDomainPBS_zero_lut],
    by cases k <;> simp [tfheRadixEq, materializeLWECt_eq, hl, hlc, fullDomainPBS_zero_lut],
    fun i => ?_, ?_⟩
  · cases k with
    | zero => exact i.elim0
    | succ _ =>
      simpa [tfheRadixMul, tfheRadixMulMod, Fin.foldl_succ_last, Vector.get_ofFn] using
        congrArg LWECiphertext.mask (hadd B _ _ _ i)
  · by_cases hwk : w * k = 0
    · simp [tfheRadixDivMod, hwk, hlc]
    · have hlast {α : Type} {m : ℕ} {P : α → Prop} (f : α → Fin m → α) (init : α)
          (hm : 0 < m) (hf : ∀ a r, P (f a r)) : P (Fin.foldl m f init) := by
        cases m with
        | zero => exact absurd hm (lt_irrefl 0)
        | succ _ =>
          rw [Fin.foldl_succ_last]
          exact hf _ _
      dsimp only [tfheRadixDivMod]
      rw [ite_eq_right hwk]
      exact hlast (P := fun st : Vector (LWECiphertext n 0) k × Vector (LWECiphertext n 0) k =>
          (∀ i, (st.1.get i).mask = 0) ∧ (∀ i, (st.2.get i).mask = 0))
        _ _ (Nat.pos_of_ne_zero hwk) fun _ _ =>
        ⟨fun i => by
            simpa only [tfheRadixDivModStep, Vector.get_ofFn] using
              congrArg LWECiphertext.mask (hadd (2 ^ w) _ _ _ i),
          fun _ => by simp [tfheRadixDivModStep, tfheRadixDivModRem, tfheRadixSelect,
            materializeLWECt_eq, hl, fullDomainPBS_zero_lut]⟩

/-- `tfheRadixMulDivPhaseResidues` agrees with the exact phases of `tfheRadixMax`, `tfheRadixMin`,
`tfheRadixEq`, `tfheRadixMul`, and `tfheRadixDivMod` whenever the component `Odd q` guards hold
(with no separate `0 < q` guard). -/
theorem tfheRadixMulDivPhaseResidues_eq {n d q ℓ_br ℓ_ks ℓ_pf k : ℕ} [NeZero d]
    (B w b_br b_ks b_pf b_out ℓ_out : ℕ)
    (hq_odd_sel : k ≠ 0 → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      B ≠ 0 → B ≤ d → 2 * B ≤ q → Odd q)
    (hq_odd_div : k ≠ 0 → 1 ≤ w → ℓ_out ≠ 0 → b_out ≠ 0 → ℓ_pf ≠ 0 → b_pf ≠ 0 →
      2 ^ w ≤ d → 2 * 2 ^ w ≤ q → Odd q)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (A C : Fin k → LWECiphertext n q) (s : Fin n → ZMod q) :
    tfheRadixMulDivPhaseResidues d q B w ⟨b_br, b_ks, b_pf, b_out, ℓ_br, ℓ_ks, ℓ_pf, ℓ_out⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) (polyResidues s) =
      let mx := tfheRadixMax B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
      let mn := tfheRadixMin B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
      let eq := tfheRadixEq B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
      let ml := tfheRadixMul B b_br b_ks b_pf b_out ℓ_out cbk ksk A C
      let dv := tfheRadixDivMod w b_br b_ks b_pf b_out ℓ_out cbk ksk A C
      ⟨List.ofFn fun i => ((mx.get i).phase s).val,
       List.ofFn fun i => ((mn.get i).phase s).val,
       (eq.phase s).val,
       List.ofFn fun i => ((ml.get i).phase s).val,
       List.ofFn fun i => ((dv.1.get i).phase s).val,
       List.ofFn fun i => ((dv.2.get i).phase s).val⟩ := by
  have hof {m} (f : Fin m → LWECiphertext n q) (hz : q = 0 → ∀ i, (f i).mask = 0) :
      (List.ofFn fun i => lweCtResidues (f i)).map (lwePhaseResidues q (polyResidues s)) =
        List.ofFn fun i => ((f i).phase s).val := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn <| funext fun i =>
      lwePhaseResidues_eq_of_mask_eq_zero s _ fun h => hz h i
  rw [tfheRadixMulDivPhaseResidues]
  dsimp only
  rw [show (polyResidues s).length = n by simp [polyResidues],
    tfheRadixMaxResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd_sel,
    tfheRadixMinResidues_eq B b_br b_ks b_pf b_out ℓ_out hq_odd_sel,
    tfheRadixEqResidues_eq B b_br b_ks b_pf b_out ℓ_out
      (fun hk h1 h2 h3 h4 hB2 => hq_odd_sel hk h1 h2 h3 h4 (by omega)),
    tfheRadixMulResidues_eq B b_br b_ks b_pf b_out ℓ_out
      (fun hk h1 h2 h3 h4 hB2 => hq_odd_sel hk h1 h2 h3 h4 (by omega)),
    tfheRadixDivModResidues_eq w b_br b_ks b_pf b_out ℓ_out hq_odd_div]
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨hS, hE, hM, hD1, hD2⟩ := mulDiv_q_zero_masks B w b_br b_ks b_pf b_out ℓ_out cbk ksk A C
    exact TFHERadixMulDivPhases.ext (hof _ fun _ => hS _ _ _) (hof _ fun _ => hS _ _ _)
      (lwePhaseResidues_eq_of_mask_eq_zero s _ fun _ => hE) (hof _ fun _ => hM)
      (hof _ fun _ => hD1) (hof _ fun _ => hD2)
  · exact TFHERadixMulDivPhases.ext (hof _ fun h => absurd h hq0) (hof _ fun h => absurd h hq0)
      (lwePhaseResidues_eq_of_mask_eq_zero s _ fun h => absurd h hq0) (hof _ fun h => absurd h hq0)
      (hof _ fun h => absurd h hq0) (hof _ fun h => absurd h hq0)

/-- `tfheRadixMulDivPhaseResidues` is computable in uniform polynomial time with unary `d` and
`TFHECircuitBootParams.ellOut`, and all other arguments (including `B` and `w`) binary. -/
@[fun_prop]
theorem computableInPolyTime_tfheRadixMulDivPhaseResidues {α : Type} {enc : α ↪ List Bool}
    {d q B w : α → ℕ} {p : α → TFHECircuitBootParams}
    {cbk : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ)) ×
      (List (List (List ℕ × List ℕ)) × List (List ℕ × List ℕ))}
    {ksk : α → List (List (List ℕ × ℕ))}
    {A C : α → List (List ℕ × ℕ)} {s : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hB : ComputableInPolyTime B enc encNat) (hw : ComputableInPolyTime w enc encNat)
    (hp : ComputableInPolyTime p enc encTFHECircuitBootParams)
    (hcbk : ComputableInPolyTime cbk enc encCircuitBootKeyResidues)
    (hksk : ComputableInPolyTime ksk enc encLWEKSKResidues)
    (hA : ComputableInPolyTime A enc (encList encLWECtResidues))
    (hC : ComputableInPolyTime C enc (encList encLWECtResidues))
    (hs : ComputableInPolyTime s enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => tfheRadixMulDivPhaseResidues (d x) (q x) (B x) (w x) (p x)
        (cbk x) (ksk x) (A x) (C x) (s x))
      enc encTFHERadixMulDivPhases := by
  have hn : ComputableInPolyTime (fun x => (s x).length) enc encUnary := by realize_ppt
  have hbBr : ComputableInPolyTime (fun x => (p x).bBr) enc encNat := by realize_ppt
  have hbKs : ComputableInPolyTime (fun x => (p x).bKs) enc encNat := by realize_ppt
  have hbPf : ComputableInPolyTime (fun x => (p x).bPf) enc encNat := by realize_ppt
  have hbOut : ComputableInPolyTime (fun x => (p x).bOut) enc encNat := by realize_ppt
  have heBr : ComputableInPolyTime (fun x => (p x).ellBr) enc encNat := by realize_ppt
  have heKs : ComputableInPolyTime (fun x => (p x).ellKs) enc encNat := by realize_ppt
  have hePf : ComputableInPolyTime (fun x => (p x).ellPf) enc encNat := by realize_ppt
  have heOut : ComputableInPolyTime (fun x => (p x).ellOut) enc encUnary := by realize_ppt
  have hmx := computableInPolyTime_tfheRadixMaxResidues hd hq hB hbBr hbKs hbPf hbOut
    heBr heKs hePf heOut hcbk hksk hA hC
  have hmn := computableInPolyTime_tfheRadixMinResidues hd hq hB hbBr hbKs hbPf hbOut
    heBr heKs hePf heOut hcbk hksk hA hC
  have heq := computableInPolyTime_tfheRadixEqResidues hn hd hq hB hbBr hbKs hbPf hbOut
    heBr heKs hePf heOut hcbk hksk hA hC
  have hml := computableInPolyTime_tfheRadixMulResidues hd hq hB hbBr hbKs hbPf hbOut
    heBr heKs hePf heOut hcbk hksk hA hC
  have hdv := computableInPolyTime_tfheRadixDivModResidues hd hq hw hbBr hbKs hbPf hbOut
    heBr heKs hePf heOut hcbk hksk hA hC
  have hmapPh {l : α → List (List ℕ × ℕ)}
      (hl : ComputableInPolyTime l enc (encList encLWECtResidues)) :
      ComputableInPolyTime (fun x => (l x).map (lwePhaseResidues (q x) (s x)))
        enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (computableInPolyTime_lwePhaseResidues (hq.comp (ComputableInPolyTime.fst _ _))
        (hs.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
      ComputableInPolyTime.id' hl
  have hph1 := hmapPh hmx
  have hph2 := hmapPh hmn
  have hph3 := computableInPolyTime_lwePhaseResidues hq hs heq
  have hph4 := hmapPh hml
  have hph5 := hmapPh ((ComputableInPolyTime.fst _ _).comp hdv)
  have hph6 := hmapPh ((ComputableInPolyTime.snd _ _).comp hdv)
  realize_ppt [tfheRadixMulDivPhaseResidues]

/-! ### 2. Concrete Witnesses, Boundary Agreements, and Guard Separations -/

private def activeCBK5 : CircuitBootKey 1 2 5 1 1 :=
  { bk := fun _ =>
      ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![0, 1]⟩,
       fun _ => ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]⟩⟩
    pfksMask :=
      ⟨fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 0], Negacyclic.ofCoeffs ![0, 1]⟩⟩,
       ⟨fun _ => ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]⟩⟩⟩
    pfksBody :=
      ⟨fun _ => ⟨fun _ => ⟨Negacyclic.ofCoeffs ![0, 1], Negacyclic.ofCoeffs ![1, 0]⟩⟩,
       ⟨fun _ => ⟨Negacyclic.ofCoeffs ![1, 1], Negacyclic.ofCoeffs ![2, 1]⟩⟩⟩ }

private def activeKSK5 : LWEKeySwitchKey 2 1 5 1 := ⟨fun _ _ => ⟨![1], 1⟩⟩

-- Active nonzero-mask witness at odd `q = 5, d = 2, n = 1, B = 2, w = 1, k = 1, s = [2]`.
private example :
    let cbk := circuitBootKeyResidues activeCBK5
    let ksk := lweKSKResidues activeKSK5
    let A : Fin 1 → LWECiphertext 1 5 := ![⟨![1], 3⟩]
    let C : Fin 1 → LWECiphertext 1 5 := ![⟨![2], 1⟩]
    let aR := List.ofFn fun i => lweCtResidues (A i)
    let cR := List.ofFn fun i => lweCtResidues (C i)
    tfheRadixMaxResidues 2 5 2 1 1 1 1 1 1 1 1 cbk ksk aR cR = [([0], 3)] ∧
    tfheRadixMinResidues 2 5 2 1 1 1 1 1 1 1 1 cbk ksk aR cR = [([0], 3)] ∧
    tfheRadixEqResidues 1 2 5 2 1 1 1 1 1 1 1 1 cbk ksk aR cR = ([3], 4) ∧
    tfheRadixMulResidues 2 5 2 1 1 1 1 1 1 1 1 cbk ksk aR cR = [([0], 0), ([0], 1)] ∧
    tfheRadixDivModResidues 2 5 1 1 1 1 1 1 1 1 1 cbk ksk aR cR = ([([0], 0)], [([0], 2)]) ∧
    tfheRadixMulDivPhaseResidues 2 5 2 1 ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ cbk ksk aR cR [2] =
      TFHERadixMulDivPhases.mk [3] [3] 3 [0, 1] [0] [2] ∧
    (let mx := tfheRadixMax 2 1 1 1 1 1 activeCBK5 activeKSK5 A C
     let mn := tfheRadixMin 2 1 1 1 1 1 activeCBK5 activeKSK5 A C
     let eq := tfheRadixEq 2 1 1 1 1 1 activeCBK5 activeKSK5 A C
     let ml := tfheRadixMul 2 1 1 1 1 1 activeCBK5 activeKSK5 A C
     let dv := tfheRadixDivMod 1 1 1 1 1 1 activeCBK5 activeKSK5 A C
     TFHERadixMulDivPhases.mk
       (List.ofFn fun i => ((mx.get i).phase ![2]).val)
       (List.ofFn fun i => ((mn.get i).phase ![2]).val)
       (eq.phase ![2]).val
       (List.ofFn fun i => ((ml.get i).phase ![2]).val)
       (List.ofFn fun i => ((dv.1.get i).phase ![2]).val)
       (List.ofFn fun i => ((dv.2.get i).phase ![2]).val) =
      TFHERadixMulDivPhases.mk [3] [3] 3 [0, 1] [0] [2]) := by
  have hph : tfheRadixMulDivPhaseResidues 2 5 2 1 ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
      (circuitBootKeyResidues activeCBK5) (lweKSKResidues activeKSK5)
      (List.ofFn fun i => lweCtResidues ((![⟨![1], 3⟩] : Fin 1 → LWECiphertext 1 5) i))
      (List.ofFn fun i => lweCtResidues ((![⟨![2], 1⟩] : Fin 1 → LWECiphertext 1 5) i))
      (polyResidues (![2] : Fin 1 → ZMod 5)) =
      TFHERadixMulDivPhases.mk [3] [3] 3 [0, 1] [0] [2] := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  exact (tfheRadixMulDivPhaseResidues_eq 2 1 1 1 1 1 1
    (fun _ _ _ _ _ _ _ _ => ⟨2, rfl⟩) (fun _ _ _ _ _ _ _ _ => ⟨2, rfl⟩) _ _ _ _ _).symm.trans hph

-- Boundary agreements covering `k = 0`, `m = 0`, `w = 0`, `B = 1`, `q = 0`, `d < B`, and
-- `q < 2 * B` (including `q = 0` on `tfheRadixMulDivPhaseResidues_eq` with no `0 < q` guard).
private def zcbk (q : ℕ) : CircuitBootKey 1 2 q 1 1 :=
  { bk := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    pfksMask := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    pfksBody := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩ }

private def zksk (q : ℕ) : LWEKeySwitchKey 2 1 q 1 := ⟨fun _ _ => ⟨0, 0⟩⟩

private theorem boundary_phase_q0 (cbk : CircuitBootKey 1 2 0 1 1) (ksk : LWEKeySwitchKey 2 1 0 1)
    (A C : Fin 1 → LWECiphertext 1 0) (s : Fin 1 → ZMod 0) :
    tfheRadixMulDivPhaseResidues 2 0 2 1 ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
        (circuitBootKeyResidues cbk) (lweKSKResidues ksk)
        (List.ofFn fun i => lweCtResidues (A i))
        (List.ofFn fun i => lweCtResidues (C i)) (polyResidues s) =
      let mx := tfheRadixMax 2 1 1 1 1 1 cbk ksk A C
      let mn := tfheRadixMin 2 1 1 1 1 1 cbk ksk A C
      let eq := tfheRadixEq 2 1 1 1 1 1 cbk ksk A C
      let ml := tfheRadixMul 2 1 1 1 1 1 cbk ksk A C
      let dv := tfheRadixDivMod 1 1 1 1 1 1 cbk ksk A C
      ⟨List.ofFn fun i => ((mx.get i).phase s).val,
       List.ofFn fun i => ((mn.get i).phase s).val,
       (eq.phase s).val,
       List.ofFn fun i => ((ml.get i).phase s).val,
       List.ofFn fun i => ((dv.1.get i).phase s).val,
       List.ofFn fun i => ((dv.2.get i).phase s).val⟩ :=
  tfheRadixMulDivPhaseResidues_eq 2 1 1 1 1 1 1
    (fun _ _ _ _ _ _ _ h => by omega) (fun _ _ _ _ _ _ _ h => by omega) cbk ksk A C s

private example :
    let zct (q : ℕ) : Fin 1 → LWECiphertext 1 q := ![⟨![0], 0⟩]
    let e (q : ℕ) : Fin 0 → LWECiphertext 1 q := Fin.elim0
    (tfheRadixEqResidues 1 2 6 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [] [] = lweCtResidues (tfheRadixEq 2 1 1 1 1 1 (zcbk 6) (zksk 6)
          (e 6) (e 6))) ∧
    (tfheRadixMulModResidues 1 0 2 6 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] =
      List.ofFn fun i => lweCtResidues ((tfheRadixMulMod (m := 0) 2 1 1 1 1 1 (zcbk 6) (zksk 6)
        (zct 6) (zct 6)).get i)) ∧
    (tfheRadixMulLimbResidues 2 6 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] ([0], 0) =
      List.ofFn fun i => lweCtResidues ((tfheRadixMulLimb 1 1 1 1 1 1 (zcbk 6) (zksk 6)
        (zct 6) ⟨![0], 0⟩).get i)) ∧
    (tfheRadixDivModResidues 2 6 0 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] =
      (let r := tfheRadixDivMod 0 1 1 1 1 1 (zcbk 6) (zksk 6) (zct 6) (zct 6)
       (List.ofFn fun i => lweCtResidues (r.1.get i),
        List.ofFn fun i => lweCtResidues (r.2.get i)))) ∧
    (tfheRadixSelectResidues 2 6 3 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) ([0], 0) [([0], 0)] [([0], 0)] =
      List.ofFn fun i => lweCtResidues ((tfheRadixSelect 3 1 1 1 1 1 (zcbk 6) (zksk 6)
        ⟨![0], 0⟩ (zct 6) (zct 6)).get i)) ∧
    (tfheRadixMulDivPhaseResidues 2 0 2 1 ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
        (circuitBootKeyResidues (zcbk 0)) (lweKSKResidues (zksk 0)) [([0], 0)] [([0], 0)] [0] =
      let mx := tfheRadixMax 2 1 1 1 1 1 (zcbk 0) (zksk 0) (zct 0) (zct 0)
      let mn := tfheRadixMin 2 1 1 1 1 1 (zcbk 0) (zksk 0) (zct 0) (zct 0)
      let eq := tfheRadixEq 2 1 1 1 1 1 (zcbk 0) (zksk 0) (zct 0) (zct 0)
      let ml := tfheRadixMul 2 1 1 1 1 1 (zcbk 0) (zksk 0) (zct 0) (zct 0)
      let dv := tfheRadixDivMod 1 1 1 1 1 1 (zcbk 0) (zksk 0) (zct 0) (zct 0)
      ⟨List.ofFn fun i => ((mx.get i).phase ![0]).val,
       List.ofFn fun i => ((mn.get i).phase ![0]).val, (eq.phase ![0]).val,
       List.ofFn fun i => ((ml.get i).phase ![0]).val,
       List.ofFn fun i => ((dv.1.get i).phase ![0]).val,
       List.ofFn fun i => ((dv.2.get i).phase ![0]).val⟩) :=
  ⟨tfheRadixEqResidues_eq 2 1 1 1 1 1 (fun h => absurd rfl h) (zcbk 6) (zksk 6)
      Fin.elim0 Fin.elim0,
   tfheRadixMulModResidues_eq 2 1 1 1 1 1 (fun h => absurd rfl h) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   tfheRadixMulLimbResidues_eq 1 1 1 1 1 1 (fun _ h => by omega) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ⟨![0], 0⟩,
   tfheRadixDivModResidues_eq 0 1 1 1 1 1 (fun _ h => by omega) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   tfheRadixSelectResidues_eq 3 1 1 1 1 1 (fun _ _ _ _ _ _ h => by omega) (zcbk 6) (zksk 6)
      ⟨![0], 0⟩ ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   boundary_phase_q0 (zcbk 0) (zksk 0) ![⟨![0], 0⟩] ![⟨![0], 0⟩] ![0]⟩

-- Boundary agreements at even `q = 6` with `B = 1` (`mask`, `eq`, `mulMod`, `mul`) and at nonzero
-- even `q = 2 < 2 * B` (`B = 2`, `d = 2`).
private example :
    let zct (q : ℕ) : Fin 1 → LWECiphertext 1 q := ![⟨![0], 0⟩]
    (tfheMaskLimbResidues 2 6 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) ([0], 0) ([0], 0) =
      lweCtResidues (tfheMaskLimb 1 1 1 1 1 1 (zcbk 6) (zksk 6) ⟨![0], 0⟩ ⟨![0], 0⟩)) ∧
    (tfheRadixEqResidues 1 2 6 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] =
      lweCtResidues (tfheRadixEq 1 1 1 1 1 1 (zcbk 6) (zksk 6) (zct 6) (zct 6))) ∧
    (tfheRadixMulModResidues 1 1 2 6 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] =
      List.ofFn fun i => lweCtResidues ((tfheRadixMulMod (m := 1) 1 1 1 1 1 1 (zcbk 6) (zksk 6)
        (zct 6) (zct 6)).get i)) ∧
    (tfheRadixMulResidues 2 6 1 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 6))
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] =
      List.ofFn fun i => lweCtResidues ((tfheRadixMul 1 1 1 1 1 1 (zcbk 6) (zksk 6)
        (zct 6) (zct 6)).get i)) ∧
    (tfheMaskLimbResidues 2 2 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 2))
        (lweKSKResidues (zksk 2)) ([0], 0) ([0], 0) =
      lweCtResidues (tfheMaskLimb 2 1 1 1 1 1 (zcbk 2) (zksk 2) ⟨![0], 0⟩ ⟨![0], 0⟩)) ∧
    (tfheRadixSelectResidues 2 2 2 1 1 1 1 1 1 1 1 (circuitBootKeyResidues (zcbk 2))
        (lweKSKResidues (zksk 2)) ([0], 0) [([0], 0)] [([0], 0)] =
      List.ofFn fun i => lweCtResidues ((tfheRadixSelect 2 1 1 1 1 1 (zcbk 2) (zksk 2)
        ⟨![0], 0⟩ (zct 2) (zct 2)).get i)) :=
  ⟨tfheMaskLimbResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ h => by omega) (zcbk 6) (zksk 6)
      ⟨![0], 0⟩ ⟨![0], 0⟩,
   tfheRadixEqResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ _ h => by omega) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   tfheRadixMulModResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ _ _ h => by omega) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   tfheRadixMulResidues_eq 1 1 1 1 1 1 (fun _ _ _ _ _ h => by omega) (zcbk 6) (zksk 6)
      ![⟨![0], 0⟩] ![⟨![0], 0⟩],
   tfheMaskLimbResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ h => by omega) (zcbk 2) (zksk 2)
      ⟨![0], 0⟩ ⟨![0], 0⟩,
   tfheRadixSelectResidues_eq 2 1 1 1 1 1 (fun _ _ _ _ _ _ _ h => by omega) (zcbk 2) (zksk 2)
      ⟨![0], 0⟩ ![⟨![0], 0⟩] ![⟨![0], 0⟩]⟩

private def mdCBK : CircuitBootKey 1 2 6 1 1 :=
  { bk := fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    pfksMask := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    pfksBody := ⟨fun _ => ⟨fun _ => ⟨0, 0⟩⟩, ⟨fun _ => ⟨0, Negacyclic.ofCoeffs ![1, 1]⟩⟩⟩ }

private theorem q6_res_0 (x : ZMod 6) (b : ℕ) (hb : x.val = b) :
    lweCtResidues ⟨![0], x⟩ = ([0], b) :=
  Prod.ext (by simp [lweCtResidues, polyResidues]) hb

private theorem q6_ext {m : Fin 1 → ZMod 6} {x w : ZMod 6} (hm : ∀ i, m i = 0) (hw : x = w) :
    (⟨m, x⟩ : LWECiphertext 1 6) = ⟨![0], w⟩ :=
  LWECiphertext.ext (funext fun i => by cases i using Fin.cases with
    | zero => simpa using hm 0 | succ j => exact j.elim0) hw

private theorem q6_sub2 (x y w : ZMod 6) (hw : x - y = w) :
    (⟨![0], x⟩ : LWECiphertext 1 6) - ⟨![0], y⟩ = ⟨![0], w⟩ :=
  q6_ext (by simp) hw

private def q6CB (ms : ℕ) : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  let v := if ms < 2 then 2 else 0
  ([([0, 0], [0, 0])], [([0, 0], [v, v])])

private theorem md_cb_eq (sgn ms' lwe rowOut bodyOut : ℕ)
    (hsgn : sgn < 6) (hms_lt : ms' < 4)
    (hms_r : lweModSwitchResidues 6 4 ([0], sgn) = ([0], ms'))
    (hlwe_r : lweCtResidues (sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms' : ZMod 4)
      (testPoly (constSignLUT 2 6 1)))) = ([0, 0], lwe))
    (hadd : (lwe + 1) % 6 = rowOut)
    (hmask : privFuncKeySwitchResidues 2 6 2 1 (privFuncKSKResidues mdCBK.pfksMask)
      ([0, 0], rowOut) = ([0, 0], [0, 0]))
    (hbody : privFuncKeySwitchResidues 2 6 2 1 (privFuncKSKResidues mdCBK.pfksBody)
      ([0, 0], rowOut) = ([0, 0], [bodyOut, bodyOut])) :
    rgswResidues (circuitBootstrap 1 2 1 1 mdCBK ⟨![0], sgn⟩) =
      ([([0, 0], [0, 0])], [([0, 0], [bodyOut, bodyOut])]) := by
  have hinv6 : (2 : ZMod 6)⁻¹ = 1 :=
    congrArg Int.cast (show (Nat.xgcd 2 6).1 = 1 by decide +kernel)
  have hms_eq : lweModSwitch (2 * 2) (⟨![0], sgn⟩ : LWECiphertext 1 6) = ⟨![0], ms'⟩ :=
    lweCtResidues_injective ((lweModSwitchResidues_eq (q' := 4) _).symm.trans (by
      rw [q6_res_0 _ sgn (ZMod.val_natCast_of_lt hsgn), hms_r]
      simp [lweCtResidues, polyResidues, ZMod.val_natCast_of_lt hms_lt]))
  let lwe0 := sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms' : ZMod 4)
    (testPoly (constSignLUT 2 6 ((2 : ZMod 6)⁻¹ * (2 ^ (0 * 1) : ZMod 6)))))
  let row0 : LWECiphertext 2 6 := ⟨lwe0.mask, lwe0.body + (2 : ZMod 6)⁻¹ * (2 ^ (0 * 1) : ZMod 6)⟩
  have hrow : lweCtResidues row0 = ([0, 0], rowOut) := by
    have hfst : polyResidues (sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms' : ZMod 4)
        (testPoly (constSignLUT 2 6 1)))).mask = [0, 0] := congrArg Prod.fst hlwe_r
    have hval : (sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms' : ZMod 4)
        (testPoly (constSignLUT 2 6 1)))).body.val = lwe := congrArg Prod.snd hlwe_r
    dsimp only [row0, lwe0]
    rw [hinv6, Nat.zero_mul, pow_zero, mul_one]
    exact Prod.ext hfst (by
      change (_ + (1 : ZMod 6)).val = rowOut
      rw [ZMod.val_add, hval, show (1 : ZMod 6).val = 1 by decide, hadd])
  have hpf (ksk : PrivFuncKSKey 2 2 6 1) (out : List ℕ × List ℕ)
      (h : privFuncKeySwitchResidues 2 6 2 1 (privFuncKSKResidues ksk) ([0, 0], rowOut) = out) :
      (List.ofFn fun _ : Fin 1 => ctResidues (privFuncKeySwitch 2 ksk row0)) = [out] := by
    rw [List.ofFn_succ, List.ofFn_zero, ← privFuncKeySwitchResidues_eq 2 (fun _ _ _ => by decide),
      hrow, h]
  unfold circuitBootstrap
  rw [hms_eq]
  exact Prod.ext (hpf mdCBK.pfksMask _ hmask) (hpf mdCBK.pfksBody _ hbody)

private theorem q6_se_br_eq (ms' lwe : ℕ)
    (h : sampleExtractResidues 2 6 (blindRotateResidues 2 6 1 1 (bkResidues mdCBK.bk) [0] ms'
      [1, 1]) = ([0, 0], lwe)) (hms : ms' < 4) :
    lweCtResidues (sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms' : ZMod 4)
      (testPoly (constSignLUT 2 6 1)))) = ([0, 0], lwe) := by
  rw [← sampleExtractResidues_eq, ← blindRotateResidues_eq,
    show polyResidues (testPoly (constSignLUT 2 6 1)).coeffs = [1, 1] from
      List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, coeffs_testPoly, constSignLUT, show (1 : ZMod 6).val = 1 by decide],
    show polyResidues (![0] : Fin 1 → ZMod 4) = [0] by decide,
    ZMod.val_natCast_of_lt hms]
  exact h

private theorem q6_cb_ms_eq (ms : ℕ) :
    rgswResidues (circuitBootstrap 1 2 1 1 mdCBK
      ⟨![0], ((if ms < 2 then 1 else 5 : ℕ) : ZMod 6)⟩) = q6CB ms := by
  by_cases hlt : ms < 2
  · simp only [q6CB, hlt, ite_true]
    exact md_cb_eq 1 1 1 2 2 (by decide) (by decide) (by decide +kernel)
      (q6_se_br_eq 1 1 (by decide +kernel) (by decide)) (by decide) (by decide +kernel)
      (by decide +kernel)
  · simp only [q6CB, hlt, ite_false]
    exact md_cb_eq 5 3 5 0 0 (by decide) (by decide) (by decide +kernel)
      (q6_se_br_eq 3 5 (by decide +kernel) (by decide)) (by decide) (by decide +kernel)
      (by decide +kernel)

private theorem q6_sgn_eq (ms : ℕ) (hms : ms < 4) :
    lweKeySwitch 1 (zksk 6) (sampleExtract (blindRotate 1 mdCBK.bk ![0] (ms : ZMod 4)
      (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6))))) =
      ⟨![0], ((if ms < 2 then 1 else 5 : ℕ) : ZMod 6)⟩ := by
  have hsgn_res : lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues (zksk 6))
      (sampleExtractResidues 2 6 (blindRotateResidues 2 6 1 1 (bkResidues mdCBK.bk) [0] ms
        [1, 1])) = ([0], if ms < 2 then 1 else 5) := by
    interval_cases ms <;> decide +kernel
  refine lweCtResidues_injective ?_
  rw [← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq, ← blindRotateResidues_eq,
    show polyResidues (testPoly (constSignLUT 2 6 ((6 / 4 : ℕ) : ZMod 6))).coeffs = [1, 1] from
      List.ext_getElem (by simp [polyResidues]) fun _ _ _ => by
        simp [polyResidues, coeffs_testPoly, constSignLUT, show (1 : ZMod 6).val = 1 by decide],
    show polyResidues (![0] : Fin 1 → ZMod 4) = [0] by decide,
    ZMod.val_natCast_of_lt hms, hsgn_res]
  exact (q6_res_0 _ _ (ZMod.val_natCast_of_lt (by split_ifs <;> decide))).symm

private theorem q6_pbs_eq (g : ℕ → ℕ) (ct : LWECiphertext 1 6) (b ms out : ℕ)
    (hi lo : List ℕ) (hout : out < 6) (hct : lweCtResidues ct = ([0], b))
    (hms : lweModSwitchResidues 6 4 ([0], b) = ([0], ms))
    (hhi : polyResidues (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 g))).coeffs = hi)
    (hlo : polyResidues (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 g))).coeffs = lo)
    (hres : lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues (zksk 6))
      (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues mdCBK.bk) [0] ms
        (rgswCMuxResidues 2 6 1 1 (q6CB ms) ([0, 0], hi) ([0, 0], lo)))) = ([0], out)) :
    fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6) (radixLUT 4 2 6 g) ct = ⟨![0], out⟩ := by
  have hms_lt4 : ms < 4 := by
    have h2 : (lweModSwitchResidues 6 4 ([0], b)).2 = ms := congrArg Prod.snd hms
    dsimp only [lweModSwitchResidues, ZMod.modulusSwitchResidue] at h2
    exact h2 ▸ Nat.mod_lt _ (by decide)
  have hms_eq : lweModSwitch (2 * 2) ct = ⟨![0], ms⟩ :=
    lweCtResidues_injective ((lweModSwitchResidues_eq (q' := 4) ct).symm.trans (by
      rw [hct, hms]
      simp [lweCtResidues, polyResidues, ZMod.val_natCast_of_lt hms_lt4]))
  refine lweCtResidues_injective ?_
  unfold fullDomainPBS
  dsimp only
  rw [hms_eq, q6_sgn_eq ms hms_lt4, ← lweKeySwitchResidues_eq, ← sampleExtractResidues_eq,
    ← blindRotateAccResidues_eq, ← rgswCMuxResidues_eq, q6_cb_ms_eq ms,
    show polyResidues (![0] : Fin 1 → ZMod 4) = [0] by decide, ZMod.val_natCast_of_lt hms_lt4,
    show ctResidues { mask := 0, body := testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 g)) } =
      ([0, 0], hi) from Prod.ext (by simp [ctResidues, polyResidues]) hhi,
    show ctResidues { mask := 0, body := testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 g)) } =
      ([0, 0], lo) from Prod.ext (by simp [ctResidues, polyResidues]) hlo, hres]
  exact (q6_res_0 _ _ (ZMod.val_natCast_of_lt hout)).symm

private theorem q6_pbs_lut (g : ℕ → ℕ) (a0 a1 c0 c1 : ZMod 6) (hi lo : List ℕ)
    (h1 : ∀ i : Fin 2, negacyclicHi 2 6 (radixLUT 4 2 6 g) i = ![a0, a1] i)
    (h2 : ∀ i : Fin 2, negacyclicLo 2 6 (radixLUT 4 2 6 g) i = ![c0, c1] i)
    (h3 : polyResidues (![a0, a1] : Fin 2 → ZMod 6) = hi)
    (h4 : polyResidues (![c0, c1] : Fin 2 → ZMod 6) = lo)
    (b ms out : ℕ) (hout : out < 6) (hms : lweModSwitchResidues 6 4 ([0], b) = ([0], ms))
    (hres : lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues (zksk 6))
      (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues mdCBK.bk) [0] ms
        (rgswCMuxResidues 2 6 1 1 (q6CB ms) ([0, 0], hi) ([0, 0], lo)))) = ([0], out)) :
    ∀ ct : LWECiphertext 1 6, lweCtResidues ct = ([0], b) →
      fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6) (radixLUT 4 2 6 g) ct = ⟨![0], out⟩ :=
  fun ct hct => q6_pbs_eq g ct b ms out hi lo hout hct hms
    (by
      rwa [show (testPoly (negacyclicHi 2 6 (radixLUT 4 2 6 g))).coeffs = ![a0, a1] from
        funext fun i => by simpa only [coeffs_testPoly] using h1 i])
    (by
      rwa [show (testPoly (negacyclicLo 2 6 (radixLUT 4 2 6 g))).coeffs = ![c0, c1] from
        funext fun i => by simpa only [coeffs_testPoly] using h2 i]) hres

private theorem q6_add3 (x y z w : ZMod 6) (hw : x + y + z = w) :
    (⟨![0], x⟩ : LWECiphertext 1 6) + ⟨![0], y⟩ + ⟨![0], z⟩ = ⟨![0], w⟩ :=
  q6_ext (by simp) hw

private theorem q6_add2 (x y w : ZMod 6) (hw : x + y = w) :
    (⟨![0], x⟩ : LWECiphertext 1 6) + ⟨![0], y⟩ = ⟨![0], w⟩ :=
  q6_ext (by simp) hw

private theorem q6_neg_add (x y z w : ZMod 6) (hw : x + ((1 : ZMod 6) - y) + z = w) :
    (⟨![0], x⟩ : LWECiphertext 1 6) + negateLimb 2 6 ⟨![0], y⟩ + ⟨![0], z⟩ = ⟨![0], w⟩ :=
  q6_ext (by simp [negateLimb, lweConst]) hw

private theorem q6_zero_fn : (0 : Fin 1 → ZMod 6) = ![0] :=
  funext fun i => by cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0

private theorem q6_lweConst_eq (v : ℕ) :
    lweConst (n := 1) 4 6 v = ⟨![0], ((v * (6 / 4) : ℕ) : ZMod 6)⟩ :=
  LWECiphertext.ext q6_zero_fn rfl

private abbrev q6_mask_pbs := q6_pbs_lut (fun u => if u < 2 then 0 else u - 2) 0 5 0 0 [0, 5] [0, 0]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private abbrev q6_div_pbs := q6_pbs_lut (· / 2) 5 5 0 0 [5, 5] [0, 0]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private abbrev q6_mod_pbs := q6_pbs_lut (· % 2) 0 5 0 1 [0, 5] [0, 1]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private abbrev q6_selA_pbs := q6_pbs_lut (fun u => if u % 2 = 1 then 2 else 0) 0 4 0 2 [0, 4] [0, 2]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private abbrev q6_selC_pbs := q6_pbs_lut (fun u => if u % 2 = 1 then 0 else 2) 4 0 2 0 [4, 0] [2, 0]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private abbrev q6_id_pbs := q6_pbs_lut id 4 3 0 1 [4, 3] [0, 1]
  (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide) (by decide) (by decide)

private theorem q6_sel_eval (cb a c : ZMod 6) (mA mC sA sC out : ℕ)
    (hmA : fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6)
      (radixLUT 4 2 6 (fun u => if u % 2 = 1 then 2 else 0)) ⟨![0], cb⟩ = ⟨![0], mA⟩)
    (hmC : fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6)
      (radixLUT 4 2 6 (fun u => if u % 2 = 1 then 0 else 2)) ⟨![0], cb⟩ = ⟨![0], mC⟩)
    (hsA : fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6)
      (radixLUT 4 2 6 (fun u => if u < 2 then 0 else u - 2)) ⟨![0], a + mA⟩ = ⟨![0], sA⟩)
    (hsC : fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6)
      (radixLUT 4 2 6 (fun u => if u < 2 then 0 else u - 2)) ⟨![0], c + mC⟩ = ⟨![0], sC⟩)
    (hid : fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6) (radixLUT 4 2 6 id)
      ⟨![0], (sA : ZMod 6) + sC⟩ = ⟨![0], out⟩) :
    (tfheRadixSelect 2 1 1 2 1 1 mdCBK (zksk 6) ⟨![0], cb⟩ ![⟨![0], a⟩] ![⟨![0], c⟩]).get 0 =
      ⟨![0], out⟩ := by
  unfold tfheRadixSelect tfheMaskLimb
  simp only [materializeLWECt_eq, Vector.get_ofFn, Matrix.cons_val_zero]
  rw [show (2 * 2 : ℕ) = 4 from rfl, hmA, hmC, q6_add2 _ _ _ rfl, q6_add2 _ _ _ rfl,
    hsA, hsC, q6_add2 _ _ _ rfl, hid]

private theorem q6_lt_eq (a b : ZMod 6) (s ms c out : ℕ)
    (hsum : a + ((1 : ZMod 6) - b) + 1 = (s : ZMod 6))
    (hs : s < 6) (hc_lt : c < 6) (hout : (1 - (c : ZMod 6)) = (out : ZMod 6))
    (hms : lweModSwitchResidues 6 4 ([0], s) = ([0], ms))
    (hres : lweKeySwitchResidues 2 1 6 1 1 (lweKSKResidues (zksk 6))
      (sampleExtractResidues 2 6 (blindRotateAccResidues 2 6 1 1 (bkResidues mdCBK.bk) [0] ms
        (rgswCMuxResidues 2 6 1 1 (q6CB ms) ([0, 0], [5, 5]) ([0, 0], [0, 0])))) = ([0], c)) :
    tfheRadixLt 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], a⟩] ![⟨![0], b⟩] = ⟨![0], out⟩ := by
  have hc := q6_div_pbs s ms c hc_lt hms hres ⟨![0], s⟩
    (q6_res_0 _ s (ZMod.val_natCast_of_lt hs))
  have hlc1 : lweConst (n := 1) 4 6 1 = ⟨![0], 1⟩ := by simpa using q6_lweConst_eq 1
  simp only [tfheRadixLt, tfheRadixSub, tfheRadixAdd, Fin.last_zero,
    show (2 * 2 : ℕ) = 4 from rfl, hlc1, materializeLWECt_eq]
  rw [show (![⟨![0], a⟩] : Fin 1 → LWECiphertext 1 6) 0 = ⟨![0], a⟩ from rfl,
    show (![⟨![0], b⟩] : Fin 1 → LWECiphertext 1 6) 0 = ⟨![0], b⟩ from rfl,
    q6_neg_add a b 1 s hsum, hc, q6_sub2 1 (c : ZMod 6) (out : ZMod 6) hout]

private theorem q6_max_02 :
    (tfheRadixMax 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]).get 0 = ⟨![0], 3⟩ := by
  have hlt := q6_lt_eq 0 2 0 0 5 2 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [tfheRadixMax, hlt]
  exact q6_sel_eval 2 2 0 4 0 4 4 3
    (q6_selA_pbs 2 1 4 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], 2⟩ (q6_res_0 2 2 (by decide)))
    (q6_selC_pbs 2 1 0 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], 2⟩ (q6_res_0 2 2 (by decide)))
    (q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], (2 : ZMod 6) + ((4 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 0 (by decide)))
    (q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], (0 : ZMod 6) + ((0 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 0 (by decide)))
    (q6_id_pbs 2 1 3 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], ((4 : ℕ) : ZMod 6) + ((4 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 2 (by decide)))

private theorem q6_div_rem_00 :
    (tfheRadixDivModRem 1 1 1 2 1 1 mdCBK (zksk 6) (Vector.ofFn ![⟨![0], 0⟩])
      (Vector.ofFn (Fin.snoc (α := fun _ => LWECiphertext 1 6) ![⟨![0], 0⟩] (lweConst 4 6 0)))
      (Vector.replicate 1 (lweConst 4 6 0)) 0).1 = ⟨![0], 1⟩ := by
  have hba := q6_mod_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 0⟩
    (q6_res_0 0 0 (by decide))
  have hr20 := q6_mod_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 0⟩
    (q6_res_0 0 0 (by decide))
  have hr2c0 := q6_div_pbs 0 0 5 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 0⟩
    (q6_res_0 0 0 (by decide))
  have hr21 := q6_mod_pbs 5 3 1 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 5⟩
    (q6_res_0 5 5 (by decide))
  have hsubc0 := q6_div_pbs 2 1 3 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 2⟩
    (q6_res_0 2 2 (by decide))
  have hsubc1 := q6_div_pbs 5 3 1 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 5⟩
    (q6_res_0 5 5 (by decide))
  have hlc0 : lweConst (n := 1) 4 6 0 = ⟨![0], 0⟩ := by simpa using q6_lweConst_eq 0
  have hlc1 : lweConst (n := 1) 4 6 1 = ⟨![0], 1⟩ := by simpa using q6_lweConst_eq 1
  simp only [tfheRadixDivModRem, tfheRadixSub, tfheRadixAdd, pow_one,
    show (2 * 2 : ℕ) = 4 from rfl, materializeLWECt_eq, hlc0, hlc1, Vector.get_ofFn,
    Vector.get_replicate, Fin.last_zero, Fin.init_snoc,
    Fin.snoc_zero, Fin.snoc_castSucc, Fin.snoc_last,
    show (1 * Nat.succ 0 - 1 - (0 : Fin 1).val) = 0 from rfl, Nat.zero_mod,
    Nat.pow_zero, Nat.div_one]
  rw [show (![⟨![0], 0⟩] : Fin 1 → LWECiphertext 1 6) ⟨0, Nat.zero_lt_one⟩ = ⟨![0], 0⟩ from rfl,
    hba, show ((0 : ℕ) : ZMod 6) = 0 from rfl, q6_add3 0 0 0 0 rfl, hr20, hr2c0,
    show ((5 : ℕ) : ZMod 6) = 5 from rfl, q6_add3 0 0 5 5 (by decide), hr21]
  rw [show Fin.init (Vector.ofFn (Fin.snoc (fun _ : Fin 1 => (⟨![0], ((0 : ℕ) : ZMod 6)⟩ :
      LWECiphertext 1 6)) (⟨![0], ((1 : ℕ) : ZMod 6)⟩ : LWECiphertext 1 6))).get 0 =
      ⟨![0], 0⟩ from rfl,
    show Fin.init (fun i => negateLimb 2 6
      (Fin.snoc (α := fun _ => LWECiphertext 1 6) ![⟨![0], 0⟩] ⟨![0], 0⟩ i)) 0 =
      negateLimb 2 6 ⟨![0], 0⟩ from rfl]
  simp only [Nat.cast_one]
  rw [q6_neg_add 0 0 1 2 (by decide), hsubc0, show ((3 : ℕ) : ZMod 6) = 3 from rfl,
    q6_neg_add 1 0 3 5 (by decide), hsubc1]
  rfl

private theorem q6_mulLimb_00 :
    (tfheRadixMulLimb 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ⟨![0], 0⟩).get 0 = ⟨![0], 1⟩ := by
  have hmod0 := q6_mod_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 0⟩
    (q6_res_0 0 0 (by decide))
  have hselA0 := q6_selA_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 0⟩
    (q6_res_0 0 0 (by decide))
  have hmask0 := q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
    ⟨![0], 0⟩ (q6_res_0 0 0 (by decide))
  have hmod4 := q6_mod_pbs 4 3 1 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 4⟩
    (q6_res_0 4 4 (by decide))
  have hlc0 : lweConst (n := 1) 4 6 0 = ⟨![0], 0⟩ := by simpa using q6_lweConst_eq 0
  rw [tfheRadixMulLimb, show Nat.clog 2 2 = 1 by decide]
  simp only [tfheRadixAdd, tfheMaskLimb, materializeLWECt_eq, Fin.foldl_succ_last,
    Fin.foldl_zero, Fin.last_zero, Fin.val_zero, Nat.sub_self, Vector.get_ofFn,
    Vector.get_replicate, show (2 * 2 : ℕ) = 4 from rfl, hlc0, Matrix.cons_val_zero,
    show (fun u : ℕ => if u.testBit 0 = true then 2 else 0) =
      (fun u : ℕ => if u % 2 = 1 then 2 else 0) from funext fun _ => by simp [Nat.testBit_zero]]
  rw [q6_add3 0 0 0 0 rfl, hmod0, hselA0, show ((0 : ℕ) : ZMod 6) = 0 from rfl,
    q6_add2 0 0 0 rfl, hmask0, show ((4 : ℕ) : ZMod 6) = 4 from rfl,
    show (Fin.snoc Fin.elim0 (⟨![0], 0⟩ : LWECiphertext 1 6) : Fin 1 → LWECiphertext 1 6) 0 =
      ⟨![0], 0⟩ from rfl,
    q6_add3 0 4 0 4 (by decide), hmod4]
  rfl

private theorem q6_mulMod1_00 :
    (tfheRadixMulMod (m := 1) 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get 0 =
      ⟨![0], 5⟩ := by
  have hmod1 := q6_mod_pbs 1 1 5 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 1⟩
    (q6_res_0 1 1 (by decide))
  have hlc0 : lweConst (n := 1) 4 6 0 = ⟨![0], 0⟩ := by simpa using q6_lweConst_eq 0
  rw [tfheRadixMulMod]
  simp only [tfheRadixAdd, materializeLWECt_eq, Fin.foldl_succ_last, Fin.foldl_zero,
    Fin.last_zero, Fin.val_zero, Vector.get_ofFn, Vector.get_replicate,
    show (2 * 2 : ℕ) = 4 from rfl, hlc0]
  rw [show (Vector.ofFn fun i : Fin 1 => if h : 0 ≤ i.val ∧ i.val - 0 < Nat.succ 0
      then (![⟨![0], 0⟩] : Fin 1 → LWECiphertext 1 6) ⟨i.val - 0, h.2⟩
      else ⟨![0], 0⟩).get = ![⟨![0], 0⟩] from funext fun i => by
    cases i using Fin.cases with
    | zero => simp
    | succ j => exact j.elim0]
  rw [show (tfheRadixMulLimb 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] (![⟨![0], 0⟩] 0)).get =
      ![⟨![0], 1⟩] from funext fun i => by
    cases i using Fin.cases with
    | zero => exact q6_mulLimb_00
    | succ j => exact j.elim0]
  simp only [Matrix.cons_val_zero, q6_add3 0 1 0 1 (by decide), hmod1]
  rfl

-- Concrete `Odd q` separations at `d = 2, B = 2, w = 1, q = 6, b_pf = 2` for `mask` and `eq`.
private example :
    let c6 := circuitBootKeyResidues mdCBK
    let k6 := lweKSKResidues (zksk 6)
    (tfheMaskLimbResidues 2 6 2 1 1 2 1 1 1 1 1 c6 k6 ([0], 0) ([0], 0) ≠
      lweCtResidues (tfheMaskLimb 2 1 1 2 1 1 mdCBK (zksk 6) ⟨![0], 0⟩ ⟨![0], 0⟩)) ∧
    (tfheRadixEqResidues 1 2 6 2 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 0)] ≠
      lweCtResidues (tfheRadixEq 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩])) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnat : (tfheMaskLimbResidues 2 6 2 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) ([0], 0) ([0], 0)).2 = 0 := by
      decide +kernel
    have hbody := congrArg Prod.snd h
    rw [hnat] at hbody
    dsimp only [tfheMaskLimb] at hbody
    rw [show (2 * 2 : ℕ) = 4 from rfl, q6_add2 0 0 0 rfl, materializeLWECt_eq,
      materializeLWECt_eq, q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], 0⟩ (q6_res_0 0 0 (by decide))] at hbody
    exact absurd hbody (by decide)
  · have hnat : (tfheRadixEqResidues 1 2 6 2 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)]).2 = 0 := by
      decide +kernel
    have hbody := congrArg Prod.snd h
    rw [hnat] at hbody
    have heq0 := q6_pbs_lut (fun u => if u = 1 then 1 else 0) 0 0 0 1 [0, 0] [0, 1]
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) 1 1 2 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], 1⟩ (q6_res_0 1 1 (by decide))
    have hand := q6_pbs_lut (fun u => if u = 2 then 1 else 0) 5 0 0 0 [5, 0] [0, 0]
      (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
      (by decide) (by decide) 3 2 1 (by decide) (by decide +kernel) (by decide +kernel)
      ⟨![0], 3⟩ (q6_res_0 3 3 (by decide))
    have hlc1 : lweConst (n := 1) 4 6 1 = ⟨![0], 1⟩ := by simpa using q6_lweConst_eq 1
    have hneg0 : (⟨![0], 0⟩ : LWECiphertext 1 6) + negateLimb 2 6 ⟨![0], 0⟩ = ⟨![0], 1⟩ :=
      LWECiphertext.ext (funext fun i => by
        cases i using Fin.cases with
        | zero => simp [negateLimb, lweConst]
        | succ j => exact j.elim0) (by decide)
    simp only [tfheRadixEq, Fin.last_zero,
      show (2 * 2 : ℕ) = 4 from rfl, hlc1, materializeLWECt_eq] at hbody
    rw [show (![⟨![0], 0⟩] : Fin 1 → LWECiphertext 1 6) 0 = ⟨![0], 0⟩ from rfl,
      hneg0, heq0, show ((2 : ℕ) : ZMod 6) = 2 from rfl, q6_add2 1 2 3 (by decide), hand] at hbody
    exact absurd hbody (by decide)

-- Concrete `Odd q` separations at `d = 2, B = 2, w = 1, q = 6, b_pf = 2` for `select` and `max`.
private example :
    let c6 := circuitBootKeyResidues mdCBK
    let k6 := lweKSKResidues (zksk 6)
    (tfheRadixSelectResidues 2 6 2 1 1 2 1 1 1 1 1 c6 k6 ([0], 0) [([0], 0)] [([0], 2)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixSelect 2 1 1 2 1 1 mdCBK (zksk 6)
        ⟨![0], 0⟩ ![⟨![0], 0⟩] ![⟨![0], 2⟩]).get i)) ∧
    (tfheRadixMaxResidues 2 6 2 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 2)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixMax 2 1 1 2 1 1 mdCBK (zksk 6)
        ![⟨![0], 0⟩] ![⟨![0], 2⟩]).get i)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnat : ((tfheRadixSelectResidues 2 6 2 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) ([0], 0)
        [([0], 0)] [([0], 2)]).headD ([], 0)).2 = 4 := by decide +kernel
    have hsel := q6_sel_eval 0 0 2 0 4 4 4 3
      (q6_selA_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], 0⟩ (q6_res_0 0 0 (by decide)))
      (q6_selC_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], 0⟩ (q6_res_0 0 0 (by decide)))
      (q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], (0 : ZMod 6) + ((0 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 0 (by decide)))
      (q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], (2 : ZMod 6) + ((4 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 0 (by decide)))
      (q6_id_pbs 2 1 3 (by decide) (by decide +kernel) (by decide +kernel)
        ⟨![0], ((4 : ℕ) : ZMod 6) + ((4 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 2 (by decide)))
    have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
    rw [hnat, List.ofFn_succ, List.ofFn_zero, List.headD_cons, hsel] at hbody
    exact absurd hbody (by decide)
  · have hnat : ((tfheRadixMaxResidues 2 6 2 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6))
        [([0], 0)] [([0], 2)]).headD ([], 0)).2 = 4 := by decide +kernel
    have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
    rw [hnat, List.ofFn_succ, List.ofFn_zero, List.headD_cons, q6_max_02] at hbody
    exact absurd hbody (by decide)

-- Concrete `Odd q` separations at `d = 2, B = 2, w = 1, q = 6, b_pf = 2` for `min` and `phase`.
private example :
    let c6 := circuitBootKeyResidues mdCBK
    let k6 := lweKSKResidues (zksk 6)
    (tfheRadixMinResidues 2 6 2 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 1)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixMin 2 1 1 2 1 1 mdCBK (zksk 6)
        ![⟨![0], 0⟩] ![⟨![0], 1⟩]).get i)) ∧
    (tfheRadixMulDivPhaseResidues 2 6 2 1 ⟨1, 1, 2, 1, 1, 1, 1, 1⟩ c6 k6
        [([0], 0)] [([0], 2)] [0] ≠
      let mx := tfheRadixMax 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
      let mn := tfheRadixMin 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
      let eq := tfheRadixEq 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
      let ml := tfheRadixMul 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
      let dv := tfheRadixDivMod 1 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 2⟩]
      TFHERadixMulDivPhases.mk
        (List.ofFn fun i => ((mx.get i).phase ![0]).val)
        (List.ofFn fun i => ((mn.get i).phase ![0]).val)
        (eq.phase ![0]).val
        (List.ofFn fun i => ((ml.get i).phase ![0]).val)
        (List.ofFn fun i => ((dv.1.get i).phase ![0]).val)
        (List.ofFn fun i => ((dv.2.get i).phase ![0]).val)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hnat : ((tfheRadixMinResidues 2 6 2 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6))
        [([0], 0)] [([0], 1)]).headD ([], 0)).2 = 4 := by decide +kernel
    have hlt := q6_lt_eq 0 1 1 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
    have hmin : (tfheRadixMin 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 1⟩]).get 0 =
        ⟨![0], 3⟩ := by
      rw [tfheRadixMin, hlt]
      exact q6_sel_eval 4 0 1 2 0 1 1 3
        (q6_selA_pbs 4 3 2 (by decide) (by decide +kernel) (by decide +kernel)
          ⟨![0], 4⟩ (q6_res_0 4 4 (by decide)))
        (q6_selC_pbs 4 3 0 (by decide) (by decide +kernel) (by decide +kernel)
          ⟨![0], 4⟩ (q6_res_0 4 4 (by decide)))
        (q6_mask_pbs 2 1 1 (by decide) (by decide +kernel) (by decide +kernel)
          ⟨![0], (0 : ZMod 6) + ((2 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 2 (by decide)))
        (q6_mask_pbs 1 1 1 (by decide) (by decide +kernel) (by decide +kernel)
          ⟨![0], (1 : ZMod 6) + ((0 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 1 (by decide)))
        (q6_id_pbs 2 1 3 (by decide) (by decide +kernel) (by decide +kernel)
          ⟨![0], ((1 : ℕ) : ZMod 6) + ((1 : ℕ) : ZMod 6)⟩ (q6_res_0 _ 2 (by decide)))
    have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
    rw [hnat, List.ofFn_succ, List.ofFn_zero, List.headD_cons, hmin] at hbody
    exact absurd hbody (by decide)
  · have hnat : (tfheRadixMulDivPhaseResidues 2 6 2 1 ⟨1, 1, 2, 1, 1, 1, 1, 1⟩
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6))
        [([0], 0)] [([0], 2)] [0]).maxPhases = [4] := by decide +kernel
    have hbody := congrArg TFHERadixMulDivPhases.maxPhases h
    rw [hnat] at hbody
    dsimp only at hbody
    rw [List.ofFn_succ, List.ofFn_zero, q6_max_02] at hbody
    exact absurd (congrArg (fun l => l.headD 0) hbody) (by
      simp only [List.headD_cons, LWECiphertext.phase, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_zero, mul_zero, sub_zero]
      decide)

private theorem q6_mul2_00 :
    (tfheRadixMul 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get 0 = ⟨![0], 5⟩ := by
  have hmod0 := q6_mod_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) _
    (q6_res_0 0 0 (by decide))
  have hmod4 := q6_mod_pbs 4 3 1 (by decide) (by decide +kernel) (by decide +kernel) _
    (q6_res_0 4 4 (by decide))
  have hmod1 := q6_mod_pbs 1 1 5 (by decide) (by decide +kernel) (by decide +kernel) _
    (q6_res_0 1 1 (by decide))
  have hselA0 := q6_selA_pbs 0 0 0 (by decide) (by decide +kernel) (by decide +kernel) _
    (q6_res_0 0 0 (by decide))
  have hmask0 := q6_mask_pbs 0 0 4 (by decide) (by decide +kernel) (by decide +kernel) _
    (q6_res_0 0 0 (by decide))
  have hlc0 : lweConst (n := 1) 4 6 0 = ⟨![0], 0⟩ := by simpa using q6_lweConst_eq 0
  have hadd0 (u v : Fin 2 → LWECiphertext 1 6) : (tfheRadixAdd 2 1 1 2 1 1 mdCBK (zksk 6)
      u v ⟨![0], 0⟩).1 0 =
      fullDomainPBS 1 1 2 1 1 mdCBK (zksk 6) (radixLUT 4 2 6 (· % 2))
        (u 0 + v 0 + ⟨![0], 0⟩) := by
    simp only [tfheRadixAdd, materializeLWECt_eq, show (2 * 2 : ℕ) = 4 from rfl]
    rw [show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, Fin.snoc_castSucc]
    rfl
  have hml2 : (tfheRadixMulLimb 2 1 1 2 1 1 mdCBK (zksk 6) (fun _ : Fin 2 => ⟨![0], 0⟩)
      ⟨![0], 0⟩).get 0 = ⟨![0], 1⟩ := by
    rw [tfheRadixMulLimb, show Nat.clog 2 2 = 1 by decide]
    simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.last_zero, Fin.val_zero, Nat.sub_self,
      Vector.get_ofFn, show (2 * 2 : ℕ) = 4 from rfl, hlc0, tfheMaskLimb, materializeLWECt_eq,
      show (fun u : ℕ => if u.testBit 0 = true then 2 else 0) =
        (fun u : ℕ => if u % 2 = 1 then 2 else 0) from funext fun _ => by simp [Nat.testBit_zero]]
    rw [show (Vector.replicate 2 (⟨![0], 0⟩ : LWECiphertext 1 6)).get = fun _ => ⟨![0], 0⟩
        from funext fun _ => by simp,
      hselA0, show ((0 : ℕ) : ZMod 6) = 0 from rfl, q6_add2 0 0 0 rfl, hmask0,
      show ((4 : ℕ) : ZMod 6) = 4 from rfl,
      show (Vector.ofFn fun _ : Fin 2 => (⟨![0], 4⟩ : LWECiphertext 1 6)).get =
        fun _ => ⟨![0], 4⟩ from funext fun _ => by simp,
      hadd0, Vector.get_ofFn, hadd0, q6_add3 0 0 0 0 rfl, hmod0,
      show ((0 : ℕ) : ZMod 6) = 0 from rfl, q6_add3 0 4 0 4 (by decide), hmod4]
    rfl
  rw [tfheRadixMul, tfheRadixMulMod]
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.last_zero, Fin.val_zero,
    Vector.get_ofFn, show (2 * 2 : ℕ) = 4 from rfl, hlc0, Matrix.cons_val_zero]
  rw [show (Vector.ofFn fun i : Fin 2 => if h : 0 ≤ i.val ∧ i.val - 0 < 1
      then (![⟨![0], 0⟩] : Fin 1 → LWECiphertext 1 6) ⟨i.val - 0, h.2⟩ else ⟨![0], 0⟩).get =
      fun _ : Fin 2 => ⟨![0], 0⟩ from funext fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact k.elim0,
    show (Vector.replicate (2 * Nat.succ 0) (⟨![0], 0⟩ : LWECiphertext 1 6)).get =
      fun _ : Fin 2 => ⟨![0], 0⟩ from funext fun _ => by simp,
    hadd0, hml2, q6_add3 0 1 0 1 (by decide), hmod1]
  rfl
-- Concrete `Odd q` separations at `d = 2, B = 2, w = 1, q = 6, b_pf = 2` for `mulLimb`, `mulMod`,
-- and `mul` (split per operation so each witness cone stays `≤ 60L`).
private example :
    tfheRadixMulLimbResidues 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues mdCBK)
        (lweKSKResidues (zksk 6)) [([0], 0)] ([0], 0) ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixMulLimb 2 1 1 2 1 1 mdCBK (zksk 6)
        ![⟨![0], 0⟩] ⟨![0], 0⟩).get i) := by
  intro h
  have hnat : ((tfheRadixMulLimbResidues 2 6 2 1 1 2 1 1 1 1 1
      (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)] ([0], 0)).headD
      ([], 0)).2 = 0 := by decide +kernel
  have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
  rw [hnat, List.ofFn_succ, List.ofFn_zero, List.headD_cons, q6_mulLimb_00] at hbody
  exact absurd hbody (by decide)

private example :
    tfheRadixMulModResidues 1 1 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues mdCBK)
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixMulMod (m := 1) 2 1 1 2 1 1 mdCBK (zksk 6)
        ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get i) := by
  intro h
  have hnat : ((tfheRadixMulModResidues 1 1 2 6 2 1 1 2 1 1 1 1 1
      (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)]).headD
      ([], 0)).2 = 0 := by decide +kernel
  have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
  rw [hnat, List.ofFn_succ, List.ofFn_zero, List.headD_cons, q6_mulMod1_00] at hbody
  exact absurd hbody (by decide)

private example :
    tfheRadixMulResidues 2 6 2 1 1 2 1 1 1 1 1 (circuitBootKeyResidues mdCBK)
        (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)] ≠
      List.ofFn fun i => lweCtResidues ((tfheRadixMul 2 1 1 2 1 1 mdCBK (zksk 6)
        ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get i) := by
  intro h
  have hnat : ((tfheRadixMulResidues 2 6 2 1 1 2 1 1 1 1 1
      (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)]).headD
      ([], 0)).2 = 0 := by decide +kernel
  have hbody := congrArg (fun l => (l.headD ([], 0)).2) h
  rw [hnat, show (List.ofFn fun i => lweCtResidues
      ((tfheRadixMul 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get i)).headD
      ([], 0) = lweCtResidues
      ((tfheRadixMul 2 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩]).get 0) by
    simp [List.ofFn_succ], q6_mul2_00] at hbody
  exact absurd hbody (by decide)

private theorem q6_div_step0_q :
    (tfheRadixDivModStep 1 1 1 2 1 1 mdCBK (zksk 6) (Vector.ofFn ![⟨![0], 0⟩])
      (Vector.ofFn (Fin.snoc ![⟨![0], 0⟩] (lweConst 4 6 0)))
      (Vector.replicate 1 (lweConst 4 6 0)) (Vector.replicate 1 (lweConst 4 6 0)) 0).1.get 0 =
      ⟨![0], 5⟩ := by
  have hmod1 := q6_mod_pbs 1 1 5 (by decide) (by decide +kernel) (by decide +kernel) ⟨![0], 1⟩
    (q6_res_0 1 1 (by decide))
  have hlc0 : lweConst (n := 1) 4 6 0 = ⟨![0], 0⟩ := by simpa using q6_lweConst_eq 0
  rw [tfheRadixDivModStep]
  simp only [Vector.get_ofFn]
  rw [q6_div_rem_00]
  simp only [tfheRadixAdd, materializeLWECt_eq, Vector.get_replicate, hlc0,
    Fin.last_zero, show (2 ^ 1 : ℕ) = 2 from rfl,
    show (2 * 2 : ℕ) = 4 from rfl, q6_add3 0 0 1 1 (by decide), hmod1]
  rfl

-- Concrete `Odd q` separations at `d = 2, B = 2, w = 1, q = 6, b_pf = 2` for `divModRem`,
-- `divModStep`, and `divMod`.
private example :
    let c6 := circuitBootKeyResidues mdCBK
    let k6 := lweKSKResidues (zksk 6)
    (tfheRadixDivModRemResidues 2 6 1 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 0), ([0], 0)]
        [([0], 0)] 0 ≠
      let r := tfheRadixDivModRem 1 1 1 2 1 1 mdCBK (zksk 6) (Vector.ofFn ![⟨![0], 0⟩])
        (Vector.ofFn (Fin.snoc ![⟨![0], 0⟩] (lweConst 4 6 0)))
        (Vector.replicate 1 (lweConst 4 6 0)) 0
      (lweCtResidues r.1, List.ofFn fun i => lweCtResidues (r.2.get i))) ∧
    (tfheRadixDivModStepResidues 2 6 1 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 0), ([0], 0)]
        [([0], 0)] [([0], 0)] 0 ≠
      let r := tfheRadixDivModStep 1 1 1 2 1 1 mdCBK (zksk 6) (Vector.ofFn ![⟨![0], 0⟩])
        (Vector.ofFn (Fin.snoc ![⟨![0], 0⟩] (lweConst 4 6 0)))
        (Vector.replicate 1 (lweConst 4 6 0)) (Vector.replicate 1 (lweConst 4 6 0)) 0
      (List.ofFn fun i => lweCtResidues (r.1.get i),
       List.ofFn fun i => lweCtResidues (r.2.get i))) ∧
    (tfheRadixDivModResidues 2 6 1 1 1 2 1 1 1 1 1 c6 k6 [([0], 0)] [([0], 0)] ≠
      let r := tfheRadixDivMod 1 1 1 2 1 1 mdCBK (zksk 6) ![⟨![0], 0⟩] ![⟨![0], 0⟩]
      (List.ofFn fun i => lweCtResidues (r.1.get i),
       List.ofFn fun i => lweCtResidues (r.2.get i))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hnat : (tfheRadixDivModRemResidues 2 6 1 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)]
        [([0], 0), ([0], 0)] [([0], 0)] 0).1.2 = 5 := by decide +kernel
    have hbody := congrArg (fun p => p.1.2) h
    rw [hnat] at hbody
    dsimp only at hbody
    rw [q6_div_rem_00] at hbody
    exact absurd hbody (by decide)
  · have hnat : ((tfheRadixDivModStepResidues 2 6 1 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)]
        [([0], 0), ([0], 0)] [([0], 0)] [([0], 0)] 0).1.headD ([], 0)).2 = 1 := by decide +kernel
    have hbody := congrArg (fun p => (p.1.headD ([], 0)).2) h
    rw [hnat] at hbody
    dsimp only at hbody
    rw [List.ofFn_succ, List.ofFn_zero, List.headD_cons, q6_div_step0_q] at hbody
    exact absurd hbody (by decide)
  · have hnat : ((tfheRadixDivModResidues 2 6 1 1 1 2 1 1 1 1 1
        (circuitBootKeyResidues mdCBK) (lweKSKResidues (zksk 6)) [([0], 0)] [([0], 0)]).1.headD
        ([], 0)).2 = 1 := by decide +kernel
    have hbody := congrArg (fun p => (p.1.headD ([], 0)).2) h
    rw [hnat] at hbody
    dsimp only at hbody
    rw [List.ofFn_succ, List.ofFn_zero, List.headD_cons] at hbody
    simp only [tfheRadixDivMod, Nat.mul_one, one_ne_zero, ite_false, Fin.foldl_succ_last,
      Fin.foldl_zero, Fin.last_zero, show (2 * 2 ^ 1 : ℕ) = 4 from rfl,
      show (Nat.succ 0 : ℕ) = 1 from rfl, Fin.cast_zero] at hbody
    rw [q6_div_step0_q] at hbody
    exact absurd hbody (by decide)

end Cslib.Crypto.RLWE.TFHE
