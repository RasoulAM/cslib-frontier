/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Core
public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Linear-Time Encryption and Strict-PPT Certificates for Linear-`msk` FH-IPFE

Certifies the zero-log strictly linear-time `ComputableInOWithOutput` and `ComputesInTimeOn`
realizations of `linFHFoldSums`, `linFHEncDetWord`, and `linFHEnc` (`≤ p κ * (ℓ + y.length + 1)`
on supported keys and reduced messages), together with uniform strict-PPT and polynomial-time
certificates for `linFHSetupGivenDesc`, `linFHSetup`, `linFHKeyGen`, `linFHEnc`, `linFHDecGT`,
`linFHDec`, `linFHKeyInExp`, `linFHEncInExp`, and `linFHViewComp`.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.LinFHFoldInput`, `encLinFHFoldInput`,
  `LinFHEncDetInput`, `encLinFHEncDetInput`, `linFHEncDetParamSize`,
  `LinFHEncInput`, `encLinFHEncInput`, `LinFHKeyGenInput`, `encLinFHKeyGenInput`,
  `LinFHDecInput`, `encLinFHDecInput`, `LinFHViewInput`, `encLinFHViewInput`: structured inputs.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.computableInOWithOutput_linFHFoldSums`,
  `IsLinStream.linFHFoldSums`, `isLinStream_linFHEncSlotY`, `isLinStream_linFHEncDetWord`,
  `linFHEnc_computesInTimeOn_linear`: zero-log strictly linear-time streaming encryption.
* `Cslib.Crypto.AdvancedEnc.IPFE.isPPTOn_linFHSampleSlot`, `isPPTOn_linFHSetupGivenDesc`,
  `isPPTOn_linFHSetup`, `computableInPolyTime_linFHKeyExps`, `isPPTOn_linFHKeyGen`,
  `computableInPolyTime_linFHEncDetWord`, `isPPTOn_linFHEnc`, `computableInPolyTime_linFHDecGT`,
  `computableInPolyTime_linFHDec`, `computableInPolyTime_linFHKeyInExp_on`,
  `computableInPolyTime_linFHEncInExp_on`, `isPPTOn_linFHViewComp`: uniform strict-PPT and
  polynomial-time certificates.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix A & B).
* Reuses `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `82f797c42b0745a3122b11706dfd8b5156f184ed`):
  `CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean`
  (Samuel Schlesinger, Erik Demaine), `CslibFrontier/Computability/Probabilistic/Time.lean`
  (Karn Seth, Samuel Schlesinger), `CslibFrontier/Computability/Probabilistic/Time/Capture.lean`
  (Phillipp Schoppmann), `CslibFrontier/Foundations/Data/Nat/BinarySize.lean`
  (Samuel Schlesinger, Karn Seth, Anton Kovsharov, Erik Demaine),
  `CslibFrontier/Tactic/EncLen.lean` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier/Crypto/Computational/AdvancedEnc/IPFE/LinearFH/Core.lean`,
  `StreamFoldFinal.lean`, and `LinearStream.lean`.
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Probability
open Turing.MultiTapeTM

/-! ### 1. Structured inputs and `linFHFoldSums` streaming certificate -/

/-- Framed binary encoding for one `((w', v'), y_tilde)` item or `(q, sw, sv)` state. -/
abbrev encLinFHFoldItem : (ℕ × ℕ) × ℕ ↪ List Bool := encProd (encProd encNat encNat) encNat

/-- Input record to streaming `linFHFoldSums`. -/
structure LinFHFoldInput where
  /-- Group order modulus `q`. -/ q : ℕ
  /-- Initial `w'`-accumulator. -/ initW : ℕ
  /-- Initial `v'`-accumulator. -/ initV : ℕ
  /-- Stream of `((w'_i, v'_i), y_tilde_i)` pairs. -/ slotY : List ((ℕ × ℕ) × ℕ)

/-- Framed binary encoding of `LinFHFoldInput`. -/
enc_structure encLinFHFoldInput : LinFHFoldInput where
  q : encNat, initW : encNat, initV : encNat, slotY : (encList encLinFHFoldItem)

/-- Input record to deterministic streaming encryption `linFHEncDetWord`. -/
structure LinFHEncDetInput (P : BiDecodablePairingGroupFamily) where
  /-- Public pairing-group description. -/ desc : P.G₀.Desc
  /-- Message / key inner-product dimension `ℓ` (unary). -/ dim : ℕ
  /-- Linear-size master secret scalar payload. -/ data : LinFHMskData
  /-- Message vector `y`. -/ msg : List ℕ
  /-- Encryption scalar randomness `s`. -/ rand : ℕ

/-- Framed binary encoding of `LinFHEncDetInput P`. -/
enc_structure encLinFHEncDetInput (P : BiDecodablePairingGroupFamily) : LinFHEncDetInput P where
  desc : P.G₀.encDesc, dim : encUnary, data : encLinFHMskData, msg : (encList encNat), rand : encNat

/-- Per-element parameter width for `LinFHEncDetInput P`, independent of `dim`, `data.slots.length`,
and `msg.length`. -/
@[expose] def linFHEncDetParamSize (P : BiDecodablePairingGroupFamily)
    (x : LinFHEncDetInput P) : ℕ :=
  (P.G₀.encDesc x.desc).length + (encNat x.rand).length + (encNat x.data.a).length +
    (encNat x.data.w'0).length + (encNat x.data.w'1).length + (encNat x.data.v'0).length +
    (encNat x.data.v'1).length + listMax (fun sl => (encLinFHSlot sl).length) x.data.slots +
    listMax (fun a => (encNat a).length) x.msg

private theorem linFHEncDetParamSize_ge (P : BiDecodablePairingGroupFamily)
    (x : LinFHEncDetInput P) :
    (P.G₀.encDesc x.desc).length ≤ linFHEncDetParamSize P x ∧
    (encNat x.rand).length ≤ linFHEncDetParamSize P x ∧
    (encNat x.rand).length + (encNat x.data.a).length ≤ linFHEncDetParamSize P x ∧
    (encNat x.data.w'0).length + (encNat x.data.w'1).length ≤ linFHEncDetParamSize P x ∧
    (encNat x.data.v'0).length + (encNat x.data.v'1).length ≤ linFHEncDetParamSize P x ∧
    (P.G₀.encDesc x.desc).length + (encNat x.rand).length ≤ linFHEncDetParamSize P x ∧
    listMax (fun sl => (encLinFHSlot sl).length) x.data.slots ≤ linFHEncDetParamSize P x ∧
    listMax (fun a => (encNat a).length) x.msg ≤ linFHEncDetParamSize P x := by
  unfold linFHEncDetParamSize
  omega

/-- Input record to randomized linear-time encryption `linFHEnc`. -/
structure LinFHEncInput (P : BiDecodablePairingGroupFamily) where
  /-- Security parameter `κ` (unary). -/ secParam : ℕ
  /-- Master secret key. -/ msk : LinFHMsk P.G₀
  /-- Message vector `y`. -/ msg : List ℕ

/-- Framed binary encoding of `LinFHEncInput P`. -/
enc_structure encLinFHEncInput (P : BiDecodablePairingGroupFamily) : LinFHEncInput P where
  secParam : encUnary, msk : (encLinFHMsk P.G₀), msg : (encList encNat)

/-- Input record to `linFHKeyGen`. -/
structure LinFHKeyGenInput (P : BiDecodablePairingGroupFamily) where
  /-- Security parameter `κ` (unary). -/ secParam : ℕ
  /-- Master secret key. -/ msk : LinFHMsk P.G₀
  /-- Key vector `x`. -/ keyVec : List ℕ

/-- Framed binary encoding of `LinFHKeyGenInput P`. -/
enc_structure encLinFHKeyGenInput (P : BiDecodablePairingGroupFamily) : LinFHKeyGenInput P where
  secParam : encUnary, msk : (encLinFHMsk P.G₀), keyVec : (encList encNat)

/-- Input record to `linFHDec`. -/
structure LinFHDecInput (P : BiDecodablePairingGroupFamily) where
  /-- Public pairing-group description. -/ desc : P.G₀.Desc
  /-- Message / key inner-product dimension `ℓ` (unary). -/ dim : ℕ
  /-- Magnitude search bound `B` (unary). -/ bound : ℕ
  /-- Functional key in `G₀^{2 * ℓ + 4}`. -/ sk : List (List Bool)
  /-- Ciphertext in `G₁^{2 * ℓ + 4}`. -/ ct : List (List Bool)

/-- Framed binary encoding of `LinFHDecInput P`. -/
enc_structure encLinFHDecInput (P : BiDecodablePairingGroupFamily) : LinFHDecInput P where
  desc : P.G₀.encDesc, dim : encUnary, bound : encUnary, sk : encElemVec, ct : encElemVec

/-- Input record to `linFHSetupGivenDesc`. -/
structure LinFHSetupInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter `κ` (unary). -/ secParam : ℕ
  /-- Inner-product dimension `ℓ` (unary). -/ dim : ℕ
  /-- Public group description. -/ desc : F.Desc

/-- Framed binary encoding of `LinFHSetupInput F`. -/
enc_structure encLinFHSetupInput (F : PrimeOrderGroupFamily) : LinFHSetupInput F where
  secParam : encUnary, dim : encUnary, desc : F.encDesc

/-- Input record to `linFHKeyExps`. -/
structure LinFHKeyExpsInput where
  /-- Group order modulus `q`. -/ q : ℕ
  /-- Master secret scalar payload. -/ data : LinFHMskData
  /-- Key vector `x`. -/ keyVec : List ℕ
  /-- Key randomness `r`. -/ rand : ℕ

/-- Framed binary encoding of `LinFHKeyExpsInput`. -/
enc_structure encLinFHKeyExpsInput : LinFHKeyExpsInput where
  q : encNat, data : encLinFHMskData, keyVec : (encList encNat), rand : encNat

/-- Input record to `linFHViewComp`. -/
structure LinFHViewInput (P : BiDecodablePairingGroupFamily) where
  /-- Security parameter `κ` (unary). -/ secParam : ℕ
  /-- Inner-product dimension `ℓ` (unary). -/ dim : ℕ
  /-- Public pairing-group description. -/ desc : P.G₀.Desc
  /-- Key query vectors. -/ keyVecs : List (List ℕ)
  /-- Ciphertext message vectors. -/ msgVecs : List (List ℕ)

/-- Framed binary encoding of `LinFHViewInput P`. -/
enc_structure encLinFHViewInput (P : BiDecodablePairingGroupFamily) : LinFHViewInput P where
  secParam : encUnary, dim : encUnary, desc : P.G₀.encDesc,
  keyVecs : encMatNat, msgVecs : encMatNat

private theorem length_encNat_mod_order_le (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (v : ℕ) :
    (encNat (v % P.G₀.order d)).length ≤ (encNat (P.G₀.order d)).length :=
  length_encNat_mono (Nat.mod_lt v (P.G₀.prime_order d).pos).le

private theorem encNat_if_mod_length_le (q v : ℕ) :
    (encNat (if q == 0 then 0 else v % q)).length ≤ (encNat q).length := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [encNat_apply]
  · simp only [beq_false_of_ne (Nat.ne_of_gt hq), Bool.false_eq_true, ↓reduceIte]
    exact length_encNat_mono (Nat.mod_lt _ hq).le

private def linFHFoldStep (p : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ :=
  let ((qm, sw), sv) := p.1
  let ((w', v'), yt) := p.2
  if qm == 0 then ((0, 0), 0)
  else ((qm, (sw + w' * yt) % qm), (sv + v' * yt) % qm)

private theorem computableInPolyTime_linFHFoldStep :
    ComputableInPolyTime linFHFoldStep
      (encProd (encProd (encProd encNat encNat) encNat) (encProd (encProd encNat encNat) encNat))
      (encProd (encProd encNat encNat) encNat) := by
  unfold linFHFoldStep
  exact ComputableInPolyTime.ite (by polytime) (.const ((0, 0), 0)) (by polytime)

private theorem linFHFoldStep_fold_inv (q : ℕ) (m : List ((ℕ × ℕ) × ℕ)) (st : (ℕ × ℕ) × ℕ)
    (hst : st.1.1 = q ∨ st.1.1 = 0) :
    let r := m.foldl (fun s a => linFHFoldStep (s, a)) st
    (r.1.1 = q ∨ r.1.1 = 0) ∧ (m ≠ [] → r.1.2 ≤ q ∧ r.2 ≤ q) := by
  induction m generalizing st with
  | nil => exact ⟨hst, fun h => absurd rfl h⟩
  | cons a m ih =>
    rw [List.foldl_cons]
    rcases st with ⟨⟨qm, sw⟩, sv⟩
    rcases a with ⟨⟨w', v'⟩, yt⟩
    have h1 : let s' := linFHFoldStep (((qm, sw), sv), ((w', v'), yt))
        (s'.1.1 = q ∨ s'.1.1 = 0) ∧ s'.1.2 ≤ q ∧ s'.2 ≤ q := by
      unfold linFHFoldStep
      rcases Nat.eq_zero_or_pos qm with h0 | hpos
      · simp [h0]
      · have hqeq : qm = q := hst.resolve_right (Nat.ne_of_gt hpos)
        subst hqeq
        have hne : (qm == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inl trivial, (Nat.mod_lt _ hpos).le, (Nat.mod_lt _ hpos).le⟩
    cases m with
    | nil => exact ⟨h1.1, fun _ => ⟨h1.2.1, h1.2.2⟩⟩
    | cons b m' =>
      have hrec := ih _ h1.1
      exact ⟨hrec.1, fun _ => hrec.2 (List.cons_ne_nil b m')⟩

private theorem linFHFoldStep_fold_len_le (q sw sv : ℕ) (l : List ((ℕ × ℕ) × ℕ)) (j : ℕ)
    (hj : j ≤ l.length) :
    (encLinFHFoldItem ((l.take j).foldl (fun s a => linFHFoldStep (s, a)) ((q, sw), sv))).length ≤
      7 * ((encNat q).length + (encNat sw).length + (encNat sv).length) +
        listMax (fun a => (encLinFHFoldItem a).length) l + 6 := by
  rcases j with _ | j'
  · simp only [List.take_zero, List.foldl_nil]
    enc_len
  · have hne : l.take (j' + 1) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [Nat.min_eq_left hj] at this
    have hinv := linFHFoldStep_fold_inv q (l.take (j' + 1)) ((q, sw), sv) (Or.inl rfl)
    obtain ⟨h2, h3⟩ := hinv.2 hne
    set st := (l.take (j' + 1)).foldl (fun s a => linFHFoldStep (s, a)) ((q, sw), sv)
    have h1 : (encNat st.1.1).length ≤ (encNat q).length :=
      hinv.1.elim (fun h => h ▸ le_rfl) (fun h => by simp [h, encNat_apply])
    have h2' := length_encNat_mono h2
    have h3' := length_encNat_mono h3
    simp only [encLinFHFoldItem, length_encProd]
    omega

private theorem computableInPolyTime_linFHFoldInit :
    ComputableInPolyTime
      (fun ⟨⟨q, sw⟩, sv⟩ => ((q, if q == 0 then 0 else sw % q),
        if q == 0 then 0 else sv % q))
      encLinFHFoldItem encLinFHFoldItem :=
  (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ =>
      t.1.1 == 0) encLinFHFoldItem encBool) (.const ((0, 0), 0))
    (by polytime : ComputableInPolyTime (fun t : (ℕ × ℕ) × ℕ =>
      ((t.1.1, t.1.2 % t.1.1), t.2 % t.1.1)) encLinFHFoldItem
      encLinFHFoldItem)).of_enc_eq fun ⟨⟨q, sw⟩, sv⟩ =>
    congrArg encLinFHFoldItem (by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp
      · simp [beq_false_of_ne (Nat.ne_of_gt hpos)])

/-- Single-pass strictly linear-time `ComputableInOWithOutput` certificate for `linFHFoldSums`. -/
theorem computableInOWithOutput_linFHFoldSums :
    ∃ D : ℕ, ComputableInOWithOutput
      (fun x : LinFHFoldInput => linFHFoldSums x.q x.initW x.initV x.slotY)
      encLinFHFoldInput (encProd encNat encNat)
      (fun x => (encLinFHFoldInput x).length + (x.slotY.length + 1) *
        ((encNat x.q).length + (encNat x.initW).length + (encNat x.initV).length +
          listMax (fun p => (encLinFHFoldItem p).length) x.slotY + 1) ^ D)
      (fun x => (encLinFHFoldInput x).length + (x.slotY.length + 1) *
        ((encNat x.q).length + (encNat x.initW).length + (encNat x.initV).length +
          listMax (fun p => (encLinFHFoldItem p).length) x.slotY + 1) ^ D) := by
  let encS := encLinFHFoldItem
  let N (x : LinFHFoldInput) := x.slotY.length
  let M (x : LinFHFoldInput) := (encNat x.q).length + (encNat x.initW).length +
    (encNat x.initV).length + listMax (fun a => (encS a).length) x.slotY
  let lMaxFn (p : ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)) : ℕ :=
    7 * ((encNat p.1.1.1).length + (encNat p.1.1.2).length + (encNat p.1.2).length) +
      listMax (fun a => (encS a).length) p.2 + 6
  obtain ⟨D, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final
    (encA := encS) (encS := encS) (encOut := encProd encNat encNat)
    (next := linFHFoldStep) (finish := fun st => (st.1.2, st.2))
    computableInPolyTime_linFHFoldStep (by polytime) (lMax := lMaxFn)
    (fun ⟨⟨⟨q, sw⟩, sv⟩, l⟩ j hj => linFHFoldStep_fold_len_le q sw sv l j hj)
    (fun p j hj => (le_listMax (f := fun a => (encS a).length) (List.getElem_mem hj)).trans
      (by
        dsimp only [lMaxFn]
        omega))
  have hraw : ComputableInOWithOutput
      (fun x : LinFHFoldInput => (x.q, (x.initW, (x.initV, x.slotY))))
      encLinFHFoldInput (encProd encNat (encProd encNat (encProd encNat (encList encS))))
      (fun x => (encLinFHFoldInput x).length) (fun x => (encLinFHFoldInput x).length) :=
    ComputableInOWithOutput.id'.of_enc_eq fun x => (encLinFHFoldInput_apply x).symm
  have hhdr : IsLinStream encLinFHFoldInput N M encS (fun x => ((x.q, x.initW), x.initV)) :=
    ((IsLinStream.of_linear hraw.fst').prod (IsLinStream.of_linear hraw.snd'.fst')).prod
      (IsLinStream.of_linear hraw.snd'.snd'.fst')
  have hinit := hhdr.comp_polyParam computableInPolyTime_linFHFoldInit ⟨4, 1, fun x => by
    have : (encS ((x.q, x.initW), x.initV)).length = 4 * (encNat x.q).length +
        2 * (encNat x.initW).length + (encNat x.initV).length + 3 := by
      dsimp only [encS]
      enc_len
    dsimp only [M]
    simp only [pow_one]
    omega⟩
  obtain ⟨dp, hpair⟩ := hinit.prod (IsLinStream.of_linear hraw.snd'.snd'.snd')
  let D' := max dp D
  have hbd (x : LinFHFoldInput) :
      ((encLinFHFoldInput x).length + (N x + 1) * (M x + 1) ^ dp) +
        (x.slotY.length + 1) * (lMaxFn (((x.q, if x.q == 0 then 0 else x.initW % x.q),
          if x.q == 0 then 0 else x.initV % x.q), x.slotY) + 1) ^ D ≤
      (21 ^ D' + 2) * ((encLinFHFoldInput x).length + (N x + 1) * (M x + 1) ^ D' + 1) := by
    have hlw := encNat_if_mod_length_le x.q x.initW
    have hlv := encNat_if_mod_length_le x.q x.initV
    have h0 : lMaxFn (((x.q, if x.q == 0 then 0 else x.initW % x.q),
        if x.q == 0 then 0 else x.initV % x.q), x.slotY) + 1 ≤ 21 * (M x + 1) := by
      dsimp only [lMaxFn, M]
      omega
    exact linStream_add_mul_bound (le_max_left dp D)
      ((Nat.mul_le_mul_left _ (pow_scale_le_of_pos (by omega : 1 ≤ 21)
        (Nat.add_pos_right (M x) one_pos) (le_max_right dp D) h0)).trans_eq (by ring))
  have hsb (x : LinFHFoldInput) := (Nat.add_le_add_left (Nat.le_mul_of_pos_left
    ((lMaxFn (((x.q, if x.q == 0 then 0 else x.initW % x.q),
      if x.q == 0 then 0 else x.initV % x.q), x.slotY) + 1) ^ D)
    (Nat.add_pos_right x.slotY.length one_pos)) _).trans (hbd x)
  exact ⟨D', ((hfold.comp hpair).mono (21 ^ D' + 2) hbd hsb).of_enc_eq fun _ => rfl⟩

/-- Composition rule for `linFHFoldSums` inside `IsLinStream`. -/
theorem IsLinStream.linFHFoldSums {α : Type} {encIn : α ↪ List Bool} {N M : α → ℕ}
    {q initW initV : α → ℕ} {slotY : α → List ((ℕ × ℕ) × ℕ)}
    (hq : IsLinStream encIn N M encNat q) (hw : IsLinStream encIn N M encNat initW)
    (hv : IsLinStream encIn N M encNat initV)
    (hs : IsLinStream encIn N M (encList encLinFHFoldItem) slotY)
    (hHdr : ∃ c e, ∀ x,
      (encNat (q x)).length + (encNat (initW x)).length + (encNat (initV x)).length ≤
        c * (M x + 1) ^ e)
    (hlLen : ∃ cN, ∀ x, (slotY x).length ≤ cN * (N x + 1))
    (haLen : ∃ c e, ∀ x, ∀ p ∈ slotY x,
      (encLinFHFoldItem p).length ≤ c * (M x + 1) ^ e) :
    IsLinStream encIn N M (encProd encNat encNat)
      (fun x => IPFE.linFHFoldSums (q x) (initW x) (initV x) (slotY x)) := by
  let encA := encLinFHFoldItem
  obtain ⟨dp, hp⟩ := (hq.prod (hw.prod (hv.prod hs))).of_enc_eq
    (g := fun x => (⟨q x, initW x, initV x, slotY x⟩ : LinFHFoldInput))
    fun x => encLinFHFoldInput_apply _
  obtain ⟨df, hf⟩ := computableInOWithOutput_linFHFoldSums
  obtain ⟨ch, eh, hch⟩ := hHdr
  obtain ⟨cN, hcN⟩ := hlLen
  obtain ⟨ca, ea, hca⟩ := haLen
  let e := max eh ea
  let d := max dp (max e (e * df))
  let K := max (2 * ch + 3) (max ((2 * ca + 1) * cN) ((cN + 1) * (ch + ca + 1) ^ df)) + 1
  have hbd (x : α) :
      ((encIn x).length + (N x + 1) * (M x + 1) ^ dp) +
        ((encLinFHFoldInput ⟨q x, initW x, initV x, slotY x⟩).length +
          ((slotY x).length + 1) *
            ((encNat (q x)).length + (encNat (initW x)).length + (encNat (initV x)).length +
              listMax (fun p => (encA p).length) (slotY x) + 1) ^ df) ≤
      (3 * K + 2) * ((encIn x).length + (N x + 1) * (M x + 1) ^ d + 1) := by
    have hM := Nat.add_pos_right (M x) one_pos
    have hMe : 1 ≤ (M x + 1) ^ e := Nat.one_le_pow _ _ hM
    have hh1 : (encNat (q x)).length + (encNat (initW x)).length + (encNat (initV x)).length ≤
        ch * (M x + 1) ^ e :=
      (hch x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_left _ _)))
    have ha1 : ∀ p ∈ slotY x, (encA p).length ≤ ca * (M x + 1) ^ e := fun p hp =>
      (hca x p hp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (le_max_right _ _)))
    have hml := listMax_le ha1
    have hsEnc := encList_len_of_linBounds (hcN x) ha1
    have hK : 2 * ch ≤ K ∧ (2 * ca + 1) * cN ≤ K ∧ 3 ≤ K ∧
        (cN + 1) * (ch + ca + 1) ^ df ≤ K := by
      dsimp only [K]
      omega
    have hA : (encLinFHFoldInput ⟨q x, initW x, initV x, slotY x⟩).length ≤
        K * ((N x + 1) * (M x + 1) ^ e) + K * (M x + 1) ^ e + K := by
      have hlen : (encLinFHFoldInput ⟨q x, initW x, initV x, slotY x⟩).length =
          2 * (encNat (q x)).length + 2 * (encNat (initW x)).length +
            2 * (encNat (initV x)).length + (encList encA (slotY x)).length + 3 := by
        dsimp only [encA]
        enc_len [encLinFHFoldInput_apply, encLinFHFoldInputFields]
      have := Nat.mul_le_mul_right ((M x + 1) ^ e) hK.1
      have := Nat.mul_le_mul_right ((N x + 1) * (M x + 1) ^ e) hK.2.1
      nlinarith
    have hB := linStream_termB_bound (hcN x)
      (by nlinarith : (encNat (q x)).length + (encNat (initW x)).length +
        (encNat (initV x)).length + listMax (fun p => (encA p).length) (slotY x) + 1 ≤
        (ch + ca + 1) * (M x + 1) ^ e)
      ((le_max_right e _).trans (le_max_right dp _)) hK.2.2.2
    exact linStream_combine_bound (le_max_left _ _) ((le_max_left e _).trans (le_max_right dp _))
      hA hB
  exact ⟨d, (hf.comp hp).mono (3 * K + 2) hbd hbd⟩

/-! ### 2. Strictly linear-time streaming certificates for `linFHEncDetWord` and `linFHEnc` -/

private theorem linFHEncDetInput_proj (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    IsLinStream enc N M P.G₀.encDesc (fun x => x.desc) ∧
    IsLinStream enc N M encUnary (fun x => x.dim) ∧
    IsLinStream enc N M encNat (fun x => x.data.a) ∧
    IsLinStream enc N M encNat (fun x => x.data.w'0) ∧
    IsLinStream enc N M encNat (fun x => x.data.w'1) ∧
    IsLinStream enc N M encNat (fun x => x.data.v'0) ∧
    IsLinStream enc N M encNat (fun x => x.data.v'1) ∧
    IsLinStream enc N M (encList encLinFHSlot) (fun x => x.data.slots) ∧
    IsLinStream enc N M (encList encNat) (fun x => x.msg) ∧
    IsLinStream enc N M encNat (fun x => x.rand) := by
  let enc := encLinFHEncDetInput P
  have hraw : ComputableInOWithOutput
      (fun x : LinFHEncDetInput P => (x.desc, (x.dim, (x.data, (x.msg, x.rand))))) enc
      (encProd P.G₀.encDesc (encProd encUnary (encProd encLinFHMskData
        (encProd (encList encNat) encNat))))
      (fun x => (enc x).length) (fun x => (enc x).length) :=
    ComputableInOWithOutput.id'.of_enc_eq fun x => (encLinFHEncDetInput_apply P x).symm
  have hdata : ComputableInOWithOutput
      (fun x : LinFHEncDetInput P => (x.data.a, (x.data.b, (x.data.w'0, (x.data.w'1,
        (x.data.v'0, (x.data.v'1, x.data.slots))))))) enc
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat
        (encProd encNat (encProd encNat (encList encLinFHSlot)))))))
      (fun x => (enc x).length) (fun x => (enc x).length) :=
    hraw.snd'.snd'.fst'.of_enc_eq fun x => (encLinFHMskData_apply x.data).symm
  exact ⟨.of_linear hraw.fst', .of_linear hraw.snd'.fst', .of_linear hdata.fst',
    .of_linear hdata.snd'.snd'.fst', .of_linear hdata.snd'.snd'.snd'.fst',
    .of_linear hdata.snd'.snd'.snd'.snd'.fst', .of_linear hdata.snd'.snd'.snd'.snd'.snd'.fst',
    .of_linear hdata.snd'.snd'.snd'.snd'.snd'.snd',
    .of_linear hraw.snd'.snd'.snd'.fst', .of_linear hraw.snd'.snd'.snd'.snd'⟩

private theorem linFHEncDet_order_bounds (P : BiDecodablePairingGroupFamily) :
    ∃ c d : ℕ, 1 ≤ c ∧ ∀ x : LinFHEncDetInput P,
      (encNat (P.G₀.order x.desc)).length ≤ c * (linFHEncDetParamSize P x + 1) ^ d ∧
      (P.G₁.encode x.desc (P.G₁.generator x.desc)).length ≤
        c * (linFHEncDetParamSize P x + 1) ^ d ∧
      linFHEncDetParamSize P x + 1 ≤ (linFHEncDetParamSize P x + 1) ^ d ∧
      9 * (encNat (P.G₀.order x.desc)).length + 8 ≤
        (9 * c + 8) * (linFHEncDetParamSize P x + 1) ^ d := by
  obtain ⟨co, do_, ho⟩ := P.G₀.computableInPolyTime_order.polyBounded_length.exists_le
  obtain ⟨cg, dg, hg⟩ := P.G₁.toFamily.computableInPolyTime_generator.polyBounded_length.exists_le
  let D := max (max do_ dg) 1
  refine ⟨co + cg + 1, D, by omega, fun x => ?_⟩
  have hd := (linFHEncDetParamSize_ge P x).1
  have hscale {c d : ℕ} (hc : c ≤ co + cg + 1) (hdle : d ≤ D) {v : ℕ}
      (hv : v ≤ c * ((P.G₀.encDesc x.desc).length + 1) ^ d) :
      v ≤ (co + cg + 1) * (linFHEncDetParamSize P x + 1) ^ D :=
    (hv.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) d))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.add_pos_right _ one_pos) hdle))
  have hq := hscale (c := co) (by omega) ((le_max_left _ _).trans (le_max_left _ _)) (ho x.desc)
  have hg1 := hscale (c := cg) (by omega) ((le_max_right _ _).trans (le_max_left _ _))
    (by simpa only [encBits_apply] using hg x.desc)
  have hpow : linFHEncDetParamSize P x + 1 ≤ (linFHEncDetParamSize P x + 1) ^ D :=
    Nat.le_self_pow (by omega) _
  exact ⟨hq, hg1, hpow, by nlinarith⟩

private theorem length_linFHEncSlotY_le (P : BiDecodablePairingGroupFamily)
    (x : LinFHEncDetInput P) :
    (linFHEncSlotY P x.desc x.dim x.data x.msg x.rand).length ≤
      1 * (x.dim + x.data.slots.length + x.msg.length + 1) := by
  simp only [linFHEncSlotY, List.length_map, zipFixed, length_zipFixedBits]
  exact (Nat.min_le_left _ _).trans (by omega)

private theorem linFHEncDet_headerParams (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    IsLinStream enc N M encNat (fun x => P.G₀.order x.desc) ∧
    IsLinStream enc N M encUnary (fun x => 9 * (encNat (P.G₀.order x.desc)).length + 8) ∧
    IsLinStream enc N M encBits (fun x => P.G₁.encode x.desc (P.G₁.generator x.desc)) ∧
    IsLinStream enc N M encNat (fun x => x.rand * x.data.a % P.G₀.order x.desc) := by
  intro enc N M
  obtain ⟨hdesc, _, ha, -, -, -, -, -, -, hrand⟩ := linFHEncDetInput_proj P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  have hdescLen : ∃ c e, ∀ x : LinFHEncDetInput P,
      (P.G₀.encDesc x.desc).length ≤ c * (M x + 1) ^ e :=
    ⟨1, 1, fun x => by
      simpa only [one_mul, pow_one] using (linFHEncDetParamSize_ge P x).1.trans (Nat.le_succ _)⟩
  have hq : IsLinStream enc N M encNat (fun x => P.G₀.order x.desc) :=
    hdesc.comp_polyParam P.G₀.computableInPolyTime_order hdescLen
  have hW : IsLinStream enc N M encUnary (fun x => 9 * (encNat (P.G₀.order x.desc)).length + 8) :=
    hq.comp_polyParam
      (((ComputableInPolyTime.const 9).unary_mul'
        (ComputableInPolyTime.encoding_length encNat)).unary_add' (.const 8))
      ⟨co, do_, fun x => (hord x).1⟩
  have hg1 : IsLinStream enc N M encBits (fun x => P.G₁.encode x.desc (P.G₁.generator x.desc)) :=
    hdesc.comp_polyParam P.G₁.toFamily.computableInPolyTime_generator hdescLen
  have hsa : IsLinStream enc N M encNat (fun x => x.rand * x.data.a % P.G₀.order x.desc) :=
    (hq.prod (hrand.prod ha)).comp_polyParam
      (by polytime : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1 * p.2.2 % p.1)
        (encProd encNat (encProd encNat encNat)) encNat)
      ⟨2 * co + 6, do_, fun x => by
        obtain ⟨h1, _, h3, _⟩ := hord x
        have h4 := (linFHEncDetParamSize_ge P x).2.2.1
        have hlen : (encProd encNat (encProd encNat encNat)
            (P.G₀.order x.desc, (x.rand, x.data.a))).length =
            2 * (encNat (P.G₀.order x.desc)).length + 2 * (encNat x.rand).length +
              (encNat x.data.a).length + 2 := by enc_len
        nlinarith⟩
  exact ⟨hq, hW, hg1, hsa⟩

private theorem isLinStream_linFHEncDetY2 (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    let y2 (x : LinFHEncDetInput P) := leftSlot x.dim (x.msg.map (· % P.G₀.order x.desc))
    IsLinStream enc N M (encList encNat) y2 ∧
    (∃ c e, ∀ x, ∀ a ∈ y2 x, (encNat a).length ≤ c * (M x + 1) ^ e) := by
  intro enc N M y2
  obtain ⟨_, hdim, -, -, -, -, -, _, hmsg, _⟩ := linFHEncDetInput_proj P
  obtain ⟨hq, _, _, _⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  have hyMod := IsLinStream.streamMapWith hq hmsg (by polytime : ComputableInPolyTime
      (fun p : ℕ × ℕ => p.2 % p.1) (encProd encNat encNat) encNat)
    ⟨co, do_, fun x => (hord x).1⟩ ⟨1, fun x => by omega⟩
    ⟨1, 1, fun x a ha => by
      simpa only [one_mul, pow_one] using (le_listMax (f := fun b => (encNat b).length) ha).trans
        ((linFHEncDetParamSize_ge P x).2.2.2.2.2.2.2.trans (Nat.le_succ _))⟩
  have hy2 : IsLinStream enc N M (encList encNat) y2 :=
    (IsLinStream.padZero hdim hyMod).append (IsLinStream.padZero hdim (.const []))
  refine ⟨hy2, co, do_, fun x a ha => ?_⟩
  rcases List.mem_append.mp ha with h | h
  · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    cases hget : (x.msg.map (· % P.G₀.order x.desc))[i]? with
    | none => simp [List.getD_eq_getElem?_getD, hget, encNat_apply]
    | some m =>
      rcases List.mem_map.mp (List.mem_of_getElem? hget) with ⟨b, _, rfl⟩
      simpa [List.getD_eq_getElem?_getD, hget] using
        (length_encNat_mod_order_le P x.desc b).trans (hord x).1
  · rcases List.mem_map.mp h with ⟨_, _, rfl⟩
    simp [encNat_apply]

private theorem isLinStream_linFHEncDetPaired (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    let paired (x : LinFHEncDetInput P) :=
      zipFixed encLinFHSlot encNat decLinFHSlot.decode ofBits
        (9 * (encNat (P.G₀.order x.desc)).length + 8) x.data.slots
        (leftSlot x.dim (x.msg.map (· % P.G₀.order x.desc)))
    IsLinStream enc N M (encList (encProd encLinFHSlot encNat)) paired ∧
    (∃ c e, ∀ x, ∀ q ∈ paired x, (encProd encLinFHSlot encNat q).length ≤ c * (M x + 1) ^ e) := by
  intro enc N M paired
  obtain ⟨_, _, -, -, -, -, -, hslots, _, _⟩ := linFHEncDetInput_proj P
  obtain ⟨_, hW, _, _⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  obtain ⟨hy2, hy2Elem⟩ := isLinStream_linFHEncDetY2 P
  have hpaired : IsLinStream enc N M (encList (encProd encLinFHSlot encNat)) paired :=
    IsLinStream.zipFixed hW hslots hy2 decLinFHSlot.computableInPolyTime
      Decoder.nat.computableInPolyTime ⟨9 * co + 8, do_, fun x => (hord x).2.2.2⟩
      ⟨1, fun x => show x.data.slots.length ≤ 1 * (x.dim + x.data.slots.length + x.msg.length + 1)
        by omega⟩
      ⟨2, fun x => by
        simp [N]
        omega⟩
      ⟨1, 1, fun x sl hsl => by
        simpa only [one_mul, pow_one] using
          (le_listMax (f := fun s => (encLinFHSlot s).length) hsl).trans
            ((linFHEncDetParamSize_ge P x).2.2.2.2.2.2.1.trans (Nat.le_succ _))⟩ hy2Elem
  obtain ⟨cd, dd, hdec⟩ := decLinFHSlot.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨hpaired, 2 * cd * (18 * co + 18) ^ dd + 18 * co + 18, do_ * dd + do_, fun x q hq => ?_⟩
  rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
  obtain ⟨h1, h2⟩ := mem_zipFixedBits_length_le _ _ _ hp
  obtain ⟨_, _, hpow, hWbd⟩ := hord x
  have hM := Nat.add_pos_right (M x) one_pos
  have h1' : p.1.length + 1 ≤ (18 * co + 18) * (M x + 1) ^ do_ := by nlinarith
  have hsl := ((by simpa only [encBits_apply] using hdec p.1 :
      (encLinFHSlot (decLinFHSlot.decode p.1)).length ≤ cd * (p.1.length + 1) ^ dd).trans
    (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left h1' dd))).trans_eq
    (by rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc])
  have := ((length_encNat_ofBits_le p.2).trans h2).trans
    (by nlinarith : _ ≤ (18 * co + 17) * (M x + 1) ^ do_)
  have := Nat.mul_le_mul_left (2 * cd * (18 * co + 18) ^ dd)
    (Nat.pow_le_pow_right hM (Nat.le_add_right (do_ * dd) do_))
  have := Nat.mul_le_mul_left (18 * co + 17)
    (Nat.pow_le_pow_right hM (Nat.le_add_left do_ (do_ * dd)))
  have : 1 ≤ (M x + 1) ^ (do_ * dd + do_) := Nat.one_le_pow _ _ hM
  simp only [length_encProd]
  nlinarith

/-- Zero-log `IsLinStream` and per-element length certificate for `linFHEncSlotY`. -/
theorem isLinStream_linFHEncSlotY (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    IsLinStream enc N M (encList encLinFHFoldItem)
      (fun x => linFHEncSlotY P x.desc x.dim x.data x.msg x.rand) ∧
    (∃ c d, ∀ x, ∀ p ∈ linFHEncSlotY P x.desc x.dim x.data x.msg x.rand,
      (encLinFHFoldItem p).length ≤ c * (M x + 1) ^ d) := by
  intro enc N M
  obtain ⟨_, _, _, _, _, _, _, _, _, hrand⟩ := linFHEncDetInput_proj P
  obtain ⟨hq, _, _, hsa⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  obtain ⟨hpaired, hpairElem⟩ := isLinStream_linFHEncDetPaired P
  let encQ := encProd (encProd encNat (encProd encNat encNat)) (encProd encLinFHSlot encNat)
  have hstepPoly : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ)) × (LinFHSlot × ℕ) =>
      ((q.2.1.w', q.2.1.v'), (q.2.2 + q.1.2.1 * q.2.1.w + q.1.2.2 * q.2.1.v) % q.1.1))
      encQ (encProd (encProd encNat encNat) encNat) := by polytime
  have hslotY : IsLinStream enc N M (encList (encProd (encProd encNat encNat) encNat))
      (fun x => linFHEncSlotY P x.desc x.dim x.data x.msg x.rand) :=
    IsLinStream.streamMapWith (hq.prod (hrand.prod hsa)) hpaired hstepPoly
      ⟨4 * co + 6, do_, fun x => by
        obtain ⟨h1, _, hpow, _⟩ := hord x
        have h2 := (length_encNat_mod_order_le P x.desc (x.rand * x.data.a)).trans h1
        have h5 : (encNat x.rand).length ≤ M x := (linFHEncDetParamSize_ge P x).2.1
        simp only [length_encProd]
        nlinarith⟩
      ⟨1, fun x => by
        simp only [zipFixed, List.length_map, length_zipFixedBits]
        exact (Nat.min_le_left _ _).trans (by omega)⟩ hpairElem
  obtain ⟨cp, ep, hcp⟩ := hpairElem
  refine ⟨hslotY, 6 * cp + co + 4, max ep do_, fun x p hp => ?_⟩
  rcases List.mem_map.mp hp with ⟨⟨sl, yi⟩, hmem, rfl⟩
  have hq1 := hcp x (sl, yi) hmem
  simp only [length_encProd, encLinFHSlot_apply, encLinFHSlotFields] at hq1
  have hyt := (length_encNat_mod_order_le P x.desc
    (yi + x.rand * sl.w + x.rand * x.data.a % P.G₀.order x.desc * sl.v)).trans (hord x).1
  have := Nat.pow_le_pow_right (Nat.add_pos_right (M x) one_pos) (le_max_left ep do_)
  have := Nat.pow_le_pow_right (Nat.add_pos_right (M x) one_pos) (le_max_right ep do_)
  have : 1 ≤ (M x + 1) ^ max ep do_ := Nat.one_le_pow _ _ (Nat.add_pos_right _ one_pos)
  simp only [encLinFHFoldItem, length_encProd]
  nlinarith

private theorem isLinStream_linFHEncDetSums (P : BiDecodablePairingGroupFamily) :
    let enc := encLinFHEncDetInput P
    let N (x : LinFHEncDetInput P) := x.dim + x.data.slots.length + x.msg.length
    let M := linFHEncDetParamSize P
    IsLinStream enc N M (encProd encNat encNat)
      (fun x => linFHFoldSums (P.G₀.order x.desc)
        (x.data.w'0 * x.rand + x.data.w'1 * (x.rand * x.data.a % P.G₀.order x.desc))
        (x.data.v'0 * x.rand + x.data.v'1 * (x.rand * x.data.a % P.G₀.order x.desc))
        (linFHEncSlotY P x.desc x.dim x.data x.msg x.rand)) := by
  intro enc N M
  obtain ⟨_, _, _, hw0, hw1, hv0, hv1, _, _, hrand⟩ := linFHEncDetInput_proj P
  obtain ⟨hq, _, _, hsa⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  obtain ⟨hslotY, hslotElem⟩ := isLinStream_linFHEncSlotY P
  have hinitMk (a b : LinFHEncDetInput P → ℕ) (ha' : IsLinStream enc N M encNat a)
      (hb' : IsLinStream enc N M encNat b)
      (hab : ∀ x, (encNat (a x)).length + (encNat (b x)).length ≤ M x) :
      IsLinStream enc N M encNat
        (fun x => a x * x.rand + b x * (x.rand * x.data.a % P.G₀.order x.desc)) ∧
      ∀ x, (encNat (a x * x.rand + b x * (x.rand * x.data.a % P.G₀.order x.desc))).length ≤
        (co + 4) * (M x + 1) ^ do_ := by
    refine ⟨((ha'.prod hrand).prod (hb'.prod hsa)).comp_polyParam
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1 * p.1.2 + p.2.1 * p.2.2)
        (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat)
      ⟨2 * co + 10, do_, fun x => ?_⟩, fun x => ?_⟩
    · obtain ⟨hq1, _, hpow, _⟩ := hord x
      have := (length_encNat_mod_order_le P x.desc (x.rand * x.data.a)).trans hq1
      have hr : (encNat x.rand).length ≤ M x := (linFHEncDetParamSize_ge P x).2.1
      have := hab x
      simp only [length_encProd]
      nlinarith
    · obtain ⟨hq1, _, hpow, _⟩ := hord x
      have := (length_encNat_mod_order_le P x.desc (x.rand * x.data.a)).trans hq1
      have hr : (encNat x.rand).length ≤ M x := (linFHEncDetParamSize_ge P x).2.1
      have := length_encNat_mul_le (a x) x.rand
      have := length_encNat_mul_le (b x) (x.rand * x.data.a % P.G₀.order x.desc)
      have hadd : (encNat (a x * x.rand + b x * (x.rand * x.data.a % P.G₀.order x.desc))).length ≤
          (encNat (a x * x.rand)).length +
            (encNat (b x * (x.rand * x.data.a % P.G₀.order x.desc))).length + 1 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          Nat.size_add_le (a x * x.rand) (b x * (x.rand * x.data.a % P.G₀.order x.desc))
      have := hab x
      nlinarith
  obtain ⟨hinitW, hlenW⟩ := hinitMk _ _ hw0 hw1 fun x => (linFHEncDetParamSize_ge P x).2.2.2.1
  obtain ⟨hinitV, hlenV⟩ := hinitMk _ _ hv0 hv1 fun x => (linFHEncDetParamSize_ge P x).2.2.2.2.1
  exact IsLinStream.linFHFoldSums hq hinitW hinitV hslotY
    ⟨3 * co + 10, do_, fun x => by
      have := (hord x).1
      have := hlenW x
      have := hlenV x
      nlinarith⟩
    ⟨1, length_linFHEncSlotY_le P⟩ hslotElem

private theorem linFHFoldSums_out_le {q initW initV : ℕ} (hq : 0 < q)
    (l : List ((ℕ × ℕ) × ℕ)) :
    (linFHFoldSums q initW initV l).1 ≤ q ∧ (linFHFoldSums q initW initV l).2 ≤ q := by
  have hne : (q == 0) = false := beq_false_of_ne (Nat.ne_of_gt hq)
  unfold linFHFoldSums
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rcases l with _ | ⟨a, rest⟩
  · exact ⟨(Nat.mod_lt _ hq).le, (Nat.mod_lt _ hq).le⟩
  · exact (linFHFoldStep_fold_inv q (a :: rest) ((q, initW % q), initV % q) (Or.inl rfl)).2
      (List.cons_ne_nil a rest)

private theorem isLinStream_linFHEncDetHdr (P : BiDecodablePairingGroupFamily) :
    IsLinStream (encLinFHEncDetInput P)
      (fun x => x.dim + x.data.slots.length + x.msg.length)
      (linFHEncDetParamSize P) encElemVec
      (fun x =>
        let q := P.G₀.order x.desc
        let g1 := P.G₁.encode x.desc (P.G₁.generator x.desc)
        let sa := x.rand * x.data.a % q
        let sums := linFHFoldSums q (x.data.w'0 * x.rand + x.data.w'1 * sa)
          (x.data.v'0 * x.rand + x.data.v'1 * sa)
          (linFHEncSlotY P x.desc x.dim x.data x.msg x.rand)
        [P.G₁.smul (x.desc, negModNat q sums.1, g1), P.G₁.smul (x.desc, negModNat q sums.2, g1),
          P.G₁.smul (x.desc, x.rand % q, g1), P.G₁.smul (x.desc, sa, g1)]) := by
  let M := linFHEncDetParamSize P
  obtain ⟨hdesc, _, _, _, _, _, _, _, _, hrand⟩ := linFHEncDetInput_proj P
  obtain ⟨hq, _, hg1, hsa⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  let encT := encProd (encProd (encProd P.G₀.encDesc encBits)
    (encProd encNat (encProd encNat encNat))) (encProd encNat encNat)
  have hsm (e : ((P.G₀.Desc × List Bool) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) → ℕ)
      (he : ComputableInPolyTime e encT encNat) :
      ComputableInPolyTime (fun t => P.G₁.smul (t.1.1.1, e t, t.1.1.2)) encT encBits :=
    P.G₁.toFamily.computableInPolyTime_smul.comp
      ((by polytime : ComputableInPolyTime (fun t : _ => t.1.1.1) encT P.G₀.encDesc).prod
        (he.prod (by polytime : ComputableInPolyTime (fun t : _ => t.1.1.2) encT encBits)))
  exact (((hdesc.prod hg1).prod (hq.prod (hrand.prod hsa))).prod
      (isLinStream_linFHEncDetSums P)).comp_polyParam
    ((hsm (fun t => negModNat t.1.2.1 t.2.1) (by polytime)).cons'
      ((hsm (fun t => negModNat t.1.2.1 t.2.2) (by polytime)).cons'
        ((hsm (fun t => t.1.2.2.1 % t.1.2.1) (by polytime)).cons'
          ((hsm (fun t => t.1.2.2.2) (by polytime)).cons' (.const [])))))
    ⟨16 * co + 24, do_, fun x => by
      obtain ⟨h1, h2, hpow, _⟩ := hord x
      have := (length_encNat_mod_order_le P x.desc (x.rand * x.data.a)).trans h1
      obtain ⟨hs1, hs2⟩ := linFHFoldSums_out_le (P.G₀.prime_order x.desc).pos
        (initW := x.data.w'0 * x.rand + x.data.w'1 * (x.rand * x.data.a % P.G₀.order x.desc))
        (initV := x.data.v'0 * x.rand + x.data.v'1 * (x.rand * x.data.a % P.G₀.order x.desc))
        (linFHEncSlotY P x.desc x.dim x.data x.msg x.rand)
      have := (length_encNat_mono hs1).trans h1
      have := (length_encNat_mono hs2).trans h1
      have : (P.G₀.encDesc x.desc).length + (encNat x.rand).length ≤ M x :=
        (linFHEncDetParamSize_ge P x).2.2.2.2.2.1
      simp only [length_encProd, encBits_apply]
      nlinarith⟩

/-- Zero-log strictly linear-time `IsLinStream` certificate for `linFHEncDetWord`. -/
theorem isLinStream_linFHEncDetWord (P : BiDecodablePairingGroupFamily) :
    IsLinStream (encLinFHEncDetInput P)
      (fun x => x.dim + x.data.slots.length + x.msg.length)
      (linFHEncDetParamSize P) encElemVec
      (fun x => linFHEncDetWord P x.desc x.dim x.data x.msg x.rand) := by
  let M := linFHEncDetParamSize P
  obtain ⟨hdesc, _, _, _, _, _, _, _, _, _⟩ := linFHEncDetInput_proj P
  obtain ⟨_, _, hg1, _⟩ := linFHEncDet_headerParams P
  obtain ⟨co, do_, _, hord⟩ := linFHEncDet_order_bounds P
  obtain ⟨hslotY, hslotElem⟩ := isLinStream_linFHEncSlotY P
  have htail := IsLinStream.streamMapWith (hdesc.prod hg1) hslotY
    (P.G₁.toFamily.computableInPolyTime_smul.comp
      (g := fun q : (P.G₀.Desc × List Bool) × ((ℕ × ℕ) × ℕ) => (q.1.1, q.2.2, q.1.2)) (by polytime))
    ⟨2 * co + 4, do_, fun x => by
      obtain ⟨_, h2, hpow, _⟩ := hord x
      have : (P.G₀.encDesc x.desc).length ≤ M x := (linFHEncDetParamSize_ge P x).1
      simp only [length_encProd, encBits_apply]
      nlinarith⟩
    ⟨1, length_linFHEncSlotY_le P⟩ hslotElem
  exact (isLinStream_linFHEncDetHdr P).append htail

private theorem computableInOWithOutput_linFHEncPack (P : BiDecodablePairingGroupFamily) :
    ComputableInOWithOutput (fun x : LinFHEncInput P => (x.secParam, x.msk.desc))
      (encLinFHEncInput P) (encProd encUnary P.G₀.encDesc)
      (fun x => (encLinFHEncInput P x).length) (fun x => (encLinFHEncInput P x).length) ∧
    ComputableInOWithOutput
      (fun p : LinFHEncInput P × ℕ =>
        (⟨p.1.msk.desc, p.1.msk.dim, p.1.msk.data, p.1.msg, p.2⟩ : LinFHEncDetInput P))
      (encProd (encLinFHEncInput P) encNat) (encLinFHEncDetInput P)
      (fun p => (encProd (encLinFHEncInput P) encNat p).length)
      (fun p => (encProd (encLinFHEncInput P) encNat p).length) := by
  set enc := encLinFHEncInput P
  have h1 : ComputableInOWithOutput (fun x : LinFHEncInput P => (x.secParam, (x.msk, x.msg)))
      enc (encProd encUnary (encProd (encLinFHMsk P.G₀) (encList encNat)))
      (fun x => (enc x).length) (fun x => (enc x).length) :=
    ComputableInOWithOutput.id'.of_enc_eq fun x => (encLinFHEncInput_apply P x).symm
  have h2 := (h1.snd'.fst'.of_enc_eq fun x => (encLinFHMsk_apply P.G₀ x.msk).symm).fst'
  have hp1 := ComputableInOWithOutput.fst enc encNat
  have hp2 := ComputableInOWithOutput.snd enc encNat
  have hp1' := hp1.of_enc_eq fun p => (encLinFHEncInput_apply P p.1).symm
  have hmsk := hp1'.snd'.fst'.of_enc_eq fun p => (encLinFHMsk_apply P.G₀ p.1.msk).symm
  exact ⟨(h1.fst'.prod h2).mono 2 (fun _ => by omega) (fun _ => by omega),
    ((hmsk.fst'.prod (hmsk.snd'.fst'.prod (hmsk.snd'.snd'.prod (hp1'.snd'.snd'.prod hp2)))).mono
      5 (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun p => encLinFHEncDetInput_apply P _⟩

private theorem linFHEncDetParamSize_le_of_isBounded (P : BiDecodablePairingGroupFamily)
    {d : P.G₀.Desc} {ℓ : ℕ} {data : LinFHMskData} {y : List ℕ}
    (hb : data.IsBounded (P.G₀.order d) ℓ) (hy : ∀ a ∈ y, a < P.G₀.order d) :
    linFHEncDetParamSize P ⟨d, ℓ, data, y, P.G₀.order d⟩ ≤
      (P.G₀.encDesc d).length + 16 * (encNat (P.G₀.order d)).length + 5 := by
  have ha := length_encNat_mono hb.1.le
  have hw0 := length_encNat_mono hb.2.2.1.le
  have hw1 := length_encNat_mono hb.2.2.2.1.le
  have hv0 := length_encNat_mono hb.2.2.2.2.1.le
  have hv1 := length_encNat_mono hb.2.2.2.2.2.1.le
  have hsl := listMax_le (f := fun sl => (encLinFHSlot sl).length) (l := data.slots)
    fun sl hsl => length_encLinFHSlot_le (hb.2.2.2.2.2.2.2 sl hsl)
  have hyM := listMax_le (f := fun a => (encNat a).length) (l := y)
    fun a ha => length_encNat_mono (hy a ha).le
  unfold linFHEncDetParamSize
  dsimp only
  omega

private theorem linFHEnc_det_step_bound (P : BiDecodablePairingGroupFamily) (D cdet : ℕ)
    (x : LinFHEncInput P) {s : ℕ}
    (hs : s ∈ (ProbComp.eval (P.G₀.sampleExp x.secParam x.msk.desc)).support) :
    cdet * (((encProd (encLinFHEncInput P) encNat (x, s)).length +
        ((encLinFHEncDetInput P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg, s⟩).length +
          (x.msk.dim + x.msk.data.slots.length + x.msg.length + 1) *
            (linFHEncDetParamSize P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg, s⟩ + 1) ^ D)) + 1) ≤
    cdet * (2 * (2 * (encLinFHEncInput P x).length + 1 +
        (encNat (P.G₀.order x.msk.desc)).length) +
      (x.msk.dim + x.msk.data.slots.length + x.msg.length + 1) *
        (linFHEncDetParamSize P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg,
          P.G₀.order x.msk.desc⟩ + 1) ^ D + 1) := by
  have hsLen := length_encNat_mono (P.G₀.lt_order_of_mem_support_sampleExp hs).le
  have hM : linFHEncDetParamSize P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg, s⟩ ≤
      linFHEncDetParamSize P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg, P.G₀.order x.msk.desc⟩ := by
    unfold linFHEncDetParamSize
    dsimp only
    omega
  have hEnc1 : (encProd (encLinFHEncInput P) encNat (x, s)).length ≤
      2 * (encLinFHEncInput P x).length + 1 + (encNat (P.G₀.order x.msk.desc)).length := by enc_len
  have hEnc2 : (encLinFHEncDetInput P ⟨x.msk.desc, x.msk.dim, x.msk.data, x.msg, s⟩).length ≤
      2 * (encLinFHEncInput P x).length + 1 + (encNat (P.G₀.order x.msk.desc)).length := by
    enc_len [encLinFHEncInput_apply, encLinFHEncInputFields,
      encLinFHMsk_apply, encLinFHMskFields, encLinFHEncDetInput_apply, encLinFHEncDetInputFields]
  have hpow := Nat.pow_le_pow_left (Nat.add_le_add_right hM 1) D
  exact Nat.mul_le_mul_left cdet (by nlinarith)

private theorem linFHEnc_step_linear_arith {c0 cprep cdet D inL qL dimL mL tsV inB qB tsB mB N : ℕ}
    (hinB : 6 ≤ inB) (hN : 1 ≤ N) (hIn : inL ≤ inB * N) (hq : qL ≤ qB) (hDim : dimL ≤ 4 * N)
    (hm : mL ≤ mB) (hts : tsV ≤ tsB) :
    c0 * (inL + 1) + 2 * (2 * (cprep * (inL + 1)) + tsV + 4) +
        cdet * (2 * (2 * inL + 1 + qL) + dimL * (mL + 1) ^ D + 1) + 4 ≤
      ((2 * c0 + 8 * cprep + 8 * cdet + 16) * inB + 2 * tsB + 4 * cdet * (mB + 1) ^ D +
        2 * cdet * qB + 16) * N := by
  have := Nat.mul_le_mul_left (c0 + 4 * cprep + 4 * cdet) hIn
  have := Nat.mul_le_mul_left (2 * cdet) (hq.trans (Nat.le_mul_of_pos_right _ hN))
  have := Nat.mul_le_mul_left cdet
    (Nat.mul_le_mul hDim (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) D))
  have := (Nat.mul_le_mul_left 2 hts).trans (Nat.le_mul_of_pos_right _ hN)
  have : c0 + 4 * cprep + 3 * cdet + 12 ≤ (c0 + 4 * cprep + 4 * cdet + 16) * inB * N :=
    (by nlinarith : _ ≤ (c0 + 4 * cprep + 4 * cdet + 16) * inB).trans
      (Nat.le_mul_of_pos_right _ hN)
  nlinarith

/-- **Strictly linear-time, zero-log `ComputesInTimeOn` certificate for `linFHEnc`**:
for every supported master secret key `msk ← linFHSetup S κ ℓ` and reduced message `y`,
encryption halts in `≤ p κ * (ℓ + y.length + 1)` fair-coin `MultiTapePTM` steps. -/
theorem linFHEnc_computesInTimeOn_linear (S : PrimePairingSetup) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∃ t : LinFHEncInput S.P → ℕ,
        ComputesInTimeOn (encLinFHEncInput S.P) encElemVec t
          (fun x => linFHEnc S.P x.secParam x.msk x.msg) ∧
        ∀ κ ℓ msk y,
          msk ∈ (ProbComp.eval (linFHSetup S κ ℓ)).support →
          (∀ a ∈ y, a < S.primeOrder κ) →
          t ⟨κ, msk, y⟩ ≤ p κ * (ℓ + y.length + 1) := by
  obtain ⟨ts, htsPoly, hts⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (S.P.G₀.isPPTOn_sampleExp (by polytime) (by polytime) :
      IsPPTOn (encProd encUnary S.P.G₀.encDesc) encNat (fun p => S.P.G₀.sampleExp p.1 p.2))
  obtain ⟨cs, ds, hcs⟩ := htsPoly.exists_le
  obtain ⟨⟨cprep, hprep, _⟩, hpack⟩ := computableInOWithOutput_linFHEncPack S.P
  obtain ⟨D, hdet⟩ := isLinStream_linFHEncDetWord S.P
  obtain ⟨cdet, hdetTS, _⟩ := hdet.comp hpack
  obtain ⟨c0, hmap⟩ := ComputesInTimeOn.map_with (input := encLinFHEncInput S.P)
  have hcomp := hmap (f := fun x s => linFHEncDetWord S.P x.msk.desc x.msk.dim x.msk.data x.msg s)
    (hts.preprocess hprep) hdetTS (fun x s hs => linFHEnc_det_step_bound S.P D cdet x hs)
  obtain ⟨pMsk, hpMskPoly, hpMsk⟩ := linFHMsk_length_linear S
  obtain ⟨cq, dq, hqLen⟩ := S.primeOrder_poly.polyBounded_length.exists_le
  let qB (κ : ℕ) := cq * (κ + 1) ^ dq
  let MB (κ : ℕ) := S.descLenBound κ + 16 * qB κ + 5
  let inB (κ : ℕ) := 2 * κ + 2 * pMsk κ + 2 * qB κ + 6
  let p (κ : ℕ) : ℕ :=
    (2 * c0 + 8 * cprep + 8 * cdet + 16) * inB κ + 2 * (cs * (2 * κ + S.descLenBound κ + 2) ^ ds) +
      4 * cdet * (MB κ + 1) ^ D + 2 * cdet * qB κ + 16
  refine ⟨p, by
      dsimp only [p, inB, MB, qB]
      have := S.polynomiallyBounded_descLenBound
      fun_prop,
    _, hcomp.congr fun x => by simp [linFHEnc, ProbComp.eval_map], fun κ ℓ msk y hmsk hy => ?_⟩
  supp_cases hmsk [linFHSetup] with ⟨d, hd, hgiven⟩
  obtain ⟨hd_eq, hdim_eq, hb⟩ := mem_support_linFHSetupGivenDesc hgiven
  subst hd_eq
  have hord := S.order_eq_primeOrder hd
  have hq : (encNat (S.P.G₀.order msk.desc)).length ≤ qB κ := by
    rw [hord]
    simpa only [qB, encUnary_apply, List.length_replicate] using hqLen κ
  have hdLen := S.length_encDesc_le_descLenBound hd
  have hmLen := hpMsk κ ℓ msk (by
    simp only [linFHSetup, supp_norm]
    exact ⟨msk.desc, hd, hgiven⟩)
  have hyEnc := length_encList_le encNat y fun a ha =>
    (length_encNat_mono (hy a ha).le).trans (hord ▸ hq)
  have hinLen : (encLinFHEncInput S.P ⟨κ, msk, y⟩).length ≤ inB κ * (ℓ + y.length + 1) := by
    have : (encLinFHEncInput S.P ⟨κ, msk, y⟩).length = 2 * κ +
        2 * (encLinFHMsk S.P.G₀ msk).length + (encList encNat y).length + 2 := by
      enc_len [encLinFHEncInput_apply, encLinFHEncInputFields]
    dsimp only [inB]
    nlinarith
  have hM := (linFHEncDetParamSize_le_of_isBounded S.P (hdim_eq ▸ hb) fun a ha =>
    hord ▸ hy a ha).trans (by
      unfold MB
      omega : _ ≤ MB κ)
  have htsB : ts (κ, msk.desc) ≤ cs * (2 * κ + S.descLenBound κ + 2) ^ ds :=
    (hcs (κ, msk.desc)).trans
      (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by enc_len : _ ≤ 2 * κ + S.descLenBound κ + 2)
        ds))
  have hinB6 : 6 ≤ inB κ := by
    dsimp only [inB]
    omega
  have hdim4 : msk.dim + msk.data.slots.length + y.length + 1 ≤ 4 * (ℓ + y.length + 1) := by
    have := hb.2.2.2.2.2.2.1
    omega
  exact linFHEnc_step_linear_arith hinB6 (by omega) hinLen hq hdim4 hM htsB

/-! ### 3. Uniform strict-PPT and polynomial-time certificates for `LinearFH` -/

/-- `linFHSampleSlot` is uniform strict PPT. -/
theorem isPPTOn_linFHSampleSlot (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encLinFHSlot (fun p => linFHSampleSlot F p.1 p.2) := by
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat (fun p => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (by polytime) (by polytime)
  realize_ppt [linFHSampleSlot]

/-- `linFHSetupGivenDesc` is uniform strict PPT on `LinFHSetupInput F`. -/
theorem isPPTOn_linFHSetupGivenDesc (F : PrimeOrderGroupFamily) :
    IsPPTOn (encLinFHSetupInput F) (encLinFHMsk F)
      (fun x => linFHSetupGivenDesc F x.secParam x.dim x.desc) := by
  have _ : IsPPTOn (encProd encUnary F.encDesc) encNat (fun p => F.sampleExp p.1 p.2) :=
    F.isPPTOn_sampleExp (by polytime) (by polytime)
  have _ := isPPTOn_linFHSampleSlot F
  realize_ppt [linFHSetupGivenDesc]

/-- `linFHSetup S` is uniform strict PPT on `(κ, ℓ)`. -/
theorem isPPTOn_linFHSetup (S : PrimePairingSetup) :
    IsPPTOn (encProd encUnary encUnary) (encLinFHMsk S.P.G₀)
      (fun p => linFHSetup S p.1 p.2) := by
  have _ := S.setup_ppt
  have _ : IsPPTOn (encProd (encProd encUnary encUnary) S.P.G₀.encDesc) (encLinFHMsk S.P.G₀)
      (fun pair => linFHSetupGivenDesc S.P.G₀ pair.1.1 pair.1.2 pair.2) :=
    (isPPTOn_linFHSetupGivenDesc S.P.G₀).preprocess
      (encLinFHSetupInput_mk_polyTime S.P.G₀ (by polytime) (by polytime) (by polytime))
  realize_ppt [linFHSetup]

/-- `linFHKeyExps` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_linFHKeyExps :
    ComputableInPolyTime (fun x : LinFHKeyExpsInput => linFHKeyExps x.q x.data x.keyVec x.rand)
      encLinFHKeyExpsInput (encList encNat) := by
  have hpaired : ComputableInPolyTime (fun x : LinFHKeyExpsInput => x.data.slots.zip x.keyVec)
      encLinFHKeyExpsInput (encList (encProd encLinFHSlot encNat)) := by polytime
  have hdot (f : LinFHSlot → ℕ) (hf : ComputableInPolyTime f encLinFHSlot encNat)
      (hfLen : ∀ sl, (encNat (f sl)).length ≤ (encLinFHSlot sl).length) :
      ComputableInPolyTime (fun x : LinFHKeyExpsInput =>
        (x.data.slots.zip x.keyVec).foldl (fun acc (sl, xi) => (acc + f sl * xi) % x.q) 0)
        encLinFHKeyExpsInput encNat := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := encLinFHKeyExpsInput)
      (encA := encProd encLinFHSlot encNat) (encB := encNat)
      (encL := encList (encProd encLinFHSlot encNat)) (encP := encNat)
      (par := fun x => x.q) (list := fun x => x.data.slots.zip x.keyVec) (init := fun _ => 0)
      (step := fun q acc (sl, xi) => (acc + f sl * xi) % q) (by polytime) hpaired (.const 0)
      (by have _ : ComputableInPolyTime (fun t : (ℕ × ℕ) × (LinFHSlot × ℕ) => f t.2.1)
            (encProd (encProd encNat encNat) (encProd encLinFHSlot encNat)) encNat :=
            hf.comp (by polytime)
          polytime)
      (growth := fun x => 2 * (encLinFHKeyExpsInput x).length + 1) (by growth_poly)
      fun x acc ⟨sl, xi⟩ hmem => ?_
    have : (encLinFHKeyExpsInput x).length = 2 * (encNat x.q).length +
        2 * (encLinFHMskData x.data).length + 2 * (encList encNat x.keyVec).length +
        (encNat x.rand).length + 3 := by
      enc_len [encLinFHKeyExpsInput_apply, encLinFHKeyExpsInputFields]
    have := length_le_encList_of_mem encLinFHSlot (List.of_mem_zip hmem).1
    have : (encList encLinFHSlot x.data.slots).length ≤ (encLinFHMskData x.data).length := by
      enc_len [encLinFHMskData_apply, encLinFHMskDataFields]
    have := length_le_encList_of_mem encNat (List.of_mem_zip hmem).2
    have := length_encNat_mono (Nat.mod_le (acc + f sl * xi) x.q)
    have hadd : (encNat (acc + f sl * xi)).length ≤
        (encNat acc).length + (encNat (f sl * xi)).length + 1 := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_add_le acc (f sl * xi)
    have := length_encNat_mul_le (f sl) xi
    have := hfLen sl
    dsimp only
    omega
  have _ := computableInPolyTime_negModNat (by polytime : ComputableInPolyTime
      (fun x : LinFHKeyExpsInput => x.q) encLinFHKeyExpsInput encNat)
    (hdot LinFHSlot.w (by polytime) fun sl => by enc_len [encLinFHSlot_apply, encLinFHSlotFields])
  have _ := computableInPolyTime_negModNat (by polytime : ComputableInPolyTime
      (fun x : LinFHKeyExpsInput => x.q) encLinFHKeyExpsInput encNat)
    (hdot LinFHSlot.v (by polytime) fun sl => by enc_len [encLinFHSlot_apply, encLinFHSlotFields])
  have htail : ComputableInPolyTime (fun x : LinFHKeyExpsInput =>
        (x.data.slots.zip x.keyVec).map fun (sl, xi) =>
          (xi + x.rand * sl.w' + (x.rand * x.data.b % x.q) * sl.v') % x.q)
      encLinFHKeyExpsInput (encList encNat) :=
    ComputableInPolyTime.mapWithInput hpaired (by
      let encStep := encProd encLinFHKeyExpsInput (encProd encLinFHSlot encNat)
      have _ : ComputableInPolyTime (fun q : LinFHKeyExpsInput × (LinFHSlot × ℕ) => q.2.1.w')
          encStep encNat := by polytime
      have _ : ComputableInPolyTime (fun q : LinFHKeyExpsInput × (LinFHSlot × ℕ) => q.2.1.v')
          encStep encNat := by polytime
      polytime)
  unfold linFHKeyExps
  have _ := htail
  polytime

/-- `linFHKeyGen` is uniform strict PPT. -/
theorem isPPTOn_linFHKeyGen (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encLinFHKeyGenInput P) encElemVec
      (fun x => linFHKeyGen P x.secParam x.msk x.keyVec) := by
  have hsamp : IsPPTOn (encLinFHKeyGenInput P) encNat
      (fun x => P.G₀.sampleExp x.secParam x.msk.desc) :=
    P.G₀.isPPTOn_sampleExp (by polytime) (by polytime)
  let encKN := encProd (encLinFHKeyGenInput P) encNat
  have hpost : ComputableInPolyTime
      (fun p : LinFHKeyGenInput P × ℕ =>
        (linFHKeyExps (P.G₀.order p.1.msk.desc) p.1.msk.data
          (leftSlot p.1.msk.dim p.1.keyVec) p.2).map
          fun e => P.G₀.smul (p.1.msk.desc, e,
            P.G₀.encode p.1.msk.desc (P.G₀.generator p.1.msk.desc)))
      encKN encElemVec := by
    have hleft : ComputableInPolyTime
        (fun p : LinFHKeyGenInput P × ℕ => leftSlot p.1.msk.dim p.1.keyVec)
        encKN (encList encNat) := by
      unfold leftSlot twoSlot
      have _ := computableInPolyTime_padZero (encIn := encKN)
        (n := fun p : LinFHKeyGenInput P × ℕ => p.1.msk.dim) (v := fun p => p.1.keyVec)
        (by polytime) (by polytime)
      have _ := computableInPolyTime_padZero (encIn := encKN)
        (n := fun p : LinFHKeyGenInput P × ℕ => p.1.msk.dim) (v := fun _ => ([] : List ℕ))
        (by polytime) (.const [])
      polytime
    have hexps : ComputableInPolyTime
        (fun p : LinFHKeyGenInput P × ℕ =>
          linFHKeyExps (P.G₀.order p.1.msk.desc) p.1.msk.data
            (leftSlot p.1.msk.dim p.1.keyVec) p.2)
        encKN (encList encNat) :=
      computableInPolyTime_linFHKeyExps.comp
        (encLinFHKeyExpsInput_mk_polyTime (P.G₀.computableInPolyTime_order.comp (by polytime))
          (by polytime) hleft (by polytime))
    exact ComputableInPolyTime.mapWithInput hexps
      (P.G₀.computableInPolyTime_smul.comp
        ((by polytime : ComputableInPolyTime (fun q : (LinFHKeyGenInput P × ℕ) × ℕ =>
            q.1.1.msk.desc) (encProd encKN encNat) P.G₀.encDesc).prod
          ((ComputableInPolyTime.snd _ _).prod
            (P.G₀.computableInPolyTime_generator.comp (by polytime)))))
  exact (hsamp.map_with (f := fun x r =>
      (linFHKeyExps (P.G₀.order x.msk.desc) x.msk.data (leftSlot x.msk.dim x.keyVec) r).map
        fun e => P.G₀.smul (x.msk.desc, e, P.G₀.encode x.msk.desc (P.G₀.generator x.msk.desc)))
      hpost).congr fun x => by
    simp [linFHKeyGen, ProbComp.eval_map]

/-- `linFHEncDetWord` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_linFHEncDetWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : LinFHEncDetInput P => linFHEncDetWord P x.desc x.dim x.data x.msg x.rand)
      (encLinFHEncDetInput P) encElemVec := by
  obtain ⟨D, c, hts, _⟩ := isLinStream_linFHEncDetWord P
  have hbd (x : LinFHEncDetInput P) :
      c * ((encLinFHEncDetInput P x).length +
        (x.dim + x.data.slots.length + x.msg.length + 1) *
          (linFHEncDetParamSize P x + 1) ^ D + 1) ≤
      c * (3 * 4 ^ D + 3) * ((encLinFHEncDetInput P x).length + 1) ^ (D + 1) := by
    set L := (encLinFHEncDetInput P x).length
    have hLdef : L = 2 * (P.G₀.encDesc x.desc).length + 2 * x.dim +
        2 * (2 * (encNat x.data.a).length + 2 * (encNat x.data.b).length +
          2 * (encNat x.data.w'0).length + 2 * (encNat x.data.w'1).length +
          2 * (encNat x.data.v'0).length + 2 * (encNat x.data.v'1).length +
          (encList encLinFHSlot x.data.slots).length + 6) +
        2 * (encList encNat x.msg).length + (encNat x.rand).length + 4 := by
      dsimp only [L]
      enc_len [encLinFHEncDetInput_apply, encLinFHEncDetInputFields,
        encLinFHMskData_apply, encLinFHMskDataFields]
    have hM : linFHEncDetParamSize P x ≤ 4 * L := by
      have h1 : listMax (fun sl => (encLinFHSlot sl).length) x.data.slots ≤ L :=
        listMax_le fun sl hsl => (length_le_encList_of_mem encLinFHSlot hsl).trans (by omega)
      have h2 : listMax (fun a => (encNat a).length) x.msg ≤ L :=
        listMax_le fun a ha => (length_le_encList_of_mem encNat ha).trans (by omega)
      unfold linFHEncDetParamSize
      omega
    have hsl : x.data.slots.length ≤ L :=
      (length_le_length_encList encLinFHSlot x.data.slots).trans (by omega)
    have hml : x.msg.length ≤ L := (length_le_length_encList encNat x.msg).trans (by omega)
    have hpow : (linFHEncDetParamSize P x + 1) ^ D ≤ 4 ^ D * (L + 1) ^ D :=
      (Nat.pow_le_pow_left (by omega) D).trans_eq (Nat.mul_pow 4 (L + 1) D)
    have hmul : (x.dim + x.data.slots.length + x.msg.length + 1) *
        (linFHEncDetParamSize P x + 1) ^ D ≤ 3 * 4 ^ D * (L + 1) ^ (D + 1) :=
      (Nat.mul_le_mul (show x.dim + x.data.slots.length + x.msg.length + 1 ≤ 3 * (L + 1) by omega)
        hpow).trans_eq (by
        rw [pow_succ]
        ring)
    have hL1 : L + 1 ≤ (L + 1) ^ (D + 1) := Nat.le_self_pow (by omega) (L + 1)
    have hsum : L + (x.dim + x.data.slots.length + x.msg.length + 1) *
        (linFHEncDetParamSize P x + 1) ^ D + 1 ≤ (3 * 4 ^ D + 3) * (L + 1) ^ (D + 1) := by
      nlinarith
    exact (Nat.mul_le_mul_left c hsum).trans_eq (by ring)
  exact ⟨fun n => c * (3 * 4 ^ D + 3) * (n + 1) ^ (D + 1),
    fun n => c * (3 * 4 ^ D + 3) * (n + 1) ^ (D + 1),
    by fun_prop, by fun_prop, hts.mono hbd hbd⟩

/-- `linFHEnc` is uniform strict PPT. -/
theorem isPPTOn_linFHEnc (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encLinFHEncInput P) encElemVec
      (fun x => linFHEnc P x.secParam x.msk x.msg) := by
  have hsamp : IsPPTOn (encLinFHEncInput P) encNat
      (fun x => P.G₀.sampleExp x.secParam x.msk.desc) :=
    P.G₀.isPPTOn_sampleExp (by polytime) (by polytime)
  have hpost : ComputableInPolyTime
      (fun p : LinFHEncInput P × ℕ =>
        linFHEncDetWord P p.1.msk.desc p.1.msk.dim p.1.msk.data p.1.msg p.2)
      (encProd (encLinFHEncInput P) encNat) encElemVec :=
    (computableInPolyTime_linFHEncDetWord P).comp
      (encLinFHEncDetInput_mk_polyTime P (by polytime) (by polytime) (by polytime)
        (by polytime) (by polytime))
  exact (hsamp.map_with (f := fun x s =>
      linFHEncDetWord P x.msk.desc x.msk.dim x.msk.data x.msg s) hpost).congr fun x => by
    simp [linFHEnc, ProbComp.eval_map]

/-- `linFHDecGT` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_linFHDecGT (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime (fun x : LinFHDecInput P => linFHDecGT P x.desc x.dim x.sk x.ct)
      (encLinFHDecInput P) (encSilentOption encBits) := by
  unfold linFHDecGT
  exact computableInPolyTime_dpvsPairWord P (by polytime) (by polytime) (by polytime) (by polytime)

/-- `linFHDec` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_linFHDec (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime (fun x : LinFHDecInput P => linFHDec P x.desc x.dim x.bound x.sk x.ct)
      (encLinFHDecInput P) (encSilentOption encIntBin) := by
  have hgt := computableInPolyTime_linFHDecGT P
  have hdlog := P.GT.toFamily.computableInPolyTime_boundedDLog
    (encIn := encProd (encLinFHDecInput P) encBits)
    (d := fun p => p.1.desc) (B := fun p => p.1.bound) (target := fun p => p.2)
    (by polytime) (by polytime) (by polytime)
  exact (hgt.optionElimWithInput (.const none) hdlog).of_enc_eq fun x => by
    unfold linFHDec
    cases linFHDecGT P x.desc x.dim x.sk x.ct <;> rfl

private theorem computableInPolyTime_linFHInExp_msm (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {slots : α → List LinFHSlot} {words : α → List (List Bool)}
    {f : LinFHSlot → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hslots : ComputableInPolyTime slots encIn (encList encLinFHSlot))
    (hwords : ComputableInPolyTime words encIn encElemVec)
    (hf : ComputableInPolyTime f encLinFHSlot encNat)
    (hvalid : ∀ a, ∀ w ∈ words a, w ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime
      (fun a => F.groupMsmWord (d a) ((slots a).map fun sl => negModNat (F.order (d a)) (f sl))
        (words a)) encIn encBits := by
  have _ : ComputableInPolyTime (fun p : ℕ × LinFHSlot => f p.2)
      (encProd encNat encLinFHSlot) encNat := hf.comp (by polytime)
  exact F.computableInPolyTime_groupMsmWord_on hd
    (ComputableInPolyTime.mapWith (by polytime : ComputableInPolyTime
        (fun p : ℕ × LinFHSlot => negModNat p.1 (f p.2)) (encProd encNat encLinFHSlot) encNat)
      (F.computableInPolyTime_order.comp hd) hslots)
    hwords hvalid

private theorem computableInPolyTime_linFHInExp_slotsMap (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {slots : α → List LinFHSlot} {c1 c2 : α → ℕ}
    {words : α → List (List Bool)} {f1 f2 : LinFHSlot → ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hslots : ComputableInPolyTime slots encIn (encList encLinFHSlot))
    (hc1 : ComputableInPolyTime c1 encIn encNat) (hc2 : ComputableInPolyTime c2 encIn encNat)
    (hwords : ComputableInPolyTime words encIn encElemVec)
    (hf1 : ComputableInPolyTime f1 encLinFHSlot encNat)
    (hf2 : ComputableInPolyTime f2 encLinFHSlot encNat) :
    ComputableInPolyTime
      (fun a => ((slots a).zip (words a)).map fun (sl, w) =>
        F.add (d a, w, F.smul (d a, (c1 a * f1 sl + c2 a * f2 sl) % F.order (d a),
          F.encode (d a) (F.generator (d a))))) encIn encElemVec := by
  let encStep := encProd (encProd (encProd F.encDesc encBits)
    (encProd encNat (encProd encNat encNat))) (encProd encLinFHSlot encBits)
  have hexp : ComputableInPolyTime
      (fun p : ((F.Desc × List Bool) × (ℕ × (ℕ × ℕ))) × (LinFHSlot × List Bool) =>
        (p.1.2.2.1 * f1 p.2.1 + p.1.2.2.2 * f2 p.2.1) % p.1.2.1) encStep encNat := by
    have _ : ComputableInPolyTime (fun p : _ => f1 p.2.1) encStep encNat := hf1.comp (by polytime)
    have _ : ComputableInPolyTime (fun p : _ => f2 p.2.1) encStep encNat := hf2.comp (by polytime)
    polytime
  exact ComputableInPolyTime.mapWith
    (F.computableInPolyTime_add.comp
      ((by polytime : ComputableInPolyTime (fun p : _ => p.1.1.1) encStep F.encDesc).prod
        ((by polytime : ComputableInPolyTime (fun p : _ => p.2.2) encStep encBits).prod
          (F.computableInPolyTime_smul.comp
            ((by polytime : ComputableInPolyTime (fun p : _ => p.1.1.1) encStep F.encDesc).prod
              (hexp.prod (by polytime : ComputableInPolyTime (fun p : _ => p.1.1.2)
                encStep encBits)))))))
    ((hd.prod (F.computableInPolyTime_generator.comp hd)).prod
      ((F.computableInPolyTime_order.comp hd).prod (hc1.prod hc2)))
    ((ComputableInPolyTime.zip encLinFHSlot encBits).comp (hslots.prod hwords))

private theorem computableInPolyTime_linFHInExp_hdr (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {e : α → ℕ} {u : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (he : ComputableInPolyTime e encIn encNat)
    (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun a => F.smul (d a, e a, F.encode (d a) (F.generator (d a))))
      encIn encBits ∧
    ComputableInPolyTime (fun a => F.add (d a, u a,
      F.smul (d a, e a, F.encode (d a) (F.generator (d a))))) encIn encBits ∧
    ComputableInPolyTime (fun a => F.add (d a,
      F.smul (d a, e a, F.encode (d a) (F.generator (d a))), u a)) encIn encBits := by
  have _ := F.computableInPolyTime_generator.comp hd
  have hsm : ComputableInPolyTime
      (fun a => F.smul (d a, e a, F.encode (d a) (F.generator (d a)))) encIn encBits :=
    F.computableInPolyTime_smul.comp (by polytime)
  exact ⟨hsm, F.computableInPolyTime_add.comp (by polytime),
    F.computableInPolyTime_add.comp (by polytime)⟩

/-- Generic in-the-exponent key encoder `linFHKeyInExp` is uniformly computable in polynomial time
on valid encoded `F`-element vectors. -/
theorem computableInPolyTime_linFHKeyInExp_on (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {data : α → LinFHMskData} {r : α → ℕ} {words : α → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hdata : ComputableInPolyTime data encIn encLinFHMskData)
    (hr : ComputableInPolyTime r encIn encNat)
    (hwords : ComputableInPolyTime words encIn encElemVec)
    (hvalid : ∀ a, ∀ w ∈ words a, w ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => linFHKeyInExp F (d a) (data a) (r a) (words a))
      encIn encElemVec := by
  have _ := F.computableInPolyTime_order.comp hd
  have hslots : ComputableInPolyTime (fun a => (data a).slots) encIn (encList encLinFHSlot) := by
    polytime
  have hrb : ComputableInPolyTime (fun a => r a * (data a).b % F.order (d a)) encIn encNat := by
    polytime
  have h0 := (computableInPolyTime_linFHInExp_hdr F (e := fun a => r a % F.order (d a)) hd
    (by polytime) (.const [])).1
  have h1 := (computableInPolyTime_linFHInExp_hdr F hd hrb (.const [])).1
  have h2 := (computableInPolyTime_linFHInExp_hdr F
    (e := fun a => (r a * (data a).w'0 + r a * (data a).b % F.order (d a) * (data a).v'0) %
      F.order (d a)) hd (by polytime)
    (computableInPolyTime_linFHInExp_msm F (f := LinFHSlot.w) hd hslots hwords
      (by polytime) hvalid)).2.1
  have h3 := (computableInPolyTime_linFHInExp_hdr F
    (e := fun a => (r a * (data a).w'1 + r a * (data a).b % F.order (d a) * (data a).v'1) %
      F.order (d a)) hd (by polytime)
    (computableInPolyTime_linFHInExp_msm F (f := LinFHSlot.v) hd hslots hwords
      (by polytime) hvalid)).2.1
  have htail := computableInPolyTime_linFHInExp_slotsMap F hd hslots hr hrb hwords
    (by polytime : ComputableInPolyTime LinFHSlot.w' _ _)
    (by polytime : ComputableInPolyTime LinFHSlot.v' _ _)
  unfold linFHKeyInExp
  exact h0.cons' (h1.cons' (h2.cons' (h3.cons' htail)))

/-- Generic in-the-exponent ciphertext encoder `linFHEncInExp` is uniformly computable in
polynomial time on valid encoded `F`-element vectors. -/
theorem computableInPolyTime_linFHEncInExp_on (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {data : α → LinFHMskData} {s : α → ℕ} {words : α → List (List Bool)}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hdata : ComputableInPolyTime data encIn encLinFHMskData)
    (hs : ComputableInPolyTime s encIn encNat)
    (hwords : ComputableInPolyTime words encIn encElemVec)
    (hvalid : ∀ a, ∀ w ∈ words a, w ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => linFHEncInExp F (d a) (data a) (s a) (words a))
      encIn encElemVec := by
  have _ := F.computableInPolyTime_order.comp hd
  have hslots : ComputableInPolyTime (fun a => (data a).slots) encIn (encList encLinFHSlot) := by
    polytime
  have hsa : ComputableInPolyTime (fun a => s a * (data a).a % F.order (d a)) encIn encNat := by
    polytime
  have hyt := computableInPolyTime_linFHInExp_slotsMap F hd hslots hs hsa hwords
    (by polytime : ComputableInPolyTime LinFHSlot.w _ _)
    (by polytime : ComputableInPolyTime LinFHSlot.v _ _)
  have hytValid : ∀ a, ∀ w ∈ ((data a).slots.zip (words a)).map (fun (sl, yw) =>
      F.add (d a, yw, F.smul (d a, (s a * sl.w + (s a * (data a).a % F.order (d a)) * sl.v) %
        F.order (d a), F.encode (d a) (F.generator (d a))))),
      w ∈ Set.range (F.encode (d a)) := fun a w hw => by
    rcases List.mem_map.mp hw with ⟨⟨sl, yw⟩, hmem, rfl⟩
    obtain ⟨g, rfl⟩ := hvalid a yw (List.of_mem_zip hmem).2
    dsimp only
    rw [F.smul_encode, F.add_encode]
    exact ⟨_, rfl⟩
  have h0 := (computableInPolyTime_linFHInExp_hdr F
    (e := fun a => negModNat (F.order (d a))
      (((data a).w'0 * s a + (data a).w'1 * (s a * (data a).a % F.order (d a))) % F.order (d a))) hd
    (by polytime)
    (computableInPolyTime_linFHInExp_msm F (f := LinFHSlot.w') hd hslots hyt
      (by polytime) hytValid)).2.2
  have h1 := (computableInPolyTime_linFHInExp_hdr F
    (e := fun a => negModNat (F.order (d a))
      (((data a).v'0 * s a + (data a).v'1 * (s a * (data a).a % F.order (d a))) % F.order (d a))) hd
    (by polytime)
    (computableInPolyTime_linFHInExp_msm F (f := LinFHSlot.v') hd hslots hyt
      (by polytime) hytValid)).2.2
  have h2 := (computableInPolyTime_linFHInExp_hdr F (e := fun a => s a % F.order (d a)) hd
    (by polytime) (.const [])).1
  have h3 := (computableInPolyTime_linFHInExp_hdr F hd hsa (.const [])).1
  unfold linFHEncInExp
  exact h0.cons' (h1.cons' (h2.cons' (h3.cons' hyt)))

/-- `linFHViewComp` is uniform strict PPT. -/
theorem isPPTOn_linFHViewComp (P : BiDecodablePairingGroupFamily) :
    IsPPTOn (encLinFHViewInput P) (encDPVSView P.G₀)
      (fun x => linFHViewComp P x.secParam x.dim x.desc x.keyVecs x.msgVecs) := by
  have hsetup : IsPPTOn (encLinFHViewInput P) (encLinFHMsk P.G₀)
      (fun x => linFHSetupGivenDesc P.G₀ x.secParam x.dim x.desc) :=
    (isPPTOn_linFHSetupGivenDesc P.G₀).preprocess
      (encLinFHSetupInput_mk_polyTime P.G₀ (by polytime) (by polytime) (by polytime))
  have hsks : IsPPTOn (encProd (encLinFHViewInput P) (encLinFHMsk P.G₀)) encElemMat
      (fun p => p.1.keyVecs.mapM (linFHKeyGen P p.1.secParam p.2)) :=
    IsPPTOn.mapMWith
      ((isPPTOn_linFHKeyGen P).preprocess
        (encLinFHKeyGenInput_mk_polyTime P (by polytime) (by polytime) (by polytime)))
      (by polytime)
  have hcts : IsPPTOn (encProd (encProd (encLinFHViewInput P) (encLinFHMsk P.G₀)) encElemMat)
      encElemMat
      (fun q => q.1.1.msgVecs.mapM (linFHEnc P q.1.1.secParam q.1.2)) :=
    IsPPTOn.mapMWith
      ((isPPTOn_linFHEnc P).preprocess
        (encLinFHEncInput_mk_polyTime P (by polytime) (by polytime) (by polytime)))
      (by polytime)
  have hstep2 := hsks.bind_with
    (second := fun p sks =>
      (fun cts => (⟨p.1.desc, sks, cts⟩ : DPVSView P.G₀)) <$>
        p.1.msgVecs.mapM (linFHEnc P p.1.secParam p.2))
    (hcts.map_with (f := fun q cts => (⟨q.1.1.desc, q.2, cts⟩ : DPVSView P.G₀))
      (encDPVSView_mk_polyTime P.G₀ (by polytime) (by polytime) (by polytime)))
  have hfull := hsetup.bind_with
    (second := fun x msk => do
      let sks ← x.keyVecs.mapM (linFHKeyGen P x.secParam msk)
      (fun cts => (⟨x.desc, sks, cts⟩ : DPVSView P.G₀)) <$>
        x.msgVecs.mapM (linFHEnc P x.secParam msk))
    hstep2
  exact hfull.congr fun x => by
    simp [linFHViewComp, ProbComp.eval_bind, ProbComp.eval_map]

end Cslib.Crypto.AdvancedEnc.IPFE
