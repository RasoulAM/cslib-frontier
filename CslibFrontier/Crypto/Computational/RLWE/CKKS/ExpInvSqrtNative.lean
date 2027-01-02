/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ExpInvSqrtNative.Core

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Exp, Inv, Div, Sqrt, and InvSqrt

Re-exports the definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, `CKKS.decode`
bridges, and error bounds from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean`, and proves uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates reusing
`CslibFrontier/Crypto/Computational/RLWE/CKKS/LeveledNative.lean` (zero Chebyshev dependency;
background: [CheonHanKimKimSong2018, CheonKimKimSong2017]). Concrete active, boundary, and
input-separation witnesses live in `CslibFrontierTests.Crypto.CKKS`
(`section NativeLeveledWitnesses`).

## Scope

All 11 registered `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in
unary (`encUnary`). Iteration count `r`, level `ℓ`, leveled keys `keys`, `invTwoPow`,
`wilkesConsts`, signed secret key `s_key`, masks, messages, errors, and ciphertexts use binary
encodings (`encNat`, `encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`,
`encWilkesStepConsts`). `ckksRepeatSquareResidues` clamps `r` and `ckksInvResidues` clamps `r - 1`
against `keys.qs.length` (folding over linear `drop`/`take`/`zip`/`reverse` key slices), while
`ckksSqrtResidues` and `ckksInvSqrtResidues` derive
`r = wilkesConsts.length`. `leveledKeysResidues`, `invTwoPow`, and `ckksWilkesConsts` are
`noncomputable` / precomputed binary inputs, so the PPT bounds are polynomial in their encoded
sizes rather than in binary `r` or real coefficients. Complex-slot `CKKS.decode` is `noncomputable`
and lies outside the PPT theorems (which cover residue evaluation and centered integer decryption
only).

All 32 headline theorems (21 in
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean` and 11 headline PPT
theorems here) are registered in `CslibFrontierResults.Entries.CKKSExpInvSqrtNative`; the two
stage-step PPT theorems `computableInPolyTime_ckksInvStepResidues` and
`computableInPolyTime_ckksWilkesStepResidues` remain public. Noise and real/complex
approximation bounds are chained from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpApprox.lean`,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/InverseApprox.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/CKKS/SqrtApprox.lean`. Range reduction and IND-CPA
security reductions are out of scope.

## Main results

* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvStepResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksWilkesStepResidues`: uniform `@[fun_prop]`
  polynomial-time certificates for the shared Goldschmidt and Wilkes–Goldschmidt fold steps (only
  `d` is unary).
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksRepeatSquareResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksExpResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDivResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSqrtResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvSqrtResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates for native evaluators (only `d` is unary).
* `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksExpDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksDivDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksSqrtDecryptResidues`,
  `Cslib.Crypto.RLWE.CKKS.computableInPolyTime_ckksInvSqrtDecryptResidues`: uniform `@[fun_prop]`
  polynomial-time Turing machine certificates for encrypt–evaluate–centered integer decrypt
  pipelines (only `d` is unary).

## References

Background references only.

* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, pp. 360–384,
  Springer, 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, pp. 409–437,
  Springer, 2017.
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Local Encoding-Bound and Key-Slice Helpers -/

private theorem mem_encNat_le_of_keys_qs {maxBits : ℕ} {keys : CKKSLeveledKeysResidues} {q : ℕ}
    (hm : q ∈ keys.qs) (hk : (encCKKSLeveledKeysResidues keys).length ≤ maxBits) :
    (encNat q).length ≤ maxBits := by
  have h1 := length_two_encElem_le_encList encNat hm
  have h2 : (encList encNat keys.qs).length ≤ (encCKKSLeveledKeysResidues keys).length := by
    enc_len [encCKKSLeveledKeysResidues_apply]
  omega

private theorem ctBounded_input_mono {d maxLen maxBits : ℕ} (ct : List ℕ × List ℕ)
    (hm : d + (encCtResidues ct).length ≤ maxLen)
    (hb : (encNat 0).length + (encCtResidues ct).length ≤ maxBits) :
    ctBounded maxLen maxBits ct :=
  let ⟨hl1, hl2, hb1, hb2⟩ := ctBounded_input_le (d := d) ct hb
  ⟨hl1.trans hm, hl2.trans hm, hb1, hb2⟩

private theorem sub_ctBounded_of_lhs (q maxLen maxBits : ℕ) (a b : List ℕ × List ℕ)
    (ha : ctBounded maxLen maxBits a) (hqB : (encNat q).length ≤ maxBits) :
    ctBounded maxLen maxBits (ctSubResidues q a b) :=
  have h1 xs ys (hb : ∀ r ∈ xs, (encNat r).length ≤ maxBits) :
      ∀ r ∈ subResidues q xs ys, (encNat r).length ≤ maxBits := fun _ hr => by
    obtain ⟨⟨x, y⟩, hz, rfl⟩ := List.mem_map.mp hr
    cases q with
    | zero => exact (length_encNat_mono (by omega)).trans (hb x (List.of_mem_zip hz).1)
    | succ _ => exact (length_encNat_mono ((Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
        (Int.emod_lt_of_pos _ (by omega))).le).trans hqB
  let ⟨hl1, hl2, hb1, hb2⟩ := ha
  ⟨by simpa [ctSubResidues, subResidues] using (Nat.min_le_left _ _).trans hl1,
   by simpa [ctSubResidues, subResidues] using (Nat.min_le_left _ _).trans hl2,
   h1 a.1 b.1 hb1, h1 a.2 b.2 hb2⟩

private theorem ppt_levelSlice {α β : Type} {enc : α ↪ List Bool} (encB : β ↪ List Bool)
    {xs : α → List β} {start len : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encB))
    (hstart : ComputableInPolyTime start enc encNat)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => ((xs x).drop (start x)).take (len x)) enc (encList encB) := by
  have hst := ComputableInPolyTime.binary_min_unary'
    ((ComputableInPolyTime.length_list encB).comp hxs) hstart
  have h := ComputableInPolyTime.listTakeWithInput
    (ComputableInPolyTime.listDropWithInput hxs hst) hlen
  have heq : (fun x => ((xs x).drop (min (xs x).length (start x))).take (len x)) =
      fun x => ((xs x).drop (start x)).take (len x) :=
    funext fun x => by
      by_cases hk : start x ≤ (xs x).length
      · rw [min_eq_right hk]
      · rw [min_eq_left (Nat.le_of_not_ge hk), List.drop_eq_nil_of_le (Nat.le_of_not_ge hk),
          List.drop_eq_nil_of_le le_rfl]
  exact heq ▸ h

private theorem ppt_levelSlicePair {α β γ : Type} {enc : α ↪ List Bool}
    (e₁ : β ↪ List Bool) (e₂ : γ ↪ List Bool) {xs : α → List β} {ys : α → List γ}
    {s₁ s₂ len : α → ℕ} (hxs : ComputableInPolyTime xs enc (encList e₁))
    (hys : ComputableInPolyTime ys enc (encList e₂))
    (hs₁ : ComputableInPolyTime s₁ enc encNat) (hs₂ : ComputableInPolyTime s₂ enc encNat)
    (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun x => (((xs x).drop (s₁ x)).take (len x)).zip
      (((ys x).drop (s₂ x)).take (len x))) enc (encList (encProd e₁ e₂)) :=
  (ComputableInPolyTime.zip e₁ e₂).comp
    ((ppt_levelSlice e₁ hxs hs₁ hlen).prod (ppt_levelSlice e₂ hys hs₂ hlen))

private theorem ppt_keyFields {α : Type} {enc : α ↪ List Bool}
    {keys : α → CKKSLeveledKeysResidues}
    (hk : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues) :
    ComputableInPolyTime (fun x => (keys x).qs) enc (encList encNat) ∧
    ComputableInPolyTime (fun x => (keys x).deltas) enc (encList encIntBin) ∧
    ComputableInPolyTime (fun x => (keys x).ksLens) enc (encList encNat) ∧
    ComputableInPolyTime (fun x => (keys x).rlks) enc (encList encKeySwitchKeyResidues) :=
  ⟨by polytime, by polytime, by polytime, by polytime⟩

private theorem ppt_linComb_singleton {α : Type} {enc : α ↪ List Bool}
    {d qh ql : α → ℕ} {c : α → ℤ} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hqh : ComputableInPolyTime qh enc encNat)
    (hql : ComputableInPolyTime ql enc encNat) (hc : ComputableInPolyTime c enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksLinCombRescaleResidues (d x) (qh x) (ql x) [c x] [ct x])
      enc encCtResidues :=
  computableInPolyTime_ckksLinCombRescaleResidues hd hqh hql
    (hc.cons' (.const [])) (hct.cons' (.const []))

private theorem ppt_pair_ct_enc_le {c₁ c₂ : List ℕ × List ℕ} {maxLen maxBits : ℕ}
    (h₁ : ctBounded maxLen maxBits c₁) (h₂ : ctBounded maxLen maxBits c₂) :
    (encProd encCtResidues encCtResidues (c₁, c₂)).length ≤
      3 * (3 * (maxLen * (2 * maxBits + 1)) + 1) + 1 := by
  have hb1 := ctBounded_enc_le h₁
  have hb2 := ctBounded_enc_le h₂
  rw [encProd_apply, List.length_append, length_delimit]
  dsimp only
  omega

/-! ### 2. `@[fun_prop]` Polynomial-Time Certificates -/

/-- `ckksRepeatSquareResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksRepeatSquareResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksRepeatSquareResidues (d x) (r x) (ℓ x) (keys x) (ct x))
      enc encCtResidues := by
  let maxLen x := d x + (encCtResidues (ct x)).length
  let maxBits x := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct x)).length
  have ⟨hqs, _, hks, hrk⟩ := ppt_keyFields hkeys
  have hst := (ComputableInPolyTime.binary_min_unary'
    ((ComputableInPolyTime.length_list encNat).comp hqs) hr).of_enc_eq fun _ =>
      congrArg encUnary (Nat.min_comm _ _)
  have hℓ1 : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat := by realize_ppt
  have hsched := (ComputableInPolyTime.listReverse _).comp
    ((ComputableInPolyTime.zip (encProd encNat encNat)
      (encProd encNat encKeySwitchKeyResidues)).comp
      ((ppt_levelSlicePair encNat encNat hqs hqs hℓ1 hℓ hst).prod
       (ppt_levelSlicePair encNat encKeySwitchKeyResidues hks hrk hℓ1 hℓ1 hst)))
  have hsize : PolyBounded (fun x => (enc x).length)
      (fun x => 3 * (maxLen x * (2 * maxBits x + 1)) + 1) := by
    have := (⟨hd.polyBounded_length, hkeys.polyBounded_length, hct.polyBounded_length⟩ :
      _ ∧ _ ∧ _)
    dsimp only [maxLen, maxBits]
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encA := encProd (encProd encNat encNat) (encProd encNat encKeySwitchKeyResidues))
    (step := fun (par : ℕ × ℕ) acc (e : (ℕ × ℕ) × (ℕ × List (List ℕ × List ℕ))) =>
      ckksMulRescaleResidues par.1 e.1.1 e.1.2 par.2 e.2.1 e.2.2 acc acc)
    (hd.prod (by polytime : ComputableInPolyTime (fun x => (keys x).b) enc encNat))
    hsched hct
    (computableInPolyTime_ckksMulRescaleResidues (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
    (fun x acc => ctBounded (maxLen x) (maxBits x) acc)
    (fun x => ctBounded_input_mono (ct x) le_rfl (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (fun x _ e hm _ =>
      have hqmem : e.1.2 ∈ (keys x).qs :=
        List.mem_of_mem_drop (List.mem_of_mem_take
          (List.of_mem_zip (List.of_mem_zip (List.mem_reverse.mp hm)).1).2)
      ckksMulRescaleResidues_ctBounded _ _ _ _ _ (maxLen x) (maxBits x) _ _ _
        (Nat.le_add_right _ _)
        (mem_encNat_le_of_keys_qs hqmem (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    hsize (fun _ _ h => ctBounded_enc_le h)
  have ⟨_, hqℓ, _⟩ := computableInPolyTime_keysLookup hkeys hℓ1 hℓ
  have hz := (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0)).prod
    (ComputableInPolyTime.replicate hd (.const (encOut := encNat) 0))
  have hcond : ComputableInPolyTime
      (fun x => decide (r x ≠ 0 ∧ (keys x).qs.getD (ℓ x) 0 ≤ 1)) enc encBool := by realize_ppt
  simpa only [ckksRepeatSquareResidues, decide_eq_true_eq, Function.comp_apply] using
    ComputableInPolyTime.ite' hcond hz hfold

/-- `ckksExpResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, `invTwoPow`, and `ct`. -/
@[fun_prop]
theorem computableInPolyTime_ckksExpResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {invTwoPow : α → ℤ}
    {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hinv : ComputableInPolyTime invTwoPow enc encIntBin)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksExpResidues (d x) (r x) (ℓ x) (keys x) (invTwoPow x) (ct x))
      enc encCtResidues := by
  have ⟨hqh, hqm, _, hdm, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + r x + 1) enc encNat)
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + r x) enc encNat)
  have hsc := ppt_linComb_singleton hd hqh hqm hinv hct
  have hbase := computableInPolyTime_ctAddResidues hqm hsc
    (computableInPolyTime_ckksScalarResidues hd hqm hdm)
  exact computableInPolyTime_ckksRepeatSquareResidues hd hr hℓ hkeys hbase

/-- `ckksInvStepResidues` is computable in uniform polynomial time with unary `d` and all other
inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvStepResidues {α : Type} {enc : α ↪ List Bool}
    {d b qh ql kl : α → ℕ} {dh : α → ℤ} {st : α → CKKSInvState}
    {rk : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hb : ComputableInPolyTime b enc encNat)
    (hst : ComputableInPolyTime st enc encCKKSInvState)
    (hqh : ComputableInPolyTime qh enc encNat) (hql : ComputableInPolyTime ql enc encNat)
    (hdh : ComputableInPolyTime dh enc encIntBin) (hkl : ComputableInPolyTime kl enc encNat)
    (hrk : ComputableInPolyTime rk enc encKeySwitchKeyResidues) :
    ComputableInPolyTime
      (fun x => ckksInvStepResidues (d x) (b x) (st x) (qh x) (ql x) (dh x) (kl x) (rk x))
      enc encCKKSInvState := by
  have hacc := (by polytime : ComputableInPolyTime CKKSInvState.acc _ encCtResidues).comp hst
  have hy := (by polytime : ComputableInPolyTime CKKSInvState.y _ encCtResidues).comp hst
  have h1 := computableInPolyTime_ckksMulRescaleResidues hd hqh hql hb hkl hrk hacc
    (computableInPolyTime_ctAddResidues hqh (computableInPolyTime_ckksScalarResidues hd hqh hdh) hy)
  have h2 := computableInPolyTime_ckksMulRescaleResidues hd hqh hql hb hkl hrk hy hy
  exact (h1.prod h2).of_enc_eq fun _ => by simp [ckksInvStepResidues]

private abbrev invFoldStep (par : ℕ × ℕ) (st : CKKSInvState)
    (e : (ℕ × ℕ) × (ℤ × (ℕ × List (List ℕ × List ℕ)))) : CKKSInvState :=
  let ((qh, ql), (dh, (kl, rk))) := e
  ckksInvStepResidues par.1 par.2 st qh ql dh kl rk

/-- `ckksInvResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInvResidues (d x) (r x) (ℓ x) (keys x) (ct_x x)) enc encCtResidues := by
  let maxBits x := (encNat 0).length + (encIntBin 0).length +
    (encCKKSLeveledKeysResidues (keys x)).length
  have ⟨hqs, hds, hks, hrk⟩ := ppt_keyFields hkeys
  have hst := (((ComputableInPolyTime.length_list encNat).comp hqs).binary_min_unary'
    (hr.binary_sub' (.const 1))).of_enc_eq fun _ => congrArg encUnary (Nat.min_comm _ _)
  have hℓ1 : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat := by realize_ppt
  have hℓ2 : ComputableInPolyTime (fun x => ℓ x + 2) enc encNat := by realize_ppt
  have hsched := (ComputableInPolyTime.listReverse _).comp ((ComputableInPolyTime.zip _ _).comp
    ((ppt_levelSlicePair encNat encNat hqs hqs hℓ2 hℓ1 hst).prod ((ComputableInPolyTime.zip _
      _).comp ((ppt_levelSlice encIntBin hds hℓ2 hst).prod
      (ppt_levelSlicePair encNat encKeySwitchKeyResidues hks hrk hℓ2 hℓ2 hst)))))
  have ⟨hqt, _, hdt, _⟩ := computableInPolyTime_keysLookup hkeys (by realize_ppt :
    ComputableInPolyTime (fun x => ℓ x + min (r x - 1) (keys x).qs.length + 1) enc encNat) hℓ
  have hacc0 := computableInPolyTime_ckksScalarResidues hd hqt hdt
  let qtop x := (keys x).qs.getD (ℓ x + min (r x - 1) (keys x).qs.length + 1) 0
  let a0 x := ckksScalarResidues (d x) (qtop x)
    ((keys x).deltas.getD (ℓ x + min (r x - 1) (keys x).qs.length + 1) 0)
  have hinit : ComputableInPolyTime (fun x => CKKSInvState.mk (a0 x) (ctSubResidues (qtop x) (a0 x)
      (ct_x x))) enc encCKKSInvState := (hacc0.prod (computableInPolyTime_ctSubResidues hqt hacc0
      hct)).of_enc_eq fun _ => by simp [a0, qtop]
  have hfold := ComputableInPolyTime.foldlWith_inv (step := invFoldStep) (hd.prod (by polytime :
      ComputableInPolyTime (fun x => (keys x).b) enc encNat)) hsched hinit
    (computableInPolyTime_ckksInvStepResidues (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
    (fun x st => ctBounded (d x) (maxBits x) st.acc ∧ ctBounded (d x) (maxBits x) st.y)
    (fun x => let ha := ckksScalarResidues_ctBounded (d x) _ _ _ (keys x) le_rfl le_rfl
      ⟨ha, sub_ctBounded_of_lhs _ _ _ _ _ ha
        (keys_qs_getD_le _ _ (Nat.add_le_add_right (Nat.le_add_right _ _) _))⟩)
    (fun x _ _ hm _ => let r := Nat.le_add_right
      let hq := mem_encNat_le_of_keys_qs (List.mem_of_mem_drop (List.mem_of_mem_take
        (List.of_mem_zip (List.of_mem_zip (List.mem_reverse.mp hm)).1).2)) (Nat.le_add_left _ _)
      let mr c₁ c₂ := ckksMulRescaleResidues_ctBounded _ _ _ _ _ (d x) _ _ c₁ c₂ le_rfl hq
        ((r _ _).trans (r _ _))
      ⟨mr _ _, mr _ _⟩)
    (show PolyBounded _ (fun x => 3 * (3 * (d x * (2 * maxBits x + 1)) + 1) + 1) by
      dsimp only [maxBits]
      growth_poly)
    (fun _ _ h => by simpa [encCKKSInvState_apply, encProd_apply] using ppt_pair_ct_enc_le h.1 h.2)
  have ⟨hq1, hq0, hd1, hd0, hbk1, hks1, hrlk1⟩ := computableInPolyTime_keysLookup hkeys hℓ1 hℓ
  exact ((hr.binary_le' (.const 0)).ite' (computableInPolyTime_ckksScalarResidues hd hq0 hd0)
    (computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hbk1 hks1 hrlk1
      ((by polytime : ComputableInPolyTime CKKSInvState.acc _ encCtResidues).comp hfold)
      (computableInPolyTime_ctAddResidues hq1 (computableInPolyTime_ckksScalarResidues hd hq1 hd1)
        ((by polytime : ComputableInPolyTime CKKSInvState.y _ encCtResidues).comp
          hfold)))).of_enc_eq fun x =>
    if hx : r x = 0 then by simp [ckksInvResidues, hx]
    else by simp [ckksInvResidues, invFoldStep, hx, a0, qtop]

/-- `ckksDivResidues` is computable in uniform polynomial time with unary `d` and binary `r`, `ℓ`,
`keys`, `ct_a`, and `ct_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDivResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksDivResidues (d x) (r x) (ℓ x) (keys x) (ct_a x) (ct_b x))
      enc encCtResidues := by
  have ⟨hq1, hq0, _, _, hbk, hks, hrlk⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hℓ
  have hinv := computableInPolyTime_ckksInvResidues hd hr
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1) enc encNat) hkeys hb
  exact computableInPolyTime_ckksMulRescaleResidues hd hq1 hq0 hbk hks hrlk ha hinv

/-- `ckksWilkesStepResidues` is computable in uniform polynomial time with unary `d` and all other
inputs binary. -/
@[fun_prop]
theorem computableInPolyTime_ckksWilkesStepResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {st : α → CKKSWilkesState}
    {c : α → WilkesStepConsts}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hst : ComputableInPolyTime st enc encCKKSWilkesState)
    (hc : ComputableInPolyTime c enc encWilkesStepConsts) :
    ComputableInPolyTime
      (fun x => ckksWilkesStepResidues (d x) (ℓ x) (keys x) (st x) (c x))
      enc encCKKSWilkesState := by
  let hrem := (by polytime : ComputableInPolyTime CKKSWilkesState.rem _ encNat).comp hst
  let hb := (by polytime : ComputableInPolyTime CKKSWilkesState.curB _ encCtResidues).comp hst
  let hA0 := (by polytime : ComputableInPolyTime CKKSWilkesState.curA _ encCtResidues).comp hst
  let hrem1 := ComputableInPolyTime.binary_sub' hrem (.const 1)
  let hnext := hℓ.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hrem1)
  let hmid := ComputableInPolyTime.binary_add' hnext (.const 1)
  have ⟨hqt, hqm, hdt, hdm, hbk, hkt, hrkt⟩ := computableInPolyTime_keysLookup hkeys
    (ComputableInPolyTime.binary_add' hmid (.const 1)) hmid
  have ⟨_, hqn, _, _, _, hkm, hrkm⟩ := computableInPolyTime_keysLookup hkeys hmid hnext
  have hh := (by polytime : ComputableInPolyTime WilkesStepConsts.cHalf _ encIntBin).comp hc
  have hq := (by polytime : ComputableInPolyTime WilkesStepConsts.cQuarter _ encIntBin).comp hc
  have h3 := (by polytime : ComputableInPolyTime WilkesStepConsts.cThreeQuarter _ encIntBin).comp hc
  have hA := computableInPolyTime_ckksMulRescaleResidues hd hqm hqn hbk hkm hrkm
    (computableInPolyTime_ckksDropLevelResidues hd hqt hqm hdt hA0)
    (computableInPolyTime_ctAddResidues hqm (computableInPolyTime_ckksScalarResidues hd hqm hdm)
      (ppt_linComb_singleton hd hqt hqm hh hb))
  have hb' := computableInPolyTime_ckksMulRescaleResidues hd hqm hqn hbk hkm hrkm
    (computableInPolyTime_ckksMulRescaleResidues hd hqt hqm hbk hkt hrkt hb hb)
    (computableInPolyTime_ctSubResidues hqm (ppt_linComb_singleton hd hqt hqm hq hb)
      (computableInPolyTime_ckksScalarResidues hd hqm h3))
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hrem (.const 1))
    (hA.prod (hb.prod hrem1)) (hA.prod (hb'.prod hrem1))).of_enc_eq fun x => by
    by_cases hx : (st x).rem ≤ 1
    · simp [ckksWilkesStepResidues, ckksWilkesStepAResidues, hx]
    · simp [ckksWilkesStepResidues, ckksWilkesStepAResidues, hx]

private abbrev wilkesFoldStep (par : ℕ × (ℕ × CKKSLeveledKeysResidues)) (st : CKKSWilkesState)
    (c : WilkesStepConsts) : CKKSWilkesState :=
  ckksWilkesStepResidues par.1 par.2.1 par.2.2 st c

private theorem ppt_wilkesLoop {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {ws : α → List WilkesStepConsts} {ct_a ct_b : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime ws enc (encList encWilkesStepConsts))
    (ha : ComputableInPolyTime ct_a enc encCtResidues)
    (hb : ComputableInPolyTime ct_b enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (ws x) (ct_a x) (ct_b x))
      enc encCtResidues := by
  let maxLen x := d x + (encCtResidues (ct_a x)).length + (encCtResidues (ct_b x)).length
  let maxBits x := (encNat 0).length + (encCKKSLeveledKeysResidues (keys x)).length +
    (encCtResidues (ct_a x)).length + (encCtResidues (ct_b x)).length
  have hlen : ComputableInPolyTime (fun x => (ws x).length) enc encNat := by realize_ppt
  have hm x q k kl rk c₁ c₂ := ckksMulRescaleResidues_ctBounded (d x) q ((keys x).qs.getD k 0)
    (keys x).b kl (maxLen x) (maxBits x) rk c₁ c₂
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (keys_qs_getD_le _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  have hfold := ComputableInPolyTime.foldlWith_inv (step := wilkesFoldStep)
    (hd.prod (hℓ.prod hkeys)) hws
    ((ha.prod (hb.prod hlen)).of_enc_eq fun _ => by simp :
      ComputableInPolyTime (fun x => CKKSWilkesState.mk (ct_a x) (ct_b x) (ws x).length)
        enc encCKKSWilkesState)
    (computableInPolyTime_ckksWilkesStepResidues (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime))
    (fun x st => ctBounded (maxLen x) (maxBits x) st.curA ∧
      ctBounded (maxLen x) (maxBits x) st.curB ∧ st.rem ≤ (ws x).length)
    (fun x => ⟨ctBounded_input_mono (d := d x) (ct_a x) (Nat.le_add_right _ _)
      ((Nat.add_le_add_right (Nat.le_add_right _ _) _).trans (Nat.le_add_right _ _)),
      ctBounded_input_mono (d := d x) (ct_b x) (Nat.add_le_add_right (Nat.le_add_right _ _) _)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _), le_rfl⟩)
    (fun x _ _ _ hinv => by
      dsimp only [wilkesFoldStep, ckksWilkesStepResidues]
      split_ifs
      · exact ⟨hm x _ _ _ _ _ _, hinv.2.1, (Nat.sub_le _ _).trans hinv.2.2⟩
      · exact ⟨hm x _ _ _ _ _ _, hm x _ _ _ _ _ _, (Nat.sub_le _ _).trans hinv.2.2⟩)
    (show PolyBounded (fun x => (enc x).length) (fun x => 2 * (3 * (3 * (maxLen x *
        (2 * maxBits x + 1)) + 1) + 1) + 1 + (encNat (ws x).length).length) by
      dsimp only [maxLen, maxBits]
      growth_poly)
    (fun _ _ ⟨h1, h2, hl⟩ => by
      have hp := ppt_pair_ct_enc_le h1 h2
      have hlr := length_encNat_mono hl
      simp only [encCKKSWilkesState_apply, encProd_apply, List.length_append,
        length_delimit] at hp ⊢
      omega)
  exact (by polytime : ComputableInPolyTime CKKSWilkesState.curA _ encCtResidues).comp hfold

/-- `ckksSqrtResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `wilkesConsts`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSqrtResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x))
      enc encCtResidues := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  have ⟨hqt, _, hdt, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 2 * (wilkesConsts x).length) enc encNat)
    hℓ
  have hcond : ComputableInPolyTime (fun x => decide ((wilkesConsts x).length = 0)) enc encBool :=
    by realize_ppt
  have hb0 := computableInPolyTime_ctSubResidues hqt hct
    (computableInPolyTime_ckksScalarResidues hd hqt hdt)
  have hloop := ppt_wilkesLoop hd hℓ hkeys hws hct hb0
  have heq : (fun x => if decide ((wilkesConsts x).length = 0) = true then ct_x x
      else ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x)
        (ctSubResidues ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0) (ct_x x)
          (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
            ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0)))) =
      fun x => ckksSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x) :=
    funext fun x => by cases wilkesConsts x <;> rfl
  exact heq ▸ ComputableInPolyTime.ite' hcond hct hloop

/-- `ckksInvSqrtResidues` is computable in uniform polynomial time with unary `d` and binary `ℓ`,
`keys`, `wilkesConsts`, and `ct_x`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvSqrtResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts} {ct_x : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hct : ComputableInPolyTime ct_x enc encCtResidues) :
    ComputableInPolyTime
      (fun x => ckksInvSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x))
      enc encCtResidues := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  have ⟨hqt, hq0, hdt, hd0, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 2 * (wilkesConsts x).length) enc encNat)
    hℓ
  have hcond : ComputableInPolyTime (fun x => decide ((wilkesConsts x).length = 0)) enc encBool :=
    by realize_ppt
  have hc1 := computableInPolyTime_ckksScalarResidues hd hqt hdt
  have hb0 := computableInPolyTime_ctSubResidues hqt hct hc1
  have hloop := ppt_wilkesLoop hd hℓ hkeys hws hc1 hb0
  have heq : (fun x => if decide ((wilkesConsts x).length = 0) = true then
        ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x) 0) ((keys x).deltas.getD (ℓ x) 0)
      else ckksWilkesLoopResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
          ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0))
        (ctSubResidues ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0) (ct_x x)
          (ckksScalarResidues (d x) ((keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0)
            ((keys x).deltas.getD (ℓ x + 2 * (wilkesConsts x).length) 0)))) =
      fun x => ckksInvSqrtResidues (d x) (ℓ x) (keys x) (wilkesConsts x) (ct_x x) :=
    funext fun x => by cases wilkesConsts x <;> rfl
  exact heq ▸ ComputableInPolyTime.ite' hcond
    (computableInPolyTime_ckksScalarResidues hd hq0 hd0) hloop

/-- `ckksExpDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `invTwoPow`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksExpDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues} {invTwoPow : α → ℤ}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hinv : ComputableInPolyTime invTwoPow enc encIntBin)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksExpDecryptResidues (d x) (r x) (ℓ x) (keys x) (invTwoPow x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksExpResidues hd hr hℓ hkeys hinv hct

/-- `ckksInvDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksInvDecryptResidues (d x) (r x) (ℓ x) (keys x) (s_key x) (a x) (msg x) (e x))
      enc (encList encIntBin) :=
  computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksInvResidues hd hr hℓ hkeys hct

/-- `ckksDivDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`r`, `ℓ`, `keys`, `s_key`, `a_a`, `a_b`, `msg_a`, `e_a`, `msg_b`, and `e_b`. -/
@[fun_prop]
theorem computableInPolyTime_ckksDivDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d r ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {s_key : α → List ℤ} {a_a a_b : α → List ℕ} {msg_a e_a msg_b e_b : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hr : ComputableInPolyTime r enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (haa : ComputableInPolyTime a_a enc (encList encNat))
    (hab : ComputableInPolyTime a_b enc (encList encNat))
    (hma : ComputableInPolyTime msg_a enc (encList encIntBin))
    (hea : ComputableInPolyTime e_a enc (encList encIntBin))
    (hmb : ComputableInPolyTime msg_b enc (encList encIntBin))
    (heb : ComputableInPolyTime e_b enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksDivDecryptResidues (d x) (r x) (ℓ x) (keys x) (s_key x) (a_a x) (a_b x)
        (msg_a x) (e_a x) (msg_b x) (e_b x)) enc (encList encIntBin) := by
  have ⟨hqb, _⟩ := computableInPolyTime_keysLookup hkeys
    (by realize_ppt : ComputableInPolyTime (fun x => ℓ x + 1 + r x) enc encNat) hℓ
  have hsb := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat' (ComputableInPolyTime.snd enc encIntBin)
      (hqb.comp (ComputableInPolyTime.fst enc encIntBin)))
    ComputableInPolyTime.id' hskey
  have hctb := computableInPolyTime_ckksEncryptResidues hd hqb hsb hab hmb heb
  exact computableInPolyTime_ckksEncDec
    (f := fun x cta => ckksDivResidues (d x) (r x) (ℓ x) (keys x) cta
      (ckksEncryptResidues (d x) ((keys x).qs.getD (ℓ x + 1 + r x) 0)
        ((s_key x).map fun c => (c % (((keys x).qs.getD (ℓ x + 1 + r x) 0) : ℤ)).toNat)
        (a_b x) (msg_b x) (e_b x)))
    hd hℓ (by realize_ppt) hkeys hskey haa hma hea
    fun _ hcta => computableInPolyTime_ckksDivResidues hd hr hℓ hkeys hcta hctb

private theorem ppt_wilkesEncDec {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    {eval : ℕ → ℕ → CKKSLeveledKeysResidues → List WilkesStepConsts → List ℕ × List ℕ →
      List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin))
    (heval : ∀ {ct : α → List ℕ × List ℕ},
      ComputableInPolyTime ct enc encCtResidues →
      ComputableInPolyTime (fun x => eval (d x) (ℓ x) (keys x) (wilkesConsts x) (ct x))
        enc encCtResidues) :
    ComputableInPolyTime
      (fun x =>
        let q_top := (keys x).qs.getD (ℓ x + 2 * (wilkesConsts x).length) 0
        let q_out := (keys x).qs.getD (ℓ x) 0
        let s_top := (s_key x).map fun c => (c % (q_top : ℤ)).toNat
        let s_out := (s_key x).map fun c => (c % (q_out : ℤ)).toNat
        ckksDecryptIntResidues (d x) q_out s_out
          (eval (d x) (ℓ x) (keys x) (wilkesConsts x)
            (ckksEncryptResidues (d x) q_top s_top (a x) (msg x) (e x))))
      enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => heval hct

/-- `ckksSqrtDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `wilkesConsts`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksSqrtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksSqrtDecryptResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) :=
  ppt_wilkesEncDec hd hℓ hkeys hws hskey ha hm he
    fun hct => computableInPolyTime_ckksSqrtResidues hd hℓ hkeys hws hct

/-- `ckksInvSqrtDecryptResidues` is computable in uniform polynomial time with unary `d` and binary
`ℓ`, `keys`, `wilkesConsts`, `s_key`, `a`, `msg`, and `e`. -/
@[fun_prop]
theorem computableInPolyTime_ckksInvSqrtDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d ℓ : α → ℕ} {keys : α → CKKSLeveledKeysResidues}
    {wilkesConsts : α → List WilkesStepConsts}
    {s_key : α → List ℤ} {a : α → List ℕ} {msg e : α → List ℤ}
    (hd : ComputableInPolyTime d enc encUnary) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hkeys : ComputableInPolyTime keys enc encCKKSLeveledKeysResidues)
    (hws : ComputableInPolyTime wilkesConsts enc (encList encWilkesStepConsts))
    (hskey : ComputableInPolyTime s_key enc (encList encIntBin))
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hm : ComputableInPolyTime msg enc (encList encIntBin))
    (he : ComputableInPolyTime e enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun x => ckksInvSqrtDecryptResidues (d x) (ℓ x) (keys x) (wilkesConsts x)
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) :=
  ppt_wilkesEncDec hd hℓ hkeys hws hskey ha hm he
    fun hct => computableInPolyTime_ckksInvSqrtResidues hd hℓ hkeys hws hct

end Cslib.Crypto.RLWE.CKKS
