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
import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
import CslibFrontier.Crypto.Computational.RLWE.CKKS.ChebyshevNative
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Leveled CKKS Exp, Inv, Div, Sqrt, and InvSqrt

Re-exports the definitions, `q ≤ 1` collapse lemmas, exact semantic equivalences, `CKKS.decode`
bridges, and error bounds from
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ExpInvSqrtNative/Core.lean`, and proves uniform
`@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` certificates plus concrete active,
boundary, and input-separation witnesses (background:
[CheonHanKimKimSong2018, CheonKimKimSong2017]).

## Scope

All 11 registered `@[fun_prop]` `ComputableInPolyTime` theorems keep only the ring degree `d` in
unary (`encUnary`). Iteration count `r`, level `ℓ`, leveled keys `keys`, `invTwoPow`,
`wilkesConsts`, signed secret key `s_key`, masks, messages, errors, and ciphertexts use binary
encodings (`encNat`, `encIntBin`, `encList`, `encCtResidues`, `encCKKSLeveledKeysResidues`,
`encWilkesStepConsts`). `ckksRepeatSquareResidues` and `ckksInvResidues` clamp `r` against
`keys.qs.length` (folding over linear `drop`/`take`/`zip`/`reverse` key slices), while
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
  have h2 := (keys_enc_le keys).1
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
  ⟨by simpa [ctSubResidues, subResidues] using (Nat.min_le_left _ _).trans ha.1,
   by simpa [ctSubResidues, subResidues] using (Nat.min_le_left _ _).trans ha.2.1,
   h1 a.1 b.1 ha.2.2.1, h1 a.2 b.2 ha.2.2.2⟩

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
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksSqrtResidues hd hℓ hkeys hws hct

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
        (s_key x) (a x) (msg x) (e x)) enc (encList encIntBin) := by
  have hlen : ComputableInPolyTime (fun x => (wilkesConsts x).length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encWilkesStepConsts).comp hws)
  exact computableInPolyTime_ckksEncDec hd hℓ (by realize_ppt) hkeys hskey ha hm he
    fun _ hct => computableInPolyTime_ckksInvSqrtResidues hd hℓ hkeys hws hct

/-! ### 3. Concrete Active, Boundary, and Input-Separation Witnesses -/

private def eisKeys : CKKSLeveledKeysResidues where
  qs := List.ofFn fun k : Fin 6 => 2 ^ (5 + 4 * k.val)
  deltas := List.replicate 6 16
  b := 2
  ksLens := List.ofFn fun k : Fin 6 => 2 * k.val + 3
  rlks := List.ofFn fun k : Fin 6 => ckksTestRlk k.val

private def eisW : WilkesStepConsts := ⟨-8, 4, 12⟩
private def eisSKey : List ℤ := [-1, 1]
private def eisMaskA : List ℕ := [17, 29]
private def eisMaskB : List ℕ := [11, 23]
private def eisMsgA : List ℤ := [20, 12]
private def eisMsgB : List ℤ := [16, 4]
private def eisErrA : List ℤ := [1, -1]
private def eisErrB : List ℤ := [-1, 2]

private def eisCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) : List ℕ × List ℕ :=
  let q := 2 ^ (5 + 4 * lvl)
  ckksEncryptResidues 2 q (eisSKey.map fun c => (c % (q : ℤ)).toNat) aL mL eL

private def eisKeyPoly : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => eisSKey.getD i.val 0

-- Active evaluations for `r = 0, 2` across all six evaluators and five decrypt pipelines.
private example :
    ckksRepeatSquareResidues 2 0 0 eisKeys (eisCt 0 eisMsgA eisErrA eisMaskA) =
      ([17, 29], [7, 31]) ∧
    ckksRepeatSquareResidues 2 2 0 eisKeys (eisCt 2 eisMsgA eisErrA eisMaskA) =
      ([10, 2], [25, 9]) ∧
    ckksExpResidues 2 0 0 eisKeys 16 (eisCt 1 eisMsgA eisErrA eisMaskA) = ([17, 29], [23, 31]) ∧
    ckksExpResidues 2 2 0 eisKeys 4 (eisCt 3 eisMsgA eisErrA eisMaskA) = ([19, 26], [13, 16]) ∧
    ckksInvResidues 2 0 0 eisKeys (eisCt 0 eisMsgA eisErrA eisMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvResidues 2 2 0 eisKeys (eisCt 2 eisMsgA eisErrA eisMaskA) = ([25, 26], [15, 7]) ∧
    ckksDivResidues 2 0 0 eisKeys (eisCt 1 eisMsgA eisErrA eisMaskA)
      (eisCt 1 eisMsgB eisErrB eisMaskB) = ([17, 29], [7, 31]) ∧
    ckksDivResidues 2 2 0 eisKeys (eisCt 1 eisMsgA eisErrA eisMaskA)
      (eisCt 3 eisMsgB eisErrB eisMaskB) = ([15, 21], [13, 22]) ∧
    ckksSqrtResidues 2 0 eisKeys [] (eisCt 0 eisMsgA eisErrA eisMaskA) = ([17, 29], [7, 31]) ∧
    ckksSqrtResidues 2 0 eisKeys [eisW, eisW] (eisCt 4 eisMsgA eisErrA eisMaskA) =
      ([25, 14], [27, 19]) ∧
    ckksInvSqrtResidues 2 0 eisKeys [] (eisCt 0 eisMsgA eisErrA eisMaskA) = ([0, 0], [16, 0]) ∧
    ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] (eisCt 4 eisMsgA eisErrA eisMaskA) =
      ([17, 26], [28, 12]) := by
  decide +kernel

private example :
    ckksExpDecryptResidues 2 0 0 eisKeys 16 eisSKey eisMaskA eisMsgA eisErrA = [5, 11] ∧
    ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA = [-6, -9] ∧
    ckksInvDecryptResidues 2 0 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [16, 0] ∧
    ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [2, 8] ∧
    ckksDivDecryptResidues 2 0 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB = [-11, 11] ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB = [-15, -4] ∧
    ckksSqrtDecryptResidues 2 0 eisKeys [] eisSKey eisMaskA eisMsgA eisErrA = [-11, 11] ∧
    ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA = [2, 8] ∧
    ckksInvSqrtDecryptResidues 2 0 eisKeys [] eisSKey eisMaskA eisMsgA eisErrA = [16, 0] ∧
    ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA =
      [7, -11] := by
  decide +kernel

-- Boundary witnesses: `d = 0`, `q ℓ = 1` collapse (including `r = 10` on `q1`), linked
-- `top = 0 < ℓ = 1` (`P.q 1 = 1`) collapses across all six evaluators, and
-- `ckksSqrtDecryptResidues` failure at `r = 0, P.q 1 = 1, top = 0 < ℓ = 1`.
private example :
    let q1 : CKKSLeveledKeysResidues := { eisKeys with qs := List.replicate 6 1 }
    let ct := eisCt 4 eisMsgA eisErrA eisMaskA
    ckksRepeatSquareResidues 0 2 0 eisKeys ([], []) = ([], []) ∧
    ckksExpResidues 0 2 0 eisKeys 4 ([], []) = ([], []) ∧
    ckksInvResidues 0 2 0 eisKeys ([], []) = ([], []) ∧
    ckksDivResidues 0 2 0 eisKeys ([], []) ([], []) = ([], []) ∧
    ckksSqrtResidues 0 0 eisKeys [eisW] ([], []) = ([], []) ∧
    ckksInvSqrtResidues 0 0 eisKeys [eisW] ([], []) = ([], []) ∧
    ckksRepeatSquareResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 10 0 q1 4 ct = ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 10 0 q1 ct = ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 10 0 q1 ct ct = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 0 q1 [eisW, eisW] ct = ([0, 0], [0, 0]) := by
  decide +kernel

-- Non-`q1` `r > qs.length` clamping (`eisKeys.qs.length = 6`): `ckksRepeatSquareResidues` (`10` vs
-- `6`) gives non-collapsed `([15, 0], [7, 23])`, while `ckksInvResidues` (`10` vs `7`) gives
-- cap-equality only at `([0, 0], [0, 0])` since `r - 1 ≥ 6 ⇒ q_top = 0` (contrasting with in-range
-- `r = 5`, which gives `([24, 6], [4, 18])`).
private example :
    let ct := eisCt 5 eisMsgA eisErrA eisMaskA
    ckksRepeatSquareResidues 2 10 0 eisKeys ct = ([15, 0], [7, 23]) ∧
    ckksRepeatSquareResidues 2 6 0 eisKeys ct = ([15, 0], [7, 23]) ∧
    ckksInvResidues 2 10 0 eisKeys ct = ckksInvResidues 2 7 0 eisKeys ct ∧
    ckksInvResidues 2 10 0 eisKeys ct = ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 5 0 eisKeys ct = ([24, 6], [4, 18]) := by
  decide +kernel

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let K := leveledKeysResidues P rlk1 0
    ckksRepeatSquareResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksExpResidues 2 1 1 K 0 (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksInvResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1)))) =
      ([0, 0], [0, 0]) ∧
    ckksDivResidues 2 1 1 K (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1))))
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 1 + 1)))) = ([0, 0], [0, 0]) ∧
    ckksSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) ∧
    ckksInvSqrtResidues 2 1 K (ckksWilkesConsts P 1 1)
      (ctResidues (0 : Ciphertext (2 ^ 1) (P.q (1 + 2 * 1)))) = ([0, 0], [0, 0]) := by
  intro P rlk1 K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ckksRepeatSquareResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans
      (ctResidues_q1 P rfl _)
  · exact (ckksExpResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksDivResidues_eq P rlk1 (fun h => absurd rfl h) 0 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksSqrtResidues_eq P rlk1 (fun _ h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)
  · exact (ckksInvSqrtResidues_eq P rlk1 (fun h => absurd rfl h) 0).trans (ctResidues_q1 P rfl _)

private example :
    let P : LeveledParams 1 :=
      ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
       2, fun _ => 1, fun _ => by decide, 1, 1, 1⟩
    let rlk1 (k : ℕ) : KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k) := ⟨fun _ => ⟨0, 0⟩⟩
    let s0 : Negacyclic ℤ (2 ^ 1) := 0
    let m5 : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => [5, 0].getD i.val 0
    ckksSqrtDecryptResidues 2 1 (leveledKeysResidues P rlk1 0) (ckksWilkesConsts P 0 1)
        (List.ofFn s0.coeffs) (polyResidues (0 : Negacyclic (ZMod (P.q 1)) (2 ^ 1)).coeffs)
        (List.ofFn m5.coeffs) (List.ofFn (0 : Negacyclic ℤ (2 ^ 1)).coeffs) ≠
      List.ofFn (centerLiftPoly ((ckksSqrt P rlk1 0 1
        (encrypt (castPoly s0) 0 m5 0)).phase (castPoly (q := P.q 1) s0))).coeffs := by
  intro P rlk1 s0 m5
  have : Subsingleton (ZMod (P.q 1)) := inferInstance
  have hp : (ckksSqrt P rlk1 0 1 (encrypt (castPoly s0) 0 m5 0)).phase
      (castPoly (q := P.q 1) s0) = 0 := by
    ext i
    exact Subsingleton.elim _ 0
  rw [hp]
  simp only [ckksSqrtDecryptResidues, ckksWilkesConsts, List.length_nil, mul_zero, add_zero,
    leveledKeysResidues, P, List.ofFn_succ, List.ofFn_zero, List.getD_cons_succ, List.getD_nil,
    centerLiftPoly, Negacyclic.coeffs_ofCoeffs, ckksSqrtResidues, ckksEncryptResidues,
    ckksDecryptIntResidues, polyResidues, subResidues, padResidues, negacyclicMulResidues, s0, m5]
  decide +kernel

-- Isolated `≠` separations for `invTwoPow`, all three `WilkesStepConsts` fields, `rlks`,
-- exact `top - 1` (`take k`) guards, and all `ckksDivDecryptResidues` inputs.
private example :
    let ct2 := eisCt 2 eisMsgA eisErrA eisMaskA
    let ct3 := eisCt 3 eisMsgA eisErrA eisMaskA
    let ct4 := eisCt 4 eisMsgA eisErrA eisMaskA
    let ct1 := eisCt 1 eisMsgA eisErrA eisMaskA
    let ct3b := eisCt 3 eisMsgB eisErrB eisMaskB
    let badRlk := { eisKeys with rlks := eisKeys.rlks.set 1 [([1, 2], [3, 4])] }
    ckksExpResidues 2 2 0 eisKeys 5 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-7, 4, 12⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-8, 5, 12⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksSqrtResidues 2 0 eisKeys [⟨-8, 4, 13⟩, eisW] ct4 ≠
      ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksRepeatSquareResidues 2 2 0 badRlk ct2 ≠ ckksRepeatSquareResidues 2 2 0 eisKeys ct2 ∧
    ckksExpResidues 2 2 0 badRlk 4 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksInvResidues 2 2 0 badRlk ct2 ≠ ckksInvResidues 2 2 0 eisKeys ct2 ∧
    ckksDivResidues 2 2 0 badRlk ct1 ct3b ≠ ckksDivResidues 2 2 0 eisKeys ct1 ct3b ∧
    ckksSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠ ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 badRlk [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 := by
  decide +kernel

private example :
    let ct1 := eisCt 1 eisMsgA eisErrA eisMaskA
    let ct2 := eisCt 2 eisMsgA eisErrA eisMaskA
    let ct3 := eisCt 3 eisMsgA eisErrA eisMaskA
    let ct4 := eisCt 4 eisMsgA eisErrA eisMaskA
    let ct3b := eisCt 3 eisMsgB eisErrB eisMaskB
    let q (k : ℕ) := { eisKeys with qs := eisKeys.qs.take k }
    ckksRepeatSquareResidues 2 2 0 (q 2) ct2 ≠ ckksRepeatSquareResidues 2 2 0 eisKeys ct2 ∧
    ckksExpResidues 2 2 0 (q 3) 4 ct3 ≠ ckksExpResidues 2 2 0 eisKeys 4 ct3 ∧
    ckksInvResidues 2 2 0 (q 2) ct2 ≠ ckksInvResidues 2 2 0 eisKeys ct2 ∧
    ckksDivResidues 2 2 0 (q 3) ct1 ct3b ≠ ckksDivResidues 2 2 0 eisKeys ct1 ct3b ∧
    ckksSqrtResidues 2 0 (q 4) [eisW, eisW] ct4 ≠ ckksSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksInvSqrtResidues 2 0 (q 4) [eisW, eisW] ct4 ≠
      ckksInvSqrtResidues 2 0 eisKeys [eisW, eisW] ct4 ∧
    ckksExpDecryptResidues 2 2 0 (q 3) 4 eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksInvDecryptResidues 2 2 0 (q 2) eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksDivDecryptResidues 2 2 0 (q 3) eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB ≠ ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
      eisMsgB eisErrB ∧
    ckksSqrtDecryptResidues 2 0 (q 4) [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ∧
    ckksInvSqrtDecryptResidues 2 0 (q 4) [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA ≠
      ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA := by
  decide +kernel

private example :
    let ref := ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
      eisMsgB eisErrB
    ckksDivDecryptResidues 2 2 0 eisKeys [1, 1] eisMaskA eisMaskB eisMsgA eisErrA eisMsgB eisErrB ≠
      ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey [18, 29] eisMaskB eisMsgA eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA [12, 23] eisMsgA eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB [21, 12] eisErrA eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA [2, -1] eisMsgB
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA [17, 4]
      eisErrB ≠ ref ∧
    ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA eisMsgB
      [0, 2] ≠ ref := by
  decide +kernel

-- Genuine `LeveledParams 1` link witnesses tying `*_eq`, `*DecryptResidues_eq`, and
-- `decode_*DecryptResidues_eq_decrypt` at `r = 2` to the concrete outputs above.
private theorem eisKeys_eq_of (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (hΔ : ∀ j, P.Δ j = 16) (hb : P.b = 2) (hks : ∀ j, P.ksLen j = 2 * j + 3)
    (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k))
    (hrlk : ∀ k, kskResidues (rlk k) = ckksTestRlk k) :
    leveledKeysResidues P rlk 5 = eisKeys := by
  simp only [leveledKeysResidues, eisKeys, hQ, hΔ, hb, hks, hrlk,
    show round (16 : ℝ) = 16 by norm_num, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, List.replicate_succ, List.replicate_zero]

private theorem eisWilkesEq (P : LeveledParams 1) (hΔ : ∀ j, P.Δ j = 16) :
    ckksWilkesConsts P 2 0 = [eisW, eisW] := by
  simp only [ckksWilkesConsts, eisW, hΔ]
  norm_num

private theorem eisMkCt_eq (P : LeveledParams 1) (hQ : ∀ j, P.q j = 2 ^ (5 + 4 * j))
    (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ)
    (ha : aL.length = 2) (hbd : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :
    ctResidues (encrypt (castPoly (q := P.q lvl) eisKeyPoly)
      (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
      (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)) = eisCt lvl mL eL aL := by
  have : NeZero (P.q lvl) := ⟨(P.q_pos lvl).ne'⟩
  dsimp only [eisCt]
  rw [← ckksEncryptResidues_eq (fun _ => (P.q_pos lvl).ne'),
    ← intResidues_castPoly (fun _ => P.q_pos lvl),
    polyResidues_ofCoeffs_getD (d := 2 ^ 1) (q := P.q lvl) aL ha (by simpa only [hQ] using hbd)]
  simp only [eisKeyPoly, Negacyclic.coeffs_ofCoeffs, hQ]
  rfl

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      ctResidues (ckksRepeatSquare P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)) =
        ([10, 2], [25, 9]) ∧
      ctResidues (ckksExp P rlk 2 0 (mkCt 3 eisMsgA eisErrA eisMaskA)) = ([19, 26], [13, 16]) ∧
      ctResidues (ckksInv P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)) = ([25, 26], [15, 7]) ∧
      ctResidues (ckksDiv P rlk 2 0 (mkCt 1 eisMsgA eisErrA eisMaskA)
        (mkCt 3 eisMsgB eisErrB eisMaskB)) = ([15, 21], [13, 22]) ∧
      ctResidues (ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)) = ([25, 14], [27, 19]) ∧
      ctResidues (ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)) =
        ([17, 26], [28, 12]) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := ckksTestParams_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  refine ⟨P, rlk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ckksRepeatSquareResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk,
      eisMkCt_eq P hQ 2 _ _ _ rfl (by decide)]
    decide +kernel
  · rw [← ckksExpResidues_eq (top := 5) P rlk (fun _ => by omega), hk, hinv,
      eisMkCt_eq P hQ 3 _ _ _ rfl (by decide)]
    decide +kernel
  · rw [← ckksInvResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      eisMkCt_eq P hQ 2 _ _ _ rfl (by decide)]
    decide +kernel
  · rw [← ckksDivResidues_eq (top := 5) P rlk (fun _ => by omega), hk,
      eisMkCt_eq P hQ 1 _ _ _ rfl (by decide),
      eisMkCt_eq P hQ 3 _ _ _ rfl (by decide)]
    decide +kernel
  · rw [← ckksSqrtResidues_eq (top := 5) P rlk (fun _ _ => by omega), hk, eisWilkesEq P hΔ,
      eisMkCt_eq P hQ 4 _ _ _ rfl (by decide)]
    decide +kernel
  · rw [← ckksInvSqrtResidues_eq (top := 5) P rlk (fun _ => by omega), hk, eisWilkesEq P hΔ,
      eisMkCt_eq P hQ 4 _ _ _ rfl (by decide)]
    decide +kernel

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) eisKeyPoly) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) eisKeyPoly))).coeffs
      let cE := ckksExp P rlk 2 0 (mkCt 3 eisMsgA eisErrA eisMaskA)
      let cI := ckksInv P rlk 2 0 (mkCt 2 eisMsgA eisErrA eisMaskA)
      let cD := ckksDiv P rlk 2 0 (mkCt 1 eisMsgA eisErrA eisMaskA)
        (mkCt 3 eisMsgB eisErrB eisMaskB)
      (pC cE = [-6, -9] ∧ dec [-6, -9] = dC cE) ∧ (pC cI = [2, 8] ∧ dec [2, 8] = dC cI) ∧
      (pC cD = [-15, -4] ∧ dec [-15, -4] = dC cD) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := ckksTestParams_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn eisKeyPoly.coeffs = eisSKey := List.ofFn_getD_eq_of_length 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbd : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :=
    polyResidues_ofCoeffs_getD (d := 2 ^ 1) (q := P.q lvl) aL ha (by simpa only [hQ] using hbd)
  have hinv : round (P.Δ (0 + 2 + 1) * ((1 : ℝ) / 2 ^ 2)) = 4 := by
    rw [hΔ]
    norm_num
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_, ?_⟩
  · have e := ckksExpDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 3 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksExpDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 3 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hinv, hs, hp 3 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksExpDecryptResidues 2 2 0 eisKeys 4 eisSKey eisMaskA eisMsgA eisErrA =
        [-6, -9] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 2 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksInvDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 2 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hs, hp 2 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksInvDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMsgA eisErrA = [2, 8] := by
      decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksDivDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 1 eisMaskA) (aN 3 eisMaskB) (mZ eisMsgA) (mZ eisErrA) (mZ eisMsgB) (mZ eisErrB)
    have h := decode_ckksDivDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 1 eisMaskA) (aN 3 eisMaskB)
      (mZ eisMsgA) (mZ eisErrA) (mZ eisMsgB) (mZ eisErrB)
    rw [hk, hs, hp 1 _ rfl (by decide), hp 3 _ rfl (by decide), hz _ rfl, hz _ rfl, hz _ rfl,
      hz _ rfl] at e h
    have r : ckksDivDecryptResidues 2 2 0 eisKeys eisSKey eisMaskA eisMaskB eisMsgA eisErrA
        eisMsgB eisErrB = [-15, -4] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

private example :
    ∃ (P : LeveledParams 1) (rlk : (k : ℕ) → KeySwitchKey (2 ^ 1) (P.q k) (P.ksLen k)),
      let mkCt (lvl : ℕ) (mL eL : List ℤ) (aL : List ℕ) :=
        encrypt (castPoly (q := P.q lvl) eisKeyPoly) (Negacyclic.ofCoeffs fun i => aL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => mL.getD i.val 0)
          (Negacyclic.ofCoeffs fun i => eL.getD i.val 0)
      let dec (xs : List ℤ) :=
        decode (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (Negacyclic.ofCoeffs fun i => xs.getD i.val 0)
      let dC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) eisKeyPoly) ct
      let pC (ct : Ciphertext (2 ^ 1) (P.q 0)) :=
        List.ofFn (centerLiftPoly (ct.phase (castPoly (q := P.q 0) eisKeyPoly))).coeffs
      let cS := ckksSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)
      let cIS := ckksInvSqrt P rlk 2 0 (mkCt 4 eisMsgA eisErrA eisMaskA)
      (pC cS = [2, 8] ∧ dec [2, 8] = dC cS) ∧ (pC cIS = [7, -11] ∧ dec [7, -11] = dC cIS) := by
  obtain ⟨P, rlk, hQ, hΔ, hb, hks, hrlk⟩ := ckksTestParams_exists
  have hk := eisKeys_eq_of P hQ hΔ hb hks rlk hrlk
  have hs : List.ofFn eisKeyPoly.coeffs = eisSKey := List.ofFn_getD_eq_of_length 0 rfl
  have hz (l : List ℤ) (hl : l.length = 2) := List.ofFn_getD_eq_of_length (n := 2 ^ 1) 0 hl
  have hp (lvl : ℕ) (aL : List ℕ) (ha : aL.length = 2) (hbd : ∀ r ∈ aL, r < 2 ^ (5 + 4 * lvl)) :=
    polyResidues_ofCoeffs_getD (d := 2 ^ 1) (q := P.q lvl) aL ha (by simpa only [hQ] using hbd)
  have hws := eisWilkesEq P hΔ
  let mZ (l : List ℤ) : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs fun i => l.getD i.val 0
  let aN (lvl : ℕ) (l : List ℕ) : Negacyclic (ZMod (P.q lvl)) (2 ^ 1) :=
    Negacyclic.ofCoeffs fun i => l.getD i.val 0
  refine ⟨P, rlk, ?_, ?_⟩
  · have e := ckksSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA eisErrA =
        [2, 8] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩
  · have e := ckksInvSqrtDecryptResidues_eq (r := 2) (top := 5) P rlk (fun _ => by omega)
      eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    have h := decode_ckksInvSqrtDecryptResidues_eq_decrypt (r := 2) (top := 5) P rlk
      (fun _ _ => by omega) eisKeyPoly (aN 4 eisMaskA) (mZ eisMsgA) (mZ eisErrA)
    rw [hk, hws, hs, hp 4 _ rfl (by decide), hz _ rfl, hz _ rfl] at e h
    have r : ckksInvSqrtDecryptResidues 2 0 eisKeys [eisW, eisW] eisSKey eisMaskA eisMsgA
        eisErrA = [7, -11] := by decide +kernel
    exact ⟨e.symm.trans r, r ▸ h⟩

end Cslib.Crypto.RLWE.CKKS
