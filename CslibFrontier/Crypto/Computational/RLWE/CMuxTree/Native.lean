/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
public import CslibFrontier.Crypto.Computational.RLWE.CMuxTree
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.Native

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Elem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for RGSW Binary CMux Trees

Provides full-input polynomial-time native `List ℕ` realizations, exact semantic equivalences, and
uniform `@[fun_prop]` `Turing.MultiTapeTM.ComputableInPolyTime` witnesses for bottom-up RGSW binary
CMux trees (`CslibFrontier/Crypto/Computational/RLWE/CMuxTree.lean`) over `Negacyclic (ZMod q) d`:

1. **Single CMux tree layer** (`cmuxTreeStepResidues`): reuses `Turing.MultiTapeTM.pairAdjacent`
   and `Cslib.Crypto.RLWE.rgswCMuxResidues` to fold consecutive disjoint pairs
   `(cts[2j], cts[2j+1])` in a single linear pass, failing closed at `q = 0` when `d, b, ℓ` are all
   nonzero and collapsing `d = 0` and `b = 0 ∨ ℓ = 0` cleanly.
2. **Depth-`k` CMux tree** (`cmuxTreeResidues`): folds `cmuxTreeStepResidues` across the selector
   list `sels` starting from `cts` and returns the root residue pair (defaulting to the length-`d`
   zero pair when `cts` is empty, `([], [])` when `d = 0`, and `([], [])` when `q = 0` with nonempty
   `sels` and nonzero `d, b, ℓ`).

## Scope

This module supplies native residue-list arithmetic and uniform polynomial-time Turing machine
witnesses for `cmuxTree` layers and full `cmuxTree` evaluation, reusing `encCtResidues`,
`encRGSWResidues`, `ctResidues`, `rgswResidues`, and `rgswCMuxResidues` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. Monomial folding from
`CslibFrontier/Crypto/Computational/RLWE/CMuxTree.lean` needs no native wrapper definition because
`rgswExternalProductResidues_eq` composes directly with `rgswExternalProduct_monomialFold_correct`.
Only ring degree `d` uses unary `encUnary`; `q`, `b`, `ℓ`, and all residue entries use binary
`encNat`, and because `sels` and `cts` are passed as explicit input lists, runtime is polynomial in
the encoded selector and leaf lists without unary encoding of `2 ^ k`. Noise sampling,
sub-Gaussian tails, `TreePack`, and computational security reductions are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.cmuxTreeStepResidues`: single bottom-up binary CMux tree layer over
  consecutive disjoint pairs of RLWE ciphertext residue lists.
* `Cslib.Crypto.RLWE.cmuxTreeResidues`: depth-`k` binary CMux tree folding `cmuxTreeStepResidues`
  over a list of RGSW selector residue pairs.

## Main results

* `Cslib.Crypto.RLWE.cmuxTreeStepResidues_eq`: exact semantic agreement of `cmuxTreeStepResidues`
  with one layer of `rgswCMux` under `m ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.cmuxTreeResidues_eq`: exact semantic agreement of `cmuxTreeResidues` with
  `cmuxTree` under `k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q`.
* `Cslib.Crypto.RLWE.rgswCMux_eq_left_of_zero`: `rgswCMux` returns its left ciphertext whenever
  `b = 0`, `ℓ = 0`, or the selector RGSW ciphertext is identically zero.
* `Cslib.Crypto.RLWE.cmuxTree_eq_zero_of_zero`: `cmuxTree` collapses to leaf `0` whenever `b = 0`,
  `ℓ = 0`, or every selector RGSW ciphertext is identically zero.
* `Cslib.Crypto.RLWE.rgswCMuxResidues_enc_le`: encoding-length bound for `rgswCMuxResidues` under
  `d ≠ 0 → q ≠ 0`.
* `Cslib.Crypto.RLWE.cmuxTreeResidues_enc_le`: encoding-length bound for `cmuxTreeResidues` given
  a uniform ciphertext bound on the input array.
* `Cslib.Crypto.RLWE.computableInPolyTime_cmuxTreeStepResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_cmuxTreeResidues`: uniform `@[fun_prop]` polynomial-time
  Turing machine witnesses (unary `d`; binary `q`, `b`, `ℓ`, and framed residue lists).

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

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### 1. Native CMux Tree Operations -/

/-- One bottom-up layer of a binary CMux tree on residue-list RLWE ciphertexts, combining
consecutive disjoint pairs `(cts[2j], cts[2j + 1])` via `rgswCMuxResidues` and dropping any
trailing unpaired element. Returns `[]` when `q = 0` and `d, b, ℓ` are all nonzero (there is no
modular reduction at `q = 0`, so failing closed keeps the polynomial-time bound unconditional),
`([], [])` per pair when `d = 0`, and the left ciphertext of each pair when `b = 0` or `ℓ = 0`. -/
@[expose] def cmuxTreeStepResidues (d q b ℓ : ℕ)
    (sel : List (List ℕ × List ℕ) × List (List ℕ × List ℕ))
    (cts : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  if q = 0 && d ≠ 0 && b ≠ 0 && ℓ ≠ 0 then []
  else pairAdjacent
    (fun c₀ c₁ =>
      if d = 0 then ([], [])
      else if b = 0 || ℓ = 0 then c₀
      else rgswCMuxResidues d q b ℓ sel c₀ c₁)
    cts

/-- Depth-`k` native binary CMux tree folding `cmuxTreeStepResidues` across `sels` starting from
`cts`. Returns `([], [])` when `d = 0` or when `q = 0` with nonempty `sels` and nonzero `d, b, ℓ`
(no modular reduction occurs at `q = 0`, so failing closed keeps the polynomial-time bound
unconditional); returns the first ciphertext (or the length-`d` zero pair if `cts` is empty) when
`sels` is empty, `b = 0`, or `ℓ = 0`. -/
@[expose] def cmuxTreeResidues (d q b ℓ : ℕ)
    (sels : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (cts : List (List ℕ × List ℕ)) : List ℕ × List ℕ :=
  if d = 0 then ([], [])
  else if sels.isEmpty || b = 0 || ℓ = 0 then
    cts.headD (List.replicate d 0, List.replicate d 0)
  else if q = 0 then ([], [])
  else
    (sels.foldl (fun layer sel => cmuxTreeStepResidues d q b ℓ sel layer) cts).headD
      (List.replicate d 0, List.replicate d 0)

/-! ### 2. Exact Semantic Equivalences -/

/-- An RGSW CMux returns its left ciphertext whenever the decomposition base `b` or length `ℓ` is
zero, or the selector ciphertext `C` is identically zero. -/
theorem rgswCMux_eq_left_of_zero {d q b ℓ : ℕ} (C : RGSWCiphertext d q ℓ)
    (h : b = 0 ∨ ℓ = 0 ∨ C = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩)
    (ct₀ ct₁ : Ciphertext d q) :
    rgswCMux b ℓ C ct₀ ct₁ = ct₀ := by
  have hzero : rgswExternalProduct b ℓ C (ct₁ - ct₀) = 0 := by
    rcases h with rfl | rfl | rfl
    · ext i <;> simp [rgswExternalProduct_eq, show ∀ (a : Negacyclic (ZMod q) d) j,
        polyDecomp 0 ℓ a j = 0 from fun _ _ =>
          Negacyclic.ext (funext fun _ => by simp [polyDecomp])]
    · ext i <;> simp [rgswExternalProduct_eq]
    · ext i <;> simp [rgswExternalProduct_eq]
  rw [rgswCMux_eq, hzero]
  ext i <;> simp

/-- A binary CMux tree collapses to its zeroth leaf whenever the decomposition base `b` or length
`ℓ` is zero, or every selector ciphertext is identically zero. -/
theorem cmuxTree_eq_zero_of_zero {d q b ℓ : ℕ} :
    ∀ (k : ℕ) (sel : Fin k → RGSWCiphertext d q ℓ),
      (b = 0 ∨ ℓ = 0 ∨ ∀ r, sel r = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) →
      ∀ (cts : Fin (2 ^ k) → Ciphertext d q),
        cmuxTree b ℓ k sel cts = cts ⟨0, Nat.pow_pos two_pos⟩
  | 0, _, _, _ => rfl
  | k + 1, sel, h, cts => by
    have h' : b = 0 ∨ ℓ = 0 ∨ ∀ r : Fin k, sel r.succ = ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩ :=
      h.imp_right (·.imp_right fun hs r => hs r.succ)
    rw [cmuxTree, cmuxTree_eq_zero_of_zero k (fun r => sel r.succ) h']
    exact rgswCMux_eq_left_of_zero (sel 0) (h.imp_right (·.imp_right fun hs => hs 0)) _ _

private theorem pairAdjacent_ofFn {α β : Type*} (g : α → α → β) :
    ∀ (m : ℕ) (f : Fin (2 * m) → α),
      pairAdjacent g (List.ofFn f) =
        List.ofFn fun j : Fin m =>
          g (f ⟨2 * j.val, by omega⟩) (f ⟨2 * j.val + 1, by omega⟩)
  | 0, _ => rfl
  | m + 1, f => by
    have hsplit : List.ofFn f =
        f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
          List.ofFn (fun i : Fin (2 * m) => f ⟨i.val + 2, by omega⟩) :=
      List.ext_getElem (by simp) fun i hi _ => by
        match i with
        | 0 => simp
        | 1 => simp
        | i + 2 => simp
    rw [hsplit]
    dsimp only [pairAdjacent]
    rw [pairAdjacent_ofFn g m, List.ofFn_succ]
    congr 1

/-- `cmuxTreeStepResidues` agrees with one layer of `rgswCMux` on canonical residue lists whenever
`m ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q` (holding unconditionally at `q = 0` when `m = 0`, `d = 0`,
`b = 0`, or `ℓ = 0`). -/
theorem cmuxTreeStepResidues_eq {d q b ℓ m : ℕ}
    (hq : m ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q)
    (sel : RGSWCiphertext d q ℓ) (cts : Fin (2 * m) → Ciphertext d q) :
    cmuxTreeStepResidues d q b ℓ (rgswResidues sel) (List.ofFn fun j => ctResidues (cts j)) =
      List.ofFn fun j : Fin m =>
        ctResidues (rgswCMux b ℓ sel
          (cts ⟨2 * j.val, by omega⟩) (cts ⟨2 * j.val + 1, by omega⟩)) := by
  by_cases hm : m = 0
  · subst hm
    simp [cmuxTreeStepResidues, pairAdjacent]
  · by_cases hd : d = 0
    · subst hd
      rw [cmuxTreeStepResidues, ite_eq_right (by simp), pairAdjacent_ofFn]
      simp [ctResidues, polyResidues]
    · by_cases hbℓ : b = 0 ∨ ℓ = 0
      · have hcond : (q = 0 && d ≠ 0 && b ≠ 0 && ℓ ≠ 0) = false := by
          rcases hbℓ with rfl | rfl <;> simp
        have hbool : (b = 0 || ℓ = 0) = true := by rcases hbℓ with rfl | rfl <;> simp
        rw [cmuxTreeStepResidues, hcond, ite_eq_right Bool.false_ne_true, pairAdjacent_ofFn]
        apply List.ext_getElem (by simp) fun j _ _ => ?_
        simp [hd, hbool, rgswCMux_eq_left_of_zero sel (hbℓ.imp_right Or.inl)]
      · push Not at hbℓ
        have hpos : 0 < q := hq hm hd hbℓ.1 hbℓ.2
        have : NeZero q := ⟨hpos.ne'⟩
        have hcond : (q = 0 && d ≠ 0 && b ≠ 0 && ℓ ≠ 0) = false := by simp [hpos.ne']
        have hbool : (b = 0 || ℓ = 0) = false := by simp [hbℓ.1, hbℓ.2]
        rw [cmuxTreeStepResidues, hcond, ite_eq_right Bool.false_ne_true, pairAdjacent_ofFn]
        apply List.ext_getElem (by simp) fun j _ _ => ?_
        simp [hd, hbool, rgswCMuxResidues_eq]

private theorem cmuxTree_foldl_eq {d q b ℓ : ℕ} [NeZero q] (hd : d ≠ 0) (hb : b ≠ 0) (hℓ : ℓ ≠ 0) :
    ∀ (k : ℕ) (sel : Fin k → RGSWCiphertext d q ℓ) (cts : Fin (2 ^ k) → Ciphertext d q),
      (List.ofFn fun lvl => rgswResidues (sel lvl)).foldl
          (fun layer s => cmuxTreeStepResidues d q b ℓ s layer)
          (List.ofFn fun j => ctResidues (cts j)) =
        [ctResidues (cmuxTree b ℓ k sel cts)]
  | 0, _, _ => by simp [cmuxTree]
  | k + 1, sel, cts => by
    have hstep : cmuxTreeStepResidues d q b ℓ (rgswResidues (sel 0))
        (List.ofFn fun j => ctResidues (cts j)) =
        List.ofFn fun j : Fin (2 ^ k) =>
          ctResidues (rgswCMux b ℓ (sel 0)
            (cts ⟨2 * j.val, by
              have := j.isLt
              rw [pow_succ']
              omega⟩)
            (cts ⟨2 * j.val + 1, by
              have := j.isLt
              rw [pow_succ']
              omega⟩)) := by
      have hcast : ∀ (n : ℕ) (hn : n = 2 * 2 ^ k) (f : Fin n → Ciphertext d q),
          cmuxTreeStepResidues d q b ℓ (rgswResidues (sel 0))
              (List.ofFn fun j => ctResidues (f j)) =
            List.ofFn fun j : Fin (2 ^ k) =>
              ctResidues (rgswCMux b ℓ (sel 0)
                (f ⟨2 * j.val, by omega⟩) (f ⟨2 * j.val + 1, by omega⟩)) := by
        intro n hn f
        subst hn
        exact cmuxTreeStepResidues_eq (fun _ _ _ _ => NeZero.pos q) (sel 0) f
      exact hcast (2 ^ (k + 1)) (pow_succ' 2 k) cts
    rw [List.ofFn_succ (f := fun lvl : Fin (k + 1) => rgswResidues (sel lvl)),
      List.foldl_cons, hstep, cmuxTree]
    exact cmuxTree_foldl_eq hd hb hℓ k (fun lvl => sel lvl.succ) _

/-- `cmuxTreeResidues` agrees with `cmuxTree` on canonical residue lists whenever
`k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q` (holding unconditionally at `q = 0` when `k = 0`, `d = 0`,
`b = 0`, or `ℓ = 0`). -/
theorem cmuxTreeResidues_eq {d q b ℓ k : ℕ}
    (hq : k ≠ 0 → d ≠ 0 → b ≠ 0 → ℓ ≠ 0 → 0 < q)
    (sel : Fin k → RGSWCiphertext d q ℓ) (cts : Fin (2 ^ k) → Ciphertext d q) :
    cmuxTreeResidues d q b ℓ (List.ofFn fun lvl => rgswResidues (sel lvl))
        (List.ofFn fun j => ctResidues (cts j)) =
      ctResidues (cmuxTree b ℓ k sel cts) := by
  by_cases hd : d = 0
  · subst hd
    simp [cmuxTreeResidues, ctResidues, polyResidues]
  · by_cases hk : k = 0
    · subst hk
      simp [cmuxTreeResidues, hd, cmuxTree, List.ofFn_succ]
    · by_cases hbℓ : b = 0 ∨ ℓ = 0
      · have hbool : ((List.ofFn fun lvl => rgswResidues (sel lvl)).isEmpty ||
            decide (b = 0) || decide (ℓ = 0)) = true := by
          rcases hbℓ with rfl | rfl <;> simp
        rw [cmuxTreeResidues, ite_eq_right hd, ite_eq_left hbool,
          cmuxTree_eq_zero_of_zero k sel (hbℓ.imp_right Or.inl)]
        have hpos : 0 < 2 ^ k := Nat.pow_pos two_pos
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_ofFn, dite_eq_left hpos]
        rfl
      · push Not at hbℓ
        have : NeZero q := ⟨(hq hk hd hbℓ.1 hbℓ.2).ne'⟩
        have hne : (List.ofFn fun lvl => rgswResidues (sel lvl)).isEmpty = false := by
          cases k with
          | zero => exact absurd rfl hk
          | succ _ =>
            rw [List.ofFn_succ]
            rfl
        rw [cmuxTreeResidues, ite_eq_right hd, ite_eq_right (by simp [hne, hbℓ.1, hbℓ.2]),
          ite_eq_right (NeZero.ne q), cmuxTree_foldl_eq hd hbℓ.1 hbℓ.2 k sel cts]
        rfl

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Witnesses -/

/-- `cmuxTreeStepResidues` is computable in uniform polynomial time with unary `d` and binary `q`,
`b`, `ℓ`, selector, and leaf ciphertext residues. -/
@[fun_prop]
theorem computableInPolyTime_cmuxTreeStepResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {sel : α → List (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hsel : ComputableInPolyTime sel enc encRGSWResidues)
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => cmuxTreeStepResidues (d x) (q x) (b x) (ℓ x) (sel x) (cts x))
      enc (encList encCtResidues) := by
  let encP := encProd (encProd (encProd encUnary encNat) (encProd encNat encNat)) encRGSWResidues
  let f (par : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
      (c₀ c₁ : List ℕ × List ℕ) : List ℕ × List ℕ :=
    if par.1.1.1 = 0 then ([], [])
    else if par.1.2.1 = 0 || par.1.2.2 = 0 then c₀
    else rgswCMuxResidues par.1.1.1 par.1.1.2 par.1.2.1 par.1.2.2 par.2 c₀ c₁
  have hf : ComputableInPolyTime (fun p => f p.1.1 p.1.2 p.2)
      (encProd (encProd encP encCtResidues) encCtResidues) encCtResidues := by
    dsimp only [f]
    realize_ppt
  obtain ⟨deg, hstream⟩ := ComputableInOWithOutput.streamPairAdjacentWith hf
  have hle_max (L : List (List ℕ × List ℕ)) :
      listMax (fun c => (encCtResidues c).length) L ≤ (encList encCtResidues L).length :=
    listMax_le fun c hc => by
      have := length_two_encElem_le_encList encCtResidues hc
      omega
  have hbound : PolyBounded (fun p => (encStreamInput encP encCtResidues p).length)
      (fun p => (encStreamInput encP encCtResidues p).length + (p.2.length + 1) *
        ((encP p.1).length + listMax (fun c => (encCtResidues c).length) p.2 + 1) ^ deg) := by
    refine PolyBounded.mono (by growth_poly :
      PolyBounded (fun p => (encStreamInput encP encCtResidues p).length)
        (fun p => (encStreamInput encP encCtResidues p).length +
          ((encStreamInput encP encCtResidues p).length + 1) *
          (2 * (encStreamInput encP encCtResidues p).length + 1) ^ deg)) fun p => ?_
    have h1 : (encP p.1).length ≤ (encStreamInput encP encCtResidues p).length := by
      dsimp only [encStreamInput]
      enc_len
    have h2 : (encList encCtResidues p.2).length ≤
        (encStreamInput encP encCtResidues p).length := by
      dsimp only [encStreamInput]
      enc_len
    have h3 : p.2.length ≤ (encStreamInput encP encCtResidues p).length :=
      (Cslib.Encoding.length_le_length_encList encCtResidues p.2).trans h2
    have h4 : listMax (fun c => (encCtResidues c).length) p.2 ≤
        (encStreamInput encP encCtResidues p).length := (hle_max p.2).trans h2
    have hp := Nat.pow_le_pow_left
      (by omega : (encP p.1).length + listMax (fun c => (encCtResidues c).length) p.2 + 1 ≤
        2 * (encStreamInput encP encCtResidues p).length + 1) deg
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right h3 1) hp) _
  have hpair : ComputableInPolyTime (fun p => pairAdjacent (f p.1) p.2)
      (encStreamInput encP encCtResidues) (encList encCtResidues) :=
    hstream.computableInPolyTime hbound hbound
  have harg : ComputableInPolyTime
      (fun x => ((((d x, q x), (b x, ℓ x)), sel x), cts x))
      enc (encStreamInput encP encCtResidues) :=
    (((hd.prod hq).prod (hb.prod hℓ)).prod hsel).prod hcts
  have hcond : ComputableInPolyTime
      (fun x => q x = 0 && d x ≠ 0 && b x ≠ 0 && ℓ x ≠ 0) enc encBool := by realize_ppt
  exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const []) (hpair.comp harg)).of_enc_eq
    fun x => by
      dsimp only [cmuxTreeStepResidues, f, Function.comp_def]

/-- Encoding-length bound for `rgswCMuxResidues` when `d ≠ 0 → q ≠ 0` (at `d = 0` both output
components are empty). -/
theorem rgswCMuxResidues_enc_le (d q b ℓ : ℕ) (hq : d ≠ 0 → q ≠ 0)
    (sel : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (c₀ c₁ : List ℕ × List ℕ) :
    (encCtResidues (rgswCMuxResidues d q b ℓ sel c₀ c₁)).length ≤
      3 * (d * (2 * (encNat q).length + 1)) + 1 := by
  by_cases hd : d = 0
  · subst hd
    simp [rgswCMuxResidues, ctAddResidues, rgswExternalProductResidues,
      addResidues, negacyclicInnerResidues, encCtResidues, encProd_apply]
  · have hq' := hq hd
    have hbd (l₁ l₂ : List ℕ) (hl : l₂.length ≤ d) :
        (encList encNat (addResidues q l₁ l₂)).length ≤ d * (2 * (encNat q).length + 1) :=
      length_encList_le_mul encNat
        (by simpa [addResidues] using (Nat.min_le_right _ _).trans hl) fun _ hr =>
          let ⟨_, _, heq⟩ := List.mem_map.mp hr
          length_encNat_mono (heq ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hq')).le
    have h1 := hbd c₀.1 (rgswExternalProductResidues d q b ℓ sel (ctSubResidues q c₁ c₀)).1
      (by simp [rgswExternalProductResidues, addResidues, negacyclicInnerResidues])
    have h2 := hbd c₀.2 (rgswExternalProductResidues d q b ℓ sel (ctSubResidues q c₁ c₀)).2
      (by simp [rgswExternalProductResidues, addResidues, negacyclicInnerResidues])
    have hp : (encCtResidues (rgswCMuxResidues d q b ℓ sel c₀ c₁)).length ≤
        2 * (encList encNat (rgswCMuxResidues d q b ℓ sel c₀ c₁).1).length + 1 +
          (encList encNat (rgswCMuxResidues d q b ℓ sel c₀ c₁).2).length := by
      dsimp only [encCtResidues]
      enc_len
    dsimp only [rgswCMuxResidues, ctAddResidues] at hp ⊢
    omega

/-- Encoding-length bound for `cmuxTreeResidues` given a uniform bound on the input array. -/
theorem cmuxTreeResidues_enc_le (d q b ℓ B : ℕ)
    (sels : List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)))
    (arr : List (List ℕ × List ℕ)) (harr : ∀ c ∈ arr, (encCtResidues c).length ≤ B)
    (hbd : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B) :
    (encCtResidues (cmuxTreeResidues d q b ℓ sels arr)).length ≤ B := by
  have he : (encCtResidues ([], [])).length ≤ B :=
    (by simp [encCtResidues, encProd_apply] : (encCtResidues ([], [])).length = 1).le.trans
      ((Nat.le_add_left 1 _).trans hbd)
  have hhd {L : List (List ℕ × List ℕ)} (hL : ∀ c ∈ L, (encCtResidues c).length ≤ B) :
      (encCtResidues (L.headD (List.replicate d 0, List.replicate d 0))).length ≤ B := by
    cases L with
    | cons c _ => exact hL c List.mem_cons_self
    | nil =>
      have h1 : (encList encNat (List.replicate d 0)).length ≤ d * (2 * (encNat q).length + 1) :=
        length_encList_le_mul encNat (by simp) fun _ hr =>
          List.eq_of_mem_replicate hr ▸ length_encNat_mono (Nat.zero_le q)
      have hp : (encCtResidues (List.replicate d 0, List.replicate d 0)).length ≤
          2 * (encList encNat (List.replicate d 0)).length + 1 +
            (encList encNat (List.replicate d 0)).length := by
        dsimp only [encCtResidues]
        enc_len
      dsimp only [List.headD]
      omega
  unfold cmuxTreeResidues
  split_ifs with hd _ hq
  · exact he
  · exact hhd harr
  · exact he
  · refine hhd (sels.rec (fun _ hl => hl) (fun sel _ ih layer hl =>
      ih (cmuxTreeStepResidues d q b ℓ sel layer) fun out hout => by
        rw [cmuxTreeStepResidues, ite_eq_right (by simp [hq])] at hout
        obtain ⟨c₀, hc₀, c₁, _, rfl⟩ :=
          (ComputableInOWithOutput.pairAdjacent_mem_args _).2 out hout
        rw [ite_eq_right hd]
        split_ifs
        · exact hl c₀ hc₀
        · exact (rgswCMuxResidues_enc_le d q b ℓ (fun _ => hq) _ c₀ c₁).trans hbd) arr harr)

private theorem cmuxTreeStep_preserves_bound (d q b ℓ n B : ℕ)
    (hB : 3 * (d * (2 * (encNat q).length + 1)) + 1 ≤ B)
    (sel : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (layer : List (List ℕ × List ℕ))
    (hinv : if q = 0 then layer = []
      else layer.length ≤ n ∧ ∀ c ∈ layer, (encCtResidues c).length ≤ B) :
    let out := cmuxTreeStepResidues d q b ℓ sel layer
    if q = 0 then out = []
    else out.length ≤ n ∧ ∀ c ∈ out, (encCtResidues c).length ≤ B := by
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte] at hinv ⊢
    simp [hinv, cmuxTreeStepResidues, pairAdjacent]
  · simp only [hq, ↓reduceIte] at hinv ⊢
    rw [cmuxTreeStepResidues, ite_eq_right (by simp [hq])]
    refine ⟨(ComputableInOWithOutput.pairAdjacent_mem_args layer).1.trans hinv.1,
      fun out hout => ?_⟩
    obtain ⟨c₀, hc₀, c₁, _, rfl⟩ :=
      (ComputableInOWithOutput.pairAdjacent_mem_args layer).2 out hout
    split_ifs
    · have : (encCtResidues ([], [])).length = 1 := by simp [encCtResidues, encProd_apply]
      omega
    · exact hinv.2 c₀ hc₀
    · exact (rgswCMuxResidues_enc_le d q b ℓ (fun _ => hq) sel c₀ c₁).trans hB

private theorem cmuxTree_fold_polyTime {α : Type} {enc : α ↪ List Bool} {d q b ℓ : α → ℕ}
    {sels : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hsels : ComputableInPolyTime sels enc (encList encRGSWResidues))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime (fun x => (sels x).foldl
      (fun layer sel => cmuxTreeStepResidues (d x) (q x) (b x) (ℓ x) sel layer)
      (if q x = 0 then [] else cts x)) enc (encList encCtResidues) := by
  let B (x : α) := max (encList encCtResidues (cts x)).length
    (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)
  have hdB : PolyBounded (fun x => (enc x).length) d := by
    simpa only [encUnary_apply, List.length_replicate] using hd.polyBounded_length
  have hqB := hq.polyBounded_length
  have hctsB := hcts.polyBounded_length
  exact ComputableInPolyTime.foldlWith_inv
    (encP := encProd (encProd encUnary encNat) (encProd encNat encNat))
    (encA := encRGSWResidues) (encL := encList encRGSWResidues) (encB := encList encCtResidues)
    (par := fun x => ((d x, q x), (b x, ℓ x))) (init := fun x => if q x = 0 then [] else cts x)
    (step := fun p layer sel => cmuxTreeStepResidues p.1.1 p.1.2 p.2.1 p.2.2 sel layer)
    (by realize_ppt) hsels (by realize_ppt) (by realize_ppt)
    (fun x layer => if q x = 0 then layer = []
      else layer.length ≤ (cts x).length ∧ ∀ c ∈ layer, (encCtResidues c).length ≤ B x)
    (fun x => by
      by_cases hqx : q x = 0
      · simp [hqx]
      · simp only [hqx, ↓reduceIte]
        exact ⟨le_rfl, fun c hc => by
          have := length_two_encElem_le_encList encCtResidues hc
          dsimp only [B]
          omega⟩)
    (fun x layer sel _ => cmuxTreeStep_preserves_bound (d x) (q x) (b x) (ℓ x)
      (cts x).length (B x) (le_max_right _ _) sel layer)
    (size := fun x => (encList encCtResidues (cts x)).length *
      (2 * ((encList encCtResidues (cts x)).length +
        (3 * (d x * (2 * (encNat (q x)).length + 1)) + 1)) + 1))
    (by growth_poly)
    (fun x layer hinv => by
      by_cases hqx : q x = 0
      · simp only [hqx, ↓reduceIte] at hinv
        simp [hinv, encList_nil]
      · simp only [hqx, ↓reduceIte] at hinv
        exact length_encList_le_mul encCtResidues
          (hinv.1.trans (Cslib.Encoding.length_le_length_encList encCtResidues (cts x)))
          fun c hc => by
            have := hinv.2 c hc
            dsimp only [B] at this
            omega)

/-- `cmuxTreeResidues` is computable in uniform polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, selector list, and leaf ciphertext list residues. -/
@[fun_prop]
theorem computableInPolyTime_cmuxTreeResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ}
    {sels : α → List (List (List ℕ × List ℕ) × List (List ℕ × List ℕ))}
    {cts : α → List (List ℕ × List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hsels : ComputableInPolyTime sels enc (encList encRGSWResidues))
    (hcts : ComputableInPolyTime cts enc (encList encCtResidues)) :
    ComputableInPolyTime
      (fun x => cmuxTreeResidues (d x) (q x) (b x) (ℓ x) (sels x) (cts x))
      enc encCtResidues := by
  have hfold := cmuxTree_fold_polyTime hd hq hb hℓ hsels hcts
  have hdef : ComputableInPolyTime (fun x => (List.replicate (d x) 0, List.replicate (d x) 0))
      enc encCtResidues := by realize_ppt
  have _ := ComputableInPolyTime.listHeadDWithInput hfold hdef
  have _ := ComputableInPolyTime.listHeadDWithInput hcts hdef
  exact (by realize_ppt : ComputableInPolyTime (fun x =>
      if d x = 0 then ([], [])
      else if (sels x).isEmpty || b x = 0 || ℓ x = 0 then
        (cts x).headD (List.replicate (d x) 0, List.replicate (d x) 0)
      else if q x = 0 then ([], [])
      else ((sels x).foldl
        (fun layer sel => cmuxTreeStepResidues (d x) (q x) (b x) (ℓ x) sel layer)
        (if q x = 0 then [] else cts x)).headD
          (List.replicate (d x) 0, List.replicate (d x) 0)) enc encCtResidues).of_enc_eq fun x =>
    congrArg encCtResidues (by
      unfold cmuxTreeResidues
      by_cases hdx : d x = 0
      · simp [hdx]
      · by_cases hskip : ((sels x).isEmpty || decide (b x = 0) || decide (ℓ x = 0)) = true
        · simp [hdx, hskip]
        · by_cases hqx : q x = 0 <;> simp [hdx, hskip, hqx])

/-! ### 4. Closed Non-Degenerate and Boundary Witnesses -/

-- W1: non-degenerate `k = 2` CMux tree (`d = 2, q = 17, b = 2, ℓ = 3`, 4 distinct nonzero
-- leaves, 2 distinct RGSW selectors encrypting `![false, true]`, nonzero errors), checking exact
-- residue equality against `cmuxTree` and pinning the concrete root value `([5, 3], [1, 3])`.
private example :
    let p (a b : ℕ) : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![a, b]
    let e (a b : ℕ) : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![a, b]
    let s : Negacyclic (ZMod 17) 2 := p 1 2
    let mkSel (m : Negacyclic (ZMod 17) 2) (a₀ a₁ : Fin 3 → Negacyclic (ZMod 17) 2)
        (e₀ e₁ : Negacyclic ℤ 2) : RGSWCiphertext 2 17 3 :=
      ⟨fun j => ⟨a₀ j, a₀ j * s + (2 ^ (j.val * 2) : ZMod 17) • (-m * s) +
          Negacyclic.castPoly e₀⟩,
       fun j => ⟨a₁ j, a₁ j * s + (2 ^ (j.val * 2) : ZMod 17) • m + Negacyclic.castPoly e₁⟩⟩
    let sel : Fin 2 → RGSWCiphertext 2 17 3 :=
      ![mkSel 0 (fun j => p (j.val + 1) (j.val + 3)) (fun j => p (j.val + 2) (j.val + 5))
          (e 1 0) (e 0 1),
        mkSel 1 (fun j => p (j.val + 3) (j.val + 1)) (fun j => p (j.val + 4) (j.val + 2))
          (e 0 1) (e 1 0)]
    let cts : Fin (2 ^ 2) → Ciphertext 2 17 :=
      ![⟨p 1 4, p 2 3⟩, ⟨p 5 2, p 6 8⟩, ⟨p 3 1, p 7 2⟩, ⟨p 4 6, p 9 5⟩]
    cmuxTreeResidues 2 17 2 3 (List.ofFn fun lvl => rgswResidues (sel lvl))
        (List.ofFn fun j => ctResidues (cts j)) = ctResidues (cmuxTree 2 3 2 sel cts) ∧
      cmuxTreeResidues 2 17 2 3 (List.ofFn fun lvl => rgswResidues (sel lvl))
        (List.ofFn fun j => ctResidues (cts j)) = ([5, 3], [1, 3]) := by
  intro p e s mkSel sel cts
  exact ⟨cmuxTreeResidues_eq (d := 2) (q := 17) (b := 2) (ℓ := 3) (k := 2)
    (fun _ _ _ _ => by decide) sel cts, by decide⟩

-- W2: degenerate and zero-collapse boundaries (`k = 0`, `d = 0`, `b = 0`, `ℓ = 0` at `q = 0` with
-- distinct nonzero leaves, `q = 0` with nonzero `k, d, b, ℓ`, empty/odd `cts`, and
-- `cmuxTreeStepResidues` at `m = 0`, plus `rgswCMuxResidues_enc_le` at `d = 0, q = 0` and its
-- `d = 1, q = 0` unreduced-entry separation).
private example :
    let zSel (d q ℓ : ℕ) : Fin 1 → RGSWCiphertext d q ℓ :=
      fun _ => ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩
    let nzCts : Fin (2 ^ 1) → Ciphertext 2 0 :=
      ![⟨Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![3, 4]⟩,
        ⟨Negacyclic.ofCoeffs ![5, 6], Negacyclic.ofCoeffs ![7, 8]⟩]
    cmuxTreeResidues 2 0 0 0 [] [([1, 2], [3, 4])] = ([1, 2], [3, 4]) ∧
      cmuxTreeResidues 0 0 2 2 [([], [])] [([], [])] = ([], []) ∧
      cmuxTreeResidues 2 0 0 2 (List.ofFn fun i => rgswResidues (zSel 2 0 2 i))
          (List.ofFn fun j => ctResidues (nzCts j)) =
        ctResidues (cmuxTree 0 2 1 (zSel 2 0 2) nzCts) ∧
      cmuxTreeResidues 2 0 0 2 [([], [])] [([1, 2], [3, 4]), ([5, 6], [7, 8])] =
        ([1, 2], [3, 4]) ∧
      cmuxTreeResidues 2 0 2 0 (List.ofFn fun i => rgswResidues (zSel 2 0 0 i))
          (List.ofFn fun j => ctResidues (nzCts j)) =
        ctResidues (cmuxTree 2 0 1 (zSel 2 0 0) nzCts) ∧
      cmuxTreeResidues 2 0 2 0 [([], [])] [([1, 2], [3, 4]), ([5, 6], [7, 8])] =
        ([1, 2], [3, 4]) ∧
      cmuxTreeResidues 2 0 2 2 [([], [])] [([1, 2], [3, 4]), ([5, 6], [7, 8])] = ([], []) ∧
      cmuxTreeResidues 2 17 2 2 [] [] = ([0, 0], [0, 0]) ∧
      cmuxTreeStepResidues 2 0 2 2 ([], []) [] = [] ∧
      cmuxTreeStepResidues 2 17 0 2 ([], [])
        [([1, 2], [3, 4]), ([5, 6], [7, 8]), ([9, 10], [11, 12])] = [([1, 2], [3, 4])] ∧
      (encCtResidues (rgswCMuxResidues 0 0 2 2 ([], []) ([1], [2]) ([3], [4]))).length ≤
        3 * (0 * (2 * (encNat 0).length + 1)) + 1 ∧
      ¬ (encCtResidues (rgswCMuxResidues 1 0 2 2 ([], []) ([256], [256]) ([0], [0]))).length ≤
        3 * (1 * (2 * (encNat 0).length + 1)) + 1 := by
  intro zSel nzCts
  refine ⟨by decide, by decide, ?_, by decide, ?_, by decide, by decide, by decide, ?_,
    by decide, rgswCMuxResidues_enc_le 0 0 2 2 (fun h => absurd rfl h) _ _ _, by decide⟩
  · exact cmuxTreeResidues_eq (fun _ _ hb => absurd rfl hb) (zSel 2 0 2) nzCts
  · exact cmuxTreeResidues_eq (fun _ _ _ hℓ => absurd rfl hℓ) (zSel 2 0 0) nzCts
  · exact cmuxTreeStepResidues_eq (fun hm => absurd rfl hm) (zSel 2 0 2 0) Fin.elim0

end Cslib.Crypto.RLWE
