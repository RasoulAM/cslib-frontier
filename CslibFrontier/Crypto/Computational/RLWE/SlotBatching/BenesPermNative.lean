/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BSGS.Native
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.BenesPerm
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Homomorphic Beneš Slot Permutations

Provides full-input polynomial-time native residue realizations, exact algebraic agreement theorems,
and uniform `Turing.MultiTapeTM.ComputableInPolyTime` certificates for the packed BGV/BFV Beneš
permutation network evaluator in
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BenesPerm.lean`:

1. **Named encoded-layer record** (`BenesEncodedLayerResidues`, `encBenesEncodedLayerResidues`,
   `benesEncodedLayerResidues`): represents `BenesEncodedLayer m` with binary target bit `bit` and
   three signed integer mask coefficient lists `stayPt`, `fwdPt`, and `bwdPt` encoded via
   `encList encIntBin`.
2. **Native single-layer switch** (`homBenesLayerResidues`): fails closed to `([], [])` when
   `q = 0`, computes `half := d / 2` and `shift := 2 ^ min E.bit d.size` (keeping `E.bit` in binary
   `encNat`), rotates via `rotStepResidues`, reduces each signed mask modulo `q`, scales via
   `ctMulConstResidues`, and sums via `ctAddResidues`.
3. **Native multi-layer network** (`homBenesPermResidues`): left-folds `homBenesLayerResidues` over
   `enc` (returning `ct` when `enc = []` and inheriting the `q = 0` fail-closed `([], [])` behavior
   from `homBenesLayerResidues` when `enc ≠ []`, keeping output lengths and entry sizes bounded
   via `ComputableInPolyTime.foldlWith_inv`).

## Scope

This module supplies native word-level residue arithmetic and uniform polynomial-time Turing
machine certificates for `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/BenesPerm.lean`,
reusing `rotStepResidues`, `intResidues_castPoly`, `rotStepResidues_eq`, and
`computableInPolyTime_rotStepResidues` from
`CslibFrontier/Crypto/Computational/RLWE/BSGS/Native.lean` together with `ctAddResidues`,
`ctMulConstResidues`, `encCtResidues`, and `encKeySwitchKeyResidues` from
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/Native.lean`. Only the ring degree `d` uses
unary `encUnary`; `q`, `b`, `ℓ`, `E.bit`, rotation key tables, signed integer mask lists, and
ciphertexts use binary encodings (`encNat` / `encIntBin`). Missing rotation key entries default to
`[]`. For `E : BenesEncodedLayer m`, `E.bit : Fin (m - 1)` enforces `2 ≤ m` (so `4 ≤ 2 ^ m`). Noise
bounds, CRT slot batching, non-constructive routing existence, and security claims live in the
companion algebraic and noise modules.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SlotBatching.BenesEncodedLayerResidues`: flat native record representing a
  `BenesEncodedLayer m`.
* `Cslib.Crypto.RLWE.SlotBatching.encBenesEncodedLayerResidues`: binary encoding of
  `BenesEncodedLayerResidues` via `enc_structure`.
* `Cslib.Crypto.RLWE.SlotBatching.benesEncodedLayerResidues`: canonical projection of
  `BenesEncodedLayer m` to `BenesEncodedLayerResidues`.
* `Cslib.Crypto.RLWE.SlotBatching.homBenesLayerResidues`: native single-layer Beneš switch with
  binary `E.bit` and `q = 0` fail-closed zero pair.
* `Cslib.Crypto.RLWE.SlotBatching.homBenesPermResidues`: native folded Beneš permutation evaluator
  inheriting `q = 0` fail-closed behavior from `homBenesLayerResidues`.

## Main results

* `Cslib.Crypto.RLWE.SlotBatching.homBenesLayerResidues_eq`: exact agreement between
  `homBenesLayerResidues` and `homBenesLayer` under `0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.homBenesPermResidues_eq`: exact agreement between
  `homBenesPermResidues` and `homBenesPerm` under `enc ≠ [] → 0 < q`.
* `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_homBenesLayerResidues`,
  `Cslib.Crypto.RLWE.SlotBatching.computableInPolyTime_homBenesPermResidues`: uniform
  `@[fun_prop]` polynomial-time Turing machine certificates with unary `d` only.

## References

Background references only.

* [V. E. Beneš, *Optimal Rearrangeable Multistage Connecting Networks*][Benes1964], Bell System
  Technical Journal 43(4), pp. 1641–1656, 1964.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, Lecture Notes in
  Computer Science 7237, pp. 465–482, Springer, 2012.
* [S. Halevi and V. Shoup, *Algorithms in HElib*][HaleviShoup2014], Advances in Cryptology –
  CRYPTO 2014, Part I, Lecture Notes in Computer Science 8616, pp. 554–571, Springer, 2014.
* [A. Waksman, *A Permutation Network*][Waksman1968], Journal of the ACM 15(1), pp. 159–163,
  1968.
-/

public section

namespace Cslib.Crypto.RLWE.SlotBatching

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Encoded-Layer Record and Homomorphic Beneš Evaluators -/

/-- Native residue-list representation of a `BenesEncodedLayer m`. -/
@[ext] structure BenesEncodedLayerResidues where
  /-- Target bit index `s` encoded in binary (`encNat`). -/
  bit : ℕ
  /-- Signed integer coefficients of the stay mask polynomial (`shift = 0`). -/
  stayPt : List ℤ
  /-- Signed integer coefficients of the forward mask polynomial (`shift = +2 ^ bit`). -/
  fwdPt : List ℤ
  /-- Signed integer coefficients of the backward mask polynomial (`shift = d / 2 - 2 ^ bit`). -/
  bwdPt : List ℤ

/-- Binary encoding of `BenesEncodedLayerResidues` via `enc_structure`: `encNat` for `bit` and
`encList encIntBin` for each signed integer mask polynomial. -/
enc_structure encBenesEncodedLayerResidues : BenesEncodedLayerResidues where
  bit : encNat, stayPt : (encList encIntBin), fwdPt : (encList encIntBin),
    bwdPt : (encList encIntBin)

/-- Canonical projection of `BenesEncodedLayer m` to `BenesEncodedLayerResidues`. -/
@[expose] def benesEncodedLayerResidues {m : ℕ} (E : BenesEncodedLayer m) :
    BenesEncodedLayerResidues where
  bit := E.bit.val
  stayPt := List.ofFn E.stayPt.coeffs
  fwdPt := List.ofFn E.fwdPt.coeffs
  bwdPt := List.ofFn E.bwdPt.coeffs

/-- Native single-layer homomorphic Beneš switch using `shift := 2 ^ min E.bit d.size` so `E.bit`
stays binary (`encNat`), and failing closed to `([], [])` when `q = 0`. -/
@[expose] def homBenesLayerResidues (d q b ℓ : ℕ)
    (rotFwd rotBwd : List (List (List ℕ × List ℕ)))
    (E : BenesEncodedLayerResidues) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  if q = 0 then ([], [])
  else
    let half := d / 2
    let shift := 2 ^ min E.bit d.size
    let ctFwd := rotStepResidues d q b ℓ shift (rotFwd.getD E.bit []) ct
    let ctBwd := rotStepResidues d q b ℓ (half - shift) (rotBwd.getD E.bit []) ct
    let stayC := E.stayPt.map fun c => (c % (q : ℤ)).toNat
    let fwdC := E.fwdPt.map fun c => (c % (q : ℤ)).toNat
    let bwdC := E.bwdPt.map fun c => (c % (q : ℤ)).toNat
    ctAddResidues q
      (ctAddResidues q (ctMulConstResidues d q stayC ct) (ctMulConstResidues d q fwdC ctFwd))
      (ctMulConstResidues d q bwdC ctBwd)

/-- Native multi-layer homomorphic Beneš permutation network: left-folds `homBenesLayerResidues`
over `enc`, returning `ct` on `enc = []` and inheriting `q = 0` fail-closed `([], [])` behavior
from `homBenesLayerResidues` when `enc ≠ []`. -/
@[expose] def homBenesPermResidues (d q b ℓ : ℕ)
    (rotFwd rotBwd : List (List (List ℕ × List ℕ)))
    (enc : List BenesEncodedLayerResidues) (ct : List ℕ × List ℕ) : List ℕ × List ℕ :=
  enc.foldl (fun acc E => homBenesLayerResidues d q b ℓ rotFwd rotBwd E acc) ct

/-! ### 2. Exact Semantic Equivalences -/

/-- `homBenesLayerResidues` agrees with `homBenesLayer` on canonical projections whenever `0 < q`.
(`E.bit : Fin (m - 1)` already forces `2 ≤ m`, so `4 ≤ 2 ^ m` and `E.bit.val < (2 ^ m).size`.) -/
theorem homBenesLayerResidues_eq {m q ℓ : ℕ} (b : ℕ) (hq : 0 < q)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ)
    (E : BenesEncodedLayer m) (ct : Ciphertext (2 ^ m) q) :
    homBenesLayerResidues (2 ^ m) q b ℓ
        (List.ofFn fun i => kskResidues (rotFwd i))
        (List.ofFn fun i => kskResidues (rotBwd i))
        (benesEncodedLayerResidues E) (ctResidues ct) =
      ctResidues (homBenesLayer b rotFwd rotBwd E ct) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hm : 1 ≤ m := by
    have := E.bit.isLt
    omega
  have hbit_le : E.bit.val ≤ (2 ^ m).size := by
    rw [Nat.size_pow]
    have := E.bit.isLt
    omega
  have hhalf : 2 ^ m / 2 = 2 ^ (m - 1) := pow_one 2 ▸ Nat.pow_div hm two_pos
  rw [homBenesLayerResidues, ite_eq_right hq.ne']
  dsimp only [benesEncodedLayerResidues]
  rw [Nat.min_eq_left hbit_le, hhalf,
    List.getD_ofFn_of_lt (fun i : Fin (m - 1) => kskResidues (rotFwd i)) E.bit.isLt [],
    List.getD_ofFn_of_lt (fun i : Fin (m - 1) => kskResidues (rotBwd i)) E.bit.isLt [],
    rotStepResidues_eq b (2 ^ E.bit.val) (fun _ => hq) (rotFwd E.bit) ct,
    rotStepResidues_eq b (2 ^ (m - 1) - 2 ^ E.bit.val) (fun _ => hq) (rotBwd E.bit) ct,
    intResidues_castPoly (fun _ => hq) E.stayPt,
    intResidues_castPoly (fun _ => hq) E.fwdPt,
    intResidues_castPoly (fun _ => hq) E.bwdPt,
    ctMulConstResidues_eq, ctMulConstResidues_eq, ctMulConstResidues_eq,
    ctAddResidues_eq, ctAddResidues_eq]
  simp only [homBenesLayer, materializeCiphertext_eq, materializePoly_eq]

/-- `homBenesPermResidues` agrees with `homBenesPerm` on canonical projections whenever
`enc ≠ [] → 0 < q` (holding unconditionally when `enc = []`, including `q = 0`). -/
theorem homBenesPermResidues_eq {m q ℓ : ℕ} (b : ℕ) (enc : List (BenesEncodedLayer m))
    (hq : enc ≠ [] → 0 < q)
    (rotFwd rotBwd : Fin (m - 1) → KeySwitchKey (2 ^ m) q ℓ) (ct : Ciphertext (2 ^ m) q) :
    homBenesPermResidues (2 ^ m) q b ℓ
        (List.ofFn fun i => kskResidues (rotFwd i))
        (List.ofFn fun i => kskResidues (rotBwd i))
        (enc.map benesEncodedLayerResidues) (ctResidues ct) =
      ctResidues (homBenesPerm b rotFwd rotBwd enc ct) := by
  cases enc with
  | nil => simp [homBenesPermResidues, homBenesPerm]
  | cons E rest =>
    have hq' : 0 < q := hq (List.cons_ne_nil E rest)
    have aux (xs : List (BenesEncodedLayer m)) (acc : Ciphertext (2 ^ m) q) :
        (xs.map benesEncodedLayerResidues).foldl
            (fun a L => homBenesLayerResidues (2 ^ m) q b ℓ
              (List.ofFn fun i => kskResidues (rotFwd i))
              (List.ofFn fun i => kskResidues (rotBwd i)) L a) (ctResidues acc) =
          ctResidues (xs.foldl (fun a L => homBenesLayer b rotFwd rotBwd L a) acc) := by
      induction xs generalizing acc with
      | nil => rfl
      | cons L ls ih =>
        simp only [List.map_cons, List.foldl_cons,
          homBenesLayerResidues_eq b hq' rotFwd rotBwd L acc, ih]
    exact aux (E :: rest) ct

/-! ### 3. Uniform Polynomial-Time Turing Machine Certificates -/

private theorem homBenesLayerResidues_bounds {d q b ℓ : ℕ}
    (rotFwd rotBwd : List (List (List ℕ × List ℕ)))
    (E : BenesEncodedLayerResidues) (ct : List ℕ × List ℕ) :
    let out := homBenesLayerResidues d q b ℓ rotFwd rotBwd E ct
    out.1.length ≤ d ∧ out.2.length ≤ d ∧ ∀ v ∈ out.1 ++ out.2, v < q := by
  by_cases hq : q = 0
  · simp [homBenesLayerResidues, hq]
  · rw [homBenesLayerResidues, ite_eq_right hq]
    dsimp only [ctAddResidues, ctMulConstResidues, addResidues]
    refine ⟨by simp, by simp, fun _ hv => ?_⟩
    rcases List.mem_append.mp hv with h | h <;>
      exact (List.mem_map.mp h).elim fun _ ⟨_, he⟩ => he ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hq)

/-- `homBenesLayerResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, rotation key tables, encoded layer, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_homBenesLayerResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotFwd rotBwd : α → List (List (List ℕ × List ℕ))}
    {E : α → BenesEncodedLayerResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrf : ComputableInPolyTime rotFwd enc (encList encKeySwitchKeyResidues))
    (hrb : ComputableInPolyTime rotBwd enc (encList encKeySwitchKeyResidues))
    (hE : ComputableInPolyTime E enc encBenesEncodedLayerResidues)
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => homBenesLayerResidues (d x) (q x) (b x) (ℓ x) (rotFwd x) (rotBwd x) (E x) (ct x))
      enc encCtResidues := by
  have hd_bin : ComputableInPolyTime d enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp hd
  have hbit : ComputableInPolyTime (fun x => (E x).bit) enc encNat :=
    encBenesEncodedLayerResidues_bit_polyTime hE
  have hmin : ComputableInPolyTime (fun x => min (d x).size (E x).bit) enc encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.binary_size.comp hd_bin) hbit
  have hshift : ComputableInPolyTime (fun x => 2 ^ min (E x).bit (d x).size) enc encNat := by
    simpa only [Function.comp_def, Nat.min_comm] using ComputableInPolyTime.binary_two_pow.comp hmin
  have hhalf : ComputableInPolyTime (fun x => d x / 2) enc encNat := by realize_ppt
  have _ : ComputableInPolyTime (fun x => d x / 2 - 2 ^ min (E x).bit (d x).size) enc encNat :=
    ComputableInPolyTime.binary_sub' hhalf hshift
  have _ : ComputableInPolyTime (fun x => (rotFwd x).getD (E x).bit [])
      enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) [] hrf hbit
  have _ : ComputableInPolyTime (fun x => (rotBwd x).getD (E x).bit [])
      enc encKeySwitchKeyResidues :=
    ComputableInPolyTime.listGetD_binary (encA := encKeySwitchKeyResidues) [] hrb hbit
  have _ : ComputableInPolyTime (fun x => (E x).stayPt.map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) := by realize_ppt
  have _ : ComputableInPolyTime (fun x => (E x).fwdPt.map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) := by realize_ppt
  have _ : ComputableInPolyTime (fun x => (E x).bwdPt.map fun c => (c % (q x : ℤ)).toNat)
      enc (encList encNat) := by realize_ppt
  realize_ppt [homBenesLayerResidues]

/-- `homBenesPermResidues` is computable in polynomial time with unary `d` and binary `q`, `b`,
`ℓ`, rotation key tables, encoded layer list, and ciphertext. -/
@[fun_prop]
theorem computableInPolyTime_homBenesPermResidues {α : Type} {enc : α ↪ List Bool}
    {d q b ℓ : α → ℕ} {rotFwd rotBwd : α → List (List (List ℕ × List ℕ))}
    {layers : α → List BenesEncodedLayerResidues} {ct : α → List ℕ × List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (hrf : ComputableInPolyTime rotFwd enc (encList encKeySwitchKeyResidues))
    (hrb : ComputableInPolyTime rotBwd enc (encList encKeySwitchKeyResidues))
    (hlayers : ComputableInPolyTime layers enc (encList encBenesEncodedLayerResidues))
    (hct : ComputableInPolyTime ct enc encCtResidues) :
    ComputableInPolyTime
      (fun x => homBenesPermResidues (d x) (q x) (b x) (ℓ x) (rotFwd x) (rotBwd x)
        (layers x) (ct x))
      enc encCtResidues := by
  let C (x : α) := (encNat (q x)).length + (encCtResidues (ct x)).length
  let L (x : α) := max (d x) (encCtResidues (ct x)).length
  let encK := encList encKeySwitchKeyResidues
  let encPar := encProd (encProd encUnary encNat) (encProd (encProd encNat encNat)
    (encProd encK encK))
  let step (par : (ℕ × ℕ) × ((ℕ × ℕ) × (List (List (List ℕ × List ℕ)) ×
      List (List (List ℕ × List ℕ))))) (acc : List ℕ × List ℕ) (E : BenesEncodedLayerResidues) :=
    match par with
    | ((d', q'), ((b', ℓ'), (rf', rb'))) =>
      homBenesLayerResidues d' q' b' ℓ' rf' rb' E acc
  have hL : PolyBounded (fun x => (enc x).length) L :=
    (hd.polyBounded_length.add hct.polyBounded_length).mono fun _ =>
      max_le (by simp [encUnary_apply]) (Nat.le_add_left _ _)
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => 6 * (L x * (2 * C x + 1)) + 1) := by
    growth_poly [hL, hq.polyBounded_length, hct.polyBounded_length, C]
  exact ComputableInPolyTime.foldlWith_inv
    (encP := encPar) (encB := encCtResidues) (encA := encBenesEncodedLayerResidues)
    (par := fun x => ((d x, q x), ((b x, ℓ x), (rotFwd x, rotBwd x))))
    (list := layers) (init := ct) (step := step)
    ((hd.prod hq).prod ((hb.prod hℓ).prod (hrf.prod hrb))) hlayers hct
    (computableInPolyTime_homBenesLayerResidues
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (fun x acc => acc.1.length ≤ L x ∧ acc.2.length ≤ L x ∧
      ∀ v ∈ acc.1 ++ acc.2, (encNat v).length ≤ C x)
    (fun x => by
      have h1 : (encList encNat (ct x).1).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      have h2 : (encList encNat (ct x).2).length ≤ (encCtResidues (ct x)).length := by
        enc_len [encCtResidues]
      refine ⟨((length_le_length_encList encNat _).trans h1).trans (le_max_right _ _),
        ((length_le_length_encList encNat _).trans h2).trans (le_max_right _ _),
        fun _ hv => (List.mem_append.mp hv).elim
          (fun h => (length_le_encList_of_mem encNat h).trans (h1.trans (Nat.le_add_left _ _)))
          (fun h => (length_le_encList_of_mem encNat h).trans (h2.trans (Nat.le_add_left _ _)))⟩)
    (fun x acc E _ _ => by
      have ⟨hl1, hl2, hbd⟩ :=
        homBenesLayerResidues_bounds (d := d x) (q := q x) (b := b x) (ℓ := ℓ x)
          (rotFwd x) (rotBwd x) E acc
      exact ⟨hl1.trans (le_max_left _ _), hl2.trans (le_max_left _ _), fun v hv =>
        (length_encNat_mono (hbd v hv).le).trans (Nat.le_add_right _ _)⟩)
    hsize
    (fun x acc ⟨hl1, hl2, hbd⟩ => by
      have h1 := length_encList_le_mul encNat hl1 fun _ hv => hbd _ (List.mem_append_left _ hv)
      have h2 := length_encList_le_mul encNat hl2 fun _ hv => hbd _ (List.mem_append_right _ hv)
      enc_len [encCtResidues])

/-! ### 4. Concrete Non-Degenerate, Boundary, and Separation Witnesses -/

private def witBenesNat (a b c e : ℕ) : Negacyclic (ZMod 17) (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witBenesInt (a b c e : ℤ) : Negacyclic ℤ (2 ^ 2) :=
  Negacyclic.ofCoeffs ![a, b, c, e]

private def witBenesRotFwd : Fin (2 - 1) → KeySwitchKey (2 ^ 2) 17 2 :=
  fun _ =>
    ⟨![⟨witBenesNat 1 2 0 3, witBenesNat 4 1 2 0⟩,
       ⟨witBenesNat 5 0 1 2, witBenesNat 3 6 0 1⟩]⟩

private def witBenesRotBwd : Fin (2 - 1) → KeySwitchKey (2 ^ 2) 17 2 :=
  fun _ =>
    ⟨![⟨witBenesNat 2 3 1 0, witBenesNat 6 2 0 4⟩,
       ⟨witBenesNat 1 4 2 3, witBenesNat 0 5 3 2⟩]⟩

private def witBenesLayer0 : BenesEncodedLayer 2 :=
  ⟨0, witBenesInt 1 (-2) 0 3, witBenesInt (-1) 1 2 0, witBenesInt 2 0 (-3) 1⟩

private def witBenesLayer1 : BenesEncodedLayer 2 :=
  ⟨0, witBenesInt 0 3 (-1) 2, witBenesInt 2 (-2) 1 1, witBenesInt (-1) 2 0 3⟩

private def witBenesCt : Ciphertext (2 ^ 2) 17 :=
  ⟨witBenesNat 3 5 7 11, witBenesNat 2 13 1 6⟩

-- Active non-degenerate `m = 2` (`d = 4, q = 17, b = 3, ℓ = 2`, 2-layer `enc`) witness pinning
-- exact computed outputs for both `homBenesLayerResidues` and `homBenesPermResidues`.
private example :
    let rf := List.ofFn fun i => kskResidues (witBenesRotFwd i)
    let rb := List.ofFn fun i => kskResidues (witBenesRotBwd i)
    let enc := [witBenesLayer0, witBenesLayer1]
    let rfLit := [[([1, 2, 0, 3], [4, 1, 2, 0]), ([5, 0, 1, 2], [3, 6, 0, 1])]]
    let rbLit := [[([2, 3, 1, 0], [6, 2, 0, 4]), ([1, 4, 2, 3], [0, 5, 3, 2])]]
    let e0Lit : BenesEncodedLayerResidues := ⟨0, [1, -2, 0, 3], [-1, 1, 2, 0], [2, 0, -3, 1]⟩
    let e1Lit : BenesEncodedLayerResidues := ⟨0, [0, 3, -1, 2], [2, -2, 1, 1], [-1, 2, 0, 3]⟩
    homBenesLayerResidues 4 17 3 2 rfLit rbLit e0Lit ([3, 5, 7, 11], [2, 13, 1, 6]) =
        ([2, 15, 5, 14], [14, 2, 2, 2]) ∧
      homBenesLayerResidues (2 ^ 2) 17 3 2 rf rb
          (benesEncodedLayerResidues witBenesLayer0) (ctResidues witBenesCt) =
        ctResidues (homBenesLayer 3 witBenesRotFwd witBenesRotBwd witBenesLayer0 witBenesCt) ∧
      homBenesPermResidues 4 17 3 2 rfLit rbLit [e0Lit, e1Lit] ([3, 5, 7, 11], [2, 13, 1, 6]) =
        ([14, 6, 14, 2], [0, 8, 13, 8]) ∧
      homBenesPermResidues (2 ^ 2) 17 3 2 rf rb (enc.map benesEncodedLayerResidues)
          (ctResidues witBenesCt) =
        ctResidues (homBenesPerm 3 witBenesRotFwd witBenesRotBwd enc witBenesCt) := by
  refine ⟨by decide +kernel,
    homBenesLayerResidues_eq 3 (by decide) witBenesRotFwd witBenesRotBwd witBenesLayer0 witBenesCt,
    by decide +kernel,
    homBenesPermResidues_eq 3 [witBenesLayer0, witBenesLayer1] (fun _ => by decide)
      witBenesRotFwd witBenesRotBwd witBenesCt⟩

-- Boundary agreements (`enc = []` at `q = 0`, and `q = 1`) and concrete `≠` separations at `q = 0`.
private example :
    let rf0 : Fin (2 - 1) → KeySwitchKey (2 ^ 2) 0 1 := fun _ => ⟨fun _ => 0⟩
    let ct0 : Ciphertext (2 ^ 2) 0 := 0
    let rf1 : Fin (2 - 1) → KeySwitchKey (2 ^ 2) 1 1 := fun _ => ⟨fun _ => 0⟩
    let ct1 : Ciphertext (2 ^ 2) 1 := 0
    homBenesPermResidues (2 ^ 2) 0 3 1
        (List.ofFn fun i => kskResidues (rf0 i))
        (List.ofFn fun i => kskResidues (rf0 i)) [] (ctResidues ct0) =
      ctResidues (homBenesPerm 3 rf0 rf0 [] ct0) ∧
    homBenesLayerResidues (2 ^ 2) 1 3 1
        (List.ofFn fun i => kskResidues (rf1 i))
        (List.ofFn fun i => kskResidues (rf1 i))
        (benesEncodedLayerResidues witBenesLayer0) (ctResidues ct1) =
      ctResidues (homBenesLayer 3 rf1 rf1 witBenesLayer0 ct1) ∧
    homBenesPermResidues (2 ^ 2) 1 3 1
        (List.ofFn fun i => kskResidues (rf1 i))
        (List.ofFn fun i => kskResidues (rf1 i))
        ([witBenesLayer0].map benesEncodedLayerResidues) (ctResidues ct1) =
      ctResidues (homBenesPerm 3 rf1 rf1 [witBenesLayer0] ct1) ∧
    homBenesLayerResidues (2 ^ 2) 0 3 1
        (List.ofFn fun i => kskResidues (rf0 i))
        (List.ofFn fun i => kskResidues (rf0 i))
        (benesEncodedLayerResidues witBenesLayer0) (ctResidues ct0) ≠
      ctResidues (homBenesLayer 3 rf0 rf0 witBenesLayer0 ct0) ∧
    homBenesPermResidues (2 ^ 2) 0 3 1
        (List.ofFn fun i => kskResidues (rf0 i))
        (List.ofFn fun i => kskResidues (rf0 i))
        ([witBenesLayer0].map benesEncodedLayerResidues) (ctResidues ct0) ≠
      ctResidues (homBenesPerm 3 rf0 rf0 [witBenesLayer0] ct0) := by
  intro rf0 ct0 rf1 ct1
  refine ⟨homBenesPermResidues_eq 3 [] (fun h => absurd rfl h) rf0 rf0 ct0,
    homBenesLayerResidues_eq 3 (by decide) rf1 rf1 witBenesLayer0 ct1,
    homBenesPermResidues_eq 3 [witBenesLayer0] (fun _ => by decide) rf1 rf1 ct1,
    fun h => by
      have hl := congrArg (fun p => p.1.length) h
      simp [homBenesLayerResidues, ctResidues, polyResidues] at hl,
    fun h => by
      have hl := congrArg (fun p => p.1.length) h
      simp [homBenesPermResidues, homBenesLayerResidues, ctResidues, polyResidues] at hl⟩

end Cslib.Crypto.RLWE.SlotBatching
