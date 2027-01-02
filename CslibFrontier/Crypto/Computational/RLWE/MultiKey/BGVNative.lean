/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.RLWE.BGV.LeveledNative
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGV
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.OpsNative
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldSnoc
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Native Residue Arithmetic for Multi-Key BGV Modulus Switching and Leveled Evaluation

Full-input native residue-list realizations, exact algebraic and 1-round decryption equivalences,
and uniform `@[fun_prop]` `ComputableInPolyTime` certificates for `n`-party multi-key
Brakerski–Gentry–Vaikuntanathan (BGV) modulus switching, leveled circuit and DAG evaluation, and
partial-decryption recovery over `Negacyclic (ZMod q) d`, reusing
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Native.lean`,
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/OpsNative.lean`,
`CslibFrontier/Crypto/Computational/RLWE/RNSArithmetic/Native.lean`, and
`CslibFrontier/Crypto/Computational/RLWE/BGV/LeveledNative.lean`:

1. **Modulus switching and multiply-and-switch** (`mkBGVModSwitchResidues`,
   `mkBGVMulModSwitchResidues`): maps `RLWE.bgvModSwitchPolyResidues` over every mask and the body
   of `MKCtResidues`, and composes it with `mkBGVMulResidues`.
2. **Leveled key bundles and total native evaluators** (`MKBGVLeveledKeysResidues`,
   `mkBGVLeveledKeysResidues`, `mkBGVEvalGateResidues`, `mkBGVEvalTraceResidues`,
   `mkBGVEvalCircuitResidues`, `mkBGVEvalCircuitDecryptResidues`): packs per-level moduli, gadget
   parameters, CRS vectors `aPrimes`, and multi-key relinearization keys into an `enc_structure`
   binary record, reuses `BGV.BGVLeveledGate`, `BGV.BGVCircuitResidues`, and
   `BGV.compileBGVCircuit`, evaluates arbitrary wire-sharing DAGs with fail-closed zero fallback
   `⟨(keys.rks.getD 0 []).map (fun _ => List.replicate d 0), List.replicate d 0⟩`, and performs
   1-round multi-key BGV decryption via `mkPartialsZip` and `mkBGVDecryptResidues`.
3. **Exact semantic equivalences and polynomial-time certificates**: proves exact agreement with
   `mkBGVModSwitch`, `bgvMul`, `mkBGVEvalCt`, `mkPartial`, `bgvDecrypt`, and (chaining to
   `mkBGVLeveledEval_correct_of_chain`) `BGV.Circuit.evalPlain`, together with uniform
   `@[fun_prop]` `ComputableInPolyTime` witnesses keeping **only** ring degree `d` unary
   (`encUnary`) while deriving party count `n` from `(keys.rks.getD 0 []).length` and list lengths.

## Scope

This module supplies native word-level execution, exact algebraic and decryption equivalences, and
uniform efficiency certificates for the deterministic multi-key BGV operations in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGV.lean`. All headline equivalences and
polynomial-time certificates are registered in `CslibFrontierResults.Entries.MultiKeyBGVNative`.

On `computableInPolyTime_mkBGVModSwitchResidues`, every input is binary (no degree parameter). On
the remaining five `ComputableInPolyTime` certificates, only the polynomial ring degree `d` uses
unary encoding `encUnary`. Party count `n` is derived from `(keys.rks.getD 0 []).length` and list
lengths, and plaintext modulus `t`, level moduli `qs`, gadget parameters `bs` and `ksLens`, CRS
vectors `aPrimes`, relinearization keys `rks`, signed integer secret-key shares `s_keys`, smudging
errors `e_sm`, ciphertexts, circuit records (`gates` and `outWire`), gate operands (`lhs`, `rhs`),
and level indices (`lvl`, `outLvl`) all use binary encodings (`encNat` / `encIntBin` / framed
lists).

For any gate with `tag ≥ 3`, `d = 0`, out-of-range `lvl` (`qLvl = 0`), or out-of-range `lvl + 1`
(`qHi = 0`) on tags `1` or `2`, `mkBGVEvalGateResidues` returns the zero ciphertext
`defaultCt := ⟨(keys.rks.getD 0 []).map (fun _ => List.replicate d 0), List.replicate d 0⟩`.
Out-of-range wire reads in `trace` and `circ.outWire` default to `defaultCt`, and out-of-range
level lookups default to `0` or `[]`. `mkBGVEvalCircuitDecryptResidues` reduces every party's
signed secret share modulo `keys.qs.getD outLvl 0`, and `mkPartialsZip` truncates to the shortest
of `(ctOut.masks, sMod, e_sm)`. Tree-compiled circuit agreement is established by
`mkBGVEvalCircuitResidues_compile_eq`, while arbitrary wire-sharing DAGs are covered by the three
standalone gate laws `mkBGVEvalGateResidues_add_eq`, `mkBGVEvalGateResidues_mulModSwitch_eq`, and
`mkBGVEvalGateResidues_modSwitch_eq`. No sampling claim, hardness assumption, NTT optimization,
smudging simulation realization, or cryptographic security claim is made.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMulModSwitchResidues`: native residue-list multi-key BGV
  modulus switching and multiply-relinearize-switch.
* `Cslib.Crypto.RLWE.MultiKey.MKBGVLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.encMKBGVLeveledKeysResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVLeveledKeysResidues`: per-level moduli, gadget parameters, CRS
  vectors, and multi-key relinearization keys with `enc_structure` encoding and canonical
  projection from `BGV.LeveledParams`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalGateResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalTraceResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCircuitDecryptResidues`: total native residue-list DAG and
  circuit evaluators with 1-round multi-key BGV decryption.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkBGVModSwitchResidues_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVMulModSwitchResidues_eq`: exact agreement with
  `mkBGVModSwitch` (under `d ≠ 0 → 2 < q' → 0 < q`) and
  `mkBGVModSwitch t q q' (bgvMul b a' rks ct₁ ct₂)` (under
  `d ≠ 0 → q' ≠ 1 → (n ≠ 0 ∨ 1 < d ∨ 2 < q') → 0 < q`), both with
  `d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q'`.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalGateResidues_add_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalGateResidues_mulModSwitch_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalGateResidues_modSwitch_eq`: exact per-gate algebraic
  agreement for tags `0`, `1`, and `2` on any wire-sharing DAG trace (holding unconditionally at
  `d = 0`, with `d ≠ 0 → ℓ ≤ L` or `d ≠ 0 → ℓ < L`).
* `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCircuitResidues_compile_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCircuitDecryptResidues_compile_eq`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVEvalCircuitDecryptResidues_compile_eq_plain`: exact algebraic,
  1-round decryption, and plaintext-recovery equivalences on compiled `BGV.Circuit`s (all
  redundant premises guarded on `d ≠ 0 →`).
* `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVModSwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVMulModSwitchResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVEvalGateResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVEvalTraceResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVEvalCircuitResidues`,
  `Cslib.Crypto.RLWE.MultiKey.computableInPolyTime_mkBGVEvalCircuitDecryptResidues`: unconditional
  uniform `@[fun_prop]` polynomial-time Turing machine certificates.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology – EUROCRYPT
  2012, Lecture Notes in Computer Science, vol. 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology – CRYPTO
  2018, Lecture Notes in Computer Science, vol. 10991, pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory,
  6(3), pp. 1–36, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Turing.MultiTapeTM

/-! ### 1. Native Modulus Switching, Key Tables, and Evaluators -/

/-- Native residue-list multi-key BGV modulus switching applying `RLWE.bgvModSwitchPolyResidues`
to every mask polynomial and the body (independent of ring degree `d`). -/
@[expose] def mkBGVModSwitchResidues (t q q' : ℕ) (ct : MKCtResidues) : MKCtResidues where
  masks := ct.masks.map (bgvModSwitchPolyResidues t q q')
  body := bgvModSwitchPolyResidues t q q' ct.body

/-- Native residue-list multi-key BGV multiplication, relinearization, and congruence-preserving
modulus switch, composing `mkBGVMulResidues` with `mkBGVModSwitchResidues`. -/
@[expose] def mkBGVMulModSwitchResidues (d t q q' b ℓ : ℕ) (a' : List (List ℕ))
    (rks : List MKRelinKeyResidues) (ct₁ ct₂ : MKCtResidues) : MKCtResidues :=
  mkBGVModSwitchResidues t q q' (mkBGVMulResidues d q b ℓ a' rks ct₁ ct₂)

/-- Native per-level moduli, gadget parameters, CRS vectors, and multi-key relinearization keys
for leveled `n`-party BGV evaluation across levels `0, …, L`. -/
@[ext] structure MKBGVLeveledKeysResidues where
  /-- Level moduli `q 0, …, q L`. -/
  qs : List ℕ
  /-- Base-`2^(b j)` gadget bit-widths `b 0, …, b L`. -/
  bs : List ℕ
  /-- Gadget decomposition lengths `ksLen 0, …, ksLen L`. -/
  ksLens : List ℕ
  /-- Public CRS vectors `a' j` at each level `0, …, L`. -/
  aPrimes : List (List (List ℕ))
  /-- Per-party multi-key relinearization keys `rks j` at each level `0, …, L`. -/
  rks : List (List MKRelinKeyResidues)

/-- Framed binary encoding for `MKBGVLeveledKeysResidues`. -/
enc_structure encMKBGVLeveledKeysResidues : MKBGVLeveledKeysResidues where
  qs : (encList encNat), bs : (encList encNat), ksLens : (encList encNat),
  aPrimes : (encList encPolyVecResidues),
  rks : (encList (encList encMKRelinKeyResidues))

/-- Canonical residue-list projection of `BGV.LeveledParams`, CRS vectors `a'`, and per-level
`n`-party relinearization keys `rks` across levels `0, …, L`. -/
@[expose] def mkBGVLeveledKeysResidues {n d t L : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j)) : MKBGVLeveledKeysResidues where
  qs := List.ofFn fun j : Fin (L + 1) => P.q j.val
  bs := List.ofFn fun j : Fin (L + 1) => P.b j.val
  ksLens := List.ofFn fun j : Fin (L + 1) => P.ksLen j.val
  aPrimes := List.ofFn fun j : Fin (L + 1) => polyVecResidues fun m => (a' j.val m).coeffs
  rks := List.ofFn fun j : Fin (L + 1) =>
    List.ofFn fun i : Fin n => mkRelinKeyResidues (rks j.val i)

/-- Evaluate one `BGV.BGVLeveledGate` against the current multi-key ciphertext `trace`, deriving
the fallback party count from `(keys.rks.getD 0 []).length`. Fails closed to the zero ciphertext
`⟨(keys.rks.getD 0 []).map (fun _ => List.replicate d 0), List.replicate d 0⟩` when `d = 0`,
`keys.qs.getD g.lvl 0 = 0`, `g.tag ≥ 3`, or `keys.qs.getD (g.lvl + 1) 0 = 0` on level-dropping
gates `g.tag ∈ {1, 2}`. Out-of-range wire reads default to the same zero ciphertext. -/
@[expose] def mkBGVEvalGateResidues (d t : ℕ) (keys : MKBGVLeveledKeysResidues)
    (trace : List MKCtResidues) (g : BGV.BGVLeveledGate) : MKCtResidues :=
  let z : MKCtResidues :=
    ⟨(keys.rks.getD 0 []).map (fun _ => List.replicate d 0), List.replicate d 0⟩
  let qLvl := keys.qs.getD g.lvl 0
  if d = 0 ∨ qLvl = 0 then z
  else
    let c₁ := trace.getD g.lhs z
    match g.tag with
    | 0 => mkAddResidues qLvl c₁ (trace.getD g.rhs z)
    | 1 =>
      let qHi := keys.qs.getD (g.lvl + 1) 0
      if qHi = 0 then z
      else mkBGVMulModSwitchResidues d t qHi qLvl
        (keys.bs.getD (g.lvl + 1) 0) (keys.ksLens.getD (g.lvl + 1) 0)
        (keys.aPrimes.getD (g.lvl + 1) []) (keys.rks.getD (g.lvl + 1) [])
        c₁ (trace.getD g.rhs z)
    | 2 =>
      let qHi := keys.qs.getD (g.lvl + 1) 0
      if qHi = 0 then z
      else mkBGVModSwitchResidues t qHi qLvl c₁
    | _ => z

/-- Evaluate a list of `BGV.BGVLeveledGate`s sequentially starting from `inputs`, appending each
gate's output multi-key ciphertext residue record to the trace. -/
@[expose] def mkBGVEvalTraceResidues (d t : ℕ) (keys : MKBGVLeveledKeysResidues)
    (gates : List BGV.BGVLeveledGate) (inputs : List MKCtResidues) : List MKCtResidues :=
  gates.foldl (fun acc g => acc ++ [mkBGVEvalGateResidues d t keys acc g]) inputs

/-- Evaluate a leveled multi-key BGV circuit record and read wire `circ.outWire` (defaulting to
the zero ciphertext derived from `(keys.rks.getD 0 []).length` when out of range). -/
@[expose] def mkBGVEvalCircuitResidues (d t : ℕ) (keys : MKBGVLeveledKeysResidues)
    (circ : BGV.BGVCircuitResidues) (inputs : List MKCtResidues) : MKCtResidues :=
  (mkBGVEvalTraceResidues d t keys circ.gates inputs).getD circ.outWire
    ⟨(keys.rks.getD 0 []).map (fun _ => List.replicate d 0), List.replicate d 0⟩

/-- Evaluate a leveled multi-key BGV circuit record and perform 1-round partial decryption at level
`outLvl`, reducing every party's signed secret share modulo `keys.qs.getD outLvl 0`, running
`mkPartialsZip`, and combining with `mkBGVDecryptResidues`. -/
@[expose] def mkBGVEvalCircuitDecryptResidues (d t : ℕ) (keys : MKBGVLeveledKeysResidues)
    (circ : BGV.BGVCircuitResidues) (inputs : List MKCtResidues)
    (s_keys : List (List ℤ)) (e_sm : List (List ℤ)) (outLvl : ℕ) : List ℕ :=
  let qOut := keys.qs.getD outLvl 0
  let ctOut := mkBGVEvalCircuitResidues d t keys circ inputs
  let sMod := s_keys.map fun sk => sk.map fun c => (c % (qOut : ℤ)).toNat
  mkBGVDecryptResidues d t qOut ctOut (mkPartialsZip d qOut t ctOut sMod e_sm)

/-! ### 2. Exact Algebraic and Decryption Equivalences -/

/-- Exact agreement between `mkBGVModSwitchResidues` and `mkBGVModSwitch` under
`d ≠ 0 → 2 < q' → 0 < q` and `d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q'` (holding unconditionally
when `d = 0` or `q' = 1`, at `q = 0` when `q' ≤ 2`, and at `q' = 0` when `t ∈ {1, 2}` or
`q ≤ 2`). -/
theorem mkBGVModSwitchResidues_eq {n d t q q' : ℕ}
    (hq : d ≠ 0 → 2 < q' → 0 < q) (hq' : d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q')
    (ct : MKCiphertext n d q) :
    mkBGVModSwitchResidues t q q' (mkCtResidues ct) =
      mkCtResidues (mkBGVModSwitch t q q' ct) :=
  MKCtResidues.ext (by
    simpa [mkBGVModSwitchResidues, mkCtResidues, mkBGVModSwitch, polyVecResidues,
      Function.comp_def] using
      congrArg List.ofFn <| funext fun i => bgvModSwitchPolyResidues_eq hq hq'
        (ct.masks i))
    (bgvModSwitchPolyResidues_eq hq hq' ct.body)

/-- Exact agreement between `mkBGVMulModSwitchResidues` and
`mkBGVModSwitch t q q' (bgvMul b a' rks ct₁ ct₂)` under
`d ≠ 0 → q' ≠ 1 → (n ≠ 0 ∨ 1 < d ∨ 2 < q') → 0 < q` and `d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q'`
(holding unconditionally when `d = 0` or `q' = 1`, at `q = 0` when `n = 0`, `d = 1`, and
`q' ≤ 2`, and at `q' = 0` when `t ∈ {1, 2}` or `q ≤ 2`). -/
theorem mkBGVMulModSwitchResidues_eq {n d t q q' b ℓ : ℕ}
    (hq : d ≠ 0 → q' ≠ 1 → (n ≠ 0 ∨ 1 < d ∨ 2 < q') → 0 < q)
    (hq' : d ≠ 0 → t ≠ 1 → t ≠ 2 → 2 < q → 0 < q')
    (a' : Fin ℓ → Negacyclic (ZMod q) d) (rks : Fin n → MKRelinKey d q ℓ)
    (ct₁ ct₂ : MKCiphertext n d q) :
    mkBGVMulModSwitchResidues d t q q' b ℓ
        (polyVecResidues fun m => (a' m).coeffs)
        (List.ofFn fun i => mkRelinKeyResidues (rks i))
        (mkCtResidues ct₁) (mkCtResidues ct₂) =
      mkCtResidues (mkBGVModSwitch t q q' (bgvMul b a' rks ct₁ ct₂)) := by
  by_cases h1 : q' = 1
  · subst h1
    let res := mkBGVMulResidues d q b ℓ (polyVecResidues fun m => (a' m).coeffs)
      (List.ofFn fun i => mkRelinKeyResidues (rks i)) (mkCtResidues ct₁) (mkCtResidues ct₂)
    obtain ⟨hlen, hm, hb⟩ := mkBGVMulResidues_lengths (b := b) a' rks ct₁ ct₂
    have hmap (l : List ℕ) : bgvModSwitchPolyResidues t q 1 l = List.replicate l.length 0 :=
      List.ext_getElem (by simp [bgvModSwitchPolyResidues]) fun _ _ _ => by
        simp [bgvModSwitchPolyResidues, bgvModSwitchResidue]
    change mkBGVModSwitchResidues t q 1 res = _
    refine MKCtResidues.ext ?_ ?_
    · refine List.ext_getElem (by
        rw [mkBGVModSwitchResidues, List.length_map, mkCtResidues, polyVecResidues,
          List.length_ofFn]
        exact hlen) fun i hi _ => ?_
      have hi' : i < res.masks.length := by simpa [mkBGVModSwitchResidues] using hi
      have hmi : res.masks[i].length = d := hm _ (List.getElem_mem hi')
      simp only [mkBGVModSwitchResidues, List.getElem_map, hmap, hmi, mkCtResidues,
        polyVecResidues, polyResidues, Subsingleton.elim _ (0 : ZMod 1), ZMod.val_zero,
        List.ofFn_const, List.getElem_replicate]
    · simp only [mkBGVModSwitchResidues, hmap, show res.body.length = d from hb, mkCtResidues,
        polyResidues, Subsingleton.elim _ (0 : ZMod 1), ZMod.val_zero, List.ofFn_const]
  · rw [mkBGVMulModSwitchResidues,
      mkBGVMulResidues_eq (fun hd hnd => hq hd h1 (hnd.imp id Or.inl)),
      mkBGVModSwitchResidues_eq (fun hd hq'2 => hq hd h1 (Or.inr (Or.inr hq'2))) hq']

private theorem mkBGVLeveledKeysResidues_rks_zero_map {n d t L : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j)) :
    ((mkBGVLeveledKeysResidues P a' rks).rks.getD 0 []).map (fun _ => List.replicate d 0) =
      List.replicate n (List.replicate d 0) := by
  rw [mkBGVLeveledKeysResidues]
  dsimp only
  rw [List.getD_ofFn_of_lt _ (Nat.zero_lt_succ L) [], List.map_ofFn]
  exact List.ofFn_const _ _

/-- Exact per-gate algebraic agreement for addition gates (`tag = 0`) on any wire-sharing DAG trace
(holding unconditionally at `d = 0`). -/
theorem mkBGVEvalGateResidues_add_eq {n d t L ℓ : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (tr : List MKCtResidues) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ ≤ L)
    (ct₁ ct₂ : MKCiphertext n d (P.q ℓ))
    (h₁ : d ≠ 0 →
      tr.getD w₁ ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ = mkCtResidues ct₁)
    (h₂ : d ≠ 0 →
      tr.getD w₂ ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ = mkCtResidues ct₂) :
    mkBGVEvalGateResidues d t (mkBGVLeveledKeysResidues P a' rks) tr ⟨0, ℓ, w₁, w₂⟩ =
      mkCtResidues (ct₁.add ct₂) := by
  rw [mkBGVEvalGateResidues, mkBGVLeveledKeysResidues_rks_zero_map]
  by_cases hd : d = 0
  · subst hd
    simp [mkCtResidues, polyVecResidues, polyResidues, List.ofFn_const]
  · have hq : (mkBGVLeveledKeysResidues P a' rks).qs.getD ℓ 0 = P.q ℓ :=
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd)) 0
    simp only [hq, hd, P.q_ne_zero (hℓ hd), or_self, ↓reduceIte, h₁ hd, h₂ hd]
    exact mkAddResidues_eq (fun _ => P.hq_pos ℓ (hℓ hd)) ct₁ ct₂

/-- Exact per-gate algebraic agreement for relinearized multiply-and-switch gates (`tag = 1`) on
any wire-sharing DAG trace (holding unconditionally at `d = 0`). -/
theorem mkBGVEvalGateResidues_mulModSwitch_eq {n d t L ℓ : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (tr : List MKCtResidues) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ < L)
    (ct₁ ct₂ : MKCiphertext n d (P.q (ℓ + 1)))
    (h₁ : d ≠ 0 →
      tr.getD w₁ ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ = mkCtResidues ct₁)
    (h₂ : d ≠ 0 →
      tr.getD w₂ ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ = mkCtResidues ct₂) :
    mkBGVEvalGateResidues d t (mkBGVLeveledKeysResidues P a' rks) tr ⟨1, ℓ, w₁, w₂⟩ =
      mkCtResidues (mkBGVModSwitch t (P.q (ℓ + 1)) (P.q ℓ)
        (bgvMul (P.b (ℓ + 1)) (a' (ℓ + 1)) (rks (ℓ + 1)) ct₁ ct₂)) := by
  rw [mkBGVEvalGateResidues, mkBGVLeveledKeysResidues_rks_zero_map]
  by_cases hd : d = 0
  · subst hd
    simp [mkCtResidues, polyVecResidues, polyResidues, List.ofFn_const]
  · simp only [mkBGVLeveledKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd).le),
      List.getD_ofFn_of_lt _ (Nat.succ_lt_succ (hℓ hd)), hd, P.q_ne_zero (hℓ hd).le,
      P.q_ne_zero (hℓ hd), or_self, ↓reduceIte, h₁ hd, h₂ hd]
    exact mkBGVMulModSwitchResidues_eq (t := t) (b := P.b (ℓ + 1))
      (fun _ _ _ => P.hq_pos (ℓ + 1) (hℓ hd)) (fun _ _ _ _ => P.hq_pos ℓ (hℓ hd).le)
      (a' (ℓ + 1)) (rks (ℓ + 1)) ct₁ ct₂

/-- Exact per-gate algebraic agreement for standalone modulus-switch gates (`tag = 2`) on any
wire-sharing DAG trace and arbitrary second operand `w₂` (holding unconditionally at `d = 0`). -/
theorem mkBGVEvalGateResidues_modSwitch_eq {n d t L ℓ : ℕ} (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (tr : List MKCtResidues) (w₁ w₂ : ℕ) (hℓ : d ≠ 0 → ℓ < L)
    (ct₁ : MKCiphertext n d (P.q (ℓ + 1)))
    (h₁ : d ≠ 0 →
      tr.getD w₁ ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ = mkCtResidues ct₁) :
    mkBGVEvalGateResidues d t (mkBGVLeveledKeysResidues P a' rks) tr ⟨2, ℓ, w₁, w₂⟩ =
      mkCtResidues (mkBGVModSwitch t (P.q (ℓ + 1)) (P.q ℓ) ct₁) := by
  rw [mkBGVEvalGateResidues, mkBGVLeveledKeysResidues_rks_zero_map]
  by_cases hd : d = 0
  · subst hd
    simp [mkCtResidues, polyVecResidues, polyResidues, List.ofFn_const]
  · simp only [mkBGVLeveledKeysResidues,
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le (hℓ hd).le),
      List.getD_ofFn_of_lt _ (Nat.succ_lt_succ (hℓ hd)), hd, P.q_ne_zero (hℓ hd).le,
      P.q_ne_zero (hℓ hd), or_self, ↓reduceIte, h₁ hd]
    exact mkBGVModSwitchResidues_eq (t := t)
      (fun _ _ => P.hq_pos (ℓ + 1) (hℓ hd)) (fun _ _ _ _ => P.hq_pos ℓ (hℓ hd).le) ct₁

private theorem mkCompileBGVCircuitGo_sound {n d t L nIn : ℕ}
    (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (cts : ℕ → MKCiphertext n d (P.q L)) (acc : List BGV.BGVLeveledGate)
    {ℓ : ℕ} (c : BGV.Circuit d t L ℓ) (hIn : c.AllInputsLt nIn) :
    let inputs := List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val)
    let r := BGV.compileBGVCircuitGo nIn acc c
    let tr := mkBGVEvalTraceResidues d t (mkBGVLeveledKeysResidues P a' rks) r.1 inputs
    (∃ ext, r.1 = acc ++ ext) ∧ ℓ ≤ L ∧ r.2 < tr.length ∧
      tr.getD r.2 ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩ =
        mkCtResidues (mkBGVEvalCt P a' rks cts c) := by
  let inputs := List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val)
  let keys := mkBGVLeveledKeysResidues P a' rks
  let z : MKCtResidues := ⟨List.replicate n (List.replicate d 0), List.replicate d 0⟩
  let tr gs := mkBGVEvalTraceResidues d t keys gs inputs
  have htr_len gs : (tr gs).length = nIn + gs.length := by
    simp [tr, inputs, mkBGVEvalTraceResidues, Cslib.ForMathlib.List.length_foldl_snoc]
  have hsnoc gs g : nIn + gs.length < (tr (gs ++ [g])).length ∧ (tr (gs ++ [g])).getD
      (nIn + gs.length) z = mkBGVEvalGateResidues d t keys (tr gs) g :=
    ⟨by simp [htr_len],
      htr_len gs ▸ by simp [tr, mkBGVEvalTraceResidues, List.foldl_append]⟩
  have hkeep {g₁ g₂ w v} : (∃ e, g₂ = g₁ ++ e) → w < (tr g₁).length →
      (tr g₁).getD w z = v → (tr g₂).getD w z = v := fun ⟨e, h⟩ hw hv =>
    h ▸ (List.foldl_append ▸ Cslib.ForMathlib.List.getD_foldl_snoc_lt e _ hw z).trans hv
  have happ {a b c : List BGV.BGVLeveledGate} {d} (h : a = b ++ c) : a ++ d = b ++ (c ++ d) :=
    h ▸ List.append_assoc _ _ _
  induction c generalizing acc with
  | input idx => exact ⟨⟨[], by simp [BGV.compileBGVCircuitGo]⟩, le_rfl,
      (htr_len acc).symm ▸ Nat.lt_of_lt_of_le hIn (Nat.le_add_right nIn acc.length),
      (Cslib.ForMathlib.List.getD_foldl_snoc_lt acc inputs (List.length_ofFn ▸ hIn) z).trans
        (List.getD_ofFn_of_lt _ hIn z)⟩
  | @add ℓ c₁ c₂ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, hℓ, w₁, v₁⟩ := ih₁ acc hIn.1
    obtain ⟨⟨e₂, p₂⟩, _, _, v₂⟩ := ih₂ (BGV.compileBGVCircuitGo nIn acc c₁).1 hIn.2
    exact ⟨⟨_, happ (p₂.trans (happ p₁))⟩, hℓ, (hsnoc _ _).1, (hsnoc _ _).2.trans
      (mkBGVEvalGateResidues_add_eq P a' rks _ _ _ (fun _ => hℓ) _ _
        (fun _ => hkeep ⟨e₂, p₂⟩ w₁ v₁) (fun _ => v₂))⟩
  | @mulModSwitch ℓ hℓ c₁ c₂ ih₁ ih₂ =>
    obtain ⟨⟨_, p₁⟩, _, w₁, v₁⟩ := ih₁ acc hIn.1
    obtain ⟨⟨e₂, p₂⟩, _, _, v₂⟩ := ih₂ (BGV.compileBGVCircuitGo nIn acc c₁).1 hIn.2
    exact ⟨⟨_, happ (p₂.trans (happ p₁))⟩, hℓ.le, (hsnoc _ _).1, (hsnoc _ _).2.trans
      (mkBGVEvalGateResidues_mulModSwitch_eq P a' rks _ _ _ (fun _ => hℓ) _ _
        (fun _ => hkeep ⟨e₂, p₂⟩ w₁ v₁) (fun _ => v₂))⟩
  | @modSwitch ℓ hℓ c₁ ih =>
    obtain ⟨⟨_, p₁⟩, _, _, v₁⟩ := ih acc hIn
    exact ⟨⟨_, happ p₁⟩, hℓ.le, (hsnoc _ _).1, (hsnoc _ _).2.trans
      (mkBGVEvalGateResidues_modSwitch_eq P a' rks _ _ _ (fun _ => hℓ) _ (fun _ => v₁))⟩

/-- Evaluating the compiled post-order circuit of `c : BGV.Circuit d t L ℓ` on the canonical
multi-key residue inputs yields `mkCtResidues (mkBGVEvalCt P a' rks cts c)` (holding
unconditionally at `d = 0`). -/
theorem mkBGVEvalCircuitResidues_compile_eq {n d t L ℓ nIn : ℕ}
    (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (cts : ℕ → MKCiphertext n d (P.q L)) (c : BGV.Circuit d t L ℓ)
    (hIn : d ≠ 0 → c.AllInputsLt nIn) :
    mkBGVEvalCircuitResidues d t (mkBGVLeveledKeysResidues P a' rks)
        (BGV.compileBGVCircuit nIn c)
        (List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val)) =
      mkCtResidues (mkBGVEvalCt P a' rks cts c) := by
  by_cases hd : d = 0
  · subst hd
    let z : MKCtResidues := ⟨List.replicate n [], []⟩
    have hz : ∀ x ∈ mkBGVEvalTraceResidues 0 t (mkBGVLeveledKeysResidues P a' rks)
        (BGV.compileBGVCircuit nIn c).gates
        (List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val)), x = z :=
      List.foldlRecOn (l := (BGV.compileBGVCircuit nIn c).gates)
        (op := fun a g => a ++ [mkBGVEvalGateResidues 0 t (mkBGVLeveledKeysResidues P a' rks) a g])
        (motive := fun l => ∀ x ∈ l, x = z)
        (fun _ hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
          simp [z, mkCtResidues, polyVecResidues, polyResidues, List.ofFn_const])
        (fun _ ih _ _ x hx => (List.mem_append.mp hx).elim (ih x) fun h =>
          List.mem_singleton.mp h ▸ by
            rw [mkBGVEvalGateResidues, mkBGVLeveledKeysResidues_rks_zero_map]
            simp [z])
    have hout := (List.getD_mem_or _ (BGV.compileBGVCircuit nIn c).outWire z).elim (hz _) id
    rw [mkBGVEvalCircuitResidues, mkBGVLeveledKeysResidues_rks_zero_map]
    simpa [z, mkCtResidues, polyVecResidues, polyResidues, List.ofFn_const] using hout
  · obtain ⟨_, _, _, h⟩ := mkCompileBGVCircuitGo_sound P a' rks cts [] c (hIn hd)
    dsimp only [mkBGVEvalCircuitResidues, BGV.compileBGVCircuit]
    rw [mkBGVLeveledKeysResidues_rks_zero_map]
    exact h

/-- Evaluating and 1-round decrypting the compiled circuit of `c : BGV.Circuit d t L ℓ` at level
`ℓ` yields `polyResidues (bgvDecrypt t ctOut (fun i => mkPartial t ctOut i (castPoly (s i))
(e_sm i))).coeffs` (holding unconditionally at `d = 0`). -/
theorem mkBGVEvalCircuitDecryptResidues_compile_eq {n d t L ℓ nIn : ℕ}
    (P : BGV.LeveledParams d t L)
    (a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (cts : ℕ → MKCiphertext n d (P.q L))
    (s : Fin n → Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (c : BGV.Circuit d t L ℓ) (hIn : d ≠ 0 → c.AllInputsLt nIn) :
    mkBGVEvalCircuitDecryptResidues d t (mkBGVLeveledKeysResidues P a' rks)
        (BGV.compileBGVCircuit nIn c)
        (List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val))
        (List.ofFn fun i : Fin n => List.ofFn (s i).coeffs)
        (List.ofFn fun i : Fin n => List.ofFn (e_sm i).coeffs) ℓ =
      let ctOut := mkBGVEvalCt P a' rks cts c
      polyResidues (bgvDecrypt t ctOut fun i =>
        mkPartial t ctOut i (castPoly (q := P.q ℓ) (s i)) (e_sm i)).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [mkBGVEvalCircuitDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues, ThresholdFHE.combineResidues, subResidues, padResidues, polyResidues]
  · have hℓ : ℓ ≤ L := (mkCompileBGVCircuitGo_sound P a' rks cts [] c (hIn hd)).2.1
    have hq : (mkBGVLeveledKeysResidues P a' rks).qs.getD ℓ 0 = P.q ℓ :=
      List.getD_ofFn_of_lt _ (Nat.lt_succ_of_le hℓ) 0
    have hsMod : (List.ofFn fun i : Fin n => List.ofFn (s i).coeffs).map
          (fun sk => sk.map fun x => (x % (P.q ℓ : ℤ)).toNat) =
        polyVecResidues fun i => (castPoly (q := P.q ℓ) (s i)).coeffs := by
      rw [List.map_ofFn, polyVecResidues]
      exact congrArg List.ofFn <| funext fun i =>
        intResidues_castPoly (fun _ => P.hq_pos ℓ hℓ) (s i)
    dsimp only [mkBGVEvalCircuitDecryptResidues]
    rw [hq, hsMod, mkBGVEvalCircuitResidues_compile_eq P a' rks cts c hIn,
      mkPartialsZip_eq t (fun _ _ _ => P.hq_pos ℓ hℓ),
      mkBGVDecryptResidues_eq (fun _ _ _ => P.hq_pos ℓ hℓ)]

/-- Evaluating and 1-round decrypting a compiled depth-`L` leveled multi-key BGV circuit
`c : BGV.Circuit d t L 0` recovers `polyResidues (c.evalPlain inputs).coeffs`, chaining directly to
`mkBGVLeveledEval_correct_of_chain` (all redundant premises guarded on `d ≠ 0 →`). -/
theorem mkBGVEvalCircuitDecryptResidues_compile_eq_plain
    {n d t L B_r B_b B_d B_f A B_sm nIn : ℕ}
    (P : BGV.LeveledParams d t L) {B : ℝ}
    (a a' : ∀ j, Fin (P.ksLen j) → Negacyclic (ZMod (P.q j)) d)
    (s r : Fin n → Negacyclic ℤ d) (hs : d ≠ 0 → ∀ i p, |(s i).coeffs p| ≤ P.secretBd)
    (rks : ∀ j, Fin n → MKRelinKey d (P.q j) (P.ksLen j))
    (eb ed ef : ∀ j, Fin n → Fin (P.ksLen j) → Negacyclic ℤ d)
    (hrk : d ≠ 0 → ValidMKRelinKeys P B_r B_b B_d B_f a a' s r rks eb ed ef)
    (inputs : ℕ → Negacyclic (ZMod t) d) (cts : ℕ → MKCiphertext n d (P.q L))
    (hfresh : d ≠ 0 → ValidMKFreshInputs P s inputs cts)
    (hchain : d ≠ 0 → mkBGVSatisfiesChain n P B_r B_b B_d B_f A B)
    (e_sm : Fin n → Negacyclic ℤ d) (hsm : d ≠ 0 → ∀ i p, |(e_sm i).coeffs p| ≤ B_sm)
    (hdec : d ≠ 0 → 2 * ((A : ℝ) * B + (t : ℝ) * (n : ℝ) * (B_sm : ℝ)) < (P.q 0 : ℝ))
    (c : BGV.Circuit d t L 0) (hA : d ≠ 0 → c.maxAddFactor ≤ A)
    (hIn : d ≠ 0 → c.AllInputsLt nIn) :
    mkBGVEvalCircuitDecryptResidues d t (mkBGVLeveledKeysResidues P a' rks)
        (BGV.compileBGVCircuit nIn c)
        (List.ofFn fun i : Fin nIn => mkCtResidues (cts i.val))
        (List.ofFn fun i : Fin n => List.ofFn (s i).coeffs)
        (List.ofFn fun i : Fin n => List.ofFn (e_sm i).coeffs) 0 =
      polyResidues (c.evalPlain inputs).coeffs := by
  by_cases hd : d = 0
  · subst hd
    simp [mkBGVEvalCircuitDecryptResidues, mkBGVDecryptResidues, ThresholdFHE.bgvDecryptResidues,
      BGV.bgvDecryptResidues, ThresholdFHE.combineResidues, subResidues, padResidues, polyResidues]
  · rw [mkBGVEvalCircuitDecryptResidues_compile_eq P a' rks cts s e_sm c hIn]
    dsimp only
    rw [mkBGVLeveledEval_correct_of_chain P a a' s r (hs hd) rks eb ed ef (hrk hd)
        inputs cts (hfresh hd) (hchain hd) e_sm (hsm hd) (hdec hd) c (hA hd)]

/-! ### 3. Uniform `@[fun_prop]` Polynomial-Time Certificates -/

private theorem mkBGVEvalGateResidues_inv {d t K M : ℕ} (hd : d ≤ M)
    (keys : MKBGVLeveledKeysResidues) (hrks : ∀ r ∈ keys.rks, r.length ≤ K)
    (tr : List MKCtResidues) (g : BGV.BGVLeveledGate)
    (htr : ∀ c ∈ tr, c.masks.length ≤ K ∧ (∀ m ∈ c.masks, m.length ≤ M) ∧ c.body.length ≤ M) :
    let o := mkBGVEvalGateResidues d t keys tr g
    o.masks.length ≤ K ∧ (∀ m ∈ o.masks, m.length ≤ M ∧ ∀ r ∈ m, r < max 1 (keys.qs.getD g.lvl 0)) ∧
      o.body.length ≤ M ∧ (∀ r ∈ o.body, r < max 1 (keys.qs.getD g.lvl 0)) := by
  let z : MKCtResidues := ⟨(keys.rks.getD 0 []).map (fun _ => .replicate d 0), .replicate d 0⟩
  have hrk j := (keys.rks.getD_mem_or j []).elim (hrks _) (congrArg List.length · ▸ Nat.zero_le _)
  have hz : z.masks.length ≤ K ∧ (∀ m ∈ z.masks, m.length ≤ M ∧ ∀ r ∈ m,
      r < max 1 (keys.qs.getD g.lvl 0)) ∧ z.body.length ≤ M ∧
      ∀ r ∈ z.body, r < max 1 (keys.qs.getD g.lvl 0) := ⟨by simpa [z] using hrk 0, fun _ hm =>
      (List.mem_map.mp hm).elim fun _ ⟨_, e⟩ => e ▸ by simp [hd], by simp [z, hd],
      fun _ hr => by simp [List.eq_of_mem_replicate hr]⟩
  have hc1 := (List.getD_mem_or tr g.lhs z).elim (htr _) fun h =>
    h.symm ▸ ⟨hz.1, fun m hm => (hz.2.1 m hm).1, by simp [z, hd]⟩
  rcases g with ⟨_ | _ | _ | _, lvl, lhs, rhs⟩ <;> simp only [mkBGVEvalGateResidues] <;>
    split_ifs with h0 <;> try exact hz
  all_goals rw [Nat.max_eq_right (Nat.pos_of_ne_zero (not_or.mp h0).2)]
  · exact mkAddResidues_bounds (not_or.mp h0).2 hc1.1 hc1.2.1 hc1.2.2
  · obtain ⟨hl, hm, hb⟩ := mkRelinResidues_lengths (d := d) (qct := _)
    exact ⟨(List.length_map _).trans_le (hl.trans_le (hrk (lvl + 1))), fun _ h =>
      (List.mem_map.mp h).elim fun _ ⟨h', e⟩ => e ▸ bgvModSwitchPolyResidues_bounds
        (not_or.mp h0).2 ((hm _ h').trans_le hd), bgvModSwitchPolyResidues_bounds (not_or.mp h0).2
        (hb.trans_le hd)⟩
  · exact ⟨by simpa [mkBGVModSwitchResidues, z] using hc1.1, fun _ h => (List.mem_map.mp h).elim
      fun _ ⟨h', e⟩ => e ▸ bgvModSwitchPolyResidues_bounds (not_or.mp h0).2 (hc1.2.1 _ h'),
      bgvModSwitchPolyResidues_bounds (not_or.mp h0).2 hc1.2.2⟩

/-- `mkBGVModSwitchResidues` is computable in uniform polynomial time with all inputs binary (no
degree or party-count parameter). -/
@[fun_prop]
theorem computableInPolyTime_mkBGVModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {t q q' : α → ℕ} {ct : α → MKCtResidues}
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hct : ComputableInPolyTime ct enc encMKCtResidues) :
    ComputableInPolyTime (fun x => mkBGVModSwitchResidues (t x) (q x) (q' x) (ct x))
      enc encMKCtResidues := by
  realize_ppt [mkBGVModSwitchResidues]

/-- `mkBGVMulModSwitchResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `q`, `q'`, `b`, `ℓ`, `a'`, `rks`, `ct₁`, and `ct₂`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVMulModSwitchResidues {α : Type} {enc : α ↪ List Bool}
    {d t q q' b ℓ : α → ℕ} {a' : α → List (List ℕ)}
    {rks : α → List MKRelinKeyResidues} {ct₁ ct₂ : α → MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hq : ComputableInPolyTime q enc encNat)
    (hq' : ComputableInPolyTime q' enc encNat)
    (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encNat)
    (ha' : ComputableInPolyTime a' enc encPolyVecResidues)
    (hrks : ComputableInPolyTime rks enc (encList encMKRelinKeyResidues))
    (h₁ : ComputableInPolyTime ct₁ enc encMKCtResidues)
    (h₂ : ComputableInPolyTime ct₂ enc encMKCtResidues) :
    ComputableInPolyTime
      (fun x => mkBGVMulModSwitchResidues (d x) (t x) (q x) (q' x) (b x) (ℓ x)
        (a' x) (rks x) (ct₁ x) (ct₂ x))
      enc encMKCtResidues := by
  realize_ppt [mkBGVMulModSwitchResidues]

/-- `mkBGVEvalGateResidues` is computable in uniform polynomial time with unary `d` and binary `t`,
`keys`, `trace`, and `g` (deriving party count from `(keys.rks.getD 0 []).length`). -/
@[fun_prop]
theorem computableInPolyTime_mkBGVEvalGateResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → MKBGVLeveledKeysResidues}
    {trace : α → List MKCtResidues} {g : α → BGV.BGVLeveledGate}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encMKBGVLeveledKeysResidues)
    (htrace : ComputableInPolyTime trace enc (encList encMKCtResidues))
    (hg : ComputableInPolyTime g enc BGV.encBGVLeveledGate) :
    ComputableInPolyTime (fun x => mkBGVEvalGateResidues (d x) (t x) (keys x) (trace x) (g x))
      enc encMKCtResidues := by
  let z x : MKCtResidues :=
    ⟨((keys x).rks.getD 0 []).map (fun _ => List.replicate (d x) 0), List.replicate (d x) 0⟩
  let qL x := (keys x).qs.getD (g x).lvl 0
  let qH x := (keys x).qs.getD ((g x).lvl + 1) 0
  let c₁ x := (trace x).getD (g x).lhs (z x)
  let c₂ x := (trace x).getD (g x).rhs (z x)
  have _ := BGV.encBGVLeveledGate_tag_polyTime hg
  have hlvl := BGV.encBGVLeveledGate_lvl_polyTime hg
  have hlvl1 : ComputableInPolyTime (fun x => (g x).lvl + 1) enc encNat := by realize_ppt
  have hgetN {l : α → List ℕ} {i : α → ℕ}
      (f : ComputableInPolyTime l enc (encList encNat))
      (hi : ComputableInPolyTime i enc encNat) :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 f hi
  have hqs := encMKBGVLeveledKeysResidues_qs_polyTime hkeys
  have hrk := encMKBGVLeveledKeysResidues_rks_polyTime hkeys
  have _ : ComputableInPolyTime qL enc encNat := hgetN hqs hlvl
  have _ : ComputableInPolyTime qH enc encNat := hgetN hqs hlvl1
  have _ := hgetN (encMKBGVLeveledKeysResidues_bs_polyTime hkeys) hlvl1
  have _ := hgetN (encMKBGVLeveledKeysResidues_ksLens_polyTime hkeys) hlvl1
  have _ := ComputableInPolyTime.listGetD_binary (encA := encPolyVecResidues)
    (encL := encList encPolyVecResidues) [] (encMKBGVLeveledKeysResidues_aPrimes_polyTime hkeys)
    hlvl1
  have _ := ComputableInPolyTime.listGetD_binary (encA := encList encMKRelinKeyResidues)
    (encL := encList (encList encMKRelinKeyResidues)) [] hrk hlvl1
  have _ := ComputableInPolyTime.listGetD_binary (encA := encList encMKRelinKeyResidues)
    (encL := encList (encList encMKRelinKeyResidues)) [] hrk (ComputableInPolyTime.const 0)
  have hz : ComputableInPolyTime z enc encMKCtResidues := by realize_ppt
  have hget idx (hidx : ComputableInPolyTime idx enc encNat) :
      ComputableInPolyTime (fun x => (trace x).getD (idx x) (z x)) enc encMKCtResidues :=
    (ComputableInPolyTime.listGetD_dyn htrace (ComputableInPolyTime.binary_min_unary'
      ((ComputableInPolyTime.length encMKCtResidues).comp htrace) hidx) hz).of_enc_eq fun x =>
        congrArg encMKCtResidues (by
          simp only [List.getD_eq_getElem?_getD, min_def]
          split_ifs with h
          · simp [List.getElem?_eq_none h]
          · rfl)
  have _ : ComputableInPolyTime c₁ enc encMKCtResidues :=
    hget _ (BGV.encBGVLeveledGate_lhs_polyTime hg)
  have _ : ComputableInPolyTime c₂ enc encMKCtResidues :=
    hget _ (BGV.encBGVLeveledGate_rhs_polyTime hg)
  have hbody : ComputableInPolyTime (fun x =>
      if d x = 0 ∨ qL x = 0 then z x
      else if (g x).tag = 0 then mkAddResidues (qL x) (c₁ x) (c₂ x)
      else if (g x).tag = 1 then
        if qH x = 0 then z x
        else mkBGVMulModSwitchResidues (d x) (t x) (qH x) (qL x)
          ((keys x).bs.getD ((g x).lvl + 1) 0) ((keys x).ksLens.getD ((g x).lvl + 1) 0)
          ((keys x).aPrimes.getD ((g x).lvl + 1) []) ((keys x).rks.getD ((g x).lvl + 1) [])
          (c₁ x) (c₂ x)
      else if (g x).tag = 2 then
        if qH x = 0 then z x else mkBGVModSwitchResidues (t x) (qH x) (qL x) (c₁ x)
      else z x) enc encMKCtResidues := by realize_ppt
  refine hbody.of_enc_eq fun x => congrArg encMKCtResidues ?_
  dsimp only [mkBGVEvalGateResidues, z, qL, qH, c₁, c₂]
  by_cases h0x : d x = 0 ∨ (keys x).qs.getD (g x).lvl 0 = 0
  · simp only [h0x, ↓reduceIte]
  · simp only [h0x, ↓reduceIte]
    rcases (g x).tag with _ | _ | _ | _ <;> simp

/-- `mkBGVEvalTraceResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `keys`, `gates`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVEvalTraceResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → MKBGVLeveledKeysResidues}
    {gates : α → List BGV.BGVLeveledGate} {inputs : α → List MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encMKBGVLeveledKeysResidues)
    (hgates : ComputableInPolyTime gates enc (encList BGV.encBGVLeveledGate))
    (hinputs : ComputableInPolyTime inputs enc (encList encMKCtResidues)) :
    ComputableInPolyTime
      (fun x => mkBGVEvalTraceResidues (d x) (t x) (keys x) (gates x) (inputs x))
      enc (encList encMKCtResidues) := by
  let he {β} {e : β ↪ List Bool} [SizedListEncoding e (encList e)] :=
    @SizedListEncoding.length_elem_le _ e (encList e) _
  let step (p : (ℕ × ℕ) × _) acc g := acc ++ [mkBGVEvalGateResidues p.1.1 p.1.2 p.2 acc g]
  let L x := (encList encMKCtResidues (inputs x)).length
  let bQ x := (encList encNat (keys x).qs).length + (encNat 1).length
  let K x := (encList (encList encMKRelinKeyResidues) (keys x).rks).length + L x
  let M x := d x + L x
  let ctB x := L x + (2 * (K x * (2 * (M x * (2 * bQ x + 1)) + 1)) + 1 + M x * (2 * bQ x + 1))
  refine (ComputableInPolyTime.foldlWith_spec ((hd.prod ht).prod hkeys) hgates hinputs
    (step := step) (by realize_ppt [step] : ComputableInPolyTime (fun w => step w.1.1 w.1.2 w.2)
      (encProd (encProd (encProd (encProd encUnary encNat) encMKBGVLeveledKeysResidues)
        (encList encMKCtResidues)) BGV.encBGVLeveledGate) (encList encMKCtResidues))
    (fun x cs acc => acc.length = (inputs x).length + cs.length ∧ ∀ c ∈ acc, c.masks.length ≤ K x ∧
      (∀ m ∈ c.masks, m.length ≤ M x) ∧ c.body.length ≤ M x ∧ (encMKCtResidues c).length ≤ ctB x)
    (fun x => ⟨by simp, fun c hc =>
      let hce := he (e := encMKCtResidues) _ c hc
      let h1 := ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_right _ _)).trans
        ((Nat.le_add_right _ _).trans (length_encMKCtResidues c ▸ hce))
      ⟨(length_le_length_encList _ _).trans (h1.trans (Nat.le_add_left _ _)), fun m hm =>
        (length_le_length_encList _ _).trans ((he _ m hm).trans (h1.trans (Nat.le_add_left _ _))),
        (length_le_length_encList _ _).trans (((Nat.le_add_left _ _).trans
          (length_encMKCtResidues c ▸ hce)).trans (Nat.le_add_left _ _)),
        hce.trans (Nat.le_add_right _ _)⟩⟩)
    (fun x _ acc g _ ⟨hl, hm⟩ =>
      let ⟨hgm, hgms, hgb, hgbs⟩ := mkBGVEvalGateResidues_inv (Nat.le_add_right _ _) (keys x)
        (fun r h => (length_le_length_encList _ _).trans ((he _ r h).trans (Nat.le_add_right _ _)))
        acc g fun c hc => match hm c hc with | ⟨a, b, e, _⟩ => ⟨a, b, e⟩
      let hqB : (encNat (max 1 ((keys x).qs.getD g.lvl 0))).length ≤ bQ x := (max_choice 1 _).elim
        (fun h => (congrArg (encNat · |>.length) h).trans_le (Nat.le_add_left _ _)) fun h =>
        (congrArg (encNat · |>.length) h).trans_le ((he (e := encNat) _ _ ((List.getD_mem_or _ g.lvl
          0).resolve_right (by omega))).trans (Nat.le_add_right _ _))
      ⟨by simp [step, hl, Nat.add_assoc], fun c hc => (List.mem_append.mp hc).elim (hm c) fun h =>
        List.mem_singleton.mp h ▸ ⟨hgm, fun m h' => (hgms m h').1, hgb, (Nat.le_add_left _ _).trans'
          ((encMKCtResidues_length_le_of_bounds _ _ _ _ hgm hgms ⟨hgb, hgbs⟩).trans (by gcongr))⟩⟩)
    (size := fun x => ((inputs x).length + (gates x).length) * (2 * ctB x + 1))
    (by dsimp only [ctB, K, M, bQ, L]
        growth_poly)
    (fun _ _ _ hpre ⟨hl, hm⟩ => length_encList_le_mul encMKCtResidues (hl.le.trans
      (Nat.add_le_add_left hpre.length_le _)) fun c hc => match hm c hc with | ⟨_, _, _, l⟩ => l)).1

/-- `mkBGVEvalCircuitResidues` is computable in uniform polynomial time with unary `d` and binary
`t`, `keys`, `circ`, and `inputs`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVEvalCircuitResidues {α : Type} {enc : α ↪ List Bool}
    {d t : α → ℕ} {keys : α → MKBGVLeveledKeysResidues} {circ : α → BGV.BGVCircuitResidues}
    {inputs : α → List MKCtResidues}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encMKBGVLeveledKeysResidues)
    (hcirc : ComputableInPolyTime circ enc BGV.encBGVCircuitResidues)
    (hinputs : ComputableInPolyTime inputs enc (encList encMKCtResidues)) :
    ComputableInPolyTime
      (fun x => mkBGVEvalCircuitResidues (d x) (t x) (keys x) (circ x) (inputs x))
      enc encMKCtResidues := by
  have htr := computableInPolyTime_mkBGVEvalTraceResidues hd ht hkeys
    (BGV.encBGVCircuitResidues_gates_polyTime hcirc) hinputs
  have _ := ComputableInPolyTime.listGetD_binary (encA := encList encMKRelinKeyResidues)
    (encL := encList (encList encMKRelinKeyResidues)) []
    (encMKBGVLeveledKeysResidues_rks_polyTime hkeys) (ComputableInPolyTime.const 0)
  have hz : ComputableInPolyTime (fun x => (⟨((keys x).rks.getD 0 []).map
      (fun _ => List.replicate (d x) 0), List.replicate (d x) 0⟩ : MKCtResidues))
      enc encMKCtResidues := by realize_ppt
  exact (ComputableInPolyTime.listGetD_dyn htr (ComputableInPolyTime.binary_min_unary'
    ((ComputableInPolyTime.length encMKCtResidues).comp htr)
    (BGV.encBGVCircuitResidues_outWire_polyTime hcirc)) hz).of_enc_eq fun x =>
      congrArg encMKCtResidues (by
        simp only [mkBGVEvalCircuitResidues, List.getD_eq_getElem?_getD, min_def]
        split_ifs with h
        · simp [List.getElem?_eq_none h]
        · rfl)

/-- `mkBGVEvalCircuitDecryptResidues` is computable in uniform polynomial time with unary `d` and
binary `t`, `keys`, `circ`, `inputs`, `s_keys`, `e_sm`, and `outLvl`. -/
@[fun_prop]
theorem computableInPolyTime_mkBGVEvalCircuitDecryptResidues {α : Type} {enc : α ↪ List Bool}
    {d t outLvl : α → ℕ} {keys : α → MKBGVLeveledKeysResidues}
    {circ : α → BGV.BGVCircuitResidues} {inputs : α → List MKCtResidues}
    {s_keys e_sm : α → List (List ℤ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime t enc encNat)
    (hkeys : ComputableInPolyTime keys enc encMKBGVLeveledKeysResidues)
    (hcirc : ComputableInPolyTime circ enc BGV.encBGVCircuitResidues)
    (hinputs : ComputableInPolyTime inputs enc (encList encMKCtResidues))
    (hs : ComputableInPolyTime s_keys enc encIntPolyList)
    (he : ComputableInPolyTime e_sm enc encIntPolyList)
    (hlvl : ComputableInPolyTime outLvl enc encNat) :
    ComputableInPolyTime
      (fun x => mkBGVEvalCircuitDecryptResidues (d x) (t x) (keys x) (circ x)
        (inputs x) (s_keys x) (e_sm x) (outLvl x))
      enc (encList encNat) := by
  have hqOut := ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
    (encMKBGVLeveledKeysResidues_qs_polyTime hkeys) hlvl
  have hrow := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.intBin_emodNat'
      (ComputableInPolyTime.snd (encProd enc (encList encIntBin)) encIntBin)
      (hqOut.comp ((ComputableInPolyTime.fst enc (encList encIntBin)).comp
        (ComputableInPolyTime.fst (encProd enc (encList encIntBin)) encIntBin))))
    (by fun_prop : ComputableInPolyTime (fun p : α × List ℤ => p) (encProd enc (encList encIntBin))
      (encProd enc (encList encIntBin)))
    (ComputableInPolyTime.snd enc (encList encIntBin))
  have _ := ComputableInPolyTime.mapWith hrow
    (by fun_prop : ComputableInPolyTime (fun x : α => x) enc enc) hs
  realize_ppt [mkBGVEvalCircuitDecryptResidues]

end Cslib.Crypto.RLWE.MultiKey
