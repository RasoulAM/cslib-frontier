/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level asymmetric static IND-CPA security step for Boneh–Gentry–Waters broadcast encryption

This module formalizes an asymmetric word-level Boneh–Gentry–Waters (BGW) broadcast encryption
key encapsulation scheme over a pairing-group family `P : PairingGroupFamily` and proves an
original asymmetric word-level selective-set real-or-random static IND-CPA security step
(`DecisionBDHEHard.staticIndCpa`) under the novel assumption `DecisionBDHEHard` (tracking `#5293`,
rather than the cited Boneh–Gentry–Waters CRYPTO 2005 theorem over fixed symmetric groups).

## Scope and model

* **Nonzero secret exponents (`sampleNonzeroExp`):** `bgwKeyGen` draws `α` and `γ` from
  `P.G₀.sampleNonzeroExp n d` (ruling out `α = 0`, which collapses all public-key powers and
  session keys to identity, and `γ = 0`, which collapses `v` and every user secret key to
  `P.G₀.encode d 0`). Likewise `bgwEncap` draws `t` from `P.G₀.sampleNonzeroExp n pk.desc`,
  ruling out predictable identity commitments `c₀ = P.G₁.encode d 0` and zero session keys.
* **Subgroup and non-identity validation in `bgwDecap`:** `bgwDecap` operates over a
  `BiDecodablePairingGroupFamily` and returns `Option (List Bool)`, enforcing recipient-set
  bounds (`S.length ≤ pk.numUsers`, `i < pk.numUsers`, `S.getD i false = true`), public-key table
  length (`pk.pk₁.length = 2 * pk.numUsers + 1`), canonical `G₀` subgroup membership (`P.isElem₀`)
  and non-identity on `d_iWord`, `pk.pk₁[i + 1]`, and every selected mask summand of `pk.pk₁`,
  canonical `G₁` subgroup membership (`P.isElem₁`) and non-identity on `hdr.c₀Word` and
  `hdr.c₁Word`, and non-identity on the decapsulated session key in `GT`. Honest completeness
  (`bgwDecap_bgwEncap`) holds whenever `hdr.c₁Word ≠ P.G₁.encode d 0` (the non-cancellation event
  `γ + ∑ j ∈ S, α ^ (ℓ - j) ≠ 0`, which occurs with probability `1` when the sum vanishes and
  `1 - 1 / (q - 1)` otherwise for uniform nonzero `γ ∈ (ZMod q)ˣ`).
* **User-count and bitmask preconditions (`1 ≤ ℓ`, `S.length ≤ ℓ`):** `bgwKeyGen`,
  `bgwCorruptedKeys`, and `bgwEncap` retain total signatures on arbitrary `ℓ : ℕ` and
  `S : List Bool` (for `ℓ = 0`, `pk.pk₁` has length `1`, and `bgwCorruptedKeys` / `bgwEncap` read
  only indices `j < ℓ`). In contrast, `bgwDecap` rejects `pk.numUsers = 0` (since no `i < 0`
  exists) and oversized masks `S.length > pk.numUsers`, and all correctness and security theorems
  carry explicit `1 ≤ ℓ` and `S.length ≤ ℓ` preconditions.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.PublicKey`, `Cslib.Crypto.BGWBroadcastEnc.SecretKey`,
  `Cslib.Crypto.BGWBroadcastEnc.HeaderWord`: word-level key and ciphertext types with
  `enc_structure` bit-string encodings.
* `Cslib.Crypto.BGWBroadcastEnc.bgwKeyGen`, `Cslib.Crypto.BGWBroadcastEnc.bgwExtract`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwCorruptedKeys`, `Cslib.Crypto.BGWBroadcastEnc.bgwEncap`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap`: word-level BGW algorithms and strict-PPT certificates.
* `Cslib.Crypto.BGWBroadcastEnc.StaticAdversary`, `Cslib.Crypto.BGWBroadcastEnc.bgwRealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwRandomGame`, `Cslib.Crypto.BGWBroadcastEnc.StaticINDCPA`:
  original selective-set real-or-random static IND-CPA game and security predicate.
* `Cslib.Crypto.BGWBroadcastEnc.bdheSimTuple`, `Cslib.Crypto.BGWBroadcastEnc.bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.bdheSignedAdversary`: word-level BDHE simulator tuple and uniform
  strict-PPT Decision `ℓ`-BDHE reductions (plain and sign-calibrated for exact `9 / 2 ^ n`
  nonzero-exponent sampling loss).

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.mem_support_bgwKeyGen`,
  `Cslib.Crypto.BGWBroadcastEnc.mem_support_bgwEncap_ne_zero`: nonzero secret-exponent and
  non-identity support guarantees for `bgwKeyGen` and `bgwEncap`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_eq_none_of_invalid`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_ne_some_zero`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_eq_decKeyWith`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_bgwEncap`: failing-instance rejection, word-to-group
  decapsulation agreement, and encapsulation/decapsulation correctness for uncorrupted users in `S`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwEncap_map_c₀_key`: output `(c₀Word, key)` law on `bgwKeyGen`
  keys.
* `Cslib.Crypto.BGWBroadcastEnc.computableInPolyTime_bdheSimTuple`,
  `Cslib.Crypto.BGWBroadcastEnc.isPPT_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.isPPT_bdheSignedAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwGame_le`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwGame_le_max_signed`,
  `Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard.staticIndCpa`: original asymmetric static IND-CPA
  step under novel `DecisionBDHEHard`.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Helper lemmas for negation and BGW masked group sums -/

/-- Target user subset `{j : Fin ℓ | S.getD j.val false = true}`. -/
private def targetSet (S : List Bool) (ℓ : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true

/-- Selected encoded summands for BGW mask addition: `table.getD (ℓ + offset - j) []` for all
`j < ℓ` with `S.getD j false = true` and `j ≠ skip`. -/
private def bgwMaskSummands (table : List (List Bool)) (S : List Bool)
    (ℓ offset skip : ℕ) : List (List Bool) :=
  ((List.range ℓ).filter fun j => S.getD j false && decide (j ≠ skip)).map fun j =>
    table.getD (ℓ + offset - j) []

/-- Word-level BGW mask sum built on `PrimeOrderGroupFamily.cappedAddFold` over
`bgwMaskSummands table S ℓ offset skip`. -/
private def bgwMaskSum (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (initWord : List Bool) : List Bool :=
  F.cappedAddFold cap d initWord (bgwMaskSummands table S ℓ offset skip)

private theorem bgwMaskSum_eq (F : PrimeOrderGroupFamily) (cap : ℕ) (d : F.Desc)
    (hcap : ∀ z : F.Carrier d, (F.encode d z).length ≤ cap)
    (table : List (List Bool)) (S : List Bool) (ℓ offset skip : ℕ)
    (init : F.Carrier d) (elem : ℕ → F.Carrier d)
    (htab : ∀ j < ℓ, S.getD j false = true → j ≠ skip →
      table.getD (ℓ + offset - j) [] = F.encode d (elem j)) :
    bgwMaskSum F cap d table S ℓ offset skip (F.encode d init) =
      F.encode d (init + ∑ j ∈ (targetSet S ℓ).filter (fun j : Fin ℓ => j.val ≠ skip),
        elem j.val) := by
  let idx := (List.range ℓ).filter fun j => S.getD j false && decide (j ≠ skip)
  rw [bgwMaskSum, show bgwMaskSummands table S ℓ offset skip = (idx.map elem).map (F.encode d) by
      rw [bgwMaskSummands, List.map_map]
      exact List.map_congr_left fun j hj => by
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
        exact htab j hj.1 hj.2.1 hj.2.2,
    F.cappedAddFold_eq_encode cap d hcap init (idx.map elem),
    ← List.sum_toFinset elem ((List.nodup_range (n := ℓ)).filter _),
    show idx.toFinset = ((targetSet S ℓ).filter (fun j : Fin ℓ => j.val ≠ skip)).map
        ⟨Fin.val, Fin.val_injective⟩ by
      ext b
      simp only [idx, targetSet, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨b, h1⟩, h2, rfl⟩, fun ⟨j, h2, h1⟩ => h1 ▸ ⟨j.isLt, h2⟩⟩,
    Finset.sum_map]
  rfl

@[local fun_prop]
private theorem computableInPolyTime_bgwMaskSummands {γ : Type} {encIn : γ ↪ List Bool}
    {table : γ → List (List Bool)} {S : γ → List Bool} {ℓ offset skip : γ → ℕ}
    (htable : ComputableInPolyTime table encIn (encList encBits))
    (hS : ComputableInPolyTime S encIn encBits)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hoffset : ComputableInPolyTime offset encIn encUnary)
    (hskip : ComputableInPolyTime skip encIn encUnary) :
    ComputableInPolyTime
      (fun a => bgwMaskSummands (table a) (S a) (ℓ a) (offset a) (skip a))
      encIn (encList encBits) := by
  realize_ppt [bgwMaskSummands]

@[local fun_prop]
private theorem computableInPolyTime_bgwMaskSum (F : PrimeOrderGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {cap : γ → ℕ} {d : γ → F.Desc}
    {table : γ → List (List Bool)} {S : γ → List Bool}
    {ℓ offset skip : γ → ℕ} {initWord : γ → List Bool}
    (hcap : ComputableInPolyTime cap encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (htable : ComputableInPolyTime table encIn (encList encBits))
    (hS : ComputableInPolyTime S encIn encBits)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hoffset : ComputableInPolyTime offset encIn encUnary)
    (hskip : ComputableInPolyTime skip encIn encUnary)
    (hinit : ComputableInPolyTime initWord encIn encBits) :
    ComputableInPolyTime
      (fun a => bgwMaskSum F (cap a) (d a) (table a) (S a) (ℓ a) (offset a) (skip a) (initWord a))
      encIn encBits := by
  realize_ppt [bgwMaskSum]

/-! ### Word-level types and encodings -/

/-- Word-level BGW public key. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
  pk₁ : List (List Bool)
  /-- Companion `G₁` power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
  pk₂ : List (List Bool)
  /-- Public verification element `v = γ • g₁`. -/
  vWord : List Bool

/-- Bit-string encoding of `PublicKey P` with `numUsers` in unary (`encUnary`): right-nested
5-part layout `(desc, numUsers, pk₁, pk₂, vWord)` using `P.G₀.encDesc`, `encUnary`,
`encList encBits`, `encList encBits`, and `encBits`, with every field except `vWord` framed. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc,
  numUsers : encUnary,
  pk₁ : (encList encBits),
  pk₂ : (encList encBits),
  vWord : encBits

/-- Word-level BGW master secret key. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Master exponent representative `α : ℕ` modulo `P.G₀.order desc`. -/
  αNat : ℕ
  /-- Master exponent representative `γ : ℕ` modulo `P.G₀.order desc`. -/
  γNat : ℕ

/-- Bit-string encoding of `SecretKey P` with `numUsers` in unary (`encUnary`) and `αNat`, `γNat`
in binary (`encNat`): right-nested 4-part layout `(desc, numUsers, αNat, γNat)` using
`P.G₀.encDesc`, `encUnary`, `encNat`, and `encNat`, with every field except `γNat` framed. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc,
  numUsers : encUnary,
  αNat : encNat,
  γNat : encNat

/-- Word-level BGW broadcast ciphertext header `(c₀, c₁)` in `G₁ × G₁`. -/
structure HeaderWord where
  /-- First header component `c₀ = t • g₁`. -/
  c₀Word : List Bool
  /-- Second header component `c₁ = t • (v + ∑ j ∈ S, pk₂[ℓ - j])`. -/
  c₁Word : List Bool
  deriving DecidableEq

/-- Injective bit-string encoding for `HeaderWord`. -/
enc_structure encHeaderWord : HeaderWord where
  c₀Word : encBits,
  c₁Word : encBits

/-! ### Word-level BGW algorithms and strict-PPT certificates -/

/-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]` built via
`PrimeOrderGroupFamily.powerTableWord` by blanking entry `ℓ + 1`. -/
def bgwPk₁Table (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    List (List Bool) :=
  ((P.G₀.powerTableWord d (ℓ + ℓ) α).zipIdx).map fun p => if p.2 = ℓ + 1 then [] else p.1

/-- `bgwPk₁Table` agrees with the symbolic punctured power table `bdheG₁Powers`. -/
theorem bgwPk₁Table_eq_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    bgwPk₁Table P d α ℓ = bdheG₁Powers P d ℓ (α : ZMod (P.G₀.order d)) := by
  refine List.ext_getElem (by simp [bgwPk₁Table, bdheG₁Powers, two_mul]) fun k _ _ => ?_
  simp only [bgwPk₁Table, bdheG₁Powers, List.getElem_map, List.getElem_zipIdx,
    List.getElem_range, Nat.zero_add, pkPow]
  split_ifs <;> first | rfl | exact P.G₀.getElem_powerTableWord d (ℓ + ℓ) α _

/-- Polynomial-time certificate for `bgwPk₁Table`. -/
@[fun_prop] theorem computableInPolyTime_bgwPk₁Table (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {d : γ → P.G₀.Desc} {α ℓ : γ → ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hα : ComputableInPolyTime α encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary) :
    ComputableInPolyTime (fun a => bgwPk₁Table P (d a) (α a) (ℓ a))
      encIn (encList encBits) :=
  ComputableInPolyTime.mapWith
    (f := fun x : γ × (List Bool × ℕ) => if x.2.2 = ℓ x.1 + 1 then [] else x.2.1)
    (by realize_ppt) .id' ((ComputableInPolyTime.zipIdx encBits).comp (by realize_ppt))

/-- Word-level BGW key generation for security parameter `n`, group parameters `d`, and user
count `ℓ`, drawing nonzero master exponents `α, γ ∈ {1, …, P.G₀.order d - 1}` via
`PrimeOrderGroupFamily.sampleNonzeroExp`. -/
@[expose] noncomputable def bgwKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (ℓ : ℕ) : ProbComp (PublicKey P × SecretKey P) := do
  let α ← P.G₀.sampleNonzeroExp n d
  let γ ← P.G₀.sampleNonzeroExp n d
  let v := P.G₁.smul (d, γ, P.G₁.encode d (P.G₁.generator d))
  let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d α ℓ, P.G₁.toFamily.powerTableWord d ℓ α, v⟩
  return (pk, ⟨d, ℓ, α, γ⟩)

/-- Uniform strict-PPT certificate for `bgwKeyGen`. -/
theorem isPPTOn_bgwKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary))
      (encProd (encPublicKey P) (encSecretKey P))
      (fun ⟨n, d, ℓ⟩ => bgwKeyGen P n d ℓ) := by
  realize_ppt [bgwKeyGen]

/-- Word-level secret-key extraction for user `i` (`0`-indexed). -/
def bgwExtract (P : PairingGroupFamily) (sk : SecretKey P) (i : ℕ) : List Bool :=
  P.G₀.smul (sk.desc, sk.γNat * powMod (P.G₀.order sk.desc) sk.αNat (i + 1),
    P.G₀.encode sk.desc (P.G₀.generator sk.desc))

/-- `bgwExtract P sk i` encodes `(sk.γNat * sk.αNat ^ (i + 1)) • P.G₀.generator sk.desc` over
`ZMod (P.G₀.order sk.desc)`. -/
theorem bgwExtract_eq (P : PairingGroupFamily) (sk : SecretKey P) (i : ℕ) :
    bgwExtract P sk i =
      P.G₀.encode sk.desc
        (((sk.γNat : ZMod (P.G₀.order sk.desc)) *
          (sk.αNat : ZMod (P.G₀.order sk.desc)) ^ (i + 1)) • P.G₀.generator sk.desc) := by
  simp [bgwExtract, P.G₀.smul_encode, powMod_of_ne_zero (P.G₀.prime_order sk.desc).ne_zero,
    ZMod.natCast_mod]

/-- Every key pair `(pk, sk)` in the support of `bgwKeyGen P n d ℓ` has canonical nonzero master
exponents `α, γ ∈ {1, …, P.G₀.order d - 1}`, non-identity public verification element
`pk.vWord ≠ P.G₁.encode d 0`, non-identity `pk.pk₁` entries outside the puncture `ℓ + 1`, and
non-identity user secret keys `bgwExtract P sk i ≠ P.G₀.encode d 0`. -/
theorem mem_support_bgwKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ)
    {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen P n d ℓ)).support) :
    sk.desc = d ∧ sk.numUsers = ℓ ∧
      (1 ≤ sk.αNat ∧ sk.αNat < P.G₀.order d) ∧
      (1 ≤ sk.γNat ∧ sk.γNat < P.G₀.order d) ∧
      (sk.αNat : ZMod (P.G₀.order d)) ≠ 0 ∧
      (sk.γNat : ZMod (P.G₀.order d)) ≠ 0 ∧
      pk.vWord ≠ P.G₁.encode d 0 ∧
      (∀ k ≤ 2 * ℓ, k ≠ ℓ + 1 → pk.pk₁.getD k [] ≠ P.G₀.encode d 0) ∧
      ∀ i : ℕ, bgwExtract P sk i ≠ P.G₀.encode d 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  supp_cases hk [bgwKeyGen] with ⟨αNat, hα, γNat, hγ, rfl, rfl⟩
  have hαz : (αNat : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  have hγz : (γNat : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hγ
  refine ⟨rfl, rfl, P.G₀.mem_support_sampleNonzeroExp n d hα,
    P.G₀.mem_support_sampleNonzeroExp n d hγ, hαz, hγz, ?_, ?_, ?_⟩
  · rw [P.G₁.smul_encode]
    exact (P.G₁.encode_injective d).ne (smul_ne_zero hγz (P.G₁.generator_ne_zero d))
  · intro k hk hne
    rw [bgwPk₁Table_eq_bdheG₁Powers, getD_bdheG₁Powers P d ℓ _ hk hne]
    exact (P.G₀.encode_injective d).ne
      (smul_ne_zero (pow_ne_zero k hαz) (P.G₀.generator_ne_zero d))
  · intro i
    rw [bgwExtract_eq]
    exact (P.G₀.encode_injective d).ne
      (smul_ne_zero (mul_ne_zero hγz (pow_ne_zero (i + 1) hαz)) (P.G₀.generator_ne_zero d))

/-- Polynomial-time certificate for `bgwExtract`. -/
@[fun_prop] theorem computableInPolyTime_bgwExtract (P : PairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {sk : γ → SecretKey P} {i : γ → ℕ}
    (hsk : ComputableInPolyTime sk encIn (encSecretKey P))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => bgwExtract P (sk a) (i a)) encIn encBits := by
  have hexp : ComputableInPolyTime
      (fun a => powMod (P.G₀.order (sk a).desc) (sk a).αNat (i a + 1))
      encIn encNat :=
    computableInPolyTime_powMod (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
  realize_ppt [bgwExtract]

/-- List of secret keys for all users outside `S` (`[]` for `i ∈ S`, and `bgwExtract P sk i` for
`i ∉ S`). -/
@[expose] def bgwCorruptedKeys (P : PairingGroupFamily) (sk : SecretKey P)
    (S : List Bool) : List (List Bool) :=
  (List.range sk.numUsers).map fun i =>
    if S.getD i false then [] else bgwExtract P sk i

/-- Deterministic header encapsulation for exponent `tNat : ℕ`. -/
private noncomputable def bgwEncapHeader (P : PairingGroupFamily) (pk : PublicKey P)
    (S : List Bool) (tNat : ℕ) : HeaderWord :=
  let c₀ := P.G₁.smul (pk.desc, tNat, pk.pk₂.getD 0 [])
  let acc := bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound pk.desc) pk.desc pk.pk₂ S
    pk.numUsers 0 pk.numUsers pk.vWord
  let c₁ := P.G₁.smul (pk.desc, tNat, acc)
  ⟨c₀, c₁⟩

/-- Deterministic session-key derivation for exponent `tNat : ℕ`. -/
private def bgwEncapKey (P : PairingGroupFamily) (pk : PublicKey P) (tNat : ℕ) : List Bool :=
  let base := P.pairEncoded (pk.desc, pk.pk₁.getD 1 [], pk.pk₂.getD pk.numUsers [])
  P.GT.smul (pk.desc, tNat, base)

/-- Polynomial-time certificate for `bgwEncapHeader`. -/
@[local fun_prop] private theorem computableInPolyTime_bgwEncapHeader (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {pk : γ → PublicKey P} {S : γ → List Bool} {tNat : γ → ℕ}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P))
    (hS : ComputableInPolyTime S encIn encBits)
    (ht : ComputableInPolyTime tNat encIn encNat) :
    ComputableInPolyTime (fun a => bgwEncapHeader P (pk a) (S a) (tNat a))
      encIn encHeaderWord := by
  realize_ppt [bgwEncapHeader]

/-- Polynomial-time certificate for `bgwEncapKey`. -/
@[local fun_prop] private theorem computableInPolyTime_bgwEncapKey (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {pk : γ → PublicKey P} {tNat : γ → ℕ}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P))
    (ht : ComputableInPolyTime tNat encIn encNat) :
    ComputableInPolyTime (fun a => bgwEncapKey P (pk a) (tNat a)) encIn encBits := by
  realize_ppt [bgwEncapKey]

/-- Word-level BGW broadcast encapsulation `(hdr, key)` for security parameter `n`, public key `pk`,
and receiver set `S`, sampling nonzero randomness `t ∈ {1, …, P.G₀.order pk.desc - 1}` via
`PrimeOrderGroupFamily.sampleNonzeroExp`. -/
noncomputable def bgwEncap (P : PairingGroupFamily) (n : ℕ) (pk : PublicKey P)
    (S : List Bool) : ProbComp (HeaderWord × List Bool) := do
  let t ← P.G₀.sampleNonzeroExp n pk.desc
  return (bgwEncapHeader P pk S t, bgwEncapKey P pk t)

/-- Uniform strict-PPT certificate for `bgwEncap`. -/
theorem isPPTOn_bgwEncap (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) encBits))
      (encProd encHeaderWord encBits)
      (fun ⟨n, pk, S⟩ => bgwEncap P n pk S) := by
  realize_ppt [bgwEncap]

/-- Word-level BGW decapsulation for user `i` (`0`-indexed) with secret key word `d_iWord` over a
`BiDecodablePairingGroupFamily`. Enforces recipient-set bounds (`S.length ≤ pk.numUsers`,
`i < pk.numUsers`, `S.getD i false = true`), public-key table length
(`pk.pk₁.length = 2 * pk.numUsers + 1`), canonical `G₀` subgroup membership (`P.isElem₀`) and
non-identity on `pk.pk₁[i + 1]`, `d_iWord`, and every selected mask summand of `pk.pk₁`, canonical
`G₁` subgroup membership (`P.isElem₁`) and non-identity on `hdr.c₀Word` and `hdr.c₁Word`, and
non-identity on the decapsulated session key in `GT`, returning `none` if any check fails. -/
noncomputable def bgwDecap (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (S : List Bool)
    (i : ℕ) (d_iWord : List Bool) (hdr : HeaderWord) : Option (List Bool) :=
  let d := pk.desc
  let zero₀ := P.G₀.encode d 0
  let zero₁ := P.G₁.encode d 0
  let isNZ₀ (w : List Bool) : Bool := P.isElem₀ (d, w) && (w != zero₀)
  let isNZ₁ (w : List Bool) : Bool := P.isElem₁ (d, w) && (w != zero₁)
  let summands := bgwMaskSummands pk.pk₁ S pk.numUsers (1 + i) i
  let pkEntry := pk.pk₁.getD (i + 1) []
  if decide (S.length ≤ pk.numUsers) && decide (i < pk.numUsers) && S.getD i false &&
      decide (pk.pk₁.length = 2 * pk.numUsers + 1) &&
      isNZ₀ pkEntry && isNZ₀ d_iWord && summands.all isNZ₀ &&
      isNZ₁ hdr.c₀Word && isNZ₁ hdr.c₁Word then
    let lhs := P.pairEncoded (d, pkEntry, hdr.c₁Word)
    let mask := P.G₀.cappedAddFold (P.G₀.elemLenBound d) d d_iWord summands
    let rhs := P.pairEncoded (d, mask, hdr.c₀Word)
    let key := P.GT.add (d, lhs, P.GT.smul (d, P.G₀.order d - 1, rhs))
    if key != P.GT.encode d 0 then some key else none
  else none

/-- Polynomial-time certificate for `bgwDecap`. -/
@[fun_prop] theorem computableInPolyTime_bgwDecap (P : BiDecodablePairingGroupFamily) {γ : Type}
    {encIn : γ ↪ List Bool} {pk : γ → PublicKey P.toPairingGroupFamily} {S : γ → List Bool}
    {i : γ → ℕ} {d_iWord : γ → List Bool} {hdr : γ → HeaderWord}
    (hpk : ComputableInPolyTime pk encIn (encPublicKey P.toPairingGroupFamily))
    (hS : ComputableInPolyTime S encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hdi : ComputableInPolyTime d_iWord encIn encBits)
    (hhdr : ComputableInPolyTime hdr encIn encHeaderWord) :
    ComputableInPolyTime (fun a => bgwDecap P (pk a) (S a) (i a) (d_iWord a) (hdr a))
      encIn (encSilentOption encBits) := by
  have htest₀ : ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool => P.isElem₀ p && (p.2 != P.G₀.encode p.1 0))
      (encProd P.G₀.encDesc encBits) encBool := by realize_ppt
  have hall : ComputableInPolyTime
      (fun a => (bgwMaskSummands (pk a).pk₁ (S a) (pk a).numUsers (1 + i a) (i a)).all
        fun w => P.isElem₀ ((pk a).desc, w) && (w != P.G₀.encode (pk a).desc 0))
      encIn encBool :=
    ComputableInPolyTime.allWith htest₀ (by realize_ppt) (by realize_ppt)
  realize_ppt [bgwDecap]

/-- `bgwDecap` rejects oversized recipient bitmasks, out-of-range or revoked users, malformed-length
`pk₁` tables, non-subgroup or identity `G₀` key/table words (`pk₁[i + 1]`, `d_iWord`, or any
selected mask summand), and non-subgroup or identity `G₁` header components (`hdr.c₀Word`,
`hdr.c₁Word`). -/
theorem bgwDecap_eq_none_of_invalid (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (S : List Bool)
    (i : ℕ) (d_iWord : List Bool) (hdr : HeaderWord)
    (hbad : pk.numUsers < S.length ∨
      pk.numUsers ≤ i ∨
      S.getD i false = false ∨
      pk.pk₁.length ≠ 2 * pk.numUsers + 1 ∨
      P.isElem₀ (pk.desc, pk.pk₁.getD (i + 1) []) = false ∨
      pk.pk₁.getD (i + 1) [] = P.G₀.encode pk.desc 0 ∨
      P.isElem₀ (pk.desc, d_iWord) = false ∨
      d_iWord = P.G₀.encode pk.desc 0 ∨
      (∃ j < pk.numUsers, S.getD j false = true ∧ j ≠ i ∧
        (P.isElem₀ (pk.desc, pk.pk₁.getD (pk.numUsers + (1 + i) - j) []) = false ∨
          pk.pk₁.getD (pk.numUsers + (1 + i) - j) [] = P.G₀.encode pk.desc 0)) ∨
      P.isElem₁ (pk.desc, hdr.c₀Word) = false ∨
      hdr.c₀Word = P.G₁.encode pk.desc 0 ∨
      P.isElem₁ (pk.desc, hdr.c₁Word) = false ∨
      hdr.c₁Word = P.G₁.encode pk.desc 0) :
    bgwDecap P pk S i d_iWord hdr = none := by
  dsimp only [bgwDecap]
  split_ifs with h
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true,
      bgwMaskSummands, List.mem_map, List.mem_filter, List.mem_range, forall_exists_index,
      and_imp] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSlen, hi⟩, hSi⟩, hlen⟩, hpkE⟩, hdi⟩, hsum⟩, hc0⟩, hc1⟩
    rcases hbad with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | ⟨j, hj, hSj, hjne, h9⟩ |
      h10 | h11 | h12 | h13
    · omega
    · omega
    · exact Bool.false_ne_true (h3 ▸ hSi)
    · exact h4 hlen
    · exact Bool.false_ne_true (h5 ▸ hpkE.1)
    · exact hpkE.2 h6
    · exact Bool.false_ne_true (h7 ▸ hdi.1)
    · exact hdi.2 h8
    · have hmem := hsum _ j hj hSj hjne rfl
      rcases h9 with he | hz
      · exact Bool.false_ne_true (he ▸ hmem.1)
      · exact hmem.2 hz
    · exact Bool.false_ne_true (h10 ▸ hc0.1)
    · exact hc0.2 h11
    · exact Bool.false_ne_true (h12 ▸ hc1.1)
    · exact hc1.2 h13
  · rfl
  · rfl

/-- `bgwDecap` never returns the `GT` identity element `some (P.GT.encode pk.desc 0)`. -/
theorem bgwDecap_ne_some_zero (P : BiDecodablePairingGroupFamily)
    (pk : PublicKey P.toPairingGroupFamily) (S : List Bool)
    (i : ℕ) (d_iWord : List Bool) (hdr : HeaderWord) :
    bgwDecap P pk S i d_iWord hdr ≠ some (P.GT.encode pk.desc 0) := by
  dsimp only [bgwDecap]
  split_ifs with h1 h2
  · intro heq
    exact bne_iff_ne.mp h2 (Option.some.inj heq)
  · exact Option.some_ne_none _ |>.symm
  · exact Option.some_ne_none _ |>.symm

/-! ### Correctness of word-level BGW encapsulation and decapsulation -/

private theorem bgwEncapHeader_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α γ : ZMod (P.G₀.order d)) (S : List Bool) (tNat : ℕ) (pk₁ : List (List Bool)) :
    bgwEncapHeader P ⟨d, ℓ, pk₁, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (γ • P.G₁.generator d)⟩ S tNat =
      ⟨P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) tNat).c₀,
       P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) tNat).c₁⟩ := by
  simp only [bgwEncapHeader, encHeader,
    P.G₁.toFamily.getD_powerTable d ℓ α (Nat.zero_le _),
    bgwMaskSum_eq P.G₁.toFamily _ d (P.G₁.toFamily.length_encode_le_elemLenBound d)
      (P.G₁.toFamily.powerTable d ℓ α) S ℓ 0 ℓ (γ • P.G₁.generator d)
      (fun j => pkPow (P.G₁.generator d) α (ℓ - j))
      (fun j _ _ _ => by simpa [pkPow] using P.G₁.toFamily.getD_powerTable d ℓ α (Nat.sub_le ℓ j)),
    Finset.filter_true_of_mem fun (j : Fin ℓ) _ => j.isLt.ne, P.G₁.smul_encode, pow_zero, one_smul]

private theorem bgwEncapKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (tNat : ℕ) (v : List Bool) :
    bgwEncapKey P ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α, v⟩ tNat =
      P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ α tNat) := by
  simp only [bgwEncapKey, getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega),
    P.G₁.toFamily.getD_powerTable d ℓ α le_rfl, P.pairEncoded_encode, P.GT.smul_encode,
    pkPow, sessionKey, P.pair_smul_generator_smul_generator, smul_smul, pow_one, P.pair_generator]
  exact congrArg (fun x => P.GT.encode d (x • P.GT.generator d)) (by ring)

/-- Output `(hdr.c₀Word, key)` distribution of `bgwEncap P n pk S` on a `bgwKeyGen P n d ℓ` public
key (`1 ≤ ℓ`): each sample `tNat ← P.G₀.sampleNonzeroExp n d` emits
`c₀Word = P.G₁.encode d (tNat • g₁)` and
`key = P.GT.encode d (sessionKey (P.pair d) g₀ g₁ ℓ αNat tNat)`. -/
theorem bgwEncap_map_c₀_key (P : PairingGroupFamily) (n : ℕ) (S : List Bool)
    {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (αNat γNat : ℕ) :
    let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d αNat ℓ, P.G₁.toFamily.powerTableWord d ℓ αNat,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    ((ProbComp.eval (bgwEncap P n pk S)).map fun p => (p.1.c₀Word, p.2)) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map fun tNat : ℕ =>
        (P.G₁.encode d ((tNat : ZMod (P.G₀.order d)) • P.G₁.generator d),
         P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ
           (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d)))) := by
  intro pk
  simp only [bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, pk, bgwPk₁Table_eq_bdheG₁Powers,
    P.G₁.toFamily.powerTableWord_eq_powerTable, P.G₁.smul_encode, bgwEncapHeader_eq,
    bgwEncapKey_eq P d hℓ, encHeader]

/-- Every encapsulation `(hdr, key)` in the support of `bgwEncap P n pk S` under a `bgwKeyGen`
public key (`1 ≤ ℓ`) has non-identity commitment `hdr.c₀Word ≠ P.G₁.encode d 0` and non-identity
session key `key ≠ P.GT.encode d 0`. -/
theorem mem_support_bgwEncap_ne_zero (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (S : List Bool) {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen P n d ℓ)).support)
    {hdr : HeaderWord} {key : List Bool}
    (he : (hdr, key) ∈ (ProbComp.eval (bgwEncap P n pk S)).support) :
    hdr.c₀Word ≠ P.G₁.encode d 0 ∧ key ≠ P.GT.encode d 0 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  supp_cases hk [bgwKeyGen] with ⟨αNat, hα, γNat, _, rfl, rfl⟩
  supp_cases he [bgwEncap] with ⟨tNat, ht, rfl, rfl⟩
  have hαz : (αNat : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  have htz : (tNat : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
  simp only [bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
    P.G₁.smul_encode, bgwEncapHeader_eq, bgwEncapKey_eq P d hℓ, encHeader, sessionKey,
    P.pair_generator]
  exact ⟨(P.G₁.encode_injective d).ne (smul_ne_zero htz (P.G₁.generator_ne_zero d)),
    (P.GT.encode_injective d).ne
      (smul_ne_zero (mul_ne_zero htz (pow_ne_zero (ℓ + 1) hαz)) (P.GT.generator_ne_zero d))⟩

/-- Word-to-group decapsulation agreement: on a valid non-identity BGW public-key power table,
user key `d_i ≠ 0`, and non-identity header `hdrElem`, `bgwDecap` returns `none` when `decKeyWith`
cancels to `0` and `some (P.GT.encode d (decKeyWith ...))` otherwise. -/
theorem bgwDecap_eq_decKeyWith (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {α : ZMod (P.G₀.order d)} (hα : α ≠ 0) (S : List Bool) (hSlen : S.length ≤ ℓ)
    {i : ℕ} (hi : i < ℓ) (hS : S.getD i false = true)
    (pk₂ : List (List Bool)) (v : List Bool) {d_i : P.G₀.Carrier d} (hdi : d_i ≠ 0)
    (hdrElem : Header (P.G₁.Carrier d)) (hc₀ : hdrElem.c₀ ≠ 0) (hc₁ : hdrElem.c₁ ≠ 0) :
    let key := decKeyWith (P.pair d) (fun k _ => pkPow (P.G₀.generator d) α k)
      d_i (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true) ⟨i, hi⟩ hdrElem
    bgwDecap P ⟨d, ℓ, bdheG₁Powers P.toPairingGroupFamily d ℓ α, pk₂, v⟩ S i (P.G₀.encode d d_i)
        ⟨P.G₁.encode d hdrElem.c₀, P.G₁.encode d hdrElem.c₁⟩ =
      if key = 0 then none else some (P.GT.encode d key) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set pk₁ := bdheG₁Powers P.toPairingGroupFamily d ℓ α
  dsimp only [bgwDecap]
  rw [ite_eq_left_iff.mpr fun hnot => False.elim <| hnot (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, pk₁,
      bgwMaskSummands, List.mem_map, List.mem_filter, List.mem_range, forall_exists_index, and_imp,
      length_bdheG₁Powers, hSlen, hi, hS, true_and,
      getD_bdheG₁Powers P.toPairingGroupFamily d ℓ α (k := i + 1) (by omega) (by omega),
      DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
      BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
      DecodablePrimeOrderGroupFamily.isElem, P.decode₀_encode, P.decode₁_encode,
      Option.isSome_some, (P.G₀.encode_injective d).ne_iff, (P.G₁.encode_injective d).ne_iff,
      pkPow, and_true]
    refine ⟨⟨⟨⟨smul_ne_zero (pow_ne_zero (i + 1) hα) (P.G₀.generator_ne_zero d), hdi⟩,
      fun _ j hj _ hne hw => ?_⟩, hc₀⟩, hc₁⟩
    rw [← hw, getD_bdheG₁Powers P.toPairingGroupFamily d ℓ α (k := ℓ + (1 + i) - j)
      (by omega) (by omega)]
    exact ⟨by simp [P.decode₀_encode],
      (P.G₀.encode_injective d).ne (smul_ne_zero (pow_ne_zero _ hα) (P.G₀.generator_ne_zero d))⟩)]
  have hval :
      P.GT.add (d, P.pairEncoded (d, pk₁.getD (i + 1) [], P.G₁.encode d hdrElem.c₁),
        P.GT.smul (d, P.G₀.order d - 1, P.pairEncoded (d,
          bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d pk₁ S ℓ (1 + i) i (P.G₀.encode d d_i),
          P.G₁.encode d hdrElem.c₀))) =
        P.GT.encode d (decKeyWith (P.pair d) (fun k _ => pkPow (P.G₀.generator d) α k)
          d_i (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true) ⟨i, hi⟩ hdrElem) := by
    simp only [pk₁, getD_bdheG₁Powers P.toPairingGroupFamily d ℓ α (k := i + 1) (by omega)
        (by omega),
      bgwMaskSum_eq P.G₀ _ d (P.G₀.length_encode_le_elemLenBound d) _ S ℓ (1 + i) i d_i
        (fun j => pkPow (P.G₀.generator d) α (ℓ + 1 + i - j)) (fun j hj _ hne => by
          simpa [show ℓ + (1 + i) - j = ℓ + 1 + i - j by omega] using
            getD_bdheG₁Powers P.toPairingGroupFamily d ℓ α (k := ℓ + (1 + i) - j)
              (by omega) (by omega)),
      P.pairEncoded_encode, P.GT.add_encode, P.GT.smul_encode, ZMod.natCast_self_sub_one,
      neg_one_smul, ← sub_eq_add_neg, decKeyWith]
    congr 5
    exact Finset.sum_congr (Finset.ext fun j => by simp [targetSet, Fin.ext_iff, and_comm])
      fun j hj => by rw [dite_eq_right (Finset.ne_of_mem_erase hj)]
  change (if _ != P.GT.encode d 0 then some _ else none) = _
  rw [show P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (P.G₀.encode d d_i)
      (bgwMaskSummands pk₁ S ℓ (1 + i) i) =
      bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d pk₁ S ℓ (1 + i) i (P.G₀.encode d d_i) from rfl, hval]
  simp only [bne_iff_ne, (P.GT.encode_injective d).ne_iff, ite_not]

/-- Correctness of word-level BGW encapsulation and decapsulation: whenever `(pk, sk)` comes from
`bgwKeyGen P.toPairingGroupFamily n d ℓ`, `S.length ≤ ℓ`, `i < ℓ` belongs to `S`
(`S.getD i false = true`), `(hdr, key)` comes from `bgwEncap P.toPairingGroupFamily n pk S`, and
`hdr.c₁Word ≠ P.G₁.encode d 0`, `bgwDecap P pk S i (bgwExtract P.toPairingGroupFamily sk i) hdr =
some key`. -/
theorem bgwDecap_bgwEncap (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ}
    (S : List Bool) (hSlen : S.length ≤ ℓ) {i : ℕ} (hi : i < ℓ) (hS : S.getD i false = true)
    {pk : PublicKey P.toPairingGroupFamily} {sk : SecretKey P.toPairingGroupFamily}
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen P.toPairingGroupFamily n d ℓ)).support)
    {hdr : HeaderWord} {key : List Bool}
    (he : (hdr, key) ∈ (ProbComp.eval (bgwEncap P.toPairingGroupFamily n pk S)).support)
    (hc₁ : hdr.c₁Word ≠ P.G₁.encode d 0) :
    bgwDecap P pk S i (bgwExtract P.toPairingGroupFamily sk i) hdr = some key := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  supp_cases hk [bgwKeyGen] with ⟨αNat, hα, γNat, hγ, rfl, rfl⟩
  supp_cases he [bgwEncap] with ⟨tNat, ht, rfl, rfl⟩
  have hαz := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  have hγz := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hγ
  have htz := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
  simp only [bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
    P.G₁.smul_encode, bgwEncapHeader_eq] at hc₁ ⊢
  simp only [bgwExtract_eq, bgwEncapKey_eq P.toPairingGroupFamily d (ℓ := ℓ) (by omega)]
  have hdecEq : decKeyWith (P.pair d)
        (fun k _ => pkPow (P.G₀.generator d) (αNat : ZMod (P.G₀.order d)) k)
      (((γNat : ZMod (P.G₀.order d)) * (αNat : ZMod (P.G₀.order d)) ^ (i + 1)) • P.G₀.generator d)
      (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true) ⟨i, hi⟩
      (encHeader (P.G₁.generator d) (αNat : ZMod (P.G₀.order d)) (γNat : ZMod (P.G₀.order d))
        (targetSet S ℓ) (tNat : ZMod (P.G₀.order d))) =
      sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ αNat tNat := by
    rw [decKeyWith_eq_decKey_of_agree (P.pair d) (P.G₀.generator d) _ _ (fun _ _ _ _ => rfl)]
    exact decKey_encHeader (P.pair d) (P.G₀.generator d) (P.G₁.generator d) _ _
      (S := targetSet S ℓ) (i := ⟨i, hi⟩) (by simpa [targetSet] using hS) _
  have hkey : sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ αNat tNat ≠ 0 := by
    rw [sessionKey, P.pair_generator]
    exact smul_ne_zero (mul_ne_zero htz (pow_ne_zero (ℓ + 1) hαz)) (P.GT.generator_ne_zero d)
  rw [bgwDecap_eq_decKeyWith P d ℓ hαz S hSlen hi hS _ _
    (smul_ne_zero (mul_ne_zero hγz (pow_ne_zero (i + 1) hαz)) (P.G₀.generator_ne_zero d))
    _ (smul_ne_zero htz (P.G₁.generator_ne_zero d)) ((P.G₁.encode_injective d).ne_iff.mp hc₁),
    hdecEq, ite_eq_right hkey]

/-! ### Static IND-CPA game, uniform reduction, and security theorem -/

/-- Input bundle passed to the second stage (`distinguish`) of a `StaticAdversary`. -/
structure DistinguishInput (P : PairingGroupFamily) (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Generated BGW public key. -/
  pk : PublicKey P
  /-- Corrupted user secret keys (`[]` for `i ∈ S`, `bgwExtract sk i` for `i ∉ S`). -/
  corruptedKeys : List (List Bool)
  /-- Challenge ciphertext header. -/
  hdr : HeaderWord
  /-- Candidate session key (`bgwEncapKey` in real game, uniform target element in random). -/
  candKey : List Bool
  /-- Adversary state carried from `choose`. -/
  state : State

section
variable {State : Type}
/-- Bit-string encoding of `DistinguishInput P State` with `secParam` in unary (`encUnary`):
right-nested 6-part layout `(secParam, pk, corruptedKeys, hdr, candKey, state)` using
`encUnary`, `encPublicKey P`, `encList encBits`, `encHeaderWord`, `encBits`, and `encState`, with
every field except `state` framed. -/
enc_structure encDistinguishInput (P : PairingGroupFamily) (encState : State ↪ List Bool) :
    DistinguishInput P State where
  secParam : encUnary,
  pk : (encPublicKey P),
  corruptedKeys : (encList encBits),
  hdr : encHeaderWord,
  candKey : encBits,
  state : encState
end

/-- Two-stage static selective-set IND-CPA adversary against word-level BGW broadcast encryption. -/
structure StaticAdversary (P : PairingGroupFamily) where
  /-- State carried from target-set selection to distinguishing. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, d)` before `pk` is generated, select target receiver set bitmask `S` and
  internal state. -/
  choose : ℕ → P.G₀.Desc → ProbComp (List Bool × State)
  /-- Stage 2: distinguish a single real vs. random candidate key given
  `(n, pk, keys, hdr, key, st)`. -/
  distinguish : DistinguishInput P State → ProbComp Bool

/-- Uniform strict-PPT predicate on `StaticAdversary P`. -/
@[expose] def StaticAdversary.IsPPT {P : PairingGroupFamily} (A : StaticAdversary P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits A.encState)
    (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encDistinguishInput P A.encState) encBool A.distinguish

/-- Real-key static IND-CPA game for word-level BGW broadcast encryption. -/
@[expose] noncomputable def bgwRealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let (hdr, key) ← ProbComp.eval (bgwEncap P n pk S)
  ProbComp.eval (A.distinguish ⟨n, pk, bgwCorruptedKeys P sk S, hdr, key, st⟩)

/-- Random-key static real-or-random IND-CPA game for word-level BGW broadcast encryption:
samples a separate candidate key `z • P.GT.generator d` via `P.G₀.sampleExp n d`, which is
approximately uniform because the fixed fair-bit sampler cannot be exact uniform over every
group order (for example order `7`); the existing sampling-loss proof accounts for this gap. -/
@[expose] noncomputable def bgwRandomGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let (hdr, _) ← ProbComp.eval (bgwEncap P n pk S)
  let z ← ProbComp.eval (P.G₀.sampleExp n d)
  let key := P.GT.smul (d, z, P.GT.encode d (P.GT.generator d))
  ProbComp.eval (A.distinguish ⟨n, pk, bgwCorruptedKeys P sk S, hdr, key, st⟩)

/-- Original selective-set real-or-random static IND-CPA security notion for word-level BGW
broadcast encryption over `P`, parameterized by schedule `ℓ` and setup law `setup`: `choose`
receives descriptor `d` before `pk` is generated and stage 2 sees one candidate key in
`bgwRealGame` vs. `bgwRandomGame` (whereas Boneh–Gentry–Waters §2.1, Definitions 1–2 present
both candidates in random order). -/
@[expose] def StaticINDCPA (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : StaticAdversary P, A.IsPPT →
    Negligible fun n => Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n)

/-- Pure polynomial-time simulator mapping `(inp, S, rNat)` to the simulated BGW public key,
corrupted secret keys, and challenge header word. -/
noncomputable def bdheSimTuple (P : PairingGroupFamily) (inp : BDHEInput P)
    (S : List Bool) (rNat : ℕ) : PublicKey P × List (List Bool) × HeaderWord :=
  let d := inp.desc
  let ℓ := (inp.g₂Powers.drop 1).length
  let negR₁ := P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, inp.g₂Powers.getD 0 []))
  let sum₁ := bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound d) d inp.g₂Powers S ℓ 0 ℓ negR₁
  let vSim := P.G₁.smul (d, P.G₀.order d - 1, sum₁)
  let pkSim : PublicKey P := ⟨d, ℓ, inp.g₁Powers, inp.g₂Powers, vSim⟩
  let keysSim := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else
      let negInit := P.G₀.smul (d, P.G₀.order d - 1,
        P.G₀.smul (d, rNat, inp.g₁Powers.getD (i + 1) []))
      let sum₀ := bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d inp.g₁Powers S ℓ (1 + i) i negInit
      P.G₀.smul (d, P.G₀.order d - 1, sum₀)
  let hdrSim : HeaderWord := ⟨inp.hWord, P.G₁.smul (d, rNat, inp.hWord)⟩
  (pkSim, keysSim, hdrSim)

/-- Polynomial-time certificate for `bdheSimTuple`. -/
@[local fun_prop] theorem computableInPolyTime_bdheSimTuple (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {inp : γ → BDHEInput P} {S : γ → List Bool} {rNat : γ → ℕ}
    (hinp : ComputableInPolyTime inp encIn (encBDHEInput P))
    (hS : ComputableInPolyTime S encIn encBits)
    (hr : ComputableInPolyTime rNat encIn encNat) :
    ComputableInPolyTime (fun a => bdheSimTuple P (inp a) (S a) (rNat a))
      encIn (encProd (encPublicKey P) (encProd (encList encBits) encHeaderWord)) := by
  realize_ppt [bdheSimTuple]

/-- Uniform strict-PPT Decision `ℓ`-BDHE distinguisher built from a `StaticAdversary P`. -/
@[expose] noncomputable def bdheAdversary (P : PairingGroupFamily) (A : StaticAdversary P) :
    BDHEAdversary P := fun n inp => do
  let (S, st) ← A.choose n inp.desc
  let rNat ← P.G₀.sampleExp n inp.desc
  let (pkSim, keysSim, hdrSim) := bdheSimTuple P inp S rNat
  A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩

/-- If `A` is uniform strict-PPT, then `bdheAdversary P A` satisfies `BDHEAdversary.IsPPT`. -/
theorem isPPT_bdheAdversary (P : PairingGroupFamily) {A : StaticAdversary P} (hA : A.IsPPT) :
    (bdheAdversary P A).IsPPT := by
  rcases hA with ⟨hchoose, hdist⟩
  realize_ppt [BDHEAdversary.IsPPT, bdheAdversary]

/-- Uniform strict-PPT Decision `ℓ`-BDHE distinguisher built from a `StaticAdversary P` and sign
bit `flip : Bool`: runs `A.choose` and `A.distinguish` on a `bdheSimTuple` whose simulated `γ` is
re-shifted by `r₂ ← sampleNonzeroExp (n + 1) d` whenever `vSim(r₁) = P.G₁.encode d 0` (making `γ`
uniform nonzero within `1 / 2 ^ n`), and overrides the output with
`xor flip (inp.candWord == P.GT.encode d 0)` on degenerate challenge tuples (`α = 0` or `t = 0`). -/
@[expose] noncomputable def bdheSignedAdversary (P : PairingGroupFamily)
    (A : StaticAdversary P) (flip : Bool) : BDHEAdversary P := fun n inp => do
  let d := inp.desc
  let (S, st) ← A.choose n d
  let r₁ ← P.G₀.sampleExp (n + 1) d
  let r₂ ← P.G₀.sampleNonzeroExp (n + 1) d
  let t₁ := bdheSimTuple P inp S r₁
  let (pkSim, keysSim, hdrSim) :=
    if t₁.1.vWord == P.G₁.encode d 0 then bdheSimTuple P inp S (r₁ + r₂) else t₁
  let b ← A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩
  if inp.g₁Powers.getD 1 [] == P.G₀.encode d 0 || inp.hWord == P.G₁.encode d 0 then
    return xor flip (inp.candWord == P.GT.encode d 0)
  else
    return b

/-- If `A` is uniform strict-PPT, then `bdheSignedAdversary P A flip` satisfies
`BDHEAdversary.IsPPT` for each `flip : Bool`. -/
theorem isPPT_bdheSignedAdversary (P : PairingGroupFamily) {A : StaticAdversary P}
    (hA : A.IsPPT) (flip : Bool) : (bdheSignedAdversary P A flip).IsPPT := by
  rcases hA with ⟨hchoose, hdist⟩
  realize_ppt [BDHEAdversary.IsPPT, bdheSignedAdversary]

private theorem bdheSim_vSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (rNat : ℕ) (S : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₂P := P.G₁.toFamily.powerTable d ℓ α
    P.G₁.smul (d, P.G₀.order d - 1,
      bgwMaskSum P.G₁.toFamily (P.G₁.toFamily.elemLenBound d) d g₂P S ℓ 0 ℓ
        (P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, g₂P.getD 0 [])))) =
      P.G₁.encode d (γ • P.G₁.generator d) := by
  intro γ g₂P
  simp only [show g₂P.getD 0 [] = P.G₁.encode d (P.G₁.generator d) by
      simpa [g₂P] using P.G₁.toFamily.getD_powerTable d ℓ α (Nat.zero_le ℓ),
    P.G₁.smul_encode,
    bgwMaskSum_eq P.G₁.toFamily _ d (P.G₁.toFamily.length_encode_le_elemLenBound d) g₂P S ℓ 0 ℓ _
      (fun j => α ^ (ℓ - j) • P.G₁.generator d) (fun j _ _ _ =>
        P.G₁.toFamily.getD_powerTable d ℓ α (Nat.sub_le ℓ j)),
    Finset.filter_true_of_mem fun (j : Fin ℓ) _ => j.isLt.ne, ZMod.natCast_self_sub_one,
    neg_one_smul, neg_add, neg_neg, ← sub_eq_add_neg, γ, sub_smul, Finset.sum_smul]

private theorem bdheSim_keysSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (rNat : ℕ) (S : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₁P := bdheG₁Powers P d ℓ α
    ((List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.smul (d, P.G₀.order d - 1,
        bgwMaskSum P.G₀ (P.G₀.elemLenBound d) d g₁P S ℓ (1 + i) i
          (P.G₀.smul (d, P.G₀.order d - 1, P.G₀.smul (d, rNat, g₁P.getD (i + 1) []))))) =
    (List.range ℓ).map fun i =>
      if S.getD i false then [] else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d) := by
  intro γ g₁P
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  split_ifs with hSi
  · rfl
  · simp only [show g₁P.getD (i + 1) [] = P.G₀.encode d (α ^ (i + 1) • P.G₀.generator d) from
        getD_bdheG₁Powers P d ℓ α (k := i + 1) (by omega) (by omega),
      P.G₀.smul_encode,
      bgwMaskSum_eq P.G₀ _ d (P.G₀.length_encode_le_elemLenBound d) g₁P S ℓ (1 + i) i _
        (fun j => α ^ (ℓ + 1 + i - j) • P.G₀.generator d) (fun j hj _ hne => by
          simpa [show ℓ + (1 + i) - j = ℓ + 1 + i - j by omega, pkPow] using
            getD_bdheG₁Powers P d ℓ α (k := ℓ + (1 + i) - j) (by omega) (by omega)),
      Finset.filter_true_of_mem (s := targetSet S ℓ) (p := fun j : Fin ℓ => j.val ≠ i)
        fun j hj hEq => hSi (hEq ▸ (Finset.mem_filter.mp hj).2),
      ZMod.natCast_self_sub_one, neg_add, neg_neg, neg_one_mul, neg_smul, one_smul,
      ← sub_eq_add_neg, γ, sub_mul, sub_smul, smul_smul, Finset.sum_mul, Finset.sum_smul]
    refine congrArg (fun x => P.G₀.encode d (_ - x)) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← pow_add, show ℓ - j.val + (i + 1) = ℓ + 1 + i - j.val by omega]

private theorem bdheSimTuple_eq_real (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α t : ZMod (P.G₀.order d)) (rNat : ℕ) (S candWord : List Bool) :
    let γ : ZMod (P.G₀.order d) :=
      (rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let inp : BDHEInput P :=
      ⟨d, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (t • P.G₁.generator d), candWord⟩
    let pk : PublicKey P :=
      ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        P.G₁.encode d (γ • P.G₁.generator d)⟩
    let keys := (List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
    let hdr : HeaderWord :=
      ⟨P.G₁.encode d (t • P.G₁.generator d),
        P.G₁.encode d (t • (γ • P.G₁.generator d +
          ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
    bdheSimTuple P inp S rNat = (pk, keys, hdr) := by
  intro γ inp pk keys hdr
  simp only [bdheSimTuple, show (inp.g₂Powers.drop 1).length = ℓ by simp [inp], Prod.mk.injEq]
  refine ⟨by simpa [pk, inp] using bdheSim_vSim_eq P d ℓ α rNat S,
    bdheSim_keysSim_eq P d ℓ α rNat S, ?_⟩
  simp only [inp, hdr, HeaderWord.mk.injEq, P.G₁.smul_encode, γ, sub_smul, pkPow, Finset.sum_smul,
    sub_add_cancel, true_and]
  rw [smul_smul, mul_comm _ t, ← smul_smul]

private noncomputable def bgwEvalTuple (P : PairingGroupFamily) (ℓ n : ℕ) (d : P.G₀.Desc)
    (A : StaticAdversary P) (S : List Bool) (st : A.State)
    (α γ t : ZMod (P.G₀.order d)) (candWord : List Bool) : Game :=
  let pk : PublicKey P :=
    ⟨d, ℓ, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
      P.G₁.encode d (γ • P.G₁.generator d)⟩
  let keys := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
  let hdr : HeaderWord :=
    ⟨P.G₁.encode d (t • P.G₁.generator d),
      P.G₁.encode d (t • (γ • P.G₁.generator d +
        ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
  ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, candWord, st⟩)

private theorem bdheAdversary_eval_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (A : StaticAdversary P) (α t : ZMod (P.G₀.order d)) (candWord : List Bool) :
    ProbComp.eval (bdheAdversary P A n ⟨d, bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
      P.G₁.encode d (t • P.G₁.generator d), candWord⟩) =
    (ProbComp.eval (A.choose n d)).bind fun p =>
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
      bgwEvalTuple P ℓ n d A p.1 p.2 α
        ((rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet p.1 ℓ, α ^ (ℓ - j.val))
        t candWord := by
  simp only [bdheAdversary, ProbComp.eval_bind]
  peel_binds p rNat
  rw [bdheSimTuple_eq_real P d ℓ α t rNat p.1 candWord]
  rfl

private noncomputable def bgwIdealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let p ← ProbComp.eval (A.choose n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let cand ← sampleCand d α t
  bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t cand

private theorem advantage_bgwIdeal_bdhe_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ)
    (sampleCand : ∀ d : P.G₀.Desc, ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool)) :
    Game.advantage (bgwIdealGame P ℓ setup A sampleCand n)
      (do
        let d ← setup n
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        let inp : BDHEInput P :=
          ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
            P.G₁.encode d (t • P.G₁.generator d), cand⟩
        ProbComp.eval (bdheAdversary P A n inp)) ≤ 1 / 2 ^ n := by
  unfold bgwIdealGame
  peel_binds d
  simp only [rhl_inline, bdheAdversary_eval_eq]
  generalize bgwEvalTuple P (ℓ n) n d A = k
  rhl_swap left p after cand
  rhl_swap left γ after p
  peel_binds α t cand p
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv
      (Equiv.subRight (∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val))),
    Game.advantage_comm]
  simpa only [Function.comp_def, Equiv.subRight_apply] using
    P.G₀.advantage_bind_sampleExp_le n d fun r =>
      k p.1 p.2 α (r - ∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val)) t cand

private noncomputable def bgwUnitIdealFiber (P : PairingGroupFamily) (ℓ n : ℕ)
    (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (d : P.G₀.Desc) : Game := do
  let p ← ProbComp.eval (A.choose n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let cand ← sampleCand d α t
  bgwEvalTuple P ℓ n d A p.1 p.2 α γ t cand

private noncomputable def bgwUnitIdealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) : Game :=
  (setup n).bind (bgwUnitIdealFiber P (ℓ n) n A sampleCand)

private theorem advantage_bind_sampleNonzeroExp_triple_units_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
          (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun c =>
            k (a : ZMod (F.order d)) (b : ZMod (F.order d)) (c : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun β =>
          (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun γ => k α β γ) ≤
      3 / (2 : ℝ≥0) ^ n := by
  let U := PMF.uniformOfFintype (ZMod (F.order d))ˣ
  game_trans [U.bind fun α => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun c =>
        k α (b : ZMod (F.order d)) (c : ZMod (F.order d)),
    U.bind fun α => U.bind fun β => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun c =>
      k α β (c : ZMod (F.order d))]
  · exact F.advantage_bind_sampleNonzeroExp_units_le n d fun α =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun b =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun c =>
          k α (b : ZMod (F.order d)) (c : ZMod (F.order d))
  · peel_binds α
    exact F.advantage_bind_sampleNonzeroExp_units_le n d fun β =>
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun c => k α β (c : ZMod (F.order d))
  · peel_binds α β
    exact F.advantage_bind_sampleNonzeroExp_units_le n d (k α β)
  · ring_nf
    exact le_rfl

private theorem advantage_bgwReal_unitIdeal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (n : ℕ) (hℓ : 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) :
    Game.advantage (bgwRealGame P ℓ setup A n)
      (bgwUnitIdealGame P ℓ setup A (fun d α t =>
        pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n)
          α t))) n) ≤ 3 / (2 : ℝ≥0) ^ n := by
  unfold bgwRealGame bgwUnitIdealGame bgwUnitIdealFiber
  peel_binds d p
  simpa only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, bgwEvalTuple, bgwCorruptedKeys,
    bgwExtract_eq, bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
    P.G₁.smul_encode, bgwEncapHeader_eq, bgwEncapKey_eq P d hℓ, encHeader] using
    advantage_bind_sampleNonzeroExp_triple_units_le P.G₀ n d fun α γ t => bgwEvalTuple P (ℓ n) n
      d A p.1 p.2 α γ t (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d)
        (P.G₁.generator d) (ℓ n) α t))

private theorem advantage_bgwRandom_unitIdeal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) :
    Game.advantage (bgwRandomGame P ℓ setup A n)
      (bgwUnitIdealGame P ℓ setup A (fun d _ _ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
          P.GT.encode d (z • P.GT.generator d)) n) ≤ 4 / (2 : ℝ≥0) ^ n := by
  unfold bgwRandomGame bgwUnitIdealGame bgwUnitIdealFiber
  peel_binds d p
  let U := PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
  let f α γ t := (ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
    bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t
      (P.GT.encode d ((zNat : ZMod (P.G₀.order d)) • P.GT.generator d))
  game_trans [U.bind fun α => U.bind fun γ => U.bind fun t => f α γ t]
  · simpa only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind, bgwEvalTuple, bgwCorruptedKeys,
      bgwExtract_eq, bgwPk₁Table_eq_bdheG₁Powers, P.G₁.toFamily.powerTableWord_eq_powerTable,
      P.G₁.smul_encode, P.GT.smul_encode, bgwEncapHeader_eq, encHeader, f] using
      advantage_bind_sampleNonzeroExp_triple_units_le P.G₀ n d f
  · peel_binds α γ t
    simpa only [f, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def] using
      P.G₀.advantage_bind_sampleExp_le n d fun z =>
        bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t (P.GT.encode d (z • P.GT.generator d))
  · ring_nf
    exact le_rfl

private theorem advantage_unitIdeal_ideal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ)
    (sc : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool)) :
    Game.advantage (bgwUnitIdealGame P ℓ setup A sc n) (bgwIdealGame P ℓ setup A sc n) ≤
      3 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  unfold bgwUnitIdealGame bgwUnitIdealFiber bgwIdealGame
  simpa only [zero_add, PMF.monad_bind_eq_bind] using
    P.G₀.advantage_bind_le_add_mul_expected_inv_order (setup n) 0 3 _ _ fun d _ => by
      peel_binds p
      let U := PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let k α γ t := (sc d α t).bind fun c => bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t c
      game_trans [U.bind fun α => (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun t => k α γ t,
        U.bind fun α => U.bind fun γ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun t => k α γ t]
      · exact P.G₀.advantage_bind_uniform_units_le d fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun t => k α γ t
      · peel_binds α
        exact P.G₀.advantage_bind_uniform_units_le d fun γ =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun t => k α γ t
      · peel_binds α γ
        exact P.G₀.advantage_bind_uniform_units_le d (k α γ)
      · ring_nf
        exact le_rfl

/-- Quantitative security reduction for word-level BGW broadcast encryption: any `StaticAdversary P`
advantage between `bgwRealGame` and `bgwRandomGame` is bounded by the `DecisionBDHEHard` advantage
of `bdheAdversary P A`, plus `12` times the `DecisionBDHEHard` advantage of
`bdheZeroDistinguisher P` (accounting for nonzero exponent draws via
`expected_inv_order_le_two_mul_advantage_bdhe`), plus `9 / 2 ^ n`. -/
theorem advantage_bgwGame_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) :
    Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n) ≤
      Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) +
        12 * Game.advantage (bdheRealGame P ℓ setup (bdheZeroDistinguisher P) n)
          (bdheRandomGame P ℓ setup (bdheZeroDistinguisher P) n) + 9 / 2 ^ n := by
  let realCand (d : P.G₀.Desc) (α t : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t))
  let randCand (d : P.G₀.Desc) (_ _ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z => P.GT.encode d (z • P.GT.generator d)
  have hrealB : Game.advantage (bgwIdealGame P ℓ setup A realCand n)
      (bdheRealGame P ℓ setup (bdheAdversary P A) n) ≤ 1 / 2 ^ n := by
    simpa only [bdheRealGame, realCand, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind] using advantage_bgwIdeal_bdhe_le P ℓ setup A n realCand
  have hrandB : Game.advantage (bgwIdealGame P ℓ setup A randCand n)
      (bdheRandomGame P ℓ setup (bdheAdversary P A) n) ≤ 1 / 2 ^ n := by
    simpa only [bdheRandomGame, randCand, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def] using advantage_bgwIdeal_bdhe_le P ℓ setup A n randCand
  have htri : Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n) ≤
      Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) +
        6 * (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal + 9 / 2 ^ n := by
    game_trans [bgwUnitIdealGame P ℓ setup A realCand n, bgwIdealGame P ℓ setup A realCand n,
      bdheRealGame P ℓ setup (bdheAdversary P A) n, bdheRandomGame P ℓ setup (bdheAdversary P A) n,
      bgwIdealGame P ℓ setup A randCand n, bgwUnitIdealGame P ℓ setup A randCand n] using
      [advantage_bgwReal_unitIdeal_le P ℓ n hℓ setup A,
        advantage_unitIdeal_ideal_le P ℓ setup A n realCand, hrealB, le_rfl, hrandB,
        advantage_unitIdeal_ideal_le P ℓ setup A n randCand,
        advantage_bgwRandom_unitIdeal_le P ℓ setup A n]
  have h6 := mul_le_mul_of_nonneg_left (expected_inv_order_le_two_mul_advantage_bdhe P ℓ setup n)
    (show (0 : ℝ≥0) ≤ 6 by positivity)
  rw [← mul_assoc] at h6
  exact htri.trans (add_le_add
    (add_le_add le_rfl (by simpa [show (6 : ℝ≥0) * 2 = 12 by norm_num] using h6)) le_rfl)

/-! ### Exact `9 / 2 ^ n` sign-calibrated reduction (`bdheSignedAdversary`) -/

private theorem uniform_shift_resample_units {q : ℕ} [Fact q.Prime] (c : ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r₁ =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r₂ =>
        PMF.pure (if r₁ - c = 0 then r₁ + (r₂ : ZMod q) - c else r₁ - c)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).map Units.val := by
  have hqp : q.Prime := Fact.out
  trans ((PMF.uniformOfFintype (ZMod q)).bind fun u =>
    if u = 0 then (PMF.uniformOfFintype (ZMod q)ˣ).map Units.val else PMF.pure u)
  · relabel_uniform ← (Equiv.addRight c) with r₁
    by_cases h : r₁ = 0 <;> simp [h, PMF.map, PMF.bind_const, Function.comp_def]
  ext y
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  simp only [PMF.uniformOfFintype_apply, ZMod.card, ↓reduceIte]
  by_cases hy : y = 0
  · rw [hy, PMF.map_apply, tsum_fintype,
      Finset.sum_eq_zero fun u _ => by simp [Ne.symm (Units.ne_zero u)], mul_zero, zero_add]
    exact Finset.sum_eq_zero fun u hu => by simp [Finset.ne_of_mem_erase hu, eq_comm]
  · rw [Finset.sum_eq_single y (fun u hu h => by simp [Finset.ne_of_mem_erase hu, Ne.symm h])
      (fun h => (h (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩)).elim)]
    simp only [hy, ↓reduceIte, PMF.pure_apply_self, mul_one, PMF.map_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, Nat.totient_prime hqp]
    rw [Finset.sum_eq_single (Units.mk0 y hy)
      (fun u _ h => ite_eq_right fun e => h (Units.ext e.symm))
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hq : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
    have hm : ((q - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hqp.one_lt)
    simp only [Units.val_mk0, ↓reduceIte]
    rw [← ENNReal.mul_right_inj hq (ENNReal.natCast_ne_top _), mul_add, ← mul_assoc,
      ENNReal.mul_inv_cancel hq (ENNReal.natCast_ne_top _), one_mul,
      show (q : ℝ≥0∞) = 1 + ↑(q - 1) by exact_mod_cast (Nat.add_sub_of_le hqp.one_le).symm,
      add_mul, one_mul, ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top _), add_comm]

private noncomputable def bdheSignedIdealFiber (P : PairingGroupFamily) (ℓ n : ℕ)
    (A : StaticAdversary P) (flip : Bool)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (d : P.G₀.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let cand ← sampleCand d α t
  if α = 0 ∨ t = 0 then
    PMF.pure (xor flip (cand == P.GT.encode d 0))
  else
    let p ← ProbComp.eval (A.choose n d)
    let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
    bgwEvalTuple P ℓ n d A p.1 p.2 α γ t cand

private noncomputable def bdheSignedIdealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (flip : Bool)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) : Game :=
  (setup n).bind (bdheSignedIdealFiber P (ℓ n) n A flip sampleCand)

private theorem advantage_bdheSigned_ideal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (n : ℕ) (hℓ : 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (flip : Bool)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool)) :
    Game.advantage
      (do
        let d ← setup n
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        let inp : BDHEInput P :=
          ⟨d, bdheG₁Powers P d (ℓ n) α, P.G₁.toFamily.powerTable d (ℓ n) α,
            P.G₁.encode d (t • P.G₁.generator d), cand⟩
        ProbComp.eval (bdheSignedAdversary P A flip n inp))
      (bdheSignedIdealGame P ℓ setup A flip sampleCand n) ≤ 1 / (2 : ℝ≥0) ^ n := by
  unfold bdheSignedIdealGame bdheSignedIdealFiber
  peel_binds d α t cand
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hdegen : ((bdheG₁Powers P d (ℓ n) α).getD 1 [] == P.G₀.encode d 0 ||
      P.G₁.encode d (t • P.G₁.generator d) == P.G₁.encode d 0) = decide (α = 0 ∨ t = 0) := by
    rw [getD_bdheG₁Powers P d (ℓ n) α (k := 1) (by omega) (by omega), Bool.eq_iff_iff]
    simp [pkPow, (P.G₀.encode_injective d).eq_iff, (P.G₁.encode_injective d).eq_iff,
      P.G₀.generator_ne_zero, P.G₁.generator_ne_zero]
  by_cases h0 : α = 0 ∨ t = 0
  · simp only [bdheSignedAdversary, ProbComp.eval_bind, ProbComp.eval_pure, hdegen, h0,
      decide_true, ↓reduceIte, PMF.bind_const, Game.advantage_self, zero_le]
  · simp only [bdheSignedAdversary, ProbComp.eval_bind, ProbComp.eval_pure, hdegen, h0,
      decide_false, Bool.false_eq_true, ↓reduceIte, PMF.bind_pure, PMF.monad_bind_eq_bind]
    peel_binds p
    set c : ZMod (P.G₀.order d) := ∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val)
    let eval γ := bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t cand
    let k (r₁ r₂ : ZMod (P.G₀.order d)) := eval (if r₁ - c = 0 then r₁ + r₂ - c else r₁ - c)
    let f r₁ := (ProbComp.eval (P.G₀.sampleNonzeroExp (n + 1) d)).bind fun r₂ => k r₁ r₂
    refine (congrArg₂ Game.advantage
      (x' := (ProbComp.eval (P.G₀.sampleExp (n + 1) d)).bind fun r₁ => f r₁)
      ?_ ((PMF.bind_map _ Units.val eval).symm.trans
        (congrArg (PMF.bind · eval) (uniform_shift_resample_units c).symm))).trans_le ?_
    · exact congrArg _ (funext fun r₁ => congrArg _ (funext fun r₂ => by
        by_cases hrc : (r₁ : ZMod (P.G₀.order d)) - c = 0 <;> simp [k, eval,
          bdheSimTuple_eq_real, hrc, bgwEvalTuple, c, Nat.cast_add,
          (P.G₁.encode_injective d).eq_iff, P.G₁.generator_ne_zero]))
    · simp only [PMF.bind_bind, PMF.pure_bind]
      game_trans [(PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind f]
      · exact P.G₀.advantage_bind_sampleExp_le (n + 1) d f
      · peel_binds r₁
        exact P.G₀.advantage_bind_sampleNonzeroExp_units_le (n + 1) d (k r₁)
      · rw [← add_div, one_add_one_eq_two, pow_succ', div_mul_eq_div_div, div_self two_ne_zero]

private theorem uniform_zmod_pair_bind_apply_true {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ZMod q → Game) (c : ℝ≥0∞)
    (h0 : ∀ α t : ZMod q, α = 0 ∨ t = 0 → g α t true = c) :
    (((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun t => g α t) true).toReal =
      (((q - 1 : ℕ) : ℝ) / q) ^ 2 *
        (((PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun t => g α t) true).toReal +
      (1 - (((q - 1 : ℕ) : ℝ) / q) ^ 2) * c.toReal := by
  have hqp : q.Prime := Fact.out
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hqp.pos
  have hqm1pos : (0 : ℝ) < (q - 1 : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqp.one_lt)
  have hsplit (f : ZMod q → ℝ) : ∑ x : ZMod q, f x = f 0 + ∑ u : (ZMod q)ˣ, f u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    exact congrArg (f 0 + ·) (Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  have hbind {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ι → Game) :
      (((PMF.uniformOfFintype ι).bind fun a => (PMF.uniformOfFintype ι).bind fun b =>
        f a b) true).toReal =
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ a : ι, ∑ b : ι, (f a b true).toReal := by
    simp only [PMF.bind_apply_toReal, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
    ennreal_to_real
    ring
  rw [hbind (ι := ZMod q), hbind (ι := (ZMod q)ˣ), ZMod.card, ZMod.card_units_eq_totient,
    Nat.totient_prime hqp, hsplit (fun α => ∑ t : ZMod q, (g α t true).toReal)]
  have hzero : ∑ t : ZMod q, (g 0 t true).toReal = (q : ℝ) * c.toReal := by
    simp [h0 0 _ (Or.inl rfl)]
  have hcol : ∑ α : (ZMod q)ˣ, (g α 0 true).toReal = ((q - 1 : ℕ) : ℝ) * c.toReal := by
    simp [h0 _ 0 (Or.inr rfl), ZMod.card_units_eq_totient, Nat.totient_prime hqp]
  simp_rw [hzero, hsplit (fun t => (g _ t true).toReal)]
  rw [Finset.sum_add_distrib, hcol]
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hqp.one_le, Nat.cast_one]
  field_simp [hqpos.ne', hqm1pos.ne']
  rw [hqsub]
  ring

private theorem advantage_point_uniform_le {α : Type*} [Fintype α] [Nonempty α]
    (k : α → Game) (a : α) :
    Game.advantage (k a) ((PMF.uniformOfFintype α).bind k) ≤ 1 - (Fintype.card α : ℝ≥0)⁻¹ := by
  classical
  rw [← PMF.bind_const (PMF.uniformOfFintype α) (k a)]
  refine (Game.advantage_bind_uniformOfFintype_le_avg (fun _ => k a) k).trans ?_
  have hsum : ∑ z : α, Game.advantage (k a) (k z) ≤ (Fintype.card α : ℝ≥0) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Game.advantage_self, zero_add]
    exact (Finset.sum_le_sum fun _ _ => Game.advantage_le_one _ _).trans_eq
      (by simp [Finset.card_erase_of_mem])
  exact (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq (by
    rw [tsub_div, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_div])

private theorem bdheSignedIdeal_fiber_toReal (P : PairingGroupFamily) (ℓ n : ℕ)
    (d : P.G₀.Desc) (A : StaticAdversary P) (flip : Bool)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (c : ℝ≥0∞)
    (hc : ∀ α t : ZMod (P.G₀.order d), α = 0 ∨ t = 0 →
      ((sampleCand d α t).bind fun cand =>
        PMF.pure (xor flip (cand == P.GT.encode d 0))) true = c) :
    (bdheSignedIdealFiber P ℓ n A flip sampleCand d true).toReal =
      (((P.G₀.order d - 1 : ℕ) : ℝ) / P.G₀.order d) ^ 2 *
        (bgwUnitIdealFiber P ℓ n A sampleCand d true).toReal +
      (1 - (((P.G₀.order d - 1 : ℕ) : ℝ) / P.G₀.order d) ^ 2) * c.toReal := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine (uniform_zmod_pair_bind_apply_true (q := P.G₀.order d)
    (fun α t => (sampleCand d α t).bind fun cand =>
      if α = 0 ∨ t = 0 then PMF.pure (xor flip (cand == P.GT.encode d 0))
      else (ProbComp.eval (A.choose n d)).bind fun p =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
          bgwEvalTuple P ℓ n d A p.1 p.2 α γ t cand)
    c fun α t h0 => by simpa only [h0, ↓reduceIte] using hc α t h0).trans ?_
  congr 4
  simp only [bgwUnitIdealFiber, PMF.monad_bind_eq_bind, Units.ne_zero, or_self, ↓reduceIte]
  rhl_swap left p to_front
  rhl_swap left γ after α

private theorem bind_sub_le_of_pointwise {α : Type*} (μ : PMF α) (g₁ g₂ h₁ h₂ : α → Game)
    (h : ∀ a, (g₁ a true).toReal - (g₂ a true).toReal ≤ (h₁ a true).toReal - (h₂ a true).toReal) :
    ((μ.bind g₁) true).toReal - ((μ.bind g₂) true).toReal ≤
      ((μ.bind h₁) true).toReal - ((μ.bind h₂) true).toReal := by
  have hsum (k : α → Game) : Summable fun a => (μ a).toReal * (k a true).toReal :=
    (PMF.summable_toReal μ).of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) fun a =>
        mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.toReal_apply_le_one _ _)
  simp_rw [PMF.bind_apply_toReal_tsum]
  rw [← (hsum g₁).tsum_sub (hsum g₂), ← (hsum h₁).tsum_sub (hsum h₂)]
  exact Summable.tsum_le_tsum (fun a => by
      simpa only [mul_sub] using mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)
    ((hsum g₁).sub (hsum g₂)) ((hsum h₁).sub (hsum h₂))

private theorem bdheSignedIdeal_fiber_sub_le (P : PairingGroupFamily) (ℓ n : ℕ)
    (d : P.G₀.Desc) (A : StaticAdversary P) (flip : Bool) :
    let realCand (d : P.G₀.Desc) (α t : ZMod (P.G₀.order d)) : PMF (List Bool) :=
      pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ α t))
    let randCand (d : P.G₀.Desc) (_ _ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z => P.GT.encode d (z • P.GT.generator d)
    let f := bgwUnitIdealFiber P ℓ n A
    let s := bdheSignedIdealFiber P ℓ n A flip
    if flip then
      (f randCand d true).toReal - (f realCand d true).toReal ≤
        (s randCand d true).toReal - (s realCand d true).toReal
    else
      (f realCand d true).toReal - (f randCand d true).toReal ≤
        (s realCand d true).toReal - (s randCand d true).toReal := by
  intro realCand randCand f s
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set q := P.G₀.order d
  have hsp (g : Game) : (g.succProbability : ℝ) = (g true).toReal := rfl
  have hrand : ((randCand d 0 0).bind fun c =>
      PMF.pure (xor flip (c == P.GT.encode d 0))) true =
      if flip then 1 - (q : ℝ≥0∞)⁻¹ else (q : ℝ≥0∞)⁻¹ := by
    rw [show (randCand d 0 0).bind _ = (PMF.uniformOfFintype (ZMod q)).map
        fun z => xor flip (decide (z = 0)) by
      rw [PMF.bind_map, ← PMF.bind_pure_comp]
      refine congrArg (PMF.map · _) (funext fun z => congrArg (xor flip) ?_)
      rw [Bool.eq_iff_iff]
      simp [(P.GT.encode_injective d).eq_iff, P.GT.generator_ne_zero]]
    cases flip <;> simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte,
      Cslib.Probability.PMF.map_not_true, Cslib.Probability.PMF.map_decide_eq_apply_true,
      PMF.uniformOfFintype_apply, ZMod.card]
  have hsR := bdheSignedIdeal_fiber_toReal P ℓ n d A flip realCand (if flip then 0 else 1)
    fun α t h0 => by
      rcases h0 with rfl | rfl <;> cases flip <;>
        simp [realCand, sessionKey, zero_pow (Nat.succ_ne_zero ℓ)]
  have hsD := bdheSignedIdeal_fiber_toReal P ℓ n d A flip randCand
    (if flip then 1 - (q : ℝ≥0∞)⁻¹ else (q : ℝ≥0∞)⁻¹) fun _ _ _ => hrand
  have habs : |(f realCand d true).toReal - (f randCand d true).toReal| ≤ 1 - (q : ℝ)⁻¹ := by
    have hb : Game.advantage (f realCand d) (f randCand d) ≤ 1 - (q : ℝ≥0)⁻¹ := by
      unfold f bgwUnitIdealFiber
      peel_binds p α γ t
      simpa only [realCand, randCand, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
        PMF.bind_map, Function.comp_def, sessionKey, P.pair_generator, ZMod.card] using
        advantage_point_uniform_le (fun z => bgwEvalTuple P ℓ n d A p.1 p.2 α γ t
          (P.GT.encode d (z • P.GT.generator d))) ((t : ZMod q) * (α : ZMod q) ^ (ℓ + 1))
    simpa only [Game.coe_advantage, hsp, NNReal.coe_sub (inv_le_one_of_one_le₀
      (show (1 : ℝ≥0) ≤ q by exact_mod_cast (P.G₀.prime_order d).one_le)),
      NNReal.coe_one, NNReal.coe_inv, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hb
  have hw : (((q - 1 : ℕ) : ℝ) / q) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one
    (Nat.cast_pos.mpr (P.G₀.prime_order d).pos)).mpr (Nat.cast_le.mpr (Nat.sub_le q 1)))
  have hqle : (q : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast (P.G₀.prime_order d).one_le)
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsR hsD ⊢ <;>
    ennreal_to_real at hsR hsD <;> nlinarith [abs_le.mp habs]

/-- Sign-calibrated quantitative security reduction for word-level BGW broadcast encryption with
exact `9 / 2 ^ n` sampling loss (zero `1 / q` overhead): any `StaticAdversary P` advantage
between `bgwRealGame` and `bgwRandomGame` is bounded by the maximum of the Decision `ℓ`-BDHE
advantages of `bdheSignedAdversary P A false` and `bdheSignedAdversary P A true` plus
`9 / 2 ^ n`. -/
theorem advantage_bgwGame_le_max_signed (P : PairingGroupFamily) (ℓ : ℕ → ℕ) (n : ℕ)
    (hℓ : 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) :
    Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n) ≤
      max
        (Game.advantage (bdheRealGame P ℓ setup (bdheSignedAdversary P A false) n)
          (bdheRandomGame P ℓ setup (bdheSignedAdversary P A false) n))
        (Game.advantage (bdheRealGame P ℓ setup (bdheSignedAdversary P A true) n)
          (bdheRandomGame P ℓ setup (bdheSignedAdversary P A true) n)) + 9 / 2 ^ n := by
  let realCand (d : P.G₀.Desc) (α t : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t))
  let randCand (d : P.G₀.Desc) (_ _ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z => P.GT.encode d (z • P.GT.generator d)
  have hsp (g : Game) : (g.succProbability : ℝ) = (g true).toReal := rfl
  have hideal : Game.advantage (bgwUnitIdealGame P ℓ setup A realCand n)
      (bgwUnitIdealGame P ℓ setup A randCand n) ≤
      max (Game.advantage (bdheSignedIdealGame P ℓ setup A false realCand n)
            (bdheSignedIdealGame P ℓ setup A false randCand n))
          (Game.advantage (bdheSignedIdealGame P ℓ setup A true realCand n)
            (bdheSignedIdealGame P ℓ setup A true randCand n)) := by
    have h1 := bind_sub_le_of_pointwise (setup n) _ _ _ _ fun d =>
      bdheSignedIdeal_fiber_sub_le P (ℓ n) n d A false
    have h2 := bind_sub_le_of_pointwise (setup n) _ _ _ _ fun d =>
      bdheSignedIdeal_fiber_sub_le P (ℓ n) n d A true
    rw [← NNReal.coe_le_coe, NNReal.coe_max, Game.coe_advantage, Game.coe_advantage,
      Game.coe_advantage, hsp, hsp, hsp, hsp, hsp, hsp, abs_le]
    dsimp only [bgwUnitIdealGame, bdheSignedIdealGame]
    set a := (((setup n).bind (bdheSignedIdealFiber P (ℓ n) n A false realCand)) true).toReal -
      (((setup n).bind (bdheSignedIdealFiber P (ℓ n) n A false randCand)) true).toReal
    set b := (((setup n).bind (bdheSignedIdealFiber P (ℓ n) n A true realCand)) true).toReal -
      (((setup n).bind (bdheSignedIdealFiber P (ℓ n) n A true randCand)) true).toReal
    exact ⟨by linarith [neg_abs_le b, le_max_right |a| |b|],
      by linarith [le_abs_self a, le_max_left |a| |b|]⟩
  have hflip (flip : Bool) : Game.advantage (bdheSignedIdealGame P ℓ setup A flip realCand n)
      (bdheSignedIdealGame P ℓ setup A flip randCand n) ≤
      Game.advantage (bdheRealGame P ℓ setup (bdheSignedAdversary P A flip) n)
        (bdheRandomGame P ℓ setup (bdheSignedAdversary P A flip) n) + 2 / (2 : ℝ≥0) ^ n := by
    have hr : Game.advantage (bdheSignedIdealGame P ℓ setup A flip realCand n)
        (bdheRealGame P ℓ setup (bdheSignedAdversary P A flip) n) ≤ 1 / (2 : ℝ≥0) ^ n := by
      rw [Game.advantage_comm]
      simpa only [bdheRealGame, realCand, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.pure_bind] using advantage_bdheSigned_ideal_le P ℓ n hℓ setup A flip realCand
    have hd : Game.advantage (bdheRandomGame P ℓ setup (bdheSignedAdversary P A flip) n)
        (bdheSignedIdealGame P ℓ setup A flip randCand n) ≤ 1 / (2 : ℝ≥0) ^ n := by
      simpa only [bdheRandomGame, randCand, PMF.monad_bind_eq_bind, PMF.bind_map,
        Function.comp_def] using advantage_bdheSigned_ideal_le P ℓ n hℓ setup A flip randCand
    game_trans [bdheRealGame P ℓ setup (bdheSignedAdversary P A flip) n,
      bdheRandomGame P ℓ setup (bdheSignedAdversary P A flip) n] using [hr, le_rfl, hd]
  game_trans [bgwUnitIdealGame P ℓ setup A realCand n, bgwUnitIdealGame P ℓ setup A randCand n]
    using [advantage_bgwReal_unitIdeal_le P ℓ n hℓ setup A,
      hideal.trans (max_le ((hflip false).trans (add_le_add (le_max_left _ _) le_rfl))
        ((hflip true).trans (add_le_add (le_max_right _ _) le_rfl))),
      advantage_bgwRandom_unitIdeal_le P ℓ setup A n]

/-- Original asymmetric word-level selective-set real-or-random static IND-CPA step under the
novel assumption `DecisionBDHEHard P setup` (tracking issue `#5293`, and **not** the cited
Boneh–Gentry–Waters CRYPTO 2005 theorem over symmetric fixed groups): for every polynomially
bounded user-count schedule `ℓ` with `1 ≤ ℓ n`, word-level BGW broadcast encryption satisfies
`StaticINDCPA P ℓ setup`. -/
theorem DecisionBDHEHard.staticIndCpa {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (hbdhe : DecisionBDHEHard P setup) {ℓ : ℕ → ℕ} (hpoly : PolynomiallyBounded ℓ)
    (hℓ : ∀ n, 1 ≤ ℓ n) : StaticINDCPA P ℓ setup := by
  intro A hA
  have hbdhe₁ := hbdhe ℓ hpoly hℓ (bdheAdversary P A) (isPPT_bdheAdversary P hA)
  have hbdhe₀ := hbdhe ℓ hpoly hℓ (bdheZeroDistinguisher P) (isPPT_bdheZeroDistinguisher P)
  negligible using fun n => advantage_bgwGame_le P ℓ n (hℓ n) setup A

end Cslib.Crypto.BGWBroadcastEnc
