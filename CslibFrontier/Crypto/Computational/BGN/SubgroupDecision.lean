/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.BGN
public import CslibFrontier.Crypto.Computational.DiscreteLog.CyclicGroupFamily
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PolyTime

/-!
# Composite-order pairing groups and the Subgroup Decision assumption

This module defines composite-order pairing group families (`Cslib.Crypto.BGN.GroupFamily`) with
a total polynomial-time parameter decoder, a canonical polynomial-time source group decoder
(`decodeG`, `isElemG`), a canonical target group decoder (`decodeT`, `isElemGT`), and
polynomial-time group/pairing operations, factor descriptors (`Cslib.Crypto.BGN.KeyDesc`)
connecting to `Cslib.Crypto.BGN.Params`, and the Subgroup Decision hardness assumption
(`Cslib.Crypto.BGN.SubgroupDecisionHard`).

In Boneh–Goh–Nissim (TCC 2005), a composite-order bilinear group has public order `n = q₁ * q₂`
for two distinct secret prime factors `q₁` and `q₂`, a source group `G` of order `n`, a target
group `GT` of order `n`, and a bilinear pairing `pair : G →ₗ[ZMod n] G →ₗ[ZMod n] GT`.
The Subgroup Decision assumption asks a uniform strict PPT distinguisher, given the public group
parameters `d` (without `q₁` or `q₂`) and a challenge element `x : G`, to distinguish a uniform
element of the `q₁`-order subgroup `⟨q₂ • g⟩` from a uniform element of the full group `G`.

## Main definitions

* `Cslib.Crypto.BGN.GroupFamily`: composite-order cyclic pairing group family with polynomial-time
  operations, a total polynomial-time decoder for the public group parameters, a canonical
  polynomial-time recognizable source group decoder, and a canonical target group decoder.
* `Cslib.Crypto.BGN.GroupFamily.isElemG`, `Cslib.Crypto.BGN.GroupFamily.isElemGT`: Boolean
  membership predicates characterizing canonical `G` and `GT` encodings.
* `Cslib.Crypto.BGN.KeyDesc`: secret-factor descriptor `(pub, q₁, q₂)` with distinct primes
  `q₁, q₂` satisfying `q₁ * q₂ = F.G.order pub`.
* `Cslib.Crypto.BGN.KeyDesc.toParams`: converts a factor descriptor and exponent `a` into
  `Cslib.Crypto.BGN.Params`.
* `Cslib.Crypto.BGN.SubgroupDecisionInput`, `Cslib.Crypto.BGN.encSubgroupDecisionInput`,
  `Cslib.Crypto.BGN.SubgroupDecisionDistinguisher`, `Cslib.Crypto.BGN.sdSubgroupGame`,
  `Cslib.Crypto.BGN.sdFullGame`, `Cslib.Crypto.BGN.SubgroupDecisionHard`: the Subgroup Decision
  games and assumption.

## Main results

* `Cslib.Crypto.BGN.GroupFamily.isElemG_encode`, `Cslib.Crypto.BGN.GroupFamily.isElemGT_encode`,
  `Cslib.Crypto.BGN.GroupFamily.isElemG_eq_true_iff`,
  `Cslib.Crypto.BGN.GroupFamily.isElemGT_eq_true_iff`,
  `Cslib.Crypto.BGN.GroupFamily.computableInPolyTime_isElemG_app`: range characterizations and
  polynomial-time membership certificate for canonical `G` and `GT` encodings.
* `Cslib.Crypto.BGN.eval_sdSubgroupExperiment_eq_zmod_order`: sampling `a ← ZMod q₁` and scaling
  `q₂ • g` agrees in distribution with sampling `a ← ZMod (q₁ * q₂)` and taking `(a * q₂) • g`.
-/

public section

namespace Cslib.Crypto.BGN

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Composite-order pairing group family -/

/-- A composite-order pairing group family for Boneh–Goh–Nissim encryption: a `CyclicGroupFamily`
`G` of nonzero order `n`, a target group `CarrierT` that is a `ZMod n`-module whose target
generator `generatorT d` has order `n` with polynomial-time operations, a non-degenerate
`ZMod n`-bilinear pairing `pair` computable in polynomial time on words, a total polynomial-time
decoder for the public group parameters `G.Desc`, a canonical polynomial-time recognizable source
group decoder `decodeG`, and a canonical target group decoder `decodeT`. -/
structure GroupFamily where
  /-- The source cyclic group family of nonzero composite order. -/
  G : CyclicGroupFamily
  /-- Total decoder for public group parameters `G.Desc`. -/
  decodeDesc : List Bool → G.Desc
  /-- Decoding inverts `G.encDesc`. -/
  decodeDesc_enc : ∀ d, decodeDesc (G.encDesc d) = d
  /-- `decodeDesc` is computable in polynomial time. -/
  computableInPolyTime_decodeDesc : ComputableInPolyTime decodeDesc encBits G.encDesc
  /-- Target groups, written additively. -/
  CarrierT : G.Desc → Type
  /-- Each target group is commutative. -/
  [addCommGroupT : ∀ d, AddCommGroup (CarrierT d)]
  /-- Each target group is a `ZMod (G.order d)`-module. -/
  [moduleT : ∀ d, Module (ZMod (G.order d)) (CarrierT d)]
  /-- The target group generator `e(g, g)`. -/
  generatorT : ∀ d, CarrierT d
  /-- The target generator has order `G.order d`. -/
  smul_generatorT_injective : ∀ d, Function.Injective fun α : ZMod (G.order d) => α • generatorT d
  /-- Target group elements as words. -/
  encodeT : ∀ d, CarrierT d → List Bool
  /-- Distinct target elements have distinct encodings. -/
  encodeT_injective : ∀ d, Function.Injective (encodeT d)
  /-- Addition of encoded target elements. -/
  addT : G.Desc × List Bool × List Bool → List Bool
  /-- `addT` adds encoded target elements. -/
  addT_encode : ∀ d x y, addT (d, encodeT d x, encodeT d y) = encodeT d (x + y)
  /-- Scalar multiplication of an encoded target element by a natural number. -/
  smulT : G.Desc × ℕ × List Bool → List Bool
  /-- `smulT` scales encoded target elements by natural numbers. -/
  smulT_encode : ∀ d (a : ℕ) x, smulT (d, a, encodeT d x) = encodeT d ((a : ZMod (G.order d)) • x)
  /-- The `ZMod (G.order d)`-bilinear pairing. -/
  pair : ∀ d, G.Carrier d →ₗ[ZMod (G.order d)] G.Carrier d →ₗ[ZMod (G.order d)] CarrierT d
  /-- Non-degeneracy: pairing the source generator with itself gives `generatorT`. -/
  pair_generator : ∀ d, pair d (G.generator d) (G.generator d) = generatorT d
  /-- Word-level pairing on encoded source elements. -/
  pairEncoded : G.Desc × List Bool × List Bool → List Bool
  /-- `pairEncoded` computes the encoded pairing. -/
  pairEncoded_encode : ∀ d u v, pairEncoded (d, G.encode d u, G.encode d v) = encodeT d (pair d u v)
  /-- Target addition is computable in polynomial time. -/
  computableInPolyTime_addT :
    ComputableInPolyTime addT (encDescBitsPair G.encDesc) encBits
  /-- Target scalar multiplication is computable in polynomial time. -/
  computableInPolyTime_smulT :
    ComputableInPolyTime smulT (encProd G.encDesc (encProd encNat encBits)) encBits
  /-- Word-level pairing is computable in polynomial time. -/
  computableInPolyTime_pairEncoded :
    ComputableInPolyTime pairEncoded (encDescBitsPair G.encDesc) encBits
  /-- Decode a bit string as an element of `G.Carrier d`, returning `none` if the word is not the
  canonical encoding of any source element. -/
  decodeG : ∀ d : G.Desc, List Bool → Option (G.Carrier d)
  /-- Decoding the encoding of any source element recovers it. -/
  decodeG_encode : ∀ (d : G.Desc) (x : G.Carrier d), decodeG d (G.encode d x) = some x
  /-- `decodeG` rejects non-canonical source encodings. -/
  encode_eq_of_decodeG_eq_some :
    ∀ {d : G.Desc} {w : List Bool} {x : G.Carrier d}, decodeG d w = some x → w = G.encode d x
  /-- Testing membership in `Set.range (G.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElemG :
    ComputableInPolyTime (fun p : G.Desc × List Bool => (decodeG p.1 p.2).isSome)
      (encProd G.encDesc encBits) encBool
  /-- Decode a bit string as an element of `CarrierT d`, returning `none` if the word is not the
  canonical encoding of any target element. -/
  decodeT : ∀ d : G.Desc, List Bool → Option (CarrierT d)
  /-- Decoding the encoding of any target element recovers it. -/
  decodeT_encode : ∀ (d : G.Desc) (x : CarrierT d), decodeT d (encodeT d x) = some x
  /-- `decodeT` rejects non-canonical target encodings. -/
  encodeT_eq_of_decodeT_eq_some :
    ∀ {d : G.Desc} {w : List Bool} {x : CarrierT d}, decodeT d w = some x → w = encodeT d x

attribute [instance] GroupFamily.addCommGroupT GroupFamily.moduleT

namespace GroupFamily

variable (F : GroupFamily)

/-- Boolean source-group membership test on `(d, w)`: `true` iff `F.decodeG d w` succeeds. -/
@[expose] def isElemG (p : F.G.Desc × List Bool) : Bool :=
  (F.decodeG p.1 p.2).isSome

/-- Boolean target-group membership test on `(d, w)`: `true` iff `F.decodeT d w` succeeds. -/
@[expose] def isElemGT (p : F.G.Desc × List Bool) : Bool :=
  (F.decodeT p.1 p.2).isSome

/-- Every canonically encoded source element satisfies `F.isElemG`. -/
@[simp] theorem isElemG_encode (d : F.G.Desc) (x : F.G.Carrier d) :
    F.isElemG (d, F.G.encode d x) = true := by
  simp [isElemG, F.decodeG_encode]

/-- Every canonically encoded target element satisfies `F.isElemGT`. -/
@[simp] theorem isElemGT_encode (d : F.G.Desc) (x : F.CarrierT d) :
    F.isElemGT (d, F.encodeT d x) = true := by
  simp [isElemGT, F.decodeT_encode]

/-- `F.isElemG (d, w) = true` iff `w` lies in `Set.range (F.G.encode d)`. -/
theorem isElemG_eq_true_iff (d : F.G.Desc) (w : List Bool) :
    F.isElemG (d, w) = true ↔ w ∈ Set.range (F.G.encode d) := by
  constructor
  · intro h
    cases hdec : F.decodeG d w with
    | none => simp [isElemG, hdec] at h
    | some x => exact ⟨x, (F.encode_eq_of_decodeG_eq_some hdec).symm⟩
  · rintro ⟨x, rfl⟩
    exact F.isElemG_encode d x

/-- `F.isElemGT (d, w) = true` iff `w` lies in `Set.range (F.encodeT d)`. -/
theorem isElemGT_eq_true_iff (d : F.G.Desc) (w : List Bool) :
    F.isElemGT (d, w) = true ↔ w ∈ Set.range (F.encodeT d) := by
  constructor
  · intro h
    cases hdec : F.decodeT d w with
    | none => simp [isElemGT, hdec] at h
    | some x => exact ⟨x, (F.encodeT_eq_of_decodeT_eq_some hdec).symm⟩
  · rintro ⟨x, rfl⟩
    exact F.isElemGT_encode d x

variable {F} in
/-- Source-group membership testing on computed parameters and candidate words is computable in
polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isElemG_app {α : Type} {enc : α ↪ List Bool}
    {d : α → F.G.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc F.G.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => F.isElemG (d a, w a)) enc encBool :=
  (F.computableInPolyTime_isElemG.comp (hd.prod hw)).of_enc_eq fun _ => rfl

/-- The encoded target generator is computable in polynomial time. -/
theorem computableInPolyTime_generatorT :
    ComputableInPolyTime (fun d => F.encodeT d (F.generatorT d)) F.G.encDesc encBits := by
  have h : (fun d => F.encodeT d (F.generatorT d)) = fun d =>
      F.pairEncoded (d, F.G.encode d (F.G.generator d), F.G.encode d (F.G.generator d)) := by
    funext d
    rw [F.pairEncoded_encode, F.pair_generator]
  rw [h]
  polytime

/-- Equality of target group elements, decided on their injective encodings. -/
instance (d : F.G.Desc) : DecidableEq (F.CarrierT d) := fun x y =>
  decidable_of_iff (F.encodeT d x = F.encodeT d y) (F.encodeT_injective d).eq_iff

variable {F} in
/-- Word-level target addition of computed elements is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_addT_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.G.Desc} {x y : α → List Bool} (hd : ComputableInPolyTime d enc F.G.encDesc)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => F.addT (d a, x a, y a)) enc encBits := by
  have := F.computableInPolyTime_addT
  polytime

variable {F} in
/-- Word-level target scalar multiplication of computed elements is computable in polynomial time.
-/
@[fun_prop] theorem computableInPolyTime_smulT_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.G.Desc} {k : α → ℕ} {x : α → List Bool}
    (hd : ComputableInPolyTime d enc F.G.encDesc) (hk : ComputableInPolyTime k enc encNat)
    (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a => F.smulT (d a, k a, x a)) enc encBits := by
  have := F.computableInPolyTime_smulT
  polytime

variable {F} in
/-- Word-level pairing of computed source words is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_pairEncoded_comp {α : Type} {enc : α ↪ List Bool}
    {d : α → F.G.Desc} {x y : α → List Bool} (hd : ComputableInPolyTime d enc F.G.encDesc)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => F.pairEncoded (d a, x a, y a)) enc encBits := by
  have := F.computableInPolyTime_pairEncoded
  polytime

end GroupFamily

/-! ### Key descriptors with secret prime factors -/

/-- A BGN key-generation descriptor over `F`: public group parameters `pub` together with two
distinct prime factors `q₁` and `q₂` whose product is the group order `F.G.order pub`. -/
structure KeyDesc (F : GroupFamily) where
  /-- Public group parameters. -/
  pub : F.G.Desc
  /-- Order of the blinding subgroup (the secret key). -/
  q₁ : ℕ
  /-- Order of the plaintext subgroup. -/
  q₂ : ℕ
  /-- The secret factor `q₁` is prime. -/
  prime_q₁ : q₁.Prime
  /-- The second factor `q₂` is prime. -/
  prime_q₂ : q₂.Prime
  /-- The two prime factors are distinct. -/
  q₁_ne_q₂ : q₁ ≠ q₂
  /-- The two factors multiply to the public group order. -/
  mul_eq : q₁ * q₂ = F.G.order pub

namespace KeyDesc

variable {F : GroupFamily}

@[ext] theorem ext {kd₁ kd₂ : KeyDesc F} (hpub : kd₁.pub = kd₂.pub) (hq₁ : kd₁.q₁ = kd₂.q₁)
    (hq₂ : kd₁.q₂ = kd₂.q₂) : kd₁ = kd₂ := by
  cases kd₁; cases kd₂; simp only at hpub hq₁ hq₂; subst hpub hq₁ hq₂; rfl

instance (kd : KeyDesc F) : NeZero kd.q₁ := ⟨kd.prime_q₁.ne_zero⟩
instance (kd : KeyDesc F) : NeZero kd.q₂ := ⟨kd.prime_q₂.ne_zero⟩

private def toTriple (kd : KeyDesc F) : F.G.Desc × ℕ × ℕ :=
  (kd.pub, kd.q₁, kd.q₂)

/-- Convert a key descriptor and blinding exponent `a` to `Cslib.Crypto.BGN.Params`. -/
@[expose] def toParams (kd : KeyDesc F) (a : ZMod (F.G.order kd.pub)) :
    Params (F.G.order kd.pub) (F.G.Carrier kd.pub) (F.CarrierT kd.pub) where
  q₁ := kd.q₁
  q₂ := kd.q₂
  mul_eq := kd.mul_eq
  g := F.G.generator kd.pub
  a := a
  pair := F.pair kd.pub

end KeyDesc

private abbrev encKeyDescTriple (F : GroupFamily) : (F.G.Desc × ℕ × ℕ) ↪ List Bool :=
  encProd F.G.encDesc (encProd encNat encNat)

/-- Encoding of `KeyDesc F` as `(pub, q₁, q₂)`: `pub` is framed by `F.G.encDesc`, `q₁` is framed
by binary `encNat`, and `q₂` follows unframed in binary `encNat`. -/
@[expose] def encKeyDesc (F : GroupFamily) : KeyDesc F ↪ List Bool :=
  ⟨fun kd => encProd F.G.encDesc (encProd encNat encNat) (kd.pub, kd.q₁, kd.q₂),
    (encProd F.G.encDesc (encProd encNat encNat)).injective.comp fun kd₁ kd₂ h => by
      simp only [Prod.mk.injEq] at h
      exact KeyDesc.ext h.1 h.2.1 h.2.2⟩

private theorem computableInPolyTime_toTriple (F : GroupFamily) :
    ComputableInPolyTime (KeyDesc.toTriple (F := F)) (encKeyDesc F) (encKeyDescTriple F) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting `pub` from `KeyDesc F` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_keyDesc_pub (F : GroupFamily) :
    ComputableInPolyTime (fun kd : KeyDesc F => kd.pub) (encKeyDesc F) F.G.encDesc := by
  have : ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple)
      (encKeyDesc F) (encProd F.G.encDesc (encProd encNat encNat)) :=
    computableInPolyTime_toTriple F
  change ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple.1) (encKeyDesc F) F.G.encDesc
  polytime

/-- Projecting `q₁` from `KeyDesc F` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_keyDesc_q₁ (F : GroupFamily) :
    ComputableInPolyTime (fun kd : KeyDesc F => kd.q₁) (encKeyDesc F) encNat := by
  have : ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple)
      (encKeyDesc F) (encProd F.G.encDesc (encProd encNat encNat)) :=
    computableInPolyTime_toTriple F
  change ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple.2.1) (encKeyDesc F) encNat
  polytime

/-- Projecting `q₂` from `KeyDesc F` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_keyDesc_q₂ (F : GroupFamily) :
    ComputableInPolyTime (fun kd : KeyDesc F => kd.q₂) (encKeyDesc F) encNat := by
  have : ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple)
      (encKeyDesc F) (encProd F.G.encDesc (encProd encNat encNat)) :=
    computableInPolyTime_toTriple F
  change ComputableInPolyTime (fun kd : KeyDesc F => kd.toTriple.2.2) (encKeyDesc F) encNat
  polytime

/-- Reconstructing `(pub, q₁, q₂)` from a word `w` encoding a `KeyDesc F` (falling back on
malformed words to decoded `F.decodeDesc` / `ofBits` components). -/
@[expose] def decodeKeyTriple (F : GroupFamily) (w : List Bool) : F.G.Desc × ℕ × ℕ :=
  let pub := F.decodeDesc (undelimit w)
  let rest := dropDelimited w
  (pub, ofBits (undelimit rest), ofBits (dropDelimited rest))

/-- Decoding an encoded `KeyDesc F` with `decodeKeyTriple` recovers `(kd.pub, kd.q₁, kd.q₂)`. -/
theorem decodeKeyTriple_encKeyDesc (F : GroupFamily) (kd : KeyDesc F) :
    decodeKeyTriple F (encKeyDesc F kd) = (kd.pub, kd.q₁, kd.q₂) := by
  change decodeKeyTriple F (encKeyDescTriple F kd.toTriple) = kd.toTriple
  simp only [decodeKeyTriple, encKeyDescTriple, KeyDesc.toTriple, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append,
    F.decodeDesc_enc, ofBits_encNat]

/-! ### Subgroup Decision games and assumption -/

/-- The subgroup world of the Subgroup Decision experiment at key descriptor `kd`: draw a uniform
scalar `a : ZMod kd.q₁` and pass the subgroup element `a.val • ((kd.q₂ : ZMod n) • g)` to `D`. -/
@[expose] noncomputable def sdSubgroupExperiment (F : GroupFamily) (kd : KeyDesc F)
    (D : F.G.Carrier kd.pub → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod kd.q₁
  D (a.val • ((kd.q₂ : ZMod (F.G.order kd.pub)) • F.G.generator kd.pub))

/-- The full-group world of the Subgroup Decision experiment at key descriptor `kd`: draw a
uniform scalar `a : ZMod (F.G.order kd.pub)` and pass `a • g` to `D`. -/
@[expose] noncomputable def sdFullExperiment (F : GroupFamily) (kd : KeyDesc F)
    (D : F.G.Carrier kd.pub → ProbComp Bool) : Experiment := do
  let a ← $ᵗ ZMod (F.G.order kd.pub)
  D (a • F.G.generator kd.pub)

/-- Drawing `a : ZMod kd.q₁` and computing `a.val • (q₂ • g)` has the exact same distribution as
drawing `a : ZMod (F.G.order kd.pub)` and computing `(a * q₂) • g`. -/
theorem eval_sdSubgroupExperiment_eq_zmod_order (F : GroupFamily) (kd : KeyDesc F)
    (D : F.G.Carrier kd.pub → ProbComp Bool) :
    ProbComp.eval (sdSubgroupExperiment F kd D) =
      (PMF.uniformOfFintype (ZMod (F.G.order kd.pub))).bind fun a =>
        ProbComp.eval (D ((a * (kd.q₂ : ZMod (F.G.order kd.pub))) • F.G.generator kd.pub)) := by
  have hdvd : kd.q₁ ∣ F.G.order kd.pub := ⟨kd.q₂, kd.mul_eq.symm⟩
  let φ : ZMod (F.G.order kd.pub) →+ ZMod kd.q₁ := (ZMod.castHom hdvd (ZMod kd.q₁)).toAddMonoidHom
  have hsurj : Function.Surjective φ := ZMod.castHom_surjective hdvd
  simp only [sdSubgroupExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_addHom φ hsurj, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => congrArg (fun x => ProbComp.eval (D x)) ?_)
  have hcast : (φ a).val = a.val % kd.q₁ := by
    change (ZMod.castHom hdvd (ZMod kd.q₁) a).val = a.val % kd.q₁
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [← Nat.cast_smul_eq_nsmul (ZMod (F.G.order kd.pub)), smul_smul]
  congr 1
  let k : ℕ := a.val
  have hmod : k % kd.q₁ * kd.q₂ ≡ k * kd.q₂ [MOD F.G.order kd.pub] := by
    rw [← kd.mul_eq]
    exact (Nat.ModEq.mul_right' kd.q₂ (Nat.mod_modEq k kd.q₁))
  calc ((φ a).val : ZMod (F.G.order kd.pub)) * (kd.q₂ : ZMod (F.G.order kd.pub))
      = ((k % kd.q₁ * kd.q₂ : ℕ) : ZMod (F.G.order kd.pub)) := by
        rw [hcast, Nat.cast_mul]
    _ = ((k * kd.q₂ : ℕ) : ZMod (F.G.order kd.pub)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    _ = a * (kd.q₂ : ZMod (F.G.order kd.pub)) := by
        rw [Nat.cast_mul, show (k : ZMod (F.G.order kd.pub)) = a from ZMod.natCast_zmod_val a]

/-- The input of a Subgroup Decision distinguisher: the unary security parameter, the public group
parameters `d` (without secret factors), and the challenge element `challenge : F.G.Carrier d`. -/
structure SubgroupDecisionInput (F : GroupFamily) where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public group parameters selecting the composite-order group. -/
  groupParameters : F.G.Desc
  /-- The challenge element, drawn either from the `q₁`-subgroup or from the full group. -/
  challenge : F.G.Carrier groupParameters

/-- Encoding of a Subgroup Decision input: unary security parameter, `F.G.encDesc`, and the
encoded challenge element `F.G.encode d challenge`. -/
enc_structure encSubgroupDecisionInput (F : GroupFamily) : SubgroupDecisionInput F where
  secParam : encUnary,
  groupParameters : F.G.encDesc,
  challenge : (F.G.encode groupParameters) using (F.G.encode_injective groupParameters)

/-- A Subgroup Decision distinguisher over `F`: given the security parameter, public group
parameters `d`, and a challenge element in `F.G.Carrier d`, it outputs a bit. -/
abbrev SubgroupDecisionDistinguisher (F : GroupFamily) : Type :=
  ℕ → (d : F.G.Desc) → F.G.Carrier d → ProbComp Bool

/-- A Subgroup Decision distinguisher is PPT when one uniform strict PPT machine reads
`encSubgroupDecisionInput F` and writes the output bit. -/
@[expose] def SubgroupDecisionDistinguisher.IsPPT {F : GroupFamily}
    (distinguisher : SubgroupDecisionDistinguisher F) : Prop :=
  IsPPTOn (encSubgroupDecisionInput F) encBool fun x =>
    distinguisher x.secParam x.groupParameters x.challenge

/-- The subgroup game of the Subgroup Decision assumption over `setup : ℕ → PMF (KeyDesc F)`. -/
@[expose] noncomputable def sdSubgroupGame (F : GroupFamily) (setup : ℕ → PMF (KeyDesc F))
    (distinguisher : SubgroupDecisionDistinguisher F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun kd => sdSubgroupExperiment F kd (distinguisher n kd.pub)

/-- The full-group game of the Subgroup Decision assumption over `setup : ℕ → PMF (KeyDesc F)`. -/
@[expose] noncomputable def sdFullGame (F : GroupFamily) (setup : ℕ → PMF (KeyDesc F))
    (distinguisher : SubgroupDecisionDistinguisher F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun kd => sdFullExperiment F kd (distinguisher n kd.pub)

/-- The Subgroup Decision assumption for a composite-order pairing group family `F` and a setup
law `setup` on factor descriptors: every uniform strict PPT distinguisher has negligible advantage
in distinguishing a uniform element of the order-`q₁` subgroup from a uniform element of the full
group `F.G.Carrier d` given only the public parameters `d`.

This assumption is novel to this library: no source definition or locator has been checked for it
(the bibliography has no entry for it). It is modelled on the Subgroup Decision assumption of
Boneh–Goh–Nissim (TCC 2005) and is meant to match it for efficient group-parameter generators
`setup`. Material differences: they define subgroup decision over an efficient composite-order
bilinear group generator, whereas `setup` here is an arbitrary `ℕ → PMF (KeyDesc F)` producing
distinct prime factors `(q₁, q₂)` with `q₁ * q₂ = F.G.order pub`, and distinguishers are uniform
strict PPT machines on `encSubgroupDecisionInput F`. Because `setup` is arbitrary, degenerate or
factor-leaking setups fail (see the `BGNSecurity` nonvacuity tests): recovering a nontrivial factor
`q₁` breaks the assumption by testing `q₁ • x = 0`. It is plausible for suitable generators because
no algorithm for subgroup decision better than factoring `q₁ * q₂` is known (Boneh–Goh–Nissim,
TCC 2005), and factoring such moduli is believed hard. -/
@[expose] def SubgroupDecisionHard (F : GroupFamily) (setup : ℕ → PMF (KeyDesc F)) : Prop :=
  Game.Indistinguishable (sdSubgroupGame F setup) (sdFullGame F setup)
    SubgroupDecisionDistinguisher.IsPPT

end Cslib.Crypto.BGN
