/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Pseudorandom Correlation Generators (PCGs)

Formalizes two-party correlation generators, reverse-sampleable correlations, and pseudorandom
correlation generators (PCGs) following Definitions 10–12 of
[BoyleCouteauGilboaIshaiKohlScholl2019] (§4.1, pp. 17–18, HAL `hal-03373123v1`), together with the
ideal subfield-VOLE correlation over `𝔽₂ ⊆ 𝔽₂^n`.

## Relation to the source

* **Adversaries and framing:** Algorithms are uniform strict-PPT multi-tape Turing machines
  (`IsPPTOn`, `ComputableInPolyTime`) on bit words, with pairs framed via `encProd encBits encBits`
  to allow asymmetric party lengths (`|(u, v)| = M + M · n` vs. `|(Δ, w)| = n + M · n`).
* **Party-index convention in `rsample`:** Definition 11 (p. 17) writes `RSample(σ, R_σ)` for
  sampling `R_{1-σ}` from `R_σ`, whereas Definition 12 (p. 18) has a notational slip writing
  `Expand(σ, k_{1-σ})` and `RSample(σ, R_{1-σ})`. Here `rsample known` consistently takes the known
  party's index `known : Bool` and output `R_known` and samples `R_{!known}`; in `PCG.idealView`,
  the corrupted party expands its own seed with `expand corrupt` and feeds `(corrupt, R_corrupt)`
  to `rsample`.

## Main definitions

* `Cslib.Crypto.CorrelationGenerator`, `Cslib.Crypto.ReverseSampleableCorrelation`,
  `Cslib.Crypto.PCG`: Definitions 10–12 (`PCG.Correct`, `PCG.SecureAt`, `PCG.Secure`,
  `PCG.IsSecure`, and the non-compressing `PCG.trivial` of p. 18).
* `Cslib.Crypto.subfieldVOLEMask`, `Cslib.Crypto.subfieldVOLECorrelation`: ideal subfield-VOLE
  correlation over `𝔽₂ ⊆ 𝔽₂^n` with exact reverse samplers for both parties.

## Main results

* `Cslib.Crypto.ReverseSampleableCorrelation.ofExact`: exact reverse sampling implies Definition 11.
* `Cslib.Crypto.PCG.trivial_isSecure`: every reverse-sampleable correlation admits a trivial secure
  PCG (non-vacuity of Definition 12).
* `Cslib.Crypto.subfieldVOLEMask_involutive`: masking twice with the same `(u, Δ)` recovers `v`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §4.1 (Definitions 10–12, pp. 17–18, full version HAL `hal-03373123v1`).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### General reverse-sampleable correlations and PCGs -/

/-- **Correlation generator** ([BoyleCouteauGilboaIshaiKohlScholl2019], Definition 10, p. 17):
a uniform strict-PPT algorithm sampling pairs `(R₀, R₁)` of correlated bit strings. -/
structure CorrelationGenerator where
  /-- Sampling algorithm taking the security parameter `n` and returning `(R₀, R₁)`. -/
  sample : ℕ → ProbComp (List Bool × List Bool)
  /-- Uniform strict-PPT certificate for `sample`. -/
  isPPT : IsPPTOn encUnary (encProd encBits encBits) sample

namespace CorrelationGenerator

/-- The framed word distribution of `(R₀, R₁)` sampled by `C`. -/
@[expose] noncomputable def dist (C : CorrelationGenerator) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (C.sample n)).map (encProd encBits encBits)

end CorrelationGenerator

/-- **Reverse-sampleable correlation generator** ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 11, p. 17): a correlation generator together with a PPT reverse-sampling algorithm
`rsample known n rKnown` that samples the other party's output `R_{!known}` given party `known`'s
output `rKnown`, producing a joint distribution computationally indistinguishable from `sample`. -/
structure ReverseSampleableCorrelation extends CorrelationGenerator where
  /-- Reverse sampler: given the known party `known`, security parameter `n`, and `R_known`,
  sample `R_{!known}`. -/
  rsample : Bool → ℕ → List Bool → ProbComp (List Bool)
  /-- Uniform strict-PPT certificate for `rsample`. -/
  isPPT_rsample : ∀ known, IsPPTOn (encProd encUnary encBits) encBits
    fun p => rsample known p.1 p.2
  /-- Reverse-sampling either side is computationally indistinguishable from `sample`. -/
  indistinguishable : ∀ known : Bool, ComputationallyIndistinguishable
    (fun n => ProbComp.eval do
      let (r0, r1) ← sample n
      if known then
        let r0' ← rsample true n r1
        return encProd encBits encBits (r0', r1)
      else
        let r1' ← rsample false n r0
        return encProd encBits encBits (r0, r1'))
    toCorrelationGenerator.dist

namespace ReverseSampleableCorrelation

/-- Construct a `ReverseSampleableCorrelation` when `rsample` reproduces the joint distribution of
`sample` identically for both parties. -/
@[expose] def ofExact (C : CorrelationGenerator)
    (rsample : Bool → ℕ → List Bool → ProbComp (List Bool))
    (hPPT : ∀ known, IsPPTOn (encProd encUnary encBits) encBits fun p => rsample known p.1 p.2)
    (hexact : ∀ (known : Bool) (n : ℕ),
      ProbComp.eval (do
        let (r0, r1) ← C.sample n
        if known then
          let r0' ← rsample true n r1
          return (r0', r1)
        else
          let r1' ← rsample false n r0
          return (r0, r1')) = ProbComp.eval (C.sample n)) :
    ReverseSampleableCorrelation where
  toCorrelationGenerator := C
  rsample := rsample
  isPPT_rsample := hPPT
  indistinguishable known := by
    have heq : (fun n => ProbComp.eval do
        let (r0, r1) ← C.sample n
        if known then
          let r0' ← rsample true n r1
          return encProd encBits encBits (r0', r1)
        else
          let r1' ← rsample false n r0
          return encProd encBits encBits (r0, r1')) = C.dist := by
      funext n
      rw [CorrelationGenerator.dist, ← hexact known n]
      cases known <;>
        simp [ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [heq]
    exact ComputationallyIndistinguishable.refl _

end ReverseSampleableCorrelation

/-- **Pseudorandom Correlation Generator (PCG)** ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 12, pp. 17–18): a PPT seed generator `gen` producing `(k₀, k₁)` and a deterministic
polynomial-time local expansion algorithm `expand σ n k_σ`. -/
structure PCG (C : ReverseSampleableCorrelation) where
  /-- Seed generator outputting `(k₀, k₁)`. -/
  gen : ℕ → ProbComp (List Bool × List Bool)
  /-- Uniform strict-PPT certificate for `gen`. -/
  isPPT_gen : IsPPTOn encUnary (encProd encBits encBits) gen
  /-- Local expansion algorithm mapping party index `σ`, security parameter `n`, and seed `k_σ` to
  party `σ`'s expanded output `R_σ`. -/
  expand : Bool → ℕ → List Bool → List Bool
  /-- Deterministic polynomial-time certificate for `expand`. -/
  polyTime_expand : ∀ σ, ComputableInPolyTime (fun p : ℕ × List Bool => expand σ p.1 p.2)
    (encProd encUnary encBits) encBits

namespace PCG

variable {C : ReverseSampleableCorrelation}

/-- The framed expanded correlation `(expand false k₀, expand true k₁)` produced by `G`. -/
@[expose] noncomputable def realCorrelation (G : PCG C) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (G.gen n)).map fun p =>
    encProd encBits encBits (G.expand false n p.1, G.expand true n p.2)

/-- Real security view for corrupted party `corrupt`: its seed `k_corrupt` together with the honest
party's expanded output `expand (!corrupt) k_{!corrupt}`. -/
@[expose] noncomputable def realView (G : PCG C) (corrupt : Bool) (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (G.gen n)).map fun p =>
    if corrupt then encProd encBits encBits (p.2, G.expand false n p.1)
    else encProd encBits encBits (p.1, G.expand true n p.2)

/-- Ideal security view for corrupted party `corrupt`: its seed `k_corrupt` together with a
reverse-sampled honest output drawn from `C.rsample corrupt n (expand corrupt n k_corrupt)`. -/
@[expose] noncomputable def idealView (G : PCG C) (corrupt : Bool) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval do
    let (k0, k1) ← G.gen n
    if corrupt then
      let r0 ← C.rsample true n (G.expand true n k1)
      return encProd encBits encBits (k1, r0)
    else
      let r1 ← C.rsample false n (G.expand false n k0)
      return encProd encBits encBits (k0, r1)

/-- **PCG correctness** ([BoyleCouteauGilboaIshaiKohlScholl2019], Definition 12, p. 18): the
expanded outputs are computationally indistinguishable from `C`. -/
@[expose] def Correct (G : PCG C) : Prop :=
  ComputationallyIndistinguishable G.realCorrelation C.dist

/-- **PCG security against corrupted party `corrupt`** ([BoyleCouteauGilboaIshaiKohlScholl2019],
Definition 12, p. 18). -/
@[expose] def SecureAt (G : PCG C) (corrupt : Bool) : Prop :=
  ComputationallyIndistinguishable (G.realView corrupt) (G.idealView corrupt)

/-- **PCG security** against both parties. -/
@[expose] def Secure (G : PCG C) : Prop :=
  ∀ corrupt, G.SecureAt corrupt

/-- **Full PCG security**: both `Correct` and `Secure`. -/
@[expose] def IsSecure (G : PCG C) : Prop :=
  G.Correct ∧ G.Secure

/-- The trivial non-compressing PCG (`gen = C.sample`, `expand = id`) from the remark following
Definition 12 ([BoyleCouteauGilboaIshaiKohlScholl2019], p. 18). -/
@[expose] def trivial (C : ReverseSampleableCorrelation) : PCG C where
  gen := C.sample
  isPPT_gen := C.isPPT
  expand _ _ r := r
  polyTime_expand _ := by realize_ppt

/-- Every reverse-sampleable correlation admits a secure trivial PCG (non-vacuity of Definition
12). -/
theorem trivial_isSecure (C : ReverseSampleableCorrelation) : (PCG.trivial C).IsSecure := by
  refine ⟨ComputationallyIndistinguishable.refl _, fun corrupt => ?_⟩
  cases corrupt
  · exact (C.indistinguishable false).symm
  · let dec := Decoder.pair Decoder.bits Decoder.bits
    let swap : ℕ → List Bool → List Bool := fun _ w =>
      let p := dec.decode w
      encProd encBits encBits (p.2, p.1)
    have hswap : ComputableInPolyTime (fun p : ℕ × List Bool => swap p.1 p.2)
        (encProd encUnary encBits) encBits := by
      have _ := dec.computableInPolyTime
      realize_ppt [swap]
    have hswap_enc (n : ℕ) (a b : List Bool) :
        swap n (encProd encBits encBits (a, b)) = encProd encBits encBits (b, a) := by
      simp only [swap, dec.decode_enc]
    have hL : (fun n => (C.dist n).map (swap n)) = (PCG.trivial C).realView true := by
      funext n
      simp only [CorrelationGenerator.dist, PCG.realView, PCG.trivial, ↓reduceIte, PMF.map_comp,
        Function.comp_def, hswap_enc]
    have hR : (fun n => (ProbComp.eval do
          let (r0, r1) ← C.sample n
          let r0' ← C.rsample true n r1
          return encProd encBits encBits (r0', r1)).map (swap n)) =
        (PCG.trivial C).idealView true := by
      funext n
      simp only [PCG.idealView, PCG.trivial, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map_bind, PMF.pure_map, hswap_enc]
    simpa only [PCG.SecureAt, ↓reduceIte, hL, hR] using (C.indistinguishable true).symm.map hswap

end PCG

/-! ### Ideal subfield-VOLE correlation over `𝔽₂ ⊆ 𝔽₂^n` -/

/-- Word-level subfield-VOLE linear relation: for `M` blocks of width `κ`, XORs `delta` into each
block `m` where bit `u[m]` is `true`, computing `v ⊕ u · Δ`. -/
@[expose] def subfieldVOLEMask (κ M : ℕ) (u v delta : List Bool) : List Bool :=
  ((List.range M).map fun m =>
    if u.getD m false then BitString.listXor κ [BitString.listRow κ m v, delta]
    else BitString.listRow κ m v).flatten

/-- `subfieldVOLEMask κ M u v delta` always has length `M * κ`. -/
@[simp] theorem length_subfieldVOLEMask (κ M : ℕ) (u v delta : List Bool) :
    (subfieldVOLEMask κ M u v delta).length = M * κ := by
  rw [subfieldVOLEMask, List.length_flatten, List.map_map]
  have hrow (m : ℕ) :
      (if u.getD m false then BitString.listXor κ [BitString.listRow κ m v, delta]
        else BitString.listRow κ m v).length = κ := by
    split_ifs <;> simp [BitString.length_listXor, BitString.listRow]
  simp only [Function.comp_def, hrow, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul]

/-- Reading row `m < M` of `subfieldVOLEMask κ M u v delta`. -/
theorem listRow_subfieldVOLEMask {κ M m : ℕ} (hm : m < M) (u v delta : List Bool) :
    BitString.listRow κ m (subfieldVOLEMask κ M u v delta) =
      if u.getD m false then BitString.listXor κ [BitString.listRow κ m v, delta]
      else BitString.listRow κ m v := by
  rw [subfieldVOLEMask, BitString.listRow_flatten (fun w hw => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    split_ifs <;> simp [BitString.length_listXor, BitString.listRow]) (by simpa using hm)]
  simp [List.getD_eq_getElem?_getD, hm]

/-- `subfieldVOLEMask κ M u · delta` is an involution on words of length `M * κ`. -/
theorem subfieldVOLEMask_involutive {κ M : ℕ} (u : List Bool) {v : List Bool}
    (hv : v.length = M * κ) (delta : List Bool) :
    subfieldVOLEMask κ M u (subfieldVOLEMask κ M u v delta) delta = v := by
  have hrow (m : ℕ) (hm : m < M) :
      (if u.getD m false then
          BitString.listXor κ [BitString.listRow κ m (subfieldVOLEMask κ M u v delta), delta]
        else BitString.listRow κ m (subfieldVOLEMask κ M u v delta)) =
      BitString.listRow κ m v := by
    rw [listRow_subfieldVOLEMask hm]
    split_ifs
    · rw [BitString.listXor_pair_comm κ _ delta,
        BitString.listXor_pair_comm κ (BitString.listRow κ m v) delta,
        BitString.listXor_pair_self_left_of_length delta (by simp [BitString.listRow])]
    · rfl
  rw [subfieldVOLEMask, List.map_congr_left fun m hm => hrow m (List.mem_range.mp hm)]
  exact BitString.flatten_listRows_of_length hv

private theorem uniformList_map_subfieldVOLEMask (κ M : ℕ) (u delta : List Bool) :
    (BitString.uniformList (M * κ)).map (fun v => subfieldVOLEMask κ M u v delta) =
      BitString.uniformList (M * κ) := by
  let f (x : BitString (M * κ)) : BitString (M * κ) :=
    BitString.ofList (M * κ) (subfieldVOLEMask κ M u (List.ofFn x) delta)
  have hinv : Function.Involutive f := fun x => by
    dsimp only [f]
    rw [BitString.ofFn_ofList (length_subfieldVOLEMask κ M u _ delta),
      subfieldVOLEMask_involutive u (by simp) delta, BitString.ofList_ofFn]
  rw [BitString.uniformList, PMF.map_comp]
  relabel_uniform hinv.toPerm with x
  exact (BitString.ofFn_ofList (length_subfieldVOLEMask κ M u _ delta)).symm

/-- Polynomial-time certificate for `subfieldVOLEMask`. -/
@[fun_prop]
theorem subfieldVOLEMask_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool × List Bool) =>
        subfieldVOLEMask p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd encUnary encUnary)
        (encProd encBits (encProd encBits encBits))) encBits := by
  realize_ppt [subfieldVOLEMask]

private theorem subfieldVOLECorrelation_rsample_true_step (M : ℕ → ℕ) (n : ℕ)
    (u delta : List Bool) (hd : delta.length = n) :
    (BitString.uniformList (M n * n)).bind (fun v =>
      (BitString.uniformList (M n)).bind fun u' =>
        PMF.pure (u' ++ subfieldVOLEMask n (M n) u'
            ((delta ++ subfieldVOLEMask n (M n) u v delta).drop n)
            ((delta ++ subfieldVOLEMask n (M n) u v delta).take n),
          delta ++ subfieldVOLEMask n (M n) u v delta)) =
    (BitString.uniformList (M n)).bind fun u' =>
      (BitString.uniformList (M n * n)).bind fun v =>
        PMF.pure (u' ++ v, delta ++ subfieldVOLEMask n (M n) u' v delta) := by
  simp_rw [List.drop_left' hd, List.take_left' hd]
  trans ((BitString.uniformList (M n * n)).map
      (fun v => subfieldVOLEMask n (M n) u v delta)).bind fun w =>
    (BitString.uniformList (M n)).bind fun u' =>
      PMF.pure (u' ++ subfieldVOLEMask n (M n) u' w delta, delta ++ w)
  · simp [PMF.bind_map, Function.comp_def]
  · rw [uniformList_map_subfieldVOLEMask]
    rhl_swap left u' to_front
    refine congrArg _ (funext fun u' => ?_)
    conv_lhs => rw [← uniformList_map_subfieldVOLEMask n (M n) u' delta]
    rw [PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v hv => ?_
    simp [subfieldVOLEMask_involutive u' (BitString.length_of_mem_support_uniformList hv) delta]

/-- Exact reverse-sampling identity for `subfieldVOLECorrelation`: sampling `(r₀, r₁)` and
reverse-sampling either party equals `subfieldVOLECorrelation.sample`. -/
theorem subfieldVOLECorrelation_rsample_exact (M : ℕ → ℕ) (known : Bool) (n : ℕ) :
    ProbComp.eval (do
      let p ← (do
        let u ← BitString.sampleList (M n)
        let v ← BitString.sampleList (M n * n)
        let delta ← BitString.sampleList n
        return (u ++ v, delta ++ subfieldVOLEMask n (M n) u v delta))
      if known then
        let r0' ← (do
          let u ← BitString.sampleList (M n)
          return u ++ subfieldVOLEMask n (M n) u (p.2.drop n) (p.2.take n))
        return (r0', p.2)
      else
        let r1' ← (do
          let delta ← BitString.sampleList n
          return delta ++ subfieldVOLEMask n (M n) (p.1.take (M n)) (p.1.drop (M n)) delta)
        return (p.1, r1')) =
    ProbComp.eval (do
      let u ← BitString.sampleList (M n)
      let v ← BitString.sampleList (M n * n)
      let delta ← BitString.sampleList n
      return (u ++ v, delta ++ subfieldVOLEMask n (M n) u v delta)) := by
  cases known
  · simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
    have hu_len : u.length = M n := BitString.length_of_mem_support_uniformList hu
    refine Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_
    rw [List.take_left' hu_len, List.drop_left' hu_len, PMF.bind_const]
  · simp only [↓reduceIte, BitString.eval_sampleList, rhl_inline, -Tactic.PRHL.bindAssocNamed]
    rhl_swap left delta to_front
    rhl_swap right delta to_front
    refine Probability.PMF.bind_congr_on_support _ _ _ fun delta hd => ?_
    simp_rw [fun u => subfieldVOLECorrelation_rsample_true_step M n u delta
      (BitString.length_of_mem_support_uniformList hd)]
    exact PMF.bind_const _ _

/-- Ideal subfield-VOLE correlation generator over `𝔽₂ ⊆ 𝔽₂^n` of batch length `M n`:
party `false` (VOLE sender) gets `u ++ v` (`u ∈ 𝔽₂^{M n}`, `v ∈ (𝔽₂^n)^{M n}`); party `true`
(VOLE receiver) gets `Δ ++ w` (`Δ ∈ 𝔽₂^n`, `w = v ⊕ u · Δ`). Both reverse samplers are exact. -/
noncomputable def subfieldVOLECorrelation (M : ℕ → ℕ)
    (hM : ComputableInPolyTime M encUnary encUnary) : ReverseSampleableCorrelation :=
  ReverseSampleableCorrelation.ofExact
    { sample := fun n => do
        let u ← BitString.sampleList (M n)
        let v ← BitString.sampleList (M n * n)
        let delta ← BitString.sampleList n
        return (u ++ v, delta ++ subfieldVOLEMask n (M n) u v delta)
      isPPT := by realize_ppt }
    (fun known n r =>
      if known then do
        let u ← BitString.sampleList (M n)
        return u ++ subfieldVOLEMask n (M n) u (r.drop n) (r.take n)
      else do
        let delta ← BitString.sampleList n
        return delta ++ subfieldVOLEMask n (M n) (r.take (M n)) (r.drop (M n)) delta)
    (fun known => by cases known <;> realize_ppt)
    (subfieldVOLECorrelation_rsample_exact M)

/-- Sampling specification of `subfieldVOLECorrelation`. -/
theorem subfieldVOLECorrelation_sample (M : ℕ → ℕ)
    (hM : ComputableInPolyTime M encUnary encUnary) (n : ℕ) :
    (subfieldVOLECorrelation M hM).sample n = do
      let u ← BitString.sampleList (M n)
      let v ← BitString.sampleList (M n * n)
      let delta ← BitString.sampleList n
      return (u ++ v, delta ++ subfieldVOLEMask n (M n) u v delta) := by
  unfold subfieldVOLECorrelation; rfl

/-- Reverse-sampling specification of `subfieldVOLECorrelation`. -/
theorem subfieldVOLECorrelation_rsample (M : ℕ → ℕ)
    (hM : ComputableInPolyTime M encUnary encUnary) (known : Bool) (n : ℕ) (r : List Bool) :
    (subfieldVOLECorrelation M hM).rsample known n r =
      if known then do
        let u ← BitString.sampleList (M n)
        return u ++ subfieldVOLEMask n (M n) u (r.drop n) (r.take n)
      else do
        let delta ← BitString.sampleList n
        return delta ++ subfieldVOLEMask n (M n) (r.take (M n)) (r.drop (M n)) delta := by
  unfold subfieldVOLECorrelation; rfl

end Cslib.Crypto
