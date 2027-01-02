/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Seeded randomness condensers, block sources, and lossless expander equivalence

A *`k ->_ε k'` seeded condenser* `cond : Input → Seed → Output` maps every `k`-source, paired with
an independent uniform seed, to a `(k', ε)`-source (`Cslib.Probability.IsCondenser`). It is
*strong* when `(U_Seed, cond X U_Seed)` is a `(k' + log₂ |Seed|, ε)`-source
(`Cslib.Probability.IsStrongCondenser`), matching the deficiency premise of
`Cslib.Probability.isStrongTwoSourceExtractor_of_resilient_condenser`. It is *lossless* when it
preserves all input and seed min-entropy (`IsLosslessCondenser`, `IsStrongLosslessCondenser`)
[Vadhan, Chapter 6][Vadhan2012].

## Main definitions

* `Cslib.Probability.CondenserParams`, `Cslib.Probability.BlockSourceParams`: named parameter
  records.
* `Cslib.Probability.IsCondenser`, `Cslib.Probability.IsStrongCondenser`,
  `Cslib.Probability.IsLosslessCondenser`, `Cslib.Probability.IsStrongLosslessCondenser`:
  seeded, strong, and lossless condenser predicates ([Vadhan2012], Definition 6.32).
* `Cslib.Probability.IsBlockSource`, `Cslib.Probability.IsMultiBlockSource`: two-block and
  multi-block weak random sources ([Vadhan2012], Definition 6.26).
* `Cslib.Probability.condenserGraph`, `Cslib.Probability.strongCondenserGraph`: bipartite
  neighbor relations associated to a condenser.

## Main results

* `Cslib.Probability.IsStrongCondenser.isCondenser`,
  `Cslib.Probability.IsStrongExtractor.isStrongCondenser`,
  `Cslib.Probability.isStrongCondenser_deficiency_iff`: seed forgetting, extractor embedding, and
  deficiency compatibility with `ResilientTwoSource`.
* `Cslib.Probability.exists_conditional_minEntropy_of_isSource_uniformFst`,
  `Cslib.Probability.IsStrongCondenser.comp_isStrongExtractor`: per-seed slice smoothing and
  zero-loss strong condenser-extractor composition.
* `Cslib.Probability.IsBlockSource.dist_strongExtractor_comp_le`,
  `Cslib.Probability.IsMultiBlockSource.dist_strongExtractor_sharedSeed_le`: strong block-source
  and shared-seed multi-block extraction ([Vadhan2012], Lemmas 6.27-6.28).
* `Cslib.Probability.exists_isBlockSource_close`,
  `Cslib.Probability.exists_isMultiBlockSource_close`: splitting high-rate sources into block
  sources ([Vadhan2012], Lemma 6.31).
* `Cslib.Probability.isStrongExtractor_prod_of_chainRule`: strong output-length amplification
  ([Vadhan2012], Lemma 6.38).
* `Cslib.Probability.isLosslessCondenser_iff_vertexExpander`,
  `Cslib.Probability.isStrongLosslessCondenser_iff_vertexExpander`,
  `Cslib.Probability.isStrongLosslessCondenser_of_isVertexExpander`: lossless condenser and
  bipartite vertex expander equivalence ([Vadhan2012], Proposition 6.33).

## References

* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Section 6.3, Definitions 6.26 and 6.32,
  Lemmas 6.27, 6.28, 6.31, and 6.38, and Proposition 6.33 (pp. 189-196).
* Reuses extractor definitions from `CslibFrontier.Probability.Extractor.Basic` (Samuel
  Schlesinger, Christian Reitwiessner), bipartite neighborhood definitions from
  `CslibFrontier.Foundations.Combinatorics.Expander.Bipartite` (Samuel Schlesinger, Karn Seth),
  and event-probability lemmas from `CslibFrontier.Probability.PMF.Event` (Josha Dekker,
  Devon Tuma, Kexing Ying, Samuel Schlesinger, Renfei Zhou).
-/

public section

namespace Cslib.Probability

open Finset Cslib.Probability.PMF
open scoped BigOperators NNReal

/-! ### Parameter records and condenser predicates -/

/-- Parameters of a `minEnt ->_err outEnt` seeded randomness condenser. -/
structure CondenserParams where
  /-- Lower bound on the input source's min-entropy. -/
  minEnt : ℝ
  /-- Lower bound on the condensed output's min-entropy (excluding the revealed seed in the strong
  case). -/
  outEnt : ℝ
  /-- Statistical-distance error bound. -/
  err : ℝ≥0

namespace CondenserParams

/-- Construct parameters for a lossless standard condenser with seed entropy `d`. -/
@[expose] def lossless (k d : ℝ) (ε : ℝ≥0) : CondenserParams := ⟨k, k + d, ε⟩

/-- Construct parameters for a lossless strong condenser (joint entropy `k + d`). -/
@[expose] def strongLossless (k : ℝ) (ε : ℝ≥0) : CondenserParams := ⟨k, k, ε⟩

/-- Construct parameters for a condenser of output deficiency `Δ` on an `m`-bit output space. -/
@[expose] def ofDeficiency (k m Δ : ℝ) (ε : ℝ≥0) : CondenserParams := ⟨k, m - Δ, ε⟩

/-- Total joint min-entropy `outEnt + d` of a strong condenser paired with seed entropy `d`. -/
@[expose] def strongOutEnt (p : CondenserParams) (d : ℝ) : ℝ := p.outEnt + d

@[simp, scoped grind =] theorem lossless_minEnt (k d : ℝ) (ε : ℝ≥0) :
    (lossless k d ε).minEnt = k := rfl
@[simp, scoped grind =] theorem lossless_outEnt (k d : ℝ) (ε : ℝ≥0) :
    (lossless k d ε).outEnt = k + d := rfl
@[simp, scoped grind =] theorem lossless_err (k d : ℝ) (ε : ℝ≥0) :
    (lossless k d ε).err = ε := rfl
@[simp, scoped grind =] theorem strongLossless_minEnt (k : ℝ) (ε : ℝ≥0) :
    (strongLossless k ε).minEnt = k := rfl
@[simp, scoped grind =] theorem strongLossless_outEnt (k : ℝ) (ε : ℝ≥0) :
    (strongLossless k ε).outEnt = k := rfl
@[simp, scoped grind =] theorem strongLossless_err (k : ℝ) (ε : ℝ≥0) :
    (strongLossless k ε).err = ε := rfl
@[simp, scoped grind =] theorem ofDeficiency_minEnt (k m Δ : ℝ) (ε : ℝ≥0) :
    (ofDeficiency k m Δ ε).minEnt = k := rfl
@[simp, scoped grind =] theorem ofDeficiency_outEnt (k m Δ : ℝ) (ε : ℝ≥0) :
    (ofDeficiency k m Δ ε).outEnt = m - Δ := rfl
@[simp, scoped grind =] theorem ofDeficiency_err (k m Δ : ℝ) (ε : ℝ≥0) :
    (ofDeficiency k m Δ ε).err = ε := rfl
@[scoped grind =] theorem strongOutEnt_eq (p : CondenserParams) (d : ℝ) :
    p.strongOutEnt d = p.outEnt + d := rfl

end CondenserParams

/-- Parameters of a `(firstEnt, secondEnt)` two-block source ([Vadhan2012], Definition 6.26). -/
structure BlockSourceParams where
  /-- Lower bound on the first block's min-entropy. -/
  firstEnt : ℝ
  /-- Lower bound on the second block's conditional min-entropy given any supported first block. -/
  secondEnt : ℝ

namespace BlockSourceParams

/-- Combined min-entropy `firstEnt + secondEnt` of a two-block source. -/
@[expose] def totalEnt (p : BlockSourceParams) : ℝ :=
  p.firstEnt + p.secondEnt

/-- Linear unfolding of `totalEnt`. -/
@[scoped grind =] theorem totalEnt_eq (p : BlockSourceParams) :
    p.totalEnt = p.firstEnt + p.secondEnt := rfl

end BlockSourceParams

section CondenserDefs

variable {Input Seed Output : Type*} [Fintype Seed] [Nonempty Seed] [Fintype Output]

/-- A **seeded randomness condenser** ([Vadhan2012], Definition 6.32): for every `p.minEnt`-source
on `Input`, applying `cond` with an independent uniform seed produces a `(p.outEnt, p.err)`-source
on `Output`. -/
@[expose] def IsCondenser (cond : Input → Seed → Output) (p : CondenserParams) : Prop :=
  ∀ source : PMF Input, p.minEnt ≤ minEntropy source →
    IsSource (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => cond x s)
      p.outEnt p.err

/-- A **strong seeded randomness condenser**: for every `p.minEnt`-source on `Input`, the pair
`(s, cond x s)` with an independent uniform seed `s` is a `(p.outEnt + log₂ |Seed|, p.err)`-source
on `Seed × Output`. -/
@[expose] def IsStrongCondenser (cond : Input → Seed → Output) (p : CondenserParams) : Prop :=
  ∀ source : PMF Input, p.minEnt ≤ minEntropy source →
    IsSource (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s))
      (p.strongOutEnt (Real.logb 2 (Fintype.card Seed))) p.err

/-- A **lossless seeded condenser** ([Vadhan2012], Definition 6.32): preserves all input and seed
min-entropy (`k ->_ε k + log₂ |Seed|`). -/
@[expose] def IsLosslessCondenser (cond : Input → Seed → Output) (k : ℝ) (ε : ℝ≥0) : Prop :=
  IsCondenser cond (CondenserParams.lossless k (Real.logb 2 (Fintype.card Seed)) ε)

/-- A **strong lossless seeded condenser**: `(U_Seed, cond X U_Seed)` is a
`(k + log₂ |Seed|, ε)`-source for every `k`-source `X`. -/
@[expose] def IsStrongLosslessCondenser (cond : Input → Seed → Output) (k : ℝ) (ε : ℝ≥0) : Prop :=
  IsStrongCondenser cond (CondenserParams.strongLossless k ε)

/-- A **two-block source** ([Vadhan2012], Definition 6.26): the first block has min-entropy at
least `p.firstEnt`, and conditioned on every supported first block the second block has
min-entropy at least `p.secondEnt`. -/
@[expose] def IsBlockSource {X₁ X₂ : Type*} (joint : PMF (X₁ × X₂))
    (p : BlockSourceParams) : Prop :=
  p.firstEnt ≤ minEntropy (joint.map Prod.fst) ∧
    ∀ x₁ ∈ (joint.map Prod.fst).support, p.secondEnt ≤ minEntropy (conditionalSnd joint x₁)

/-- A **`t`-block source** ([Vadhan2012], Definition 6.26): for `t + 1` blocks, the prefix
`Fin.init x` is a `t`-block source and, conditioned on every supported prefix, the last block
`x (Fin.last t)` has min-entropy at least `k (Fin.last t)`. -/
@[expose] def IsMultiBlockSource : ∀ {t : ℕ} {X : Type*}, PMF (Fin t → X) → (Fin t → ℝ) → Prop
  | 0, _, _, _ => True
  | t + 1, _, joint, k =>
      IsMultiBlockSource (joint.map Fin.init) (Fin.init k) ∧
        ∀ pref ∈ (joint.map Fin.init).support,
          k (Fin.last t) ≤
            minEntropy (conditionalSnd (joint.map fun x => (Fin.init x, x (Fin.last t))) pref)

/-- Every `0`-block distribution trivially satisfies `IsMultiBlockSource`. -/
@[simp, scoped grind =] theorem isMultiBlockSource_zero {X : Type*}
    (joint : PMF (Fin 0 → X)) (k : Fin 0 → ℝ) : IsMultiBlockSource joint k ↔ True := Iff.rfl

/-- Unfolding equation for `IsMultiBlockSource` on `t + 1` blocks. -/
@[simp, scoped grind =] theorem isMultiBlockSource_succ {t : ℕ} {X : Type*}
    (joint : PMF (Fin (t + 1) → X)) (k : Fin (t + 1) → ℝ) :
    IsMultiBlockSource joint k ↔ IsMultiBlockSource (joint.map Fin.init) (Fin.init k) ∧
      ∀ pref ∈ (joint.map Fin.init).support, k (Fin.last t) ≤
        minEntropy (conditionalSnd (joint.map fun x => (Fin.init x, x (Fin.last t))) pref) :=
  Iff.rfl

/-- Bipartite neighbor relation associated to a condenser `cond : Input → Seed → Output`. -/
@[expose] def condenserGraph (cond : Input → Seed → Output) (x : Input) (y : Output) : Prop :=
  ∃ s : Seed, cond x s = y

/-- Bipartite neighbor relation associated to a strong condenser `(x, s) ↦ (s, cond x s)`. -/
@[expose] def strongCondenserGraph (cond : Input → Seed → Output) (x : Input)
    (p : Seed × Output) : Prop :=
  cond x p.1 = p.2

/-- Decidability of `condenserGraph` when the seed is finite and output equality is decidable. -/
instance instDecidableCondenserGraph [DecidableEq Output] (cond : Input → Seed → Output)
    (x : Input) (y : Output) : Decidable (condenserGraph cond x y) :=
  Fintype.decidableExistsFintype

/-- Decidability of `strongCondenserGraph` when output equality is decidable. -/
instance instDecidableStrongCondenserGraph [DecidableEq Output] (cond : Input → Seed → Output)
    (x : Input) (p : Seed × Output) : Decidable (strongCondenserGraph cond x p) :=
  inferInstanceAs (Decidable (cond x p.1 = p.2))

variable {cond : Input → Seed → Output} {p p' : CondenserParams}

/-- Condensers are monotone in larger input min-entropy, smaller output min-entropy, and larger
error. -/
theorem IsCondenser.mono (h : IsCondenser cond p) (hmin : p.minEnt ≤ p'.minEnt)
    (hout : p'.outEnt ≤ p.outEnt) (herr : p.err ≤ p'.err) : IsCondenser cond p' :=
  fun source hsource => (h source (hmin.trans hsource)).mono hout herr

/-- Strong condensers are monotone in larger input min-entropy, smaller output min-entropy, and
larger error. -/
theorem IsStrongCondenser.mono (h : IsStrongCondenser cond p) (hmin : p.minEnt ≤ p'.minEnt)
    (hout : p'.outEnt ≤ p.outEnt) (herr : p.err ≤ p'.err) : IsStrongCondenser cond p' :=
  fun source hsource =>
    (h source (hmin.trans hsource)).mono
      (add_le_add_left hout (Real.logb 2 (Fintype.card Seed))) herr

/-- Two-block sources are monotone in smaller block min-entropies. -/
theorem IsBlockSource.mono {X₁ X₂ : Type*} {joint : PMF (X₁ × X₂)} {b b' : BlockSourceParams}
    (h : IsBlockSource joint b) (h₁ : b'.firstEnt ≤ b.firstEnt)
    (h₂ : b'.secondEnt ≤ b.secondEnt) : IsBlockSource joint b' :=
  ⟨h₁.trans h.1, fun x₁ hx₁ => h₂.trans (h.2 x₁ hx₁)⟩

/-- A two-block source with parameters `(k₁, k₂)` has joint min-entropy at least `k₁ + k₂`
([Vadhan2012], Section 6.3.1). -/
theorem IsBlockSource.le_minEntropy {X₁ X₂ : Type*} {joint : PMF (X₁ × X₂)} {b : BlockSourceParams}
    (h : IsBlockSource joint b) : b.totalEnt ≤ minEntropy joint := by
  rw [le_minEntropy_iff]
  intro ⟨x₁, x₂⟩
  by_cases hx₁ : x₁ ∈ (joint.map Prod.fst).support
  · have h1 := (le_minEntropy_iff _).mp h.1 x₁
    have h2 := (le_minEntropy_iff _).mp (h.2 x₁ hx₁) x₂
    rw [← marginal_mul_conditionalSnd joint x₁ x₂, ENNReal.toReal_mul, BlockSourceParams.totalEnt,
      neg_add, Real.rpow_add two_pos]
    exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (by positivity)
  · have hzero : joint (x₁, x₂) = 0 :=
      le_antisymm ((apply_le_map_fst joint x₁ x₂).trans_eq ((PMF.apply_eq_zero_iff _ _).mpr hx₁))
        bot_le
    rw [hzero, ENNReal.toReal_zero]
    positivity

scoped grind_pattern IsBlockSource.le_minEntropy => IsBlockSource joint b

/-- **Strong condensers are condensers**: discarding the revealed seed lowers the joint min-entropy
by at most `log₂ |Seed|` and cannot increase statistical distance. -/
theorem IsStrongCondenser.isCondenser (h : IsStrongCondenser cond p) : IsCondenser cond p := by
  intro source hsource
  obtain ⟨Q, hQ, hclose⟩ := h source hsource
  have hsnd :
      (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s)).map Prod.snd =
        (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => cond x s) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine ⟨Q.map Prod.snd, le_minEntropy_map_snd Q hQ, ?_⟩
  rw [StatisticallyClose, ← hsnd]
  exact (dist_map_le _ _ Prod.snd).trans hclose

/-- **Extractors are condensers** with output min-entropy `log₂ |Output|`. -/
theorem IsExtractor.isCondenser [Nonempty Output] {ext : Input → Seed → Output} {k : ℝ} {ε : ℝ≥0}
    (h : IsExtractor ext k (ε : ℝ)) :
    IsCondenser ext ⟨k, Real.logb 2 (Fintype.card Output), ε⟩ :=
  fun source hsource => ⟨PMF.uniformOfFintype Output, by simp, h source hsource⟩

/-- **Strong extractors are strong condensers** with output min-entropy `log₂ |Output|`. -/
theorem IsStrongExtractor.isStrongCondenser [Nonempty Output] {ext : Input → Seed → Output}
    {k : ℝ} {ε : ℝ≥0} (h : IsStrongExtractor ext k (ε : ℝ)) :
    IsStrongCondenser ext ⟨k, Real.logb 2 (Fintype.card Output), ε⟩ := by
  intro source hsource
  refine ⟨PMF.uniformOfFintype (Seed × Output), ?_, h source hsource⟩
  have hS : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hO : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [minEntropy_uniformOfFintype, Fintype.card_prod, Nat.cast_mul, Real.logb_mul hS hO,
    CondenserParams.strongOutEnt, add_comm]

/-- **Compatibility with `ResilientTwoSource`**: a strong condenser with deficiency `Δ` on
`Output` satisfies the exact `(log₂ |Seed × Output| - Δ, γ)` strong-condenser premise of
`isStrongTwoSourceExtractor_of_resilient_condenser`. -/
theorem isStrongCondenser_deficiency_iff {k Δ : ℝ} {γ : ℝ≥0} :
    IsStrongCondenser cond
        (CondenserParams.ofDeficiency k (Real.logb 2 (Fintype.card Output)) Δ γ) ↔
      ∀ q' : PMF Input, k ≤ minEntropy q' →
        IsSource (q'.bind fun y => (PMF.uniformOfFintype Seed).map fun i => (i, cond y i))
          (Real.logb 2 (Fintype.card (Seed × Output)) - Δ) γ := by
  simp only [IsStrongCondenser, CondenserParams.ofDeficiency_minEnt,
    CondenserParams.ofDeficiency_err]
  refine forall_congr' fun q' => ?_
  have : Nonempty Output := ⟨cond q'.support_nonempty.choose (Classical.arbitrary Seed)⟩
  have hS : (Fintype.card Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hO : (Fintype.card Output : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlog :
      (CondenserParams.ofDeficiency k (Real.logb 2 (Fintype.card Output)) Δ γ).strongOutEnt
        (Real.logb 2 (Fintype.card Seed)) =
        Real.logb 2 (Fintype.card (Seed × Output)) - Δ := by
    rw [CondenserParams.strongOutEnt, CondenserParams.ofDeficiency_outEnt, Fintype.card_prod,
      Nat.cast_mul, Real.logb_mul hS hO]
    ring
  rw [hlog]

/-- Transporting a strong condenser across an injective input embedding and equivalences on seed
and output spaces. -/
theorem IsStrongCondenser.comp_equiv {Input' Seed' Output' : Type*}
    [Fintype Seed'] [Nonempty Seed'] [Fintype Output']
    (h : IsStrongCondenser cond p) (eIn : Input' → Input) (heIn : Function.Injective eIn)
    (eSeed : Seed' ≃ Seed) (eOut : Output ≃ Output') :
    IsStrongCondenser (fun x s => eOut (cond (eIn x) (eSeed s))) p := by
  intro source hsource
  obtain ⟨Q, hQ, hclose⟩ := h (source.map eIn)
    (le_minEntropy_map_of_injOn source heIn.injOn hsource)
  let ePair : Seed × Output ≃ Seed' × Output' := Equiv.prodCongr eSeed.symm eOut
  have hcard : Fintype.card Seed' = Fintype.card Seed := Fintype.card_congr eSeed
  have hlaw :
      (source.bind fun x => (PMF.uniformOfFintype Seed').map fun s =>
          (s, eOut (cond (eIn x) (eSeed s)))) =
        ((source.map eIn).bind fun x =>
          (PMF.uniformOfFintype Seed).map fun s => (s, cond x s)).map ePair := by
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg source.bind (funext fun x => ?_)
    rw [Function.comp_apply, PMF.map_comp, ← uniformOfFintype_map_equiv eSeed, PMF.map_comp]
    exact congrArg (PMF.uniformOfFintype Seed').map (funext fun s => by simp [ePair])
  refine ⟨Q.map ePair, hcard ▸ le_minEntropy_map_of_injOn Q ePair.injective.injOn hQ, ?_⟩
  rw [StatisticallyClose, hlaw, dist_map_of_injective _ _ ePair.injective]
  exact hclose

end CondenserDefs

/-! ### Strong condenser-extractor composition -/

/-- **Per-seed slice smoothing for strong condensers**: if `P : PMF (Seed × Output)` has uniform
first marginal and is a `(k' + log₂ |Seed|, ε)`-source, then there exists a family of exact
`k'`-sources `Q : Seed → PMF Output` whose uniform-seed mixture lies within statistical distance
`ε` of `P`. -/
theorem exists_conditional_minEntropy_of_isSource_uniformFst {Seed Output : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output]
    (P : PMF (Seed × Output)) (hfst : P.map Prod.fst = PMF.uniformOfFintype Seed)
    {k' : ℝ} {ε : ℝ≥0} (hP : IsSource P (k' + Real.logb 2 (Fintype.card Seed)) ε) :
    ∃ Q : Seed → PMF Output, (∀ s, k' ≤ minEntropy (Q s)) ∧
      dist P ((PMF.uniformOfFintype Seed).bind fun s => (Q s).map (s, ·)) ≤ ε := by
  have : Nonempty Output := ⟨P.support_nonempty.choose.2⟩
  obtain ⟨R, hR_ent, hR_close⟩ := hP
  have hS_pos : (0 : ℝ) < Fintype.card Seed := Nat.cast_pos.mpr Fintype.card_pos
  have hO_pos : (0 : ℝ) < Fintype.card Output := Nat.cast_pos.mpr Fintype.card_pos
  have hk'_le : k' ≤ Real.logb 2 (Fintype.card Output) := by
    have hle := hR_ent.trans (minEntropy_le_logb_card R)
    rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul hS_pos.ne' hO_pos.ne'] at hle
    linarith
  have hcardM : 1 ≤ (Fintype.card Output : ℝ) * (2 : ℝ) ^ (-k') := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, one_le_div (by positivity),
      ← Real.rpow_logb two_pos (by norm_num) hO_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hk'_le
  have hex (s : Seed) : ∃ q : PMF Output, k' ≤ minEntropy q ∧
      dist (conditionalSnd P s) q =
        ∑ y : Output, max ((conditionalSnd P s y).toReal - 2 ^ (-k')) 0 := by
    obtain ⟨q, hq_le, hq_dist⟩ :=
      exists_mass_le_and_dist_eq_sum_excess (conditionalSnd P s) hcardM
    exact ⟨q, (le_minEntropy_iff q).mpr hq_le, hq_dist⟩
  choose Q hQ_ent hQ_dist using hex
  refine ⟨Q, hQ_ent, ?_⟩
  conv_lhs => rw [← bind_conditionalSnd P, hfst]
  rw [dist_bind_pair, show
      ∑ s : Seed, ((PMF.uniformOfFintype Seed) s).toReal * dist (conditionalSnd P s) (Q s) =
        ∑ p : Seed × Output,
          max ((P p).toReal - (2 : ℝ) ^ (-(k' + Real.logb 2 (Fintype.card Seed)))) 0 by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hQ_dist s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PMF.uniformOfFintype_apply_toReal, mul_max_of_nonneg _ _ (by positivity), mul_sub, mul_zero,
      show (Fintype.card Seed : ℝ)⁻¹ * (conditionalSnd P s y).toReal = (P (s, y)).toReal by
        rw [← marginal_mul_conditionalSnd P s y, hfst, ENNReal.toReal_mul,
          PMF.uniformOfFintype_apply_toReal],
      neg_add, Real.rpow_add two_pos,
      Real.rpow_neg zero_le_two (Real.logb 2 (Fintype.card Seed)),
      Real.rpow_logb two_pos (by norm_num) hS_pos, mul_comm]]
  exact (Finset.sum_le_sum fun p _ => max_le_max_right 0
    (sub_le_sub_left ((le_minEntropy_iff R).mp hR_ent p) _)).trans
    ((dist_eq_sum_max_sub_zero P R).symm.trans_le hR_close)

/-- **Strong condenser-extractor composition**: composing a strong `k ->_{ε₁} k'` condenser with a
strong `(k', ε₂)`-extractor using independent seeds yields a strong `(k, ε₁ + ε₂)`-extractor. -/
theorem IsStrongCondenser.comp_isStrongExtractor {Input Seed₁ Mid Seed₂ Output : Type*}
    [Fintype Seed₁] [Nonempty Seed₁] [Fintype Mid]
    [Fintype Seed₂] [Nonempty Seed₂] [Fintype Output] [Nonempty Output]
    {cond : Input → Seed₁ → Mid} {ext : Mid → Seed₂ → Output}
    {k k' ε₂ : ℝ} {ε₁ : ℝ≥0}
    (hcond : IsStrongCondenser cond ⟨k, k', ε₁⟩) (hext : IsStrongExtractor ext k' ε₂) :
    IsStrongExtractor (fun x (s : Seed₁ × Seed₂) => ext (cond x s.1) s.2) k ((ε₁ : ℝ) + ε₂) := by
  intro source hsource
  set P : PMF (Seed₁ × Mid) :=
    source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => (s₁, cond x s₁)
  have hfst : P.map Prod.fst = PMF.uniformOfFintype Seed₁ := by
    rw [PMF.map_bind, show (fun x => ((PMF.uniformOfFintype Seed₁).map fun s₁ =>
        (s₁, cond x s₁)).map Prod.fst) = fun _ => PMF.uniformOfFintype Seed₁ from funext fun _ =>
      (PMF.map_comp ..).trans (PMF.map_id _), PMF.bind_const]
  obtain ⟨Q, hQ_ent, hQ_dist⟩ :=
    exists_conditional_minEntropy_of_isSource_uniformFst P hfst (hcond source hsource)
  let K : Seed₁ × Mid → PMF ((Seed₁ × Seed₂) × Output) :=
    fun p => (PMF.uniformOfFintype Seed₂).map fun s₂ => ((p.1, s₂), ext p.2 s₂)
  have hreal :
      (source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map fun s =>
          (s, ext (cond x s.1) s.2)) = P.bind K := by
    simp only [P, K, ← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
      PMF.map_comp, Function.comp_def]
  let e := (Equiv.prodAssoc Seed₁ Seed₂ Output).symm
  have hmid :
      dist (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (Q s₁).map (s₁, ·)).bind K)
        (PMF.uniformOfFintype ((Seed₁ × Seed₂) × Output)) ≤ ε₂ := by
    rw [show (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (Q s₁).map (s₁, ·)).bind K) =
          ((PMF.uniformOfFintype Seed₁).bind fun s₁ =>
            ((Q s₁).bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
              (s₂, ext y s₂)).map (s₁, ·)).map e by
        simp only [K, e, Equiv.prodAssoc_symm_apply, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
          PMF.map_comp, Function.comp_def],
      ← uniformOfFintype_map_equiv e, ← uniformOfFintype_prod,
      dist_map_of_injective _ _ e.injective, dist_bind_pair]
    exact sum_toReal_mul_le_of_support _ fun s₁ _ => hext (Q s₁) (hQ_ent s₁)
  rw [hreal]
  exact (dist_triangle _ _ _).trans (add_le_add ((dist_bind_le _ _ K).trans hQ_dist) hmid)

/-! ### Block-source extraction and splitting (Vadhan2012, Lemmas 6.27, 6.28, 6.31) -/

/-- **Strong two-block extraction** ([Vadhan2012], Lemma 6.27, strong form): given a `(k₁, k₂)`
block source `(X₁, X₂)`, an extractor `ext₁` (from `X₁` with seed `Seed₁`), and a strong extractor
`ext₂` (from `X₂` outputting `Seed₁ × Out₂`), using `ext₂`'s first output as `ext₁`'s seed produces
`(s₂, ext₁ x₁ y₁, z₂)` within statistical distance `ε₁ + ε₂` of uniform. -/
theorem IsBlockSource.dist_strongExtractor_comp_le {X₁ X₂ Seed₁ Seed₂ Out₁ Out₂ : Type*}
    [Finite X₁] [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂] [Nonempty Seed₂]
    [Fintype Out₁] [Nonempty Out₁] [Fintype Out₂] [Nonempty Out₂]
    {joint : PMF (X₁ × X₂)} {b : BlockSourceParams} (hb : IsBlockSource joint b)
    {ext₁ : X₁ → Seed₁ → Out₁} {ext₂ : X₂ → Seed₂ → Seed₁ × Out₂} {ε₁ ε₂ : ℝ}
    (hext₁ : IsExtractor ext₁ b.firstEnt ε₁)
    (hext₂ : IsStrongExtractor ext₂ b.secondEnt ε₂) :
    dist
      (joint.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
        (s₂, ext₁ x.1 (ext₂ x.2 s₂).1, (ext₂ x.2 s₂).2))
      (PMF.uniformOfFintype (Seed₂ × Out₁ × Out₂)) ≤ ε₁ + ε₂ := by
  let mid : PMF (Seed₂ × Out₁ × Out₂) :=
    (joint.map Prod.fst).bind fun x₁ =>
      (PMF.uniformOfFintype (Seed₂ × Seed₁ × Out₂)).map fun p => (p.1, ext₁ x₁ p.2.1, p.2.2)
  have hstep₂ :
      dist
        (joint.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
          (s₂, ext₁ x.1 (ext₂ x.2 s₂).1, (ext₂ x.2 s₂).2))
        mid ≤ ε₂ := by
    rw [show (joint.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
          (s₂, ext₁ x.1 (ext₂ x.2 s₂).1, (ext₂ x.2 s₂).2)) =
        (joint.map Prod.fst).bind fun x₁ =>
          ((conditionalSnd joint x₁).bind fun x₂ =>
            (PMF.uniformOfFintype Seed₂).map fun s₂ => (s₂, ext₂ x₂ s₂)).map fun p =>
              (p.1, ext₁ x₁ p.2.1, p.2.2) by
      conv_lhs => rw [← bind_conditionalSnd joint]
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]]
    exact dist_bind_right_le_of_le (joint.map Prod.fst) _ _ fun x₁ hx₁ =>
      (dist_map_le _ _ _).trans (hext₂ (conditionalSnd joint x₁) (hb.2 x₁ hx₁))
  have hstep₁ : dist mid (PMF.uniformOfFintype (Seed₂ × Out₁ × Out₂)) ≤ ε₁ := by
    let kernel : Out₁ → PMF (Seed₂ × Out₁ × Out₂) := fun y₁ =>
      (PMF.uniformOfFintype (Seed₂ × Out₂)).map fun u => (u.1, y₁, u.2)
    rw [show mid = ((joint.map Prod.fst).bind fun x₁ =>
            (PMF.uniformOfFintype Seed₁).map fun s₁ => ext₁ x₁ s₁).bind kernel by
        simp only [mid, kernel, ← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
          PMF.map_comp, Function.comp_def]
        congr 1 with x₁ : 1
        rw [PMF.bind_comm (PMF.uniformOfFintype Seed₂)],
      show PMF.uniformOfFintype (Seed₂ × Out₁ × Out₂) =
        (PMF.uniformOfFintype Out₁).bind kernel by
        simp only [kernel, ← uniformOfFintype_prod, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm (PMF.uniformOfFintype Seed₂)]]
    exact (dist_bind_le _ _ _).trans (hext₁ (joint.map Prod.fst) hb.1)
  exact (dist_triangle _ mid _).trans (by linarith)

/-- Equivalence splitting a `(t + 1)`-tuple into its `t`-prefix and last entry. -/
private def finSnocEquiv (t : ℕ) (α : Type*) : (Fin (t + 1) → α) ≃ (Fin t → α) × α where
  toFun x := (Fin.init x, x (Fin.last t))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := by simp [Fin.init_snoc, Fin.snoc_last]

/-- **Strong multi-block shared-seed extraction** ([Vadhan2012], Lemma 6.28, strong shared-seed
remark): applying strong extractors `ext i` with a single shared uniform seed across a `t`-block
source produces `(s, fun i => ext i (X i) s)` within statistical distance `∑ i, ε i` of uniform. -/
theorem IsMultiBlockSource.dist_strongExtractor_sharedSeed_le {t : ℕ} {X Seed Output : Type*}
    [Finite X] [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    {joint : PMF (Fin t → X)} {k ε : Fin t → ℝ}
    (hb : IsMultiBlockSource joint k)
    {ext : Fin t → X → Seed → Output}
    (hext : ∀ i, IsStrongExtractor (ext i) (k i) (ε i)) :
    dist
      (joint.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, fun i => ext i (x i) s))
      (PMF.uniformOfFintype (Seed × (Fin t → Output))) ≤ ∑ i : Fin t, ε i := by
  induction t with
  | zero =>
    let e0 := (Equiv.prodUnique Seed (Fin 0 → Output)).symm
    rw [← uniformOfFintype_map_equiv e0, show (joint.bind fun x => (PMF.uniformOfFintype Seed).map
      fun s => (s, fun i : Fin 0 => ext i (x i) s)) = (PMF.uniformOfFintype Seed).map e0 from by
      simpa only [show (⇑e0 : Seed → Seed × (Fin 0 → Output)) = fun s => (s, default) from rfl,
        Subsingleton.elim (fun (i : Fin 0) => ext i _ _) default] using PMF.bind_const joint _,
      dist_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ t ih =>
    let snoc : Seed × (Fin t → Output) × Output ≃ Seed × (Fin (t + 1) → Output) :=
      Equiv.prodCongr (Equiv.refl Seed) (finSnocEquiv t Output).symm
    let mid : PMF (Seed × (Fin (t + 1) → Output)) :=
      ((joint.map Fin.init).bind fun pref => (PMF.uniformOfFintype (Seed × Output)).map fun p =>
        (p.1, (fun j : Fin t => ext j.castSucc (pref j) p.1), p.2)).map snoc
    have hstep_last :
        dist (joint.bind fun x => (PMF.uniformOfFintype Seed).map fun s =>
            (s, fun i => ext i (x i) s)) mid ≤ ε (Fin.last t) := by
      have hreal :
          (joint.bind fun x => (PMF.uniformOfFintype Seed).map fun s =>
              (s, fun i => ext i (x i) s)) =
            ((joint.map Fin.init).bind fun pref =>
              ((conditionalSnd (joint.map (finSnocEquiv t X)) pref).bind fun xt =>
                (PMF.uniformOfFintype Seed).map fun s => (s, ext (Fin.last t) xt s)).map fun p =>
                  (p.1, (fun j : Fin t => ext j.castSucc (pref j) p.1), p.2)).map snoc := by
        calc _ = ((joint.map (finSnocEquiv t X)).bind fun pair =>
                (PMF.uniformOfFintype Seed).map fun s =>
                  (s, (fun j : Fin t => ext j.castSucc (pair.1 j) s),
                    ext (Fin.last t) pair.2 s)).map snoc := by
              rw [PMF.bind_map, PMF.map_bind]
              refine congrArg joint.bind (funext fun x => ?_)
              rw [Function.comp_apply, PMF.map_comp]
              exact congrArg (PMF.uniformOfFintype Seed).map (funext fun s => Prod.ext rfl
                (funext fun i => by
                  cases i using Fin.lastCases <;> simp [snoc, finSnocEquiv, Fin.init]))
          _ = _ := by
              conv_lhs => rw [← bind_conditionalSnd (joint.map (finSnocEquiv t X))]
              simp only [finSnocEquiv, Equiv.coe_fn_mk, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
                PMF.map_comp, Function.comp_def]
      rw [hreal, dist_map_of_injective _ _ snoc.injective]
      exact dist_bind_right_le_of_le (joint.map Fin.init) _ _ fun pref hpref =>
        (dist_map_le _ _ _).trans (hext (Fin.last t) _ (hb.2 pref hpref))
    have hstep_ih :
        dist mid (PMF.uniformOfFintype (Seed × (Fin (t + 1) → Output))) ≤
          ∑ i : Fin t, ε i.castSucc := by
      rw [show mid = ((joint.map Fin.init).bind fun pref => (PMF.uniformOfFintype Seed).map
            fun s => (s, fun j : Fin t => ext j.castSucc (pref j) s)).bind fun q =>
            (PMF.uniformOfFintype Output).map fun y => snoc (q.1, q.2, y) by
          simp only [mid, ← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
            PMF.map_comp, Function.comp_def],
        ← uniformOfFintype_map_equiv snoc,
        show (PMF.uniformOfFintype (Seed × (Fin t → Output) × Output)).map snoc =
          (PMF.uniformOfFintype (Seed × (Fin t → Output))).bind fun q =>
            (PMF.uniformOfFintype Output).map fun y => snoc (q.1, q.2, y) by
          simp only [← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
            PMF.map_comp, Function.comp_def]]
      exact (dist_bind_le _ _ _).trans (ih hb.1 fun i => hext i.castSucc)
    rw [Fin.sum_univ_castSucc]
    exact (dist_triangle _ mid _).trans (by linarith)

/-- **Splitting a high-rate source into a two-block source** ([Vadhan2012], Lemma 6.31): any
`(log₂ |X₁| + log₂ |X₂| - Δ)`-source on `X₁ × X₂` is `ε`-close (`0 < ε ≤ 1`) to a
`(log₂ |X₁| - Δ, log₂ |X₂| - Δ - log₂ ε⁻¹)` two-block source with the same first marginal. -/
theorem exists_isBlockSource_close {X₁ X₂ : Type*} [Fintype X₁]
    [Fintype X₂] (joint : PMF (X₁ × X₂)) {Δ ε : ℝ}
    (hjoint : Real.logb 2 (Fintype.card X₁) + Real.logb 2 (Fintype.card X₂) - Δ ≤ minEntropy joint)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ joint' : PMF (X₁ × X₂),
      IsBlockSource joint'
        ⟨Real.logb 2 (Fintype.card X₁) - Δ,
          Real.logb 2 (Fintype.card X₂) - Δ - Real.logb 2 ε⁻¹⟩ ∧
      dist joint joint' ≤ ε ∧ joint'.map Prod.fst = joint.map Prod.fst := by
  classical
  have : Nonempty X₁ := ⟨joint.support_nonempty.choose.1⟩
  have : Nonempty X₂ := ⟨joint.support_nonempty.choose.2⟩
  have h1_pos : (0 : ℝ) < Fintype.card X₁ := Nat.cast_pos.mpr Fintype.card_pos
  have h2_pos : (0 : ℝ) < Fintype.card X₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ : 0 ≤ Δ := by
    have hle := hjoint.trans (minEntropy_le_logb_card joint)
    rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul h1_pos.ne' h2_pos.ne'] at hle
    linarith
  have hfst_ent : Real.logb 2 (Fintype.card X₁) - Δ ≤ minEntropy (joint.map Prod.fst) := by
    rw [show joint.map Prod.fst = (joint.map Prod.swap).map Prod.snd from
      (PMF.map_comp Prod.swap joint Prod.snd).symm]
    exact le_minEntropy_map_snd (joint.map Prod.swap)
      (le_minEntropy_map_of_injOn joint Prod.swap_injective.injOn (by linarith))
  let G : Set X₁ := {x₁ | ε / Fintype.card X₁ ≤ ((joint.map Prod.fst) x₁).toReal}
  let kernel : X₁ → PMF X₂ := fun x₁ =>
    if x₁ ∈ G then conditionalSnd joint x₁ else PMF.uniformOfFintype X₂
  let joint' : PMF (X₁ × X₂) :=
    (joint.map Prod.fst).bind fun x₁ => (kernel x₁).map (x₁, ·)
  have hfst_eq : joint'.map Prod.fst = joint.map Prod.fst := map_fst_bind_pair _ _
  refine ⟨joint', ⟨hfst_eq ▸ hfst_ent, fun x₁ hx₁ => ?_⟩, ?_, hfst_eq⟩
  · rw [hfst_eq] at hx₁
    rw [conditionalSnd_bind_pair _ _ x₁ hx₁]
    dsimp only [kernel]
    split_ifs with hxG
    · rw [le_minEntropy_iff]
      intro x₂
      have hmarg_pos : 0 < ((joint.map Prod.fst) x₁).toReal := (div_pos hε0 h1_pos).trans_le hxG
      have hmul : ((joint.map Prod.fst) x₁).toReal * (conditionalSnd joint x₁ x₂).toReal =
          (joint (x₁, x₂)).toReal := by rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
      have hdiv : (conditionalSnd joint x₁ x₂).toReal ≤
          (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X₁) + Real.logb 2 (Fintype.card X₂) - Δ)) /
            (ε / Fintype.card X₁) :=
        ((eq_div_iff hmarg_pos.ne').mpr (by linarith)).trans_le <|
          div_le_div₀ (by positivity) ((le_minEntropy_iff joint).mp hjoint (x₁, x₂))
            (div_pos hε0 h1_pos) hxG
      refine hdiv.trans_eq ?_
      rw [show -(Real.logb 2 (Fintype.card X₁) + Real.logb 2 (Fintype.card X₂) - Δ) =
          -(Real.logb 2 (Fintype.card X₂) - Δ - Real.logb 2 ε⁻¹) -
            Real.logb 2 (Fintype.card X₁) - Real.logb 2 ε⁻¹ by ring,
        Real.rpow_sub two_pos, Real.rpow_sub two_pos,
        Real.rpow_logb two_pos (by norm_num) h1_pos,
        Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hε0)]
      field_simp
    · rw [minEntropy_uniformOfFintype]
      linarith [Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)]
  · conv_lhs => rw [← bind_conditionalSnd joint]
    refine (dist_bind_pair_le_of_compl_le (joint.map Prod.fst) (conditionalSnd joint) kernel G
      le_rfl ?_ fun x₁ hx₁ _ => by simp [kernel, hx₁]).trans_eq (add_zero ε)
    simpa only [G, Set.compl_ofPred, not_le] using
      toOuterMeasure_badLeak_le (joint.map Prod.fst) hε0.le

/-- **Multi-block splitting** (iterated [Vadhan2012], Lemma 6.31): any `(t * log₂ |X| - Δ)`-source
on `Fin t → X` is `((t - 1) * ε)`-close (`0 < ε ≤ 1`) to a `t`-block source where each
block has conditional min-entropy at least `log₂ |X| - Δ - log₂ ε⁻¹`. -/
theorem exists_isMultiBlockSource_close {t : ℕ} {X : Type*} [Fintype X]
    (joint : PMF (Fin t → X)) {Δ ε : ℝ}
    (hjoint : (t : ℝ) * Real.logb 2 (Fintype.card X) - Δ ≤ minEntropy joint)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ joint' : PMF (Fin t → X),
      IsMultiBlockSource joint' (fun _ => Real.logb 2 (Fintype.card X) - Δ - Real.logb 2 ε⁻¹) ∧
      dist joint joint' ≤ ((t - 1 : ℕ) : ℝ) * ε := by
  classical
  have hcard (n : ℕ) : Real.logb 2 (Fintype.card (Fin n → X)) =
      (n : ℝ) * Real.logb 2 (Fintype.card X) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
  have hlog : 0 ≤ Real.logb 2 ε⁻¹ := Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)
  have hΔ : 0 ≤ Δ := by
    linarith [hjoint.trans (minEntropy_le_logb_card joint), hcard t]
  induction t with
  | zero => exact ⟨joint, (isMultiBlockSource_zero joint _).mpr trivial, by simp⟩
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine ⟨joint, (isMultiBlockSource_succ _ _).mpr ⟨trivial, fun pref _ => ?_⟩, by simp⟩
      rw [show (joint.map fun x => (Fin.init x, x (Fin.last 0))) =
            (PMF.pure pref).bind fun p => (joint.map fun x => x 0).map (p, ·) by
          rw [PMF.pure_bind, PMF.map_comp]
          exact congrArg joint.map (funext fun _ => Prod.ext (Subsingleton.elim _ _) rfl),
        conditionalSnd_bind_pair _ _ pref (by simp)]
      exact (sub_le_self _ hlog).trans <| le_minEntropy_map_of_injOn joint
        (fun _ _ _ _ hxy => funext fun j => by simpa [Fin.eq_zero j] using hxy)
        (by simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hjoint)
    · have : Nonempty X := ⟨joint.support_nonempty.choose 0⟩
      let e := finSnocEquiv t X
      obtain ⟨J1, hJ1_blk, hJ1_dist, -⟩ := exists_isBlockSource_close (Δ := Δ) (joint.map e)
        (le_minEntropy_map_of_injOn joint e.injective.injOn (by
          rw [hcard t]
          push_cast at hjoint
          linarith)) hε0 hε1
      obtain ⟨P_pre, hP_pre_mb, hP_pre_dist⟩ := ih (J1.map Prod.fst) (hcard t ▸ hJ1_blk.1)
      let ker : (Fin t → X) → PMF X := fun pref =>
        if pref ∈ (J1.map Prod.fst).support then conditionalSnd J1 pref else PMF.uniformOfFintype X
      let J2 : PMF ((Fin t → X) × X) := P_pre.bind fun pref => (ker pref).map (pref, ·)
      have hJ2_init : (J2.map e.symm).map Fin.init = P_pre := by
        rw [PMF.map_comp,
          show Fin.init ∘ e.symm = Prod.fst from funext fun ⟨f, y⟩ => by simp [e, finSnocEquiv],
          map_fst_bind_pair]
      refine ⟨J2.map e.symm, ⟨hJ2_init ▸ hP_pre_mb, fun pref hpref => ?_⟩, ?_⟩
      · rw [PMF.map_comp, show (fun x => (Fin.init x, x (Fin.last t))) ∘ e.symm = id from
          e.self_comp_symm, PMF.map_id, conditionalSnd_bind_pair _ _ pref (hJ2_init ▸ hpref)]
        dsimp only [ker]
        split_ifs with hmem
        · exact hJ1_blk.2 pref hmem
        · rw [minEntropy_uniformOfFintype]
          linarith
      · have hJ1_eq : J1 = (J1.map Prod.fst).bind fun pref => (ker pref).map (pref, ·) := by
          conv_lhs => rw [← bind_conditionalSnd J1]
          refine PMF.ext fun ⟨a, b⟩ => ?_
          rw [bind_map_prodMk_apply, bind_map_prodMk_apply]
          by_cases ha : a ∈ (J1.map Prod.fst).support
          · simp only [ker, ha, ↓reduceIte]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr ha]
        rw [← dist_map_of_injective _ _ e.injective, PMF.map_comp, e.self_comp_symm, PMF.map_id,
          Nat.add_sub_cancel]
        have hJ12 : dist J1 J2 ≤ ((t - 1 : ℕ) : ℝ) * ε :=
          hJ1_eq ▸ (dist_bind_le (J1.map Prod.fst) P_pre _).trans hP_pre_dist
        rw [Nat.cast_sub ht_pos, Nat.cast_one] at hJ12
        exact (dist_triangle (joint.map e) J1 J2).trans (by linarith)

/-! ### Strong output-length amplification (Vadhan2012, Lemma 6.38, strong form) -/

/-- Conditional second-stage extraction step used in `isStrongExtractor_prod_of_chainRule`. -/
private theorem dist_second_ext_given_first {Input Seed₂ Out₁ Out₂ : Type*}
    [Fintype Seed₂] [Nonempty Seed₂] [Fintype Out₁] [Fintype Out₂] [Nonempty Out₂]
    (source : PMF Input) (f₁ : Input → Out₁) {ext₂ : Input → Seed₂ → Out₂}
    {k₁ ε₂ ε₃ : ℝ} (hsource : k₁ ≤ minEntropy source) (hε₂ : 0 ≤ ε₂) (hε₃0 : 0 < ε₃)
    (hext₂ : IsStrongExtractor ext₂
      (k₁ - Real.logb 2 (Fintype.card Out₁) - Real.logb 2 ε₃⁻¹) ε₂) :
    dist
      (source.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ => (f₁ x, (s₂, ext₂ x s₂)))
      ((source.map f₁).bind fun y₁ => (PMF.uniformOfFintype (Seed₂ × Out₂)).map (y₁, ·)) ≤
      ε₃ + ε₂ := by
  let J : PMF (Out₁ × Input) := source.map fun x => (f₁ x, x)
  have hJ_fst : J.map Prod.fst = source.map f₁ := (PMF.map_comp ..).trans rfl
  have hJ_snd : J.map Prod.snd = source := (PMF.map_comp ..).trans (PMF.map_id source)
  have hL :
      (source.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ => (f₁ x, (s₂, ext₂ x s₂))) =
        (J.map Prod.fst).bind fun y₁ =>
          ((conditionalSnd J y₁).bind fun x =>
            (PMF.uniformOfFintype Seed₂).map fun s₂ => (s₂, ext₂ x s₂)).map (y₁, ·) := by
    rw [show (source.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
        (f₁ x, (s₂, ext₂ x s₂))) = J.bind fun p => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
          (p.1, (s₂, ext₂ p.2 s₂)) by simp [J, PMF.bind_map, Function.comp_def]]
    conv_lhs => rw [← bind_conditionalSnd J]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hL, ← hJ_fst]
  let G : Set Out₁ := {y₁ | ε₃ / Fintype.card Out₁ ≤ ((J.map Prod.fst) y₁).toReal}
  refine dist_bind_pair_le_of_compl_le (J.map Prod.fst) _ _ G hε₂ ?_ fun y₁ hy₁ _ =>
    hext₂ (conditionalSnd J y₁) ?_
  · simpa only [G, Set.compl_ofPred, not_le] using
      toOuterMeasure_badLeak_le (J.map Prod.fst) hε₃0.le
  · simpa only [PMF.map_id] using minEntropy_map_conditionalSnd_ge_of_apply_ge J id hε₃0
      (by simpa only [PMF.map_id, hJ_snd]) hy₁

/-- **Strong output-length amplification** ([Vadhan2012], Lemma 6.38, strong form): applying a
strong `(k₁, ε₁)`-extractor `ext₁` and a strong `(k₁ - log₂ |Out₁| - log₂ ε₃⁻¹, ε₂)`-extractor
`ext₂` with independent seeds to the same `k₁`-source yields a strong `(k₁, ε₁ + ε₂ + ε₃)`-extractor
with output `Out₁ × Out₂`. -/
theorem isStrongExtractor_prod_of_chainRule {Input Seed₁ Seed₂ Out₁ Out₂ : Type*}
    [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂] [Nonempty Seed₂]
    [Fintype Out₁] [Nonempty Out₁] [Fintype Out₂] [Nonempty Out₂]
    {ext₁ : Input → Seed₁ → Out₁} {ext₂ : Input → Seed₂ → Out₂}
    {k₁ ε₁ ε₂ ε₃ : ℝ} (hε₃0 : 0 < ε₃) (hε₃1 : ε₃ ≤ 1)
    (hext₁ : IsStrongExtractor ext₁ k₁ ε₁)
    (hext₂ : IsStrongExtractor ext₂
      (k₁ - Real.logb 2 (Fintype.card Out₁) - Real.logb 2 ε₃⁻¹) ε₂) :
    IsStrongExtractor (fun x (s : Seed₁ × Seed₂) => (ext₁ x s.1, ext₂ x s.2))
      k₁ (ε₁ + ε₂ + ε₃) := by
  intro source hsource
  have hε₂_nn : 0 ≤ ε₂ := dist_nonneg.trans <| hext₂ source <| by
    linarith [Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (Fintype.card_pos (α := Out₁))),
      Real.logb_nonneg one_lt_two ((one_le_inv₀ hε₃0).mpr hε₃1)]
  let e : ((Seed₁ × Seed₂) × (Out₁ × Out₂)) ≃ Seed₁ × (Out₁ × (Seed₂ × Out₂)) :=
    ⟨fun p => (p.1.1, (p.2.1, (p.1.2, p.2.2))), fun p => ((p.1, p.2.2.1), (p.2.1, p.2.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  let mid : PMF (Seed₁ × (Out₁ × (Seed₂ × Out₂))) :=
    (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
      ((source.map fun x => ext₁ x s₁).bind fun y₁ =>
        (PMF.uniformOfFintype (Seed₂ × Out₂)).map (y₁, ·)).map (s₁, ·)
  have hstep₂ :
      dist ((source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map fun s =>
          (s, (ext₁ x s.1, ext₂ x s.2))).map e) mid ≤ ε₃ + ε₂ := by
    rw [show ((source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map fun s =>
            (s, (ext₁ x s.1, ext₂ x s.2))).map e) =
          (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
            (source.bind fun x => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
              (ext₁ x s₁, (s₂, ext₂ x s₂))).map (s₁, ·) by
        simp only [e, Equiv.coe_fn_mk, ← uniformOfFintype_prod, PMF.map_bind,
          PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm source],
      dist_bind_pair]
    exact sum_toReal_mul_le_of_support _ fun s₁ _ =>
      dist_second_ext_given_first source (fun x => ext₁ x s₁) hsource hε₂_nn hε₃0 hext₂
  have hstep₁ :
      dist mid (PMF.uniformOfFintype (Seed₁ × (Out₁ × (Seed₂ × Out₂)))) ≤ ε₁ := by
    rw [show mid =
          (source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => (s₁, ext₁ x s₁)).bind
            fun p => (PMF.uniformOfFintype (Seed₂ × Out₂)).map fun q => (p.1, p.2, q) by
        simp only [mid, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [PMF.bind_comm source],
      show PMF.uniformOfFintype (Seed₁ × (Out₁ × (Seed₂ × Out₂))) =
        (PMF.uniformOfFintype (Seed₁ × Out₁)).bind fun p =>
          (PMF.uniformOfFintype (Seed₂ × Out₂)).map fun q => (p.1, p.2, q) by
        simp only [← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
          Function.comp_def]]
    exact (dist_bind_le _ _ _).trans (hext₁ source hsource)
  rw [← dist_map_of_injective _ _ e.injective, uniformOfFintype_map_equiv e]
  exact (dist_triangle _ mid _).trans (by linarith)

/-! ### Lossless condensers and bipartite vertex expanders (Vadhan2012, Proposition 6.33) -/

section ExpanderEquivalence

variable {Input Seed Output : Type*} [Finite Input] [Fintype Seed] [Nonempty Seed]
  [Fintype Output] [DecidableEq Output]

omit [Finite Input] [Nonempty Seed] in
private theorem neighbors_condenserGraph_eq (cond : Input → Seed → Output) (S : Finset Input) :
    Cslib.Bipartite.neighbors (condenserGraph cond) S =
      S.biUnion fun x => Finset.univ.image (cond x) := by
  ext y
  simp [Cslib.Bipartite.mem_neighbors, condenserGraph]

private theorem card_flat_bind_excess (cond : Input → Seed → Output) (S : Finset Input)
    (hS : S.Nonempty) :
    let P := (uniformOfFinset S hS).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => cond x s
    ∑ y : Output, max ((P y).toReal - ((#S : ℝ) * Fintype.card Seed)⁻¹) 0 =
      1 - (#(Cslib.Bipartite.neighbors (condenserGraph cond) S) : ℝ) /
        ((#S : ℝ) * Fintype.card Seed) := by
  classical
  cases nonempty_fintype Input
  intro P
  set K : ℝ := (#S : ℝ)
  set D : ℝ := (Fintype.card Seed : ℝ)
  have hKD : 0 < K * D := mul_pos (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  let cnt (y : Output) : ℕ := #((S ×ˢ (Finset.univ : Finset Seed)).filter fun p => cond p.1 p.2 = y)
  have hPy (y : Output) : (P y).toReal = (cnt y : ℝ) / (K * D) := by
    rw [bind_apply_toReal]
    simp_rw [uniformOfFinset_apply_toReal, map_apply_toReal, PMF.uniformOfFintype_apply_toReal,
      ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [show (∑ x ∈ S, K⁻¹ * ∑ s : Seed, if y = cond x s then D⁻¹ else 0) =
        (∑ x ∈ S, ∑ s : Seed, if cond x s = y then (1 : ℝ) else 0) / (K * D) by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by
        by_cases h : y = cond x s <;> simp [h, eq_comm, div_eq_mul_inv, mul_comm]]
    simp only [cnt, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  set N : Finset Output := Cslib.Bipartite.neighbors (condenserGraph cond) S
  have hmem (y : Output) : y ∈ N ↔ 1 ≤ cnt y := by
    simp [N, neighbors_condenserGraph_eq, cnt, Finset.Nonempty]
  have hsum_cnt : ∑ y ∈ N, (cnt y : ℝ) = K * D := by
    have hpart : ∑ y : Output, cnt y = #(S ×ˢ (Finset.univ : Finset Seed)) := by
      simpa only [cnt, Finset.card_filter] using
        (Finset.sum_comm (s := (Finset.univ : Finset Output))
          (t := S ×ˢ (Finset.univ : Finset Seed))
          (f := fun y p => if cond p.1 p.2 = y then 1 else 0)).trans (by simp)
    have hsub : ∑ y ∈ N, cnt y = ∑ y : Output, cnt y :=
      Finset.sum_subset (Finset.subset_univ N) fun y _ hy =>
        Nat.lt_one_iff.mp (not_le.mp ((hmem y).not.mp hy))
    rw [← Nat.cast_sum, hsub, hpart, Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have hterm (y : Output) :
      max ((P y).toReal - (K * D)⁻¹) 0 =
        if y ∈ N then ((cnt y : ℝ) - 1) / (K * D) else 0 := by
    rw [hPy y]
    by_cases hy : y ∈ N
    · have h1 : (1 : ℝ) ≤ cnt y := Nat.one_le_cast.mpr ((hmem y).mp hy)
      rw [ite_eq_left hy, ← one_div, ← sub_div, max_eq_left (div_nonneg (by linarith) hKD.le)]
    · have h0 : cnt y = 0 := Nat.lt_one_iff.mp (not_le.mp ((hmem y).not.mp hy))
      rw [ite_eq_right hy, h0, Nat.cast_zero, zero_div, zero_sub,
        max_eq_right (neg_nonpos.mpr (inv_nonneg.mpr hKD.le))]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_cnt,
    Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, div_self hKD.ne']

omit [Finite Input] in
/-- **Lossless condenser implies `(= 2^k, (1 - ε) |Seed|)` vertex expansion** ([Vadhan2012],
Proposition 6.33, forward direction). -/
theorem IsLosslessCondenser.le_card_neighbors {cond : Input → Seed → Output} {k : ℕ} {ε : ℝ≥0}
    (h : IsLosslessCondenser cond k ε) {S : Finset Input} (hS : #S = 2 ^ k) :
    (1 - (ε : ℝ)) * Fintype.card Seed * (2 ^ k : ℝ) ≤
      #(Cslib.Bipartite.neighbors (condenserGraph cond) S) := by
  classical
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS ▸ Nat.two_pow_pos k)
  have hU_ent : (k : ℝ) ≤ minEntropy (uniformOfFinset S hS_ne) := by
    rw [minEntropy_uniformOfFinset, hS, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  obtain ⟨Q, hQ_ent, hQ_close⟩ := h (uniformOfFinset S hS_ne) hU_ent
  set P := (uniformOfFinset S hS_ne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => cond x s
  set N : Finset Output := Cslib.Bipartite.neighbors (condenserGraph cond) S
  have hKD_pos : (0 : ℝ) < (2 ^ k : ℝ) * Fintype.card Seed :=
    mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)
  have hP_N : (P.toOuterMeasure (N : Set Output)).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal, ← sum_toReal P]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ N
    · simp [hy]
    · simp only [Finset.mem_coe, hy, ↓reduceIte]
      refine ((ENNReal.toReal_eq_zero_iff (x := P y)).mpr (Or.inl ((PMF.apply_eq_zero_iff P y).mpr
        fun hs => hy ?_))).symm
      obtain ⟨x, hx, hs'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
      obtain ⟨s, -, hsy⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
      exact Cslib.Bipartite.mem_neighbors.mpr
        ⟨x, (mem_support_uniformOfFinset_iff hS_ne x).mp hx, s, hsy⟩
  have hQ_N : (Q.toOuterMeasure (N : Set Output)).toReal ≤
      (#N : ℝ) / ((2 ^ k : ℝ) * Fintype.card Seed) := by
    rw [toOuterMeasure_apply_toReal]
    refine (Finset.sum_le_sum
      (g := fun y => if y ∈ N then ((2 ^ k : ℝ) * Fintype.card Seed)⁻¹ else 0)
      fun y _ => ?_).trans_eq (by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv])
    by_cases hy : y ∈ N
    · rw [ite_eq_left (Finset.mem_coe.mpr hy), ite_eq_left hy]
      have hq := (le_minEntropy_iff Q).mp hQ_ent y
      rw [CondenserParams.lossless_outEnt, neg_add, Real.rpow_add two_pos,
        Real.rpow_neg zero_le_two (k : ℝ), Real.rpow_natCast,
        Real.rpow_neg zero_le_two (Real.logb 2 (Fintype.card Seed)),
        Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)] at hq
      simpa [mul_inv, mul_comm] using hq
    · rw [ite_eq_right (mt Finset.mem_coe.mp hy), ite_eq_right hy]
  have hgap : (P.toOuterMeasure (N : Set Output)).toReal -
      (Q.toOuterMeasure (N : Set Output)).toReal ≤ ε :=
    ((le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q (N : Set Output))).trans
      hQ_close
  linarith [(le_div_iff₀ hKD_pos).mp (by linarith : 1 - (ε : ℝ) ≤ (#N : ℝ) / _)]

/-- **`(= 2^k, (1 - ε) |Seed|)` vertex expansion implies lossless condensing** ([Vadhan2012],
Proposition 6.33, reverse direction). Requires `2^k * |Seed| ≤ |Output|` so a `(k + d)`-source
can exist on `Output`. -/
theorem isLosslessCondenser_of_le_card_neighbors {cond : Input → Seed → Output} {k : ℕ} {ε : ℝ≥0}
    (hcard : 2 ^ k * Fintype.card Seed ≤ Fintype.card Output)
    (hexp : ∀ S : Finset Input, #S = 2 ^ k →
      (1 - (ε : ℝ)) * Fintype.card Seed * (2 ^ k : ℝ) ≤
        #(Cslib.Bipartite.neighbors (condenserGraph cond) S)) :
    IsLosslessCondenser cond k ε := by
  intro source hsource
  obtain ⟨mix, rfl⟩ := exists_eq_bind_uniformOfFinset_of_le_minEntropy source hsource
  have hKD_pos : (0 : ℝ) < (2 ^ k : ℝ) * Fintype.card Seed :=
    mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos)
  have hcardM : 1 ≤ (Fintype.card Output : ℝ) * ((2 ^ k : ℝ) * Fintype.card Seed)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hKD_pos]
    exact_mod_cast hcard
  have hflat (S : {S : Finset Input // #S = 2 ^ k}) :
      ∃ Q : PMF Output,
        (k : ℝ) + Real.logb 2 (Fintype.card Seed) ≤ minEntropy Q ∧
          dist ((uniformOfFinset S.val (Finset.card_ne_zero.mp
            (S.property.trans_ne (pow_ne_zero k two_ne_zero)))).bind fun x =>
              (PMF.uniformOfFintype Seed).map fun s => cond x s) Q ≤ ε := by
    have hS_ne : S.val.Nonempty :=
      Finset.card_ne_zero.mp (S.property.trans_ne (pow_ne_zero k two_ne_zero))
    obtain ⟨Q, hQ_mass, hQ_dist⟩ :=
      exists_mass_le_and_dist_eq_sum_excess
        ((uniformOfFinset S.val hS_ne).bind fun x =>
          (PMF.uniformOfFintype Seed).map fun s => cond x s) hcardM
    refine ⟨Q, (le_minEntropy_iff Q).mpr fun y => ?_, ?_⟩
    · rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two (k : ℝ), Real.rpow_natCast,
        Real.rpow_neg zero_le_two (Real.logb 2 (Fintype.card Seed)),
        Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
      simpa [mul_inv, mul_comm] using hQ_mass y
    · have hex := card_flat_bind_excess cond S.val hS_ne
      simp only [S.property, Nat.cast_pow, Nat.cast_ofNat] at hex
      linarith [(le_div_iff₀ hKD_pos).mpr (by linarith [hexp S.val S.property] :
        (1 - (ε : ℝ)) * ((2 ^ k : ℝ) * Fintype.card Seed) ≤
          #(Cslib.Bipartite.neighbors (condenserGraph cond) S.val))]
  choose Qf hQf_ent hQf_dist using hflat
  refine ⟨mix.bind Qf, le_minEntropy_bind mix Qf fun S _ => hQf_ent S, ?_⟩
  rw [StatisticallyClose, PMF.bind_bind]
  exact dist_bind_right_le_of_le mix _ Qf fun S _ => hQf_dist S

/-- **Lossless condenser <-> bipartite vertex expander equivalence** ([Vadhan2012],
Proposition 6.33): when `2^k * |Seed| ≤ |Output|`, a map `cond : Input → Seed → Output` is a
lossless `k ->_ε k + log₂ |Seed|` condenser if and only if its bipartite graph expands every
`2^k`-subset to at least `(1 - ε) |Seed| 2^k` right neighbors. -/
theorem isLosslessCondenser_iff_vertexExpander {cond : Input → Seed → Output} {k : ℕ} {ε : ℝ≥0}
    (hcard : 2 ^ k * Fintype.card Seed ≤ Fintype.card Output) :
    IsLosslessCondenser cond k ε ↔
      ∀ S : Finset Input, #S = 2 ^ k →
        (1 - (ε : ℝ)) * Fintype.card Seed * (2 ^ k : ℝ) ≤
          #(Cslib.Bipartite.neighbors (condenserGraph cond) S) :=
  ⟨fun h _ hS => h.le_card_neighbors hS, isLosslessCondenser_of_le_card_neighbors hcard⟩

/-- **Strong lossless condenser <-> bipartite vertex expander equivalence** ([Vadhan2012],
Proposition 6.33, strong form): when `2^k ≤ |Output|`, `cond` is a strong lossless `(k, ε)`
condenser if and only if the strong bipartite graph `(x, s) ↦ (s, cond x s)` expands every
`2^k`-subset to at least `(1 - ε) |Seed| 2^k` neighbors in `Seed × Output`. -/
theorem isStrongLosslessCondenser_iff_vertexExpander
    {cond : Input → Seed → Output} {k : ℕ} {ε : ℝ≥0} (hcard : 2 ^ k ≤ Fintype.card Output) :
    IsStrongLosslessCondenser cond k ε ↔
      ∀ S : Finset Input, #S = 2 ^ k →
        (1 - (ε : ℝ)) * Fintype.card Seed * (2 ^ k : ℝ) ≤
          #(Cslib.Bipartite.neighbors (strongCondenserGraph cond) S) := by
  classical
  have hgraph (S : Finset Input) :
      Cslib.Bipartite.neighbors (condenserGraph fun x s => (s, cond x s)) S =
        Cslib.Bipartite.neighbors (strongCondenserGraph cond) S := by
    ext ⟨s, y⟩
    simp [Cslib.Bipartite.mem_neighbors, condenserGraph, strongCondenserGraph]
  have hcard' : 2 ^ k * Fintype.card Seed ≤ Fintype.card (Seed × Output) := by
    rw [Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_left _ hcard
  change IsLosslessCondenser (fun x s => (s, cond x s)) k ε ↔ _
  simpa only [hgraph] using
    isLosslessCondenser_iff_vertexExpander (cond := fun x s => (s, cond x s)) (k := k) (ε := ε)
      hcard'

/-- Every `(2^k, (1 - ε) |Seed|)` bipartite vertex expander (in the sense of
`Cslib.Bipartite.IsVertexExpander`) yields a strong lossless `(k, ε)`-condenser whenever
`2^k ≤ |Output|`. -/
theorem isStrongLosslessCondenser_of_isVertexExpander
    {cond : Input → Seed → Output} {k : ℕ} {ε : ℝ≥0} (hcard : 2 ^ k ≤ Fintype.card Output)
    (hV : Cslib.Bipartite.IsVertexExpander (strongCondenserGraph cond) (2 ^ k)
      ((1 - (ε : ℝ)) * Fintype.card Seed)) :
    IsStrongLosslessCondenser cond k ε :=
  (isStrongLosslessCondenser_iff_vertexExpander hcard).mpr fun S hS => by
    simpa only [hS, Nat.cast_pow, Nat.cast_ofNat] using hV S hS.le

end ExpanderEquivalence

/-! ### Non-vacuity and failure boundary witnesses -/

/-- Non-vacuity witness: `xor` on `Bool` is a strong lossless `(1, 0)`-condenser with `ε = 0 < 1/2`
via exact bipartite expansion (`|N(S)| = 4 = (1 - 0) * 2 * 2`). -/
private example : IsStrongLosslessCondenser (fun (x s : Bool) => xor x s) (1 : ℕ) 0 := by
  refine (isStrongLosslessCondenser_iff_vertexExpander (by decide)).mpr fun S hS => ?_
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
  subst hSuniv
  have hN : Cslib.Bipartite.neighbors (strongCondenserGraph fun x s : Bool => xor x s)
      Finset.univ = Finset.univ :=
    Finset.ext fun ⟨s, y⟩ => by
      simp only [Cslib.Bipartite.mem_neighbors, strongCondenserGraph, Finset.mem_univ, true_and,
        iff_true]
      exact ⟨xor s y, by cases s <;> cases y <;> decide⟩
  rw [hN, Finset.card_univ]
  norm_num

/-- Non-expanding failure witness: the constant map `BitString 2 × Bool → Bool` fails to be a
lossless `(1, 1/4)`-condenser because a `2`-element subset has only `1 < (1 - 1/4) * 2 * 2 = 3`
neighbor. -/
private example :
    ¬ IsLosslessCondenser (fun (_ : BitString 2) (_ : Bool) => false) (1 : ℕ) (1 / 4 : ℝ≥0) := by
  intro h
  set x₀ : BitString 2 := fun _ => false
  set x₁ : BitString 2 := fun _ => true
  have hcard : #({x₀, x₁} : Finset (BitString 2)) = 2 ^ 1 :=
    Finset.card_pair fun heq => Bool.false_ne_true (congrFun heq ⟨0, by decide⟩)
  have hle := h.le_card_neighbors hcard
  have hNle : #(Cslib.Bipartite.neighbors
      (condenserGraph fun (_ : BitString 2) (_ : Bool) => false) {x₀, x₁}) ≤ 1 :=
    (Finset.card_le_card (t := {false}) fun y hy => by
      obtain ⟨_, _, _, rfl⟩ := Cslib.Bipartite.mem_neighbors.mp hy
      simp).trans (by simp)
  norm_num at hle
  omega

end Cslib.Probability
