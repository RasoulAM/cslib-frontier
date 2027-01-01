/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DirectSumInfo
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Communication.NIH.Hellinger
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.JensenShannon
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect

/-!
# Information complexity lower bound for disjointness (Bar-Yossef-Jayram-Kumar-Sivakumar)

This file proves the **Bar-Yossef-Jayram-Kumar-Sivakumar (2004)** information-complexity lower
bound for `n`-bit set disjointness `Cslib.Communication.disjointness`
[BarYossefJayramKumarSivakumar2004] over mixed public- and finite private-coin protocols
(`Cslib.Communication.MixedProtocol` from `CslibFrontier.Computability.Communication.DirectSumInfo`,
subsuming both `PublicCoin` and `PrivateCoin`), using the two-party Hellinger Cut-and-Paste
machinery in `CslibFrontier.Computability.Communication.NIH.Hellinger`:

1. **Collapsing distribution and conditioning monotonicity (`collapsingBitDist`, `collapsingSlice`,
   `collapsingInputDist`, `MixedProtocol.condExternalInfoCost`):** Conditioning a finite
   private-coin protocol's internal information cost on a mixture index `Z` cannot increase it
   (`FinitePrivateProtocol.sum_mul_internalInfoCost_le_bind`), relating conditional external
   information cost on the collapsing slices to canonical `MixedProtocol.internalInfoCost`
   [BarYossefJayramKumarSivakumar2004, Section 5, Theorem 5.6, and Corollary 5.7].
2. **Exact linear lower bounds (`and2_condExternalInfoCost_ge`,
   `disjointness_condExternalInfoCost_ge`, `disjointness_infoComplexity_ge`,
   `disjointness_ecomplexityFun_ge`):** Absorbing independent private coins into the two players'
   product input spaces and applying `NIH.hellingerSq_leafDist_le_two_mul_sum`
   ([BarYossefJayramKumarSivakumar2004, Lemma 6.4]) gives, for every `n : ℕ` and every
   `0 ≤ ε ≤ 1 / 2`
   [BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]:
   - Every mixed public- and finite private-coin protocol solving `disjointness` on `BitString n`
     with worst-case error `≤ ε` has conditional external information cost at least
     `n * (√(1 - ε) - √ε)² / 4`.
   - The mixed information complexity `MixedProtocol.infoComplexity` under `collapsingInputDist n`
     (and hence `PublicCoin.infoComplexity`, `PublicCoin.ecomplexityFun`, and
     `PrivateCoin.ecomplexityFun`) is at least `n * (√(1 - ε) - √ε)² / 4` (with zero additive
     constant, for all `n : ℕ`).

## Scope

* This module proves the `BJKS` lower bound for worst-case bounded-error mixed public- and finite
  private-coin protocols (`MixedProtocol.Solves`, `MixedProtocol.infoComplexity`,
  `PublicCoin.ecomplexityFun`), matching the definitions in
  `CslibFrontier.Computability.Communication.DirectSumInfo`,
  `CslibFrontier.Computability.Communication.Information`, and
  `CslibFrontier.Computability.Communication.Randomized`.
* At `ε = 1 / 3`, `(√(2 / 3) - √(1 / 3))² / 4 = (3 - 2√2) / 12 ≈ 0.0143`, improving the
  corruption bound of `CslibFrontier.Computability.Communication.Disjointness`
  (`n ≤ 2 ^ 16 R + 2 ^ 12`) to an exact zero-additive-constant linear lower bound on both
  mixed information complexity and randomized communication complexity for all `n : ℕ`.
* Tight asymptotic constants for distributional error (`(1 / ln 2) · ...` via internal information
  on `(2/3, 1/3)` mixtures, as in Braverman-Garg-Pankratov-Weinstein 2013) are outside the scope
  of this file.

## Main definitions

* `Cslib.Communication.collapsingBitDist`, `Cslib.Communication.collapsingSlice`,
  `Cslib.Communication.collapsingInputDist`: the `BJKS` collapsing distribution `D₁` and `D₁^⊗n`.
* `Cslib.Communication.MixedProtocol.condExternalInfoCost`: conditional external information cost
  of a mixed public- and private-coin protocol over a mixture of input slices.

## Main results

* `Cslib.Communication.FinitePrivateProtocol.sum_mul_internalInfoCost_le_bind`,
  `Cslib.Communication.MixedProtocol.condExternalInfoCost_collapsing_le_internalInfoCost`:
  conditioning monotonicity into canonical `MixedProtocol.internalInfoCost`.
* `Cslib.Communication.and2_condExternalInfoCost_ge`:
  `(√(1 - ε) - √ε)² / 4 ≤ MixedProtocol.condExternalInfoCost` for `AND₂`.
* `Cslib.Communication.disjointness_condExternalInfoCost_ge`:
  `n * (√(1 - ε) - √ε)² / 4 ≤ MixedProtocol.condExternalInfoCost` for `DISJ_n`.
* `Cslib.Communication.disjointness_infoComplexity_ge`: lower bound on canonical
  `MixedProtocol.infoComplexity` of `disjointness` under `collapsingInputDist n`.
* `Cslib.Communication.disjointness_ecomplexityFun_ge`: exact linear lower bound on
  `PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))`.

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*][BarYossefJayramKumarSivakumar2004], Section 5
  (Theorem 5.6, Corollary 5.7), Lemmas 6.2-6.5, and Theorem 6.6.
* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011],
  Section 1 and Lemma 3.13.
* [B. Kalyanasundaram and G. Schnitger, *The probabilistic communication complexity of set
  intersection*][KalyanasundaramSchnitger1992].
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992].
-/

public section

namespace Cslib.Communication

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {α β X Y Z ι : Type*}

/-! ### Section 1: Collapsing distribution and conditioning monotonicity -/

/-- Single-coordinate `BJKS` collapsing distribution `D₁(z)`: when `z = false`, Alice gets `false`
and Bob gets a uniform bit; when `z = true`, Bob gets `false` and Alice gets a uniform bit
[BarYossefJayramKumarSivakumar2004, Section 6]. -/
@[expose] noncomputable def collapsingBitDist (z : Bool) : PMF (Bool × Bool) :=
  if z then (PMF.uniformOfFintype Bool).map (·, false)
  else (PMF.uniformOfFintype Bool).map (false, ·)

/-- `n`-coordinate `BJKS` collapsing slice `D₁^⊗n(z)` for a fixed vector `z : BitString n`.
Given `z`, Alice's and Bob's strings are mutually independent. -/
@[expose] noncomputable def collapsingSlice (n : ℕ) (z : BitString n) :
    PMF (BitString n × BitString n) :=
  (PMF.pi fun i => collapsingBitDist (z i)).map fun w => (fun i => (w i).1, fun i => (w i).2)

/-- Marginal input distribution `E_z [collapsingSlice n z]` over `BitString n × BitString n`,
supported strictly on disjoint pairs (`disjointness x y = true`). -/
@[expose] noncomputable def collapsingInputDist (n : ℕ) : PMF (BitString n × BitString n) :=
  (PMF.uniformOfFintype (BitString n)).bind (collapsingSlice n)

/-- Conditional external information cost of a mixed public- and finite private-coin protocol `π`
over a mixture of input slices `slice : ι → PMF (X × Y)` weighted by `ζ : PMF ι`:
`∑ i, ζ i * π.externalInfoCost (slice i)`. -/
@[expose] noncomputable def MixedProtocol.condExternalInfoCost [Finite X] [Finite Y] [Fintype ι]
    (π : MixedProtocol X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) : ℝ≥0∞ :=
  ∑ i, ζ i * π.externalInfoCost (slice i)

private lemma entropy_bind_pair_map [Fintype ι] [Finite β]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (q.1, f q.2)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map f) := by
  have hlaw : ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (q.1, f q.2)) =
      ζ.bind fun i => ((slice i).map f).map (i, ·) := by
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  rw [hlaw, entropy_bind_pair]

private lemma entropy_bind_pair_swap [Fintype ι] [Finite β]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (f q.2, q.1)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map f) := by
  let joint : PMF (ι × α) := ζ.bind fun i => (slice i).map (i, ·)
  rw [← entropy_bind_pair_map ζ slice f]
  exact entropy_map_eq_of_comp joint (F := fun q => (q.1, f q.2)) (e := Prod.swap)
    Prod.swap_injective (fun _ _ => rfl)

private lemma entropy_bind_pair_swap_tri [Fintype ι] [Finite β] {γ : Type*} [Finite γ]
    (ζ : PMF ι) (slice : ι → PMF α) (f : α → β) (g : α → γ) :
    entropy ((ζ.bind fun i => (slice i).map (i, ·)).map fun q => (f q.2, q.1, g q.2)) =
      entropy ζ + ∑ i, (ζ i).toReal * entropy ((slice i).map fun a => (f a, g a)) := by
  let joint : PMF (ι × α) := ζ.bind fun i => (slice i).map (i, ·)
  rw [← entropy_bind_pair_map ζ slice (fun a => (f a, g a))]
  exact entropy_map_eq_of_comp joint (F := fun q => (q.1, f q.2, g q.2))
    (e := fun t => (t.2.1, t.1, t.2.2))
    (fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
    (fun _ _ => rfl)

private lemma transcriptLaw_eq_bind_leafKernel (P : FinitePrivateProtocol X Y Z)
    (μ : PMF (X × Y)) :
    P.transcriptLaw μ =
      μ.bind fun xy =>
        (P.rhoA.bind fun rA => P.rhoB.map fun rB => P.proto.leaf (xy.1, rA) (xy.2, rB)).map
          fun t => (xy.1, xy.2, t) := by
  rw [FinitePrivateProtocol.transcriptLaw_eq, FinitePrivateProtocol.inputLaw_eq]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

private lemma entropy_transcriptLaw_sub [Fintype X] [Fintype Y]
    (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    entropy (P.transcriptLaw μ) - entropy μ =
      ∑ xy : X × Y, (μ xy).toReal *
        entropy (P.rhoA.bind fun rA =>
          P.rhoB.map fun rB => P.proto.leaf (xy.1, rA) (xy.2, rB)) := by
  let K : X × Y → PMF (Fin P.proto.leafCount) := fun xy =>
    P.rhoA.bind fun rA => P.rhoB.map fun rB => P.proto.leaf (xy.1, rA) (xy.2, rB)
  have hlaw : P.transcriptLaw μ =
      (μ.bind fun xy => (K xy).map (xy, ·)).map (Equiv.prodAssoc X Y (Fin P.proto.leafCount)) := by
    rw [transcriptLaw_eq_bind_leafKernel]
    simp only [K, PMF.map_bind, PMF.map_comp, Function.comp_def, Equiv.prodAssoc_apply]
  rw [hlaw, entropy_map_of_injective _ (Equiv.prodAssoc X Y (Fin P.proto.leafCount)).injective,
    entropy_bind_pair]
  ring

/-- **Conditioning monotonicity of internal information cost:** for every finite private-coin
protocol `P` and every finite mixture `ζ.bind slice` of input distributions, averaging `P`'s
internal information cost over `slice i` is at most its internal information cost on
`ζ.bind slice`. Because private coins are independent of the mixture index `I`, the conditional
transcript entropy `H(T | X, Y)` is linear in the input distribution and the gap equals
`I(I; T | X) + I(I; T | Y) ≥ 0`. -/
theorem FinitePrivateProtocol.sum_mul_internalInfoCost_le_bind [Finite X] [Finite Y] [Fintype ι]
    (P : FinitePrivateProtocol X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) :
    ∑ i, (ζ i).toReal * Communication.internalInfoCost (P.transcriptLaw (slice i)) ≤
      Communication.internalInfoCost (P.transcriptLaw (ζ.bind slice)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let joint : PMF (ι × (X × Y × Fin P.proto.leafCount)) :=
    ζ.bind fun i => (P.transcriptLaw (slice i)).map (i, ·)
  have hmix : joint.map Prod.snd = P.transcriptLaw (ζ.bind slice) := by
    simp only [joint, transcriptLaw_eq_bind_leafKernel, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_bind]
  have hterm_eq (μ : PMF (X × Y)) :
      Communication.internalInfoCost (P.transcriptLaw μ) =
        (entropy ((P.transcriptLaw μ).map fun q => (q.1, q.2.2)) -
          entropy ((P.transcriptLaw μ).map (·.1))) +
        (entropy ((P.transcriptLaw μ).map fun q => (q.2.1, q.2.2)) -
          entropy ((P.transcriptLaw μ).map (·.2.1))) -
        2 * (entropy (P.transcriptLaw μ) - entropy μ) := by
    have hid : P.transcriptLaw μ = (P.transcriptLaw μ).map fun q => (q.1, q.2.1, q.2.2) :=
      (PMF.map_id _).symm
    conv_lhs => rw [hid]
    have eYX : entropy ((P.transcriptLaw μ).map fun q => (q.2.1, q.1)) = entropy μ :=
      (entropy_map_eq_of_comp (P.transcriptLaw μ) (F := fun q => (q.1, q.2.1))
        (e := Prod.swap) Prod.swap_injective fun _ _ => rfl).trans
        (congrArg entropy (P.map_transcriptLaw μ))
    have eYXT : entropy ((P.transcriptLaw μ).map fun q => (q.2.1, q.1, q.2.2)) =
        entropy (P.transcriptLaw μ) :=
      entropy_map_of_injective _ (Function.LeftInverse.injective
        (g := fun q : Y × X × _ => (q.2.1, q.1, q.2.2)) fun _ => rfl)
    rw [internalInfoCost_map, condMutualInfo_map, condMutualInfo_map, P.map_transcriptLaw,
      eYX, eYXT, ← hid]
    ring
  have hcond_eq : ∑ i, (ζ i).toReal * entropy (P.transcriptLaw (slice i)) -
      ∑ i, (ζ i).toReal * entropy (slice i) =
      entropy (P.transcriptLaw (ζ.bind slice)) - entropy (ζ.bind slice) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, entropy_transcriptLaw_sub, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_mul ..).symm
  have hgapX : 0 ≤ condMutualInfo (joint.map fun q => (q.2.1, q.1, q.2.2.2)) :=
    condMutualInfo_nonneg _
  have hgapY : 0 ≤ condMutualInfo (joint.map fun q => (q.2.2.1, q.1, q.2.2.2)) :=
    condMutualInfo_nonneg _
  have heX := congrArg (fun ν => entropy (ν.map (·.1))) hmix
  have heY := congrArg (fun ν => entropy (ν.map (·.2.1))) hmix
  have heXT := congrArg (fun ν => entropy (ν.map fun q => (q.1, q.2.2))) hmix
  have heYT := congrArg (fun ν => entropy (ν.map fun q => (q.2.1, q.2.2))) hmix
  simp only [PMF.map_comp, Function.comp_def] at heX heY heXT heYT
  rw [condMutualInfo_map, heX, heXT,
    entropy_bind_pair_swap ζ (fun i => P.transcriptLaw (slice i)) (·.1),
    entropy_bind_pair_swap_tri ζ (fun i => P.transcriptLaw (slice i)) (·.1) (·.2.2)] at hgapX
  rw [condMutualInfo_map, heY, heYT,
    entropy_bind_pair_swap ζ (fun i => P.transcriptLaw (slice i)) (·.2.1),
    entropy_bind_pair_swap_tri ζ (fun i => P.transcriptLaw (slice i)) (·.2.1) (·.2.2)] at hgapY
  simp_rw [hterm_eq, mul_sub, mul_add, mul_sub, mul_left_comm _ (2 : ℝ), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

private lemma collapsingBitDist_eq_prod (z : Bool) :
    collapsingBitDist z =
      ((if z then PMF.uniformOfFintype Bool else PMF.pure false).bind fun a =>
        (if z then PMF.pure false else PMF.uniformOfFintype Bool).map (a, ·)) := by
  ext ⟨a, b⟩
  cases z <;> cases a <;> cases b <;>
    simp [collapsingBitDist, PMF.map_apply, PMF.pure_apply]

private lemma collapsingSlice_eq_prod (n : ℕ) (z : BitString n) :
    collapsingSlice n z =
      ((PMF.pi fun i => if z i then PMF.uniformOfFintype Bool else PMF.pure false).bind fun x =>
        (PMF.pi fun i => if z i then PMF.pure false else PMF.uniformOfFintype Bool).map
          (x, ·)) := by
  ext ⟨x, y⟩
  have h1 : (collapsingSlice n z) (x, y) = ∏ i, collapsingBitDist (z i) (x i, y i) := by
    rw [collapsingSlice]
    let e : (∀ _ : Fin n, Bool × Bool) ≃ BitString n × BitString n :=
      { toFun := fun w => (fun i => (w i).1, fun i => (w i).2)
        invFun := fun xy i => (xy.1 i, xy.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change (PMF.pi fun i => collapsingBitDist (z i)).map e (x, y) = _
    rw [map_equiv_apply, pi_apply]
    rfl
  rw [h1, bind_map_prodMk_apply, pi_apply, pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [collapsingBitDist_eq_prod, bind_map_prodMk_apply]

private lemma mutualInfo_collapsingSlice (n : ℕ) (z : BitString n) :
    mutualInfo (collapsingSlice n z) = 0 := by
  rw [collapsingSlice_eq_prod]
  exact mutualInfo_bind_map_prodMk _ _

private lemma condExternalInfoCost_eq_tsum [Finite X] [Finite Y] [Fintype ι]
    (π : MixedProtocol X Y Z) (ζ : PMF ι) (slice : ι → PMF (X × Y)) :
    π.condExternalInfoCost ζ slice =
      ∑' P, π P * ∑ i, ζ i *
        ENNReal.ofReal (Communication.externalInfoCost (P.transcriptLaw (slice i))) := by
  rw [MixedProtocol.condExternalInfoCost]
  simp only [MixedProtocol.externalInfoCost_eq, ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun P => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- For every mixed protocol `π` on `BitString n × BitString n`, the conditional external
information cost under `collapsingSlice n` is at most its canonical internal information cost under
`collapsingInputDist n`. -/
theorem MixedProtocol.condExternalInfoCost_collapsing_le_internalInfoCost {n : ℕ}
    (π : MixedProtocol (BitString n) (BitString n) Z) :
    π.condExternalInfoCost (PMF.uniformOfFintype (BitString n)) (collapsingSlice n) ≤
      π.internalInfoCost (collapsingInputDist n) := by
  rw [condExternalInfoCost_eq_tsum, MixedProtocol.internalInfoCost_eq]
  refine tsum_le_tsum fun P => mul_le_mul_of_nonneg_left ?_ zero_le
  have hfin (z : BitString n) :
      PMF.uniformOfFintype (BitString n) z *
        ENNReal.ofReal
          (Communication.externalInfoCost (P.transcriptLaw (collapsingSlice n z))) =
      ENNReal.ofReal ((PMF.uniformOfFintype (BitString n) z).toReal *
        Communication.internalInfoCost (P.transcriptLaw (collapsingSlice n z))) := by
    rw [P.internalInfoCost_eq_externalInfoCost
        (collapsingSlice n z) (mutualInfo_collapsingSlice n z),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp_rw [hfin]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
    mul_nonneg ENNReal.toReal_nonneg (internalInfoCost_nonneg _))]
  exact ENNReal.ofReal_le_ofReal
    (P.sum_mul_internalInfoCost_le_bind (PMF.uniformOfFintype (BitString n)) (collapsingSlice n))

/-! ### Section 2: `BJKS` lower bounds for mixed protocols via two-party Hellinger Cut-and-Paste -/

private abbrev pairType (A B : Type) : Fin 2 → Type :=
  Fin.cases A (fun _ => B)

private instance pairType.instFinite {A B : Type} [Finite A] [Finite B] :
    ∀ i : Fin 2, Finite (pairType A B i) :=
  Fin.cases ‹Finite A› (fun _ => ‹Finite B›)

private def pairPMF {A B : Type} (μA : PMF A) (μB : PMF B) :
    ∀ i : Fin 2, PMF (pairType A B i) :=
  Fin.cases μA (fun _ => μB)

private def pairTypeEquiv (A B : Type) : (∀ i : Fin 2, pairType A B i) ≃ A × B where
  toFun x := (x 0, x 1)
  invFun ab := Fin.cases ab.1 (fun _ => ab.2)
  left_inv x := funext fun i => by
    fin_cases i <;> rfl
  right_inv _ := rfl

private def toNIH2 {A B : Type} {Z : Type*} :
    Protocol A B Z → ViewProtocol (pairType A B) Z
  | .output z => .output z
  | .alice s p₀ p₁ => .speak 0 (fun a : pairType A B 0 => s a) (toNIH2 p₀) (toNIH2 p₁)
  | .bob s p₀ p₁ => .speak 1 (fun b : pairType A B 1 => s b) (toNIH2 p₀) (toNIH2 p₁)

private lemma run_toNIH2 {A B : Type} {Z : Type*} (p : Protocol A B Z)
    (x : ∀ i, pairType A B i) :
    (toNIH2 p).run NIH.view x = p.run (x 0) (x 1) := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    change cond _ _ _ = cond _ _ _
    rw [ih₀, ih₁]
    rfl

private lemma leafCount_toNIH2 {A B : Type} {Z : Type*} (p : Protocol A B Z) :
    (toNIH2 p).leafCount = p.leafCount := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ =>
    rw [toNIH2, ViewProtocol.leafCount_speak, Protocol.leafCount_alice, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ =>
    rw [toNIH2, ViewProtocol.leafCount_speak, Protocol.leafCount_bob, ih₀, ih₁]

private lemma leaf_toNIH2_val {A B : Type} {Z : Type*} (p : Protocol A B Z)
    (x : ∀ i, pairType A B i) :
    ((toNIH2 p).leaf NIH.view x).val = (p.leaf (x 0) (x 1)).val := by
  induction p with
  | output _ => rfl
  | alice s p₀ _ ih₀ ih₁ =>
    change (cond (s (x 0)) _ _ : Fin _).val = (cond (s (x 0)) _ _ : Fin _).val
    cases s (x 0)
    · exact ih₀
    · change (toNIH2 p₀).leafCount + _ = p₀.leafCount + _
      rw [leafCount_toNIH2, ih₁]
  | bob s p₀ _ ih₀ ih₁ =>
    change (cond (s (x 1)) _ _ : Fin _).val = (cond (s (x 1)) _ _ : Fin _).val
    cases s (x 1)
    · exact ih₀
    · change (toNIH2 p₀).leafCount + _ = p₀.leafCount + _
      rw [leafCount_toNIH2, ih₁]

private noncomputable def privPairPMF {X Y : Type} {Z : Type*}
    (P : FinitePrivateProtocol X Y Z) (μA : PMF X) (μB : PMF Y) :
    ∀ i : Fin 2, PMF (pairType (X × Fin P.aliceCoins) (Y × Fin P.bobCoins) i) :=
  pairPMF (μA.bind fun x => P.rhoA.map (x, ·)) (μB.bind fun y => P.rhoB.map (y, ·))

private lemma map_pi_privPairPMF {X Y : Type} [Finite X] [Finite Y]
    (P : FinitePrivateProtocol X Y Z) (μA : PMF X) (μB : PMF Y) :
    (PMF.pi (privPairPMF P μA μB)).map (pairTypeEquiv _ _) =
      P.inputLaw (μA.bind fun x => μB.map (x, ·)) := by
  ext ⟨⟨x, rA⟩, ⟨y, rB⟩⟩
  rw [map_equiv_apply, pi_apply, Fin.prod_univ_two]
  change (μA.bind fun x => P.rhoA.map (x, ·)) (x, rA) *
      (μB.bind fun y => P.rhoB.map (y, ·)) (y, rB) = _
  rw [bind_map_prodMk_apply, bind_map_prodMk_apply, P.inputLaw_apply, bind_map_prodMk_apply]
  ring

private noncomputable def coordSideDist {n : ℕ} (isAlice : Bool) (j : Fin n) (z : BitString n)
    (b : Bool) : PMF (BitString n) :=
  PMF.pi fun i =>
    if i = j then PMF.pure b
    else if z i = isAlice then PMF.uniformOfFintype Bool else PMF.pure false

private lemma collapsingSlice_update_eq_bind (n : ℕ) (j : Fin n) (z : BitString n)
    (isAlice : Bool) :
    collapsingSlice n (Function.update z j isAlice) =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (coordSideDist true j z (if isAlice then b else false)).bind fun x =>
          (coordSideDist false j z (if isAlice then false else b)).map (x, ·) := by
  ext ⟨x, y⟩
  rw [collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, pi_apply, PMF.bind_apply,
    tsum_fintype, Fintype.sum_bool]
  simp_rw [bind_map_prodMk_apply, coordSideDist, pi_apply]
  have hside (flag b : Bool) (w : BitString n) :
      (∏ i ∈ Finset.univ.erase j, (if i = j then PMF.pure b
          else if z i = flag then PMF.uniformOfFintype Bool else PMF.pure false) (w i)) =
        ∏ i ∈ Finset.univ.erase j,
          (if Function.update z j isAlice i then
              if flag then PMF.uniformOfFintype Bool else PMF.pure false
            else if flag then PMF.pure false else PMF.uniformOfFintype Bool) (w i) :=
    Finset.prod_congr rfl fun i hi => by
      cases flag <;> cases hz : z i <;> simp [Finset.ne_of_mem_erase hi, hz]
  simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hside true, hside false,
    Function.update_self]
  cases isAlice <;> cases x j <;> cases y j <;>
    simp [PMF.uniformOfFintype_apply, PMF.pure_apply] <;> ring

private lemma coord_err_le {n : ℕ}
    (π : MixedProtocol (BitString n) (BitString n) Bool) {ε : ℝ}
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ)
    (μA μB : PMF (BitString n)) (target : Bool)
    (htarg : ∀ x ∈ μA.support, ∀ y ∈ μB.support, disjointness x y = target) :
    ((π.bind fun P =>
        (NIH.leafDist (toNIH2 P.proto) (privPairPMF P μA μB)).map (toNIH2 P.proto).leafOutput)
      (!target)).toReal ≤ ε := by
  classical
  have hP_err (P : FinitePrivateProtocol (BitString n) (BitString n) Bool) :
      ((NIH.leafDist (toNIH2 P.proto) (privPairPMF P μA μB)).map (toNIH2 P.proto).leafOutput)
        (!target) =
      ∑ x : BitString n, ∑ y : BitString n,
        μA x * μB y * P.errorMass (fun _ _ b => target = b) x y := by
    rw [NIH.leafDist_eq, PMF.map_comp]
    have hrun : (toNIH2 P.proto).leafOutput ∘ (toNIH2 P.proto).leaf NIH.view =
        (fun uv : (BitString n × Fin P.aliceCoins) × (BitString n × Fin P.bobCoins) =>
          P.proto.run uv.1 uv.2) ∘ pairTypeEquiv _ _ :=
      funext fun u => ((toNIH2 P.proto).run_eq_leafOutput_leaf NIH.view u).symm.trans
        (run_toNIH2 P.proto u)
    rw [hrun, ← PMF.map_comp, map_pi_privPairPMF, PMF.map_apply, tsum_fintype]
    simp_rw [Fintype.sum_prod_type, P.inputLaw_apply, bind_map_prodMk_apply,
      P.errorMass_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun rA _ =>
      Finset.sum_congr rfl fun rB _ => ?_
    cases h : P.proto.run (x, rA) (y, rB) <;> cases target <;> simp <;> ring
  have hswap :
      (π.bind fun P =>
          (NIH.leafDist (toNIH2 P.proto) (privPairPMF P μA μB)).map (toNIH2 P.proto).leafOutput)
        (!target) =
      ∑ xy : BitString n × BitString n,
        (μA.bind fun x => μB.map (x, ·)) xy *
          ∑' P, π P * P.errorMass (fun _ _ b => target = b) xy.1 xy.2 := by
    rw [PMF.bind_apply, Fintype.sum_prod_type]
    simp_rw [hP_err, Finset.mul_sum, bind_map_prodMk_apply, ← ENNReal.tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun y _ => tsum_congr fun P => by ring
  rw [hswap, ENNReal.toReal_sum fun xy _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [← π.tsum_coe]
      exact tsum_le_tsum fun P => mul_le_of_le_one_right zero_le (P.errorMass_le_one _ _ _)))]
  simp_rw [ENNReal.toReal_mul]
  refine sum_toReal_mul_le_of_support (μA.bind fun x => μB.map (x, ·)) fun ⟨x, y⟩ hxy => ?_
  rw [PMF.mem_support_iff, bind_map_prodMk_apply, mul_ne_zero_iff] at hxy
  have hdisj := htarg x ((PMF.mem_support_iff ..).mpr hxy.1) y ((PMF.mem_support_iff ..).mpr hxy.2)
  have herr := hsolves x trivial y trivial
  rw [MixedProtocol.errorProb_eq] at herr
  have hmass : ∀ P : FinitePrivateProtocol (BitString n) (BitString n) Bool,
      P.errorMass (fun _ _ b => target = b) x y =
        P.errorMass (fun x y b => disjointness x y = b) x y := fun P => by
    rw [P.errorMass_eq_sum, P.errorMass_eq_sum, hdisj]
  simpa only [hmass] using herr

private lemma coord_jensenShannon_eq {n : ℕ} (j : Fin n) (z : BitString n) (isAlice : Bool)
    (P : FinitePrivateProtocol (BitString n) (BitString n) Bool) :
    let ν₀ := privPairPMF P (coordSideDist true j z false) (coordSideDist false j z false)
    let ν₁ := privPairPMF P (coordSideDist true j z true) (coordSideDist false j z true)
    jensenShannon (NIH.leafDist (toNIH2 P.proto) ν₀)
        (NIH.leafDist (toNIH2 P.proto)
          (Function.update ν₀ (if isAlice then 0 else 1) (ν₁ (if isAlice then 0 else 1)))) =
      mutualInfo ((P.transcriptLaw (collapsingSlice n (Function.update z j isAlice))).map
        fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)) := by
  intro ν₀ ν₁
  let eLeaf : Fin (toNIH2 P.proto).leafCount ≃ Fin P.proto.leafCount :=
    finCongr (leafCount_toNIH2 P.proto)
  let emb : Bool → Bool × Bool := fun b => if isAlice then (b, false) else (false, b)
  let law := (PMF.uniformOfFintype Bool).bind fun b =>
    (NIH.leafDist (toNIH2 P.proto)
      (cond b (Function.update ν₀ (if isAlice then 0 else 1) (ν₁ (if isAlice then 0 else 1)))
        ν₀)).map (b, ·)
  have hlaw_eq :
      (P.transcriptLaw (collapsingSlice n (Function.update z j isAlice))).map
        (fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)) =
      law.map (Prod.map emb eLeaf) := by
    rw [FinitePrivateProtocol.transcriptLaw_eq, collapsingSlice_update_eq_bind,
      FinitePrivateProtocol.inputLaw_eq]
    simp only [law, NIH.leafDist_eq, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def,
      Prod.map_apply]
    refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
    let μA := coordSideDist true j z (if isAlice then b else false)
    let μB := coordSideDist false j z (if isAlice then false else b)
    have hupd : cond b (Function.update ν₀ (if isAlice then 0 else 1)
        (ν₁ (if isAlice then 0 else 1))) ν₀ = privPairPMF P μA μB := by
      funext i
      fin_cases i <;> cases isAlice <;> cases b <;> rfl
    rw [hupd, show (PMF.pi (privPairPMF P μA μB)).map
          (fun u => (emb b, eLeaf ((toNIH2 P.proto).leaf NIH.view u))) =
        (P.inputLaw (μA.bind fun x => μB.map (x, ·))).map
          (fun uv => (emb b, P.proto.leaf uv.1 uv.2))
      by
        rw [← map_pi_privPairPMF P μA μB, PMF.map_comp]
        exact PMF.map_congr_on_support _ _ _ fun u _ =>
          Prod.ext rfl (Fin.ext (leaf_toNIH2_val P.proto u)), FinitePrivateProtocol.inputLaw_eq]
    simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun x hx => PMF.bind_congr_on_support _ _ _ fun y hy =>
      PMF.bind_congr_on_support _ _ _ fun rA _ => PMF.map_congr_on_support _ _ _ fun rB _ => ?_
    dsimp only [μA, μB, coordSideDist] at hx hy
    have hxj := (mem_support_pi_iff ..).mp hx j
    have hyj := (mem_support_pi_iff ..).mp hy j
    simp only [↓reduceIte, PMF.mem_support_pure_iff] at hxj hyj
    exact Prod.ext (by cases isAlice <;> simp [emb, hxj, hyj]) rfl
  rw [jensenShannon_eq_mutualInfo, hlaw_eq,
    mutualInfo_map_prodMap law (fun b₁ b₂ h => by cases isAlice <;> cases b₁ <;> cases b₂ <;>
      simp_all [emb]) eLeaf.injective]
  exact congrArg mutualInfo (PMF.bind_congr_on_support _ _ _ fun b _ => by cases b <;> rfl)

private lemma sum_update_bool_avg {n : ℕ} (j : Fin n) (f : BitString n → ℝ) :
    ∑ z : BitString n, (PMF.uniformOfFintype (BitString n) z).toReal *
        ((f (Function.update z j true) + f (Function.update z j false)) / 2) =
      ∑ z : BitString n, (PMF.uniformOfFintype (BitString n) z).toReal * f z := by
  let swapAt : Equiv.Perm (BitString n × Bool) :=
    (show Function.Involutive fun zb : BitString n × Bool =>
        (Function.update zb.1 j zb.2, zb.1 j) from fun ⟨z, b⟩ => by simp).toPerm
  have hsum : ∑ z : BitString n, (f (Function.update z j true) + f (Function.update z j false)) =
      2 * ∑ z : BitString n, f z := by
    rw [Finset.sum_congr rfl fun z _ => (Fintype.sum_bool fun b => f (Function.update z j b)).symm,
      ← Fintype.sum_prod_type', Fintype.sum_equiv swapAt (fun p => f (Function.update p.1 j p.2))
        (f ∘ Prod.fst) (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, two_mul]
  simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.mul_sum, ← Finset.sum_div, hsum, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum]

private lemma mutualInfo_boolPair_le {γ : Type*} [Finite γ] (ν : PMF ((Bool × Bool) × γ)) :
    mutualInfo ν ≤ 2 := by
  refine (mutualInfo_le_entropy_map_fst ν).trans ((entropy_le_log_card _).trans_eq ?_)
  rw [Fintype.card_prod, Fintype.card_bool, show (2 * 2 : ℕ) = 2 ^ 2 by rfl, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]

private lemma summable_coord_avg {n : ℕ}
    (π : MixedProtocol (BitString n) (BitString n) Bool) (j : Fin n) (z : BitString n) :
    Summable fun P : FinitePrivateProtocol (BitString n) (BitString n) Bool =>
      (π P).toReal * ((mutualInfo ((P.transcriptLaw
          (collapsingSlice n (Function.update z j true))).map
          fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)) +
        mutualInfo ((P.transcriptLaw
          (collapsingSlice n (Function.update z j false))).map
          fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2))) / 2) :=
  Summable.of_nonneg_of_le
    (fun _ => mul_nonneg ENNReal.toReal_nonneg
      (div_nonneg (add_nonneg (mutualInfo_nonneg _) (mutualInfo_nonneg _)) (by norm_num)))
    (fun P => mul_le_mul_of_nonneg_left
      (by linarith [mutualInfo_boolPair_le ((P.transcriptLaw (collapsingSlice n
          (Function.update z j true))).map fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)),
        mutualInfo_boolPair_le ((P.transcriptLaw (collapsingSlice n
          (Function.update z j false))).map fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2))])
      ENNReal.toReal_nonneg)
    ((summable_toReal π).mul_right 2)

private lemma sum_coordMI_le_externalInfoCost (n : ℕ)
    (P : FinitePrivateProtocol (BitString n) (BitString n) Bool) (z : BitString n) :
    ∑ j : Fin n,
        mutualInfo ((P.transcriptLaw (collapsingSlice n z)).map
          fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)) ≤
      Communication.externalInfoCost (P.transcriptLaw (collapsingSlice n z)) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  let ν := P.transcriptLaw (collapsingSlice n z)
  have hmarg : ν.map (fun xyt => e (xyt.1, xyt.2.1)) = PMF.pi (collapsingBitDist ∘ z) := by
    rw [show ν.map (fun xyt => e (xyt.1, xyt.2.1)) = (ν.map fun xyt => (xyt.1, xyt.2.1)).map e from
        (PMF.map_comp ..).symm, P.map_transcriptLaw, collapsingSlice, PMF.map_comp]
    exact PMF.map_id _
  refine (MutualInformation.mutualInfo_pi_ge_sum ν (fun xyt => e (xyt.1, xyt.2.1))
    (fun xyt => xyt.2.2) (fun i => collapsingBitDist (z i)) hmarg).trans_eq ?_
  conv_rhs => rw [show P.transcriptLaw (collapsingSlice n z) = ν from rfl, (PMF.map_id ν).symm]
  rw [externalInfoCost_map, show ν.map (fun xyt => (e (xyt.1, xyt.2.1), xyt.2.2)) =
      (ν.map fun xyt => ((xyt.1, xyt.2.1), xyt.2.2)).map (Prod.map e id) from
        (PMF.map_comp (fun xyt => ((xyt.1, xyt.2.1), xyt.2.2)) ν (Prod.map e id)).symm,
    mutualInfo_map_prodMap _ e.injective Function.injective_id]
  rfl

private lemma coord_info_avg_ge {n : ℕ} (j : Fin n)
    (π : MixedProtocol (BitString n) (BitString n) Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ)
    (z : BitString n) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4 ≤
      ∑' P, (π P).toReal *
        ((mutualInfo ((P.transcriptLaw (collapsingSlice n (Function.update z j true))).map
            fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2)) +
          mutualInfo ((P.transcriptLaw (collapsingSlice n (Function.update z j false))).map
            fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2))) / 2) := by
  let μA₀ := coordSideDist true j z false
  let μB₀ := coordSideDist false j z false
  let μA₁ := coordSideDist true j z true
  let μB₁ := coordSideDist false j z true
  have hdom0 : ∀ x ∈ μA₀.support, ∀ y ∈ μB₀.support, disjointness x y = true := fun x hx y hy => by
    simp only [disjointness, decide_eq_true_eq]
    intro i
    have hxi := (mem_support_pi_iff ..).mp hx i
    have hyi := (mem_support_pi_iff ..).mp hy i
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, PMF.mem_support_pure_iff] at hxi
      simp only [hij, hxi, Bool.false_and]
    · cases hz : z i
      · simp only [hij, hz, ↓reduceIte, Bool.false_eq_true, PMF.mem_support_pure_iff] at hxi
        simp only [hxi, Bool.false_and]
      · simp only [hij, hz, ↓reduceIte, Bool.true_eq_false, PMF.mem_support_pure_iff] at hyi
        simp only [hyi, Bool.and_false]
  have hdom1 : ∀ x ∈ μA₁.support, ∀ y ∈ μB₁.support, disjointness x y = false := fun x hx y hy => by
    have hxj : x j = true := by simpa [μA₁, coordSideDist] using (mem_support_pi_iff ..).mp hx j
    have hyj : y j = true := by simpa [μB₁, coordSideDist] using (mem_support_pi_iff ..).mp hy j
    simp only [disjointness, decide_eq_false_iff_not, not_forall]
    exact ⟨j, by simp [hxj, hyj]⟩
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
  refine ((sq_sqrt_sub_le_hellingerSq_bool hε₀ hε
      (coord_err_le π hsolves μA₀ μB₀ true hdom0)
      (coord_err_le π hsolves μA₁ μB₁ false hdom1)).trans
      (hellingerSq_bind_le_sum π _ _)).trans <|
    (tsum_mul_left (a := (4 : ℝ))).symm ▸
    (Summable.of_nonneg_of_le
      (fun _ => mul_nonneg ENNReal.toReal_nonneg (hellingerSq_nonneg _ _))
      (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg (hellingerSq_le_one _ _))
      (summable_toReal π)).tsum_le_tsum (fun P => ?_) ((summable_coord_avg π j z).mul_left 4)
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hhell := (hellingerSq_map_le _ _ (toNIH2 P.proto).leafOutput).trans
    (NIH.hellingerSq_leafDist_le_two_mul_sum (toNIH2 P.proto)
      (privPairPMF P μA₀ μB₀) (privPairPMF P μA₁ μB₁))
  rw [Fin.sum_univ_two] at hhell
  have hjs0 := coord_jensenShannon_eq j z true P ▸ hellingerSq_le_jensenShannon _ _
  have hjs1 := coord_jensenShannon_eq j z false P ▸ hellingerSq_le_jensenShannon _ _
  rw [ite_eq_left rfl] at hjs0
  rw [ite_eq_right Bool.false_ne_true] at hjs1
  dsimp only [μA₀, μB₀, μA₁, μB₁] at hhell ⊢
  linarith

/-- **BJKS direct-sum conditional information lower bound for `DISJ_n`:** for every `n : ℕ`,
every `0 ≤ ε ≤ 1 / 2`, and every mixed public- and finite private-coin protocol `π` solving
`n`-bit `disjointness` with worst-case error at most `ε`, the conditional external information cost
under the `BJKS` collapsing distribution satisfies
`n * (√(1 - ε) - √ε)² / 4 ≤ π.condExternalInfoCost (PMF.uniformOfFintype (BitString n))
(collapsingSlice n)`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_condExternalInfoCost_ge (n : ℕ)
    (π : MixedProtocol (BitString n) (BitString n) Bool) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      π.condExternalInfoCost (PMF.uniformOfFintype (BitString n)) (collapsingSlice n) := by
  let coordMI (j : Fin n) (z : BitString n)
      (P : FinitePrivateProtocol (BitString n) (BitString n) Bool) : ℝ :=
    mutualInfo ((P.transcriptLaw (collapsingSlice n z)).map
      fun xyt => ((xyt.1 j, xyt.2.1 j), xyt.2.2))
  rw [condExternalInfoCost_eq_tsum]
  exact MutualInformation.ofReal_natCast_mul_le_tsum_sum_of_coord_avg π
    (PMF.uniformOfFintype (BitString n)) coordMI
    (fun j z P => (coordMI j (Function.update z j true) P +
      coordMI j (Function.update z j false) P) / 2)
    (fun P z => Communication.externalInfoCost (P.transcriptLaw (collapsingSlice n z)))
    (M := (2 : ℝ)) (fun _ _ _ => mutualInfo_nonneg _) (fun _ _ _ => mutualInfo_boolPair_le _)
    (fun j z => summable_coord_avg π j z)
    (fun j P => sum_update_bool_avg j (fun z => coordMI j z P))
    (fun j z => coord_info_avg_ge j π hε₀ hε hsolves z)
    (fun P z => sum_coordMI_le_externalInfoCost n P z)

/-- **BJKS single-bit `AND₂` conditional information lower bound:** every mixed public- and finite
private-coin protocol `π` computing `Bool.and` with worst-case error `0 ≤ ε ≤ 1 / 2` has
conditional external information cost at least `(√(1 - ε) - √ε)² / 4` under `collapsingBitDist`
[BarYossefJayramKumarSivakumar2004, Theorem 6.6]. -/
theorem and2_condExternalInfoCost_ge (π : MixedProtocol Bool Bool Bool) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hsolves : π.Solves ε (fun x y b => (x && y) = b) Set.univ Set.univ) :
    ENNReal.ofReal ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4) ≤
      π.condExternalInfoCost (PMF.uniformOfFintype Bool) collapsingBitDist := by
  let e1 : BitString 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  let liftP : FinitePrivateProtocol Bool Bool Bool →
      FinitePrivateProtocol (BitString 1) (BitString 1) Bool := fun P =>
    ⟨P.aliceCoins, P.bobCoins, P.rhoA, P.rhoB,
      (P.proto.comap (Prod.map e1 id) (Prod.map e1 id)).map Bool.not⟩
  let π₁ : MixedProtocol (BitString 1) (BitString 1) Bool := π.map liftP
  have hsolves₁ : π₁.Solves ε (fun x y b => disjointness x y = b) Set.univ Set.univ := by
    intro x _ y _
    have hdisj : disjointness x y = !(e1 x && e1 y) := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [disjointness, e1, Fin.forall_fin_one, hx, hy]
    have hmass (P : FinitePrivateProtocol Bool Bool Bool) :
        (liftP P).errorMass (fun x y b => disjointness x y = b) x y =
          P.errorMass (fun a b c => (a && b) = c) (e1 x) (e1 y) := by
      rw [FinitePrivateProtocol.errorMass_eq_sum, FinitePrivateProtocol.errorMass_eq_sum]
      refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
      simp only [liftP, Protocol.run_map, Protocol.run_comap, Prod.map_apply, id_eq, hdisj]
      cases (e1 x && e1 y) <;> cases P.proto.run (e1 x, rA) (e1 y, rB) <;> simp
    rw [MixedProtocol.errorProb_eq, show π₁ = π.map liftP from rfl, tsum_map_mul]
    simpa only [hmass, ← MixedProtocol.errorProb_eq] using hsolves (e1 x) trivial (e1 y) trivial
  have hmain := disjointness_condExternalInfoCost_ge 1 π₁ hε₀ hε hsolves₁
  simp only [Nat.cast_one, one_mul] at hmain
  refine hmain.trans_eq ?_
  rw [MixedProtocol.condExternalInfoCost, MixedProtocol.condExternalInfoCost]
  have hslice_eq (z : BitString 1) :
      collapsingSlice 1 z = (collapsingBitDist (e1 z)).map (e1.symm.prodCongr e1.symm) := by
    ext ⟨x, y⟩
    rw [collapsingSlice_eq_prod, bind_map_prodMk_apply, pi_apply, pi_apply, Fin.prod_univ_one,
      Fin.prod_univ_one, map_equiv_apply, collapsingBitDist_eq_prod, bind_map_prodMk_apply]
    simp [e1]
  have hext (z : BitString 1) :
      π₁.externalInfoCost (collapsingSlice 1 z) =
        π.externalInfoCost (collapsingBitDist (e1 z)) := by
    rw [MixedProtocol.externalInfoCost_eq, MixedProtocol.externalInfoCost_eq,
      show π₁ = π.map liftP from rfl, tsum_map_mul]
    refine tsum_congr fun P => congrArg (π P * ENNReal.ofReal ·) ?_
    let leafEquiv : Fin (liftP P).proto.leafCount ≃ Fin P.proto.leafCount :=
      finCongr ((Protocol.leafCount_map Bool.not _).trans (Protocol.leafCount_comap _ _ P.proto))
    have hlaw : (liftP P).transcriptLaw (collapsingSlice 1 z) =
        (P.transcriptLaw (collapsingBitDist (e1 z))).map
          fun q => (e1.symm q.1, e1.symm q.2.1, leafEquiv.symm q.2.2) := by
      rw [hslice_eq z, FinitePrivateProtocol.transcriptLaw_eq,
        FinitePrivateProtocol.transcriptLaw_eq, FinitePrivateProtocol.inputLaw_eq,
        FinitePrivateProtocol.inputLaw_eq]
      simp only [liftP, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
        Equiv.prodCongr_apply]
      refine PMF.bind_congr_on_support _ _ _ fun ab _ =>
        PMF.bind_congr_on_support _ _ _ fun rA _ =>
          PMF.map_congr_on_support _ _ _ fun rB _ => Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      simpa [leafEquiv] using (Protocol.leaf_map_val Bool.not _ (e1.symm ab.1, rA)
        (e1.symm ab.2, rB)).trans (Protocol.leaf_comap_val (Prod.map e1 id) (Prod.map e1 id)
          P.proto (e1.symm ab.1, rA) (e1.symm ab.2, rB))
    rw [hlaw, externalInfoCost_map]
    conv_rhs => rw [show P.transcriptLaw (collapsingBitDist (e1 z)) =
      (P.transcriptLaw (collapsingBitDist (e1 z))).map fun q => (q.1, q.2.1, q.2.2) from
        (PMF.map_id _).symm]
    rw [externalInfoCost_map, ← mutualInfo_map_prodMap _
      (e1.symm.injective.prodMap e1.symm.injective) leafEquiv.symm.injective, PMF.map_comp]
    rfl
  simp_rw [show ∀ z : BitString 1, PMF.uniformOfFintype (BitString 1) z =
      PMF.uniformOfFintype Bool (e1 z) from fun _ => by simp [PMF.uniformOfFintype_apply], hext]
  exact Fintype.sum_equiv e1 _ _ fun _ => rfl

/-- **Exact `BJKS` information-complexity lower bound for `disjointness`:** for every `n : ℕ` and
every `0 ≤ ε ≤ 1 / 2`, the mixed public- and finite private-coin information complexity of `n`-bit
`disjointness` under `collapsingInputDist n` is at least `n * (√(1 - ε) - √ε)² / 4`
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_infoComplexity_ge (n : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      MixedProtocol.infoComplexity ε (fun (x y : BitString n) b => disjointness x y = b)
        Set.univ Set.univ (collapsingInputDist n) :=
  MixedProtocol.le_infoComplexity_iff.mpr fun π hsolves =>
    (disjointness_condExternalInfoCost_ge n π hε₀ hε hsolves).trans
      π.condExternalInfoCost_collapsing_le_internalInfoCost

/-- **Exact linear `BJKS` randomized communication-complexity lower bound for `disjointness`:**
for every `n : ℕ` and every `0 ≤ ε ≤ 1 / 2`,
`n * (√(1 - ε) - √ε)² / 4 ≤ PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n))`
(zero additive constant, all `n : ℕ`)
[BarYossefJayramKumarSivakumar2004, Theorem 5.6, Corollary 5.7, and Theorem 6.6]. -/
theorem disjointness_ecomplexityFun_ge (n : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ENNReal.ofReal ((n : ℝ) * ((Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 / 4)) ≤
      PublicCoin.ecomplexityFun ε (disjointness (ι := Fin n)) :=
  (disjointness_infoComplexity_ge n hε₀ hε).trans
    (MixedProtocol.infoComplexity_le_ecomplexity ε _ Set.univ Set.univ (collapsingInputDist n))

end Cslib.Communication
