/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Information
public import CslibFrontier.Computability.Communication.Protocol.RunCost
public import CslibFrontier.Computability.Communication.Protocol.Transcript
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.MutualInformation.KLBridge
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Information-Cost Direct Sum Theorems (Mixed Public and Private Coins)

This file develops a mixed public+private-coin information-complexity model and proves
information-cost direct sum theorems for `k` independent (possibly per-coordinate correlated)
instances of a communication search relation `R`, using the prefix/suffix coordinate-embedding
method from [Braverman and Rao, Section 3, proof of Theorem 3.17 (pp. 9–10)][BravermanRao2011]
(building on Barak–Braverman–Chen–Rao and the direct-sum paradigm of
[KarchmerRazWigderson1995]).

## Model conventions

The model has the following conventions relative to
[Braverman and Rao, Section 3, Theorems 3.15 and 3.17 (pp. 9–10)][BravermanRao2011]:

1. **Arbitrary finite private-coin distributions (`FinitePrivateProtocol`, `MixedProtocol`):**
   each player holds an arbitrary finite `PMF` over `Fin n` rather than uniform bitstrings
   (`PrivateCoin`). This lets Alice and Bob sample conditional suffix/prefix distributions
   `X_{>i} | Y_{>i}` and `Y_{<i} | X_{<i}` exactly without dyadic rounding loss.
   For each public choice, re-encoding the terminal leaf index as the bits sent preserves
   internal information (`FinitePrivateProtocol.internalInfoCost_map_leafWord`).
2. **Two error notions:** `MixedProtocol.Solves` with `SimulRel R k` bounds the probability of
   any incorrect coordinate, on every admitted input pair. In contrast,
   `MixedProtocol.distributionalError` applied to a coordinate relation bounds only that
   coordinate's error, averaged over the input law. The latter is the error event used in
   [BravermanRao2011], Definition 3.16 (p. 9), with threshold `ρ` as in the preceding paragraph
   and Theorem 3.17. The embedding works for heterogeneous coordinate distributions and relations.
   When every coordinate satisfies its error bound, a minimum-information coordinate suffices in
   place of the paper's public random choice of coordinate.
3. **Depth versus reached communication:** `MixedProtocol.depth` takes the supremum of
   tree depths over public choices in the support. It includes branches that no inputs or
   supported private coins reach. For example, a two-copy protocol could send a second bit only
   when both Alice inputs are `true`. If the fill distribution always gives Alice `false`, the
   second bit cannot be reached in the embedding, even on an input outside the distribution's
   support. Cut the original tree at the longest actual run, leaving every run unchanged up to
   leaf numbering. The replay then costs at most that bound. Prepending a fixed bit string
   fills any gap without changing the answer or information. `MixedProtocol.reachedCost`
   measures actual bits, not depth. Prefix-code transport and full amortization remain open.

Revealing the other halves of the prefix and suffix can violate the information bound. For two
independent fair bits held by Alice and no input for Bob, sending their parity costs one bit of
information. If the other bit is made public in each coordinate embedding, the parity reveals the
input bit, so the two embeddings together cost two bits of information.

## Main definitions

* `Cslib.Communication.piProd`: independent `k`-tuple joint distribution `⨂_{i : Fin k} μ i` over
  `(Fin k → X) × (Fin k → Y)`, allowing arbitrary correlation between `X_i` and `Y_i` within each
  coordinate `i`.
* `Cslib.Communication.SimulRel`: `k`-fold simultaneous relation
  `fun x y z => ∀ i, R (x i) (y i) (z i)`.
* `Cslib.Communication.Protocol.SolvesCoordinates`: the per-coordinate distributional error
  constraint for deterministic protocols on `piProd μ`.
* `Cslib.Communication.FinitePrivateProtocol`, `Cslib.Communication.MixedProtocol`: mixed public
  plus arbitrary finite private-coin protocols, with `MixedProtocol.errorProb`,
  `MixedProtocol.distributionalError`, `MixedProtocol.depth`, `MixedProtocol.reachedCost`,
  `MixedProtocol.Solves`, `MixedProtocol.internalInfoCost`, `MixedProtocol.externalInfoCost`,
  `MixedProtocol.infoComplexity`, and `MixedProtocol.externalInfoComplexity`.
* `Cslib.Communication.coordMarginalLaw`, `Cslib.Communication.condInternalInfoCostPrefixSuffix`:
  per-coordinate marginal transcript law and prefix/suffix-conditioned internal information cost
  `I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i)`.

## Main results

* `Cslib.Communication.FinitePrivateProtocol.internalInfoCost_le_externalInfoCost`,
  `Cslib.Communication.MixedProtocol.internalInfoCost_le_externalInfoCost`: internal information
  cost is at most external information cost for finite-private-coin and mixed protocols, with
  equality for independent inputs (`mutualInfo μ = 0`;
  `FinitePrivateProtocol.internalInfoCost_eq_externalInfoCost`,
  `MixedProtocol.internalInfoCost_eq_externalInfoCost`)
  [Braverman and Rao, Section 2 (p. 2)][BravermanRao2011].
* `Cslib.Communication.MixedProtocol.infoComplexity_le_publicCoin`,
  `Cslib.Communication.MixedProtocol.infoComplexity_le_ecomplexity`: mixed information complexity
  is at most `PublicCoin.infoComplexity` and `PublicCoin.ecomplexity`.
* `Cslib.Communication.sum_externalInfoCost_coordMarginal_le`: external information cost
  superadditivity `∑ i, I(T; X_i Y_i) ≤ I(T; X Y)` on independent input pairs `piProd μ`.
* `Cslib.Communication.sum_condInternalInfoCostPrefixSuffix_le`: internal information cost
  superadditivity
  `∑ i, (I(T; X_i | X_{<i}, Y_{>i}, Y_i) + I(T; Y_i | X_{<i}, Y_{>i}, X_i))`
  `≤ I(T; X | Y) + I(T; Y | X)`
  on arbitrary independent-coordinate distributions `piProd μ`
  [Braverman and Rao, Section 3, proof of Theorem 3.17 (pp. 9–10)][BravermanRao2011].
* `Protocol.SolvesCoordinates.exists_mixedProtocol_le_average_with_reachedCost_eq`
  selects a single-copy protocol meeting the common distributional error bound, matching the
  original tree's reached communication by padding, and using at most its information per copy.
* `Cslib.Communication.sum_mixedInfoComplexity_le_piProd`,
  `Cslib.Communication.directSum_mixedInfoComplexity`: indexed and homogeneous internal
  information-cost direct sum theorems for `MixedProtocol` with simultaneous worst-case error.
  They use the prefix/suffix argument of [BravermanRao2011], Theorem 3.17 (pp. 9–10), without
  tracking reached communication. The related Theorem 3.15 (p. 9) uses distributional error.
* `Cslib.Communication.mul_mixedInfoComplexity_le_ecomplexity_simul`: communication corollary
  `k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k)` for simultaneous worst-case error.
* `Cslib.Communication.MixedProtocol.externalInfoComplexity_eq_infoComplexity` and
  `Cslib.Communication.MixedProtocol.directSum_externalInfoComplexity`: exact equality of
  internal and external mixed information complexity on independent input distributions
  (`mutualInfo μ = 0`) [Braverman and Rao, Section 2 (p. 2)][BravermanRao2011] and the resulting
  external direct-sum communication bound.

## References

* [M. Braverman and A. Rao, *Information equals amortized communication*][BravermanRao2011]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

variable {X Y Z : Type*}

/-! ### Section 1: Independent `k`-tuple joint distributions and simultaneous relations -/

section PiProdAndSimul

/-- Independent `k`-tuple joint distribution `⨂_{i : Fin k} μ i` over
`(Fin k → X) × (Fin k → Y)`. Within each coordinate `i`, `X_i` and `Y_i` may be arbitrarily
correlated. -/
noncomputable def piProd [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y)) :
    PMF ((Fin k → X) × (Fin k → Y)) :=
  (PMF.pi μ).map fun w => (fun i => (w i).1, fun i => (w i).2)

@[simp] theorem piProd_apply [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y))
    (x : Fin k → X) (y : Fin k → Y) :
    piProd μ (x, y) = ∏ i : Fin k, μ i (x i, y i) := by
  change (PMF.pi μ).map (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => Y)) (x, y) = _
  rw [map_equiv_apply, pi_apply]
  rfl

theorem mem_support_piProd_iff [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y))
    (x : Fin k → X) (y : Fin k → Y) :
    (x, y) ∈ (piProd μ).support ↔ ∀ i : Fin k, (x i, y i) ∈ (μ i).support := by
  simp only [PMF.mem_support_iff, piProd_apply, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_const]

theorem piProd_map_coord [Finite X] [Finite Y] {k : ℕ} (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (fun xy => (xy.1 i, xy.2 i)) = μ i :=
  (PMF.map_comp ..).trans (pi_map_eval μ i)

/-- The `k`-fold simultaneous search relation `R^k`: Alice holds `x : Fin k → X`, Bob holds
`y : Fin k → Y`, and an output tuple `z : Fin k → Z` must satisfy `R (x i) (y i) (z i)` at every
coordinate `i : Fin k`. -/
def SimulRel {X Y Z : Type*} (R : X → Y → Z → Prop) (k : ℕ) :
    (Fin k → X) → (Fin k → Y) → (Fin k → Z) → Prop :=
  fun x y z => ∀ i, R (x i) (y i) (z i)

@[simp] theorem simulRel_iff {R : X → Y → Z → Prop} {k : ℕ}
    {x : Fin k → X} {y : Fin k → Y} {z : Fin k → Z} :
    SimulRel R k x y z ↔ ∀ i, R (x i) (y i) (z i) :=
  Iff.rfl

end PiProdAndSimul

/-! ### Deterministic protocols for per-coordinate error -/

/-- Every coordinate has distributional error at most `ε` under `piProd μ`. This does not bound
the probability that at least one coordinate is wrong by `ε`. -/
@[expose] def Protocol.SolvesCoordinates [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (R : Fin k → X → Y → Z → Prop) (ε : ℝ) : Prop :=
  ∀ i, p.distributionalError (piProd μ) (fun x y z => R i (x i) (y i) (z i)) ≤ ε

private theorem Protocol.SolvesCoordinates.of_run_eq_on_support [Finite X] [Finite Y] {k : ℕ}
    {p q : Protocol (Fin k → X) (Fin k → Y) (Fin k → Z)}
    {μ : Fin k → PMF (X × Y)} {R : Fin k → X → Y → Z → Prop} {ε : ℝ}
    (hp : p.SolvesCoordinates μ R ε)
    (h : ∀ xy ∈ (piProd μ).support, q.run xy.1 xy.2 = p.run xy.1 xy.2) :
    q.SolvesCoordinates μ R ε := by
  intro i
  refine le_trans (le_of_eq ?_) (hp i)
  unfold Protocol.distributionalError PMF.errorProb
  refine congrArg ENNReal.toReal ((piProd μ).toOuterMeasure_apply_eq_of_inter_support_eq
    (Set.ext fun xy => and_congr_left fun hxy => ?_))
  simp only [Set.mem_ofPred_eq, h xy hxy]

/-! ### Section 2: Mixed public + finite private-coin protocols -/

section MixedProtocols

/-- A **finite-private-coin protocol**: Alice draws private randomness from an arbitrary finite
distribution `rhoA : PMF (Fin aliceCoins)`, Bob independently draws from
`rhoB : PMF (Fin bobCoins)`, and they execute deterministic `proto` on their input-coin pairs.
Allowing arbitrary finite distributions avoids dyadic rounding loss in conditional sampling. -/
structure FinitePrivateProtocol (X Y Z : Type*) where
  /-- Cardinality of Alice's finite private random space. -/
  aliceCoins : ℕ
  /-- Cardinality of Bob's finite private random space. -/
  bobCoins : ℕ
  /-- Alice's private randomness distribution. -/
  rhoA : PMF (Fin aliceCoins)
  /-- Bob's private randomness distribution. -/
  rhoB : PMF (Fin bobCoins)
  /-- Deterministic protocol run on `(x, rA)` and `(y, rB)`. -/
  proto : Protocol (X × Fin aliceCoins) (Y × Fin bobCoins) Z

/-- A **mixed public+private-coin protocol**: public randomness draws a `FinitePrivateProtocol`,
which is then executed with independent private coins for Alice and Bob. -/
abbrev MixedProtocol (X Y Z : Type*) : Type _ :=
  PMF (FinitePrivateProtocol X Y Z)

namespace FinitePrivateProtocol

/-- Package a deterministic protocol `p : Protocol (X × ΩA) (Y × ΩB) Z` over arbitrary finite
private-coin spaces `ΩA, ΩB` with distributions `ρA, ρB` into a `FinitePrivateProtocol`. -/
noncomputable def ofFinite {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) :
    FinitePrivateProtocol X Y Z :=
  letI := Fintype.ofFinite ΩA
  letI := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  { aliceCoins := Fintype.card ΩA
    bobCoins := Fintype.card ΩB
    rhoA := ρA.map eA
    rhoB := ρB.map eB
    proto := p.comap (Prod.map id eA.symm) (Prod.map id eB.symm) }

/-- Embed a deterministic protocol `p : Protocol X Y Z` as a trivial `FinitePrivateProtocol` with
constant private coins. -/
@[expose] noncomputable def ofProtocol (p : Protocol X Y Z) : FinitePrivateProtocol X Y Z where
  aliceCoins := 1
  bobCoins := 1
  rhoA := PMF.pure 0
  rhoB := PMF.pure 0
  proto := p.comap Prod.fst Prod.fst

/-- Joint law of inputs `(x, y) ~ μ` together with independent private coins `(rA, rB)`. -/
noncomputable def inputLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    PMF ((X × Fin P.aliceCoins) × (Y × Fin P.bobCoins)) :=
  μ.bind fun xy => P.rhoA.bind fun rA => P.rhoB.map fun rB => ((xy.1, rA), (xy.2, rB))

theorem inputLaw_eq (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    P.inputLaw μ =
      μ.bind fun xy => P.rhoA.bind fun rA => P.rhoB.map fun rB => ((xy.1, rA), (xy.2, rB)) := by
  rw [inputLaw]

theorem inputLaw_apply (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y))
    (x : X) (rA : Fin P.aliceCoins) (y : Y) (rB : Fin P.bobCoins) :
    P.inputLaw μ ((x, rA), (y, rB)) = μ (x, y) * P.rhoA rA * P.rhoB rB := by
  have hlaw : P.inputLaw μ =
      (μ.bind fun xy => (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).map (xy, ·)).map
        (Equiv.prodProdProdComm X Y (Fin P.aliceCoins) (Fin P.bobCoins)) := by
    simp only [inputLaw, pmf_norm, Equiv.prodProdProdComm_apply]
  rw [hlaw, map_equiv_apply, bind_map_prodMk_apply, bind_map_prodMk_apply, mul_assoc]
  rfl

/-- Joint law of Alice's input, Bob's input, and the leaf reached by `P`. -/
noncomputable def transcriptLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    PMF (X × Y × Fin P.proto.leafCount) :=
  (P.inputLaw μ).map fun (u, v) => (u.1, v.1, P.proto.leaf u v)

theorem transcriptLaw_eq (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    P.transcriptLaw μ = (P.inputLaw μ).map fun (u, v) => (u.1, v.1, P.proto.leaf u v) := by
  rw [transcriptLaw]

/-- The joint law of the bit transcript and final output for one fixed input pair. -/
@[expose] noncomputable def sentBitsLaw (P : FinitePrivateProtocol X Y Z) (x : X) (y : Y) :
    PMF (List Bool × Z) :=
  P.rhoA.bind fun a => P.rhoB.map fun b =>
    (P.proto.sentBits (x, a) (y, b), P.proto.run (x, a) (y, b))

/-- Numbering the finite seed spaces preserves the joint law of sent bits and output. -/
theorem sentBitsLaw_ofFinite {A B : Type*} [Finite A] [Finite B]
    (ρA : PMF A) (ρB : PMF B) (p : Protocol (X × A) (Y × B) Z) (x : X) (y : Y) :
    (ofFinite ρA ρB p).sentBitsLaw x y =
      ρA.bind fun a => ρB.map fun b => (p.sentBits (x, a) (y, b), p.run (x, a) (y, b)) := by
  simp only [sentBitsLaw, ofFinite, PMF.bind_map, PMF.map_comp, Function.comp_def,
    Protocol.sentBits_comap, Protocol.run_comap, Prod.map_apply, id_eq, Equiv.symm_apply_apply]

/-- Replacing the reached leaf index by the bits sent does not change internal information.
The finite transcript alphabet is the range of the words on this tree's leaf paths. -/
theorem internalInfoCost_map_leafWord [Finite X] [Finite Y] (P : FinitePrivateProtocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((P.inputLaw μ).map fun (u, v) =>
      (u.1, v.1, Set.rangeFactorization P.proto.leafWord (P.proto.leaf u v))) =
      Communication.internalInfoCost (P.transcriptLaw μ) := by
  rw [P.transcriptLaw_eq]
  exact internalInfoCost_map_congr (P.inputLaw μ) (fun (u, _) => u.1) (fun (_, v) => v.1)
    (e := Set.rangeFactorization P.proto.leafWord)
    (fun _ _ h => P.proto.leafWord_injective (congrArg Subtype.val h)) (fun _ _ => rfl)

theorem map_transcriptLaw (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    (P.transcriptLaw μ).map (fun (x, y, _) => (x, y)) = μ := by
  simp only [transcriptLaw, inputLaw, pmf_norm, PMF.bind_const]
  exact (congrArg μ.bind (funext fun x => PMF.map_const P.rhoB (x.1, x.2))).trans (PMF.bind_pure μ)

/-- Error mass (in `ℝ≥0∞`) of `P` on inputs `(x, y)` relative to relation `R`. -/
noncomputable def errorMass (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : ℝ≥0∞ :=
  (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
    {r | ¬ R x y (P.proto.run (x, r.1) (y, r.2))}

theorem errorMass_eq (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    P.errorMass R x y =
      (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (P.proto.run (x, r.1) (y, r.2))} := by
  rw [errorMass]

theorem errorMass_le_one (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) : P.errorMass R x y ≤ 1 :=
  toOuterMeasure_le_one _ _

open Classical in
theorem errorMass_eq_sum (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) :
    P.errorMass R x y =
      ∑ rA : Fin P.aliceCoins, ∑ rB : Fin P.bobCoins,
        if ¬ R x y (P.proto.run (x, rA) (y, rB)) then P.rhoA rA * P.rhoB rB else 0 := by
  rw [errorMass, toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
  rw [bind_map_prodMk_apply]
  by_cases h : ¬ R x y (P.proto.run (x, rA) (y, rB)) <;> simp [h]

open Classical in
theorem errorMass_ofProtocol (p : Protocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofProtocol p).errorMass R x y = if R x y (p.run x y) then 0 else 1 := by
  rw [errorMass, PMF.toOuterMeasure_apply]
  simp only [ofProtocol, PMF.pure_bind, PMF.pure_map, Protocol.run_comap]
  by_cases h : R x y (p.run x y)
  · simp [h]
  · simp only [h, not_false_eq_true, Set.ofPred_true, Set.indicator_univ, ↓reduceIte]
    exact PMF.tsum_coe _

private theorem infoCost_map_leaf_cast [Finite X] [Finite Y] {n m : ℕ} (h : n = m)
    (law : PMF (X × Y × Fin n)) :
    Communication.internalInfoCost (law.map fun (x, y, t) => (x, y, Fin.cast h t)) =
      Communication.internalInfoCost law ∧
    Communication.externalInfoCost (law.map fun (x, y, t) => (x, y, Fin.cast h t)) =
      Communication.externalInfoCost law := by
  have hid : law.map (fun q => (q.1, q.2.1, q.2.2)) = law := PMF.map_id law
  constructor
  · simpa only [hid] using internalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
      (T := fun q => q.2.2) (Fin.cast_injective h) (fun _ _ => rfl)
  · simpa only [hid] using externalInfoCost_map_congr law (fun q => q.1) (fun q => q.2.1)
      (T := fun q => q.2.2) (Fin.cast_injective h) (fun _ _ => rfl)

theorem transcriptLaw_ofProtocol (p : Protocol X Y Z) (μ : PMF (X × Y)) :
    (ofProtocol p).transcriptLaw μ =
      (p.transcriptLaw μ).map fun (x, y, t) =>
        (x, y, Fin.cast (Protocol.leafCount_comap Prod.fst Prod.fst p).symm t) := by
  dsimp only [transcriptLaw, inputLaw, ofProtocol]
  rw [Protocol.transcriptLaw_eq]
  simp only [pmf_norm]
  exact congrArg μ.bind (funext fun xy => congrArg PMF.pure
    (Prod.ext rfl (Prod.ext rfl (Fin.ext (Protocol.leaf_comap_val _ _ p (xy.1, 0) (xy.2, 0))))))

theorem internalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.internalInfoCost (p.transcriptLaw μ) :=
  transcriptLaw_ofProtocol p μ ▸ (infoCost_map_leaf_cast _ _).1

theorem externalInfoCost_ofProtocol [Finite X] [Finite Y] (p : Protocol X Y Z)
    (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofProtocol p).transcriptLaw μ) =
      Communication.externalInfoCost (p.transcriptLaw μ) :=
  transcriptLaw_ofProtocol p μ ▸ (infoCost_map_leaf_cast _ _).2

theorem errorMass_ofFinite {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z)
    (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (ofFinite ρA ρB p).errorMass R x y =
      (ρA.bind fun rA => ρB.map (rA, ·)).toOuterMeasure
        {r | ¬ R x y (p.run (x, r.1) (y, r.2))} := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  let eA := Fintype.equivFin ΩA
  let eB := Fintype.equivFin ΩB
  rw [errorMass, ofFinite]
  dsimp only
  rw [show ((ρA.map eA).bind fun rA => (ρB.map eB).map (rA, ·)) =
      (ρA.bind fun rA => ρB.map (rA, ·)).map (Prod.map eA eB) by
    simp only [pmf_norm, Prod.map_apply], PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun ⟨_, _⟩ => by simp [Protocol.run_comap, eA, eB])

private theorem transcriptLaw_ofFinite_eq {ΩA ΩB : Type*} [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    let := Fintype.ofFinite ΩA
    let := Fintype.ofFinite ΩB
    let eA := Fintype.equivFin ΩA
    let eB := Fintype.equivFin ΩB
    (ofFinite ρA ρB p).transcriptLaw μ =
      ((μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
        (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))).map fun (x, y, t) =>
          (x, y, Fin.cast
            (Protocol.leafCount_comap (Prod.map id eA.symm) (Prod.map id eB.symm) p).symm t)) := by
  let := Fintype.ofFinite ΩA
  let := Fintype.ofFinite ΩB
  simp only [ofFinite, transcriptLaw, inputLaw, pmf_norm]
  refine congrArg μ.bind (funext fun xy => congrArg ρA.bind (funext fun rA =>
    congrArg ρB.map (funext fun rB => Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))))
  simpa only [Fin.val_cast, Prod.map_apply, id_eq, Equiv.symm_apply_apply] using
    Protocol.leaf_comap_val (Prod.map id (Fintype.equivFin ΩA).symm)
      (Prod.map id (Fintype.equivFin ΩB).symm) p (xy.1, Fintype.equivFin ΩA rA)
      (xy.2, Fintype.equivFin ΩB rB)

theorem internalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.internalInfoCost
        (μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))) :=
  transcriptLaw_ofFinite_eq ρA ρB p μ ▸ (infoCost_map_leaf_cast _ _).1

theorem externalInfoCost_ofFinite [Finite X] [Finite Y] {ΩA ΩB : Type*}
    [Finite ΩA] [Finite ΩB]
    (ρA : PMF ΩA) (ρB : PMF ΩB) (p : Protocol (X × ΩA) (Y × ΩB) Z) (μ : PMF (X × Y)) :
    Communication.externalInfoCost ((ofFinite ρA ρB p).transcriptLaw μ) =
      Communication.externalInfoCost
        (μ.bind fun xy => ρA.bind fun rA => ρB.map fun rB =>
          (xy.1, xy.2, p.leaf (xy.1, rA) (xy.2, rB))) :=
  transcriptLaw_ofFinite_eq ρA ρB p μ ▸ (infoCost_map_leaf_cast _ _).2

/-- The internal information cost of a finite-private-coin protocol is at most its external
information cost. -/
theorem internalInfoCost_le_externalInfoCost [Finite X] [Finite Y]
    (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    Communication.internalInfoCost (P.transcriptLaw μ) ≤
      Communication.externalInfoCost (P.transcriptLaw μ) :=
  Protocol.internalInfoCost_le_externalInfoCost_of_productForm Prod.fst Prod.fst
    P.proto (P.inputLaw μ) (fun x y => μ (x, y)) (fun u => P.rhoA u.2) (fun v => P.rhoB v.2)
    fun ⟨x, rA⟩ ⟨y, rB⟩ => P.inputLaw_apply μ x rA y rB

/-- With independent inputs (`mutualInfo μ = 0`), the internal and external information costs of a
finite-private-coin protocol agree [Braverman and Rao, Section 2 (p. 2)][BravermanRao2011]. -/
theorem internalInfoCost_eq_externalInfoCost [Finite X] [Finite Y]
    (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) (hμ : mutualInfo μ = 0) :
    Communication.internalInfoCost (P.transcriptLaw μ) =
      Communication.externalInfoCost (P.transcriptLaw μ) :=
  internalInfoCost_eq_of_mutualInfo_eq_zero _ (P.internalInfoCost_le_externalInfoCost μ)
    (by rw [P.map_transcriptLaw]; exact hμ)

end FinitePrivateProtocol

namespace MixedProtocol

/-- Probability that mixed protocol `π` outputs an answer not related to `(x, y)` by `R`. -/
noncomputable def errorProb (π : MixedProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) : ℝ :=
  (∑' P, π P * P.errorMass R x y).toReal

theorem errorProb_eq (π : MixedProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    π.errorProb R x y = (∑' P, π P * P.errorMass R x y).toReal := by
  rw [errorProb]

/-- Probability that `π` errs on a pair drawn from `ν`, averaging over the inputs and both
kinds of coins. -/
@[expose] noncomputable def distributionalError (π : MixedProtocol X Y Z) (ν : PMF (X × Y))
    (R : X → Y → Z → Prop) : ℝ :=
  (∑' P, π P * ∑' xy, ν xy * P.errorMass R xy.1 xy.2).toReal

/-- Supremum of the structural depths of trees drawn by `π`, or `⊤` if they are unbounded.
This includes branches unreachable for all input pairs and supported private coins. -/
@[expose] noncomputable def depth (π : MixedProtocol X Y Z) : ℕ∞ :=
  PMF.maxCost (fun P : FinitePrivateProtocol X Y Z => P.proto.depth) π

/-- Worst-case bits sent on any input pair and any supported public and private coin choices.
The input set is not restricted to the support of a distribution used to measure error. -/
@[expose] noncomputable def reachedCost (π : MixedProtocol X Y Z) : ℕ∞ :=
  ⨆ P ∈ π.support, P.proto.reachedCostOn {uv |
    let ((_, coinA), (_, coinB)) := uv
    coinA ∈ P.rhoA.support ∧ coinB ∈ P.rhoB.support}

/-- The structural tree depth bounds the number of bits on every run. -/
theorem reachedCost_le_depth (π : MixedProtocol X Y Z) : π.reachedCost ≤ π.depth := by
  refine iSup₂_le_iff.mpr fun P hP => (P.proto.reachedCostOn_le_depth _).trans ?_
  exact PMF.le_maxCost (cost := fun P : FinitePrivateProtocol X Y Z => P.proto.depth) hP

/-- Mixed protocol `π` solves `R` on `A × B` with worst-case error at most `ε`. -/
@[expose] def Solves (π : MixedProtocol X Y Z) (ε : ℝ) (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, π.errorProb R x y ≤ ε

@[simp] theorem solves_iff {π : MixedProtocol X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} :
    π.Solves ε R A B ↔ ∀ x ∈ A, ∀ y ∈ B, π.errorProb R x y ≤ ε :=
  Iff.rfl

/-- Internal information cost of a mixed protocol `π` on input distribution `μ`. -/
noncomputable def internalInfoCost [Finite X] [Finite Y] (π : MixedProtocol X Y Z)
    (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ∑' P, π P * ENNReal.ofReal (Communication.internalInfoCost (P.transcriptLaw μ))

theorem internalInfoCost_eq [Finite X] [Finite Y] (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) :
    π.internalInfoCost μ =
      ∑' P, π P * ENNReal.ofReal (Communication.internalInfoCost (P.transcriptLaw μ)) := by
  rw [internalInfoCost]

/-- External information cost of a mixed protocol `π` on input distribution `μ`. -/
noncomputable def externalInfoCost [Finite X] [Finite Y] (π : MixedProtocol X Y Z)
    (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ∑' P, π P * ENNReal.ofReal (Communication.externalInfoCost (P.transcriptLaw μ))

theorem externalInfoCost_eq [Finite X] [Finite Y] (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) :
    π.externalInfoCost μ =
      ∑' P, π P * ENNReal.ofReal (Communication.externalInfoCost (P.transcriptLaw μ)) := by
  rw [externalInfoCost]

/-- **Mixed internal information complexity** `IC^{mix}_{μ, ε}(R)`: the least internal information
cost of a mixed public+private-coin protocol solving `R` on `A × B` with worst-case error `≤ ε`,
or `⊤` if none exists. -/
noncomputable def infoComplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ⨅ π : {π : MixedProtocol X Y Z // π.Solves ε R A B}, π.val.internalInfoCost μ

/-- **Mixed external information complexity** `IC^{mix, ext}_{μ, ε}(R)`. -/
noncomputable def externalInfoComplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) : ℝ≥0∞ :=
  ⨅ π : {π : MixedProtocol X Y Z // π.Solves ε R A B}, π.val.externalInfoCost μ

theorem infoComplexity_le_internalInfoCost [Finite X] [Finite Y] {π : MixedProtocol X Y Z}
    {ε : ℝ} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (h : π.Solves ε R A B)
    (μ : PMF (X × Y)) : infoComplexity ε R A B μ ≤ π.internalInfoCost μ :=
  iInf_le (fun π : {π : MixedProtocol X Y Z // π.Solves ε R A B} => π.val.internalInfoCost μ) ⟨π, h⟩

theorem le_infoComplexity_iff [Finite X] [Finite Y] {c : ℝ≥0∞} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {μ : PMF (X × Y)} :
    c ≤ infoComplexity ε R A B μ ↔
      ∀ π : MixedProtocol X Y Z, π.Solves ε R A B → c ≤ π.internalInfoCost μ := by
  simp only [infoComplexity, le_iInf_iff, Subtype.forall]

theorem externalInfoComplexity_le_externalInfoCost [Finite X] [Finite Y] {π : MixedProtocol X Y Z}
    {ε : ℝ} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} (h : π.Solves ε R A B)
    (μ : PMF (X × Y)) : externalInfoComplexity ε R A B μ ≤ π.externalInfoCost μ :=
  iInf_le (fun π : {π : MixedProtocol X Y Z // π.Solves ε R A B} => π.val.externalInfoCost μ) ⟨π, h⟩

theorem le_externalInfoComplexity_iff [Finite X] [Finite Y] {c : ℝ≥0∞} {ε : ℝ}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {μ : PMF (X × Y)} :
    c ≤ externalInfoComplexity ε R A B μ ↔
      ∀ π : MixedProtocol X Y Z, π.Solves ε R A B → c ≤ π.externalInfoCost μ := by
  simp only [externalInfoComplexity, le_iInf_iff, Subtype.forall]

/-- Embed a `PublicCoin` protocol into `MixedProtocol` by giving each player trivial private coins.
-/
@[expose] noncomputable def ofPublicCoin (π : PublicCoin X Y Z) : MixedProtocol X Y Z :=
  π.map FinitePrivateProtocol.ofProtocol

theorem errorProb_ofPublicCoin (π : PublicCoin X Y Z) (R : X → Y → Z → Prop)
    (x : X) (y : Y) :
    (ofPublicCoin π).errorProb R x y = π.errorProb R x y := by
  classical
  rw [errorProb, ofPublicCoin, tsum_map_mul, PublicCoin.errorProb, PMF.errorProb,
    toOuterMeasure_eq_tsum_mul_indicator]
  simp_rw [FinitePrivateProtocol.errorMass_ofProtocol]
  exact congrArg ENNReal.toReal (tsum_congr fun p => by by_cases h : R x y (p.run x y) <;> simp [h])

theorem solves_ofPublicCoin {π : PublicCoin X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} (h : π.Solves ε R A B) : (ofPublicCoin π).Solves ε R A B :=
  fun x hx y hy => (errorProb_ofPublicCoin π R x y).trans_le (h x hx y hy)

theorem internalInfoCost_ofPublicCoin [Finite X] [Finite Y] (π : PublicCoin X Y Z)
    (μ : PMF (X × Y)) : (ofPublicCoin π).internalInfoCost μ = π.internalInfoCost μ := by
  rw [internalInfoCost, ofPublicCoin, tsum_map_mul, PublicCoin.internalInfoCost_eq]
  exact tsum_congr fun p => by rw [FinitePrivateProtocol.internalInfoCost_ofProtocol]

theorem externalInfoCost_ofPublicCoin [Finite X] [Finite Y] (π : PublicCoin X Y Z)
    (μ : PMF (X × Y)) : (ofPublicCoin π).externalInfoCost μ = π.externalInfoCost μ := by
  rw [externalInfoCost, ofPublicCoin, tsum_map_mul, PublicCoin.externalInfoCost_eq]
  exact tsum_congr fun p => by rw [FinitePrivateProtocol.externalInfoCost_ofProtocol]

/-- Mixed information complexity is at most `PublicCoin.infoComplexity`. -/
theorem infoComplexity_le_publicCoin [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) :
    infoComplexity ε R A B μ ≤ PublicCoin.infoComplexity ε R A B μ :=
  PublicCoin.le_infoComplexity_iff.mpr fun π hπ =>
    (infoComplexity_le_internalInfoCost (solves_ofPublicCoin hπ) μ).trans_eq
      (internalInfoCost_ofPublicCoin π μ)

/-- Mixed information complexity is at most `PublicCoin.ecomplexity`. -/
theorem infoComplexity_le_ecomplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y)) :
    infoComplexity ε R A B μ ≤ PublicCoin.ecomplexity ε R A B :=
  (infoComplexity_le_publicCoin ε R A B μ).trans
    (PublicCoin.infoComplexity_le_ecomplexity ε R A B μ)

/-- The internal information cost of a mixed protocol is at most its external information cost. -/
theorem internalInfoCost_le_externalInfoCost [Finite X] [Finite Y]
    (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) :
    π.internalInfoCost μ ≤ π.externalInfoCost μ :=
  tsum_le_tsum fun P =>
    mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (P.internalInfoCost_le_externalInfoCost μ)) zero_le

/-- With independent inputs (`mutualInfo μ = 0`), the internal and external information costs of a
mixed protocol agree [Braverman and Rao, Section 2 (p. 2)][BravermanRao2011]. -/
theorem internalInfoCost_eq_externalInfoCost [Finite X] [Finite Y]
    (π : MixedProtocol X Y Z) (μ : PMF (X × Y)) (hμ : mutualInfo μ = 0) :
    π.internalInfoCost μ = π.externalInfoCost μ :=
  tsum_congr fun P => by rw [P.internalInfoCost_eq_externalInfoCost μ hμ]

/-- On any independent input distribution (`mutualInfo μ = 0`), mixed external information
complexity equals mixed internal information complexity
[Braverman and Rao, Section 2 (p. 2)][BravermanRao2011]. -/
theorem externalInfoComplexity_eq_infoComplexity [Finite X] [Finite Y]
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : mutualInfo μ = 0) :
    externalInfoComplexity ε R A B μ = infoComplexity ε R A B μ :=
  iInf_congr fun ⟨π, _⟩ => (π.internalInfoCost_eq_externalInfoCost μ hμ).symm

end MixedProtocol

end MixedProtocols

/-! ### Section 3: Prefix/suffix coordinate factorization and superadditivity on `piProd μ` -/

section PrefixSuffixFactorization

/-- Prefix coordinates `< i` of a `k`-tuple. -/
private def prefixAt {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) : {j : Fin k // j < i} → α :=
  fun j => x j.val

/-- Suffix coordinates `> i` of a `k`-tuple. -/
private def suffixAt {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) : {j : Fin k // i < j} → α :=
  fun j => x j.val

/-- Splice prefix `< i`, coordinate `i`, and suffix `> i` back into a `k`-tuple. -/
private def spliceCoord {k : ℕ} {α : Type*} (i : Fin k)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    Fin k → α := fun j =>
  if hlt : j < i then pre ⟨j, hlt⟩
  else if hgt : i < j then suf ⟨j, hgt⟩
  else mid

private theorem spliceCoord_self {k : ℕ} {α : Type*} (i : Fin k)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf i = mid := by
  simp [spliceCoord]

private theorem spliceCoord_lt {k : ℕ} {α : Type*} {i j : Fin k} (h : j < i)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf j = pre ⟨j, h⟩ := by
  simp [spliceCoord, h]

private theorem spliceCoord_gt {k : ℕ} {α : Type*} {i j : Fin k} (h : i < j)
    (pre : {j : Fin k // j < i} → α) (mid : α) (suf : {j : Fin k // i < j} → α) :
    spliceCoord i pre mid suf j = suf ⟨j, h⟩ := by
  simp [spliceCoord, not_lt_of_gt h, h]

private theorem spliceCoord_prefix_suffix {k : ℕ} {α : Type*} (i : Fin k) (x : Fin k → α) :
    spliceCoord i (prefixAt i x) (x i) (suffixAt i x) = x := by
  funext j
  dsimp only [spliceCoord, prefixAt, suffixAt]
  split_ifs <;> grind

/-- Equivalence splitting `(X, Y)` at coordinate `i` into public context `W_i = (X_{<i}, Y_{>i})`
and remaining coordinates `((X_i, Y_i), X_{>i}, Y_{<i})`. -/
private def splitPairEquiv (X Y : Type*) {k : ℕ} (i : Fin k) :
    (Fin k → X) × (Fin k → Y) ≃
      (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) ×
        ((X × Y) × ({j : Fin k // i < j} → X) × ({j : Fin k // j < i} → Y)) where
  toFun xy := ((prefixAt i xy.1, suffixAt i xy.2),
    ((xy.1 i, xy.2 i), suffixAt i xy.1, prefixAt i xy.2))
  invFun t := (spliceCoord i t.1.1 t.2.1.1 t.2.2.1, spliceCoord i t.2.2.2 t.2.1.2 t.1.2)
  left_inv xy := Prod.ext (spliceCoord_prefix_suffix i xy.1) (spliceCoord_prefix_suffix i xy.2)
  right_inv t := by
    refine Prod.ext (Prod.ext (funext fun j => spliceCoord_lt j.property _ _ _)
        (funext fun j => spliceCoord_gt j.property _ _ _))
      (Prod.ext (Prod.ext (spliceCoord_self i _ _ _) (spliceCoord_self i _ _ _))
        (Prod.ext (funext fun j => spliceCoord_gt j.property _ _ _)
          (funext fun j => spliceCoord_lt j.property _ _ _)))

/-- Public-coin distribution of `W_i = (X_{<i}, Y_{>i})` under `piProd μ`. -/
private noncomputable def publicPrefixSuffixLaw [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    PMF (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :=
  (PMF.pi fun j : {j : Fin k // j < i} => (μ j.val).map Prod.fst).bind fun xpre =>
    (PMF.pi fun j : {j : Fin k // i < j} => (μ j.val).map Prod.snd).map (xpre, ·)

/-- Alice's conditional private distribution on suffix coordinates `X_{>i}` given `y_{>i}`. -/
private noncomputable def aliceSuffixDist [Finite X] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (ysuf : {j : Fin k // i < j} → Y) :
    PMF ({j : Fin k // i < j} → X) :=
  PMF.pi fun j : {j : Fin k // i < j} => conditionalSnd ((μ j.val).map Prod.swap) (ysuf j)

/-- Bob's conditional private distribution on prefix coordinates `Y_{<i}` given `x_{<i}`. -/
private noncomputable def bobPrefixDist [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (xpre : {j : Fin k // j < i} → X) :
    PMF ({j : Fin k // j < i} → Y) :=
  PMF.pi fun j : {j : Fin k // j < i} => conditionalSnd (μ j.val) (xpre j)

/-- Conditional law of `((X_i, Y_i), X_{>i}, Y_{<i})` given `W_i = w`. -/
private noncomputable def embedInputRest [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    PMF ((X × Y) × ({j : Fin k // i < j} → X) × ({j : Fin k // j < i} → Y)) :=
  (μ i).bind fun xy =>
    ((aliceSuffixDist μ i w.2).bind fun xsuf => (bobPrefixDist μ i w.1).map (xsuf, ·)).map (xy, ·)

/-- Conditional law of full inputs `(X, Y)` given public prefix/suffix `W_i = w`. -/
private noncomputable def embedInputLaw [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    PMF ((Fin k → X) × (Fin k → Y)) :=
  (embedInputRest μ i w).map fun t =>
    (spliceCoord i w.1 t.1.1 t.2.1, spliceCoord i t.2.2 t.1.2 w.2)

/-- Exact product factorization of `piProd μ` under `splitPairEquiv X Y i`: sampling `(X, Y)` from
`piProd μ` is identical to sampling `W_i = (X_{<i}, Y_{>i})` from `publicPrefixSuffixLaw μ i` and
then independently sampling `(X_i, Y_i) ~ μ i`, `X_{>i} ~ aliceSuffixDist μ i w.2`, and
`Y_{<i} ~ bobPrefixDist μ i w.1`. -/
private theorem piProd_map_splitPairEquiv [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (splitPairEquiv X Y i) =
      (publicPrefixSuffixLaw μ i).bind fun w => (embedInputRest μ i w).map (w, ·) := by
  ext ⟨w, xy, xsuf, ypre⟩
  rw [map_equiv_apply, bind_map_prodMk_apply, embedInputRest, bind_map_prodMk_apply,
    bind_map_prodMk_apply, publicPrefixSuffixLaw, bind_map_prodMk_apply,
    aliceSuffixDist, bobPrefixDist, pi_apply, pi_apply, pi_apply, pi_apply, piProd_apply]
  dsimp only [splitPairEquiv, Equiv.coe_fn_symm_mk]
  have hsplit (f : Fin k → ℝ≥0∞) : ∏ j : Fin k, f j =
      (∏ j : {j : Fin k // j < i}, f j.val) * f i * (∏ j : {j : Fin k // i < j}, f j.val) := by
    rw [← mul_prod_erase univ f (mem_univ i),
      ← prod_filter_mul_prod_filter_not (univ.erase i) (· < i) f,
      ← prod_subtype ((univ.erase i).filter (· < i))
        (fun j => by simp only [mem_filter, mem_erase, mem_univ, and_true]; grind),
      ← prod_subtype ((univ.erase i).filter (¬ · < i))
        (fun j => by simp only [mem_filter, mem_erase, mem_univ, and_true]; grind)]
    ring
  rw [hsplit, spliceCoord_self, spliceCoord_self]
  have hpre (j : {j : Fin k // j < i}) :
      μ j.val (spliceCoord i w.1 xy.1 xsuf j.val, spliceCoord i ypre xy.2 w.2 j.val) =
        (μ j.val).map Prod.fst (w.1 j) * conditionalSnd (μ j.val) (w.1 j) (ypre j) := by
    rw [spliceCoord_lt j.property, spliceCoord_lt j.property, marginal_mul_conditionalSnd]
  have hsuf (j : {j : Fin k // i < j}) :
      μ j.val (spliceCoord i w.1 xy.1 xsuf j.val, spliceCoord i ypre xy.2 w.2 j.val) =
        (μ j.val).map Prod.snd (w.2 j) *
          conditionalSnd ((μ j.val).map Prod.swap) (w.2 j) (xsuf j) := by
    rw [spliceCoord_gt j.property, spliceCoord_gt j.property,
      show (μ j.val).map Prod.snd = ((μ j.val).map Prod.swap).map Prod.fst from
        (PMF.map_comp Prod.swap (μ j.val) Prod.fst).symm,
      marginal_mul_conditionalSnd, show (w.2 j, xsuf j) = Prod.swap (xsuf j, w.2 j) from rfl,
      map_apply_of_injective _ Prod.swap_injective]
  simp_rw [hpre, hsuf, Finset.prod_mul_distrib]
  ring

private theorem piProd_map_prefixSuffix_eq_bind [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (piProd μ).map (fun xy => ((prefixAt i xy.1, suffixAt i xy.2), xy)) =
      (publicPrefixSuffixLaw μ i).bind fun w => (embedInputLaw μ i w).map (w, ·) := by
  simpa only [embedInputLaw, splitPairEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    spliceCoord_prefix_suffix, pmf_norm] using
    congrArg (PMF.map fun t => (t.1, (splitPairEquiv X Y i).symm t))
      (piProd_map_splitPairEquiv μ i)

private theorem publicPrefixSuffixLaw_eq_map [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    publicPrefixSuffixLaw μ i = (piProd μ).map fun xy => (prefixAt i xy.1, suffixAt i xy.2) := by
  simpa only [map_fst_bind_pair, PMF.map_comp, Function.comp_def] using
    (congrArg (PMF.map Prod.fst) (piProd_map_prefixSuffix_eq_bind μ i)).symm

/-- Coordinate-`i` marginal transcript law of a deterministic protocol `p` on `piProd μ`. -/
noncomputable def coordMarginalLaw [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    PMF (X × Y × Fin p.leafCount) :=
  (p.transcriptLaw (piProd μ)).map fun (x, y, t) => (x i, y i, t)

theorem coordMarginalLaw_eq [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    coordMarginalLaw p μ i = (p.transcriptLaw (piProd μ)).map fun (x, y, t) => (x i, y i, t) := by
  rw [coordMarginalLaw]

/-- Prefix/suffix-conditioned internal information cost of `p` at coordinate `i`:
`I(T; X_i | W_i, Y_i) + I(T; Y_i | W_i, X_i)` where `W_i = (X_{<i}, Y_{>i})`. -/
noncomputable def condInternalInfoCostPrefixSuffix [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) : ℝ :=
  let law := p.transcriptLaw (piProd μ)
  condMutualInfo (law.map fun (x, y, t) => (((prefixAt i x, suffixAt i y), y i), x i, t)) +
  condMutualInfo (law.map fun (x, y, t) => (((prefixAt i x, suffixAt i y), x i), y i, t))

theorem condInternalInfoCostPrefixSuffix_eq [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    condInternalInfoCostPrefixSuffix p μ i =
      condMutualInfo ((p.transcriptLaw (piProd μ)).map fun (x, y, t) =>
        ((((fun j : {j : Fin k // j < i} => x j.val),
          (fun j : {j : Fin k // i < j} => y j.val)), y i), x i, t)) +
      condMutualInfo ((p.transcriptLaw (piProd μ)).map fun (x, y, t) =>
        ((((fun j : {j : Fin k // j < i} => x j.val),
          (fun j : {j : Fin k // i < j} => y j.val)), x i), y i, t)) := by
  rw [condInternalInfoCostPrefixSuffix]
  rfl

/-- **External information cost superadditivity (`k` independent input pairs):**
`∑ i, I(T; X_i Y_i) ≤ I(T; X Y)` for every deterministic protocol `p` on `piProd μ`. -/
theorem sum_externalInfoCost_coordMarginal_le [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, Communication.externalInfoCost (coordMarginalLaw p μ i) ≤
      Communication.externalInfoCost (p.transcriptLaw (piProd μ)) := by
  let law := p.transcriptLaw (piProd μ)
  let eAP := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => Y)
  let W (q : (Fin k → X) × (Fin k → Y) × Fin p.leafCount) := eAP.symm (q.1, q.2.1)
  have hW : law.map W = PMF.pi μ := by
    rw [show law.map W = (law.map fun q => (q.1, q.2.1)).map eAP.symm from (PMF.map_comp ..).symm,
      p.map_transcriptLaw (piProd μ), piProd, PMF.map_comp]
    exact PMF.map_id _
  conv_rhs => rw [← PMF.map_id (p.transcriptLaw (piProd μ)),
    show id = fun q : (Fin k → X) × (Fin k → Y) × Fin p.leafCount => (q.1, q.2.1, q.2.2) from rfl,
    externalInfoCost_map, ← mutualInfo_map_prodMap _ eAP.symm.injective Function.injective_id,
    PMF.map_comp]
  simpa only [coordMarginalLaw, externalInfoCost_map, W, eAP, Function.comp_def, Prod.map_apply,
    id_eq, Equiv.arrowProdEquivProdArrow_symm_apply] using
    MutualInformation.mutualInfo_pi_ge_sum law W (fun q => q.2.2) μ hW

/-- Conditional independence `X_i ⊥ Y_{<i} | (X_{<i}, Y_{>i}, Y_i)` under `piProd μ`. -/
private theorem piProd_condIndep_alice [Finite X] [Finite Y] {k : ℕ}
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    MutualInformation.CondIndep (piProd μ) (fun xy => xy.1 i) (fun xy => prefixAt i xy.2)
      (fun xy => ((prefixAt i xy.1, suffixAt i xy.2), xy.2 i)) := by
  let eOut := Equiv.mk
    (fun t : (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) ×
        ((X × Y) × ({j : Fin k // j < i} → Y)) => ((t.1, t.2.1.2), t.2.1.1, t.2.2))
    (fun q => (q.1.1, (q.2.1, q.1.2), q.2.2)) (fun _ => rfl) (fun _ => rfl)
  rw [MutualInformation.condIndep_iff,
    show ((piProd μ).map fun xy =>
        (((prefixAt i xy.1, suffixAt i xy.2), xy.2 i), xy.1 i, prefixAt i xy.2)) =
        ((publicPrefixSuffixLaw μ i).bind fun w =>
          ((μ i).bind fun xy => (bobPrefixDist μ i w.1).map (xy, ·)).map (w, ·)).map eOut by
      simpa only [embedInputRest, splitPairEquiv, eOut, Equiv.coe_fn_mk, pmf_norm,
        PMF.bind_const] using
        congrArg (PMF.map fun t => eOut (t.1, t.2.1, t.2.2.2)) (piProd_map_splitPairEquiv μ i)]
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c xi => publicPrefixSuffixLaw μ i c.1 * μ i (xi, c.2))
    (fun c ypre => bobPrefixDist μ i c.1.1 ypre) fun ⟨w, yi⟩ xi ypre => ?_
  rw [map_equiv_apply, bind_map_prodMk_apply, bind_map_prodMk_apply, mul_assoc]
  rfl

/-- First half of internal information superadditivity on an arbitrary transcript law `law` whose
`(X, Y)` marginal is `piProd μ`: `∑ i, I(X_i; T | (X_{<i}, Y_{>i}), Y_i) ≤ I(X; T | Y)`. -/
private theorem sum_condMutualInfo_alice_le {k : ℕ} {τ : Type*} [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (law : PMF ((Fin k → X) × (Fin k → Y) × τ))
    (hmarg : law.map (fun q => (q.1, q.2.1)) = piProd μ) :
    ∑ i : Fin k, condMutualInfo
        (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) ≤
      condMutualInfo (law.map fun q => (q.2.1, q.1, q.2.2)) := by
  rw [← MutualInformation.sum_condMutualInfo_maskedPrefix law (fun q => q.2.1) (fun q => q.1)
    (fun q => q.2.2)]
  refine Finset.sum_le_sum fun i _ => ?_
  let fCond : (((({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × Y) ×
      ({j : Fin k // j < i} → Y)) → (Fin k → Y) × (Fin k → Option X) := fun q =>
    (spliceCoord i q.2 q.1.2 q.1.1.2, fun j => if h : j < i then some (q.1.1.1 ⟨j, h⟩) else none)
  have hfCond : Function.Injective fCond := fun q₁ q₂ h => Prod.ext (Prod.ext (Prod.ext
    (funext fun ⟨j, hj⟩ => by
      simpa only [fCond, hj, ↓reduceDIte, Option.some.injEq] using congrFun (congrArg Prod.snd h) j)
    (funext fun ⟨j, hj⟩ => by
      simpa only [fCond, spliceCoord_gt hj] using congrFun (congrArg Prod.fst h) j))
    (by simpa only [fCond, spliceCoord_self] using congrFun (congrArg Prod.fst h) i))
    (funext fun ⟨j, hj⟩ => by
      simpa only [fCond, spliceCoord_lt hj] using congrFun (congrArg Prod.fst h) j)
  rw [condMutualInfo_map_congr_cond law (fun q => q.1 i) (fun q => q.2.2) hfCond
      (C := fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), prefixAt i q.2.1))
      (C' := fun q => (q.2.1, MutualInformation.maskedPrefix q.1 i)) fun q _ =>
      Prod.ext (spliceCoord_prefix_suffix i q.2.1).symm rfl]
  refine MutualInformation.condMutualInfo_le_of_condIndep_left law
    (fun q => q.1 i) (fun q => q.2.2) (fun q => ((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i))
    (fun q => prefixAt i q.2.1) ?_
  rw [MutualInformation.condIndep_iff, show (law.map fun q =>
      (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, prefixAt i q.2.1)) =
      (piProd μ).map (fun xy =>
        (((prefixAt i xy.1, suffixAt i xy.2), xy.2 i), xy.1 i, prefixAt i xy.2)) from by
        rw [← hmarg, PMF.map_comp]; rfl]
  exact (MutualInformation.condIndep_iff ..).mp (piProd_condIndep_alice μ i)

/-- General internal information superadditivity on any transcript law `law` over
`(Fin k → X) × (Fin k → Y) × τ` whose `(X, Y)` marginal is `piProd μ`. -/
private theorem sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw {k : ℕ} {τ : Type*}
    [Finite X] [Finite Y] [Finite τ]
    (μ : Fin k → PMF (X × Y)) (law : PMF ((Fin k → X) × (Fin k → Y) × τ))
    (hmarg : law.map (fun q => (q.1, q.2.1)) = piProd μ) :
    ∑ i : Fin k,
      (condMutualInfo
          (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) +
        condMutualInfo
          (law.map fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.1 i), q.2.1 i, q.2.2))) ≤
      Communication.internalInfoCost law := by
  conv_rhs => rw [← PMF.map_id law, show id = fun q : (Fin k → X) × (Fin k → Y) × τ =>
    (q.1, q.2.1, q.2.2) from rfl, internalInfoCost_map]
  rw [Finset.sum_add_distrib]
  refine add_le_add (sum_condMutualInfo_alice_le μ law hmarg) ?_
  let eRev : (Fin k → X) × (Fin k → Y) ≃ (Fin k → Y) × (Fin k → X) :=
    Equiv.mk (fun xy => (xy.2 ∘ Fin.rev, xy.1 ∘ Fin.rev))
      (fun yx => (yx.2 ∘ Fin.rev, yx.1 ∘ Fin.rev))
      (fun _ => by ext <;> simp) (fun _ => by ext <;> simp)
  let revLaw := law.map fun q => (q.2.1 ∘ Fin.rev, q.1 ∘ Fin.rev, q.2.2)
  let μ' : Fin k → PMF (Y × X) := fun j => (μ j.rev).map Prod.swap
  have hmarg' : revLaw.map (fun q => (q.1, q.2.1)) = piProd μ' := by
    rw [PMF.map_comp, show (fun q : (Fin k → Y) × (Fin k → X) × τ => (q.1, q.2.1)) ∘
        (fun q : (Fin k → X) × (Fin k → Y) × τ => (q.2.1 ∘ Fin.rev, q.1 ∘ Fin.rev, q.2.2)) =
        eRev ∘ fun q => (q.1, q.2.1) from rfl, ← PMF.map_comp, hmarg]
    ext ⟨y, x⟩
    rw [map_equiv_apply, piProd_apply, piProd_apply, ← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simpa only [μ', eRev, Equiv.coe_fn_symm_mk, Fin.revPerm_apply, Function.comp_apply,
      Fin.rev_rev, Prod.swap_prod_mk] using
      (map_apply_of_injective (μ j.rev) Prod.swap_injective (x j, y j)).symm
  have hrhs : condMutualInfo (revLaw.map fun q => (q.2.1, q.1, q.2.2)) =
      condMutualInfo (law.map fun q => (q.1, q.2.1, q.2.2)) :=
    (congrArg condMutualInfo (PMF.map_comp ..)).trans <|
      (condMutualInfo_map_congr_cond law (fun q => q.2.1 ∘ Fin.rev) (fun q => q.2.2)
          Fin.rev_surjective.injective_comp_right fun _ _ => rfl).trans <|
        (condMutualInfo_map_swap ..).trans <|
          (condMutualInfo_map_congr law (fun q => q.1) (fun q => q.2.2)
              Fin.rev_surjective.injective_comp_right fun _ _ => rfl).trans
            (condMutualInfo_map_swap ..)
  refine (le_of_eq ?_).trans (hrhs ▸ sum_condMutualInfo_alice_le μ' revLaw hmarg')
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let eW : (({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) × X ≃
      (({j : Fin k // j < i.rev} → Y) × ({j : Fin k // i.rev < j} → X)) × X :=
    Equiv.mk
      (fun p => ((fun ⟨j, hj⟩ => p.1.2 ⟨j.rev, Fin.rev_lt_rev.mp (by simpa using hj)⟩,
        fun ⟨j, hj⟩ => p.1.1 ⟨j.rev, Fin.rev_lt_rev.mp (by simpa using hj)⟩), p.2))
      (fun p => ((fun ⟨j, hj⟩ => p.1.2 ⟨j.rev, Fin.rev_lt_rev.mpr hj⟩,
        fun ⟨j, hj⟩ => p.1.1 ⟨j.rev, Fin.rev_lt_rev.mpr hj⟩), p.2))
      (fun _ => by ext <;> simp) (fun _ => by ext <;> simp)
  change _ = condMutualInfo (revLaw.map
    fun q => (((prefixAt i.rev q.1, suffixAt i.rev q.2.1), q.2.1 i.rev), q.1 i.rev, q.2.2))
  simpa only [revLaw, pmf_norm, Fin.rev_rev] using
    (condMutualInfo_map_congr_cond law (fun q => q.2.1 i) (fun q => q.2.2) eW.injective
      (C := fun q => ((prefixAt i q.1, suffixAt i q.2.1), q.1 i))
      (C' := fun q => ((prefixAt i.rev (q.2.1 ∘ Fin.rev), suffixAt i.rev (q.1 ∘ Fin.rev)),
        q.1 i.rev.rev)) fun q _ => Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
          (congrArg q.1 (Fin.rev_rev i))).symm

/-- **Internal information cost superadditivity:** for any independent-coordinate distribution
`piProd μ` (with arbitrary per-coordinate correlation), summing
`condInternalInfoCostPrefixSuffix p μ i` over `i : Fin k` is at most
`internalInfoCost (p.transcriptLaw (piProd μ))`
[Braverman and Rao, Section 3, proof of Theorem 3.17 (pp. 9–10)][BravermanRao2011]. -/
theorem sum_condInternalInfoCostPrefixSuffix_le [Finite X] [Finite Y] {k : ℕ}
    (p : Protocol (Fin k → X) (Fin k → Y) Z) (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, condInternalInfoCostPrefixSuffix p μ i ≤
      Communication.internalInfoCost (p.transcriptLaw (piProd μ)) :=
  sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw μ (p.transcriptLaw (piProd μ))
    (p.map_transcriptLaw (piProd μ))

end PrefixSuffixFactorization

/-! ### Section 4: Coordinate embedding and direct-sum theorems -/

section DirectSum

/-- Embedded single-coordinate `FinitePrivateProtocol` obtained from `P` on `k` coordinates by
fixing public prefix/suffix `w = (x_{<i}, y_{>i})`, privately sampling `(X_{>i} | y_{>i})` on
Alice's side and `(Y_{<i} | x_{<i})` on Bob's side, running `P`, and outputting coordinate `i`. -/
private noncomputable def embedFinite [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    FinitePrivateProtocol X Y Z :=
  FinitePrivateProtocol.ofFinite
    ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·))
    ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·))
    ((P.proto.comap
      (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
        (spliceCoord i w.1 u.1 u.2.1, u.2.2))
      (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
        (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i)

/-- Embedded single-coordinate `MixedProtocol` for coordinate `i`. -/
private noncomputable def embedMixed [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) : MixedProtocol X Y Z :=
  π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)

private theorem transcriptLaw_map_prefixSuffix_eq_bind [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (P.transcriptLaw (piProd μ)).map (fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) =
      (publicPrefixSuffixLaw μ i).bind fun w =>
        (P.transcriptLaw (embedInputLaw μ i w)).map (w, ·) := by
  have h := congrArg (·.bind fun wxy =>
    P.rhoA.bind fun rA => P.rhoB.map fun rB =>
      (wxy.1, (wxy.2.1, wxy.2.2, P.proto.leaf (wxy.2.1, rA) (wxy.2.2, rB))))
    (piProd_map_prefixSuffix_eq_bind μ i)
  simpa only [FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw, pmf_norm] using h

private theorem transcriptLaw_map_prefixSuffix [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) :
    (P.transcriptLaw (piProd μ)).map (fun q => (prefixAt i q.1, suffixAt i q.2.1)) =
      publicPrefixSuffixLaw μ i := by
  conv_rhs => rw [publicPrefixSuffixLaw_eq_map, ← P.map_transcriptLaw (piProd μ), PMF.map_comp]
  rfl

private theorem embedFinite_transcriptLaw_internalInfoCost [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y))
    (hw : w ∈ (publicPrefixSuffixLaw μ i).support) :
    Communication.internalInfoCost ((embedFinite P μ i w).transcriptLaw (μ i)) =
      Communication.internalInfoCost
        ((conditionalSnd ((P.transcriptLaw (piProd μ)).map
            fun q => ((prefixAt i q.1, suffixAt i q.2.1), q)) w).map
          fun q => (q.1 i, q.2.1 i, q.2.2)) := by
  rw [transcriptLaw_map_prefixSuffix_eq_bind, conditionalSnd_bind_pair _ _ w hw,
    embedFinite, FinitePrivateProtocol.internalInfoCost_ofFinite]
  let νW := (μ i).bind fun xy =>
    ((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
      ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map fun rB' => (xy, rA', rB')
  let pEmb := (P.proto.comap
    (fun u : X × (({j : Fin k // i < j} → X) × Fin P.aliceCoins) =>
      (spliceCoord i w.1 u.1 u.2.1, u.2.2))
    (fun v : Y × (({j : Fin k // j < i} → Y) × Fin P.bobCoins) =>
      (spliceCoord i v.2.1 v.1 w.2, v.2.2))).map fun z => z i
  rw [show ((μ i).bind fun xy => _) =
      νW.map fun t => (t.1.1, t.1.2, pEmb.leaf (t.1.1, t.2.1) (t.1.2, t.2.2)) by
      simp only [νW, pEmb, pmf_norm],
    internalInfoCost_map_congr νW (fun t => t.1.1) (fun t => t.1.2)
      (T := fun t => P.proto.leaf (spliceCoord i w.1 t.1.1 t.2.1.1, t.2.1.2)
        (spliceCoord i t.2.2.1 t.1.2 w.2, t.2.2.2))
      (e := Fin.cast ((Protocol.leafCount_map ..).trans (Protocol.leafCount_comap ..)).symm)
      (Fin.cast_injective _) fun _ _ =>
        Fin.ext ((Protocol.leaf_map_val ..).trans (Protocol.leaf_comap_val ..))]
  congr 1
  simp only [νW, FinitePrivateProtocol.transcriptLaw, FinitePrivateProtocol.inputLaw,
    embedInputLaw, embedInputRest, pmf_norm, spliceCoord_self]
  pmf_swap

private theorem errorMass_embedFinite [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y))
    (R : X → Y → Z → Prop) (a : X) (b : Y) :
    (embedFinite P μ i w).errorMass R a b =
      ∑' xsuf, aliceSuffixDist μ i w.2 xsuf *
        ∑' ypre, bobPrefixDist μ i w.1 ypre *
          (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).toOuterMeasure
            {r | ¬ R a b ((P.proto.run
              (spliceCoord i w.1 a xsuf, r.1) (spliceCoord i ypre b w.2, r.2)) i)} := by
  rw [embedFinite, FinitePrivateProtocol.errorMass_ofFinite,
    show (((aliceSuffixDist μ i w.2).bind fun xsuf => P.rhoA.map (xsuf, ·)).bind fun rA' =>
          ((bobPrefixDist μ i w.1).bind fun ypre => P.rhoB.map (ypre, ·)).map (rA', ·)) =
        (aliceSuffixDist μ i w.2).bind fun xsuf => (bobPrefixDist μ i w.1).bind fun ypre =>
          (P.rhoA.bind fun rA => P.rhoB.map (rA, ·)).map
            (fun r => ((xsuf, r.1), (ypre, r.2))) by pmf_swap,
    PMF.toOuterMeasure_bind_apply]
  exact tsum_congr fun xsuf => congrArg _ ((PMF.toOuterMeasure_bind_apply ..).trans
    (tsum_congr fun ypre => congrArg _ ((PMF.toOuterMeasure_map_apply ..).trans
      (congrArg _ (Set.ext fun ⟨_, _⟩ => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map, Protocol.run_comap])))))

private theorem distributionalError_embedMixed [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) (R : X → Y → Z → Prop) :
    (embedMixed π μ i).distributionalError (μ i) R =
      π.distributionalError (piProd μ) (fun x y z => R (x i) (y i) (z i)) := by
  have hlaw : (publicPrefixSuffixLaw μ i).bind (embedInputLaw μ i) = piProd μ := by
    rw [← map_snd_bind_pair, ← piProd_map_prefixSuffix_eq_bind]
    exact map_map_eq_self _ fun _ => rfl
  simp only [MixedProtocol.distributionalError, embedMixed, tsum_bind_mul]
  apply congrArg ENNReal.toReal
  refine tsum_congr fun P => congrArg (π P * ·) ?_
  rw [tsum_map_mul, ← hlaw, tsum_bind_mul]
  refine tsum_congr fun w => congrArg (publicPrefixSuffixLaw μ i w * ·) ?_
  simp_rw [errorMass_embedFinite]
  simp only [embedInputLaw, embedInputRest, pmf_norm, tsum_bind_mul, tsum_map_mul,
    FinitePrivateProtocol.errorMass, spliceCoord_self]

private theorem depth_embedFinite [Finite X] [Finite Y] {k : ℕ}
    (P : FinitePrivateProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k)
    (w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)) :
    (embedFinite P μ i w).proto.depth = P.proto.depth := by
  simp only [embedFinite, FinitePrivateProtocol.ofFinite, Protocol.depth_comap, Protocol.depth_map]

private theorem depth_embedMixed [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) (i : Fin k) : (embedMixed π μ i).depth = π.depth := by
  apply le_antisymm
  · refine PMF.maxCost_le_iff.mpr fun Q hQ => ?_
    change Q ∈ (π.bind fun P => (publicPrefixSuffixLaw μ i).map (embedFinite P μ i)).support at hQ
    obtain ⟨P, hP, hQ⟩ := (PMF.mem_support_bind_iff ..).mp hQ
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hQ
    simpa only [MixedProtocol.depth, depth_embedFinite] using
      (PMF.le_maxCost (cost := fun P : FinitePrivateProtocol _ _ _ => P.proto.depth) hP)
  · refine PMF.maxCost_le_iff.mpr fun P hP => ?_
    obtain ⟨w, hw⟩ := (publicPrefixSuffixLaw μ i).support_nonempty
    have hQ : embedFinite P μ i w ∈ (embedMixed π μ i).support := by
      unfold embedMixed
      exact (PMF.mem_support_bind_iff ..).mpr
        ⟨P, hP, (PMF.mem_support_map_iff ..).mpr ⟨w, hw, rfl⟩⟩
    simpa only [MixedProtocol.depth, depth_embedFinite] using
      (PMF.le_maxCost (cost := fun P : FinitePrivateProtocol X Y Z => P.proto.depth) hQ)

private theorem spliceCoord_mem_of_support [Finite X] [Finite Y] {k : ℕ}
    {A : Fin k → Set X} {B : Fin k → Set Y}
    (μ : Fin k → PMF (X × Y)) (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j)
    (i : Fin k) {a : X} {b : Y} (ha : a ∈ A i) (hb : b ∈ B i)
    {w : ({j : Fin k // j < i} → X) × ({j : Fin k // i < j} → Y)}
    (hw : w ∈ (publicPrefixSuffixLaw μ i).support)
    {xsuf : {j : Fin k // i < j} → X} (hxsuf : xsuf ∈ (aliceSuffixDist μ i w.2).support)
    {ypre : {j : Fin k // j < i} → Y} (hypre : ypre ∈ (bobPrefixDist μ i w.1).support) :
    (∀ j : Fin k, spliceCoord i w.1 a xsuf j ∈ A j) ∧
    (∀ j : Fin k, spliceCoord i ypre b w.2 j ∈ B j) := by
  obtain ⟨q₀, hq₀⟩ := (μ i).support_nonempty
  have hpi : (spliceCoord i w.1 q₀.1 xsuf, spliceCoord i ypre q₀.2 w.2) ∈ (piProd μ).support := by
    have heq := congrArg (fun ν => ν (w, q₀, xsuf, ypre)) (piProd_map_splitPairEquiv μ i)
    rw [map_equiv_apply, bind_map_prodMk_apply, embedInputRest, bind_map_prodMk_apply,
      bind_map_prodMk_apply] at heq
    exact ne_of_eq_of_ne heq (mul_ne_zero hw (mul_ne_zero hq₀ (mul_ne_zero hxsuf hypre)))
  have hne (j : Fin k) (hj : j ≠ i) :
      spliceCoord i w.1 a xsuf j ∈ A j ∧ spliceCoord i ypre b w.2 j ∈ B j := by
    rcases lt_or_gt_of_ne hj with h | h <;>
      simpa only [spliceCoord_lt, spliceCoord_gt, h] using
        hμ j _ ((mem_support_piProd_iff μ _ _).mp hpi j)
  exact ⟨fun j => if h : j = i then by simpa only [h, spliceCoord_self] using ha else (hne j h).1,
    fun j => if h : j = i then by simpa only [h, spliceCoord_self] using hb else (hne j h).2⟩

/-- Soundness of the coordinate-embedded protocol `embedMixed π μ i`: if `π` solves the indexed
product relation `fun x y z => ∀ j, R j (x j) (y j) (z j)` on `{x | ∀ j, x j ∈ A j} ×
{y | ∀ j, y j ∈ B j}` with error `≤ ε`, and every `μ j` is supported on `A j × B j`, then
`embedMixed π μ i` solves `R i` on `A i × B i` with error `≤ ε`. -/
private theorem solves_embedMixed [Finite X] [Finite Y] {k : ℕ}
    {π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z)}
    {ε : ℝ} {R : Fin k → X → Y → Z → Prop} {A : Fin k → Set X} {B : Fin k → Set Y}
    (hπ : π.Solves ε (fun x y z => ∀ j, R j (x j) (y j) (z j))
      {x | ∀ j, x j ∈ A j} {y | ∀ j, y j ∈ B j})
    (μ : Fin k → PMF (X × Y)) (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j)
    (i : Fin k) : (embedMixed π μ i).Solves ε (R i) (A i) (B i) := by
  intro a ha b hb
  choose q₀ hq₀ using fun j : Fin k => (μ j).support_nonempty
  have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans
    (hπ (fun j => (q₀ j).1) (fun j => (hμ j _ (hq₀ j)).1)
      (fun j => (q₀ j).2) (fun j => (hμ j _ (hq₀ j)).2))
  rw [MixedProtocol.errorProb, embedMixed]
  refine ENNReal.toReal_le_of_le_ofReal hε0 ?_
  rw [tsum_bind_mul]
  simp_rw [tsum_map_mul, errorMass_embedFinite, ← ENNReal.tsum_mul_left, mul_left_comm (π _)]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_mul_le_of_support _ fun w hw => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_mul_le_of_support _ fun xsuf hxsuf => ?_
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_mul_le_of_support _ fun ypre hypre => ?_
  obtain ⟨hxA, hyB⟩ := spliceCoord_mem_of_support μ hμ i ha hb hw hxsuf hypre
  refine le_trans ?_ ((ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (tsum_mul_le_of_support π fun P _ => P.errorMass_le_one ..)) hε0).mpr (hπ _ hxA _ hyB))
  exact tsum_le_tsum fun P => mul_le_mul_of_nonneg_left
    (MeasureTheory.OuterMeasure.mono _ fun _ hr hall =>
      hr (by simpa only [spliceCoord_self] using hall i)) zero_le

/-- Sum of embedded single-coordinate internal information costs is at most the total internal
information cost of `π` on `piProd μ`. -/
private theorem sum_internalInfoCost_embedMixed_le [Finite X] [Finite Y] {k : ℕ}
    (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) :
    ∑ i : Fin k, (embedMixed π μ i).internalInfoCost (μ i) ≤
      π.internalInfoCost (piProd μ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp_rw [MixedProtocol.internalInfoCost, embedMixed, tsum_bind_mul]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun P => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  calc ∑ i : Fin k, ∑' P', ((publicPrefixSuffixLaw μ i).map (embedFinite P μ i)) P' *
          ENNReal.ofReal (Communication.internalInfoCost (P'.transcriptLaw (μ i)))
      = ∑ i : Fin k, ENNReal.ofReal (condMutualInfo ((P.transcriptLaw (piProd μ)).map
            fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.2.1 i), q.1 i, q.2.2)) +
          condMutualInfo ((P.transcriptLaw (piProd μ)).map
            fun q => (((prefixAt i q.1, suffixAt i q.2.1), q.1 i), q.2.1 i, q.2.2))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_map_mul, tsum_mul_congr_support _ fun w hw =>
            congrArg ENNReal.ofReal (embedFinite_transcriptLaw_internalInfoCost P μ i w hw),
          tsum_fintype, Finset.sum_congr rfl fun w _ => by
            rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (publicPrefixSuffixLaw μ i) w),
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg],
          ← ENNReal.ofReal_sum_of_nonneg fun w _ =>
            mul_nonneg ENNReal.toReal_nonneg (internalInfoCost_nonneg _)]
        congr 1
        simp_rw [internalInfoCost_map, mul_add, Finset.sum_add_distrib,
          ← transcriptLaw_map_prefixSuffix P μ i,
          ← MutualInformation.condMutualInfo_eq_sum_condMutualInfo]
    _ ≤ ENNReal.ofReal (Communication.internalInfoCost (P.transcriptLaw (piProd μ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
          add_nonneg (condMutualInfo_nonneg _) (condMutualInfo_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (sum_internalInfoCost_prefixSuffix_le_of_transcriptLaw μ
          (P.transcriptLaw (piProd μ)) (P.map_transcriptLaw (piProd μ)))

private theorem exists_embedMixed_internalInfoCost_le_average [Finite X] [Finite Y] {k : ℕ}
    (hk : 0 < k) (π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z))
    (μ : Fin k → PMF (X × Y)) :
    ∃ i : Fin k, (embedMixed π μ i).internalInfoCost (μ i) ≤ π.internalInfoCost (piProd μ) / k := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  let c (j : Fin k) := (embedMixed π μ j).internalInfoCost (μ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ c univ_nonempty
  refine ⟨i, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr hk.ne'))
    (.inl (ENNReal.natCast_ne_top _))]
  calc
    c i * (k : ℝ≥0∞) = ∑ _j : Fin k, c i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j, c j := Finset.sum_le_sum hi
    _ ≤ π.internalInfoCost (piProd μ) := sum_internalInfoCost_embedMixed_le π μ

private theorem distributionalError_pure_ofProtocol (p : Protocol X Y Z) (ν : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    MixedProtocol.distributionalError (PMF.pure (FinitePrivateProtocol.ofProtocol p)) ν R =
      p.distributionalError ν R := by
  classical
  unfold MixedProtocol.distributionalError Protocol.distributionalError PMF.errorProb
  rw [tsum_pure_mul, toOuterMeasure_eq_tsum_mul_indicator]
  refine congrArg ENNReal.toReal (tsum_congr fun xy => congrArg (ν xy * ·) ?_)
  rw [FinitePrivateProtocol.errorMass_ofProtocol]
  by_cases h : R xy.1 xy.2 (p.run xy.1 xy.2) <;> simp [h]

/-! ### Reached-cost padding and the repeated-law distributional bound -/

private def FinitePrivateProtocol.prefixZeros (n : ℕ) (P : FinitePrivateProtocol X Y Z) :
    FinitePrivateProtocol X Y Z :=
  { P with proto := Protocol.aliceSend n (fun _ _ => false) fun _ => P.proto }

private theorem exists_leaf_embedding_aliceSend_zeros (n : ℕ) (p : Protocol X Y Z) :
    let q := Protocol.aliceSend n (fun _ _ => false) fun _ => p
    ∃ e : Fin p.leafCount ↪ Fin q.leafCount, ∀ x y, q.leaf x y = e (p.leaf x y) := by
  induction n with
  | zero => exact ⟨Function.Embedding.refl _, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e.trans (Fin.castAddEmb _), fun x y => congrArg (Fin.castAdd _) (he x y)⟩

private theorem FinitePrivateProtocol.errorMass_prefixZeros (n : ℕ)
    (P : FinitePrivateProtocol X Y Z) (R : X → Y → Z → Prop) (x : X) (y : Y) :
    (P.prefixZeros n).errorMass R x y = P.errorMass R x y := by
  simp only [prefixZeros, errorMass, Protocol.run_aliceSend]
  rfl

private theorem FinitePrivateProtocol.infoCost_prefixZeros [Finite X] [Finite Y] (n : ℕ)
    (P : FinitePrivateProtocol X Y Z) (μ : PMF (X × Y)) :
    Communication.internalInfoCost ((P.prefixZeros n).transcriptLaw μ) =
      Communication.internalInfoCost (P.transcriptLaw μ) := by
  obtain ⟨e, he⟩ := exists_leaf_embedding_aliceSend_zeros n P.proto
  exact internalInfoCost_map_congr
    (T := fun (u, v) => P.proto.leaf u v) (T' := fun (u, v) => (P.prefixZeros n).proto.leaf u v)
    (P.inputLaw μ) (fun ((x, _), _) => x) (fun (_, (y, _)) => y)
    e.injective (fun (u, v) _ => he u v)

private theorem prefixZeros_spec [Finite X] [Finite Y] (n : ℕ) (π : MixedProtocol X Y Z)
    (μ : PMF (X × Y)) (R : X → Y → Z → Prop) :
    let τ : MixedProtocol X Y Z := π.map (FinitePrivateProtocol.prefixZeros n)
    τ.distributionalError μ R = π.distributionalError μ R ∧
      τ.reachedCost = π.reachedCost + n ∧ τ.internalInfoCost μ = π.internalInfoCost μ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [MixedProtocol.distributionalError, tsum_map_mul,
      FinitePrivateProtocol.errorMass_prefixZeros]
  · simp only [MixedProtocol.reachedCost, PMF.support_map, iSup_image]
    rw [ENat.biSup_add π.support_nonempty]
    refine iSup_congr fun P => iSup_congr fun _ => ?_
    obtain ⟨⟨x, y⟩, _⟩ := μ.support_nonempty
    obtain ⟨a, ha⟩ := P.rhoA.support_nonempty
    obtain ⟨b, hb⟩ := P.rhoB.support_nonempty
    exact Protocol.reachedCostOn_aliceSend_const _ _ _ ⟨((x, a), (y, b)), ha, hb⟩
  · simp only [MixedProtocol.internalInfoCost, tsum_map_mul,
      FinitePrivateProtocol.infoCost_prefixZeros]

/-- This step is for native binary trees only; transport from prefix-code protocols and the full
information-equals-amortized-communication theorem remain open.

For any deterministic `p` meeting the per-coordinate error bound for `k > 0` independent copies
of `μ` and `R`, a mixed single-copy protocol has error at most `ε` and the same reached cost.
The cost equality is obtained by prepending fixed bits if the replay is shorter, not by requiring
the replay itself to attain that cost. The single-copy internal information is at most the
original internal information per copy, and hence at most the communication per copy.
The coordinate embedding uses the prefix/suffix sampling idea in the proof of [BravermanRao2011],
Theorem 3.17 (arXiv:1106.3595v1, pp. 9–10). -/
theorem Protocol.SolvesCoordinates.exists_mixedProtocol_le_average_with_reachedCost_eq
    [Finite X] [Finite Y] {k : ℕ}
    (hk : 0 < k) {μ : PMF (X × Y)} {R : X → Y → Z → Prop} {ε : ℝ}
    {p : Protocol (Fin k → X) (Fin k → Y) (Fin k → Z)}
    (hp : p.SolvesCoordinates (fun _ => μ) (fun _ => R) ε) :
    let avgInfo :=
      ENNReal.ofReal (Communication.internalInfoCost (p.transcriptLaw (piProd fun _ => μ))) / k
    ∃ τ : MixedProtocol X Y Z,
      τ.distributionalError μ R ≤ ε ∧ τ.reachedCost = p.reachedCostOn Set.univ ∧
        τ.internalInfoCost μ ≤ avgInfo ∧ avgInfo ≤ (p.reachedCostOn Set.univ : ℝ≥0∞) / k := by
  let d := (p.reachedCostOn Set.univ).toNat
  have hd : (d : ℕ∞) = p.reachedCostOn Set.univ :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (p.reachedCostOn_le_depth _))
  have hrun (x y) : p.runBitCount x y ≤ d :=
    Protocol.reachedCostOn_le_iff.mp hd.ge x y (Set.mem_univ _)
  obtain ⟨q, e, hqd, hagree⟩ := p.exists_truncation d
  have hq := hp.of_run_eq_on_support fun xy _ => (hagree xy.1 xy.2 (hrun xy.1 xy.2)).1
  let μs : Fin k → PMF (X × Y) := fun _ => μ
  let π : MixedProtocol (Fin k → X) (Fin k → Y) (Fin k → Z) :=
    PMF.pure (FinitePrivateProtocol.ofProtocol q)
  obtain ⟨i, hi⟩ := exists_embedMixed_internalInfoCost_le_average hk π μs
  let τ₀ := embedMixed π μs i
  have hc : τ₀.reachedCost ≤ d := by
    refine τ₀.reachedCost_le_depth.trans ?_
    rw [show τ₀.depth = π.depth from depth_embedMixed π μs i]
    simpa only [π, MixedProtocol.depth, maxCost_pure, FinitePrivateProtocol.ofProtocol,
      Protocol.depth_comap, ENat.natCast_le_natCast] using hqd
  have hc' : (τ₀.reachedCost.toNat : ℕ∞) = τ₀.reachedCost :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hc)
  let n := d - τ₀.reachedCost.toNat
  obtain ⟨he, hcost, hpadInfo⟩ := prefixZeros_spec n τ₀ μ R
  have hinfo : Communication.internalInfoCost (p.transcriptLaw (piProd fun _ => μ)) =
      Communication.internalInfoCost (q.transcriptLaw (piProd fun _ => μ)) := by
    simp only [Protocol.transcriptLaw_eq]
    exact internalInfoCost_map_congr _ Prod.fst Prod.snd e.injective
      fun xy _ => (hagree xy.1 xy.2 (hrun xy.1 xy.2)).2.2.symm
  have hπInfo := (MixedProtocol.internalInfoCost_ofPublicCoin (PMF.pure q) (piProd μs)).trans
    (PublicCoin.internalInfoCost_pure q (piProd μs))
  simp only [MixedProtocol.ofPublicCoin, PMF.pure_map] at hπInfo
  refine ⟨τ₀.map (FinitePrivateProtocol.prefixZeros n), ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact (distributionalError_embedMixed π μs i R).trans_le
      ((distributionalError_pure_ofProtocol q _ _).trans_le (hq i))
  · have hadd : τ₀.reachedCost.toNat + n = d :=
      Nat.add_sub_of_le (ENat.natCast_le_natCast.mp (hc'.le.trans hc))
    rw [hcost, ← hd, ← hc', ← Nat.cast_add, hadd]
  · rw [hpadInfo, hinfo]
    simpa only [π, hπInfo] using hi
  · rw [hinfo, ← hd, ENat.toENNReal_coe]
    simpa only [ENNReal.ofReal_natCast] using ENNReal.div_le_div_right
      (ENNReal.ofReal_le_ofReal ((q.internalInfoCost_le_depth (piProd μs)).trans
        (Nat.cast_le.mpr hqd))) _

private example :
    ∃ τ : MixedProtocol Bool Bool Bool,
      τ.distributionalError (PMF.pure (true, false)) (fun _ _ z => z = true) ≤ 0 ∧
        τ.reachedCost = 0 ∧ τ.internalInfoCost (PMF.pure (true, false)) = 0 := by
  let μ : PMF (Bool × Bool) := PMF.pure (true, false)
  let p : Protocol (Fin 1 → Bool) (Fin 1 → Bool) (Fin 1 → Bool) := .output fun _ => true
  have hp : p.SolvesCoordinates (fun _ => μ) (fun _ _ _ z => z = true) 0 := by
    intro i
    simp [Protocol.distributionalError, PMF.errorProb, p]
  have hpCost : p.reachedCostOn Set.univ = 0 :=
    le_antisymm (p.reachedCostOn_le_depth _) bot_le
  obtain ⟨τ, herr, hcost, hi, hbound⟩ :=
    hp.exists_mixedProtocol_le_average_with_reachedCost_eq Nat.one_pos
  rw [hpCost, ENat.toENNReal_zero, ENNReal.zero_div] at hbound
  exact ⟨τ, herr, hcost.trans hpCost, le_antisymm (hi.trans hbound) bot_le⟩

private example :
    ∃ τ : MixedProtocol Bool Bool Bool,
      τ.distributionalError (PMF.pure (true, false)) (fun _ _ z => z = true) = 1 ∧
        τ.depth = 0 := by
  let μ : Fin 1 → PMF (Bool × Bool) := fun _ => PMF.pure (true, false)
  let p : Protocol (Fin 1 → Bool) (Fin 1 → Bool) (Fin 1 → Bool) := .output fun _ => false
  let π : MixedProtocol (Fin 1 → Bool) (Fin 1 → Bool) (Fin 1 → Bool) :=
    PMF.pure (FinitePrivateProtocol.ofProtocol p)
  have he : π.distributionalError (piProd μ) (fun _ _ z => z 0 = true) = 1 := by
    simp only [π, distributionalError_pure_ofProtocol, Protocol.distributionalError, PMF.errorProb,
      p, Protocol.run_output, Bool.false_eq_true, not_false_eq_true, Set.ofPred_true]
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one]
  have hdπ : π.depth = 0 := by
    dsimp only [π, MixedProtocol.depth]
    rw [maxCost_pure]
    rfl
  exact ⟨embedMixed π μ 0, (distributionalError_embedMixed π μ 0 (fun _ _ z => z = true)).trans he,
    (depth_embedMixed π μ 0).trans hdπ⟩

private example :
    ∃ τ : MixedProtocol Bool Unit Bool,
      τ.distributionalError (PMF.uniformOfFintype _) (fun x _ z => z = x) ≤ 0 ∧
        τ.reachedCost = 2 ∧ τ.internalInfoCost (PMF.uniformOfFintype _) ≤ 1 := by
  let μ : PMF (Bool × Unit) := PMF.uniformOfFintype _
  let out (a b : Bool) : Protocol (Fin 2 → Bool) (Fin 2 → Unit) (Fin 2 → Bool) :=
    .output fun i => if i = 0 then a else b
  let p := Protocol.alice (· 0) (.alice (· 1) (out false false) (out false true))
    (.alice (· 1) (out true false) (out true true))
  have hr (x y) (i : Fin 2) : p.run x y i = x i := by
    fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> simp [p, out, h₀, h₁]
  have hp : p.SolvesCoordinates (fun _ => μ) (fun _ x _ z => z = x) 0 := by
    intro i
    simp [Protocol.distributionalError, PMF.errorProb, hr]
  let y : Fin 2 → Unit := fun _ => ()
  have hpCost : p.reachedCostOn Set.univ = 2 :=
    le_antisymm (p.reachedCostOn_le_depth _) (p.runBitCount_le_reachedCostOn
      (x := fun _ => false) (y := y) (Set.mem_univ _))
  obtain ⟨τ, herr, hcost, hinfo, hbound⟩ :=
    hp.exists_mixedProtocol_le_average_with_reachedCost_eq (by decide)
  rw [hpCost, ENat.toENNReal_ofNat, Nat.cast_ofNat,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top] at hbound
  exact ⟨τ, herr, hcost.trans hpCost, hinfo.trans hbound⟩

private example :
    let μ : PMF (Bool × Unit) := PMF.pure (false, ())
    let out : Protocol (Fin 2 → Bool) (Fin 2 → Unit) (Fin 2 → Unit) := .output fun _ => ()
    let p := Protocol.alice (· 0) (.alice (· 1) out out)
      (.alice (· 1) out (.alice (fun _ => false) out out))
    let replay (i : Fin 2) : Protocol Bool Unit Unit :=
      (p.comap (fun x j => if j = i then x else false) (fun _ _ => ())).map (· i)
    p.reachedCostOn Set.univ = 3 ∧
      (∀ i, (replay i).reachedCostOn Set.univ = 2 ∧
        (Protocol.aliceSend 1 (fun _ _ => false) fun _ => replay i).reachedCostOn Set.univ = 3) ∧
      ∃ τ : MixedProtocol Bool Unit Unit,
        τ.distributionalError μ (fun _ _ _ => True) ≤ 0 ∧ τ.reachedCost = 3 := by
  intro μ out p replay
  have hpCost : p.reachedCostOn Set.univ = 3 :=
    le_antisymm (p.reachedCostOn_le_depth _)
      (p.runBitCount_le_reachedCostOn (x := fun _ => true) (y := fun _ => ()) (Set.mem_univ _))
  refine ⟨hpCost, ?_, ?_⟩
  · intro i
    have hcount (x : Bool) : (replay i).runBitCount x () = 2 := by
      fin_cases i <;> cases x <;> rfl
    have hcost : (replay i).reachedCostOn Set.univ = 2 := by
      refine le_antisymm (Protocol.reachedCostOn_le_iff.mpr fun x y _ => ?_) ?_
      · cases y
        exact (hcount x).le
      · simpa only [hcount, Nat.cast_ofNat] using (replay i).runBitCount_le_reachedCostOn
          (x := false) (y := ()) (Set.mem_univ _)
    exact ⟨hcost, by
      rw [Protocol.reachedCostOn_aliceSend_const _ _ _ Set.univ_nonempty, hcost]
      decide⟩
  · have hp : p.SolvesCoordinates (fun _ => μ) (fun _ _ _ _ => True) 0 := by
      intro i
      simp [Protocol.distributionalError, PMF.errorProb]
    obtain ⟨τ, herr, hcost, _, _⟩ :=
      hp.exists_mixedProtocol_le_average_with_reachedCost_eq (by decide)
    exact ⟨τ, herr, hcost.trans hpCost⟩

private example :
    let extra : Protocol (Bool × Fin 2) (Unit × Fin 1) Unit :=
      .alice (fun _ => false) (.output ()) (.output ())
    let P : FinitePrivateProtocol Bool Unit Unit :=
      { aliceCoins := 2, bobCoins := 1, rhoA := PMF.pure 0, rhoB := PMF.pure 0
        proto := .alice (fun x => x.1 || x.2 != 0) (.output ())
          (.alice (fun x => x.2 != 0) (.output ()) extra) }
    MixedProtocol.reachedCost (PMF.pure P) = 2 ∧
      P.proto.reachedCostOn (P.inputLaw (PMF.pure (false, ()))).support = 1 ∧
      P.proto.runBitCount (false, 1) ((), 0) = 3 := by
  intro extra P
  have hcost : MixedProtocol.reachedCost (PMF.pure P) =
      P.proto.reachedCostOn {uv | uv.1.2 = 0 ∧ uv.2.2 = 0} := by
    rw [MixedProtocol.reachedCost, PMF.support_pure, _root_.iSup_singleton]
    simp only [P, PMF.support_pure, Set.mem_singleton_iff]
  have hs : (P.inputLaw (PMF.pure (false, ()))).support = {((false, 0), ((), 0))} := by
    simp [FinitePrivateProtocol.inputLaw, P]
  rw [hcost, hs]
  refine ⟨le_antisymm ?_ ?_, ?_, rfl⟩
  · apply Protocol.reachedCostOn_le_iff.mpr
    rintro ⟨x, i⟩ ⟨y, j⟩ ⟨rfl, rfl⟩
    cases x <;> cases y <;> decide
  · exact P.proto.runBitCount_le_reachedCostOn (x := (true, 0)) (y := ((), 0)) ⟨rfl, rfl⟩
  · refine le_antisymm (Protocol.reachedCostOn_le_iff.mpr fun x y h => ?_) ?_
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp h)
      exact le_rfl
    · exact P.proto.runBitCount_le_reachedCostOn (x := (false, 0)) (y := ((), 0))
        (Set.mem_singleton_self _)

private example :
    let μ := PMF.uniformOfFintype (Bool × Unit)
    let p : Protocol (Fin 2 → Bool) (Fin 2 → Unit) (Fin 2 → Bool) := .output fun _ => false
    p.SolvesCoordinates (fun _ => μ) (fun _ x _ z => z = x) (1 / 2) ∧
      p.distributionalError (piProd fun _ => μ) (SimulRel (fun x _ z => z = x) 2) = 3 / 4 := by
  intro μ p
  let ν := piProd (fun _ : Fin 2 => μ)
  have hm (b : Bool) : (μ (b, ())).toReal = 1 / 2 := by
    norm_num [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_prod]
  constructor
  · intro i
    change (ν.toOuterMeasure {xy | false ≠ xy.1 i}).toReal ≤ _
    have hs : (fun xy : (Fin 2 → Bool) × (Fin 2 → Unit) => (xy.1 i, xy.2 i)) ⁻¹'
        ({(true, ())} : Set (Bool × Unit)) = {xy | false ≠ xy.1 i} := by
      ext xy
      cases h : xy.1 i <;> simp [h]
    rw [← hs, ← PMF.toOuterMeasure_map_apply, piProd_map_coord, PMF.toOuterMeasure_apply_singleton]
    exact (hm true).le
  · let z : (Fin 2 → Bool) × (Fin 2 → Unit) := (fun _ => false, fun _ => ())
    change (ν.toOuterMeasure ({xy | ∀ i, false = xy.1 i}ᶜ)).toReal = _
    have hs : {xy | ∀ i, false = xy.1 i} = {z} := by
      ext xy
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => Prod.ext (funext fun i => (h i).symm)
        (funext fun _ => Subsingleton.elim _ _), fun h => h ▸ fun _ => rfl⟩
    have hmass : (ν z).toReal = 1 / 4 := by
      rw [show ν z = ∏ _i : Fin 2, μ (false, ()) from piProd_apply _ _ _,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, hm]
      norm_num
    rw [hs]
    have hc := toOuterMeasure_toReal_add_compl ν ({z} : Set _)
    rw [PMF.toOuterMeasure_apply_singleton, hmass] at hc
    linarith

/-- **Indexed internal information-cost direct sum** for simultaneous worst-case error:
for any `k`-tuple of relations `R i`, input domains `A i × B i`, and independent per-coordinate
(possibly internally correlated) distributions `μ i` supported on `A i × B i`, the sum of single-
coordinate mixed internal information complexities is bounded above by the mixed internal
information complexity of solving all `k` relations simultaneously on `piProd μ`.
The proof uses the prefix/suffix embedding of [BravermanRao2011], Theorem 3.17 (pp. 9–10).
Here the error requirement is worst-case, unlike the related distributional benchmark in
Theorem 3.15 (p. 9). This inequality does not track reached communication. -/
theorem sum_mixedInfoComplexity_le_piProd [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : Fin k → X → Y → Z → Prop) (A : Fin k → Set X) (B : Fin k → Set Y)
    (μ : Fin k → PMF (X × Y))
    (hμ : ∀ j, ∀ q ∈ (μ j).support, q.1 ∈ A j ∧ q.2 ∈ B j) :
    ∑ i : Fin k, MixedProtocol.infoComplexity ε (R i) (A i) (B i) (μ i) ≤
      MixedProtocol.infoComplexity ε
        (fun (x : Fin k → X) (y : Fin k → Y) (z : Fin k → Z) => ∀ i, R i (x i) (y i) (z i))
        {x | ∀ i, x i ∈ A i} {y | ∀ i, y i ∈ B i} (piProd μ) :=
  MixedProtocol.le_infoComplexity_iff.mpr fun π hπ =>
    (Finset.sum_le_sum fun i _ =>
      MixedProtocol.infoComplexity_le_internalInfoCost (solves_embedMixed hπ μ hμ i) (μ i)).trans
      (sum_internalInfoCost_embedMixed_le π μ)

/-- **Internal information-cost direct sum** for simultaneous worst-case error on `A × B`:
for any joint input distribution `μ : PMF (X × Y)` supported on `A × B` (with arbitrary correlation
between `X` and `Y`), solving `k` independent simultaneous instances `SimulRel R k` has mixed
internal information complexity at least `k` times that of a single instance of `R`.
This specializes `sum_mixedInfoComplexity_le_piProd` and does not track reached communication. -/
theorem directSum_mixedInfoComplexity [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ A ∧ q.2 ∈ B) :
    (k : ℝ≥0∞) * MixedProtocol.infoComplexity ε R A B μ ≤
      MixedProtocol.infoComplexity ε (SimulRel R k)
        {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} (piProd fun _ => μ) := by
  unfold SimulRel
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_mixedInfoComplexity_le_piProd ε (fun _ : Fin k => R) (fun _ => A) (fun _ => B)
      (fun _ => μ) (fun _ => hμ)

/-- **Communication Direct-Sum Corollary (`k * IC^{mix}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k)`):**
solving `k` simultaneous instances of `R` with worst-case error `≤ ε` requires public-coin
structural depth at least `k` times the mixed internal information complexity of `R` under any `μ`
supported on `A × B`. The related bound in [BravermanRao2011], Theorem 3.15 (p. 9), instead uses
distributional error and a deterministic communication benchmark. -/
theorem mul_mixedInfoComplexity_le_ecomplexity_simul [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ A ∧ q.2 ∈ B) :
    (k : ℝ≥0∞) * MixedProtocol.infoComplexity ε R A B μ ≤
      PublicCoin.ecomplexity ε (SimulRel R k) {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} :=
  (directSum_mixedInfoComplexity ε R A B μ hμ).trans
    (MixedProtocol.infoComplexity_le_ecomplexity ε (SimulRel R k)
      {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} (piProd fun _ => μ))

/-- **External Information-Cost Direct Sum on Independent Inputs (`mutualInfo μ = 0`):**
on any independent input distribution supported on `A × B`, external and internal mixed information
complexities agree [Braverman and Rao, Section 2 (p. 2)][BravermanRao2011], so
`k * IC^{mix, ext}_{μ, ε}(R) ≤ CC^{pub}_ε(R^k)`. -/
theorem MixedProtocol.directSum_externalInfoComplexity [Finite X] [Finite Y] {k : ℕ}
    (ε : ℝ) (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) (μ : PMF (X × Y))
    (hμ : ∀ q ∈ μ.support, q.1 ∈ A ∧ q.2 ∈ B) (hind : mutualInfo μ = 0) :
    (k : ℝ≥0∞) * MixedProtocol.externalInfoComplexity ε R A B μ ≤
      PublicCoin.ecomplexity ε (SimulRel R k) {x | ∀ i, x i ∈ A} {y | ∀ i, y i ∈ B} :=
  MixedProtocol.externalInfoComplexity_eq_infoComplexity ε R A B μ hind ▸
    mul_mixedInfoComplexity_le_ecomplexity_simul ε R A B μ hμ

end DirectSum

end Cslib.Communication
