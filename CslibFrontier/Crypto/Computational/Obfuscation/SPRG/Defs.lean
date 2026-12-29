/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.LWE.PrimeModulus
public import CslibFrontier.Crypto.Computational.SubExp.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Foundations.Data.MvPolynomial.WeightedDegrees

/-!
# Structured-seed PRGs (`sPRG`) and perturbation-resilient generators (`DeltaRG`)

Freezes Day-1 interfaces for `sPRG` (`SPRGScheme`, JLS21 Definitions 3.1-3.3, p. 7) and `DeltaRG`
(`DeltaRGScheme`, JLS21 Definitions 5.1-5.3, pp. 23-24) over prime fields `ZMod (prime κ)`. Both
interfaces separate the reusable function index `I` from the jointly sampled short public/private
seed pair `(P, S)`, parameterize dimensions by runtime `(κ, n)` (and `(κ, n, B)` for `DeltaRG`),
bound combined seed length `|P| + |S|`, enforce genuine polynomial output stretch in `n`, and
bundle a polynomial-time sparse polynomial generator `genPoly` realizing `(arith-NC^0, deg 2)`.

## Main definitions

* `Cslib.Crypto.Obfuscation.SPRG.HasPolyStretch`, `HasLinearSeedLen`, `HasDeltaLinearSeedLen`:
  genuine uniform polynomial output stretch `τ > 1` in `n` and combined seed-length bounds.
* `Cslib.Crypto.Obfuscation.SPRG.HasBidegree`, `SparseTerm`, `sparsePolyToMvPoly`,
  `HasArithNC0Deg2`: bidegree bounds (via `MvPolynomial.weightedTotalDegree`) and efficiently
  generated `(arith-NC^0, deg 2)` sparse polynomial representations over `ZMod p`.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGParam`, `DeltaRGParam`, `SeedPair`, `ParamIndex`,
  `SparsePolyList`, `ParamSeedPair`, `EvalInput`, `ParamOutput`, `IndexSeedOutput`, `boolToZMod`:
  structured runtime parameter, seed, polynomial, and `(I, P, y)` view records with framed binary
  encodings.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGScheme`, `Cslib.Crypto.Obfuscation.SPRG.DeltaRGScheme`:
  `sPRG` and `DeltaRG` syntax, `IsPPT`, bounded outputs, distributions, concrete and sub-exponential
  pseudorandomness and perturbation resilience.

## Main results

* `Cslib.Crypto.Obfuscation.SPRG.HasPolyStretch.mono`, `HasBidegree.totalDegree_le`,
  `hasBidegree_sparsePolyToMvPoly`, `card_support_sparsePolyToMvPoly_le`,
  `HasArithNC0Deg2.bidegree`, `HasArithNC0Deg2.support_card_le`: stretch, bidegree, and
  sparse-polynomial closure lemmas.
* `Cslib.Crypto.Obfuscation.SPRG.SPRGScheme.IsPseudorandom.mono`,
  `SPRGScheme.IsSubExpPseudorandomWithError.mono`,
  `SPRGScheme.IsSubExpPseudorandom.toSubExpWithError_const`: `sPRG` monotonicity and specialization.
* `Cslib.Crypto.Obfuscation.SPRG.DeltaRGScheme.HasBoundedOutputs.mono`,
  `DeltaRGScheme.perturbedDist_zero`, `DeltaRGScheme.IsPerturbationResilient.mono`,
  `DeltaRGScheme.IsPerturbationResilient.two_perturbations`,
  `DeltaRGScheme.IsSubExpPerturbationResilient.mono`: monotonicity and two-perturbation security.

## References

* A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded Assumptions*,
  STOC 2021 (arXiv:2008.09317v1), Definitions 3.1-3.3 (p. 7) and 5.1-5.3 (pp. 23-24).
-/

public section

namespace Cslib.Crypto.Obfuscation.SPRG

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal BigOperators Pointwise

/-! ### Polynomial stretch and combined seed-length bounds -/

/-- Genuine uniform polynomial output stretch `τ = num / den > 1` in the runtime seed-length
parameter `n`: there exist `0 < den < num` and `N₀` such that `n ^ num ≤ outLen i n ^ den` for
every auxiliary index `i` and every `n ≥ N₀` (ruling out constant `1 → 1` schedules). -/
@[expose] def HasPolyStretch {ι : Type*} (outLen : ι → ℕ → ℕ) : Prop :=
  ∃ num den N₀ : ℕ, 0 < den ∧ den < num ∧ ∀ i n, N₀ ≤ n → n ^ num ≤ outLen i n ^ den

/-- Enlarging `outLen` preserves genuine polynomial stretch. -/
theorem HasPolyStretch.mono {ι : Type*} {out₁ out₂ : ι → ℕ → ℕ} (h : HasPolyStretch out₁)
    (hOut : ∀ i n, out₁ i n ≤ out₂ i n) : HasPolyStretch out₂ := by
  obtain ⟨num, den, N₀, hden, hlt, hbound⟩ := h
  exact ⟨num, den, N₀, hden, hlt, fun i n hn =>
    (hbound i n hn).trans (Nat.pow_le_pow_left (hOut i n) den)⟩

/-- Combined seed-length bound for `sPRG` (JLS21, Definition 3.1, p. 7):
`|P| + |S| ≤ p κ * (n + 1)` for a polynomially bounded `p`. -/
@[expose] def HasLinearSeedLen (pubLen privLen : ℕ → ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ κ n, pubLen κ n + privLen κ n ≤ p κ * (n + 1)

/-- Combined seed-length bound for `DeltaRG` (JLS21, Definition 5.1, p. 23: `n · poly(λ, log B)`):
`|P| + |S| ≤ p (κ + Nat.log 2 (B + 1)) * (n + 1)` for a polynomially bounded `p`. -/
@[expose] def HasDeltaLinearSeedLen (pubLen privLen : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ κ n B, pubLen κ n B + privLen κ n B ≤ p (κ + Nat.log 2 (B + 1)) * (n + 1)

/-! ### `(arith-NC^0, deg 2)` bidegree polynomials and sparse descriptors -/

/-- `P` has bidegree `(dPub, dPriv)` when its weighted total degree in the public (`Sum.inl`)
variables is at most `dPub` and its weighted total degree in the private (`Sum.inr`) variables is
at most `dPriv`. -/
@[expose] def HasBidegree {R : Type*} [CommSemiring R] {nPub nPriv : ℕ}
    (P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R) (dPub dPriv : ℕ) : Prop :=
  P.weightedTotalDegree (Sum.elim (fun _ => 1) (fun _ => 0)) ≤ dPub ∧
    P.weightedTotalDegree (Sum.elim (fun _ => 0) (fun _ => 1)) ≤ dPriv

/-- Every polynomial of bidegree `(dPub, dPriv)` has total degree at most `dPub + dPriv`. -/
theorem HasBidegree.totalDegree_le {R : Type*} [CommSemiring R] {nPub nPriv : ℕ}
    {P : MvPolynomial (Fin nPub ⊕ Fin nPriv) R} {dPub dPriv : ℕ}
    (h : HasBidegree P dPub dPriv) : P.totalDegree ≤ dPub + dPriv := by
  refine Finset.sup_le fun μ hμ => ?_
  have hsum : μ.sum (fun _ k => k) =
      Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) μ +
      Finsupp.weight (Sum.elim (fun _ => 0) (fun _ => 1)) μ := by
    simp only [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by cases v <;> simp
  rw [hsum]
  exact Nat.add_le_add ((MvPolynomial.le_weightedTotalDegree _ hμ).trans h.1)
    ((MvPolynomial.le_weightedTotalDegree _ hμ).trans h.2)

/-- One explicit sparse monomial term `coeff * ∏ i ∈ pubVars, X_i * ∏ j ∈ privVars, Y_j` over
`ZMod p`. -/
structure SparseTerm (p : ℕ) where
  /-- Field coefficient in `ZMod p`. -/
  coeff : ZMod p
  /-- Public variable indices (with multiplicity). -/
  pubVars : List ℕ
  /-- Private variable indices (with multiplicity). -/
  privVars : List ℕ

/-- Framed binary encoding of `SparseTerm p`. -/
enc_structure encSparseTerm (p : ℕ) : SparseTerm p where
  coeff : (PrimeLWE.encZMod p), pubVars : (encList encNat), privVars : (encList encNat)

/-- Interpret a `SparseTerm p` as an `MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p)`. -/
@[expose] noncomputable def SparseTerm.toMvPoly {p : ℕ} (nPub nPriv : ℕ) (t : SparseTerm p) :
    MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p) :=
  MvPolynomial.C t.coeff *
    (t.pubVars.map fun i => if h : i < nPub then MvPolynomial.X (.inl ⟨i, h⟩) else 1).prod *
    (t.privVars.map fun j => if h : j < nPriv then MvPolynomial.X (.inr ⟨j, h⟩) else 1).prod

/-- Interpret a list of sparse terms as an `MvPolynomial` by summing terms. -/
@[expose] noncomputable def sparsePolyToMvPoly {p : ℕ} (nPub nPriv : ℕ)
    (terms : List (SparseTerm p)) : MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p) :=
  (terms.map (SparseTerm.toMvPoly nPub nPriv)).sum

/-- `sparsePolyToMvPoly` of the empty term list is `0`. -/
@[simp, scoped grind =] theorem sparsePolyToMvPoly_nil {p : ℕ} (nPub nPriv : ℕ) :
    sparsePolyToMvPoly (p := p) nPub nPriv [] = 0 := rfl

private theorem weightedTotalDegree_varList_prod_le {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) {n b : ℕ} (embed : Fin n → σ) (hw : ∀ i, w (embed i) ≤ b) (vs : List ℕ) :
    (vs.map fun i => if hi : i < n then MvPolynomial.X (embed ⟨i, hi⟩)
      else (1 : MvPolynomial σ R)).prod.weightedTotalDegree w ≤ vs.length * b := by
  induction vs with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← MvPolynomial.C_1,
      Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_C]
    exact Nat.zero_le _
  | cons i vs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_mul_le w ?_ ih
    split_ifs with hi
    · exact Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_X_le w _ (hw ⟨i, hi⟩)
    · rw [← MvPolynomial.C_1, Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_C]
      exact Nat.zero_le _

/-- A sparse polynomial whose terms have at most `dPub` public and `dPriv` private variable factors
has bidegree `(dPub, dPriv)`. -/
theorem hasBidegree_sparsePolyToMvPoly {p nPub nPriv dPub dPriv : ℕ}
    {terms : List (SparseTerm p)}
    (h : ∀ t ∈ terms, t.pubVars.length ≤ dPub ∧ t.privVars.length ≤ dPriv) :
    HasBidegree (sparsePolyToMvPoly nPub nPriv terms) dPub dPriv := by
  have hweight (w : Fin nPub ⊕ Fin nPriv → ℕ) {bPub bPriv : ℕ}
      (hwPub : ∀ i, w (.inl i) ≤ bPub) (hwPriv : ∀ j, w (.inr j) ≤ bPriv) :
      (sparsePolyToMvPoly nPub nPriv terms).weightedTotalDegree w ≤
        dPub * bPub + dPriv * bPriv := by
    induction terms with
    | nil => simp [sparsePolyToMvPoly, MvPolynomial.weightedTotalDegree_zero]
    | cons t ts ih =>
      simp only [sparsePolyToMvPoly, List.map_cons, List.sum_cons]
      have ht := h t List.mem_cons_self
      have hterm : (t.toMvPoly nPub nPriv).weightedTotalDegree w ≤
          dPub * bPub + dPriv * bPriv := by
        have h1 := Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_mul_le w
          (Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_mul_le w
            (le_of_eq (Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_C w t.coeff))
            (weightedTotalDegree_varList_prod_le (R := ZMod p) w Sum.inl hwPub t.pubVars))
          (weightedTotalDegree_varList_prod_le (R := ZMod p) w Sum.inr hwPriv t.privVars)
        exact h1.trans (by
          rw [zero_add]
          exact Nat.add_le_add (Nat.mul_le_mul_right bPub ht.1)
            (Nat.mul_le_mul_right bPriv ht.2))
      exact Cslib.ForMathlib.MvPolynomial.weightedTotalDegree_add_le w hterm
        (ih fun s hs => h s (List.mem_cons_of_mem t hs))
  refine ⟨?_, ?_⟩
  · simpa using hweight (Sum.elim (fun _ => 1) (fun _ => 0)) (bPub := 1) (bPriv := 0)
      (fun _ => le_rfl) (fun _ => le_rfl)
  · simpa using hweight (Sum.elim (fun _ => 0) (fun _ => 1)) (bPub := 0) (bPriv := 1)
      (fun _ => le_rfl) (fun _ => le_rfl)

/-- The support cardinality of `sparsePolyToMvPoly nPub nPriv terms` is at most `terms.length`. -/
theorem card_support_sparsePolyToMvPoly_le {p nPub nPriv : ℕ} (terms : List (SparseTerm p)) :
    (sparsePolyToMvPoly nPub nPriv terms).support.card ≤ terms.length := by
  classical
  have hprod : ∀ ps : List (MvPolynomial (Fin nPub ⊕ Fin nPriv) (ZMod p)),
      (∀ P ∈ ps, ∃ μ c, P = MvPolynomial.monomial μ c) →
      ∃ μ c, ps.prod = MvPolynomial.monomial μ c := fun ps => by
    induction ps with
    | nil => exact fun _ => ⟨0, 1, by simp [MvPolynomial.monomial_zero']⟩
    | cons P ps ih =>
      intro h
      obtain ⟨μ₁, c₁, h1⟩ := h P List.mem_cons_self
      obtain ⟨μ₂, c₂, h2⟩ := ih fun Q hQ => h Q (List.mem_cons_of_mem P hQ)
      exact ⟨μ₁ + μ₂, c₁ * c₂,
        by rw [List.prod_cons, h1, h2, MvPolynomial.monomial_mul_monomial]⟩
  have hvar (v : Fin nPub ⊕ Fin nPriv) :
      ∃ μ c, (MvPolynomial.X v : MvPolynomial _ (ZMod p)) = MvPolynomial.monomial μ c :=
    ⟨Finsupp.single v 1, 1, rfl⟩
  induction terms with
  | nil => simp [sparsePolyToMvPoly]
  | cons t ts ih =>
    have hsum : sparsePolyToMvPoly nPub nPriv (t :: ts) =
        t.toMvPoly nPub nPriv + sparsePolyToMvPoly nPub nPriv ts := rfl
    rw [hsum, List.length_cons]
    obtain ⟨μ₁, c₁, h1⟩ := hprod (t.pubVars.map fun i =>
        if h : i < nPub then MvPolynomial.X (.inl ⟨i, h⟩) else 1) fun Q hQ => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hQ
      split_ifs with hi
      · exact hvar (.inl ⟨i, hi⟩)
      · exact ⟨0, 1, by simp [MvPolynomial.monomial_zero']⟩
    obtain ⟨μ₂, c₂, h2⟩ := hprod (t.privVars.map fun j =>
        if h : j < nPriv then MvPolynomial.X (.inr ⟨j, h⟩) else 1) fun Q hQ => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hQ
      split_ifs with hj
      · exact hvar (.inr ⟨j, hj⟩)
      · exact ⟨0, 1, by simp [MvPolynomial.monomial_zero']⟩
    have ht1 : (t.toMvPoly nPub nPriv).support.card ≤ 1 := by
      rw [SparseTerm.toMvPoly, h1, h2, ← MvPolynomial.monomial_zero',
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
      exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    exact ((Finset.card_le_card MvPolynomial.support_add).trans (Finset.card_union_le _ _)).trans
      (Nat.add_comm 1 _ ▸ Nat.add_le_add ht1 ih)

/-! ### Structured runtime parameter, index, seed, and `(I, P, y)` view records -/

/-- Runtime parameter record `(κ, n)` for `SPRGScheme` (`IdSamp(1^κ, 1^n)`). -/
structure SPRGParam where
  /-- Security parameter `κ` (unary). -/
  secParam : ℕ
  /-- Seed-length parameter `n` (unary). -/
  seedParam : ℕ

/-- Framed binary encoding of `SPRGParam`. -/
enc_structure encSPRGParam : SPRGParam where
  secParam : encUnary, seedParam : encUnary

/-- Runtime parameter record `(κ, n, B)` for `DeltaRGScheme` (`SetupPoly(1^κ, 1^n, 1^B)`). -/
structure DeltaRGParam where
  /-- Security parameter `κ` (unary). -/
  secParam : ℕ
  /-- Seed-length parameter `n` (unary). -/
  seedParam : ℕ
  /-- Perturbation magnitude bound `B` (unary). -/
  pertBound : ℕ

/-- Framed binary encoding of `DeltaRGParam`. -/
enc_structure encDeltaRGParam : DeltaRGParam where
  secParam : encUnary, seedParam : encUnary, pertBound : encUnary

/-- Joint public/private seed pair `(P, S)` output by `SdSamp(I)` or `SetupSeed(I)`. -/
structure SeedPair (nPub nPriv p : ℕ) where
  /-- Short public seed vector `P ∈ (ZMod p)^{nPub}`. -/
  pubSeed : Fin nPub → ZMod p
  /-- Short private seed vector `S ∈ (ZMod p)^{nPriv}`. -/
  privSeed : Fin nPriv → ZMod p

/-- Framed binary encoding of `SeedPair`. -/
enc_structure encSeedPair (nPub : ℕ) (nPriv : ℕ) (p : ℕ) : SeedPair nPub nPriv p where
  pubSeed : (PrimeLWE.encZModVec nPub p), privSeed : (PrimeLWE.encZModVec nPriv p)

/-- Parameter-indexed function index record `(param, I)`. -/
structure ParamIndex (Param : Type) (Index : Param → Type) where
  /-- Runtime parameters. -/
  param : Param
  /-- Function index `I` sampled by `IdSamp` or `SetupPoly`. -/
  index : Index param

/-- Framed binary encoding of `ParamIndex`. -/
enc_structure encParamIndex (Param : Type) (encParam : Param ↪ List Bool)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool) :
    ParamIndex Param Index where
  param : encParam,
  index : (encIndex param) using (encIndex param).injective

/-- Parameter-indexed sparse polynomial list `(param, Q_I)` emitted by `genPoly`. -/
structure SparsePolyList (Param : Type) (prime : Param → ℕ) where
  /-- Runtime parameters fixing `prime param`. -/
  param : Param
  /-- One list of sparse terms per output coordinate. -/
  polys : List (List (SparseTerm (prime param)))

/-- Framed binary encoding of `SparsePolyList`. -/
enc_structure encSparsePolyList (Param : Type) (encParam : Param ↪ List Bool)
    (prime : Param → ℕ) : SparsePolyList Param prime where
  param : encParam,
  polys : (encList (encList (encSparseTerm (prime param))))
    using (encList (encList (encSparseTerm (prime param)))).injective

/-- Parameter-indexed joint seed pair `(param, (P, S))`. -/
structure ParamSeedPair (Param : Type) (pubLen privLen prime : Param → ℕ) where
  /-- Runtime parameters. -/
  param : Param
  /-- Joint public/private seed pair `(P, S)`. -/
  seeds : SeedPair (pubLen param) (privLen param) (prime param)

/-- Framed binary encoding of `ParamSeedPair`. -/
enc_structure encParamSeedPair (Param : Type) (encParam : Param ↪ List Bool)
    (pubLen : Param → ℕ) (privLen : Param → ℕ) (prime : Param → ℕ) :
    ParamSeedPair Param pubLen privLen prime where
  param : encParam,
  seeds : (encSeedPair (pubLen param) (privLen param) (prime param))
    using (encSeedPair (pubLen param) (privLen param) (prime param)).injective

/-- Structured input to `Eval(param, I, (P, S))`. -/
structure EvalInput (Param : Type) (pubLen privLen prime : Param → ℕ) (Index : Param → Type) where
  /-- Runtime parameters. -/
  param : Param
  /-- Function index `I`. -/
  index : Index param
  /-- Joint public/private seed pair `(P, S)`. -/
  seeds : SeedPair (pubLen param) (privLen param) (prime param)

/-- Framed binary encoding of `EvalInput`. -/
enc_structure encEvalInput (Param : Type) (encParam : Param ↪ List Bool)
    (pubLen : Param → ℕ) (privLen : Param → ℕ) (prime : Param → ℕ)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool) :
    EvalInput Param pubLen privLen prime Index where
  param : encParam,
  index : (encIndex param) using (encIndex param).injective,
  seeds : (encSeedPair (pubLen param) (privLen param) (prime param))
    using (encSeedPair (pubLen param) (privLen param) (prime param)).injective

/-- Parameter-indexed output vector `(param, y)` over `ZMod (prime param)`. -/
structure ParamOutput (Param : Type) (outLen prime : Param → ℕ) where
  /-- Runtime parameters. -/
  param : Param
  /-- Output vector `y ∈ (ZMod (prime param))^{outLen param}`. -/
  output : Fin (outLen param) → ZMod (prime param)

/-- Framed binary encoding of `ParamOutput`. -/
enc_structure encParamOutput (Param : Type) (encParam : Param ↪ List Bool)
    (outLen : Param → ℕ) (prime : Param → ℕ) : ParamOutput Param outLen prime where
  param : encParam,
  output : (PrimeLWE.encZModVec (outLen param) (prime param))
    using (PrimeLWE.encZModVec (outLen param) (prime param)).injective

/-- Distinguisher view `(I, P, y)` exposing function index `I`, public seed `P`, and output `y`
(JLS21, Definitions 3.2 and 5.2, pp. 7, 23). -/
structure IndexSeedOutput (Index : Type) (nPub m p : ℕ) where
  /-- Function index `I`. -/
  index : Index
  /-- Public seed vector `P ∈ (ZMod p)^{nPub}`. -/
  pubSeed : Fin nPub → ZMod p
  /-- Output vector `y ∈ (ZMod p)^m`. -/
  output : Fin m → ZMod p

/-- Framed binary encoding of `IndexSeedOutput`. -/
enc_structure encIndexSeedOutput (Index : Type) (encIndex : Index ↪ List Bool)
    (nPub : ℕ) (m : ℕ) (p : ℕ) : IndexSeedOutput Index nPub m p where
  index : encIndex,
  pubSeed : (PrimeLWE.encZModVec nPub p),
  output : (PrimeLWE.encZModVec m p)

/-- Embed a Boolean value into `ZMod p` as `0` (`false`) or `1` (`true`). -/
@[expose] def boolToZMod (p : ℕ) (b : Bool) : ZMod p := if b then 1 else 0

/-- `boolToZMod p false = 0`. -/
@[simp, scoped grind =] theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl

/-- `boolToZMod p true = 1`. -/
@[simp, scoped grind =] theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

/-- `(arith-NC^0, deg 2)` certificate for an index-parameterized evaluator `eval` over
`ZMod (prime p)` (JLS21, Definition 3.3, p. 7): constant public degree `pubDeg`, private degree
at most `2`, and a deterministic polynomial-time compiler `genPoly` generating the explicit sparse
polynomial tuple `Q_I` from `(p, I)`. -/
structure HasArithNC0Deg2 {Param : Type} (encParam : Param ↪ List Bool)
    (prime pubLen privLen outLen : Param → ℕ)
    (Index : Param → Type) (encIndex : ∀ p, Index p ↪ List Bool)
    (eval : (p : Param) → Index p → (Fin (pubLen p) → ZMod (prime p)) →
      (Fin (privLen p) → ZMod (prime p)) → (Fin (outLen p) → ZMod (prime p))) where
  /-- Constant degree bound in the public seed `P`. -/
  pubDeg : ℕ
  /-- Deterministic polynomial-time generator emitting `Q_I` as sparse term lists. -/
  genPoly : (p : Param) → Index p → List (List (SparseTerm (prime p)))
  /-- `genPoly` is computable in deterministic polynomial time from `(p, I)`. -/
  genPoly_poly : ComputableInPolyTime
    (fun x : ParamIndex Param Index =>
      (⟨x.param, genPoly x.param x.index⟩ : SparsePolyList Param prime))
    (encParamIndex Param encParam Index encIndex)
    (encSparsePolyList Param encParam prime)
  /-- `genPoly p I` emits exactly `outLen p` coordinate polynomials. -/
  genPoly_length : ∀ p I, (genPoly p I).length = outLen p
  /-- Every emitted term uses in-range variable indices and bidegree at most `(pubDeg, 2)`. -/
  terms_valid : ∀ p I, ∀ q ∈ genPoly p I, ∀ t ∈ q,
    (∀ i ∈ t.pubVars, i < pubLen p) ∧ (∀ j ∈ t.privVars, j < privLen p) ∧
    t.pubVars.length ≤ pubDeg ∧ t.privVars.length ≤ 2
  /-- Evaluating the emitted sparse polynomials matches `eval` on every `(I, P, S)`. -/
  eval_eq_poly : ∀ p I pub priv (j : Fin (outLen p)),
    eval p I pub priv j =
      MvPolynomial.eval (Sum.elim pub priv)
        (sparsePolyToMvPoly (pubLen p) (privLen p) ((genPoly p I).getD j.val []))

namespace HasArithNC0Deg2
variable {Param : Type} {encParam : Param ↪ List Bool} {prime pubLen privLen outLen : Param → ℕ}
variable {Index : Param → Type} {encIndex : ∀ p, Index p ↪ List Bool}
variable {eval : (p : Param) → Index p → (Fin (pubLen p) → ZMod (prime p)) →
  (Fin (privLen p) → ZMod (prime p)) → (Fin (outLen p) → ZMod (prime p))}

/-- The multivariate polynomial `Q_{I, j}` generated for output coordinate `j`. -/
@[expose] noncomputable def poly (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen
    Index encIndex eval) (p : Param) (I : Index p) (j : Fin (outLen p)) :
    MvPolynomial (Fin (pubLen p) ⊕ Fin (privLen p)) (ZMod (prime p)) :=
  sparsePolyToMvPoly (pubLen p) (privLen p) ((h.genPoly p I).getD j.val [])

/-- Every coordinate polynomial `h.poly p I j` has bidegree at most `(h.pubDeg, 2)`. -/
theorem bidegree (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen Index encIndex eval)
    (p : Param) (I : Index p) (j : Fin (outLen p)) :
    HasBidegree (h.poly p I j) h.pubDeg 2 := by
  have hj : j.val < (h.genPoly p I).length := (h.genPoly_length p I).symm ▸ j.isLt
  refine hasBidegree_sparsePolyToMvPoly fun t ht => ?_
  have hmem : (h.genPoly p I).getD j.val [] ∈ h.genPoly p I := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hv := h.terms_valid p I _ hmem t ht
  exact ⟨hv.2.2.1, hv.2.2.2⟩

/-- Support cardinality of `h.poly p I j` is bounded by the emitted sparse term list length. -/
theorem support_card_le (h : HasArithNC0Deg2 encParam prime pubLen privLen outLen
    Index encIndex eval) (p : Param) (I : Index p) (j : Fin (outLen p)) :
    (h.poly p I j).support.card ≤ ((h.genPoly p I).getD j.val []).length :=
  card_support_sparsePolyToMvPoly_le _
end HasArithNC0Deg2

private theorem pow_le_of_le_exp {d₁ d₂ m κ : ℕ} (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hm : m ^ d₂ ≤ κ) :
    m ^ d₁ ≤ κ := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact (Nat.zero_pow hd₁).symm ▸ Nat.zero_le κ
  · exact (Nat.pow_le_pow_right hpos hd).trans hm

/-! ### Structured-seed pseudorandom generator (`SPRGScheme`, JLS21 Defs 3.1-3.3, p. 7) -/

/-- **Structured-seed PRG (`sPRG`)** over `ZMod (prime κ)` (JLS21, Definitions 3.1-3.3, p. 7). -/
structure SPRGScheme where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ` for every `κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Type of function indices `I` sampled by `IdSamp(1^κ, 1^n)`. -/
  Index : ℕ → ℕ → Type
  /-- Injective bit-string encoding of function indices at `(κ, n)`. -/
  encIndex : (κ n : ℕ) → Index κ n ↪ List Bool
  /-- Public seed length `|P|` at `(κ, n)`. -/
  pubLen : ℕ → ℕ → ℕ
  /-- Private seed length `|S|` at `(κ, n)`. -/
  privLen : ℕ → ℕ → ℕ
  /-- Output length `m` at `(κ, n)`. -/
  outLen : ℕ → ℕ → ℕ
  /-- Function-index sampler `IdSamp(1^κ, 1^n)`. -/
  idSamp : (κ n : ℕ) → ProbComp (Index κ n)
  /-- Joint public/private seed sampler `SdSamp(1^κ, 1^n, I) → (P, S)`. -/
  sdSamp : (κ n : ℕ) → Index κ n → ProbComp (SeedPair (pubLen κ n) (privLen κ n) (prime κ))
  /-- Deterministic polynomial evaluator `Eval(1^κ, 1^n, I, P, S)`. -/
  eval : (κ n : ℕ) → Index κ n → (Fin (pubLen κ n) → ZMod (prime κ)) →
    (Fin (privLen κ n) → ZMod (prime κ)) → (Fin (outLen κ n) → ZMod (prime κ))
  /-- `(arith-NC^0, deg 2)` sparse polynomial representation efficiently generated from `I`. -/
  arithPoly : HasArithNC0Deg2 encSPRGParam
    (fun p => prime p.secParam) (fun p => pubLen p.secParam p.seedParam)
    (fun p => privLen p.secParam p.seedParam) (fun p => outLen p.secParam p.seedParam)
    (fun p => Index p.secParam p.seedParam) (fun p => encIndex p.secParam p.seedParam)
    (fun p => eval p.secParam p.seedParam)
  /-- Combined seed-length bound `|P| + |S| ≤ poly(κ) * (n + 1)`. -/
  seedLen_bound : HasLinearSeedLen pubLen privLen
  /-- Genuine uniform polynomial output stretch `τ > 1` in `n`. -/
  stretch : HasPolyStretch outLen

attribute [instance] SPRGScheme.prime_fact

namespace SPRGScheme
variable (S : SPRGScheme)

/-- Uniform strict-PPT efficiency of an `SPRGScheme`. -/
structure IsPPT : Prop where
  /-- `idSamp` is uniform strict PPT on `(1^κ, 1^n)`. -/
  idSamp_ppt : IsPPTOn encSPRGParam
    (encParamIndex SPRGParam encSPRGParam
      (fun p => S.Index p.secParam p.seedParam) (fun p => S.encIndex p.secParam p.seedParam))
    (fun p => (fun idx => (⟨p, idx⟩ : ParamIndex SPRGParam
      (fun q => S.Index q.secParam q.seedParam))) <$> S.idSamp p.secParam p.seedParam)
  /-- `sdSamp` is uniform strict PPT on `(1^κ, 1^n, I)`. -/
  sdSamp_ppt : IsPPTOn
    (encParamIndex SPRGParam encSPRGParam
      (fun p => S.Index p.secParam p.seedParam) (fun p => S.encIndex p.secParam p.seedParam))
    (encParamSeedPair SPRGParam encSPRGParam
      (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
      (fun p => S.prime p.secParam))
    (fun x => (fun sd => (⟨x.param, sd⟩ : ParamSeedPair SPRGParam
      (fun q => S.pubLen q.secParam q.seedParam) (fun q => S.privLen q.secParam q.seedParam)
      (fun q => S.prime q.secParam))) <$> S.sdSamp x.param.secParam x.param.seedParam x.index)
  /-- `eval` is deterministic polynomial time on `(1^κ, 1^n, I, (P, S))`. -/
  eval_poly : ComputableInPolyTime
    (fun x : EvalInput SPRGParam
        (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
        (fun p => S.prime p.secParam) (fun p => S.Index p.secParam p.seedParam) =>
      (⟨x.param, S.eval x.param.secParam x.param.seedParam x.index
        x.seeds.pubSeed x.seeds.privSeed⟩ :
        ParamOutput SPRGParam (fun p => S.outLen p.secParam p.seedParam)
          (fun p => S.prime p.secParam)))
    (encEvalInput SPRGParam encSPRGParam
      (fun p => S.pubLen p.secParam p.seedParam) (fun p => S.privLen p.secParam p.seedParam)
      (fun p => S.prime p.secParam) (fun p => S.Index p.secParam p.seedParam)
      (fun p => S.encIndex p.secParam p.seedParam))
    (encParamOutput SPRGParam encSPRGParam
      (fun p => S.outLen p.secParam p.seedParam) (fun p => S.prime p.secParam))

/-- Real `sPRG` word distribution at `(κ, n)`: encoded `(I, P, eval κ n I P S)`. -/
@[expose] noncomputable def realDist (κ n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← S.idSamp κ n
    let sd ← S.sdSamp κ n idx
    return (⟨idx, sd.pubSeed, S.eval κ n idx sd.pubSeed sd.privSeed⟩ :
      IndexSeedOutput (S.Index κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ))).map
    (encIndexSeedOutput _ (S.encIndex κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ))

/-- Ideal `sPRG` word distribution at `(κ, n)`: encoded `(I, P, r)` for marginal `(I, P)` and
uniform bits `r ∈ {0, 1}^m` embedded in `ZMod (prime κ)`. -/
@[expose] noncomputable def idealDist (κ n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← S.idSamp κ n
    let sd ← S.sdSamp κ n idx
    return (idx, sd.pubSeed)).bind fun p =>
    (PMF.uniformOfFintype (Cslib.BitString (S.outLen κ n))).map fun bits =>
      encIndexSeedOutput _ (S.encIndex κ n) (S.pubLen κ n) (S.outLen κ n) (S.prime κ)
        ⟨p.1, p.2, fun j => boolToZMod (S.prime κ) (bits j)⟩

/-- Concrete `(sizeBound, err)`-pseudorandomness of `S` at `(κ, n)` and width `w`. -/
@[expose] def IsPseudorandom (κ n w sizeBound : ℕ) (err : ℝ≥0) : Prop :=
  CircuitIndistinguishableAt w sizeBound err (S.realDist κ n) (S.idealDist κ n)

/-- Monotonicity of concrete `sPRG` pseudorandomness in `(sizeBound, err)`. -/
theorem IsPseudorandom.mono {S : SPRGScheme} {κ n w sizeBound₁ sizeBound₂ : ℕ} {err₁ err₂ : ℝ≥0}
    (h : S.IsPseudorandom κ n w sizeBound₂ err₁) (hsize : sizeBound₁ ≤ sizeBound₂)
    (herr : err₁ ≤ err₂) : S.IsPseudorandom κ n w sizeBound₁ err₂ :=
  CircuitIndistinguishableAt.mono h hsize herr

/-- Sub-exponential-size `(2 ^ m, err κ)`-pseudorandomness across all polynomially bounded
seed-length schedules `n` at reciprocal exponent `d > 0`. -/
@[expose] def IsSubExpPseudorandomWithError (d : ℕ) (err : ℕ → ℝ≥0) : Prop :=
  0 < d ∧ ∀ n : ℕ → ℕ, PolynomiallyBounded n →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ → S.IsPseudorandom κ (n κ) (width κ) (2 ^ m) (err κ)

/-- Enlarging `d` or `err` preserves `IsSubExpPseudorandomWithError`. -/
theorem IsSubExpPseudorandomWithError.mono {S : SPRGScheme} {d₁ d₂ : ℕ} {err₁ err₂ : ℕ → ℝ≥0}
    (h : S.IsSubExpPseudorandomWithError d₁ err₁) (hd : d₁ ≤ d₂)
    (herr : ∀ᶠ κ in atTop, err₁ κ ≤ err₂ κ) : S.IsSubExpPseudorandomWithError d₂ err₂ := by
  obtain ⟨hd₁, hsec⟩ := h
  refine ⟨lt_of_lt_of_le hd₁ hd, fun n hn => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec n hn
  refine ⟨w, hw, ?_⟩
  filter_upwards [hS, herr] with κ hκ hle m hm
  exact (hκ m (pow_le_of_le_exp hd₁ hd hm)).mono le_rfl hle

/-- Full sub-exponential pseudorandomness of `S` across all polynomially bounded `n`. -/
@[expose] def IsSubExpPseudorandom (d : ℕ) : Prop :=
  0 < d ∧ ∀ n : ℕ → ℕ, PolynomiallyBounded n →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      SubExpCircuitIndistinguishableWithExp d width
        (fun κ => S.realDist κ (n κ)) (fun κ => S.idealDist κ (n κ))

/-- Full sub-exponential pseudorandomness implies `IsSubExpPseudorandomWithError` for `γ > 0`. -/
theorem IsSubExpPseudorandom.toSubExpWithError_const {S : SPRGScheme} {d : ℕ}
    (h : S.IsSubExpPseudorandom d) {γ : ℝ≥0} (hγ : 0 < γ) :
    S.IsSubExpPseudorandomWithError d (fun _ => γ) := by
  obtain ⟨hd, hsec⟩ := h
  refine ⟨hd, fun n hn => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec n hn
  exact ⟨w, hw, hS.eventually_const_error hγ⟩
end SPRGScheme

/-! ### Perturbation-resilient generator (`DeltaRGScheme`, JLS21 Defs 5.1-5.3, pp. 23-24) -/

/-- **Perturbation-resilient generator (`DeltaRG`)** over `ZMod (prime κ)` (JLS21, Definitions
5.1-5.3, pp. 23-24), parameterized by runtime `(κ, n, B)`. -/
structure DeltaRGScheme where
  /-- Prime modulus schedule `p(κ)`. -/
  prime : ℕ → ℕ
  /-- Primality of `prime κ` for every `κ`. -/
  [prime_fact : ∀ κ, Fact (Nat.Prime (prime κ))]
  /-- Type of function indices `I` sampled by `SetupPoly(1^κ, 1^n, 1^B)`. -/
  Index : ℕ → ℕ → ℕ → Type
  /-- Injective bit-string encoding of function indices at `(κ, n, B)`. -/
  encIndex : (κ n B : ℕ) → Index κ n B ↪ List Bool
  /-- Public seed length `|P|` at `(κ, n, B)`. -/
  pubLen : ℕ → ℕ → ℕ → ℕ
  /-- Private seed length `|S|` at `(κ, n, B)`. -/
  privLen : ℕ → ℕ → ℕ → ℕ
  /-- Output length `m` at `(κ, n, B)`. -/
  outLen : ℕ → ℕ → ℕ → ℕ
  /-- Function-index sampler `SetupPoly(1^κ, 1^n, 1^B)`. -/
  setupPoly : (κ n B : ℕ) → ProbComp (Index κ n B)
  /-- Joint public/private seed sampler `SetupSeed(1^κ, 1^n, 1^B, I) → (P, S)`. -/
  setupSeed : (κ n B : ℕ) → Index κ n B →
    ProbComp (SeedPair (pubLen κ n B) (privLen κ n B) (prime κ))
  /-- Deterministic polynomial evaluator `Eval(1^κ, 1^n, 1^B, I, P, S)`. -/
  eval : (κ n B : ℕ) → Index κ n B → (Fin (pubLen κ n B) → ZMod (prime κ)) →
    (Fin (privLen κ n B) → ZMod (prime κ)) → (Fin (outLen κ n B) → ZMod (prime κ))
  /-- `(arith-NC^0, deg 2)` sparse polynomial representation efficiently generated from `I`. -/
  arithPoly : HasArithNC0Deg2 encDeltaRGParam
    (fun p => prime p.secParam) (fun p => pubLen p.secParam p.seedParam p.pertBound)
    (fun p => privLen p.secParam p.seedParam p.pertBound)
    (fun p => outLen p.secParam p.seedParam p.pertBound)
    (fun p => Index p.secParam p.seedParam p.pertBound)
    (fun p => encIndex p.secParam p.seedParam p.pertBound)
    (fun p => eval p.secParam p.seedParam p.pertBound)
  /-- Combined seed-length bound `|P| + |S| ≤ poly(κ, log B) * (n + 1)`. -/
  seedLen_bound : HasDeltaLinearSeedLen pubLen privLen
  /-- Genuine uniform polynomial output stretch `τ > 1` in `n`. -/
  stretch : HasPolyStretch (fun p : ℕ × ℕ => fun n => outLen p.1 n p.2)

attribute [instance] DeltaRGScheme.prime_fact

namespace DeltaRGScheme
variable (D : DeltaRGScheme)

/-- Uniform strict-PPT efficiency of a `DeltaRGScheme`. -/
structure IsPPT : Prop where
  /-- `setupPoly` is uniform strict PPT on `(1^κ, 1^n, 1^B)`. -/
  setupPoly_ppt : IsPPTOn encDeltaRGParam
    (encParamIndex DeltaRGParam encDeltaRGParam
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (fun p => (fun idx => (⟨p, idx⟩ : ParamIndex DeltaRGParam
      (fun q => D.Index q.secParam q.seedParam q.pertBound))) <$>
        D.setupPoly p.secParam p.seedParam p.pertBound)
  /-- `setupSeed` is uniform strict PPT on `(1^κ, 1^n, 1^B, I)`. -/
  setupSeed_ppt : IsPPTOn
    (encParamIndex DeltaRGParam encDeltaRGParam
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (encParamSeedPair DeltaRGParam encDeltaRGParam
      (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
      (fun p => D.privLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam))
    (fun x => (fun sd => (⟨x.param, sd⟩ : ParamSeedPair DeltaRGParam
      (fun q => D.pubLen q.secParam q.seedParam q.pertBound)
      (fun q => D.privLen q.secParam q.seedParam q.pertBound)
      (fun q => D.prime q.secParam))) <$>
        D.setupSeed x.param.secParam x.param.seedParam x.param.pertBound x.index)
  /-- `eval` is deterministic polynomial time on `(1^κ, 1^n, 1^B, I, (P, S))`. -/
  eval_poly : ComputableInPolyTime
    (fun x : EvalInput DeltaRGParam
        (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
        (fun p => D.privLen p.secParam p.seedParam p.pertBound)
        (fun p => D.prime p.secParam)
        (fun p => D.Index p.secParam p.seedParam p.pertBound) =>
      (⟨x.param, D.eval x.param.secParam x.param.seedParam x.param.pertBound x.index
        x.seeds.pubSeed x.seeds.privSeed⟩ :
        ParamOutput DeltaRGParam (fun p => D.outLen p.secParam p.seedParam p.pertBound)
          (fun p => D.prime p.secParam)))
    (encEvalInput DeltaRGParam encDeltaRGParam
      (fun p => D.pubLen p.secParam p.seedParam p.pertBound)
      (fun p => D.privLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam)
      (fun p => D.Index p.secParam p.seedParam p.pertBound)
      (fun p => D.encIndex p.secParam p.seedParam p.pertBound))
    (encParamOutput DeltaRGParam encDeltaRGParam
      (fun p => D.outLen p.secParam p.seedParam p.pertBound)
      (fun p => D.prime p.secParam))

/-- Every supported output coordinate of `D` has centered magnitude at most `outBound κ n B`. -/
@[expose] def HasBoundedOutputs (outBound : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ κ n B, ∀ idx ∈ (ProbComp.eval (D.setupPoly κ n B)).support,
    ∀ sd ∈ (ProbComp.eval (D.setupSeed κ n B idx)).support,
      ∀ j, (ZMod.valMinAbs (D.eval κ n B idx sd.pubSeed sd.privSeed j)).natAbs ≤
        outBound κ n B

/-- Enlarging `outBound` preserves `HasBoundedOutputs`. -/
theorem HasBoundedOutputs.mono {D : DeltaRGScheme} {b₁ b₂ : ℕ → ℕ → ℕ → ℕ}
    (h : D.HasBoundedOutputs b₁) (hle : ∀ κ n B, b₁ κ n B ≤ b₂ κ n B) :
    D.HasBoundedOutputs b₂ :=
  fun κ n B idx hidx sd hsd j => (h κ n B idx hidx sd hsd j).trans (hle κ n B)

/-- Real `DeltaRG` word distribution at `(κ, n, B)`: encoded `(I, P, eval κ n B I P S)`. -/
@[expose] noncomputable def realDist (κ n B : ℕ) : PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← D.setupPoly κ n B
    let sd ← D.setupSeed κ n B idx
    return (⟨idx, sd.pubSeed, D.eval κ n B idx sd.pubSeed sd.privSeed⟩ :
      IndexSeedOutput (D.Index κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))).map
    (encIndexSeedOutput _ (D.encIndex κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))

/-- Perturbed `DeltaRG` distribution at `(κ, n, B)` for shift `δ`: encoded
`(I, P, eval κ n B I P S + δ)`. -/
@[expose] noncomputable def perturbedDist (κ n B : ℕ) (δ : Fin (D.outLen κ n B) → ℤ) :
    PMF (List Bool) :=
  (ProbComp.eval do
    let idx ← D.setupPoly κ n B
    let sd ← D.setupSeed κ n B idx
    return (⟨idx, sd.pubSeed,
      fun j => D.eval κ n B idx sd.pubSeed sd.privSeed j + (δ j : ZMod (D.prime κ))⟩ :
      IndexSeedOutput (D.Index κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))).map
    (encIndexSeedOutput _ (D.encIndex κ n B) (D.pubLen κ n B) (D.outLen κ n B) (D.prime κ))

/-- Zero perturbation recovers `realDist`. -/
@[simp, scoped grind =]
theorem perturbedDist_zero (κ n B : ℕ) : D.perturbedDist κ n B 0 = D.realDist κ n B := by
  simp [perturbedDist, realDist]

/-- Concrete `(sizeBound, err)`-perturbation resilience over `δ ∈ [-B, B]` (JLS21 Defs 5.2-5.3,
pp. 23-24). -/
@[expose] def IsPerturbationResilient (κ n B w sizeBound : ℕ) (err : ℝ≥0) : Prop :=
  ∀ δ : Fin (D.outLen κ n B) → ℤ, (∀ j, (δ j).natAbs ≤ B) →
    CircuitIndistinguishableAt w sizeBound err (D.realDist κ n B) (D.perturbedDist κ n B δ)

/-- Monotonicity of perturbation resilience in `sizeBound` (antitone) and `err` (monotone). -/
theorem IsPerturbationResilient.mono {D : DeltaRGScheme} {κ n B w sizeBound₁ sizeBound₂ : ℕ}
    {err₁ err₂ : ℝ≥0} (h : D.IsPerturbationResilient κ n B w sizeBound₂ err₁)
    (hsize : sizeBound₁ ≤ sizeBound₂) (herr : err₁ ≤ err₂) :
    D.IsPerturbationResilient κ n B w sizeBound₁ err₂ := fun δ hδ =>
  (h δ hδ).mono hsize herr

/-- Two perturbations `δ₀, δ₁ ∈ [-B, B]` yield `(sizeBound, 2 * err)`-indistinguishable views. -/
theorem IsPerturbationResilient.two_perturbations {D : DeltaRGScheme} {κ n B w sizeBound : ℕ}
    {err : ℝ≥0} (h : D.IsPerturbationResilient κ n B w sizeBound err)
    {δ₀ δ₁ : Fin (D.outLen κ n B) → ℤ}
    (hδ₀ : ∀ j, (δ₀ j).natAbs ≤ B) (hδ₁ : ∀ j, (δ₁ j).natAbs ≤ B) :
    CircuitIndistinguishableAt w sizeBound (2 * err)
      (D.perturbedDist κ n B δ₀) (D.perturbedDist κ n B δ₁) := by
  simpa only [two_mul] using (h δ₀ hδ₀).symm.trans (h δ₁ hδ₁)

/-- Asymptotic sub-exponential-size perturbation resilience across all polynomially bounded
`(n, B)` schedules. -/
@[expose] def IsSubExpPerturbationResilient (d : ℕ) (err : ℕ → ℝ≥0) : Prop :=
  0 < d ∧ ∀ (n B : ℕ → ℕ), PolynomiallyBounded n → PolynomiallyBounded B →
    ∃ width : ℕ → ℕ, PolynomiallyBounded width ∧
      ∀ᶠ κ in atTop, ∀ m : ℕ, m ^ d ≤ κ →
        D.IsPerturbationResilient κ (n κ) (B κ) (width κ) (2 ^ m) (err κ)

/-- Enlarging `d` or `err` preserves `IsSubExpPerturbationResilient`. -/
theorem IsSubExpPerturbationResilient.mono {D : DeltaRGScheme} {d₁ d₂ : ℕ} {err₁ err₂ : ℕ → ℝ≥0}
    (h : D.IsSubExpPerturbationResilient d₁ err₁) (hd : d₁ ≤ d₂)
    (herr : ∀ᶠ κ in atTop, err₁ κ ≤ err₂ κ) :
    D.IsSubExpPerturbationResilient d₂ err₂ := by
  obtain ⟨hd₁, hsec⟩ := h
  refine ⟨lt_of_lt_of_le hd₁ hd, fun n B hn hB => ?_⟩
  obtain ⟨w, hw, hS⟩ := hsec n B hn hB
  refine ⟨w, hw, ?_⟩
  filter_upwards [hS, herr] with κ hκ herrκ m hm
  exact (hκ m (pow_le_of_le_exp hd₁ hd hm)).mono le_rfl herrκ
end DeltaRGScheme

end Cslib.Crypto.Obfuscation.SPRG
