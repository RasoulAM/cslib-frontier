/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdvancedEnc.ABE.BGG14.SampleRight

import CslibFrontier.Crypto.Computational.LWE.DiscreteGaussian
import CslibFrontier.Crypto.Game.CloseTo.IntBox
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# BGG+14 KP-ABE Static Selective IND-CPA Hybrids (`H0 .. H6`)

This module defines the static (non-adaptive) selective multi-key IND-CPA transcript, the concrete
Gaussian/sampler regime `BGG14GaussianRegime`, the LWE-ready/ideal hybrids `hybrid5` / `hybrid6`,
and proves the concrete 5-hop statistical bound (`staticSelectiveINDCPA_concrete_stat_closeTo`) and
exact message hiding in `hybrid6` (`hybrid6_false_eq_true`).

In this static selective experiment, both the challenge attribute vector `xStar` and the entire
policy-circuit query list `circuits` are fixed non-adaptively before `setup`; this model is
strictly weaker than adaptive-`KeyGen` selective IND-CPA (where key queries may depend on `mpk`
and earlier secret keys).

## Main definitions

* `Cslib.Crypto.AdvancedEnc.BGG14.SelectiveView`, `selectiveViewReal`, `bgg14StatErr`,
  `BGG14GaussianRegime`: static selective multi-key IND-CPA view, concrete statistical error
  budget, and fixed-parameter Gaussian/sampler regime.
* `Cslib.Crypto.AdvancedEnc.BGG14.padTopTrapdoor`, `keyGenRight`, `boxErrorLaw`, `hybrid5`,
  `hybrid6`: trapdoor padding, right-branch key sampler, 1-D box error law, and the LWE-ready
  (`H5`) and ideal (`H6`) hybrids shared with the LWE reduction.

## Main results

* `Cslib.Crypto.AdvancedEnc.BGG14.bgg14StatErr_le_mul_one`: linearity upper bound lifting a
  single-query (`Q = 1`) statistical error bound across arbitrary query counts `Q`.
* `Cslib.Crypto.AdvancedEnc.BGG14.natAbs_padTopTrapdoor_le_one`,
  `mem_support_boxErrorLaw_natAbs_le`: trapdoor entry bound and box-error support bound.
* `Cslib.Crypto.AdvancedEnc.BGG14.staticSelectiveINDCPA_concrete_stat_closeTo`: concrete 5-hop
  statistical closeness between `selectiveViewReal` (`H0`) and `hybrid5` (`H5`) within
  `bgg14StatErr`.
* `Cslib.Crypto.AdvancedEnc.BGG14.hybrid6_false_eq_true`: exact message hiding in `hybrid6`.

## References

* [D. Boneh, C. Gentry, S. Gorbunov, S. Halevi, V. Nikolaenko, G. Segev, V. Vaikuntanathan,
  D. Vinayagamurthy, *Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled
  Circuits*][BonehGentryGorbunovHaleviNikolaenkoSegevVaikuntanathanVinayagamurthy2014]
  (EUROCRYPT 2014; bibliographic background; exact section/lemma locators are not audited here).
* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012] (customary Sections 5.2 and 5.4; exact paper locators are not
  audited here).
* Builds natively on `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/Construction.lean`,
  `CslibFrontier/Crypto/Computational/AdvancedEnc/ABE/BGG14/SampleRight.lean`,
  `CslibFrontier/Foundations/Data/BitString/Block.lean`, and
  `CslibFrontier/Languages/Probabilistic/Traverse.lean` (Samuel Schlesinger;
  `https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `37a94bac13d2e423fcc62a6b77574cb190188311`).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.BGG14

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.LinearAlgebra Cslib.Probability
open Cslib.Crypto Cslib.Crypto.LWE.Trapdoor Cslib.Crypto.DualRegev Cslib.ForMathlib.ZLattice
open Cslib.BitString ProbabilityTheory Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal _root_.Matrix
open scoped Cslib.LinearAlgebra.IntTable MPTrapGenInput MPTrapGenOutput MPSamplePreInput
open scoped BGG14Params BGG14Mpk BGG14Msk BGG14Sk BGG14Ct SampleRightInput

/-! ### 1. Static selective multi-key IND-CPA view, regime bundle, and hybrids `H0 .. H6` -/

/-- Transcript of the static (non-adaptive) selective multi-key IND-CPA experiment for BGG+14
KP-ABE, where both the challenge attribute `x^*` and the queried policy-circuit list are fixed
before `setup`. -/
structure SelectiveView where
  /-- Master public key `mpk = (A, B_0 .. B_{ℓ - 1}, u)`. -/
  mpk : BGG14Mpk
  /-- Secret keys `sk_C` for each queried circuit `C`. -/
  keys : List BGG14Sk
  /-- Challenge ciphertext `ct` encrypting `msg` under challenge attribute `x^*`. -/
  ct : BGG14Ct

namespace SelectiveView

/-- Framing encoding of `SelectiveView`. -/
enc_structure enc : SelectiveView where
  mpk : BGG14Mpk.enc, keys : (encList BGG14Sk.enc), ct : BGG14Ct.enc

end SelectiveView

/-- Real static (non-adaptive) selective multi-key IND-CPA view of BGG+14 KP-ABE on a challenge
attribute `xStar` and policy-circuit list `circuits` both fixed prior to `setup`, together with
challenge plaintext bit `msg`. -/
@[expose] noncomputable def selectiveViewReal (P : BGG14Params)
    (sampleNoise : ProbComp (ZMod P.modulus))
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (msg : Bool) : ProbComp SelectiveView := do
  let (mpk, msk) ← setup P
  let keys ← circuits.mapM fun C => keyGen P msk ⟨P.attrLen, C⟩
  let ct ← encrypt P sampleNoise mpk (List.ofFn xStar) msg
  return ⟨mpk, keys, ct⟩

/-- Explicit concrete statistical distance bound between the real static selective view `H0` and
the LWE-ready hybrid `H5` across all 5 statistical hops (sampler approximation, binary LHL matrix
programming, `Q` `SampleLeft -> SampleRight` key switches, centered-binomial LHL removing the
`A` trapdoor, and 1-D box smudging of `e_0 ᵥ* R_i`). -/
@[expose] noncomputable def bgg14StatErr (P : BGG14Params) (Q noiseBound : ℕ)
    (noiseTvErr : ℝ≥0) (εG : ℝ) : ℝ≥0 :=
  ((P.n * P.mbar + P.attrLen * (P.n * P.mG) + P.n + P.n : ℕ) : ℝ≥0) *
      ((P.modulus : ℝ≥0) / (2 : ℝ≥0) ^ (P.width + P.uniformPrec)) +
    ((P.mA + 1 : ℕ) : ℝ≥0) * noiseTvErr +
    ((P.attrLen * P.mG : ℕ) : ℝ≥0) *
      (((2 * P.smudgeBound + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ P.smudgeWidth) +
    primeLhlBound P.n P.mbar (P.attrLen * P.mG) P.modulus +
    (2 * Q : ℝ≥0) * Real.toNNReal (mp12SamplePreError P.n P.mA P.width P.tail P.prec P.maxTrials
      εG εG εG) +
    primeLhlBound P.n P.mbar P.mG P.modulus +
    ((P.attrLen * P.mG : ℕ) : ℝ≥0) *
      (((P.mbar * noiseBound : ℕ) : ℝ≥0) / ((2 * P.smudgeBound + 1 : ℕ) : ℝ≥0))

/-- Linearity upper bound in the query count `Q`: `bgg14StatErr P Q` is bounded by
`(Q + 1) * bgg14StatErr P 1`, lifting a single-query (`Q = 1`) statistical bound uniformly across
arbitrary query counts `Q` (including `Q = 0`). -/
theorem bgg14StatErr_le_mul_one (P : BGG14Params) (Q noiseBound : ℕ)
    (noiseTvErr : ℝ≥0) (εG : ℝ) :
    bgg14StatErr P Q noiseBound noiseTvErr εG ≤
      ((Q + 1 : ℕ) : ℝ≥0) * bgg14StatErr P 1 noiseBound noiseTvErr εG := by
  unfold bgg14StatErr
  have h1 : (1 : ℝ≥0) ≤ ((Q + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.succ_pos Q
  have hQ : (2 * Q : ℝ≥0) ≤ ((Q + 1 : ℕ) : ℝ≥0) * (2 * 1 : ℝ≥0) := by
    have hnat : 2 * Q ≤ (Q + 1) * (2 * 1) := by omega
    exact_mod_cast hnat
  have hmul (x : ℝ≥0) : x ≤ ((Q + 1 : ℕ) : ℝ≥0) * x := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity)
  simp only [mul_add, Nat.cast_one]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (hmul _) (hmul _)) (hmul _)) (hmul _)) ?_) (hmul _)) (hmul _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hQ (by positivity)

/-- Fixed-parameter Gaussian and sampler regime conditions for the BGG+14 statistical hybrid chain
and key-size bounds at smoothing parameter `εG`. -/
structure BGG14GaussianRegime (P : BGG14Params) (εG : ℝ) : Prop where
  /-- Modulus fits in `width` bits (`q <= 2 ^ width`). -/
  hqw : P.modulus ≤ 2 ^ P.width
  /-- Centered-binomial trapdoor parameter is positive (`1 <= trapdoorBound`). -/
  hη : 1 ≤ P.trapdoorBound
  /-- Setup trapdoor entries are bounded by the simulated-trapdoor cap `(mG + 1) ^ maxDepth`. -/
  htb : P.trapdoorBound ≤ (P.mG + 1) ^ P.maxDepth
  /-- Dyadic precision satisfies the `sampleZ` accuracy threshold. -/
  hprec : 8 * (2 * P.tail + 6) ≤ 2 ^ P.prec
  /-- Smoothing parameter `εG` is positive. -/
  hε0 : 0 < εG
  /-- Smoothing parameter `εG` is at most `1 / 2`. -/
  hε_half : εG ≤ 1 / 2
  /-- Per-coordinate gadget smoothing amplification stays below `2`. -/
  hδG : (1 + εG) ^ P.width < 2
  /-- Squared gadget Gaussian width is at least `5`. -/
  hsG5 : (5 : ℝ) ≤ (P.sGSq : ℝ)
  /-- Gadget Gaussian width exceeds `√5 * η_{εG}(ℤ)`. -/
  hηG : Real.sqrt 5 * ZLattice.smoothingParameter ZLattice.intLatticeReal εG ≤
    Real.sqrt (P.sGSq : ℝ)
  /-- Target squared width `s²` satisfies the double-gap condition for both `SampleLeft` and
  `SampleRight`. -/
  hdouble : 2 * (P.sGSq : ℝ) *
    (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ)

/-- Pads an `mbar × mG` Boolean trapdoor matrix with `mG` zero rows at the bottom. -/
@[expose] def padTopTrapdoor {mbar mG : ℕ}
    (Rtop : _root_.Matrix (Fin mbar) (Fin mG) Bool) :
    _root_.Matrix (Fin (mbar + mG)) (Fin mG) ℤ :=
  fun r j => if h : r.val < mbar then ((Rtop ⟨r.val, h⟩ j).toNat : ℤ) else 0

private theorem mul_padTopTrapdoor_eq {n mbar mG q : ℕ}
    (A : _root_.Matrix (Fin n) (Fin (mbar + mG)) (ZMod q))
    (Rtop : _root_.Matrix (Fin mbar) (Fin mG) Bool) :
    A * (padTopTrapdoor Rtop).map (Int.cast : ℤ → ZMod q) =
      _root_.Matrix.of (fun i j => A i (Fin.castAdd mG j)) *
        Rtop.map (fun b => (b.toNat : ZMod q)) := by
  ext i j
  simp only [_root_.Matrix.mul_apply, Fin.sum_univ_add, _root_.Matrix.map_apply,
    _root_.Matrix.of_apply, padTopTrapdoor]
  have hright : ∑ r : Fin mG, A i (Fin.natAdd mbar r) *
      ((if h : (Fin.natAdd mbar r).val < mbar then
        ((Rtop ⟨(Fin.natAdd mbar r).val, h⟩ j).toNat : ℤ) else 0 : ℤ) : ZMod q) = 0 :=
    Finset.sum_eq_zero fun r _ => by simp
  rw [hright, add_zero]
  exact Finset.sum_congr rfl fun r _ => by simp [r.isLt]

private theorem tagged_mul_padTopTrapdoor_eq {n mbar w q : ℕ}
    (Abar : _root_.Matrix (Fin n) (Fin mbar) (ZMod q))
    (R_A : _root_.Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Rtop : _root_.Matrix (Fin mbar) (Fin (n * w)) Bool) :
    mpToModMatrix (taggedMatrixMod q w Abar R_A 1) *
        (padTopTrapdoor Rtop).map (Int.cast : ℤ → ZMod q) =
      Abar * Rtop.map (fun b => (b.toNat : ZMod q)) := by
  rw [mul_padTopTrapdoor_eq]
  congr 1; ext i j; simp [mpToModMatrix, taggedMatrixMod]

/-- Every entry of `padTopTrapdoor Rtop` has absolute value at most `1`. -/
theorem natAbs_padTopTrapdoor_le_one {mbar mG : ℕ}
    (Rtop : _root_.Matrix (Fin mbar) (Fin mG) Bool) (r : Fin (mbar + mG)) (j : Fin mG) :
    (padTopTrapdoor Rtop r j).natAbs ≤ 1 := by
  dsimp only [padTopTrapdoor]
  split_ifs
  · simpa using Bool.toNat_le _
  · simp

private noncomputable def keyGenLeft (P : BGG14Params)
    (Abar : _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus))
    (R_A : _root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ)
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus)
    (C : Circuit Boolean.signature P.attrLen 1) : PMF BGG14Sk :=
  let A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)
  let mpk := mkMpk P A B u
  ProbComp.eval (keyGen P ⟨mpk, encodeModMatrix Abar, RowTable.ofMatrix (flattenTrapdoor R_A)⟩
    ⟨P.attrLen, C⟩)

/-- Right-branch secret-key sampler used in hybrids `H3 .. H6` via `pptSampleRight`. -/
@[expose] noncomputable def keyGenRight (P : BGG14Params)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus)
    (xStar : Fin P.attrLen → Bool)
    (Rtop : Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    (C : Circuit Boolean.signature P.attrLen 1) : PMF BGG14Sk :=
  let matB := List.ofFn fun idx => encodeModMatrix (B idx)
  let M := encodeModMatrix (evalPk P.modulus P.width B C + flatGadget P.n P.modulus P.width)
  let R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
  (ProbComp.eval (pptSampleRight
    ⟨P.modulus, P.n, P.mA, P.width, encodeModMatrix A, M, RowTable.ofMatrix (-R_C),
      encodeModVec u, P.sSq, P.sGSq, P.tail, P.prec, P.maxTrials⟩)).map fun k =>
    ⟨⟨P.attrLen, C⟩, k, matB, P.modulus, P.n, P.width, P.mbar⟩

private theorem closeTo_mapM {α : Type*} {β : Type} {f g : α → PMF β} {ε : ℝ≥0∞}
    (l : List α) (h : ∀ a ∈ l, CloseTo (f a) (g a) ε) :
    CloseTo (l.mapM f) (l.mapM g) ((l.length : ℝ≥0∞) * ε) := by
  induction l with
  | nil => simp [PMF.monad_pure_eq_pure]
  | cons a as ih =>
    simp only [List.mapM_cons, List.length_cons, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    exact (h1.bind fun x _ => h2.bind_left fun xs => PMF.pure (x :: xs)).mono (by rw [add_comm])

private noncomputable def trapdoorLaw (P : BGG14Params) :
    PMF (_root_.Matrix (Fin P.mbar) (Fin P.n × Fin P.width) ℤ) :=
  (PMF.piFin fun _ : Fin (P.mbar * P.mG) =>
    ProbComp.eval (ProbComp.sampleCenteredBinomial P.trapdoorBound)).map
    fun v => _root_.Matrix.of fun j p => v (finProdFinEquiv (j, finProdFinEquiv p))

/-- Exact uniform 1-D integer box error distribution for ciphertext components `c_i`. -/
@[expose] noncomputable def boxErrorLaw (P : BGG14Params) :
    PMF (Fin P.attrLen → Fin P.mG → ℤ) :=
  (PMF.piFin fun _ : Fin (P.attrLen * P.mG) => uniformBox1D P.smudgeBound).map
    Cslib.BitString.blocksEquiv

/-- Every coordinate drawn from `boxErrorLaw P` has absolute value at most `P.smudgeBound`. -/
theorem mem_support_boxErrorLaw_natAbs_le {P : BGG14Params}
    {eB : Fin P.attrLen → Fin P.mG → ℤ} (heB : eB ∈ (boxErrorLaw P).support)
    (idx : Fin P.attrLen) (j : Fin P.mG) : (eB idx j).natAbs ≤ P.smudgeBound := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp heB
  have hvk := (PMF.mem_support_piFin_iff _ _).mp hv (finProdFinEquiv (idx, j))
  rw [PMF.mem_support_iff, uniformBox1D, PMF.uniformOfFinset_apply] at hvk
  have hmem : v (finProdFinEquiv (idx, j)) ∈
      Finset.Icc (-(P.smudgeBound : ℤ)) (P.smudgeBound : ℤ) := by
    by_contra hnot
    exact hvk (by simp [hnot])
  rw [Finset.mem_Icc] at hmem
  simp only [blocksEquiv_apply, block_apply]
  omega

private noncomputable def mkHybridView (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool) (msg : Bool)
    (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
    (B : Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))
    (u : Fin P.n → ZMod P.modulus) (keysLaw : PMF (List BGG14Sk)) : PMF SelectiveView := do
  let keys ← keysLaw
  let s ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let e0 ← PMF.piFin fun _ : Fin P.mA => noiseLaw
  let eu ← noiseLaw
  let eB ← boxErrorLaw P
  let c0 := s ᵥ* A + e0
  let cB := fun idx => s ᵥ* (B idx + if xStar idx then flatGadget P.n P.modulus P.width else 0) +
    fun j => (eB idx j : ZMod P.modulus)
  let cu := s ⬝ᵥ u + eu + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0
  return ⟨mkMpk P A B u, keys, mkCt P xStar c0 cB cu⟩

private noncomputable def hybrid1 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let pair ← PMF.uniformOfFintype
    (_root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus) ×
      (Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus)))
  let R_A ← trapdoorLaw P
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let A := mpToModMatrix (taggedMatrixMod P.modulus P.width pair.1 R_A 1)
  mkHybridView P noiseLaw xStar msg A pair.2 u
    (circuits.mapM (keyGenLeft P pair.1 R_A pair.2 u))

private noncomputable def hybrid2 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let Abar ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus))
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let B := fun idx => Abar * (Rtop idx).map (fun b => (b.toNat : ZMod P.modulus)) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let R_A ← trapdoorLaw P
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)
  mkHybridView P noiseLaw xStar msg A B u (circuits.mapM (keyGenLeft P Abar R_A B u))

private noncomputable def hybrid3 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let Abar ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus))
  let R_A ← trapdoorLaw P
  let A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  mkHybridView P noiseLaw xStar msg A B u
    (circuits.mapM (keyGenRight P A B u xStar Rtop))

private noncomputable def hybrid4 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let A ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  mkHybridView P noiseLaw xStar msg A B u
    (circuits.mapM (keyGenRight P A B u xStar Rtop))

/-- LWE-ready hybrid `H5`: uses real LWE samples `(A, u, c_0 = s ᵥ* A + e_0, c_u = s ⬝ᵥ u + e_u)`
with programmed `B_i = A * R_i - x^*_i • G`, `SampleRight` keys, and `c_i = c_0 ᵥ* R_i + e_i`. -/
@[expose] noncomputable def hybrid5 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let A ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let keys ← circuits.mapM (keyGenRight P A B u xStar Rtop)
  let s ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let e0 ← PMF.piFin fun _ : Fin P.mA => noiseLaw
  let eu ← noiseLaw
  let eB ← boxErrorLaw P
  let c0 := s ᵥ* A + e0
  let cB := fun idx => c0 ᵥ* (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) +
    fun j => (eB idx j : ZMod P.modulus)
  let cu := s ⬝ᵥ u + eu + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0
  return ⟨mkMpk P A B u, keys, mkCt P xStar c0 cB cu⟩

/-- Ideal hybrid `H6`: replaces `(A, u, c_0, c_u_base)` with exact independent uniform samples,
hiding `msg` information-theoretically (`hybrid6 ... false = hybrid6 ... true`). -/
@[expose] noncomputable def hybrid6 (P : BGG14Params) [NeZero P.modulus]
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    PMF SelectiveView := do
  let A ← PMF.uniformOfFintype (_root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus))
  let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
  let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
  let keys ← circuits.mapM (keyGenRight P A B u xStar Rtop)
  let c0 ← PMF.uniformOfFintype (Fin P.mA → ZMod P.modulus)
  let cuBase ← PMF.uniformOfFintype (ZMod P.modulus)
  let eB ← boxErrorLaw P
  let cB := fun idx => c0 ᵥ* (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) +
    fun j => (eB idx j : ZMod P.modulus)
  let cu := cuBase + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0
  return ⟨mkMpk P A B u, keys, mkCt P xStar c0 cB cu⟩

/-- Information-theoretic message hiding in `hybrid6`: `hybrid6 ... false = hybrid6 ... true`. -/
theorem hybrid6_false_eq_true (P : BGG14Params) [NeZero P.modulus]
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) :
    hybrid6 P xStar circuits false = hybrid6 P xStar circuits true := by
  dsimp only [hybrid6]
  peel_binds A Rtop u keys c0
  relabel_uniform ← (Equiv.addRight (((P.modulus / 2 : ℕ) : ZMod P.modulus))) with cuBase
  simp

/-! ### 2. Five statistical hops (`H0 -> H1 -> H2 -> H3 -> H4 -> H5`) -/

private theorem closeTo_replicate_sampleModNat {k width q : ℕ} [NeZero q] :
    CloseTo
      (ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat width q)))
      ((PMF.uniformOfFintype (Fin k → ZMod q)).map fun v => List.ofFn fun i => (v i).val)
      (((k : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  simpa only [ProbComp.sampleModIndex_eq_sampleModNat width (NeZero.pos q), mul_div_assoc] using
    (ProbComp.closeTo_replicate_sampleModIndex k width q).symm

private theorem closeTo_replicate_sampleModNat_equiv {k width q : ℕ} [NeZero q] {α : Type}
    [Fintype α] [Nonempty α] (e : (Fin k → ZMod q) ≃ α) :
    CloseTo
      (ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat width q)))
      ((PMF.uniformOfFintype α).map fun a => List.ofFn fun i => (e.symm a i).val)
      (((k : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ width)) := by
  convert closeTo_replicate_sampleModNat (k := k) (width := width) (q := q) using 1
  relabel_uniform ← e with v
  refine List.ext_getElem (by simp) fun i hi _ => by simp

private def flatBEquiv (ℓ n mG q : ℕ) :
    (Fin (ℓ * (n * mG)) → ZMod q) ≃ (Fin ℓ → _root_.Matrix (Fin n) (Fin mG) (ZMod q)) :=
  Cslib.BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => Cslib.BitString.blocksEquiv)

private theorem flatBEquiv_symm_apply {ℓ n mG q : ℕ}
    (B : Fin ℓ → _root_.Matrix (Fin n) (Fin mG) (ZMod q)) (k : Fin (ℓ * (n * mG))) :
    (flatBEquiv ℓ n mG q).symm B k = B (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2 := rfl

private theorem closeTo_real_hybrid1 {P : BGG14Params} [NeZero P.modulus]
    {sampleNoise : ProbComp (ZMod P.modulus)} {noiseLaw : PMF (ZMod P.modulus)}
    {noiseTvErr : ℝ≥0} (hnoise : CloseTo (ProbComp.eval sampleNoise) noiseLaw noiseTvErr)
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    CloseTo (ProbComp.eval (selectiveViewReal P sampleNoise xStar circuits msg))
      (hybrid1 P noiseLaw xStar circuits msg)
      ((((P.n * P.mbar + P.attrLen * (P.n * P.mG) + P.n + P.n : ℕ) : ℝ≥0) *
          ((P.modulus : ℝ≥0) / (2 : ℝ≥0) ^ (P.width + P.uniformPrec)) +
        ((P.mA + 1 : ℕ) : ℝ≥0) * noiseTvErr +
        ((P.attrLen * P.mG : ℕ) : ℝ≥0) *
          (((2 * P.smudgeBound + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ P.smudgeWidth) : ℝ≥0)) := by
  let w := P.width + P.uniformPrec
  let eA : (Fin (P.n * P.mbar) → ZMod P.modulus) ≃
      _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus) :=
    Cslib.BitString.blocksEquiv
  have hAbar := closeTo_replicate_sampleModNat_equiv (width := w) eA
  have hB := closeTo_replicate_sampleModNat_equiv (width := w)
    (flatBEquiv P.attrLen P.n P.mG P.modulus)
  have hu := closeTo_replicate_sampleModNat (k := P.n) (width := w) (q := P.modulus)
  have heu := (ProbComp.eval_map ZMod.val sampleNoise).symm ▸ hnoise.map ZMod.val
  have he0 : CloseTo (ProbComp.eval (OracleComp.replicate P.mA (ZMod.val <$> sampleNoise)))
      ((PMF.piFin fun _ : Fin P.mA => noiseLaw).map fun v => List.ofFn fun c => (v c).val)
      (((P.mA : ℕ) : ℝ≥0∞) * noiseTvErr) := by
    rw [ProbComp.eval_replicate_iid, ← PMF.piFin_const]
    have h1 := (CloseTo.piFin fun _ : Fin P.mA => heu).map List.ofFn
    rwa [PMF.piFin_map (fun _ : Fin P.mA => noiseLaw), PMF.map_comp] at h1
  have heB : CloseTo (ProbComp.eval (OracleComp.replicate (P.attrLen * P.mG)
        (sampleIntBox P.smudgeBound P.smudgeWidth)))
      ((boxErrorLaw P).map fun eB => List.ofFn fun k => Cslib.BitString.blocksEquiv.symm eB k)
      (((P.attrLen * P.mG : ℕ) : ℝ≥0∞) * ((2 * P.smudgeBound + 1 : ℝ≥0∞) / 2 ^ P.smudgeWidth)) := by
    rw [ProbComp.eval_replicate_iid, ← PMF.piFin_const]
    convert (CloseTo.piFin fun _ : Fin (P.attrLen * P.mG) =>
      (closeTo_uniformBox1D_sampleIntBox P.smudgeBound P.smudgeWidth).symm).map List.ofFn using 1
    simp only [boxErrorLaw, PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply]
  have hR0 : CloseTo (ProbComp.eval (OracleComp.replicate (P.mbar * P.mG)
      (ProbComp.sampleCenteredBinomial P.trapdoorBound)))
      ((trapdoorLaw P).map fun R_A => List.ofFn fun k : Fin (P.mbar * P.mG) =>
        R_A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2)) 0 := by
    rw [ProbComp.eval_replicate_iid, ← PMF.piFin_const]
    convert CloseTo.refl _ using 1
    rw [trapdoorLaw, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => congrArg List.ofFn (funext fun k => ?_))
    simp only [_root_.Matrix.of_apply, finProdFinEquiv.apply_symm_apply]
  let S abarList rList bFlat uVec := assembleSetupOutput P
    (assembleTrapGenOutput ⟨P.n, P.mbar, P.width, P.modulus, P.uniformPrec, P.trapdoorBound,
      idModTable P.n P.modulus⟩ abarList rList) bFlat uVec
  have hchain := hAbar.bind fun abar _ => hR0.bind fun rL _ => hB.bind fun bF _ =>
    hu.bind fun uV _ => CloseTo.bind (CloseTo.refl
      (circuits.mapM (fun C => ProbComp.eval (keyGen P (S abar rL bF uV).2 ⟨P.attrLen, C⟩))))
      fun keys _ => hu.bind fun sL _ => he0.bind fun e0L _ => heu.bind fun euV _ =>
      heB.bind fun eBF _ => CloseTo.refl (PMF.pure (SelectiveView.mk (S abar rL bF uV).1 keys
        (assembleCiphertext P (S abar rL bF uV).1 (List.ofFn xStar) msg sL e0L euV eBF)))
  convert hchain.mono ?_ using 1
  · simp only [selectiveViewReal, setup, pptTrapGen, encrypt, S, w, ProbComp.eval_mapM,
      Function.comp_def, pmf_norm]
  · simp only [hybrid1, mkHybridView, S, ← PMF.uniformOfFintype_prod, pmf_norm]
    peel_binds Abar B R_A u
    have hflatA (k : Fin (P.n * P.mbar)) :
        eA.symm Abar k = Abar (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl
    simp only [hflatA, flatBEquiv_symm_apply, Cslib.BitString.blocksEquiv_symm_apply,
      assembleSetupOutput_exact NeZero.one_le, assembleCiphertext_exact NeZero.one_le]
    rfl
  · refine le_of_eq ?_
    simp only [w, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_div (by positivity : (2 : ℝ≥0) ^ _ ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

private theorem closeTo_hybrid1_hybrid2 (P : BGG14Params) [NeZero P.modulus]
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    CloseTo (hybrid1 P noiseLaw xStar circuits msg) (hybrid2 P noiseLaw xStar circuits msg)
      (primeLhlBound P.n P.mbar (P.attrLen * P.mG) P.modulus) := by
  let cont (pair : _root_.Matrix (Fin P.n) (Fin P.mbar) (ZMod P.modulus) ×
      (Fin P.attrLen → _root_.Matrix (Fin P.n) (Fin P.mG) (ZMod P.modulus))) :
      PMF SelectiveView := do
    let R_A ← trapdoorLaw P
    let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
    let A := mpToModMatrix (taggedMatrixMod P.modulus P.width pair.1 R_A 1)
    mkHybridView P noiseLaw xStar msg A pair.2 u
      (circuits.mapM (keyGenLeft P pair.1 R_A pair.2 u))
  have h := (closeTo_primeLHL_programmed (n := P.n) (mbar := P.mbar) (w := P.width)
    (q := P.modulus) xStar).bind fun p _ => CloseTo.refl (cont p)
  rw [add_zero] at h
  simpa only [hybrid1, hybrid2, cont, pmf_norm] using h

private theorem double_gap_of_entry_bound {P : BGG14Params} {m : ℕ} (hm : m ≤ P.mA)
    (hsG_nn : (0 : ℝ) ≤ (P.sGSq : ℝ))
    (hdouble : 2 * (P.sGSq : ℝ) *
      (1 + (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2) ≤ (P.sSq : ℝ))
    (R : _root_.Matrix (Fin m) (Fin P.n × Fin P.width) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ (P.mG + 1) ^ P.maxDepth) :
    2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ (P.sSq : ℝ) := by
  have hsq := trapdoorSpectralNorm_sq_le_of_entry_bound R hR
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at hsq
  have hmle : (m : ℝ) ≤ (P.mA : ℝ) := by exact_mod_cast hm
  have h1 : trapdoorSpectralNorm R ^ 2 ≤
      (P.mA : ℝ) * (P.mG : ℝ) * (((P.mG + 1) ^ P.maxDepth : ℕ) : ℝ) ^ 2 :=
    hsq.trans (by rw [show (P.mG : ℝ) = (P.n : ℝ) * (P.width : ℝ) by simp [BGG14Params.mG]]; gcongr)
  exact (by gcongr : 2 * (P.sGSq : ℝ) * (1 + trapdoorSpectralNorm R ^ 2) ≤ _).trans hdouble

private theorem closeTo_hybrid2_hybrid3 {P : BGG14Params} [NeZero P.modulus] {εG : ℝ}
    (hreg : BGG14GaussianRegime P εG)
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC : ∀ C ∈ circuits, C.depth ≤ P.maxDepth ∧ C.eval Boolean.interpretation xStar 0 = false)
    (msg : Bool) :
    CloseTo (hybrid2 P noiseLaw xStar circuits msg) (hybrid3 P noiseLaw xStar circuits msg)
      (((2 * circuits.length : ℝ≥0) * Real.toNNReal
        (mp12SamplePreError P.n P.mA P.width P.tail P.prec P.maxTrials εG εG εG) : ℝ≥0)) := by
  have hq : 1 ≤ P.modulus := NeZero.one_le
  dsimp only [hybrid2, hybrid3, mkHybridView]
  peel_binds Abar Rtop R_A u
  simp only [tagged_mul_padTopTrapdoor_eq]
  refine ((closeTo_mapM
    (ε := (((2 : ℝ≥0) * Real.toNNReal
      (mp12SamplePreError P.n P.mA P.width P.tail P.prec P.maxTrials εG εG εG) : ℝ≥0) : ℝ≥0∞))
    circuits fun C hCm => ?_).bind fun keys _ => CloseTo.refl _).mono ?_
  · have hR_bd : ∀ j p, (R_A j p).natAbs ≤ (P.mG + 1) ^ P.maxDepth := by
      simp only [trapdoorLaw, PMF.mem_support_map_iff, PMF.mem_support_piFin_iff] at R_A_mem
      obtain ⟨v, hv, rfl⟩ := R_A_mem
      intro j p
      have hbd := (ProbComp.mem_support_sampleCenteredBinomial_iff P.trapdoorBound _).mp
        (hv (finProdFinEquiv (j, finProdFinEquiv p)))
      change (v (finProdFinEquiv (j, finProdFinEquiv p))).natAbs ≤ _
      have := hreg.htb; omega
    have hdoubleL := double_gap_of_entry_bound (Nat.le_add_right P.mbar P.mG)
      (by linarith [hreg.hsG5]) hreg.hdouble R_A hR_bd
    set A := mpToModMatrix (taggedMatrixMod P.modulus P.width Abar R_A 1)
    set B := fun idx => Abar * (Rtop idx).map (fun b => (b.toNat : ZMod P.modulus)) -
      if xStar idx then flatGadget P.n P.modulus P.width else 0
    have hB_eq : ∀ i, B i = A * (padTopTrapdoor (Rtop i)).map (Int.cast : ℤ → ZMod P.modulus) -
        if xStar i then flatGadget P.n P.modulus P.width else 0 :=
      fun i => by simp [B, A, tagged_mul_padTopTrapdoor_eq]
    set R_C := evalSim P.modulus P.width B C xStar (fun i => padTopTrapdoor (Rtop i))
    have hpk_eq : evalPk P.modulus P.width B C = A * R_C.map (Int.cast : ℤ → ZMod P.modulus) := by
      simpa only [(hC C hCm).2, Bool.false_eq_true, ↓reduceIte, sub_zero] using
        evalPk_eq_evalSim hq hreg.hqw A B C xStar (fun i => padTopTrapdoor (Rtop i)) hB_eq
    have hdoubleR := double_gap_of_entry_bound le_rfl (by linarith [hreg.hsG5]) hreg.hdouble
      (unflattenTrapdoor R_C) fun r p => by
        simpa only [unflattenTrapdoor, mul_one] using
          (natAbs_evalSim_le B C xStar (fun i => padTopTrapdoor (Rtop i))
            (fun i => natAbs_padTopTrapdoor_le_one (Rtop i)) r (finProdFinEquiv p)).trans
            (Nat.mul_le_mul_right 1 (Nat.pow_le_pow_right (Nat.succ_pos _) (hC C hCm).1))
    have hLR := (closeTo_pptSampleLeft_pptSampleRight hq hreg.hqw Abar R_A R_C u hreg.hsG5
      hdoubleL hdoubleR P.tail P.prec P.maxTrials hreg.hprec hreg.hε0 hreg.hε_half
      hreg.hδG hreg.hηG).map fun k =>
        BGG14Sk.mk ⟨P.attrLen, C⟩ k (List.ofFn fun idx => encodeModMatrix (B idx))
          P.modulus P.n P.width P.mbar
    simpa only [keyGenLeft, keyGenRight, keyGen, mkMpk, encodeModVec, ProbComp.eval_bind,
      ProbComp.eval_pure, addFlatGadgetTable_eq_encodeModMatrix hq,
      decodeModMatrix_evalPkExec hq B C, hpk_eq, PMF.map, Function.comp_def] using hLR
  · simp only [add_zero, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast]
    rw [mul_left_comm, mul_assoc]

private theorem closeTo_hybrid3_hybrid4 (P : BGG14Params) [NeZero P.modulus]
    (hη : 1 ≤ P.trapdoorBound)
    (noiseLaw : PMF (ZMod P.modulus)) (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    CloseTo (hybrid3 P noiseLaw xStar circuits msg) (hybrid4 P noiseLaw xStar circuits msg)
      (primeLhlBound P.n P.mbar P.mG P.modulus) := by
  let cont (A : _root_.Matrix (Fin P.n) (Fin P.mA) (ZMod P.modulus)) : PMF SelectiveView := do
    let Rtop ← PMF.uniformOfFintype (Fin P.attrLen → _root_.Matrix (Fin P.mbar) (Fin P.mG) Bool)
    let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
      if xStar idx then flatGadget P.n P.modulus P.width else 0
    let u ← PMF.uniformOfFintype (Fin P.n → ZMod P.modulus)
    mkHybridView P noiseLaw xStar msg A B u
      (circuits.mapM (keyGenRight P A B u xStar Rtop))
  have h := (closeTo_primeLHL_centeredBinomial P.n P.mbar P.width P.modulus hη).bind
    fun A _ => CloseTo.refl (cont A)
  rw [add_zero] at h
  simpa only [hybrid3, hybrid4, trapdoorLaw, cont, pmf_norm] using h

private theorem closeTo_hybrid4_hybrid5 (P : BGG14Params) [NeZero P.modulus]
    {noiseLaw : PMF (ZMod P.modulus)} {noiseBound : ℕ}
    (hnoise : ∀ e ∈ noiseLaw.support, (ZMod.valMinAbs e).natAbs ≤ noiseBound)
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1)) (msg : Bool) :
    CloseTo (hybrid4 P noiseLaw xStar circuits msg) (hybrid5 P noiseLaw xStar circuits msg)
      ((((P.attrLen * P.mG : ℕ) : ℝ≥0) *
        (((P.mbar * noiseBound : ℕ) : ℝ≥0) / ((2 * P.smudgeBound + 1 : ℕ) : ℝ≥0)) : ℝ≥0)) := by
  dsimp only [hybrid4, hybrid5, mkHybridView]
  peel_binds A Rtop u keys s e0 eu
  simp only [pmf_norm]
  have he0_bd : ∀ c : Fin P.mA, (ZMod.valMinAbs (e0 c)).natAbs ≤ noiseBound := fun c =>
    hnoise (e0 c) ((PMF.mem_support_piFin_iff _ _).mp e0_mem c)
  let shift (k : Fin (P.attrLen * P.mG)) : ℤ :=
    (fun r : Fin P.mA => ZMod.valMinAbs (e0 r)) ⬝ᵥ
      fun r => padTopTrapdoor (Rtop (finProdFinEquiv.symm k).1) r (finProdFinEquiv.symm k).2
  have hshift_bd (k : Fin (P.attrLen * P.mG)) : (shift k).natAbs ≤ P.mbar * noiseBound := by
    dsimp only [shift, dotProduct]; rw [Fin.sum_univ_add]
    have hzero : ∑ r : Fin P.mG, ZMod.valMinAbs (e0 (Fin.natAdd P.mbar r)) *
        padTopTrapdoor (Rtop (finProdFinEquiv.symm k).1) (Fin.natAdd P.mbar r)
          (finProdFinEquiv.symm k).2 = 0 := Finset.sum_eq_zero fun r _ => by simp [padTopTrapdoor]
    rw [hzero, add_zero]
    refine (Int.natAbs_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ : Fin P.mbar => noiseBound) fun r _ => ?_).trans_eq (by simp))
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (he0_bd _) (natAbs_padTopTrapdoor_le_one _ _ _)).trans_eq (Nat.mul_one _)
  have hsm : CloseTo
      (PMF.piFin fun _ : Fin (P.attrLen * P.mG) => uniformBox1D P.smudgeBound)
      (PMF.piFin fun k : Fin (P.attrLen * P.mG) => (uniformBox1D P.smudgeBound).map (· + shift k))
      (((P.attrLen * P.mG : ℕ) : ℝ≥0∞) *
        (((P.mbar * noiseBound : ℕ) : ℝ≥0) / ((2 * P.smudgeBound + 1 : ℕ) : ℝ≥0) : ℝ≥0)) :=
    CloseTo.piFin fun k => by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        (PrimeLWE.smudging_uniformBox1D_closeTo P.smudgeBound (P.mbar * noiseBound)
          (shift k) (hshift_bd k)).symm
  let B := fun idx => A * (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus) -
    if xStar idx then flatGadget P.n P.modulus P.width else 0
  let mkView (v : Fin (P.attrLen * P.mG) → ℤ) : SelectiveView :=
    ⟨mkMpk P A B u, keys, mkCt P xStar (s ᵥ* A + e0)
      (fun idx => s ᵥ* (B idx + if xStar idx then flatGadget P.n P.modulus P.width else 0) +
        fun j => (v (finProdFinEquiv (idx, j)) : ZMod P.modulus))
      (s ⬝ᵥ u + eu + if msg then ((P.modulus / 2 : ℕ) : ZMod P.modulus) else 0)⟩
  convert (hsm.map mkView).mono ?_ using 1
  · rw [boxErrorLaw, PMF.bind_map]; rfl
  · rw [PMF.piFin_map, boxErrorLaw, PMF.map_comp, PMF.bind_map]
    refine congrArg (PMF.map · _) (funext fun v => congrArg (SelectiveView.mk _ keys)
      (congrArg (fun cB => mkCt P xStar (s ᵥ* A + e0) cB _) (funext fun idx => funext fun j => ?_)))
    have hsh : (shift (finProdFinEquiv (idx, j)) : ZMod P.modulus) =
        (e0 ᵥ* (padTopTrapdoor (Rtop idx)).map (Int.cast : ℤ → ZMod P.modulus)) j := by
      dsimp only [shift]; rw [finProdFinEquiv.symm_apply_apply]
      simp [dotProduct, _root_.Matrix.vecMul, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs]
    simp only [B, sub_add_cancel, Pi.add_apply, Int.cast_add, hsh, _root_.Matrix.add_vecMul,
      _root_.Matrix.vecMul_vecMul]; abel
  · simp only [ENNReal.coe_mul, ENNReal.coe_natCast]; exact le_rfl

/-- Concrete 5-hop statistical closeness between the static (non-adaptive) selective multi-key
IND-CPA real view `selectiveViewReal` (`H0`) and the LWE-ready hybrid `hybrid5` (`H5`), where both
the challenge attribute `xStar` and the queried policy-circuit list `circuits` are fixed prior to
`setup`, bounded explicitly by `bgg14StatErr`. -/
theorem staticSelectiveINDCPA_concrete_stat_closeTo {P : BGG14Params} [NeZero P.modulus]
    {εG : ℝ} (hreg : BGG14GaussianRegime P εG)
    {sampleNoise : ProbComp (ZMod P.modulus)} {noiseLaw : PMF (ZMod P.modulus)}
    {noiseBound : ℕ} {noiseTvErr : ℝ≥0}
    (hnoise_close : CloseTo (ProbComp.eval sampleNoise) noiseLaw noiseTvErr)
    (hnoise_bd : ∀ e ∈ noiseLaw.support, (ZMod.valMinAbs e).natAbs ≤ noiseBound)
    (xStar : Fin P.attrLen → Bool)
    (circuits : List (Circuit Boolean.signature P.attrLen 1))
    (hC : ∀ C ∈ circuits, C.depth ≤ P.maxDepth ∧ C.eval Boolean.interpretation xStar 0 = false)
    (msg : Bool) :
    CloseTo (ProbComp.eval (selectiveViewReal P sampleNoise xStar circuits msg))
      (hybrid5 P noiseLaw xStar circuits msg)
      (bgg14StatErr P circuits.length noiseBound noiseTvErr εG) := by
  have h01 := closeTo_real_hybrid1 hnoise_close xStar circuits msg
  have h12 := closeTo_hybrid1_hybrid2 P noiseLaw xStar circuits msg
  have h23 := closeTo_hybrid2_hybrid3 hreg noiseLaw xStar circuits hC msg
  have h34 := closeTo_hybrid3_hybrid4 P hreg.hη noiseLaw xStar circuits msg
  have h45 := closeTo_hybrid4_hybrid5 P hnoise_bd xStar circuits msg
  game_trans using [h01, h12, h23, h34, h45]
  simp only [bgg14StatErr, ENNReal.coe_add]
  exact le_rfl

end Cslib.Crypto.AdvancedEnc.BGG14
