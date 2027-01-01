/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.Resilience
public import CslibFrontier.Probability.Resilience.DesignTribes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.Braverman.Resilience
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Finset.PowersetCard
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.KWiseIndependent.Restriction
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-uniform monotone depth-3 resilient circuits from Reed-Solomon coset unions

Constructs negation-free monotone depth-3 circuits over `Unbounded.signature` that are almost
balanced and resilient under polylogarithmic independence, formalizing the Reed-Solomon
coset-union construction of Raghu Meka (*Explicit resilient functions matching Ajtai-Linial*,
SODA 2017, arXiv:1509.00092, Section 7.1) and the non-uniform circuit-complexity, bias, and
resilience steps toward [ChattopadhyayZuckerman2019], Theorems 3 and 4 (Annals 189(3), pp. 660-661).
The prime modulus is chosen via Bertrand's postulate. Polynomial-time Turing-machine / Word-RAM
uniformity of the parameter search and circuit family is not yet proved here (tracked in #895 and
#3041); `RSResilientWitness` and `RSResilientWitness.circuit` expose the concrete circuit family
for downstream uniformity certification.

## Main definitions

* `Cslib.Circuits.Boolean.RSResilientParams`, `RSResilientParams.toEquiPartitionFamily`,
  `RSResilientParams.rsResilientCircuit`, `Cslib.Circuits.Boolean.wirePadFun`,
  `Cslib.Circuits.Boolean.RSResilientWitness`, `RSResilientWitness.circuit`.

## Main results

* `RSResilientParams.eval_rsResilientCircuit`, `size_rsResilientCircuit`,
  `depth_rsResilientCircuit_le`, `fanInAtMost_rsResilientCircuit`,
  `noNegation_rsResilientCircuit`, `isDesign_rsPartitionFamily` (Meka 2017, Lemma 7.1),
  `isKWiseIndependentHash_rsShiftFin`, `isLoadBalancing_rsPartitionFamily` (Meka 2017, Lemma 7.2),
  `rsResilient_kWise_bias_and_resilience`.
* `Braverman.isKWiseResilient_rsResilient`, `Braverman.abs_sum_bitVal_rsResilient_sub_half_le`.
* `exists_rsResilientWitness`, `RSResilientWitness.bias_le_inv_rpow`,
  `RSResilientWitness.kWiseResilient_wirePadFun`, `exists_rsResilientCircuit_kWise`,
  `exists_rsResilientCircuit_uniformDist` (non-uniform circuit steps toward Meka 2017 Corollary 7.4
  and Chattopadhyay-Zuckerman 2019 Theorems 3 and 4; polynomial-time uniformity is tracked in #895
  and #3041).

## References

* [E. Chattopadhyay, D. Zuckerman, *Explicit two-source extractors and resilient
  functions*][ChattopadhyayZuckerman2019], Theorems 3 and 4 (Annals 189(3), pp. 660-661).
* [M. Braverman, *Polylogarithmic independence fools AC⁰ circuits*][Braverman2010]
* [S. P. Vadhan, *Pseudorandomness*, Section 3.5.5][Vadhan2012]
* R. Meka, *Explicit resilient functions matching Ajtai-Linial*, SODA 2017 (arXiv:1509.00092),
  Section 7.1 (Lemmas 7.1-7.3 and Corollary 7.4).
* Directly imported in-repo modules authored by Karn Seth (`Probability.Resilience`,
  `Computability.Circuit.Boolean.Braverman.Resilience`, `Foundations.Data.ZMod.Basic`), OpenAI
  (`Foundations.Data.ZMod.Basic`), Olivia Daniels (`Foundations.Data.Nat.NthRootGrowth`),
  Erik Demaine (`Foundations.Algebra.Polynomial.RootCount`), and Renfei Zhou
  (`Probability.PMF.Expect`, `Foundations.Data.Finset.PowersetCard`,
  `Probability.KWiseIndependent.Restriction`).
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Probability Polynomial
open scoped BigOperators

/-! ### Negation-free unbounded fan-in circuits -/

/-- Continuing a negation-free program by another negation-free program stays negation-free. -/
private theorem noNegation_append {n k g₁ g₂ : ℕ} {p : Program Unbounded.signature n g₁}
    {feed : Fin k → Wire n g₁} {q : Program Unbounded.signature k g₂}
    (hp : ∀ idx, (p.lines idx).op ≠ .not) (hq : ∀ idx, (q.lines idx).op ≠ .not) :
    ∀ idx, ((p.append feed q).lines idx).op ≠ .not := by
  induction q with
  | empty => exact hp
  | gate q line ih =>
    refine Fin.lastCases ?_ fun j => ?_
    · simpa only [Program.append, Program.lines_gate_last, Line.mapWires] using hq (Fin.last _)
    · simpa only [Program.append, Program.lines_gate_castSucc, Line.mapWires] using
        ih (fun i => by
          simpa only [Program.lines_gate_castSucc, Line.mapWires] using hq i.castSucc) j

/-- Parallel `Circuit.pi` preserves negation-freedom. -/
private theorem noNegation_pi {n m : ℕ} {cs : Fin m → Circuit Unbounded.signature n 1}
    (h : ∀ j idx, ((cs j).program.lines idx).op ≠ .not) :
    ∀ idx, ((Circuit.pi cs).program.lines idx).op ≠ .not := by
  induction m with
  | zero => exact fun idx => idx.elim0
  | succ m ih => exact noNegation_append (ih fun j => h j.castSucc) (h (Fin.last m))

/-- A single-gate circuit whose operation is not `.not` is negation-free. -/
private theorem noNegation_oneGate {n : ℕ} (op : Unbounded.Op)
    (args : Fin (Unbounded.signature.Arity op) → Fin n) (hop : op ≠ Unbounded.Op.not) :
    ∀ idx, ((Circuit.oneGate (σ := Unbounded.signature) op args).program.lines idx).op ≠
      Unbounded.Op.not := fun ⟨0, _⟩ => hop

/-! ### Reed-Solomon coset-union partition family and depth-3 monotone circuit -/

/-- Parameter bundle for the Reed-Solomon coset-union design-tribes construction over `ZMod p`. -/
structure RSResilientParams where
  /-- Prime modulus `p` (number of blocks per partition). -/
  p : ℕ
  /-- Block width `w`. -/
  w : ℕ
  /-- Independence parameter `ℓ` of the degree-`≤ ℓ` base family. -/
  ℓ : ℕ
  /-- Number of higher-degree coset-index digits `kG` (`mG ≤ p ^ kG`). -/
  kG : ℕ
  /-- Number of cosets `mG` (`numParts = mG * p ^ ℓ`). -/
  mG : ℕ

namespace RSResilientParams

variable (P : RSResilientParams)

/-- Input length `n_0 = p * w` of the unpadded construction. -/
abbrev inputLen : ℕ := P.p * P.w

/-- Total number of partitions `u = mG * p ^ ℓ`. -/
abbrev numParts : ℕ := P.mG * P.p ^ P.ℓ

/-- Maximum degree `ℓ + kG` of the shift polynomials. -/
abbrev degreeBound : ℕ := P.ℓ + P.kG

/-- The `j`-th base-`p` digit of coset index `g`. -/
@[expose] def cosetDigit (g : Fin P.mG) (j : Fin P.kG) : ℕ := (g.val / P.p ^ j.val) % P.p

/-- Equivalence indexing partitions `Fin numParts` by coset and `ℓ`-tuple over `Fin p`. -/
@[expose] def partEquiv : Fin P.numParts ≃ Fin P.mG × (Fin P.ℓ → Fin P.p) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)

/-- Evaluation point `(k + 1 : ZMod p)` for column `k : Fin w`. -/
@[expose] def evalPt (k : Fin P.w) : ZMod P.p := ((k.val + 1 : ℕ) : ZMod P.p)

/-- When `w ≤ p`, `evalPt` is injective on `Fin w`. -/
theorem evalPt_injective (hw : P.w ≤ P.p) : Function.Injective P.evalPt := fun k₁ k₂ h => by
  have : NeZero P.p := ⟨(Nat.zero_lt_of_lt (lt_of_lt_of_le k₁.isLt hw)).ne'⟩
  have hcast : (k₁.val : ZMod P.p) = (k₂.val : ZMod P.p) := by
    simpa only [evalPt, Nat.cast_add, Nat.cast_one, add_left_inj] using h
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega : k₁.val < P.p),
    ZMod.val_natCast_of_lt (by omega : k₂.val < P.p)] at hval
  exact Fin.ext hval

/-- When `w < p`, every evaluation point `evalPt k` is nonzero in `ZMod p`. -/
theorem evalPt_ne_zero (hw : P.w < P.p) (k : Fin P.w) : P.evalPt k ≠ 0 := fun h => by
  have : NeZero P.p := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [evalPt, ZMod.val_natCast_of_lt (by omega : k.val + 1 < P.p), ZMod.val_zero] at hval
  omega

/-- Raw zero-constant shift polynomial evaluated at `evalPt k`. -/
@[expose] def rsShiftRaw (g : Fin P.mG) (a : Fin P.ℓ → Fin P.p) (k : Fin P.w) : ZMod P.p :=
  (∑ r : Fin P.ℓ, ((a r).val : ZMod P.p) * P.evalPt k ^ (r.val + 1)) +
    ∑ j : Fin P.kG, (P.cosetDigit g j : ZMod P.p) * P.evalPt k ^ (P.ℓ + 1 + j.val)

/-- Shift function indexed by partition `α : Fin P.numParts` and column `k : Fin P.w`. -/
@[expose] def rsShift (α : Fin P.numParts) (k : Fin P.w) : ZMod P.p :=
  P.rsShiftRaw (P.partEquiv α).1 (P.partEquiv α).2 k

/-- `Fin P.p`-valued shift function for `0 < P.p`. -/
@[expose] def rsShiftFin (hp : 0 < P.p) (α : Fin P.numParts) (k : Fin P.w) : Fin P.p :=
  letI : NeZero P.p := ⟨hp.ne'⟩
  (ZMod.finEquiv P.p).symm (P.rsShift α k)

/-- Input coordinate selected by partition `α`, block `j`, and column `k`. -/
@[expose] def rsBlockIdx (hp : 0 < P.p) (α : Fin P.numParts) (j : Fin P.p) (k : Fin P.w) :
    Fin P.inputLen :=
  letI : NeZero P.p := ⟨hp.ne'⟩
  finProdFinEquiv ((ZMod.finEquiv P.p).symm (P.rsShift α k + ZMod.finEquiv P.p j), k)

/-- `k ↦ rsBlockIdx hp α j k` is injective because the second projection recovers `k`. -/
theorem rsBlockIdx_injective (hp : 0 < P.p) (α : Fin P.numParts) (j : Fin P.p) :
    Function.Injective (P.rsBlockIdx hp α j) := fun _ _ h => by
  simpa only [rsBlockIdx, Function.comp_apply, Equiv.symm_apply_apply] using
    congrArg (Prod.snd ∘ finProdFinEquiv.symm) h

/-- The `j`-th block of partition `α`. -/
@[expose] def rsBlock (hp : 0 < P.p) (α : Fin P.numParts) (j : Fin P.p) : Finset (Fin P.inputLen) :=
  univ.image (P.rsBlockIdx hp α j)

/-- Induced `EquiPartitionFamily` of `P.numParts` partitions into `P.p` blocks of size `P.w`. -/
@[expose] def toEquiPartitionFamily (hp : 0 < P.p) : EquiPartitionFamily (Fin P.inputLen) where
  numParts := P.numParts
  numBlocks := P.p
  width := P.w
  block := P.rsBlock hp
  card_block α j := by
    rw [rsBlock, card_image_of_injective _ (P.rsBlockIdx_injective hp α j), card_univ,
      Fintype.card_fin]
  disjoint_block α j₁ j₂ hne := disjoint_left.mpr fun _ hi₁ hi₂ => by
    have : NeZero P.p := ⟨hp.ne'⟩
    obtain ⟨k₁, _, rfl⟩ := mem_image.mp hi₁
    obtain ⟨k₂, _, hk₂⟩ := mem_image.mp hi₂
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hk₂)
    exact hne ((ZMod.finEquiv P.p).injective (add_left_cancel ((ZMod.finEquiv P.p).symm.injective
      hr.symm)))
  cover α i := by
    have : NeZero P.p := ⟨hp.ne'⟩
    rcases h : finProdFinEquiv.symm i with ⟨r, k⟩
    refine ⟨(ZMod.finEquiv P.p).symm (ZMod.finEquiv P.p r - P.rsShift α k),
      mem_image.mpr ⟨k, mem_univ k, ?_⟩⟩
    simp only [rsBlockIdx, RingEquiv.apply_symm_apply, add_sub_cancel, RingEquiv.symm_apply_apply]
    exact (congrArg finProdFinEquiv h.symm).trans (finProdFinEquiv.apply_symm_apply i)

/-- The design-tribes Boolean function induced by `P`. -/
@[expose] def rsResilient (hp : 0 < P.p) : BitString P.inputLen → Bool :=
  (P.toEquiPartitionFamily hp).designTribes

/-- Layer-1 AND gate for block `(α, j)`. -/
@[expose] def rsBlockCircuit (hp : 0 < P.p) (α : Fin P.numParts) (j : Fin P.p) :
    Circuit Unbounded.signature P.inputLen 1 :=
  Circuit.oneGate (Unbounded.Op.and P.w) (P.rsBlockIdx hp α j)

/-- Layer-2 OR-of-AND circuit for partition `α`. -/
@[expose] def rsPartCircuit (hp : 0 < P.p) (α : Fin P.numParts) :
    Circuit Unbounded.signature P.inputLen 1 :=
  (Circuit.oneGate (Unbounded.Op.or P.p) id).comp (Circuit.pi fun j => P.rsBlockCircuit hp α j)

/-- Depth-3 negation-free `AND-OR-AND` circuit computing `P.rsResilient hp`. -/
@[expose] def rsResilientCircuit (hp : 0 < P.p) : Circuit Unbounded.signature P.inputLen 1 :=
  (Circuit.oneGate (Unbounded.Op.and P.numParts) id).comp (Circuit.pi fun α => P.rsPartCircuit hp α)

/-- `rsResilientCircuit hp` evaluates to `rsResilient hp`. -/
@[simp, scoped grind =]
theorem eval_rsResilientCircuit (hp : 0 < P.p) (x : BitString P.inputLen) :
    (P.rsResilientCircuit hp).eval Unbounded.interpretation x 0 = P.rsResilient hp x := by
  rw [Bool.eq_iff_iff, rsResilient, EquiPartitionFamily.designTribes_eq_true_iff]
  simp only [rsResilientCircuit, rsPartCircuit, rsBlockCircuit, circuit_simps,
    Unbounded.interpretation_and, Unbounded.interpretation_or, id_eq, decide_eq_true_eq,
    EquiPartitionFamily.partitionTribes_eq_true_iff, toEquiPartitionFamily, rsBlock, mem_image,
    mem_univ, true_and, forall_exists_index]
  exact forall_congr' fun _ => exists_congr fun _ => ⟨fun h _ _ e => e ▸ h _, fun h _ => h _ _ rfl⟩

/-- Exact gate count of `rsResilientCircuit hp`: `numParts * (p + 1) + 1`. -/
@[simp, scoped grind =]
theorem size_rsResilientCircuit (hp : 0 < P.p) :
    (P.rsResilientCircuit hp).size = P.numParts * (P.p + 1) + 1 := by
  simp [rsResilientCircuit, rsPartCircuit, rsBlockCircuit]

/-- `rsResilientCircuit hp` has depth at most 3. -/
@[circuit_bound]
theorem depth_rsResilientCircuit_le (hp : 0 < P.p) : (P.rsResilientCircuit hp).depth ≤ 3 := by
  circuit_bound [rsResilientCircuit, rsPartCircuit, rsBlockCircuit]

scoped grind_pattern depth_rsResilientCircuit_le => (P.rsResilientCircuit hp).depth

/-- `rsResilientCircuit hp` has fan-in at most `max numParts (max p w)`. -/
theorem fanInAtMost_rsResilientCircuit (hp : 0 < P.p) :
    (P.rsResilientCircuit hp).FanInAtMost (max P.numParts (max P.p P.w)) :=
  ((Circuit.fanInAtMost_oneGate _ _ _).2 (le_max_left _ _)).comp (Circuit.fanInAtMost_pi fun _ =>
    ((Circuit.fanInAtMost_oneGate _ _ _).2 ((le_max_left _ _).trans (le_max_right _ _))).comp
      (Circuit.fanInAtMost_pi fun _ =>
        (Circuit.fanInAtMost_oneGate _ _ _).2 ((le_max_right _ _).trans (le_max_right _ _))))

/-- `rsResilientCircuit hp` contains no negation gates. -/
theorem noNegation_rsResilientCircuit (hp : 0 < P.p) :
    ∀ k, ((P.rsResilientCircuit hp).program.lines k).op ≠ Unbounded.Op.not :=
  noNegation_append (noNegation_pi fun _ => noNegation_append
    (noNegation_pi fun _ => noNegation_oneGate _ _ (by simp)) (noNegation_oneGate _ _ (by simp)))
    (noNegation_oneGate _ _ (by simp))

/-- `P.rsResilient hp` is monotone. -/
theorem monotone_rsResilient (hp : 0 < P.p) : Monotone (P.rsResilient hp) :=
  (P.toEquiPartitionFamily hp).monotone_designTribes

/-! ### Design property (Meka 2017, Lemma 7.1) -/

/-- Difference polynomial between blocks `(α, j₁)` and `(β, j₂)` over `ZMod P.p`. -/
private noncomputable def rsShiftDiffPoly (α β : Fin P.numParts) (j₁ j₂ : Fin P.p) :
    (ZMod P.p)[X] :=
  let pa₁ := P.partEquiv α
  let pa₂ := P.partEquiv β
  C ((j₁.val : ZMod P.p) - (j₂.val : ZMod P.p)) +
    (∑ r : Fin P.ℓ, C (((pa₁.2 r).val : ZMod P.p) - ((pa₂.2 r).val : ZMod P.p)) *
      X ^ (r.val + 1)) +
    ∑ j : Fin P.kG, C ((P.cosetDigit pa₁.1 j : ZMod P.p) - (P.cosetDigit pa₂.1 j : ZMod P.p)) *
      X ^ (P.ℓ + 1 + j.val)

/-- `rsShiftDiffPoly` has degree at most `P.degreeBound = P.ℓ + P.kG`. -/
private theorem natDegree_rsShiftDiffPoly_le (α β : Fin P.numParts) (j₁ j₂ : Fin P.p) :
    (P.rsShiftDiffPoly α β j₁ j₂).natDegree ≤ P.degreeBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    dsimp only [degreeBound] at hm
    simp only [rsShiftDiffPoly, coeff_add, coeff_C, show m ≠ 0 by omega, ↓reduceIte, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_zero fun r _ => ite_eq_right (by omega),
      sum_eq_zero fun j _ => ite_eq_right (by omega), add_zero]

/-- For distinct partitions `α ≠ β` and `mG ≤ p ^ kG`, `rsShiftDiffPoly α β j₁ j₂ ≠ 0`. -/
private theorem rsShiftDiffPoly_ne_zero (hmG : P.mG ≤ P.p ^ P.kG)
    {α β : Fin P.numParts} (hne : α ≠ β) (j₁ j₂ : Fin P.p) :
    P.rsShiftDiffPoly α β j₁ j₂ ≠ 0 := by
  have hp : 0 < P.p := Nat.zero_lt_of_lt j₁.isLt
  have : NeZero P.p := ⟨hp.ne'⟩
  intro hq0
  refine hne (P.partEquiv.injective (Prod.ext ?_ ?_))
  · refine Fin.ext (congrArg (Fin.val (n := P.p ^ P.kG)) (finFunctionFinEquiv.symm.injective
      (a₁ := (⟨(P.partEquiv α).1.val,
        lt_of_lt_of_le (P.partEquiv α).1.isLt hmG⟩ : Fin (P.p ^ P.kG)))
      (a₂ := (⟨(P.partEquiv β).1.val,
        lt_of_lt_of_le (P.partEquiv β).1.isLt hmG⟩ : Fin (P.p ^ P.kG)))
      (funext fun j₀ => Fin.ext ?_)))
    rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
    have hc := congrArg (fun q => q.coeff (P.ℓ + 1 + j₀.val)) hq0
    simp only [rsShiftDiffPoly, coeff_add, coeff_C, show P.ℓ + 1 + j₀.val ≠ 0 by omega,
      ↓reduceIte, zero_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [sum_eq_zero fun r _ => ite_eq_right (by omega), zero_add,
      sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h => hj (Fin.ext (by omega))) (by simp),
      ite_eq_left rfl] at hc
    have hval := congrArg ZMod.val (sub_eq_zero.mp hc)
    dsimp only [cosetDigit] at hval
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] at hval
  · refine funext fun r₀ => Fin.ext ?_
    have hc := congrArg (fun q => q.coeff (r₀.val + 1)) hq0
    simp only [rsShiftDiffPoly, coeff_add, coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [sum_eq_single r₀ (fun r _ hr => ite_eq_right fun h => hr (Fin.ext (by omega))) (by simp),
      sum_eq_zero fun j _ => ite_eq_right (by omega), ite_eq_left rfl, add_zero] at hc
    have hval := congrArg ZMod.val (sub_eq_zero.mp hc)
    rwa [ZMod.val_natCast_of_lt ((P.partEquiv α).2 r₀).isLt,
      ZMod.val_natCast_of_lt ((P.partEquiv β).2 r₀).isLt] at hval

/-- **Design property of the Reed-Solomon coset-union family** (Meka 2017, Lemma 7.1):
for prime `p ≥ w` and `mG ≤ p ^ kG`, the family is a `(w - (ℓ + kG))`-design. -/
theorem isDesign_rsPartitionFamily (hp : Nat.Prime P.p) (hw : P.w ≤ P.p)
    (hmG : P.mG ≤ P.p ^ P.kG) :
    (P.toEquiPartitionFamily hp.pos).IsDesign (P.w - P.degreeBound) := by
  have : Fact P.p.Prime := ⟨hp⟩
  intro (α : Fin P.numParts) (β : Fin P.numParts) hne (j₁ : Fin P.p) (j₂ : Fin P.p)
  dsimp only [toEquiPartitionFamily]
  by_cases hd : P.degreeBound ≤ P.w
  · rw [Nat.sub_sub_self hd]
    let S : Finset (Fin P.w) :=
      univ.filter fun k => P.rsBlockIdx hp.pos α j₁ k ∈ P.rsBlock hp.pos β j₂
    have hcard : #(P.rsBlock hp.pos α j₁ ∩ P.rsBlock hp.pos β j₂) ≤ #S :=
      card_le_card_of_injOn (fun i => (finProdFinEquiv.symm i).2)
        (fun i hi => by
          obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_inter.mp (mem_coe.mp hi)).1
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by
            simpa only [rsBlockIdx, Equiv.symm_apply_apply] using
              (mem_inter.mp (mem_coe.mp hi)).2⟩))
        fun i₁ hi₁ i₂ hi₂ h => by
          obtain ⟨k₁, _, rfl⟩ := mem_image.mp (mem_inter.mp (mem_coe.mp hi₁)).1
          obtain ⟨k₂, _, rfl⟩ := mem_image.mp (mem_inter.mp (mem_coe.mp hi₂)).1
          exact congrArg (P.rsBlockIdx hp.pos α j₁) (by
            simpa only [rsBlockIdx, Equiv.symm_apply_apply] using h)
    refine hcard.trans ((card_le_natDegree_of_injOn_eval_eq_zero
      (P.rsShiftDiffPoly_ne_zero hmG hne j₁ j₂)
      (P.evalPt_injective hw).injOn fun k hk => ?_).trans
        (P.natDegree_rsShiftDiffPoly_le α β j₁ j₂))
    obtain ⟨k', _, hk'⟩ := mem_image.mp (mem_filter.mp hk).2
    obtain ⟨hr, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective hk')
    have hsum := (ZMod.finEquiv P.p).symm.injective hr
    simp only [ZMod.finEquiv_eq_natCast] at hsum
    have hse {ι' : Type} (s : Finset ι') (f : ι' → (ZMod P.p)[X]) :
        (∑ i ∈ s, f i).eval (P.evalPt k') = ∑ i ∈ s, (f i).eval (P.evalPt k') :=
      map_sum (Polynomial.evalRingHom (P.evalPt k')) f s
    dsimp only [rsShiftDiffPoly]
    rw [eval_add, eval_add, eval_C, hse, hse]
    simp only [eval_mul, eval_C, eval_pow, eval_X, rsShift, rsShiftRaw, sub_mul,
      sum_sub_distrib] at hsum ⊢
    linear_combination -hsum
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd), Nat.sub_zero]
    exact (card_le_card inter_subset_left).trans_eq
      ((P.toEquiPartitionFamily hp.pos).card_block α j₁)

/-! ### `ℓ`-wise independence and load balancing (Meka 2017, Lemma 7.2) -/

/-- The `Fin P.p`-valued Reed-Solomon coset-union shift family `P.rsShiftFin` is `P.ℓ`-wise
independent. -/
theorem isKWiseIndependentHash_rsShiftFin (hp : Nat.Prime P.p) (hw : P.w < P.p) (hmG : 0 < P.mG) :
    IsKWiseIndependentHash P.ℓ (P.rsShiftFin hp.pos) := by
  have : Fact P.p.Prime := ⟨hp⟩
  have : Nonempty (Fin P.mG) := ⟨⟨0, hmG⟩⟩
  have hcoset (g : Fin P.mG) :
      IsKWiseIndependentHash P.ℓ (fun a : Fin P.ℓ → Fin P.p => P.rsShiftRaw g a) := by
    let c (k : Fin P.w) : ZMod P.p :=
      ∑ j : Fin P.kG, (P.cosetDigit g j : ZMod P.p) * P.evalPt k ^ (P.ℓ + 1 + j.val)
    let perm (k : Fin P.w) : Equiv.Perm (ZMod P.p) :=
      (Equiv.mulLeft₀ (P.evalPt k) (P.evalPt_ne_zero hw k)).trans (Equiv.addRight (c k))
    have hfun : (fun a k => perm k (polynomialHash (fun r => ZMod.finEquiv P.p (a r))
        (P.evalPt k))) = fun a => P.rsShiftRaw g a := funext fun a => funext fun k => by
      change P.evalPt k * polynomialHash (fun r => ZMod.finEquiv P.p (a r)) (P.evalPt k) + c k =
        P.rsShiftRaw g a k
      simp only [c, polynomialHash, rsShiftRaw, Finset.mul_sum, ZMod.finEquiv_eq_natCast]
      exact congrArg (· + _) (sum_congr rfl fun r _ => by rw [pow_succ', mul_left_comm])
    exact hfun ▸ (((isKWiseIndependentHash_polynomialHash (F := ZMod P.p) P.ℓ).comp
        (P.evalPt_injective hw.le)).coordwise_perm perm).comp_seedEquiv
      (Equiv.piCongrRight fun _ => (ZMod.finEquiv P.p).toEquiv)
  exact ((IsKWiseIndependentHash.mixture hcoset).comp_seedEquiv P.partEquiv).map_equiv
    (ZMod.finEquiv P.p).symm.toEquiv

/-- Pointwise bound `(if 1 ≤ m then 2 ^ m else 0) ≤ 2 ^ (ℓ - 1) * m + 2 ^ w * C(m, ℓ)`. -/
private theorem two_pow_indicator_le_linear_add_choose {m w ℓ : ℕ} (hmw : m ≤ w) (hℓ : 1 ≤ ℓ) :
    (if 1 ≤ m then (2 : ℝ) ^ m else 0) ≤
      (2 : ℝ) ^ (ℓ - 1) * (m : ℝ) + (2 : ℝ) ^ w * (m.choose ℓ : ℝ) := by
  by_cases hm0 : 1 ≤ m
  · rw [ite_eq_left hm0]
    by_cases hml : m < ℓ
    · have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (ℓ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := le_mul_of_one_le_right (show (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) by positivity)
        (by exact_mod_cast hm0 : (1 : ℝ) ≤ m)
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ w * (m.choose ℓ : ℝ) by positivity]
    · nlinarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hmw,
        (by exact_mod_cast Nat.choose_pos (by omega : ℓ ≤ m) : (1 : ℝ) ≤ (m.choose ℓ : ℝ)),
        show (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) * (m : ℝ) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ w by positivity]
  · rw [ite_eq_right hm0]
    positivity

/-- Column-overlap cardinality matches the filter of columns hitting `Q`. -/
private theorem card_inter_rsBlock_eq (hp : 0 < P.p) (Q : Finset (Fin P.inputLen))
    (α : Fin P.numParts) (j : Fin P.p) :
    #(Q ∩ P.rsBlock hp α j) = #{k : Fin P.w | P.rsBlockIdx hp α j k ∈ Q} := by
  refine card_bij (fun i _ => (finProdFinEquiv.symm i).2) (fun i hi => ?_)
    (fun i₁ hi₁ i₂ hi₂ h => ?_) fun k hk => ⟨P.rsBlockIdx hp α j k,
      mem_inter.mpr ⟨(mem_filter.mp hk).2, mem_image.mpr ⟨k, mem_univ k, rfl⟩⟩,
      by simp [rsBlockIdx]⟩
  · obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_inter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by
      simpa only [rsBlockIdx, Equiv.symm_apply_apply] using (mem_inter.mp hi).1⟩
  · obtain ⟨k₁, _, rfl⟩ := mem_image.mp (mem_inter.mp hi₁).2
    obtain ⟨k₂, _, rfl⟩ := mem_image.mp (mem_inter.mp hi₂).2
    exact congrArg (P.rsBlockIdx hp α j)
      (by simpa only [rsBlockIdx, Equiv.symm_apply_apply] using h)

/-- Column-slice cardinalities of `Q ⊆ Fin (p * w)` sum to `#Q`. -/
private theorem sum_card_colSlice_eq (Q : Finset (Fin P.inputLen)) :
    ∑ k : Fin P.w, (#(univ.filter fun r : Fin P.p => finProdFinEquiv (r, k) ∈ Q) : ℝ) =
      (#Q : ℝ) := by
  exact_mod_cast (by
    rw [← card_sigma]
    exact card_bij (fun p _ => finProdFinEquiv (p.2, p.1))
      (fun _ hp => (mem_filter.mp (mem_sigma.mp hp).2).2)
      (fun _ _ _ _ h => let ⟨h2, h1⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
        Sigma.ext h1 (heq_of_eq h2))
      fun i hi => ⟨⟨(finProdFinEquiv.symm i).2, (finProdFinEquiv.symm i).1⟩,
        mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,
          by simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hi⟩⟩,
        finProdFinEquiv.apply_symm_apply i⟩ :
    ∑ k : Fin P.w, #(univ.filter fun r : Fin P.p => finProdFinEquiv (r, k) ∈ Q) = #Q)

/-- Uniform expectation of a single-column hit indicator over `Fin P.p`. -/
private theorem expect_colHit_indicator (hp : 0 < P.p) (Q : Finset (Fin P.inputLen))
    (j : Fin P.p) (k : Fin P.w) :
    letI : NeZero P.p := ⟨hp.ne'⟩
    𝔼 y : Fin P.p, (if finProdFinEquiv ((ZMod.finEquiv P.p).symm
        (ZMod.finEquiv P.p y + ZMod.finEquiv P.p j), k) ∈ Q then (1 : ℝ) else 0) =
      (#(univ.filter fun r : Fin P.p => finProdFinEquiv (r, k) ∈ Q) : ℝ) / P.p := by
  have : NeZero P.p := ⟨hp.ne'⟩
  let e : Fin P.p ≃ Fin P.p := (ZMod.finEquiv P.p).toEquiv.trans
    ((Equiv.addRight (ZMod.finEquiv P.p j)).trans (ZMod.finEquiv P.p).symm.toEquiv)
  exact (Fintype.expect_equiv e _ (fun r => if finProdFinEquiv (r, k) ∈ Q then (1 : ℝ) else 0)
    (fun _ => rfl)).trans (by rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fin])

/-- Expected overlap and `ℓ`-th binomial moment of `#(Q ∩ rsBlock α j)` over uniform `α`. -/
private theorem expect_rsBlock_moments (hp : Nat.Prime P.p) (hw : P.w < P.p) (hℓ : 1 ≤ P.ℓ)
    (hmG : 0 < P.mG) (Q : Finset (Fin P.inputLen)) (j : Fin P.p) :
    (𝔼 α : Fin P.numParts, (#(Q ∩ P.rsBlock hp.pos α j) : ℝ)) = (#Q : ℝ) / P.p ∧
    (𝔼 α : Fin P.numParts, ((#(Q ∩ P.rsBlock hp.pos α j)).choose P.ℓ : ℝ)) ≤
      ((#Q : ℝ) / P.p) ^ P.ℓ := by
  have : NeZero P.p := ⟨hp.pos.ne'⟩
  have hhash := P.isKWiseIndependentHash_rsShiftFin hp hw hmG
  let ind (k : Fin P.w) (y : Fin P.p) : ℝ :=
    if finProdFinEquiv ((ZMod.finEquiv P.p).symm
      (ZMod.finEquiv P.p y + ZMod.finEquiv P.p j), k) ∈ Q then 1 else 0
  let S (α : Fin P.numParts) : Finset (Fin P.w) :=
    univ.filter fun k => P.rsBlockIdx hp.pos α j k ∈ Q
  have hind (α : Fin P.numParts) (k : Fin P.w) :
      ind k (P.rsShiftFin hp.pos α k) = if P.rsBlockIdx hp.pos α j k ∈ Q then 1 else 0 := by
    simp [ind, rsShiftFin, rsBlockIdx]
  simp_rw [P.card_inter_rsBlock_eq hp.pos Q _ j]
  refine ⟨?_, ?_⟩
  · rw [expect_congr rfl fun α _ => (by simp only [hind, sum_boole] :
        ∑ k, ind k (P.rsShiftFin hp.pos α k) = _).symm,
      expect_sum_comm, sum_congr rfl fun k _ => by
        simpa only [prod_singleton] using
          (hhash.expect_prod (T := {k}) (by simpa using hℓ) ind).trans
            (by rw [prod_singleton, P.expect_colHit_indicator hp.pos Q j k]),
      ← sum_div, P.sum_card_colSlice_eq Q]
  · have hpt (α : Fin P.numParts) : ((#(S α)).choose P.ℓ : ℝ) =
        ∑ T ∈ (univ : Finset (Fin P.w)).powersetCard P.ℓ,
          ∏ k ∈ T, ind k (P.rsShiftFin hp.pos α k) := by
      rw [sum_congr rfl fun T _ => show (∏ k ∈ T, ind k (P.rsShiftFin hp.pos α k)) =
          if ∀ k ∈ T, P.rsBlockIdx hp.pos α j k ∈ Q then (1 : ℝ) else 0 by
        simp [hind, prod_boole], sum_boole,
        show ((univ : Finset (Fin P.w)).powersetCard P.ℓ).filter
          (fun T => ∀ k ∈ T, P.rsBlockIdx hp.pos α j k ∈ Q) = (S α).powersetCard P.ℓ from
        ext fun T => by simp [S, subset_iff, and_comm], card_powersetCard]
    rw [expect_congr rfl fun α _ => hpt α, expect_sum_comm,
      sum_congr rfl fun T hT => (hhash.expect_prod (mem_powersetCard.mp hT).2.le ind).trans
        (prod_congr rfl fun k _ => P.expect_colHit_indicator hp.pos Q j k)]
    have hfac := Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le univ
      (fun k : Fin P.w => (#(univ.filter fun r : Fin P.p => finProdFinEquiv (r, k) ∈ Q) : ℝ) / P.p)
      (fun _ _ => by positivity) P.ℓ
    rw [← sum_div, P.sum_card_colSlice_eq Q] at hfac
    exact (le_mul_of_one_le_left (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity)
      (by exact_mod_cast Nat.factorial_pos P.ℓ : (1 : ℝ) ≤ P.ℓ.factorial)).trans hfac

/-- **Load balancing of the Reed-Solomon coset-union family** (Meka 2017, Lemma 7.2). -/
theorem isLoadBalancing_rsPartitionFamily (hp : Nat.Prime P.p) (hw : P.w < P.p)
    (hℓ : 1 ≤ P.ℓ) (q : ℕ) :
    (P.toEquiPartitionFamily hp.pos).IsLoadBalancing q
      ((2 : ℝ) ^ (P.ℓ - 1) + (2 : ℝ) ^ P.w * ((q : ℝ) / P.p) ^ (P.ℓ - 1)) := by
  rcases Nat.eq_zero_or_pos P.mG with hmG0 | hmG
  · intro Q _ j
    have h0 : P.numParts = 0 := by simp [numParts, hmG0]
    simp only [toEquiPartitionFamily]
    rw [sum_eq_zero fun α _ => absurd α.isLt (by omega), h0]
    simp
  rw [(P.toEquiPartitionFamily hp.pos).isLoadBalancing_iff_expect
    (Nat.mul_pos hmG (Nat.pow_pos hp.pos))]
  intro Q hQ j
  dsimp only [toEquiPartitionFamily]
  obtain ⟨hS_lin, hS_ch⟩ := P.expect_rsBlock_moments hp hw hℓ hmG Q j
  have hQle : (#Q : ℝ) / P.p ≤ (q : ℝ) / P.p := by gcongr
  have hch_le : ((#Q : ℝ) / P.p) ^ P.ℓ ≤ ((q : ℝ) / P.p) ^ (P.ℓ - 1) * ((q : ℝ) / P.p) :=
    (pow_le_pow_left₀ (by positivity) hQle P.ℓ).trans_eq
      (by rw [← pow_succ, Nat.sub_add_cancel hℓ])
  have hexp : 𝔼 α : Fin P.numParts, (if ¬ Disjoint Q (P.rsBlock hp.pos α j) then
        (2 : ℝ) ^ #(Q ∩ P.rsBlock hp.pos α j) else 0) ≤
      (2 : ℝ) ^ (P.ℓ - 1) * (𝔼 α, (#(Q ∩ P.rsBlock hp.pos α j) : ℝ)) +
        (2 : ℝ) ^ P.w * (𝔼 α, ((#(Q ∩ P.rsBlock hp.pos α j)).choose P.ℓ : ℝ)) := by
    rw [mul_expect, mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun α _ => ?_
    simp_rw [not_disjoint_iff_nonempty_inter, ← card_pos, Nat.pos_iff_ne_zero,
      ← Nat.one_le_iff_ne_zero]
    exact two_pow_indicator_le_linear_add_choose
      ((P.card_inter_rsBlock_eq hp.pos Q α j).symm ▸
        (card_le_univ _).trans_eq (Fintype.card_fin P.w)) hℓ
  exact hexp.trans (by
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (P.ℓ - 1) by positivity,
      show (0 : ℝ) ≤ (2 : ℝ) ^ P.w by positivity])

/-! ### Concrete non-asymptotic API and Braverman compatibility bridges -/

/-- **Concrete non-asymptotic bias and resilience of the Reed-Solomon coset-union circuit**. -/
theorem rsResilient_kWise_bias_and_resilience (hp : Nat.Prime P.p) (hw : P.w < P.p)
    (hℓ : 1 ≤ P.ℓ) (hmG : P.mG ≤ P.p ^ P.kG)
    {d_trunc q h t : ℕ} {ε_sub : ℝ} (hε : 0 < ε_sub)
    (ht_bias : (136 * max 4 (Nat.ceil (Real.logb 2
      (((d_trunc * P.p : ℕ) : ℝ) ^ 3 / ε_sub))) + 3) * P.w ≤ t)
    (ht_res : (2 * h + 3) * P.w ≤ t) :
    let F := P.toEquiPartitionFamily hp.pos
    let γ := Real.exp (((d_trunc : ℝ) ^ 2 * P.p * P.w) * (2⁻¹ : ℝ) ^ (2 * P.w - P.degreeBound))
    let τ := (2 : ℝ) ^ (P.ℓ - 1) + (2 : ℝ) ^ P.w * ((q : ℝ) / P.p) ^ (P.ℓ - 1)
    let err := ((P.p : ℝ) * (2⁻¹ : ℝ) ^ P.w) ^ (2 * h + 2) / ((2 * h + 2).factorial : ℝ)
    (∀ D : PMF (BitString P.inputLen), IsKWiseIndependent t D →
      |∑ x, (D x).toReal * bitVal ℝ (P.rsResilient hp.pos x) - F.targetBias| ≤
        (γ + 1) * (P.numParts.choose d_trunc : ℝ) * F.missProb ^ d_trunc +
          (γ - 1) * (1 + F.missProb) ^ P.numParts + ((P.numParts + 1 : ℕ) : ℝ) ^ d_trunc * ε_sub) ∧
    IsKWiseResilient t q ((P.numParts : ℝ) * ((1 - (2⁻¹ : ℝ) ^ P.w) ^ (P.p - q) + err) *
      ((2⁻¹ : ℝ) ^ P.w * (τ * (q : ℝ)))) (P.rsResilient hp.pos) := by
  refine ⟨fun D hD => ?_, (P.toEquiPartitionFamily hp.pos).isKWiseResilient_designTribes
    (P.isLoadBalancing_rsPartitionFamily hp hw hℓ q) ht_res⟩
  have hbias := (P.toEquiPartitionFamily hp.pos).abs_bias_designTribes_kWise_le hε
    (P.isDesign_rsPartitionFamily hp hw.le hmG) ht_bias hD
  have hγle : Real.exp (((d_trunc : ℝ) ^ 2 * P.p * P.w) * (2⁻¹ : ℝ) ^ (P.w + (P.w - P.degreeBound)))
      ≤ Real.exp (((d_trunc : ℝ) ^ 2 * P.p * P.w) * (2⁻¹ : ℝ) ^ (2 * P.w - P.degreeBound)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity))
  refine hbias.trans ?_
  have hnn : 0 ≤ (P.numParts.choose d_trunc : ℝ) *
      (P.toEquiPartitionFamily hp.pos).missProb ^ d_trunc :=
    mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (P.toEquiPartitionFamily hp.pos).missProb_mem_Icc.1 _)
  have h1p : 0 ≤ (1 + (P.toEquiPartitionFamily hp.pos).missProb) ^ P.numParts :=
    pow_nonneg (by linarith [(P.toEquiPartitionFamily hp.pos).missProb_mem_Icc.1]) _
  dsimp only [toEquiPartitionFamily] at hnn h1p ⊢
  nlinarith

end RSResilientParams

namespace Braverman

open RSResilientParams

/-- **Braverman bridge (resilience)** for `RSResilientParams.rsResilientCircuit` at depth 3. -/
theorem isKWiseResilient_rsResilient (P : RSResilientParams) (hp : Nat.Prime P.p)
    (hw : P.w < P.p) (hℓ : 1 ≤ P.ℓ) {r q t : ℕ}
    (hsize : 2 * (P.numParts * (P.p + 1) + 1) + 6 ≤ 2 ^ r) (ht : (64 * r) ^ 196 ≤ t) :
    let τ := (2 : ℝ) ^ (P.ℓ - 1) + (2 : ℝ) ^ P.w * ((q : ℝ) / P.p) ^ (P.ℓ - 1)
    IsKWiseResilient t q ((P.numParts : ℝ) * (1 - (2⁻¹ : ℝ) ^ P.w) ^ (P.p - q) *
      ((2⁻¹ : ℝ) ^ P.w * (τ * (q : ℝ))) + 1 / 2 ^ r) (P.rsResilient hp.pos) := by
  rcases Nat.eq_zero_or_pos P.mG with hmG0 | hmG
  · have hconst : P.rsResilient hp.pos = fun _ => true := funext fun x =>
      ((P.toEquiPartitionFamily hp.pos).designTribes_eq_true_iff x).mpr fun α =>
        absurd α.isLt (by simp [toEquiPartitionFamily, numParts, hmG0])
    have hu0 : (P.numParts : ℝ) = 0 := by simp [numParts, hmG0]
    exact fun Q hQ D hD => (hconst ▸ isKWiseResilient_const t q true Q hQ D hD).trans (by
      rw [hu0, zero_mul, zero_mul, zero_add]
      positivity)
  have hr : 2 ≤ r := by
    by_contra h
    have hpow : 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hp_le : P.p ≤ P.numParts :=
    (Nat.le_self_pow (by omega) P.p).trans (Nat.le_mul_of_pos_left _ hmG)
  have hnum_le : P.numParts ≤ P.numParts * (P.p + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hfan : max P.numParts (max P.p P.w) ≤ 2 ^ r - 1 := by omega
  have hf : (fun x => (P.rsResilientCircuit hp.pos).eval Unbounded.interpretation x 0) =
      P.rsResilient hp.pos := funext (P.eval_rsResilientCircuit hp.pos)
  exact hf ▸ isKWiseResilient_of_isResilient (d := 3) hr (P.rsResilientCircuit hp.pos)
    (hf.symm ▸ P.monotone_rsResilient hp.pos) ((P.fanInAtMost_rsResilientCircuit hp.pos).mono hfan)
    ((P.size_rsResilientCircuit hp.pos).symm ▸ hsize) (P.depth_rsResilientCircuit_le hp.pos)
    (hf.symm ▸ (P.toEquiPartitionFamily hp.pos).isResilient_designTribes
      (P.isLoadBalancing_rsPartitionFamily hp hw hℓ q)) ht

/-- **Braverman bridge (bias)** for `RSResilientParams.rsResilientCircuit` at depth 3. -/
theorem abs_sum_bitVal_rsResilient_sub_half_le (P : RSResilientParams) (hp : 0 < P.p)
    {D : PMF (BitString P.inputLen)} {r t : ℕ} {ε₁ : ℝ}
    (hsize : P.numParts * (P.p + 1) + 1 ≤ 2 ^ r) (hw : P.w < 2 ^ r)
    (hbias : |𝔼 x, bitVal ℝ (P.rsResilient hp x) - 1 / 2| ≤ ε₁)
    (ht : (64 * r) ^ 91 ≤ t) (hD : IsKWiseIndependent t D) :
    |∑ x, (D x).toReal * bitVal ℝ (P.rsResilient hp x) - 1 / 2| ≤ ε₁ + 1 / 2 ^ r := by
  rcases Nat.eq_zero_or_pos P.mG with hmG0 | hmG
  · have hconst (x : BitString P.inputLen) : P.rsResilient hp x = true :=
      ((P.toEquiPartitionFamily hp).designTribes_eq_true_iff x).mpr fun α =>
        absurd α.isLt (by simp [toEquiPartitionFamily, numParts, hmG0])
    simp only [hconst, bitVal_true, mul_one, PMF.sum_toReal,
      Fintype.expect_const] at hbias ⊢
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ r by positivity]
  have hnum_pos : 0 < P.numParts := Nat.mul_pos hmG (Nat.pow_pos hp)
  have hnum_le : P.numParts ≤ P.numParts * (P.p + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp_le : P.p + 1 ≤ P.numParts * (P.p + 1) := Nat.le_mul_of_pos_left _ hnum_pos
  have hr : 1 ≤ r := by
    by_contra h
    have hpow : 2 ^ r ≤ 2 ^ 0 := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hfan : max P.numParts (max P.p P.w) ≤ 2 ^ r - 1 := by omega
  simpa only [P.eval_rsResilientCircuit hp] using abs_sum_bitVal_sub_half_le_of_isKWiseIndependent
    (d := 3) hr (P.rsResilientCircuit hp) ((P.fanInAtMost_rsResilientCircuit hp).mono hfan)
    ((P.size_rsResilientCircuit hp).symm ▸ hsize) (P.depth_rsResilientCircuit_le hp)
    (by simpa only [P.eval_rsResilientCircuit hp] using hbias) ht hD

end Braverman

/-! ### Wire-only input padding to arbitrary `n ≥ m` -/

/-- Pad a Boolean function on `m` bits to `n ≥ m` bits by ignoring coordinates `≥ m`. -/
@[expose] def wirePadFun {m n : ℕ} (hm : m ≤ n) (f : BitString m → Bool) : BitString n → Bool :=
  fun x => f fun i => x (Fin.castLE hm i)

/-- Wire-only input padding preserves monotonicity. -/
theorem monotone_wirePadFun {m n : ℕ} (hm : m ≤ n) {f : BitString m → Bool} (hf : Monotone f) :
    Monotone (wirePadFun hm f) := fun _ _ hxy => hf fun i => hxy (Fin.castLE hm i)

/-- Wire-only input padding preserves `t`-independent `(q, ε)`-resilience whenever `q ≤ m`. -/
theorem isKWiseResilient_wirePadFun {m n t q : ℕ} {ε : ℝ} (hm : m ≤ n) (hqm : q ≤ m)
    {f : BitString m → Bool} (hf : IsKWiseResilient t q ε f) :
    IsKWiseResilient t q ε (wirePadFun hm f) := by
  intro Q hQ D hD
  let emb : Fin m ↪ Fin n := (Fin.castLEOrderEmb hm).toEmbedding
  let Q' : Finset (Fin m) := univ.filter fun i => emb i ∈ Q
  have hQ'_card : #Q' ≤ q :=
    (card_le_card_of_injOn emb (fun _ hi => (mem_filter.mp hi).2) emb.injective.injOn).trans_eq hQ
  obtain ⟨Q'', hQ'sub, hQ''card⟩ :=
    exists_superset_card_eq hQ'_card (by simpa only [Fintype.card_fin] using hqm)
  have hund (x : BitString n) :
      IsUndetermined Q (wirePadFun hm f) x ↔ IsUndetermined Q' f (x ∘ emb) := by
    refine ⟨fun ⟨y, z, hy, hz, hne⟩ => ⟨y ∘ emb, z ∘ emb,
      fun i hi => hy _ fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩),
      fun i hi => hz _ fun h => hi (mem_filter.mpr ⟨mem_univ i, h⟩), hne⟩,
      fun ⟨y, z, hy, hz, hne⟩ => ?_⟩
    let extB (u : BitString m) (j : Fin n) : Bool := if h : j.val < m then u ⟨j.val, h⟩ else x j
    have hext (u : BitString m) (hu : ∀ i, i ∉ Q' → u i = x (emb i)) (j : Fin n) (hj : j ∉ Q) :
        extB u j = x j := by
      dsimp only [extB]
      split_ifs with h
      · exact hu ⟨j.val, h⟩ fun h' => hj (by simpa [Q', emb] using h')
      · rfl
    exact ⟨extB y, extB z, hext y hy, hext z hz,
      by simpa only [wirePadFun, extB, Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta] using hne⟩
  have hinfl : coalitionInfluence D Q (wirePadFun hm f) =
      coalitionInfluence (D.map fun x => x ∘ emb) Q' f := by
    rw [coalitionInfluence, coalitionInfluence, Probability.PMF.sum_map_mul]
    exact sum_congr rfl fun x _ => congrArg (_ * ·) (by simp_rw [hund x])
  exact hinfl ▸ (coalitionInfluence_mono _ hQ'sub f).trans
    (hf Q'' hQ''card (D.map fun x => x ∘ emb) (hD.map_comp_embedding emb))

/-! ### Elementary exponential, Bertrand parameter witness, and quantitative bounds -/

/-- `exp (4 * m) ≤ 2 ^ (6 * m)` since `exp 4 ≤ 64 = 2 ^ 6`. -/
private theorem exp_four_mul_le_two_pow_six_mul (m : ℕ) :
    Real.exp (4 * (m : ℝ)) ≤ (2 : ℝ) ^ (6 * m) := by
  have he4 : Real.exp 4 ≤ (2 : ℝ) ^ 6 :=
    (by simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 4 (1 : ℝ) :
      Real.exp 4 = (Real.exp 1) ^ 4).trans_le
      ((pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans (by norm_num))
  rw [show Real.exp (4 * (m : ℝ)) = (Real.exp 4) ^ m by rw [← Real.exp_natCast_mul, mul_comm],
    pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 4).le he4 m

/-- Polynomial-vs-exponential bound `C * w ^ k ≤ 2 ^ (w / 2)` for all large `w`, via
`Nat.eventually_mul_pow_le_two_pow_nthRoot` at `r = 2`. -/
private theorem exists_mul_pow_le_two_pow_half (C k : ℕ) :
    ∃ W : ℕ, ∀ w ≥ W, C * w ^ k ≤ 2 ^ (w / 2) := by
  obtain ⟨W, hW⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_pow_le_two_pow_nthRoot (r := 2) two_pos C k)
  exact ⟨max W 2, fun w hw => (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ w) k)).trans
    ((hW w (le_trans (le_max_left _ _) hw)).trans (Nat.pow_le_pow_right two_pos
      (by_contra fun h => by
        have h1 : (w / 2 + 1) ^ 2 ≤ w := (Nat.pow_le_pow_left (by omega) 2).trans
          (Nat.pow_nthRoot_le (Or.inl two_ne_zero))
        nlinarith [Nat.div_add_mod w 2, Nat.mod_lt w two_pos, le_trans (le_max_right W 2) hw])))⟩

/-- Bertrand upper bound `p ≤ 2 * c₀ * w * 2 ^ w` rewritten as `p * 2 ^ (-w) ≤ 2 * c₀ * w`. -/
private theorem mul_half_pow_le_of_le {p w c₀ : ℕ} (hphi : p ≤ 2 * c₀ * w * 2 ^ w) :
    (p : ℝ) * (2⁻¹ : ℝ) ^ w ≤ 2 * (c₀ : ℝ) * w := by
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  cast_linarith [hphi]

/-- Largest width `w ≥ W₀` with `2 * c₀ * w ^ 2 * 2 ^ w ≤ n`. -/
private theorem exists_width_of_le (c₀ W₀ n : ℕ) (hc : 1 ≤ c₀)
    (hn : 2 * c₀ * W₀ ^ 2 * 2 ^ W₀ ≤ n) :
    ∃ w : ℕ, W₀ ≤ w ∧ 2 * c₀ * w ^ 2 * 2 ^ w ≤ n ∧ n < 2 * c₀ * (w + 1) ^ 2 * 2 ^ (w + 1) := by
  have hex : ∃ m : ℕ, n < 2 * c₀ * (m + 1) ^ 2 * 2 ^ (m + 1) :=
    ⟨n, lt_of_lt_of_le Nat.lt_two_pow_self ((Nat.pow_le_pow_right two_pos (Nat.le_succ n)).trans
      (Nat.le_mul_of_pos_left _ (by nlinarith)))⟩
  refine ⟨Nat.find hex, by_contra fun h => not_lt.mpr ((Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : Nat.find hex + 1 ≤ W₀) 2))
    (Nat.pow_le_pow_right two_pos (by omega))).trans hn) (Nat.find_spec hex), ?_, Nat.find_spec hex⟩
  cases hw0 : Nat.find hex with
  | zero => simp
  | succ m => exact not_lt.mp (Nat.find_min hex (by omega : m < Nat.find hex))

/-- Two-sided bounds on `θ = (1 - 2 ^ (-w)) ^ p` under Bertrand bounds on `p`. -/
private theorem missProb_bounds_of_bertrand {p w ℓ c₀ : ℕ} (hc : c₀ = ℓ + 2)
    (hplo : c₀ * w * 2 ^ w < p) (hphi : p ≤ 2 * c₀ * w * 2 ^ w)
    (hB1 : (2 * c₀ * w) ^ ℓ ≤ 2 ^ w) :
    let θ : ℝ := (1 - (2⁻¹ : ℝ) ^ w) ^ p
    0 < θ ∧ (2⁻¹ : ℝ) ^ (6 * c₀ * w) ≤ θ ∧ (p : ℝ) ^ ℓ * θ ≤ (2⁻¹ : ℝ) ^ w := by
  intro θ
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero fun h => by simp_all
  have hθ0 : 0 < θ := pow_pos (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))) p
  have h1 : Real.exp (-(2 * (2⁻¹ : ℝ) ^ w)) ≤ 1 - (2⁻¹ : ℝ) ^ w := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (2 * (2⁻¹ : ℝ) ^ w),
      (pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) hw1).trans_eq
        (by norm_num : (2⁻¹ : ℝ) ^ 1 = 1 / 2), show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ w by positivity]
  have hθ_hi : θ ≤ (2⁻¹ : ℝ) ^ (c₀ * w) := (Real.one_sub_pow_le_exp (c := ((c₀ * w : ℕ) : ℝ))
    (pow_le_one₀ (by norm_num) (by norm_num)) (by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      cast_linarith [hplo.le])).trans (by simpa only [one_div] using Real.exp_le_half_pow _ le_rfl)
  refine ⟨hθ0, ((Real.exp_neg _).symm ▸ (inv_pow (2 : ℝ) _).symm ▸ (inv_le_inv₀ (by positivity)
    (Real.exp_pos _)).mpr (mul_assoc 6 c₀ w ▸ exp_four_mul_le_two_pow_six_mul (c₀ * w))).trans
    ((Real.exp_le_exp.mpr (by cast_linarith [mul_half_pow_le_of_le hphi] :
      -(4 * ((c₀ * w : ℕ) : ℝ)) ≤ (p : ℝ) * (-(2 * (2⁻¹ : ℝ) ^ w)))).trans
      ((Real.exp_natCast_mul ..).trans_le (pow_le_pow_left₀ (Real.exp_pos _).le h1 p))),
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hphi : (p : ℝ) ≤
      ((2 * c₀ * w : ℕ) : ℝ) * (2 : ℝ) ^ w) ℓ) hθ_hi hθ0.le (by positivity)).trans (by
      rw [mul_pow, ← pow_mul, mul_comm w ℓ, mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hB1 : ((2 * c₀ * w : ℕ) : ℝ) ^ ℓ ≤
        (2 : ℝ) ^ w) (by positivity)).trans_eq (by
        rw [hc, add_mul, two_mul, pow_add, pow_add, inv_pow, inv_pow]
        field_simp))⟩

/-- Choosing coset count `mG ≥ 1` via `Nat.find` so that `(1 - θ) ^ (mG * p ^ ℓ)` sits in
`[1 / 2, 1 / 2 + 2 ^ (-w)]` while `mG ≤ p ^ (6 * c₀)`. -/
private theorem exists_cosetCount_of_missProb {p w ℓ c₀ : ℕ} {θ : ℝ} (hw : 1 ≤ w)
    (h2wp : 2 ^ w ≤ p) (hθ0 : 0 < θ) (hθ_lo : (2⁻¹ : ℝ) ^ (6 * c₀ * w) ≤ θ)
    (hpθ : (p : ℝ) ^ ℓ * θ ≤ (2⁻¹ : ℝ) ^ w) :
    ∃ mG : ℕ, 0 < mG ∧ mG ≤ p ^ (6 * c₀) ∧
      0 ≤ (1 - θ) ^ (mG * p ^ ℓ) - 1 / 2 ∧
      (1 - θ) ^ (mG * p ^ ℓ) - 1 / 2 ≤ (2⁻¹ : ℝ) ^ w ∧
      ((mG * p ^ ℓ : ℕ) : ℝ) * θ ≤ 1 ∧
      ((mG * p ^ ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * c₀ * w) := by
  have hp : 0 < p := lt_of_lt_of_le (Nat.pow_pos two_pos) h2wp
  have hθ1 : θ ≤ 1 := (le_mul_of_one_le_left hθ0.le (by exact_mod_cast Nat.one_le_pow ℓ p hp)).trans
    (hpθ.trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hexp_lt : Real.exp (-1) < 1 / 2 := (Real.exp_neg 1).symm ▸ (inv_lt_comm₀ (Real.exp_pos 1)
    (by norm_num)).mpr (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hexM : ∃ m : ℕ, (1 - θ) ^ (m * p ^ ℓ) < 1 / 2 := ⟨Nat.ceil (1 / θ), (Real.one_sub_pow_le_exp
    hθ1 (by cast_nlinarith [Nat.one_le_pow ℓ p hp, one_div_mul_cancel hθ0.ne' ▸
      mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / θ)) hθ0.le])).trans_lt hexp_lt⟩
  have hber (m : ℕ) : 1 - (m : ℝ) * θ ≤ (1 - θ) ^ m := by
    simpa only [mul_neg, ← sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -θ) m
  let M := Nat.find hexM
  have hM2 : 2 ≤ M := by_contra fun hlt2 => not_lt.mpr (by
    cast_nlinarith [show M ≤ 1 by omega, show (0 : ℝ) ≤ (p : ℝ) ^ ℓ * θ by positivity,
      hber (M * p ^ ℓ), (pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) hw)
        |>.trans_eq (by norm_num : (2⁻¹ : ℝ) ^ 1 = 1 / 2)] : (1 : ℝ) / 2 ≤ _) (Nat.find_spec hexM)
  have hmG_ge := not_lt.mp (Nat.find_min hexM (by omega : M - 1 < M))
  have huθ : (((M - 1) * p ^ ℓ : ℕ) : ℝ) * θ ≤ 1 := by_contra fun hgt => not_lt.mpr hmG_ge
    ((Real.one_sub_pow_le_exp (R := (M - 1) * p ^ ℓ) hθ1 (le_of_not_ge hgt)).trans_lt hexp_lt)
  have hu_le : (((M - 1) * p ^ ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (6 * c₀ * w) := ((div_le_iff₀
    (by positivity)).mp (by simpa only [inv_pow, ← div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_left hθ_lo (Nat.cast_nonneg _)).trans huθ)).trans_eq (one_mul _)
  refine ⟨M - 1, by omega, ?_, sub_nonneg.mpr hmG_ge, ?_, huθ, hu_le⟩
  · exact_mod_cast ((Nat.cast_le.mpr (Nat.le_mul_of_pos_right (M - 1)
      (Nat.pow_pos hp))).trans hu_le).trans ((by rw [mul_comm (6 * c₀), pow_mul] : _ =
        ((2 : ℝ) ^ w) ^ (6 * c₀)).trans_le (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast h2wp : (2 : ℝ) ^ w ≤ (p : ℝ)) (6 * c₀)))
  · have hlt : (1 - θ) ^ (M * p ^ ℓ) < 1 / 2 := Nat.find_spec hexM
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ M), add_mul, one_mul, pow_add] at hlt
    nlinarith [Nat.cast_pow (α := ℝ) p ℓ ▸ hber (p ^ ℓ),
      pow_le_one₀ (n := (M - 1) * p ^ ℓ) (show (0 : ℝ) ≤ 1 - θ by linarith) (by linarith)]

/-- Bundled Bertrand-selected `RSResilientParams` and quantitative invariants for `δ` and `n`. -/
structure RSResilientWitness (δ : ℝ) (n : ℕ) where
  /-- Underlying Reed-Solomon coset-union parameters. -/
  params : RSResilientParams
  /-- Constant `c₀ = ℓ + 2`. -/
  c₀ : ℕ
  /-- Base hash independence `ℓ = max 5 (⌈4 / δ⌉₊ + 1)`. -/
  ell_eq : params.ℓ = max 5 (Nat.ceil (4 / δ) + 1)
  /-- Scaling constant `c₀ = ℓ + 2`. -/
  c₀_eq : c₀ = params.ℓ + 2
  /-- Higher-degree coset-digit count `kG = 6 * c₀`. -/
  kG_eq : params.kG = 6 * c₀
  /-- `params.p` is prime. -/
  hp : Nat.Prime params.p
  /-- Minimum block width `28 ≤ w`. -/
  w_ge : 28 ≤ params.w
  /-- Strict block-width bound `w < p`. -/
  w_lt_p : params.w < params.p
  /-- Positivity of coset count `0 < mG`. -/
  mG_pos : 0 < params.mG
  /-- Coset-count upper bound `mG ≤ p ^ kG`. -/
  mG_le : params.mG ≤ params.p ^ params.kG
  /-- Shift-polynomial degree bound `degreeBound ≤ w`. -/
  degreeBound_le_w : params.degreeBound ≤ params.w
  /-- Unpadded input length fits inside `n`. -/
  inputLen_le : params.inputLen ≤ n
  /-- Bertrand lower bound `c₀ * w * 2 ^ w < p`. -/
  p_gt : c₀ * params.w * 2 ^ params.w < params.p
  /-- Bertrand upper bound `p ≤ 2 * c₀ * w * 2 ^ w`. -/
  p_le : params.p ≤ 2 * c₀ * params.w * 2 ^ params.w
  /-- Scaled input-length upper bound `n ≤ 16 * c₀ * w ^ 2 * 2 ^ w`. -/
  n_le_scaled : n ≤ 16 * c₀ * params.w ^ 2 * 2 ^ params.w
  /-- Quadratic exponential upper bound `n ≤ 2 ^ (2 * w)`. -/
  n_le_two_pow_two_w : n ≤ 2 ^ (2 * params.w)
  /-- Exponential lower bound `2 ^ w ≤ n`. -/
  two_pow_w_le_n : 2 ^ params.w ≤ n
  /-- Polynomial-vs-exponential bound `(2 * c₀ * w) ^ ℓ ≤ 2 ^ w` for Bertrand miss probability. -/
  grow_bertrand : (2 * c₀ * params.w) ^ params.ℓ ≤ 2 ^ params.w
  /-- Domination bound for the Janson overlap exponent `γ - 1`. -/
  grow_janson : 4 * c₀ * 2 ^ params.degreeBound * params.w ^ 4 ≤ 2 ^ (params.w / 2)
  /-- Domination bound `(16 * w) ^ (ℓ - 1) ≤ 2 ^ (3 * w)` for load balancing. -/
  grow_loadBalance : (16 * params.w) ^ (params.ℓ - 1) ≤ 2 ^ (3 * params.w)
  /-- Domination bound for small-coalition resilience prefactors. -/
  grow_coalition : (3 * (2 ^ (params.ℓ - 1) + 1) * 16 * c₀) ^ (params.ℓ - 1) *
    params.w ^ (2 * (params.ℓ - 1)) ≤ 2 ^ (4 * params.w)
  /-- Width lower bound ensuring `(log n) ^ 4` dominates both independence thresholds. -/
  grow_indep : 16 * max (136 * (2 * (params.kG + params.ℓ + 1) + 7) + 3) (14 * c₀ + 3) ≤ params.w
  /-- Target bias is at least `1 / 2`. -/
  targetBias_ge_half : 0 ≤ (params.toEquiPartitionFamily hp.pos).targetBias - 1 / 2
  /-- Target bias exceeds `1 / 2` by at most `2 ^ (-w)`. -/
  targetBias_sub_half_le : (params.toEquiPartitionFamily hp.pos).targetBias - 1 / 2 ≤
    (2⁻¹ : ℝ) ^ params.w
  /-- Expected partition-miss count `numParts * missProb ≤ 1`. -/
  numParts_mul_missProb_le :
    (params.numParts : ℝ) * (params.toEquiPartitionFamily hp.pos).missProb ≤ 1
  /-- Partition-count upper bound `numParts ≤ 2 ^ (6 * c₀ * w)`. -/
  numParts_le_two_pow : (params.numParts : ℝ) ≤ (2 : ℝ) ^ (6 * c₀ * params.w)

/-- **Bertrand-only parameter selection**: for any `δ : ℝ` there exists `N` such that every
`n ≥ N` admits an `RSResilientWitness δ n`. -/
theorem exists_rsResilientWitness (δ : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, Nonempty (RSResilientWitness δ n) := by
  let ℓ := max 5 (Nat.ceil (4 / δ) + 1)
  let c₀ := ℓ + 2
  obtain ⟨W₁, hW₁⟩ := exists_mul_pow_le_two_pow_half ((2 * c₀) ^ ℓ) ℓ
  obtain ⟨W₂, hW₂⟩ := exists_mul_pow_le_two_pow_half (16 * c₀) 2
  obtain ⟨W₃, hW₃⟩ := exists_mul_pow_le_two_pow_half (4 * c₀ * 2 ^ (ℓ + 6 * c₀)) 4
  obtain ⟨W₄, hW₄⟩ := exists_mul_pow_le_two_pow_half (16 ^ (ℓ - 1)) (ℓ - 1)
  obtain ⟨W₅, hW₅⟩ :=
    exists_mul_pow_le_two_pow_half ((3 * (2 ^ (ℓ - 1) + 1) * 16 * c₀) ^ (ℓ - 1)) (2 * (ℓ - 1))
  let W₀ := max (max (max 28 (ℓ + 6 * c₀)) (max (16 * max (136 * (2 * (6 * c₀ + ℓ + 1) + 7) + 3)
    (14 * c₀ + 3)) W₁)) (max (max W₂ W₃) (max W₄ W₅))
  refine ⟨2 * c₀ * W₀ ^ 2 * 2 ^ W₀, fun n hn => ?_⟩
  obtain ⟨w, hwW, hwn_le, hwn_lt⟩ := exists_width_of_le c₀ W₀ n (by omega) hn
  obtain ⟨p, hp, hplo, hphi0⟩ := Nat.exists_prime_lt_and_le_two_mul (c₀ * w * 2 ^ w)
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos two_pos)).ne'
  have hphi : p ≤ 2 * c₀ * w * 2 ^ w := hphi0.trans_eq (by ring)
  have h2wp := (Nat.le_mul_of_pos_left (2 ^ w) (Nat.mul_pos (by omega) (by omega))).trans hplo.le
  have hB1 : (2 * c₀ * w) ^ ℓ ≤ 2 ^ w := (mul_pow (2 * c₀) w ℓ ▸ hW₁ w (by omega)).trans
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self w 2))
  obtain ⟨hθ0, hθ_lo, hpθ⟩ := missProb_bounds_of_bertrand rfl hplo hphi hB1
  obtain ⟨mG, hmG0, hmG, hbias0, hbias1, huθ, hu_le⟩ :=
    exists_cosetCount_of_missProb (by omega) h2wp hθ0 hθ_lo hpθ
  have hin : p * w ≤ n := ((Nat.mul_le_mul_right w hphi).trans_eq (by ring)).trans hwn_le
  have hn16 : n ≤ 16 * c₀ * w ^ 2 * 2 ^ w := hwn_lt.le.trans ((pow_succ' 2 w).symm ▸
    (Nat.mul_le_mul_right (2 * 2 ^ w) (Nat.mul_le_mul_left (2 * c₀)
      (by nlinarith [show 1 ≤ w by omega] : (w + 1) ^ 2 ≤ 4 * w ^ 2))).trans_eq (by ring))
  exact ⟨⟨⟨p, w, ℓ, 6 * c₀, mG⟩, c₀, rfl, rfl, rfl, hp, show 28 ≤ w by omega,
    lt_of_lt_of_le Nat.lt_two_pow_self h2wp, hmG0, hmG, show ℓ + 6 * c₀ ≤ w by omega, hin, hplo,
    hphi, hn16, hn16.trans ((Nat.mul_le_mul_right (2 ^ w) ((hW₂ w (by omega)).trans
      (Nat.pow_le_pow_right two_pos (Nat.div_le_self w 2)))).trans_eq (by rw [← pow_add, two_mul])),
    h2wp.trans ((Nat.le_mul_of_pos_right p (by omega)).trans hin), hB1, hW₃ w (by omega),
    (mul_pow 16 w (ℓ - 1) ▸ hW₄ w (by omega)).trans
      (Nat.pow_le_pow_right two_pos (show w / 2 ≤ 3 * w by omega)),
    (hW₅ w (by omega)).trans (Nat.pow_le_pow_right two_pos (show w / 2 ≤ 4 * w by omega)),
    show 16 * max (136 * (2 * (6 * c₀ + ℓ + 1) + 7) + 3) (14 * c₀ + 3) ≤ w by omega,
    hbias0, hbias1, huθ, hu_le⟩⟩

namespace RSResilientWitness

variable {δ : ℝ} {n : ℕ} (W : RSResilientWitness δ n)

/-- The concrete wire-padded depth-3 monotone Reed-Solomon circuit for witness `W`. -/
@[expose] def circuit : Circuit Unbounded.signature n 1 :=
  (W.params.rsResilientCircuit W.hp.pos).comp
    (Circuit.wiring Unbounded.signature (Fin.castLE W.inputLen_le))

/-- `W.circuit` evaluates to `wirePadFun _ (W.params.rsResilient _)`. -/
@[simp, scoped grind =]
theorem eval_circuit (x : BitString n) :
    W.circuit.eval Unbounded.interpretation x 0 =
      wirePadFun W.inputLen_le (W.params.rsResilient W.hp.pos) x := by
  simp only [circuit, wirePadFun, circuit_simps, W.params.eval_rsResilientCircuit]
  rfl

/-- Shared `5 ≤ ℓ` from `W.ell_eq`. -/
private theorem five_le_ell : 5 ≤ W.params.ℓ := W.ell_eq ▸ le_max_left 5 _

/-- Shared `4 ≤ ℓ - 1` from `5 ≤ ℓ`. -/
private theorem four_le_ell_sub : 4 ≤ W.params.ℓ - 1 := Nat.le_sub_of_add_le W.five_le_ell

/-- Shared `0 < w` from `W.w_ge`. -/
private theorem w_pos : 0 < W.params.w := lt_of_lt_of_le (by norm_num) W.w_ge

include W in
/-- Shared `(1 : ℝ) ≤ n` from `W.two_pow_w_le_n`. -/
private theorem one_le_n : (1 : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (Nat.pow_pos two_pos) W.two_pow_w_le_n

/-- Shared `4 ≤ δ * (ℓ - 1)` inequality from `W.ell_eq`. -/
private theorem four_le_delta_mul_ell_sub (hδ0 : 0 < δ) : 4 ≤ δ * ((W.params.ℓ - 1 : ℕ) : ℝ) :=
  ((div_le_iff₀ hδ0).mp ((Nat.le_ceil _).trans (by
    exact_mod_cast (by
      have := W.ell_eq
      omega : Nat.ceil (4 / δ) ≤ W.params.ℓ - 1)))).trans_eq (mul_comm _ _)

/-- Shared `(2 : ℝ) ^ (k * w) ≤ n ^ k` from `W.two_pow_w_le_n`. -/
private theorem two_pow_mul_w_le_pow (k : ℕ) : (2 : ℝ) ^ (k * W.params.w) ≤ (n : ℝ) ^ k :=
  (by rw [mul_comm k, pow_mul] : (2 : ℝ) ^ (k * W.params.w) = ((2 : ℝ) ^ W.params.w) ^ k).trans_le
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast W.two_pow_w_le_n) k)

/-- Upper bound `numParts + 1 ≤ 2 ^ (2 * (kG + ℓ + 1) * w)` and bias independence threshold. -/
private theorem bias_independence_le {t : ℕ}
    (ht : (136 * (2 * (W.params.kG + W.params.ℓ + 1) + 7) + 3) * W.params.w ^ 3 ≤ t) :
    let K := 2 * (W.params.kG + W.params.ℓ + 1)
    let ε_sub : ℝ := (2⁻¹ : ℝ) ^ (K * W.params.w ^ 2 + W.params.w)
    W.params.numParts + 1 ≤ 2 ^ (K * W.params.w) ∧
    (136 * max 4 (Nat.ceil (Real.logb 2
      (((W.params.w * W.params.p : ℕ) : ℝ) ^ 3 / ε_sub))) + 3) * W.params.w ≤ t := by
  intro K ε_sub
  let P := W.params
  have hp_le : P.p ≤ 2 ^ (2 * P.w) := W.p_le.trans ((Nat.mul_le_mul_right _ ((Nat.le_self_pow
    (by linarith [W.five_le_ell] : P.ℓ ≠ 0) _).trans W.grow_bertrand)).trans_eq
    (by rw [← pow_add, two_mul]))
  have harg : (((P.w * P.p : ℕ) : ℝ) ^ 3 / ε_sub) ≤ (2 : ℝ) ^ ((K + 7) * P.w ^ 2) := by
    simp only [ε_sub, P, inv_pow, div_inv_eq_mul]
    have hwp : ((P.w * P.p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (P.w + 2 * P.w) := by
      exact_mod_cast (Nat.mul_le_mul Nat.lt_two_pow_self.le hp_le).trans_eq
        (pow_add 2 P.w (2 * P.w)).symm
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hwp 3)
      (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [W.w_ge])
  have hu2 : P.numParts + 1 ≤ P.p ^ (P.kG + P.ℓ + 1) := pow_succ P.p (P.kG + P.ℓ) ▸ by
    nlinarith [W.hp.two_le, Nat.one_le_pow (P.kG + P.ℓ) P.p W.hp.pos,
      pow_add P.p P.kG P.ℓ ▸ Nat.mul_le_mul_right (P.p ^ P.ℓ) W.mG_le]
  have hwp_pos := Nat.mul_pos W.w_pos W.hp.pos
  exact ⟨(hu2.trans (Nat.pow_le_pow_left hp_le _)).trans_eq (by rw [← pow_mul,
      show 2 * P.w * (P.kG + P.ℓ + 1) = K * P.w by ring]),
    (Nat.mul_le_mul_right P.w (Nat.add_le_add_right (Nat.mul_le_mul_left 136 (max_le
      (by nlinarith [W.w_ge] : 4 ≤ (K + 7) * P.w ^ 2) (Nat.ceil_le.mpr
      ((Real.logb_le_logb_of_le (by norm_num) (by positivity) harg).trans_eq
      (by rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]))))) 3)).trans
      ((by nlinarith [W.w_ge] : _ ≤ (136 * (K + 7) + 3) * P.w ^ 3).trans ht)⟩

/-- Janson overlap exponent satisfies `γ - 1 ≤ 2 ^ (-(w / 2))`. -/
private theorem gamma_sub_one_le :
    Real.exp (((W.params.w : ℝ) ^ 2 * W.params.p * W.params.w) *
        (2⁻¹ : ℝ) ^ (2 * W.params.w - W.params.degreeBound)) - 1 ≤
      (2⁻¹ : ℝ) ^ (W.params.w / 2) := by
  let P := W.params
  set xγ := ((P.w : ℝ) ^ 2 * P.p * P.w) * (2⁻¹ : ℝ) ^ (2 * P.w - P.degreeBound)
  have hxγ_le : xγ ≤ (1 / 2) * (2⁻¹ : ℝ) ^ (P.w / 2) := by
    dsimp only [xγ]
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, one_div, ← mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hdeg := W.degreeBound_le_w
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (2 : ℝ) ^ P.degreeBound by positivity)
    refine ((by
      cast_nlinarith [W.p_le, show (0 : ℝ) ≤ (2 : ℝ) ^ P.degreeBound *
        (P.w : ℝ) ^ 3 * (2 : ℝ) ^ (P.w / 2) by positivity] :
      (2 : ℝ) ^ P.degreeBound * (((P.w : ℝ) ^ 2 * P.p * P.w) * (2 * (2 : ℝ) ^ (P.w / 2))) ≤
        (4 * (W.c₀ : ℝ) * (2 : ℝ) ^ P.degreeBound * (P.w : ℝ) ^ 4) *
          ((2 : ℝ) ^ P.w * (2 : ℝ) ^ (P.w / 2))).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast W.grow_janson : 4 * (W.c₀ : ℝ) * (2 : ℝ) ^ P.degreeBound * (P.w : ℝ) ^ 4 ≤
        (2 : ℝ) ^ (P.w / 2)) (by positivity))).trans ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [Real.add_one_le_exp (-xγ), Real.exp_pos xγ, show 0 ≤ xγ by positivity,
    (Real.exp_neg xγ).symm ▸ inv_mul_cancel₀ (Real.exp_pos xγ).ne',
    pow_le_one₀ (a := (2⁻¹ : ℝ)) (n := P.w / 2) (by norm_num) (by norm_num)]

/-- Bonferroni tail term `C(u, w) * missProb ^ w ≤ 8 * 2 ^ (-w)`. -/
private theorem bonf_tail_le :
    (W.params.numParts.choose W.params.w : ℝ) *
        (W.params.toEquiPartitionFamily W.hp.pos).missProb ^ W.params.w ≤
      8 * (2⁻¹ : ℝ) ^ W.params.w := by
  let P := W.params
  have hm0 := (P.toEquiPartitionFamily W.hp.pos).missProb_mem_Icc.1
  have h1 : (P.numParts.choose P.w * P.w.factorial : ℝ) ≤ (P.numParts : ℝ) ^ P.w := by
    exact_mod_cast (mul_comm (P.numParts.choose P.w) P.w.factorial ▸
      Nat.descFactorial_eq_factorial_mul_choose P.numParts P.w ▸
      Nat.descFactorial_le_pow P.numParts P.w)
  have h2 : (2 : ℝ) ^ P.w ≤ 8 * P.w.factorial := (div_le_iff₀ (by positivity)).mp
    ((Real.pow_div_factorial_le_exp 2 (by norm_num) P.w).trans (by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1,
        (show (1 : ℝ) + 1 = 2 by norm_num) ▸ Real.exp_add (1 : ℝ) 1]))
  nlinarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hm0 P.w),
    (mul_pow (P.numParts : ℝ) _ P.w).symm.trans_le (pow_le_one₀ (by positivity)
      W.numParts_mul_missProb_le), mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤
      (2⁻¹ : ℝ) ^ P.w), (by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow] :
      (2 : ℝ) ^ P.w * (2⁻¹ : ℝ) ^ P.w = 1), show (0 : ℝ) < P.w.factorial by positivity]

/-- `t`-wise independent bias bound `|𝔼_D[rsResilient] - 1 / 2| ≤ 1 / n ^ (1 / 8)`. -/
theorem bias_le_inv_rpow {t : ℕ}
    (ht : (136 * (2 * (W.params.kG + W.params.ℓ + 1) + 7) + 3) * W.params.w ^ 3 ≤ t)
    {D : PMF (BitString W.params.inputLen)} (hD : IsKWiseIndependent t D) :
    |∑ x, (D x).toReal * bitVal ℝ (W.params.rsResilient W.hp.pos x) - 1 / 2| ≤
      1 / (n : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨hu_le, ht_bias⟩ := W.bias_independence_le ht
  let P := W.params
  let K := 2 * (P.kG + P.ℓ + 1)
  let F := P.toEquiPartitionFamily W.hp.pos
  have hmain := (P.rsResilient_kWise_bias_and_resilience W.hp W.w_lt_p
    (le_trans (by norm_num) W.five_le_ell) W.mG_le (d_trunc := P.w) (q := 0) (h := 0)
    (by positivity) ht_bias (by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) P.w, ht])).1 D hD
  have hterm1 := mul_le_mul (by
      linarith [W.gamma_sub_one_le,
        pow_le_one₀ (a := (2⁻¹ : ℝ)) (n := P.w / 2) (by norm_num) (by norm_num)] :
      Real.exp (((P.w : ℝ) ^ 2 * P.p * P.w) * (2⁻¹ : ℝ) ^ (2 * P.w - P.degreeBound)) + 1 ≤ 3)
    W.bonf_tail_le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg F.missProb_mem_Icc.1 _))
    (by norm_num)
  have hterm2 := mul_le_mul W.gamma_sub_one_le ((Real.one_add_pow_le_exp
    (by linarith [F.missProb_mem_Icc.1]) _).trans ((Real.exp_le_exp.mpr W.numParts_mul_missProb_le)
    |>.trans (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))))
    (pow_nonneg (by linarith [F.missProb_mem_Icc.1]) _) (by positivity)
  have hterm3 : ((P.numParts + 1 : ℕ) : ℝ) ^ P.w * (2⁻¹ : ℝ) ^ (K * P.w ^ 2 + P.w) ≤
      (2⁻¹ : ℝ) ^ P.w := (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hu_le : ((P.numParts + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K * P.w)) P.w).trans_eq
    (by rw [← pow_mul, mul_assoc, ← sq])) (by positivity)).trans_eq
    (by rw [pow_add, inv_pow, inv_pow, mul_inv_cancel_left₀ (by positivity)])
  have h29 : |∑ x, (D x).toReal * bitVal ℝ (P.rsResilient W.hp.pos x) - 1 / 2| ≤
      29 * (2⁻¹ : ℝ) ^ (P.w / 2) := by
    nlinarith [abs_sub_le (∑ x, (D x).toReal * bitVal ℝ (P.rsResilient W.hp.pos x))
      F.targetBias (1 / 2), abs_of_nonneg W.targetBias_ge_half, W.targetBias_sub_half_le,
      pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (Nat.div_le_self P.w 2)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one W.one_le_n
  refine h29.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr
    (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_))
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hn_pos.le, show (1 / 8 : ℝ) * (8 : ℕ) = 1 by
    norm_num, Real.rpow_one, one_pow, ← pow_mul, inv_pow, mul_right_comm,
    mul_inv_le_iff₀ (by positivity), one_mul]
  exact (mul_le_mul (show (29 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 40 by norm_num) (by exact_mod_cast
    W.n_le_two_pow_two_w : (n : ℝ) ≤ (2 : ℝ) ^ (2 * P.w)) hn_pos.le (by positivity)).trans
    ((pow_add ..).symm.trans_le (pow_le_pow_right₀ (by norm_num)
      (by linarith [W.w_ge, Nat.div_add_mod P.w 2, Nat.mod_lt P.w two_pos])))

/-- Load-balancing excess bound `2 ^ w * (q / p) ^ (ℓ - 1) ≤ 1` when `q < n ^ (1 - δ)`. -/
private theorem loadBalance_excess_le (hδ0 : 0 < δ) {q : ℕ} (hq : (q : ℝ) < (n : ℝ) ^ (1 - δ)) :
    (2 : ℝ) ^ W.params.w * ((q : ℝ) / W.params.p) ^ (W.params.ℓ - 1) ≤ 1 := by
  let P := W.params
  set L := P.ℓ - 1
  have hp0 : (0 : ℝ) < P.p := Nat.cast_pos.mpr W.hp.pos
  have h1 : (2 : ℝ) ^ P.w * (q : ℝ) ^ L * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ L :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast W.two_pow_w_le_n :
      (2 : ℝ) ^ P.w ≤ n) ((pow_le_pow_left₀ (Nat.cast_nonneg _) hq.le L).trans
        ((Real.rpow_mul_natCast (by linarith [W.one_le_n]) _ _).symm.trans_le
          ((Real.rpow_le_rpow_of_exponent_le W.one_le_n (by
            rw [Nat.cast_sub W.four_le_ell_sub, Nat.cast_ofNat]
            linarith [W.four_le_delta_mul_ell_sub hδ0])).trans_eq (Real.rpow_natCast _ _))))
      (by positivity) (by linarith [W.one_le_n])) (by positivity)).trans_eq
      (by rw [← pow_succ', ← pow_add, show L - 4 + 1 + 3 = L by
        linarith [Nat.sub_add_cancel W.four_le_ell_sub]])
  rw [div_pow, ← mul_div_assoc, div_le_one (pow_pos hp0 L)]
  exact le_of_mul_le_mul_right (h1.trans ((by rw [div_pow, div_mul_cancel₀ _ (pow_pos hp0 L).ne'] :
    (n : ℝ) ^ L = ((n : ℝ) / P.p) ^ L * (P.p : ℝ) ^ L).trans_le ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp0).mpr (by
      cast_nlinarith [W.p_gt.le, W.n_le_scaled, Nat.cast_nonneg (α := ℝ) P.w])) L)
    (by positivity)).trans ((mul_le_mul_of_nonneg_right
    ((by exact_mod_cast W.grow_loadBalance : (16 * (P.w : ℝ)) ^ L ≤ (2 : ℝ) ^ (3 * P.w)).trans
      (W.two_pow_mul_w_le_pow 3)) (by positivity)).trans_eq (mul_comm _ _)))))
    (pow_pos (by linarith [W.one_le_n] : (0 : ℝ) < n) 3)

/-- Resilience front-factor bound `numParts * ((1 - 2 ^ (-w)) ^ (p - q) + err) ≤ 3` at
`h = 6 * c₀ * w` whenever `q * 2 ^ (-w) ≤ 1 / 2` and `q ≤ p`. -/
private theorem resilience_front_factor_le {q : ℕ} (hq2w : (q : ℝ) * (2⁻¹ : ℝ) ^ W.params.w ≤ 1 / 2)
    (hq_le_p : q ≤ W.params.p) :
    let h := 6 * W.c₀ * W.params.w
    (W.params.numParts : ℝ) * ((1 - (2⁻¹ : ℝ) ^ W.params.w) ^ (W.params.p - q) +
      ((W.params.p : ℝ) * (2⁻¹ : ℝ) ^ W.params.w) ^ (2 * h + 2) / ((2 * h + 2).factorial : ℝ)) ≤
      3 := by
  intro h
  let P := W.params
  have herr : (P.numParts : ℝ) * (((P.p : ℝ) * (2⁻¹ : ℝ) ^ P.w) ^ (2 * h + 2) /
      ((2 * h + 2).factorial : ℝ)) ≤ 1 := (mul_le_mul W.numParts_le_two_pow
    (((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by cast_linarith [mul_half_pow_le_of_le W.p_le] :
        (P.p : ℝ) * (2⁻¹ : ℝ) ^ P.w ≤ 4 * ((W.c₀ * P.w : ℕ) : ℝ) * 2⁻¹) _)
      (by positivity)).trans_eq (by rw [mul_pow, mul_div_right_comm])).trans
      (mul_le_mul_of_nonneg_right ((Real.pow_div_factorial_le_exp _ (by positivity) _).trans
        (mul_assoc 6 W.c₀ P.w ▸ exp_four_mul_le_two_pow_six_mul (W.c₀ * P.w))) (by positivity)))
    (by positivity) (by positivity)).trans (by
      rw [show 2 * h + 2 = (6 * W.c₀ * P.w + 6 * W.c₀ * P.w) + 2 by ring, pow_add (2⁻¹ : ℝ),
        ← mul_assoc, ← mul_assoc, ← pow_add, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      norm_num)
  have h2w : (2⁻¹ : ℝ) ^ P.w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hber : 1 - (q : ℝ) * (2⁻¹ : ℝ) ^ P.w ≤ (1 - (2⁻¹ : ℝ) ^ P.w) ^ q := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((2⁻¹ : ℝ) ^ P.w)) q
  rw [mul_add]
  nlinarith [W.numParts_mul_missProb_le, ((pow_add (1 - (2⁻¹ : ℝ) ^ P.w) (P.p - q) q).symm.trans
      (congrArg _ (Nat.sub_add_cancel hq_le_p)) : _ = (P.toEquiPartitionFamily W.hp.pos).missProb),
    mul_nonneg (Nat.cast_nonneg P.numParts) (pow_nonneg (sub_nonneg.mpr h2w) (P.p - q))]

/-- Small-coalition bounds for `q < n ^ (1 - δ)`. -/
private theorem small_coalition_bounds (hδ0 : 0 < δ) {q : ℕ} (hq : (q : ℝ) < (n : ℝ) ^ (1 - δ)) :
    let L := W.params.ℓ - 1
    ((3 * (2 ^ L + 1) * 16 * W.c₀ : ℕ) : ℝ) * (W.params.w : ℝ) ^ 2 ≤ (n : ℝ) ^ δ ∧
    (2⁻¹ : ℝ) ^ W.params.w ≤ 16 * (W.c₀ : ℝ) * (W.params.w : ℝ) ^ 2 / (n : ℝ) ∧
    (q : ℝ) * (2⁻¹ : ℝ) ^ W.params.w ≤ 1 / 2 ∧
    q ≤ W.params.p := by
  intro L
  let P := W.params
  have hn1 := W.one_le_n
  have hB : ((3 * (2 ^ L + 1) * 16 * W.c₀ : ℕ) : ℝ) * (P.w : ℝ) ^ 2 ≤ (n : ℝ) ^ δ := by
    refine le_of_pow_le_pow_left₀ (n := L) (by linarith [W.four_le_ell_sub])
      (Real.rpow_nonneg (by linarith) _) ?_
    rw [← Real.rpow_mul_natCast (by linarith), mul_pow, ← pow_mul]
    exact ((by exact_mod_cast W.grow_coalition : ((3 * (2 ^ L + 1) * 16 * W.c₀ : ℕ) : ℝ) ^ L *
      (P.w : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ (4 * P.w)).trans (W.two_pow_mul_w_le_pow 4)).trans
      ((Real.rpow_natCast _ 4).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn1
        (by exact_mod_cast W.four_le_delta_mul_ell_sub hδ0)))
  have h2w_inv : (2⁻¹ : ℝ) ^ P.w ≤ 16 * (W.c₀ : ℝ) * (P.w : ℝ) ^ 2 / (n : ℝ) := by
    rw [inv_pow, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by positivity)]
    cast_linarith [W.n_le_scaled]
  have hq2w : (q : ℝ) * (2⁻¹ : ℝ) ^ P.w ≤ 1 / 2 := ((mul_le_mul hq.le h2w_inv (by positivity)
    (Real.rpow_nonneg (by linarith) _)).trans (by
      have h16 : 16 * (W.c₀ : ℝ) * (P.w : ℝ) ^ 2 ≤ (n : ℝ) ^ δ / 2 := by
        cast_nlinarith [hB, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := L),
          show (0 : ℝ) ≤ (W.c₀ : ℝ) * (P.w : ℝ) ^ 2 by positivity]
      gcongr : _ ≤ (n : ℝ) ^ (1 - δ) * ((n : ℝ) ^ δ / 2 / (n : ℝ)))).trans_eq (by
    rw [mul_div_assoc', mul_div_assoc', ← Real.rpow_add (by linarith), sub_add_cancel,
      Real.rpow_one, div_right_comm, div_self (by linarith)])
  exact ⟨hB, h2w_inv, hq2w, by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity)] at hq2w
    have h2p : 2 ^ P.w ≤ P.p := (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by linarith [W.c₀_eq]) W.w_pos)).trans W.p_gt.le
    exact_mod_cast (show (q : ℝ) ≤ P.p by
      cast_linarith [h2p, show (0 : ℝ) ≤ (2 : ℝ) ^ P.w by positivity])⟩

/-- Padded `t`-independent `(q, q / n ^ (1 - δ))`-resilience for every `q : ℕ`. -/
theorem kWiseResilient_wirePadFun (hδ0 : 0 < δ) {t : ℕ}
    (ht : (14 * W.c₀ + 3) * W.params.w ^ 3 ≤ t) (q : ℕ) :
    IsKWiseResilient t q ((q : ℝ) / (n : ℝ) ^ (1 - δ))
      (wirePadFun W.inputLen_le (W.params.rsResilient W.hp.pos)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one W.one_le_n
  by_cases hqlarge : (n : ℝ) ^ (1 - δ) ≤ (q : ℝ)
  · exact fun Q _ D _ => (coalitionInfluence_le_one D Q _).trans
      ((one_le_div (Real.rpow_pos_of_pos hnR _)).mpr hqlarge)
  push Not at hqlarge
  obtain ⟨hB, h2w_inv, hq2w, hq_le_p⟩ := W.small_coalition_bounds hδ0 hqlarge
  let P := W.params
  set L := P.ℓ - 1
  have hres := (P.toEquiPartitionFamily W.hp.pos).isKWiseResilient_designTribes
    (h := 6 * W.c₀ * P.w) (P.isLoadBalancing_rsPartitionFamily W.hp W.w_lt_p
      (le_trans (by norm_num) W.five_le_ell) q)
    ((by nlinarith [Nat.pow_le_pow_right W.w_pos (by norm_num : 2 ≤ 3),
        Nat.le_self_pow (by norm_num : 3 ≠ 0) P.w] :
      (2 * (6 * W.c₀ * P.w) + 3) * P.w ≤ (14 * W.c₀ + 3) * P.w ^ 3).trans ht)
  exact isKWiseResilient_wirePadFun W.inputLen_le
    (hq_le_p.trans (Nat.le_mul_of_pos_right P.p W.w_pos)) fun Q hQ D hD => (hres Q hQ D hD).trans
    (((mul_le_mul (W.resilience_front_factor_le hq2w hq_le_p) (mul_le_mul h2w_inv
      (mul_le_mul_of_nonneg_right (by linarith [W.loadBalance_excess_le hδ0 hqlarge] :
      (2 : ℝ) ^ L + (2 : ℝ) ^ P.w * ((q : ℝ) / P.p) ^ L ≤ (2 : ℝ) ^ L + 1) (Nat.cast_nonneg q))
      (by positivity) (by positivity)) (by positivity) (by norm_num)).trans ((by
        push_cast
        ring : _ = (((3 * (2 ^ L + 1) * 16 * W.c₀ : ℕ) : ℝ) * (P.w : ℝ) ^ 2) *
        (q : ℝ) / (n : ℝ)).trans_le (by gcongr))).trans_eq ((congrArg ((n : ℝ) ^ δ * (q : ℝ) / ·)
      (by rw [← Real.rpow_add hnR, add_sub_cancel, Real.rpow_one] :
        (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) = n).symm).trans
      (mul_div_mul_left _ _ (Real.rpow_pos_of_pos hnR _).ne')))

end RSResilientWitness

/-! ### Non-uniform circuit steps toward Meka (2017) Cor 7.4 and CZ (2019) Theorems 3 & 4 -/

/-- Translating `t ≥ (Real.log n) ^ 4` to the polynomial-in-`w` independence threshold. -/
private theorem cind_mul_w_cube_le_of_log_pow4 {Cind w n t : ℕ} (hw : 16 * Cind ≤ w)
    (h2wn : 2 ^ w ≤ n) (ht : (Real.log n) ^ 4 ≤ (t : ℝ)) : Cind * w ^ 3 ≤ t := by
  have hwlog : (w : ℝ) ≤ 2 * Real.log n := by
    have h1 := (Real.log_pow 2 w).symm.trans_le
      (Real.log_le_log (by positivity) (by exact_mod_cast h2wn : (2 : ℝ) ^ w ≤ n))
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) w]
  have hlog_ge : 8 * (Cind : ℝ) ≤ Real.log n := by cast_linarith [hw, hwlog]
  exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hwlog 3)
    (Nat.cast_nonneg _)).trans ((by ring : (Cind : ℝ) * (2 * Real.log n) ^ 3 =
      8 * (Cind : ℝ) * (Real.log n) ^ 3).trans_le
    ((mul_le_mul_of_nonneg_right hlog_ge (pow_nonneg (by linarith) 3)).trans
      ((by ring : Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4).trans_le ht)))

/-- Non-uniform depth-3 monotone Reed-Solomon circuit step toward Meka (2017) Corollary 7.4 and
[ChattopadhyayZuckerman2019] Theorem 4 (falls short of full explicitness because polynomial-time
Turing-machine / Word-RAM uniformity of the circuit family is not yet proved here; tracked in #895
and #3041). Exposes the concrete `W : RSResilientWitness δ n` and `W.circuit` of depth `≤ 3`,
size and fan-in `≤ n ^ c`, negation-freedom, monotonicity, `n ^ (-1/8)`-balance, and
`(q, q / n ^ (1 - δ))`-resilience under every `t`-wise independent distribution with
`t ≥ (Real.log n) ^ 4` for all `0 < δ`. -/
theorem exists_rsResilientCircuit_kWise {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (c N : ℕ), ∀ n ≥ N, ∃ W : RSResilientWitness δ n,
      let C := W.circuit
      let f : BitString n → Bool := fun x => C.eval Unbounded.interpretation x 0
      C.depth ≤ 3 ∧ C.size ≤ n ^ c ∧ C.FanInAtMost (n ^ c) ∧
      (∀ k, (C.program.lines k).op ≠ Unbounded.Op.not) ∧ Monotone f ∧
      ∀ t : ℕ, (Real.log n) ^ 4 ≤ (t : ℝ) →
        (∀ D : PMF (BitString n), IsKWiseIndependent t D →
          |∑ x, (D x).toReal * bitVal ℝ (f x) - 1 / 2| ≤ 1 / (n : ℝ) ^ (1 / 8 : ℝ)) ∧
        ∀ q : ℕ, IsKWiseResilient t q ((q : ℝ) / (n : ℝ) ^ (1 - δ)) f := by
  let ℓ := max 5 (Nat.ceil (4 / δ) + 1)
  let kG := 6 * (ℓ + 2)
  obtain ⟨N, hN⟩ := exists_rsResilientWitness δ
  refine ⟨kG + ℓ + 3, N, fun n hn => ?_⟩
  obtain ⟨W⟩ := hN n hn
  have hw28 := W.w_ge
  have hlen := W.inputLen_le
  have hf_eq : (fun x => W.circuit.eval Unbounded.interpretation x 0) =
      wirePadFun hlen (W.params.rsResilient W.hp.pos) := funext W.eval_circuit
  have hp_le_n : W.params.p ≤ n := (Nat.le_mul_of_pos_right W.params.p (by omega)).trans hlen
  have hn2 : 2 ≤ n := W.hp.two_le.trans hp_le_n
  have hnum_le : W.params.numParts ≤ n ^ (kG + ℓ) := by
    have hk_eq : W.params.kG = kG := by rw [W.kG_eq, W.c₀_eq, W.ell_eq]
    have hℓ_eq : W.params.ℓ = ℓ := W.ell_eq
    rw [RSResilientParams.numParts, pow_add, ← hk_eq, ← hℓ_eq]
    exact Nat.mul_le_mul (W.mG_le.trans (Nat.pow_le_pow_left hp_le_n _))
      (Nat.pow_le_pow_left hp_le_n _)
  have hsize : W.circuit.size ≤ n ^ (kG + ℓ + 3) := by
    rw [RSResilientWitness.circuit, Circuit.size_comp, Circuit.size_wiring, zero_add,
      W.params.size_rsResilientCircuit, pow_add]
    have hcube : 2 * n + 1 ≤ n ^ 3 := by
      rw [pow_succ, sq]
      nlinarith
    nlinarith [Nat.one_le_pow (kG + ℓ) n (by omega), show W.params.p + 1 ≤ 2 * n by omega]
  have hfan : W.circuit.FanInAtMost (n ^ (kG + ℓ + 3)) :=
    ((W.params.fanInAtMost_rsResilientCircuit W.hp.pos).comp
      (Circuit.fanInAtMost_wiring _ _)).mono
      (max_le (hnum_le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
        (max_le (hp_le_n.trans (Nat.le_self_pow (by omega) n))
          ((W.w_lt_p.le.trans hp_le_n).trans (Nat.le_self_pow (by omega) n))))
  refine ⟨W, by circuit_bound [RSResilientWitness.circuit],
    hsize, hfan, noNegation_append (fun idx => idx.elim0)
      (W.params.noNegation_rsResilientCircuit W.hp.pos),
    hf_eq.symm ▸ monotone_wirePadFun hlen (W.params.monotone_rsResilient W.hp.pos), fun t ht => ?_⟩
  have ht_all := cind_mul_w_cube_le_of_log_pow4 W.grow_indep W.two_pow_w_le_n ht
  exact ⟨fun D hD => by
    rw [hf_eq]
    change |∑ x, (D x).toReal * bitVal ℝ (W.params.rsResilient W.hp.pos
      (x ∘ (Fin.castLEOrderEmb hlen).toEmbedding)) - 1 / 2| ≤ _
    rw [(PMF.sum_map_mul D (fun x => x ∘ (Fin.castLEOrderEmb hlen).toEmbedding)
      (fun y => bitVal ℝ (W.params.rsResilient W.hp.pos y))).symm]
    exact W.bias_le_inv_rpow
      ((Nat.mul_le_mul_right (W.params.w ^ 3) (le_max_left _ _)).trans ht_all)
      (hD.map_comp_embedding (Fin.castLEOrderEmb hlen).toEmbedding),
    fun q => hf_eq.symm ▸ W.kWiseResilient_wirePadFun hδ0
      ((Nat.mul_le_mul_right (W.params.w ^ 3) (le_max_right _ _)).trans ht_all) q⟩

/-- Non-uniform depth-3 monotone Reed-Solomon circuit step toward [ChattopadhyayZuckerman2019]
Theorem 3 (falls short of full explicitness because polynomial-time Turing-machine / Word-RAM
uniformity is not yet proved here; tracked in #895 and #3041; stated in the asymptotic
`q / n ^ (1 - δ)` resilience form rather than Meka 2017 Lemma 7.3's `(w, v)` parameterization). -/
theorem exists_rsResilientCircuit_uniformDist {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ (c N : ℕ), ∀ n ≥ N, ∃ W : RSResilientWitness δ n,
      let C := W.circuit
      let f : BitString n → Bool := fun x => C.eval Unbounded.interpretation x 0
      C.depth ≤ 3 ∧ C.size ≤ n ^ c ∧ C.FanInAtMost (n ^ c) ∧
      (∀ k, (C.program.lines k).op ≠ Unbounded.Op.not) ∧ Monotone f ∧
      |𝔼 x, bitVal ℝ (f x) - 1 / 2| ≤ 1 / (n : ℝ) ^ (1 / 8 : ℝ) ∧
      ∀ q : ℕ, IsResilient q ((q : ℝ) / (n : ℝ) ^ (1 - δ)) f := by
  obtain ⟨c, N, hN⟩ := exists_rsResilientCircuit_kWise hδ0
  refine ⟨c, N, fun n hn => ?_⟩
  obtain ⟨W, hd, hs, hf, hnn, hmono, hkw⟩ := hN n hn
  have ⟨hbias, hres⟩ := hkw (Nat.ceil ((Real.log n) ^ 4)) (Nat.le_ceil _)
  refine ⟨W, hd, hs, hf, hnn, hmono, ?_, fun q => (hres q).isResilient⟩
  simpa only [sum_uniformOfFintype_mul] using
    hbias (PMF.uniformOfFintype _) (isKWiseIndependent_uniformOfFintype _)

/-! ### Non-vacuity and negative boundary witnesses -/

/-- Positive witness: `p = 5, w = 3, ℓ = 1, kG = 1, mG = 2` (depth ≤ 3, 61 gates, `1`-design). -/
private example :
    let P : RSResilientParams := ⟨5, 3, 1, 1, 2⟩
    (P.rsResilientCircuit (by decide)).depth ≤ 3 ∧ (P.rsResilientCircuit (by decide)).size = 61 ∧
    (P.toEquiPartitionFamily (by decide)).IsDesign 1 ∧
    (P.rsResilientCircuit (by decide)).eval Unbounded.interpretation (fun _ => true) 0 = true ∧
    (P.rsResilientCircuit (by decide)).eval Unbounded.interpretation (fun _ => false) 0 = false :=
  let P : RSResilientParams := ⟨5, 3, 1, 1, 2⟩
  ⟨P.depth_rsResilientCircuit_le (by decide), by simp [RSResilientParams.numParts],
    P.isDesign_rsPartitionFamily (by decide) (by decide) (by decide),
    by simp [RSResilientParams.rsResilient, RSResilientParams.toEquiPartitionFamily],
    by
      rw [P.eval_rsResilientCircuit, Bool.eq_false_iff, RSResilientParams.rsResilient]
      intro h
      obtain ⟨j, hj⟩ := (EquiPartitionFamily.partitionTribes_eq_true_iff _ _ _).mp
        ((EquiPartitionFamily.designTribes_eq_true_iff _ _).mp h ⟨0, by decide⟩)
      exact Bool.false_ne_true (hj _ (mem_image.mpr ⟨⟨0, by decide⟩, mem_univ _, rfl⟩))⟩

/-- Negative witness: at `w = p = 2`, `evalPt 1 = 0` in `ZMod 2` and `1`-wise independence fails. -/
private example :
    let P : RSResilientParams := ⟨2, 2, 1, 0, 1⟩
    P.evalPt 1 = 0 ∧ ¬ IsKWiseIndependentHash 1 (P.rsShiftFin (by decide)) := by
  let P : RSResilientParams := ⟨2, 2, 1, 0, 1⟩
  refine ⟨by decide, fun hh => ?_⟩
  have hdens := hh.dens_filter_restrict_eq (T := {(1 : Fin P.w)}) (by simp) (fun _ => (1 : Fin 2))
  have hempty : ({α : Fin P.numParts | ({(1 : Fin P.w)} : Finset (Fin P.w)).restrict
      (P.rsShiftFin (by decide) α) = fun _ => (1 : Fin 2)} : Finset (Fin P.numParts)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun α hα => absurd ((by
      simp [P, RSResilientParams.rsShiftFin, RSResilientParams.rsShift,
        RSResilientParams.rsShiftRaw, ZMod.finEquiv,
        (by decide : P.evalPt 1 = 0)] : P.rsShiftFin (by decide) α 1 = 0).symm.trans
      (congrFun (mem_filter.mp hα).2 ⟨1, mem_singleton_self 1⟩)) (by decide)
  rw [hempty, dens_empty, card_singleton, pow_one, Fintype.card_fin] at hdens
  norm_num at hdens

end Cslib.Circuits.Boolean
