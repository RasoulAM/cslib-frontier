/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.BenalohLeichter
public import CslibFrontier.Crypto.Protocols.SecretSharing.Massey
import CslibFrontier.Probability.Uniform.Translate
import Std.Data.TreeMap.Lemmas

/-!
# Distributional AND Marginal Secrecy and Constructive Formula Recombination

This module complements `CslibFrontier/Crypto/Protocols/SecretSharing/Massey.lean` and
`CslibFrontier/Computability/Circuit/SpanProgram/Composition.lean` with two intermediate
constructions for #5684:

1. **Per-block marginal secrecy of AND-composition:** For uniform keys over any finite field `F`,
   the `P₁`-block marginal (`viewDist_linearUniform_and_fst`) and `P₂`-block marginal
   (`viewDist_linearUniform_and_snd`) of `P₁.and P₂` are each distributed as the corresponding
   component's view of a uniformly random secret, hence are independent of `secret` even for
   coalitions authorized in that factor.
2. **Constructive (zero-`Classical.choose`) recombination for `posFormulaMSP`:**
   `PosFormula.recombWeights` and `PosFormula.reconstruct` propagate the combinators
   `MonotoneSpanProgram.recombWeights{Singleton, OrLeft, OrRight, And}` recursively along any
   constant-free monotone Boolean formula `φ : PosFormula n` over any field `F`, reconstructing
   `secret` deterministically for every authorized coalition (`PosFormula.reconstruct_linearShare`)
   and agreeing identically with `BenalohLeichter.reconstruct` under `posFormulaPartyShareEquiv`
   (`reconstruct_posFormulaMSP_eq_benalohLeichter`).

## Scope

* No primary-source theorem, section, or page locators in Karchmer and Wigderson (1993) or
  Benaloh and Leichter (1988) are claimed here, no efficiency certificates (#5293) are proved, and
  no endpoint is registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Circuits.Boolean.PosFormula.recombWeightBits`: field-independent `{0, 1}`
  recombination-weight indicator vector for coalition member `i : S` in `posFormulaMSP F φ`,
  computed in a single pass.
* `Cslib.Circuits.Boolean.PosFormula.recombWeights`: constructive (zero-`Classical.choose`)
  row-weight family for `posFormulaMSP F φ` on coalition `S`, staged per party via
  `recombWeightBits`.
* `Cslib.Circuits.Boolean.PosFormula.reconstruct`: constructive computable single-pass linear
  combiner for `posFormulaMSP F φ`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_fst`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_snd`: secret-independent block
  marginals for uniform MSP AND-composition.
* `Cslib.Circuits.Boolean.PosFormula.recombWeightBits_var`,
  `Cslib.Circuits.Boolean.PosFormula.recombWeightBits_and`,
  `Cslib.Circuits.Boolean.PosFormula.recombWeightBits_or`: structural equations for the
  field-independent recombination-weight indicator vector.
* `Cslib.Circuits.Boolean.PosFormula.recombWeights_var`,
  `Cslib.Circuits.Boolean.PosFormula.recombWeights_and`,
  `Cslib.Circuits.Boolean.PosFormula.recombWeights_or`: structural equations matching
  `MonotoneSpanProgram.recombWeights{Singleton, And, OrLeft, OrRight}`.
* `Cslib.Circuits.Boolean.PosFormula.sum_vecMul_recombWeights`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_eq_sum_dotProduct_recombWeights`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_var`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_and`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_or`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_linearShare`: target-vector witness correctness,
  exact linear-combination agreement, structural equations, and deterministic reconstruction for
  `posFormulaMSP F φ`.
* `Cslib.Crypto.Protocols.SecretSharing.reconstruct_posFormulaMSP_eq_benalohLeichter`: exact
  combiner agreement with `BenalohLeichter.reconstruct` on every authorized coalition.

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6,
  Section 22.5.2 (pp. 977-984; Construction 22.2 on pp. 979-980).
* M. Karchmer and A. Wigderson, *On Span Programs*, Proceedings of Structure in Complexity Theory,
  pp. 102–111, 1993 (locator not verified).
* J. Benaloh and J. Leichter, *Generalized Secret Sharing and Monotone Functions*, CRYPTO 1988,
  LNCS 403, pp. 27–35 (locator not verified).
-/

public section

open scoped Matrix

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Probability Cslib.Probability.PMF

section ANDMarginalSecrecy

variable {F Party : Type*} [Field F] [Fintype F]

private theorem map_viewDist_linearUniform_and {ShareB : Party → Type*}
    (P₁ P₂ : MonotoneSpanProgram F Party) (s : Finset Party) (secret : F)
    (proj : ((i : s) → LinearShare (P₁.and P₂) i.val) → ((i : s) → ShareB i.val))
    (target : F → PMF ((i : s) → ShareB i.val))
    (hstep : ∀ (rSplit : F),
      (((linearUniformAccessScheme P₁).shareDist
          (uniformOfFintype (LinearKey P₁)) (secret - rSplit)).bind fun sh₁ =>
        ((linearUniformAccessScheme P₂).shareDist
            (uniformOfFintype (LinearKey P₂)) rSplit).map
          fun sh₂ => (fun i => Fin.append (sh₁ i) (sh₂ i) :
            (i : Party) → LinearShare (P₁.and P₂) i)).map (proj ∘ s.restrict) =
        target rSplit) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map proj =
      (uniformOfFintype F).bind target := by
  rw [AccessScheme.viewDist_eq_map_shareDist, PMF.map_comp,
    shareDist_linearUniformAccessScheme_and P₁ P₂ secret]
  refine (PMF.map_bind _ _ _).trans ?_
  congr 1
  exact funext hstep

/-- **Left-block marginal secrecy of AND-composition:** for *every* coalition `s` (even one
authorized in `P₁`), the `P₁`-block marginal of `P₁.and P₂` equals `P₁`'s view of a uniformly
random secret and is therefore independent of `secret`. -/
theorem viewDist_linearUniform_and_fst (P₁ P₂ : MonotoneSpanProgram F Party)
    (s : Finset Party) (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map
        (fun v (i : s) r₁ => v i (Fin.castAdd (P₂.rowDim i.val) r₁)) =
      (uniformOfFintype F).bind fun u =>
        (linearUniformAccessScheme P₁).viewDist (uniformOfFintype (LinearKey P₁)) s u := by
  let proj : ((i : s) → LinearShare (P₁.and P₂) i.val) → ((i : s) → LinearShare P₁ i.val) :=
    fun v (i : s) r₁ => v i (Fin.castAdd (P₂.rowDim i.val) r₁)
  refine (map_viewDist_linearUniform_and P₁ P₂ s secret proj _ fun rSplit => ?_).trans
    (uniformOfFintype_bind_sub_left secret _)
  refine (PMF.map_bind _ _ _).trans ?_
  have hinner : ∀ sh₁ : (i : Party) → LinearShare P₁ i,
      (((linearUniformAccessScheme P₂).shareDist
          (uniformOfFintype (LinearKey P₂)) rSplit).map
        fun sh₂ => (fun i => Fin.append (sh₁ i) (sh₂ i) :
          (i : Party) → LinearShare (P₁.and P₂) i)).map (proj ∘ s.restrict) =
        PMF.pure (s.restrict sh₁) := fun sh₁ => by
    refine (PMF.map_comp _ _ _).trans ?_
    have hconst : (proj ∘ s.restrict) ∘
        (fun (sh₂ : (i : Party) → LinearShare P₂ i) =>
          (fun i => Fin.append (sh₁ i) (sh₂ i) :
            (i : Party) → LinearShare (P₁.and P₂) i)) =
        Function.const _ (s.restrict sh₁) := by
      funext sh₂ i r₁
      exact Fin.append_left (sh₁ i.val) (sh₂ i.val) r₁
    rw [hconst, PMF.map_const]
  simp_rw [hinner]
  exact (AccessScheme.viewDist_eq_map_shareDist _ _ _ _).symm

/-- **Right-block marginal secrecy of AND-composition:** for *every* coalition `s` (even one
authorized in `P₂`), the `P₂`-block marginal of `P₁.and P₂` equals `P₂`'s view of a uniformly
random secret and is therefore independent of `secret`. -/
theorem viewDist_linearUniform_and_snd (P₁ P₂ : MonotoneSpanProgram F Party)
    (s : Finset Party) (secret : F) :
    ((linearUniformAccessScheme (P₁.and P₂)).viewDist
        (uniformOfFintype (LinearKey (P₁.and P₂))) s secret).map
        (fun v (i : s) r₂ => v i (Fin.natAdd (P₁.rowDim i.val) r₂)) =
      (uniformOfFintype F).bind fun r =>
        (linearUniformAccessScheme P₂).viewDist (uniformOfFintype (LinearKey P₂)) s r := by
  let proj : ((i : s) → LinearShare (P₁.and P₂) i.val) → ((i : s) → LinearShare P₂ i.val) :=
    fun v (i : s) r₂ => v i (Fin.natAdd (P₁.rowDim i.val) r₂)
  refine map_viewDist_linearUniform_and P₁ P₂ s secret proj _ fun rSplit => ?_
  refine (PMF.map_bind _ _ _).trans ?_
  have hinner : ∀ sh₁ : (i : Party) → LinearShare P₁ i,
      (((linearUniformAccessScheme P₂).shareDist
          (uniformOfFintype (LinearKey P₂)) rSplit).map
        fun sh₂ => (fun i => Fin.append (sh₁ i) (sh₂ i) :
          (i : Party) → LinearShare (P₁.and P₂) i)).map (proj ∘ s.restrict) =
        (linearUniformAccessScheme P₂).viewDist
          (uniformOfFintype (LinearKey P₂)) s rSplit := fun sh₁ => by
    refine (PMF.map_comp _ _ _).trans ?_
    have hproj : (proj ∘ s.restrict) ∘
        (fun (sh₂ : (i : Party) → LinearShare P₂ i) =>
          (fun i => Fin.append (sh₁ i) (sh₂ i) :
            (i : Party) → LinearShare (P₁.and P₂) i)) =
        s.restrict := by
      funext sh₂ i r₂
      exact Fin.append_right (sh₁ i.val) (sh₂ i.val) r₂
    rw [hproj]
    exact (AccessScheme.viewDist_eq_map_shareDist _ _ _ _).symm
  simp_rw [hinner, PMF.bind_const]

end ANDMarginalSecrecy

end Cslib.Crypto.Protocols.SecretSharing

/-! ### Constructive recombination for `posFormulaMSP` and Benaloh–Leichter equivalence -/

namespace Cslib.Circuits.Boolean.PosFormula

open Cslib.Circuits Cslib.Crypto.Protocols.SecretSharing

variable {n : ℕ}

private def initCoalitionMap (S : Finset (Fin n)) : Std.TreeMap ℕ ℕ :=
  (S.sort (· ≤ ·)).foldl (fun acc p => acc.insert p.val 0) ∅

private theorem getElem?_foldl_insert_zero (l : List (Fin n)) (m : Std.TreeMap ℕ ℕ)
    (q : Fin n) :
    (l.foldl (fun acc (p : Fin n) => acc.insert p.val 0) m)[q.val]? =
      if q ∈ l then some 0 else m[q.val]? := by
  induction l generalizing m with
  | nil => simp
  | cons a tl ih =>
      simp only [List.foldl_cons, ih, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq,
        Fin.val_inj, List.mem_cons]
      by_cases hq : q ∈ tl
      · simp [hq]
      · by_cases ha : q = a
        · subst ha; simp [hq]
        · simp [hq, ha, Ne.symm ha]

private theorem getElem?_initCoalitionMap (S : Finset (Fin n)) (q : Fin n) :
    (initCoalitionMap S)[q.val]? = if q ∈ S then some 0 else none := by
  simpa [initCoalitionMap, Std.TreeMap.getElem?_emptyc, Finset.mem_sort] using
    getElem?_foldl_insert_zero (S.sort (· ≤ ·)) ∅ q

private def appendFalse (k : ℕ) (acc : Array Bool) : Array Bool :=
  match k with
  | 0 => acc
  | k + 1 => appendFalse k (acc.push false)

private theorem appendFalse_eq (k : ℕ) (acc : Array Bool) :
    appendFalse k acc = acc ++ Array.replicate k false := by
  induction k generalizing acc with
  | zero => simp [appendFalse]
  | succ k ih =>
      apply Array.toList_inj.mp
      simp [appendFalse, ih, List.replicate_succ]

private def collectRecombWeights (mem : Std.TreeMap ℕ ℕ) (p : Fin n) :
    PosFormula n → Bool × ℕ × (Array Bool → Array Bool)
  | .var q =>
      ((mem[q.val]?).isSome, if q = p then 1 else 0, if q = p then fun acc => acc.push true else id)
  | .and L R =>
      let resL := collectRecombWeights mem p L
      let resR := collectRecombWeights mem p R
      (resL.1 && resR.1, resL.2.1 + resR.2.1, fun acc => resR.2.2 (resL.2.2 acc))
  | .or L R =>
      let resL := collectRecombWeights mem p L
      let resR := collectRecombWeights mem p R
      (resL.1 || resR.1, resL.2.1 + resR.2.1,
        if resL.1 then fun acc => appendFalse resR.2.1 (resL.2.2 acc)
        else fun acc => resR.2.2 (appendFalse resL.2.1 acc))

private def recombWeightArray (S : Finset (Fin n)) (p : Fin n) : PosFormula n → Array Bool
  | .var q => if q = p then #[true] else #[]
  | .and L R => recombWeightArray S p L ++ recombWeightArray S p R
  | .or L R =>
      if L.eval (fun i => decide (i ∈ S)) then
        recombWeightArray S p L ++ Array.replicate (R.partyLeafCount p) false
      else
        Array.replicate (L.partyLeafCount p) false ++ recombWeightArray S p R

private theorem size_recombWeightArray (S : Finset (Fin n)) (p : Fin n) :
    ∀ φ : PosFormula n, (recombWeightArray S p φ).size = φ.partyLeafCount p
  | .var q => by by_cases h : q = p <;> simp [recombWeightArray, PosFormula.partyLeafCount, h]
  | .and L R => by
      simp [recombWeightArray, PosFormula.partyLeafCount,
        size_recombWeightArray S p L, size_recombWeightArray S p R]
  | .or L R => by
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp [recombWeightArray, PosFormula.partyLeafCount, hL,
          size_recombWeightArray S p L]
      · have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp [recombWeightArray, PosFormula.partyLeafCount, hLf,
          size_recombWeightArray S p R]

private theorem collectRecombWeights_spec {S : Finset (Fin n)} {mem : Std.TreeMap ℕ ℕ}
    (hmem : ∀ q : Fin n, (mem[q.val]?).isSome ↔ q ∈ S) (p : Fin n) :
    ∀ φ : PosFormula n,
      (collectRecombWeights mem p φ).1 = φ.eval (fun i => decide (i ∈ S)) ∧
      (collectRecombWeights mem p φ).2.1 = φ.partyLeafCount p ∧
      ∀ acc, (collectRecombWeights mem p φ).2.2 acc = acc ++ recombWeightArray S p φ
  | .var q => by
      refine ⟨by
        rw [collectRecombWeights, eval_var, Bool.eq_iff_iff, decide_eq_true_eq]
        exact hmem q, rfl, fun acc => ?_⟩
      by_cases h : q = p <;> simp [collectRecombWeights, recombWeightArray, h]
  | .and L R => by
      obtain ⟨hbL, hcL, hfL⟩ := collectRecombWeights_spec hmem p L
      obtain ⟨hbR, hcR, hfR⟩ := collectRecombWeights_spec hmem p R
      simp [collectRecombWeights, eval_and, PosFormula.partyLeafCount, recombWeightArray,
        hbL, hbR, hcL, hcR, hfL, hfR, Array.append_assoc]
  | .or L R => by
      obtain ⟨hbL, hcL, hfL⟩ := collectRecombWeights_spec hmem p L
      obtain ⟨hbR, hcR, hfR⟩ := collectRecombWeights_spec hmem p R
      refine ⟨by simp [collectRecombWeights, hbL, hbR],
        by simp [collectRecombWeights, hcL, hcR, PosFormula.partyLeafCount], fun acc => ?_⟩
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp [collectRecombWeights, recombWeightArray, hbL, hL, hcR, hfL, appendFalse_eq,
          Array.append_assoc]
      · have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp [collectRecombWeights, recombWeightArray, hbL, hLf, hcL, hfR, appendFalse_eq,
          Array.append_assoc]

/-- Field-independent `{0, 1}` recombination-weight indicator vector for coalition member `i : S`
in `posFormulaMSP F φ`, computed in a single `O((|S| + |φ|) log (|S| + 1))` pass without
rebuilding `posFormulaMSP`. -/
@[noinline]
def recombWeightBits (φ : PosFormula n) (S : Finset (Fin n)) (i : S) :
    Vector Bool (φ.partyLeafCount i.val) :=
  let mem := initCoalitionMap S
  match hres : collectRecombWeights mem i.val φ with
  | (_, _, build) =>
    let arr := build #[]
    have hmem : ∀ q : Fin n, (mem[q.val]?).isSome ↔ q ∈ S := fun q => by
      simp [mem, getElem?_initCoalitionMap]
    have ⟨_, _, hbuild⟩ := collectRecombWeights_spec hmem i.val φ
    have hsize : arr.size = φ.partyLeafCount i.val := by
      rw [hres] at hbuild
      rw [show arr = #[] ++ recombWeightArray S i.val φ from hbuild #[],
        Array.empty_append, size_recombWeightArray]
    ⟨arr, hsize⟩

private theorem recombWeightBits_toArray (φ : PosFormula n) (S : Finset (Fin n)) (i : S) :
    (φ.recombWeightBits S i).toArray = recombWeightArray S i.val φ := by
  dsimp only [recombWeightBits]
  have hmem : ∀ q : Fin n, ((initCoalitionMap S)[q.val]?).isSome ↔ q ∈ S := fun q => by
    simp [getElem?_initCoalitionMap]
  simpa using (collectRecombWeights_spec hmem i.val φ).2.2 #[]

/-- On a variable leaf `.var p`, `recombWeightBits` marks the single row of `p` as `true` and is
empty for every other party. -/
@[simp, scoped grind =]
theorem recombWeightBits_var (p : Fin n) (S : Finset (Fin n)) (i : S) :
    (PosFormula.var p).recombWeightBits S i =
      Vector.replicate ((PosFormula.var p).partyLeafCount i.val) true := by
  apply Vector.toArray_inj.mp
  rw [recombWeightBits_toArray]
  by_cases h : p = i.val <;> simp [recombWeightArray, partyLeafCount, h]

/-- On a conjunction `.and L R`, `recombWeightBits` concatenates the left and right indicator
vectors. -/
@[simp, scoped grind =]
theorem recombWeightBits_and (L R : PosFormula n) (S : Finset (Fin n)) (i : S) :
    (L.and R).recombWeightBits S i = L.recombWeightBits S i ++ R.recombWeightBits S i := by
  apply Vector.toArray_inj.mp
  simp [recombWeightBits_toArray, recombWeightArray]

/-- On a disjunction `.or L R`, `recombWeightBits` pads the left indicator vector with `false`
entries on the right when `L` evaluates to `true` on `S`, and pads the right indicator vector with
`false` entries on the left otherwise. -/
@[simp, scoped grind =]
theorem recombWeightBits_or (L R : PosFormula n) (S : Finset (Fin n)) (i : S) :
    (L.or R).recombWeightBits S i =
      if L.eval (fun j => decide (j ∈ S)) then
        L.recombWeightBits S i ++ Vector.replicate (R.partyLeafCount i.val) false
      else
        Vector.replicate (L.partyLeafCount i.val) false ++ R.recombWeightBits S i := by
  apply Vector.toArray_inj.mp
  by_cases hL : L.eval (fun j => decide (j ∈ S)) = true
  · simp [recombWeightBits_toArray, recombWeightArray, hL]
  · have hLf : L.eval (fun j => decide (j ∈ S)) = false := Bool.eq_false_iff.mpr hL
    simp [recombWeightBits_toArray, recombWeightArray, hLf]

/-- Constructive (zero-`Classical.choose`) row-weight family for `posFormulaMSP F φ` on coalition
`S`, staged per party via `recombWeightBits` so that the `O((|S| + |φ|) log (|S| + 1))` tree
traversal runs once per party rather than once per row. -/
@[expose, macro_inline]
def recombWeights (F : Type*) [Field F] (φ : PosFormula n) (S : Finset (Fin n)) (i : S) :
    Fin ((posFormulaMSP F φ).rowDim i.val) → F :=
  let bits := φ.recombWeightBits S i
  fun r => if bits[r.val]'(by rw [← posFormulaMSP_rowDim F]; exact r.isLt) then 1 else 0

/-- On a variable leaf `.var p`, `recombWeights` agrees with
`MonotoneSpanProgram.recombWeightsSingleton`. -/
@[simp]
theorem recombWeights_var (F : Type*) [Field F] (p : Fin n) (S : Finset (Fin n)) :
    (PosFormula.var p).recombWeights F S = MonotoneSpanProgram.recombWeightsSingleton F p S := by
  funext i r
  simp [recombWeights, recombWeightBits_var, MonotoneSpanProgram.recombWeightsSingleton]

/-- On a conjunction `.and L R`, `recombWeights` agrees with
`MonotoneSpanProgram.recombWeightsAnd`. -/
@[simp]
theorem recombWeights_and (F : Type*) [Field F] (L R : PosFormula n) (S : Finset (Fin n)) :
    (L.and R).recombWeights F S =
      MonotoneSpanProgram.recombWeightsAnd (posFormulaMSP F L) (posFormulaMSP F R)
        (L.recombWeights F S) (R.recombWeights F S) := by
  funext i r
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · have hlt : r₁.val < L.partyLeafCount i.val := posFormulaMSP_rowDim F L i.val ▸ r₁.isLt
    simp [recombWeights, recombWeightBits_and, MonotoneSpanProgram.recombWeightsAnd,
      partyLeafCount, Vector.getElem_append, hlt]
  · simp [recombWeights, recombWeightBits_and, MonotoneSpanProgram.recombWeightsAnd,
      partyLeafCount, Vector.getElem_append, posFormulaMSP_rowDim]

/-- On a disjunction `.or L R`, `recombWeights` agrees with `recombWeightsOrLeft` when `L`
evaluates to `true` on `S`, and with `recombWeightsOrRight` otherwise. -/
@[simp]
theorem recombWeights_or (F : Type*) [Field F] (L R : PosFormula n) (S : Finset (Fin n)) :
    (L.or R).recombWeights F S =
      if L.eval (fun i => decide (i ∈ S)) then
        MonotoneSpanProgram.recombWeightsOrLeft (posFormulaMSP F L) (posFormulaMSP F R)
          (L.recombWeights F S)
      else
        MonotoneSpanProgram.recombWeightsOrRight (posFormulaMSP F L) (posFormulaMSP F R)
          (R.recombWeights F S) := by
  funext i r
  by_cases hL : L.eval (fun j => decide (j ∈ S)) = true
  · simp only [hL, ↓reduceIte]
    refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
    · have hlt : r₁.val < L.partyLeafCount i.val := posFormulaMSP_rowDim F L i.val ▸ r₁.isLt
      simp [recombWeights, recombWeightBits_or, hL, MonotoneSpanProgram.recombWeightsOrLeft,
        partyLeafCount, Vector.getElem_append, hlt]
    · simp [recombWeights, recombWeightBits_or, hL, MonotoneSpanProgram.recombWeightsOrLeft,
        partyLeafCount, Vector.getElem_append, posFormulaMSP_rowDim]
  · have hLf : L.eval (fun j => decide (j ∈ S)) = false := Bool.eq_false_iff.mpr hL
    simp only [hLf, Bool.false_eq_true, ↓reduceIte]
    refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
    · have hlt : r₁.val < L.partyLeafCount i.val := posFormulaMSP_rowDim F L i.val ▸ r₁.isLt
      simp [recombWeights, recombWeightBits_or, hLf, MonotoneSpanProgram.recombWeightsOrRight,
        partyLeafCount, Vector.getElem_append, hlt]
    · simp [recombWeights, recombWeightBits_or, hLf, MonotoneSpanProgram.recombWeightsOrRight,
        partyLeafCount, Vector.getElem_append, posFormulaMSP_rowDim]

/-- On every authorized coalition `S`, `φ.recombWeights F S` linearly combines the rows of
`posFormulaMSP F φ` to its target vector. -/
theorem sum_vecMul_recombWeights (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) {S : Finset (Fin n)},
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∑ i : S, Matrix.vecMul (φ.recombWeights F S i) ((posFormulaMSP F φ).matrix i.val) =
        (posFormulaMSP F φ).target
  | .var p, S, hS => by
      simp only [eval_var, decide_eq_true_eq] at hS
      rw [recombWeights_var]
      exact MonotoneSpanProgram.sum_vecMul_recombWeightsSingleton p hS
  | .and L R, S, hS => by
      simp only [eval_and, Bool.and_eq_true] at hS
      rw [recombWeights_and]
      exact MonotoneSpanProgram.sum_vecMul_recombWeightsAnd (posFormulaMSP F L) (posFormulaMSP F R)
        (L.recombWeights F S) (R.recombWeights F S)
        (sum_vecMul_recombWeights F L hS.left) (sum_vecMul_recombWeights F R hS.right)
  | .or L R, S, hS => by
      simp only [eval_or, Bool.or_eq_true] at hS
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp only [recombWeights_or, hL, ↓reduceIte]
        exact MonotoneSpanProgram.sum_vecMul_recombWeightsOrLeft (posFormulaMSP F L)
          (posFormulaMSP F R) (L.recombWeights F S) (sum_vecMul_recombWeights F L hL)
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp only [recombWeights_or, hLf, Bool.false_eq_true, ↓reduceIte]
        exact MonotoneSpanProgram.sum_vecMul_recombWeightsOrRight (posFormulaMSP F L)
          (posFormulaMSP F R) (R.recombWeights F S) (sum_vecMul_recombWeights F R hR)

private theorem reconstructBound_left {rowDim : Fin n → ℕ} {L R : PosFormula n}
    {m : Std.TreeMap ℕ ℕ}
    (hbound : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      idx + (L.partyLeafCount p + R.partyLeafCount p) ≤ rowDim p) :
    ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx → idx + L.partyLeafCount p ≤ rowDim p :=
  fun p idx hq => Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) idx) (hbound p idx hq)

private theorem reconstructBound_right {S : Finset (Fin n)} {rowDim : Fin n → ℕ}
    {L R : PosFormula n} {m m₁ : Std.TreeMap ℕ ℕ}
    (hmem : ∀ p : Fin n, (m[p.val]?).isSome ↔ p ∈ S)
    (hmem₁ : ∀ p : Fin n, (m₁[p.val]?).isSome ↔ p ∈ S)
    (hadv₁ : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      m₁[p.val]? = some (idx + L.partyLeafCount p))
    (hbound : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      idx + (L.partyLeafCount p + R.partyLeafCount p) ≤ rowDim p) :
    ∀ (p : Fin n) (idx : ℕ), m₁[p.val]? = some idx → idx + R.partyLeafCount p ≤ rowDim p := by
  intro p idx hq
  have hpS : p ∈ S := (hmem₁ p).mp (by simp [hq])
  obtain ⟨idx₀, hq₀⟩ := Option.isSome_iff_exists.mp ((hmem p).mpr hpS)
  have hidx : idx = idx₀ + L.partyLeafCount p := Option.some.inj (hq.symm.trans (hadv₁ p idx₀ hq₀))
  have hb := hbound p idx₀ hq₀
  omega

private theorem reconstructStep_var_none {p : Fin n} {m : Std.TreeMap ℕ ℕ}
    (h : m[p.val]? = none) :
    ∀ (q : Fin n) (idx : ℕ), m[q.val]? = some idx →
      m[q.val]? = some (idx + (PosFormula.var p).partyLeafCount q) := by
  intro q idx hq
  have hne : p ≠ q := fun hpq => by subst hpq; simp [h] at hq
  simpa [PosFormula.partyLeafCount, hne] using hq

private theorem reconstructStep_var_some {S : Finset (Fin n)} {p : Fin n} {idx : ℕ}
    {m : Std.TreeMap ℕ ℕ} (hmem : ∀ q : Fin n, (m[q.val]?).isSome ↔ q ∈ S)
    (h : m[p.val]? = some idx) :
    (∀ q : Fin n, ((m.insert p.val (idx + 1))[q.val]?).isSome ↔ q ∈ S) ∧
    (∀ (q : Fin n) (idx' : ℕ), m[q.val]? = some idx' →
      (m.insert p.val (idx + 1))[q.val]? = some (idx' + (PosFormula.var p).partyLeafCount q)) := by
  have hp : p ∈ S := (hmem p).mp (by simp [h])
  refine ⟨fun q => ?_, fun q idx' hq => ?_⟩
  · simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, Fin.val_inj]
    by_cases hpq : p = q
    · subst hpq; simp [hp]
    · simp only [hpq, ↓reduceIte]
      exact hmem q
  · simp only [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, Fin.val_inj]
    by_cases hpq : p = q
    · subst hpq
      have hidx : idx = idx' := Option.some.inj (h.symm.trans hq)
      simp [PosFormula.partyLeafCount, hidx]
    · simp [PosFormula.partyLeafCount, hpq, hq]

private theorem reconstructIdx_lt_rowDim {rowDim : Fin n → ℕ} {p : Fin n} {idx : ℕ}
    {m : Std.TreeMap ℕ ℕ} (h : m[p.val]? = some idx)
    (hbound : ∀ (q : Fin n) (k : ℕ), m[q.val]? = some k →
      k + (PosFormula.var p).partyLeafCount q ≤ rowDim q) :
    idx < rowDim p := by
  have hb := hbound p idx h
  simp only [PosFormula.partyLeafCount, ↓reduceIte] at hb
  omega

private theorem reconstructStep_comp {L R : PosFormula n} {m m₁ m₂ : Std.TreeMap ℕ ℕ}
    (h₁ : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      m₁[p.val]? = some (idx + L.partyLeafCount p))
    (h₂ : ∀ (p : Fin n) (idx : ℕ), m₁[p.val]? = some idx →
      m₂[p.val]? = some (idx + R.partyLeafCount p)) :
    ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      m₂[p.val]? = some (idx + (L.partyLeafCount p + R.partyLeafCount p)) := by
  intro p idx hq
  simpa [Nat.add_assoc] using h₂ p (idx + L.partyLeafCount p) (h₁ p idx hq)

private def reconstructAux (F : Type*) [Field F] (S : Finset (Fin n)) (rowDim : Fin n → ℕ)
    (v : (i : S) → Fin (rowDim i.val) → F) :
    (ψ : PosFormula n) → (m : Std.TreeMap ℕ ℕ) →
    (∀ p : Fin n, (m[p.val]?).isSome ↔ p ∈ S) →
    (∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx → idx + ψ.partyLeafCount p ≤ rowDim p) →
    Bool × F × { m' : Std.TreeMap ℕ ℕ //
      (∀ p : Fin n, (m'[p.val]?).isSome ↔ p ∈ S) ∧
      (∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
        m'[p.val]? = some (idx + ψ.partyLeafCount p)) }
  | .var p, m, hmem, hbound =>
      match h : m[p.val]? with
      | none => (false, 0, ⟨m, hmem, reconstructStep_var_none h⟩)
      | some idx =>
          (true, v ⟨p, (hmem p).mp (Option.isSome_of_eq_some h)⟩
            ⟨idx, reconstructIdx_lt_rowDim h hbound⟩,
            ⟨m.insert p.val (idx + 1), reconstructStep_var_some hmem h⟩)
  | .and L R, m, hmem, hbound =>
      let resL := reconstructAux F S rowDim v L m hmem (reconstructBound_left hbound)
      let resR := reconstructAux F S rowDim v R resL.2.2.val resL.2.2.property.1
        (reconstructBound_right hmem resL.2.2.property.1 resL.2.2.property.2 hbound)
      (resL.1 && resR.1, resL.2.1 + resR.2.1,
        ⟨resR.2.2.val, resR.2.2.property.1,
          reconstructStep_comp resL.2.2.property.2 resR.2.2.property.2⟩)
  | .or L R, m, hmem, hbound =>
      let resL := reconstructAux F S rowDim v L m hmem (reconstructBound_left hbound)
      let resR := reconstructAux F S rowDim v R resL.2.2.val resL.2.2.property.1
        (reconstructBound_right hmem resL.2.2.property.1 resL.2.2.property.2 hbound)
      (resL.1 || resR.1, if resL.1 then resL.2.1 else resR.2.1,
        ⟨resR.2.2.val, resR.2.2.property.1,
          reconstructStep_comp resL.2.2.property.2 resR.2.2.property.2⟩)

private theorem sum_dotProduct_recombWeightsSingleton (F : Type*) [Field F] (p : Fin n)
    (S : Finset (Fin n)) (v : (i : S) → LinearShare (posFormulaMSP F (.var p)) i.val) :
    ∑ i : S, dotProduct (MonotoneSpanProgram.recombWeightsSingleton F p S i) (v i) =
      if hp : p ∈ S then
        v ⟨p, hp⟩ (Fin.cast (MonotoneSpanProgram.singleton_rowDim_self (F := F) p).symm 0)
      else 0 := by
  by_cases hp : p ∈ S
  · simp only [hp, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · have h1 : (posFormulaMSP F (.var p)).rowDim p = 1 :=
        MonotoneSpanProgram.singleton_rowDim_self (F := F) p
      change ∑ r : Fin ((posFormulaMSP F (.var p)).rowDim p),
        MonotoneSpanProgram.recombWeightsSingleton F p S ⟨p, hp⟩ r * v ⟨p, hp⟩ r = _
      rw [Finset.sum_eq_single (Fin.cast h1.symm 0)]
      · simp [MonotoneSpanProgram.recombWeightsSingleton]
      · intro r _ hr
        exact absurd (Fin.ext (Nat.lt_one_iff.mp (h1 ▸ r.isLt))) hr
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro i _ hne
      have hne' : i.val ≠ p := fun h => hne (Subtype.ext h)
      change ∑ r : Fin ((MonotoneSpanProgram.singleton F p).rowDim i.val), _ = 0
      simp [MonotoneSpanProgram.singleton_rowDim_of_ne hne']
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp only [hp, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : i.val ≠ p := fun h => hp (h ▸ i.property)
    change ∑ r : Fin ((MonotoneSpanProgram.singleton F p).rowDim i.val), _ = 0
    simp [MonotoneSpanProgram.singleton_rowDim_of_ne hne]

private theorem reconstructRight_entry {F : Type*} [Field F] {n : ℕ}
    {S : Finset (Fin n)} {rowDim : Fin n → ℕ}
    {v : (i : S) → Fin (rowDim i.val) → F}
    {L : PosFormula n} {m m' : Std.TreeMap ℕ ℕ}
    (hmem : ∀ p : Fin n, (m[p.val]?).isSome ↔ p ∈ S)
    (hmem' : ∀ p : Fin n, (m'[p.val]?).isSome ↔ p ∈ S)
    (hstep : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
      m'[p.val]? = some (idx + L.partyLeafCount p))
    (i : S) (r₂ : ℕ)
    (h₁ : (m'[i.val.val]?.get ((hmem' i.val).mpr i.property)) + r₂ < rowDim i.val)
    (h₂ : (m[i.val.val]?.get ((hmem i.val).mpr i.property)) +
      ((posFormulaMSP F L).rowDim i.val + r₂) < rowDim i.val) :
    v i ⟨_, h₁⟩ = v i ⟨_, h₂⟩ := by
  have hs := hstep i.val _ (Option.some_get ((hmem i.val).mpr i.property)).symm
  exact congrArg (v i) (Fin.ext (by
    dsimp only; rw [Option.get_of_eq_some _ hs]; simp [posFormulaMSP_rowDim, Nat.add_assoc]))

private theorem reconstructAux_spec (F : Type*) [Field F] (S : Finset (Fin n))
    (rowDim : Fin n → ℕ) (v : (i : S) → Fin (rowDim i.val) → F) :
    ∀ (ψ : PosFormula n) (m : Std.TreeMap ℕ ℕ)
      (hmem : ∀ p : Fin n, (m[p.val]?).isSome ↔ p ∈ S)
      (hbound : ∀ (p : Fin n) (idx : ℕ), m[p.val]? = some idx →
        idx + ψ.partyLeafCount p ≤ rowDim p),
      let res := reconstructAux F S rowDim v ψ m hmem hbound
      res.1 = ψ.eval (fun i => decide (i ∈ S)) ∧
      res.2.1 = ∑ i : S, dotProduct (ψ.recombWeights F S i) fun r =>
        v i ⟨(m[i.val.val]?.get ((hmem i.val).mpr i.property)) + r.val, by
          have hb := hbound i.val _ (Option.some_get ((hmem i.val).mpr i.property)).symm
          have hr : r.val < ψ.partyLeafCount i.val := posFormulaMSP_rowDim F ψ i.val ▸ r.isLt
          omega⟩
  | .var p, m, hmem, hbound => by
      dsimp only [reconstructAux]
      split
      next hnone =>
        have hpS : p ∉ S := fun hp => by
          have := (hmem p).mpr hp
          simp [hnone] at this
        refine ⟨by simp [hpS], ?_⟩
        rw [recombWeights_var]
        exact ((sum_dotProduct_recombWeightsSingleton F p S _).trans (by simp [hpS])).symm
      next idx hsome =>
        have hpS : p ∈ S := (hmem p).mp (by simp [hsome])
        refine ⟨by simp [hpS], ?_⟩
        rw [recombWeights_var]
        refine ((sum_dotProduct_recombWeightsSingleton F p S _).trans ?_).symm
        simp only [hpS, ↓reduceDIte]
        exact congrArg (v ⟨p, hpS⟩) (Fin.ext (by
          dsimp only; rw [Option.get_of_eq_some _ hsome]; rfl))
  | .and L R, m, hmem, hbound => by
      dsimp only [reconstructAux]
      set hL_b := reconstructBound_left hbound
      set resL := reconstructAux F S rowDim v L m hmem hL_b
      set hR_b := reconstructBound_right hmem resL.2.2.property.1 resL.2.2.property.2 hbound
      have ⟨hbL, hvL⟩ : resL.1 = _ ∧ resL.2.1 = _ :=
        reconstructAux_spec F S rowDim v L m hmem hL_b
      obtain ⟨hbR, hvR⟩ := reconstructAux_spec F S rowDim v R resL.2.2.val resL.2.2.property.1 hR_b
      refine ⟨by rw [eval_and, hbL, hbR], ?_⟩
      rw [hvL, hvR, recombWeights_and]
      refine (?_ : _ = _ + _).trans (MonotoneSpanProgram.sum_dotProduct_recombWeightsAnd_eq_add
        (posFormulaMSP F L) (posFormulaMSP F R) (L.recombWeights F S) (R.recombWeights F S) _).symm
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        congrArg (dotProduct _) (funext fun r₂ =>
          reconstructRight_entry hmem resL.2.2.property.1 resL.2.2.property.2 i r₂.val _ _))
  | .or L R, m, hmem, hbound => by
      dsimp only [reconstructAux]
      set hL_b := reconstructBound_left hbound
      set resL := reconstructAux F S rowDim v L m hmem hL_b
      set hR_b := reconstructBound_right hmem resL.2.2.property.1 resL.2.2.property.2 hbound
      have ⟨hbL, hvL⟩ : resL.1 = _ ∧ resL.2.1 = _ :=
        reconstructAux_spec F S rowDim v L m hmem hL_b
      obtain ⟨hbR, hvR⟩ := reconstructAux_spec F S rowDim v R resL.2.2.val resL.2.2.property.1 hR_b
      refine ⟨by rw [eval_or, hbL, hbR], ?_⟩
      rw [hbL, recombWeights_or]
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp only [hL, ↓reduceIte]
        rw [hvL]
        refine Eq.trans ?_ (MonotoneSpanProgram.sum_dotProduct_recombWeightsOrLeft
          (posFormulaMSP F L) (posFormulaMSP F R) (L.recombWeights F S) _).symm
        rfl
      · have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ↓reduceIte]
        rw [hvR]
        refine (?_ : _ = _).trans (MonotoneSpanProgram.sum_dotProduct_recombWeightsOrRight
          (posFormulaMSP F L) (posFormulaMSP F R) (R.recombWeights F S) _).symm
        refine Finset.sum_congr rfl fun i _ =>
          congrArg (dotProduct _) (funext fun r₂ =>
            reconstructRight_entry hmem resL.2.2.property.1 resL.2.2.property.2 i r₂.val _ _)

/-- Constructive (computable, zero-`Classical.choose`) linear combiner for `posFormulaMSP F φ`:
computes `∑ i : S, dotProduct (φ.recombWeights F S i) (v i)` in a single pass over `φ` without
rebuilding `posFormulaMSP` or checking whether `S` is authorized. Unlike
`BenalohLeichter.reconstruct` (which defaults unauthorized inputs from `none` to `0`),
`φ.reconstruct` can return nonzero values on unauthorized coalitions (for instance, `1` on `{0}`
for `.and (.var 0) (.var 1)` with left share `1` over `ZMod 2`). -/
def reconstruct (F : Type*) [Field F] (φ : PosFormula n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val) : F :=
  let m₀ := initCoalitionMap S
  let (_, val, _) := reconstructAux F S (posFormulaMSP F φ).rowDim v φ m₀
    (fun q => by simp [m₀, getElem?_initCoalitionMap])
    (fun p idx hq => by
      by_cases hp : p ∈ S
      · simp only [m₀, getElem?_initCoalitionMap, hp, ↓reduceIte, Option.some.injEq] at hq
        rw [← hq, Nat.zero_add, posFormulaMSP_rowDim]
      · simp [m₀, getElem?_initCoalitionMap, hp] at hq)
  val

/-- `φ.reconstruct F S v` equals the explicit row-weight linear combination
`∑ i : S, dotProduct (φ.recombWeights F S i) (v i)` for every coalition `S` (authorized or
unauthorized) and every share tuple `v`. -/
theorem reconstruct_eq_sum_dotProduct_recombWeights (F : Type*) [Field F] (φ : PosFormula n)
    (S : Finset (Fin n)) (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val) :
    φ.reconstruct F S v = ∑ i : S, dotProduct (φ.recombWeights F S i) (v i) := by
  refine (reconstructAux_spec F S (posFormulaMSP F φ).rowDim v φ _ _ _).2.trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg (dotProduct _) (funext fun r => ?_)
  have h0 : (initCoalitionMap S)[i.val.val]? = some 0 := by
    simp [getElem?_initCoalitionMap, i.property]
  exact congrArg (v i) (Fin.ext (by
    dsimp only
    rw [Option.get_of_eq_some _ h0]
    exact Nat.zero_add r.val))

/-- On a variable leaf `.var p`, `reconstruct` returns party `p`'s share when `p ∈ S` and `0`
otherwise. -/
@[simp]
theorem reconstruct_var (F : Type*) [Field F] (p : Fin n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (posFormulaMSP F (.var p)) i.val) :
    (PosFormula.var p).reconstruct F S v =
      if hp : p ∈ S then
        v ⟨p, hp⟩ (Fin.cast (MonotoneSpanProgram.singleton_rowDim_self (F := F) p).symm 0)
      else 0 := by
  rw [reconstruct_eq_sum_dotProduct_recombWeights, recombWeights_var]
  exact sum_dotProduct_recombWeightsSingleton F p S v

/-- On a conjunction `.and L R`, `reconstruct` sums the left and right block reconstructions. -/
@[simp]
theorem reconstruct_and (F : Type*) [Field F] (L R : PosFormula n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (posFormulaMSP F (.and L R)) i.val) :
    (L.and R).reconstruct F S v =
      L.reconstruct F S (fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁)) +
      R.reconstruct F S (fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)) := by
  simp only [reconstruct_eq_sum_dotProduct_recombWeights, recombWeights_and]
  exact MonotoneSpanProgram.sum_dotProduct_recombWeightsAnd_eq_add
    (posFormulaMSP F L) (posFormulaMSP F R) (L.recombWeights F S) (R.recombWeights F S) v

/-- On a disjunction `.or L R`, `reconstruct` evaluates the left block when `L` is satisfied by `S`
and the right block otherwise. -/
@[simp]
theorem reconstruct_or (F : Type*) [Field F] (L R : PosFormula n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (posFormulaMSP F (.or L R)) i.val) :
    (L.or R).reconstruct F S v =
      if L.eval (fun i => decide (i ∈ S)) then
        L.reconstruct F S (fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁))
      else
        R.reconstruct F S (fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)) := by
  simp only [reconstruct_eq_sum_dotProduct_recombWeights, recombWeights_or]
  by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
  · simp only [hL, ↓reduceIte]
    exact MonotoneSpanProgram.sum_dotProduct_recombWeightsOrLeft
      (posFormulaMSP F L) (posFormulaMSP F R) (L.recombWeights F S) v
  · have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
    simp only [hLf, Bool.false_eq_true, ↓reduceIte]
    exact MonotoneSpanProgram.sum_dotProduct_recombWeightsOrRight
      (posFormulaMSP F L) (posFormulaMSP F R) (R.recombWeights F S) v

/-- Every authorized coalition deterministically reconstructs `secret` via `φ.reconstruct F`. -/
theorem reconstruct_linearShare (F : Type*) [Field F] (φ : PosFormula n)
    (k : LinearKey (posFormulaMSP F φ)) (secret : F) {S : Finset (Fin n)}
    (hS : φ.accessStructure.authorized S) :
    φ.reconstruct F S (fun i => linearShare (posFormulaMSP F φ) k secret i.val) = secret := by
  rw [reconstruct_eq_sum_dotProduct_recombWeights]
  exact sum_dotProduct_linearShare_eq_secret (posFormulaMSP F φ) k secret (φ.recombWeights F S)
    (sum_vecMul_recombWeights F φ ((authorized_accessStructure_iff φ S).mp hS))

end Cslib.Circuits.Boolean.PosFormula

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Circuits.Boolean

section BenalohLeichterBridge

variable {n : ℕ}

private theorem reconstruct?_benalohLeichter_eq_some_reconstruct (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (S : Finset (Fin n)),
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∀ (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val),
        BenalohLeichter.reconstruct? φ S
            (fun i => (posFormulaPartyShareEquiv F φ i.val).symm (v i)) =
          some (φ.reconstruct F S v)
  | .var p, S, hS, v => by
      simp only [PosFormula.eval_var, decide_eq_true_eq] at hS
      simp only [BenalohLeichter.reconstruct?, PosFormula.reconstruct_var,
        posFormulaPartyShareEquiv, hS, ↓reduceDIte]
      rfl
  | .and L R, S, hS, v => by
      simp only [PosFormula.eval_and, Bool.and_eq_true] at hS
      let vL : (i : S) → LinearShare (posFormulaMSP F L) i.val :=
        fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁)
      let vR : (i : S) → LinearShare (posFormulaMSP F R) i.val :=
        fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)
      have hL := reconstruct?_benalohLeichter_eq_some_reconstruct F L S hS.left vL
      have hR := reconstruct?_benalohLeichter_eq_some_reconstruct F R S hS.right vR
      simp only [BenalohLeichter.reconstruct?, posFormulaPartyShareEquiv,
        PosFormula.reconstruct_and]
      change (match BenalohLeichter.reconstruct? L S
            (fun i => (posFormulaPartyShareEquiv F L i.val).symm (vL i)),
          BenalohLeichter.reconstruct? R S
            (fun i => (posFormulaPartyShareEquiv F R i.val).symm (vR i)) with
        | some a, some b => some (a + b)
        | _, _ => none) = some (L.reconstruct F S vL + R.reconstruct F S vR)
      rw [hL, hR]
  | .or L R, S, hS, v => by
      simp only [PosFormula.eval_or, Bool.or_eq_true] at hS
      let vL : (i : S) → LinearShare (posFormulaMSP F L) i.val :=
        fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁)
      let vR : (i : S) → LinearShare (posFormulaMSP F R) i.val :=
        fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)
      simp only [BenalohLeichter.reconstruct?, posFormulaPartyShareEquiv,
        PosFormula.reconstruct_or]
      change (match BenalohLeichter.reconstruct? L S
            (fun i => (posFormulaPartyShareEquiv F L i.val).symm (vL i)) with
        | some a => some a
        | none => BenalohLeichter.reconstruct? R S
            (fun i => (posFormulaPartyShareEquiv F R i.val).symm (vR i))) = _
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp only [hL, ↓reduceIte]
        rw [reconstruct?_benalohLeichter_eq_some_reconstruct F L S hL vL]
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp only [hLf, Bool.false_eq_true, ↓reduceIte]
        rw [BenalohLeichter.reconstruct?_eq_none_of_eval_false (G := F) L S hLf,
          reconstruct?_benalohLeichter_eq_some_reconstruct F R S hR vR]

/-- **Combiner equivalence on all authorized coalitions:** for every authorized coalition `S` and
every (even arbitrary) share tuple `v`, the constructive linear combiner `φ.reconstruct F S v`
equals `BenalohLeichter.reconstruct φ S` applied to the transported shares. -/
theorem reconstruct_posFormulaMSP_eq_benalohLeichter (F : Type*) [Field F]
    (φ : PosFormula n) {S : Finset (Fin n)} (hS : φ.accessStructure.authorized S)
    (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val) :
    φ.reconstruct F S v =
      BenalohLeichter.reconstruct φ S
        (fun i => (posFormulaPartyShareEquiv F φ i.val).symm (v i)) := by
  rw [BenalohLeichter.reconstruct,
    reconstruct?_benalohLeichter_eq_some_reconstruct F φ S
      ((PosFormula.authorized_accessStructure_iff φ S).mp hS) v]
  rfl

end BenalohLeichterBridge

end Cslib.Crypto.Protocols.SecretSharing
