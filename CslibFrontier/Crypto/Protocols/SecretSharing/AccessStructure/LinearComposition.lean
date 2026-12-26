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

* `Cslib.Circuits.Boolean.PosFormula.recombWeights`: constructive (zero-`Classical.choose`)
  row-weight family for `posFormulaMSP F φ` on coalition `S`.
* `Cslib.Circuits.Boolean.PosFormula.reconstruct`: constructive computable linear combiner for
  `posFormulaMSP F φ`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_fst`,
  `Cslib.Crypto.Protocols.SecretSharing.viewDist_linearUniform_and_snd`: secret-independent block
  marginals for uniform MSP AND-composition.
* `Cslib.Circuits.Boolean.PosFormula.sum_vecMul_recombWeights`,
  `Cslib.Circuits.Boolean.PosFormula.reconstruct_linearShare`: target-vector witness correctness
  and deterministic reconstruction for `posFormulaMSP F φ`.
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

/-- Constructive (zero-`Classical.choose`) row-weight family for `posFormulaMSP F φ` on coalition
`S`. -/
@[expose] def recombWeights (F : Type*) [Field F] :
    (φ : PosFormula n) → (S : Finset (Fin n)) →
    (i : S) → Fin ((posFormulaMSP F φ).rowDim i.val) → F
  | .var p, S => MonotoneSpanProgram.recombWeightsSingleton F p S
  | .and L R, S =>
      MonotoneSpanProgram.recombWeightsAnd (posFormulaMSP F L) (posFormulaMSP F R)
        (L.recombWeights F S) (R.recombWeights F S)
  | .or L R, S =>
      if L.eval (fun i => decide (i ∈ S)) then
        MonotoneSpanProgram.recombWeightsOrLeft (posFormulaMSP F L) (posFormulaMSP F R)
          (L.recombWeights F S)
      else
        MonotoneSpanProgram.recombWeightsOrRight (posFormulaMSP F L) (posFormulaMSP F R)
          (R.recombWeights F S)

/-- On every authorized coalition `S`, `φ.recombWeights F S` linearly combines the rows of
`posFormulaMSP F φ` to its target vector. -/
theorem sum_vecMul_recombWeights (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) {S : Finset (Fin n)},
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∑ i : S, Matrix.vecMul (φ.recombWeights F S i) ((posFormulaMSP F φ).matrix i.val) =
        (posFormulaMSP F φ).target
  | .var p, S, hS => by
      simp only [eval_var, decide_eq_true_eq] at hS
      exact MonotoneSpanProgram.sum_vecMul_recombWeightsSingleton p hS
  | .and L R, S, hS => by
      simp only [eval_and, Bool.and_eq_true] at hS
      exact MonotoneSpanProgram.sum_vecMul_recombWeightsAnd (posFormulaMSP F L) (posFormulaMSP F R)
        (L.recombWeights F S) (R.recombWeights F S)
        (sum_vecMul_recombWeights F L hS.left) (sum_vecMul_recombWeights F R hS.right)
  | .or L R, S, hS => by
      simp only [eval_or, Bool.or_eq_true] at hS
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · simp only [recombWeights, hL, ↓reduceIte]
        exact MonotoneSpanProgram.sum_vecMul_recombWeightsOrLeft (posFormulaMSP F L)
          (posFormulaMSP F R) (L.recombWeights F S) (sum_vecMul_recombWeights F L hL)
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        simp only [recombWeights, hLf, Bool.false_eq_true, ↓reduceIte]
        exact MonotoneSpanProgram.sum_vecMul_recombWeightsOrRight (posFormulaMSP F L)
          (posFormulaMSP F R) (R.recombWeights F S) (sum_vecMul_recombWeights F R hR)

/-- Constructive (computable, zero-`Classical.choose`) linear combiner for `posFormulaMSP F φ`:
computes `∑ i : S, dotProduct (φ.recombWeights F S i) (v i)` without checking whether `S` is
authorized. Unlike `BenalohLeichter.reconstruct` (which defaults unauthorized inputs from `none`
to `0`), `φ.reconstruct` can return nonzero values on unauthorized coalitions (for instance, `1`
on `{0}` for `.and (.var 0) (.var 1)` with left share `1` over `ZMod 2`). -/
@[expose] def reconstruct (F : Type*) [Field F] (φ : PosFormula n) (S : Finset (Fin n))
    (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val) : F :=
  ∑ i : S, dotProduct (φ.recombWeights F S i) (v i)

/-- Every authorized coalition deterministically reconstructs `secret` via `φ.reconstruct F`. -/
theorem reconstruct_linearShare (F : Type*) [Field F] (φ : PosFormula n)
    (k : LinearKey (posFormulaMSP F φ)) (secret : F) {S : Finset (Fin n)}
    (hS : φ.accessStructure.authorized S) :
    φ.reconstruct F S (fun i => linearShare (posFormulaMSP F φ) k secret i.val) = secret :=
  sum_dotProduct_linearShare_eq_secret (posFormulaMSP F φ) k secret (φ.recombWeights F S)
    (sum_vecMul_recombWeights F φ ((authorized_accessStructure_iff φ S).mp hS))

end Cslib.Circuits.Boolean.PosFormula

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Cslib.Circuits.Boolean

section BenalohLeichterBridge

variable {n : ℕ}

private theorem reconstruct?_benalohLeichter_var (F : Type*) [Field F]
    (p : Fin n) (S : Finset (Fin n)) (hp : p ∈ S)
    (v : (i : S) → LinearShare (posFormulaMSP F (.var p)) i.val) :
    BenalohLeichter.reconstruct? (.var p) S
        (fun i => (posFormulaPartyShareEquiv F (.var p) i.val).symm (v i)) =
      some ((PosFormula.var p).reconstruct F S v) := by
  simp only [BenalohLeichter.reconstruct?, hp, ↓reduceDIte, PosFormula.reconstruct,
    PosFormula.recombWeights, posFormulaPartyShareEquiv]
  congr 1
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · have h1 : (posFormulaMSP F (.var p)).rowDim p = 1 :=
      MonotoneSpanProgram.singleton_rowDim_self (F := F) p
    change v ⟨p, hp⟩ (Fin.cast h1.symm 0) =
      ∑ r : Fin ((posFormulaMSP F (.var p)).rowDim p),
        MonotoneSpanProgram.recombWeightsSingleton F p S ⟨p, hp⟩ r * v ⟨p, hp⟩ r
    symm
    rw [Finset.sum_eq_single (Fin.cast h1.symm 0)]
    · simp [MonotoneSpanProgram.recombWeightsSingleton]
    · intro r _ hr
      have hval0 : r.val = 0 := Nat.lt_one_iff.mp (h1 ▸ r.isLt)
      exact absurd (Fin.ext hval0) hr
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hne
    have hp' : i.val ≠ p := fun h => hne (Subtype.ext h)
    change ∑ r : Fin ((MonotoneSpanProgram.singleton F p).rowDim i.val), _ = 0
    simp [MonotoneSpanProgram.singleton_rowDim_of_ne hp']
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

private theorem reconstruct?_benalohLeichter_eq_some_reconstruct (F : Type*) [Field F] :
    ∀ (φ : PosFormula n) (S : Finset (Fin n)),
      φ.eval (fun i => decide (i ∈ S)) = true →
      ∀ (v : (i : S) → LinearShare (posFormulaMSP F φ) i.val),
        BenalohLeichter.reconstruct? φ S
            (fun i => (posFormulaPartyShareEquiv F φ i.val).symm (v i)) =
          some (φ.reconstruct F S v)
  | .var p, S, hS, v => by
      simp only [PosFormula.eval_var, decide_eq_true_eq] at hS
      exact reconstruct?_benalohLeichter_var F p S hS v
  | .and L R, S, hS, v => by
      simp only [PosFormula.eval_and, Bool.and_eq_true] at hS
      let vL : (i : S) → LinearShare (posFormulaMSP F L) i.val :=
        fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁)
      let vR : (i : S) → LinearShare (posFormulaMSP F R) i.val :=
        fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)
      have hL := reconstruct?_benalohLeichter_eq_some_reconstruct F L S hS.left vL
      have hR := reconstruct?_benalohLeichter_eq_some_reconstruct F R S hS.right vR
      simp only [BenalohLeichter.reconstruct?, posFormulaPartyShareEquiv]
      change (match BenalohLeichter.reconstruct? L S
            (fun i => (posFormulaPartyShareEquiv F L i.val).symm (vL i)),
          BenalohLeichter.reconstruct? R S
            (fun i => (posFormulaPartyShareEquiv F R i.val).symm (vR i)) with
        | some a, some b => some (a + b)
        | _, _ => none) = some (PosFormula.reconstruct F (.and L R) S v)
      rw [hL, hR]
      exact congrArg some (MonotoneSpanProgram.sum_dotProduct_recombWeightsAnd_eq_add
        (posFormulaMSP F L) (posFormulaMSP F R)
        (L.recombWeights F S) (R.recombWeights F S) v).symm
  | .or L R, S, hS, v => by
      simp only [PosFormula.eval_or, Bool.or_eq_true] at hS
      let vL : (i : S) → LinearShare (posFormulaMSP F L) i.val :=
        fun i r₁ => v i (Fin.castAdd ((posFormulaMSP F R).rowDim i.val) r₁)
      let vR : (i : S) → LinearShare (posFormulaMSP F R) i.val :=
        fun i r₂ => v i (Fin.natAdd ((posFormulaMSP F L).rowDim i.val) r₂)
      simp only [BenalohLeichter.reconstruct?, posFormulaPartyShareEquiv]
      change (match BenalohLeichter.reconstruct? L S
            (fun i => (posFormulaPartyShareEquiv F L i.val).symm (vL i)) with
        | some a => some a
        | none => BenalohLeichter.reconstruct? R S
            (fun i => (posFormulaPartyShareEquiv F R i.val).symm (vR i))) = _
      by_cases hL : L.eval (fun i => decide (i ∈ S)) = true
      · have hrecL := reconstruct?_benalohLeichter_eq_some_reconstruct F L S hL vL
        rw [hrecL]
        simp only [PosFormula.reconstruct, PosFormula.recombWeights, hL, ↓reduceIte]
        exact congrArg some (MonotoneSpanProgram.sum_dotProduct_recombWeightsOrLeft
          (posFormulaMSP F L) (posFormulaMSP F R) (L.recombWeights F S) v).symm
      · have hR : R.eval (fun i => decide (i ∈ S)) = true := hS.resolve_left hL
        have hLf : L.eval (fun i => decide (i ∈ S)) = false := Bool.eq_false_iff.mpr hL
        have hnoneL := BenalohLeichter.reconstruct?_eq_none_of_eval_false (G := F) L S hLf
          (fun i => (posFormulaPartyShareEquiv F L i.val).symm (vL i))
        have hrecR := reconstruct?_benalohLeichter_eq_some_reconstruct F R S hR vR
        rw [hnoneL, hrecR]
        simp only [PosFormula.reconstruct, PosFormula.recombWeights, hLf, Bool.false_eq_true,
          ↓reduceIte]
        exact congrArg some (MonotoneSpanProgram.sum_dotProduct_recombWeightsOrRight
          (posFormulaMSP F L) (posFormulaMSP F R) (R.recombWeights F S) v).symm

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
