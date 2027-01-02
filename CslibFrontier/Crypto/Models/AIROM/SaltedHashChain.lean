/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Crypto.Models.AIROM
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Iterated Hash Chains in the `BF-ROM` and `AI-ROM`

Formalizes length-`L` salted random-oracle iterated hash chains `H^L(a, x)` (S/KEY one-time
passwords and Winternitz OTS chains, cf. `Cslib.Crypto.Protocols.HashChainAuth.otp`) in the
bit-fixing (`BF-ROM`) and auxiliary-input (`AI-ROM`) random oracle models.

Given uniform salt `a <- K` and uniform seed `x0 <- X`, the challenger computes `y = H^L(a, x0)`
and hands `(a, y)` to the adversary. For any rollback length `k >= 1`, the adversary wins by
outputting `x'` with `H^k(a, x') = y`. Specializing to `k = L` gives length-`L` chain inversion,
and `k = 1` gives single-step preimage inversion of `y`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainM`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedRollbackProg`: pure and monadic `L`-fold chain
  iteration and `k`-step rollback check.
* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainRollbackExp`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainRollbackGame`: `k`-step rollback experiment
  and `AI-ROM` game on a length-`L` salted hash chain.
* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainInvExp`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChainInvGame`: end-to-end inversion (`k = L`)
  abbreviations.
* `Cslib.Crypto.AIROM.SaltedHashChain.unsaltedHashChainAdversary`: zero-query unsalted (`K = Unit`)
  lookup-table preprocessing adversary when `|X| ^ |X| <= 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain_eq_iterate`,
  `Cslib.Crypto.AIROM.SaltedHashChain.saltedHashChain_add`: iteration and additive composition
  laws.
* `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainM`,
  `Cslib.Crypto.AIROM.SaltedHashChain.run_saltedHashChainM`: query bound and evaluation law.
* `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_saltedHashChainRollbackExp`: experiment query
  bound (`T + L + k`).
* `Cslib.Crypto.AIROM.SaltedHashChain.bfrom_saltedHashChainRollback_le`: concrete `(P, T)`-`BF-ROM`
  bound `P / |K| + (L * (L - 1) / 2 + (L + 1) * (T + k)) / |X|` (`1 <= k`).
* `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le`,
  `Cslib.Crypto.AIROM.SaltedHashChain.airom_saltedHashChainRollback_le_two`: concrete
  `(S, T)`-`AI-ROM` presampling bounds (valid for all real `slack`).
* `Cslib.Crypto.AIROM.SaltedHashChain.negligible_airom_saltedHashChainRollback`: asymptotic
  `Negligible` hardness for polynomially bounded parameters.
* `Cslib.Crypto.AIROM.SaltedHashChain.isQueryBounded_unsaltedHashChainAdversary`,
  `Cslib.Crypto.AIROM.SaltedHashChain.succProbability_unsaltedHashChainRollback_eq_one`,
  `Cslib.Crypto.AIROM.SaltedHashChain.salted_vs_unsalted_hashchain_separation`: unsalted break
  with exact probability `1` and concrete separation (`= 1` unsalted vs `< 1 / 4` salted).

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (presampling engine in `AIROM.Core`)
-/

namespace Cslib.Crypto.AIROM.SaltedHashChain

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Salted Iterated Hash Chains and Games -/

/-- Pure `L`-fold iteration of the salted hash function `y |-> H (a, y)` starting at `x`. -/
@[expose] public def saltedHashChain {K X : Type} (H : K × X → X) (a : K) : ℕ → X → X
  | 0, x => x
  | L + 1, x => H (a, saltedHashChain H a L x)

/-- `saltedHashChain` agrees with `Function.iterate` of `fun y => H (a, y)`. -/
public theorem saltedHashChain_eq_iterate {K X : Type} (H : K × X → X) (a : K) :
    ∀ (L : ℕ) (x : X), saltedHashChain H a L x = (fun y => H (a, y))^[L] x
  | 0, _ => rfl
  | L + 1, x => by
    simp only [saltedHashChain, Function.iterate_succ_apply']
    exact congrArg (fun y => H (a, y)) (saltedHashChain_eq_iterate H a L x)

/-- Additive composition law for `saltedHashChain`. -/
public theorem saltedHashChain_add {K X : Type} (H : K × X → X) (a : K) (m n : ℕ) (x : X) :
    saltedHashChain H a (m + n) x = saltedHashChain H a m (saltedHashChain H a n x) := by
  simp only [saltedHashChain_eq_iterate, Function.iterate_add_apply]

/-- Monadic oracle evaluation of `saltedHashChain H a L x` making exactly `L` queries. -/
@[expose] public noncomputable def saltedHashChainM {K X : Type} (a : K) :
    ℕ → X → ProbOracleComp (fun _ : K × X => X) X
  | 0, x => pure x
  | L + 1, x => do
    let y ← saltedHashChainM a L x
    ProbOracleComp.query (a, y)

/-- `saltedHashChainM a L x` makes at most `L` oracle queries on every execution path. -/
public theorem isQueryBounded_saltedHashChainM {K X : Type} (a : K) :
    ∀ (L : ℕ) (x : X), (saltedHashChainM a L x).IsQueryBounded L
  | 0, x => .pure x 0
  | L + 1, x =>
    ((isQueryBounded_saltedHashChainM a L x).bind fun y => IsQueryBounded.query (a, y)).mono
      (by omega)

/-- Running `saltedHashChainM a L x` against a fixed oracle `H` returns `saltedHashChain H a L x`.
-/
@[simp] public theorem run_saltedHashChainM {K X : Type} (H : K × X → X) (a : K) :
    ∀ (L : ℕ) (x : X),
      (saltedHashChainM a L x).run (fun q => pure (H q)) = pure (saltedHashChain H a L x)
  | 0, x => by simp [saltedHashChainM, saltedHashChain, run_pure]
  | L + 1, x => by
    simp [saltedHashChainM, saltedHashChain, run_bind, run_query, run_saltedHashChainM]

/-- Single-salt `k`-step rollback check against a length-`L` chain starting at `x0`. -/
@[expose] public noncomputable def saltedRollbackProg {K X : Type} (a : K) (L k : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (x0 : X) :
    ProbOracleComp (fun _ : K × X => X) Bool :=
  open scoped Classical in do
  let y ← saltedHashChainM a L x0
  let x' ← B (a, y)
  let y' ← saltedHashChainM a k x'
  return decide (y' = y)

/-- The `k`-step salted hash-chain rollback experiment on a length-`L` chain. -/
@[expose] public noncomputable def saltedHashChainRollbackExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] (L k : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    ProbOracleComp (fun _ : K × X => X) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let x0 ← ProbOracleComp.sample ($ᵗ X)
  saltedRollbackProg a L k B x0

/-- The end-to-end length-`L` salted hash-chain inversion experiment (`k = L`). -/
public noncomputable abbrev saltedHashChainInvExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] (L : ℕ)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    ProbOracleComp (fun _ : K × X => X) Bool :=
  saltedHashChainRollbackExp L L B

/-- The `AI-ROM` game for `k`-step rollback on a length-`L` salted hash chain. -/
@[expose] public noncomputable def saltedHashChainRollbackGame {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {S : ℕ} (L k : ℕ)
    (A : AIROMAdversary (K × X) X S (K × X) X) : Game :=
  open scoped Classical in
  airomGame (saltedHashChainRollbackExp L k) A

/-- The `AI-ROM` game for end-to-end length-`L` salted hash-chain inversion. -/
public noncomputable abbrev saltedHashChainInvGame {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {S : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × X) X S (K × X) X) : Game :=
  saltedHashChainRollbackGame L L A

/-- `saltedHashChainRollbackExp L k` lifts a `T`-query adversary to a `(T + L + k)`-query
experiment. -/
public theorem isQueryBounded_saltedHashChainRollbackExp {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] {L k T : ℕ}
    {B : K × X → ProbOracleComp (fun _ : K × X => X) X} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHashChainRollbackExp L k B).IsQueryBounded (T + L + k) := by
  unfold saltedHashChainRollbackExp saltedRollbackProg
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
      (isQueryBounded_saltedHashChainM a L x0).bind fun y =>
        (hB (a, y)).bind fun x' =>
          (isQueryBounded_saltedHashChainM a k x').bind fun _ => .pure _ 0).mono (by omega)

/-! ### Unsalted Chain-Decoupling Helpers -/

section UnsaltedChain

variable {X : Type}

/-- Monadic `m`-fold iteration of an unsalted random oracle `X -> X`. -/
private noncomputable def unsaltedChainM : ℕ → X → ProbOracleComp (fun _ : X => X) X
  | 0, x => pure x
  | m + 1, x => do
    let u ← unsaltedChainM m x
    ProbOracleComp.query u

private theorem run_unsaltedChainM (f : X → X) :
    ∀ (m : ℕ) (x : X), ProbOracleComp.run (unsaltedChainM m x) (fun q => pure (f q)) =
      pure (f^[m] x)
  | 0, x => by simp [unsaltedChainM, run_pure]
  | m + 1, x => by
    simp [unsaltedChainM, run_bind, run_query, run_unsaltedChainM, Function.iterate_succ_apply']

private theorem isQueryBounded_unsaltedChainM :
    ∀ (m : ℕ) (x : X), (unsaltedChainM m x).IsQueryBounded m
  | 0, x => .pure x 0
  | m + 1, x =>
    ((isQueryBounded_unsaltedChainM m x).bind fun u => IsQueryBounded.query u).mono (by omega)

/-- Plain-ROM `k`-step rollback check at target `y`: run `B y` and verify `f^[k] x' = y`. -/
private noncomputable def unsaltedStepProg (k : ℕ)
    (B : X → ProbOracleComp (fun _ : X => X) X) (y : X) :
    ProbOracleComp (fun _ : X => X) Bool :=
  open scoped Classical in do
  let x' ← B y
  let y' ← unsaltedChainM k x'
  return decide (y' = y)

private theorem isQueryBounded_unsaltedStepProg {k T : ℕ}
    {B : X → ProbOracleComp (fun _ : X => X) X} (hB : ∀ y, (B y).IsQueryBounded T) (y : X) :
    (unsaltedStepProg k B y).IsQueryBounded (T + k) := by
  unfold unsaltedStepProg
  refine ((hB y).bind fun x' =>
    (isQueryBounded_unsaltedChainM k x').bind fun _ => .pure _ 0).mono (by omega)

private def plantTail [DecidableEq X] : (m : ℕ) → (X → X) → (Fin (m + 1) → X) → X → X
  | 0, f, _ => f
  | m + 1, f, z => Function.update (plantTail m f (Fin.tail z)) (z 0) (z 1)

private def distinctInit (L : ℕ) (f : X → X) (x0 : X) : Prop :=
  Function.Injective fun i : Fin L => f^[i.val] x0

private def distinctInitVec (L : ℕ) (z : Fin (L + 1) → X) : Prop :=
  Function.Injective fun i : Fin L => z i.castSucc

private theorem plantTail_apply_of_notMem [DecidableEq X] :
    ∀ (m : ℕ) (f : X → X) (z : Fin (m + 1) → X) (x : X),
      (∀ i : Fin m, x ≠ z i.castSucc) → plantTail m f z x = f x
  | 0, _, _, _, _ => rfl
  | m + 1, f, z, x, hne => by
    rw [plantTail, Function.update_of_ne (by simpa [Fin.castSucc_zero] using hne 0)]
    exact plantTail_apply_of_notMem m f (Fin.tail z) x fun i => by
      simpa [Fin.tail] using hne i.succ

private theorem plantTail_mem_agree [DecidableEq X] :
    ∀ (m : ℕ) (f : X → X) (z : Fin (m + 1) → X),
      distinctInitVec m z → ∀ i : Fin m, plantTail m f z (z i.castSucc) = z i.succ
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, z, hdist, i => by
    refine Fin.cases (by simp [plantTail, Fin.castSucc_zero]) (fun j => ?_) i
    have hne : z j.succ.castSucc ≠ z 0 := fun h =>
      absurd (hdist (by simpa [Fin.castSucc_zero] using h)) (Fin.succ_ne_zero j)
    rw [plantTail, Function.update_of_ne hne]
    have hdist' : distinctInitVec m (Fin.tail z) := fun a b hab =>
      Fin.succ_injective m (hdist (by simpa [Fin.tail] using hab))
    simpa [Fin.tail] using plantTail_mem_agree m f (Fin.tail z) hdist' j

private theorem iterate_eq_of_chain (f : X → X) {L : ℕ} (z : Fin (L + 1) → X)
    (hf : ∀ i : Fin L, f (z i.castSucc) = z i.succ) :
    ∀ (i : Fin (L + 1)), f^[i.val] (z 0) = z i
  | ⟨0, _⟩ => rfl
  | ⟨i + 1, hi⟩ => by
    rw [Function.iterate_succ_apply', iterate_eq_of_chain f z hf ⟨i, by omega⟩]
    exact hf ⟨i, by omega⟩

private theorem card_fiber_plantTail [Fintype X] [DecidableEq X]
    (L : ℕ) (z : Fin (L + 1) → X) (hdist : distinctInitVec L z)
    (f : X → X) (hf : ∀ i : Fin L, f (z i.castSucc) = z i.succ) :
    (Finset.univ.filter fun f' : X → X => plantTail L f' z = f).card =
      Fintype.card X ^ L := by
  classical
  let e : {f' : X → X // plantTail L f' z = f} ≃ (Fin L → X) :=
    { toFun := fun f' i => f'.val (z i.castSucc)
      invFun := fun g =>
        ⟨Function.extend (fun i : Fin L => z i.castSucc) g f, funext fun x => by
          by_cases hx : ∃ i : Fin L, z i.castSucc = x
          · obtain ⟨i, rfl⟩ := hx
            rw [plantTail_mem_agree L _ z hdist i, hf i]
          · rw [plantTail_apply_of_notMem L _ z x (fun i hi => hx ⟨i, hi.symm⟩),
              Function.extend_apply' _ _ _ hx]⟩
      left_inv := fun ⟨f', hf'⟩ => Subtype.ext <| funext fun x => by
        by_cases hx : ∃ i : Fin L, z i.castSucc = x
        · obtain ⟨i, rfl⟩ := hx
          exact hdist.extend_apply (fun i => f' (z i.castSucc)) f i
        · exact (@Function.extend_apply' _ _ _ (fun i : Fin L => z i.castSucc)
            (fun i => f' (z i.castSucc)) f _ hx).trans ((congrFun hf' x).symm.trans
            (plantTail_apply_of_notMem L f' z x fun i hi => hx ⟨i, hi.symm⟩))
      right_inv := fun g => funext fun i => hdist.extend_apply g f i }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans e)).trans (by simp)

private noncomputable def badInitSet [Fintype X] [DecidableEq X] (L : ℕ) :
    Finset ((X → X) × X) :=
  open scoped Classical in
  Finset.univ.filter fun p => ¬ distinctInit L p.1 p.2

private noncomputable def badNewSet [Fintype X] [DecidableEq X] (m : ℕ) :
    Finset ((X → X) × X) :=
  open scoped Classical in
  Finset.univ.filter fun p =>
    distinctInit (m + 1) p.1 p.2 ∧ ∃ i : Fin (m + 1), p.1^[m + 1] p.2 = p.1^[i.val] p.2

private theorem sum_ag_eq_sum_plantTail [Fintype X] [Nonempty X] [DecidableEq X]
    (L : ℕ) (z : Fin (L + 1) → X) (hdist : distinctInitVec L z) (ψ : (X → X) → ℝ) :
    ∑ f ∈ Finset.univ.filter (fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ), ψ f =
      ((Fintype.card X : ℝ)⁻¹) ^ L * ∑ f' : X → X, ψ (plantTail L f' z) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let ag := Finset.univ.filter fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ
  have hsum : ∑ f' : X → X, ψ (plantTail L f' z) = (Fintype.card X : ℝ) ^ L * ∑ f ∈ ag, ψ f := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := ag)
      (g := fun f' => plantTail L f' z)
      (fun f' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, plantTail_mem_agree L f' z hdist⟩),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_congr rfl fun f' hf' => by rw [(Finset.mem_filter.mp hf').2],
      Finset.sum_const, nsmul_eq_mul,
      card_fiber_plantTail L z hdist f (Finset.mem_filter.mp hf).2]
    push_cast
    rfl
  rw [hsum, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hX_pos.ne', one_pow, one_mul]

private noncomputable def distinctInitSet [Fintype X] (L : ℕ) :
    Finset (Fin (L + 1) → X) :=
  open scoped Classical in
  Finset.univ.filter (distinctInitVec L)

private theorem sum_distinctInit_eq_sum_ag [Fintype X] [DecidableEq X]
    (L : ℕ) (Ψ : (Fin (L + 1) → X) → (X → X) → ℝ) :
    ∑ p ∈ (badInitSet (X := X) L)ᶜ, Ψ (fun i => p.1^[i.val] p.2) p.1 =
      ∑ z ∈ distinctInitSet (X := X) L,
        ∑ f ∈ Finset.univ.filter (fun f : X → X => ∀ i : Fin L, f (z i.castSucc) = z i.succ),
          Ψ z f := by
  classical
  let Z := distinctInitSet (X := X) L
  rw [← Finset.sum_fiberwise_of_maps_to (s := (badInitSet (X := X) L)ᶜ) (t := Z)
    (g := fun p : (X → X) × X => fun i : Fin (L + 1) => p.1^[i.val] p.2)
    (fun p hp => by
      simp only [badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hdist : distinctInitVec L z := (Finset.mem_filter.mp hz).2
  refine Finset.sum_bij (fun p _ => p.1) (fun ⟨f, x0⟩ hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun f hf => ?_) (fun ⟨f, x0⟩ hp => by rw [(Finset.mem_filter.mp hp).2])
  · have hz' := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have h1 : f^[i.val] x0 = z i.castSucc := congrFun hz' i.castSucc
    have h2 : f^[i.val + 1] x0 = z i.succ := congrFun hz' i.succ
    rw [← h1, ← h2, Function.iterate_succ_apply']
  · have h1 : p₁.2 = z 0 := by simpa using congrFun (Finset.mem_filter.mp hp₁).2 0
    have h2 : p₂.2 = z 0 := by simpa using congrFun (Finset.mem_filter.mp hp₂).2 0
    exact Prod.ext heq (h1.trans h2.symm)
  · have hiter := iterate_eq_of_chain f z (Finset.mem_filter.mp hf).2
    refine ⟨(f, z 0), Finset.mem_filter.mpr ⟨?_, funext hiter⟩, rfl⟩
    simp only [badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact fun a b hab => hdist ((hiter a.castSucc).symm.trans (hab.trans (hiter b.castSucc)))

private theorem card_badNew_le [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ) :
    ((badNewSet (X := X) m).card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
  classical
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let Ψ (z : Fin (m + 2) → X) (_ : X → X) : ℝ :=
    if ∃ i : Fin (m + 1), z (Fin.last (m + 1)) = z i.castSucc then 1 else 0
  have hsub : badNewSet (X := X) m ⊆ (badInitSet (X := X) (m + 1))ᶜ := fun ⟨f, x0⟩ hp => by
    simp only [badNewSet, badInitSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not] at hp ⊢
    exact hp.1
  have hle_sum : ((badNewSet (X := X) m).card : ℝ) ≤
      ∑ p ∈ (badInitSet (X := X) (m + 1))ᶜ, Ψ (fun i => p.1^[i.val] p.2) p.1 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun ⟨f, x0⟩ hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ite_nonneg zero_le_one le_rfl)
    obtain ⟨_, i, hi⟩ := (Finset.mem_filter.mp hp).2
    have hcond : ∃ j : Fin (m + 1), f^[m + 1] x0 = f^[j.val] x0 := ⟨i, hi⟩
    dsimp [Ψ]
    rw [ite_eq_left hcond]
    norm_num
  have hfib_sum : ∑ z : Fin (m + 2) → X, Ψ z id ≤
      ((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ (m + 1) := by
    let S := Finset.univ.filter fun z : Fin (m + 2) → X =>
      ∃ i : Fin (m + 1), z (Fin.last (m + 1)) = z i.castSucc
    have hS : S ⊆ Finset.univ.image fun p : Fin (m + 1) × (Fin (m + 1) → X) =>
        Fin.snoc p.2 (p.2 p.1) := fun z hz => by
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hz).2
      refine Finset.mem_image.mpr ⟨(i, Fin.init z), Finset.mem_univ _, ?_⟩
      simpa [Fin.init, hi] using Fin.snoc_init_self z
    have hcard : S.card ≤ (m + 1) * Fintype.card X ^ (m + 1) :=
      (Finset.card_le_card hS).trans ((Finset.card_image_le).trans (by simp))
    have hsum_eq : ∑ z : Fin (m + 2) → X, Ψ z id = (S.card : ℝ) := by
      simp only [Ψ, Finset.sum_boole]
      rfl
    exact hsum_eq.trans_le (by exact_mod_cast hcard)
  calc ((badNewSet (X := X) m).card : ℝ)
      ≤ ∑ z ∈ distinctInitSet (X := X) (m + 1),
          ((Fintype.card X : ℝ)⁻¹) ^ (m + 1) * ∑ _f' : X → X, Ψ z id :=
        hle_sum.trans_eq ((sum_distinctInit_eq_sum_ag (m + 1) Ψ).trans
          (Finset.sum_congr rfl fun z hz =>
            sum_ag_eq_sum_plantTail (m + 1) z (Finset.mem_filter.mp hz).2 (Ψ z)))
    _ ≤ ((Fintype.card X : ℝ)⁻¹) ^ (m + 1) * (Fintype.card X : ℝ) ^ Fintype.card X *
          ∑ z : Fin (m + 2) → X, Ψ z id := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow,
          nsmul_eq_mul, ← Finset.mul_sum]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ => ite_nonneg zero_le_one le_rfl)
          (by positivity)) (by positivity)
    _ ≤ ((m + 1 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
        refine (mul_le_mul_of_nonneg_left hfib_sum (by positivity)).trans_eq ?_
        simp only [inv_pow]
        field_simp [hX_pos.ne']

private theorem card_not_distinctInit_le [Fintype X] [DecidableEq X] [Nonempty X] :
    ∀ L : ℕ, ((badInitSet (X := X) L).card : ℝ) ≤
      ((L * (L - 1) / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X
  | 0 => by
    have h0 : badInitSet (X := X) 0 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hp => by
        simp [badInitSet, distinctInit, Function.Injective] at hp
    simp [h0]
  | 1 => by
    have h1 : badInitSet (X := X) 1 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun ⟨_, _⟩ hp => by
        simp [badInitSet, distinctInit, Function.Injective] at hp
    simp [h1]
  | m + 2 => by
    classical
    set L := m + 1
    have hsub : badInitSet (X := X) (L + 1) ⊆ badInitSet L ∪ badNewSet m := by
      intro ⟨f, x0⟩ hp
      simp only [badInitSet, badNewSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp ⊢
      by_cases hprev : distinctInit L f x0
      · right
        refine ⟨hprev, ?_⟩
        rw [distinctInit, Function.Injective] at hp
        push Not at hp
        obtain ⟨i, j, hij, hne⟩ := hp
        by_cases hi : i.val = L
        · exact ⟨⟨j.val, by omega⟩, hi ▸ hij⟩
        · by_cases hj : j.val = L
          · exact ⟨⟨i.val, by omega⟩, hj ▸ hij.symm⟩
          · exact absurd (Fin.ext (congrArg (fun x : Fin L => x.val)
              (hprev (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij)) : i = j) hne
      · exact Or.inl hprev
    have hunion : ((badInitSet (X := X) (L + 1)).card : ℝ) ≤
        ((badInitSet (X := X) L).card : ℝ) + ((badNewSet (X := X) m).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have htri : (L * (L - 1) / 2 : ℕ) + L = (L + 1) * L / 2 := by
      have : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
      change (m + 1) * m / 2 + (m + 1) = (m + 2) * (m + 1) / 2
      omega
    calc _ ≤ ((badInitSet (X := X) L).card : ℝ) + ((badNewSet (X := X) m).card : ℝ) := hunion
      _ ≤ ((L * (L - 1) / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X +
            (L : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X :=
          add_le_add (card_not_distinctInit_le L) (card_badNew_le m)
      _ = (((L + 1) * L / 2 : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X := by
          rw [← htri]
          push_cast
          ring

private theorem sum_distinctInit_le_sum_plantTail [Fintype X] [Nonempty X] [DecidableEq X]
    (L : ℕ) (φ : (X → X) → X → ℝ) (hφ : ∀ f y, 0 ≤ φ f y) :
    ∑ p ∈ (badInitSet (X := X) L)ᶜ, φ p.1 (p.1^[L] p.2) ≤
      ((Fintype.card X : ℝ)⁻¹) ^ L *
        ∑ z : Fin (L + 1) → X, ∑ f' : X → X, φ (plantTail L f' z) (z (Fin.last L)) := by
  classical
  have heq : ∑ p ∈ (badInitSet (X := X) L)ᶜ, φ p.1 (p.1^[L] p.2) =
      ∑ z ∈ distinctInitSet (X := X) L,
        ((Fintype.card X : ℝ)⁻¹) ^ L * ∑ f' : X → X, φ (plantTail L f' z) (z (Fin.last L)) := by
    refine (sum_distinctInit_eq_sum_ag L fun z f => φ f (z (Fin.last L))).trans
      (Finset.sum_congr rfl fun z hz =>
        sum_ag_eq_sum_plantTail L z (Finset.mem_filter.mp hz).2 fun f => φ f (z (Fin.last L)))
  rw [heq, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => hφ _ _)
    (by positivity)

private theorem sum_plantTail_step [Fintype X] [Nonempty X] [DecidableEq X]
    {prog : X → ProbOracleComp (fun _ : X => X) Bool} {T_prog : ℕ}
    (hprog : ∀ y, (prog y).IsQueryBounded T_prog) (m : ℕ) :
    (Fintype.card X : ℝ)⁻¹ ^ (m + 2) *
      ∑ z : Fin (m + 2) → X, ∑ f : X → X,
        Pr[(prog (z (Fin.last (m + 1)))).run fun x => pure (plantTail (m + 1) f z x)] ≤
      (Fintype.card X : ℝ)⁻¹ ^ (m + 1) *
        ∑ t : Fin (m + 1) → X, ∑ f : X → X,
          Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)] +
        (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
  have hX_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  let p (t : Fin (m + 1) → X) (f : X → X) (x : X) : ℝ :=
    Pr[(prog (t (Fin.last m))).run fun q => pure (Function.update (plantTail m f t) x (t 0) q)]
  let p0 (t : Fin (m + 1) → X) (f : X → X) : ℝ :=
    Pr[(prog (t (Fin.last m))).run fun q => pure (plantTail m f t q)]
  have hsplit : ∑ z : Fin (m + 2) → X, ∑ f : X → X,
      Pr[(prog (z (Fin.last (m + 1)))).run fun x => pure (plantTail (m + 1) f z x)] =
      ∑ t : Fin (m + 1) → X, ∑ f : X → X, ∑ x : X, p t f x := by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ => X), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => ?_)
    simp [p, plantTail]
  have hstep (t : Fin (m + 1) → X) (f : X → X) :
      ∑ x : X, p t f x ≤ (Fintype.card X : ℝ) * p0 t f + (T_prog : ℝ) := by
    have hsens := pointUpdate_sensitivity_le (hprog (t (Fin.last m))) (plantTail m f t) (t 0)
    have hpt (x : X) : p t f x ≤ p0 t f + |p t f x - p0 t f| := by
      linarith [le_abs_self (p t f x - p0 t f)]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun f _ => hstep t f)
    (by positivity)).trans_eq ?_
  simp only [p0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, inv_pow]
  push_cast
  field_simp [hX_pos.ne']
  ring

private theorem sum_plantTail_le [Fintype X] [Nonempty X] [DecidableEq X]
    {prog : X → ProbOracleComp (fun _ : X => X) Bool} {T_prog : ℕ}
    (hprog : ∀ y, (prog y).IsQueryBounded T_prog) :
    ∀ m : ℕ,
      (Fintype.card X : ℝ)⁻¹ ^ (m + 1) *
        ∑ z : Fin (m + 1) → X, ∑ f : X → X,
          Pr[(prog (z (Fin.last m))).run fun x => pure (plantTail m f z x)] ≤
        (Fintype.card X : ℝ)⁻¹ * ∑ y : X, ∑ f : X → X, Pr[(prog y).run fun x => pure (f x)] +
          (m : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ)
  | 0 => by
    simp only [zero_add, pow_one, plantTail, Fin.last_zero, Nat.cast_zero, zero_mul, zero_div,
      add_zero]
    exact le_of_eq <| congrArg ((Fintype.card X : ℝ)⁻¹ * ·) <|
      Equiv.sum_comp (Equiv.funUnique (Fin 1) X) fun y =>
        ∑ f : X → X, Pr[(prog y).run fun x => pure (f x)]
  | m + 1 => by
    have hstep := sum_plantTail_step hprog m
    have hih := sum_plantTail_le hprog m
    linarith [show ((m + 1 : ℕ) : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X /
        (Fintype.card X : ℝ) =
        (m : ℝ) * (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) +
          (T_prog : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) by
      push_cast
      ring]

private theorem sum_unsaltedStepProg_le [Fintype X] [Nonempty X] [DecidableEq X]
    {k T : ℕ} (hk : 1 ≤ k) (B : X → ProbOracleComp (fun _ : X => X) X)
    (hB : ∀ y, (B y).IsQueryBounded T) :
    (Fintype.card X : ℝ)⁻¹ *
      ∑ y : X, ∑ f : X → X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)] ≤
      ((T + k : ℕ) : ℝ) * (Fintype.card X : ℝ) ^ Fintype.card X / (Fintype.card X : ℝ) := by
  let B1 : X → ProbOracleComp (fun _ : X => X) X := fun y => B y >>= unsaltedChainM (k - 1)
  have hbf := bfrom_roPreimage_le
    (⟨∅, Nat.zero_le 0, fun _ => Classical.choice ‹Nonempty X›⟩ : BitFixingOracle X X 0) B1
    fun y => (hB y).bind fun x' => isQueryBounded_unsaltedChainM (k - 1) x'
  rw [Game.coe_succProbability, bfromGame, BitFixingOracle.toPMF_of_fixed_eq_empty _ rfl,
    evalAgainstOracle, Probability.PMF.bind_apply_toReal] at hbf
  have hrun_eq (f : X → X) : Pr[(roPreimageExp B1).run fun x => pure (f x)] =
      (Fintype.card X : ℝ)⁻¹ * ∑ y : X, Pr[(unsaltedStepProg k B y).run fun x => pure (f x)] := by
    unfold roPreimageExp
    simp_rw [show ∀ y : X, (B1 y >>= fun u => ProbOracleComp.query u >>= fun y' =>
        pure (decide (y' = y))) = unsaltedStepProg k B y from fun y => by
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      simp only [unsaltedStepProg, unsaltedChainM, B1, bind_assoc, bind_pure_comp, map_bind]
      convert rfl]
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [hrun_eq, uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_fun, Nat.cast_pow, ← Finset.mul_sum] at hbf
  rw [Finset.sum_comm, show 0 + (T + (k - 1)) + 1 = T + k by omega] at hbf
  have hmul := mul_le_mul_of_nonneg_left hbf
    (pow_nonneg (Nat.cast_nonneg (Fintype.card X)) (Fintype.card X))
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  exact hmul.trans_eq ((mul_div_assoc' _ _ _).trans (by rw [mul_comm ((Fintype.card X : ℝ) ^ _)]))

private theorem unsalted_chain_rollback_le [Fintype X] [Nonempty X] [DecidableEq X]
    {L k T : ℕ} (hk : 1 ≤ k) (B : X → ProbOracleComp (fun _ : X => X) X)
    (hB : ∀ y, (B y).IsQueryBounded T) :
    ∑ f : X → X, (uniformOracle X X f).toReal *
      ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        Pr[(unsaltedStepProg k B (f^[L] x0)).run fun x => pure (f x)]) ≤
      ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  let N : ℝ := (Fintype.card X : ℝ) ^ Fintype.card X
  have hrew : ∑ f : X → X, (uniformOracle X X f).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        Pr[(unsaltedStepProg k B (f^[L] x0)).run fun x => pure (f x)]) =
      N⁻¹ * ((Fintype.card X : ℝ)⁻¹ * ∑ p : (X → X) × X,
        Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)]) := by
    rw [Fintype.sum_prod_type]
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
      Nat.cast_pow, N, Finset.mul_sum, mul_left_comm]
  have hgood : (Fintype.card X : ℝ)⁻¹ * ∑ p ∈ (badInitSet (X := X) L)ᶜ,
      Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)] ≤
      ((T + k : ℕ) : ℝ) * N / (Fintype.card X : ℝ) +
        (L : ℝ) * ((T + k : ℕ) : ℝ) * N / (Fintype.card X : ℝ) :=
    ((mul_le_mul_of_nonneg_left (sum_distinctInit_le_sum_plantTail L
      (fun f y => Pr[(unsaltedStepProg k B y).run fun x => pure (f x)])
      (fun _ _ => ENNReal.toReal_nonneg)) (by positivity)).trans_eq
      (by rw [← mul_assoc, ← pow_succ'])).trans ((sum_plantTail_le
        (fun y => isQueryBounded_unsaltedStepProg hB y) L).trans
        (add_le_add (sum_unsaltedStepProg_le hk B hB) le_rfl))
  rw [hrew]
  calc N⁻¹ * ((Fintype.card X : ℝ)⁻¹ * ∑ p : (X → X) × X,
          Pr[(unsaltedStepProg k B (p.1^[L] p.2)).run fun x => pure (p.1 x)])
      ≤ N⁻¹ * ((Fintype.card X : ℝ)⁻¹ * (((L * (L - 1) / 2 : ℕ) : ℝ) * N) +
          (((T + k : ℕ) : ℝ) * N / (Fintype.card X : ℝ) +
            (L : ℝ) * ((T + k : ℕ) : ℝ) * N / (Fintype.card X : ℝ))) := by
        rw [← Finset.sum_add_sum_compl (badInitSet (X := X) L), mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (((Finset.sum_le_sum
          fun _ _ => Probability.PMF.toReal_apply_le_one _ _).trans_eq (by simp)).trans
          (card_not_distinctInit_le (X := X) L)) (by positivity)) hgood) (by positivity)
    _ = ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
        push_cast
        field_simp [(by exact_mod_cast Fintype.card_ne_zero (α := X) : (Fintype.card X : ℝ) ≠ 0),
          (by positivity : N ≠ 0)]
        ring

private def saltSliceEmb {K X : Type} (a : K) : X ↪ K × X :=
  ⟨fun x => (a, x), fun _ _ h => (Prod.mk.inj h).2⟩

private theorem saltedCheck_run_eq {K X : Type} [DecidableEq K]
    (a : K) (L k : ℕ) (B : K × X → ProbOracleComp (fun _ : K × X => X) X)
    (H : K × X → X) (f : X → X) (x0 : X) :
    Pr[(saltedRollbackProg a L k B x0).run
        fun q => pure (Function.extend (saltSliceEmb a) f H q)] =
      Pr[(unsaltedStepProg k (fun y => ProbOracleComp.simulate
          (fun q => if q.1 = a then ProbOracleComp.query q.2 else pure (H q)) (B (a, y)))
          (f^[L] x0)).run fun x => pure (f x)] := by
  have hchain (m : ℕ) (x : X) := (saltedHashChain_eq_iterate
    (Function.extend (saltSliceEmb a) f H) a m x).trans (congrFun (congrArg (·^[m])
      (funext fun y => (saltSliceEmb a).injective.extend_apply f H y)) x)
  have hsim : (fun q : K × X => (if q.1 = a then ProbOracleComp.query q.2 else pure (H q)).run
      fun x => pure (f x)) = fun q => pure (Function.extend (saltSliceEmb a) f H q) :=
    funext fun ⟨a', x⟩ => by
      by_cases hqa : a' = a
      · rw [ite_eq_left hqa, run_query, hqa]
        exact congrArg pure ((saltSliceEmb a).injective.extend_apply f H x).symm
      · rw [ite_eq_right hqa, run_pure]
        exact congrArg pure (Function.extend_apply' f H (a', x)
          fun ⟨_, hx⟩ => hqa (Prod.mk.inj hx).1.symm).symm
  simp only [saltedRollbackProg, unsaltedStepProg, run_bind, run_saltedHashChainM,
    run_unsaltedChainM, run_simulate, hsim, hchain, run_pure, pure_bind]

end UnsaltedChain

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

private theorem prob_eval_sample_uniform {D X : Type} [Fintype X] [Nonempty X]
    (p : X → ProbOracleComp (fun _ : D => X) Bool) (H : D → X) :
    Pr[(ProbOracleComp.sample ($ᵗ X) >>= p).run fun q => pure (H q)] =
      (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X, Pr[(p x0).run fun q => pure (H q)] := by
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]

private theorem bfrom_saltedHashChainRollback_good_salt {K X : Type}
    [Fintype K] [Fintype X] [Nonempty X] [DecidableEq (K × X)]
    {P L k T : ℕ} (hk : 1 ≤ k) (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (hB : ∀ c, (B c).IsQueryBounded T)
    {a : K} (hfree : ∀ x : X, (a, x) ∉ O.fixed) :
    ∑ H : K × X → X, (O.toPMF H).toReal *
      ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
        Pr[(saltedRollbackProg a L k B x0).run fun q => pure (H q)]) ≤
      ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  have hrew := congrArg (fun ν : PMF Bool => Pr[ν]) (O.toPMF_bind_bind_extend
    (e := saltSliceEmb a) (saltSliceEmb a).injective hfree
    fun H => ProbComp.eval ((ProbOracleComp.sample ($ᵗ X) >>=
      saltedRollbackProg a L k B).run fun q => pure (H q))).symm
  simp_rw [Probability.PMF.bind_apply_toReal, prob_eval_sample_uniform] at hrew
  rw [hrew]
  refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  let simH (q : K × X) : ProbOracleComp (fun _ : X => X) X :=
    if q.1 = a then ProbOracleComp.query q.2 else pure (H0 q)
  simp_rw [saltedCheck_run_eq a L k B H0]
  exact unsalted_chain_rollback_le (L := L) hk (fun y => ProbOracleComp.simulate simH (B (a, y)))
    fun y => IsQueryBounded.simulate (fun q => by
      by_cases hqa : q.1 = a
      · simpa [simH, hqa] using IsQueryBounded.query q.2
      · simpa [simH, hqa] using .pure _ 1) (hB (a, y))

private theorem bfrom_saltedHashChainRollback_eq_avg {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [DecidableEq (K × X)]
    {P L k : ℕ} (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) :
    (Game.succProbability (bfromGame O (saltedHashChainRollbackExp L k) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
        ∑ H : K × X → X, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
            Pr[(saltedRollbackProg a L k B x0).run fun q => pure (H q)]) := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × X → X) :
      Pr[(saltedHashChainRollbackExp L k B).run fun q => pure (H q)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card X : ℝ)⁻¹ * ∑ x0 : X,
          Pr[(saltedRollbackProg a L k B x0).run fun q => pure (H q)] := by
    simp only [saltedHashChainRollbackExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [hrun]
  rw [Finset.sum_congr rfl fun H _ => by rw [mul_left_comm, Finset.mul_sum], Finset.sum_comm]
  simp only [← Finset.mul_sum]

/-- **BF-ROM Salted Hash-Chain Rollback Bound.** Against any `P`-bit-fixing oracle `O` on
`K x X -> X`, every `T`-query algorithm given a uniform salt `a <- K` and endpoint
`y = H^L(a, x0)` (for uniform `x0 <- X`) finds `x'` with `H^k(a, x') = y` (`1 <= k`) with
probability at most `P / |K| + (L * (L - 1) / 2 + (L + 1) * (T + k)) / |X|`. -/
public theorem bfrom_saltedHashChainRollback_le {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] [DecidableEq (K × X)]
    {P L k T : ℕ} (hk : 1 ≤ k) (O : BitFixingOracle (K × X) X P)
    (B : K × X → ProbOracleComp (fun _ : K × X => X) X) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedHashChainRollbackExp L k) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ) := by
  classical
  let badSalts : Finset K := O.fixed.image Prod.fst
  rw [bfrom_saltedHashChainRollback_eq_avg O B]
  calc _ ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K, ((if a ∈ badSalts then (1 : ℝ) else 0) +
          ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
        gcongr with a
        by_cases ha : a ∈ badSalts
        · rw [ite_eq_left ha]
          refine ((Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
            ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ =>
              Probability.PMF.toReal_apply_le_one _ _).trans_eq (by simp)) (by positivity)).trans_eq
              (inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := X))))).trans_eq
            (Probability.PMF.sum_toReal _)).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right ha, zero_add]
          exact bfrom_saltedHashChainRollback_good_salt hk O B hB
            fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := K)),
          one_mul, inv_mul_eq_div]
        gcongr
        exact_mod_cast Finset.card_image_le.trans O.card_le

/-- **AI-ROM Salted Hash-Chain Rollback Bound.** Valid for all real `slack`. -/
public theorem airom_saltedHashChainRollback_le {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L k T P : ℕ} (hk : 1 ≤ k) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  classical
  by_cases hslack : 0 < slack
  · unfold saltedHashChainRollbackGame
    exact airom_to_bfrom_search_of_le (saltedHashChainRollbackExp L k)
      (fun _ hB => isQueryBounded_saltedHashChainRollbackExp hB) A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedHashChainRollback_le hk O (A.online σ) (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hnn : 0 ≤ Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ)) *
        ((P : ℝ) / (Fintype.card K : ℝ) +
          ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
      positivity
    linarith

/-- **AI-ROM Salted Hash-Chain Rollback Bound (Factor-2 Regime).** When
`(S + slack) * (T + L + k) <= P`, the multiplicative loss is at most `2` (for all real `slack`).
-/
public theorem airom_saltedHashChainRollback_le_two {K X : Type}
    [Fintype K] [Nonempty K] [Fintype X] [Nonempty X]
    {S L k T P : ℕ} (hk : 1 ≤ k) (A : AIROMAdversary (K × X) X S (K × X) X)
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  by_cases hslack : 0 < slack
  · have hT_pos : (0 : ℝ) < ((T + L + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T + L + k)
    have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
    have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
    have hexp_le :
        Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L + k : ℕ) : ℝ) / (P : ℝ))
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
        _ = 2 := Real.exp_log two_pos
    exact (airom_saltedHashChainRollback_le hk A hA hP slack).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)
  · have h1 : (Game.succProbability (saltedHashChainRollbackGame L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_nonneg.mpr (not_lt.mp hslack))
    have hnn : 0 ≤ 2 * ((P : ℝ) / (Fintype.card K : ℝ) +
        ((L * (L - 1) / 2 + (L + 1) * (T + k) : ℕ) : ℝ) / (Fintype.card X : ℝ)) := by
      positivity
    linarith

/-- **Asymptotic `AI-ROM` Salted Hash-Chain Rollback Resistance.** Negligible for polynomially
bounded `(S, T, L, k)` whenever eventually `1 <= k n`, `2 ^ n <= |K n|`, and `2 ^ n <= |X n|`. -/
public theorem negligible_airom_saltedHashChainRollback {K X : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {S T L k : ℕ → ℕ} (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hL : PolynomiallyBounded L) (hk_poly : PolynomiallyBounded k)
    (hk_pos : ∀ᶠ n in Filter.atTop, 1 ≤ k n)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hcardX : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (X n))
    (A : ∀ n, AIROMAdversary (K n × X n) (X n) (S n) (K n × X n) (X n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedHashChainRollbackGame (L n) (k n) (A n))) := by
  let P : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + L n + k n)
  let Q : ℕ → ℕ := fun n => P n + (L n * L n + (L n + 1) * (T n + k n))
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul ((hT.add hL).add hk_poly)).add
      ((hL.mul hL).add ((hL.add (.const 1)).mul (hT.add hk_poly)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedHashChainRollbackGame (L n) (k n) (A n)) : ℝ) ≤
        2 * ((Q n : ℝ) / (2 : ℝ) ^ n) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hk_pos, hcardK, hcardX, hA] with n hkn hKn hXn hAn
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + L n + k n : ℕ) : ℝ) ≤ (P n : ℝ) :=
      le_of_eq (by
        dsimp only [P]
        push_cast
        ring)
    have hb := airom_saltedHashChainRollback_le_two (L := L n) (P := P n) hkn (A n) hAn
      ((n + 1 : ℕ) : ℝ) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hKn
    have hX' : (2 : ℝ) ^ n ≤ (Fintype.card (X n) : ℝ) := by exact_mod_cast hXn
    have hnat : L n * (L n - 1) / 2 ≤ L n * L n :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hsum : (P n : ℝ) / (Fintype.card (K n) : ℝ) +
        ((L n * (L n - 1) / 2 + (L n + 1) * (T n + k n) : ℕ) : ℝ) / (Fintype.card (X n) : ℝ) ≤
        (Q n : ℝ) / (2 : ℝ) ^ n := by
      calc _ ≤ (P n : ℝ) / (2 : ℝ) ^ n +
              ((L n * L n + (L n + 1) * (T n + k n) : ℕ) : ℝ) / (2 : ℝ) ^ n := by gcongr
        _ = (Q n : ℝ) / (2 : ℝ) ^ n := by
            rw [← add_div]
            simp only [Q]
            push_cast
            ring
    linarith
  negligible eventually hle

/-! ### Unsalted Separation -/

/-- Zero-query unsalted hash-chain rollback adversary (`K = Unit`): stores an `f^[k]`-preimage
lookup table when `|X| ^ |X| <= 2 ^ S`. -/
@[expose] public noncomputable def unsaltedHashChainAdversary {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) {S : ℕ} (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    AIROMAdversary (Unit × X) X S (Unit × X) X :=
  open scoped Classical in
  let hcard : Fintype.card (X → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (X → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let tbl (H : Unit × X → X) : X → X :=
    Function.extend (saltedHashChain H () k) id fun _ => Classical.choice ‹Nonempty X›
  { preprocess := fun H => emb (tbl H)
    online := fun σ c => pure (Function.invFun emb σ c.2) }

/-- `unsaltedHashChainAdversary` makes zero oracle queries. -/
public theorem isQueryBounded_unsaltedHashChainAdversary {X : Type} [Fintype X] [Nonempty X]
    (k : ℕ) {S : ℕ} (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    (unsaltedHashChainAdversary k hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- **Unsalted rollback break.** Without salt (`K = Unit`), whenever `k <= L` and
`|X| ^ |X| <= 2 ^ S`, `unsaltedHashChainAdversary k hS` wins with exact probability `1`. -/
public theorem succProbability_unsaltedHashChainRollback_eq_one {X : Type} [Fintype X] [Nonempty X]
    {L k S : ℕ} (hkL : k ≤ L) (hS : Fintype.card X ^ Fintype.card X ≤ 2 ^ S) :
    Game.succProbability (saltedHashChainRollbackGame L k
      (unsaltedHashChainAdversary k hS)) = 1 := by
  classical
  have hcard : Fintype.card (X → X) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (X → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  have hgame : saltedHashChainRollbackGame L k (unsaltedHashChainAdversary k hS) =
      PMF.pure true := by
    unfold saltedHashChainRollbackGame airomGame saltedHashChainRollbackExp
      unsaltedHashChainAdversary
    unfold saltedRollbackProg
    simp only [run_bind, run_sample, run_saltedHashChainM, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x0 _ => ?_).trans
      (PMF.bind_const _ _)
    have hex : ∃ x : X, saltedHashChain H () k x = saltedHashChain H () L x0 :=
      ⟨saltedHashChain H () (L - k) x0, by
        rw [← saltedHashChain_add, Nat.add_sub_cancel' hkL]⟩
    change PMF.pure (decide (saltedHashChain H () k
      (Function.invFun emb (emb (Function.extend (saltedHashChain H () k) id
        fun _ => Classical.choice ‹Nonempty X›)) (saltedHashChain H () L x0)) =
      saltedHashChain H () L x0)) = PMF.pure true
    rw [Function.leftInverse_invFun emb.injective, Function.extend_def, dite_eq_left hex,
      id_eq, Classical.choose_spec hex]
    simp
  rw [hgame]
  simp [Game.succProbability]

/-- **Salted vs. Unsalted Hash-Chain Separation.** On `X = BitString 8`, `L = 2`, and `S = 2048`:
the unsalted (`K = Unit`) zero-query adversary wins `saltedHashChainInvGame 2` with exact
probability `1`, whereas every `(2048, 1)`-`AI-ROM` adversary against the salted chain with
`K = BitString 20` succeeds with probability strictly less than `1 / 4`. -/
public theorem salted_vs_unsalted_hashchain_separation :
    (∃ (hS : Fintype.card (BitString 8) ^ Fintype.card (BitString 8) ≤ 2 ^ 2048),
      (unsaltedHashChainAdversary 2 hS).IsQueryBounded 0 ∧
      Game.succProbability (saltedHashChainInvGame 2 (unsaltedHashChainAdversary 2 hS)) = 1) ∧
    (∀ (A : AIROMAdversary (BitString 20 × BitString 8) (BitString 8) 2048
        (BitString 20 × BitString 8) (BitString 8)),
      A.IsQueryBounded 1 →
      (Game.succProbability (saltedHashChainInvGame 2 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 8) ^ Fintype.card (BitString 8) ≤ 2 ^ 2048 := by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [show (2 ^ 8) ^ (2 ^ 8) = 2 ^ (8 * 2 ^ 8) from (pow_mul 2 8 (2 ^ 8)).symm]
      exact pow_le_pow_right₀ (by decide) (by norm_num)
    exact ⟨hS, isQueryBounded_unsaltedHashChainAdversary 2 hS,
      succProbability_unsaltedHashChainRollback_eq_one le_rfl hS⟩
  · intro A hA
    have h := airom_saltedHashChainRollback_le_two (L := 2) (k := 2) (P := 10260) (by decide)
      A hA 4 (by norm_num)
    have hK_card : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hX_card : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hK_card, hX_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity witnesses -/

private example :
    (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ => 0 } :
        BitFixingOracle (Fin 4 × Fin 16) (Fin 16) 0)
      (saltedHashChainRollbackExp 2 1) fun p => pure p.2) : ℝ) ≤ 1 / 2 :=
  (bfrom_saltedHashChainRollback_le (by decide) _ _ fun _ => .pure _ 0).trans (by norm_num)

private example :
    Game.succProbability (saltedHashChainInvGame 2
      (unsaltedHashChainAdversary (X := Fin 2) 2 (S := 2) (by decide))) = 1 :=
  succProbability_unsaltedHashChainRollback_eq_one le_rfl _

end Cslib.Crypto.AIROM.SaltedHashChain
