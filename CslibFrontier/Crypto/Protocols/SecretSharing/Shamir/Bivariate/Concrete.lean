/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Games and Attacks for Symmetric Bivariate Shamir Sharing

This module packages the exact-`PMF` privacy and pairwise-consistency properties from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate` into resource-indexed
`Game.IndistinguishableWithin` and `Game.SuccWithin` bounds over arbitrary resource predicates
`Within`, paired with matching exact `= 1` concrete sharpness attacks:

1. **Concrete `t`-threshold sub-share privacy & `(t + 1)`-party distinguishing break:**
   - `symBivarPrivacy_indistinguishableWithin` and
     `symBivarPrivacy_unconditioned_indistinguishableWithin` establish `0`-error concrete
     indistinguishability of sub-share polynomial views `{rowPoly (params.point i) : i ∈ T}`
     whenever `(T n).card ≤ (params n).threshold`.
   - `symBivarReconstructDistinguisher` achieves exact advantage `= 1` whenever
     `(params n).threshold + 1 ≤ (T n).card` and `s₀ n ≠ s₁ n` (`advantage_symBivarReconstruct`).
2. **Concrete bivariate consistency soundness, global binding, and sharp breaks:**
   - `bivarConsistency_succWithin` proves `0`-error soundness (`Game.SuccWithin`) against a
     cheating dealer producing degree-`≤ t` pairwise-consistent row polynomials on `H n`
     (`t + 1 ≤ |H n|`) and a degree-`≤ t` claimed row agreeing on `H n` that fails to match a
     unique fitting `SymBivarPoly`.
   - `bivarUncheckedDegreeAttacker` (`succProbability_bivarUncheckedDegree`) wins with probability
     `= 1` on `t + 1 ≤ |H n|` when the degree-`≤ t` check on the claimed row is omitted.
   - `bivarGlobalBinding_succWithin` proves `0`-error secret binding on `t + 1 ≤ |H n|`, paired
     with `bivarSmallSetEquivocationAttacker` (`succProbability_bivarEquivocation_smallSet`)
     winning with probability `= 1` whenever `|H n| ≤ t` via `vanishSym`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.BivarViewAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.symBivarViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.symBivarUncondViewGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.symBivarReconstructDistinguisher`:
  bivariate view games and `(t + 1)`-party Lagrange distinguishing attack.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.BivarConsistencyAttempt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.BivarConsistencyAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarConsistencyWin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarConsistencyGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarUncheckedDegreeGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarUncheckedDegreeAttacker`:
  symmetric-bivariate consistency games and unchecked-degree attack.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.BivarEquivocationAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarEquivocationWin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarEquivocationGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly.bivarSmallSetEquivocationAttacker`:
  global-binding equivocation game and `|H| ≤ t` equivocation attack via `vanishSym`.

## Main results

* `SymBivarPoly.symBivarPrivacy_indistinguishableWithin`,
  `SymBivarPoly.symBivarPrivacy_unconditioned_indistinguishableWithin`:
  `0`-advantage concrete privacy for `|T n| ≤ t`.
* `SymBivarPoly.advantage_symBivarReconstruct`:
  exact `= 1` distinguishing advantage for `t + 1 ≤ |T n|`.
* `SymBivarPoly.bivarConsistency_succWithin`,
  `SymBivarPoly.succProbability_bivarUncheckedDegree`:
  `0`-error bivariate consistency soundness and exact `= 1` unchecked-degree attack.
* `SymBivarPoly.bivarGlobalBinding_succWithin`,
  `SymBivarPoly.succProbability_bivarEquivocation_smallSet`:
  `0`-error global binding for `t + 1 ≤ |H n|` and exact `= 1` equivocation for `|H n| ≤ t`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section PrivacyGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Distinguisher over the univariate sub-share polynomials observed by coalition `T n`. -/
abbrev BivarViewAdversary (F Party : ℕ → Type*) [∀ n, Semiring (F n)]
    (T : ∀ n, Finset (Party n)) :=
  ∀ n, (T n → _root_.Polynomial (F n)) → ProbComp Bool

/-- Concrete view game for `ofSecret (s n) r` restricted to coalition `T n`. -/
@[expose] noncomputable def symBivarViewGame (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) (s : ∀ n, F n)
    (D : BivarViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).bind fun r =>
    ProbComp.eval (D n fun i => (ofSecret (s n) r).rowPoly ((params n).point i))

/-- Concrete view game for an unconditioned uniform symmetric bivariate polynomial restricted
to `T n`. -/
@[expose] noncomputable def symBivarUncondViewGame (params : ∀ n, Params (F n) (Party n))
    (T : ∀ n, Finset (Party n)) (D : BivarViewAdversary F Party T) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold)).bind fun P =>
    ProbComp.eval (D n fun i => P.rowPoly ((params n).point i))

/-- **Concrete `t`-threshold sub-share privacy:** any coalition of size at most
`(params n).threshold` has `0` distinguishing advantage between `s₀` and `s₁` over arbitrary
`Within`. -/
theorem symBivarPrivacy_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).threshold) (s₀ s₁ : ∀ n, F n)
    (Within : ℕ → Resource → BivarViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (symBivarViewGame params T s₀)
      (symBivarViewGame params T s₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : symBivarViewGame params T s₀ D n = symBivarViewGame params T s₁ D n := by
    have hrewrite : ∀ s : ∀ n, F n,
        symBivarViewGame params T s D n =
          ((PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).map
            (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) := fun s =>
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold))
        (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    rw [hrewrite s₀, hrewrite s₁,
      uniformOfFintype_map_rowPoly_eq (params n) (T n) (hT n) (s₀ n) (s₁ n)]
  rw [hdist, Game.advantage_self]

/-- **Concrete unconditioned marginal equivalence:** for `|T n| ≤ (params n).threshold`, the
conditioned view game has `0` distinguishing advantage against an unconditioned uniform symmetric
bivariate polynomial over arbitrary `Within`. -/
theorem symBivarPrivacy_unconditioned_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (hT : ∀ n, (T n).card ≤ (params n).threshold) (s : ∀ n, F n)
    (Within : ℕ → Resource → BivarViewAdversary F Party T → Prop) :
    Game.IndistinguishableWithin (symBivarViewGame params T s)
      (symBivarUncondViewGame params T) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : symBivarViewGame params T s D n = symBivarUncondViewGame params T D n := by
    have h1 :
        symBivarViewGame params T s D n =
          ((PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold)).map
            (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) :=
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarRandomness (F n) (params n).threshold))
        (fun r (i : T n) => (ofSecret (s n) r).rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    have h2 :
        symBivarUncondViewGame params T D n =
          ((PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold)).map
            (fun P (i : T n) => P.rowPoly ((params n).point i))).bind
            (fun v => ProbComp.eval (D n v)) :=
      (PMF.bind_map (PMF.uniformOfFintype (SymBivarPoly (F n) (params n).threshold))
        (fun P (i : T n) => P.rowPoly ((params n).point i))
        (fun v => ProbComp.eval (D n v))).symm
    rw [h1, h2, uniformOfFintype_map_rowPoly_eq_unconditioned (params n) (T n) (hT n) (s n)]
  rw [hdist, Game.advantage_self]

/-- Deterministic `(t + 1)`-party distinguisher reconstructing the secret from row constant
terms. -/
@[expose] noncomputable def symBivarReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (s₀ : ∀ n, F n) : BivarViewAdversary F Party T :=
  fun n v =>
    pure (decide (reconstruct (params n) (T n) (fun i => (v i).eval 0) = s₀ n))

private theorem eval_zero_ofSecret_eq_reconstruct {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) {T : Finset Party} (hT : params.threshold + 1 ≤ T.card) (s : F)
    (r : SymBivarRandomness F params.threshold) :
    reconstruct params T (fun i : T => ((ofSecret s r).rowPoly (params.point i)).eval 0) = s := by
  have hsh :
      (fun i : T => ((ofSecret s r).rowPoly (params.point i)).eval 0) =
        fun i : T => share params (fun j => (ofSecret s r).coeff 0 j.succ) s i := by
    ext i
    have h := rowPoly_eval_zero_eq_share params (ofSecret s r) i
    rwa [secret_ofSecret] at h
  rw [hsh]
  exact reconstruct_share_eq_secret params _ s hT

/-- **Threshold sharpness break (`= 1` advantage):** `symBivarReconstructDistinguisher` achieves
exact advantage `1` whenever `(params n).threshold + 1 ≤ (T n).card` and `s₀ n ≠ s₁ n`. -/
theorem advantage_symBivarReconstruct [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (T : ∀ n, Finset (Party n))
    (s₀ s₁ : ∀ n, F n) {n : ℕ} (hT : (params n).threshold + 1 ≤ (T n).card)
    (hne : s₀ n ≠ s₁ n) :
    Game.advantage
      (symBivarViewGame params T s₀ (symBivarReconstructDistinguisher params T s₀) n)
      (symBivarViewGame params T s₁ (symBivarReconstructDistinguisher params T s₀) n) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [symBivarViewGame, symBivarReconstructDistinguisher] with ⟨r, rfl⟩
    simp [eval_zero_ofSecret_eq_reconstruct (params n) hT (s₀ n) r]
  · supp_cases hb [symBivarViewGame, symBivarReconstructDistinguisher] with ⟨r, rfl⟩
    simp [eval_zero_ofSecret_eq_reconstruct (params n) hT (s₁ n) r, hne.symm]

end PrivacyGames

section ConsistencyGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (Party n)]

/-- Cheating-dealer forgery attempt consisting of claimed row polynomials `rows`, a target party
`target`, and a claimed univariate row polynomial `claimedRow` for `target`. -/
structure BivarConsistencyAttempt (F Party : Type*) [Semiring F] where
  /-- Claimed univariate row polynomial for each party. -/
  rows : Party → _root_.Polynomial F
  /-- Target party whose missing row polynomial is being recovered or forged. -/
  target : Party
  /-- Claimed univariate row polynomial for `target`. -/
  claimedRow : _root_.Polynomial F

/-- Cheating-dealer adversary outputting a `BivarConsistencyAttempt`. -/
abbrev BivarConsistencyAdversary (F Party : ℕ → Type*) [∀ n, Semiring (F n)] :=
  ∀ n, ProbComp (BivarConsistencyAttempt (F n) (Party n))

/-- Boolean winning predicate for symmetric-bivariate consistency soundness on subset `H` with
optional degree check `checkDeg` on `attempt.claimedRow`: holds iff `attempt.rows` passes
degree-`≤ t` and pairwise consistency on `H`, `attempt.claimedRow` agrees with `attempt.rows` on
`H` (and has degree `≤ t` when `checkDeg = true`), yet no unique `SymBivarPoly F params.threshold`
fits `attempt.rows` on `H` with row `attempt.claimedRow` at `attempt.target`. -/
@[expose] noncomputable def bivarConsistencyWin {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (H : Finset Party) (checkDeg : Bool)
    (attempt : BivarConsistencyAttempt F Party) : Bool :=
  open scoped Classical in
  decide
    ((∀ i ∈ H, (attempt.rows i).natDegree ≤ params.threshold) ∧
     (∀ i ∈ H, ∀ j ∈ H,
       (attempt.rows i).eval (params.point j) = (attempt.rows j).eval (params.point i)) ∧
     (checkDeg = false ∨ attempt.claimedRow.natDegree ≤ params.threshold) ∧
     (∀ i ∈ H,
       attempt.claimedRow.eval (params.point i) =
         (attempt.rows i).eval (params.point attempt.target)) ∧
     ¬ ∃! P : SymBivarPoly F params.threshold,
       (∀ i ∈ H, P.rowPoly (params.point i) = attempt.rows i) ∧
       P.rowPoly (params.point attempt.target) = attempt.claimedRow)

/-- Concrete symmetric-bivariate consistency-soundness game: the adversary wins iff `attempt`
passes degree-`≤ t` and pairwise checks on `H n` and `claimedRow` has degree `≤ t` and agrees on
`H n`, yet fails to determine a unique fitting `SymBivarPoly` with row `claimedRow` at `target`. -/
@[expose] noncomputable def bivarConsistencyGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarConsistencyAdversary F Party) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map (bivarConsistencyWin (params n) (H n) true)

/-- **Concrete `0`-error bivariate consistency soundness:** whenever
`(params n).threshold + 1 ≤ (H n).card`, every degree-`≤ t` pairwise-consistent family on `H n`
together with an agreeing degree-`≤ t` row polynomial determines a unique fitting `SymBivarPoly`
over arbitrary `Within`. -/
theorem bivarConsistency_succWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n))
    (hH : ∀ n, (params n).threshold + 1 ≤ (H n).card)
    (Within : ℕ → Resource → BivarConsistencyAdversary F Party → Prop) :
    Game.SuccWithin (bivarConsistencyGame params H) Within (fun _ _ => 0) := by
  intro n _ A _
  classical
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [bivarConsistencyGame] with ⟨⟨rows, target, claimedRow⟩, _, rfl⟩
  rw [bivarConsistencyWin, decide_eq_false_iff_not]
  rintro ⟨hdeg, hcons, hcheck, hagree, hfail⟩
  have hgdeg : claimedRow.natDegree ≤ (params n).threshold := hcheck.resolve_left (by decide)
  obtain ⟨P, hP, huniq⟩ := existsUnique_of_pairwiseConsistent (params n).threshold
    ((params n).point_injective.injOn) (hH n) rows hdeg hcons
  have hProw : P.rowPoly ((params n).point target) =
      _root_.Lagrange.interpolate (H n) (params n).point
        (fun i => (rows i).eval ((params n).point target)) :=
    rowPoly_eq_lagrange_interpolate P ((params n).point_injective.injOn) (hH n) rows hP target
  have hg_lt : claimedRow.degree < (H n).card :=
    _root_.Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hgdeg (hH n)))
  have hg_eq : P.rowPoly ((params n).point target) = claimedRow := by
    rw [hProw, _root_.Lagrange.eq_interpolate ((params n).point_injective.injOn) hg_lt]
    exact (_root_.Lagrange.interpolate_eq_of_values_eq_on _ _ hagree).symm
  exact hfail ⟨P, ⟨hP, hg_eq⟩, fun Q hQ => huniq Q hQ.1⟩

/-- Consistency game with the degree-`≤ t` check on `attempt.claimedRow` omitted. -/
@[expose] noncomputable def bivarUncheckedDegreeGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarConsistencyAdversary F Party) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map (bivarConsistencyWin (params n) (H n) false)

/-- Explicit attack outputting `rows = 0`, `target = k n`, and
`claimedRow = Lagrange.nodal (H n) point` when `claimedRow.natDegree` is unchecked. -/
@[expose] noncomputable def bivarUncheckedDegreeAttacker (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (k : ∀ n, Party n) : BivarConsistencyAdversary F Party :=
  fun n =>
    open scoped Classical in
    pure ⟨0, k n, _root_.Lagrange.nodal (H n) (params n).point⟩

/-- **Unchecked-degree attack (`= 1` win):** omitting the degree bound on `claimedRow` lets
`bivarUncheckedDegreeAttacker` win with exact probability `1` whenever
`(params n).threshold + 1 ≤ (H n).card`. -/
theorem succProbability_bivarUncheckedDegree
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n)) (k : ∀ n, Party n)
    {n : ℕ} (hH : (params n).threshold + 1 ≤ (H n).card) :
    Game.succProbability
      (bivarUncheckedDegreeGame params H (bivarUncheckedDegreeAttacker params H k) n) = 1 := by
  classical
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [bivarUncheckedDegreeGame, bivarUncheckedDegreeAttacker] with rfl
  rw [bivarConsistencyWin, decide_eq_true_iff]
  refine ⟨fun _ _ => by simp, fun _ _ _ _ => by simp, Or.inl rfl,
    fun i hi => by simp [_root_.Lagrange.eval_nodal_at_node hi], ?_⟩
  rintro ⟨P, ⟨_, hProw⟩, _⟩
  have hdeg := P.natDegree_rowPoly_le ((params n).point (k n))
  rw [hProw, _root_.Lagrange.natDegree_nodal] at hdeg
  omega

/-- Adversary outputting two symmetric bivariate polynomials to test global binding on `H`. -/
abbrev BivarEquivocationAdversary (params : ∀ n, Params (F n) (Party n)) :=
  ∀ n, ProbComp (SymBivarPoly (F n) (params n).threshold × SymBivarPoly (F n) (params n).threshold)

/-- Boolean winning predicate for `bivarEquivocationGame`: holds iff `P₁` and `P₂` induce
identical row polynomials on `H` yet encode distinct secrets. -/
@[expose] noncomputable def bivarEquivocationWin {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (H : Finset Party)
    (P₁₂ : SymBivarPoly F params.threshold × SymBivarPoly F params.threshold) : Bool :=
  open scoped Classical in
  decide
    ((∀ i ∈ H, P₁₂.fst.rowPoly (params.point i) = P₁₂.snd.rowPoly (params.point i)) ∧
     P₁₂.fst.secret ≠ P₁₂.snd.secret)

/-- Global-binding equivocation game on subset `H`: wins iff `P₁` and `P₂` induce identical row
polynomials on `H n` yet encode distinct secrets. -/
@[expose] noncomputable def bivarEquivocationGame (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) (A : BivarEquivocationAdversary params) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).map (bivarEquivocationWin (params n) (H n))

/-- **Concrete `0`-error global secret binding (`t + 1 ≤ |H n|`):** whenever
`(params n).threshold + 1 ≤ (H n).card`, no adversary can output two `SymBivarPoly`s agreeing on
`H n`'s row polynomials while encoding distinct secrets over arbitrary `Within`. -/
theorem bivarGlobalBinding_succWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n))
    (hH : ∀ n, (params n).threshold + 1 ≤ (H n).card)
    (Within : ℕ → Resource → BivarEquivocationAdversary params → Prop) :
    Game.SuccWithin (bivarEquivocationGame params H) Within (fun _ _ => 0) := by
  intro n _ A _
  classical
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [bivarEquivocationGame] with ⟨⟨P₁, P₂⟩, _, rfl⟩
  rw [bivarEquivocationWin, decide_eq_false_iff_not]
  rintro ⟨hagree, hne⟩
  obtain ⟨P, _, huniq⟩ := existsUnique_of_pairwiseConsistent (params n).threshold
    ((params n).point_injective.injOn) (hH n)
    (fun i => P₁.rowPoly ((params n).point i))
    (fun i _ => P₁.natDegree_rowPoly_le _)
    (fun i _ j _ => P₁.pairwise_consistent _ _)
  exact hne (by rw [huniq P₁ fun _ _ => rfl, huniq P₂ fun i hi => (hagree i hi).symm])

/-- Explicit small-set equivocation attacker returning `(0, vanishSym (params n) (H n))`. -/
@[expose] noncomputable def bivarSmallSetEquivocationAttacker (params : ∀ n, Params (F n) (Party n))
    (H : ∀ n, Finset (Party n)) : BivarEquivocationAdversary params :=
  fun n => pure (0, vanishSym (params n) (H n))

/-- **Small-set equivocation break (`|H n| ≤ t`):** whenever fewer than `t + 1` parties are
checked, `bivarSmallSetEquivocationAttacker` wins `bivarEquivocationGame` with exact probability
`1` via `vanishSym`. -/
theorem succProbability_bivarEquivocation_smallSet
    (params : ∀ n, Params (F n) (Party n)) (H : ∀ n, Finset (Party n))
    {n : ℕ} (hH : (H n).card ≤ (params n).threshold) :
    Game.succProbability
      (bivarEquivocationGame params H (bivarSmallSetEquivocationAttacker params H) n) = 1 := by
  classical
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [bivarEquivocationGame, bivarSmallSetEquivocationAttacker] with rfl
  rw [bivarEquivocationWin, decide_eq_true_iff]
  refine ⟨fun i hi => by rw [rowPoly_zero, rowPoly_vanishSym (params n) hH hi], ?_⟩
  rw [secret_zero, secret_vanishSym]
  exact zero_ne_one

end ConsistencyGames

end Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly
