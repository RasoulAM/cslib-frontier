/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive.Concrete
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

/-!
# Shamir secret-sharing interpolation, bivariate, packed, and proactive tests
-/

set_option linter.privateModule false

/-!
## Shamir shares as fixed linear combinations: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation`
([BonehShoup2023], Section 22.5.2), on two-out-of-three sharing over `ZMod 5` at the points
`1, 2, 3` (`threshold = 1`), with the sharing polynomial `3 + 2 X` and the shares `0, 2, 4`.

* Linearity of the shares with `L = {0}`: both weights for party `2` are `3`, and its share is
  `3 • 3 + 3 • 0 = 4`. With `L = ∅` the combination is the secret `3`, so the size bound on `L` is
  needed.
* The same identity, and linearity of the secret for the authorized set `{0, 1}`, act on the
  module `ZMod 5 × ZMod 5`.
* The weights at `0` of `Shamir/Linear.lean` for the nodes `1, 2` are `2` and `4`, by the bridge
  to `Lagrange.eval_basis`.
-/

section

namespace CslibFrontierTests.ShamirInterpolation

open Finset
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Two-out-of-three sharing over `ZMod 5` at the points `1, 2, 3` (`threshold = 1`: the book's
`t = 2`). -/
def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- The sharing polynomial of the secret `3` is `3 + 2 X`. -/
def r3 : Randomness params3 := ![2]

theorem share_r3 (i : Fin 3) : share params3 r3 3 i = 3 + params3.point i * 2 := by
  have hdeg : (Polynomial.tailPolynomial params3.threshold r3).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.1 (Polynomial.tailPolynomial_degree_lt 1 r3)
  have hc : (Polynomial.tailPolynomial params3.threshold r3).coeff 0 = 2 :=
    Polynomial.tailPolynomial_coeff 1 r3 0
  rw [share, Polynomial.sharingPolynomial_eval, _root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc,
    _root_.Polynomial.eval_C]

/-- The shares of `3` are `0, 2, 4`. -/
example : (fun i => share params3 r3 3 i) = ![0, 2, 4] := by
  funext i; rw [share_r3]; fin_cases i <;> decide

/-! ### Linearity of the shares with `L = {0}` -/

/-- The weight of the secret for party `2` is `3`. -/
example :
    (Lagrange.basis (insertNone {0}) params3.pointOrZero none).eval (params3.point 2) = 3 := by
  have h : (insertNone ({0} : Finset (Fin 3))).erase none = {some 0} := by decide
  rw [Lagrange.eval_basis, h, prod_singleton, Params.pointOrZero_none, Params.pointOrZero_some,
    div_eq_iff (by decide)]
  decide

/-- The weight of the share of party `0` for party `2` is `3`. -/
example : (Lagrange.basis (insertNone {0}) params3.pointOrZero (some 0)).eval (params3.point 2)
    = 3 := by
  have h : (insertNone ({0} : Finset (Fin 3))).erase (some 0) = {none} := by decide
  rw [Lagrange.eval_basis, h, prod_singleton, Params.pointOrZero_none, Params.pointOrZero_some,
    div_eq_iff (by decide)]
  decide

/-- The identity for party `2` and `L = {0}`; with the weights `3, 3` it reads `4 = 3 • 3 + 3 • 0`.
-/
example : share params3 r3 3 2 =
    (Lagrange.basis (insertNone {0}) params3.pointOrZero none).eval (params3.point 2) * 3 +
      ∑ l ∈ ({0} : Finset (Fin 3)),
        (Lagrange.basis (insertNone {0}) params3.pointOrZero (some l)).eval (params3.point 2) *
          share params3 r3 3 l :=
  share_eq_eval_basis_mul_add_sum params3 r3 3 (by decide) 2

/-- The size bound on `L` is needed: with `L = ∅` the right-hand side is the secret `3`, and the
share of party `2` is `4`. -/
example : ¬ (share params3 r3 3 2 =
    (Lagrange.basis (insertNone ∅) params3.pointOrZero none).eval (params3.point 2) * 3 +
      ∑ l ∈ (∅ : Finset (Fin 3)),
        (Lagrange.basis (insertNone ∅) params3.pointOrZero (some l)).eval (params3.point 2) *
          share params3 r3 3 l) := by
  have h : (insertNone (∅ : Finset (Fin 3))).erase none = ∅ := by decide
  rw [share_r3, Lagrange.eval_basis, h]
  decide

/-! ### The same identities in the module `ZMod 5 × ZMod 5` -/

example (h : ZMod 5 × ZMod 5) : share params3 r3 3 2 • h =
    (Lagrange.basis (insertNone {0}) params3.pointOrZero none).eval (params3.point 2) •
        (3 : ZMod 5) • h +
      ∑ l ∈ ({0} : Finset (Fin 3)),
        (Lagrange.basis (insertNone {0}) params3.pointOrZero (some l)).eval (params3.point 2) •
          share params3 r3 3 l • h :=
  share_smul_eq_eval_basis_smul_add_sum params3 r3 3 (by decide) 2 h

/-- Linearity of the secret for the authorized set `{0, 1}`: the weighted shares acting on `h`
give `3 • h`. -/
example (h : ZMod 5 × ZMod 5) :
    ∑ i : ({0, 1} : Finset (Fin 3)),
      Polynomial.lagrangeWeightAtZero (fun i : ({0, 1} : Finset (Fin 3)) => params3.point i) i •
        share params3 r3 3 i • h = (3 : ZMod 5) • h :=
  sum_lagrangeWeightAtZero_smul_share_smul params3 r3 3 (by unfold authorized; decide) h

/-! ### The bridge to the existing weights at `0`: for nodes `1, 2` over `ZMod 5` they are `2`
and `4` -/

example : Polynomial.lagrangeWeightAtZero (fun i : Fin 2 => ((i : ℕ) : ZMod 5) + 1) 0 = 2 := by
  have h : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis, h, prod_singleton,
    div_eq_iff (by decide)]
  decide

example : Polynomial.lagrangeWeightAtZero (fun i : Fin 2 => ((i : ℕ) : ZMod 5) + 1) 1 = 4 := by
  have h : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Polynomial.lagrangeWeightAtZero_eq_eval_basis, Lagrange.eval_basis, h, prod_singleton,
    div_eq_iff (by decide)]
  decide

end CslibFrontierTests.ShamirInterpolation

end

/-!
## Symmetric Bivariate Polynomial Secret Sharing: Checked Instances

Concrete witnesses and boundary tests for
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Bivariate`:

* Over `ZMod 7` (`n = 4, t = 1`, evaluation points `1, 2, 3, 4`): symmetric sharing `P4` of secret
  `5`, concrete evaluation of party `0`'s Shamir share `(P4.rowPoly (params4.point 0)).eval 0 = 0`,
  and unique global consistency reconstruction from `H4 = {0, 2}` of size `t + 1 = 2`.
* Negative boundaries: a pairwise inconsistency `(g 0).eval (α 1) ≠ (g 1).eval (α 0)` blocks any
  symmetric bivariate lifting, and exceeding the threshold (`|T| = t + 1 = 2`) breaks distribution
  equality because `Shamir.reconstruct` recovers `s = 5 ≠ 1`.
-/

section

namespace CslibFrontierTests.Crypto.ShamirBivariate

open Finset
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.Shamir.SymBivarPoly

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Four-party Shamir parameters over `ZMod 7` with threshold `1` and points `1, 2, 3, 4`. -/
def params4 : Params (ZMod 7) (Fin 4) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-! ### 1. `ZMod 7` (`n = 4, t = 1`) concrete sharing and global consistency witness -/

/-- Symmetric degree-`(1, 1)` polynomial `5 + 2 X + 2 Y + 3 X Y` over `ZMod 7`. -/
def coeff4 : Fin 2 → Fin 2 → ZMod 7
  | 0, 0 => 5
  | 0, 1 => 2
  | 1, 0 => 2
  | 1, 1 => 3

/-- Concrete symmetric bivariate polynomial `P4` over `ZMod 7` sharing secret `5`. -/
def P4 : SymBivarPoly (ZMod 7) 1 where
  coeff := coeff4
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

theorem P4_rowPoly_0_eval_zero :
    (P4.rowPoly (params4.point 0)).eval 0 = 0 := by
  let P4' : SymBivarPoly (ZMod 7) params4.threshold := P4
  rw [show P4.rowPoly (params4.point 0) = P4'.rowPoly (params4.point 0) from rfl,
    P4'.rowPoly_eval_zero_eq_share params4]
  have hdeg : (Polynomial.tailPolynomial params4.threshold
      (fun j => P4'.coeff 0 j.succ)).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp (Polynomial.tailPolynomial_degree_lt 1 _)
  have hc : (Polynomial.tailPolynomial params4.threshold
      (fun j => P4'.coeff 0 j.succ)).coeff 0 = 2 :=
    Polynomial.tailPolynomial_coeff 1 (fun j => P4'.coeff 0 j.succ) 0
  rw [share, Polynomial.sharingPolynomial_eval, _root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc,
    _root_.Polynomial.eval_C]
  decide

/-- Global consistency over `ZMod 7`: `H4 = {0, 2}` uniquely reconstructs `P4`. -/
theorem P4_unique_from_H4 :
    ∀ Q : SymBivarPoly (ZMod 7) 1,
      (∀ i ∈ ({0, 2} : Finset (Fin 4)), Q.rowPoly (params4.point i) =
        P4.rowPoly (params4.point i)) →
        Q = P4 := by
  have hunique := existsUnique_of_pairwiseConsistent (F := ZMod 7) 1
    (H := ({0, 2} : Finset (Fin 4)))
    (params4.point_injective.injOn) (by decide) (fun i => P4.rowPoly (params4.point i))
    (fun i _ => P4.natDegree_rowPoly_le (params4.point i))
    (fun i _ j _ => P4.pairwise_consistent (params4.point i) (params4.point j))
  intro Q hQ
  exact (hunique.unique hQ fun i _ => rfl)

/-! ### 2. Negative boundary witnesses -/

/-- Pairwise inconsistency witness: `g 0 = 1` and `g 1 = 2` satisfy `(g 0)(α_1) ≠ (g 1)(α_0)`,
so no symmetric bivariate polynomial can match both row polynomials. -/
theorem inconsistent_pair_no_lift :
    let g : Fin 4 → _root_.Polynomial (ZMod 7) := fun i =>
      if i = 0 then _root_.Polynomial.C 1 else _root_.Polynomial.C 2
    ¬ ∃ P : SymBivarPoly (ZMod 7) 1,
        ∀ i ∈ ({0, 1} : Finset (Fin 4)), P.rowPoly (params4.point i) = g i := by
  intro g ⟨P, hP⟩
  have h01 : (P.rowPoly (params4.point 0)).eval (params4.point 1) =
      (P.rowPoly (params4.point 1)).eval (params4.point 0) :=
    P.pairwise_consistent (params4.point 0) (params4.point 1)
  rw [hP 0 (by decide), hP 1 (by decide)] at h01
  have hneq : ((1 : ZMod 7) = (2 : ZMod 7)) := by
    simpa only [g, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, _root_.Polynomial.eval_C] using h01
  exact absurd hneq (by decide)

/-- Exceeding the threshold (`|{0, 1}| = 2 = t + 1`) breaks distribution equality because
reconstructing the Shamir shares at `0` recovers `s = 5 ≠ 1`. -/
theorem authorized_coalition_breaks_privacy :
    (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret 5 r).rowPoly (params4.point i)) ≠
      (Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
        (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret 1 r).rowPoly (params4.point i)) := by
  intro heq
  let dec : (({0, 1} : Finset (Fin 4)) → _root_.Polynomial (ZMod 7)) → ZMod 7 :=
    fun v => reconstruct params4 {0, 1} (fun i => (v i).eval 0)
  have hpush : ∀ s : ZMod 7,
      ((Cslib.Probability.PMF.uniformOfFintype (SymBivarRandomness (ZMod 7) 1)).map
          (fun r (i : ({0, 1} : Finset (Fin 4))) => (ofSecret s r).rowPoly (params4.point i))).map
          dec = PMF.pure s := by
    intro s
    have hconst :
        (fun (r : SymBivarRandomness (ZMod 7) 1) =>
          dec (fun i => (ofSecret s r).rowPoly (params4.point i))) = Function.const _ s := by
      funext r
      dsimp only [dec]
      have hshare :
          (fun i : ({0, 1} : Finset (Fin 4)) =>
            ((ofSecret s r).rowPoly (params4.point i)).eval 0) =
            fun (i : ({0, 1} : Finset (Fin 4))) =>
              share params4 (fun j => (ofSecret s r).coeff 0 j.succ) s i := by
        funext i
        erw [rowPoly_eval_zero_eq_share params4, secret_ofSecret]
        rfl
      rw [hshare]
      exact reconstruct_share_eq_secret params4 (s := ({0, 1} : Finset (Fin 4))) _ s
        (by unfold authorized; decide)
    rw [PMF.map_comp]
    change PMF.map (fun r => dec (fun i => (ofSecret s r).rowPoly (params4.point i))) _ = _
    rw [hconst, PMF.map_const]
  have hpure := congrArg (fun d => (d.map dec) (5 : ZMod 7)) heq
  rw [hpush 5, hpush 1] at hpure
  simp only [PMF.pure_apply, show (5 : ZMod 7) ≠ 1 by decide, ↓reduceIte] at hpure
  exact one_ne_zero hpure

end CslibFrontierTests.Crypto.ShamirBivariate

end

/-!
## Packed Shamir Secret Sharing: Concrete Parameters and Ramp-Gap Negative Witnesses

Concrete non-vacuity parameterization and ramp-gap negative boundary witnesses for
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Packed` over `ZMod 11` with `ℓ = 2` secrets
(`secretPoint = ![0, 10]`, i.e. `{0, -1}`), privacy threshold `t = 1`, polynomial degree `d = 2`,
and `n = 5` parties (`partyPoint = ![1, 2, 3, 4, 5]`):

* Linear leakage in the ramp gap (`U = {0, 1}`, `t = 1 < |U| = 2 < d + 1 = 3`):
  `packShare r s 1 - 3 * packShare r s 0 = s 1 - 3 * s 0` (`zmod11_ramp_linear_invariant`),
  proving `viewDistOf` distinguishes `![0, 0]` from `![1, 0]` (`zmod11_ramp_gap_distinguishes`).
* Reconstruction impossibility in the ramp gap: explicit colliding views on `U = {0, 1}` for
  secrets `![0, 0]` and `![1, 3]` (`zmod11_ramp_gap_no_reconstruct`).
-/

section

namespace CslibFrontierTests.Crypto.ShamirPacked

open Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Packed `(ℓ = 2, t = 1, d = 2, n = 5)` Shamir parameters over `ZMod 11`. -/
def params11 : PackedParams (ZMod 11) (Fin 2) (Fin 5) where
  privacyThreshold := 1
  degree := 2
  privacyThreshold_add_card_le := by decide
  degree_lt_card := by decide
  secretPoint := ![0, 10]
  secretPoint_injective := by decide
  partyPoint i := (i.val + 1 : ZMod 11)
  partyPoint_injective := by decide
  disjoint_points := by decide

theorem params11_paddingDim : params11.paddingDim = 1 := by decide

/-! ### Negative witnesses in the ramp gap (`U = {0, 1}`) -/

private theorem zmod11_tail_eval (r : PackedRandomness params11) (x : ZMod 11) :
    (Shamir.Polynomial.tailPolynomial params11.paddingDim r).eval x = r ⟨0, by decide⟩ := by
  have hlt := Shamir.Polynomial.tailPolynomial_degree_lt (F := ZMod 11) params11.paddingDim r
  rw [show (params11.paddingDim : WithBot ℕ) = (1 : ℕ) from
    congrArg Nat.cast params11_paddingDim] at hlt
  have hdeg : (Shamir.Polynomial.tailPolynomial (F := ZMod 11) params11.paddingDim r).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp hlt
  have hc : (Shamir.Polynomial.tailPolynomial (F := ZMod 11) params11.paddingDim r).coeff 0 =
      r ⟨0, by decide⟩ :=
    Shamir.Polynomial.tailPolynomial_coeff params11.paddingDim r ⟨0, by decide⟩
  rw [_root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc, _root_.Polynomial.eval_C]

private theorem zmod11_packBasePoly_eq (s : Fin 2 → ZMod 11) :
    _root_.Lagrange.interpolate Finset.univ params11.secretPoint s =
      _root_.Polynomial.C (s 0) + _root_.Polynomial.C (s 0 - s 1) * _root_.Polynomial.X := by
  let q : _root_.Polynomial (ZMod 11) :=
    _root_.Polynomial.C (s 0) + _root_.Polynomial.C (s 0 - s 1) * _root_.Polynomial.X
  have hdeg : q.degree < (Finset.univ : Finset (Fin 2)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (_root_.Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact _root_.Polynomial.degree_C_le.trans_lt (by decide)
    · exact (_root_.Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
  have hval : (fun j : Fin 2 => q.eval (params11.secretPoint j)) = s := by
    ext j
    have h10 : (10 : ZMod 11) = -1 := by decide
    fin_cases j
    · simp [q, params11]
    · simp [q, params11, h10]
  classical
  have heq := _root_.Lagrange.eq_interpolate
    (params11.secretPoint_injective.injOn (s := (Finset.univ : Finset (Fin 2)))) hdeg
  rw [hval] at heq
  convert heq.symm

private theorem zmod11_packShare_0 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 0 = 2 * s 0 + 10 * s 1 + 2 * r ⟨0, by decide⟩ := by
  have hbase :
      (_root_.Lagrange.interpolate Finset.univ params11.secretPoint s).eval
          (params11.partyPoint 0) =
        2 * s 0 + 10 * s 1 := by
    rw [zmod11_packBasePoly_eq]
    have h10 : (10 : ZMod 11) = -1 := by decide
    have hpt0 : params11.partyPoint 0 = 1 := by decide
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_X, hpt0]
    rw [h10]
    ring
  have hvan :
      (_root_.Lagrange.nodal Finset.univ params11.secretPoint).eval (params11.partyPoint 0) =
        2 := by
    rw [_root_.Lagrange.eval_nodal, Fin.prod_univ_two]
    have h0 : params11.secretPoint 0 = 0 := by decide
    have h1 : params11.secretPoint 1 = 10 := by decide
    have hp : params11.partyPoint 0 = 1 := by decide
    rw [h0, h1, hp]
    decide
  rw [packShare, packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hvan,
    zmod11_tail_eval]
  congr 1
  convert hbase

private theorem zmod11_packShare_1 (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 1 = 3 * s 0 + 9 * s 1 + 6 * r ⟨0, by decide⟩ := by
  have hbase :
      (_root_.Lagrange.interpolate Finset.univ params11.secretPoint s).eval
          (params11.partyPoint 1) =
        3 * s 0 + 9 * s 1 := by
    rw [zmod11_packBasePoly_eq]
    have h9 : (9 : ZMod 11) = -2 := by decide
    have hpt1 : params11.partyPoint 1 = 2 := by decide
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
      _root_.Polynomial.eval_X, hpt1]
    rw [h9]
    ring
  have hvan :
      (_root_.Lagrange.nodal Finset.univ params11.secretPoint).eval (params11.partyPoint 1) =
        6 := by
    rw [_root_.Lagrange.eval_nodal, Fin.prod_univ_two]
    have h0 : params11.secretPoint 0 = 0 := by decide
    have h1 : params11.secretPoint 1 = 10 := by decide
    have hp : params11.partyPoint 1 = 2 := by decide
    rw [h0, h1, hp]
    decide
  rw [packShare, packPoly, _root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hvan,
    zmod11_tail_eval]
  congr 1
  convert hbase

theorem zmod11_ramp_linear_invariant (r : PackedRandomness params11) (s : Fin 2 → ZMod 11) :
    packShare params11 r s 1 - 3 * packShare params11 r s 0 = s 1 - 3 * s 0 := by
  rw [zmod11_packShare_0, zmod11_packShare_1]
  have h1 : (6 : ZMod 11) = 3 * 2 := by decide
  have h2 : (9 : ZMod 11) - 3 * 10 = 1 := by decide
  have h3 : (3 : ZMod 11) - 3 * 2 = -3 := by decide
  let r0 : ZMod 11 := r ⟨0, by decide⟩
  calc (3 * s 0 + 9 * s 1 + 6 * r0) - 3 * (2 * s 0 + 10 * s 1 + 2 * r0)
      = (3 - 3 * 2) * s 0 + (9 - 3 * 10) * s 1 + (6 - 3 * 2) * r0 := by ring
    _ = -3 * s 0 + 1 * s 1 + 0 * r0 := by rw [h1, h2, h3, sub_self]
    _ = s 1 - 3 * s 0 := by ring

theorem zmod11_ramp_gap_distinguishes :
    viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![0, 0] ≠
      viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![1, 0] := by
  intro heq
  let z : ({0, 1} : Finset (Fin 5)) → ZMod 11 := fun _ => 0
  have hz₀ : z ∈
      (viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![0, 0]).support := by
    rw [viewDistOf, PMF.mem_support_map_iff]
    refine ⟨0, by simp [PMF.mem_support_iff], ?_⟩
    have hzero : (![0, 0] : Fin 2 → ZMod 11) = 0 := by
      ext j
      fin_cases j <;> rfl
    ext i
    rw [hzero, packShare_zero]
  have hz₁ : z ∈
      (viewDistOf (PMF.uniformOfFintype (PackedRandomness params11))
        (packShare params11) {0, 1} ![1, 0]).support := by
    simpa [← heq] using hz₀
  rw [viewDistOf, PMF.mem_support_map_iff] at hz₁
  obtain ⟨r, _, hr⟩ := hz₁
  have h0 : packShare params11 r ![1, 0] 0 = 0 := congrFun hr ⟨0, by decide⟩
  have h1 : packShare params11 r ![1, 0] 1 = 0 := congrFun hr ⟨1, by decide⟩
  have hinv := zmod11_ramp_linear_invariant r ![1, 0]
  rw [h0, h1] at hinv
  revert hinv
  decide

theorem zmod11_ramp_gap_no_reconstruct :
    ¬ ∃ dec : (({0, 1} : Finset (Fin 5)) → ZMod 11) → (Fin 2 → ZMod 11),
        ∀ r s, dec (fun i => packShare params11 r s i) = s := by
  rintro ⟨dec, hdec⟩
  have h0 : (fun i : ({0, 1} : Finset (Fin 5)) => packShare params11 0 ![0, 0] i) =
      fun i : ({0, 1} : Finset (Fin 5)) => packShare params11 (fun _ => 6) ![1, 3] i := by
    ext ⟨i, hi⟩
    have hsub : i = 0 ∨ i = 1 := by
      decide +revert
    rcases hsub with rfl | rfl
    · rw [zmod11_packShare_0, zmod11_packShare_0]
      decide
    · rw [zmod11_packShare_1, zmod11_packShare_1]
      decide
  have hs := (hdec 0 ![0, 0]).symm.trans ((congrArg dec h0).trans (hdec (fun _ => 6) ![1, 3]))
  have h00 : (![0, 0] : Fin 2 → ZMod 11) 0 = (![1, 3] : Fin 2 → ZMod 11) 0 := congrFun hs 0
  revert h00
  decide

end CslibFrontierTests.Crypto.ShamirPacked

end

/-!
## Tests: Proactive Shamir Secret Sharing and Mobile-Adversary Privacy

Concrete verification of `CslibFrontier/Crypto/Protocols/SecretSharing/Shamir/Proactive.lean` for
`(n = 3, t = 1)` Shamir secret sharing over `ZMod 7`:

1. **Mobile-Adversary Privacy Across Full-System Corruption (`E = 2` refreshes, `3` epochs):**
   - In epochs `0, 1, 2`, the mobile adversary corrupts `I 0 = {0}`, `I 1 = {1}`, and `I 2 = {2}`
     respectively.
   - Even though `I 0 ∪ I 1 ∪ I 2 = Finset.univ` (all 3 parties are corrupted over time, strictly
     exceeding threshold `t = 1`), `mobileAdversaryView` has the exact same evaluation distribution
     for secrets `a₀ = 2` and `a₁ = 5`.
2. **Secret Preservation Across 3 Refreshes:**
   - An authorized coalition `{0, 2}` reconstructs the exact secret `2` after 3 sequential
     zero-share refreshes (`refreshEpochs`).
3. **Negative Contrast Without Refresh (`δ = 0`):**
   - When shares are NOT refreshed between epochs (`δ = 0`), a mobile adversary corrupting `{0}` in
     epoch `0` and `{1}` in epoch `1` collects an authorized set of shares of the same polynomial,
     deterministically recovers `a` via Lagrange reconstruction, and distinguishes `a₀ = 2` from
     `a₁ = 5`.
4. **Multiparty Update-Phase Privacy and Negative Witnesses (`mobilePartyAdversaryView`):**
   - Positive witness over `ZMod 7` (`n = 4, t = 2, E = 1`) with non-empty update-phase corruptions
     `R 0 = {1}` disjoint from `I 0 = {0}` and `I 1 = {2}` and honest refreshing party `h 0 = 3`.
   - Negative witnesses with exact distinguishing advantage `= 1`: corrupted refreshing party
     `h 0 ∈ R 0`, honest-`h` single-refresh sub-share straddling (`|R 0 ∪ I 1| = t + 1`), and
     honest-`h` two-refresh straddling (`|R 0 ∪ I 1 ∪ R 1| = t + 1`) where every pairwise overlap
     `I k ∪ R k` and `R k ∪ I (k + 1)` still has size `≤ t`.
-/

namespace CslibFrontierTests.Crypto.ShamirProactive

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `(n = 3, t = 1)` Shamir parameters over `ZMod 7` with evaluation points `1, 2, 3`. -/
private def params3_7 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-- Mobile adversary corruption schedule across 3 epochs: `I 0 = {0}`, `I 1 = {1}`, `I 2 = {2}`. -/
private def mobileSchedule3 : Fin 3 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}

private theorem mobileSchedule3_card_le (e : Fin 3) :
    (mobileSchedule3 e).card ≤ params3_7.threshold := by
  fin_cases e <;> decide

/-- Across the 3 epochs, the mobile adversary corrupts every single party
(`{0} ∪ {1} ∪ {2} = univ`), strictly exceeding the threshold `t = 1`. -/
theorem mobileSchedule3_union_eq_univ :
    mobileSchedule3 0 ∪ mobileSchedule3 1 ∪ mobileSchedule3 2 = Finset.univ := by
  decide

/-! ### 1. Mobile-adversary privacy across 3 epochs (`a₀ = 2` vs `a₁ = 5`) -/

/-- With proactive zero-share refreshing, the mobile adversary's 3-epoch view distribution for
secret `2` equals that for secret `5`, even though all 3 parties are corrupted over time. -/
theorem eval_mobileAdversaryView_two_eq_five :
    ProbComp.eval (mobileAdversaryView params3_7 2 mobileSchedule3 (2 : ZMod 7)) =
      ProbComp.eval (mobileAdversaryView params3_7 2 mobileSchedule3 (5 : ZMod 7)) :=
  eval_mobileAdversaryView_eq params3_7 2 mobileSchedule3 mobileSchedule3_card_le 2 5

/-! ### 2. Secret preservation across 3 refreshes -/

private def initRand : Randomness params3_7 := ![4]
private def refreshRands3 : Fin 3 → Randomness params3_7 := ![2, 5, 1]

/-- Reconstructing on `{0, 2}` after 3 sequential refreshes recovers the exact secret `2`. -/
theorem reconstruct_after_three_refreshes_two :
    reconstruct params3_7 {0, 2}
      (fun i : ({0, 2} : Finset (Fin 3)) =>
        refreshEpochs params3_7 (share params3_7 initRand (2 : ZMod 7)) refreshRands3 i) = 2 :=
  reconstruct_refreshEpochs_share params3_7 initRand 2 refreshRands3 (by
    simp only [authorized, params3_7]
    decide)

/-! ### 3. Negative contrast: without refresh (`δ = 0`), mobile adversary recovers `a` -/

/-- Two-epoch mobile corruption schedule: `I 0 = {0}` in epoch `0`, `I 1 = {1}` in epoch `1`. -/
private def mobileSchedule2 : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}

/-- Static (non-refreshed, `δ = 0`) two-epoch view experiment: the same initial sharing is reused
across both epochs without zero-share refreshing. -/
private noncomputable def staticMobileView (a : ZMod 7) :
    ProbComp (∀ e : Fin 2, mobileSchedule2 e → ZMod 7) :=
  PFunctor.FreeM.map
    (fun r₀ (e : Fin 2) (i : mobileSchedule2 e) => epochShares params3_7 a r₀ 0 e i)
    (ProbComp.uniform (Randomness params3_7))

/-- Adversary's Lagrange reconstruction attack combining party `0`'s epoch-0 share and party `1`'s
epoch-1 share into an authorized coalition `{0, 1}` view. -/
private noncomputable def attackReconstruct
    (v : ∀ e : Fin 2, mobileSchedule2 e → ZMod 7) : ZMod 7 :=
  reconstruct params3_7 {0, 1} fun i : ({0, 1} : Finset (Fin 3)) =>
    if i.val = 0 then v 0 ⟨0, by decide⟩ else v 1 ⟨1, by decide⟩

/-- Without refreshing (`δ = 0`), combining `{0}` from epoch 0 and `{1}` from epoch 1 recovers `a`
deterministically with probability `1`. -/
theorem eval_staticMobileView_attack_eq_pure (a : ZMod 7) :
    (ProbComp.eval (staticMobileView a)).map attackReconstruct = PMF.pure a := by
  have hepoch0 (r₀ : Randomness params3_7) (e : Fin 2) :
      epochShares params3_7 a r₀ 0 e = share params3_7 r₀ a := by
    simp only [epochShares, epochRandomness, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  have hdet (r₀ : Randomness params3_7) :
      attackReconstruct (fun (e : Fin 2) (i : mobileSchedule2 e) =>
        epochShares params3_7 a r₀ 0 e i) = a := by
    have hcongr :
        (fun i : ({0, 1} : Finset (Fin 3)) =>
          if i.val = 0 then
            epochShares params3_7 a r₀ 0 (0 : Fin 2) (⟨0, by decide⟩ : mobileSchedule2 0)
          else
            epochShares params3_7 a r₀ 0 (1 : Fin 2) (⟨1, by decide⟩ : mobileSchedule2 1)) =
          fun i : ({0, 1} : Finset (Fin 3)) => share params3_7 r₀ a i := by
      ext ⟨x, hx⟩
      simp only [hepoch0]
      fin_cases x
      · rfl
      · rfl
      · exfalso
        revert hx
        decide
    dsimp only [attackReconstruct]
    rw [hcongr]
    exact reconstruct_share_eq_secret params3_7 r₀ a (by
      simp only [authorized, params3_7]
      decide)
  have hcomp :
      attackReconstruct ∘
          (fun r₀ : Randomness params3_7 =>
            fun (e : Fin 2) (i : mobileSchedule2 e) => epochShares params3_7 a r₀ 0 e i) =
        Function.const (Randomness params3_7) a := by
    ext r₀
    exact hdet r₀
  rw [staticMobileView, ProbComp.eval_freeMMap, ProbComp.eval_uniform,
    PMF.map_comp, hcomp, PMF.map_const]

/-- **Negative contrast:** without proactive zero-share refreshing (`δ = 0`), the mobile
adversary's 2-epoch view distributions for `a₀ = 2` and `a₁ = 5` are strictly distinct. -/
theorem eval_staticMobileView_two_ne_five :
    ProbComp.eval (staticMobileView (2 : ZMod 7)) ≠
      ProbComp.eval (staticMobileView (5 : ZMod 7)) := by
  intro heq
  have happ := congrArg (fun p => (p.map attackReconstruct) (2 : ZMod 7)) heq
  rw [eval_staticMobileView_attack_eq_pure 2, eval_staticMobileView_attack_eq_pure 5] at happ
  simp only [PMF.pure_apply] at happ
  exact absurd (by simpa using happ) (by decide : (2 : ZMod 7) ≠ 5)

/-! ### 4. Multiparty update-phase privacy and negative witnesses -/

/-- `(n = 4, t = 2)` Shamir parameters over `ZMod 7` with evaluation points `1, 2, 3, 4`. -/
private def params4_7 : Params (ZMod 7) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

private def posEpochSchedule4 : Fin 2 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {2}

private def posRefreshSchedule4 : Fin 1 → Finset (Fin 4)
  | 0 => {1}

/-- Positive multiparty witness (`n = 4, t = 2, E = 1`): even with non-empty update-phase
corruption `R 0 = {1}` (so `I 0 ∪ R 0 ∪ I 1 = {0, 1, 2}` has size `3 > t`), both effective epoch
corruptions `{0, 1}` and `{1, 2}` stay `≤ 2` and `h 0 = 3 ∉ R 0`, giving identical full
`MobilePartyTranscript` distributions and `0` concrete distinguishing advantage. -/
theorem eval_mobilePartyAdversaryView_pos_eq :
    ProbComp.eval
        (mobilePartyAdversaryView params4_7 1 posEpochSchedule4 posRefreshSchedule4
          (fun _ => 3) (fun _ _ => 0) (2 : ZMod 7)) =
      ProbComp.eval
        (mobilePartyAdversaryView params4_7 1 posEpochSchedule4 posRefreshSchedule4
          (fun _ => 3) (fun _ _ => 0) (5 : ZMod 7)) ∧
      Game.IndistinguishableWithin
        (proactiveMobilePartyGame (fun _ => params4_7) (fun _ => 1) (fun _ => posEpochSchedule4)
          (fun _ => posRefreshSchedule4) (fun _ _ => 3) (fun _ _ _ => 0) (fun _ => (2 : ZMod 7)))
        (proactiveMobilePartyGame (fun _ => params4_7) (fun _ => 1) (fun _ => posEpochSchedule4)
          (fun _ => posRefreshSchedule4) (fun _ _ => 3) (fun _ _ _ => 0) (fun _ => (5 : ZMod 7)))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hBud : ∀ e : Fin 2,
      (effectiveEpochCorruptions posEpochSchedule4 posRefreshSchedule4 e).card ≤
        params4_7.threshold := by
    intro e
    fin_cases e <;> decide
  have hh : ∀ k : Fin 1, (3 : Fin 4) ∉ posRefreshSchedule4 k := by
    intro k
    fin_cases k
    decide
  exact ⟨eval_mobilePartyAdversaryView_eq params4_7 1 posEpochSchedule4 posRefreshSchedule4
      hBud (fun _ => 3) hh (fun _ _ => 0) 2 5,
    proactiveMobileParty_indistinguishableWithin (fun _ => params4_7) (fun _ => 1)
      (fun _ => posEpochSchedule4) (fun _ => posRefreshSchedule4) (fun _ => hBud)
      (fun _ _ => 3) (fun _ => hh) (fun _ _ _ => 0) (fun _ => 2) (fun _ => 5) _⟩

private theorem eval_mobilePartyAdversaryView_ne_of_adv_one {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (h : Fin E → Party)
    (advZero : Fin E → Party → Randomness params) (a₀ a₁ : F)
    (D : MobilePartyAdversary (fun _ => F) (fun _ => Party) (fun _ => params)
      (fun _ => E) (fun _ => I) (fun _ => R))
    (hadv : Game.advantage
      (proactiveMobilePartyGame (fun _ => params) (fun _ => E) (fun _ => I) (fun _ => R)
        (fun _ => h) (fun _ => advZero) (fun _ => a₀) D 0)
      (proactiveMobilePartyGame (fun _ => params) (fun _ => E) (fun _ => I) (fun _ => R)
        (fun _ => h) (fun _ => advZero) (fun _ => a₁) D 0) = 1) :
    ProbComp.eval (mobilePartyAdversaryView params E I R h advZero a₀) ≠
      ProbComp.eval (mobilePartyAdversaryView params E I R h advZero a₁) := by
  intro heq
  have hgame :
      proactiveMobilePartyGame (fun _ => params) (fun _ => E) (fun _ => I) (fun _ => R)
        (fun _ => h) (fun _ => advZero) (fun _ => a₀) D 0 =
      proactiveMobilePartyGame (fun _ => params) (fun _ => E) (fun _ => I) (fun _ => R)
        (fun _ => h) (fun _ => advZero) (fun _ => a₁) D 0 := by
    simp only [proactiveMobilePartyGame, heq]
  rw [hgame, Game.advantage_self] at hadv
  exact zero_ne_one hadv

private def corruptRefreshSchedule3 : Fin 1 → Finset (Fin 3)
  | 0 => {0}

/-- **Negative witness 1 (`h 0 ∈ R 0`):** on `(n = 3, t = 1)` over `ZMod 7` with `I 0 = {0}`,
`I 1 = {1}`, `R 0 = {0}`, and `h 0 = 0 ∈ R 0`, reading `h 0`'s exposed refresh coin recovers the
secret with exact advantage `1`, refuting transcript indistinguishability. -/
theorem mobileParty_honestCorrupt_breaks_privacy :
    let D := proactivePartyHonestCorruptDistinguisher (fun _ => params3_7) (fun _ => 1)
      (fun _ => mobileSchedule2) (fun _ => corruptRefreshSchedule3) (fun _ _ => 0)
      (fun _ _ _ => 0) (fun _ => 0) (fun _ => (2 : ZMod 7))
    Game.advantage
        (proactiveMobilePartyGame (fun _ => params3_7) (fun _ => 1) (fun _ => mobileSchedule2)
          (fun _ => corruptRefreshSchedule3) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ => (2 : ZMod 7)) D 0)
        (proactiveMobilePartyGame (fun _ => params3_7) (fun _ => 1) (fun _ => mobileSchedule2)
          (fun _ => corruptRefreshSchedule3) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ => (5 : ZMod 7)) D 0) = 1 ∧
      ProbComp.eval
          (mobilePartyAdversaryView params3_7 1 mobileSchedule2 corruptRefreshSchedule3
            (fun _ => 0) (fun _ _ => 0) (2 : ZMod 7)) ≠
        ProbComp.eval
          (mobilePartyAdversaryView params3_7 1 mobileSchedule2 corruptRefreshSchedule3
            (fun _ => 0) (fun _ _ => 0) (5 : ZMod 7)) := by
  have hadv := advantage_proactiveMobileParty_honestCorrupt (fun _ => params3_7) (fun _ => 1)
    (fun _ => mobileSchedule2) (fun _ => corruptRefreshSchedule3) (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ => 0) (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7)) (n := 0)
    (by decide) (by decide) (by decide)
  exact ⟨hadv, eval_mobilePartyAdversaryView_ne_of_adv_one _ _ _ _ _ _ _ _ _ hadv⟩

/-- **Negative witness 2 (honest `h 0 ∉ R 0`, update-phase sub-share leak):** even when the
refreshing party `h 0 = 2` is honest (`2 ∉ R 0 = {0}`), combining `I 0 ∩ R 0 = {0}`'s received
`partyRefresh` sub-shares with `I 1 = {1}` yields an authorized epoch-1 set `{0, 1}` of size
`2 = t + 1`, giving exact advantage `1` and distinct transcripts. -/
theorem mobileParty_straddleUpdate_breaks_privacy :
    let D := proactivePartyStraddleDistinguisher (fun _ => params3_7) (fun _ => 1)
      (fun _ => mobileSchedule2) (fun _ => corruptRefreshSchedule3) (fun _ => (1 : Fin 2))
      (fun _ => (2 : ZMod 7))
    ((2 : Fin 3) ∉ corruptRefreshSchedule3 0) ∧
      Game.advantage
          (proactiveMobilePartyGame (fun _ => params3_7) (fun _ => 1) (fun _ => mobileSchedule2)
            (fun _ => corruptRefreshSchedule3) (fun _ _ => 2) (fun _ _ _ => 0)
            (fun _ => (2 : ZMod 7)) D 0)
          (proactiveMobilePartyGame (fun _ => params3_7) (fun _ => 1) (fun _ => mobileSchedule2)
            (fun _ => corruptRefreshSchedule3) (fun _ _ => 2) (fun _ _ _ => 0)
            (fun _ => (5 : ZMod 7)) D 0) = 1 ∧
      ProbComp.eval
          (mobilePartyAdversaryView params3_7 1 mobileSchedule2 corruptRefreshSchedule3
            (fun _ => 2) (fun _ _ => 0) (2 : ZMod 7)) ≠
        ProbComp.eval
          (mobilePartyAdversaryView params3_7 1 mobileSchedule2 corruptRefreshSchedule3
            (fun _ => 2) (fun _ _ => 0) (5 : ZMod 7)) := by
  have hadv := advantage_proactiveMobileParty_straddleUpdate (fun _ => params3_7) (fun _ => 1)
    (fun _ => mobileSchedule2) (fun _ => corruptRefreshSchedule3) (fun _ _ => 2) (fun _ _ _ => 0)
    (fun _ => (1 : Fin 2)) (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7)) (n := 0)
    (by decide) (by decide)
  exact ⟨by decide, hadv, eval_mobilePartyAdversaryView_ne_of_adv_one _ _ _ _ _ _ _ _ _ hadv⟩

private def straddleEpochSchedule4 : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2}
  | 2 => {3}

private def straddleRefreshSchedule4 : Fin 2 → Finset (Fin 4)
  | 0 => {1}
  | 1 => {3}

/-- **Negative witness 3 (`E = 2, t = 2` two-sided straddling):** every pairwise overlap
`I k ∪ R k` and `R k ∪ I (k + 1)` has size `≤ 2` and `h k = 0 ∉ R k` for all `k`, yet epoch `1`'s
three-way effective corruption set `R 0 ∪ I 1 ∪ R 1 = {1, 2, 3}` has size `3 = t + 1`, yielding
exact advantage `1` via forward and backward sub-share propagation. -/
theorem mobileParty_twoRefresh_straddle_breaks_privacy :
    let D := proactivePartyStraddleDistinguisher (fun _ => params4_7) (fun _ => 2)
      (fun _ => straddleEpochSchedule4) (fun _ => straddleRefreshSchedule4) (fun _ => (1 : Fin 3))
      (fun _ => (2 : ZMod 7))
    (∀ k : Fin 2, (0 : Fin 4) ∉ straddleRefreshSchedule4 k) ∧
      (∀ k : Fin 2,
        (straddleEpochSchedule4 k.castSucc ∪ straddleRefreshSchedule4 k).card ≤
          params4_7.threshold ∧
        (straddleRefreshSchedule4 k ∪ straddleEpochSchedule4 k.succ).card ≤
          params4_7.threshold) ∧
      Game.advantage
          (proactiveMobilePartyGame (fun _ => params4_7) (fun _ => 2)
            (fun _ => straddleEpochSchedule4) (fun _ => straddleRefreshSchedule4)
            (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => (2 : ZMod 7)) D 0)
          (proactiveMobilePartyGame (fun _ => params4_7) (fun _ => 2)
            (fun _ => straddleEpochSchedule4) (fun _ => straddleRefreshSchedule4)
            (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => (5 : ZMod 7)) D 0) = 1 ∧
      ProbComp.eval
          (mobilePartyAdversaryView params4_7 2 straddleEpochSchedule4 straddleRefreshSchedule4
            (fun _ => 0) (fun _ _ => 0) (2 : ZMod 7)) ≠
        ProbComp.eval
          (mobilePartyAdversaryView params4_7 2 straddleEpochSchedule4 straddleRefreshSchedule4
            (fun _ => 0) (fun _ _ => 0) (5 : ZMod 7)) := by
  have hh : ∀ k : Fin 2, (0 : Fin 4) ∉ straddleRefreshSchedule4 k := by
    intro k
    fin_cases k <;> decide
  have hpair : ∀ k : Fin 2,
      (straddleEpochSchedule4 k.castSucc ∪ straddleRefreshSchedule4 k).card ≤
        params4_7.threshold ∧
      (straddleRefreshSchedule4 k ∪ straddleEpochSchedule4 k.succ).card ≤
        params4_7.threshold := by
    intro k
    fin_cases k <;> decide
  have hadv := advantage_proactiveMobileParty_straddleUpdate (fun _ => params4_7) (fun _ => 2)
    (fun _ => straddleEpochSchedule4) (fun _ => straddleRefreshSchedule4) (fun _ _ => 0)
    (fun _ _ _ => 0) (fun _ => (1 : Fin 3)) (fun _ => (2 : ZMod 7)) (fun _ => (5 : ZMod 7))
    (n := 0) (by decide) (by decide)
  exact ⟨hh, hpair, hadv, eval_mobilePartyAdversaryView_ne_of_adv_one _ _ _ _ _ _ _ _ _ hadv⟩

end CslibFrontierTests.Crypto.ShamirProactive
