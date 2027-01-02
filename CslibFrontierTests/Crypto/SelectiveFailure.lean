/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module

public import CslibFrontier.Crypto.Protocols.PIR.SelectiveFailure
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SelectiveFailure
import CslibFrontier.Foundations.GroupTheory.SL2F4

/-!
# Tests: selective failure attacks across protocols and PIR

* Protocol-agnostic selective failure (`SelectiveFailure.Model`):
  - Input-indexed payload transfer (`SelectiveFailure.indexedPayloadModel`, modeling 1-out-of-`4`
    and batch oblivious transfer on `Fin 2 → Fin 4 → Bool`): perturbing slot `(0, 0)` to
    `!(m 0 0)` causes a selective failure iff the receiver selected slot `0` in instance `0`
    (`isDeterministicAttack_indexedPayload`), achieving distinguishing advantage `1`
    (`advantage_indexedPayload_eq_one`) and refuting `IsSelectiveFailureFree`
    (`not_isSelectiveFailureFree_indexedPayload`).
* Immunity of unbalanced 1-bit XOR-sum PIR (`Scheme.IsSelectiveFailureFree`):
  - `PIR.twoServer (Fin 4)`, `PIR.evenTwoServer (0 : Fin 4)`, `PIR.cube (Fin 3) (Fin 2)`, and the
    Proposition 5 XOR-compressed block scheme `((twoServer (Option (Fin 3))).sumChunks 2)`
    are selective-failure free (`selectiveFailureAdvantage = 0` against every single-server
    malicious answer strategy on every database).
* Vulnerability of matrix-balanced `Scheme.rows` and block-lifted `Scheme.toBlock`
  (CGKS Section 3.4 Corollary 3 & Section 4.1 Proposition 4):
  - `((twoServer (Fin 3)).rows (Fin 3))` and `((cube (Fin 2) (Fin 3)).rows (Fin 3))` are not
    selective-failure free (`not_isSelectiveFailureFree_twoServer_rows`,
    `not_isSelectiveFailureFree_cube_rows`), and `rowsFlipAttack` achieves
    `selectiveFailureAdvantage = 1` between `(0, 0)` and `(1, 0)` on **every** database `x`.
  - Block-lifted bit retrieval `((twoServer (Fin 3)).toBlock (Fin 4)).toBitScheme` is not
    selective-failure free (`Scheme.not_isSelectiveFailureFree_toBlock_toBitScheme`).
* Vulnerability of covering-code subcube emulation PIR (`RadiusOneCover.scheme`, CGKS Section 3.3
  Theorem 1 & Corollary 2):
  - `RadiusOneCover.cubeThree.scheme (Fin 4)` (`2` servers, `O(n ^ (1 / 3))`) and
    `RadiusOneCover.cubeFour.scheme (Fin 4)` (`4` servers, `O(n ^ (1 / 4))`) are not
    selective-failure free (`not_isSelectiveFailureFree_cubeThree`,
    `not_isSelectiveFailureFree_cubeFour`), and `coverFlipAttack` achieves
    `selectiveFailureAdvantage = 1` on **every** database `x`.
* Indicator-decoded vs. shift-invariant polynomial Shamir PIR (`PIR.shamir` and `PIR.shamirCube`):
  - Over `ZMod 5`, the non-aborting `decide (· = 1)` totalization of `shamir (Fin 4) params2_3`
    (`t = 2, k = 3`) is `2`-private against passive coalitions (`isTPrivate_shamir`) yet vulnerable
    to a **single** server's additive shift attack `lagrangeShiftAttack` with `Δ = 2`
    (`not_isSelectiveFailureFree_shamir`, `selectiveFailureAdvantage_shamir_eq_one = 1`).
  - Over `ZMod 5`, the non-aborting `decide (· = 1)` totalization of
    `shamirCube (Fin 2) (Fin 3) params1_3` (`d = 2, t = 1, k = 3`) is `1`-private against passive
    servers (`isTPrivate_shamirCube`) yet vulnerable to a single server's additive shift attack
    (`not_isSelectiveFailureFree_shamirCube`, `selectiveFailureAdvantage_shamirCube_eq_one = 1`).
  - On the exact same `ZMod 5` parameters (`params2_3`, `Δ = 2`), replacing `decide (· = 1)` with
    field-valued decoding (`isSelectiveFailureFree_shamir_field`) or aborting `Option Bool` decoding
    (`isSelectiveFailureFree_shamir_optionBool`) eliminates the selective-failure advantage (`= 0`)
    under `out ≠ target`.
  - Over `GF4` (`𝔽₄`, `t = 1, k = 2`, points `1, ω`), the `decide (· = 1)` totalization of
    `shamir (Fin 4) paramsGF4` is vulnerable at `Δ = GF4.omega` (advantage `1`), whereas replacing
    the decoder with the `𝔽₂`-linear total `Bool` map `gf4LinearBit` preserves perfect correctness
    and `1`-privacy while achieving full `IsSelectiveFailureFree` with no abort symbol
    (`IndexedScheme.isSelectiveFailureFree_of_lagrangeAdditiveBool`).
-/

public section

namespace CslibFrontierTests.Crypto.SelectiveFailure

open Cslib Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SelectiveFailure
  Cslib.Crypto.Protocols.PIR Cslib.Crypto.Protocols.SecretSharing

/-! ### 1. Protocol-agnostic selective failure: 1-out-of-4 OT / indexed payload transfer -/

/-- Perturbing slot `(0, 0)` in batch 1-out-of-`4` payload transfer causes a deterministic
selective failure iff the receiver selected slot `0` in instance `0`. -/
example (m : Fin 2 → Fin 4 → Bool) :
    (indexedPayloadModel m).IsDeterministicAttack
      (indexedPayloadPerturb m 0 0 (!(m 0 0))) (fun b => decide (b 0 = 0)) :=
  isDeterministicAttack_indexedPayload m 0 0 (Bool.not_ne_self (m 0 0))

/-- Distinguishing advantage `1` between receiver choices `fun _ => 0` and `fun _ => 1` in batch
1-out-of-`4` payload transfer. -/
example (m : Fin 2 → Fin 4 → Bool) :
    (indexedPayloadModel m).advantage
      (indexedPayloadPerturb m 0 0 (!(m 0 0))) (fun _ => 0) (fun _ => 1) = 1 :=
  advantage_indexedPayload_eq_one m 0 0 (Bool.not_ne_self (m 0 0)) rfl (by decide)

/-- Batch 1-out-of-`4` payload transfer is not selective-failure free. -/
example (m : Fin 2 → Fin 4 → Bool) :
    ¬ (indexedPayloadModel m).IsSelectiveFailureFree :=
  not_isSelectiveFailureFree_indexedPayload m

/-! ### 2. Unbalanced 1-bit XOR-sum PIR schemes are selective-failure free -/

example : (twoServer (Fin 4)).IsSelectiveFailureFree :=
  isSelectiveFailureFree_twoServer

/-- Against `twoServer (Fin 4)`, every single-server malicious answer strategy `malAns` has zero
selective-failure distinguishing advantage on every database `x`. -/
example (x : Fin 4 → Bool) (s₀ : Bool) (malAns : (Fin 4 → Bool) → Bool) (i₀ i₁ : Fin 4) :
    (twoServer (Fin 4)).selectiveFailureAdvantage x s₀ malAns i₀ i₁ = 0 :=
  isSelectiveFailureFree_twoServer x (s₀, malAns) i₀ i₁

example : (evenTwoServer (0 : Fin 4)).IsSelectiveFailureFree :=
  isSelectiveFailureFree_evenTwoServer 0

example : (cube (Fin 3) (Fin 2)).IsSelectiveFailureFree :=
  isSelectiveFailureFree_cube

/-- Proposition 5's `sumChunks` XOR-compression preserves selective-failure immunity. -/
example : ((twoServer (Option (Fin 3))).sumChunks 2).IsSelectiveFailureFree :=
  IndexedScheme.IsSelectiveFailureFree.sumChunks 2 isCorrect_twoServer isPrivate_twoServer
    (IndexedScheme.hasXorReconstruct_twoServer (Option (Fin 3)))

/-! ### 3. Matrix-balanced `Scheme.rows` and block-lifted `Scheme.toBlock` are vulnerable -/

example : ¬ ((twoServer (Fin 3)).rows (Fin 3)).IsSelectiveFailureFree :=
  not_isSelectiveFailureFree_twoServer_rows

example : ¬ ((cube (Fin 2) (Fin 3)).rows (Fin 3)).IsSelectiveFailureFree :=
  not_isSelectiveFailureFree_cube_rows

/-- Flipping row `0` of server `false`'s answer in `(twoServer (Fin 3)).rows (Fin 3)` distinguishes
query `(0, 0)` from query `(1, 0)` with advantage `1` on **every** database `x` (including the
all-`false` database). -/
example (x : Fin 3 × Fin 3 → Bool) :
    ((twoServer (Fin 3)).rows (Fin 3)).selectiveFailureAdvantage x false
      ((twoServer (Fin 3)).rowsFlipAttack x false 0) (0, 0) (1, 0) = 1 :=
  IndexedScheme.selectiveFailureAdvantage_rows_eq_one isCorrect_twoServer
    (IndexedScheme.hasXorReconstruct_twoServer (Fin 3)) x false (by decide) 0 0

/-- Lifting `twoServer (Fin 3)` to `4`-bit blocks via `Scheme.toBlock (Fin 4)` is vulnerable to
single-bit selective failure attacks. -/
example : ¬ ((twoServer (Fin 3)).toBlock (Fin 4)).toBitScheme.IsSelectiveFailureFree :=
  IndexedScheme.not_isSelectiveFailureFree_toBlock_toBitScheme isCorrect_twoServer
    (IndexedScheme.hasXorReconstruct_twoServer (Fin 3))

/-! ### 4. Covering-code subcube emulation PIR (`RadiusOneCover.scheme`) is vulnerable -/

example : ¬ (RadiusOneCover.cubeThree.scheme (Fin 4)).IsSelectiveFailureFree :=
  not_isSelectiveFailureFree_cubeThree

example : ¬ (RadiusOneCover.cubeFour.scheme (Fin 4)).IsSelectiveFailureFree :=
  not_isSelectiveFailureFree_cubeFour

/-- In CGKS Corollary 2's 2-server `O(n ^ (1 / 3))` scheme
`RadiusOneCover.cubeThree.scheme (Fin 4)`, server `false` emulates cube vertex
`![true, false, false]` along direction `r₀ = 0`, so flipping entry `(0, 0)` distinguishes query
`fun _ => 0` from `fun _ => 1` with advantage `1` on every database `x`. -/
example (x : (Fin 3 → Fin 4) → Bool) :
    (RadiusOneCover.cubeThree.scheme (Fin 4)).selectiveFailureAdvantage x false
      (RadiusOneCover.cubeThree.coverFlipAttack x false 0 0)
      (fun _ => 0) (fun _ => 1) = 1 :=
  RadiusOneCover.cubeThree.selectiveFailureAdvantage_scheme_eq_one x
    (w₀ := ![true, false, false]) rfl 0 rfl (by decide)

/-! ### 5. Indicator-decoded vs. shift-invariant polynomial Shamir PIR -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `2`-private `3`-server Shamir parameters over `ZMod 5`. -/
def params2_3 : Shamir.Params (ZMod 5) (Fin 3) :=
  SecretSharing.Shamir.zmodShamirParams (t := 2) (k := 3) (p := 5) (by decide) (by decide)

/-- `1`-private `3`-server Shamir parameters over `ZMod 5`. -/
def params1_3 : Shamir.Params (ZMod 5) (Fin 3) :=
  SecretSharing.Shamir.zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)

private theorem threshold_params2_3 : params2_3.threshold = 2 :=
  SecretSharing.Shamir.threshold_zmodShamirParams (t := 2) (k := 3) (p := 5) (by decide) (by decide)

private theorem threshold_params1_3 : params1_3.threshold = 1 :=
  SecretSharing.Shamir.threshold_zmodShamirParams (t := 1) (k := 3) (p := 5) (by decide) (by decide)

/-- Separation between passive `t`-privacy and active selective-failure security for the
non-aborting `decide (· = 1)` totalization of `PIR.shamir`: `shamir (Fin 4) params2_3` satisfies
`HasLagrangeIndicatorReconstruct` and is `2`-private against passive coalitions of size `2`, yet
is NOT selective-failure free against a single server under `decide (· = 1)`. -/
example :
    (shamir (Fin 4) params2_3).HasLagrangeIndicatorReconstruct params2_3 ∧
      (shamir (Fin 4) params2_3).IsTPrivate 2 ∧
      ¬ (shamir (Fin 4) params2_3).IsSelectiveFailureFree := by
  have ht : 0 < params2_3.threshold := by
    rw [threshold_params2_3]
    decide
  exact ⟨hasLagrangeIndicatorReconstruct_shamir params2_3,
    threshold_params2_3 ▸ isTPrivate_shamir params2_3,
    not_isSelectiveFailureFree_shamir params2_3 ht⟩

/-- On the point database `x i = decide (i = 0)`, a single server `0` in the `decide (· = 1)`
totalization of `2`-private `shamir` distinguishes `i₀ = 0` from `i₁ = 1` with selective-failure
advantage `1` using shift `Δ = 2`. -/
example :
    let x : Fin 4 → Bool := fun i => decide (i = 0)
    (shamir (Fin 4) params2_3).selectiveFailureAdvantage x 0
      ((shamir (Fin 4) params2_3).lagrangeShiftAttack params2_3 x 0 (2 : ZMod 5)) 0 1 = 1 :=
  selectiveFailureAdvantage_shamir_eq_one params2_3 (fun i => decide (i = 0)) 0
    (by decide) (by decide) (by decide)

/-- Contrast on the exact same `ZMod 5` parameters (`params2_3`, `Δ = 2`): under field-valued
decoding (`target i = if x i then 1 else 0`) and aborting `Option Bool` decoding
(`target i = some (x i)`), `shamir (Fin 4) params2_3` is selective-failure free, giving advantage
`0` against `lagrangeShiftAttack` with `Δ = 2`. -/
example :
    let x : Fin 4 → Bool := fun i => decide (i = 0)
    let dev : Fin 3 × ((Fin 4 → ZMod 5) → ZMod 5) :=
      (0, (shamir (Fin 4) params2_3).lagrangeShiftAttack params2_3 x 0 (2 : ZMod 5))
    ((shamir (Fin 4) params2_3).lagrangeDecodedModel params2_3 id
      (fun b => if b then (1 : ZMod 5) else 0) x).advantage dev 0 1 = 0 ∧
    ((shamir (Fin 4) params2_3).lagrangeDecodedModel params2_3
      IndexedScheme.lagrangeDecodeOptionBool some x).advantage dev 0 1 = 0 := by
  have ht : 0 < params2_3.threshold := by
    rw [threshold_params2_3]
    decide
  exact ⟨isSelectiveFailureFree_shamir_field params2_3 ht _ _ 0 1,
    isSelectiveFailureFree_shamir_optionBool params2_3 ht _ _ 0 1⟩

/-- The non-aborting `decide (· = 1)` totalization of `shamirCube (Fin 2) (Fin 3) params1_3` is
`1`-private against passive servers yet is NOT selective-failure free. -/
example :
    (shamirCube (Fin 2) (Fin 3) params1_3).IsTPrivate 1 ∧
      ¬ (shamirCube (Fin 2) (Fin 3) params1_3).IsSelectiveFailureFree := by
  have hdeg : Fintype.card (Fin 2) * params1_3.threshold < Fintype.card (Fin 3) := by
    rw [threshold_params1_3]
    decide
  have ht : 0 < params1_3.threshold := by
    rw [threshold_params1_3]
    decide
  exact ⟨threshold_params1_3 ▸ isTPrivate_shamirCube params1_3,
    not_isSelectiveFailureFree_shamirCube params1_3 hdeg ht⟩

/-- Single-server selective-failure advantage `1` on the non-aborting `decide (· = 1)` totalization
of `shamirCube (Fin 2) (Fin 3) params1_3` between `fun _ => 0` and `fun _ => 1` on the point
database `x i = decide (i = fun _ => 0)`. -/
example :
    let x : (Fin 2 → Fin 3) → Bool := fun i => decide (i = fun _ => 0)
    (shamirCube (Fin 2) (Fin 3) params1_3).selectiveFailureAdvantage x 0
      ((shamirCube (Fin 2) (Fin 3) params1_3).lagrangeShiftAttack params1_3 x 0 (2 : ZMod 5))
      (fun _ => 0) (fun _ => 1) = 1 := by
  have hdeg : Fintype.card (Fin 2) * params1_3.threshold < Fintype.card (Fin 3) := by
    rw [threshold_params1_3]
    decide
  exact selectiveFailureAdvantage_shamirCube_eq_one params1_3 hdeg
    (fun i => decide (i = fun _ => 0)) 0 (by decide) (by decide) (by decide)

/-- `𝔽₂`-linear projection `c + d · ω ↦ c` on `GF4`. -/
private def gf4LinearBit : GF4 → Bool
  | GF4.zero => false
  | GF4.one => true
  | GF4.omega => false
  | GF4.omegaSq => true

/-- `1`-private `2`-server Shamir parameters over `GF4` with evaluation points `![1, ω]`. -/
private def paramsGF4 : Shamir.Params GF4 (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point s := if s = 0 then GF4.one else GF4.omega
  point_injective := by
    intro s₁ s₂ h
    fin_cases s₁ <;> fin_cases s₂ <;> simp_all
  point_nonzero := by
    intro s
    fin_cases s <;> decide

/-- `GF4` Shamir PIR with the exact same queries and answers as `PIR.shamir (Fin 4) paramsGF4`,
replacing `decide (· = 1)` with the total `𝔽₂`-linear `Bool` decoder `gf4LinearBit` (no abort). -/
private noncomputable def shamirGF4Linear : Scheme (Fin 4) (Fin 2) Unit (Fin 4 → GF4) GF4 where
  query := (shamir (Fin 4) paramsGF4).query
  answer := (shamir (Fin 4) paramsGF4).answer
  reconstruct _ _ ans := gf4LinearBit (Shamir.Polynomial.reconstruct paramsGF4.point ans)

/-- Concrete `GF4` separation witnessing the `decide (· = 1)` artifact: `shamir (Fin 4) paramsGF4`
(using `decide (· = 1)`) fails `IsSelectiveFailureFree` at `Δ = GF4.omega` (advantage `1`), whereas
`shamirGF4Linear` (same queries/answers, total `𝔽₂`-linear `Bool` decoder with no abort) is
simultaneously perfectly correct, `1`-private, and `IsSelectiveFailureFree`. -/
example :
    ¬ (shamir (Fin 4) paramsGF4).IsSelectiveFailureFree ∧
      (let x : Fin 4 → Bool := fun i => decide (i = 0)
       (shamir (Fin 4) paramsGF4).selectiveFailureAdvantage x 0
         ((shamir (Fin 4) paramsGF4).lagrangeShiftAttack paramsGF4 x 0 GF4.omega) 0 1 = 1) ∧
      shamirGF4Linear.IsCorrect ∧
      shamirGF4Linear.IsTPrivate 1 ∧
      shamirGF4Linear.IsSelectiveFailureFree := by
  have hpriv1 : shamirGF4Linear.IsTPrivate 1 :=
    (IndexedScheme.isTPrivate_iff _ _).2 fun T hT i i' => by
      rw [IndexedScheme.eval_coalitionQuery, IndexedScheme.eval_coalitionQuery]
      exact (IndexedScheme.eval_coalitionQuery (shamir (Fin 4) paramsGF4) T i).symm.trans
        (((isTPrivate_shamir paramsGF4).eval_coalitionQuery_eq T hT i i').trans
          (IndexedScheme.eval_coalitionQuery (shamir (Fin 4) paramsGF4) T i'))
  have hcorr : shamirGF4Linear.IsCorrect :=
    (IndexedScheme.isCorrect_iff _).2 fun x i r q hrq => by
      change gf4LinearBit (Shamir.Polynomial.reconstruct paramsGF4.point
        (fun s => (shamir (Fin 4) paramsGF4).answer s x (q s))) = x i
      rw [reconstruct_answer_shamir paramsGF4 x i hrq]
      cases x i <;> rfl
  have hsff : shamirGF4Linear.IsSelectiveFailureFree :=
    IndexedScheme.isSelectiveFailureFree_of_lagrangeAdditiveBool
      (params := paramsGF4) gf4LinearBit rfl
      (fun a b => by cases a <;> cases b <;> rfl)
      (IndexedScheme.isTPrivate_one_iff.mp hpriv1)
      (fun _ _ _ => rfl)
      (fun x i _ _ hrq => reconstruct_answer_shamir paramsGF4 x i hrq)
  exact ⟨not_isSelectiveFailureFree_shamir paramsGF4 (by decide),
    selectiveFailureAdvantage_shamir_eq_one paramsGF4 (fun i => decide (i = 0)) 0
      (by decide) (by decide) (by decide),
    hcorr, hpriv1, hsff⟩

end CslibFrontierTests.Crypto.SelectiveFailure
