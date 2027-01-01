/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Block
public import CslibFrontier.Crypto.Protocols.PIR.CoveringCode
public import CslibFrontier.Crypto.Protocols.PIR.LinearSummation
public import CslibFrontier.Crypto.Protocols.PIR.Shamir
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import CslibFrontier.Crypto.Protocols.SelectiveFailure
import CslibFrontier.Foundations.Data.Finset.Update

/-!
# Selective failure attacks and immunity in private information retrieval

Standard multi-server private information retrieval (`PIR.Scheme`) guarantees passive query privacy
(`IndexedScheme.IsPrivate`, `IndexedScheme.IsTPrivate`): no server or unauthorized coalition learns
the queried index `i` from the queries it receives. When a malicious server `s₀ : S` actively
deviates from `P.answer s₀ x` by applying a modified answer strategy `malAns : Q → A`
(`IndexedScheme.runWithServer`), it may induce a *selective failure attack*
(`Cslib.Crypto.Protocols.SelectiveFailure`): the user's reconstructed output differs from the true
database entry `x i` with a probability that depends on `i`, leaking `i` through whether the user
experiences a reconstruction failure.

Instantiating `SelectiveFailure.Model` on `PIR.Scheme` (`IndexedScheme.selectiveFailureModel`),
this module classifies single-server query-only selective failure immunity and vulnerability across
the PIR constructions of [Chor, Goldreich, Kushilevitz and Sudan][ChorGoldreichKushilevitzSudan1998]
under the explicit non-degeneracy hypotheses required for each family (a singleton index domain
cannot yield positive advantage, a `RadiusOneCover` with no emulated neighbours reduces to
`PIR.cube`, and item 4 specifically separates the non-aborting `decide (· = 1)` indicator
totalization of `PIR.shamir` / `PIR.shamirCube` from shift-invariant field-valued, aborting
`Option Bool`, and `𝔽₂`-linear total `Bool` decoders):

1. **Immunity of Unbalanced 1-Bit XOR-Sum PIR (`IndexedScheme.HasXorReconstruct`):**
   - In any perfectly correct (`IndexedScheme.IsCorrect`), 1-private (`IndexedScheme.IsPrivate`)
     one-bit-answer scheme satisfying `IndexedScheme.HasXorReconstruct`
     (`reconstruct i r a = ∑ s, a s` over `Bool`), when a single server `s₀` deviates via
     `malAns : Q → Bool`, the failure indicator `decide (out ≠ x i)` on query draw `(r, q)` equals
     `malAns (q s₀) + P.answer s₀ x (q s₀)`, which depends only on `s₀`'s own query `q s₀`. By
     1-privacy and `SelectiveFailure.Model.isSelectiveFailureFree_of_map_eq`, the scheme is
     selective-failure free (`IndexedScheme.isSelectiveFailureFree_of_hasXorReconstruct`).
   - Consequently, the basic 2-server scheme `PIR.twoServer`, the even-set scheme
     `PIR.evenTwoServer`, the `2 ^ d`-server subcube scheme `PIR.cube`, and Proposition 5's
     answer-compressing scheme `IndexedScheme.sumChunks` are all selective-failure free
     (`isSelectiveFailureFree_twoServer`, `isSelectiveFailureFree_evenTwoServer`,
     `isSelectiveFailureFree_cube`, `IndexedScheme.IsSelectiveFailureFree.sumChunks`).

2. **Vulnerability of Matrix-Balanced `IndexedScheme.rows` PIR (CGKS Section 3.4, Corollary 3) and
   Block-Lifted PIR (`IndexedScheme.toBlock`, Proposition 4):**
   - For any perfectly correct (`P.IsCorrect`) 1-bit XOR-sum scheme (`P.HasXorReconstruct`),
     applying the matrix-balancing transformation `IndexedScheme.rows ρ` multiplies each server's
     reply by `|ρ|` so the user projects onto row `ji.1 : ρ`. A single server `s₀` flipping entry
     `j₀ : ρ` of its reply vector (`IndexedScheme.rowsFlipAttack`) causes a deterministic selective
     failure for the predicate `fun ji => decide (ji.1 = j₀)` on **every** database `x`
     (`IndexedScheme.isDeterministicAttack_rows`), achieving `selectiveFailureAdvantage = 1`
     between any `(j₀, i₀)` and `(j₁, i₁)` with `j₁ ≠ j₀`
     (`IndexedScheme.selectiveFailureAdvantage_rows_eq_one`). Assuming `[Nonempty S]`,
     `[Nonempty ι]`, and `[Nontrivial ρ]` (so a deviating server, base index, and two distinct rows
     exist), this refutes `IsSelectiveFailureFree` (`IndexedScheme.not_isSelectiveFailureFree_rows`,
     and for `[Nonempty ι]` and `[Nontrivial ρ]`, `not_isSelectiveFailureFree_twoServer_rows`,
     `not_isSelectiveFailureFree_cube_rows`).
   - Dually, for any correct 1-bit XOR-sum scheme `P`, when `P.toBlock κ` is used to retrieve a
     single bit on `ι × κ` via `IndexedScheme.toBitScheme`, flipping block coordinate `b₀ : κ` at
     server `s₀` causes a deterministic selective failure iff the target coordinate within the block
     is `b₀` (`IndexedScheme.isDeterministicAttack_toBlock_toBitScheme`), refuting
     `IsSelectiveFailureFree` whenever `[Nonempty S]`, `[Nonempty ι]`, and `[Nontrivial κ]`
     (`IndexedScheme.not_isSelectiveFailureFree_toBlock_toBitScheme`).

3. **Vulnerability of Covering-Code Subcube Emulation PIR (`RadiusOneCover.scheme`,
   CGKS Section 3.3, Theorem 1 & Corollary 2):**
   - In `K.scheme ι`, each server `s` returns its own subcube bit together with `|M| · |ι|` emulated
     neighbour bits. Whenever `K` has an actually used emulated-neighbour slot
     `K.cover w₀ = (s₀, some r₀)`, injectivity of `K.cover` ensures that `w₀` is the unique vertex
     of the `d`-cube read from direction `r₀` of server `s₀`. Flipping entry `(r₀, k₀)` of `s₀`'s
     emulated table (`RadiusOneCover.coverFlipAttack`) causes a deterministic selective failure for
     `fun i => decide (i (K.dir s₀ r₀) = k₀)` on **every** database `x`
     (`RadiusOneCover.isDeterministicAttack_scheme`), achieving advantage `1` for queries differing
     at coordinate `K.dir s₀ r₀` and refuting `IsSelectiveFailureFree` whenever `[Nontrivial ι]`
     (`RadiusOneCover.not_isSelectiveFailureFree_scheme`). Both Corollary 2 covers have such an
     emulated slot, so `cubeThree.scheme` and `cubeFour.scheme` fail `IsSelectiveFailureFree`
     whenever `[Nontrivial ι]` (`not_isSelectiveFailureFree_cubeThree`,
     `not_isSelectiveFailureFree_cubeFour`).

4. **Vulnerability of Non-Aborting Indicator-Decoded Polynomial Shamir PIR (`PIR.shamir`,
   `PIR.shamirCube`, `IndexedScheme.HasLagrangeIndicatorReconstruct`) vs. Shift-Invariant Decoders
   (motivated by [ChorGoldreichKushilevitzSudan1998] Sections 1.1 and 2.2):**
   - As defined in `PIR.Shamir` for passive PIR (where honest outputs lie in `{0, 1}`), `PIR.shamir`
     and `PIR.shamirCube` totalize `F → Bool` via the non-aborting indicator projection
     `decide (Shamir.Polynomial.reconstruct params.point ans = 1)`, silently mapping every
     out-of-range element `F \ {0, 1}` to `false`. Under this totalization, for any field offset
     `Δ : F` with `Δ ≠ 0` and `Δ ≠ 1`, a single server `s₀` adding
     `Δ * (lagrangeWeightAtZero params.point s₀)⁻¹` to its honest answer
     (`IndexedScheme.lagrangeShiftAttack`) shifts the reconstructed constant term from
     `if x i then 1 else 0` to `(if x i then 1 else 0) + Δ ≠ 1`. The user therefore always outputs
     `false`, counting `0 + Δ ∉ {0, 1}` as a "correct" reconstruction of `false` while `1 + Δ`
     fails `true` (`isDeterministicAttack_shamir`, and under
     `Fintype.card D * params.threshold < Fintype.card S`, `isDeterministicAttack_shamirCube`),
     yielding `selectiveFailureAdvantage = 1` on any non-constant database pair `x i₀ ≠ x i₁`.
     Whenever `0 < params.threshold` (which yields `|F| > |S| ≥ 2` and hence `Δ ≠ 0, 1`) and
     `[Nontrivial ι]` (plus `[Nonempty D]` and `Fintype.card D * params.threshold < Fintype.card S`
     for `PIR.shamirCube`), this refutes `IsSelectiveFailureFree` for the `decide (· = 1)`
     totalization (`not_isSelectiveFailureFree_shamir`, `not_isSelectiveFailureFree_shamirCube`).
   - **Decoder dependence and immunity boundaries:** this `Δ ∉ {0, 1}` attack is an artifact of the
     non-aborting `decide (· = 1)` junk-value projection rather than an intrinsic failure of
     Lagrange-reconstructed Shamir PIR:
     * Under **field-valued decoding** (keeping the interpolated value in `F` against target
       `if x i then 1 else 0`) or **aborting `Option Bool` decoding** (`0 ↦ some false`,
       `1 ↦ some true`, `F \ {0, 1} ↦ none`, against target `some (x i)`), `out ≠ target i` holds
       iff the additive shift `Δ(q s₀) ≠ 0`, whose distribution is independent of `i` by 1-privacy
       over **every** finite field `F`
       (`IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_field`,
       `IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_optionBool`,
       `isSelectiveFailureFree_shamir_field`, `isSelectiveFailureFree_shamir_optionBool`).
     * Over characteristic-`2` fields `𝔽_{2^r}` (such as `𝔽₄`), **total `Bool`-valued `𝔽₂`-linear
       decoding** (any additive map `π : F → Bool` with `π 0 = false`, `π 1 = true`) preserves
       perfect correctness and 1-privacy while achieving full `IsSelectiveFailureFree` with no abort
       symbol (`IndexedScheme.isSelectiveFailureFree_of_lagrangeAdditiveBool`).
     * In odd characteristic (`char F ≠ 2`), two distinct phenomena remain outside the
       `out ≠ target` shift-invariance regime: under a separate *abort-only* oracle testing
       `out = none` in `Option Bool`, shifts `Δ = ±1` are selective (since `0 + 1 = 1` and
       `1 - 1 = 0` do not abort, whereas arbitrary `Δ ∉ {0, ±1}` such as `Δ = 2` in `ZMod 5` aborts
       on both `0` and `1`), and no total `F → Bool` decoder with `0 ↦ false, 1 ↦ true` can
       satisfy `π(v + 1) = !π(v)` modulo an odd prime.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.IndexedScheme.runWithServer`: execution of a PIR scheme when server
  `s₀` applies a modified answer function `malAns : Q → A`.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.selectiveFailureModel`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.failureGame`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.failureProb`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.selectiveFailureAdvantage`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsSelectiveFailureFree`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsDeterministicAttack`: instantiation of
  `SelectiveFailure.Model` for `PIR.Scheme`.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.rowsFlipAttack`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.toBlockBitFlipAttack`,
  `Cslib.Crypto.Protocols.PIR.RadiusOneCover.coverFlipAttack`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.lagrangeShiftAttack`: explicit single-server selective
  failure attacks on `IndexedScheme.rows`, `IndexedScheme.toBlock`, `RadiusOneCover.scheme`, and
  the non-aborting `decide (· = 1)` indicator totalization of Lagrange-interpolated polynomial PIR
  (`PIR.shamir`, `PIR.shamirCube`).
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.HasLagrangeIndicatorReconstruct`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.lagrangeDecodedModel`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.lagrangeDecodeOptionBool`: indicator-decoded Lagrange
  interface and parameterized post-interpolation decoding models (`F`-valued, aborting
  `Option Bool`, and `𝔽₂`-linear total `Bool`).

## Main results

* `Cslib.Crypto.Protocols.PIR.IndexedScheme.isSelectiveFailureFree_of_hasXorReconstruct`,
  `Cslib.Crypto.Protocols.PIR.isSelectiveFailureFree_twoServer`,
  `Cslib.Crypto.Protocols.PIR.isSelectiveFailureFree_evenTwoServer`,
  `Cslib.Crypto.Protocols.PIR.isSelectiveFailureFree_cube`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.IsSelectiveFailureFree.sumChunks`: selective failure
  immunity of 1-bit XOR-sum PIR schemes.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.isDeterministicAttack_rows`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.selectiveFailureAdvantage_rows_eq_one`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.not_isSelectiveFailureFree_rows`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_twoServer_rows`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_cube_rows`: selective failure vulnerability
  of matrix-balanced `IndexedScheme.rows` PIR.
* `Cslib.Crypto.Protocols.PIR.RadiusOneCover.isDeterministicAttack_scheme`,
  `Cslib.Crypto.Protocols.PIR.RadiusOneCover.selectiveFailureAdvantage_scheme_eq_one`,
  `Cslib.Crypto.Protocols.PIR.RadiusOneCover.not_isSelectiveFailureFree_scheme`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_cubeThree`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_cubeFour`: selective failure vulnerability
  of covering-code subcube emulation PIR.
* `Cslib.Crypto.Protocols.PIR.isDeterministicAttack_shamir`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_shamir`,
  `Cslib.Crypto.Protocols.PIR.isDeterministicAttack_shamirCube`,
  `Cslib.Crypto.Protocols.PIR.not_isSelectiveFailureFree_shamirCube`: selective failure
  vulnerability of the non-aborting `decide (· = 1)` indicator totalization of `PIR.shamir` and
  `PIR.shamirCube`.
* `Cslib.Crypto.Protocols.PIR.IndexedScheme.isSelectiveFailureFree_lagrangeDecoded`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_field`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_optionBool`,
  `Cslib.Crypto.Protocols.PIR.IndexedScheme.isSelectiveFailureFree_of_lagrangeAdditiveBool`,
  `Cslib.Crypto.Protocols.PIR.isSelectiveFailureFree_shamir_field`,
  `Cslib.Crypto.Protocols.PIR.isSelectiveFailureFree_shamir_optionBool`: selective failure immunity
  of 1-private Lagrange-reconstructed PIR under field-valued, aborting `Option Bool` (against
  `out ≠ some (x i)`), and characteristic-`2` `𝔽₂`-linear total `Bool` decoding.

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, M. Sudan, *Private information
  retrieval*][ChorGoldreichKushilevitzSudan1998]
* [A. Shamir, *How to Share a Secret*][Shamir1979]
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Probability
open scoped NNReal
open Cslib.Crypto.Protocols.SecretSharing

namespace IndexedScheme

variable {ι S R Q A β : Type}

/-! ### 1. Single-server active deviation model for `PIR.Scheme` -/

section Model

variable [DecidableEq S] (P : Scheme ι S R Q A β)

/-- Execution of the PIR scheme `P` on database `x` and index `i` when server `s₀` deviates from
`P.answer s₀ x` by answering with `malAns : Q → A` while all other servers `s ≠ s₀` answer honestly.
-/
@[expose] def runWithServer (x : ι → β) (s₀ : S) (malAns : Q → A) (i : ι) : ProbComp β :=
  (fun rq =>
    P.reconstruct i rq.1
      (Function.update (fun s => P.answer s x (rq.2 s)) s₀ (malAns (rq.2 s₀)))) <$> P.query i

theorem eval_runWithServer (x : ι → β) (s₀ : S) (malAns : Q → A) (i : ι) :
    ProbComp.eval (P.runWithServer x s₀ malAns i) =
      (ProbComp.eval (P.query i)).map (fun rq =>
        P.reconstruct i rq.1
          (Function.update (fun s => P.answer s x (rq.2 s)) s₀ (malAns (rq.2 s₀)))) :=
  ProbComp.eval_map _ _

/-- When server `s₀` uses its honest answer function `P.answer s₀ x`, `runWithServer` has the same
output distribution as the honest execution `P.run x i`. -/
@[simp] theorem eval_runWithServer_answer (x : ι → β) (s₀ : S) (i : ι) :
    ProbComp.eval (P.runWithServer x s₀ (P.answer s₀ x) i) = ProbComp.eval (P.run x i) := by
  simp only [eval_runWithServer, eval_run, Function.update_eq_self]

/-- Protocol-agnostic `SelectiveFailure.Model` instantiated for single-server active deviations in
`P` on a fixed database `x : ι → β`:
* the secret is the queried index `i : ι`;
* an active deviation `(s₀, malAns) : S × (Q → A)` specifies the deviating server `s₀` and its
  modified answer function `malAns`;
* the ideal output on `i` is `x i`. -/
@[expose] def selectiveFailureModel (x : ι → β) :
    SelectiveFailure.Model ι (S × (Q → A)) β where
  target := x
  exec dev i := P.runWithServer x dev.1 dev.2 i

variable [DecidableEq β]

/-- The Boolean selective-failure experiment (`Game`) when server `s₀` answers with `malAns` on
database `x` and user query `i`. -/
@[expose] noncomputable def failureGame (x : ι → β) (s₀ : S) (malAns : Q → A) (i : ι) : Game :=
  (P.selectiveFailureModel x).failureGame (s₀, malAns) i

/-- The probability (`ℝ≥0`) that the user reconstructs an output `out ≠ x i` when server `s₀`
answers with `malAns`. -/
@[expose] noncomputable def failureProb (x : ι → β) (s₀ : S) (malAns : Q → A) (i : ι) : ℝ≥0 :=
  (P.selectiveFailureModel x).failureProb (s₀, malAns) i

/-- The selective-failure distinguishing advantage (`ℝ≥0`) between indices `i₀` and `i₁` on database
`x` when server `s₀` answers with `malAns`. -/
@[expose] noncomputable def selectiveFailureAdvantage (x : ι → β) (s₀ : S) (malAns : Q → A)
    (i₀ i₁ : ι) : ℝ≥0 :=
  (P.selectiveFailureModel x).advantage (s₀, malAns) i₀ i₁

/-- A PIR scheme `P` is *selective-failure free* if for every database `x : ι → β`, every server
`s₀ : S`, and every modified answer function `malAns : Q → A`, the selective-failure distinguishing
advantage between any two indices `i₀, i₁ : ι` is zero. -/
@[expose] def IsSelectiveFailureFree : Prop :=
  ∀ x : ι → β, (P.selectiveFailureModel x).IsSelectiveFailureFree

/-- Server `s₀`'s answer strategy `malAns` is a *deterministic selective failure attack* on database
`x` for predicate `pred : ι → Bool` if the user suffers a reconstruction failure (`out ≠ x i`) on
query `i` with probability `1` when `pred i = true` and `0` when `pred i = false`. -/
@[expose] def IsDeterministicAttack (x : ι → β) (s₀ : S) (malAns : Q → A)
    (pred : ι → Bool) : Prop :=
  (P.selectiveFailureModel x).IsDeterministicAttack (s₀, malAns) pred

theorem isSelectiveFailureFree_iff :
    P.IsSelectiveFailureFree ↔
      ∀ (x : ι → β) (s₀ : S) (malAns : Q → A) (i₀ i₁ : ι),
        P.failureGame x s₀ malAns i₀ = P.failureGame x s₀ malAns i₁ := by
  refine forall_congr' fun x => ?_
  rw [(P.selectiveFailureModel x).isSelectiveFailureFree_iff, Prod.forall]
  rfl

variable {P}

theorem IsDeterministicAttack.selectiveFailureAdvantage_eq_one {x : ι → β} {s₀ : S}
    {malAns : Q → A} {pred : ι → Bool} (h : P.IsDeterministicAttack x s₀ malAns pred)
    {i₀ i₁ : ι} (hne : pred i₀ ≠ pred i₁) :
    P.selectiveFailureAdvantage x s₀ malAns i₀ i₁ = 1 :=
  SelectiveFailure.Model.IsDeterministicAttack.advantage_eq_one h hne

theorem IsDeterministicAttack.not_isSelectiveFailureFree {x : ι → β} {s₀ : S}
    {malAns : Q → A} {pred : ι → Bool} (h : P.IsDeterministicAttack x s₀ malAns pred)
    {i₀ i₁ : ι} (hne : pred i₀ ≠ pred i₁) :
    ¬ P.IsSelectiveFailureFree := fun hfree =>
  SelectiveFailure.Model.IsDeterministicAttack.not_isSelectiveFailureFree h hne (hfree x)

end Model

/-! ### 2. Selective failure immunity of unbalanced 1-bit XOR-sum PIR -/

section XorImmunity

variable [Fintype S] [DecidableEq S] {P : Scheme ι S R Q Bool}

/-- Updating a `Bool`-valued function `f : S → Bool` at `s₀` to `b` shifts its `Finset.univ` XOR sum
by `b + f s₀`. -/
private theorem sum_update_bool (f : S → Bool) (s₀ : S) (b : Bool) :
    (∑ s : S, Function.update f s₀ b s) = (∑ s : S, f s) + (b + f s₀) := by
  rw [Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ s₀) (fun _ x => x)]
  have : b - f s₀ = b + f s₀ := by cases b <;> cases f s₀ <;> decide
  rw [this]

/-- In `Bool` (`BooleanRing`), `decide (a + δ ≠ a) = δ`. -/
private theorem decide_add_ne_self_bool (a δ : Bool) : decide (a + δ ≠ a) = δ := by
  cases a <;> cases δ <;> decide

/-- Under XOR-sum reconstruction (`HasXorReconstruct`) and `IsCorrect`, the failure game when server
`s₀` answers with `malAns` factors through `s₀`'s marginal query distribution `P.serverQuery s₀ i`
via the local answer-flip indicator `fun q₀ => malAns q₀ + P.answer s₀ x q₀`. -/
theorem failureGame_eq_map_serverQuery (hcorrect : P.IsCorrect) (hxor : P.HasXorReconstruct)
    (x : ι → Bool) (s₀ : S) (malAns : Q → Bool) (i : ι) :
    P.failureGame x s₀ malAns i =
      (ProbComp.eval (P.serverQuery s₀ i)).map (fun q₀ => malAns q₀ + P.answer s₀ x q₀) := by
  have hxor' := (P.hasXorReconstruct_iff).mp hxor
  rw [failureGame, SelectiveFailure.Model.failureGame, SelectiveFailure.Model.eval_failureRun,
    selectiveFailureModel, eval_runWithServer, eval_serverQuery, PMF.map_comp, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun rq hrq => ?_
  dsimp only [Function.comp_apply]
  rw [hxor', sum_update_bool, ← hxor' i rq.1 (fun s => P.answer s x (rq.2 s)),
    hcorrect.reconstruct_eq x i hrq, decide_add_ne_self_bool]

/-- **Immunity of 1-bit XOR-sum PIR to selective failure attacks.** Every perfectly correct,
1-private one-bit-answer scheme with XOR-sum reconstruction (`HasXorReconstruct`) is
selective-failure free: a single deviating server can flip the user's output bit only with a
probability determined by its own query marginal, which is independent of `i` by `IsPrivate`. -/
theorem isSelectiveFailureFree_of_hasXorReconstruct (hcorrect : P.IsCorrect)
    (hprivate : P.IsPrivate) (hxor : P.HasXorReconstruct) :
    P.IsSelectiveFailureFree := fun x =>
  (P.selectiveFailureModel x).isSelectiveFailureFree_of_map_eq
    (view := fun dev i => P.serverQuery dev.1 i)
    (err := fun dev q₀ => dev.2 q₀ + P.answer dev.1 x q₀)
    (fun dev i₀ i₁ => hprivate.eval_serverQuery_eq dev.1 i₀ i₁)
    (fun dev i => failureGame_eq_map_serverQuery hcorrect hxor x dev.1 dev.2 i)

/-- Proposition 5's answer-compressing transformation `IndexedScheme.sumChunks` produces a
selective-failure-free scheme from any correct, private XOR-sum scheme. -/
theorem IsSelectiveFailureFree.sumChunks (m : ℕ) {P : Scheme (Option ι) S R Q Bool}
    (hcorrect : P.IsCorrect) (hprivate : P.IsPrivate) (hxor : P.HasXorReconstruct) :
    (P.sumChunks m).IsSelectiveFailureFree :=
  isSelectiveFailureFree_of_hasXorReconstruct (hcorrect.sumChunks m hxor) (hprivate.sumChunks m)
    (hasXorReconstruct_sumChunks m P)

end XorImmunity

/-! ### 3. Selective failure attacks on `IndexedScheme.rows` and `IndexedScheme.toBlock` -/

section RowsAndBlockAttack

variable {ρ κ : Type} [Fintype S] [DecidableEq S] {P : Scheme ι S R Q Bool}

/-- Single-row bit-flip attack on `P.rows ρ`
([CGKS, Section 3.4][ChorGoldreichKushilevitzSudan1998]): server `s₀` computes its honest reply
vector `(P.rows ρ).answer s₀ x q` and flips the single entry at row `j₀ : ρ`. -/
@[expose] def rowsFlipAttack [DecidableEq ρ] (P : Scheme ι S R Q Bool) (x : ρ × ι → Bool)
    (s₀ : S) (j₀ : ρ) (q : Q) : ρ → Bool :=
  Function.update ((P.rows ρ).answer s₀ x q) j₀ (!((P.rows ρ).answer s₀ x q j₀))

/-- **Deterministic selective failure on `P.rows ρ`.** If `P` is a correct one-bit scheme with
XOR-sum reconstruction (`HasXorReconstruct`), then for **every** database `x : ρ × ι → Bool`,
server `s₀` flipping row `j₀` via `rowsFlipAttack P x s₀ j₀` causes the user's reconstruction of
`x ji` to fail with probability `1` when `ji.1 = j₀` and `0` when `ji.1 ≠ j₀`. -/
theorem isDeterministicAttack_rows [DecidableEq ρ] (hcorrect : P.IsCorrect)
    (hxor : P.HasXorReconstruct) (x : ρ × ι → Bool) (s₀ : S) (j₀ : ρ) :
    (P.rows ρ).IsDeterministicAttack x s₀ (P.rowsFlipAttack x s₀ j₀)
      (fun ji => decide (ji.1 = j₀)) := by
  have hxor' := (P.hasXorReconstruct_iff).mp hxor
  simp only [IsDeterministicAttack, SelectiveFailure.Model.isDeterministicAttack_iff,
    selectiveFailureModel, eval_runWithServer]
  rintro ⟨j, i⟩ _ hout
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hout
  rw [query_rows] at hrq
  rw [reconstruct_rows,
    funext fun s => Function.apply_update (fun _ (r : ρ → Bool) => r j) _ s₀ _ s]
  simp only [answer_rows]
  rw [hxor', sum_update_bool,
    ← hxor' i r (fun s => P.answer s (fun i' => x (j, i')) (q s)),
    hcorrect.reconstruct_eq (fun i' => x (j, i')) i hrq, decide_add_ne_self_bool]
  by_cases hj : j = j₀ <;>
    simp only [rowsFlipAttack, Function.update_apply, answer_rows, hj, ↓reduceIte,
      decide_true, decide_false] <;>
    generalize P.answer s₀ _ (q s₀) = a <;> cases a <;> decide

/-- Flipping row `j₀` in `P.rows ρ` distinguishes any query `(j₀, i₀)` in row `j₀` from any query
`(j₁, i₁)` in row `j₁ ≠ j₀` with selective-failure advantage `1`. -/
theorem selectiveFailureAdvantage_rows_eq_one [DecidableEq ρ] (hcorrect : P.IsCorrect)
    (hxor : P.HasXorReconstruct) (x : ρ × ι → Bool) (s₀ : S) {j₀ j₁ : ρ} (hj : j₀ ≠ j₁)
    (i₀ i₁ : ι) :
    (P.rows ρ).selectiveFailureAdvantage x s₀ (P.rowsFlipAttack x s₀ j₀)
      (j₀, i₀) (j₁, i₁) = 1 :=
  (isDeterministicAttack_rows hcorrect hxor x s₀ j₀).selectiveFailureAdvantage_eq_one
    (by simp [hj.symm])

/-- **Matrix-balanced `IndexedScheme.rows` PIR is not selective-failure free** whenever there is at
least one server, one column index, and two distinct rows (`[Nontrivial ρ]`). -/
theorem not_isSelectiveFailureFree_rows [Nonempty S] [Nonempty ι] [Nontrivial ρ]
    (hcorrect : P.IsCorrect) (hxor : P.HasXorReconstruct) :
    ¬ (P.rows ρ).IsSelectiveFailureFree := by
  classical
  rcases ‹Nonempty S›, ‹Nonempty ι›, exists_pair_ne ρ with ⟨⟨s₀⟩, ⟨i₀⟩, j₀, j₁, hj⟩
  exact (isDeterministicAttack_rows hcorrect hxor (fun _ => false) s₀ j₀).not_isSelectiveFailureFree
    (i₀ := (j₀, i₀)) (i₁ := (j₁, i₀)) (by simp [hj.symm])

/-- Single-coordinate bit-flip attack on `(P.toBlock κ).toBitScheme` (Proposition 4,
[CGKS, Section 4.1][ChorGoldreichKushilevitzSudan1998]): server `s₀` flips coordinate `b₀ : κ` of
its block reply. -/
@[expose] def toBlockBitFlipAttack [DecidableEq κ] (P : Scheme ι S R Q Bool) (x : ι × κ → Bool)
    (s₀ : S) (b₀ : κ) (q : Q) : κ → Bool :=
  Function.update ((P.toBlock κ).toBitScheme.answer s₀ x q) b₀
    (!((P.toBlock κ).toBitScheme.answer s₀ x q b₀))

/-- **Deterministic selective failure on `(P.toBlock κ).toBitScheme`.** Flipping block coordinate
`b₀ : κ` at server `s₀` causes the user's bit retrieval on `ib : ι × κ` to fail iff `ib.2 = b₀`. -/
theorem isDeterministicAttack_toBlock_toBitScheme [DecidableEq κ] (hcorrect : P.IsCorrect)
    (hxor : P.HasXorReconstruct) (x : ι × κ → Bool) (s₀ : S) (b₀ : κ) :
    (P.toBlock κ).toBitScheme.IsDeterministicAttack x s₀ (P.toBlockBitFlipAttack x s₀ b₀)
      (fun ib => decide (ib.2 = b₀)) := by
  have hxor' := (P.hasXorReconstruct_iff).mp hxor
  simp only [IsDeterministicAttack, SelectiveFailure.Model.isDeterministicAttack_iff,
    selectiveFailureModel, eval_runWithServer]
  rintro ⟨i, b⟩ _ hout
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hout
  rw [query_toBitScheme, query_toBlock] at hrq
  rw [reconstruct_toBitScheme, reconstruct_toBlock,
    funext fun s => Function.apply_update (fun _ (r : κ → Bool) => r b) _ s₀ _ s]
  simp only [answer_toBitScheme, answer_toBlock]
  rw [hxor', sum_update_bool,
    ← hxor' i r (fun s => P.answer s (fun i' => x (i', b)) (q s)),
    hcorrect.reconstruct_eq (fun i' => x (i', b)) i hrq, decide_add_ne_self_bool]
  by_cases hb : b = b₀ <;>
    simp only [toBlockBitFlipAttack, Function.update_apply, answer_toBitScheme, answer_toBlock, hb,
      ↓reduceIte, decide_true, decide_false] <;>
    generalize P.answer s₀ _ (q s₀) = a <;> cases a <;> decide

/-- Block-lifted bit retrieval `(P.toBlock κ).toBitScheme` is not selective-failure free whenever
`S` and `ι` are nonempty and the block coordinate type `κ` has at least two coordinates. -/
theorem not_isSelectiveFailureFree_toBlock_toBitScheme [Nonempty S] [Nonempty ι] [Nontrivial κ]
    (hcorrect : P.IsCorrect) (hxor : P.HasXorReconstruct) :
    ¬ (P.toBlock κ).toBitScheme.IsSelectiveFailureFree := by
  classical
  rcases ‹Nonempty S›, ‹Nonempty ι›, exists_pair_ne κ with ⟨⟨s₀⟩, ⟨i₀⟩, b₀, b₁, hb⟩
  exact (isDeterministicAttack_toBlock_toBitScheme hcorrect hxor (fun _ => false) s₀
    b₀).not_isSelectiveFailureFree (i₀ := (i₀, b₀)) (i₁ := (i₀, b₁)) (by simp [hb.symm])

end RowsAndBlockAttack

end IndexedScheme

/-! ### Concrete corollaries for `PIR.twoServer`, `PIR.evenTwoServer`, and `PIR.cube` -/

section BasicAndCubeCorollaries

variable {ι D ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

/-- **The basic 2-server PIR scheme (`PIR.twoServer`) is selective-failure free.** -/
theorem isSelectiveFailureFree_twoServer : (twoServer ι).IsSelectiveFailureFree :=
  IndexedScheme.isSelectiveFailureFree_of_hasXorReconstruct isCorrect_twoServer isPrivate_twoServer
    (IndexedScheme.hasXorReconstruct_twoServer ι)

/-- **The even-set 2-server PIR scheme (`PIR.evenTwoServer`) is selective-failure free.** -/
theorem isSelectiveFailureFree_evenTwoServer (h₀ : ι) :
    (evenTwoServer h₀).IsSelectiveFailureFree :=
  IndexedScheme.isSelectiveFailureFree_of_hasXorReconstruct (isCorrect_evenTwoServer h₀)
    (isPrivate_evenTwoServer h₀) ((IndexedScheme.hasXorReconstruct_iff (evenTwoServer h₀)).mpr
      fun i r a => by
        rw [(isLinearSummation_evenTwoServer h₀).reconstruct_eq i r a, Fintype.sum_bool, add_comm])

/-- **The `2 ^ d`-server subcube PIR scheme (`PIR.cube`) is selective-failure free.** -/
theorem isSelectiveFailureFree_cube : (cube D ι).IsSelectiveFailureFree :=
  IndexedScheme.isSelectiveFailureFree_of_hasXorReconstruct isCorrect_cube isPrivate_cube
    (IndexedScheme.hasXorReconstruct_cube D ι)

/-- **Matrix-balanced 2-server PIR (`(twoServer ι).rows ρ`) is vulnerable to selective failure
attacks** whenever `ι` is nonempty and `ρ` has at least two rows. -/
theorem not_isSelectiveFailureFree_twoServer_rows [Nonempty ι] [Nontrivial ρ] :
    ¬ ((twoServer ι).rows ρ).IsSelectiveFailureFree :=
  IndexedScheme.not_isSelectiveFailureFree_rows isCorrect_twoServer
    (IndexedScheme.hasXorReconstruct_twoServer ι)

/-- **Matrix-balanced `2 ^ d`-server subcube PIR (`(cube D ι).rows ρ`, CGKS Section 3.4,
Corollary 3) is vulnerable to selective failure attacks** whenever `ι` is nonempty and `ρ` has at
least two rows. -/
theorem not_isSelectiveFailureFree_cube_rows [Nonempty ι] [Nontrivial ρ] :
    ¬ ((cube D ι).rows ρ).IsSelectiveFailureFree :=
  IndexedScheme.not_isSelectiveFailureFree_rows isCorrect_cube
    (IndexedScheme.hasXorReconstruct_cube D ι)

end BasicAndCubeCorollaries

/-! ### 4. Selective failure attacks on covering-code PIR (`RadiusOneCover.scheme`) -/

namespace RadiusOneCover

variable {S D M ι : Type} [DecidableEq S] [Fintype D] [DecidableEq D] [DecidableEq M]
  [Fintype ι] [DecidableEq ι] (K : RadiusOneCover S D M)

/-- Single-entry emulated-neighbour bit-flip attack on `K.scheme ι`
([CGKS, Section 3.3][ChorGoldreichKushilevitzSudan1998]): server `s₀` computes its honest answer
`(b, f) = (K.scheme ι).answer s₀ x q` and flips entry `(r₀, k₀)` of its emulated neighbour answer
table `f : M → ι → Bool`. -/
@[expose] noncomputable def coverFlipAttack (x : (D → ι) → Bool) (s₀ : S) (r₀ : M) (k₀ : ι)
    (q : D → ι → Bool) : Bool × (M → ι → Bool) :=
  let ans := (K.scheme ι).answer s₀ x q
  (ans.1, Function.update ans.2 r₀ (Function.update (ans.2 r₀) k₀ (!(ans.2 r₀ k₀))))

/-- On every cube vertex `w ≠ w₀` where `K.cover w₀ = (s₀, some r₀)`, `K.readAnswer` on the
perturbed answer profile agrees with `K.readAnswer` on the honest answer profile. -/
private theorem readAnswer_update_coverFlipAttack_of_ne (x : (D → ι) → Bool) (s₀ : S) (r₀ : M)
    (k₀ : ι) (i : D → ι) (q : S → D → ι → Bool) {w w₀ : D → Bool}
    (hw₀ : K.cover w₀ = (s₀, some r₀)) (hne : w ≠ w₀) :
    K.readAnswer i (K.cover w)
        (Function.update (fun s => (K.scheme ι).answer s x (q s)) s₀
          (K.coverFlipAttack x s₀ r₀ k₀ (q s₀))) =
      K.readAnswer i (K.cover w) (fun s => (K.scheme ι).answer s x (q s)) := by
  have hcov_ne : K.cover w ≠ (s₀, some r₀) := fun h => hne (K.cover_injective (h.trans hw₀.symm))
  rcases hcov : K.cover w with ⟨s, _ | r⟩ <;> by_cases hs : s = s₀ <;>
    simp_all [readAnswer, coverFlipAttack]

/-- At the unique vertex `w₀` with `K.cover w₀ = (s₀, some r₀)`, `K.readAnswer` on the perturbed
answer profile equals `!(honest)` when `i (K.dir s₀ r₀) = k₀` and `honest` otherwise. -/
private theorem readAnswer_update_coverFlipAttack_self (x : (D → ι) → Bool) (s₀ : S) (r₀ : M)
    (k₀ : ι) (i : D → ι) (q : S → D → ι → Bool) {w₀ : D → Bool}
    (hw₀ : K.cover w₀ = (s₀, some r₀)) :
    K.readAnswer i (K.cover w₀)
        (Function.update (fun s => (K.scheme ι).answer s x (q s)) s₀
          (K.coverFlipAttack x s₀ r₀ k₀ (q s₀))) =
      K.readAnswer i (K.cover w₀) (fun s => (K.scheme ι).answer s x (q s)) +
        decide (i (K.dir s₀ r₀) = k₀) := by
  rw [hw₀]
  by_cases hik : i (K.dir s₀ r₀) = k₀ <;>
    simp only [readAnswer, Function.update_self, coverFlipAttack, Function.update_apply, hik,
      ↓reduceIte, decide_true, decide_false] <;>
    generalize ((K.scheme ι).answer s₀ x (q s₀)).2 r₀ _ = a <;> cases a <;> decide

/-- **Deterministic selective failure on `RadiusOneCover.scheme` (CGKS Section 3.3, Theorem 1).**
Whenever server `s₀` emulates cube vertex `w₀` along direction `r₀` (`K.cover w₀ = (s₀, some r₀)`),
flipping entry `(r₀, k₀)` via `K.coverFlipAttack x s₀ r₀ k₀` causes a reconstruction failure on
query `i : D → ι` with probability `1` if `i (K.dir s₀ r₀) = k₀` and `0` if
`i (K.dir s₀ r₀) ≠ k₀`, on **every** database `x`. -/
theorem isDeterministicAttack_scheme (x : (D → ι) → Bool) {w₀ : D → Bool} {s₀ : S} {r₀ : M}
    (hw₀ : K.cover w₀ = (s₀, some r₀)) (k₀ : ι) :
    (K.scheme ι).IsDeterministicAttack x s₀ (K.coverFlipAttack x s₀ r₀ k₀)
      (fun i => decide (i (K.dir s₀ r₀) = k₀)) := by
  simp only [IndexedScheme.IsDeterministicAttack, SelectiveFailure.Model.isDeterministicAttack_iff,
    IndexedScheme.selectiveFailureModel, IndexedScheme.eval_runWithServer]
  intro i _ hout
  obtain ⟨⟨r, q⟩, hrq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hout
  have hsum :
      (K.scheme ι).reconstruct i r
        (Function.update (fun s => (K.scheme ι).answer s x (q s)) s₀
          (K.coverFlipAttack x s₀ r₀ k₀ (q s₀))) =
        (K.scheme ι).reconstruct i r (fun s => (K.scheme ι).answer s x (q s)) +
          decide (i (K.dir s₀ r₀) = k₀) := by
    rw [K.reconstruct_scheme, K.reconstruct_scheme,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
      K.readAnswer_update_coverFlipAttack_self x s₀ r₀ k₀ i q hw₀,
      Finset.sum_congr rfl fun w hw =>
        K.readAnswer_update_coverFlipAttack_of_ne x s₀ r₀ k₀ i q hw₀ (Finset.ne_of_mem_erase hw)]
    abel
  rw [hsum, K.isCorrect_scheme.reconstruct_eq x i hrq, IndexedScheme.decide_add_ne_self_bool]

/-- Flipping entry `(r₀, k₀)` in `K.scheme ι` distinguishes any cube query `i₀` with
`i₀ (K.dir s₀ r₀) = k₀` from any `i₁` with `i₁ (K.dir s₀ r₀) ≠ k₀` with advantage `1`. -/
theorem selectiveFailureAdvantage_scheme_eq_one (x : (D → ι) → Bool) {w₀ : D → Bool} {s₀ : S}
    {r₀ : M} (hw₀ : K.cover w₀ = (s₀, some r₀)) (k₀ : ι) {i₀ i₁ : D → ι}
    (hi₀ : i₀ (K.dir s₀ r₀) = k₀) (hi₁ : i₁ (K.dir s₀ r₀) ≠ k₀) :
    (K.scheme ι).selectiveFailureAdvantage x s₀ (K.coverFlipAttack x s₀ r₀ k₀) i₀ i₁ = 1 :=
  (K.isDeterministicAttack_scheme x hw₀ k₀).selectiveFailureAdvantage_eq_one (by simp [hi₀, hi₁])

omit [DecidableEq M] in
/-- **Covering-code PIR is not selective-failure free** whenever `[Nontrivial ι]` and at least one
cube vertex `w₀` is covered via an emulated neighbour direction `K.cover w₀ = (s₀, some r₀)`. -/
theorem not_isSelectiveFailureFree_scheme [Nontrivial ι]
    {w₀ : D → Bool} {s₀ : S} {r₀ : M} (hw₀ : K.cover w₀ = (s₀, some r₀)) :
    ¬ (K.scheme ι).IsSelectiveFailureFree := by
  classical
  obtain ⟨k₀, k₁, hk⟩ := exists_pair_ne ι
  exact (K.isDeterministicAttack_scheme (fun _ => false) hw₀ k₀).not_isSelectiveFailureFree
    (i₀ := fun _ => k₀) (i₁ := fun _ => k₁) (by simp [hk.symm])

end RadiusOneCover

section CorollaryTwoVulnerability

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- **CGKS Corollary 2's 2-server `O(n ^ (1 / 3))` covering-code scheme
(`RadiusOneCover.cubeThree.scheme`) is vulnerable to selective failure attacks.** -/
theorem not_isSelectiveFailureFree_cubeThree :
    ¬ (RadiusOneCover.cubeThree.scheme ι).IsSelectiveFailureFree :=
  RadiusOneCover.cubeThree.not_isSelectiveFailureFree_scheme
    (w₀ := ![true, false, false]) (s₀ := false) (r₀ := 0) rfl

/-- **CGKS Corollary 2's 4-server `O(n ^ (1 / 4))` covering-code scheme
(`RadiusOneCover.cubeFour.scheme`) is vulnerable to selective failure attacks.** -/
theorem not_isSelectiveFailureFree_cubeFour :
    ¬ (RadiusOneCover.cubeFour.scheme ι).IsSelectiveFailureFree :=
  RadiusOneCover.cubeFour.not_isSelectiveFailureFree_scheme
    (w₀ := ![false, true, false, false]) (s₀ := (false, false)) (r₀ := 0) rfl

end CorollaryTwoVulnerability

/-! ### 5. Indicator-decoded vs. shift-invariant polynomial Shamir PIR -/

section ShamirSelectiveFailure

variable {F S ι R Q : Type} [Field F] [Fintype S] [DecidableEq S]

namespace IndexedScheme

/-- A field-valued PIR scheme `P : Scheme ι S R Q F` has *non-aborting Lagrange indicator
reconstruction* with respect to `params : Shamir.Params F S` when the user totalizes `F → Bool`
via `decide (Shamir.Polynomial.reconstruct params.point ans = 1)` (silently mapping every
out-of-range element `F \ {0, 1}` to `false`) and honest server answers interpolate at `0` to
`if x i then 1 else 0`. Both `PIR.shamir` and `PIR.shamirCube` satisfy this interface. -/
structure HasLagrangeIndicatorReconstruct (params : Shamir.Params F S) (P : Scheme ι S R Q F) :
    Prop where
  /-- The user outputs `true` iff Lagrange interpolation at `0` equals `1 : F`, silently projecting
  every out-of-range field element in `F \ {0, 1}` to `false`. -/
  reconstruct_eq : ∀ i r ans,
    P.reconstruct i r ans =
      open scoped Classical in decide (Shamir.Polynomial.reconstruct params.point ans = 1)
  /-- On every supported query draw, Lagrange interpolation at `0` of the honest answers equals `1`
  when `x i = true` and `0` when `x i = false`. -/
  reconstruct_answer_eq : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
    Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
      if x i then 1 else 0

/-- Additive constant-shift attack targeting the non-aborting `decide (· = 1)` indicator decoder of
a Lagrange-reconstructed PIR scheme: server `s₀` adds
`Δ * (lagrangeWeightAtZero params.point s₀)⁻¹` to its honest answer, shifting the interpolated
constant term at `0` by `Δ : F`. -/
@[expose] noncomputable def lagrangeShiftAttack (P : Scheme ι S R Q F) (params : Shamir.Params F S)
    (x : ι → Bool) (s₀ : S) (Δ : F) (q : Q) : F :=
  P.answer s₀ x q + Δ * (Shamir.Polynomial.lagrangeWeightAtZero params.point s₀)⁻¹

/-- Replacing server `s₀`'s honest answer by `malAns (q s₀)` shifts Lagrange interpolation at `0`
by `(malAns (q s₀) - P.answer s₀ x (q s₀)) * lagrangeWeightAtZero params.point s₀`. -/
private theorem reconstruct_update_eq_add_shift {P : Scheme ι S R Q F}
    {params : Shamir.Params F S}
    (hanswer : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
      Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
        if x i then 1 else 0)
    (x : ι → Bool) (s₀ : S) (malAns : Q → F) (i : ι) {r : R} {q : S → Q}
    (hrq : (r, q) ∈ (ProbComp.eval (P.query i)).support) :
    Shamir.Polynomial.reconstruct params.point
        (Function.update (fun s => P.answer s x (q s)) s₀ (malAns (q s₀))) =
      (if x i then 1 else 0) +
        (malAns (q s₀) - P.answer s₀ x (q s₀)) *
          Shamir.Polynomial.lagrangeWeightAtZero params.point s₀ := by
  have hupd : Function.update (fun s => P.answer s x (q s)) s₀ (malAns (q s₀)) =
      (fun s => P.answer s x (q s)) +
        Pi.single s₀ (malAns (q s₀) - P.answer s₀ x (q s₀)) :=
    funext fun s => by by_cases hs : s = s₀ <;> simp [hs]
  rw [hupd, Shamir.Polynomial.reconstruct_add, hanswer x i r q hrq,
    Shamir.Polynomial.reconstruct_single]

namespace HasLagrangeIndicatorReconstruct

variable {params : Shamir.Params F S} {P : Scheme ι S R Q F}
  (hP : P.HasLagrangeIndicatorReconstruct params)

include hP in
/-- Under `lagrangeShiftAttack P params x s₀ Δ`, Lagrange interpolation at `0` evaluates to
`(if x i then 1 else 0) + Δ` on every supported query draw. -/
theorem reconstruct_update_lagrangeShiftAttack (x : ι → Bool) (s₀ : S) (Δ : F) (i : ι)
    {r : R} {q : S → Q} (hrq : (r, q) ∈ (ProbComp.eval (P.query i)).support) :
    Shamir.Polynomial.reconstruct params.point
        (Function.update (fun s => P.answer s x (q s)) s₀
          (P.lagrangeShiftAttack params x s₀ Δ (q s₀))) =
      (if x i then 1 else 0) + Δ := by
  have hw_ne : Shamir.Polynomial.lagrangeWeightAtZero params.point s₀ ≠ 0 :=
    Shamir.Polynomial.lagrangeWeightAtZero_ne_zero params.point_injective params.point_nonzero s₀
  rw [reconstruct_update_eq_add_shift hP.reconstruct_answer_eq x s₀ _ i hrq,
    lagrangeShiftAttack, add_sub_cancel_left, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]

include hP in
/-- **Deterministic selective failure on non-aborting `decide (· = 1)` indicator-decoded Lagrange
PIR.** For any field offset `Δ : F` with `Δ ≠ 0` and `Δ ≠ 1`, `P.lagrangeShiftAttack params x s₀ Δ`
shifts `1` to `1 + Δ ≠ 1` and `0` to `Δ ≠ 1`; because `decide (· = 1)` silently projects every
element of `F \ {0, 1}` to `false`, the user always outputs `false` and suffers a reconstruction
failure **if and only if `x i = true`**. -/
theorem isDeterministicAttack (x : ι → Bool) (s₀ : S) {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) :
    P.IsDeterministicAttack x s₀ (P.lagrangeShiftAttack params x s₀ Δ) x := by
  classical
  refine (P.selectiveFailureModel x).isDeterministicAttack_of_decide_eq_one
    (fun i => P.query i)
    (fun i rq => Shamir.Polynomial.reconstruct params.point
      (Function.update (fun s => P.answer s x (rq.2 s)) s₀
        (P.lagrangeShiftAttack params x s₀ Δ (rq.2 s₀))))
    (s₀, P.lagrangeShiftAttack params x s₀ Δ)
    (fun i => congrArg (· <$> P.query i) (funext fun _ => hP.reconstruct_eq _ _ _))
    fun i ⟨r, q⟩ hrq => ?_
  rw [hP.reconstruct_update_lagrangeShiftAttack x s₀ Δ i hrq]
  cases x i <;> simp [hΔ1, hΔ0]

include hP in
/-- Under `lagrangeShiftAttack` with `Δ ≠ 0` and `Δ ≠ 1`, a single server `s₀` distinguishes any two
indices `i₀, i₁` with `x i₀ ≠ x i₁` with selective-failure advantage `1`. -/
theorem selectiveFailureAdvantage_eq_one (x : ι → Bool) (s₀ : S) {Δ : F} (hΔ0 : Δ ≠ 0)
    (hΔ1 : Δ ≠ 1) {i₀ i₁ : ι} (hx : x i₀ ≠ x i₁) :
    P.selectiveFailureAdvantage x s₀ (P.lagrangeShiftAttack params x s₀ Δ) i₀ i₁ = 1 :=
  (hP.isDeterministicAttack x s₀ hΔ0 hΔ1).selectiveFailureAdvantage_eq_one hx

omit [DecidableEq S] in
/-- Whenever `0 < params.threshold` (`t ≥ 1`), the evaluation points of `params : Shamir.Params F S`
supply at least two distinct nonzero field elements, so there exists `Δ : F` with `Δ ≠ 0` and
`Δ ≠ 1`. -/
private theorem exists_ne_zero_ne_one (params : Shamir.Params F S) (ht : 0 < params.threshold) :
    ∃ Δ : F, Δ ≠ 0 ∧ Δ ≠ 1 := by
  have : Nontrivial S :=
    Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_le_of_lt ht params.threshold_lt_card)
  obtain ⟨s₁, s₂, hs⟩ := exists_pair_ne S
  by_cases h1 : params.point s₁ = 1
  · exact ⟨params.point s₂, params.point_nonzero s₂,
      fun h2 => hs (params.point_injective (h1.trans h2.symm))⟩
  · exact ⟨params.point s₁, params.point_nonzero s₁, h1⟩

include hP in
/-- **Every threshold `t ≥ 1` non-aborting `decide (· = 1)` indicator-decoded Lagrange PIR scheme
is vulnerable to single-server selective failure attacks** on any nontrivial index type
`[Nontrivial ι]`, because `decide (· = 1)` silently projects `F \ {0, 1}` to `false`. -/
theorem not_isSelectiveFailureFree [Nontrivial ι] (ht : 0 < params.threshold) :
    ¬ P.IsSelectiveFailureFree := by
  classical
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (lt_trans ht params.threshold_lt_card)
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne ι
  obtain ⟨Δ, hΔ0, hΔ1⟩ := exists_ne_zero_ne_one params ht
  exact (hP.isDeterministicAttack (fun i => decide (i = i₀)) s₀ hΔ0
    hΔ1).not_isSelectiveFailureFree (i₀ := i₀) (i₁ := i₁) (by simp [hi.symm])

end HasLagrangeIndicatorReconstruct

/-- Selective-failure model obtained from a field-answer PIR scheme `P` by decoding the Lagrange
constant term `Shamir.Polynomial.reconstruct params.point ans : F` through `dec : F → Out`, against
ideal output `fun i => target (x i)` on database `x : ι → Bool`. -/
@[expose] noncomputable def lagrangeDecodedModel (P : Scheme ι S R Q F)
    (params : Shamir.Params F S) {Out : Type} (dec : F → Out) (target : Bool → Out)
    (x : ι → Bool) : SelectiveFailure.Model ι (S × (Q → F)) Out where
  target i := target (x i)
  exec dev i :=
    (fun rq => dec (Shamir.Polynomial.reconstruct params.point
      (Function.update (fun s => P.answer s x (rq.2 s)) dev.1 (dev.2 (rq.2 dev.1))))) <$>
      P.query i

/-- Aborting `Option Bool` decoder for field-valued Lagrange reconstruction: maps `0` to
`some false`, `1` to `some true`, and every out-of-range field element `v ∉ {0, 1}` to `none`. -/
@[expose] def lagrangeDecodeOptionBool [DecidableEq F] (v : F) : Option Bool :=
  if v = 0 then some false else if v = 1 then some true else none

/-- **Selective-failure immunity under shift-invariant Lagrange decoding.** If `P` is 1-private
(`P.IsPrivate`), its honest answers interpolate at `0` to `if x i then 1 else 0`, and the
post-interpolation decoder `dec : F → Out` has a shift-invariant failure indicator
`errShift : F → Bool` (depending only on the additive shift `Δ : F`, not on the secret bit
`b : Bool`), then `P.lagrangeDecodedModel params dec target x` is selective-failure free for every
database `x : ι → Bool`. -/
theorem isSelectiveFailureFree_lagrangeDecoded {P : Scheme ι S R Q F}
    {params : Shamir.Params F S} {Out : Type} [DecidableEq Out]
    {dec : F → Out} {target : Bool → Out} {errShift : F → Bool}
    (hpriv : P.IsPrivate)
    (hanswer : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
      Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
        if x i then 1 else 0)
    (herr : ∀ (b : Bool) (Δ : F),
      decide (dec ((if b then 1 else 0) + Δ) ≠ target b) = errShift Δ)
    (x : ι → Bool) :
    (P.lagrangeDecodedModel params dec target x).IsSelectiveFailureFree := by
  refine (P.lagrangeDecodedModel params dec target x).isSelectiveFailureFree_of_map_eq
    (view := fun dev i => P.serverQuery dev.1 i)
    (err := fun dev q₀ => errShift ((dev.2 q₀ - P.answer dev.1 x q₀) *
      Shamir.Polynomial.lagrangeWeightAtZero params.point dev.1))
    (fun dev i₀ i₁ => hpriv.eval_serverQuery_eq dev.1 i₀ i₁) fun dev i => ?_
  rw [SelectiveFailure.Model.failureGame, SelectiveFailure.Model.eval_failureRun,
    lagrangeDecodedModel, ProbComp.eval_map, eval_serverQuery, PMF.map_comp, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun rq hrq => ?_
  dsimp only [Function.comp_apply]
  rw [reconstruct_update_eq_add_shift hanswer x dev.1 dev.2 i hrq, herr (x i)]

/-- **Field-valued Lagrange decoding is selective-failure free** over every field `F`: keeping the
raw interpolated constant term in `F` against ideal target `if x i then 1 else 0` fails iff the
additive shift `Δ` is nonzero, independently of `x i`. -/
theorem isSelectiveFailureFree_lagrangeDecoded_field [DecidableEq F]
    {P : Scheme ι S R Q F} {params : Shamir.Params F S}
    (hpriv : P.IsPrivate)
    (hanswer : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
      Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
        if x i then 1 else 0)
    (x : ι → Bool) :
    (P.lagrangeDecodedModel params id (fun b => if b then (1 : F) else 0)
      x).IsSelectiveFailureFree :=
  isSelectiveFailureFree_lagrangeDecoded (errShift := fun Δ => decide (Δ ≠ 0))
    hpriv hanswer (fun b Δ => by cases b <;> simp) x

/-- **Aborting `Option Bool` Lagrange decoding is selective-failure free under `out ≠ some (x i)`**
over every field `F`: out-of-range values map to `none` instead of `false`, so `out ≠ some (x i)`
holds iff the additive shift `Δ ≠ 0`. (Under a separate *abort-only* oracle testing `out = none` in
`char F ≠ 2`, only `Δ = ±1` is selective, not arbitrary `Δ ∉ {0, 1}`.) -/
theorem isSelectiveFailureFree_lagrangeDecoded_optionBool [DecidableEq F]
    {P : Scheme ι S R Q F} {params : Shamir.Params F S}
    (hpriv : P.IsPrivate)
    (hanswer : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
      Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
        if x i then 1 else 0)
    (x : ι → Bool) :
    (P.lagrangeDecodedModel params lagrangeDecodeOptionBool some x).IsSelectiveFailureFree :=
  isSelectiveFailureFree_lagrangeDecoded (errShift := fun Δ => decide (Δ ≠ 0))
    hpriv hanswer (fun b Δ => by
      cases b
      · by_cases h0 : Δ = 0
        · simp [lagrangeDecodeOptionBool, h0]
        · by_cases h1 : Δ = 1 <;> simp [lagrangeDecodeOptionBool, h0, h1]
      · by_cases h0 : Δ = 0
        · simp [lagrangeDecodeOptionBool, h0]
        · by_cases h1 : (1 : F) + Δ = 0
          · simp [lagrangeDecodeOptionBool, h0, h1]
          · have hne1 : (1 : F) + Δ ≠ 1 := by simpa using h0
            simp [lagrangeDecodeOptionBool, h0, h1, hne1]) x

/-- **Selective-failure immunity of `𝔽₂`-linear total `Bool` Lagrange decoding** (in characteristic
`2`, e.g. over `𝔽_{2^r}`): if a 1-private scheme `P : Scheme ι S R Q F` has honest answers
interpolating at `0` to `if x i then 1 else 0` and reconstructs via an additive `Bool` map
`π : F → Bool` (`π 1 = true` and `π (a + b) = xor (π a) (π b)`, which also implies `π 0 = false`),
then `P` is `IsSelectiveFailureFree` with no abort symbol. -/
theorem isSelectiveFailureFree_of_lagrangeAdditiveBool {P : Scheme ι S R Q F}
    {params : Shamir.Params F S} (π : F → Bool)
    (hπ1 : π 1 = true)
    (hπadd : ∀ a b : F, π (a + b) = xor (π a) (π b))
    (hpriv : P.IsPrivate)
    (hrec : ∀ i r ans, P.reconstruct i r ans = π (Shamir.Polynomial.reconstruct params.point ans))
    (hanswer : ∀ x i r q, (r, q) ∈ (ProbComp.eval (P.query i)).support →
      Shamir.Polynomial.reconstruct params.point (fun s => P.answer s x (q s)) =
        if x i then 1 else 0) :
    P.IsSelectiveFailureFree := fun x => by
  have hmod : P.selectiveFailureModel x = P.lagrangeDecodedModel params π id x := by
    simp only [selectiveFailureModel, lagrangeDecodedModel, runWithServer, hrec, id_eq]
  rw [hmod]
  exact isSelectiveFailureFree_lagrangeDecoded (errShift := π) hpriv hanswer
    (fun b Δ => by cases b <;> cases h : π Δ <;> simp [hπadd, hπ1, h]) x

end IndexedScheme

variable [Fintype F] {D : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

omit [DecidableEq S] in
/-- `PIR.shamir` satisfies `IndexedScheme.HasLagrangeIndicatorReconstruct`. -/
theorem hasLagrangeIndicatorReconstruct_shamir (params : Shamir.Params F S) :
    (shamir ι params).HasLagrangeIndicatorReconstruct params where
  reconstruct_eq := reconstruct_shamir params
  reconstruct_answer_eq x i _ _ hrq := reconstruct_answer_shamir params x i hrq

omit [DecidableEq S] in
/-- `PIR.shamirCube` satisfies `IndexedScheme.HasLagrangeIndicatorReconstruct` whenever
`|D| * params.threshold < |S|`. -/
theorem hasLagrangeIndicatorReconstruct_shamirCube (params : Shamir.Params F S)
    (hdeg : Fintype.card D * params.threshold < Fintype.card S) :
    (shamirCube D ι params).HasLagrangeIndicatorReconstruct params where
  reconstruct_eq := reconstruct_shamirCube params
  reconstruct_answer_eq x i _ _ hrq := reconstruct_answer_shamirCube params hdeg x i hrq

/-- **Deterministic selective failure on the non-aborting `decide (· = 1)` totalization of
`PIR.shamir`.** Because `PIR.shamir` maps every out-of-range element `F \ {0, 1}` to `false`, for
any `Δ : F` with `Δ ≠ 0` and `Δ ≠ 1`, server `s₀`'s additive shift attack causes a reconstruction
failure on query `i` iff `x i = true`. -/
theorem isDeterministicAttack_shamir (params : Shamir.Params F S) (x : ι → Bool) (s₀ : S)
    {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) :
    (shamir ι params).IsDeterministicAttack x s₀
      ((shamir ι params).lagrangeShiftAttack params x s₀ Δ) x :=
  (hasLagrangeIndicatorReconstruct_shamir params).isDeterministicAttack x s₀ hΔ0 hΔ1

/-- Single-server selective-failure advantage `1` on the non-aborting `decide (· = 1)` totalization
of `PIR.shamir` between any `i₀, i₁` with `x i₀ ≠ x i₁`. -/
theorem selectiveFailureAdvantage_shamir_eq_one (params : Shamir.Params F S) (x : ι → Bool)
    (s₀ : S) {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) {i₀ i₁ : ι} (hx : x i₀ ≠ x i₁) :
    (shamir ι params).selectiveFailureAdvantage x s₀
      ((shamir ι params).lagrangeShiftAttack params x s₀ Δ) i₀ i₁ = 1 :=
  (hasLagrangeIndicatorReconstruct_shamir params).selectiveFailureAdvantage_eq_one x s₀ hΔ0 hΔ1 hx

/-- **The non-aborting `decide (· = 1)` totalization of `PIR.shamir` is not selective-failure
free** whenever `0 < params.threshold` (`t ≥ 1`) and `[Nontrivial ι]`, even though `PIR.shamir` is
`t`-private against passive server coalitions (`isTPrivate_shamir`). Contrast with
`isSelectiveFailureFree_shamir_field`, `isSelectiveFailureFree_shamir_optionBool`, and
`IndexedScheme.isSelectiveFailureFree_of_lagrangeAdditiveBool`. -/
theorem not_isSelectiveFailureFree_shamir [Nontrivial ι] (params : Shamir.Params F S)
    (ht : 0 < params.threshold) :
    ¬ (shamir ι params).IsSelectiveFailureFree :=
  (hasLagrangeIndicatorReconstruct_shamir params).not_isSelectiveFailureFree ht

/-- **Field-valued decoding of `PIR.shamir` is selective-failure free** over every finite field `F`
whenever `0 < params.threshold` (`t ≥ 1`), contrasting with `not_isSelectiveFailureFree_shamir` for
the non-aborting `decide (· = 1)` totalization. -/
theorem isSelectiveFailureFree_shamir_field [DecidableEq F] (params : Shamir.Params F S)
    (ht : 0 < params.threshold) (x : ι → Bool) :
    ((shamir ι params).lagrangeDecodedModel params id (fun b => if b then (1 : F) else 0)
      x).IsSelectiveFailureFree :=
  IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_field
    (IndexedScheme.isTPrivate_one_iff.mp ((isTPrivate_shamir params).mono ht))
    (fun y i _ _ hrq => reconstruct_answer_shamir params y i hrq) x

/-- **Aborting `Option Bool` decoding of `PIR.shamir` is selective-failure free under
`out ≠ some (x i)`** over every finite field `F` whenever `0 < params.threshold` (`t ≥ 1`),
contrasting with `not_isSelectiveFailureFree_shamir` for the non-aborting `decide (· = 1)`
totalization. -/
theorem isSelectiveFailureFree_shamir_optionBool [DecidableEq F] (params : Shamir.Params F S)
    (ht : 0 < params.threshold) (x : ι → Bool) :
    ((shamir ι params).lagrangeDecodedModel params IndexedScheme.lagrangeDecodeOptionBool some
      x).IsSelectiveFailureFree :=
  IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_optionBool
    (IndexedScheme.isTPrivate_one_iff.mp ((isTPrivate_shamir params).mono ht))
    (fun y i _ _ hrq => reconstruct_answer_shamir params y i hrq) x

/-- **Deterministic selective failure on the non-aborting `decide (· = 1)` totalization of
`PIR.shamirCube`.** When `|D| * params.threshold < |S|` and `Δ ≠ 0`, `Δ ≠ 1`, server `s₀`'s
additive shift attack exploits the projection of `F \ {0, 1}` to `false`, causing a reconstruction
failure on query `i` iff `x i = true`. -/
theorem isDeterministicAttack_shamirCube (params : Shamir.Params F S)
    (hdeg : Fintype.card D * params.threshold < Fintype.card S) (x : (D → ι) → Bool) (s₀ : S)
    {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) :
    (shamirCube D ι params).IsDeterministicAttack x s₀
      ((shamirCube D ι params).lagrangeShiftAttack params x s₀ Δ) x :=
  (hasLagrangeIndicatorReconstruct_shamirCube params hdeg).isDeterministicAttack x s₀ hΔ0 hΔ1

/-- Single-server selective-failure advantage `1` on the non-aborting `decide (· = 1)` totalization
of `PIR.shamirCube` between any `i₀, i₁` with `x i₀ ≠ x i₁`. -/
theorem selectiveFailureAdvantage_shamirCube_eq_one (params : Shamir.Params F S)
    (hdeg : Fintype.card D * params.threshold < Fintype.card S) (x : (D → ι) → Bool) (s₀ : S)
    {Δ : F} (hΔ0 : Δ ≠ 0) (hΔ1 : Δ ≠ 1) {i₀ i₁ : D → ι} (hx : x i₀ ≠ x i₁) :
    (shamirCube D ι params).selectiveFailureAdvantage x s₀
      ((shamirCube D ι params).lagrangeShiftAttack params x s₀ Δ) i₀ i₁ = 1 :=
  (hasLagrangeIndicatorReconstruct_shamirCube params hdeg).selectiveFailureAdvantage_eq_one x s₀
    hΔ0 hΔ1 hx

/-- **The non-aborting `decide (· = 1)` totalization of `PIR.shamirCube` is not selective-failure
free** whenever `|D| * params.threshold < |S|`, `0 < params.threshold` (`t ≥ 1`), `[Nonempty D]`,
and `[Nontrivial ι]`, even though `PIR.shamirCube` is `t`-private against passive coalitions
(`isTPrivate_shamirCube`). Contrast with
`IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_field` and
`IndexedScheme.isSelectiveFailureFree_lagrangeDecoded_optionBool`. -/
theorem not_isSelectiveFailureFree_shamirCube [Nonempty D] [Nontrivial ι]
    (params : Shamir.Params F S) (hdeg : Fintype.card D * params.threshold < Fintype.card S)
    (ht : 0 < params.threshold) :
    ¬ (shamirCube D ι params).IsSelectiveFailureFree :=
  (hasLagrangeIndicatorReconstruct_shamirCube params hdeg).not_isSelectiveFailureFree ht

end ShamirSelectiveFailure

end Cslib.Crypto.Protocols.PIR
