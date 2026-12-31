/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.Accumulator.Basic
public import CslibFrontier.Crypto.Primitives.Accumulator.VectorCommitment
import CslibFrontier.Tactic.PRHL

/-!
# Concrete Security Games, Transfers, and Separations for Accumulators and Vector Commitments

Packages dynamic/universal accumulator soundness and vector/subvector commitment and Verkle-tree
position-binding reductions from `CslibFrontier/Crypto/Primitives/Accumulator/Basic.lean` and
`CslibFrontier/Crypto/Primitives/Accumulator/VectorCommitment.lean` into `Cslib.Crypto.Game`
`SuccWithin` bounds, structural transfers, and probability-`1` sharpness separations:

* **Non-membership soundness:** `NonMemForgery`, `UniversalAccumulator.nonMemSoundnessGame`,
  `PerfectNonMemSound`, and `succProbability_nonMemSoundnessGame_le_universalSoundnessGame`.
* **Concrete `Game.SuccWithin` bounds and transfers:** universal-to-membership and
  universal-to-non-membership transfers, subvector-to-point transfers, and 2-level / homogeneous
  Verkle-tree position-binding transfers.
* **Concrete schemes:** `guoUniversalAccumulator` under `strongRSAGame`, `merkleDynamicAccumulator`
  and `merkleVC` under `collisionGameFor`, `catalanoFioreVC` under root extraction, and
  `kzgSubvectorVC` under bilateral degree-`d` `KZGSRS` trapdoor search (`kzgTrapdoorGame`).
* **Sharpness separations:** generic explicit-forger/equivocator and always-accepting refutations,
  hash collisions and known-order breaks on `guoUniversalAccumulator`, and colliding
  hashes on `merkleDynamicAccumulator` and `merkleVC`.

## Main definitions

* `Cslib.Crypto.Primitives.Accumulator.NonMemForgery`
* `Cslib.Crypto.Primitives.Accumulator.UniversalAccumulator.IsNonMemForgery`
* `Cslib.Crypto.Primitives.Accumulator.UniversalAccumulator.isNonMemForgery`
* `Cslib.Crypto.Primitives.Accumulator.UniversalAccumulator.nonMemSoundnessGame`
* `Cslib.Crypto.Primitives.Accumulator.UniversalAccumulator.PerfectNonMemSound`
* `Cslib.Crypto.Primitives.Accumulator.UniversalAccumulator.nonMemToUniversalForgery`
* `Cslib.Crypto.Primitives.Accumulator.kzgTrapdoorGame`

## Main results

* `UniversalAccumulator.succProbability_nonMemSoundnessGame_le_universalSoundnessGame`
* `UniversalAccumulator.succWithin_memSoundnessGame_of_universalSoundness`,
  `UniversalAccumulator.succWithin_nonMemSoundnessGame_of_universalSoundness`,
  `SubvectorCommitment.succWithin_positionBindingGame_of_subvectorBinding`,
  `VerkleTree.succWithin_positionBindingGame`,
  `VerkleTree.succWithin_positionBindingGame_homogeneous`
* `succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA`,
  `succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA`,
  `succWithin_guoUniversalAccumulator_memSoundness_of_strongRSA`,
  `succWithin_merkleDynamicAccumulator_memSoundness_of_collision`,
  `succWithin_merkleVC_positionBinding_of_collision`,
  `succWithin_catalanoFioreVC_positionBinding_of_rootExtraction`,
  `succWithin_kzgSubvectorVC_positionBinding_of_trapdoorSearch`
* `not_succWithin_guoUniversalAccumulator_memSoundness_of_hash_collision`,
  `not_succWithin_guoUniversalAccumulator_universalSoundness_of_knownOrder`,
  `not_succWithin_guoUniversalAccumulator_nonMemSoundness_of_knownOrder`,
  `not_succWithin_merkleDynamicAccumulator_memSoundness_of_collision`,
  `not_succWithin_merkleVC_positionBinding_of_collision`

## References

* [J. Benaloh, M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
  Signatures*][BenalohDeMare1993].
* [D. Boneh, B. Bünz, B. Fisch, *Batching Techniques for Accumulators with Applications to IOPs
  and Stateless Blockchains*][BonehBunzFisch2019].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §8.9 and §10.9.
* [J. Camenisch, A. Lysyanskaya, *Dynamic Accumulators and Application to Efficient Revocation of
  Anonymous Credentials*][CamenischLysyanskaya2002].
* [D. Catalano, D. Fiore, *Vector Commitments and Their Applications*][CatalanoFiore2013].
* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
* [J. Kuszmaul, *Verkle Trees*][Kuszmaul2019].
* [J. Li, N. Li, R. Xue, *Universal Accumulators with Efficient Nonmembership
  Proofs*][LiLiXue2007].
-/

public section

namespace Cslib.Crypto.Primitives.Accumulator

open Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Non-membership soundness game and universal transfer -/

/-- Candidate non-membership forgery `(set, element, witness)` with `element ∈ set`. -/
@[ext] structure NonMemForgery (Elem NonMemWit : Type) where
  /-- Accumulated finite set `S`. -/
  set : Finset Elem
  /-- Claimed member element `x ∈ set`. -/
  element : Elem
  /-- Forged non-membership witness `w` for `x` against `eval pp S`. -/
  witness : NonMemWit

namespace UniversalAccumulator

variable {Params Elem Acc MemWit NonMemWit : Type}
  (A : UniversalAccumulator Params Elem Acc MemWit NonMemWit)

/-- `f` is a valid non-membership forgery under `pp` iff `f.element ∈ f.set` and `verifyNonMem`
accepts. -/
@[expose] def IsNonMemForgery (pp : Params) (f : NonMemForgery Elem NonMemWit) : Prop :=
  f.element ∈ f.set ∧ A.verifyNonMem pp (A.eval pp f.set) f.element f.witness = true

instance [DecidableEq Elem] (pp : Params) (f : NonMemForgery Elem NonMemWit) :
    Decidable (A.IsNonMemForgery pp f) :=
  inferInstanceAs
    (Decidable (f.element ∈ f.set ∧ A.verifyNonMem pp (A.eval pp f.set) f.element f.witness = true))

/-- Computable Boolean check for `IsNonMemForgery`. -/
@[expose] def isNonMemForgery [DecidableEq Elem] (pp : Params)
    (f : NonMemForgery Elem NonMemWit) : Bool :=
  decide (A.IsNonMemForgery pp f)

/-- `isNonMemForgery` accepts iff `IsNonMemForgery` holds. -/
@[simp]
theorem isNonMemForgery_eq_true_iff [DecidableEq Elem] (pp : Params)
    (f : NonMemForgery Elem NonMemWit) :
    A.isNonMemForgery pp f = true ↔ A.IsNonMemForgery pp f :=
  decide_eq_true_iff

/-- **Non-membership soundness game**: draw `pp ← A.setup` and accept iff `adversary pp` outputs
a valid `NonMemForgery`. -/
@[expose] noncomputable def nonMemSoundnessGame [DecidableEq Elem]
    (adversary : Params → ProbComp (NonMemForgery Elem NonMemWit)) : Game :=
  Game.witnessSearch A.setup id A.isNonMemForgery adversary

/-- Perfect non-membership soundness on `A.setup.support`. -/
@[expose] def PerfectNonMemSound : Prop :=
  ∀ pp ∈ A.setup.support, ∀ f : NonMemForgery Elem NonMemWit, ¬ A.IsNonMemForgery pp f

/-- Perfect non-membership soundness forces zero success probability in `nonMemSoundnessGame`. -/
theorem succProbability_nonMemSoundnessGame_eq_zero [DecidableEq Elem]
    {A : UniversalAccumulator Params Elem Acc MemWit NonMemWit}
    (hsound : A.PerfectNonMemSound)
    (adversary : Params → ProbComp (NonMemForgery Elem NonMemWit)) :
    Game.succProbability (A.nonMemSoundnessGame adversary) = 0 :=
  Game.succProbability_witnessSearch_eq_zero
    (fun pp hpp f => Bool.eq_false_iff.mpr fun ht =>
      hsound pp hpp f ((A.isNonMemForgery_eq_true_iff pp f).mp ht))
    adversary

/-- Deterministic lift from a non-membership forgery `(S, x, w)` to a universal forgery
`(eval pp S, x, proveMem pp S x, w)`. -/
@[expose] def nonMemToUniversalForgery (pp : Params) (f : NonMemForgery Elem NonMemWit) :
    UniversalForgery Elem Acc MemWit NonMemWit where
  acc := A.eval pp f.set
  element := f.element
  memWitness := A.proveMem pp f.set f.element
  nonMemWitness := f.witness

/-- **Universal soundness implies non-membership soundness** under membership completeness on
`A.setup.support`. -/
theorem succProbability_nonMemSoundnessGame_le_universalSoundnessGame [DecidableEq Elem]
    (hmem : A.toDynamicAccumulator.MemCorrectOn (fun pp => pp ∈ A.setup.support) (fun _ => True))
    (adversary : Params → ProbComp (NonMemForgery Elem NonMemWit)) :
    Game.succProbability (A.nonMemSoundnessGame adversary) ≤
      Game.succProbability
        (A.universalSoundnessGame (fun pp => A.nonMemToUniversalForgery pp <$> adversary pp)) :=
  Game.succProbability_witnessSearch_le (fun pp f => A.nonMemToUniversalForgery pp f)
    (fun pp hpp f hf => by
      obtain ⟨hxmem, hnon⟩ := (A.isNonMemForgery_eq_true_iff pp f).mp hf
      exact (A.isUniversalForgery_eq_true_iff pp _).mpr
        ⟨hmem pp hpp f.set (fun _ _ => trivial) f.element hxmem, hnon⟩)
    adversary

end UniversalAccumulator

/-! ### Concrete `Game.SuccWithin` bounds and structural transfers -/

section AccumulatorAndVCConcrete

/-- Structural `Game.SuccWithin` transfer from `universalSoundnessGame` to `memSoundnessGame`
under non-membership completeness on `(A n).setup.support`. -/
theorem UniversalAccumulator.succWithin_memSoundnessGame_of_universalSoundness
    {Params Elem Acc MemWit NonMemWit : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Elem n)]
    (A : ∀ n, UniversalAccumulator (Params n) (Elem n) (Acc n) (MemWit n) (NonMemWit n))
    (hnon : ∀ n, (A n).NonMemCorrectOn (fun pp => pp ∈ (A n).setup.support) (fun _ => True))
    {Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (UniversalForgery (Elem n) (Acc n) (MemWit n) (NonMemWit n))) →
        Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (huniv : Game.SuccWithin (fun uadv n => (A n).universalSoundnessGame (uadv n)) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, Params n → ProbComp (MemForgery (Elem n) (MemWit n))) n =>
        (A n).toDynamicAccumulator.memSoundnessGame (adv n))
      (fun n r adv => Within n r fun m pp => (A m).memToUniversalForgery pp <$> adv m pp) ε :=
  fun n r adv hadv =>
    ((A n).succProbability_memSoundnessGame_le_universalSoundnessGame (hnon n) (adv n)).trans
      (huniv n r _ hadv)

/-- Structural `Game.SuccWithin` transfer from `universalSoundnessGame` to `nonMemSoundnessGame`
under membership completeness on `(A n).setup.support`. -/
theorem UniversalAccumulator.succWithin_nonMemSoundnessGame_of_universalSoundness
    {Params Elem Acc MemWit NonMemWit : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Elem n)]
    (A : ∀ n, UniversalAccumulator (Params n) (Elem n) (Acc n) (MemWit n) (NonMemWit n))
    (hmem : ∀ n, (A n).toDynamicAccumulator.MemCorrectOn
      (fun pp => pp ∈ (A n).setup.support) (fun _ => True))
    {Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (UniversalForgery (Elem n) (Acc n) (MemWit n) (NonMemWit n))) →
        Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (huniv : Game.SuccWithin (fun uadv n => (A n).universalSoundnessGame (uadv n)) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, Params n → ProbComp (NonMemForgery (Elem n) (NonMemWit n))) n =>
        (A n).nonMemSoundnessGame (adv n))
      (fun n r adv => Within n r fun m pp => (A m).nonMemToUniversalForgery pp <$> adv m pp)
      ε :=
  fun n r adv hadv =>
    ((A n).succProbability_nonMemSoundnessGame_le_universalSoundnessGame (hmem n) (adv n)).trans
      (huniv n r _ hadv)

/-- Structural `Game.SuccWithin` transfer from `subvectorBindingGame` to `positionBindingGame`
when singleton subvector verification agrees with `verify` on `(svc n).setup.support`. -/
theorem SubvectorCommitment.succWithin_positionBindingGame_of_subvectorBinding
    {Params Msg Commit Proof Hint : ℕ → Type} {q : ℕ → ℕ}
    {Resource : Type*} [∀ n, DecidableEq (Msg n)]
    (svc : ∀ n, SubvectorCommitment (Params n) (q n) (Msg n) (Commit n) (Proof n) (Hint n)
      (Proof n))
    (hsing : ∀ n, ∀ pp ∈ (svc n).setup.support, ∀ C i vals π,
      (svc n).verifySubvector pp C {i} vals π = (svc n).verify pp C i (vals i) π)
    {Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (SubvectorEquivocation (q n) (Msg n) (Commit n) (Proof n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsub : Game.SuccWithin (fun sadv n => (svc n).subvectorBindingGame (sadv n)) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, Params n → ProbComp (PositionEquivocation (q n) (Msg n) (Commit n)
        (Proof n))) n => (svc n).toVectorCommitment.positionBindingGame (adv n))
      (fun n r adv => Within n r fun m pp =>
        SubvectorCommitment.positionToSubvectorEquivocation <$> adv m pp)
      ε := by
  intro n r adv hadv
  exact ((svc n).succProbability_positionBindingGame_le_subvectorBindingGame
    (hsing n) (adv n)).trans (hsub n r _ hadv)

/-- Concrete `Game.SuccWithin` transfer for 2-level Verkle trees: additive bound from top-VC and
leaf-VC position binding. -/
theorem VerkleTree.succWithin_positionBindingGame
    {Params Msg CommitTop CommitBot ProofTop ProofBot HintTop HintBot : ℕ → Type}
    {B₁ B₂ : ℕ → ℕ} {TopRes BotRes : Type*}
    [∀ n, DecidableEq (Msg n)] [∀ n, DecidableEq (CommitBot n)]
    (vt : ∀ n, VerkleTree (Params n) (B₁ n) (B₂ n) (Msg n) (CommitTop n) (CommitBot n)
      (ProofTop n) (ProofBot n) (HintTop n) (HintBot n))
    {WithinTop : ℕ → TopRes →
      (∀ n, Params n → ProbComp (PositionEquivocation (B₁ n) (CommitBot n) (CommitTop n)
        (ProofTop n))) → Prop}
    {WithinBot : ℕ → BotRes →
      (∀ n, Params n → ProbComp (PositionEquivocation (B₂ n) (Msg n) (CommitBot n)
        (ProofBot n))) → Prop}
    {εTop : ℕ → TopRes → ℝ≥0} {εBot : ℕ → BotRes → ℝ≥0}
    (htop : Game.SuccWithin (fun adv n => (vt n).top.positionBindingGame (adv n)) WithinTop εTop)
    (hbot : Game.SuccWithin (fun adv n => (vt n).bot.positionBindingGame (adv n)) WithinBot εBot) :
    Game.SuccWithin
      (fun (adv : ∀ n, Params n → ProbComp (VerkleEquivocation (B₁ n) (B₂ n) (Msg n) (CommitTop n)
        (CommitBot n) (ProofTop n) (ProofBot n))) n => (vt n).positionBindingGame (adv n))
      (fun n (r : TopRes × BotRes) adv =>
        WithinTop n r.1 (fun m pp => VerkleTree.verkleExtractTop <$> adv m pp) ∧
          WithinBot n r.2 (fun m pp => VerkleTree.verkleExtractBot <$> adv m pp))
      (fun n r => εTop n r.1 + εBot n r.2) :=
  fun n r adv ⟨ht, hb⟩ => ((vt n).succProbability_positionBindingGame_le (adv n)).trans <|
    add_le_add (htop n r.1 _ ht) (hbot n r.2 _ hb)

/-- Tight `loss = 1` concrete `Game.SuccWithin` transfer for homogeneous 2-level Verkle trees. -/
theorem VerkleTree.succWithin_positionBindingGame_homogeneous
    {Params Commit Proof Hint : ℕ → Type} {B : ℕ → ℕ}
    {Resource : Type*} [∀ n, DecidableEq (Commit n)]
    (vc : ∀ n, VectorCommitment (Params n) (B n) (Commit n) (Commit n) (Proof n) (Hint n))
    {Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (PositionEquivocation (B n) (Commit n) (Commit n) (Proof n))) →
        Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hvc : Game.SuccWithin (fun adv n => (vc n).positionBindingGame (adv n)) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, Params n → ProbComp (VerkleEquivocation (B n) (B n) (Commit n) (Commit n)
        (Commit n) (Proof n) (Proof n))) n =>
        (VerkleTree.homogeneous (vc n)).positionBindingGame (adv n))
      (fun n r adv => Within n r fun m pp => VerkleTree.verkleExtractHomogeneous <$> adv m pp)
      ε :=
  fun n r adv hadv =>
    (VerkleTree.succProbability_positionBindingGame_le_homogeneous (vc n) (adv n)).trans
      (hvc n r _ hadv)

end AccumulatorAndVCConcrete

/-! ### Concrete scheme `Game.SuccWithin` instantiations -/

section ConcreteSchemes

/-- Concrete `Game.SuccWithin` bound for `guoUniversalAccumulator.universalSoundnessGame` under
`strongRSAGame`. -/
theorem succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsrsa : Game.SuccWithin (strongRSAGame setup) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, GUOParams → ProbComp (UniversalForgery (Elem n) ℕ ℕ GUONonMemProof)) n =>
        (guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame (adv n))
      (fun n r adv => Within n r fun m p => (fun f =>
        let rt := guoExtractRoot p (H m) f
        (rt.root, rt.exponent)) <$> adv m p)
      ε := by
  intro n r adv hadv
  exact (succProbability_guoUniversalAccumulator_le_strongRSAGame setup (H n) (fun _ => adv n)
    n).trans (by simpa only [strongRSAGame, Game.withSetup, rhl_inline] using hsrsa n r _ hadv)

/-- Concrete `Game.SuccWithin` bound for `guoUniversalAccumulator.nonMemSoundnessGame` under
`strongRSAGame`. -/
theorem succWithin_guoUniversalAccumulator_nonMemSoundness_of_strongRSA
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsrsa : Game.SuccWithin (strongRSAGame setup) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, GUOParams → ProbComp (NonMemForgery (Elem n) GUONonMemProof)) n =>
        (guoUniversalAccumulator (setup n) (H n)).nonMemSoundnessGame (adv n))
      (fun n r adv => Within n r fun m p => (fun f =>
        let rt := guoExtractRoot p (H m)
          ((guoUniversalAccumulator (setup m) (H m)).nonMemToUniversalForgery p f)
        (rt.root, rt.exponent)) <$> adv m p)
      ε := by
  intro n r adv hadv
  have hlift :
      Game.succProbability
          ((guoUniversalAccumulator (setup n) (H n)).nonMemSoundnessGame (adv n)) ≤
        Game.succProbability
          ((guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame
            (fun p =>
              (guoUniversalAccumulator (setup n) (H n)).nonMemToUniversalForgery p <$>
                adv n p)) :=
    Game.succProbability_witnessSearch_le _ (fun p _ f hf => by
      obtain ⟨hxmem, hnon⟩ :=
        ((guoUniversalAccumulator (setup n) (H n)).isNonMemForgery_eq_true_iff p f).mp hf
      obtain ⟨hN, hx1, hg, -⟩ := guoVerifyNonMem_eq_true_iff.mp hnon
      exact ((guoUniversalAccumulator (setup n) (H n)).isUniversalForgery_eq_true_iff p _).mpr
        ⟨guoVerifySubset_singleton p.modulus p.base (H n) hN hg hx1 hxmem, hnon⟩) (adv n)
  exact hlift.trans <|
    succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA setup H hsrsa n r
      (fun m p => (guoUniversalAccumulator (setup m) (H m)).nonMemToUniversalForgery p <$> adv m p)
      (by simpa only [Functor.map_map, rhl_inline] using hadv)

/-- Concrete `Game.SuccWithin` bound for `guoUniversalAccumulator.memSoundnessGame` under
`strongRSAGame` whenever `H n` is injective and prime-valued. -/
theorem succWithin_guoUniversalAccumulator_memSoundness_of_strongRSA
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    (hHinj : ∀ n, Function.Injective (H n)) (hHprime : ∀ n x, (H n x).Prime)
    {Within : ℕ → Resource → StrongRSAAdversary → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsrsa : Game.SuccWithin (strongRSAGame setup) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, GUOParams → ProbComp (MemForgery (Elem n) ℕ)) n =>
        (guoUniversalAccumulator (setup n) (H n)).toDynamicAccumulator.memSoundnessGame (adv n))
      (fun n r adv => Within n r fun m p => (fun f =>
        let rt := guoExtractRoot p (H m)
          ((guoUniversalAccumulator (setup m) (H m)).memToUniversalForgery p f)
        (rt.root, rt.exponent)) <$> adv m p)
      ε := by
  intro n r adv hadv
  have hlift :
      Game.succProbability
          ((guoUniversalAccumulator (setup n) (H n)).toDynamicAccumulator.memSoundnessGame
            (adv n)) ≤
        Game.succProbability
          ((guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame
            (fun p =>
              (guoUniversalAccumulator (setup n) (H n)).memToUniversalForgery p <$> adv n p)) :=
    Game.succProbability_witnessSearch_le _ (fun p _ f hf => by
      obtain ⟨hxS, hmem⟩ :=
        ((guoUniversalAccumulator (setup n) (H n)).toDynamicAccumulator.isMemForgery_eq_true_iff
          p f).mp hf
      obtain ⟨hN, _, hcopc, _⟩ := guoVerifySubset_eq_true_iff.mp hmem
      have hexp_pos : 0 < guoExponent (H n) f.set :=
        Finset.prod_pos fun y _ => (hHprime n y).pos
      dsimp only [guoUniversalAccumulator] at hcopc
      rw [guoCommit, powMod_of_ne_zero (by omega), Nat.Coprime,
        (Nat.mod_modEq _ _).gcd_eq] at hcopc
      have hbase : Nat.Coprime p.base p.modulus :=
        (Nat.coprime_pow_left_iff hexp_pos p.base p.modulus).mp hcopc
      exact ((guoUniversalAccumulator (setup n) (H n)).isUniversalForgery_eq_true_iff p _).mpr
        ⟨hmem, guoVerifyNonMem_guoCommit p.modulus p.base hN hbase (hHprime n f.element)
          (fun y _ => hHprime n y) fun y hy heq => hxS (hHinj n heq ▸ hy)⟩) (adv n)
  exact hlift.trans <|
    succWithin_guoUniversalAccumulator_universalSoundness_of_strongRSA setup H hsrsa n r
      (fun m p => (guoUniversalAccumulator (setup m) (H m)).memToUniversalForgery p <$> adv m p)
      (by simpa only [Functor.map_map, rhl_inline] using hadv)

/-- Concrete `Game.SuccWithin` bound for `merkleDynamicAccumulator.memSoundnessGame` from
`collisionGameFor keyDist H (fun _ _ _ => true)`. -/
theorem succWithin_merkleDynamicAccumulator_memSoundness_of_collision
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, LinearOrder (Elem n)]
    (keyDist : ℕ → PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (enc : ∀ n, Elem n ↪ List Bool)
    {Within : ℕ → Resource → CollisionFinderFor (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin (collisionGameFor keyDist H (fun _ _ _ => true)) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, List Bool → ProbComp (MemForgery (Elem n) MerkleMemWitness)) n =>
        (merkleDynamicAccumulator (keyDist n) H (enc n)).memSoundnessGame (adv n))
      (fun n r adv => Within n r fun m k => merkleExtractCollision H (enc m) k <$> adv m k)
      ε := by
  intro n r adv hadv
  refine (succProbability_merkleDynamicAccumulator_memSoundnessGame_le
    (keyDist n) H (enc n) n (adv n)).trans ?_
  simpa only [collisionGameFor, Game.withSetup, collisionExperiment, Game.witnessSearch,
    isCollisionFor_eq_isCollision, isCollision, id_eq, rhl_inline] using hCR n r _ hadv

/-- Concrete `Game.SuccWithin` position-binding bound for `merkleVC` from domain-restricted
`collisionGameFor` on `merkleHashDomain leafSpace` ([BonehShoup2023], §8.9). -/
theorem succWithin_merkleVC_positionBinding_of_collision
    {Resource : Type*}
    (keyDist : ℕ → PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (leafSpace : ℕ → List Bool → Bool) (ℓ q : ℕ → ℕ)
    (hlen : ∀ n, ∀ k ∈ (keyDist n).support, ∀ x, (H k x).length = ℓ n)
    {Within : ℕ → Resource → CollisionFinderFor (List Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hCR : Game.SuccWithin
      (collisionGameFor keyDist H (fun n _ => merkleHashDomain leafSpace (ℓ n))) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, List Bool →
          ProbComp (PositionEquivocation (q n) (List Bool) (List Bool) (List (List Bool)))) n =>
        (merkleVC (keyDist n) H (leafSpace (ℓ n)) (ℓ n) (q n)).positionBindingGame (adv n))
      (fun n r adv => Within n r fun m k => merkleVCExtractCollision H k <$> adv m k) ε := by
  intro n r adv hadv
  refine (succProbability_merkleVC_positionBindingGame_le (keyDist n) H leafSpace (ℓ n) (q n)
    (hlen n) (adv n)).trans ?_
  simpa only [collisionGameFor, Game.withSetup, collisionExperiment, Game.witnessSearch,
    isCollisionFor_eq_isCollision, isCollision, id_eq, rhl_inline] using hCR n r _ hadv

/-- Concrete `Game.SuccWithin` position-binding bound for `catalanoFioreVC` from root-extraction
search over `CFParams.Valid` setup distributions. -/
theorem succWithin_catalanoFioreVC_positionBinding_of_rootExtraction
    {G : ℕ → Type} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, CommGroup (G n)] [∀ n, DecidableEq (G n)]
    (setup : ∀ n, PMF (CFParams (G n) (q n)))
    (hvalid : ∀ n, ∀ pp ∈ (setup n).support, pp.Valid)
    {Within : ℕ → Resource →
      (∀ n, CFParams (G n) (q n) → ProbComp (CFRootWitness (G n) (q n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hroot : Game.SuccWithin
      (fun solver n => Game.witnessSearch (setup n) id
        (fun pp w => decide (w.root ^ pp.exponents w.index = pp.base)) (solver n))
      Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, CFParams (G n) (q n) → ProbComp (PositionEquivocation (q n) ℤ (G n) (G n)))
          n => (catalanoFioreVC (setup n)).positionBindingGame (adv n))
      (fun n r adv => Within n r fun m pp => catalanoFioreExtractRoot pp <$> adv m pp) ε :=
  fun n r adv hadv =>
    (succProbability_catalanoFioreVC_positionBindingGame_le (setup n) (hvalid n) (adv n)).trans
      (hroot n r _ hadv)

/-- Bilateral degree-`d n` `KZGSRS` trapdoor-extraction witness-search game: draws `τ ← τDist n`,
gives the solver the full structured reference string `KZGSRS.setup P (desc n) (d n) τ`
(`τ ^ i • g₀` and `τ ^ i • g₁` for all `i ≤ d n`), and accepts `(w.point, w.witness)` when
`τ ≠ w.point` and `w.witness = (τ - w.point)⁻¹ • P.G₀.generator (desc n)`.

Unlike unilateral `BonehBoyenSig.qsdhGame` (used for single-point KZG binding in
`CslibFrontier.Crypto.Protocols.KZG.Concrete`), which draws uniform `τ` over `setup n` and exposes
only `[τ ^ i]₀` (`i ≤ d n`) and `[τ]₁` without higher `G₁` powers `g1Pow` (checking word-encoded
`(c, σWord)` for `c = -w.point`), `kzgTrapdoorGame` exposes the full bilateral `KZGSRS` (`g1Pow`
included, strictly stronger than unilateral `d`-SDH and much stronger than `1`-SDH) and allows
arbitrary `τDist`. -/
@[expose] noncomputable def kzgTrapdoorGame (P : PairingGroupFamily) (desc : ℕ → P.G₀.Desc)
    (d : ℕ → ℕ) (τDist : ∀ n, PMF (ZMod (P.G₀.order (desc n))))
    (solver : ∀ n, KZGSRS P (desc n) (d n) → ProbComp (KZGTrapdoorWitness P (desc n)))
    (n : ℕ) : Game :=
  Game.witnessSearch (τDist n) (KZGSRS.setup P (desc n) (d n))
    (fun τ (w : KZGTrapdoorWitness P (desc n)) =>
      decide (τ ≠ w.point ∧ w.witness = (τ - w.point)⁻¹ • P.G₀.generator (desc n)))
    (solver n)

/-- Concrete `Game.SuccWithin` position-binding bound for `kzgSubvectorVC` from bilateral
degree-`d` `KZGSRS` trapdoor extraction search (`kzgTrapdoorGame`). -/
theorem succWithin_kzgSubvectorVC_positionBinding_of_trapdoorSearch
    {P : PairingGroupFamily} {desc : ℕ → P.G₀.Desc} {d q : ℕ → ℕ} {Resource : Type*}
    (τDist : ∀ n, PMF (ZMod (P.G₀.order (desc n))))
    (ω : ∀ n, Fin (q n) → ZMod (P.G₀.order (desc n)))
    {Within : ℕ → Resource →
      (∀ n, KZGSRS P (desc n) (d n) → ProbComp (KZGTrapdoorWitness P (desc n))) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (hsdh : Game.SuccWithin (kzgTrapdoorGame P desc d τDist) Within ε) :
    Game.SuccWithin
      (fun (adv : ∀ n, KZGSRS P (desc n) (d n) →
          ProbComp (PositionEquivocation (q n) (ZMod (P.G₀.order (desc n)))
            (P.G₀.Carrier (desc n)) (P.G₀.Carrier (desc n)))) n =>
        (kzgSubvectorVC P (desc n) (d n) (τDist n) (ω n)).toVectorCommitment.positionBindingGame
          (adv n))
      (fun n r adv => Within n r fun m srs => kzgVCExtractTrapdoor (ω m) <$> adv m srs) ε :=
  fun n r adv hadv =>
    (succProbability_kzgSubvectorVC_positionBindingGame_le (τDist n) (ω n) (adv n)).trans
      (hsdh n r _ hadv)

end ConcreteSchemes

/-! ### Explicit witness refutations and probability-`1` sharpness separations -/

section SharpnessSeparations

/-- Refute `Game.SuccWithin` for `memSoundnessGame` from an explicit valid membership forgery. -/
theorem not_succWithin_memSoundnessGame_of_forger {Params Elem Acc MemWit : ℕ → Type}
    {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (A : ∀ n, DynamicAccumulator (Params n) (Elem n) (Acc n) (MemWit n))
    (Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (MemForgery (Elem n) (MemWit n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (f₀ : Params n₀ → MemForgery (Elem n₀) (MemWit n₀))
    (hf : ∀ pp ∈ (A n₀).setup.support, (A n₀).IsMemForgery pp (f₀ pp))
    (adv : ∀ n, Params n → ProbComp (MemForgery (Elem n) (MemWit n)))
    (hadv : ∀ pp ∈ (A n₀).setup.support, ProbComp.eval (adv n₀ pp) = PMF.pure (f₀ pp))
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun a n => (A n).memSoundnessGame (a n)) Within ε := by
  have hg : (A n₀).memSoundnessGame (adv n₀) = PMF.pure true :=
    Game.witnessSearch_eq_pure_true f₀
      (fun pp hpp => ((A n₀).isMemForgery_eq_true_iff pp (f₀ pp)).mpr (hf pp hpp)) hadv
  exact Game.SuccWithin.not_of_lt n₀ r₀ adv hw (by simpa [hg, Game.succProbability] using hε)

/-- Refute `Game.SuccWithin` for `nonMemSoundnessGame` from an explicit valid non-membership
forgery. -/
theorem not_succWithin_nonMemSoundnessGame_of_forger
    {Params Elem Acc MemWit NonMemWit : ℕ → Type} {Resource : Type*}
    [∀ n, DecidableEq (Elem n)]
    (A : ∀ n, UniversalAccumulator (Params n) (Elem n) (Acc n) (MemWit n) (NonMemWit n))
    (Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (NonMemForgery (Elem n) (NonMemWit n))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (f₀ : Params n₀ → NonMemForgery (Elem n₀) (NonMemWit n₀))
    (hf : ∀ pp ∈ (A n₀).setup.support, (A n₀).IsNonMemForgery pp (f₀ pp))
    (adv : ∀ n, Params n → ProbComp (NonMemForgery (Elem n) (NonMemWit n)))
    (hadv : ∀ pp ∈ (A n₀).setup.support, ProbComp.eval (adv n₀ pp) = PMF.pure (f₀ pp))
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun a n => (A n).nonMemSoundnessGame (a n)) Within ε := by
  have hg : (A n₀).nonMemSoundnessGame (adv n₀) = PMF.pure true :=
    Game.witnessSearch_eq_pure_true f₀
      (fun pp hpp => ((A n₀).isNonMemForgery_eq_true_iff pp (f₀ pp)).mpr (hf pp hpp)) hadv
  exact Game.SuccWithin.not_of_lt n₀ r₀ adv hw (by simpa [hg, Game.succProbability] using hε)

/-- Refute `Game.SuccWithin` for `universalSoundnessGame` from an explicit valid universal
forgery. -/
theorem not_succWithin_universalSoundnessGame_of_forger
    {Params Elem Acc MemWit NonMemWit : ℕ → Type} {Resource : Type*}
    (A : ∀ n, UniversalAccumulator (Params n) (Elem n) (Acc n) (MemWit n) (NonMemWit n))
    (Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (UniversalForgery (Elem n) (Acc n) (MemWit n) (NonMemWit n))) →
        Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (f₀ : Params n₀ → UniversalForgery (Elem n₀) (Acc n₀) (MemWit n₀) (NonMemWit n₀))
    (hf : ∀ pp ∈ (A n₀).setup.support, (A n₀).IsUniversalForgery pp (f₀ pp))
    (adv : ∀ n, Params n →
      ProbComp (UniversalForgery (Elem n) (Acc n) (MemWit n) (NonMemWit n)))
    (hadv : ∀ pp ∈ (A n₀).setup.support, ProbComp.eval (adv n₀ pp) = PMF.pure (f₀ pp))
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun a n => (A n).universalSoundnessGame (a n)) Within ε := by
  have hg : (A n₀).universalSoundnessGame (adv n₀) = PMF.pure true :=
    Game.witnessSearch_eq_pure_true f₀
      (fun pp hpp => ((A n₀).isUniversalForgery_eq_true_iff pp (f₀ pp)).mpr (hf pp hpp)) hadv
  exact Game.SuccWithin.not_of_lt n₀ r₀ adv hw (by simpa [hg, Game.succProbability] using hε)

/-- Refute `Game.SuccWithin` for `positionBindingGame` from an explicit position equivocation. -/
theorem not_succWithin_positionBindingGame_of_equivocator
    {Params Msg Commit Proof Hint : ℕ → Type} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, DecidableEq (Msg n)]
    (vc : ∀ n, VectorCommitment (Params n) (q n) (Msg n) (Commit n) (Proof n) (Hint n))
    (Within : ℕ → Resource →
      (∀ n, Params n → ProbComp (PositionEquivocation (q n) (Msg n) (Commit n) (Proof n))) →
        Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (eqv₀ : Params n₀ → PositionEquivocation (q n₀) (Msg n₀) (Commit n₀) (Proof n₀))
    (heqv : ∀ pp ∈ (vc n₀).setup.support, (vc n₀).IsPositionEquivocation pp (eqv₀ pp))
    (adv : ∀ n, Params n → ProbComp (PositionEquivocation (q n) (Msg n) (Commit n) (Proof n)))
    (hadv : ∀ pp ∈ (vc n₀).setup.support, ProbComp.eval (adv n₀ pp) = PMF.pure (eqv₀ pp))
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin (fun a n => (vc n).positionBindingGame (a n)) Within ε := by
  have hg : (vc n₀).positionBindingGame (adv n₀) = PMF.pure true :=
    Game.witnessSearch_eq_pure_true eqv₀
      (fun pp hpp => ((vc n₀).isPositionEquivocation_eq_true_iff pp (eqv₀ pp)).mpr (heqv pp hpp))
      hadv
  exact Game.SuccWithin.not_of_lt n₀ r₀ adv hw (by simpa [hg, Game.succProbability] using hε)

/-- **Sharpness of injectivity of `H` in `guoUniversalAccumulator`**: a hash collision
`H n₀ x₀ = H n₀ x₁` (`x₀ ≠ x₁`, `1 < H n₀ x₁`) on valid GUO parameters (`1 < p.modulus` and
`Nat.Coprime p.base p.modulus`) yields `MemForgery` `⟨{x₀}, x₁, p.base % p.modulus⟩` winning
`memSoundnessGame` with probability `1`. -/
theorem not_succWithin_guoUniversalAccumulator_memSoundness_of_hash_collision
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    (Within : ℕ → Resource →
      (∀ n, GUOParams → ProbComp (MemForgery (Elem n) ℕ)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} {x₀ x₁ : Elem n₀}
    (hne : x₀ ≠ x₁) (hcol : H n₀ x₀ = H n₀ x₁) (hH : 1 < H n₀ x₁)
    (hvalid : ∀ p ∈ (setup n₀).support, 1 < p.modulus ∧ Nat.Coprime p.base p.modulus)
    (adv : ∀ n, GUOParams → ProbComp (MemForgery (Elem n) ℕ))
    (hadv : ∀ p ∈ (setup n₀).support,
      ProbComp.eval (adv n₀ p) = PMF.pure ⟨{x₀}, x₁, p.base % p.modulus⟩)
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
        (fun a n =>
          (guoUniversalAccumulator (setup n) (H n)).toDynamicAccumulator.memSoundnessGame (a n))
        Within ε := by
  refine not_succWithin_memSoundnessGame_of_forger
    (fun n => (guoUniversalAccumulator (setup n) (H n)).toDynamicAccumulator) Within ε
    (fun p => ⟨{x₀}, x₁, p.base % p.modulus⟩) (fun p hp => ?_) adv hadv hw hε
  obtain ⟨hNp, hcop⟩ := hvalid p hp
  have hN0 : 0 < p.modulus := by omega
  refine ⟨Finset.notMem_singleton.mpr hne.symm, ?_⟩
  rw [guoUniversalAccumulator, guoVerifySubset_eq_true_iff]
  refine ⟨hNp, hH, coprime_powMod hcop _, Nat.mod_lt _ hN0, ?_⟩
  simp [guoCommit, guoExponent, hcol, powMod_of_ne_zero hN0.ne', Nat.pow_mod]

/-- **Known-order sharpness on `guoUniversalAccumulator.universalSoundnessGame`**: an order
multiple `u p` coprime to `H n₀ x₀` (`1 < H n₀ x₀`) gives an explicit forgery winning with
probability `1`. -/
theorem not_succWithin_guoUniversalAccumulator_universalSoundness_of_knownOrder
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    (Within : ℕ → Resource →
      (∀ n, GUOParams → ProbComp (UniversalForgery (Elem n) ℕ ℕ GUONonMemProof)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (x₀ : Elem n₀) (u : GUOParams → ℕ) (hH : 1 < H n₀ x₀)
    (hord : ∀ p ∈ (setup n₀).support,
      1 < p.modulus ∧ p.base ^ u p ≡ 1 [MOD p.modulus] ∧ Nat.Coprime (H n₀ x₀) (u p))
    (adv : ∀ n, GUOParams → ProbComp (UniversalForgery (Elem n) ℕ ℕ GUONonMemProof))
    (hadv : ∀ p ∈ (setup n₀).support,
      ProbComp.eval (adv n₀ p) =
        PMF.pure ⟨1, x₀, 1, ⟨knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base, 0⟩⟩)
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
        (fun a n => (guoUniversalAccumulator (setup n) (H n)).universalSoundnessGame (a n))
        Within ε := by
  refine not_succWithin_universalSoundnessGame_of_forger
    (fun n => guoUniversalAccumulator (setup n) (H n)) Within ε
    (fun p => ⟨1, x₀, 1, ⟨knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base, 0⟩⟩)
    (fun p hp => ?_) adv hadv hw hε
  obtain ⟨hNp, hg, hcop⟩ := hord p hp
  have hu : 0 < u p := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hcop
    omega
  have hN0 : 0 < p.modulus := by omega
  have hbase : Nat.Coprime p.base p.modulus :=
    (Nat.coprime_pow_left_iff hu p.base p.modulus).mp <| by
      rw [Nat.Coprime, hg.gcd_eq, Nat.gcd_one_left]
  have hmod1 : 1 % p.modulus = 1 := Nat.mod_eq_of_lt hNp
  have hpow := powMod_knownOrderRoot hu hg hcop
  have hroot_lt : knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base < p.modulus := by
    rw [knownOrderRoot, powMod_of_ne_zero hN0.ne']
    exact Nat.mod_lt _ hN0
  refine ⟨?_, ?_⟩
  · rw [guoUniversalAccumulator, guoVerifySubset_eq_true_iff]
    exact ⟨hNp, hH, Nat.coprime_one_left _, hNp, by simp [powMod_of_ne_zero hN0.ne', hmod1]⟩
  · rw [guoUniversalAccumulator, guoVerifyNonMem_eq_true_iff]
    exact ⟨hNp, hH, hbase, Nat.coprime_one_left _, hNp, hroot_lt, by
      simp [hpow, powMod_of_ne_zero hN0.ne', hmod1]⟩

/-- **Known-order sharpness on `guoUniversalAccumulator.nonMemSoundnessGame`**: given a known order
multiple `u p` coprime to `H n₀ x₀` (`1 < H n₀ x₀`, `p.base ^ u p ≡ 1 [MOD p.modulus]`, and
`1 < p.modulus`), forging a non-membership proof for `x₀ ∈ {x₀}` breaks
`nonMemSoundnessGame` with probability `1`. -/
theorem not_succWithin_guoUniversalAccumulator_nonMemSoundness_of_knownOrder
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, DecidableEq (Elem n)]
    (setup : ℕ → PMF GUOParams) (H : ∀ n, Elem n → ℕ)
    (Within : ℕ → Resource →
      (∀ n, GUOParams → ProbComp (NonMemForgery (Elem n) GUONonMemProof)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource}
    (x₀ : Elem n₀) (u : GUOParams → ℕ) (hH : 1 < H n₀ x₀)
    (hord : ∀ p ∈ (setup n₀).support,
      1 < p.modulus ∧ p.base ^ u p ≡ 1 [MOD p.modulus] ∧ Nat.Coprime (H n₀ x₀) (u p))
    (adv : ∀ n, GUOParams → ProbComp (NonMemForgery (Elem n) GUONonMemProof))
    (hadv : ∀ p ∈ (setup n₀).support,
      ProbComp.eval (adv n₀ p) =
        PMF.pure ⟨{x₀}, x₀, ⟨knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base, 0⟩⟩)
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
        (fun a n => (guoUniversalAccumulator (setup n) (H n)).nonMemSoundnessGame (a n))
        Within ε := by
  refine not_succWithin_nonMemSoundnessGame_of_forger
    (fun n => guoUniversalAccumulator (setup n) (H n)) Within ε
    (fun p => ⟨{x₀}, x₀, ⟨knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base, 0⟩⟩)
    (fun p hp => ?_) adv hadv hw hε
  obtain ⟨hNp, hg, hcop⟩ := hord p hp
  have hu : 0 < u p := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at hcop
    omega
  have hN0 : 0 < p.modulus := by omega
  have hbase : Nat.Coprime p.base p.modulus :=
    (Nat.coprime_pow_left_iff hu p.base p.modulus).mp <| by
      rw [Nat.Coprime, hg.gcd_eq, Nat.gcd_one_left]
  have hpow := powMod_knownOrderRoot hu hg hcop
  have hunit : Nat.Coprime (guoCommit p.modulus p.base (H n₀) {x₀}) p.modulus :=
    coprime_powMod hbase _
  have hc_lt : guoCommit p.modulus p.base (H n₀) {x₀} < p.modulus := by
    rw [guoCommit, powMod_of_ne_zero hN0.ne']
    exact Nat.mod_lt _ hN0
  have hroot_lt : knownOrderRoot p.modulus (u p) (H n₀ x₀) p.base < p.modulus := by
    rw [knownOrderRoot, powMod_of_ne_zero hN0.ne']
    exact Nat.mod_lt _ hN0
  refine ⟨Finset.mem_singleton_self x₀, ?_⟩
  rw [guoUniversalAccumulator, guoVerifyNonMem_eq_true_iff]
  exact ⟨hNp, hH, hbase, hunit, hc_lt, hroot_lt, by
    simp [hpow, powMod_of_ne_zero hN0.ne', Nat.mod_eq_of_lt hNp]⟩

/-- **Colliding-hash sharpness on `merkleDynamicAccumulator`**: whenever distinct elements
`x₀ ≠ x₁` collide under `H k ∘ merkleTaggedLeaf (enc n₀)` across `(keyDist n₀).support`,
`⟨{x₀}, x₁, ⟨0, []⟩⟩` breaks `memSoundnessGame` with probability `1`. -/
theorem not_succWithin_merkleDynamicAccumulator_memSoundness_of_collision
    {Elem : ℕ → Type} {Resource : Type*} [∀ n, LinearOrder (Elem n)]
    (keyDist : ℕ → PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (enc : ∀ n, Elem n ↪ List Bool)
    (Within : ℕ → Resource →
      (∀ n, List Bool → ProbComp (MemForgery (Elem n) MerkleMemWitness)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} {x₀ x₁ : Elem n₀}
    (hne : x₀ ≠ x₁)
    (hcol : ∀ k ∈ (keyDist n₀).support,
      H k (merkleTaggedLeaf (enc n₀) x₀) = H k (merkleTaggedLeaf (enc n₀) x₁))
    (adv : ∀ n, List Bool → ProbComp (MemForgery (Elem n) MerkleMemWitness))
    (hadv : ∀ k ∈ (keyDist n₀).support,
      ProbComp.eval (adv n₀ k) = PMF.pure ⟨{x₀}, x₁, ⟨0, []⟩⟩)
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
        (fun a n => (merkleDynamicAccumulator (keyDist n) H (enc n)).memSoundnessGame (a n))
        Within ε := by
  refine not_succWithin_memSoundnessGame_of_forger
    (fun n => merkleDynamicAccumulator (keyDist n) H (enc n)) Within ε
    (fun _ => ⟨{x₀}, x₁, ⟨0, []⟩⟩) (fun k hk => ?_) adv hadv hw hε
  refine ⟨Finset.notMem_singleton.mpr hne.symm, ?_⟩
  have hleaves : merkleSortedLeaves (enc n₀) {x₀} = [merkleTaggedLeaf (enc n₀) x₀] := by
    simp [merkleSortedLeaves]
  simp only [merkleDynamicAccumulator, hleaves, List.length_singleton, Nat.clog_one_right,
    pow_zero, Nat.zero_lt_one, List.length_nil, true_and, decide_eq_true_eq]
  have hroot : merkleRoot H k [merkleTaggedLeaf (enc n₀) x₀] =
      H k (merkleTaggedLeaf (enc n₀) x₀) := by
    simp [merkleRoot, merkleLevel, merkleLeafLevel]
  have hpath : merkleRootOfPath H k (merkleTaggedLeaf (enc n₀) x₁) 0 [] =
      H k (merkleTaggedLeaf (enc n₀) x₁) := rfl
  rw [hroot, hpath, hcol k hk]

/-- **Colliding-hash sharpness on `merkleVC`**: at length `q n₀ = 1`, whenever valid leaves
`m₀ ≠ m₁` collide under `H k` with `ℓ n₀`-bit digest across `(keyDist n₀).support`, opening
`H k m₀` at `0` to both `m₀` and `m₁` breaks `positionBindingGame` with probability `1`. -/
theorem not_succWithin_merkleVC_positionBinding_of_collision {Resource : Type*}
    (keyDist : ℕ → PMF (List Bool)) (H : List Bool → List Bool → List Bool)
    (leafValid : ℕ → List Bool → Bool) (ℓ q : ℕ → ℕ)
    (Within : ℕ → Resource →
      (∀ n, List Bool → ProbComp (PositionEquivocation (q n) (List Bool) (List Bool)
        (List (List Bool)))) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n₀ : ℕ} {r₀ : Resource} (hq : q n₀ = 1)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁)
    (hleaf₀ : leafValid n₀ m₀ = true) (hleaf₁ : leafValid n₀ m₁ = true)
    (hlen : ∀ k ∈ (keyDist n₀).support, (H k m₀).length = ℓ n₀)
    (hcol : ∀ k ∈ (keyDist n₀).support, H k m₀ = H k m₁)
    (adv : ∀ n, List Bool → ProbComp (PositionEquivocation (q n) (List Bool) (List Bool)
      (List (List Bool))))
    (hadv : ∀ k ∈ (keyDist n₀).support,
      ProbComp.eval (adv n₀ k) = PMF.pure ⟨H k m₀, ⟨0, by omega⟩, m₀, m₁, [], []⟩)
    (hw : Within n₀ r₀ adv) (hε : ε n₀ r₀ < 1) :
    ¬ Game.SuccWithin
        (fun a n => (merkleVC (keyDist n) H (leafValid n) (ℓ n) (q n)).positionBindingGame (a n))
        Within ε := by
  refine not_succWithin_positionBindingGame_of_equivocator
    (fun n => merkleVC (keyDist n) H (leafValid n) (ℓ n) (q n)) Within ε
    (fun k => ⟨H k m₀, ⟨0, by omega⟩, m₀, m₁, [], []⟩) (fun k hk => ?_) adv hadv hw hε
  have hclog : Nat.clog 2 (q n₀) = 0 := by
    rw [hq, Nat.clog_one_right]
  have hm₀ : merkleRootOfPath H k m₀ 0 [] = H k m₀ := rfl
  have hm₁ : merkleRootOfPath H k m₁ 0 [] = H k m₁ := rfl
  refine ⟨hm, ?_, ?_⟩
  · simp [merkleVC, merkleVerify, hleaf₀, hlen k hk, hclog, hm₀]
  · simp [merkleVC, merkleVerify, hleaf₁, hclog, hm₁, ← hcol k hk, hlen k hk]

end SharpnessSeparations

end Cslib.Crypto.Primitives.Accumulator
