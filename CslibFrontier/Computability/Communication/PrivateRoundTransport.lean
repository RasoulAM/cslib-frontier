/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.DirectSumInfo
public import CslibFrontier.Computability.Communication.Protocol.PrivateMessageTree
import CslibFrontier.Computability.Communication.Protocol.RoundLaw

/-!
# From finite private seeds to local message distributions

A finite-private protocol can group consecutive bits of one speaker into a message, then sample
each message with the sender's posterior seed law. The resulting finite message tree alternates
speakers and has the same joint law of sent bits and output. Recording the bits instead of the
native leaf number leaves the internal information cost unchanged.

This is a fixed-public-choice step toward the message-tree model of Braverman and Rao,
arXiv:1106.3595v1, §3.2 and Definitions 3.9–3.10. It does not transport the public coin or
turn an arbitrary reached-bit bound into a finite schedule.
-/

public section

namespace Cslib.Communication

universe u v w

private def PrivateMessageTree.swap {X Y Z : Type*} :
    PrivateMessageTree X Y Z → PrivateMessageTree Y X Z
  | .output z => .output z
  | .alice code hf send next => .bob code hf send fun i => (next i).swap
  | .bob code hf send next => .alice code hf send fun i => (next i).swap

private theorem PrivateMessageTree.runLaw_swap {X Y Z : Type*}
    (p : PrivateMessageTree X Y Z) (x : X) (y : Y) :
    p.swap.runLaw y x = p.runLaw x y := by
  induction p with
  | output => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih => simp only [swap, runLaw, ih]

private theorem PrivateMessageTree.hasAlternatingTurns_swap {X Y Z : Type*}
    (p : PrivateMessageTree X Y Z) (aliceFirst : Bool) (k : ℕ) :
    p.swap.HasAlternatingTurns aliceFirst k ↔ p.HasAlternatingTurns (!aliceFirst) k := by
  induction p generalizing aliceFirst k with
  | output => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih =>
    cases aliceFirst <;> cases k <;>
      simp only [swap, HasAlternatingTurns, Bool.not_false, Bool.not_true, ih]

private theorem PrivateMessageTree.comm_swap {X Y Z : Type*} (p : PrivateMessageTree X Y Z) :
    p.swap.comm = p.comm := by
  induction p with
  | output => rfl
  | alice _ _ _ _ ih | bob _ _ _ _ ih => simp only [swap, comm, ih]

namespace AlternatingProtocol

open Cslib.Probability.PMF

private def roundBitProtocol {U V : Type*} : BitTree U V → Protocol U Unit V
  | .leaf a => .output a
  | .branch bit p₀ p₁ => .alice bit (roundBitProtocol p₀) (roundBitProtocol p₁)

private theorem roundBitProtocol_run {U V : Type*} (p : BitTree U V) (x : U) :
    (roundBitProtocol p).run x () = p.eval x := by
  induction p with
  | leaf => rfl
  | branch _ _ _ ih₀ ih₁ =>
    simp only [roundBitProtocol, Protocol.run_alice, BitTree.eval, ih₀, ih₁]

private theorem roundBitProtocol_sentBits {U V : Type*} (p : BitTree U V) (x : U) :
    (roundBitProtocol p).sentBits x () = p.sentBits x := by
  induction p with
  | leaf => rfl
  | branch _ _ _ ih₀ ih₁ =>
    simp only [roundBitProtocol, Protocol.sentBits_alice, BitTree.sentBits, ih₀, ih₁]

private theorem roundBitProtocol_hasLeaf {U V : Type*} (p : BitTree U V)
    (i : Fin (roundBitProtocol p).leafCount) :
    p.HasLeaf ((roundBitProtocol p).leafWord i).length ((roundBitProtocol p).leafOutput i) := by
  induction p with
  | leaf a => exact .leaf a
  | branch bit _ _ ih₀ ih₁ =>
    induction i using Fin.addCases with
    | left i =>
      simpa only [roundBitProtocol, Protocol.leafWord, Fin.append_left, List.length_cons,
        Protocol.leafOutput_alice_castAdd] using BitTree.HasLeaf.left bit (ih₀ i)
    | right i =>
      simpa only [roundBitProtocol, Protocol.leafWord, Fin.append_right, List.length_cons,
        Protocol.leafOutput_alice_natAdd] using BitTree.HasLeaf.right bit (ih₁ i)

private theorem all_of_hasLeaf {U V : Type*} {p : BitTree U V} {d : ℕ} {a : V} {P : V → Prop}
    (h : p.HasLeaf d a) : p.All P → P a := by
  induction h with
  | leaf => exact id
  | left _ _ ih => exact fun h => ih h.1
  | right _ _ ih => exact fun h => ih h.2

private def messageIndex {U V : Type*} (q : Protocol U Unit V) :
    Fin (q.leafCount - 1 + 1) ≃ Fin q.leafCount :=
  finCongr (Nat.sub_add_cancel q.leafCount_pos)

private def messageCode {U V : Type*} (q : Protocol U Unit V) :
    Fin (q.leafCount - 1 + 1) ↪ List Bool :=
  (messageIndex q).toEmbedding.trans ⟨q.leafWord, q.leafWord_injective⟩

private theorem messageCode_prefixFree {U V : Type*} (q : Protocol U Unit V) :
    InformationTheory.IsPrefixFree (Set.range (messageCode q)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  exact congrArg q.leafWord ((q.leafWord_prefix_iff _ _).mp h)

private noncomputable def sampleRoundsTree :
    ∀ {X Y : Type u} {A B : Type v} {Z : Type w} {k : ℕ},
      (p : AlternatingProtocol (X × A) (Y × B) Z k) → p.ConstantOutputs →
      (X → PMF A) → (Y → PMF B) → PrivateMessageTree X Y Z
  | _, _, _, _, _, 0, _, h, _, _ => .output (Classical.choose h)
  | _, _, _, _, _, _ + 1, p, h, ρA, ρB =>
    let q := roundBitProtocol p
    let code := messageCode q
    .alice code (messageCode_prefixFree q)
      (fun x => (ρA x).map fun a => (messageIndex q).symm (q.leaf (x, a) ()))
      (fun i =>
        let j := messageIndex q i
        let posterior := fun x =>
          conditionalSnd ((ρA x).map fun a => (BitTree.sentBits p (x, a), a)) (code i)
        (sampleRoundsTree (q.leafOutput j) (all_of_hasLeaf (roundBitProtocol_hasLeaf p j) h)
          ρB posterior).swap)

private theorem sampleRoundsTree_runLaw {X Y : Type u} {A B : Type v} {Z : Type w} {k : ℕ}
    (p : AlternatingProtocol (X × A) (Y × B) Z k) (h : p.ConstantOutputs)
    (ρA : X → PMF A) (ρB : Y → PMF B) (x : X) (y : Y) :
    (sampleRoundsTree p h ρA ρB).runLaw x y = p.sampleRounds (ρA x) (ρB y) x y := by
  induction k generalizing X Y A B with
  | zero =>
    rw [sampleRoundsTree, PrivateMessageTree.runLaw, sampleRounds]
    refine (PMF.map_const (ρA x) ([], Classical.choose h)).symm.trans ?_
    exact congrArg (ρA x).map (funext fun a =>
      congrArg (fun z => ([], z)) (congrFun (Classical.choose_spec h) (x, a)).symm)
  | succ k ih =>
    rw [sampleRoundsTree, PrivateMessageTree.runLaw, sampleRounds, PMF.bind_map, PMF.bind_map]
    refine congrArg (ρA x).bind (funext fun a => ?_)
    have hword :
        (roundBitProtocol p).leafWord ((roundBitProtocol p).leaf (x, a) ()) =
          BitTree.sentBits p (x, a) :=
      roundBitProtocol_sentBits p (x, a)
    simp only [Function.comp_def, PrivateMessageTree.runLaw_swap, ih, messageCode,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply,
      ← Protocol.run_eq_leafOutput_leaf]
    exact congrArg₂ (fun (word : List Bool) (next : AlternatingProtocol (Y × B) (X × A) Z k) =>
      (sampleRounds next (ρB y)
        (conditionalSnd ((ρA x).map fun b => (BitTree.sentBits p (x, b), b)) word) y x).map
          (fun (tail, z) => (word ++ tail, z))) hword (roundBitProtocol_run p (x, a))

private theorem sampleRoundsTree_hasTurns {X Y : Type u} {A B : Type v} {Z : Type w} {k : ℕ}
    (p : AlternatingProtocol (X × A) (Y × B) Z k) (h : p.ConstantOutputs)
    (ρA : X → PMF A) (ρB : Y → PMF B) :
    (sampleRoundsTree p h ρA ρB).HasAlternatingTurns true k := by
  induction k generalizing X Y A B with
  | zero => rfl
  | succ k ih =>
    rw [sampleRoundsTree, PrivateMessageTree.HasAlternatingTurns]
    intro i
    rw [PrivateMessageTree.hasAlternatingTurns_swap]
    exact ih _ _ _ _

private theorem sampleRoundsTree_comm_le {X Y : Type u} {A B : Type v} {Z : Type w} {k : ℕ}
    (p : AlternatingProtocol (X × A) (Y × B) Z k) (h : p.ConstantOutputs)
    (ρA : X → PMF A) (ρB : Y → PMF B) :
    (sampleRoundsTree p h ρA ρB).comm ≤ p.comm := by
  induction k generalizing X Y A B with
  | zero => exact le_rfl
  | succ k ih =>
    rw [sampleRoundsTree, PrivateMessageTree.comm, comm]
    refine Finset.sup_le fun i _ => ?_
    rw [PrivateMessageTree.comm_swap]
    exact (Nat.add_le_add_left (ih _ _ _ _) _).trans
      ((roundBitProtocol_hasLeaf p (messageIndex (roundBitProtocol p) i)).add_le_maxDepthAdd comm)

end AlternatingProtocol

namespace FinitePrivateProtocol

variable {X Y : Type u} {Z : Type w}

/-- Replace independent finite private seeds by local message distributions on one tree.
The messages alternate, starting with Alice. Empty initial and trailing messages can fill the
schedule of `P.proto.depth + 1` turns. The structural bit bound includes unreachable paths.
Separately, equality of the joint law of sent bits and output preserves the largest bit count
with positive probability on each input pair.
The transcript alphabet for the information comparison consists of all native leaf words. -/
theorem exists_privateMessageTree [Finite X] [Finite Y] (P : FinitePrivateProtocol X Y Z) :
    ∃ T : PrivateMessageTree X Y Z, T.HasAlternatingTurns true (P.proto.depth + 1) ∧
      T.comm ≤ P.proto.depth ∧ (∀ x y, T.runLaw x y = P.sentBitsLaw x y) ∧
      ∀ μ : PMF (X × Y), ∃ law : PMF (X × Y × Set.range P.proto.leafWord),
        (law.map fun (x, y, w) => (x, y, w.val)) =
          (μ.bind fun (x, y) => (T.runLaw x y).map fun wz => (x, y, wz.1)) ∧
        Communication.internalInfoCost law =
          Communication.internalInfoCost (P.transcriptLaw μ) := by
  obtain ⟨Q, hc, hfixed, hrun⟩ :=
    AlternatingProtocol.exists_ofProtocol_preserving_word P.proto.depth P.proto le_rfl
  let T := AlternatingProtocol.sampleRoundsTree Q hfixed (fun _ => P.rhoA) (fun _ => P.rhoB)
  have hlaw (x : X) (y : Y) : T.runLaw x y = P.sentBitsLaw x y := by
    dsimp only [T]
    rw [AlternatingProtocol.sampleRoundsTree_runLaw, Q.sampleRounds_eq_seeded, sentBitsLaw]
    exact congrArg P.rhoA.bind (funext fun a => congrArg P.rhoB.map
      (funext fun b => Prod.ext (hrun (x, a) (y, b)).2 (hrun (x, a) (y, b)).1))
  refine ⟨T, AlternatingProtocol.sampleRoundsTree_hasTurns ..,
    (AlternatingProtocol.sampleRoundsTree_comm_le ..).trans hc, hlaw,
    fun μ => ⟨_, ?_, P.internalInfoCost_map_leafWord μ⟩⟩
  simp only [inputLaw_eq, hlaw, sentBitsLaw, PMF.map_comp, PMF.map_bind, Function.comp_def,
    Protocol.sentBits, Set.subtypeVal_rangeFactorization]

private example :
    ∃ T : PrivateMessageTree Unit Bool Bool, T.HasAlternatingTurns true 2 ∧
      ∀ y, T.runLaw () y = PMF.pure ([y], y) := by
  let P := ofProtocol (Protocol.bob id (.output false) (.output true) : Protocol Unit Bool Bool)
  obtain ⟨T, ht, _, h, _⟩ := P.exists_privateMessageTree
  refine ⟨T, ht, fun y => ?_⟩
  rw [h]
  dsimp only [P]
  rw [sentBitsLaw, ofProtocol, PMF.pure_bind, PMF.pure_map]
  cases y <;> rfl

end FinitePrivateProtocol

end Cslib.Communication
