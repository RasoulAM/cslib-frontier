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
import CslibFrontier.Computability.Communication.Protocol.PrefixMessages

/-!
# Pre-sampling prefix-free messages

Replace a fresh choice of message by a finite table of choices, one for each possible sender
input. Each player also independently pre-samples a private seed for each continuation.
The reached continuation uses only the corresponding entries of the two tables.

The resulting conversion works for finite message trees with a fixed public choice of tree.
This is the finite-tree direction of transport for the local message kernels of Braverman and
Rao, arXiv:1106.3595v1, §3.2. It does not derive finiteness of a tree from a reached bit bound.
-/

public section

namespace Cslib.Communication

variable {X Y Z I : Type*}

namespace FinitePrivateProtocol

open Cslib.Probability

private theorem bind_messageTables [Fintype I] {A B : I → Type*}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (ρA : ∀ i, PMF (A i)) (ρB : ∀ i, PMF (B i)) (i : I)
    (f : A i → B i → Z) :
    (PMF.pi ρA).bind (fun a => (PMF.pi ρB).map fun b => f (a i) (b i)) =
      (ρA i).bind fun a => (ρB i).map (f a) := by
  rw [← PMF.pi_map_eval ρA i, PMF.bind_map]
  refine congrArg (PMF.pi ρA).bind (funext fun a => ?_)
  change (PMF.pi ρB).map (fun b => f (a i) (b i)) = (ρB i).map (f (a i))
  rw [← PMF.pi_map_eval ρB i, PMF.map_comp]
  rfl

/-- A sample of Alice's next prefix-free word, followed by any finite-private continuation,
can be implemented using only finite private seeds drawn before the conversation. The
simulation preserves the law of the concatenated bits and output for every input pair. -/
private theorem exists_prependAliceMessage [Finite X] [Finite I] [Nonempty I]
    (code : I ↪ List Bool) (hf : InformationTheory.IsPrefixFree (Set.range code))
    (send : X → PMF I) (next : I → FinitePrivateProtocol X Y Z) :
    ∃ P : FinitePrivateProtocol X Y Z, ∀ x y, P.sentBitsLaw x y =
      (send x).bind fun i =>
        ((next i).sentBitsLaw x y).map fun (tail, z) => (code i ++ tail, z) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite I
  let A := (X → I) × ((i : I) → Fin (next i).aliceCoins)
  let B := (i : I) → Fin (next i).bobCoins
  let choose (s : X × A) : I :=
    let (x, f, _) := s
    f x
  let cont (i : I) : Protocol (X × A) (Y × B) Z :=
    (next i).proto.comap (fun (x, _, a) => (x, a i)) (fun (y, b) => (y, b i))
  let p := Protocol.aliceSendCode code choose cont
  let rootChoices := PMF.pi send
  let ρA := PMF.pi fun i => (next i).rhoA
  let ρB := PMF.pi fun i => (next i).rhoB
  refine ⟨ofFinite (rootChoices.bind fun f => ρA.map (f, ·)) ρB p, fun x y => ?_⟩
  let finish (i : I) (a : Fin (next i).aliceCoins) (b : Fin (next i).bobCoins) :=
    (code i ++ (next i).proto.sentBits (x, a) (y, b), (next i).proto.run (x, a) (y, b))
  have h (f : X → I) (a : (i : I) → Fin (next i).aliceCoins)
      (b : (i : I) → Fin (next i).bobCoins) :
      (p.sentBits (x, f, a) (y, b), p.run (x, f, a) (y, b)) =
        finish (f x) (a (f x)) (b (f x)) := by
    simpa only [p, cont, choose, finish, Protocol.sentBits_comap, Protocol.run_comap] using
      Protocol.aliceSendCode_spec code choose cont hf (x, f, a) (y, b)
  rw [sentBitsLaw_ofFinite, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, h]
  simp_rw [ρA, ρB, bind_messageTables]
  rw [← PMF.pi_map_eval send x, PMF.bind_map]
  refine congrArg rootChoices.bind (funext fun f => ?_)
  simp only [Function.comp_def, sentBitsLaw, PMF.map_bind, PMF.map_comp, finish]

private def swap (P : FinitePrivateProtocol X Y Z) : FinitePrivateProtocol Y X Z where
  aliceCoins := P.bobCoins
  bobCoins := P.aliceCoins
  rhoA := P.rhoB
  rhoB := P.rhoA
  proto := P.proto.swap

private theorem sentBitsLaw_swap (P : FinitePrivateProtocol X Y Z) (x : X) (y : Y) :
    P.swap.sentBitsLaw y x = P.sentBitsLaw x y := by
  simp only [swap, sentBitsLaw, Protocol.sentBits_swap, Protocol.run_swap, PMF.map]
  exact PMF.bind_comm _ _ _

/-- Bob can likewise use a finite private seed drawn before the conversation to sample a
prefix-free message, preserving the joint law of concatenated bits and output. -/
private theorem exists_prependBobMessage [Finite Y] [Finite I] [Nonempty I]
    (code : I ↪ List Bool) (hf : InformationTheory.IsPrefixFree (Set.range code))
    (send : Y → PMF I) (next : I → FinitePrivateProtocol X Y Z) :
    ∃ P : FinitePrivateProtocol X Y Z, ∀ x y, P.sentBitsLaw x y =
      (send y).bind fun i =>
        ((next i).sentBitsLaw x y).map fun (tail, z) => (code i ++ tail, z) := by
  obtain ⟨P, hP⟩ := exists_prependAliceMessage code hf send fun i => (next i).swap
  exact ⟨P.swap, fun x y => by simpa only [sentBitsLaw_swap] using hP y x⟩

end FinitePrivateProtocol

namespace PrivateMessageTree

private theorem exists_seeded [Finite X] [Finite Y] (p : PrivateMessageTree X Y Z) :
    ∃ P : FinitePrivateProtocol X Y Z, ∀ x y, P.sentBitsLaw x y = p.runLaw x y := by
  induction p with
  | output z =>
    refine ⟨FinitePrivateProtocol.ofProtocol (.output z), fun x y => ?_⟩
    rw [runLaw, FinitePrivateProtocol.sentBitsLaw, FinitePrivateProtocol.ofProtocol,
      PMF.pure_bind, PMF.pure_map]
    rfl
  | alice code hf send next ih =>
    obtain ⟨P, hP⟩ := FinitePrivateProtocol.exists_prependAliceMessage code hf send
      fun i => Classical.choose (ih i)
    refine ⟨P, fun x y => ?_⟩
    rw [hP, runLaw]
    exact congrArg (send x).bind (funext fun i => by rw [Classical.choose_spec (ih i) x y])
  | bob code hf send next ih =>
    obtain ⟨P, hP⟩ := FinitePrivateProtocol.exists_prependBobMessage code hf send
      fun i => Classical.choose (ih i)
    refine ⟨P, fun x y => ?_⟩
    rw [hP, runLaw]
    exact congrArg (send y).bind (funext fun i => by rw [Classical.choose_spec (ih i) x y])

/-- On finite input sets a single protocol with independent private seeds reproduces the joint
law of sent bits and output. Recording those bits in a finite alphabet preserves the internal
information cost for any joint input law. -/
theorem exists_finitePrivateProtocol [Finite X] [Finite Y] (p : PrivateMessageTree X Y Z) :
    ∃ P : FinitePrivateProtocol X Y Z, (∀ x y, P.sentBitsLaw x y = p.runLaw x y) ∧
      ∀ μ : PMF (X × Y), ∃ law : PMF (X × Y × Set.range P.proto.leafWord),
        (law.map fun (x, y, w) => (x, y, w.val)) =
          (μ.bind fun (x, y) => (p.runLaw x y).map fun wz => (x, y, wz.1)) ∧
        Communication.internalInfoCost law =
          Communication.internalInfoCost (P.transcriptLaw μ) := by
  obtain ⟨P, hP⟩ := p.exists_seeded
  refine ⟨P, hP, fun μ => ⟨_, ?_, P.internalInfoCost_map_leafWord μ⟩⟩
  simp only [← hP, FinitePrivateProtocol.sentBitsLaw, FinitePrivateProtocol.inputLaw_eq,
    PMF.map_comp, PMF.map_bind, Function.comp_def, Protocol.sentBits,
    Set.subtypeVal_rangeFactorization]

private example (ρ σ : PMF (Fin 2)) :
    ∃ P : FinitePrivateProtocol Unit Unit Bool, P.sentBitsLaw () () =
      ρ.bind fun i => σ.map fun j => ([decide (i = 1), decide (j = 1)], decide (i = j)) := by
  let code : Fin 2 ↪ List Bool :=
    ⟨fun i => [decide (i = 1)], by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
  have hf : InformationTheory.IsPrefixFree (Set.range code) := by
    rintro u ⟨i, rfl⟩ v ⟨j, rfl⟩ h
    exact congrArg (fun b => [b]) (List.cons_prefix_cons.mp h).1
  let p : PrivateMessageTree Unit Unit Bool :=
    .alice code hf (fun _ => ρ) fun i =>
      .bob code hf (fun _ => σ) fun j => .output (decide (i = j))
  obtain ⟨P, hP, _⟩ := p.exists_finitePrivateProtocol
  refine ⟨P, ?_⟩
  rw [hP]
  simp only [p, runLaw, PMF.pure_map, PMF.map_bind]
  rfl

end PrivateMessageTree

end Cslib.Communication
