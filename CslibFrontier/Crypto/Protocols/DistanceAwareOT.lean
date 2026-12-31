/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Distance-Aware Random OT (`da-ROT`): `L_∞` Sum Composition and Modular Fuzzy PSI Compiler

Original formalization of additive sum composition (`L_∞` `da-ROT`) and the modular fuzzy PSI
compiler from any `DaROTProtocol`, motivated by Piske, Singh, Trieu, Kolesnikov, and Zikas
([PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025) and stacked on
`CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic`:

1. **Additive sum composition and `L_∞` `da-ROT`** (`KeySplit`, `ProdView`, `idealKeys_add`,
   `DaROTProtocol.prod`, `DaROTProtocol.trivial`, `DaROTProtocol.comap`,
   `DaROTProtocol.congrNear`, `LinfOutcome`, `LinfView`, `daROTLinfOf1D`): for every `d ≥ 1`,
   running `d` independent copies of a 1D `da-ROT` and summing their keys realizes the conjunction
   `∀ j, Near (x j) (y j)` (with `d = 0` handled by the degenerate empty-coordinate shared-key base
   case `DaROTProtocol.trivial`) while preserving both joint `(keyS, viewS)` receiver privacy and
   joint `(keyS, keyR, viewR)` receiver simulation, with `ProdView` / `LinfView` retaining every
   intermediate component key alongside its sub-protocol view; even a single far coordinate blinds
   the summed key pair to uniform `G × G` via `DaROTProtocol.daROT_outOfRange_uniform`.
2. **Modular fuzzy PSI compiler** (`psiExec`, `psiOutput`, `psiSenderView`, `psiReceiverView`,
   `psiSimR`, `mem_psiOutput_iff`, `fuzzyPSI_of_daROT_correct`,
   `fuzzyPSI_of_daROT_receiver_private`, `fuzzyPSI_of_daROT_pairwisePattern_sim`,
   `fuzzyPSI_falsePositive_le`, `fuzzyPSI_psiOutput_falsePositive_le`): running `nX * nY`
   independent `da-ROT` instances yields zero false negatives, exact joint `(keyS, viewS)` receiver
   privacy against a corrupt sender, exact receiver-view simulation from `ys` and the pairwise
   proximity pattern `Near (x_i, y_j)`, and false-positive probability at most `nX * nY / |G|`.

## Scope

* Original formalization motivated by [PiskeSinghTrieuKolesnikovZikas2025]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* **Asymmetric semi-honest security**: inherits the asymmetric security model of `DaROTProtocol`
  (joint `(keyS, keyR, viewR)` receiver simulation paired with standalone `(keyS, viewS)`
  corrupt-sender input privacy, without decoupling `keyR` from `viewS` out of range). This
  suffices for one-way receiver-output fuzzy PSI (`psiExec`) where the sender learns no output.
* **Pairwise-pattern leakage in `fuzzyPSI_of_daROT_pairwisePattern_sim`**: direct pairwise key
  comparison (`psiReceiverView`) reveals which pairs `(i, j)` satisfy `Near (x_i, y_j)`, not only
  the union `{j | ∃ i, Near (x_i, y_j)}`. Hiding the matching sender index `i` via shuffling /
  OPRF / oblivious-OR remains open under `#14000`.

## Main definitions

* `Cslib.Crypto.Protocols.DistanceAwareOT.KeySplit`: summed key pair together with the first
  component's receiver key.
* `Cslib.Crypto.Protocols.DistanceAwareOT.ProdView`: composed party view retaining both
  intermediate component keys alongside their sub-protocol views.
* `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.prod`, `.trivial`, `.comap`, `.congrNear`:
  protocol combinators for sum composition and reindexing.
* `Cslib.Crypto.Protocols.DistanceAwareOT.LinfOutcome`, `.LinfView`, `.daROTLinfOf1D`: `d`-fold
  sum composition realizing `L_∞` proximity (`d` independent copies of `P` for `d ≥ 1`; degenerate
  empty-coordinate shared-key base case at `d = 0`).
* `Cslib.Crypto.Protocols.DistanceAwareOT.psiExec`, `.psiOutput`, `.psiSenderView`,
  `.psiReceiverView`, `.psiSimR`: modular fuzzy PSI compiler over independent per-pair `da-ROT`s.

## Main results

* `Cslib.Crypto.Protocols.DistanceAwareOT.idealKeys_add`: key-sum lemma decomposing the sum of two
  independent `idealKeys` draws into `idealKeys G (b₁ && b₂)` plus a uniform first receiver key.
* `Cslib.Crypto.Protocols.DistanceAwareOT.mem_psiOutput_iff`, `.fuzzyPSI_of_daROT_correct`,
  `.fuzzyPSI_of_daROT_receiver_private`, `.fuzzyPSI_of_daROT_pairwisePattern_sim`,
  `.fuzzyPSI_falsePositive_le`, `.fuzzyPSI_psiOutput_falsePositive_le`: output membership, zero
  false negatives, exact `(keyS, viewS)` receiver privacy, pairwise-pattern receiver-view
  simulation, and `nX * nY / |G|` collision and output false-positive bounds.

## References

Background reference (primary paper PDF was not locally inspected for internal theorem or section
locators):

* [L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*][PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025, pp. 4679–4691.
-/

public section

namespace Cslib.Crypto.Protocols.DistanceAwareOT

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-! ### 1. Additive Sum Composition and `L_∞` `da-ROT` -/

/-- Summed key pair `(keyS, keyR)` together with the first component's receiver key `firstR`,
used to state the key-sum lemma without nested tuple projections. -/
structure KeySplit (G : Type) where
  /-- Summed sender key `k_{S,1} + k_{S,2}`. -/
  keyS : G
  /-- Summed receiver key `k_{R,1} + k_{R,2}`. -/
  keyR : G
  /-- First component's receiver key `k_{R,1}`. -/
  firstR : G

/-- Party view for the sum composition `DaROTProtocol.prod` of two `da-ROT` protocols: retains
both intermediate component keys `(key₁, key₂)` alongside the two sub-protocol views
`(view₁, view₂)` observed before summing the keys. -/
structure ProdView (G V₁ V₂ : Type) where
  /-- Intermediate output key from the first component `da-ROT`. -/
  key₁ : G
  /-- Sub-protocol view from the first component `da-ROT`. -/
  view₁ : V₁
  /-- Intermediate output key from the second component `da-ROT`. -/
  key₂ : G
  /-- Sub-protocol view from the second component `da-ROT`. -/
  view₂ : V₂

section Compose

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G]

omit [AddCommGroup G] in
private theorem idealKeys_eq_map (b : Bool) :
    idealKeys G b = (PMF.uniformOfFintype (G × G)).map fun p => (p.1, if b then p.1 else p.2) := by
  rw [idealKeys, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

private theorem uniform_map_eq_of_fst_equiv {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [Finite γ] [Nonempty γ] (e : α ≃ β × γ) (f : β → δ) (g : α → δ)
    (h : ∀ a, g a = f (e a).1) :
    (PMF.uniformOfFintype α).map g = (PMF.uniformOfFintype β).map f := by
  let : Fintype γ := Fintype.ofFinite γ
  rw [show g = fun a => f (e a).1 from funext h,
    ← PMF.uniformOfFintype_prod_map_fst (α := β) (β := γ), PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

private def keySumEquivFF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁ + u₂), u₁), k₁)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((d, c), (a - d, b - c))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivFT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁ + k₂), u₁), u₂)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((a - (b - c), c), (b - c, d))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivTF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, k₁ + u₂), k₁), u₁)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((c, d), (a - c, b - c))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivTT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁), k₁), u₂)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((c, b), (a - c, d))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

/-- **Key-sum lemma**: summing two independent ideal key pairs gives the ideal key pair for the
conjunction `b₁ && b₂`, and the first receiver key is an independent uniform split of the sum. -/
theorem idealKeys_add (b₁ b₂ : Bool) :
    ((idealKeys G b₁).bind fun p =>
        (idealKeys G b₂).map fun q => (⟨p.1 + q.1, p.2 + q.2, p.2⟩ : KeySplit G)) =
      (idealKeys G (b₁ && b₂)).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (⟨p.1, p.2, k⟩ : KeySplit G) := by
  rw [idealKeys_eq_map, idealKeys_eq_map, idealKeys_eq_map, PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_comp, PMF.uniformOfFintype_bind_map]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
  · exact uniform_map_eq_of_fst_equiv (keySumEquivFF (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivFT (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivTF (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivTT (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

end Compose

namespace DaROTProtocol

section Prod

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G]
  {X₁ Y₁ X₂ Y₂ Ω₁ Ω₂ VS₁ VS₂ VR₁ VR₂ : Type} {N₁ : X₁ → Y₁ → Prop} {N₂ : X₂ → Y₂ → Prop}
  [DecidableRel N₁] [DecidableRel N₂]
  (P₁ : DaROTProtocol X₁ Y₁ N₁ G Ω₁ VS₁ VR₁) (P₂ : DaROTProtocol X₂ Y₂ N₂ G Ω₂ VS₂ VR₂)

private theorem prod_joint_eq (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (⟨P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          ⟨P₁.keyR ω.1, P₁.viewR ω.1, P₂.keyR ω.2, P₂.viewR ω.2⟩⟩ :
            ReceiverJoint G (ProdView G VR₁ VR₂))) =
      ((P₁.exec x.1 y.1).map fun ω =>
          (⟨P₁.keyS ω, P₁.keyR ω, P₁.viewR ω⟩ : ReceiverJoint G VR₁)).bind fun t₁ =>
        ((P₂.exec x.2 y.2).map fun ω =>
            (⟨P₂.keyS ω, P₂.keyR ω, P₂.viewR ω⟩ : ReceiverJoint G VR₂)).map fun t₂ =>
          ⟨t₁.keyS + t₂.keyS, t₁.keyR + t₂.keyR, ⟨t₁.keyR, t₁.viewR, t₂.keyR, t₂.viewR⟩⟩ := by
  simp only [pmf_norm, Function.comp_def]

private theorem prod_receiver_sim (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (⟨P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          ⟨P₁.keyR ω.1, P₁.viewR ω.1, P₂.keyR ω.2, P₂.viewR ω.2⟩⟩ :
            ReceiverJoint G (ProdView G VR₁ VR₂))) =
      (idealKeys G (decide (N₁ x.1 y.1 ∧ N₂ x.2 y.2))).bind fun p =>
        ((PMF.uniformOfFintype G).bind fun k =>
          (P₁.simR y.1 k).bind fun v₁ =>
            (P₂.simR y.2 (p.2 - k)).map fun v₂ =>
              (⟨k, v₁, p.2 - k, v₂⟩ : ProdView G VR₁ VR₂)).map fun v => ⟨p.1, p.2, v⟩ := by
  rw [prod_joint_eq, P₁.receiver_sim, P₂.receiver_sim, Bool.decide_and]
  set H : KeySplit G → PMF (ReceiverJoint G (ProdView G VR₁ VR₂)) := fun t =>
    (P₁.simR y.1 t.firstR).bind fun v₁ => (P₂.simR y.2 (t.keyR - t.firstR)).map fun v₂ =>
      ⟨t.keyS, t.keyR, ⟨t.firstR, v₁, t.keyR - t.firstR, v₂⟩⟩ with hH
  have hR : ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
      ((PMF.uniformOfFintype G).bind fun k =>
        (P₁.simR y.1 k).bind fun v₁ =>
          (P₂.simR y.2 (p.2 - k)).map fun v₂ =>
            (⟨k, v₁, p.2 - k, v₂⟩ : ProdView G VR₁ VR₂)).map
              fun v => (⟨p.1, p.2, v⟩ : ReceiverJoint G (ProdView G VR₁ VR₂))) =
      ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (⟨p.1, p.2, k⟩ : KeySplit G)).bind H := by
    simp only [hH, pmf_norm, Function.comp_def]
  rw [hR, ← idealKeys_add]
  simp only [hH, pmf_norm, Function.comp_def, add_sub_cancel_left]
  pmf_swap

/-- **Sum composition of two `da-ROT`s**: running two independent `da-ROT`s and summing the keys
gives a `da-ROT` for the conjunction of the proximity relations, with composed party views
`⟨P₁.keyS, P₁.viewS, P₂.keyS, P₂.viewS⟩` and `⟨P₁.keyR, P₁.viewR, P₂.keyR, P₂.viewR⟩` retaining
the intermediate component keys alongside the sub-protocol views. -/
@[expose] noncomputable def prod :
    DaROTProtocol (X₁ × X₂) (Y₁ × Y₂) (fun x y => N₁ x.1 y.1 ∧ N₂ x.2 y.2) G (Ω₁ × Ω₂)
      (ProdView G VS₁ VS₂) (ProdView G VR₁ VR₂) where
  exec x y := (P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)
  keyS ω := P₁.keyS ω.1 + P₂.keyS ω.2
  keyR ω := P₁.keyR ω.1 + P₂.keyR ω.2
  viewS ω := ⟨P₁.keyS ω.1, P₁.viewS ω.1, P₂.keyS ω.2, P₂.viewS ω.2⟩
  viewR ω := ⟨P₁.keyR ω.1, P₁.viewR ω.1, P₂.keyR ω.2, P₂.viewR ω.2⟩
  simR y K := (PMF.uniformOfFintype G).bind fun k =>
    (P₁.simR y.1 k).bind fun v₁ =>
      (P₂.simR y.2 (K - k)).map fun v₂ => ⟨k, v₁, K - k, v₂⟩
  receiver_private x y y' := by
    have h (y : Y₁ × Y₂) :
        (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
            fun ω => (P₁.keyS ω.1 + P₂.keyS ω.2,
              (⟨P₁.keyS ω.1, P₁.viewS ω.1, P₂.keyS ω.2, P₂.viewS ω.2⟩ :
                ProdView G VS₁ VS₂))) =
          (((P₁.exec x.1 y.1).map fun ω => (P₁.keyS ω, P₁.viewS ω)).bind fun a =>
            ((P₂.exec x.2 y.2).map fun ω => (P₂.keyS ω, P₂.viewS ω)).map fun b =>
              (a.1 + b.1, ⟨a.1, a.2, b.1, b.2⟩)) := by
      simp only [pmf_norm, Function.comp_def]
    rw [h y, h y', P₁.receiver_private x.1 y.1 y'.1, P₂.receiver_private x.2 y.2 y'.2]
  receiver_sim x y := by exact prod_receiver_sim P₁ P₂ x y

end Prod

section Reindex

variable {G : Type} [Fintype G] [Nonempty G] {X Y : Type} {Near : X → Y → Prop}
  [DecidableRel Near] {Ω VS VR : Type}

/-- The always-near `da-ROT` (both parties receive the same uniform shared key with empty views);
unit of sum composition and degenerate `d = 0` base case of `daROTLinfOf1D`. -/
@[expose] noncomputable def trivial (X Y : Type) (G : Type) [Fintype G] [Nonempty G] :
    DaROTProtocol X Y (fun _ _ => True) G G Unit Unit where
  exec _ _ := PMF.uniformOfFintype G
  keyS k := k
  keyR k := k
  viewS _ := ()
  viewR _ := ()
  simR _ _ := PMF.pure ()
  receiver_private _ _ _ := rfl
  receiver_sim _ _ := by
    simp only [decide_true, idealKeys, ↓reduceIte, PMF.pure_map, pmf_norm, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).symm

/-- Reindex a `da-ROT` along input maps. -/
@[expose] def comap (P : DaROTProtocol X Y Near G Ω VS VR) {X' Y' : Type} (f : X' → X)
    (g : Y' → Y) : DaROTProtocol X' Y' (fun x y => Near (f x) (g y)) G Ω VS VR where
  exec x y := P.exec (f x) (g y)
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR y := P.simR (g y)
  receiver_private x y y' := P.receiver_private (f x) (g y) (g y')
  receiver_sim x y := P.receiver_sim (f x) (g y)

/-- Replace the proximity relation by a pointwise equivalent one. -/
@[expose] def congrNear (P : DaROTProtocol X Y Near G Ω VS VR) {Near' : X → Y → Prop}
    [DecidableRel Near'] (h : ∀ x y, Near x y ↔ Near' x y) :
    DaROTProtocol X Y Near' G Ω VS VR where
  exec := P.exec
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR := P.simR
  receiver_private := P.receiver_private
  receiver_sim x y := by rw [P.receiver_sim x y, decide_eq_decide.mpr (h x y)]

end Reindex

end DaROTProtocol

section Linf

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G] {X Y : Type}
  {Near : X → Y → Prop} [DecidableRel Near] {Ω VS VR : Type}

/-- Execution outcomes of the `d`-fold sum composition (`G` at the degenerate `d = 0` base case;
the `d`-fold product of `Ω` for every `d ≥ 1`). -/
@[expose] def LinfOutcome (G Ω : Type) : ℕ → Type
  | 0 => G
  | 1 => Ω
  | d + 2 => Ω × LinfOutcome G Ω (d + 1)

/-- Views of the `d`-fold sum composition (`Unit` at `d = 0`, `V` at `d = 1`, and nested
`ProdView G V (LinfView G V (d + 1))` retaining intermediate component keys alongside sub-protocol
views for every `d ≥ 2`). -/
@[expose] def LinfView (G V : Type) : ℕ → Type
  | 0 => Unit
  | 1 => V
  | d + 2 => ProdView G V (LinfView G V (d + 1))

/-- **`L_∞` `da-ROT` from 1D `da-ROT` via key summation**: for every `d ≥ 1`, runs `d` independent
copies of `P` and sums their `d` sender and receiver keys while retaining every intermediate
coordinate key in `viewS` and `viewR` via `LinfView`, realizing `∀ j, Near (x j) (y j)` with no
extra shared-key draw. The `d = 0` branch is the degenerate empty-coordinate shared-key base case
(`DaROTProtocol.trivial`). -/
@[expose] noncomputable def daROTLinfOf1D (P : DaROTProtocol X Y Near G Ω VS VR) :
    (d : ℕ) → DaROTProtocol (Fin d → X) (Fin d → Y) (fun x y => ∀ j, Near (x j) (y j)) G
      (LinfOutcome G Ω d) (LinfView G VS d) (LinfView G VR d)
  | 0 => (DaROTProtocol.trivial (Fin 0 → X) (Fin 0 → Y) G).congrNear fun _ _ => by simp
  | 1 => (P.comap (fun x : Fin 1 → X => x 0) (fun y : Fin 1 → Y => y 0)).congrNear fun x y => by
      simp only [Fin.forall_fin_one]
  | d + 2 => ((P.prod (daROTLinfOf1D P (d + 1))).comap
      (fun x : Fin (d + 2) → X => (x 0, Fin.tail x))
      (fun y : Fin (d + 2) → Y => (y 0, Fin.tail y))).congrNear fun x y => by
        simp only [Fin.forall_fin_succ, Fin.tail]

/-- The `L_∞` sender key at dimension `d + 2` is the sum of the first coordinate key and the
remaining `d + 1` coordinate keys. -/
theorem daROT_Linf_keyS_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω (d + 1)) :
    (daROTLinfOf1D P (d + 2)).keyS ω = P.keyS ω.1 + (daROTLinfOf1D P (d + 1)).keyS ω.2 :=
  rfl

/-- The `L_∞` receiver key at dimension `d + 2` is the sum of the first coordinate key and the
remaining `d + 1` coordinate keys. -/
theorem daROT_Linf_keyR_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω (d + 1)) :
    (daROTLinfOf1D P (d + 2)).keyR ω = P.keyR ω.1 + (daROTLinfOf1D P (d + 1)).keyR ω.2 :=
  rfl

end Linf

/-! ### 2. Modular Fuzzy PSI Compiler -/

section PSI

variable {X Y : Type} {Near : X → Y → Prop} [DecidableRel Near] {G : Type} [Fintype G]
  [Nonempty G] {Ω VS VR : Type} (P : DaROTProtocol X Y Near G Ω VS VR) {nX nY : ℕ}

/-- Fuzzy PSI execution: one independent `da-ROT` per pair `(x_i, y_j)` via `PMF.piFin`. -/
noncomputable def psiExec (xs : Fin nX → X) (ys : Fin nY → Y) : PMF (Fin nX → Fin nY → Ω) :=
  PMF.piFin fun i => PMF.piFin fun j => P.exec (xs i) (ys j)

/-- Receiver's fuzzy PSI output: indices `j` whose key matches the sender's key for some `i`. -/
@[expose] def psiOutput [DecidableEq G] (ω : Fin nX → Fin nY → Ω) : Finset (Fin nY) :=
  Finset.univ.filter fun j => ∃ i, P.keyR (ω i j) = P.keyS (ω i j)

/-- Sender's fuzzy PSI view: its `da-ROT` keys and views `(keyS, viewS)` across all `(i, j)`. -/
@[expose] def psiSenderView (ω : Fin nX → Fin nY → Ω) : Fin nX → Fin nY → G × VS :=
  fun i j => (P.keyS (ω i j), P.viewS (ω i j))

/-- Receiver's fuzzy PSI view: sender keys sent in the clear paired with receiver keys and views. -/
@[expose] def psiReceiverView (ω : Fin nX → Fin nY → Ω) :
    Fin nX → Fin nY → ReceiverJoint G VR :=
  fun i j => ⟨P.keyS (ω i j), P.keyR (ω i j), P.viewR (ω i j)⟩

/-- Receiver-view simulator taking receiver inputs `ys` and the pairwise proximity pattern `b`. -/
noncomputable def psiSimR (ys : Fin nY → Y) (b : Fin nX → Fin nY → Bool) :
    PMF (Fin nX → Fin nY → ReceiverJoint G VR) :=
  PMF.piFin fun i => PMF.piFin fun j =>
    (idealKeys G (b i j)).bind fun q => (P.simR (ys j) q.2).map fun v => ⟨q.1, q.2, v⟩

/-- Marginal law of entry `(i, j)` in `psiExec`. -/
theorem psiExec_map_eval (xs : Fin nX → X) (ys : Fin nY → Y) (i : Fin nX) (j : Fin nY) :
    (psiExec P xs ys).map (fun ω => ω i j) = P.exec (xs i) (ys j) := by
  rw [show (fun ω : Fin nX → Fin nY → Ω => ω i j) = (fun r => r j) ∘ (fun ω => ω i) from rfl,
    ← PMF.map_comp, psiExec, PMF.piFin_map_eval, PMF.piFin_map_eval]

/-- Support characterization of `psiExec`: an outcome matrix lies in the support iff every entry
`(i, j)` lies in the support of `P.exec (xs i) (ys j)`. -/
theorem mem_support_psiExec_iff (xs : Fin nX → X) (ys : Fin nY → Y) (ω : Fin nX → Fin nY → Ω) :
    ω ∈ (psiExec P xs ys).support ↔ ∀ i j, ω i j ∈ (P.exec (xs i) (ys j)).support := by
  simp only [psiExec, PMF.mem_support_piFin_iff]

/-- Marginal law of entry `(i, j)` in `psiSimR`. -/
theorem psiSimR_map_eval (ys : Fin nY → Y) (b : Fin nX → Fin nY → Bool)
    (i : Fin nX) (j : Fin nY) :
    (psiSimR P ys b).map (fun v => v i j) =
      (idealKeys G (b i j)).bind fun q => (P.simR (ys j) q.2).map fun v => ⟨q.1, q.2, v⟩ := by
  rw [show (fun v : Fin nX → Fin nY → ReceiverJoint G VR => v i j) =
      (fun r => r j) ∘ (fun v => v i) from rfl,
    ← PMF.map_comp, psiSimR, PMF.piFin_map_eval, PMF.piFin_map_eval]

/-- Membership characterization of `psiOutput`: `j` is output iff some sender entry `i` produces a
matching key pair `P.keyR (ω i j) = P.keyS (ω i j)`. -/
theorem mem_psiOutput_iff [DecidableEq G] (ω : Fin nX → Fin nY → Ω) (j : Fin nY) :
    j ∈ psiOutput P ω ↔ ∃ i, P.keyR (ω i j) = P.keyS (ω i j) := by
  simp only [psiOutput, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Zero false negatives**: every `y_j` near some `x_i` is included in `psiOutput`. -/
theorem fuzzyPSI_of_daROT_correct [DecidableEq G] {xs : Fin nX → X} {ys : Fin nY → Y}
    {ω : Fin nX → Fin nY → Ω} (hω : ω ∈ (psiExec P xs ys).support) {i : Fin nX} {j : Fin nY}
    (h : Near (xs i) (ys j)) : j ∈ psiOutput P ω :=
  (mem_psiOutput_iff P ω j).mpr
    ⟨i, P.daROT_correct h ((mem_support_psiExec_iff P xs ys ω).mp hω i j)⟩

/-- **Exact receiver privacy**: the sender's joint key-and-view matrix `psiSenderView` has the
same law for all receiver sets (standalone corrupt-sender input privacy for one-way PSI). -/
theorem fuzzyPSI_of_daROT_receiver_private (xs : Fin nX → X) (ys ys' : Fin nY → Y) :
    (psiExec P xs ys).map (psiSenderView P) = (psiExec P xs ys').map (psiSenderView P) := by
  have h (ys : Fin nY → Y) : (psiExec P xs ys).map (psiSenderView P) =
      PMF.piFin fun i => PMF.piFin fun j =>
        (P.exec (xs i) (ys j)).map fun ω => (P.keyS ω, P.viewS ω) := by
    simp only [psiExec, PMF.piFin_map]
    rfl
  rw [h, h]
  exact congrArg PMF.piFin (funext fun i =>
    congrArg PMF.piFin (funext fun j => P.receiver_private _ _ _))

/-- **Exact pairwise-pattern receiver-view simulation**: the receiver's entire view
`psiReceiverView` is simulated exactly from `ys` and the pairwise proximity matrix
`fun i j => decide (Near (xs i) (ys j))` (direct pairwise comparison reveals which sender index `i`
matched `j`; hiding `i` requires an additional shuffling/OPRF/oblivious-OR layer). -/
theorem fuzzyPSI_of_daROT_pairwisePattern_sim (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).map (psiReceiverView P) =
      psiSimR P ys fun i j => decide (Near (xs i) (ys j)) := by
  simp only [psiExec, psiSimR, ← P.receiver_sim, PMF.piFin_map]
  rfl

private theorem uniform_pair_diag :
    (PMF.uniformOfFintype (G × G)).toOuterMeasure {p | p.1 = p.2} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (· ∈ {p : G × G | p.1 = p.2})).card = Fintype.card G := by
    rw [show Fintype.card G = (Finset.univ : Finset G).diag.card by simp]
    congr 1
    ext p
    simp [Finset.mem_diag]
  have h0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have ht : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **False-positive key-collision bound**: the probability that any far pair `(x_i, y_j)` produces
colliding keys is at most `nX * nY / |G|`. -/
theorem fuzzyPSI_falsePositive_le (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).toOuterMeasure
        {ω | ∃ i j, ¬ Near (xs i) (ys j) ∧ P.keyS (ω i j) = P.keyR (ω i j)} ≤
      (nX * nY : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hsub : {ω : Fin nX → Fin nY → Ω | ∃ i j, ¬ Near (xs i) (ys j) ∧
      P.keyS (ω i j) = P.keyR (ω i j)} ⊆ ⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} := by
    rintro ω ⟨i, j, h⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), h⟩
  have hterm : ∀ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
      {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} ≤
        (Fintype.card G : ℝ≥0∞)⁻¹ := by
    rintro ⟨i, j⟩
    by_cases hn : Near (xs i) (ys j)
    · simp [hn]
    · have hset : {ω : Fin nX → Fin nY → Ω | ¬ Near (xs i) (ys j) ∧
          P.keyS (ω i j) = P.keyR (ω i j)} =
          (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) ⁻¹' {p | p.1 = p.2} := by
        ext ω
        simp [hn]
      have hmap : (psiExec P xs ys).map (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) =
          (P.exec (xs i) (ys j)).map fun ω => (P.keyS ω, P.keyR ω) := by
        rw [← psiExec_map_eval P xs ys i j, PMF.map_comp]
        rfl
      rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, P.daROT_outOfRange_uniform hn,
        uniform_pair_diag]
  calc _ ≤ (psiExec P xs ys).toOuterMeasure (⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ij : Fin nX × Fin nY, (Fintype.card G : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- **Output false-positive bound**: the probability that `psiOutput` contains an index `j` that is
far from every sender input `x_i` is at most `nX * nY / |G|`. -/
theorem fuzzyPSI_psiOutput_falsePositive_le [DecidableEq G] (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).toOuterMeasure
        {ω | ∃ j ∈ psiOutput P ω, ∀ i, ¬ Near (xs i) (ys j)} ≤
      (nX * nY : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  refine (MeasureTheory.measure_mono ?_).trans (fuzzyPSI_falsePositive_le P xs ys)
  rintro ω ⟨j, hj, hfar⟩
  obtain ⟨i, heq⟩ := (mem_psiOutput_iff P ω j).mp hj
  exact ⟨i, j, hfar i, heq.symm⟩

end PSI

/-! ### 3. Concrete Non-Vacuity Witness -/

/- Concrete witness on 2D `L_∞` (`δ = 2`, `G = ZMod 17`) built from `daROT1DOfBatchOT`: verifies
that 2D `daROTLinfOf1D` sums exactly two 1D keys with no trailing shared key (`LinfOutcome` is
`BOTOutcome 8 (ZMod 17) × BOTOutcome 8 (ZMod 17)`), near match `(1, 1)` vs `(0, 0)`,
single-coordinate far blinding `(0, 5)` vs `(0, 0)`, both positive (`0 ∈ psiOutput`) and negative
(`1 ∉ psiOutput`) fuzzy PSI output membership on `xs = ![0, 0]`, `ys = ![0, 7]`, and the output
false-positive bound `4 / 17 < 1` for `nX = nY = 2`. -/
private example :
    let P1D := daROT1DOfBatchOT (ZMod 17) (fun (x : ℕ) (t : Fin 8) => NatNear 2 x t)
    (∀ ω : BOTOutcome 8 (ZMod 17) × BOTOutcome 8 (ZMod 17),
      (daROTLinfOf1D P1D 2).keyS ω = P1D.keyS ω.1 + P1D.keyS ω.2) ∧
    (∀ ω ∈ ((daROTLinfOf1D P1D 2).exec ![1, 1] ![0, 0]).support,
      (daROTLinfOf1D P1D 2).keyR ω = (daROTLinfOf1D P1D 2).keyS ω) ∧
    (((daROTLinfOf1D P1D 2).exec ![0, 5] ![0, 0]).map
        (fun ω => ((daROTLinfOf1D P1D 2).keyS ω, (daROTLinfOf1D P1D 2).keyR ω)) =
      PMF.uniformOfFintype (ZMod 17 × ZMod 17)) ∧
    (∃ ω ∈ (psiExec P1D ![0, 0] ![0, 7]).support,
      0 ∈ psiOutput P1D ω ∧ 1 ∉ psiOutput P1D ω) ∧
    (∀ (xs : Fin 2 → ℕ) (ys : Fin 2 → Fin 8),
      (psiExec P1D xs ys).toOuterMeasure
          {ω | ∃ j ∈ psiOutput P1D ω, ∀ i, ¬ NatNear 2 (xs i) (ys j)} < 1) := by
  intro P1D
  refine ⟨fun _ => rfl,
    fun ω hω => (daROTLinfOf1D P1D 2).daROT_correct (by decide) hω,
    (daROTLinfOf1D P1D 2).daROT_outOfRange_uniform (not_forall.mpr ⟨1, by decide⟩),
    ?_, fun xs ys => ?_⟩
  · obtain ⟨ω_near, hnear⟩ := (P1D.exec 0 0).support_nonempty
    have hfar_pair : ((0 : ZMod 17), (1 : ZMod 17)) ∈
        ((P1D.exec 0 7).map fun ω => (P1D.keyS ω, P1D.keyR ω)).support := by
      rw [P1D.daROT_outOfRange_uniform (by decide : ¬ NatNear 2 0 (7 : Fin 8))]
      simp [PMF.mem_support_iff]
    obtain ⟨ω_far, hfar, hkeys⟩ := (PMF.mem_support_map_iff _ _ _).mp hfar_pair
    refine ⟨fun _ j => if j = 0 then ω_near else ω_far,
      (mem_support_psiExec_iff P1D ![0, 0] ![0, 7] _).mpr fun i j => ?_,
      ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simpa using ‹_›
    · refine fuzzyPSI_of_daROT_correct P1D
        ((mem_support_psiExec_iff P1D ![0, 0] ![0, 7] _).mpr fun i j => ?_)
        (i := 0) (j := 0) (by decide)
      fin_cases i <;> fin_cases j <;> simpa using ‹_›
    · rw [mem_psiOutput_iff]
      rintro ⟨i, heq⟩
      have h01 : P1D.keyS ω_far = 0 ∧ P1D.keyR ω_far = 1 := Prod.mk.inj hkeys
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, h01.1, h01.2] at heq
      exact (by decide : (1 : ZMod 17) ≠ 0) heq
  · refine (fuzzyPSI_psiOutput_falsePositive_le P1D xs ys).trans_lt ?_
    rw [ZMod.card, ← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num

/- Positive and negative (non-collapse) intermediate-key view witness on the 2D `daROTIdeal`
composition `daROTLinfOf1D (daROTIdeal (NatNear 2) (ZMod 17)) 2`: even when the 1D sub-protocol
has trivial `Unit` views, `viewS` and `viewR` retain both coordinate keys `(kS1, kS2)` and
`(kR1, kR2)`, and the two equal-sum supported outcomes `((0, 0), (1, 1))` and `((1, 1), (0, 0))`
produce distinct `viewS` and `viewR` rather than collapsing. -/
private example :
    let PId := daROTLinfOf1D (daROTIdeal (NatNear 2) (ZMod 17)) 2
    let ω₁ : (ZMod 17 × ZMod 17) × (ZMod 17 × ZMod 17) := ((0, 0), (1, 1))
    let ω₂ : (ZMod 17 × ZMod 17) × (ZMod 17 × ZMod 17) := ((1, 1), (0, 0))
    (∀ ω : (ZMod 17 × ZMod 17) × (ZMod 17 × ZMod 17),
      (PId.viewS ω).key₁ = ω.1.1 ∧ (PId.viewS ω).key₂ = ω.2.1 ∧
        (PId.viewR ω).key₁ = ω.1.2 ∧ (PId.viewR ω).key₂ = ω.2.2) ∧
    (ω₁ ∈ (PId.exec ![0, 0] ![0, 0]).support ∧ ω₂ ∈ (PId.exec ![0, 0] ![0, 0]).support) ∧
    (PId.keyS ω₁ = PId.keyS ω₂ ∧ PId.keyR ω₁ = PId.keyR ω₂) ∧
    (PId.viewS ω₁ ≠ PId.viewS ω₂ ∧ PId.viewR ω₁ ≠ PId.viewR ω₂) := by
  intro PId ω₁ ω₂
  have hsup : ∀ k : ZMod 17, (k, k) ∈ (idealKeys (ZMod 17) true).support := by
    intro k
    simp only [idealKeys, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    exact ⟨k, PMF.mem_support_uniformOfFintype k, 0, PMF.mem_support_uniformOfFintype 0, rfl⟩
  have hpair : ∀ k₁ k₂ : ZMod 17,
      ((k₁, k₁), (k₂, k₂)) ∈ (PId.exec ![0, 0] ![0, 0]).support := by
    intro k₁ k₂
    change ((k₁, k₁), (k₂, k₂)) ∈
      ((idealKeys (ZMod 17) (decide (NatNear 2 0 0))).bind fun a =>
        (idealKeys (ZMod 17) (decide (NatNear 2 0 0))).map fun b => (a, b)).support
    simp only [show decide (NatNear 2 0 0) = true by decide, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff]
    exact ⟨(k₁, k₁), hsup k₁, (k₂, k₂), hsup k₂, rfl⟩
  refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hpair 0 1, hpair 1 0⟩, ⟨by decide, by decide⟩,
    fun h => (by decide : (0 : ZMod 17) ≠ 1) (congrArg ProdView.key₁ h),
    fun h => (by decide : (0 : ZMod 17) ≠ 1) (congrArg ProdView.key₁ h)⟩

end Cslib.Crypto.Protocols.DistanceAwareOT
