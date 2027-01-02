/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.PolyTime.RunEncoded
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# Family Inputs, View Encodings and Efficiency Predicates for the GMW Step

This module fixes the word-level interface of the uniform efficiency claims in
`Cslib.Crypto.Protocols.MPC.PolyTime`. A family instance is packaged with its party inputs
(`FamilyRunInput`) or with a coalition's inputs and outputs (`FamilySimInput`), records encoded
injectively as bit lists by `enc_structure`. Party views of `gmwOT14RandomizedProtocol` are
encoded injectively by `encGMWPartyView` (`encGMWPartyViewEmb`), and coalition view tuples
injectively by `encodeCoalitionView` (from injective per-party view embeddings). The named
predicates `Protocol.Family.IsJointRunnerOraclePPT` and `CoalitionSimulator.Family.IsPPT` state
uniform efficiency of a protocol family's centralized joint word-level runner and of a coalition
simulator family, both under injective view (and output) embeddings.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.FamilyRunInput`, `Cslib.Crypto.Protocols.MPC.FamilySimInput`,
  `Cslib.Crypto.Protocols.MPC.encFamilyRunInput`, `Cslib.Crypto.Protocols.MPC.encFamilySimInput`:
  family input records and their injective bit-list encodings.
* `Cslib.Crypto.Protocols.MPC.encGMWPartyView`, `Cslib.Crypto.Protocols.MPC.encGMWPartyViewEmb`,
  `Cslib.Crypto.Protocols.MPC.encodeCoalitionView`: injective word-level view embeddings for
  `gmwOT14RandomizedProtocol` and `gmwOT14RandomizedSim` (with `encodeCoalitionView` producing a
  coalition-view embedding from injective per-party view embeddings).
* `Cslib.Crypto.Protocols.MPC.Protocol.Family.IsJointRunnerOraclePPT`,
  `Cslib.Crypto.Protocols.MPC.CoalitionSimulator.Family.IsPPT`: uniform efficiency of a protocol
  family's centralized joint word-level runner and of a coalition simulator family under injective
  view (and output) embeddings.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.2 (Eq. 7.20, p. 640), Section 7.3.3 (Construction 7.3.7, pp. 643-644),
  Section 7.3.4 (Theorem 7.3.11, p. 648), Section 7.5.1.2 (Definition 7.5.1, Eqs. 7.39-7.40,
  p. 696; p. 697), Section 7.5.2.1 (p. 703), Section 7.5.2.2 (Construction 7.5.8, p. 704),
  Section 7.5.2.3 (Construction 7.5.10, p. 706), and Section 7.5.2.4 (Theorem 7.5.12, p. 707).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp Cslib.Circuits Turing.MultiTapeTM

/-! ### Family input records and `encGMWPartyView` -/

/-- Input record for executing a protocol family: the instance `index : α` and the `n index`-bit
party inputs. -/
structure FamilyRunInput (α : Type) (m : ℕ) (n : α → ℕ) where
  /-- The instance of the family. -/
  index : α
  /-- The party inputs. -/
  inputs : Fin m → BitString (n index)

/-- Input record for running a coalition simulator family: the instance `index : α` with the
coalition's `n index`-bit inputs and `k index`-bit outputs. -/
structure FamilySimInput (α : Type) (m : ℕ) (n k : α → ℕ) (I : Finset (Fin m)) where
  /-- The instance of the family. -/
  index : α
  /-- The coalition's inputs. -/
  inputs : (i : I) → BitString (n index)
  /-- The coalition's outputs. -/
  outputs : (i : I) → BitString (k index)

/-- Pad a coalition-indexed bitstring tuple `vI : (i : I) → BitString len` with `0` outside `I`
and serialize the resulting `m` blocks of width `len` to a `m * len`-bit list. -/
@[expose] def extendCoalitionBits {m len : ℕ} (I : Finset (Fin m)) (vI : (i : I) → BitString len) :
    List Bool :=
  List.ofFn ((Cslib.BitString.blocksEquiv (α := Bool) (m := m) (k := len)).symm
    (GMWCircuit.extendByZero I vI))

/-- Zero-extension and serialization of coalition tuples is injective. -/
theorem extendCoalitionBits_injective {m len : ℕ} (I : Finset (Fin m)) :
    Function.Injective (extendCoalitionBits (len := len) I) := by
  intro u v h
  have h1 := Cslib.BitString.blocksEquiv.symm.injective (List.ofFn_injective h)
  ext ⟨i, hi⟩ j
  have hi_eq := congrFun h1 i
  simp only [GMWCircuit.extendByZero, hi, ↓reduceDIte] at hi_eq
  exact congrFun hi_eq j

section FamilyInputEncodings

variable {α : Type}

/-- Injective bit-list encoding of `FamilyRunInput α m n`: pairs `enc index` with the packed
`m * n index` party input bits `List.ofFn (BitString.blocksEquiv.symm inputs)`. -/
enc_structure encFamilyRunInput (enc : α ↪ List Bool) (m : ℕ) (n : α → ℕ) :
    FamilyRunInput α m n where
  index : enc,
  inputs :
    (fun x : Fin m → BitString (n index) =>
      List.ofFn ((Cslib.BitString.blocksEquiv (α := Bool) (m := m) (k := n index)).symm x))
    using (List.ofFn_injective.comp Cslib.BitString.blocksEquiv.symm.injective)

/-- Injective bit-list encoding of `FamilySimInput α m n k I`: pairs `enc index` with the
zero-extended packed coalition input bits `extendCoalitionBits I inputs` and output bits
`extendCoalitionBits I outputs`. -/
enc_structure encFamilySimInput (enc : α ↪ List Bool) (m : ℕ) (n : α → ℕ) (k : α → ℕ)
    (I : Finset (Fin m)) : FamilySimInput α m n k I where
  index : enc,
  inputs : (extendCoalitionBits (len := n index) I)
    using (extendCoalitionBits_injective (len := n index) I),
  outputs : (extendCoalitionBits (len := k index) I)
    using (extendCoalitionBits_injective (len := k index) I)

end FamilyInputEncodings

/-- Serialize party `i`'s `twoPartyMulProtocol` subcoins along any `sharedMulSpec 2` schedule `sc`:
appends `[c_head 0 h]` at each `.oracle () parties` round where `parties 0 = i`. -/
@[expose] def encOTSubCoins {m : ℕ} :
    (sc : Schedule m (sharedMulSpec 2)) → (i : Fin m) →
      Schedule.SubCoins (spec₁ := sharedMulSpec 2)
        (fun _ : Unit => Fin.cases Bool (fun _ => Unit)) sc i → List Bool
  | [], _, () => []
  | .message _ _ _ :: sc, i, c => encOTSubCoins sc i c
  | .oracle () parties :: sc, i, (c_head, c_tail) =>
    (if h : parties 0 = i then ([c_head 0 h] : List Bool) else []) ++ encOTSubCoins sc i c_tail

/-- Serialize party `i`'s received `ot14Spec` oracle answers along
`Schedule.compose (fun _ => twoPartyMulSchedule) sc`: appends `[r_head 1 h]` at each
`.oracle () parties` round where `parties 1 = i`. -/
@[expose] def encOTOracleAnswers {m : ℕ} :
    (sc : Schedule m (sharedMulSpec 2)) → (i : Fin m) →
      (Schedule.compose (fun _ => twoPartyMulSchedule) sc).Received i → List Bool
  | [], _, () => []
  | .message _ _ _ :: sc, i, (_, r_tail) => encOTOracleAnswers sc i r_tail
  | .oracle () parties :: sc, i, (r_head, r_tail) =>
    (if h : parties 1 = i then ([r_head 1 h] : List Bool) else []) ++ encOTOracleAnswers sc i r_tail

/-- Double schedule composition from `sharedMulSpec m` to `ot14Spec` via `multiPartyMulSchedule m`
and `twoPartyMulSchedule`. -/
abbrev otMulCompose {m : ℕ} (sc : Schedule m (sharedMulSpec m)) :
    Schedule m ot14Spec :=
  Schedule.compose (fun _ => twoPartyMulSchedule)
    (Schedule.compose (fun _ => multiPartyMulSchedule m) sc)

/-- Split a received transcript along `((pairsSchedule L).map (Round.embed parties) ++ rest₁)`
composed with `twoPartyMulSchedule`. -/
@[expose] def splitPairsOTReceived {m : ℕ} {α : Type} (parties : Fin m ↪ Fin m) (i : Fin m) :
    (L : List (OrderedPair m)) → {rest₁ rest₂ : Schedule m (sharedMulSpec 2)} →
      ((Schedule.compose (fun _ => twoPartyMulSchedule) rest₁).Received i →
        (Schedule.compose (fun _ => twoPartyMulSchedule) rest₂).Received i × α) →
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        ((pairsSchedule L).map (Round.embed parties) ++ rest₁)).Received i →
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        ((pairsSchedule L).map (Round.embed parties) ++ rest₂)).Received i × α
  | [], _, _, k, r => k r
  | _ :: L, _, _, k, (r_head, r_tail) =>
    let p := splitPairsOTReceived parties i L k r_tail
    ((r_head, p.1), p.2)

/-- Split a received transcript along `otMulCompose (a ++ b)` into transcripts along
`otMulCompose a` and `otMulCompose b`. -/
@[expose] def splitOTMulCompose {m : ℕ} :
    (a b : Schedule m (sharedMulSpec m)) → (i : Fin m) →
      (otMulCompose (a ++ b)).Received i →
      (otMulCompose a).Received i × (otMulCompose b).Received i
  | [], _, _, r => ((), r)
  | .message _ _ _ :: a, b, i, (r_head, r_tail) =>
    let p := splitOTMulCompose a b i r_tail
    ((r_head, p.1), p.2)
  | .oracle () parties :: a, b, i, r =>
    splitPairsOTReceived parties i (orderedPairs m) (splitOTMulCompose a b i) r

/-- Serialize party `i`'s Step 1 received share messages along
`msgSchedule (BitString N) L`. -/
@[expose] def encPairsMsgReceived {m N : ℕ} (i : Fin m) :
    (L : List (Fin m × Fin m)) →
      (otMulCompose (msgSchedule (spec := sharedMulSpec m) (BitString N) L)).Received i →
      List Bool
  | [], () => []
  | p :: L, (r_head, r_tail) =>
    (if h : i = p.2 then List.ofFn (r_head h) else []) ++ encPairsMsgReceived i L r_tail

/-- Skip one expanded `multiPartyMulSchedule m` block of `ot14Spec` oracle answers. -/
@[expose] def dropPairsOTReceived {m : ℕ} (parties : Fin m ↪ Fin m) (i : Fin m) :
    (L : List (OrderedPair m)) → {rest : Schedule m (sharedMulSpec 2)} →
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        ((pairsSchedule L).map (Round.embed parties) ++ rest)).Received i →
      (Schedule.compose (fun _ => twoPartyMulSchedule) rest).Received i
  | [], _, r => r
  | _ :: L, _, (_, r_tail) => dropPairsOTReceived parties i L r_tail

/-- Serialize party `i`'s received bits along `gatherSchedule m recipient S`. -/
@[expose] def encGatherOTReceived {m : ℕ} (recipient i : Fin m) :
    (S : List (Fin m)) →
      (otMulCompose (GMWCircuit.gatherSchedule m recipient S)).Received i → List Bool
  | [], () => []
  | _ :: S, (r_head, r_tail) =>
    (if h : i = recipient then [r_head h] else []) ++ encGatherOTReceived recipient i S r_tail

/-- Serialize party `i`'s Step 3 received output-share messages along `outCoordsSchedule m L`. -/
@[expose] def encOutCoordsMsgReceived {m k : ℕ} (i : Fin m) :
    (L : List (Fin m × Fin k)) →
      (otMulCompose (GMWCircuit.outCoordsSchedule m L)).Received i → List Bool
  | [], () => []
  | coord :: L, r =>
    let r_after_ot :=
      dropPairsOTReceived (Function.Embedding.refl (Fin m)) i (orderedPairs m) r
    let (r_gather, r_rest) :=
      splitOTMulCompose (GMWCircuit.gatherSchedule m coord.1 (List.finRange m))
        (GMWCircuit.outCoordsSchedule m L) i r_after_ot
    encGatherOTReceived coord.1 i (List.finRange m) r_gather ++
      encOutCoordsMsgReceived i L r_rest

/-- The view word of a `gmwOT14RandomizedProtocol` party from its seven component words: input,
wrapper coins, Step 1 coins, $\text{OT}_1^4$ sender coins, Step 1 received shares,
$\text{OT}_1^4$ answers and Step 3 received shares. -/
@[expose] def gmwViewWord
    (input coins circuitCoins otCoins inShares otAnswers outShares : List Bool) : List Bool :=
  encProd
    (encProd (encProd encBits encBits) (encProd encBits encBits))
    (encProd encBits (encProd encBits encBits))
    (((input, coins), (circuitCoins, otCoins)), (inShares, (otAnswers, outShares)))

/-- Serialize party `i`'s complete `PartyView` in `gmwOT14RandomizedProtocol m coins n k C` to a
`List Bool` encoding:
- `v.input : BitString n`
- `v.coins.1 : BitString coins` (randomized-wrapper coin share)
- `v.coins.2.1.1 : Fin (n + coins) → Fin (m - 1) → Bool` (Step 1 input-sharing coins)
- `encOTSubCoins _ i v.coins.2.2` (Step 2 & Step 3 $\text{OT}_1^4$ sender coins)
- Step 1 received input shares (`encPairsMsgReceived`)
- Step 2 & Step 3 received $\text{OT}_1^4$ receiver answers (`encOTOracleAnswers`)
- Step 3 received output-reconstruction shares (`encOutCoordsMsgReceived`). -/
@[expose] def encGMWPartyView (m coins n k : ℕ)
    (C : Cslib.Circuits.Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m)
    (v : PartyView (fun _ => BitString n)
      (fun j => BitString coins ×
        Schedule.ComposedCoins (spec₁ := sharedMulSpec 2)
          (fun _ : Unit => Fin.cases Bool (fun _ => Unit))
          (Schedule.ComposedCoins (spec₁ := sharedMulSpec m)
            (fun _ : Unit => fun _ => Unit)
            (fun _ => Fin (n + coins) → Fin (m - 1) → Bool)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (Schedule.compose (fun _ => multiPartyMulSchedule m)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) j)
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m)
          (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))) i) :
    List Bool :=
  let N := n + coins
  let D := C.comp (xorPreludeCircuit m n coins)
  let (r_in, r_prog_out) :=
    splitOTMulCompose (GMWCircuit.inputShareSchedule m N)
      (GMWCircuit.progSchedule m D.program ++ GMWCircuit.outputSchedule m k) i v.received
  let (_, r_out) :=
    splitOTMulCompose (GMWCircuit.progSchedule m D.program)
      (GMWCircuit.outputSchedule m k) i r_prog_out
  let (preludeCoins, (circuitCoins, _), otSubCoins) := v.coins
  gmwViewWord (List.ofFn v.input) (List.ofFn preludeCoins)
    (List.ofFn ((Cslib.BitString.blocksEquiv (α := Bool) (m := N) (k := m - 1)).symm circuitCoins))
    (encOTSubCoins _ i otSubCoins) (encPairsMsgReceived i (allPairs m) r_in)
    (encOTOracleAnswers _ i v.received) (encOutCoordsMsgReceived i (GMWCircuit.outCoords m k) r_out)

private theorem subCoins_unit_eq {m : ℕ} {spec₁ : MultiOracleSpec}
    (sc : Schedule m spec₁) (i : Fin m) (a b : Schedule.SubCoins (fun _ _ => Unit) sc i) :
    a = b := by
  induction sc with
  | nil => rfl
  | cons r _ ih =>
    cases r with
    | message _ _ _ => exact ih a b
    | oracle _ _ => exact Prod.ext (funext fun _ => funext fun _ => rfl) (ih a.2 b.2)

private theorem encOTSubCoins_injective {m : ℕ} (sc : Schedule m (sharedMulSpec 2)) (i : Fin m) :
    Function.Injective (encOTSubCoins sc i) := by
  induction sc with
  | nil => exact fun _ _ _ => rfl
  | cons r sc ih =>
    rcases r with _ | ⟨⟨⟩, p⟩
    · exact ih
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      dsimp only [encOTSubCoins] at h
      split_ifs at h with hp
      · obtain ⟨ha, hb⟩ := List.cons_eq_cons.mp h
        exact Prod.ext (funext fun | 0 => funext fun _ => ha | 1 => funext fun _ => rfl) (ih hb)
      · exact Prod.ext
          (funext fun | 0 => funext fun hs => absurd hs hp | 1 => funext fun _ => rfl) (ih h)

private theorem encOTOracleAnswers_length_eq {m : ℕ} (sc : Schedule m (sharedMulSpec 2))
    (i : Fin m)
    (r₁ r₂ : (Schedule.compose (fun _ => twoPartyMulSchedule) sc).Received i) :
    (encOTOracleAnswers sc i r₁).length = (encOTOracleAnswers sc i r₂).length := by
  induction sc with
  | nil => rfl
  | cons r sc ih =>
    rcases r with _ | ⟨⟨⟩, p⟩
    · exact ih r₁.2 r₂.2
    · rcases r₁ with ⟨_, t₁⟩
      rcases r₂ with ⟨_, t₂⟩
      dsimp only [encOTOracleAnswers]
      rw [List.length_append, List.length_append, ih t₁ t₂]
      split_ifs <;> rfl

private theorem encOTOracleAnswers_splitPairs_eq {m : ℕ} {α : Type} (p : Fin m ↪ Fin m) (i : Fin m)
    (L : List (OrderedPair m)) {rest₁ rest₂ : Schedule m (sharedMulSpec 2)}
    (k : (Schedule.compose (fun _ => twoPartyMulSchedule) rest₁).Received i →
      (Schedule.compose (fun _ => twoPartyMulSchedule) rest₂).Received i × α)
    (f : α → List Bool)
    (hk : ∀ r, encOTOracleAnswers rest₁ i r =
      encOTOracleAnswers rest₂ i (k r).1 ++ f (k r).2)
    (r : (Schedule.compose (fun _ => twoPartyMulSchedule)
      ((pairsSchedule L).map (Round.embed p) ++ rest₁)).Received i) :
    encOTOracleAnswers _ i r =
      encOTOracleAnswers _ i (splitPairsOTReceived p i L k r).1 ++
      f (splitPairsOTReceived p i L k r).2 := by
  induction L with
  | nil => exact hk r
  | cons _ L ih =>
    rcases r with ⟨_, r_tail⟩
    dsimp only [pairsSchedule, pairRound, List.map, List.cons_append, Round.embed,
      Schedule.compose, twoPartyMulSchedule, splitPairsOTReceived, encOTOracleAnswers]
    rw [ih r_tail, List.append_assoc]

private theorem encOTOracleAnswers_splitOTMulCompose {m : ℕ}
    (a b : Schedule m (sharedMulSpec m)) (i : Fin m)
    (r : (otMulCompose (a ++ b)).Received i) :
    encOTOracleAnswers _ i r =
      encOTOracleAnswers _ i (splitOTMulCompose a b i r).1 ++
      encOTOracleAnswers _ i (splitOTMulCompose a b i r).2 := by
  induction a with
  | nil => rfl
  | cons rd a ih =>
    rcases rd with _ | ⟨⟨⟩, p⟩
    · exact ih r.2
    · exact encOTOracleAnswers_splitPairs_eq p i (orderedPairs m)
        (splitOTMulCompose a b i) (encOTOracleAnswers _ i) ih r

private theorem splitPairsOTReceived_injective {m : ℕ} {α : Type} (p : Fin m ↪ Fin m) (i : Fin m)
    (L : List (OrderedPair m)) {rest₁ rest₂ : Schedule m (sharedMulSpec 2)}
    {k : (Schedule.compose (fun _ => twoPartyMulSchedule) rest₁).Received i →
      (Schedule.compose (fun _ => twoPartyMulSchedule) rest₂).Received i × α}
    (hk : Function.Injective k) :
    Function.Injective (splitPairsOTReceived p i L k) := by
  induction L with
  | nil => exact hk
  | cons _ L ih =>
    intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
    dsimp only [splitPairsOTReceived] at h
    have h1 := Prod.mk.inj h
    have h2 := Prod.mk.inj h1.1
    exact Prod.ext h2.1 (ih (Prod.ext h2.2 h1.2))

private theorem splitOTMulCompose_injective {m : ℕ} (a b : Schedule m (sharedMulSpec m))
    (i : Fin m) :
    Function.Injective (splitOTMulCompose a b i) := by
  induction a with
  | nil => exact fun _ _ h => congrArg Prod.snd h
  | cons rd a ih =>
    rcases rd with _ | ⟨⟨⟩, p⟩
    · intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
      dsimp only [splitOTMulCompose] at h
      have h1 := Prod.mk.inj h
      have h2 := Prod.mk.inj h1.1
      exact Prod.ext h2.1 (ih (Prod.ext h2.2 h1.2))
    · exact splitPairsOTReceived_injective p i (orderedPairs m) ih

private theorem encPairsMsgReceived_injective {m N : ℕ} (i : Fin m) (L : List (Fin m × Fin m)) :
    Function.Injective (encPairsMsgReceived (N := N) i L) := by
  induction L with
  | nil => exact fun _ _ _ => rfl
  | cons p L ih =>
    intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
    dsimp only [encPairsMsgReceived] at h
    split_ifs at h with hp
    · obtain ⟨ha, ht⟩ := List.append_inj h (by simp only [List.length_ofFn])
      exact Prod.ext (Round.received_message_ext fun _ => List.ofFn_injective ha) (ih ht)
    · exact Prod.ext (Round.received_message_eq_of_ne hp a₁ a₂) (ih h)

private theorem eq_of_encOTOracleAnswers_pairs {m : ℕ} (p : Fin m ↪ Fin m) (i : Fin m)
    (L : List (OrderedPair m)) {rest : Schedule m (sharedMulSpec 2)}
    {r₁ r₂ : (Schedule.compose (fun _ => twoPartyMulSchedule)
      ((pairsSchedule L).map (Round.embed p) ++ rest)).Received i}
    (h : encOTOracleAnswers _ i r₁ = encOTOracleAnswers _ i r₂)
    (hrest : encOTOracleAnswers _ i (dropPairsOTReceived p i L r₁) =
      encOTOracleAnswers _ i (dropPairsOTReceived p i L r₂) →
      dropPairsOTReceived p i L r₁ = dropPairsOTReceived p i L r₂) :
    r₁ = r₂ := by
  induction L with
  | nil => exact hrest h
  | cons _ L ih =>
    rcases r₁ with ⟨a₁, t₁⟩
    rcases r₂ with ⟨a₂, t₂⟩
    dsimp only [pairsSchedule, pairRound, List.map, List.cons_append, Round.embed,
      Schedule.compose, twoPartyMulSchedule, encOTOracleAnswers, dropPairsOTReceived] at h hrest ⊢
    split_ifs at h with hp
    · obtain ⟨ha, ht⟩ := List.cons_eq_cons.mp h
      exact Prod.ext (Round.received_oracle_ext fun | 0, _ => rfl | 1, _ => ha) (ih ht hrest)
    · exact Prod.ext
        (Round.received_oracle_ext fun | 0, _ => rfl | 1, hs => absurd hs hp) (ih h hrest)

private theorem encOTOracleAnswers_prog_injective {m inputCount g : ℕ}
    (prog : Program Boolean.signature inputCount g) (i : Fin m) :
    Function.Injective (encOTOracleAnswers
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (GMWCircuit.progSchedule m prog)) i) :=
  by
  induction prog with
  | empty => exact fun _ _ _ => rfl
  | gate p line ih =>
    intro r₁ r₂ h
    rw [encOTOracleAnswers_splitOTMulCompose, encOTOracleAnswers_splitOTMulCompose] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (encOTOracleAnswers_length_eq _ i _ _)
    refine splitOTMulCompose_injective _ _ i (Prod.ext (ih h1) ?_)
    rcases line with ⟨op, _⟩
    cases op with
    | const _ => rfl
    | not => rfl
    | and => exact eq_of_encOTOracleAnswers_pairs _ i (orderedPairs m) h2 fun _ => rfl
    | or => exact eq_of_encOTOracleAnswers_pairs _ i (orderedPairs m) h2 fun _ => rfl

private theorem encGatherOTReceived_length_eq {m : ℕ} (recipient i : Fin m) (S : List (Fin m))
    (r₁ r₂ : (otMulCompose (GMWCircuit.gatherSchedule m recipient S)).Received i) :
    (encGatherOTReceived recipient i S r₁).length =
      (encGatherOTReceived recipient i S r₂).length := by
  induction S with
  | nil => rfl
  | cons _ S ih =>
    rcases r₁ with ⟨_, t₁⟩
    rcases r₂ with ⟨_, t₂⟩
    dsimp only [encGatherOTReceived]
    rw [List.length_append, List.length_append, ih t₁ t₂]
    split_ifs <;> rfl

private theorem encGatherOTReceived_injective {m : ℕ} (recipient i : Fin m) (S : List (Fin m)) :
    Function.Injective (encGatherOTReceived recipient i S) := by
  induction S with
  | nil => exact fun _ _ _ => rfl
  | cons _ S ih =>
    intro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
    dsimp only [encGatherOTReceived] at h
    split_ifs at h with hp
    · obtain ⟨ha, ht⟩ := List.cons_eq_cons.mp h
      exact Prod.ext (Round.received_message_ext fun _ => ha) (ih ht)
    · exact Prod.ext (Round.received_message_eq_of_ne hp a₁ a₂) (ih h)

private theorem encOutCoords_injective {m k : ℕ} (i : Fin m) (L : List (Fin m × Fin k))
    {r₁ r₂ : (otMulCompose (GMWCircuit.outCoordsSchedule m L)).Received i}
    (hot : encOTOracleAnswers _ i r₁ = encOTOracleAnswers _ i r₂)
    (hmsg : encOutCoordsMsgReceived i L r₁ = encOutCoordsMsgReceived i L r₂) :
    r₁ = r₂ := by
  induction L with
  | nil => rfl
  | cons coord L ih =>
    refine eq_of_encOTOracleAnswers_pairs _ i (orderedPairs m) hot fun hot' => ?_
    dsimp only [encOutCoordsMsgReceived] at hmsg
    obtain ⟨hg, hr⟩ := List.append_inj hmsg (encGatherOTReceived_length_eq coord.1 i _ _ _)
    change encOTOracleAnswers
      (Schedule.compose (fun _ => multiPartyMulSchedule m)
        (GMWCircuit.gatherSchedule m coord.1 (List.finRange m) ++
          GMWCircuit.outCoordsSchedule m L)) i _ =
      encOTOracleAnswers
        (Schedule.compose (fun _ => multiPartyMulSchedule m)
          (GMWCircuit.gatherSchedule m coord.1 (List.finRange m) ++
            GMWCircuit.outCoordsSchedule m L)) i _ at hot'
    rw [encOTOracleAnswers_splitOTMulCompose, encOTOracleAnswers_splitOTMulCompose] at hot'
    obtain ⟨_, hrot⟩ := List.append_inj hot' (encOTOracleAnswers_length_eq _ i _ _)
    exact splitOTMulCompose_injective _ _ i
      (Prod.ext (encGatherOTReceived_injective coord.1 i _ hg) (ih hrot hr))

/-- `encGMWPartyView` is injective on every party's `PartyView`. -/
theorem encGMWPartyView_injective (m coins n k : ℕ)
    (C : Cslib.Circuits.Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    Function.Injective (encGMWPartyView m coins n k C i) := by
  intro v₁ v₂ h
  have hword := (encProd (encProd (encProd encBits encBits) (encProd encBits encBits))
    (encProd encBits (encProd encBits encBits))).injective h
  simp only [Prod.mk.injEq] at hword
  obtain ⟨⟨⟨hin, hpre⟩, ⟨hcirc, hotc⟩⟩, ⟨hrin, hotAll, hrout⟩⟩ := hword
  simp only [gmwCircuitSchedule, encOTOracleAnswers_splitOTMulCompose] at hotAll
  obtain ⟨_, hotPO⟩ := List.append_inj hotAll (encOTOracleAnswers_length_eq _ i _ _)
  obtain ⟨hotP, hotO⟩ := List.append_inj hotPO (encOTOracleAnswers_length_eq _ i _ _)
  exact PartyView.ext (List.ofFn_injective hin)
    (Prod.ext (List.ofFn_injective hpre)
      (Prod.ext (Prod.ext (Cslib.BitString.blocksEquiv.symm.injective (List.ofFn_injective hcirc))
        (subCoins_unit_eq _ i _ _)) (encOTSubCoins_injective _ i hotc)))
    (splitOTMulCompose_injective _ _ i (Prod.ext (encPairsMsgReceived_injective i _ hrin)
      (splitOTMulCompose_injective _ _ i
        (Prod.ext (encOTOracleAnswers_prog_injective _ i hotP)
          (encOutCoords_injective i _ hotO hrout)))))

/-- Injective bit-list embedding of a `gmwOT14RandomizedProtocol` party's `PartyView`,
packaging `encGMWPartyView` with `encGMWPartyView_injective`. -/
@[expose] def encGMWPartyViewEmb (m coins n k : ℕ)
    (C : Cslib.Circuits.Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    PartyView (fun _ => BitString n)
      (fun j => BitString coins ×
        Schedule.ComposedCoins (spec₁ := sharedMulSpec 2)
          (fun _ : Unit => Fin.cases Bool (fun _ => Unit))
          (Schedule.ComposedCoins (spec₁ := sharedMulSpec m)
            (fun _ : Unit => fun _ => Unit)
            (fun _ => Fin (n + coins) → Fin (m - 1) → Bool)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (Schedule.compose (fun _ => multiPartyMulSchedule m)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) j)
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m)
          (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))) i ↪
      List Bool :=
  ⟨encGMWPartyView m coins n k C i, encGMWPartyView_injective m coins n k C i⟩

/-- Injective bit-list embedding of a coalition view tuple
`vI : (i : I) → PartyView In Coins sc i.1` from injective per-party view embeddings `encView`,
listing `encView i (vI ⟨i, hi⟩)` for `i ∈ I` and `[]` for `i ∉ I`. -/
@[expose] def encodeCoalitionView {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins : Fin m → Type}
    (encView : (i : Fin m) → PartyView In Coins sc i ↪ List Bool)
    (I : Finset (Fin m)) : ((i : I) → PartyView In Coins sc i.val) ↪ List Bool where
  toFun vI :=
    encList encBits
      ((List.finRange m).map fun i => if hi : i ∈ I then encView i (vI ⟨i, hi⟩) else [])
  inj' v₁ v₂ h := by
    have hmap := (encList encBits).injective h
    funext ⟨i, hi⟩
    have hget := congrArg (fun l => l[i.val]?) hmap
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by simp : i.val < (List.finRange m).length),
      List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some, Option.some.injEq, hi,
      ↓reduceDIte] at hget
    exact (encView i).injective hget

/-! ### Named efficiency predicates for protocol and simulator families -/

/-- A family of `m`-party $\text{OT}_1^4$-hybrid protocols `proto a`, indexed by `a : α` with
`n a`-bit party inputs, has a uniform oracle-PPT **centralized joint word-level runner**: the
centralized runner `Protocol.runEncoded`, with party views encoded by injective embeddings
`encView a` and outputs by injective embeddings `encOut a`, is `Cslib.Probability.IsOraclePPTOn`
over the family input encoding `encFamilyRunInput enc m n`. One machine and clock receive all `m`
parties' inputs together and serve every instance. This certifies only the centralized joint runner
and falls short of separate per-party local PPT next-message and output strategies. -/
@[expose] def Protocol.Family.IsJointRunnerOraclePPT {α : Type} (enc : α ↪ List Bool) (m : ℕ)
    (n : α → ℕ) {sc : α → Schedule m ot14Spec} {Coins Out : α → Fin m → Type}
    (proto : (a : α) → Protocol m ot14Spec (sc a) (fun _ => BitString (n a)) (Coins a) (Out a))
    (encView : (a : α) → (i : Fin m) →
      PartyView (fun _ => BitString (n a)) (Coins a) (sc a) i ↪ List Bool)
    (encOut : (a : α) → (i : Fin m) → Out a i ↪ List Bool) : Prop :=
  Cslib.Probability.IsOraclePPTOn (encFamilyRunInput enc m n) encBits
    fun inp => (proto inp.index).runEncoded (fun i => encView inp.index i)
      (fun i => encOut inp.index i) inp.inputs

/-- A family of coalition-`I` simulators `S a`, indexed by `a : α` with `n a`-bit party inputs and
`k a`-bit party outputs, is uniformly PPT under injective per-party view embeddings `encView a`: on
the family input encoding `encFamilySimInput enc m n k I`, sampling the simulated coalition views
and encoding them with `encodeCoalitionView (encView a) I` is `Cslib.Probability.IsPPTOn`. -/
@[expose] def CoalitionSimulator.Family.IsPPT {α : Type} (enc : α ↪ List Bool) (m : ℕ)
    (n k : α → ℕ) {spec : MultiOracleSpec} {sc : α → Schedule m spec} {Coins : α → Fin m → Type}
    (I : Finset (Fin m))
    (encView : (a : α) → (i : Fin m) →
      PartyView (fun _ => BitString (n a)) (Coins a) (sc a) i ↪ List Bool)
    (S : (a : α) →
      CoalitionSimulator (sc a) (fun _ => BitString (n a)) (Coins a) (fun _ => BitString (k a)) I) :
    Prop :=
  Cslib.Probability.IsPPTOn (encFamilySimInput enc m n k I) encBits
    fun inp => encodeCoalitionView (encView inp.index) I <$> S inp.index inp.inputs inp.outputs

end Cslib.Crypto.Protocols.MPC
