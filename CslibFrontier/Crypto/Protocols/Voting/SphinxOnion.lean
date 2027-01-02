/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.UniformRelabel

/-!
# Algebraic Sphinx Layered Onion Routing and Idealized Uniform-Key Unlinkability

This module formalizes an algebraic and exact-`PMF` model of fixed-length `L`-slot Sphinx layered
onion routing motivated by [DanezisGoldberg2009] and [CamenischLysyanskaya2005]:

* **Fixed-shape headers with embedded next-hop MACs**: each `SphinxHeader` carries a blinded group
  element `groupElem`, an `L`-slot routing vector `routingInfo : Fin L → SphinxSlot Slot Tag` where
  each entry pairs a routing instruction `node : Slot` with the next hop's header tag
  `nextMac : Tag`, and a per-hop header MAC `mac : Tag`.
* **Per-hop payload permutations and exit zero-prefix integrity**: `SphinxHopKey` carries an
  arbitrary permutation `payloadPerm : Equiv.Perm Payload` (modeling Sphinx's wide-block PRP rather
  than a linearly malleable additive mask), paired with an explicit `0^κ` exit-prefix integrity
  check (`prependZeroPrefix`, `hasZeroPrefix`) and aborting verified multi-hop peeling
  (`peelRouteVerified`) that rejects on the first failed header MAC or exit payload integrity
  failure.
* **Header-authenticating `verifyHopMac`, masked trailing slots, and Sphinx filler**:
  `sphinxWrapHop` computes the header tag `macFn key.macKey α' maskedRoute` over the full masked
  header `(groupElem, routingInfo)` and embeds the inner packet's `header.mac` inside slot `0`.
  `wrapOnion` precomputes the `k`-hop trailing filler `sphinxFiller` (`k ≤ L`) while preserving the
  caller's `L - k` inner padding entries `pkt.header.routingInfo[0 .. L - k - 1]` so all `L - k`
  trailing outer slots `[k, L)` remain masked by every hop's `routeMask` layer
  (`wrapOnion_trailing_routingInfo`). Multi-hop wrapping and peeling recover the payload
  (`peelRoute_wrapOnion_payload`), group element (`peelRoute_wrapOnion_groupElem`), final MAC
  (`peelRoute_wrapOnion_mac`), ordered routing instructions (`peelRoute_wrapOnion_routing`),
  per-hop MAC verification (`peelRoute_wrapOnion_verifyMacs`), and aborting verified peeling
  (`peelRouteVerified_wrapOnion`).
* **Materialized `O(k * L)` compiled execution**: `@[csimp]` `Vector`/`Array`-backed implementations
  (`sphinxWrapHopImpl`, `sphinxPeelHopImpl`, `wrapOnionImpl`, `peelRouteImpl`,
  `peelRouteSlotsVecImpl`, `peelRouteVerifyMacsVecImpl`, `peelRouteVerifiedImpl`) eliminate stacked
  `routingInfo` / `routeTail` closures and LCNF arity-lifted re-peeling.
* **Idealized `groupElem`-keyed uniform-key hop unlinkability**: `idealSphinxHopDist` draws a
  uniform shuffle `π : Equiv.Perm (Fin n)` and a uniform key table keyed by `pkt.header.groupElem`
  (without unused `MacKey` sampling), outputting `(extractHopSlot, sphinxPeelHop)` per packet.
  For any two batches with distinct nonzero `groupElem` values (`Function.Injective`),
  `idealSphinxHopDist_eq` holds pointwise for every fixed `π` and yields `Game.advantage = 0`
  (`idealSphinx_onionUnlinkability_advantage_zero`,
  `idealSphinx_onionUnlinkability_indistinguishableWithin`); when distinctness is violated by a
  replayed packet `![p, p]` against `![p, qPkt]`, `idealSphinx_replay_advantage_pos` witnesses
  strictly positive distinguishing advantage.

## Model and scope

All theorems in this module are **algebraic or idealized uniform-key steps**, not the computational
DDH/PRF/PRP/MAC security endpoints of [DanezisGoldberg2009] or [CamenischLysyanskaya2005]:

* Per-hop blinding scalars, stream masks, padding slots, and payload permutations in
  `idealSphinxHopDist` are sampled from a uniform random table indexed by `pkt.header.groupElem`
  rather than derived from Diffie-Hellman shared secrets `α^x` via a PRF, wide-block PRP (such as
  Lioness), or random oracle. Computational DDH/PRF/PRP reductions and EUF-CMA unforgeability of
  `macFn` are out of scope.
* `idealSphinxHopDist` models an idealized single-hop batch peel without internal `verifyHopMac`
  enforcement, replay-tag state tables, or coupling to `wrapOnion` / corrupt downstream hop keys:
  zero advantage in `idealSphinxHopDist_eq` explicitly requires distinct nonzero `groupElem`
  headers (`Function.Injective`), while `idealSphinx_replay_advantage_pos` witnesses the replay
  distinguisher when duplicate `groupElem` headers are submitted without replay dropping.
* `onionUnlinkabilityGame` is an idealized `Game`-based single-hop batch distinguishability
  experiment (not the full UC or multi-hop active Sphinx experiment of [DanezisGoldberg2009]).
* Boundary checks: `brokenOnion_unlinkability_advantage_one` gives an exact `Game.advantage = 1`
  witness for an identity hop (`PMF.pure`), `idealSphinx_replay_advantage_pos` gives a strictly
  positive advantage witness for duplicate replays under `idealSphinxHopDist`, and inline
  `private example` checks over `ZMod 5` verify distinct-header non-vacuity, replay separation,
  trailing-slot masking, non-additive payload permutation round-trip, and exit-prefix tamper
  rejection.

## Main definitions

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxSlot`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHeader`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxPacket`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHopKey`: Sphinx onion domain structures.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.prependZeroPrefix`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.hasZeroPrefix`: exit `0^κ` redundancy-prefix framing
  and integrity check.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxWrapHop`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxPeelHop`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.extractHopSlot`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxFillerFrom`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxFiller`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnionLayers`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnion`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteSlotsVec`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteSlots`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerifyMacsVec`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerifyMacs`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerified`: algebraic Sphinx wrapping,
  filler propagation, peeling, header MAC verification, and aborting exit-checked peeling.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxWrapHopImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxPeelHopImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnionImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteSlotsVecImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerifyMacsVecImpl`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerifiedImpl`: `Vector`/`Array`-materialized
  `@[csimp]` compiler implementations running in `O(k * L)` time.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinxHopDist`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.onionUnlinkabilityGame`: idealized `groupElem`-keyed
  uniform-key Sphinx hop distribution and unlinkability experiment.

## Main results

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac_wrapHop`: algebraic single-hop header
  MAC completeness.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.hasZeroPrefix_prependZeroPrefix`: exit `0^κ` prefix
  completeness.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnion_trailing_routingInfo`: every trailing outer
  slot `j ≥ k` (`k ≤ L`) is masked by all `k` hops' `routeMask` layers.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_payload`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_groupElem`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_mac`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_routing`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_verifyMacs`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerified_wrapOnion`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerified_eq_none_of_bad_exit`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerified_eq_none_of_bad_mac`: algebraic
  multi-hop correctness and abort-on-tamper theorems.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinxHopDist_eq`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinx_onionUnlinkability_advantage_zero`,
  `idealSphinx_onionUnlinkability_indistinguishableWithin`:
  idealized uniform-key `0`-advantage Sphinx hop unlinkability for distinct nonzero headers.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinx_replay_advantage_pos`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.brokenOnion_unlinkability_advantage_one`: boundary
  distinguishing witnesses for duplicate replays and identity hops.

## References

* [J. Camenisch, A. Lysyanskaya, *A Formal Treatment of Onion Routing*,
  CRYPTO 2005][CamenischLysyanskaya2005].
* [G. Danezis, I. Goldberg, *Sphinx: A Compact and Provably Secure Mix Format*,
  IEEE S&P 2009][DanezisGoldberg2009].
-/

public section

namespace Cslib.Crypto.Protocols.Voting.SphinxOnion

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Sphinx onion routing domain structures -/

/-- A single fixed-width Sphinx routing-vector slot pairing a hop routing instruction `node` with
the next hop's header authentication tag `nextMac`. -/
@[ext]
structure SphinxSlot (Slot Tag : Type*) where
  /-- Routing instruction / next-hop identifier at this slot. -/
  node : Slot
  /-- Header authentication tag carried inside the masked routing vector for the next hop. -/
  nextMac : Tag

namespace SphinxSlot

/-- Equivalence unpacking `SphinxSlot` into a pair `(node, nextMac)`. -/
@[expose] def equivProd {Slot Tag : Type*} : SphinxSlot Slot Tag ≃ Slot × Tag where
  toFun s := (s.node, s.nextMac)
  invFun
    | (n, t) => ⟨n, t⟩
  left_inv _ := rfl
  right_inv
    | (_, _) => rfl

/-- Finitely many `SphinxSlot` entries when `Slot` and `Tag` are finite. -/
instance instFintype {Slot Tag : Type*} [Fintype Slot] [Fintype Tag] :
    Fintype (SphinxSlot Slot Tag) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Nonemptiness of `SphinxSlot` when `Slot` and `Tag` are nonempty. -/
instance instNonempty {Slot Tag : Type*} [Nonempty Slot] [Nonempty Tag] :
    Nonempty (SphinxSlot Slot Tag) :=
  ⟨⟨Classical.arbitrary Slot, Classical.arbitrary Tag⟩⟩

/-- Componentwise addition on `SphinxSlot` for stream masking. -/
instance instAdd {Slot Tag : Type*} [Add Slot] [Add Tag] : Add (SphinxSlot Slot Tag) :=
  ⟨fun a b => ⟨a.node + b.node, a.nextMac + b.nextMac⟩⟩

/-- Zero `SphinxSlot`. -/
instance instZero {Slot Tag : Type*} [Zero Slot] [Zero Tag] : Zero (SphinxSlot Slot Tag) :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise negation on `SphinxSlot`. -/
instance instNeg {Slot Tag : Type*} [Neg Slot] [Neg Tag] : Neg (SphinxSlot Slot Tag) :=
  ⟨fun a => ⟨-a.node, -a.nextMac⟩⟩

/-- Componentwise subtraction on `SphinxSlot` for stream unmasking. -/
instance instSub {Slot Tag : Type*} [Sub Slot] [Sub Tag] : Sub (SphinxSlot Slot Tag) :=
  ⟨fun a b => ⟨a.node - b.node, a.nextMac - b.nextMac⟩⟩

/-- Componentwise `AddCommGroup` structure on `SphinxSlot`. -/
instance instAddCommGroup {Slot Tag : Type*} [AddCommGroup Slot] [AddCommGroup Tag] :
    AddCommGroup (SphinxSlot Slot Tag) where
  add_assoc a b c := SphinxSlot.ext (add_assoc a.node b.node c.node)
    (add_assoc a.nextMac b.nextMac c.nextMac)
  zero_add a := SphinxSlot.ext (zero_add a.node) (zero_add a.nextMac)
  add_zero a := SphinxSlot.ext (add_zero a.node) (add_zero a.nextMac)
  add_comm a b := SphinxSlot.ext (add_comm a.node b.node) (add_comm a.nextMac b.nextMac)
  neg_add_cancel a := SphinxSlot.ext (neg_add_cancel a.node) (neg_add_cancel a.nextMac)
  sub_eq_add_neg a b := SphinxSlot.ext (sub_eq_add_neg a.node b.node)
    (sub_eq_add_neg a.nextMac b.nextMac)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `node` projection of `SphinxSlot` addition. -/
@[simp, scoped grind =]
theorem add_node {Slot Tag : Type*} [Add Slot] [Add Tag] (a b : SphinxSlot Slot Tag) :
    (a + b).node = a.node + b.node := rfl

/-- `nextMac` projection of `SphinxSlot` addition. -/
@[simp, scoped grind =]
theorem add_nextMac {Slot Tag : Type*} [Add Slot] [Add Tag] (a b : SphinxSlot Slot Tag) :
    (a + b).nextMac = a.nextMac + b.nextMac := rfl

/-- `node` projection of `SphinxSlot` subtraction. -/
@[simp, scoped grind =]
theorem sub_node {Slot Tag : Type*} [Sub Slot] [Sub Tag] (a b : SphinxSlot Slot Tag) :
    (a - b).node = a.node - b.node := rfl

/-- `nextMac` projection of `SphinxSlot` subtraction. -/
@[simp, scoped grind =]
theorem sub_nextMac {Slot Tag : Type*} [Sub Slot] [Sub Tag] (a b : SphinxSlot Slot Tag) :
    (a - b).nextMac = a.nextMac - b.nextMac := rfl

end SphinxSlot

/-- Fixed-shape `L`-slot Sphinx packet header (after [DanezisGoldberg2009]): carries a blinded
group element `groupElem`, an `L`-slot routing vector `routingInfo` whose length `L` stays constant
across hops, and a per-hop MAC `mac`. -/
@[ext]
structure SphinxHeader (GroupElem RoutingSlot Tag : Type*) (L : ℕ) where
  /-- Blinded ephemeral group element `α_i`, updated at each hop by scalar blinding. -/
  groupElem : GroupElem
  /-- Fixed-length `L`-slot routing vector shifted left and re-padded at every hop. -/
  routingInfo : Fin L → RoutingSlot
  /-- Per-hop authentication tag verifying `(groupElem, routingInfo)`. -/
  mac : Tag

/-- A complete Sphinx onion packet pairing a constant-shape header with a layered-encrypted
payload. -/
@[ext]
structure SphinxPacket (GroupElem RoutingSlot Tag Payload : Type*) (L : ℕ) where
  /-- Constant-length Sphinx routing header. -/
  header : SphinxHeader GroupElem RoutingSlot Tag L
  /-- Layered-encrypted payload body. -/
  payload : Payload

/-- A `k`-hop Sphinx route specifying the ordered sequence of mix nodes and per-hop shared keys. -/
@[ext]
structure SphinxRoute (NodeId Key : Type*) (k : ℕ) where
  /-- Ordered sequence of `k` routing instructions / mix node identifiers along the path. -/
  hops : Fin k → NodeId
  /-- Per-hop blinding, stream-masking, MAC, and payload-PRP keys shared with hop `i`. -/
  sharedKeys : Fin k → Key

/-- Per-hop Sphinx key bundle for an additive `ZMod q`-module header group, `L`-slot routing
vector (`SphinxSlot Slot Tag`), MAC key type `MacKey`, and payload type `Payload` encrypted via a
per-hop permutation `payloadPerm : Equiv.Perm Payload`. -/
@[ext]
structure SphinxHopKey (q L : ℕ) (MacKey Slot Tag Payload : Type*) where
  /-- Invertible group blinding factor `b ∈ (ZMod q)ˣ` applied as `b • α` when peeling. -/
  blinding : (ZMod q)ˣ
  /-- Per-hop stream mask added to all `L` routing entries when wrapping and subtracted on peel. -/
  routeMask : Fin L → SphinxSlot Slot Tag
  /-- Fresh padding entry appended at position `L - 1` after shifting left on peel. -/
  padSlot : SphinxSlot Slot Tag
  /-- Per-hop MAC key used to authenticate `(groupElem, routingInfo)`. -/
  macKey : MacKey
  /-- Per-hop payload permutation applied on wrap and inverted via `.symm` on peel. -/
  payloadPerm : Equiv.Perm Payload

/-- Equivalence unpacking `SphinxHopKey` into a nested product of its five components. -/
@[expose] def SphinxHopKey.equivProd {q L : ℕ} {MacKey Slot Tag Payload : Type*} :
    SphinxHopKey q L MacKey Slot Tag Payload ≃
      (ZMod q)ˣ × (Fin L → SphinxSlot Slot Tag) × SphinxSlot Slot Tag × MacKey ×
        Equiv.Perm Payload where
  toFun k := (k.blinding, k.routeMask, k.padSlot, k.macKey, k.payloadPerm)
  invFun
    | (b, rm, pad, mkey, pp) => ⟨b, rm, pad, mkey, pp⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _, _, _) => rfl

/-- Finitely many Sphinx hop keys when the modulus is nonzero and component types are finite. -/
instance SphinxHopKey.instFintype {q L : ℕ} {MacKey Slot Tag Payload : Type*} [NeZero q]
    [Fintype MacKey] [Fintype Slot] [Fintype Tag] [Fintype Payload] [DecidableEq Payload] :
    Fintype (SphinxHopKey q L MacKey Slot Tag Payload) :=
  Fintype.ofEquiv _ SphinxHopKey.equivProd.symm

/-- Nonemptiness of `SphinxHopKey` whenever `MacKey`, `Slot`, and `Tag` are nonempty. -/
instance SphinxHopKey.instNonempty {q L : ℕ} {MacKey Slot Tag Payload : Type*}
    [Nonempty MacKey] [Nonempty Slot] [Nonempty Tag] :
    Nonempty (SphinxHopKey q L MacKey Slot Tag Payload) :=
  ⟨⟨1, fun _ => Classical.arbitrary _, Classical.arbitrary _,
    Classical.arbitrary MacKey, Equiv.refl Payload⟩⟩

/-! ### Fixed-length routing slot shifts and exit integrity prefix -/

/-- Insert `head` at slot `0` and shift existing routing slots right by one, keeping fixed length
`L` (discarding slot `L - 1`). -/
@[expose] def shiftRight {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val = 0 then head else r ⟨j.val - 1, by omega⟩

/-- Shift routing slots left by one (dropping slot `0`) and append `pad` at slot `L - 1`,
preserving fixed length `L`. -/
@[expose] def shiftLeftPad {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val + 1 < L then r ⟨j.val + 1, h⟩ else pad

/-- Reading slot `0` of `shiftRight head r` returns `head`. -/
@[simp, scoped grind =]
theorem shiftRight_zero {α : Type*} {L : ℕ} (hL : 0 < L) (head : α) (r : Fin L → α) :
    shiftRight head r ⟨0, hL⟩ = head := rfl

/-- Reading slot `i + 1` of `shiftRight head r` returns `r i`. -/
@[scoped grind =]
theorem shiftRight_succ {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftRight head r ⟨i + 1, hi⟩ = r ⟨i, by omega⟩ := by
  simp only [shiftRight, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

/-- Reading slot `i` (`i + 1 < L`) of `shiftLeftPad pad r` returns `r (i + 1)`. -/
@[scoped grind =]
theorem shiftLeftPad_lt {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftLeftPad pad r ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ := by
  simp only [shiftLeftPad, hi, ↓reduceDIte]

/-- Reading the final slot `L - 1` of `shiftLeftPad pad r` returns `pad`. -/
@[scoped grind =]
theorem shiftLeftPad_last {α : Type*} {L : ℕ} (hL : 0 < L) (pad : α) (r : Fin L → α) :
    shiftLeftPad pad r ⟨L - 1, by omega⟩ = pad := by
  have hnot : ¬ (L - 1 + 1 < L) := by omega
  simp only [shiftLeftPad, hnot, ↓reduceDIte]

/-- Shifting right and then shifting left recovers every slot `j` strictly before the end
(`j.val + 1 < L`). -/
@[scoped grind =]
theorem shiftLeftPad_shiftRight {α : Type*} {L : ℕ} (pad head : α) (r : Fin L → α) (j : Fin L)
    (hj : j.val + 1 < L) :
    shiftLeftPad pad (shiftRight head r) j = r j := by
  simp only [shiftLeftPad, hj, ↓reduceDIte, shiftRight, Nat.succ_ne_zero, Nat.add_sub_cancel,
    Fin.eta]

/-- Prepend a `κ`-element zero integrity prefix (`0^κ`, after [DanezisGoldberg2009])
to an `m`-element message body. -/
@[expose] def prependZeroPrefix {κ m : ℕ} {α : Type*} [Zero α] (body : Fin m → α) :
    Fin (κ + m) → α :=
  Fin.addCases (fun _ => 0) body

/-- Exit-node integrity check verifying that the leading `κ` entries of a `(κ + m)`-element payload
are all zero (`0^κ` redundancy tag). -/
@[expose] def hasZeroPrefix {κ m : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (payload : Fin (κ + m) → α) : Bool :=
  decide (∀ i : Fin κ, payload (Fin.castAdd m i) = 0)

/-- Any payload constructed via `prependZeroPrefix` passes `hasZeroPrefix`. -/
@[simp, scoped grind =]
theorem hasZeroPrefix_prependZeroPrefix {κ m : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (body : Fin m → α) :
    hasZeroPrefix (prependZeroPrefix (κ := κ) body) = true :=
  decide_eq_true_iff.mpr Fin.addCases_left

/-! ### Multi-hop Sphinx algebra, trailing-slot masking, and aborting verification -/

section SphinxAlgebra

variable {q L : ℕ} {G MacKey Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Tag]

/-- Single-hop routing-vector peel: unmask all `L` entries with `key.routeMask`, shift left by one,
and append `key.padSlot` at index `L - 1`. -/
@[expose] def peelRouting (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (r : Fin L → SphinxSlot Slot Tag) : Fin L → SphinxSlot Slot Tag :=
  shiftLeftPad key.padSlot (fun j => r j - key.routeMask j)

/-- Single-hop Sphinx packet peel: blinds `groupElem` by `key.blinding`, peels `routingInfo` via
`peelRouting`, extracts the next hop's MAC from unmasked slot `0`, and applies
`key.payloadPerm.symm` to `payload`. -/
@[expose] def sphinxPeelHop (hL : 0 < L) (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  ⟨⟨key.blinding • pkt.header.groupElem,
    peelRouting key pkt.header.routingInfo,
    (pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩).nextMac⟩,
    key.payloadPerm.symm pkt.payload⟩

/-- Single-hop Sphinx packet wrap (algebraic step after [DanezisGoldberg2009]): applies inverse
blinding `b⁻¹ • α`, inserts `⟨slot, pkt.header.mac⟩` at index `0` via `shiftRight`, masks all `L`
entries with `key.routeMask`, authenticates the resulting masked header `(α', maskedRoute)` via
`macFn key.macKey`, and encrypts `payload` with `key.payloadPerm`. -/
@[expose] def sphinxWrapHop (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let α' := key.blinding⁻¹ • pkt.header.groupElem
  let maskedRoute : Fin L → SphinxSlot Slot Tag :=
    fun j => shiftRight ⟨slot, pkt.header.mac⟩ pkt.header.routingInfo j + key.routeMask j
  ⟨⟨α', maskedRoute, macFn key.macKey α' maskedRoute⟩, key.payloadPerm pkt.payload⟩

/-- Extract the active hop routing instruction at slot `0` by unmasking `routingInfo 0`. -/
@[expose] def extractHopSlot (hL : 0 < L) (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Slot :=
  (pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩).node

/-- Verify the per-hop header MAC `pkt.header.mac` over the full incoming masked header
`(pkt.header.groupElem, pkt.header.routingInfo)` using `macFn key.macKey`. -/
@[expose] def verifyHopMac [DecidableEq Tag]
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Bool :=
  decide (pkt.header.mac = macFn key.macKey pkt.header.groupElem pkt.header.routingInfo)

/-- Algebraic single-hop MAC completeness step: wrapping a packet under `macFn` installs the exact
header authentication tag checked by `verifyHopMac`. -/
@[simp, scoped grind =]
theorem verifyHopMac_wrapHop [DecidableEq Tag]
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    verifyHopMac macFn key (sphinxWrapHop macFn key slot pkt) = true := by
  simp only [verifyHopMac, sphinxWrapHop, decide_true]

/-- Single-hop round-trip on the group element: `sphinxPeelHop` cancels `sphinxWrapHop`'s inverse
blinding. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_groupElem (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.groupElem =
      pkt.header.groupElem := by
  simp only [sphinxWrapHop, sphinxPeelHop, Units.smul_def, smul_smul, Units.mul_inv, one_smul]

/-- Single-hop round-trip on the payload: `sphinxPeelHop` inverts `sphinxWrapHop`'s payload
permutation. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_payload (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).payload = pkt.payload := by
  simp only [sphinxWrapHop, sphinxPeelHop, Equiv.symm_apply_apply]

/-- Single-hop round-trip on the next-hop MAC: `sphinxPeelHop` recovers `pkt.header.mac` from
unmasked slot `0`. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_mac (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.mac = pkt.header.mac := by
  simp only [sphinxWrapHop, sphinxPeelHop, shiftRight_zero, add_sub_cancel_right]

/-- Single-hop routing instruction recovery: unmasking slot `0` after `sphinxWrapHop` returns
`slot`. -/
@[simp, scoped grind =]
theorem extractHopSlot_wrapHop (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    extractHopSlot hL key (sphinxWrapHop macFn key slot pkt) = slot := by
  simp only [extractHopSlot, sphinxWrapHop, shiftRight_zero, add_sub_cancel_right]

/-- Single-hop routing tail recovery: for every slot `j` with `j.val + 1 < L`, peeling a wrapped
packet restores `pkt.header.routingInfo j`. -/
@[scoped grind =]
theorem peelHop_wrapHop_routingInfo (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (j : Fin L) (hj : j.val + 1 < L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.routingInfo j =
      pkt.header.routingInfo j := by
  simp only [sphinxWrapHop, sphinxPeelHop, peelRouting, add_sub_cancel_right]
  exact shiftLeftPad_shiftRight key.padSlot ⟨slot, pkt.header.mac⟩ pkt.header.routingInfo j hj

/-- Drop the first hop of a `(k + 1)`-hop `SphinxRoute`. -/
@[expose] def routeTail {NodeId Key : Type*} {k : ℕ} (route : SphinxRoute NodeId Key (k + 1)) :
    SphinxRoute NodeId Key k :=
  ⟨Fin.tail route.hops, Fin.tail route.sharedKeys⟩

/-- Propagate an `L`-slot routing vector `acc` through `peelRouting` along every hop of `route`
to compute the pre-peeled Sphinx filler vector. -/
@[expose] def sphinxFillerFrom (acc : Fin L → SphinxSlot Slot Tag) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    Fin L → SphinxSlot Slot Tag
  | 0, _ => acc
  | _ + 1, route => sphinxFillerFrom (peelRouting (route.sharedKeys 0) acc) (routeTail route)

/-- Precompute the `k`-hop Sphinx filler vector starting from `0`: its last `k` slots cancel the
`peelRouting` padding steps of hops `0, ..., k - 1` so every hop's header MAC verifies. -/
@[expose] def sphinxFiller {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    Fin L → SphinxSlot Slot Tag :=
  sphinxFillerFrom (fun _ => 0) route

/-- Apply `sphinxWrapHop` outward along `route` from hop `k - 1` down to hop `0` over a
pre-populated inner packet `pkt`. -/
@[expose] def wrapOnionLayers (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) :
    ∀ {k : ℕ}, SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    sphinxWrapHop macFn (route.sharedKeys 0) (route.hops 0)
      (wrapOnionLayers macFn (routeTail route) pkt)

/-- Multi-hop Sphinx onion wrapping along a `k`-hop `SphinxRoute` (`k ≤ L`): preserves the caller's
`L - k` inner padding entries `pkt.header.routingInfo[0 .. L - k - 1]` so all `L - k` trailing
outer slots `[k, L)` remain masked by every hop's `routeMask` layer, installs `sphinxFiller route`
in inner slots `[L - k, L)`, and wraps all `k` hops via `wrapOnionLayers`. -/
@[expose] def wrapOnion (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let filler := sphinxFiller route
  let innerRoute : Fin L → SphinxSlot Slot Tag :=
    fun j => if j.val < L - k then pkt.header.routingInfo j else filler j
  wrapOnionLayers macFn route
    ⟨⟨pkt.header.groupElem, innerRoute, pkt.header.mac⟩, pkt.payload⟩

/-- Multi-hop hop-by-hop onion peeling along a `k`-hop `SphinxRoute` in order `0, 1, ..., k - 1`. -/
@[expose] def peelRoute (hL : 0 < L) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    peelRoute hL (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt)

/-- Materialized `Vector`-returning version of `peelRouteSlots`: records the routing instruction
exposed at slot `0` at each hop `0, 1, ..., k - 1` (computed in a single `O(k * L)` pass at
runtime via `@[csimp]` replacement `peelRouteSlotsVecImpl`). -/
@[expose] def peelRouteSlotsVec (hL : 0 < L) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Vector Slot k
  | 0, _, _ => #v[]
  | _ + 1, route, pkt =>
    let rest := peelRouteSlotsVec hL (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt)
    Vector.ofFn (Fin.cons (extractHopSlot hL (route.sharedKeys 0) pkt) fun i => rest[i.val])

/-- Record the routing instruction exposed at slot `0` at each hop `0, 1, ..., k - 1` during
hop-by-hop peeling. Computes `peelRouteSlotsVec` once eagerly before returning an `O(1)` lookup
closure. -/
@[expose, macro_inline] def peelRouteSlots (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Fin k → Slot :=
  let v := peelRouteSlotsVec hL route pkt
  fun i => v[i.val]

/-- Materialized `Vector`-returning version of `peelRouteVerifyMacs`: records the `verifyHopMac`
outcome at each hop `0, 1, ..., k - 1` (computed in a single `O(k * L)` pass at runtime via
`@[csimp]` replacement `peelRouteVerifyMacsVecImpl`). -/
@[expose] def peelRouteVerifyMacsVec [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Vector Bool k
  | 0, _, _ => #v[]
  | _ + 1, route, pkt =>
    let rest := peelRouteVerifyMacsVec hL macFn (routeTail route)
      (sphinxPeelHop hL (route.sharedKeys 0) pkt)
    Vector.ofFn (Fin.cons (verifyHopMac macFn (route.sharedKeys 0) pkt) fun i => rest[i.val])

/-- Record the `verifyHopMac` outcome at each hop `0, 1, ..., k - 1` during hop-by-hop peeling.
Computes `peelRouteVerifyMacsVec` once eagerly before returning an `O(1)` lookup closure. -/
@[expose, macro_inline] def peelRouteVerifyMacs [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Fin k → Bool :=
  let v := peelRouteVerifyMacsVec hL macFn route pkt
  fun i => v[i.val]

/-- Aborting multi-hop Sphinx onion peeling: verifies `verifyHopMac` at each hop `0, 1, ..., k - 1`
(aborting with `none` on the first failed header MAC) and checks `checkExit` on the recovered exit
payload (returning `none` on payload integrity failure). -/
@[expose] def peelRouteVerified [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Option (SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
  | 0, _, pkt => if checkExit pkt.payload then some pkt else none
  | _ + 1, route, pkt =>
    if verifyHopMac macFn (route.sharedKeys 0) pkt then
      peelRouteVerified hL macFn checkExit (routeTail route)
        (sphinxPeelHop hL (route.sharedKeys 0) pkt)
    else none

/-- `wrapOnion` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem wrapOnion_zero (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) 0)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    wrapOnion macFn route pkt = pkt := by
  refine SphinxPacket.ext (SphinxHeader.ext rfl (funext fun j => ?_) rfl) rfl
  simp only [wrapOnion, wrapOnionLayers, Nat.sub_zero, j.isLt, ↓reduceIte]

/-- `wrapOnion` unfolds at `k + 1` hops into wrapping hop `0` around `wrapOnionLayers` applied to
the inner packet populated with `pkt.header.routingInfo[0 .. L - (k + 1) - 1]` and
`sphinxFiller route`. -/
@[simp, scoped grind =]
theorem wrapOnion_succ (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    wrapOnion macFn route pkt =
      sphinxWrapHop macFn (route.sharedKeys 0) (route.hops 0)
        (wrapOnionLayers macFn (routeTail route)
          ⟨⟨pkt.header.groupElem,
            fun j => if j.val < L - (k + 1) then pkt.header.routingInfo j
              else sphinxFiller route j,
            pkt.header.mac⟩, pkt.payload⟩) := rfl

/-- `peelRoute` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem peelRoute_zero (hL : 0 < L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) 0)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    peelRoute hL route pkt = pkt := rfl

private theorem peelRouteSlots_succ (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    peelRouteSlots hL route pkt =
      Fin.cons (extractHopSlot hL (route.sharedKeys 0) pkt)
        (peelRouteSlots hL (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt)) := by
  funext i
  simp only [peelRouteSlots, peelRouteSlotsVec, Vector.getElem_ofFn, Fin.eta]

private theorem peelRouteVerifyMacs_succ [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    peelRouteVerifyMacs hL macFn route pkt =
      Fin.cons (verifyHopMac macFn (route.sharedKeys 0) pkt)
        (peelRouteVerifyMacs hL macFn (routeTail route)
          (sphinxPeelHop hL (route.sharedKeys 0) pkt)) := by
  funext i
  simp only [peelRouteVerifyMacs, peelRouteVerifyMacsVec, Vector.getElem_ofFn, Fin.eta]

/-- Closed-form formula for `sphinxFillerFrom` on slots `j` with `j.val + k < L`. -/
private theorem sphinxFillerFrom_get : ∀ {k : ℕ}
    (acc : Fin L → SphinxSlot Slot Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (j : Fin L) (hj : j.val + k < L),
    sphinxFillerFrom acc route j =
      acc ⟨j.val + k, hj⟩ -
        ∑ i : Fin k, (route.sharedKeys i).routeMask ⟨j.val + k - i.val, by omega⟩
  | 0, acc, _, j, _ => by
    simp only [sphinxFillerFrom, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Nat.add_zero,
      Fin.eta]
  | k + 1, acc, route, j, hj => by
    have hj' : j.val + k + 1 < L := by omega
    simp only [sphinxFillerFrom]
    rw [sphinxFillerFrom_get (peelRouting (route.sharedKeys 0) acc) (routeTail route) j
      (by omega)]
    rw [peelRouting, shiftLeftPad_lt (hi := hj'), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, routeTail, Fin.tail, Fin.val_succ]
    have hidx : (⟨j.val + k + 1, hj'⟩ : Fin L) = ⟨j.val + (k + 1), hj⟩ :=
      Fin.ext (by dsimp only; omega)
    have hsum : (∑ i : Fin k, (route.sharedKeys i.succ).routeMask
        ⟨j.val + k - i.val, by omega⟩) =
        ∑ i : Fin k, (route.sharedKeys i.succ).routeMask
          ⟨j.val + (k + 1) - (i.val + 1), by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact Fin.ext (by dsimp only; omega)
    rw [hidx, hsum, sub_sub]

/-- Closed-form formula for `wrapOnionLayers` on trailing slots `j` with `k ≤ j.val`. -/
private theorem wrapOnionLayers_routingInfo_ge
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (j : Fin L) (hj : k ≤ j.val),
    (wrapOnionLayers macFn route pkt).header.routingInfo j =
      pkt.header.routingInfo ⟨j.val - k, by omega⟩ +
        ∑ i : Fin k, (route.sharedKeys i).routeMask ⟨j.val - i.val, by omega⟩
  | 0, _, pkt, j, _ => by
    simp only [wrapOnionLayers, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.sub_zero,
      Fin.eta]
  | k + 1, route, pkt, j, hj => by
    have hne : j.val ≠ 0 := by omega
    simp only [wrapOnionLayers, sphinxWrapHop, shiftRight, hne, ↓reduceDIte]
    rw [wrapOnionLayers_routingInfo_ge macFn (routeTail route) pkt ⟨j.val - 1, by omega⟩
      (by dsimp only; omega), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, routeTail, Fin.tail, Fin.val_succ, Fin.eta]
    have hbase : (⟨j.val - 1 - k, by omega⟩ : Fin L) = ⟨j.val - (k + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hsum : (∑ i : Fin k, (route.sharedKeys i.succ).routeMask
        ⟨j.val - 1 - i.val, by omega⟩) =
        ∑ i : Fin k, (route.sharedKeys i.succ).routeMask ⟨j.val - (i.val + 1), by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact Fin.ext (by dsimp only; omega)
    rw [hbase, hsum]
    abel

/-- Trailing-slot masking theorem: for any `k ≤ L` and every trailing outer slot `j` (`k ≤ j.val`),
`wrapOnion` masks the caller's inner padding slot `pkt.header.routingInfo (j - k)` under all `k`
hops' `routeMask` layers rather than cancelling masks on `[k, L)`. -/
theorem wrapOnion_trailing_routingInfo
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (j : Fin L) (hj : k ≤ j.val) :
    (wrapOnion macFn route pkt).header.routingInfo j =
      pkt.header.routingInfo ⟨j.val - k, by omega⟩ +
        ∑ i : Fin k, (route.sharedKeys i).routeMask ⟨j.val - i.val, by omega⟩ := by
  have hlt : j.val - k < L - k := by omega
  simpa only [wrapOnion, hlt, ↓reduceIte] using
    wrapOnionLayers_routingInfo_ge macFn route
      ⟨⟨pkt.header.groupElem,
        fun t => if t.val < L - k then pkt.header.routingInfo t else sphinxFiller route t,
        pkt.header.mac⟩, pkt.payload⟩ j hj

/-- Single-hop peel step on `wrapOnionLayers`: whenever `k + 1 ≤ L` and `innerPkt`'s trailing
slots `[L - (k + 1), L)` match `sphinxFillerFrom acc route`, peeling hop `0` reproduces the exact
full inner packet `wrapOnionLayers macFn (routeTail route) innerPkt`. -/
private theorem peelHop_wrapOnionLayers_succ
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ} (hk : k + 1 ≤ L)
    (acc : Fin L → SphinxSlot Slot Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (innerPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (hfill : ∀ j : Fin L, L - (k + 1) ≤ j.val →
      innerPkt.header.routingInfo j = sphinxFillerFrom acc route j) :
    sphinxPeelHop (Nat.lt_of_lt_of_le (Nat.succ_pos k) hk) (route.sharedKeys 0)
        (wrapOnionLayers macFn route innerPkt) =
      wrapOnionLayers macFn (routeTail route) innerPkt := by
  have hL : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos k) hk
  let inner := wrapOnionLayers macFn (routeTail route) innerPkt
  refine SphinxPacket.ext (SphinxHeader.ext ?_ (funext fun j => ?_) ?_) ?_
  · exact peelHop_wrapHop_groupElem hL macFn (route.sharedKeys 0) (route.hops 0) inner
  · by_cases hj : j.val + 1 < L
    · exact peelHop_wrapHop_routingInfo hL macFn (route.sharedKeys 0) (route.hops 0) inner j hj
    · have hjlast : j = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjlast]
      have hlast : inner.header.routingInfo ⟨L - 1, by omega⟩ = (route.sharedKeys 0).padSlot := by
        rw [wrapOnionLayers_routingInfo_ge macFn (routeTail route) innerPkt ⟨L - 1, by omega⟩
          (by dsimp only; omega)]
        rw [hfill ⟨L - 1 - k, by omega⟩ (by dsimp only; omega)]
        simp only [sphinxFillerFrom]
        rw [sphinxFillerFrom_get (peelRouting (route.sharedKeys 0) acc) (routeTail route)
          ⟨L - 1 - k, by omega⟩ (by dsimp only; omega)]
        have htop : (⟨L - 1 - k + k, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hsum : (∑ i : Fin k, ((routeTail route).sharedKeys i).routeMask
            ⟨L - 1 - k + k - i.val, by omega⟩) =
            ∑ i : Fin k, ((routeTail route).sharedKeys i).routeMask ⟨L - 1 - i.val, by omega⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact Fin.ext (by dsimp only; omega)
        rw [htop, hsum, sub_add_cancel, peelRouting, shiftLeftPad_last hL]
      rw [hlast]
      simp only [sphinxPeelHop, peelRouting]
      exact shiftLeftPad_last hL _ _
  · exact peelHop_wrapHop_mac hL macFn (route.sharedKeys 0) (route.hops 0) inner
  · exact peelHop_wrapHop_payload hL macFn (route.sharedKeys 0) (route.hops 0) inner

/-- Shared congruence helper: any packet projection whose single-hop peel depends only on that
projection is preserved across multi-hop `peelRoute` executions. -/
private theorem peelRoute_proj_congr (hL : 0 < L) {α : Type*}
    (proj : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    (hstep : ∀ (key : SphinxHopKey q L MacKey Slot Tag Payload) {p₁ p₂},
      proj p₁ = proj p₂ → proj (sphinxPeelHop hL key p₁) = proj (sphinxPeelHop hL key p₂)) :
    ∀ {m : ℕ} (r : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) m)
      {p₁ p₂ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L},
      proj p₁ = proj p₂ → proj (peelRoute hL r p₁) = proj (peelRoute hL r p₂)
  | 0, _, _, _, h => h
  | _ + 1, r, _, _, h => peelRoute_proj_congr hL proj hstep (routeTail r) (hstep (r.sharedKeys 0) h)

private theorem peelRoute_wrapOnionLayers_payload (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (peelRoute hL route (wrapOnionLayers macFn route pkt)).payload = pkt.payload
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr hL SphinxPacket.payload (fun _ _ _ hp => by simp only [sphinxPeelHop, hp])
      (routeTail route) (peelHop_wrapHop_payload hL macFn _ _ _)).trans
      (peelRoute_wrapOnionLayers_payload hL macFn (routeTail route) pkt)

/-- Algebraic multi-hop Sphinx payload correctness step (after [DanezisGoldberg2009];
[CamenischLysyanskaya2005], not the full computational Sphinx protocol): peeling a `k`-hop wrapped
onion recovers the exact original payload. -/
theorem peelRoute_wrapOnion_payload (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (peelRoute hL route (wrapOnion macFn route pkt)).payload = pkt.payload :=
  peelRoute_wrapOnionLayers_payload hL macFn route _

private theorem peelRoute_wrapOnionLayers_groupElem (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (peelRoute hL route (wrapOnionLayers macFn route pkt)).header.groupElem =
      pkt.header.groupElem
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr hL (fun p => p.header.groupElem)
      (fun _ _ _ hg => by simp only [sphinxPeelHop, hg])
      (routeTail route) (peelHop_wrapHop_groupElem hL macFn _ _ _)).trans
      (peelRoute_wrapOnionLayers_groupElem hL macFn (routeTail route) pkt)

/-- Algebraic multi-hop Sphinx group-element correctness step (after [DanezisGoldberg2009]):
peeling a `k`-hop wrapped onion recovers the exact initial group element `pkt.header.groupElem`. -/
theorem peelRoute_wrapOnion_groupElem (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (peelRoute hL route (wrapOnion macFn route pkt)).header.groupElem =
      pkt.header.groupElem :=
  peelRoute_wrapOnionLayers_groupElem hL macFn route _

private theorem peelRoute_wrapOnionLayers_eq (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (acc : Fin L → SphinxSlot Slot Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (innerPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L), k ≤ L →
    (∀ j : Fin L, L - k ≤ j.val → innerPkt.header.routingInfo j = sphinxFillerFrom acc route j) →
    peelRoute hL route (wrapOnionLayers macFn route innerPkt) = innerPkt
  | 0, _, _, _, _, _ => rfl
  | _ + 1, acc, route, innerPkt, hk, hfill => by
    rw [peelRoute, peelHop_wrapOnionLayers_succ macFn hk acc route innerPkt hfill]
    exact peelRoute_wrapOnionLayers_eq hL macFn (peelRouting (route.sharedKeys 0) acc)
      (routeTail route) innerPkt (Nat.le_of_succ_le hk) fun j hj => hfill j (by omega)

/-- Algebraic multi-hop Sphinx final-MAC recovery step (after [DanezisGoldberg2009]): whenever
`k ≤ L`, peeling `wrapOnion macFn route pkt` recovers the exact destination header tag
`pkt.header.mac`. -/
theorem peelRoute_wrapOnion_mac (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ} (hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (peelRoute hL route (wrapOnion macFn route pkt)).header.mac = pkt.header.mac := by
  have hpeel := peelRoute_wrapOnionLayers_eq hL macFn (fun _ => 0) route
    ⟨⟨pkt.header.groupElem,
      fun j => if j.val < L - k then pkt.header.routingInfo j else sphinxFiller route j,
      pkt.header.mac⟩, pkt.payload⟩ hk
    (fun j hj => by
      have hnot : ¬ (j.val < L - k) := by omega
      simp only [hnot, ↓reduceIte, sphinxFiller])
  exact congrArg (fun p => p.header.mac) hpeel

private theorem peelRouteSlots_wrapOnionLayers (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (acc : Fin L → SphinxSlot Slot Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (innerPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L), k ≤ L →
    (∀ j : Fin L, L - k ≤ j.val → innerPkt.header.routingInfo j = sphinxFillerFrom acc route j) →
    peelRouteSlots hL route (wrapOnionLayers macFn route innerPkt) = route.hops
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | _ + 1, acc, route, innerPkt, hk, hfill => by
    rw [peelRouteSlots_succ, peelHop_wrapOnionLayers_succ macFn hk acc route innerPkt hfill,
      peelRouteSlots_wrapOnionLayers hL macFn (peelRouting (route.sharedKeys 0) acc)
        (routeTail route) innerPkt (Nat.le_of_succ_le hk) fun j hj => hfill j (by omega)]
    simp only [wrapOnionLayers, extractHopSlot_wrapHop]
    exact Fin.cons_self_tail route.hops

/-- Algebraic multi-hop Sphinx routing correctness step (after [DanezisGoldberg2009], not the full
computational Sphinx protocol): whenever the route length fits within the fixed header slot budget
(`k ≤ L`, `0 < L`), peeling `wrapOnion macFn route pkt` exposes the exact routing instruction
`route.hops i` at every hop `i : Fin k`. -/
theorem peelRoute_wrapOnion_routing (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ} (hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    peelRouteSlots hL route (wrapOnion macFn route pkt) = route.hops :=
  peelRouteSlots_wrapOnionLayers hL macFn (fun _ => 0) route _ hk fun j hj => by
    have hnot : ¬ (j.val < L - k) := by omega
    simp only [hnot, ↓reduceIte, sphinxFiller]

private theorem peelRouteVerifyMacs_wrapOnionLayers [DecidableEq Tag]
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (acc : Fin L → SphinxSlot Slot Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (innerPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (hk : k ≤ L),
    (∀ j : Fin L, L - k ≤ j.val → innerPkt.header.routingInfo j = sphinxFillerFrom acc route j) →
    ∀ i : Fin k,
      peelRouteVerifyMacs
        (Nat.lt_of_le_of_lt (Nat.zero_le i.val) (Nat.lt_of_lt_of_le i.isLt hk))
        macFn route (wrapOnionLayers macFn route innerPkt) i = true
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | _ + 1, acc, route, innerPkt, hk, hfill, i => by
    rw [peelRouteVerifyMacs_succ,
      peelHop_wrapOnionLayers_succ macFn hk acc route innerPkt hfill]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact verifyHopMac_wrapHop macFn (route.sharedKeys 0) (route.hops 0) _
    · exact peelRouteVerifyMacs_wrapOnionLayers macFn (peelRouting (route.sharedKeys 0) acc)
        (routeTail route) innerPkt (Nat.le_of_succ_le hk)
        (fun t ht => hfill t (by omega)) j

/-- Algebraic multi-hop Sphinx MAC-chain correctness step (after [DanezisGoldberg2009]): whenever
`k ≤ L`, the Sphinx filler ensures that every intermediate hop `i : Fin k` along `peelRoute`
accepts its incoming header `(groupElem, routingInfo, mac)` under `verifyHopMac`. -/
theorem peelRoute_wrapOnion_verifyMacs [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ} (hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (i : Fin k) :
    peelRouteVerifyMacs hL macFn route (wrapOnion macFn route pkt) i = true :=
  peelRouteVerifyMacs_wrapOnionLayers macFn (fun _ => 0) route _ hk
    (fun j hj => by
      have hnot : ¬ (j.val < L - k) := by omega
      simp only [hnot, ↓reduceIte, sphinxFiller]) i

private theorem peelRouteVerified_eq_of_all_macs [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (∀ i : Fin k, peelRouteVerifyMacs hL macFn route pkt i = true) →
    peelRouteVerified hL macFn checkExit route pkt =
      if checkExit (peelRoute hL route pkt).payload then some (peelRoute hL route pkt) else none
  | 0, _, _, _ => rfl
  | _ + 1, route, pkt, hmacs => by
    have h0 : verifyHopMac macFn (route.sharedKeys 0) pkt = true := by
      simpa only [peelRouteVerifyMacs_succ, Fin.cons_zero] using hmacs 0
    simp only [peelRouteVerified, h0, ↓reduceIte, peelRoute]
    exact peelRouteVerified_eq_of_all_macs hL macFn checkExit (routeTail route)
      (sphinxPeelHop hL (route.sharedKeys 0) pkt) fun j => by
        simpa only [peelRouteVerifyMacs_succ, Fin.cons_succ] using hmacs j.succ

/-- Aborting verified peeling succeeds on `wrapOnion macFn route pkt` whenever `k ≤ L` and
`checkExit pkt.payload = true`, returning
`some (peelRoute hL route (wrapOnion macFn route pkt))`. -/
theorem peelRouteVerified_wrapOnion [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) {k : ℕ} (hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (hexit : checkExit pkt.payload = true) :
    peelRouteVerified hL macFn checkExit route (wrapOnion macFn route pkt) =
      some (peelRoute hL route (wrapOnion macFn route pkt)) := by
  rw [peelRouteVerified_eq_of_all_macs hL macFn checkExit route _
    (peelRoute_wrapOnion_verifyMacs hL macFn hk route pkt),
    peelRoute_wrapOnion_payload hL macFn route pkt]
  simp only [hexit, ↓reduceIte]

/-- If the recovered exit payload fails `checkExit`, `peelRouteVerified` rejects with `none`. -/
theorem peelRouteVerified_eq_none_of_bad_exit [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    checkExit (peelRoute hL route pkt).payload = false →
    peelRouteVerified hL macFn checkExit route pkt = none
  | 0, _, pkt, hbad => by
    simp only [peelRouteVerified, peelRoute_zero] at hbad ⊢
    simp only [hbad, Bool.false_eq_true, ↓reduceIte]
  | _ + 1, route, pkt, hbad => by
    simp only [peelRouteVerified]
    split
    · exact peelRouteVerified_eq_none_of_bad_exit hL macFn checkExit (routeTail route) _ hbad
    · rfl

/-- If any hop `i : Fin k` fails `verifyHopMac`, `peelRouteVerified` aborts with `none`. -/
theorem peelRouteVerified_eq_none_of_bad_mac [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (i : Fin k),
    peelRouteVerifyMacs hL macFn route pkt i = false →
    peelRouteVerified hL macFn checkExit route pkt = none
  | 0, _, _, i, _ => Fin.elim0 i
  | _ + 1, route, pkt, i, hbad => by
    refine Fin.cases ?_ (fun j => ?_) i hbad
    · intro h0
      simp only [peelRouteVerifyMacs_succ, Fin.cons_zero] at h0
      simp only [peelRouteVerified, h0, Bool.false_eq_true, ↓reduceIte]
    · intro hj
      simp only [peelRouteVerifyMacs_succ, Fin.cons_succ] at hj
      simp only [peelRouteVerified]
      split
      · exact peelRouteVerified_eq_none_of_bad_mac hL macFn checkExit (routeTail route) _ j hj
      · rfl

/-! ### `Vector`/`Array`-materialized `@[csimp]` implementations (`O(k * L)`) -/

/-- Suffix of `route` of length `rem ≤ k`, used only in proofs of the index-based loops. -/
private def routeFrom {NodeId Key : Type*} {k : ℕ} (route : SphinxRoute NodeId Key k)
    (rem : ℕ) (hrem : rem ≤ k) : SphinxRoute NodeId Key rem :=
  ⟨fun i => route.hops ⟨k - rem + i.val, by omega⟩,
   fun i => route.sharedKeys ⟨k - rem + i.val, by omega⟩⟩

private theorem routeFrom_self {NodeId Key : Type*} {k : ℕ} (route : SphinxRoute NodeId Key k) :
    routeFrom route k (le_refl k) = route := by
  ext i
  · simp only [routeFrom, Nat.sub_self, Nat.zero_add, Fin.eta]
  · simp only [routeFrom, Nat.sub_self, Nat.zero_add, Fin.eta]

private theorem routeTail_routeFrom {NodeId Key : Type*} {k : ℕ}
    (route : SphinxRoute NodeId Key k) {rem : ℕ} (hrem : rem + 1 ≤ k) :
    routeTail (routeFrom route (rem + 1) hrem) = routeFrom route rem (by omega) := by
  ext i
  · simp only [routeTail, routeFrom, Fin.tail, Fin.val_succ]
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · simp only [routeTail, routeFrom, Fin.tail, Fin.val_succ]
    congr 1
    exact Fin.ext (by dsimp only; omega)

/-- Single-hop routing peel operating directly on a materialized `Vector`. -/
private def peelRoutingVec (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (r : Vector (SphinxSlot Slot Tag) L) : Vector (SphinxSlot Slot Tag) L :=
  Vector.ofFn fun j =>
    if h : j.val + 1 < L then
      r[j.val + 1] - key.routeMask ⟨j.val + 1, h⟩
    else key.padSlot

/-- Materialized `Vector`-backed compiler implementation of `sphinxWrapHop`: tabulates all `L`
masked routing slots once before invoking `macFn` and returning the header. -/
@[noinline] def sphinxWrapHopImpl
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let α' := key.blinding⁻¹ • pkt.header.groupElem
  let v : Vector (SphinxSlot Slot Tag) L := Vector.ofFn fun j =>
    (if h : j.val = 0 then ⟨slot, pkt.header.mac⟩
     else pkt.header.routingInfo ⟨j.val - 1, by omega⟩) + key.routeMask j
  let maskedRoute : Fin L → SphinxSlot Slot Tag := fun j => v[j.val]
  ⟨⟨α', maskedRoute, macFn key.macKey α' maskedRoute⟩, key.payloadPerm pkt.payload⟩

/-- Compiled code replaces `sphinxWrapHop` with `sphinxWrapHopImpl`. -/
@[csimp] theorem sphinxWrapHop_eq_sphinxWrapHopImpl : @sphinxWrapHop = @sphinxWrapHopImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ macFn key slot pkt
  have hvec : (fun j : Fin L =>
      (Vector.ofFn fun t : Fin L =>
        (if h : t.val = 0 then ⟨slot, pkt.header.mac⟩
         else pkt.header.routingInfo ⟨t.val - 1, by omega⟩) + key.routeMask t)[j.val]) =
      fun j => shiftRight ⟨slot, pkt.header.mac⟩ pkt.header.routingInfo j + key.routeMask j := by
    funext j
    simp only [Vector.getElem_ofFn, shiftRight]
  simp only [sphinxWrapHopImpl, sphinxWrapHop, hvec]

/-- Materialized `Vector`-backed compiler implementation of `sphinxPeelHop`: tabulates all `L`
unmasked shifted routing slots once into a `Vector` before returning the peeled packet. -/
@[noinline] def sphinxPeelHopImpl (hL : 0 < L)
    (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let v : Vector (SphinxSlot Slot Tag) L := Vector.ofFn fun j =>
    if h : j.val + 1 < L then
      pkt.header.routingInfo ⟨j.val + 1, h⟩ - key.routeMask ⟨j.val + 1, h⟩
    else key.padSlot
  ⟨⟨key.blinding • pkt.header.groupElem,
    fun j => v[j.val],
    (pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩).nextMac⟩,
    key.payloadPerm.symm pkt.payload⟩

/-- Compiled code replaces `sphinxPeelHop` with `sphinxPeelHopImpl`. -/
@[csimp] theorem sphinxPeelHop_eq_sphinxPeelHopImpl : @sphinxPeelHop = @sphinxPeelHopImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ hL key pkt
  have hvec : (fun j : Fin L =>
      (Vector.ofFn fun t : Fin L =>
        if h : t.val + 1 < L then
          pkt.header.routingInfo ⟨t.val + 1, h⟩ - key.routeMask ⟨t.val + 1, h⟩
        else key.padSlot)[j.val]) =
      peelRouting key pkt.header.routingInfo := by
    funext j
    simp only [Vector.getElem_ofFn, peelRouting, shiftLeftPad]
  simp only [sphinxPeelHopImpl, sphinxPeelHop, hvec]

private def sphinxFillerVecLoop {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    (rem : ℕ) → (hrem : rem ≤ k) → Vector (SphinxSlot Slot Tag) L →
    Vector (SphinxSlot Slot Tag) L
  | 0, _, acc => acc
  | rem + 1, hrem, acc =>
    let key := route.sharedKeys ⟨k - (rem + 1), by omega⟩
    sphinxFillerVecLoop route rem (by omega) (peelRoutingVec key acc)

private theorem sphinxFillerVecLoop_eq {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k) (acc : Vector (SphinxSlot Slot Tag) L),
    (fun j : Fin L => (sphinxFillerVecLoop route rem hrem acc)[j.val]) =
      sphinxFillerFrom (fun j => acc[j.val]) (routeFrom route rem hrem)
  | 0, _, _ => rfl
  | rem + 1, hrem, acc => by
    simp only [sphinxFillerVecLoop, sphinxFillerFrom, routeTail_routeFrom]
    rw [sphinxFillerVecLoop_eq route rem (by omega) (peelRoutingVec _ acc)]
    have hkey : (routeFrom route (rem + 1) hrem).sharedKeys 0 =
        route.sharedKeys ⟨k - (rem + 1), by omega⟩ := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero]
    have hstep : (fun j : Fin L =>
        (peelRoutingVec (route.sharedKeys ⟨k - (rem + 1), by omega⟩) acc)[j.val]) =
        peelRouting (route.sharedKeys ⟨k - (rem + 1), by omega⟩) (fun j => acc[j.val]) := by
      funext j
      simp only [peelRoutingVec, Vector.getElem_ofFn, peelRouting, shiftLeftPad]
    rw [hkey, hstep]

private def wrapLayersLoop (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    (rem : ℕ) → (hrem : rem ≤ k) →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | rem + 1, hrem, pkt =>
    let idx : Fin k := ⟨k - (rem + 1), by omega⟩
    sphinxWrapHopImpl macFn (route.sharedKeys idx) (route.hops idx)
      (wrapLayersLoop macFn route rem (by omega) pkt)

private theorem wrapLayersLoop_eq (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k) (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    wrapLayersLoop macFn route rem hrem pkt = wrapOnionLayers macFn (routeFrom route rem hrem) pkt
  | 0, _, _ => rfl
  | rem + 1, hrem, pkt => by
    simp only [wrapLayersLoop, ← sphinxWrapHop_eq_sphinxWrapHopImpl, wrapOnionLayers,
      routeTail_routeFrom]
    have hkey : (routeFrom route (rem + 1) hrem).sharedKeys 0 =
        route.sharedKeys ⟨k - (rem + 1), by omega⟩ := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero]
    have hhop : (routeFrom route (rem + 1) hrem).hops 0 =
        route.hops ⟨k - (rem + 1), by omega⟩ := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero]
    rw [hkey, hhop, wrapLayersLoop_eq macFn route rem (by omega) pkt]

/-- `O(k * L)` materialized compiler implementation of `wrapOnion`: computes the filler into a
`Vector` in one forward pass and wraps all `k` hops in one indexed pass without `routeTail` or
unmaterialized routing closures. -/
@[noinline] def wrapOnionImpl (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let fillerVec := sphinxFillerVecLoop route k (le_refl k) (Vector.replicate L 0)
  let innerVec : Vector (SphinxSlot Slot Tag) L := Vector.ofFn fun j =>
    if j.val < L - k then pkt.header.routingInfo j else fillerVec[j.val]
  wrapLayersLoop macFn route k (le_refl k)
    ⟨⟨pkt.header.groupElem, fun j => innerVec[j.val], pkt.header.mac⟩, pkt.payload⟩

/-- Compiled code replaces `wrapOnion` with `wrapOnionImpl`. -/
@[csimp] theorem wrapOnion_eq_wrapOnionImpl : @wrapOnion = @wrapOnionImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ macFn k route pkt
  have hzero : (fun j : Fin L => (Vector.replicate L (0 : SphinxSlot Slot Tag))[j.val]) =
      fun _ => 0 := by
    funext j
    simp only [Vector.getElem_replicate]
  have hfill : (fun j : Fin L =>
      (sphinxFillerVecLoop route k (le_refl k) (Vector.replicate L 0))[j.val]) =
      sphinxFiller route := by
    rw [sphinxFillerVecLoop_eq, routeFrom_self, hzero]
    rfl
  have hinner : (fun j : Fin L =>
      (Vector.ofFn fun t : Fin L =>
        if t.val < L - k then pkt.header.routingInfo t
        else (sphinxFillerVecLoop route k (le_refl k) (Vector.replicate L 0))[t.val])[j.val]) =
      fun j => if j.val < L - k then pkt.header.routingInfo j else sphinxFiller route j := by
    funext j
    simp only [Vector.getElem_ofFn, ← congrFun hfill j]
  simp only [wrapOnionImpl, wrapOnion, wrapLayersLoop_eq, routeFrom_self, hinner]

private def peelRouteLoop (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    (rem : ℕ) → (hrem : rem ≤ k) →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | rem + 1, hrem, pkt =>
    let key := route.sharedKeys ⟨k - (rem + 1), by omega⟩
    peelRouteLoop hL route rem (by omega) (sphinxPeelHopImpl hL key pkt)

private theorem peelRouteLoop_eq (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k) (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    peelRouteLoop hL route rem hrem pkt = peelRoute hL (routeFrom route rem hrem) pkt
  | 0, _, _ => rfl
  | rem + 1, hrem, pkt => by
    simp only [peelRouteLoop, ← sphinxPeelHop_eq_sphinxPeelHopImpl, peelRoute, routeTail_routeFrom]
    have hkey : (routeFrom route (rem + 1) hrem).sharedKeys 0 =
        route.sharedKeys ⟨k - (rem + 1), by omega⟩ := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero]
    rw [hkey]
    exact peelRouteLoop_eq hL route rem (by omega) _

/-- `O(k * L)` materialized compiler implementation of `peelRoute`. -/
@[noinline] def peelRouteImpl (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  peelRouteLoop hL route k (le_refl k) pkt

/-- Compiled code replaces `peelRoute` with `peelRouteImpl`. -/
@[csimp] theorem peelRoute_eq_peelRouteImpl : @peelRoute = @peelRouteImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ hL k route pkt
  simp only [peelRouteImpl, peelRouteLoop_eq, routeFrom_self]

/-- Shared single-pass `Array`-backed accumulator stepping `sphinxPeelHopImpl` along `route` and
recording `obs key pkt` at each hop. -/
private def peelRouteCollectGo (hL : 0 < L) {α : Type*}
    (obs : SphinxHopKey q L MacKey Slot Tag Payload →
      SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    (rem : ℕ) → (hrem : rem ≤ k) →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → Array α → Array α
  | 0, _, _, acc => acc
  | rem + 1, hrem, pkt, acc =>
    let key := route.sharedKeys ⟨k - (rem + 1), by omega⟩
    peelRouteCollectGo hL obs route rem (by omega)
      (sphinxPeelHopImpl hL key pkt) (acc.push (obs key pkt))

private theorem peelRouteCollectGo_size (hL : 0 < L) {α : Type*}
    (obs : SphinxHopKey q L MacKey Slot Tag Payload →
      SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k)
      (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (acc : Array α),
    (peelRouteCollectGo hL obs route rem hrem pkt acc).size = acc.size + rem
  | 0, _, _, _ => by simp only [peelRouteCollectGo, Nat.add_zero]
  | rem + 1, hrem, pkt, acc => by
    simp only [peelRouteCollectGo]
    rw [peelRouteCollectGo_size hL obs route rem (by omega), Array.size_push]
    omega

private def peelRouteCollectSpec (hL : 0 < L) {α : Type*}
    (obs : SphinxHopKey q L MacKey Slot Tag Payload →
      SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α) : ∀ {m : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) m →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → Fin m → α
  | 0, _, _ => Fin.elim0
  | _ + 1, route, pkt =>
    Fin.cons (obs (route.sharedKeys 0) pkt)
      (peelRouteCollectSpec hL obs (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt))

private theorem peelRouteCollectGo_getElem (hL : 0 < L) {α : Type*}
    (obs : SphinxHopKey q L MacKey Slot Tag Payload →
      SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k)
      (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (acc : Array α)
      (i : ℕ) (hi : i < acc.size + rem),
    (peelRouteCollectGo hL obs route rem hrem pkt acc)[i]'(
      (peelRouteCollectGo_size hL obs route rem hrem pkt acc).symm ▸ hi) =
      if h : i < acc.size then acc[i]
      else peelRouteCollectSpec hL obs (routeFrom route rem hrem) pkt ⟨i - acc.size, by omega⟩
  | 0, _, _, acc, i, hi => by
    have hlt : i < acc.size := by omega
    simp only [peelRouteCollectGo, dite_eq_left hlt]
  | rem + 1, hrem, pkt, acc, i, hi => by
    set key := route.sharedKeys ⟨k - (rem + 1), by omega⟩
    have hkey : (routeFrom route (rem + 1) hrem).sharedKeys 0 = key := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero, key]
    have hpush : (acc.push (obs key pkt)).size = acc.size + 1 := Array.size_push _
    simp only [peelRouteCollectGo]
    rw [peelRouteCollectGo_getElem hL obs route rem (by omega)
      (sphinxPeelHopImpl hL key pkt) (acc.push (obs key pkt)) i (by omega)]
    by_cases hlt : i < acc.size
    · rw [dite_eq_left hlt, dite_eq_left (by omega), Array.getElem_push_lt]
    · by_cases heq : i = acc.size
      · subst heq
        rw [dite_eq_right hlt, dite_eq_left (by omega), Array.getElem_push_eq]
        have hz : (⟨acc.size - acc.size, by omega⟩ : Fin (rem + 1)) = 0 :=
          Fin.ext (Nat.sub_self _)
        rw [hz, peelRouteCollectSpec, Fin.cons_zero, hkey]
      · rw [dite_eq_right hlt, dite_eq_right (by omega), ← sphinxPeelHop_eq_sphinxPeelHopImpl]
        have hidx : (⟨i - (acc.push (obs key pkt)).size, by omega⟩ : Fin rem) =
            ⟨i - (acc.size + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsucc : (⟨i - acc.size, by omega⟩ : Fin (rem + 1)) =
            Fin.succ ⟨i - (acc.size + 1), by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [hidx, hsucc, peelRouteCollectSpec, Fin.cons_succ, hkey, routeTail_routeFrom]

private theorem peelRouteCollectVec_eq (hL : 0 < L) {α : Type*}
    (obs : SphinxHopKey q L MacKey Slot Tag Payload →
      SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    Vector.ofFn (peelRouteCollectSpec hL obs route pkt) =
      ⟨peelRouteCollectGo hL obs route k (le_refl k) pkt (Array.emptyWithCapacity k),
        by
          rw [peelRouteCollectGo_size]
          simp⟩ := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, Vector.getElem_mk]
  have hempty : (Array.emptyWithCapacity (α := α) k).size = 0 := by simp
  rw [peelRouteCollectGo_getElem hL obs route k (le_refl k) pkt (Array.emptyWithCapacity k)
    i (by simpa only [hempty, Nat.zero_add] using hi)]
  have hnot : ¬ (i < (Array.emptyWithCapacity (α := α) k).size) := by
    rw [hempty]
    exact Nat.not_lt_zero i
  rw [dite_eq_right hnot, routeFrom_self]
  simp only [hempty, Nat.sub_zero]

private theorem peelRouteSlotsVec_eq_collect (hL : 0 < L) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    peelRouteSlotsVec hL route pkt =
      Vector.ofFn (peelRouteCollectSpec hL (extractHopSlot hL) route pkt)
  | 0, _, _ => Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim
  | _ + 1, route, pkt => by
    apply Vector.ext
    intro i hi
    simp only [peelRouteSlotsVec, peelRouteCollectSpec, Vector.getElem_ofFn]
    refine Fin.cases rfl (fun j => ?_) ⟨i, hi⟩
    simp only [Fin.cons_succ, peelRouteSlotsVec_eq_collect hL (routeTail route),
      Vector.getElem_ofFn]

private theorem peelRouteVerifyMacsVec_eq_collect [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    peelRouteVerifyMacsVec hL macFn route pkt =
      Vector.ofFn (peelRouteCollectSpec hL (verifyHopMac macFn) route pkt)
  | 0, _, _ => Vector.ext fun _ hi => (Nat.not_lt_zero _ hi).elim
  | _ + 1, route, pkt => by
    apply Vector.ext
    intro i hi
    simp only [peelRouteVerifyMacsVec, peelRouteCollectSpec, Vector.getElem_ofFn]
    refine Fin.cases rfl (fun j => ?_) ⟨i, hi⟩
    simp only [Fin.cons_succ, peelRouteVerifyMacsVec_eq_collect hL macFn (routeTail route),
      Vector.getElem_ofFn]

/-- `O(k * L)` single-pass `Vector`-backed compiler implementation of `peelRouteSlotsVec`. -/
@[noinline] def peelRouteSlotsVecImpl (hL : 0 < L) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Vector Slot k :=
  ⟨peelRouteCollectGo hL (extractHopSlot hL) route k (le_refl k) pkt
    (Array.emptyWithCapacity k),
    by
      rw [peelRouteCollectGo_size]
      simp⟩

/-- Compiled code replaces `peelRouteSlotsVec` with `peelRouteSlotsVecImpl`. -/
@[csimp] theorem peelRouteSlotsVec_eq_peelRouteSlotsVecImpl :
    @peelRouteSlotsVec = @peelRouteSlotsVecImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ hL k route pkt
  rw [peelRouteSlotsVec_eq_collect, peelRouteCollectVec_eq]
  rfl

/-- `O(k * L)` single-pass `Vector`-backed compiler implementation of `peelRouteVerifyMacsVec`. -/
@[noinline] def peelRouteVerifyMacsVecImpl [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Vector Bool k :=
  ⟨peelRouteCollectGo hL (verifyHopMac macFn) route k (le_refl k) pkt
    (Array.emptyWithCapacity k),
    by
      rw [peelRouteCollectGo_size]
      simp⟩

/-- Compiled code replaces `peelRouteVerifyMacsVec` with `peelRouteVerifyMacsVecImpl`. -/
@[csimp] theorem peelRouteVerifyMacsVec_eq_peelRouteVerifyMacsVecImpl :
    @peelRouteVerifyMacsVec = @peelRouteVerifyMacsVecImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ _ hL macFn k route pkt
  rw [peelRouteVerifyMacsVec_eq_collect, peelRouteCollectVec_eq]
  rfl

private def peelRouteVerifiedLoop [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    (rem : ℕ) → (hrem : rem ≤ k) →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Option (SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
  | 0, _, pkt => if checkExit pkt.payload then some pkt else none
  | rem + 1, hrem, pkt =>
    let key := route.sharedKeys ⟨k - (rem + 1), by omega⟩
    if verifyHopMac macFn key pkt then
      peelRouteVerifiedLoop hL macFn checkExit route rem (by omega)
        (sphinxPeelHopImpl hL key pkt)
    else none

private theorem peelRouteVerifiedLoop_eq [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k) :
    ∀ (rem : ℕ) (hrem : rem ≤ k) (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    peelRouteVerifiedLoop hL macFn checkExit route rem hrem pkt =
      peelRouteVerified hL macFn checkExit (routeFrom route rem hrem) pkt
  | 0, _, _ => rfl
  | rem + 1, hrem, pkt => by
    simp only [peelRouteVerifiedLoop, ← sphinxPeelHop_eq_sphinxPeelHopImpl, peelRouteVerified,
      routeTail_routeFrom]
    have hkey : (routeFrom route (rem + 1) hrem).sharedKeys 0 =
        route.sharedKeys ⟨k - (rem + 1), by omega⟩ := by
      simp only [routeFrom, Fin.val_zero, Nat.add_zero]
    rw [hkey]
    split
    · exact peelRouteVerifiedLoop_eq hL macFn checkExit route rem (by omega) _
    · rfl

/-- `O(k * L)` materialized compiler implementation of `peelRouteVerified`. -/
@[noinline] def peelRouteVerifiedImpl [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (checkExit : Payload → Bool) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    Option (SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :=
  peelRouteVerifiedLoop hL macFn checkExit route k (le_refl k) pkt

/-- Compiled code replaces `peelRouteVerified` with `peelRouteVerifiedImpl`. -/
@[csimp] theorem peelRouteVerified_eq_peelRouteVerifiedImpl :
    @peelRouteVerified = @peelRouteVerifiedImpl := by
  funext q L G MacKey Slot Tag Payload _ _ _ _ _ hL macFn checkExit k route pkt
  simp only [peelRouteVerifiedImpl, peelRouteVerifiedLoop_eq, routeFrom_self]

end SphinxAlgebra

/-! ### Idealized `groupElem`-keyed uniform-key Sphinx unlinkability (`Game.advantage = 0`) -/

section SphinxUnlinkability

variable {q L n : ℕ} {G Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Tag]

variable (q) in
/-- Idealized `groupElem`-keyed uniform-key Sphinx mix hop processing a batch of `n` packets:
samples a uniform permutation `π : Equiv.Perm (Fin n)` and a uniform key table
`keyOf : G → SphinxHopKey q L Unit Slot Tag Payload` indexed by `pkt.header.groupElem` (omitting
unused `MacKey` sampling), then outputs `(extractHopSlot, sphinxPeelHop)` for each shuffled
packet. Distinct `groupElem` headers receive independent uniform keys, whereas duplicate
`groupElem` replays receive identical keys (witnessed by `idealSphinx_replay_advantage_pos`). -/
@[expose] noncomputable def idealSphinxHopDist [NeZero q] [Fintype G] [DecidableEq G] (hL : 0 < L)
    [Fintype Slot] [Fintype Tag] [Fintype Payload] [DecidableEq Payload]
    (pkts : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    PMF (Fin n → Slot × SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (PMF.uniformOfFintype (G → SphinxHopKey q L Unit Slot Tag Payload)).map fun keyOf i =>
      let pkt := pkts (π i)
      (extractHopSlot hL (keyOf pkt.header.groupElem) pkt,
        sphinxPeelHop hL (keyOf pkt.header.groupElem) pkt)

/-- Idealized `Game`-based single-hop Sphinx unlinkability experiment comparing two input packet
batches `(pkts₀, pkts₁)` processed by a hop distribution `hopDist` and observed by `distinguisher`
(not the full active multi-hop Sphinx game of [DanezisGoldberg2009]). -/
@[expose] noncomputable def onionUnlinkabilityGame {Out : Type*}
    (hopDist : (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → PMF Out)
    (pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (distinguisher : Out → Game)
    (bit : Bool) : Game :=
  (hopDist (if bit then pkts₁ else pkts₀)).bind distinguisher

/-- Re-keying bijection on `SphinxHopKey` transforming both `extractHopSlot` and `sphinxPeelHop` on
`pkt₁` into those on `pkt₀`, given a unit scalar `u` with
`pkt₁.header.groupElem = u • pkt₀.header.groupElem`. -/
private def rekeyHopEquiv [DecidableEq Payload] (u : (ZMod q)ˣ)
    (pkt₀ pkt₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxHopKey q L Unit Slot Tag Payload ≃ SphinxHopKey q L Unit Slot Tag Payload where
  toFun k :=
    { blinding := k.blinding * u⁻¹
      routeMask := fun j => k.routeMask j + (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      macKey := ()
      payloadPerm := Equiv.swap pkt₀.payload pkt₁.payload * k.payloadPerm }
  invFun k :=
    { blinding := k.blinding * u
      routeMask := fun j => k.routeMask j - (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      macKey := ()
      payloadPerm := Equiv.swap pkt₀.payload pkt₁.payload * k.payloadPerm }
  left_inv k := by
    ext : 1
    · exact inv_mul_cancel_right k.blinding u
    · funext j
      exact add_sub_cancel_right _ _
    · rfl
    · rfl
    · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]
  right_inv k := by
    ext : 1
    · exact mul_inv_cancel_right k.blinding u
    · funext j
      exact sub_add_cancel _ _
    · rfl
    · rfl
    · simp only [← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Applying `rekeyHopEquiv` aligns both `extractHopSlot` and `sphinxPeelHop` on `pkt₁` with those
on `pkt₀`. -/
private theorem peelHop_rekeyHopEquiv [DecidableEq Payload] (hL : 0 < L) {u : (ZMod q)ˣ}
    {pkt₀ pkt₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (hu : pkt₁.header.groupElem = u • pkt₀.header.groupElem)
    (k : SphinxHopKey q L Unit Slot Tag Payload) :
    (extractHopSlot hL (rekeyHopEquiv u pkt₀ pkt₁ k) pkt₁,
      sphinxPeelHop hL (rekeyHopEquiv u pkt₀ pkt₁ k) pkt₁) =
      (extractHopSlot hL k pkt₀, sphinxPeelHop hL k pkt₀) := by
  have hroute (j : Fin L) :
      pkt₁.header.routingInfo j - (rekeyHopEquiv u pkt₀ pkt₁ k).routeMask j =
        pkt₀.header.routingInfo j - k.routeMask j := by
    simp only [rekeyHopEquiv, Equiv.coe_fn_mk]
    abel
  refine Prod.ext (by simp only [extractHopSlot, hroute ⟨0, hL⟩])
    (SphinxPacket.ext (SphinxHeader.ext ?_ ?_ (by simp only [sphinxPeelHop, hroute ⟨0, hL⟩])) ?_)
  · simp only [sphinxPeelHop, rekeyHopEquiv, Equiv.coe_fn_mk, hu, Units.smul_def, smul_smul,
      Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · exact congrArg (shiftLeftPad k.padSlot) (funext hroute)
  · change ((Equiv.swap pkt₀.payload pkt₁.payload * k.payloadPerm)⁻¹) pkt₁.payload =
      k.payloadPerm⁻¹ pkt₀.payload
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_right]

/-- Idealized `groupElem`-keyed uniform-key Sphinx hop output invariance step (not the computational
DDH/PRF/PRP unlinkability theorem of [DanezisGoldberg2009]): in a prime-order group `G`
(`Fintype.card G = q`), whenever both batches `pkts₀, pkts₁` have distinct nonzero `groupElem`
headers, `idealSphinxHopDist` produces the exact same joint distribution over
`(extractHopSlot, sphinxPeelHop)` outputs. -/
theorem idealSphinxHopDist_eq [Fact q.Prime] [Fintype G] [DecidableEq G] (hL : 0 < L)
    [Fintype Slot] [Fintype Tag] [Fintype Payload] [DecidableEq Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0)
    (hinj₀ : Function.Injective fun i => (pkts₀ i).header.groupElem)
    (hinj₁ : Function.Injective fun i => (pkts₁ i).header.groupElem) :
    idealSphinxHopDist q hL pkts₀ = idealSphinxHopDist q hL pkts₁ := by
  have hex : ∀ i : Fin n, ∃ u : (ZMod q)ˣ,
      (pkts₁ i).header.groupElem = u • (pkts₀ i).header.groupElem := fun i =>
    let ⟨u, hu⟩ := (ZMod.exists_units_smul_eq_iff_ne_zero hcard (h₀ i)).mpr (h₁ i)
    ⟨u, hu.symm⟩
  choose u hu using hex
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hinj₀ hinj₁
  simp only [idealSphinxHopDist]
  congr 1
  funext π
  let rekeyAt : G → SphinxHopKey q L Unit Slot Tag Payload ≃
      SphinxHopKey q L Unit Slot Tag Payload :=
    Function.extend (fun i : Fin n => (pkts₁ i).header.groupElem)
      (fun i => rekeyHopEquiv (u i) (pkts₀ i) (pkts₁ i)) (fun _ => Equiv.refl _)
  let e := (Equiv.arrowCongr σ (Equiv.refl (SphinxHopKey q L Unit Slot Tag Payload))).trans
    (Equiv.piCongrRight rekeyAt)
  relabel_uniform e with keyOf
  funext i
  have hσs : σ.symm (pkts₁ (π i)).header.groupElem = (pkts₀ (π i)).header.groupElem :=
    (Equiv.symm_apply_eq σ).mpr (hσ (π i)).symm
  simp only [e, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.refl_apply, rekeyAt, hinj₁.extend_apply, hσs]
  exact (peelHop_rekeyHopEquiv hL (hu (π i)) (keyOf (pkts₀ (π i)).header.groupElem)).symm

/-- Idealized `groupElem`-keyed uniform-key Sphinx hop unlinkability step (`Game.advantage = 0`,
not the computational DDH/PRF/PRP endpoint of [DanezisGoldberg2009]): any two batches with distinct
nonzero `groupElem` headers have distinguishing advantage `0`. -/
theorem idealSphinx_onionUnlinkability_advantage_zero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hL : 0 < L) [Fintype Slot] [Fintype Tag] [Fintype Payload] [DecidableEq Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0)
    (hinj₀ : Function.Injective fun i => (pkts₀ i).header.groupElem)
    (hinj₁ : Function.Injective fun i => (pkts₁ i).header.groupElem)
    (D : (Fin n → Slot × SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game) :
    Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist q hL) pkts₀ pkts₁ D false)
      (onionUnlinkabilityGame (idealSphinxHopDist q hL) pkts₀ pkts₁ D true) = 0 := by
  simp only [onionUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte]
  rw [idealSphinxHopDist_eq hL hcard h₀ h₁ hinj₀ hinj₁, Game.advantage_self]

/-- Idealized `groupElem`-keyed uniform-key `Game.IndistinguishableWithin` Sphinx unlinkability
step (`ε = 0`, not the computational endpoint of [DanezisGoldberg2009]) over any security-parameter
indexed family of prime-order groups and distinct-header packet batches. -/
theorem idealSphinx_onionUnlinkability_indistinguishableWithin (qF LF nF : ℕ → ℕ)
    (GF SlotF TagF PayloadF : ℕ → Type*)
    [∀ m, Fact (qF m).Prime] [∀ m, Fintype (GF m)] [∀ m, DecidableEq (GF m)]
    [∀ m, AddCommGroup (GF m)] [∀ m, Module (ZMod (qF m)) (GF m)]
    [∀ m, AddCommGroup (SlotF m)] [∀ m, Fintype (SlotF m)]
    [∀ m, AddCommGroup (TagF m)] [∀ m, Fintype (TagF m)]
    [∀ m, Fintype (PayloadF m)] [∀ m, DecidableEq (PayloadF m)]
    (hLF : ∀ m, 0 < LF m)
    (hcard : ∀ m, Fintype.card (GF m) = qF m)
    (pkts₀ pkts₁ : ∀ m, Fin (nF m) →
      SphinxPacket (GF m) (SphinxSlot (SlotF m) (TagF m)) (TagF m) (PayloadF m) (LF m))
    (h₀ : ∀ m i, (pkts₀ m i).header.groupElem ≠ 0)
    (h₁ : ∀ m i, (pkts₁ m i).header.groupElem ≠ 0)
    (hinj₀ : ∀ m, Function.Injective fun i => (pkts₀ m i).header.groupElem)
    (hinj₁ : ∀ m, Function.Injective fun i => (pkts₁ m i).header.groupElem)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ m,
      (Fin (nF m) → SlotF m ×
        SphinxPacket (GF m) (SphinxSlot (SlotF m) (TagF m)) (TagF m) (PayloadF m) (LF m)) → Game) :
    Game.IndistinguishableWithin
      (fun A m => onionUnlinkabilityGame (idealSphinxHopDist (qF m) (hLF m))
        (pkts₀ m) (pkts₁ m) (D A m) false)
      (fun A m => onionUnlinkabilityGame (idealSphinxHopDist (qF m) (hLF m))
        (pkts₀ m) (pkts₁ m) (D A m) true)
      Within (fun _ _ => 0) := by
  intro m _ A _
  rw [idealSphinx_onionUnlinkability_advantage_zero (hLF m) (hcard m) (h₀ m) (h₁ m)
    (hinj₀ m) (hinj₁ m) (D A m)]

/-- Replay-distinguisher boundary theorem: because `idealSphinxHopDist` keys hop secrets by
`pkt.header.groupElem` without replay dropping, comparing a duplicate replay batch `![p, p]`
against a distinct-header batch `![p, qPkt]` (`p.header.groupElem ≠ qPkt.header.groupElem`) yields
strictly positive `Game.advantage` for the output-collision distinguisher. -/
theorem idealSphinx_replay_advantage_pos [NeZero q] [Fintype G] [DecidableEq G] (hL : 0 < L)
    [Fintype Slot] [Fintype Tag] [Fintype Payload] [DecidableEq Payload]
    {p qPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (hne : p.header.groupElem ≠ qPkt.header.groupElem) :
    let D : (Fin 2 → Slot × SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game :=
      fun out => PMF.pure (decide ((out 0).2.header.groupElem = (out 1).2.header.groupElem))
    0 < Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist q hL) ![p, p] ![p, qPkt] D false)
      (onionUnlinkabilityGame (idealSphinxHopDist q hL) ![p, p] ![p, qPkt] D true) := by
  intro D
  set g₀ := onionUnlinkabilityGame (idealSphinxHopDist q hL) ![p, p] ![p, qPkt] D false
  set g₁ := onionUnlinkabilityGame (idealSphinxHopDist q hL) ![p, p] ![p, qPkt] D true
  have hrep : ∀ i : Fin 2, ((![p, p] : Fin 2 → _) i) = p := fun i => by fin_cases i <;> rfl
  have hg₀ : g₀ = PMF.pure true := by
    simp only [g₀, onionUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte, idealSphinxHopDist,
      PMF.bind_bind, D]
    have hconst : ∀ π : Equiv.Perm (Fin 2),
        ((PMF.uniformOfFintype (G → SphinxHopKey q L Unit Slot Tag Payload)).bind fun keyOf =>
          PMF.pure (decide
            ((sphinxPeelHop hL (keyOf ((![p, p] (π 0)).header.groupElem))
                (![p, p] (π 0))).header.groupElem =
             (sphinxPeelHop hL (keyOf ((![p, p] (π 1)).header.groupElem))
                (![p, p] (π 1))).header.groupElem))) =
        PMF.pure true := fun π => by
      simp only [hrep, decide_true, PMF.bind_const]
    have hstep : ∀ π : Equiv.Perm (Fin 2),
        ((PMF.uniformOfFintype (G → SphinxHopKey q L Unit Slot Tag Payload)).map fun keyOf i =>
          (extractHopSlot hL (keyOf (![p, p] (π i)).header.groupElem) (![p, p] (π i)),
            sphinxPeelHop hL (keyOf (![p, p] (π i)).header.groupElem) (![p, p] (π i)))).bind
          (fun out => PMF.pure (decide ((out 0).2.header.groupElem = (out 1).2.header.groupElem))) =
        PMF.pure true := fun π => by
      rw [PMF.bind_map]
      exact hconst π
    simp only [hstep, PMF.bind_const]
  have hfalse : false ∈ g₁.support := by
    simp only [g₁, onionUnlinkabilityGame, ↓reduceIte, idealSphinxHopDist, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff]
    refine ⟨_, ⟨1,
      by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ENNReal.natCast_ne_top],
      ⟨fun _ => ⟨1, fun _ => 0, 0, (), Equiv.refl Payload⟩,
        by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ENNReal.natCast_ne_top],
        rfl⟩⟩, ?_⟩
    simp only [D, PMF.mem_support_pure_iff, Equiv.Perm.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sphinxPeelHop, one_smul]
    exact (decide_eq_false hne).symm
  have hg₁_ne : g₁ true ≠ 1 := by
    intro h1
    have hsum := g₁.tsum_coe
    rw [tsum_bool, h1] at hsum
    have hf0 : g₁ false = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa only [zero_add] using hsum)
    exact (PMF.mem_support_iff g₁ false).mp hfalse hf0
  have hne_prob : g₀ true ≠ g₁ true := by
    rw [hg₀, PMF.pure_apply_self]
    exact hg₁_ne.symm
  rw [Game.advantage]
  have hne_real : (g₀ true).toReal ≠ (g₁ true).toReal := by
    intro heq
    exact hne_prob ((ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top g₀ true)
      (PMF.apply_ne_top g₁ true)).mp heq)
  exact abs_pos.mpr (sub_ne_zero.mpr hne_real)

end SphinxUnlinkability

/-! ### Boundary attack witnesses and inline `ZMod 5` non-vacuity checks -/

section Witnesses

/-- Boundary attack witness for an identity onion hop (`PMF.pure`, `Game.advantage = 1`): omitting
blinding, masking, and permutation allows distinguishing two swapped packet batches with distinct
header group elements `α₀ ≠ α₁` with exact advantage `1`. -/
theorem brokenOnion_unlinkability_advantage_one {L : ℕ} {G Slot Tag Payload : Type*}
    [DecidableEq G] {α₀ α₁ : G} (hne : α₀ ≠ α₁)
    (r : Fin L → SphinxSlot Slot Tag) (t : Tag) (m : Payload) :
    let p₀ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L := ⟨⟨α₀, r, t⟩, m⟩
    let p₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L := ⟨⟨α₁, r, t⟩, m⟩
    let D : (Fin 2 → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game :=
      fun out => PMF.pure (decide ((out 0).header.groupElem = α₀))
    Game.advantage
      (onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D true) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm ?_ ?_ <;>
    simp [onionUnlinkabilityGame, hne.symm]

-- Concrete `ZMod 5` non-vacuity and replay-separation check for `idealSphinxHopDist`:
-- (1) distinct nonzero headers `(1, 2)` vs `(2, 1)` achieve `Game.advantage = 0 < 1`, while
-- (2) duplicate replay `![p₀, p₀]` vs `![p₀, p₁]` has strictly positive advantage.
private example
    (D : (Fin 2 → ZMod 5 × SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5))
      (ZMod 5) (ZMod 5) 3) → Game) :
    let p₀ : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 3 :=
      ⟨⟨1, fun _ => 0, 0⟩, 0⟩
    let p₁ : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 3 :=
      ⟨⟨2, fun _ => ⟨1, 1⟩, 1⟩, 1⟩
    let Drep : (Fin 2 → ZMod 5 × SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5))
        (ZMod 5) (ZMod 5) 3) → Game :=
      fun out => PMF.pure (decide ((out 0).2.header.groupElem = (out 1).2.header.groupElem))
    Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide)) ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide)) ![p₀, p₁] ![p₁, p₀] D true) < 1 ∧
    0 < Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide))
        ![p₀, p₀] ![p₀, p₁] Drep false)
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (by decide))
        ![p₀, p₀] ![p₀, p₁] Drep true) := by
  intro p₀ p₁ Drep
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h12 : (1 : ZMod 5) ≠ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₀ : ∀ i : Fin 2, ((![p₀, p₁] : Fin 2 → _) i).header.groupElem ≠ 0 := fun i => by
    fin_cases i
    · exact h1
    · exact h2
  have h₁ : ∀ i : Fin 2, ((![p₁, p₀] : Fin 2 → _) i).header.groupElem ≠ 0 := fun i => by
    fin_cases i
    · exact h2
    · exact h1
  have hinj₀ : Function.Injective fun i : Fin 2 =>
      ((![p₀, p₁] : Fin 2 → _) i).header.groupElem := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h12
    · exact absurd hij.symm h12
    · rfl
  have hinj₁ : Function.Injective fun i : Fin 2 =>
      ((![p₁, p₀] : Fin 2 → _) i).header.groupElem := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm h12
    · exact absurd hij h12
    · rfl
  refine ⟨?_, idealSphinx_replay_advantage_pos (by decide) h12⟩
  rw [idealSphinx_onionUnlinkability_advantage_zero
    (by decide) (ZMod.card 5) h₀ h₁ hinj₀ hinj₁ D]
  exact zero_lt_one

-- Concrete 2-hop `ZMod 5` check (`k = 2 < L = 3`) exercising non-additive payload permutation,
-- trailing-slot masking, `peelRouteVerified` acceptance, and payload exit-prefix tamper
-- rejection (`peelRouteVerified = none`).
private example :
    let hL : 0 < 3 := by decide
    let macFn : Unit → ZMod 5 → (Fin 3 → SphinxSlot (ZMod 5) (ZMod 5)) → ZMod 5 :=
      fun _ α r => α + (r 0).node + (r 1).node + (r 2).node
    let perm0 : Equiv.Perm (Fin (1 + 1) → ZMod 5) :=
      Equiv.swap (prependZeroPrefix (κ := 1) ![4]) ![1, 2]
    let perm1 : Equiv.Perm (Fin (1 + 1) → ZMod 5) :=
      Equiv.swap (prependZeroPrefix (κ := 1) ![4]) ![3, 4]
    let k₀ : SphinxHopKey 5 3 Unit (ZMod 5) (ZMod 5) (Fin (1 + 1) → ZMod 5) :=
      ⟨1, fun _ => ⟨1, 2⟩, ⟨3, 4⟩, (), perm0⟩
    let k₁ : SphinxHopKey 5 3 Unit (ZMod 5) (ZMod 5) (Fin (1 + 1) → ZMod 5) :=
      ⟨1, fun _ => ⟨2, 1⟩, ⟨4, 3⟩, (), perm1⟩
    let route : SphinxRoute (ZMod 5) _ 2 := ⟨![2, 4], ![k₀, k₁]⟩
    let pkt : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5)
        (Fin (1 + 1) → ZMod 5) 3 :=
      ⟨⟨1, fun _ => 0, 1⟩, prependZeroPrefix (κ := 1) ![4]⟩
    let wrapped := wrapOnion macFn route pkt
    let tamperedPay : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5)
        (Fin (1 + 1) → ZMod 5) 3 :=
      ⟨wrapped.header, ![1, 2]⟩
    (wrapped.header.routingInfo 2).node = 3 ∧
      (∀ i : Fin 2, peelRouteVerifyMacs hL macFn route wrapped i = true) ∧
      (peelRouteVerified hL macFn (hasZeroPrefix (κ := 1) (m := 1)) route wrapped).isSome = true ∧
      peelRouteVerified hL macFn (hasZeroPrefix (κ := 1) (m := 1)) route tamperedPay = none := by
  intro hL macFn perm0 perm1 k₀ k₁ route pkt wrapped tamperedPay
  refine ⟨by decide, fun i => peelRoute_wrapOnion_verifyMacs hL macFn (by decide) route pkt i, ?_,
    ?_⟩
  · rw [peelRouteVerified_wrapOnion hL macFn (hasZeroPrefix (κ := 1) (m := 1)) (by decide) route pkt
      (by grind)]
    rfl
  · refine peelRouteVerified_eq_none_of_bad_exit hL macFn _ route tamperedPay ?_
    decide

end Witnesses

end Cslib.Crypto.Protocols.Voting.SphinxOnion
