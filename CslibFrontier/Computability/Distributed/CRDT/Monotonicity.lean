/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CRDT.DataTypes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Semilattice Irrevocable-Emission Coordination-Free Consistency ↔ Monotonicity

This module formalizes a **semilattice irrevocable-emission and monotone-observation model** step
toward #7502 for coordination-free distributed query evaluation over partitionable `CvRDT`
semilattices (motivated by Hellerstein's *CALM Conjecture* [Hellerstein2010], §4.1 Conjecture 1,
and the relational-transducer characterization of Ameloot, Neven, and Van den Bussche
[AmelootNevenVandenBussche2011], §§2.1, 3–6, Proposition 11, Theorem 12, and Corollary 13).

In a partitionable `CvRDT` network with instantaneous pairwise-merge steps over finite replica set
`P` and state semilattice `S` (`[SemilatticeSup S]`):

* **Fixed eager local emission (`t = 0`):** before waiting for cross-replica coordination, each
  replica `p : P` evaluates a fixed output query `emit : S → Finset Fact` locally against its own
  partitioned state `cfg p : S` and accumulates emitted facts irrevocably (`emitted p ∪ emit s'`)
  across arbitrary instantaneous pairwise-merge schedules `(src, dst)` (`runGossipEmit`).
* **Split-brain retraction safety (`SemilatticeCoordinationFreeConsistent P emit`):** across all
  initial partitioned replica configurations `cfg : P → S` and all finite instantaneous
  pairwise-merge schedules `hops`, every fact irrevocably emitted by this fixed eager rule at any
  replica belongs to the globally converged query output `emit (globalMergedState cfg)` (soundness
  `⊆` only; completeness is proved separately in `emitted_eq_global_of_monotone`).

## Main theorems in the semilattice model

1. **Exact Semilattice `iff` Characterization
   (`semilatticeCoordinationFreeConsistent_iff_monotone`):**
   Over any multi-replica network (`[Nontrivial P]`, i.e. at least two distinct replicas), an
   irrevocable fact-emission query `emit : S → Finset Fact` is coordination-free consistent if and
   only if `Monotone emit` holds on the state semilattice `S` (using the two-replica split-brain
   horizontal partition construction of [AmelootNevenVandenBussche2011], §6, proof of Theorem 12).
   Moreover, when `Monotone emit` holds, any schedule covering all distinct ordered pairs
   (`src ≠ dst`) brings every replica's accumulated irrevocable output to the exact global answer
   `emit (globalMergedState cfg)` (`emitted_eq_global_of_monotone`), whereas on a 1-node network
   (`[Subsingleton P]`) every query trivially avoids cross-replica retraction
   (`semilatticeCoordinationFreeConsistent_of_subsingleton`, matching
   [AmelootNevenVandenBussche2011], §4 Example 2).
2. **Preorder-Valued Observable Queries (`semilatticeObservableConsistent_iff_monotone`) and
   Asynchronous `CvRDT.gossipLTS` Bridge:**
   Generalizes the characterization to arbitrary `[Preorder Out]` local observations `q : S → Out`
   (`SemilatticeObservableConsistent P q ↔ Monotone q` under `[Nontrivial P]`), embeds
   instantaneous pairwise-merge schedules into asynchronous `CvRDT.gossipLTS`
   (`gossipReplicaStates_reachable_gossipLTS`), and proves monotone-observation safety across all
   asynchronous pure-gossip executions with arbitrary delay, reordering, duplication, loss, and
   concurrent in-flight packets (`monotone_le_globalMergedState_of_gossipLTS`).
3. **Positive Monotone CRDT Queries:**
   Threshold queries on `GCounter` (`gcounterThresholdEmit`, `gcounterThresholdBool`) and
   membership / monotone selection-projection queries on `GSet` (`gsetMemEmit`, `gsetFilterImage`)
   are proved coordination-free consistent.
4. **Negative Non-Monotone CRDT Queries (Eager Local Emission Retraction Refutations):**
   Set emptiness (`gsetIsEmptyEmit`, [AmelootNevenVandenBussche2011], §5 Example 10), negation /
   tombstone set difference (`TwoPhaseSet.elements`), and exact count (`gcounterExactCountEmit k`)
   all fail monotonicity, so eager `t = 0` local irrevocable emission fails retraction freedom
   (`¬ SemilatticeCoordinationFreeConsistent`) over any `[Nontrivial P]`.

## Model scope relative to primary sources

This module checks soundness (`⊆`, retraction freedom) for a single fixed eager `t = 0` local
emission map `emit : S → Finset Fact` (and likewise a single fixed local observation map
`q : S → Out`) over abstract `SemilatticeSup S` replica states and instantaneous pairwise-merge
schedules `hops : List (P × P)` (bridged to asynchronous `CvRDT.gossipLTS` via
`gossipReplicaStates_reachable_gossipLTS` and `monotone_le_globalMergedState_of_gossipLTS`). It
does not quantify over arbitrary distributed protocols or combine soundness with completeness in
`SemilatticeCoordinationFreeConsistent` (completeness is stated separately in
`emitted_eq_global_of_monotone`), nor does it formalize the full relational transducer networks
`(N, Π)` over database schemas `(S_in, S_sys, S_msg, S_mem)` with `Id`/`All` system relations,
network-topology independence, obliviousness equivalence, and syntactic Datalog / `FO`+`while` /
Dedalus characterizations of [AmelootNevenVandenBussche2011] (§§2-8, Theorems 6, 12, 16, 18 &
Corollaries 13, 14, 17). Those database-transducer and query-language characterizations remain
open under #7502.

## Main definitions

* `Cslib.Distributed.CRDT.globalMergedState`: global semilattice supremum across all replicas `P`.
* `Cslib.Distributed.CRDT.IrrevocableReplicaState`,
  `Cslib.Distributed.CRDT.initIrrevocableState`,
  `Cslib.Distributed.CRDT.gossipEmitStep`,
  `Cslib.Distributed.CRDT.runGossipEmit`: instantaneous pairwise-merge execution with eager
  irrevocable local fact emission.
* `Cslib.Distributed.CRDT.SemilatticeCoordinationFreeConsistent`: split-brain retraction freedom
  (soundness `⊆`) for the fixed eager `t = 0` local emission rule `emit` over `P`.
* `Cslib.Distributed.CRDT.gossipReplicaStates`,
  `Cslib.Distributed.CRDT.SemilatticeObservableConsistent`: preorder-enriched local observation
  consistency across instantaneous pairwise-merge schedules.
* `Cslib.Distributed.CRDT.gcounterThresholdEmit`,
  `Cslib.Distributed.CRDT.gcounterThresholdBool`,
  `Cslib.Distributed.CRDT.gsetMemEmit`,
  `Cslib.Distributed.CRDT.gsetFilterImage`: positive monotone CRDT queries.
* `Cslib.Distributed.CRDT.gsetIsEmptyEmit`,
  `Cslib.Distributed.CRDT.gcounterExactCountEmit`: negative non-monotone emptiness and exact-count
  queries.

## Main results

* `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_of_monotone` and
  `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_iff_monotone`: monotonicity implies
  `SemilatticeCoordinationFreeConsistent P emit` over `[Nonempty P]`, and is equivalent to it over
  `[Nontrivial P]`.
* `Cslib.Distributed.CRDT.emitted_eq_global_of_monotone`: under `Monotone emit`, any schedule
  covering every distinct ordered pair (`src ≠ dst`) converges every replica's irrevocable output
  to `emit (globalMergedState cfg)`.
* `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_of_subsingleton`: on
  `[Subsingleton P]`, `SemilatticeCoordinationFreeConsistent P emit` holds unconditionally, showing
  `[Nontrivial P]` is necessary.
* `Cslib.Distributed.CRDT.semilatticeObservableConsistent_of_monotone` and
  `Cslib.Distributed.CRDT.semilatticeObservableConsistent_iff_monotone`: monotonicity implies
  `SemilatticeObservableConsistent P q` over `[Nonempty P]`, and is equivalent to it over
  `[Nontrivial P]`.
* `Cslib.Distributed.CRDT.gossipReplicaStates_reachable_gossipLTS` and
  `Cslib.Distributed.CRDT.monotone_le_globalMergedState_of_gossipLTS`: embedding of instantaneous
  pairwise-merge schedules into asynchronous `CvRDT.gossipLTS` and monotone-observation safety
  across arbitrary asynchronous pure-gossip executions.
* `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_gcounterThreshold`,
  `Cslib.Distributed.CRDT.semilatticeObservableConsistent_gcounterThresholdBool`,
  `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_gsetMem`, and
  `Cslib.Distributed.CRDT.semilatticeCoordinationFreeConsistent_gsetFilterImage`: positive monotone
  query instantiations.
* `Cslib.Distributed.CRDT.not_semilatticeCoordinationFreeConsistent_gsetIsEmpty`,
  `Cslib.Distributed.CRDT.not_semilatticeCoordinationFreeConsistent_twoPhaseSetElements`, and
  `Cslib.Distributed.CRDT.not_semilatticeCoordinationFreeConsistent_gcounterExactCount`: eager
  `t = 0` local irrevocable-emission retraction refutations for emptiness, set difference /
  negation, and exact count.

## References

* [J. M. Hellerstein, *The Declarative Imperative: Experiences and Conjectures in Distributed
  Logic*][Hellerstein2010]
* [T. J. Ameloot, F. Neven, J. Van den Bussche, *Relational transducers for declarative
  networking*][AmelootNevenVandenBussche2011]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### Semilattice Irrevocable-Emission Gossip Model -/

/-- Globally converged semilattice state `⨆ p : P, cfg p` across all replicas `p : P`. -/
@[expose]
def globalMergedState {P S : Type*} [Fintype P] [Nonempty P] [SemilatticeSup S]
    (cfg : P → S) : S :=
  Finset.univ.sup' Finset.univ_nonempty cfg

/-- Replica states resulting from folding instantaneous pairwise-merge `(· ⊔ ·)` steps `hops`
from `cfg`. -/
@[expose]
def gossipReplicaStates {P S : Type*} [DecidableEq P] [SemilatticeSup S]
    (cfg : P → S) (hops : List (P × P)) : P → S :=
  hops.foldl (fun rep (src, dst) => Function.update rep dst (rep dst ⊔ rep src)) cfg

private theorem gossipReplicaStates_le_of_forall_le {P S : Type*} [DecidableEq P] [SemilatticeSup S]
    (cfg : P → S) (hops : List (P × P)) {u : S} (h : ∀ p, cfg p ≤ u) :
    ∀ p, gossipReplicaStates cfg hops p ≤ u := by
  unfold gossipReplicaStates
  refine hops.foldlRecOn (motive := fun (t : P → S) => ∀ p, t p ≤ u) _ h ?_
  rintro t ht ⟨src, dst⟩ _ p
  rcases eq_or_ne p dst with rfl | hpd <;> simp [*, sup_le (ht _) (ht _)]

/-- Distributed state of replicas running a semilattice `CvRDT` alongside an irrevocable output
accumulator `emitted : P → Finset Fact` (modeling append-only transition outputs
`out(ρ) = ⋃_n out(τ_n)` as in [AmelootNevenVandenBussche2011], §2.1 & §3, pp. 3–4). -/
@[ext]
structure IrrevocableReplicaState (P S Fact : Type*) where
  /-- Current local semilattice state at each replica. -/
  replica : P → S
  /-- Cumulative set of facts irrevocably emitted at each replica so far. -/
  emitted : P → Finset Fact

/-- Initial coordination-free configuration: before any cross-replica messages are exchanged, each
replica `p` evaluates and emits `emit (cfg p)` purely from its own local state `cfg p`. -/
@[expose]
def initIrrevocableState {P S Fact : Type*} (emit : S → Finset Fact) (cfg : P → S) :
    IrrevocableReplicaState P S Fact where
  replica := cfg
  emitted p := emit (cfg p)

/-- One instantaneous pairwise-merge-and-emit step along directed pair `hop = (src, dst)`: `dst`
merges `src`'s state via `(· ⊔ ·)` and irrevocably appends `emit` evaluated at its updated state. -/
@[expose]
def gossipEmitStep {P S Fact : Type*} [DecidableEq P] [SemilatticeSup S] [DecidableEq Fact]
    (emit : S → Finset Fact) (st : IrrevocableReplicaState P S Fact) (hop : P × P) :
    IrrevocableReplicaState P S Fact :=
  let (src, dst) := hop
  let s' := st.replica dst ⊔ st.replica src
  { replica := Function.update st.replica dst s'
    emitted := Function.update st.emitted dst (st.emitted dst ∪ emit s') }

/-- Execute a finite schedule `hops : List (P × P)` of instantaneous pairwise-merge steps starting
from `initIrrevocableState emit cfg`. -/
@[expose]
def runGossipEmit {P S Fact : Type*} [DecidableEq P] [SemilatticeSup S] [DecidableEq Fact]
    (emit : S → Finset Fact) (cfg : P → S) (hops : List (P × P)) :
    IrrevocableReplicaState P S Fact :=
  hops.foldl (gossipEmitStep emit) (initIrrevocableState emit cfg)

/-- Retraction-freedom soundness (`⊆`) for the single fixed eager `t = 0` local-emission rule
`emit` in the semilattice model (step toward #7502, motivated by [Hellerstein2010], §4.1
Conjecture 1, and [AmelootNevenVandenBussche2011], §§4-5): across all partitioned initial
assignments `cfg : P → S` and all instantaneous pairwise-merge schedules `hops`, no replica ever
irrevocably emits a split-brain fact outside the globally converged answer
`emit (globalMergedState cfg)`. This checks soundness for the fixed rule `emit` only (without
quantifying over arbitrary distributed protocols; completeness is proved separately in
`emitted_eq_global_of_monotone`). -/
@[expose]
def SemilatticeCoordinationFreeConsistent (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {S Fact : Type*} [SemilatticeSup S] [DecidableEq Fact] (emit : S → Finset Fact) : Prop :=
  ∀ (cfg : P → S) (hops : List (P × P)) (p : P),
    (runGossipEmit emit cfg hops).emitted p ⊆ emit (globalMergedState cfg)

/-- The split-brain configuration (`p₁` holds `s₁ ≤ s₂`, every other replica holds `s₂`) merges
to `s₂`. -/
private theorem globalMergedState_splitBrain {P S : Type*} [Fintype P] [DecidableEq P]
    [Nonempty P] [SemilatticeSup S] {p₁ p₂ : P} (hp : p₁ ≠ p₂) {s₁ s₂ : S} (hs : s₁ ≤ s₂) :
    globalMergedState (fun q => if q = p₁ then s₁ else s₂) = s₂ :=
  le_antisymm (Finset.sup'_le _ _ fun q _ => by split_ifs; exacts [hs, le_rfl])
    (by simpa [globalMergedState, hp.symm] using
      Finset.le_sup' (fun q => if q = p₁ then s₁ else s₂) (Finset.mem_univ p₂))

section IrrevocableCharacterization

variable {P S Fact : Type*} [Fintype P] [DecidableEq P] [SemilatticeSup S] [DecidableEq Fact]

omit [Fintype P] in
private theorem foldl_gossipEmitStep_replica (emit : S → Finset Fact)
    (st : IrrevocableReplicaState P S Fact) (hops : List (P × P)) :
    (hops.foldl (gossipEmitStep emit) st).replica = gossipReplicaStates st.replica hops := by
  unfold gossipReplicaStates
  exact (List.foldl_hom IrrevocableReplicaState.replica fun _ _ => rfl).symm

omit [Fintype P] in
private theorem foldl_gossipEmitStep_le_bound (emit : S → Finset Fact)
    (st : IrrevocableReplicaState P S Fact) (hops : List (P × P)) (u : S)
    (hrep : ∀ p, st.replica p ≤ u) :
    ∀ p, (hops.foldl (gossipEmitStep emit) st).replica p ≤ u := by
  rw [foldl_gossipEmitStep_replica]
  exact gossipReplicaStates_le_of_forall_le st.replica hops hrep

omit [Fintype P] in
private theorem foldl_gossipEmitStep_mono (emit : S → Finset Fact)
    (st : IrrevocableReplicaState P S Fact) (hops : List (P × P)) :
    (∀ p, st.replica p ≤ (hops.foldl (gossipEmitStep emit) st).replica p) ∧
      (∀ p, st.emitted p ⊆ (hops.foldl (gossipEmitStep emit) st).emitted p) := by
  induction hops generalizing st with
  | nil => exact ⟨fun _ => le_rfl, fun _ => Finset.Subset.refl _⟩
  | cons hop tl ih =>
    obtain ⟨src, dst⟩ := hop
    obtain ⟨ih_rep, ih_em⟩ := ih (gossipEmitStep emit st (src, dst))
    refine ⟨fun p => le_trans ?_ (ih_rep p), fun p => Finset.Subset.trans ?_ (ih_em p)⟩
    · rcases eq_or_ne p dst with rfl | hpd <;> simp [gossipEmitStep, *, le_sup_left]
    · rcases eq_or_ne p dst with rfl | hpd <;> simp [gossipEmitStep, *]

omit [Fintype P] in
private theorem foldl_gossipEmitStep_emitted_sub_of_monotone {emit : S → Finset Fact}
    (hmono : Monotone emit) (st : IrrevocableReplicaState P S Fact)
    (hops : List (P × P)) (u : S)
    (hrep : ∀ p, st.replica p ≤ u)
    (hem : ∀ p, st.emitted p ⊆ emit u) :
    ∀ p, (hops.foldl (gossipEmitStep emit) st).emitted p ⊆ emit u := by
  induction hops generalizing st with
  | nil => exact hem
  | cons hop tl ih =>
    obtain ⟨src, dst⟩ := hop
    refine ih (gossipEmitStep emit st (src, dst)) (fun p => ?_) fun p => ?_
    · rcases eq_or_ne p dst with rfl | hpd <;>
        simp [gossipEmitStep, *, sup_le (hrep _) (hrep _), hrep p]
    · rcases eq_or_ne p dst with rfl | hpd
      · simpa [gossipEmitStep] using Finset.union_subset (hem _) (hmono (sup_le (hrep _) (hrep _)))
      · simp [gossipEmitStep, Function.update_of_ne hpd, hem p]

/-- Every monotone query `emit : S → Finset Fact` is coordination-free consistent over any
nonempty finite replica set `P`. -/
theorem semilatticeCoordinationFreeConsistent_of_monotone [Nonempty P]
    {emit : S → Finset Fact} (hmono : Monotone emit) :
    SemilatticeCoordinationFreeConsistent P emit := fun cfg hops p =>
  foldl_gossipEmitStep_emitted_sub_of_monotone hmono
    (initIrrevocableState emit cfg) hops (globalMergedState cfg)
    (fun q => Finset.le_sup' cfg (Finset.mem_univ q))
    (fun q => hmono (Finset.le_sup' cfg (Finset.mem_univ q)))
    p

/-- Fixed eager `t = 0` semilattice irrevocable-emission retraction-freedom characterization step
(toward #7502, adapting the split-brain horizontal-partition argument of
[AmelootNevenVandenBussche2011], §6 Theorem 12 & Corollary 13, p. 8, to `SemilatticeSup S` states,
motivated by [Hellerstein2010], §4.1 Conjecture 1): over any finite network `P` with at least two
distinct replicas (`[Nontrivial P]`), soundness (`⊆`) of the fixed eager `t = 0` local-emission
rule `emit` (`SemilatticeCoordinationFreeConsistent P emit`, without protocol quantification;
completeness is separate in `emitted_eq_global_of_monotone`) holds if and only if
`Monotone emit`. -/
theorem semilatticeCoordinationFreeConsistent_iff_monotone [Nontrivial P]
    {emit : S → Finset Fact} :
    SemilatticeCoordinationFreeConsistent P emit ↔ Monotone emit := by
  refine ⟨fun hcfc s₁ s₂ hs f hf => ?_, semilatticeCoordinationFreeConsistent_of_monotone⟩
  obtain ⟨p₁, _, hp₁₂⟩ := exists_pair_ne P
  -- Split-brain partition: `p₁` holds `s₁` while every peer `q ≠ p₁` (including `p₂`) holds `s₂`.
  exact globalMergedState_splitBrain hp₁₂ hs ▸
    hcfc (fun q => if q = p₁ then s₁ else s₂) [] p₁ (by simpa [runGossipEmit, initIrrevocableState])

omit [Fintype P] in
private theorem foldl_hops_achieves_pairs (emit : S → Finset Fact)
    (st : IrrevocableReplicaState P S Fact) (hops : List (P × P)) :
    ∀ src dst, (src, dst) ∈ hops →
      st.replica src ≤ (hops.foldl (gossipEmitStep emit) st).replica dst := by
  induction hops generalizing st with
  | nil => simp
  | cons hd tl ih =>
    rintro src dst (_ | ⟨_, htl⟩)
    · exact le_trans (by simp [gossipEmitStep, le_sup_right])
        ((foldl_gossipEmitStep_mono emit _ tl).1 dst)
    · exact le_trans ((foldl_gossipEmitStep_mono emit st [hd]).1 src) (ih _ src dst htl)

/-- Under `Monotone emit`, any instantaneous pairwise-merge schedule `hops` that covers every
distinct ordered pair `(src, dst)` (`∀ src dst, src ≠ dst → (src, dst) ∈ hops`) converges every
replica `p`'s state to `globalMergedState cfg` and its cumulative irrevocable output to the exact
global answer `emit (globalMergedState cfg)`. -/
theorem emitted_eq_global_of_monotone [Nonempty P] {emit : S → Finset Fact}
    (hmono : Monotone emit) (cfg : P → S) {hops : List (P × P)}
    (hcovers : ∀ src dst : P, src ≠ dst → (src, dst) ∈ hops) (p : P) :
    (runGossipEmit emit cfg hops).replica p = globalMergedState cfg ∧
      (runGossipEmit emit cfg hops).emitted p =
        emit (globalMergedState cfg) := by
  have hrep_eq (dst : P) : (runGossipEmit emit cfg hops).replica dst = globalMergedState cfg :=
    le_antisymm (foldl_gossipEmitStep_le_bound emit (initIrrevocableState emit cfg) hops
      (globalMergedState cfg) (fun q => Finset.le_sup' cfg (Finset.mem_univ q)) dst)
      (Finset.sup'_le _ _ fun src _ => by
        rcases eq_or_ne src dst with rfl | hne
        · exact (foldl_gossipEmitStep_mono emit (initIrrevocableState emit cfg) hops).1 src
        · exact foldl_hops_achieves_pairs emit (initIrrevocableState emit cfg) hops src dst
            (hcovers src dst hne))
  refine ⟨hrep_eq p, Finset.Subset.antisymm
    (semilatticeCoordinationFreeConsistent_of_monotone hmono cfg hops p) ?_⟩
  have hinv : ∀ (l : List (P × P)) (st : IrrevocableReplicaState P S Fact),
      (∀ q, emit (st.replica q) ⊆ st.emitted q) →
      ∀ q, emit ((l.foldl (gossipEmitStep emit) st).replica q) ⊆
        (l.foldl (gossipEmitStep emit) st).emitted q := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons hop tl ih =>
      intro st hst
      obtain ⟨src, dst⟩ := hop
      refine ih (gossipEmitStep emit st (src, dst)) fun q => ?_
      rcases eq_or_ne q dst with rfl | hqd
      · simp only [gossipEmitStep, Function.update_self]
        exact Finset.subset_union_right
      · simpa only [gossipEmitStep, Function.update_of_ne hqd] using hst q
  rw [← hrep_eq p]
  exact hinv hops (initIrrevocableState emit cfg) (fun _ => Finset.Subset.refl _) p

/-- Single-replica degeneracy step (toward #7502, after [AmelootNevenVandenBussche2011], §4
Example 2, p. 5): on a 1-replica network (`[Subsingleton P]`),
`SemilatticeCoordinationFreeConsistent P emit` holds for every `emit` (even non-monotone ones),
confirming that `[Nontrivial P]` (`2 ≤ |P|`) in `semilatticeCoordinationFreeConsistent_iff_monotone`
is necessary. -/
theorem semilatticeCoordinationFreeConsistent_of_subsingleton [Nonempty P] [Subsingleton P]
    (emit : S → Finset Fact) :
    SemilatticeCoordinationFreeConsistent P emit := by
  intro cfg hops p
  have hglob : globalMergedState cfg = cfg p :=
    le_antisymm (Finset.sup'_le _ _ fun q _ => (congrArg cfg (Subsingleton.elim q p)).le)
      (Finset.le_sup' cfg (Finset.mem_univ p))
  have hinv (l : List (P × P)) (st : IrrevocableReplicaState P S Fact)
      (hrep : st.replica p = cfg p) (hem : st.emitted p = emit (cfg p)) :
      (l.foldl (gossipEmitStep emit) st).emitted p = emit (cfg p) := by
    induction l generalizing st with
    | nil => exact hem
    | cons hop tl ih =>
      exact ih _
        (by simp [gossipEmitStep, Subsingleton.elim hop.1 p, Subsingleton.elim hop.2 p, hrep])
        (by simp [gossipEmitStep, Subsingleton.elim hop.1 p, Subsingleton.elim hop.2 p, hrep, hem])
  rw [runGossipEmit, hinv hops _ rfl rfl, hglob]

end IrrevocableCharacterization

/-! ### Preorder-Valued Observable Queries (`q : S → Out`) -/

/-- Semilattice observable-query consistency over `[Preorder Out]`: at every point along any
instantaneous pairwise-merge schedule `hops` from any partitioned configuration `cfg : P → S`,
every replica's local observation `q (state p)` is bounded above in `Out` by the globally converged
answer `q (globalMergedState cfg)` (for instance, on `Bool` with `false ≤ true`, once a local
predicate becomes `true` it never flips back to `false` upon merging remote partitions). -/
@[expose]
def SemilatticeObservableConsistent (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {S Out : Type*} [SemilatticeSup S] [Preorder Out] (q : S → Out) : Prop :=
  ∀ (cfg : P → S) (hops : List (P × P)) (p : P),
    q (gossipReplicaStates cfg hops p) ≤ q (globalMergedState cfg)

/-- Every monotone observation `q : S → Out` is observable-consistent over any nonempty finite
replica set `P`. -/
theorem semilatticeObservableConsistent_of_monotone {P S Out : Type*}
    [Fintype P] [DecidableEq P] [Nonempty P] [SemilatticeSup S] [Preorder Out]
    {q : S → Out} (hmono : Monotone q) :
    SemilatticeObservableConsistent P q := fun cfg hops p =>
  hmono (gossipReplicaStates_le_of_forall_le cfg hops
    (fun r => Finset.le_sup' cfg (Finset.mem_univ r)) p)

/-- Semilattice observable-query consistency characterization step (toward #7502): over any finite
network `P` with `[Nontrivial P]`, `SemilatticeObservableConsistent P q` holds if and only if
`Monotone q`. -/
theorem semilatticeObservableConsistent_iff_monotone {P S Out : Type*}
    [Fintype P] [DecidableEq P] [Nontrivial P] [SemilatticeSup S] [Preorder Out]
    {q : S → Out} :
    SemilatticeObservableConsistent P q ↔ Monotone q := by
  refine ⟨fun hobs s₁ s₂ hs => ?_, semilatticeObservableConsistent_of_monotone⟩
  obtain ⟨p₁, _, hp₁₂⟩ := exists_pair_ne P
  simpa [gossipReplicaStates, globalMergedState_splitBrain hp₁₂ hs] using
    hobs (fun r => if r = p₁ then s₁ else s₂) [] p₁

/-! ### Bridge to Asynchronous `CvRDT.gossipLTS` -/

/-- Every instantaneous pairwise-merge schedule `hops` along edges of `G : Digraph P` embeds into
the asynchronous `CvRDT.gossipLTS G` transition system via immediate `send` + `mergeConsume`
pairs, reaching the exact replica vector `gossipReplicaStates s₀.replica hops` with no `.update`
actions. -/
theorem gossipReplicaStates_reachable_gossipLTS {P UId S Op Q : Type*}
    [DecidableEq P] [DecidableEq UId] [DecidableEq S] [SemilatticeSup S]
    (C : CvRDT S Op Q) {G : Digraph P} (s₀ : GossipState P UId S) (hops : List (P × P))
    (hadj : ∀ h ∈ hops, G.Adj h.1 h.2) :
    ∃ (xl : List (GossipAction P UId Op S)) (s : GossipState P UId S),
      (C.gossipLTS G).MTr s₀ xl s ∧
      (∀ act ∈ xl, ∀ p uid op, act ≠ .update p uid op) ∧
      s.replica = gossipReplicaStates s₀.replica hops := by
  induction hops generalizing s₀ with
  | nil => exact ⟨[], s₀, .refl, by simp, rfl⟩
  | cons hop tl ih =>
    obtain ⟨src, dst⟩ := hop
    let pkt : GossipPacket P UId S := ⟨dst, s₀.replica src, s₀.history src⟩
    let s₁ := C.gossipStep s₀ (.send src dst)
    let s₂ := C.gossipStep s₁ (.mergeConsume pkt)
    have hstep : (C.gossipLTS G).MTr s₀ [.send src dst, .mergeConsume pkt] s₂ :=
      .stepL ⟨hadj (src, dst) (List.mem_cons_self ..), rfl⟩
        (.stepL ⟨Multiset.mem_cons_self pkt s₀.inFlight, rfl⟩ .refl)
    obtain ⟨xl, s, hmtr, hnoupd, hrep⟩ := ih s₂ fun h hh => hadj h (List.mem_cons_of_mem _ hh)
    refine ⟨[.send src dst, .mergeConsume pkt] ++ xl, s, LTS.MTr.comp (C.gossipLTS G) hstep hmtr,
      ?_, ?_⟩
    · intro act hact p uid op
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hact
      rcases hact with (rfl | rfl) | hmem
      · exact fun h => nomatch h
      · exact fun h => nomatch h
      · exact hnoupd act hmem p uid op
    · simpa only [gossipReplicaStates, List.foldl_cons, s₂, s₁, CvRDT.gossipStep, pkt] using hrep

/-- Asynchronous `CvRDT.gossipLTS` monotone-observation safety step (toward #7502): along any
pure-gossip (no-`.update`) execution `(C.gossipLTS G).MTr s₀ xl s` (allowing arbitrary packet
delay, reordering, duplication, loss, and concurrent in-flight packets unreachable by
instantaneous `gossipReplicaStates`), if every initially in-flight packet is bounded by
`globalMergedState s₀.replica`, then every replica state stays bounded by
`globalMergedState s₀.replica`, so every monotone observation `q : S → Out` satisfies
`q (s.replica p) ≤ q (globalMergedState s₀.replica)`. -/
theorem monotone_le_globalMergedState_of_gossipLTS {P UId S Op Q Out : Type*}
    [Fintype P] [Nonempty P] [DecidableEq P] [DecidableEq UId] [DecidableEq S]
    [SemilatticeSup S] [Preorder Out]
    (C : CvRDT S Op Q) {G : Digraph P} {s₀ s : GossipState P UId S}
    {xl : List (GossipAction P UId Op S)}
    (hmtr : (C.gossipLTS G).MTr s₀ xl s)
    (hnoupd : ∀ act ∈ xl, ∀ p uid op, act ≠ .update p uid op)
    (hinFlight : ∀ pkt ∈ s₀.inFlight, pkt.payload ≤ globalMergedState s₀.replica)
    {q : S → Out} (hmono : Monotone q) (p : P) :
    q (s.replica p) ≤ q (globalMergedState s₀.replica) := by
  have hbound : ∀ {a b : GossipState P UId S} {acts : List (GossipAction P UId Op S)} (u : S),
      (C.gossipLTS G).MTr a acts b →
      (∀ act ∈ acts, ∀ r uid op, act ≠ .update r uid op) →
      (∀ r, a.replica r ≤ u) →
      (∀ pkt ∈ a.inFlight, pkt.payload ≤ u) →
      (∀ r, b.replica r ≤ u) ∧ (∀ pkt ∈ b.inFlight, pkt.payload ≤ u) := by
    intro a b acts u hm
    induction hm with
    | refl => exact fun _ hr hf => ⟨hr, hf⟩
    | @stepL a₁ act a₂ rest b₁ htr _ ih =>
      intro hno hr hf
      obtain ⟨hen, rfl⟩ := htr
      have hno_tl : ∀ a ∈ rest, ∀ r uid op, a ≠ .update r uid op :=
        fun a ha => hno a (List.mem_cons_of_mem _ ha)
      cases act with
      | update r uid op => exact absurd rfl (hno _ (List.mem_cons_self ..) r uid op)
      | send src dst =>
        refine ih hno_tl hr fun pkt hpkt => ?_
        exact (Multiset.mem_cons.mp hpkt).elim (fun h => h ▸ hr src) (hf pkt)
      | mergeConsume pkt =>
        refine ih hno_tl (fun r => ?_) fun m hm => hf m (Multiset.mem_of_mem_erase hm)
        rcases eq_or_ne r pkt.dest with rfl | hne
        · simpa [CvRDT.gossipStep] using sup_le (hr pkt.dest) (hf pkt hen)
        · simpa [CvRDT.gossipStep, Function.update_of_ne hne] using hr r
      | mergeDuplicate pkt =>
        refine ih hno_tl (fun r => ?_) hf
        rcases eq_or_ne r pkt.dest with rfl | hne
        · simpa [CvRDT.gossipStep] using sup_le (hr pkt.dest) (hf pkt hen)
        · simpa [CvRDT.gossipStep, Function.update_of_ne hne] using hr r
      | drop pkt =>
        exact ih hno_tl hr fun m hm => hf m (Multiset.mem_of_mem_erase hm)
  exact hmono ((hbound (globalMergedState s₀.replica) hmtr hnoupd
    (fun r => Finset.le_sup' s₀.replica (Finset.mem_univ r)) hinFlight).1 p)

/-! ### Positive Monotone CRDT Query Instantiations -/

/-- Threshold fact emission on `GCounter Q` (`k ≤ c.value`), e.g. quorum/threshold crossing
([Hellerstein2010], §3.4.3 & §4.1, PDF pp. 9, 11). -/
@[expose]
def gcounterThresholdEmit {Q : Type*} [Fintype Q] (k : ℕ) (c : GCounter Q) : Finset Unit :=
  if k ≤ c.value then {()} else ∅

/-- Boolean threshold observation `decide (k ≤ c.value)` on `GCounter Q`. -/
@[expose]
def gcounterThresholdBool {Q : Type*} [Fintype Q] (k : ℕ) (c : GCounter Q) : Bool :=
  decide (k ≤ c.value)

/-- Existential / element-membership fact emission on `GSet α` (`Finset α`). -/
@[expose]
def gsetMemEmit {α : Type*} [DecidableEq α] (x : α) (s : Finset α) : Finset Unit :=
  if x ∈ s then {()} else ∅

/-- Monotone relational selection-and-projection query `(s.filter (pred · = true)).image f` on
`GSet α`. -/
@[expose]
def gsetFilterImage {α β : Type*} [DecidableEq β] (pred : α → Bool) (f : α → β)
    (s : Finset α) : Finset β :=
  (s.filter (fun a => pred a = true)).image f

theorem monotone_gcounterThresholdEmit {Q : Type*} [Fintype Q] (k : ℕ) :
    Monotone (gcounterThresholdEmit (Q := Q) k) := fun c₁ c₂ hc _ hu => by
  by_cases h₁ : k ≤ c₁.value <;> simp [gcounterThresholdEmit, h₁] at hu
  simp [gcounterThresholdEmit, h₁.trans (GCounter.mono_value hc)]

theorem semilatticeCoordinationFreeConsistent_gcounterThreshold
    (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {Q : Type*} [Fintype Q] (k : ℕ) :
    SemilatticeCoordinationFreeConsistent P (gcounterThresholdEmit (Q := Q) k) :=
  semilatticeCoordinationFreeConsistent_of_monotone (monotone_gcounterThresholdEmit k)

theorem monotone_gcounterThresholdBool {Q : Type*} [Fintype Q] (k : ℕ) :
    Monotone (gcounterThresholdBool (Q := Q) k) := fun _ _ hc => by
  simpa only [gcounterThresholdBool, Bool.le_iff_imp, decide_eq_true_eq] using
    fun h => h.trans (GCounter.mono_value hc)

theorem semilatticeObservableConsistent_gcounterThresholdBool
    (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {Q : Type*} [Fintype Q] (k : ℕ) :
    SemilatticeObservableConsistent P (gcounterThresholdBool (Q := Q) k) :=
  semilatticeObservableConsistent_of_monotone (monotone_gcounterThresholdBool k)

theorem monotone_gsetMemEmit {α : Type*} [DecidableEq α] (x : α) :
    Monotone (gsetMemEmit x) := fun s₁ _ hs _ hu => by
  by_cases hx : x ∈ s₁ <;> simp [gsetMemEmit, hx] at hu
  simp [gsetMemEmit, hs hx]

theorem semilatticeCoordinationFreeConsistent_gsetMem
    (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {α : Type*} [DecidableEq α] (x : α) :
    SemilatticeCoordinationFreeConsistent P (gsetMemEmit x) :=
  semilatticeCoordinationFreeConsistent_of_monotone (monotone_gsetMemEmit x)

theorem monotone_gsetFilterImage {α β : Type*} [DecidableEq β] (pred : α → Bool) (f : α → β) :
    Monotone (gsetFilterImage pred f) :=
  fun _ _ hs => Finset.image_subset_image (Finset.filter_subset_filter _ hs)

theorem semilatticeCoordinationFreeConsistent_gsetFilterImage
    (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    {α β : Type*} [DecidableEq α] [DecidableEq β] (pred : α → Bool) (f : α → β) :
    SemilatticeCoordinationFreeConsistent P (gsetFilterImage pred f) :=
  semilatticeCoordinationFreeConsistent_of_monotone (monotone_gsetFilterImage pred f)

/-! ### Negative Non-Monotone CRDT Query Instantiations (Split-Brain Retractions) -/

/-- Emptiness fact emission on `GSet α` (`s = ∅`, [AmelootNevenVandenBussche2011], §5 Example 10,
p. 7). -/
@[expose]
def gsetIsEmptyEmit {α : Type*} [DecidableEq α] (s : Finset α) : Finset Unit :=
  if s = ∅ then {()} else ∅

/-- Exact-count fact emission on `GCounter Q` (`c.value = k`). -/
@[expose]
def gcounterExactCountEmit {Q : Type*} [Fintype Q] (k : ℕ) (c : GCounter Q) : Finset Unit :=
  if c.value = k then {()} else ∅

/-- Semilattice emptiness non-monotonicity step (toward #7502, after
[AmelootNevenVandenBussche2011], §5 Example 10, p. 7): set emptiness (`gsetIsEmptyEmit`) is
non-monotone, so eager `t = 0` local irrevocable emission of `gsetIsEmptyEmit` fails retraction
freedom (`¬ SemilatticeCoordinationFreeConsistent`) over `[Nontrivial P]`. -/
theorem not_semilatticeCoordinationFreeConsistent_gsetIsEmpty
    (P : Type*) [Fintype P] [DecidableEq P] [Nontrivial P]
    {α : Type*} [DecidableEq α] [Nonempty α] :
    ¬ SemilatticeCoordinationFreeConsistent P (gsetIsEmptyEmit (α := α)) := by
  rw [semilatticeCoordinationFreeConsistent_iff_monotone]
  obtain ⟨x⟩ := ‹Nonempty α›
  intro hmono
  have hmem := hmono (Finset.empty_subset {x}) (by simp [gsetIsEmptyEmit] : () ∈ gsetIsEmptyEmit ∅)
  simp [gsetIsEmptyEmit] at hmem

/-- Set difference / tombstone negation (`TwoPhaseSet.elements : s ↦ s.added \ s.removed`) is
non-monotone in `TwoPhaseSet α` (step toward #7502), so eager `t = 0` local irrevocable emission
of `TwoPhaseSet.elements` fails retraction freedom (`¬ SemilatticeCoordinationFreeConsistent`)
over `[Nontrivial P]`. -/
theorem not_semilatticeCoordinationFreeConsistent_twoPhaseSetElements
    (P : Type*) [Fintype P] [DecidableEq P] [Nontrivial P]
    {α : Type*} [DecidableEq α] [Nonempty α] :
    ¬ SemilatticeCoordinationFreeConsistent P (TwoPhaseSet.elements (α := α)) := by
  rw [semilatticeCoordinationFreeConsistent_iff_monotone]
  intro hmono
  obtain ⟨x⟩ := ‹Nonempty α›
  let s₁ : TwoPhaseSet α := (TwoPhaseSet.empty).add x
  have hmem₂ : x ∈ (s₁.remove x).elements :=
    hmono (TwoPhaseSet.le_applyOp (.remove x) s₁)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x ∅, Finset.notMem_empty x⟩)
  exact (TwoPhaseSet.not_mem_elements_of_le_of_removed
    (Finset.mem_insert_self x s₁.removed) le_rfl).2 hmem₂

/-- Exact-count non-monotonicity step (toward #7502): exact-count queries (`c.value = k`) on
`GCounter Q` (`[Nonempty Q]`) fail monotonicity for every `k : ℕ`, so eager `t = 0` local
irrevocable emission of `gcounterExactCountEmit` fails retraction freedom
(`¬ SemilatticeCoordinationFreeConsistent`) over `[Nontrivial P]`. -/
theorem not_semilatticeCoordinationFreeConsistent_gcounterExactCount
    (P : Type*) [Fintype P] [DecidableEq P] [Nontrivial P]
    {Q : Type*} [Fintype Q] [Nonempty Q] (k : ℕ) :
    ¬ SemilatticeCoordinationFreeConsistent P (gcounterExactCountEmit (Q := Q) k) := by
  classical
  rw [semilatticeCoordinationFreeConsistent_iff_monotone]
  intro hmono
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  let c₁ : GCounter Q := ⟨Function.update 0 q₀ k⟩
  let c₂ : GCounter Q := c₁.inc q₀
  have hc₁_val : c₁.value = k := by
    simp only [GCounter.value, c₁]
    rw [Finset.sum_eq_single q₀ (fun x _ hx => Function.update_of_ne hx ..) (by simp),
      Function.update_self]
  have hmem₂ : () ∈ gcounterExactCountEmit k c₂ :=
    hmono (GCounter.le_inc q₀ c₁) (by simp [gcounterExactCountEmit, hc₁_val])
  simp [gcounterExactCountEmit, c₂, GCounter.value_inc, hc₁_val] at hmem₂

end Cslib.Distributed.CRDT
