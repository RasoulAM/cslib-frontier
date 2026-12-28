/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Store
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseClosure
public import CslibFrontier.Algorithms.ShortestPaths.BoundedSearch
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.ProdSigma

/-!
# Checking dynamic controllability by reducing away upper-case edges

`STNU.reductionCheck` is the algorithm of Cairo, Hunsberger and Rizzi, for a network with numbered
time-points and links. It validates well-formedness and executable activations up front, generates
ordinary edges with the three rules of `UpperCaseReduction` one link at a time, and keeps a
potential of the ordinary and the lower-case edges. It answers `false` when validation fails, when
there is no potential any more, or if the fail-closed round budget is exhausted, and `true` when
all links are finished.

## Main definitions

* `STNU.reductionCheck`: the program.

## Main results

* `STNU.reductionCheck_eq_true_iff`: it answers `true` if and only if the network is well-formed,
  has executable activations, and is dynamically controllable with instantaneous reaction.
* `STNU.reductionCheck_iff`: on a well-formed network with executable activations, it answers `true`
  exactly when the network is dynamically controllable with instantaneous reaction.

## Proof

Both searches of a round are the same nearest-first search (`ShortestPaths.boundedSearch`), which
goes backwards only through time-points at a distance below a bound. The first one finds the edges
into the end of a link. The second one repairs the potential: it runs on the reversed arcs with the
potential negated, and goes on only where the potential decreases.

Before each round, the finished links are closed under their rules and no unfinished link can change
that (`Inv`). The potentials of the activations increase along the links under way, so none is
reached twice, and there are at most two rounds for each link. At the end the edges are closed
under all rules and have a potential, so `STNU.IsReduced.isDynamicallyControllable` applies.

## Relation to the source

The program is the source's Algorithm 1 with these differences.

* As printed, the search for a link starts from the lower-case edges into its end too, which
  include its own. No rule allows that. Here only the lower-case edges of other links are used.
* A link is blocked if there is a short enough edge into its end from the activation of an
  unfinished link. The source does not say that the edge must be ordinary. If lower-case edges
  counted, a link could block itself. Here only ordinary edges count.
* As printed, the stack starts with a time-point `Z` that is not defined. Here it starts with an
  unfinished link.
* The source fails if the link that blocks is already under way. This cannot happen while there is a
  potential, so the program does not test for it.
* The source repairs the potential by raising it at the tails of edges, backwards from the
  activation. As printed, this does not stop when there is a negative loop, and the test for one
  comes only after it. Here the potential of the activation is lowered, the search goes forwards and
  passes each time-point once, and then the edges into the activation are tested.
* The source also returns the network with the new edges, and the program only the answer.
* The nearest time-point is found by looking at all of them, not with a heap. The running time
  is proved for a word-RAM program with the same rounds, in
  `CslibFrontier.Algorithms.WordRAM.TemporalNetworks.SparseChecker`.
* Times lie in any linearly ordered commutative group, where the source has the reals.
* Well-formedness (positive lower bounds, ordered bounds, distinct contingent targets) and
  executable activations are checked up front before running the rounds, and the round loop fails
  closed (`false`) if its `2 * m + 1` round budget is exhausted.

Activations must be executable, as in the source.

## References

* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Section 3 and Algorithm 1.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {n m : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]

/-! ### The program -/

/-- The ordinary edges found so far, a potential, the unfinished links and those under way. -/
structure Rounds (n m : ℕ) (G : Type*) where
  /-- The ordinary edges, as a square table. -/
  edges : Vector (WithTop G) (n * n)
  /-- The potential. -/
  pot : Vector G n
  /-- The unfinished links. -/
  todo : List (Fin m)
  /-- The links under way, the last one first. -/
  stack : List (Fin m)

omit [AddCommGroup G] [LinearOrder G] in
/-- The ordinary edge from `p` to `q`. -/
@[expose] def Rounds.edge (s : Rounds n m G) (p q : Fin n) : WithTop G :=
  fetch finProdFinEquiv s.edges (p, q)

/-- The shortest lower-case edge from `p` to `q`. -/
@[expose] def lowerArc (N : STNU (Fin n) (Fin m) G) (p q : Fin n) : WithTop G :=
  N.linkArc (fun k => N.lower k) p q

/-- The lengths of the edges into the end of `k` that *relax* and *lower* give. -/
@[expose] def close (N : STNU (Fin n) (Fin m) G) (s : Rounds n m G) (k : Fin m) :
    Vector (WithTop G) n :=
  boundedSearch (N.closingArc s.edge k) (s.pot[·]) (fun _ => N.upper k - N.lower k) n
    (List.finRange n)
    (.ofFn fun p => s.edge p (N.tgt k))

/-- The ordinary edges after a round for `k`. -/
@[expose] def reduce (N : STNU (Fin n) (Fin m) G) (s : Rounds n m G) (k : Fin m) :
    Vector (WithTop G) (n * n) :=
  let d := N.close s k
  store finProdFinEquiv fun p => N.shorten s.edge k (d[·]) p.1 p.2

/-- Repair the potential `h` after the edges into `a` have become shorter: the search goes forwards
from `a`, through the time-points whose potential decreases. It is `none` if `a` itself would have
to decrease again, which means that there is a negative loop. -/
@[expose] def repair (N : STNU (Fin n) (Fin m) G) (O : Fin n → Fin n → WithTop G) (h : Vector G n)
    (a : Fin n) : Option (Vector G n) :=
  let b : WithTop G := Finset.univ.inf fun p => ((h[p] : G) : WithTop G) + O p a
  let d := boundedSearch (fun v u => if v = a then ⊤ else min (O u v) (N.lowerArc u v))
    (fun v => -h[v])
    (h[·]) n (List.finRange n) (.ofFn fun v => if v = a then b else ⊤)
  let h' : Vector G n := .ofFn fun v => (min ((h[v] : G) : WithTop G) d[v]).untopD 0
  if ∀ p : Fin n, ((h'[a] : G) : WithTop G) ≤ (h'[p] : G) + O p a then some h' else none

/-- The rounds. One round shortens the edges into the end and the activation of the link that was
reached last. If the activation of another unfinished link blocks it, that link is next. Otherwise
it is finished.

This variant returns `true` when the counter reaches `0`, matching the fixed-budget word-RAM loop
on statically validated instances (`rounds_init_iff`). Use `STNU.reductionCheck` for fail-closed
validation and budget exhaustion. -/
@[expose] def rounds (N : STNU (Fin n) (Fin m) G) : ℕ → Rounds n m G → Bool
  | 0, _ => true
  | c + 1, s =>
    match s.stack ++ s.todo with
    | [] => true
    | k :: _ =>
      let edges := N.reduce s k
      match N.repair (fun p q => fetch finProdFinEquiv edges (p, q)) s.pot (N.act k) with
      | none => false
      | some pot =>
        match s.todo.find? fun j => fetch finProdFinEquiv edges (N.act j, N.tgt k) <
            ((N.upper k - N.lower k : G) : WithTop G) with
        | some j => N.rounds c ⟨edges, pot, s.todo, j :: k :: s.stack.tail⟩
        | none => N.rounds c ⟨edges, pot, s.todo.erase k, s.stack.tail⟩

/-- Fail-closed rounds: performs the same per-round updates as `STNU.rounds`, returning `false`
whenever the round budget is exhausted before all links finish. -/
private def checkedRounds (N : STNU (Fin n) (Fin m) G) : ℕ → Rounds n m G → Bool
  | 0, _ => false
  | c + 1, s =>
    match s.stack ++ s.todo with
    | [] => true
    | k :: _ =>
      let edges := N.reduce s k
      match N.repair (fun p q => fetch finProdFinEquiv edges (p, q)) s.pot (N.act k) with
      | none => false
      | some pot =>
        match s.todo.find? fun j => fetch finProdFinEquiv edges (N.act j, N.tgt k) <
            ((N.upper k - N.lower k : G) : WithTop G) with
        | some j => N.checkedRounds c ⟨edges, pot, s.todo, j :: k :: s.stack.tail⟩
        | none => N.checkedRounds c ⟨edges, pot, s.todo.erase k, s.stack.tail⟩

/-- The graph of arcs that are given by their start, their length and their end. -/
private abbrev arcGraph (n : ℕ) (G : Type*) : ArcGraph (Fin n) (Fin n × G × Fin n) G :=
  ⟨(·.1), (·.2.2), (·.2.1)⟩

/-- A potential of the ordinary and the lower-case edges, by the Bellman–Ford algorithm. -/
private def initialPotential (N : STNU (Fin n) (Fin m) G) : Option (Vector G n) :=
  let arcs := (List.finRange n ×ˢ List.finRange n).filterMap fun (p, q) =>
    match min (N.req p q) (N.lowerArc p q) with
    | ⊤ => none
    | (w : G) => some (p, w, q)
  match (arcGraph n G).findNegCycleOrPotential (List.finRange n) arcs with
  | .inl _ => none
  | .inr h => some (.ofFn h)

/-- **The checker of Cairo, Hunsberger and Rizzi.** It checks well-formedness and executable
activations up front, computes an initial potential, and runs a fail-closed round loop that returns
`false` if the round budget is exhausted. It answers `true` if and only if the network is
well-formed, has executable activations, and is dynamically controllable with instantaneous
reaction (`reductionCheck_eq_true_iff`). -/
def reductionCheck (N : STNU (Fin n) (Fin m) G) : Bool :=
  if (∀ k : Fin m, 0 < N.lower k ∧ N.lower k ≤ N.upper k ∧
      ∀ j : Fin m, (N.tgt j = N.tgt k → j = k) ∧ N.tgt j ≠ N.act k) then
    match N.initialPotential with
    | none => false
    | some h =>
      N.checkedRounds (2 * m + 1)
        ⟨store finProdFinEquiv fun p => N.req p.1 p.2, h, List.finRange m, []⟩
  else false

/-! ### The potential -/

section Proof

variable [IsOrderedAddMonoid G] {N : STNU (Fin n) (Fin m) G} {O : Fin n → Fin n → WithTop G}

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem lowerArc_le (k : Fin m) : N.lowerArc (N.act k) (N.tgt k) ≤ N.lower k :=
  N.linkArc_le _ k

omit [IsOrderedAddMonoid G] in
private theorem IsLowerPotential.le_lowerArc {h : Fin n → G} (hh : N.IsLowerPotential O h)
    (p q : Fin n) : (h q : WithTop G) ≤ h p + N.lowerArc p q := by
  cases e : N.lowerArc p q with
  | top => simp
  | coe w =>
    obtain ⟨j, rfl, rfl, hj⟩ := exists_of_linkArc_eq e
    rw [← hj]
    exact_mod_cast hh.lower j

/-- A potential of the ordinary and the lower-case edges fits the shorter of the two. -/
theorem isLowerPotential_iff {h : Fin n → G} : N.IsLowerPotential O h ↔
    ∀ p q, (h q : WithTop G) ≤ h p + min (O p q) (N.lowerArc p q) := by
  refine ⟨fun hh p q => ?_, fun hh => ⟨fun p q => (hh p q).trans
    (add_le_add_right (min_le_left _ _) _), fun k => ?_⟩⟩
  · rcases min_choice (O p q) (N.lowerArc p q) with e | e <;> rw [e]
    exacts [hh.ordinary p q, hh.le_lowerArc p q]
  · exact_mod_cast (hh _ _).trans (add_le_add_right ((min_le_right _ _).trans (lowerArc_le k)) _)

/-- The negated potential fits the arcs of the search in `repair`. -/
theorem neg_le_neg_add_repairArc {h : Fin n → G} {a : Fin n}
    (hh : ∀ p q, q ≠ a → (h q : WithTop G) ≤ h p + min (O p q) (N.lowerArc p q)) (v u : Fin n) :
    ((-h u : G) : WithTop G) ≤
      (-h v : G) + if v = a then ⊤ else min (O u v) (N.lowerArc u v) := by
  split_ifs with hv
  · simp
  · have := hh u v hv
    cases e : min (O u v) (N.lowerArc u v) with
    | top => simp
    | coe w =>
      rw [e] at this
      have : h v ≤ h u + w := by exact_mod_cast this
      exact_mod_cast (by grind : -h u ≤ -h v + w)

omit [IsOrderedAddMonoid G] in
/-- Without edges into `a`, the potential stays as it is. -/
theorem repair_of_top {h : Vector G n} {a : Fin n} (hO : ∀ p, O p a = ⊤) :
    N.repair O h a = some h := by
  unfold repair
  extract_lets b d h'
  have hd (v : Fin n) : d[v] = ⊤ := by
    simp only [d]
    rw [boundedSearch_of_top _ _ _ _ _ fun p => by simp [b, hO]]
    simp [b, hO]
  have hh' : h' = h := by
    ext i hi
    have := hd ⟨i, hi⟩
    simp_all [h']
  rw [hh', ite_eq_left fun p => by simp [hO]]

/-- What `repair` finds is a potential, and it finds one if there is one. The old potential may only
fail for the edges into `a`. -/
theorem repair_spec {h : Vector G n} {a : Fin n} (ha : ¬ N.IsContingent a)
    (hh : ∀ p q, q ≠ a → ((h[q] : G) : WithTop G) ≤ (h[p] : G) + min (O p q) (N.lowerArc p q)) :
    match N.repair O h a with
    | none => ∀ s, ¬ N.IsLowerPotential O s
    | some h' => N.IsLowerPotential O (h'[·]) := by
  have hla (p : Fin n) : N.lowerArc p a = ⊤ := by
    cases e : N.lowerArc p a with
    | top => rfl
    | coe w =>
      obtain ⟨j, -, hj, -⟩ := exists_of_linkArc_eq e
      exact absurd ⟨j, hj⟩ ha
  unfold repair
  extract_lets b d h'
  let arc : Fin n → Fin n → WithTop G := fun v u =>
    if v = a then ⊤ else min (O u v) (N.lowerArc u v)
  have harc := neg_le_neg_add_repairArc (h := (h[·])) hh
  have hb (p : Fin n) : b ≤ ((h[p] : G) : WithTop G) + O p a := Finset.inf_le (Finset.mem_univ p)
  have spec (R : Fin n → G → Prop) (h₁ : ∀ {p q v w}, arc p q = (v : G) → R q w → w < h[q] →
      R p (v + w)) (h₂ : ∀ {w : G}, b = w → R a w) :=
      boundedSearch_spec harc (Δ := (h[·])) (R := R) h₁
        (d₀ := .ofFn fun v => if v = a then b else ⊤) fun {p w} hw => by
          simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
          split_ifs at hw with e
          exacts [e ▸ h₂ hw, absurd hw WithTop.top_ne_coe]
  have hda : d[a] = b := by
    refine le_antisymm (((spec (fun _ _ => True) (by simp) (by simp)).1 a).trans (by simp)) ?_
    cases e : d[a] with
    | top => exact le_top
    | coe w =>
      exact (spec (fun p w => p = a → b ≤ w) (fun {p q v w} hv _ _ hp => by simp [arc, hp] at hv)
        (fun hw _ => hw.le)).2.1 e rfl
  have hv' (v : Fin n) : ((h'[v] : G) : WithTop G) = min ((h[v] : G) : WithTop G) d[v] := by
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left ((h[v] : G) : WithTop G) d[v]))
    simp only [h', Fin.getElem_fin, Vector.getElem_ofFn] at hx ⊢
    rw [← hx]
    rfl
  have hstep (p q : Fin n) (hq : q ≠ a) :
      ((h'[q] : G) : WithTop G) ≤ (h'[p] : G) + min (O p q) (N.lowerArc p q) := by
    rw [hv', hv']
    by_cases hp : d[p] < ((h[p] : G) : WithTop G)
    · rw [min_eq_right hp.le]
      have := (spec (fun _ _ => True) (by simp) (by simp)).2.2 q p hp
      simp only [ite_eq_right hq] at this
      exact (min_le_right _ _).trans (this.trans (add_comm _ _).le)
    · rw [min_eq_left (not_lt.mp hp)]
      exact (min_le_left _ _).trans (hh p q hq)
  split_ifs with hc
  · refine isLowerPotential_iff.mpr fun p q => ?_
    by_cases hq : q = a
    · rw [hq, hla, min_eq_left le_top]
      exact hc p
    · exact hstep p q hq
  · intro s hs
    refine hc fun p => ?_
    rw [hv', hv', hda]
    refine (min_le_right _ _).trans ?_
    rcases min_choice ((h[p] : G) : WithTop G) d[p] with e | e <;> rw [e]
    · exact hb p
    · cases e' : d[p] with
      | top => simp
      | coe w =>
        have back {p q : Fin n} {v w : G} (hv : arc p q = v) :
            (∃ y : G, b = y ∧ y + s q ≤ w + s a) → w < h[q] →
              ∃ y : G, b = y ∧ y + s p ≤ v + w + s a := by
          rintro ⟨y, hy, hyw⟩ -
          refine ⟨y, hy, ?_⟩
          dsimp only [arc] at hv
          split_ifs at hv
          · exact absurd hv WithTop.top_ne_coe
          · have hsp := isLowerPotential_iff.mp hs q p
            rw [hv] at hsp
            norm_cast at hsp
            grind
        obtain ⟨y, hy, hyw⟩ := (spec _ back fun hw => ⟨_, hw, le_rfl⟩).2.1 e'
        have hsa := hs.ordinary p a
        rw [hy]
        cases e₂ : O p a with
        | top => simp
        | coe x =>
          rw [e₂] at hsa
          norm_cast at hsa ⊢
          grind

/-! ### The rounds -/

/-- What holds before each round. -/
private structure Inv (N : STNU (Fin n) (Fin m) G) (s : Rounds n m G) : Prop where
  generated : N.Generated s.edge
  le (p q : Fin n) : s.edge p q ≤ N.req p q
  pot : N.IsLowerPotential s.edge (s.pot[·])
  finished : N.Finished s.edge (Finset.univ.filter (· ∉ s.todo))
  nodup : s.todo.Nodup
  subset : s.stack ⊆ s.todo
  stack {h : Fin n → G} : N.IsLowerPotential s.edge h →
    s.stack.Pairwise fun i j => h (N.act j) < h (N.act i)

omit [IsOrderedAddMonoid G] in
/-- The table after a round has the edges of `shorten`. -/
theorem fetch_reduce (N : STNU (Fin n) (Fin m) G) (s : Rounds n m G) (k : Fin m) (p q : Fin n) :
    fetch finProdFinEquiv (N.reduce s k) (p, q) = N.shorten s.edge k ((N.close s k)[·]) p q := by
  simp only [reduce, fetch_store]

omit [IsOrderedAddMonoid G] in
/-- The search only shortens the edges into the end of the link. -/
theorem close_le (N : STNU (Fin n) (Fin m) G) (s : Rounds n m G) (k : Fin m) (p : Fin n) :
    (N.close s k)[p] ≤ s.edge p (N.tgt k) :=
  (boundedSearch_le _ _ _ _ _ _ p).trans (by simp)

/-- Every potential of the edges fits the new ones into the end of the link. -/
theorem IsLowerPotential.le_close {s : Rounds n m G} (hs : N.IsLowerPotential s.edge (s.pot[·]))
    {h : Fin n → G} (hh : N.IsLowerPotential s.edge h) (k : Fin m) (p : Fin n) :
    (h (N.tgt k) : WithTop G) ≤ h p + (N.close s k)[p] := by
  cases e : (N.close s k)[p] with
  | top => simp
  | coe w =>
    refine mod_cast (boundedSearch_spec (hs.le_closingArc k)
      (R := fun p w => h (N.tgt k) ≤ h p + w) (fun {p q v w} hv hw _ => ?_)
      fun {p w} hw => ?_).2.1 e
    · have := hh.le_closingArc k p q
      rw [hv] at this
      have : h q ≤ h p + v := by exact_mod_cast this
      grind
    · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
      have := hh.ordinary p (N.tgt k)
      rw [hw] at this
      exact_mod_cast this

/-- After the first search, the old potential can only fail for the edges into the activation. -/
theorem le_add_min_reduce {s : Rounds n m G} (hs : N.IsLowerPotential s.edge (s.pot[·]))
    (k : Fin m) (p q : Fin n) (hq : q ≠ N.act k) : ((s.pot[q] : G) : WithTop G) ≤
      (s.pot[p] : G) + min (fetch finProdFinEquiv (N.reduce s k) (p, q)) (N.lowerArc p q) := by
  rw [fetch_reduce]
  by_cases hqt : q = N.tgt k
  · subst hqt
    rcases min_choice (N.shorten s.edge k ((N.close s k)[·]) p (N.tgt k))
      (N.lowerArc p (N.tgt k)) with e | e <;> rw [e]
    · rw [shorten_tgt]
      exact hs.le_close hs k p
    · exact hs.le_lowerArc p _
  · rw [shorten_of_ne hqt hq]
    exact isLowerPotential_iff.mp hs p q

/-- **One round.** It fails only if the network is not controllable. Otherwise the new edges have a
potential and are closed under the rules for `k`, and the finished links stay finished. -/
private theorem reduce_spec (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k))
    {s : Rounds n m G} (hs : N.Inv s) {k : Fin m} (hk : k ∈ s.todo) :
    let O p q := fetch finProdFinEquiv (N.reduce s k) (p, q)
    N.Generated O ∧ (∀ p q, O p q ≤ s.edge p q) ∧
      N.Finished O (Finset.univ.filter (· ∉ s.todo)) ∧
      match N.repair O s.pot (N.act k) with
      | none => ¬ N.IsDynamicallyControllable .instantaneous
      | some pot => N.IsLowerPotential O (pot[·]) ∧ N.ReducedAt O k := by
  intro O
  set d := N.close s k with hd
  obtain ⟨h₁, h₂, h₃⟩ := boundedSearch_spec (hs.pot.le_closingArc k)
    (Δ := fun _ => N.upper k - N.lower k)
    (R := fun p w => N.ReductionEdge p (N.tgt k) w)
    (fun hv hw hg => Generated.closingArc hs.generated hv hw hg)
    (d₀ := .ofFn fun p => s.edge p (N.tgt k)) (fun {p w} hw => by
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
      exact hs.generated hw)
  have hcl : N.IsClosing s.edge k (d[·]) :=
    ⟨fun p => (h₁ p).trans (by simp), h₂, h₃⟩
  have hO : O = N.shorten s.edge k (d[·]) := by
    funext p q
    exact N.fetch_reduce s k p q
  have hgen : N.Generated O := hO ▸ hcl.generated_shorten hs.generated
  have hle (p q) : O p q ≤ s.edge p q := hO ▸ hcl.shorten_le p q
  have hrep := repair_spec (O := O) (h := s.pot) (hA k) (le_add_min_reduce hs.pot k)
  have hfin := hs.finished.of_round hN (hA k) (O' := O) (k := k) (by simpa using hk) hle
    fun p q h₁ h₂ => hO ▸ shorten_of_ne h₁ h₂
  refine ⟨hgen, hle, hfin, ?_⟩
  split
  · rename_i e
    rw [e] at hrep
    intro hdc
    obtain ⟨t, ht⟩ := hdc.exists_isLowerPotential hN hgen
    exact hrep t ht
  · rename_i pot e
    rw [e] at hrep
    exact ⟨hrep, hO ▸ hcl.reducedAt_shorten hN (fun e => hA k ⟨k, e.symm⟩) (hO ▸ hrep)⟩

omit [IsOrderedAddMonoid G] in
private theorem inv_init {h : Vector G n} (hh : N.IsLowerPotential N.req (h[·])) :
    N.Inv ⟨store finProdFinEquiv fun p => N.req p.1 p.2, h, List.finRange m, []⟩ := by
  have hreq (p q : Fin n) :
      Rounds.edge (m := m) ⟨store finProdFinEquiv fun r : Fin n × Fin n => N.req r.1 r.2,
        h, List.finRange m, []⟩ p q = N.req p q := by
    simp only [Rounds.edge, fetch_store]
  exact ⟨fun hw => .requirement (by rwa [hreq] at hw), fun p q => (hreq p q).le,
    ⟨fun p q => by simpa only [hreq] using hh.ordinary p q, hh.lower⟩,
    by simp [Finished], List.nodup_finRange m, List.nil_subset _, fun _ => List.Pairwise.nil⟩

private theorem roundsLoop_iff (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k))
    {f : ℕ → Rounds n m G → Bool} {slack : ℕ}
    (hf0 : slack = 0 → ∀ s, f 0 s = true)
    (hf_nil : ∀ c s, s.stack ++ s.todo = [] → f (c + 1) s = true)
    (hf_step : ∀ c s k l, s.stack ++ s.todo = k :: l →
      let edges := N.reduce s k
      f (c + 1) s =
        match N.repair (fun p q => fetch finProdFinEquiv edges (p, q)) s.pot (N.act k) with
        | none => false
        | some pot =>
          match s.todo.find? fun j => fetch finProdFinEquiv edges (N.act j, N.tgt k) <
              ((N.upper k - N.lower k : G) : WithTop G) with
          | some j => f c ⟨edges, pot, s.todo, j :: k :: s.stack.tail⟩
          | none => f c ⟨edges, pot, s.todo.erase k, s.stack.tail⟩)
    (c : ℕ) :
    ∀ s : Rounds n m G, N.Inv s → 2 * s.todo.length + slack ≤ c + s.stack.length →
      (f c s = true ↔ N.IsDynamicallyControllable .instantaneous) := by
  have hdone (s) (hs : N.Inv s) (h : s.todo = []) :=
    (IsReduced.of_reducedAt fun k => (hs.finished k (by simp [h])).1).isDynamicallyControllable
      hN hA hs.le hs.pot
  induction c with
  | zero =>
    intro s hs hc
    have := (List.Nodup.subperm ((hs.stack hs.pot).imp fun h e => (e ▸ h).false)
      hs.subset).length_le
    exact iff_of_true (hf0 (by omega) s) (hdone s hs (List.length_eq_zero_iff.mp (by omega)))
  | succ c ih =>
    intro s hs hc
    cases hk : s.stack ++ s.todo with
    | nil => exact iff_of_true (hf_nil c s hk) (hdone s hs (List.append_eq_nil_iff.mp hk).2)
    | cons k l =>
      have hkt : k ∈ s.todo :=
        (List.mem_append.mp (hk ▸ List.mem_cons_self)).elim (fun h => hs.subset h) id
      have ⟨hord, hlen⟩ : (∀ {h : Fin n → G}, N.IsLowerPotential s.edge h →
          (k :: s.stack.tail).Pairwise fun i j => h (N.act j) < h (N.act i)) ∧
          2 * s.todo.length + slack ≤ c + 1 + (k :: s.stack.tail).length := by
        cases e : s.stack with
        | nil => exact ⟨fun _ => by simp, hc.trans (by simp [e])⟩
        | cons a t =>
          obtain rfl := (List.cons.inj (by simpa [e] using hk)).1
          exact ⟨fun hh => e ▸ hs.stack hh, e ▸ hc⟩
      rw [hf_step c s k l hk]
      obtain ⟨hgen, hle, hfin, hr⟩ := reduce_spec hN hA hs hkt
      split
      · rename_i e
        exact iff_of_false Bool.false_ne_true (by simpa only [e] using hr)
      · rename_i pot e
        obtain ⟨hrep, hred⟩ : N.IsLowerPotential _ (pot[·]) ∧ N.ReducedAt _ k := by
          simpa only [e] using hr
        split
        · rename_i j hj
          refine ih _ ⟨hgen, fun p q => (hle p q).trans (hs.le p q), hrep, hfin, hs.nodup,
            List.cons_subset.mpr ⟨List.mem_of_find?_eq_some hj, List.cons_subset.mpr
              ⟨hkt, fun x hx => hs.subset (List.mem_of_mem_tail hx)⟩⟩, fun {h} hh => ?_⟩ (by grind)
          have hkj := hred.act_lt hN hh (by simpa using List.find?_some hj)
          have ho := hord (IsLowerPotential.anti hh hle)
          exact List.pairwise_cons.mpr ⟨fun i hi => (List.mem_cons.mp hi).elim (· ▸ hkj)
            fun hi => ((List.pairwise_cons.mp ho).1 i hi).trans hkj, ho⟩
        · rename_i hj
          have hmem (j) : j ∈ s.todo.erase k ↔ j ≠ k ∧ j ∈ s.todo := hs.nodup.mem_erase_iff
          refine ih _ ⟨hgen, fun p q => (hle p q).trans (hs.le p q), hrep, fun i hi => ?_,
            hs.nodup.erase k, fun i hi => (hmem i).mpr
              ⟨fun e => ((List.pairwise_cons.mp (hord hs.pot)).1 i hi).ne (e ▸ rfl),
                hs.subset (List.mem_of_mem_tail hi)⟩,
            fun {h} hh => (List.pairwise_cons.mp (hord (IsLowerPotential.anti hh hle))).2⟩
            (by grind [List.length_erase_of_mem hkt, List.length_pos_of_mem hkt])
          have hsubt {j} (hj' : j ∉ Finset.univ.filter (· ∉ s.todo.erase k)) : j ∈ s.todo :=
            ((hmem j).mp (by simpa using hj')).2
          by_cases hik : i = k
          · subst hik
            exact ⟨hred, fun j hj' => by
              simpa [Rounds.edge] using List.find?_eq_none.mp hj j (hsubt hj')⟩
          · have hi' := hfin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h =>
              (Finset.mem_filter.mp hi).2 ((hmem i).mpr ⟨hik, h⟩)⟩)
            exact ⟨hi'.1, fun j hj' => hi'.2 j (by simpa using hsubt hj')⟩

/-- The rounds decide controllability from every potential of the network. -/
theorem rounds_init_iff (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k)) {h : Vector G n}
    (hh : N.IsLowerPotential N.req (h[·])) :
    N.rounds (2 * m) ⟨store finProdFinEquiv fun p => N.req p.1 p.2, h, List.finRange m, []⟩ = true ↔
      N.IsDynamicallyControllable .instantaneous :=
  roundsLoop_iff hN hA (f := N.rounds) (slack := 0) (fun _ _ => rfl)
    (fun c s hs => by simp [rounds, hs]) (fun c s k l hs => by simp [rounds, hs])
    (2 * m) _ (inv_init hh) (by simp)

private theorem initialPotential_spec : match N.initialPotential with
    | none => ∀ s, ¬ N.IsLowerPotential N.req s
    | some h => N.IsLowerPotential N.req (h[·]) := by
  unfold initialPotential
  extract_lets arcs
  have hmem (e) : e ∈ arcs ↔ min (N.req e.1 e.2.2) (N.lowerArc e.1 e.2.2) = (e.2.1 : G) := by
    obtain ⟨p, w, q⟩ := e
    simp only [arcs, List.mem_filterMap, List.mem_product, List.mem_finRange, true_and, Prod.exists]
    constructor
    · rintro ⟨p', q', h⟩
      split at h
      · simp at h
      · rename_i e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact e
    · intro h
      exact ⟨p, q, by simp [h]⟩
  have := ArcGraph.findNegCycleOrPotential_spec (G := arcGraph n G) (p := (· ∈ arcs))
    (vs := List.finRange n) List.mem_finRange (fun _ => id) (fun _ => id)
  cases e : (arcGraph n G).findNegCycleOrPotential (List.finRange n) arcs with
  | inl cyc =>
    rw [e] at this
    intro s hs
    have hf : (arcGraph n G).IsFeasiblePotential (· ∈ arcs) s := fun a ha => by
      have := isLowerPotential_iff.mp hs a.1 a.2.2
      rw [(hmem a).mp ha] at this
      exact_mod_cast this
    cases cyc with
    | nil => exact this.1
    | cons a t => exact (hf.walkWeight_nonneg this.1.1).not_gt this.2
  | inr h =>
    rw [e] at this
    refine isLowerPotential_iff.mpr fun p q => ?_
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    cases e' : min (N.req p q) (N.lowerArc p q) with
    | top => simp
    | coe w => exact_mod_cast this (p, w, q) ((hmem _).mpr e')

/-- **Unconditional characterization of the checker**: `STNU.reductionCheck` answers `true` if
and only if the network is well-formed, has executable activations, and is dynamically controllable
with instantaneous reaction. -/
theorem reductionCheck_eq_true_iff :
    N.reductionCheck = true ↔
      N.WellFormed ∧ (∀ k, ¬ N.IsContingent (N.act k)) ∧
        N.IsDynamicallyControllable .instantaneous := by
  unfold reductionCheck
  split_ifs with hpre
  · have hN : N.WellFormed :=
      ⟨fun k => (hpre k).1, fun k => (hpre k).2.1, fun j k hjk => ((hpre k).2.2 j).1 hjk⟩
    have hA : ∀ k, ¬ N.IsContingent (N.act k) := fun k ⟨j, hj⟩ => ((hpre k).2.2 j).2 hj
    have hi := initialPotential_spec (N := N)
    cases e : N.initialPotential with
    | none =>
      rw [e] at hi
      refine iff_of_false (by simp) fun ⟨_, _, hdc⟩ => ?_
      obtain ⟨t, ht⟩ := hdc.exists_isLowerPotential hN .requirement
      exact hi t ht
    | some h =>
      rw [e] at hi
      have hchk := roundsLoop_iff hN hA (f := N.checkedRounds) (slack := 1)
        (fun h => absurd h one_ne_zero)
        (fun c s hs => by simp [checkedRounds, hs])
        (fun c s k l hs => by simp [checkedRounds, hs])
        (2 * m + 1) _ (inv_init hi) (by simp)
      exact hchk.trans ⟨fun hdc => ⟨hN, hA, hdc⟩, fun ⟨_, _, hdc⟩ => hdc⟩
  · refine iff_of_false (by simp) fun ⟨hN, hA, _⟩ => hpre fun k =>
      ⟨hN.lower_pos k, hN.lower_le_upper k, fun j =>
        ⟨fun h => hN.tgt_injective h, fun h => hA k ⟨j, h⟩⟩⟩

/-- **The checker is correct** ([CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018], Algorithm 1):
on a well-formed network with executable activations it answers `true` if and only if the network is
dynamically controllable with instantaneous reaction. -/
theorem reductionCheck_iff (hN : N.WellFormed) (hA : ∀ k, ¬ N.IsContingent (N.act k)) :
    N.reductionCheck = true ↔ N.IsDynamicallyControllable .instantaneous :=
  reductionCheck_eq_true_iff.trans ⟨fun h => h.2.2, fun h => ⟨hN, hA, h⟩⟩

-- Fuel-exhaustion witness: bypassing prechecks on `0 ==[0, u]==> 1` with `req 0 1 = d`
-- (`0 ≤ d < u`, e.g. `d = 1, u = 2` over `ℤ`), `checkedRounds` fails closed (`false`) while
-- `rounds` fails open (`true`) at budgets `2` (`2 * m`) and `3` (`2 * m + 1`).
private example {d u : G} (hd : 0 ≤ d) (hdu : d < u) :
    let N : STNU (Fin 2) (Fin 1) G := {
      req := fun i j => if i = j then (0 : G) else if i = 0 ∧ j = 1 then (d : G) else ⊤
      act := fun _ => 0
      tgt := fun _ => 1
      lower := fun _ => 0
      upper := fun _ => u
    }
    let s₀ : Rounds 2 1 G :=
      ⟨store finProdFinEquiv fun p => N.req p.1 p.2, Vector.replicate 2 0, List.finRange 1, []⟩
    N.checkedRounds 2 s₀ = false ∧ N.checkedRounds 3 s₀ = false ∧
      N.rounds 2 s₀ = true ∧ N.rounds 3 s₀ = true := by
  intro N s₀
  have hloop : ∀ (c : ℕ) (s : Rounds 2 1 G),
      s.todo = [0] → s.edge 0 1 ≤ (d : G) →
      N.IsLowerPotential s.edge (s.pot[·]) → N.IsLowerPotential s.edge (fun _ => 0) →
      N.checkedRounds c s = false ∧ N.rounds c s = true := by
    intro c
    induction c with
    | zero => intro _ _ _ _ _; exact ⟨rfl, rfl⟩
    | succ c ih =>
      intro s htodo h01 hpot hzero
      have ⟨t, ht⟩ : ∃ t, s.stack ++ s.todo = 0 :: t := by
        cases s.stack with
        | nil => exact ⟨[], by simp [htodo]⟩
        | cons a l => exact ⟨l ++ s.todo, by rw [Fin.eq_zero a]; rfl⟩
      set edges := N.reduce s 0
      let O p q := fetch finProdFinEquiv edges (p, q)
      have hO : ∀ p q, O p q = N.shorten s.edge 0 ((N.close s 0)[·]) p q :=
        N.fetch_reduce s 0
      have hO01_le : O 0 1 ≤ (d : G) := by
        rw [hO, show (1 : Fin 2) = N.tgt 0 from rfl, shorten_tgt]
        exact (N.close_le s 0 0).trans h01
      have hO01 : O (N.act 0) (N.tgt 0) < ((N.upper 0 - N.lower 0 : G) : WithTop G) := by
        simpa [N] using hO01_le.trans_lt (WithTop.coe_lt_coe.mpr hdu)
      have hOzero : N.IsLowerPotential O (fun _ => 0) := by
        refine ⟨fun p q => ?_, fun k => by simp [N]⟩
        rw [hO, WithTop.coe_zero, zero_add]
        have hcl : (0 : WithTop G) ≤ (N.close s 0)[p] := by
          simpa using hpot.le_close hzero 0 p
        obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · simp only [shorten, N, show ¬((0 : Fin 2) = 1) by decide, ↓reduceIte, neg_zero]
          refine le_min (by simpa using hzero.ordinary p 0) ?_
          cases (N.close s 0)[p] <;> simp
        · rw [show (1 : Fin 2) = N.tgt 0 from rfl, shorten_tgt]
          exact hcl
      have hrep := repair_spec (O := O) (h := s.pot) (a := N.act 0)
        (fun ⟨j, hj⟩ => by simp [N] at hj) (le_add_min_reduce hpot 0)
      cases e : N.repair O s.pot (N.act 0) with
      | none =>
        rw [e] at hrep
        exact absurd hOzero (hrep _)
      | some pot =>
        rw [e] at hrep
        have hfind : (s.todo.find? fun j => decide (O (N.act j) (N.tgt 0) <
            ((N.upper 0 - N.lower 0 : G) : WithTop G))) = some 0 := by
          simp [htodo, hO01]
        have hrec := ih ⟨edges, pot, s.todo, 0 :: 0 :: s.stack.tail⟩ htodo hO01_le hrep hOzero
        simpa [checkedRounds, rounds, ht, edges, O, e, hfind] using hrec
  have h01 : s₀.edge 0 1 ≤ (d : G) := by simp [s₀, Rounds.edge, N]
  have hzero : N.IsLowerPotential s₀.edge (fun _ => 0) := by
    refine ⟨fun p q => ?_, fun k => by simp [N]⟩
    simp only [s₀, Rounds.edge, fetch_store, WithTop.coe_zero, zero_add, N]
    split_ifs <;> simp [hd]
  have h2 := hloop 2 s₀ rfl h01 (by simpa [s₀] using hzero) hzero
  have h3 := hloop 3 s₀ rfl h01 (by simpa [s₀] using hzero) hzero
  exact ⟨h2.1, h3.1, h2.2, h3.2⟩

end Proof

end Cslib.Algorithms.TemporalNetworks.STNU
