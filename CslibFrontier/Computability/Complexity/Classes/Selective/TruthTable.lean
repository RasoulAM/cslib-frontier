/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Classes.Selective
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Complexity.AcceptCount.Unique
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Ko
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Collapse
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.Disjunction
import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Truth-table reductions from `NP` to `P`-selective sets

This module formalizes an independent native multi-tape development of the collapses induced by
polynomial-time truth-table reductions from `SAT` (and `NP`) to `P`-selective sets via a unified
selector-chain batch engine (`Cslib.Complexity.batchCandidates`), crediting the classical results
without claiming verified primary-source theorem/page correspondences beyond the verified native
statements below:

1. **Ogihara's membership-comparability theorem** [Ogihara1995]: in the native `encCNF` formulation,
   if `SAT` is `c log n`-membership comparable (`Cslib.Complexity.PolyMembershipComparable`) for a
   rational threshold `(a * Nat.log 2 (N + 1) + C) / b + 1` with `a < b` (so `c = a / b < 1`, plus
   the additive constant and `+ 1`), then `SAT ∈ P encCNF` and `P = NP`
   (`Cslib.Complexity.SAT.mem_P_of_sublogMC`, `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`). Every
   language reducing to a `P`-selective set via a sublinear `O(n^{a/b})-tt` reduction (`a < b`,
   `Cslib.Complexity.PolyTimeSublinearTTReducible`) is
   `((2 * a * Nat.log 2 (N + 1) + C₀) / (2 * b - 1) + 1)`-membership comparable
   (`2 * a < 2 * b - 1`)
   (`Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`; cf. also Agrawal and
   Arvind, and Beigel, Kummer, and Stephan on sublinear and bounded truth-table collapses for
   `P`-selective sets). Consequently, no `P`-selective set is `≤_{n^{a/b}-tt}^p`-hard (`a < b`) or
   `≤_{btt}^p`-hard for `NP` (or `coNP`) unless `P = NP`
   (`Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
   `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`).
2. **Unbounded truth-table reductions to `P`-selective sets**: whether unbounded `≤ₜₜᵖ`-hardness of
   a `P`-selective set for `NP` implies `P = NP` is a well-known open question surveyed by Buhrman,
   Fortnow, and Torenvliet [BuhrmanFortnowTorenvliet1997]. Unconditionally, a single unbounded
   `≤ₜₜᵖ` reduction from `SAT` to a `P`-selective set collapses `UP = P`
   (`Cslib.Complexity.UP.mem_P_of_SAT_tt_mem_PSel`, `Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`)
   [Toda1991Selective] (also studied alongside Thierauf, Toda, and Watanabe), places the native
   `encCNF` promise problem `PromiseUSAT` in `PromiseP encCNF` and collapses `NP = RP` via
   Valiant–Vazirani isolation (`Cslib.Complexity.PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel`,
   `Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`) [Toda1991Selective], [ValiantVazirani1986], and
   collapses `PH = Σ₂^P` (`Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`) via Ko's theorem
   and Karp–Lipton [Ko1983], [KarpLipton1980].

## Main definitions

* `Cslib.Complexity.batchCandidates`: polynomial-time batch candidate enumeration for a
  truth-table reduction to a `P`-selective set.
* `Cslib.Complexity.maxEncodedLen`: maximum encoded length across a list of instances.
* `Cslib.Complexity.PolyMembershipComparable`: Ogihara's `g`-membership comparability.
* `Cslib.Complexity.PolyTimeSublinearTTReducible`: truth-table reduction (`TruthTableReducibleBy`)
  with query bound `(r x) ^ b ≤ C * ((encA x).length + 1) ^ a`.

## Main results

* `Cslib.Complexity.trueVec_mem_batchCandidates`: the true membership vector of any batch appears
  among the `(xs.map r).sum + 1` selector-chain candidates.
* `Cslib.Complexity.SAT.mem_P_of_sublogMC`, `Cslib.Complexity.P_eq_NP_of_SAT_sublogMC`: Ogihara's
  rational `c log n`-membership-comparability collapse (`a < b`).
* `Cslib.Complexity.PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_sublinearTT`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_btt`,
  `Cslib.Complexity.P_eq_NP_of_mem_PSel_of_UNSAT_btt`: sublinear (`a < b`) and `(0, 1)`-embedded
  bounded truth-table hardness for `NP` or `coNP` implies `P = NP`.
* `Cslib.Complexity.UP.mem_P_of_SAT_tt_mem_PSel`, `Cslib.Complexity.P_eq_UP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.NP_eq_RP_of_SAT_tt_mem_PSel`,
  `Cslib.Complexity.PolyTimeTruthTableReducible.mem_PPolyOn_of_mem_PSel`,
  `Cslib.Complexity.PH_eq_SigmaP_two_of_SAT_tt_mem_PSel`: unbounded truth-table collapses from
  `SAT` (or any target language) to a `P`-selective set.

## References

* [M. Ogihara, *Polynomial-Time Membership Comparable Sets*][Ogihara1995]
* [S. Toda, *On polynomial-time truth-table reducibility of intractable sets to P-selective
  sets*][Toda1991Selective]
* [L. A. Hemaspaandra and L. Torenvliet, *Theory of Semi-Feasible
  Algorithms*][HemaspaandraTorenvliet2003]
* [H. Buhrman, L. Fortnow, L. Torenvliet, *Six Hypotheses in Search of a
  Theorem*][BuhrmanFortnowTorenvliet1997]
* [K.-I. Ko, *On self-reducibility and weak P-selectivity*][Ko1983]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [L. G. Valiant, V. V. Vazirani, *NP is as easy as detecting unique
  solutions*][ValiantVazirani1986]
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Logic.PL Circuits.Boolean Probability Turing.MultiTapeTM

/-! ### Batch query sorting and selector-chain candidate enumeration -/

/-- Flatten the truth-table query batches of all inputs in `xs` into a single list. -/
private def batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) : List β :=
  xs.flatMap fun x => (List.range (r x)).map fun i => q (x, i)

private theorem length_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (xs : List α) :
    (batchQueries r q xs).length = (xs.map r).sum := by
  simp [batchQueries, List.length_flatMap]

/-- Indexing into `batchQueries` at the offset of `xs[m]` plus `i` recovers `q (xs[m], i)`. -/
private theorem getElem_batchQueries {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (xs : List α) {m i : ℕ} (hm : m < xs.length) (hi : i < r xs[m]) :
    ∃ hlt : ((xs.take m).map r).sum + i < (batchQueries r q xs).length,
      (batchQueries r q xs)[((xs.take m).map r).sum + i]'hlt = q (xs[m], i) := by
  let f : α → List β := fun x => (List.range (r x)).map fun j => q (x, j)
  have hpre : ((xs.take m).flatMap f).length = ((xs.take m).map r).sum := by
    simp [f, List.length_flatMap]
  have hfi : i < (f xs[m]).length := by simpa [f] using hi
  have hlt_f := List.flatMap_prefix_add_lt xs f hm hfi
  have hget_f := List.getElem_flatMap_prefix_add xs f hm hfi
  simp only [f, List.getElem_map, List.getElem_range] at hget_f
  refine ⟨hpre ▸ hlt_f, ?_⟩
  have heq : (batchQueries r q xs)[((xs.take m).map r).sum + i]'(hpre ▸ hlt_f) =
      (xs.flatMap f)[((xs.take m).flatMap f).length + i]'hlt_f := by
    simp only [batchQueries, hpre, f]
  exact heq.trans hget_f

/-- Sort all query indices `0, ..., (batchQueries r q xs).length - 1` into a selector covering
chain using `selectorChain` on `(batchQueries r q xs).zipIdx`. -/
private def batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : List ℕ :=
  (selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd

private theorem perm_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) :
    (batchOrder r q g xs).Perm (List.range (batchQueries r q xs).length) := by
  have hperm := (perm_selectorChain (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
    (batchQueries r q xs).zipIdx).map Prod.snd
  exact hperm.trans (List.Perm.of_eq (List.ext_getElem (by simp) fun i hi _ => by simp))

private theorem length_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).length = (xs.map r).sum := by
  rw [(perm_batchOrder r q g xs).length_eq, List.length_range, length_batchQueries]

private theorem nodup_batchOrder {α β : Type*} (r : α → ℕ) (q : α × ℕ → β) (g : β × β → Bool)
    (xs : List α) : (batchOrder r q g xs).Nodup :=
  (perm_batchOrder r q g xs).nodup_iff.mpr List.nodup_range

/-- The candidate decision vector produced by evaluating the combiner `d` on every input in `xs`
at cut `t` of the sorted batch index order. -/
private def batchCutVec {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool) (order : List ℕ)
    (xs : List α) (t : ℕ) : List Bool :=
  xs.zipIdx.map fun p => d (p.1, cutAnswers order ((xs.take p.2).map r).sum (r p.1) t)

/-- Enumerate all `(xs.map r).sum + 1` selector-chain candidate membership vectors for `xs`.
Compiled code lowers to `batchCandidatesImpl`, which sorts the selector chain tail-recursively
and updates active query bits and candidate entries incrementally across all cuts. -/
def batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List (List Bool) :=
  let order := batchOrder r q g xs
  (List.range (order.length + 1)).map (batchCutVec r d order xs)

/-- Tail-recursive `List.orderedInsert` for a Boolean comparator. -/
private def orderedInsertTR {γ : Type*} (le : γ → γ → Bool) (a : γ) :
    List γ → List γ → List γ
  | revPref, [] => revPref.reverseAux [a]
  | revPref, b :: bs =>
    if le a b then revPref.reverseAux (a :: b :: bs)
    else orderedInsertTR le a (b :: revPref) bs

private theorem orderedInsertTR_eq {γ : Type*} (le : γ → γ → Bool) (a : γ) :
    ∀ (revPref l : List γ),
      orderedInsertTR le a revPref l =
        revPref.reverse ++ l.orderedInsert (fun x y => le x y = true) a
  | revPref, [] => by simp [orderedInsertTR]
  | revPref, b :: bs => by
    unfold orderedInsertTR
    cases h : le a b <;> simp [h, orderedInsertTR_eq]

/-- Append `n` copies of `val` onto `arr` in a tail-recursive loop. -/
private def pushRepeat (arr : Array ℕ) (val : ℕ) : ℕ → Array ℕ
  | 0 => arr
  | n + 1 => pushRepeat (arr.push val) val n

private theorem toList_pushRepeat (arr : Array ℕ) (val : ℕ) :
    ∀ n, (pushRepeat arr val n).toList = arr.toList ++ List.replicate n val
  | 0 => by simp [pushRepeat]
  | n + 1 => by
    rw [pushRepeat, toList_pushRepeat, Array.toList_push, List.append_assoc, List.singleton_append,
      List.replicate_succ]

/-- Precompute item tuples `(x, offset, r x)`, the query-to-item ownership array, and the cut-`0`
decision array in a single tail-recursive pass over `xs`. -/
private def buildBatchMeta {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool) :
    List α → Array (α × ℕ × ℕ) → Array ℕ → Array Bool →
      Array (α × ℕ × ℕ) × Array ℕ × Array Bool
  | [], items, owners, curVec => (items, owners, curVec)
  | x :: rest, items, owners, curVec =>
    let rx := r x
    let m := items.size
    let off := owners.size
    buildBatchMeta r d rest
      (items.push (x, off, rx))
      (pushRepeat owners m rx)
      (curVec.push (d (x, List.replicate rx false)))

private theorem buildBatchMeta_spec {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool) :
    ∀ (xs : List α) (items : Array (α × ℕ × ℕ)) (owners : Array ℕ) (curVec : Array Bool),
      let res := buildBatchMeta r d xs items owners curVec
      res.1.toList = items.toList ++
        xs.zipIdx.map (fun p => (p.1, owners.size + ((xs.take p.2).map r).sum, r p.1)) ∧
      res.2.1.toList = owners.toList ++
        xs.zipIdx.flatMap (fun p => List.replicate (r p.1) (items.size + p.2)) ∧
      res.2.2.toList = curVec.toList ++
        xs.map (fun x => d (x, List.replicate (r x) false))
  | [], items, owners, curVec => by simp [buildBatchMeta]
  | x :: rest, items, owners, curVec => by
    obtain ⟨h1, h2, h3⟩ := buildBatchMeta_spec r d rest
      (items.push (x, owners.size, r x))
      (pushRepeat owners items.size (r x))
      (curVec.push (d (x, List.replicate (r x) false)))
    have hown_sz : (pushRepeat owners items.size (r x)).size = owners.size + r x := by
      simp [← Array.length_toList, toList_pushRepeat]
    have hzip : rest.zipIdx 1 = rest.zipIdx.map fun p => (p.1, p.2 + 1) :=
      List.zipIdx_succ (l := rest) (i := 0)
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildBatchMeta, h1, hown_sz, Array.toList_push, List.zipIdx_cons, hzip,
        List.map_cons, List.map_map, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
        List.append_assoc, List.singleton_append, Function.comp_def, List.take_succ_cons,
        List.sum_cons, Nat.add_assoc]
    · simp only [buildBatchMeta, h2, toList_pushRepeat, Array.size_push, List.zipIdx_cons, hzip,
        List.flatMap_cons, List.flatMap_map, Nat.add_zero, List.append_assoc, Nat.add_assoc,
        Nat.add_comm 1]
    · simp only [buildBatchMeta, h3, Array.toList_push, List.map_cons, List.append_assoc,
        List.singleton_append]

/-- Read `n` consecutive Booleans from `active` starting at `off`, returning them in forward
order without reversing. -/
private def readActiveSlice (active : Array Bool) (off : ℕ) : ℕ → List Bool → List Bool
  | 0, acc => acc
  | n + 1, acc => readActiveSlice active off n (active.getD (off + n) false :: acc)

private theorem readActiveSlice_eq (active : Array Bool) (off : ℕ) :
    ∀ (n : ℕ) (acc : List Bool),
      readActiveSlice active off n acc =
        ((List.range n).map fun i => active.getD (off + i) false) ++ acc
  | 0, acc => by simp [readActiveSlice]
  | n + 1, acc => by
    rw [readActiveSlice, readActiveSlice_eq active off n, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append]

/-- Update the single entry of `curVec` whose query block owns index `j`, if `j` is in range. -/
private def updateCutVec {α : Type*} (d : α × List Bool → Bool)
    (items : Array (α × ℕ × ℕ)) (owners : Array ℕ) (j : ℕ)
    (active' curVec : Array Bool) : Array Bool :=
  if hj : j < owners.size then
    let m := owners[j]
    if hm : m < items.size then
      let (x, off, rx) := items[m]
      curVec.setIfInBounds m (d (x, readActiveSlice active' off rx []))
    else curVec
  else curVec

/-- Advance the active-query bitset and current candidate vector along the remaining query
indices `rem`, pushing each cut's candidate vector onto `acc`. -/
private def batchCutsLoop {α : Type*} (d : α × List Bool → Bool)
    (items : Array (α × ℕ × ℕ)) (owners : Array ℕ) :
    List ℕ → Array Bool → Array Bool → Array (List Bool) → Array (List Bool)
  | [], _, _, acc => acc
  | j :: rest, active, curVec, acc =>
    let active' := active.setIfInBounds j true
    let curVec' := updateCutVec d items owners j active' curVec
    batchCutsLoop d items owners rest active' curVec' (acc.push curVec'.toList)

/-- Compiled implementation of `batchCandidates`: sorts the selector chain tail-recursively,
precomputes item offsets and query ownership once in `O(|xs| + Q)`, and updates active query bits
and candidate vectors incrementally across all `Q + 1` cuts. -/
def batchCandidatesImpl {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List (List Bool) :=
  let cov : (β × ℕ) → (β × ℕ) → Bool := fun p₁ p₂ => selectorCovers g p₁.1 p₂.1
  let order :=
    ((batchQueries r q xs).zipIdx.foldr (fun a acc => orderedInsertTR cov a [] acc) []).map
      Prod.snd
  let (items, owners, initVec) := buildBatchMeta r d xs #[] #[] #[]
  let active := Array.replicate owners.size false
  (batchCutsLoop d items owners order active initVec #[initVec.toList]).toList

private theorem owners_size {α : Type*} (r : α → ℕ) (xs : List α) {owners : Array ℕ}
    (howners : owners.toList = xs.zipIdx.flatMap fun p => List.replicate (r p.1) p.2) :
    owners.size = (xs.map r).sum := by
  rw [← Array.length_toList, howners, List.length_flatMap]
  simp only [List.length_replicate, show (fun p : α × ℕ => r p.1) = r ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]

private theorem owners_lookup {α : Type*} (r : α → ℕ) (xs : List α) {owners : Array ℕ}
    (howners : owners.toList = xs.zipIdx.flatMap fun p => List.replicate (r p.1) p.2)
    {j : ℕ} (hj : j < owners.size) :
    ∃ m < xs.length,
      owners[j] = m ∧
      ∀ (m' : ℕ) (hm' : m' < xs.length) (i : ℕ), i < r xs[m'] →
        ((xs.take m').map r).sum + i = j → m' = m := by
  let f : α × ℕ → List ℕ := fun p => List.replicate (r p.1) p.2
  have hpre : ∀ k, ((xs.zipIdx.take k).flatMap f).length = ((xs.take k).map r).sum := fun k => by
    simp only [f, List.length_flatMap, List.length_replicate,
      show (xs.zipIdx.take k).map (fun p => r p.1) = (xs.take k).map r by
        rw [show (fun p : α × ℕ => r p.1) = r ∘ Prod.fst from rfl, ← List.map_map,
          List.map_take, List.zipIdx_map_fst]]
  obtain ⟨m, hm, i, hi, hj_eq⟩ := List.exists_flatMap_prefix_add xs.zipIdx f
    (by rw [← howners, Array.length_toList]; exact hj)
  refine ⟨m, by simpa using hm, ?_, fun m' hm'' i' hi' hsum => ?_⟩
  · have hget := List.getElem_flatMap_prefix_add xs.zipIdx f hm hi
    rw [← Array.getElem_toList]
    simpa [f, howners, hj_eq] using hget
  · exact (List.flatMap_prefix_add_injective xs.zipIdx f (by simpa using hm'')
      (by simpa [f] using hi') hm hi (by rw [hpre m', hsum, hj_eq])).1

private theorem toList_updateCutVec {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool)
    (xs : List α) {items : Array (α × ℕ × ℕ)} {owners : Array ℕ}
    (hitems : items.toList = xs.zipIdx.map fun p => (p.1, ((xs.take p.2).map r).sum, r p.1))
    (howners : owners.toList = xs.zipIdx.flatMap fun p => List.replicate (r p.1) p.2)
    {pref : List ℕ} {j : ℕ} {active' curVec : Array Bool}
    (hactive' : active'.toList =
      (List.range (xs.map r).sum).map fun idx => (pref ++ [j]).any fun k => decide (k = idx))
    (hcur : curVec.toList = batchCutVec r d pref xs pref.length) :
    (updateCutVec d items owners j active' curVec).toList =
      batchCutVec r d (pref ++ [j]) xs (pref.length + 1) := by
  have hcur_sz : curVec.size = xs.length := by
    simpa [← Array.length_toList, batchCutVec] using congrArg List.length hcur
  refine List.ext_getElem ?_ fun m _ hm₂ => ?_
  · dsimp only [updateCutVec]
    split_ifs <;> simp [hcur_sz, batchCutVec]
  have hm_xs : m < xs.length := by simpa [batchCutVec] using hm₂
  have hblock_lt : ∀ i < r xs[m], ((xs.take m).map r).sum + i < (xs.map r).sum := fun i hi => by
    simpa [List.length_flatMap] using
      List.flatMap_prefix_add_lt xs (fun x => List.replicate (r x) ()) hm_xs (by simpa using hi)
  have hkeep (hne : ∀ i < r xs[m], j ≠ ((xs.take m).map r).sum + i) :
      curVec.toList[m]'(by simpa [hcur_sz] using hm_xs) =
        (batchCutVec r d (pref ++ [j]) xs (pref.length + 1))[m]'hm₂ := by
    simp only [hcur, batchCutVec, cutAnswers, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      List.take_length, show (pref ++ [j]).take (pref.length + 1) = pref ++ [j] by simp]
    congr 2
    refine List.map_congr_left fun i hi => by
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false,
        decide_eq_false (hne i (List.mem_range.mp hi))]
  by_cases hj : j < owners.size
  · obtain ⟨m₀, hm₀, hown, huniq⟩ := owners_lookup r xs howners hj
    have hm₀_it : m₀ < items.size := by simpa [← Array.length_toList, hitems] using hm₀
    have hit : items[m₀]'hm₀_it = (xs[m₀], ((xs.take m₀).map r).sum, r xs[m₀]) := by
      simp [← Array.getElem_toList, hitems]
    simp only [updateCutVec, hj, dite_true, hown, hm₀_it, hit, Array.toList_setIfInBounds,
      List.getElem_set]
    by_cases hmeq : m₀ = m
    · subst hmeq
      simp only [ite_true, readActiveSlice_eq, List.append_nil, batchCutVec, cutAnswers,
        List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
        show (pref ++ [j]).take (pref.length + 1) = pref ++ [j] by simp]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hlt' : ((xs.take m₀).map r).sum + i < active'.size := by
        simpa [← Array.length_toList, hactive'] using hblock_lt i (List.mem_range.mp hi)
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some,
        ← Array.getElem_toList, hactive', List.getElem_map, List.getElem_range]
    · simpa [hmeq] using hkeep fun i hi heq => hmeq (huniq m hm_xs i hi heq.symm).symm
  · simpa [updateCutVec, hj] using hkeep fun i hi =>
      Nat.ne_of_gt (lt_of_lt_of_le (hblock_lt i hi)
        (owners_size r xs howners ▸ Nat.le_of_not_lt hj))

private theorem batchCutsLoop_toList {α : Type*} (r : α → ℕ) (d : α × List Bool → Bool)
    (xs : List α) {items : Array (α × ℕ × ℕ)} {owners : Array ℕ}
    (hitems : items.toList = xs.zipIdx.map fun p => (p.1, ((xs.take p.2).map r).sum, r p.1))
    (howners : owners.toList = xs.zipIdx.flatMap fun p => List.replicate (r p.1) p.2) :
    ∀ (rem pref : List ℕ) (active curVec : Array Bool) (acc : Array (List Bool)),
      active.toList =
        ((List.range (xs.map r).sum).map fun idx => pref.any fun k => decide (k = idx)) →
      curVec.toList = batchCutVec r d pref xs pref.length →
      (batchCutsLoop d items owners rem active curVec acc).toList =
        acc.toList ++ (List.range rem.length).map fun k =>
          batchCutVec r d (pref ++ rem) xs (pref.length + k + 1)
  | [], _, _, _, _, _, _ => by simp [batchCutsLoop]
  | j :: rest, pref, active, curVec, acc, hactive, hcur => by
    let active' := active.setIfInBounds j true
    have hactive' : active'.toList =
        (List.range (xs.map r).sum).map fun idx => (pref ++ [j]).any fun k => decide (k = idx) := by
      refine List.ext_getElem (by simpa [active'] using congrArg List.length hactive)
        fun idx _ _ => ?_
      simp only [active', Array.toList_setIfInBounds, List.getElem_set, List.getElem_map,
        List.getElem_range, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases hjx : j = idx <;> simp [hjx, hactive]
    have hcur' := toList_updateCutVec r d xs hitems howners hactive' hcur
    have hhead : batchCutVec r d (pref ++ [j]) xs (pref.length + 1) =
        batchCutVec r d (pref ++ j :: rest) xs (pref.length + 1) := by
      simp [batchCutVec, cutAnswers, List.take_append]
    rw [batchCutsLoop, batchCutsLoop_toList r d xs hitems howners rest (pref ++ [j]) active'
        (updateCutVec d items owners j active' curVec) _ hactive' (by simpa using hcur'),
      Array.toList_push, List.append_assoc, List.singleton_append, hcur', hhead]
    congr 1
    simp [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

/-- Compiled replacement theorem for `batchCandidates`: `batchCandidates` and
`batchCandidatesImpl` are extensionally equal on all inputs. -/
@[csimp]
theorem batchCandidates_eq_batchCandidatesImpl :
    @batchCandidates = @batchCandidatesImpl := by
  funext α β r q d g xs
  dsimp only [batchCandidates, batchCandidatesImpl]
  let cov : (β × ℕ) → (β × ℕ) → Bool := fun p₁ p₂ => selectorCovers g p₁.1 p₂.1
  have hchain : ∀ l : List (β × ℕ),
      l.foldr (fun a acc => orderedInsertTR cov a [] acc) [] =
        l.insertionSort (fun x y => selectorCovers g x.1 y.1 = true) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simpa [ih] using orderedInsertTR_eq cov a [] _
  have hord : ((batchQueries r q xs).zipIdx.foldr
      (fun a acc => orderedInsertTR cov a [] acc) []).map Prod.snd = batchOrder r q g xs :=
    congrArg (List.map Prod.snd) (hchain _)
  rw [hord]
  obtain ⟨hitems, howners, hinit⟩ := buildBatchMeta_spec r d xs #[] #[] #[]
  simp only [List.nil_append, Array.size_empty, Nat.zero_add] at hitems howners hinit
  have hown_sz := owners_size r xs howners
  have hcur0 : (buildBatchMeta r d xs #[] #[] #[]).2.2.toList =
      batchCutVec r d [] xs ([] : List ℕ).length := by
    rw [hinit]
    refine List.ext_getElem (by simp [batchCutVec]) fun m hm _ => by simp [batchCutVec, cutAnswers]
  have hloop := batchCutsLoop_toList r d xs hitems howners (batchOrder r q g xs) []
    (Array.replicate (buildBatchMeta r d xs #[] #[] #[]).2.1.size false)
    (buildBatchMeta r d xs #[] #[] #[]).2.2
    #[(buildBatchMeta r d xs #[] #[] #[]).2.2.toList] (by simp [hown_sz]) hcur0
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hloop
  rw [hloop, hcur0, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [batchCutVec, cutAnswers, Function.comp_def]

-- Inline kernel witnesses covering empty batches, all-zero query counts, mixed zero/nonzero
-- blocks with position-sensitive combiners, reverse-ordered insertion sort, and cyclic selectors.
private example :
    batchCandidatesImpl (fun _ : ℕ => 1) (fun p => p.1) (fun p => p.2.headD false)
      (fun p => decide (p.1 ≤ p.2)) [] = [[]] ∧
    batchCandidates (fun _ : ℕ => 1) (fun p => p.1) (fun p => p.2.headD false)
      (fun p => decide (p.1 ≤ p.2)) [] = [[]] := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

private example :
    batchCandidatesImpl (fun _ : ℕ => 0) (fun p => p.1) (fun p => decide (p.1 % 2 = 0))
      (fun p => decide (p.1 ≤ p.2)) [0, 1, 2] = [[true, false, true]] ∧
    batchCandidates (fun _ : ℕ => 0) (fun p => p.1) (fun p => decide (p.1 % 2 = 0))
      (fun p => decide (p.1 ≤ p.2)) [0, 1, 2] = [[true, false, true]] := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

private example :
    let r : ℕ → ℕ := fun x => if x = 1 then 0 else 2
    let q : ℕ × ℕ → ℕ := fun p => p.1 * 10 + p.2
    let d : ℕ × List Bool → Bool := fun p =>
      if p.1 = 1 then p.2.isEmpty else p.2.getD 0 false && !p.2.getD 1 false
    let g : ℕ × ℕ → Bool := fun p => decide (p.1 ≤ p.2)
    let exp : List (List Bool) :=
      [[false, true, false], [true, true, false], [false, true, false],
       [false, true, true], [false, true, false]]
    batchCandidatesImpl r q d g [0, 1, 2] = exp ∧
      batchCandidates r q d g [0, 1, 2] = exp := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

private example :
    let r : ℕ → ℕ := fun _ => 1
    let q : ℕ × ℕ → ℕ := fun p => p.1
    let d : ℕ × List Bool → Bool := fun p => p.2.headD false
    let g : ℕ × ℕ → Bool := fun p => decide (p.2 ≤ p.1)
    let exp : List (List Bool) :=
      [[false, false, false], [false, false, true], [false, true, true], [true, true, true]]
    batchCandidatesImpl r q d g [0, 1, 2] = exp ∧
      batchCandidates r q d g [0, 1, 2] = exp := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

private example :
    let r : ℕ → ℕ := fun x => if x = 0 then 2 else 1
    let q : ℕ × ℕ → ℕ := fun p => (2 * p.1 + 2 * p.2) % 3
    let d : ℕ × List Bool → Bool := fun p =>
      if p.1 = 0 then p.2 == [true, false] else p.2 == [true]
    let g : ℕ × ℕ → Bool := fun p => decide ((p.1 + 1) % 3 = p.2)
    let exp : List (List Bool) :=
      [[false, false, false], [true, false, false], [true, false, true],
       [false, false, true], [false, true, true]]
    batchCandidatesImpl r q d g [0, 1, 2] = exp ∧
      batchCandidates r q d g [0, 1, 2] = exp := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

private example :
    let r : ℕ → ℕ := fun _ => 3
    let q : ℕ × ℕ → ℕ := fun p => 2 - p.2
    let d : ℕ × List Bool → Bool := fun p => p.2 == [false, false, true]
    let g : ℕ × ℕ → Bool := fun p => decide (p.1 ≤ p.2)
    let exp : List (List Bool) := [[false], [true], [false], [false]]
    batchCandidatesImpl r q d g [0] = exp ∧
      batchCandidates r q d g [0] = exp := by
  simp only [batchCandidates_eq_batchCandidatesImpl, and_self]
  decide +kernel

/-- `batchCandidates` outputs exactly `(xs.map r).sum + 1` candidate vectors. -/
@[simp]
theorem length_batchCandidates {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) :
    (batchCandidates r q d g xs).length = (xs.map r).sum + 1 := by
  simp [batchCandidates, length_batchOrder]

/-- Every candidate vector produced by `batchCandidates` has length `xs.length`. -/
theorem length_of_mem_batchCandidates {α β : Type*} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool} {xs : List α} {v : List Bool}
    (hv : v ∈ batchCandidates r q d g xs) : v.length = xs.length := by
  simp only [batchCandidates, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp [batchCutVec]

/-- **Selector-chain batch completeness.** For any truth-table reduction `(r, q, d)` from `L` to
`B` and any Boolean selector `g` for `B`, the true membership vector of `xs` in `L` belongs to
`batchCandidates r q d g xs`. -/
theorem trueVec_mem_batchCandidates {α β : Type*} {L : Set α} {B : Set β}
    {r : α → ℕ} {q : α × ℕ → β} {d : α × List Bool → Bool} {g : β × β → Bool}
    (hsel : ∀ u v, u ∈ B ∨ v ∈ B → (if g (u, v) then u else v) ∈ B)
    (hred : ∀ x, x ∈ L ↔ d (x, truthTableAnswers (q ⁻¹' B) r x) = true)
    (xs : List α) :
    (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ L)) ∈
      batchCandidates r q d g xs := by
  classical
  let qs := batchQueries r q xs
  let g' : (β × ℕ) × (β × ℕ) → Bool := fun p => g (p.1.1, p.2.1)
  let chain := selectorChain g' qs.zipIdx
  let order := batchOrder r q g xs
  have horder : order = chain.map Prod.snd := rfl
  let A' : Set (β × ℕ) := {p | p.1 ∈ B}
  have hsel' : ∀ p₁ p₂, p₁ ∈ A' ∨ p₂ ∈ A' → (if g' (p₁, p₂) then p₁ else p₂) ∈ A' := by
    intro p₁ p₂ hp
    by_cases h : g (p₁.1, p₂.1) = true <;> simpa [g', A', h] using hsel p₁.1 p₂.1 hp
  obtain ⟨k, hk_chain, hcut_chain⟩ := exists_cut_selectorChain hsel' qs.zipIdx
  have hk : k ≤ order.length := by simpa [horder, chain] using hk_chain
  have hperm_zip : chain.Perm qs.zipIdx := perm_selectorChain g' qs.zipIdx
  let P : ℕ → Prop := fun idx => ∃ h : idx < qs.length, qs[idx]'h ∈ B
  have hmem_zip : ∀ {p : β × ℕ}, p ∈ chain → ∃ h : p.2 < qs.length, p.1 = qs[p.2]'h := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm_zip.mem_iff.mp hp)
    simp only [List.length_zipIdx] at hj
    exact ⟨by simpa using hj, by simp⟩
  have hcut : ∀ i (hi : i < order.length), P order[i] ↔ i < k := fun i hi => by
    have hi' : i < chain.length := by simpa [horder] using hi
    obtain ⟨hlt, heq⟩ := hmem_zip (List.getElem_mem hi')
    have hiff : (chain[i]'hi').1 ∈ B ↔ i < k := by simpa [chain, A'] using hcut_chain i hi'
    simp only [horder, List.getElem_map, P]
    exact ⟨fun ⟨_, hB⟩ => hiff.mp (by rwa [heq]),
      fun hik => ⟨hlt, by rw [← heq]; exact hiff.mpr hik⟩⟩
  have hk_mem : k ∈ List.range (order.length + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hk)
  refine List.mem_map.mpr ⟨k, hk_mem, ?_⟩
  refine List.ext_getElem (by simp [batchCutVec]) fun m hm _ => ?_
  have hm' : m < xs.length := by simpa [batchCutVec] using hm
  simp only [batchCutVec, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hans : cutAnswers order ((xs.take m).map r).sum (r xs[m]) k =
      truthTableAnswers (q ⁻¹' B) r xs[m] := by
    rw [cutAnswers, truthTableAnswers_eq_map_range]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < r xs[m] := List.mem_range.mp hi
    obtain ⟨hlt, hget⟩ := getElem_batchQueries r q xs hm' hi'
    have hmem : ((xs.take m).map r).sum + i ∈ order :=
      (perm_batchOrder r q g xs).mem_iff.mpr (List.mem_range.mpr hlt)
    rw [any_take_eq_decide_of_cut (nodup_batchOrder r q g xs) hk hcut hmem]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [Set.mem_preimage, P]
    exact ⟨fun ⟨_, hB⟩ => hget ▸ hB, fun hB => ⟨hlt, hget.symm ▸ hB⟩⟩
  rw [hans, Bool.eq_iff_iff, decide_eq_true_eq, hred xs[m]]

private theorem computableInPolyTime_batchQueries {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB) :
    ComputableInPolyTime (batchQueries r q) (encList encA) (encList encB) := by
  unfold batchQueries
  exact ComputableInPolyTime.flatMapWithInput (by polytime)
    (ComputableInPolyTime.listTabulate (by polytime) (by polytime))

private theorem computableInPolyTime_batchOrder {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchOrder r q g) (encList encA) (encList encUnary) := by
  have hqs := computableInPolyTime_batchQueries hr hq
  have hg' : ComputableInPolyTime
      (fun p : (β × ℕ) × (β × ℕ) => g (p.1.1, p.2.1))
      (encProd (encProd encB encUnary) (encProd encB encUnary)) encBool :=
    hg.comp (by polytime)
  have hchain :=
    computableInPolyTime_selectorChain hg' ((ComputableInPolyTime.zipIdx encB).comp hqs)
  exact ComputableInPolyTime.mapWithInput hchain (by polytime)

/-- `batchCandidates` is computable in polynomial time whenever the reduction data and selector
are. -/
theorem computableInPolyTime_batchCandidates {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (batchCandidates r q d g) (encList encA) (encList encBits) := by
  have hord := computableInPolyTime_batchOrder hr hq hg
  have hcut : ComputableInPolyTime
      (fun p : (List α × ℕ) × (α × ℕ) =>
        d (p.2.1, cutAnswers (batchOrder r q g p.1.1) ((p.1.1.take p.2.2).map r).sum
          (r p.2.1) p.1.2))
      (encProd (encProd (encList encA) encUnary) (encProd encA encUnary)) encBool := by
    have hoff : ComputableInPolyTime
        (fun p : (List α × ℕ) × (α × ℕ) => ((p.1.1.take p.2.2).map r).sum)
        (encProd (encProd (encList encA) encUnary) (encProd encA encUnary)) encUnary :=
      ComputableInPolyTime.unary_sum.comp
        (ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime))
          (hr.comp (by polytime)))
    exact hd.comp ((by polytime : ComputableInPolyTime
        (fun p : (List α × ℕ) × (α × ℕ) => p.2.1) _ encA).prod
      (computableInPolyTime_cutAnswers (hord.comp (by polytime)) hoff (hr.comp (by polytime))
        (by polytime)))
  have hvec : ComputableInPolyTime
      (fun p : List α × ℕ => batchCutVec r d (batchOrder r q g p.1) p.1 p.2)
      (encProd (encList encA) encUnary) encBits := by
    unfold batchCutVec
    exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encA).comp (by polytime))
        hcut)
  exact ComputableInPolyTime.listTabulate
    (ComputableInPolyTime.unary_add.comp
      (((ComputableInPolyTime.length_list encUnary).comp hord).prod (ComputableInPolyTime.const 1)))
    hvec

/-! ### Membership comparability and sublinear truth-table reductions -/

/-- The maximum encoded length of the elements of `xs` (zero on the empty list). -/
@[expose] def maxEncodedLen {α : Type*} (enc : α ↪ List Bool) (xs : List α) : ℕ :=
  xs.foldl (fun m x => max m (enc x).length) 0

private theorem le_maxEncodedLen_of_mem {α : Type*} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ maxEncodedLen enc xs := by
  rw [maxEncodedLen, ← List.foldl_map (f := fun y => (enc y).length) (g := max)]
  exact List.mem_le_foldl_max (List.mem_map_of_mem hx)

private theorem maxEncodedLen_le {α : Type*} (enc : α ↪ List Bool) {xs : List α} {B : ℕ}
    (h : ∀ x ∈ xs, (enc x).length ≤ B) : maxEncodedLen enc xs ≤ B := by
  rw [maxEncodedLen, ← List.foldl_map (f := fun y => (enc y).length) (g := max)]
  exact List.foldl_max_le (Nat.zero_le B) (List.forall_mem_map.mpr h)

/-- **Ogihara's `g`-membership comparability** [Ogihara1995]: a polynomial-time function
`f : List α → List Bool` rules out one length-`xs.length` membership vector for every list `xs`
with `xs.length ≥ g (maxEncodedLen enc xs)`. -/
@[expose] def PolyMembershipComparable {α : Type} (g : ℕ → ℕ) (enc : α ↪ List Bool)
    (A : Set α) : Prop :=
  ∃ f : List α → List Bool,
    ComputableInPolyTime f (encList enc) encBits ∧
    ∀ xs : List α, g (maxEncodedLen enc xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun x => decide (x ∈ A))

/-- No set is `0`-membership comparable: on the empty list, the unique length-`0` vector cannot be
avoided. -/
theorem not_polyMembershipComparable_zero {α : Type} (enc : α ↪ List Bool) (A : Set α) :
    ¬ PolyMembershipComparable (fun _ => 0) enc A := by
  rintro ⟨f, -, hf⟩
  obtain ⟨hlen, hne⟩ := hf [] le_rfl
  exact hne (by simpa using List.eq_nil_of_length_eq_zero hlen)

/-- Increasing the threshold `g` preserves membership comparability. -/
theorem PolyMembershipComparable.mono {α : Type} {g₁ g₂ : ℕ → ℕ} {enc : α ↪ List Bool}
    {A : Set α} (h : PolyMembershipComparable g₁ enc A) (hle : ∀ n, g₁ n ≤ g₂ n) :
    PolyMembershipComparable g₂ enc A :=
  let ⟨f, hf, hspec⟩ := h
  ⟨f, hf, fun xs hxs => hspec xs ((hle _).trans hxs)⟩

/-- `1`-membership comparability characterizes `P` [Ogihara1995]. -/
theorem polyMembershipComparable_one_iff_mem_P {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PolyMembershipComparable (fun _ => 1) enc A ↔ A ∈ P enc := by
  classical
  constructor
  · rintro ⟨f, hf, hspec⟩
    have hf1 : ComputableInPolyTime (fun x : α => !(f [x]).getD 0 false) enc encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput (by polytime) (by polytime) false)
    refine ⟨_, hf1, fun x => ?_⟩
    obtain ⟨hlen, hne⟩ := hspec [x] le_rfl
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    rw [hb] at hne ⊢
    cases b <;> cases h : decide (x ∈ A) <;> simp_all
  · rintro ⟨d, hd, hA⟩
    refine ⟨fun xs => xs.map fun x => !(d x),
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.mapWithInput (by polytime) (by polytime)),
      fun xs hxs => ⟨by simp, fun heq => ?_⟩⟩
    cases xs with
    | nil => simp at hxs
    | cons x rest =>
      have h0 := congrArg List.head? heq
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h0
      have hdx : d x = decide (x ∈ A) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact (hA x).symm
      rw [hdx] at h0
      cases decide (x ∈ A) <;> simp at h0

private def pselAvoid {α : Type} (g : α × α → Bool) : List α → List Bool
  | [] => []
  | [_] => [false]
  | x :: y :: rest =>
    (if g (x, y) then [false, true] else [true, false]) ++ List.replicate rest.length false

private theorem computableInPolyTime_pselAvoid {α : Type} {enc : α ↪ List Bool}
    {g : α × α → Bool} (hg : ComputableInPolyTime g (encProd enc enc) encBool) :
    ComputableInPolyTime (pselAvoid g) (encList enc) encBits := by
  have h0 : ComputableInPolyTime (fun xs : List α => xs[0]?) (encList enc)
      (encSilentOption enc) :=
    ComputableInPolyTime.getElem? ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun p : List α × α => p.1[1]?)
      (encProd (encList enc) enc) (encSilentOption enc) :=
    ComputableInPolyTime.getElem? (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const 1)
  have hpair : ComputableInPolyTime
      (fun p : (List α × α) × α =>
        (if g (p.1.2, p.2) then [false, true] else [true, false]) ++
          List.replicate (p.1.1.length - 2) false)
      (encProd (encProd (encList enc) enc) enc) encBits := by
    have hrep : ComputableInPolyTime
        (fun p : (List α × α) × α => List.replicate (p.1.1.length - 2) false)
        (encProd (encProd (encList enc) enc) enc) encBits :=
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))
    have hpre : ComputableInPolyTime
        (fun p : (List α × α) × α => if g (p.1.2, p.2) then [false, true] else [true, false])
        (encProd (encProd (encList enc) enc) enc) encBits := by polytime
    exact ComputableInPolyTime.bitsAppend hpre hrep
  have hbody := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : List α × α) (y : α) =>
      (if g (p.2, y) then [false, true] else [true, false]) ++
        List.replicate (p.1.length - 2) false)
    h1 (ComputableInPolyTime.const [false]) hpair
  exact (ComputableInPolyTime.optionElimWithInput
    (body := fun (xs : List α) (x : α) =>
      (xs[1]?).elim [false] fun y =>
        (if g (x, y) then [false, true] else [true, false]) ++
          List.replicate (xs.length - 2) false)
    h0 (ComputableInPolyTime.const []) hbody).of_enc_eq fun xs => by
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => rfl
        | cons y tl => simp [pselAvoid]

/-- Every `P`-selective set is `2`-membership comparable. -/
theorem PSel.polyMembershipComparable_two {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ PSel enc) : PolyMembershipComparable (fun _ => 2) enc A := by
  classical
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hA
  refine ⟨pselAvoid g, computableInPolyTime_pselAvoid hg, fun xs hxs => ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · simp at hxs
  · simp at hxs
  · refine ⟨by cases hxy : g (x, y) <;> simp [pselAvoid, hxy], fun heq => ?_⟩
    have h0 := congrArg (fun l => l.getD 0 false) heq
    have h1 := congrArg (fun l => l.getD 1 false) heq
    cases hxy : g (x, y)
    · simp only [pselAvoid, hxy, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∈ A := of_decide_eq_true h0.symm
      have hy : y ∉ A := of_decide_eq_false h1.symm
      exact hy (by simpa [hxy] using hsel x y (.inl hx))
    · simp only [pselAvoid, hxy, ↓reduceIte, List.cons_append, List.nil_append,
        List.map_cons, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
      have hx : x ∉ A := of_decide_eq_false h0.symm
      have hy : y ∈ A := of_decide_eq_true h1.symm
      exact hx (by simpa [hxy] using hsel x y (.inr hy))

/-- A polynomial-time truth-table reduction (`TruthTableReducibleBy`) from `L` to `B` with unary
query count `r`, query generator `q`, combiner `d` reading the raw `encBits` answer word, and
query bound `(r x) ^ b ≤ C * ((encA x).length + 1) ^ a` (`O(n^{a/b})` queries when `b > 0`).
For `b > 0`, `a < b` is the strictly sublinear regime `o(n)`, `a = b` is the linear regime
`O(n)`, and `a > b` allows superlinear polynomial query bounds. When `b = 0`, `(r x) ^ 0 = 1`, so
the bound holds trivially with `C ≥ 1` for every polynomial-time truth-table reduction
(`PolyTimeTruthTableReducible.polyTimeSublinearTTReducible_zero`). The collapse theorems below
explicitly guard `a < b` (so `1 ≤ b`). -/
@[expose] def PolyTimeSublinearTTReducible {α β : Type} (a b : ℕ) (encA : α ↪ List Bool)
    (encB : β ↪ List Bool) (L : Set α) (B : Set β) : Prop :=
  TruthTableReducibleBy
    (fun r q d =>
      ComputableInPolyTime r encA encUnary ∧
      ComputableInPolyTime q (encProd encA encUnary) encB ∧
      ComputableInPolyTime d (encProd encA encBits) encBool ∧
      ∃ C : ℕ, ∀ x, (r x) ^ b ≤ C * ((encA x).length + 1) ^ a)
    L B

/-- Every `(a, b)`-bounded truth-table reduction is an ordinary polynomial-time truth-table
reduction. -/
theorem PolyTimeSublinearTTReducible.polyTimeTruthTableReducible {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeTruthTableReducible encA encB L B :=
  TruthTableReducibleBy.mono (fun _ _ _ ⟨hr, hq, hd, _⟩ => ⟨hr, hq, hd⟩) h

/-- Every polynomial-time truth-table reduction satisfies the vacuous `b = 0` bound
`(r x) ^ 0 ≤ 1 * (|encA x| + 1) ^ a`. -/
theorem PolyTimeTruthTableReducible.polyTimeSublinearTTReducible_zero {α β : Type} (a : ℕ)
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeTruthTableReducible encA encB L B) :
    PolyTimeSublinearTTReducible a 0 encA encB L B :=
  TruthTableReducibleBy.mono
    (fun _ _ _ ⟨hr, hq, hd⟩ => ⟨hr, hq, hd, 1, fun x => by simp [Nat.one_le_pow]⟩) h

/-- Relaxing the rational query-bound exponent (`a ≤ a'` and `b' ≤ b`) preserves
`PolyTimeSublinearTTReducible`. -/
theorem PolyTimeSublinearTTReducible.mono {α β : Type} {a a' b b' : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) (ha : a ≤ a') (hb : b' ≤ b) :
    PolyTimeSublinearTTReducible a' b' encA encB L B :=
  TruthTableReducibleBy.mono (fun r _ _ ⟨hr, hq, hd, C, hC⟩ => ⟨hr, hq, hd, C + 1, fun x => by
    have hpow : ((encA x).length + 1) ^ a ≤ ((encA x).length + 1) ^ a' :=
      Nat.pow_le_pow_right (Nat.succ_pos _) ha
    rcases Nat.eq_zero_or_pos (r x) with hr0 | hrpos
    · rcases Nat.eq_zero_or_pos b' with rfl | hb'
      · simpa [hr0] using Nat.mul_le_mul (Nat.le_add_left 1 C)
          (Nat.one_le_pow a' ((encA x).length + 1) (Nat.succ_pos _))
      · simp [hr0, Nat.ne_of_gt hb']
    · exact (Nat.pow_le_pow_right hrpos hb).trans
        ((hC x).trans (Nat.mul_le_mul (Nat.le_succ C) hpow))⟩) h

/-- Complementing the source language preserves `PolyTimeSublinearTTReducible`. -/
theorem PolyTimeSublinearTTReducible.compl_left {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB Lᶜ B :=
  TruthTableReducibleBy.compl_left (fun _ _ _ ⟨hr, hq, hd, hC⟩ => ⟨hr, hq, by fun_prop, hC⟩) h

/-- Complementing the target language preserves `PolyTimeSublinearTTReducible`. -/
theorem PolyTimeSublinearTTReducible.compl_right {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeSublinearTTReducible a b encA encB L B) :
    PolyTimeSublinearTTReducible a b encA encB L Bᶜ :=
  TruthTableReducibleBy.compl_right (fun _ _ _ ⟨hr, hq, hd, hC⟩ => ⟨hr, hq, by fun_prop, hC⟩) h

/-- Every bounded truth-table reduction is an `O(1)` (`a = 0, b = 1`) reduction. -/
theorem PolyTimeBTTReducible.polyTimeSublinearTTReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (h : PolyTimeBTTReducible encA encB L B) :
    PolyTimeSublinearTTReducible 0 1 encA encB L B :=
  let ⟨k, hk⟩ := h
  TruthTableReducibleBy.mono
    (fun _ _ _ ⟨hr, hq, hd, hrk⟩ => ⟨hr, hq, hd, k, fun x => by simpa using hrk x⟩) hk

/-! ### Sublinear truth-table reductions to `P`-selective sets yield `c log n`-MC (`c < 1`) -/

private theorem pow_le_two_pow_add_sq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (k + 1) ^ m ≤ 2 ^ (k + m * m) := by
  set q := k / m
  have h1 : k + 1 ≤ m * (q + 1) := by
    have hdm : m * q + k % m = k := Nat.div_add_mod k m
    have hmod : k % m < m := Nat.mod_lt k (by omega)
    rw [Nat.mul_add_one]
    omega
  have hbase : k + 1 ≤ 2 ^ (q + m) :=
    h1.trans ((Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self).trans_eq
      (by rw [← Nat.pow_add, Nat.add_comm]))
  calc (k + 1) ^ m ≤ (2 ^ (q + m)) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ (q * m + m * m) := by rw [← Nat.pow_mul, Nat.add_mul]
    _ ≤ 2 ^ (k + m * m) := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (by rw [Nat.mul_comm]; exact Nat.mul_div_le k m) _)

private theorem sublinear_sum_lt_two_pow {a b C k N M : ℕ} (hab : a < b)
    (hMb : (M + 1) ^ b ≤ (k + 1) ^ b * ((C + 1) * (N + 1) ^ a))
    (hk : (2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)) / (2 * b - 1) + 1 ≤ k) :
    M + 1 < 2 ^ k := by
  have hb1 : 1 ≤ b := by omega
  have hsq : (M + 1) ^ (2 * b) ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
    calc (M + 1) ^ (2 * b) = ((M + 1) ^ b) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
      _ ≤ ((k + 1) ^ b * ((C + 1) * (N + 1) ^ a)) ^ 2 := Nat.pow_le_pow_left hMb 2
      _ = (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm b 2, Nat.mul_comm a 2]
  have hpowk : (k + 1) ^ (2 * b) ≤ 2 ^ (k + 4 * b * b) :=
    (pow_le_two_pow_add_sq (by omega : 1 ≤ 2 * b) k).trans_eq (by congr 1; ring)
  have hpowC : (C + 1) ^ 2 < 2 ^ (2 * (C + 1)) :=
    (Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n := C + 1)) (by decide)).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm])
  have hpowN : (N + 1) ^ (2 * a) ≤ 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 1)).le _).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_comm, Nat.mul_add_one])
  have hexp : k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a) ≤ 2 * b * k := by
    set X := 2 * a * Nat.log 2 (N + 1) + (4 * b * b + 2 * (C + 1) + 2 * a)
    have hmul : X < (2 * b - 1) * (X / (2 * b - 1) + 1) := by
      have hdm := Nat.div_add_mod X (2 * b - 1)
      have hmod := Nat.mod_lt X (by omega : 0 < 2 * b - 1)
      rw [Nat.mul_add_one]; omega
    have hle : X ≤ (2 * b - 1) * k := (Nat.le_of_lt hmul).trans (Nat.mul_le_mul_left _ hk)
    have hsplit : (2 * b - 1) * k + k = 2 * b * k := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hfinal : (M + 1) ^ (2 * b) < (2 ^ k) ^ (2 * b) := by
    calc (M + 1) ^ (2 * b)
        ≤ (k + 1) ^ (2 * b) * ((C + 1) ^ 2 * (N + 1) ^ (2 * a)) := hsq
      _ < 2 ^ (k + 4 * b * b) * (2 ^ (2 * (C + 1)) * 2 ^ (2 * a * Nat.log 2 (N + 1) + 2 * a)) :=
          Nat.mul_lt_mul_of_le_of_lt' hpowk
            (Nat.mul_lt_mul_of_lt_of_le' hpowC hpowN (by positivity)) (by positivity)
      _ = 2 ^ (k + 4 * b * b + 2 * (C + 1) + (2 * a * Nat.log 2 (N + 1) + 2 * a)) := by
          simp only [← Nat.pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (2 * b * k) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ k) ^ (2 * b) := by rw [← Nat.pow_mul, Nat.mul_comm]
  by_contra hge
  push Not at hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge (2 * b)) hfinal

private def sublinearAvoid {α β : Type*} (r : α → ℕ) (q : α × ℕ → β)
    (d : α × List Bool → Bool) (g : β × β → Bool) (xs : List α) : List Bool :=
  let cands := batchCandidates r q d g xs
  let scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  (scan.find? fun v => !(cands.any fun c => decide (c = v))).getD
    (List.replicate xs.length false)

private theorem computableInPolyTime_sublinearAvoid {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : α → ℕ} {q : α × ℕ → β}
    {d : α × List Bool → Bool} {g : β × β → Bool}
    (hr : ComputableInPolyTime r encA encUnary)
    (hq : ComputableInPolyTime q (encProd encA encUnary) encB)
    (hd : ComputableInPolyTime d (encProd encA encBits) encBool)
    (hg : ComputableInPolyTime g (encProd encB encB) encBool) :
    ComputableInPolyTime (sublinearAvoid r q d g) (encList encA) encBits := by
  have hcands := computableInPolyTime_batchCandidates hr hq hd hg
  refine ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.findWithInput ?_ ?_) ?_
  · exact ComputableInPolyTime.listTabulate (by polytime)
      (ComputableInPolyTime.bitsLow (by polytime)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  · exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput
      (test := fun (p : List α × List Bool) (c : List Bool) => decide (c = p.2))
      (hcands.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
  · exact (bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate (by polytime) (ComputableInPolyTime.const false))

/-- For `a < b`, any `(a, b)`-sublinear truth-table reduction `(r x) ^ b ≤ C * (|encA x| + 1) ^ a`
to a `P`-selective set yields `C₀` witnessing `PolyMembershipComparable` at the rational threshold
`(2 * a * Nat.log 2 (N + 1) + C₀) / (2 * b - 1) + 1` (with `2 * a < 2 * b - 1`) [Ogihara1995]
(see also Agrawal and Arvind; Beigel, Kummer, and Stephan). -/
theorem PolyTimeSublinearTTReducible.mem_sublogMC_of_mem_PSel {α β : Type} {a b : ℕ}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hab : a < b) (hred : PolyTimeSublinearTTReducible a b encA encB L B)
    (hB : B ∈ PSel encB) :
    ∃ C₀ : ℕ, PolyMembershipComparable
      (fun N => (2 * a * Nat.log 2 (N + 1) + C₀) / (2 * b - 1) + 1) encA L := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd, C, hbound⟩, hL⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  refine ⟨4 * b * b + 2 * (C + 1) + 2 * a, sublinearAvoid r q d g,
    computableInPolyTime_sublinearAvoid hr hq hd hg, fun xs hxs => ?_⟩
  set N := maxEncodedLen encA xs
  set M := (xs.map r).sum
  have hMb : (M + 1) ^ b ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := by
    by_cases hxs_nil : xs = []
    · subst hxs_nil
      simp only [M, List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add, one_pow, one_mul]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · obtain ⟨x₀, hx₀_fin, hmax⟩ := Finset.exists_max_image xs.toFinset r
        ⟨xs.head hxs_nil, List.mem_toFinset.mpr (List.head_mem hxs_nil)⟩
      have hMle : M ≤ xs.length * r x₀ :=
        List.sum_map_le_length_mul fun x hx => hmax x (List.mem_toFinset.mpr hx)
      have hR_pow : (max (r x₀) 1) ^ b ≤ (C + 1) * (N + 1) ^ a := by
        rcases Nat.eq_zero_or_pos (r x₀) with hr0 | hrpos
        · simp only [hr0, max_eq_right (Nat.zero_le 1), one_pow]
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        · rw [max_eq_left hrpos]
          exact (hbound x₀).trans (Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_left
            (Nat.add_le_add_right
              (le_maxEncodedLen_of_mem encA (List.mem_toFinset.mp hx₀_fin)) 1) a))
      have h1 : M + 1 ≤ (xs.length + 1) * max (r x₀) 1 := by
        nlinarith [le_max_right (r x₀) 1, le_max_left (r x₀) 1]
      calc (M + 1) ^ b ≤ ((xs.length + 1) * max (r x₀) 1) ^ b := Nat.pow_le_pow_left h1 b
        _ = (xs.length + 1) ^ b * (max (r x₀) 1) ^ b := Nat.mul_pow _ _ _
        _ ≤ (xs.length + 1) ^ b * ((C + 1) * (N + 1) ^ a) := Nat.mul_le_mul_left _ hR_pow
  set cands := batchCandidates r q d g xs
  set scan := (List.range (cands.length + 1)).map (lowBits xs.length)
  have hnodup : scan.Nodup := List.Nodup.map_on (fun j₁ hj₁ j₂ hj₂ heq => by
    have hMlt : M + 1 < 2 ^ xs.length := sublinear_sum_lt_two_pow hab hMb hxs
    rw [List.mem_range, length_batchCandidates] at hj₁ hj₂
    rw [← ofBits_lowBits (by omega : j₁ < 2 ^ xs.length),
      ← ofBits_lowBits (by omega : j₂ < 2 ^ xs.length), heq]) List.nodup_range
  obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := cands.toFinset) (t := scan.toFinset) (by
      rw [List.toFinset_card_of_nodup hnodup]
      refine (List.toFinset_card_le cands).trans_lt ?_
      dsimp only [scan, cands]
      rw [List.length_map, List.length_range]
      exact Nat.lt_succ_self _)
  have hsome : (scan.find? fun v => !(cands.any fun c => decide (c = v))).isSome = true :=
    List.find?_isSome.mpr ⟨v₀, List.mem_toFinset.mp hv₀_mem, by
      simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      exact fun c hc hcv => hv₀_not (List.mem_toFinset.mpr (hcv ▸ hc))⟩
  obtain ⟨v, hv_eq⟩ := Option.isSome_iff_exists.mp hsome
  have hv_not_mem : v ∉ cands := fun hv => by
    have htest := List.find?_some hv_eq
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at htest
    exact htest v hv rfl
  have hv_len : v.length = xs.length := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hv_eq)
    exact length_lowBits _ _
  have havoid_eq : sublinearAvoid r q d g xs = v :=
    congrArg (·.getD (List.replicate xs.length false)) hv_eq
  rw [havoid_eq]
  exact ⟨hv_len, fun heq => hv_not_mem (heq ▸ trueVec_mem_batchCandidates hsel hL xs)⟩

/-! ### Ogihara's `c log n`-MC collapse -/

namespace SAT

/-- Formula obtained by fixing the first `u.length` occurrences of `φ` to the bits of `u`. -/
private def prefixFormula (φ : CNF ℕ) (u : List Bool) : CNF ℕ :=
  units (φ.vars.zip u) ++ φ

private theorem vars_prefixFormula_subset (φ : CNF ℕ) (u : List Bool) {v : ℕ}
    (hv : v ∈ (prefixFormula φ u).vars) : v ∈ φ.vars := by
  rw [prefixFormula, vars_units_append, List.mem_append] at hv
  rcases hv with h1 | h2
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
    exact (List.of_mem_zip hl).1
  · exact h2

private theorem length_encCNF_prefixFormula_le (φ : CNF ℕ) (u : List Bool) :
    (encCNF (prefixFormula φ u)).length ≤ 20 * ((encCNF φ).length + 1) ^ 2 := by
  rw [prefixFormula, length_encCNF_append]
  have h1 := length_encCNF_units_le (φ := φ) (answers := φ.vars.zip u)
    fun l hl => (List.of_mem_zip hl).1
  have h2 : (φ.vars.zip u).length ≤ (encCNF φ).length := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans (length_vars_le φ)
  have h3 := Nat.mul_le_mul_right (8 * (encCNF φ).length + 11) h2
  nlinarith

/-- The `t`-th bit-group disjunction over the first `limit` prefixes of `l`. -/
private def ogiharaGroupCNF (φ : CNF ℕ) (limit : ℕ) (l : List (List Bool)) (t : ℕ) : CNF ℕ :=
  let group := ((l.take limit).zipIdx.filter fun p => p.2.testBit t).map
    fun p => prefixFormula φ p.1
  orCNF (freshVar φ) group

private theorem length_encCNF_ogiharaGroupCNF_le (φ : CNF ℕ) (k : ℕ) (l : List (List Bool))
    (t : ℕ) :
    (encCNF (ogiharaGroupCNF φ (2 ^ k) l t)).length + 1 ≤
      2 ^ (k + 10) * ((encCNF φ).length + k + 1) ^ 3 := by
  have hlen : (((l.take (2 ^ k)).zipIdx.filter fun p => p.2.testBit t).map
      fun p => prefixFormula φ p.1).length ≤ 2 ^ k := by
    rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have hle := length_encCNF_orCNF_le (size_freshVar_le φ) hlen fun ψ hψ => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ; exact length_encCNF_prefixFormula_le φ p.1
  have hmul : ∀ L : ℕ, (20 * (L + 1) ^ 2 + 1) * (8 * (2 * L + 2 + k) + 20) ≤
      2 ^ 10 * (L + k + 1) ^ 3 := fun L => by
    have h1 : 20 * (L + 1) ^ 2 + 1 ≤ 21 * (L + k + 1) ^ 2 := by nlinarith [Nat.le_add_right L k]
    have h2 : 8 * (2 * L + 2 + k) + 20 ≤ 36 * (L + k + 1) := by omega
    have hcube : (L + k + 1) ^ 3 = (L + k + 1) ^ 2 * (L + k + 1) := by ring
    nlinarith
  exact (hle.trans_eq (Nat.mul_assoc _ _ _)).trans ((Nat.mul_le_mul_left _
    (hmul (encCNF φ).length)).trans_eq (by rw [← Nat.mul_assoc, ← Nat.pow_add]))

/-- One Ogihara elimination step: if `l.length ≥ limit`, drop the index identified by the
membership-comparability oracle `f` on the `k` bit-group disjunctions. -/
private def ogiharaPruneOne (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  if limit ≤ l.length then
    let queries := (List.range k).map (ogiharaGroupCNF φ limit l)
    let j := min (limit - 1) (ofBits (f queries))
    l.eraseIdx j
  else l

/-- Full Ogihara level pruning: repeat `ogiharaPruneOne` `l.length` times so the surviving list
has length `< limit` (at most `limit - 1`). -/
private def ogiharaPrune (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ) (k limit : ℕ)
    (l : List (List Bool)) : List (List Bool) :=
  (ogiharaPruneOne f φ k limit)^[l.length] l

private theorem ogiharaPruneOne_sublist (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ)
    (k limit : ℕ) (l : List (List Bool)) : (ogiharaPruneOne f φ k limit l).Sublist l := by
  unfold ogiharaPruneOne
  split_ifs
  · exact List.eraseIdx_sublist l _
  · exact List.Sublist.refl l

private theorem ogiharaPruneOne_length {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPruneOne f φ k limit l).length =
      if limit ≤ l.length then l.length - 1 else l.length := by
  unfold ogiharaPruneOne
  split_ifs with hle
  · rw [List.length_eraseIdx_of_lt ((Nat.min_le_left _ _).trans_lt (by omega))]
  · rfl

private theorem ogiharaPrune_length_le {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    (hlim : 1 ≤ limit) (l : List (List Bool)) :
    (ogiharaPrune f φ k limit l).length ≤ limit - 1 := by
  have hiter : ∀ t : ℕ, ((ogiharaPruneOne f φ k limit)^[t] l).length ≤
      max (limit - 1) (l.length - t) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ogiharaPruneOne_length hlim]
      split_ifs <;> omega
  simpa [ogiharaPrune] using hiter l.length

private theorem ogiharaPruneOne_iterate_sublist (f : List (CNF ℕ) → List Bool) (φ : CNF ℕ)
    (k limit : ℕ) (l : List (List Bool)) (t : ℕ) :
    ((ogiharaPruneOne f φ k limit)^[t] l).Sublist l := by
  induction t with
  | zero => exact List.Sublist.refl l
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (ogiharaPruneOne_sublist _ _ _ _ _).trans ih

private theorem ogiharaPrune_mem {f : List (CNF ℕ) → List Bool} {φ : CNF ℕ} {k limit : ℕ}
    {l : List (List Bool)} {u : List Bool} (hu : u ∈ ogiharaPrune f φ k limit l) : u ∈ l :=
  (ogiharaPruneOne_iterate_sublist f φ k limit l l.length).mem hu

private theorem ogiharaGroupCNF_mem_SAT_iff_testBit {φ : CNF ℕ} {k j₀ t : ℕ}
    {l : List (List Bool)} (hj₀ : j₀ < l.length) (hj₀2k : j₀ < 2 ^ k)
    (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hpref : (φ, l[j₀]) ∈ witnessTree.prefixSet)
    (huniq : ∀ idx (hidx : idx < l.length), (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀) :
    ogiharaGroupCNF φ (2 ^ k) l t ∈ SAT ↔ j₀.testBit t = true := by
  rw [ogiharaGroupCNF, orCNF_mem_SAT_iff fun ψ hψ v hv => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hψ
    exact lt_freshVar (vars_prefixFormula_subset φ p.1 hv)]
  constructor
  · rintro ⟨ψ, hψ_mem, hψ_sat⟩
    obtain ⟨⟨u, m⟩, hm_filt, rfl⟩ := List.mem_map.mp hψ_mem
    obtain ⟨hm_zip, hm_bit⟩ := List.mem_filter.mp hm_filt
    obtain ⟨m', hm', hm_eq⟩ := List.getElem_of_mem hm_zip
    have hm_lt : m' < 2 ^ k ∧ m' < l.length := by
      rw [List.length_zipIdx, List.length_take] at hm'; omega
    simp only [List.getElem_zipIdx, List.getElem_take, Nat.zero_add, Prod.mk.injEq] at hm_eq
    rcases hm_eq with ⟨rfl, rfl⟩
    exact (huniq m' hm_lt.2
      ((units_zip_append_mem_SAT_iff (hulen _ (List.getElem_mem hm_lt.2))).mp hψ_sat)) ▸ hm_bit
  · intro htb
    refine ⟨prefixFormula φ l[j₀], List.mem_map.mpr ⟨(l[j₀], j₀), List.mem_filter.mpr
      ⟨List.mem_iff_getElem.mpr ⟨j₀, by rw [List.length_zipIdx, List.length_take]; omega,
        by simp⟩, htb⟩, rfl⟩,
      (units_zip_append_mem_SAT_iff (hulen _ (List.getElem_mem hj₀))).mpr hpref⟩

private theorem ogiharaPruneOne_preserves_prefix {f : List (CNF ℕ) → List Bool}
    {g : ℕ → ℕ} {φ : CNF ℕ} {k B : ℕ}
    (hf : ∀ xs : List (CNF ℕ), g (maxEncodedLen encCNF xs) ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    {l : List (List Bool)} (hulen : ∀ u ∈ l, u.length ≤ φ.vars.length)
    (hB : ∀ t < k, (encCNF (ogiharaGroupCNF φ (2 ^ k) l t)).length + 1 ≤ B) (hB1 : 1 ≤ B)
    (hg : ∀ N, N + 1 ≤ B → g N ≤ k)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    ∃ u ∈ ogiharaPruneOne f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  classical
  unfold ogiharaPruneOne
  split_ifs with hle
  · set queries := (List.range k).map (ogiharaGroupCNF φ (2 ^ k) l)
    have hq_len : queries.length = k := by simp [queries]
    have hmax_le : maxEncodedLen encCNF queries ≤ B - 1 := maxEncodedLen_le encCNF fun ψ hψ => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hψ
      exact Nat.le_sub_one_of_lt (hB t (List.mem_range.mp ht))
    obtain ⟨hv_len, hv_ne⟩ := hf queries ((hg _ (by omega)).trans_eq hq_len.symm)
    have hlt2k := (hv_len.trans hq_len) ▸ ofBits_lt_two_pow (f queries)
    let j₀ := ofBits (f queries)
    dsimp only
    rw [min_eq_right (by omega)]
    by_contra hnone
    push Not at hnone
    have huniq : ∀ idx (hidx : idx < l.length), (φ, l[idx]) ∈ witnessTree.prefixSet → idx = j₀ :=
      fun idx hidx hpref => by_contra fun hne =>
        hnone l[idx] (List.mem_eraseIdx_iff_getElem.mpr ⟨idx, hidx, hne, rfl⟩) hpref
    obtain ⟨u₀, hu₀_mem, hu₀_pref⟩ := hex
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu₀_mem
    obtain rfl := huniq idx hidx hu₀_pref
    refine hv_ne (List.ext_getElem (by simp [hv_len]) fun t ht _ => ?_)
    have ht_k : t < k := by omega
    rw [List.getElem_map, Bool.eq_iff_iff, decide_eq_true_eq,
      show queries[t]'(by omega) = ogiharaGroupCNF φ (2 ^ k) l t from by simp [queries],
      ogiharaGroupCNF_mem_SAT_iff_testBit hidx hlt2k hulen hu₀_pref huniq]
    change (f queries)[t] = true ↔ (ofBits (f queries)).testBit t = true
    rw [ofBits_eq_lsbValue, testBit_lsbValue, List.getD_eq_getElem _ _ ht]
  · exact hex

private theorem ogihara_const_cube {a b C : ℕ} :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    (d₁ + d₂ + 1) ^ 3 < 2 ^ Ec := by
  intro M₀ Ec d₁ d₂
  have hM0 : 4 ≤ M₀ ∧ a ≤ M₀ := by dsimp [M₀]; omega
  have h2 : d₁ + d₂ + 1 = a * Ec + (16 * a + b + C + 3) := by dsimp [d₁, d₂]; ring
  have h3 : 16 * a + b + C + 3 ≤ M₀ := by dsimp [M₀]; omega
  have hconst_base : d₁ + d₂ + 1 < 2 ^ (2 * M₀ + 4) := by
    have h2M : M₀ ≤ 2 ^ M₀ := Nat.lt_two_pow_self.le
    calc d₁ + d₂ + 1 ≤ M₀ * (Ec + 1) := by nlinarith
      _ ≤ 10 * (M₀ * M₀) := by dsimp [Ec]; nlinarith
      _ < 2 ^ 4 * (2 ^ M₀ * 2 ^ M₀) :=
          (by nlinarith : 10 * (M₀ * M₀) < 16 * (M₀ * M₀)).trans_le
            (Nat.mul_le_mul (by decide) (Nat.mul_le_mul h2M h2M))
      _ = 2 ^ (2 * M₀ + 4) := by simp only [← Nat.pow_add]; ring_nf
  exact (Nat.pow_lt_pow_left hconst_base (by decide)).trans_eq
    (by rw [← Nat.pow_mul]; congr 1; dsimp [Ec]; ring)

private theorem ogihara_param_bound {a b C : ℕ} (hab : a < b) (L N : ℕ) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let d₁ := 3 * a + 1
    let d₂ := a * (13 + Ec) + C + b + 1
    let k := d₁ * Nat.log 2 (L + 2) + d₂
    N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 → (a * Nat.log 2 (N + 1) + C) / b + 1 ≤ k := by
  intro M₀ Ec d₁ d₂ k hN
  have hLk_le : L + k + 1 ≤ (d₁ + d₂ + 1) * (L + 2) := by
    have hlog : Nat.log 2 (L + 2) ≤ L + 2 := Nat.log_le_self 2 (L + 2)
    dsimp [k]; nlinarith
  have hL2 : (L + 2) ^ 3 < 2 ^ (3 * Nat.log 2 (L + 2) + 3) := calc
    (L + 2) ^ 3 < (2 ^ (Nat.log 2 (L + 2) + 1)) ^ 3 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) (L + 2)) (by decide)
    _ = 2 ^ (3 * Nat.log 2 (L + 2) + 3) := by rw [← Nat.pow_mul]; ring
  have hN_lt : N + 1 < 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := calc
    N + 1 ≤ 2 ^ (k + 10) * (L + k + 1) ^ 3 := hN
    _ ≤ 2 ^ (k + 10) * ((d₁ + d₂ + 1) * (L + 2)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLk_le 3)
    _ < 2 ^ (k + 10) * (2 ^ Ec * 2 ^ (3 * Nat.log 2 (L + 2) + 3)) := by
        rw [Nat.mul_pow]
        exact Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul'' ogihara_const_cube hL2) (by positivity)
    _ = 2 ^ (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) := by simp only [← Nat.pow_add]; congr 1; ring
  have hlogN := (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero N) hN_lt).le
  have hmul : a * Nat.log 2 (N + 1) + C + b ≤ b * k := by
    have h1 := Nat.mul_le_mul_left a hlogN
    have hdist : a * (k + 13 + 3 * Nat.log 2 (L + 2) + Ec) =
        a * k + 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) := by ring
    have hlog_mul := Nat.mul_le_mul_right (Nat.log 2 (L + 2)) (by dsimp [d₁]; omega : 3 * a ≤ d₁)
    have hk_ge : 3 * a * Nat.log 2 (L + 2) + a * (13 + Ec) + C + b ≤ k := by dsimp [k, d₂]; omega
    exact (by linarith : a * Nat.log 2 (N + 1) + C + b ≤ (a + 1) * k).trans
      (Nat.mul_le_mul_right k hab)
  rw [← Nat.add_div_right _ (by omega : 0 < b)]
  exact (Nat.div_le_div_right hmul).trans_eq (Nat.mul_div_cancel_left k (by omega))

private theorem computableInPolyTime_pow_log (d₁ d₂ : ℕ) :
    ComputableInPolyTime (fun L : ℕ => 2 ^ (d₁ * Nat.log 2 (L + 2) + d₂)) encUnary encUnary := by
  have hmin : ComputableInPolyTime
      (fun L : ℕ => min (L + 2) (2 ^ Nat.log 2 (L + 2))) encUnary encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime)
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_log_two.comp (by polytime)))
  have hbase := hmin.of_enc_eq fun L =>
    congrArg encUnary (min_eq_right (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).symm
  exact (by polytime : ComputableInPolyTime
    (fun L : ℕ => 2 ^ d₂ * (2 ^ Nat.log 2 (L + 2)) ^ d₁) encUnary encUnary).of_enc_eq fun L =>
      congrArg encUnary (by rw [Nat.pow_add, Nat.mul_comm (2 ^ d₂), ← Nat.pow_mul, Nat.mul_comm d₁])

private theorem computableInPolyTime_ogiharaGroupCNF :
    ComputableInPolyTime
      (fun p : ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ =>
        ogiharaGroupCNF p.1.1.1 p.1.1.2.2 p.1.2 p.2)
      (encProd (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)) encUnary)
      encCNF := by
  let T := ((CNF ℕ × (ℕ × ℕ)) × List (List Bool)) × ℕ
  let encArg :=
    encProd (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)) encUnary
  let encRow := encProd encArg (encProd encBits encUnary)
  have hpref : ComputableInPolyTime
      (fun p : CNF ℕ × List Bool => prefixFormula p.1 p.2) (encProd encCNF encBits) encCNF := by
    have : ComputableInPolyTime (fun p : CNF ℕ × List Bool => p.2)
        (encProd encCNF encBits) (encList encBool) :=
      ComputableInPolyTime.bitsToList.comp (by fun_prop)
    fun_prop [prefixFormula, units, encCNF]
  have htake := (ComputableInPolyTime.zipIdx encBits).comp (ComputableInPolyTime.listTakeWithInput
    (by polytime : ComputableInPolyTime (fun p : T => p.1.2) encArg (encList encBits))
    (by polytime : ComputableInPolyTime (fun p : T => p.1.1.2.2) encArg encUnary))
  have hfilt := ComputableInPolyTime.binary_testBit
    (ComputableInPolyTime.unary_to_binary.comp
      (by polytime : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => p.2.2) encRow encUnary))
    (by polytime : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => p.1.2) encRow encUnary)
  have hpair : ComputableInPolyTime (fun p : T × (List Bool × ℕ) => (p.1.1.1.1, p.2.1))
      encRow (encProd encCNF encBits) := by polytime
  exact computableInPolyTime_orCNF (computableInPolyTime_freshVar.comp (by polytime))
    (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.filterWithInput htake hfilt)
      (hpref.comp hpair))

private theorem computableInPolyTime_ogiharaPruneOne {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPruneOne f p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let T := (CNF ℕ × (ℕ × ℕ)) × List (List Bool)
  let encIn := encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits)
  have hlim : ComputableInPolyTime (fun p : T => p.1.2.2) encIn encUnary := by polytime
  have hl : ComputableInPolyTime (fun p : T => p.2) encIn (encList encBits) := by polytime
  have hqs := ComputableInPolyTime.listTabulate
    (by polytime : ComputableInPolyTime (fun p : T => p.1.2.1) encIn encUnary)
    (g := fun p t => ogiharaGroupCNF p.1.1 p.1.2.2 p.2 t) computableInPolyTime_ogiharaGroupCNF
  have hj := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_sub.comp (hlim.prod (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.bitsToNat.comp (hf.comp hqs))
  have hdel := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listTakeWithInput hl hj)
    (ComputableInPolyTime.listDropWithInput hl
      (ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const 1))))
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le.comp
    (hlim.prod ((ComputableInPolyTime.length_list encBits).comp hl))) hdel hl).of_enc_eq
    fun p => by simp [ogiharaPruneOne, List.eraseIdx_eq_take_drop_succ]

private theorem computableInPolyTime_ogiharaPrune {f : List (CNF ℕ) → List Bool}
    (hf : ComputableInPolyTime f (encList encCNF) encBits) :
    ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) =>
        ogiharaPrune f p.1.1 p.1.2.1 p.1.2.2 (WitnessTree.expand p.2))
      (encProd (encProd encCNF (encProd encUnary encUnary)) (encList encBits))
      (encList encBits) := by
  let encP := encProd encCNF (encProd encUnary encUnary)
  have hexp : ComputableInPolyTime
      (fun p : (CNF ℕ × (ℕ × ℕ)) × List (List Bool) => WitnessTree.expand p.2)
      (encProd encP (encList encBits)) (encList encBits) := by
    unfold WitnessTree.expand
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.snd encP _) (by polytime)
  exact ComputableInPolyTime.iterateWith (par := Prod.fst)
    (count := fun p => (WitnessTree.expand p.2).length) (init := fun p => WitnessTree.expand p.2)
    (step := fun par s => ogiharaPruneOne f par.1 par.2.1 par.2.2 s)
    (ComputableInPolyTime.fst encP _) ((ComputableInPolyTime.length_list encBits).comp hexp) hexp
    (computableInPolyTime_ogiharaPruneOne hf)
    (bound := fun p => (encList encBits (WitnessTree.expand p.2)).length)
    hexp.polyBounded_length fun p i _ =>
      length_encList_sublist encBits (ogiharaPruneOne_iterate_sublist _ _ _ _ _ i)

private theorem ogiharaPrune_preserves_prefix {a b C : ℕ} (hab : a < b)
    {f : List (CNF ℕ) → List Bool}
    (hspec : ∀ xs : List (CNF ℕ),
      (a * Nat.log 2 (maxEncodedLen encCNF xs + 1) + C) / b + 1 ≤ xs.length →
      (f xs).length = xs.length ∧
        f xs ≠ (letI := Classical.propDecidable; xs.map fun ψ => decide (ψ ∈ SAT)))
    (φ : CNF ℕ) {depth : ℕ} (hdepth : depth ≤ φ.vars.length) {l : List (List Bool)}
    (hlen : ∀ u ∈ l, u.length = depth)
    (hex : ∃ u ∈ l, (φ, u) ∈ witnessTree.prefixSet) :
    let M₀ := 16 * a + b + C + 4
    let Ec := 6 * M₀ + 12
    let k := (3 * a + 1) * Nat.log 2 ((encCNF φ).length + 2) + (a * (13 + Ec) + C + b + 1)
    ∃ u ∈ ogiharaPrune f φ k (2 ^ k) l, (φ, u) ∈ witnessTree.prefixSet := by
  intro M₀ Ec k
  have hkeep : ∀ t : ℕ, ∃ u ∈ (ogiharaPruneOne f φ k (2 ^ k))^[t] l,
      (φ, u) ∈ witnessTree.prefixSet := fun t => by
    induction t with
    | zero => exact hex
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ogiharaPruneOne_preserves_prefix hspec
        (fun u hu =>
          (hlen u ((ogiharaPruneOne_iterate_sublist _ _ _ _ _ t).mem hu)).le.trans hdepth)
        (fun r _ => length_encCNF_ogiharaGroupCNF_le φ k _ r)
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _)))
        (fun N hN => ogihara_param_bound hab _ N hN) ih
  exact hkeep l.length

/-- **Ogihara's `c log n`-MC collapse on `encCNF`**: if `SAT` is membership comparable with
rational logarithmic threshold `fun N => (a * Nat.log 2 (N + 1) + C) / b + 1` for `a < b` (so
the log coefficient `a / b < 1`, plus the additive constant and `+ 1`), then `SAT ∈ P encCNF`
[Ogihara1995]. -/
theorem mem_P_of_sublogMC {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT) :
    SAT ∈ P encCNF := by
  obtain ⟨f, hf, hspec⟩ := hmc
  let M₀ := 16 * a + b + C + 4
  let Ec := 6 * M₀ + 12
  let d₁ := 3 * a + 1
  let d₂ := a * (13 + Ec) + C + b + 1
  let kFn (L : ℕ) : ℕ := d₁ * Nat.log 2 (L + 2) + d₂
  let par (φ : CNF ℕ) : CNF ℕ × (ℕ × ℕ) :=
    (φ, (kFn (encCNF φ).length, 2 ^ kFn (encCNF φ).length))
  have hkFn : ComputableInPolyTime (fun φ => d₁ * Nat.log 2 ((encCNF φ).length + 2) + d₂)
      encCNF encUnary := by polytime
  have hpar : ComputableInPolyTime par encCNF
      (encProd encCNF (encProd encUnary encUnary)) :=
    ComputableInPolyTime.id'.prod
      (hkFn.prod ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)))
  have hwidth : PolyBounded (fun φ => (encCNF φ).length)
      (fun φ => 2 ^ kFn (encCNF φ).length) :=
    ((computableInPolyTime_pow_log d₁ d₂).comp (by polytime)).polyBounded
  have hacc_pt : ComputableInPolyTime
      (fun φ => WitnessTree.acceptsWith witnessTree.len witnessTree.verify
        (fun l => ogiharaPrune f (par φ).1 (par φ).2.1 (par φ).2.2 l) φ)
      encCNF encBool :=
    witnessTree.computableInPolyTime_acceptsWith
      (prune := fun (p : CNF ℕ × (ℕ × ℕ)) l => ogiharaPrune f p.1 p.2.1 p.2.2 l)
      hpar (computableInPolyTime_ogiharaPrune hf)
      (fun _ _ _ hu => ogiharaPrune_mem hu) hwidth fun φ l =>
        (ogiharaPrune_length_le Nat.one_le_two_pow l).trans (Nat.sub_le _ 1)
  refine ⟨_, hacc_pt, fun φ => (WitnessTree.acceptsWith_iff_of_exists_mem_prune witnessTree
    (fun _ _ hu => ogiharaPrune_mem hu) fun {depth} hdepth {l} hlen hex =>
      ogiharaPrune_preserves_prefix hab hspec φ (by simpa [witnessTree_len] using hdepth) hlen
        hex).symm⟩

end SAT

/-- **Ogihara's `c log n`-MC collapse**: if `SAT` on `encCNF` is membership comparable with
threshold `fun N => (a * Nat.log 2 (N + 1) + C) / b + 1` (`a < b`), then `P enc = NP enc` for every
encoding `enc` [Ogihara1995]. -/
theorem P_eq_NP_of_SAT_sublogMC {α : Type} {a b C : ℕ} (hab : a < b)
    (hmc : PolyMembershipComparable
      (fun N => (a * Nat.log 2 (N + 1) + C) / b + 1) encCNF SAT)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublogMC hab hmc) enc

/-- **Sublinear truth-table reductions from `SAT` on `encCNF` to a `P`-selective set**: if
`PolyTimeSublinearTTReducible a b encCNF encB SAT B` holds with `a < b` and `B ∈ PSel encB`, then
`SAT ∈ P encCNF` [Ogihara1995] (cf. also Agrawal and Arvind; Beigel, Kummer, and Stephan). -/
theorem SAT.mem_P_of_sublinearTT_mem_PSel {β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  let ⟨_, hmc⟩ := hred.mem_sublogMC_of_mem_PSel hab hB
  SAT.mem_P_of_sublogMC (by omega : 2 * a < 2 * b - 1) hmc

/-- **Sublinear `O(n^{a/b})-tt` (`a < b`) reduction from `SAT` (`encCNF`) to a `P`-selective set
implies `P = NP`** [Ogihara1995] (see also Agrawal and Arvind; Beigel, Kummer, and Stephan). -/
theorem P_eq_NP_of_mem_PSel_of_sublinearTT {α β : Type} {a b : ℕ} {encB : β ↪ List Bool}
    {B : Set β} (hab : a < b)
    (hred : PolyTimeSublinearTTReducible a b encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (SAT.mem_P_of_sublinearTT_mem_PSel hab hred hB) enc

/-- **Bounded truth-table reductions from `SAT` (`encCNF`) to a `P`-selective set place `SAT` in
`P`** via the `(0, 1)` sublinear embedding [Ogihara1995] (see also Agrawal and Arvind; Beigel,
Kummer, and Stephan). -/
theorem SAT.mem_P_of_btt_mem_PSel {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    SAT ∈ P encCNF :=
  SAT.mem_P_of_sublinearTT_mem_PSel (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB

/-- **Bounded truth-table hardness of a `P`-selective set for `NP` (expressed on `SAT` with
`encCNF`) implies `P = NP`** [Ogihara1995] (see also Agrawal and Arvind; Beigel, Kummer, and
Stephan). -/
theorem P_eq_NP_of_mem_PSel_of_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_sublinearTT (by decide : 0 < 1) hred.polyTimeSublinearTTReducible hB enc

/-- **Bounded truth-table reduction from `UNSAT` (`encCNF`) to a `P`-selective set implies
`P = NP`** by complementing `UNSAT` [Ogihara1995] (see also Agrawal and Arvind; Beigel, Kummer,
and Stephan). -/
theorem P_eq_NP_of_mem_PSel_of_UNSAT_btt {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeBTTReducible encCNF encB UNSAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_mem_PSel_of_btt (by simpa [← compl_SAT, compl_compl] using hred.compl_left) hB enc

/-! ### Unbounded truth-table reductions from `SAT` to `P`-selective sets -/

private theorem witnessBit_mem_NP {α : Type} {enc : α ↪ List Bool} {p : Polynomial ℕ}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    {q : α × ℕ | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
      V (q.1, w) = true ∧ w.getD q.2 false = true} ∈ NP (encProd enc encUnary) := by
  let encIn := encProd (encProd enc encUnary) encBits
  let V' (x : (α × ℕ) × List Bool) : Bool :=
    let w := x.2.take (p.eval (enc x.1.1).length)
    V (x.1.1, w) && w.getD x.1.2 false
  have hV' : ComputableInPolyTime V' encIn encBool := by
    have ha : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.1) encIn enc := by polytime
    have hi : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => x.1.2) encIn encUnary := by
      polytime
    have hlen : ComputableInPolyTime (fun x : (α × ℕ) × List Bool => p.eval (enc x.1.1).length)
        encIn encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (by polytime)
    have hw : ComputableInPolyTime
        (fun x : (α × ℕ) × List Bool => x.2.take (p.eval (enc x.1.1).length)) encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by polytime) hlen
    exact ComputableInPolyTime.bool_and.comp
      ((hV.comp (ha.prod hw)).prod (ComputableInPolyTime.bitsGetDWithInput hw hi false))
  refine mem_NP.mpr ⟨p, V', hV', fun ⟨a, i⟩ => ?_⟩
  have hle : p.eval (enc a).length ≤ p.eval (encProd enc encUnary (a, i)).length :=
    p.eval_mono (length_le_encProd_left enc encUnary (a, i))
  constructor
  · rintro ⟨w, hw, hVw, hbit⟩
    refine ⟨w ++ List.replicate (p.eval (encProd enc encUnary (a, i)).length - w.length) false,
      by simp only [List.length_append, List.length_replicate, hw]; omega, ?_⟩
    simp only [V', ← hw, List.take_left, hVw, hbit, Bool.and_self]
  · rintro ⟨w, hw, hVw⟩
    simp only [V', Bool.and_eq_true] at hVw
    exact ⟨w.take (p.eval (enc a).length), by rw [List.length_take, hw, Nat.min_eq_left hle],
      hVw.1, hVw.2⟩

/-- **Toda's `P = UP` collapse from a single `SAT` premise**: given an unbounded polynomial-time
truth-table reduction `SAT ≤ₜₜᵖ B` (on `encCNF`) to a `P`-selective set `B ∈ PSel encB`,
every language `L ∈ UP enc` lies in `P enc` (by composing Cook–Levin's reduction to `SAT` on
witness-bit extraction with the single `SAT` reduction) [Toda1991Selective] (see also Thierauf,
Toda, and Watanabe; [BuhrmanFortnowTorenvliet1997]). -/
theorem UP.mem_P_of_SAT_tt_mem_PSel {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {B : Set β} (hL : L ∈ UP enc)
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    L ∈ P enc := by
  classical
  obtain ⟨p, V, hV, hle1, hiff⟩ := mem_UP.mp hL
  let WBit : Set (α × ℕ) := {q | ∃ w : List Bool, w.length = p.eval (enc q.1).length ∧
    V (q.1, w) = true ∧ w.getD q.2 false = true}
  have hWBit_tt : PolyTimeTruthTableReducible (encProd enc encUnary) encB WBit B :=
    ((CookLevin.SAT_npHard _ _ (witnessBit_mem_NP hV)).polyTimeTruthTableReducible).trans hred
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hWred⟩ := hWBit_tt
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (a : α) : List (α × ℕ) := (List.range (p.eval (enc a).length)).map fun i => (a, i)
  let decider (a : α) : Bool := (batchCandidates r q d g (batch a)).any fun w => V (a, w)
  have hbatch : ComputableInPolyTime batch enc (encList (encProd enc encUnary)) :=
    ComputableInPolyTime.listTabulate
      ((ComputableInPolyTime.unary_eval p).comp (by polytime)) (by polytime)
  have hdec : ComputableInPolyTime decider enc encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch) hV
  refine ⟨decider, hdec, fun a => ?_⟩
  rw [hiff a]
  constructor
  · intro h1
    set m := p.eval (enc a).length
    obtain ⟨w₀, hw₀_len, hw₀_V⟩ := acceptCount_pos_iff.mp (by omega : 0 < acceptCount V a m)
    have hvec : (batch a).map (fun x => decide (x ∈ WBit)) = w₀ := by
      refine List.ext_getElem (by simp [batch, m, hw₀_len]) fun i hi _ => ?_
      have hi' : i < m := by simpa [batch, m] using hi
      simp only [batch, List.getElem_map, List.getElem_range]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨w, hw, hVw, hbit⟩ => ?_, fun hbit => ⟨w₀, hw₀_len, hw₀_V, ?_⟩⟩
      · rw [← eq_of_acceptCount_le_one (hle1 a) hw₀_len hw₀_V hw hVw] at hbit
        rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)] at hbit
      · rwa [List.getD_eq_getElem _ _ (by omega : i < w₀.length)]
    exact List.any_eq_true.mpr
      ⟨w₀, hvec ▸ trueVec_mem_batchCandidates hsel hWred (batch a), hw₀_V⟩
  · intro hdecT
    obtain ⟨w, hw_mem, hw_V⟩ := List.any_eq_true.mp hdecT
    have hw_len : w.length = p.eval (enc a).length := by
      simpa [batch] using length_of_mem_batchCandidates hw_mem
    have hpos : 0 < acceptCount V a (p.eval (enc a).length) :=
      acceptCount_pos_iff.mpr ⟨w, hw_len, hw_V⟩
    have := hle1 a; omega

/-- **Toda's `P = UP` collapse from a single `SAT` truth-table reduction**: if `SAT ≤ₜₜᵖ B`
(on `encCNF`) for a `P`-selective set `B`, then `P enc = UP enc` for every encoding `enc`
[Toda1991Selective] (see also Thierauf, Toda, and Watanabe). -/
theorem P_eq_UP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : P enc = UP enc :=
  Set.Subset.antisymm P_subset_UP fun _ hL => UP.mem_P_of_SAT_tt_mem_PSel hL hred hB

/-- **Unique-SAT promise solver on `encCNF`**: if `SAT` (on `encCNF`) truth-table reduces to a
`P`-selective set `B ∈ PSel encB`, then the native promise problem `PromiseUSAT` belongs to
`PromiseP encCNF` [Toda1991Selective] (see also Thierauf, Toda, and Watanabe). -/
theorem PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB) :
    PromiseUSAT ∈ PromiseP encCNF := by
  classical
  obtain ⟨r, q, d, ⟨hr, hq, hd⟩, hSAT⟩ := hred
  obtain ⟨g, hg, hsel⟩ := mem_PSel_iff_bool.1 hB
  let batch (φ : CNF ℕ) : List (CNF ℕ) := φ.vars.map fun v => [(v, true)] :: φ
  let f (φ : CNF ℕ) : Bool :=
    (batchCandidates r q d g (batch φ)).any fun w => SAT.verifier (φ, w)
  have hbatch : ComputableInPolyTime batch encCNF (encList encCNF) :=
    ComputableInPolyTime.mapWithInput SAT.computableInPolyTime_vars
      (SAT.computableInPolyTime_cons
        (ComputableInPolyTime.cons' (by polytime) (by polytime)) (by polytime))
  have hf : ComputableInPolyTime f encCNF encBool :=
    ComputableInPolyTime.anyWithInput
      ((computableInPolyTime_batchCandidates hr hq hd hg).comp hbatch)
      SAT.computableInPolyTime_verifier
  refine mem_PromiseP_iff.mpr
    ⟨f, hf, solvedBy_PromiseUSAT_iff.mpr ⟨fun φ hφ => ?_, fun φ hfT => ?_⟩⟩
  · obtain ⟨σ, hσ, huniq⟩ := hφ
    have hvec : (batch φ).map (fun ψ => decide (ψ ∈ SAT)) = φ.vars.map σ := by
      simp only [batch, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨fun ⟨τ, hτ⟩ => ?_, fun hσv => ⟨σ, by simp [hσ, hσv]⟩⟩
      simp only [CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.and_eq_true, beq_iff_eq] at hτ
      rw [← huniq τ hτ.2 v hv, hτ.1]
    have hver : SAT.verifier (φ, φ.vars.map σ) = true :=
      (CNF.eval_congr fun _ hv => SAT.assignment_vars_map φ σ hv).trans hσ
    exact List.any_eq_true.mpr
      ⟨φ.vars.map σ, hvec ▸ trueVec_mem_batchCandidates hsel hSAT (batch φ), hver⟩
  · obtain ⟨w, -, hV⟩ := List.any_eq_true.mp hfT
    exact ⟨SAT.assignment φ w, hV⟩

/-- **Toda + Valiant–Vazirani (`NP = RP`)**: if `SAT ≤ₜₜᵖ B` (on `encCNF`) for a `P`-selective set
`B`, then `NP enc = RP enc` for every encoding `enc` (via `PromiseUSAT ∈ PromiseP encCNF`)
[Toda1991Selective], [ValiantVazirani1986] (see also Thierauf, Toda, and Watanabe). -/
theorem NP_eq_RP_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : NP enc = RP enc :=
  NP_eq_RP_of_PromiseUSAT_mem_PromiseP (PromiseUSAT_mem_PromiseP_of_SAT_tt_mem_PSel hred hB) enc

/-- **`P/poly` truth-table absorption from `P`-selective sets**: if `L ≤ₜₜᵖ B` and `B ∈ PSel encB`,
then `L ∈ PPolyOn encA` (combining `PolyTimeTruthTableReducible.mem_PPolyOn` and
`PSel_subset_PPolyOn`) [Ko1983]. -/
theorem PolyTimeTruthTableReducible.mem_PPolyOn_of_mem_PSel {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {L : Set α} {B : Set β}
    (hred : PolyTimeTruthTableReducible encA encB L B) (hB : B ∈ PSel encB) :
    L ∈ PPolyOn encA :=
  hred.mem_PPolyOn (PSel_subset_PPolyOn hB)

/-- **Ko + Karp–Lipton (`PH = Σ₂^P`)**: if `SAT ≤ₜₜᵖ B` (on `encCNF`) for a `P`-selective set `B`,
then `SAT ∈ PPolyOn encCNF`, so the polynomial hierarchy collapses to `SigmaP 2 enc` for every
encoding `enc` [Ko1983], [KarpLipton1980]. -/
theorem PH_eq_SigmaP_two_of_SAT_tt_mem_PSel {α β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hred : PolyTimeTruthTableReducible encCNF encB SAT B) (hB : B ∈ PSel encB)
    (enc : α ↪ List Bool) : PH enc = SigmaP 2 enc :=
  PH_eq_SigmaP_two_of_SAT (hred.mem_PPolyOn_of_mem_PSel hB)

end Cslib.Complexity
