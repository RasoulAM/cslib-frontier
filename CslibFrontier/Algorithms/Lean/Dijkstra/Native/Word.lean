/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Bounded
public import CslibFrontier.Algorithms.Lean.Dijkstra.Memory
public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Source

/-!
# Dijkstra's memory program with natural-number arguments

The source takes ordinary priority-queue memory programs as parameters. Its registers can carry
natural handles and keys; its extraction branch performs the original checked finite-handle
observation. No new priority-queue specification, backend or decoder is introduced. In
particular, relaxation retains the original `du + c < old` test and the fallback for an invalid
edge target. Arithmetic passed to an opaque method is staged explicitly as source `pure` steps.

The equalities retain the entire free-monad program, not only its answer. The binary instance
uses the original two-query dirty allocator and recovers `Dijkstra.Memory.run` exactly. Native
method certificates, reached-state domains, word-fit obligations and instruction bounds remain
separate requirements; the source equalities assign no free native cost to the staged values.

## Main definitions

* `relaxWord`, `scanWord`, `loopWord`, `clientWord`: the natural-argument client.
* `runWord`: read the graph input and allocate before executing that client.
* `boundWord`, `boundedStepWord`, `boundedLoopWord`, `boundedSearchWord`: the bounded search from
  one vertex.

## Main results

* `relaxWord_eq`, `scanWord_eq`, `loopWord_eq`, `clientWord_eq`: exact linked-source transport.
* `boundedStepWord_eq`, `boundedLoopWord_eq`, `boundedSearchWord_eq`: the same for the bounded
  search.
* `runWord_eq_binary`: the canonical binary-heap instance is the original memory program.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Dijkstra.Native

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory Cslib.DataStructure.PriorityQueue

/-- Read a tentative distance and perform the original insertion or decrease-key relaxation. -/
def relaxTarget (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block) (v du c : ℕ) :
    Memory.Prog Unit := do
  let x ← read (T.base + v)
  let d ← pure (du + c)
  if x = 0 then
    write (T.base + v) (d + 1)
    ins v d
  else
    let old ← pure (x - 1)
    if d < old then
      write (T.base + v) (d + 1)
      dec v d

/-- Read one edge, retaining the source fallback for an invalid target, and relax its target. -/
def relaxWord (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n u du i : ℕ) : Memory.Prog Unit := do
  let a ← read (A.offsets.base + u)
  let t ← read (A.edges.base + 2 * (a + i))
  let c ← read (A.edges.base + (2 * (a + i) + 1))
  if t < n then relaxTarget ins dec T t du c
  else relaxTarget ins dec T u du 0

/-- Scan the returned degree with a bounded increasing edge-index loop. -/
def scanWord (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n u du : ℕ) : Memory.Prog Unit := do
  let a ← read (A.offsets.base + u)
  let b ← read (A.offsets.base + (u + 1))
  let degree ← pure (b - a)
  let _ ← WordRAM.Realization.boundedWhile (fun (b i : ℕ) => i < b)
    (fun x => do relaxWord ins dec T A n u du x.2; pure (x.2 + 1)) degree degree 0
  pure ()

/-- Extract once; an empty or invalid observed entry sets the remaining rounds to zero. -/
def loopStepWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n : ℕ) (x : Unit × ℕ) : Memory.Prog ℕ := do
  match ← extract with
  | none => pure 0
  | some (u, du) =>
    if u < n then
      scanWord ins dec T A n u du
      pure (x.2 - 1)
    else pure 0

/-- The original round cutoff with a genuine empty-queue exit. -/
def loopWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n k : ℕ) : Memory.Prog Unit := do
  let _ ← WordRAM.Realization.boundedWhile (fun (_ : Unit) (a : ℕ) => a ≠ 0)
    (loopStepWord extract ins dec T A n) () k k
  pure ()

/-- The weight of the first edge out of `u`, which is its bound in the bounded search. -/
def boundWord (A : AdjacencyList.Memory.Layout) (n u : ℕ) : Memory.Prog ℕ := do
  let a ← read (A.offsets.base + u)
  let t ← read (A.edges.base + 2 * a)
  let c ← read (A.edges.base + (2 * a + 1))
  if t < n then pure c else pure 0

/-- One round of the bounded search. -/
def boundedStepWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n : ℕ) (x : Unit × ℕ) : Memory.Prog ℕ := do
  match ← extract with
  | none => pure 0
  | some (u, du) =>
    if u < n then
      let b ← boundWord A n u
      if du < b then
        scanWord ins dec T A n u du
        pure (x.2 - 1)
      else pure (x.2 - 1)
    else pure 0

/-- The main loop of the bounded search. -/
def boundedLoopWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n k : ℕ) : Memory.Prog Unit := do
  let _ ← WordRAM.Realization.boundedWhile (fun (_ : Unit) (a : ℕ) => a ≠ 0)
    (boundedStepWord extract ins dec T A n) () k k
  pure ()

/-- The bounded search from one vertex: reach it at distance `0` and run the loop. -/
def boundedSearchWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n src : ℕ) : Memory.Prog Unit := do
  relaxTarget ins dec T src 0 0
  boundedLoopWord extract ins dec T A n n

/-- Install the source distance, stage the zero key, and execute the original main loop. -/
def clientWord (extract : Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (A : AdjacencyList.Memory.Layout) (n src : ℕ) : Memory.Prog Unit := do
  let z ← pure 0
  write (T.base + src) (z + 1)
  ins src z
  loopWord extract ins dec T A n n

private theorem relaxTarget_eq {n : ℕ} (ins dec : ℕ → ℕ → Memory.Prog Unit) (T : Block)
    (v : Fin n) (du c : ℕ) : relaxTarget ins dec T v du c = (do
      match ← Dictionary.Memory.query T v with
      | none => Dictionary.Memory.insert T v (du + c); ins v (du + c)
      | some old => if du + c < old then
        Dictionary.Memory.insert T v (du + c)
        dec v (du + c)) := by
  unfold relaxTarget Dictionary.Memory.query Dictionary.Memory.insert Block.get Block.set
  simp only [bind_assoc, pure_bind]
  congr 1 with x : 1
  cases x <;> simp [Dictionary.Memory.decode]

private theorem link_relaxDist {n K V w : ℕ}
    (pq : Methods (indexedMinPQSpec n K) (Memory.spec w)) (T : Block)
    (A : AdjacencyList.Memory.Layout) (v : Fin n) (d : ℕ) :
    link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
      (AdjacencyList.Memory.ops A))) (relaxDist (K := K) (V := V) v d) = (do
      match ← Dictionary.Memory.query T v with
      | none => Dictionary.Memory.insert T v d; pq (.insert v d)
      | some old => if d < old then
        Dictionary.Memory.insert T v d
        pq (.decreaseKey v d)) := by
  let M : Methods (spec n K V) (Memory.spec w) :=
    Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
  change (relaxDist (K := K) (V := V) v d).liftM M = _
  unfold relaxDist
  have hstep (o : IndexedMinPQ.Op n) :
      ((do setDist (K := K) (V := V) v d; queue o) : (spec n K V).Client o.Result).liftM M =
        (do Dictionary.Memory.insert T v d; pq o) :=
    (PFunctor.FreeM.liftM_bind M (setDist v d) _).trans <| congrArg₂ Bind.bind
      (PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _)
      (funext fun _ => PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _)
  exact (PFunctor.FreeM.liftM_bind M (getDist v) _).trans <| congrArg₂ Bind.bind
    (PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _) (funext fun
      | none => hstep (.insert v d)
      | some old => by
        dsimp only
        split_ifs
        · exact hstep (.decreaseKey v d)
        · rfl)

private theorem link_relaxEdge {n K V w : ℕ}
    (pq : Methods (indexedMinPQSpec n K) (Memory.spec w)) (T : Block)
    (A : AdjacencyList.Memory.Layout) (u : Fin n) (du i : ℕ) :
    link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
      (AdjacencyList.Memory.ops A))) (relaxEdge (K := K) (V := V) u du i) = (do
      let (v, c) ← AdjacencyList.Memory.edge A u i
      match ← Dictionary.Memory.query T v with
      | none => Dictionary.Memory.insert T v (du + c); pq (.insert v (du + c))
      | some old => if du + c < old then
        Dictionary.Memory.insert T v (du + c)
        pq (.decreaseKey v (du + c))) := by
  let M : Methods (spec n K V) (Memory.spec w) :=
    Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
  change (relaxEdge (K := K) (V := V) u du i).liftM M = _
  unfold relaxEdge
  refine (PFunctor.FreeM.liftM_bind M (edge u i) _).trans <| congrArg₂ Bind.bind
    (PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _) (funext fun ⟨v, c⟩ => ?_)
  exact link_relaxDist pq T A v (du + c)

private theorem erasure_implies_entry {n : ℕ} {extract : Memory.Prog (Option (ℕ × ℕ))}
    {p : Memory.Prog (Option (Fin n × ℕ))}
    (hex : extract = p.map (Option.map fun q => (q.1.val, q.2))) :
    extract.map (fun a => a.bind fun q => BinaryHeap.Memory.entry n q.1 q.2) = p := by
  have hcomp : ((fun a => a.bind fun q => BinaryHeap.Memory.entry n q.1 q.2) ∘
      Option.map fun q => (q.1.val, q.2)) = id := funext fun
    | none => rfl
    | some q => by simp [BinaryHeap.Memory.entry, q.1.isLt]
  rw [hex, PFunctor.FreeM.map_eq_map, PFunctor.FreeM.map_eq_map, ← comp_map, hcomp, id_map]

section Transport

variable {n K V w : ℕ}
  (pq : Methods (indexedMinPQSpec n K) (Memory.spec w))
  (extract : Memory.Prog (Option (ℕ × ℕ)))
  (ins dec : ℕ → ℕ → Memory.Prog Unit)
  (hins : ∀ (v : Fin n) d, ins v d = pq (.insert v d))
  (hdec : ∀ (v : Fin n) d, dec v d = pq (.decreaseKey v d))

section UpdateOps

variable (T : Block) (A : AdjacencyList.Memory.Layout)
include hins hdec

/-- The natural-argument target relaxation is the linked single-vertex `seed` program. -/
theorem relaxTarget_eq_seed (v : Fin n) (du c : ℕ) :
    relaxTarget ins dec T v du c =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (seed (K := K) (V := V) [(v, du + c)]) := by
  rw [seed_singleton, link_relaxDist, relaxTarget_eq]
  change ((o : IndexedMinPQ.Op n) → Memory.Prog o.Result) at pq
  simp_rw [hins, hdec]

/-- The natural-argument relaxation is the complete original linked program. -/
theorem relaxWord_eq (u : Fin n) (du i : ℕ) :
    relaxWord ins dec T A n u du i =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (relaxEdge (K := K) (V := V) u du i) := by
  change ((o : IndexedMinPQ.Op n) → Memory.Prog o.Result) at pq
  rw [link_relaxEdge]
  simp_rw [← hins, ← hdec]
  unfold relaxWord AdjacencyList.Memory.edge Block.get
  simp only [bind_assoc, pure_bind]
  congr 1 with a : 1
  congr 1 with t : 1
  congr 1 with c : 1
  by_cases ht : t < n
  · simpa only [ite_eq_left ht, dite_eq_left ht] using relaxTarget_eq ins dec T ⟨t, ht⟩ du c
  · simpa only [ite_eq_right ht, dite_eq_right ht] using relaxTarget_eq ins dec T u du 0

/-- The natural-argument scan retains every original query in its original order. -/
theorem scanWord_eq (u : Fin n) (du : ℕ) :
    scanWord ins dec T A n u du =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (scan (K := K) (V := V) u du) := by
  rw [← scanView_eq]
  unfold scanWord scanView
  change _ = (AdjacencyList.Memory.degree A u >>= fun d : ℕ => _)
  unfold AdjacencyList.Memory.degree Block.get
  simp only [bind_assoc, pure_bind]
  congr 1 with a : 1
  congr 1 with b : 1
  congr 2
  funext x
  exact congrArg (· >>= fun _ => pure (x.2 + 1)) (relaxWord_eq pq ins dec hins hdec T A u du x.2)

end UpdateOps

section Observed

variable
  (hex : extract.map (fun a => a.bind fun p => BinaryHeap.Memory.entry n p.1 p.2) =
    pq .extractMin)
  (T : Block) (A : AdjacencyList.Memory.Layout)
include hins hdec hex

/-- Checked observation transports one complete word-level extraction and scan. -/
theorem loopStepWord_eq (x : Unit × ℕ) :
    loopStepWord extract ins dec T A n x =
      loopStep (K := K) (V := V) (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) x := by
  let M : Methods (spec n K V) (Memory.spec w) :=
    Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
  change _ = loopStep M x
  have hstep : loopStep M x =
      Bind.bind (α := Option (Fin n × ℕ)) (pq .extractMin) (fun
        | none => pure 0
        | some (u, du) => do scanView M u du; pure (x.2 - 1)) := by
    unfold loopStep
    congr 1 with e : 1
    change Option (Fin n × ℕ) at e
    cases e <;> rfl
  rw [hstep]
  unfold loopStepWord
  rw [← hex, ← PFunctor.FreeM.bind_pure_comp]
  simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind, Function.comp_apply]
  congr 1 with (_ | ⟨u, du⟩) : 1
  · rfl
  · dsimp only [Option.bind_some]
    unfold BinaryHeap.Memory.entry
    by_cases hu : u < n
    · simp only [ite_eq_left hu, dite_eq_left hu]
      rw [scanWord_eq pq ins dec hins hdec (K := K) (V := V) T A ⟨u, hu⟩ du, scanView_eq]
    · simp only [ite_eq_right hu, dite_eq_right hu]

/-- The word-level main loop is exactly the original linked main loop. -/
theorem loopWord_eq (k : ℕ) :
    loopWord extract ins dec T A n k =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (loop (K := K) (V := V) k) := by
  rw [← loopView_eq]
  unfold loopWord loopView
  rw [funext (loopStepWord_eq pq extract ins dec hins hdec hex T A)]

/-- The word-level client retains the complete linked source. -/
theorem clientWord_eq (src : Fin n) :
    clientWord extract ins dec T A n src =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (dijkstra (K := K) (V := V) src) := by
  rw [← clientView_eq]
  unfold clientWord clientView
  simp only [pure_bind]
  rw [hins src 0, loopWord_eq pq extract ins dec hins hdec hex T A n, ← loopView_eq]
  rfl

end Observed

section Erased

variable
  (hex : extract = (pq .extractMin).map (Option.map fun p => (p.1.val, p.2)))
  (T : Block) (A : AdjacencyList.Memory.Layout)
include hins hdec hex

/-- Exact erasure of the original typed extraction transports the complete word-level round.
The checked runtime handle branch succeeds on every typed source reply; no decoder is assumed. -/
theorem loopStepWord_eq_of_erasure (x : Unit × ℕ) :
    loopStepWord extract ins dec T A n x =
      loopStep (K := K) (V := V) (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) x :=
  loopStepWord_eq pq extract ins dec hins hdec (erasure_implies_entry hex) T A x

omit hins hdec hex in
private theorem link_boundedRound (M : Methods (spec n K V) (Memory.spec w)) (a : ℕ) :
    link M (boundedRound a) =
      Bind.bind (α := Option (Fin n × ℕ)) (M (.inl .extractMin)) (fun
        | none => pure 0
        | some (u, du) => Bind.bind (α := Fin n × ℕ) (M (.inr (.inr (.edge u 0)))) fun e =>
          if du < e.2 then link M (scan u du) >>= fun _ => pure (a - 1) else pure (a - 1)) := by
  change (boundedRound (K := K) (V := V) a).liftM M = _
  unfold boundedRound
  refine (PFunctor.FreeM.liftM_bind M (queue .extractMin) _).trans <| congrArg₂ Bind.bind
    (PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _) (funext fun
      | none => rfl
      | some (u, du) => ?_)
  refine (PFunctor.FreeM.liftM_bind M (edge u 0) _).trans <| congrArg₂ Bind.bind
    (PFunctor.FreeM.liftM_lift (P := (spec n K V).signature) M _) (funext fun e => ?_)
  split_ifs
  · exact PFunctor.FreeM.liftM_bind M (scan u du) _
  · rfl

/-- The word-level round of the bounded search is the linked abstract round. -/
theorem boundedStepWord_eq (a : ℕ) :
    boundedStepWord extract ins dec T A n ((), a) =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (boundedRound (K := K) (V := V) a) := by
  let M : Methods (spec n K V) (Memory.spec w) :=
    Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
  change _ = (boundedRound (K := K) (V := V) a).liftM M
  have hround : (boundedRound (K := K) (V := V) a).liftM M =
      Bind.bind (α := Option (Fin n × ℕ)) (pq .extractMin) (fun
        | none => pure 0
        | some (u, du) => AdjacencyList.Memory.edge A u 0 >>= fun e =>
          if du < e.2 then link M (scan u du) >>= fun _ => pure (a - 1) else pure (a - 1)) :=
    link_boundedRound M a
  rw [hround, ← erasure_implies_entry hex, ← PFunctor.FreeM.bind_pure_comp]
  unfold boundedStepWord
  simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind, Function.comp_apply]
  congr 1 with (_ | ⟨u, du⟩) : 1
  · rfl
  · dsimp only [Option.bind_some]
    unfold BinaryHeap.Memory.entry
    by_cases hu : u < n
    · simp only [ite_eq_left hu, dite_eq_left hu]
      rw [← scanWord_eq pq ins dec hins hdec (K := K) (V := V) T A ⟨u, hu⟩ du]
      unfold boundWord AdjacencyList.Memory.edge Block.get
      simp only [bind_assoc, pure_bind, Nat.add_zero]
      congr 1 with x : 1
      congr 1 with t : 1
      congr 1 with c : 1
      by_cases ht : t < n <;> simp only [ht, ↓reduceIte, ↓reduceDIte, pure_bind]
    · simp only [ite_eq_right hu, dite_eq_right hu]

omit hins hdec hex in
/-- What follows a round only matters after `0` and after one round less. -/
private theorem boundedRound_bind_congr {α : Type} (M : Methods (spec n K V) (Memory.spec w))
    {a : ℕ} {f g : ℕ → Memory.Prog α} (h₀ : f 0 = g 0) (h₁ : f (a - 1) = g (a - 1)) :
    link M (boundedRound a) >>= f = link M (boundedRound a) >>= g := by
  rw [link_boundedRound]
  refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
  refine congrArg (Bind.bind _) (funext fun e => ?_)
  rcases e with _ | ⟨u, du⟩
  · exact h₀
  · refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
    refine congrArg (Bind.bind _) (funext fun e => ?_)
    split_ifs
    · refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
      exact congrArg (Bind.bind _) (funext fun _ => h₁)
    · exact h₁

/-- The word-level loop of the bounded search is the linked abstract loop. -/
theorem boundedLoopWord_eq (k : ℕ) :
    boundedLoopWord extract ins dec T A n k =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (boundedLoop (K := K) (V := V) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let M : Methods (spec n K V) (Memory.spec w) :=
      Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
    rw [boundedLoop_eq_round k.succ_ne_zero]
    refine Eq.trans ?_ (PFunctor.FreeM.liftM_bind M (boundedRound (k + 1)) boundedLoop).symm
    unfold boundedLoopWord
    rw [WordRAM.Realization.boundedWhile, ite_eq_left k.succ_ne_zero, bind_assoc,
      boundedStepWord_eq pq extract ins dec hins hdec hex (K := K) (V := V) T A]
    refine boundedRound_bind_congr M ?_ ?_
    · rw [WordRAM.Realization.boundedWhile_of_not (fun (_ : Unit) (a : ℕ) => a ≠ 0) _ () k 0
        (by simp)]
      rfl
    · exact ih

/-- The word-level search is the linked abstract search from one vertex at distance `0`. -/
theorem boundedSearchWord_eq (src : Fin n) :
    boundedSearchWord extract ins dec T A n src =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (boundedDijkstra (K := K) (V := V) [(src, 0)]) := by
  let M : Methods (spec n K V) (Memory.spec w) :=
    Methods.prod pq (Methods.prod (Dictionary.Memory.ops T) (AdjacencyList.Memory.ops A))
  refine Eq.trans ?_ (PFunctor.FreeM.liftM_bind M (seed [(src, 0)]) (fun _ => boundedLoop n)).symm
  unfold boundedSearchWord
  rw [relaxTarget_eq_seed pq ins dec hins hdec (K := K) (V := V) T A src 0 0,
    boundedLoopWord_eq pq extract ins dec hins hdec hex (K := K) (V := V) T A n]
  rfl

/-- Exact typed-result erasure preserves the full early-exit loop and its query history. -/
theorem loopWord_eq_of_erasure (k : ℕ) :
    loopWord extract ins dec T A n k =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (loop (K := K) (V := V) k) :=
  loopWord_eq pq extract ins dec hins hdec (erasure_implies_entry hex) T A k

/-- The complete initialized source client is unchanged by erasing typed extraction results. -/
theorem clientWord_eq_of_erasure (src : Fin n) :
    clientWord extract ins dec T A n src =
      link (Methods.prod pq (Methods.prod (Dictionary.Memory.ops T)
        (AdjacencyList.Memory.ops A))) (dijkstra (K := K) (V := V) src) :=
  clientWord_eq pq extract ins dec hins hdec (erasure_implies_entry hex) T A src

end Erased

end Transport

/-- Read the graph header, allocate the original distance table and supplied queue,
then run Dijkstra. -/
def runWord {ε : Type} (alloc : ℕ → Memory.Prog ε)
    (extract : ε → Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : ε → ℕ → ℕ → Memory.Prog Unit) : Memory.Prog Unit := do
  let n ← read 1
  let src ← read 2
  let m ← read (n + 3)
  let T ← allocBlockDirty n
  let e ← alloc n
  if src < n then
    clientWord (extract e) (ins e) (dec e) T (Memory.inputGraph n m) n src

/-- The canonical binary-heap allocator and observed source methods recover the exact
original run. -/
theorem runWord_eq_binary
    (extract : (Σ n, BinaryHeap.Memory.Layout n) → Memory.Prog (Option (ℕ × ℕ)))
    (ins dec : (Σ n, BinaryHeap.Memory.Layout n) → ℕ → ℕ → Memory.Prog Unit)
    (hins : ∀ n (H : BinaryHeap.Memory.Layout n) (v : Fin n) d,
      ins ⟨n, H⟩ v d = BinaryHeap.Memory.insert H v d)
    (hdec : ∀ n (H : BinaryHeap.Memory.Layout n) (v : Fin n) d,
      dec ⟨n, H⟩ v d = BinaryHeap.Memory.decreaseKey H v d)
    (hex : ∀ n (H : BinaryHeap.Memory.Layout n),
      (extract ⟨n, H⟩).map (fun a => a.bind fun p => BinaryHeap.Memory.entry n p.1 p.2) =
        BinaryHeap.Memory.extractMin H) :
    runWord (fun n => do
      let H ← BinaryHeap.Memory.allocLayout n
      pure (⟨n, H⟩ : Σ n, BinaryHeap.Memory.Layout n)) extract ins dec = Memory.run := by
  unfold runWord Memory.run
  simp only [bind_assoc, pure_bind]
  congr 1 with n : 1
  congr 1 with src : 1
  congr 1 with m : 1
  congr 1 with T : 1
  congr 1 with H : 1
  by_cases hs : src < n
  · simp only [ite_eq_left hs, dite_eq_left hs]
    exact clientWord_eq (BinaryHeap.Memory.ops H) (extract ⟨n, H⟩)
      (ins ⟨n, H⟩) (dec ⟨n, H⟩) (hins n H) (hdec n H) (hex n H)
      T (Memory.inputGraph n m) ⟨src, hs⟩
  · simp only [ite_eq_right hs, dite_eq_right hs]

end Cslib.Algorithms.Lean.Dijkstra.Native
