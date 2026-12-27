/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Dijkstra.Native.Domain
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Algorithms.WordRAM.Dijkstra.ListEncode
import CslibFrontier.Computability.WordRAM.Realization.LoopCongr
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# Shared native `IndexedMinPQ` realization kernel for Dijkstra's algorithm

Both the binary-heap and Fibonacci-heap native Dijkstra endpoints execute the exact same word-level
relaxation (`relaxTarget`, `relaxWord`), out-edge scan (`scanWord`), early-exit main loop
(`loopWord`), and header/allocation entry (`runWord`) from `Dijkstra.Native.Word`. They differ
only in the priority queue's runtime register layout, framed memory refinement, dirty allocator,
and uniform `Realizes` certificates for `insert`, `decreaseKey` and erased `extractMin`.

`NativeMethods` packages a priority queue's explicit register layout encoding
`handleWords : Handle ↪ (Fin width → ℕ)`, framed refinement `framed`, and method certificates,
without hidden `WordEncoding` defaults or fixed-width specialization. Its per-stage argument
bundles (`UpdateArgs`, `TargetData`, `RelaxData`, `ScanData`, `StepData`) are named structures
encoded with `word_enc_structure`. `NativeAllocator` extends `NativeMethods` with a dirty
reservation primitive in the graph input's zero tail to yield `realizes_runWord`.

## Main definitions

* `UpdateArgs`, `updateArgsWords`: vertex and key words passed to `insert` and `decreaseKey`.
* `TargetData`, `targetDataWords`: table, target vertex, source distance and weight for one
  relaxation.
* `RelaxData`, `relaxDataWords`: graph/table context and edge coordinates for `relaxWord`.
* `ScanData`, `scanDataWords`: graph/table context and source vertex/distance for `scanWord`.
* `StepData`, `stepDataWords`: graph/table context and remaining round count for `loopWord`; for
  `boundedSearchWord` the last field holds the start vertex instead.
* `NativeMethods`: heap-parametric native `IndexedMinPQ` method bundle and certificates.
* `NativeMethods.dijkstraFramed`: composite framed refinement pairing the heap with the distance
  table and input adjacency arrays.
* `NativeAllocator`: dirty-allocation bundle for `runWord` on `ListInstance.encode`.

## Main results

* `NativeMethods.target_realizes`: uniform native realization of `relaxTarget`.
* `NativeMethods.relax_realizes`: uniform native realization of `relaxWord`.
* `NativeMethods.scan_realizes`: uniform native realization of `scanWord`.
* `NativeMethods.loop_realizes`: uniform native realization of `loopWord`.
* `NativeMethods.boundedLoop_realizes`, `NativeMethods.boundedSearch_realizes`: the same for the
  bounded search, on a graph anywhere in memory.
* `NativeAllocator.realizes_runWord`: uniform native realization of `runWord`.
-/

public section

namespace Cslib.Algorithms.Lean.Dijkstra.Native

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Memory Cslib.DataStructure.PriorityQueue
open Cslib.Algorithms.Dijkstra (ListInstance)

/-! ### `word_enc_structure` argument records -/

/-- Vertex handle word and tentative distance key passed to `insert` or `decreaseKey`. -/
structure UpdateArgs where
  /-- Target vertex index. -/
  vertex : ℕ
  /-- Tentative distance key. -/
  key : ℕ

/-- Faithful two-word encoding of `UpdateArgs`. -/
word_enc_structure updateArgsWords : UpdateArgs where
  vertex : wordWords,
  key : wordWords

/-- Distance table, target vertex, source distance and edge weight for `relaxTarget`. -/
structure TargetData where
  /-- Direct-address tentative-distance table. -/
  table : Block
  /-- Target vertex index. -/
  vertex : ℕ
  /-- Distance of the current source vertex. -/
  dist : ℕ
  /-- Edge weight. -/
  weight : ℕ

/-- Faithful five-word encoding of `TargetData`. -/
word_enc_structure targetDataWords : TargetData where
  table : blockWords,
  vertex : wordWords,
  dist : wordWords,
  weight : wordWords

/-- Table, graph and edge coordinates for `relaxWord`. -/
structure RelaxData where
  /-- Direct-address tentative-distance table. -/
  table : Block
  /-- Vertex count of the graph. -/
  n : ℕ
  /-- Offsets of the adjacency lists. -/
  offsets : Block
  /-- Edges of the adjacency lists. -/
  edges : Block
  /-- Source vertex index. -/
  vertex : ℕ
  /-- Distance of `vertex`. -/
  dist : ℕ
  /-- Outgoing edge offset index from `vertex`. -/
  edge : ℕ

/-- Faithful ten-word encoding of `RelaxData`. -/
word_enc_structure relaxDataWords : RelaxData where
  table : blockWords,
  n : wordWords,
  offsets : blockWords,
  edges : blockWords,
  vertex : wordWords,
  dist : wordWords,
  edge : wordWords

/-- Table, graph and extracted vertex/distance for `scanWord`. -/
structure ScanData where
  /-- Direct-address tentative-distance table. -/
  table : Block
  /-- Vertex count of the graph. -/
  n : ℕ
  /-- Offsets of the adjacency lists. -/
  offsets : Block
  /-- Edges of the adjacency lists. -/
  edges : Block
  /-- Extracted vertex index. -/
  vertex : ℕ
  /-- Extracted vertex distance. -/
  dist : ℕ

/-- Faithful nine-word encoding of `ScanData`. -/
word_enc_structure scanDataWords : ScanData where
  table : blockWords,
  n : wordWords,
  offsets : blockWords,
  edges : blockWords,
  vertex : wordWords,
  dist : wordWords

/-- Table, graph and remaining round budget for `loopWord`. -/
structure StepData where
  /-- Direct-address tentative-distance table. -/
  table : Block
  /-- Vertex count of the graph. -/
  n : ℕ
  /-- Offsets of the adjacency lists. -/
  offsets : Block
  /-- Edges of the adjacency lists. -/
  edges : Block
  /-- Remaining extraction rounds. -/
  rounds : ℕ

/-- Faithful eight-word encoding of `StepData`. -/
word_enc_structure stepDataWords : StepData where
  table : blockWords,
  n : wordWords,
  offsets : blockWords,
  edges : blockWords,
  rounds : wordWords

private structure HeaderData where
  n : ℕ
  src : ℕ
  offsets : Block
  edges : Block
  table : Block

private word_enc_structure headerDataWords : HeaderData where
  n : wordWords,
  src : wordWords,
  offsets : blockWords,
  edges : blockWords,
  table : blockWords

/-! ### Left-handle polymorphic realization combinators -/

section Combinators

private abbrev RealizesRight {ε α β : Type} {k m l : ℕ}
    (env : ε ↪ (Fin k → ℕ)) (p : ε × α → Memory.Prog β)
    (input : α ↪ (Fin m → ℕ)) (output : β ↪ (Fin l → ℕ))
    (safe : ℕ → ε × α → Memory.State → Prop) : Prop :=
  Realizes .exact p (appendWords env input) output safe (fun _ _ => 0)

private theorem unit_realizes : Realizes .exact (fun _ : Unit => (pure () : Memory.Prog Unit))
    (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := Unit))
    (fun _ _ _ => True) (fun _ _ => 0) := by realize

private theorem zero_realizes : Realizes .exact (fun _ : Unit => (pure 0 : Memory.Prog ℕ))
    (WordEncoding.encode (α := Unit)) wordWords (fun _ _ _ => True) (fun _ _ => 0) := by realize

private theorem addOne_realizes : Realizes .exact (fun x : ℕ => (pure (x + 1) : Memory.Prog ℕ))
    wordWords wordWords (fun w x _ => Fits w (x + 1)) (fun _ _ => 0) := by realize; exact h

private theorem subOne_realizes : Realizes .exact (fun x : ℕ => (pure (x - 1) : Memory.Prog ℕ))
    wordWords wordWords (fun _ x _ => 1 ≤ x) (fun _ _ => 0) := by realize; exact h

private theorem pairZero_realizes :
    Realizes .exact (fun x : ℕ => (pure (0, x) : Memory.Prog (ℕ × ℕ)))
      wordWords (WordEncoding.encode (α := ℕ × ℕ)) (fun _ _ _ => True) (fun _ _ => 0) := by realize

private theorem writeSumSucc_realizes :
    Realizes .exact (fun p : (ℕ × ℕ) × ℕ => write (p.1.1 + p.1.2) (p.2 + 1))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w p _ => Fits w (p.1.1 + p.1.2) ∧ Fits w (p.2 + 1)) (fun _ _ => 0) := by
  realize; all_goals first | exact h.1 | exact h.2

variable {ε α β γ : Type} {k m m' l n : ℕ} (env : ε ↪ (Fin k → ℕ))

private theorem liftRight {p : α → Memory.Prog β} {input : α ↪ (Fin m → ℕ)}
    {output : β ↪ (Fin l → ℕ)} {safe : ℕ → α → Memory.State → Prop}
    (hp : Realizes .exact p input output safe (fun _ _ => 0)) :
    RealizesRight env (fun d => p d.2) input output (fun w d s => safe w d.2 s) :=
  hp.reindex Prod.snd (appendWords env input) (Fin.natAdd k)
    (fun d i => (appendWords_natAdd env input d i).symm)

private theorem reindexRight (input : α ↪ (Fin m → ℕ))
    {q : ε × γ → Memory.Prog β} {argWords : γ ↪ (Fin m' → ℕ)}
    {output : β ↪ (Fin l → ℕ)} {safe : ℕ → ε × γ → Memory.State → Prop}
    (hq : RealizesRight env q argWords output safe)
    (f : α → γ) (ix : Fin m' → Fin m)
    (hw : ∀ a i, argWords (f a) i = input a (ix i) := by intro _ i; fin_cases i <;> rfl) :
    RealizesRight env (fun d => q (d.1, f d.2)) input output
      (fun w d s => safe w (d.1, f d.2) s) :=
  hq.reindex (fun d => (d.1, f d.2)) (appendWords env input)
    (Fin.addCases (Fin.castAdd m) (fun i => Fin.natAdd k (ix i)))
    (fun d => Fin.addCases
      (fun _ => by simp only [Fin.addCases_left, appendWords_castAdd])
      (fun i => by simp only [Fin.addCases_right, appendWords_natAdd, hw d.2 i]))

private theorem liftReindexRight (input : α ↪ (Fin m → ℕ))
    {p : γ → Memory.Prog β} {argWords : γ ↪ (Fin m' → ℕ)}
    {output : β ↪ (Fin l → ℕ)} {safe : ℕ → γ → Memory.State → Prop}
    (hp : Realizes .exact p argWords output safe (fun _ _ => 0))
    (f : α → γ) (ix : Fin m' → Fin m)
    (hw : ∀ a i, argWords (f a) i = input a (ix i) := by intro _ i; fin_cases i <;> rfl) :
    RealizesRight env (fun d => p (f d.2)) input output (fun w d s => safe w (f d.2) s) :=
  reindexRight env input (liftRight env hp) f ix hw

private theorem constRight (input : α ↪ (Fin m → ℕ)) {output : β ↪ (Fin l → ℕ)} {c : β}
    (hc : Realizes .exact (fun _ : Unit => (pure c : Memory.Prog β))
      (WordEncoding.encode (α := Unit)) output (fun _ _ _ => True) (fun _ _ => 0)) :
    RealizesRight env (fun _ => pure c) input output (fun _ _ _ => True) :=
  hc.reindex (fun _ => ()) (appendWords env input) Fin.elim0 (fun _ i => i.elim0)

private def assocIx (k m l : ℕ) : Fin (k + (m + l)) → Fin ((k + m) + l) :=
  Fin.addCases (fun i => Fin.castAdd l (Fin.castAdd m i))
    (Fin.addCases (fun j => Fin.castAdd l (Fin.natAdd k j)) (Fin.natAdd (k + m)))

private theorem assocIx_spec (input : α ↪ (Fin m → ℕ)) (answer : β ↪ (Fin l → ℕ))
    (x : (ε × α) × β) (idx : Fin (k + (m + l))) :
    appendWords env (appendWords input answer) (x.1.1, (x.1.2, x.2)) idx =
      appendWords (appendWords env input) answer x (assocIx k m l idx) := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)) idx <;>
    simp only [assocIx, Fin.addCases_right, Fin.addCases_left, appendWords_natAdd,
      appendWords_castAdd]

private theorem bindRight {p : ε × α → Memory.Prog β} {q : ε × (α × β) → Memory.Prog γ}
    {input : α ↪ (Fin m → ℕ)} {answer : β ↪ (Fin l → ℕ)} {output : γ ↪ (Fin n → ℕ)}
    {safeP : ℕ → ε × α → Memory.State → Prop} {safeQ : ℕ → ε × (α × β) → Memory.State → Prop}
    (hp : RealizesRight env p input answer safeP)
    (hq : RealizesRight env q (appendWords input answer) output safeQ) :
    RealizesRight env (fun d => (p d).bind fun b => q (d.1, (d.2, b))) input output
      (fun w d s => safeP w d s ∧
        safeQ w (d.1, (d.2, (Memory.spec 0).clientResult s (p d)))
          ((Memory.spec 0).clientState s (p d))) :=
  hp.bind₀ (hq.reindex (fun x : (ε × α) × β => (x.1.1, (x.1.2, x.2)))
    (appendWords (appendWords env input) answer) (assocIx k m l) (assocIx_spec env input answer))

private theorem seqRight {p : ε × α → Memory.Prog Unit} {q : ε × α → Memory.Prog β}
    {input : α ↪ (Fin m → ℕ)} {output : β ↪ (Fin l → ℕ)}
    {safeP safeQ : ℕ → ε × α → Memory.State → Prop}
    (hp : RealizesRight env p input (WordEncoding.encode (α := Unit)) safeP)
    (hq : RealizesRight env q input output safeQ) :
    RealizesRight env (fun d => (p d).bind fun _ => q d) input output
      (fun w d s => safeP w d s ∧ safeQ w d ((Memory.spec 0).clientState s (p d))) :=
  bindRight env hp (reindexRight env (appendWords input (WordEncoding.encode (α := Unit))) hq
    Prod.fst (Fin.castAdd 0)
    (fun a i => (appendWords_castAdd input (WordEncoding.encode (α := Unit)) a i).symm))

private theorem branchRight {input : α ↪ (Fin m → ℕ)} {output : β ↪ (Fin l → ℕ)} (c : Cond m)
    {pos neg : ε × α → Memory.Prog β} {safePos safeNeg : ℕ → ε × α → Memory.State → Prop}
    (hp : RealizesRight env pos input output safePos)
    (hn : RealizesRight env neg input output safeNeg) :
    RealizesRight env (fun d => if test c (input d.2) then pos d else neg d) input output
      (fun w d s => if test c (input d.2) then safePos w d s else safeNeg w d s) := by
  have hc (d : ε × α) :
      test (c.rename (Fin.natAdd k)) (appendWords env input d) ↔ test c (input d.2) :=
    test_rename c (Fin.natAdd k) ⟨appendWords env input d, fun _ => 0⟩ (input d.2)
      (funext (appendWords_natAdd env input d))
  refine ((Realizes.branch₀ (c.rename (Fin.natAdd k)) hp hn).congr
    fun d => if_ctx_congr (hc d) (fun _ => rfl) (fun _ => rfl)).consequence
    (fun _ d _ _ _ h => by simpa only [hc d] using h) (fun _ _ => le_rfl)

private theorem whileInitRight {input : α ↪ (Fin m → ℕ)} {init : α → Memory.Prog (ℕ × ℕ)}
    {safeInit : ℕ → α → Memory.State → Prop}
    (hinit : Realizes .exact init input (WordEncoding.encode (α := ℕ × ℕ))
      safeInit (fun _ _ => 0))
    (i j : Fin ((m + 1) + 1)) (cutoff : (α × ℕ) × ℕ → ℕ)
    {body : ε × ((α × ℕ) × ℕ) → Memory.Prog ℕ}
    {safe : ℕ → ε × ((α × ℕ) × ℕ) → Memory.State → Prop}
    (hb : RealizesRight env body
      (appendWords (appendWords input wordWords) wordWords) wordWords safe)
    (hq : ∀ x s, 1 ≤ memoryCost (body x) s) :
    let enc := appendWords (appendWords input wordWords) wordWords
    let guard : ε × (α × ℕ) → ℕ → Prop := fun p a => enc (p.2, a) i < enc (p.2, a) j
    let body' : (ε × (α × ℕ)) × ℕ → Memory.Prog ℕ := fun x => body (x.1.1, (x.1.2, x.2))
    RealizesRight env
      (fun d => (init d.2).bind fun r =>
        (boundedWhile guard body' (d.1, (d.2, r.1)) (cutoff ((d.2, r.1), r.2)) r.2).bind
          fun _ => pure ())
      input (WordEncoding.encode (α := Unit))
      (fun w d s => safeInit w d.2 s ∧
        let r := (Memory.spec 0).clientResult s (init d.2)
        whileSafe guard body' (fun w x s => safe w (x.1.1, (x.1.2, x.2)) s)
          w (d.1, (d.2, r.1)) (cutoff ((d.2, r.1), r.2)) r.2
          ((Memory.spec 0).clientState s (init d.2))) := by
  let enc1 := appendWords input wordWords
  let mapIdx : Fin ((m + 1) + 1) → Fin ((k + (m + 1)) + 1) :=
    Fin.addCases (fun r => Fin.castAdd 1 (Fin.natAdd k r)) (Fin.natAdd (k + (m + 1)))
  have hmap (p : ε × (α × ℕ)) (a : ℕ) : ∀ u,
      appendWords (appendWords env enc1) wordWords (p, a) (mapIdx u) =
        appendWords enc1 wordWords (p.2, a) u :=
    Fin.addCases
      (fun _ => by simp only [mapIdx, Fin.addCases_left, appendWords_castAdd, appendWords_natAdd])
      (fun _ => by simp only [mapIdx, Fin.addCases_right, appendWords_natAdd])
  let cond : Cond ((k + (m + 1)) + 1) := .lt (mapIdx i) (mapIdx j)
  have hcond (p : ε × (α × ℕ)) (a : ℕ) :
      test cond (appendWords (appendWords env enc1) wordWords (p, a)) ↔
        appendWords enc1 wordWords (p.2, a) i < appendWords enc1 wordWords (p.2, a) j := by
    simp only [test, Cond.Holds, cond, hmap]
  have hL := Realizes.while₀ (appendWords env enc1) wordWords cond
    (fun x : (ε × (α × ℕ)) × ℕ => cutoff (x.1.2, x.2))
    (hb.reindex (fun x : (ε × (α × ℕ)) × ℕ => (x.1.1, (x.1.2, x.2)))
      (appendWords (appendWords env enc1) wordWords) (assocIx k (m + 1) 1)
      (assocIx_spec env enc1 wordWords))
    (fun x s => hq (x.1.1, (x.1.2, x.2)) s)
  let encProd := appendWords (appendWords env input) (appendWords wordWords wordWords)
  have hL' := hL.reindex (fun d : (ε × α) × (ℕ × ℕ) => ((d.1.1, (d.1.2, d.2.1)), d.2.2)) encProd
    (Fin.addCases
      (Fin.addCases (fun r => Fin.castAdd 2 (Fin.castAdd m r))
        (Fin.addCases (fun r => Fin.castAdd 2 (Fin.natAdd k r))
          (fun r => Fin.natAdd (k + m) (Fin.castAdd 1 r))))
      (fun r => Fin.natAdd (k + m) (Fin.natAdd 1 r)))
    (fun d idx => by
      refine Fin.addCases (Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (fun _ => ?_)))
        (fun _ => ?_) idx <;>
        simp only [encProd, enc1, Fin.addCases_left, Fin.addCases_right,
          appendWords_castAdd, appendWords_natAdd])
  have hAll := (liftRight env hinit).bind₀ (hL'.bind₀
    (unit_realizes.reindex (fun _ => ()) (appendWords encProd wordWords)
      Fin.elim0 (fun _ idx => idx.elim0)))
  refine (hAll.congr fun d => ?_).consequence (fun _ d _ _ _ h => ?_) (fun _ _ => le_rfl)
  · exact congrArg ((init d.2).bind ·) (funext fun r =>
      congrArg (fun p => p.bind fun _ => pure ())
        (boundedWhile_congr _ _ (hcond (d.1, (d.2, r.1))) (fun _ => rfl)
          (cutoff ((d.2, r.1), r.2)) r.2))
  · exact ⟨h.1, whileSafe_imp _ _ (fun a => (hcond (d.1, (d.2, _)) a).symm)
      (fun _ => rfl) (fun _ _ _ hs => hs) h.2, trivial⟩

private theorem whileSafe_reparam {δ δ' σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    {guard' : δ' → σ → Prop} [∀ d a, Decidable (guard' d a)]
    {body : δ × σ → Memory.Prog σ} {body' : δ' × σ → Memory.Prog σ}
    {safe' : ℕ → δ' × σ → Memory.State → Prop} {w n : ℕ} {d : δ} {d' : δ'} {a : σ}
    {s : Memory.State} (hguard : ∀ a, guard d a ↔ guard' d' a)
    (hbody : ∀ a, body (d, a) = body' (d', a))
    (h : whileSafe guard body (fun w x s => safe' w (d', x.2) s) w d n a s) :
    whileSafe guard' body' safe' w d' n a s :=
  whileSafe_imp guard guard' hguard hbody (fun _ _ _ hs => hs) h

end Combinators

/-! ### `NativeMethods`: shared realization of `relaxTarget`, `relaxWord`, `scanWord`, `loopWord` -/

/-- A uniform native `IndexedMinPQ` method family over `Memory.Prog` for Dijkstra's algorithm,
parameterized by an explicit register layout encoding `handleWords`, static validity `Valid`, a
framed memory refinement `framed`, and zero-local-work `Realizes` certificates for `insert`,
`decreaseKey`, and handle-erased `extractMin`. -/
structure NativeMethods where
  /-- Runtime heap handle carried in registers across the client. -/
  Handle : Type
  /-- Number of register words encoding a runtime heap handle. -/
  width : ℕ
  /-- Explicit faithful register encoding of a runtime heap handle. -/
  handleWords : Handle ↪ (Fin width → ℕ)
  /-- Static handle validity predicate at word width `w`, capacity `n`, and key bound `K`. -/
  Valid : ℕ → ℕ → ℕ → Handle → Prop
  /-- Framed refinement of `indexedMinPQSpec n K` over `Memory.spec w`. -/
  framed : ∀ {w n K : ℕ} {e : Handle}, Valid w n K e →
    Memory.Framed (indexedMinPQSpec n K) w
  /-- Word-argument `insert` program. -/
  insert : Handle → ℕ → ℕ → Memory.Prog Unit
  /-- Word-argument `decreaseKey` program. -/
  decreaseKey : Handle → ℕ → ℕ → Memory.Prog Unit
  /-- Erased `extractMin` program returning `Option (ℕ × ℕ)`. -/
  extractMin : Handle → Memory.Prog (Option (ℕ × ℕ))
  /-- Typed `insert` agrees with the framed refinement's `.insert` method. -/
  insert_eq : ∀ {w n K : ℕ} {e : Handle} (hV : Valid w n K e) (v : Fin n) (k : ℕ),
    insert e v.val k = (framed hV).methods (.insert v k)
  /-- Typed `decreaseKey` agrees with the framed refinement's `.decreaseKey` method. -/
  decreaseKey_eq : ∀ {w n K : ℕ} {e : Handle} (hV : Valid w n K e) (v : Fin n) (k : ℕ),
    decreaseKey e v.val k = (framed hV).methods (.decreaseKey v k)
  /-- Erased `extractMin` agrees with handle-proof erasure of the framed `.extractMin` method. -/
  extractMin_eq : ∀ {w n K : ℕ} {e : Handle} (hV : Valid w n K e),
    extractMin e = ((framed hV).methods .extractMin).map (Option.map fun p => (p.1.val, p.2))
  /-- Every `extractMin` call charges at least one memory unit, paying main-loop control. -/
  extractMin_query : ∀ (e : Handle) (s : Memory.State), 1 ≤ memoryCost (extractMin e) s
  /-- Uniform native realization of `insert`. -/
  realizes_insert : Realizes .exact
    (fun d : Handle × UpdateArgs => insert d.1 d.2.vertex d.2.key)
    (appendWords handleWords updateArgsWords) (WordEncoding.encode (α := Unit))
    (fun w d s => ∃ (n : ℕ) (hv : d.2.vertex < n) (K : ℕ) (hV : Valid w n K d.1),
      (framed hV).inv s ∧
        IndexedMinPQ.valid K ((framed hV).abs s) (.insert ⟨d.2.vertex, hv⟩ d.2.key))
    (fun _ _ => 0)
  /-- Uniform native realization of `decreaseKey`. -/
  realizes_decreaseKey : Realizes .exact
    (fun d : Handle × UpdateArgs => decreaseKey d.1 d.2.vertex d.2.key)
    (appendWords handleWords updateArgsWords) (WordEncoding.encode (α := Unit))
    (fun w d s => ∃ (n : ℕ) (hv : d.2.vertex < n) (K : ℕ) (hV : Valid w n K d.1),
      (framed hV).inv s ∧
        IndexedMinPQ.valid K ((framed hV).abs s) (.decreaseKey ⟨d.2.vertex, hv⟩ d.2.key))
    (fun _ _ => 0)
  /-- Uniform native realization of erased `extractMin`. -/
  realizes_extractMin : Realizes .exact extractMin
    handleWords (WordEncoding.encode (α := Option (ℕ × ℕ)))
    (fun w e s => ∃ (n K : ℕ) (hV : Valid w n K e), (framed hV).inv s)
    (fun _ _ => 0)

namespace NativeMethods

variable (M : NativeMethods)

/-- Composite framed refinement of `Dijkstra.spec` pairing `M.framed hV` with the direct-address
distance table `T` and immutable adjacency arrays `A`. -/
@[expose] def dijkstraFramed {w n K V : ℕ} {e : M.Handle} (hV : M.Valid w n K e) {T : Block}
    (hT : Dictionary.Memory.Valid T w n V) {A : AdjacencyList.Memory.Layout}
    (hA : A.Valid n) (adj : AdjacencyList.State n) :
    Memory.Framed (spec n K V) w :=
  (M.framed hV).prod
    ((Dictionary.Memory.framed (n_max := n) hT).prod
      (AdjacencyList.Memory.framed adj hA))

/-- Entry domain for `relaxTarget` over `M`. -/
@[expose] def targetSafe (w : ℕ) (d : M.Handle × TargetData) (s : Memory.State) : Prop :=
  ∃ (n : ℕ) (hv : d.2.vertex < n) (K : ℕ) (hV : M.Valid w n K d.1),
    (M.framed hV).inv s ∧
      Fits w (s.frontier + (M.framed hV).room s) ∧
      d.2.table.Allocated s ∧ d.2.table.length = n ∧
      Disjoint ((M.framed hV).footprint s) d.2.table.footprint ∧
      Fits w (d.2.dist + d.2.weight + 1) ∧
      match Dictionary.Memory.decode (s.mem (d.2.table.base + d.2.vertex)) with
      | none => IndexedMinPQ.valid K ((M.framed hV).abs s)
          (.insert ⟨d.2.vertex, hv⟩ (d.2.dist + d.2.weight))
      | some old => d.2.dist + d.2.weight < old →
          IndexedMinPQ.valid K ((M.framed hV).abs s)
            (.decreaseKey ⟨d.2.vertex, hv⟩ (d.2.dist + d.2.weight))

private theorem table_write_op {w n K v z : ℕ} {e : M.Handle} (hV : M.Valid w n K e)
    {T : Block} {s : Memory.State} (hi : (M.framed hV).inv s)
    (hroom : Fits w (s.frontier + (M.framed hV).room s))
    (hv : v < n) (hlen : T.length = n)
    (hd : Disjoint ((M.framed hV).footprint s) T.footprint)
    (mkOp : ∀ {m : ℕ}, Fin m → IndexedMinPQ.Op m)
    (hop : IndexedMinPQ.valid K ((M.framed hV).abs s) (mkOp ⟨v, hv⟩)) :
    ∃ (n' : ℕ) (hv' : v < n') (K' : ℕ) (hV' : M.Valid w n' K' e),
      (M.framed hV').inv ⟨Function.update s.mem (T.base + v) z, s.frontier⟩ ∧
        IndexedMinPQ.valid K'
          ((M.framed hV').abs ⟨Function.update s.mem (T.base + v) z, s.frontier⟩)
          (mkOp ⟨v, hv'⟩) := by
  have ha : T.base + v ∈ T.footprint := Block.mem_footprint.mpr (Block.owns_add (hlen ▸ hv))
  have he : ∀ a ∈ (M.framed hV).footprint s,
      Function.update s.mem (T.base + v) z a = s.mem a := fun a h =>
    Function.update_of_ne (fun hEq => Finset.disjoint_left.mp hd (hEq ▸ h) ha) _ _
  obtain ⟨hi', habs', -⟩ := (M.framed hV).congr
    (s' := ⟨Function.update s.mem (T.base + v) z, s.frontier⟩) hi he le_rfl hroom
  exact ⟨n, hv, K, hV, hi', habs'.symm ▸ hop⟩

private theorem targetReadSum_realizes : Realizes .exact
    (fun a : TargetData => do
      let x ← read (a.table.base + a.vertex)
      pure ((x, 0), a.dist + a.weight))
    targetDataWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
    (fun w a _ => Fits w (a.table.base + a.vertex) ∧ Fits w (a.dist + a.weight))
    (fun _ _ => 0) := by
  realize; all_goals first | exact h.1 | exact h.2

/-- Uniform native realization of `relaxTarget` for any `NativeMethods`. -/
theorem target_realizes : Realizes .exact
    (fun d : M.Handle × TargetData =>
      relaxTarget (M.insert d.1) (M.decreaseKey d.1)
        d.2.table d.2.vertex d.2.dist d.2.weight)
    (appendWords M.handleWords targetDataWords) (WordEncoding.encode (α := Unit))
    M.targetSafe (fun _ _ => 0) := by
  let enc8 := appendWords targetDataWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
  let enc9 := appendWords enc8 wordWords
  have hInsBranch := seqRight M.handleWords
    (liftReindexRight M.handleWords enc8 writeSumSucc_realizes
      (fun p => ((p.1.table.base, p.1.vertex), Prod.snd p.2)) ![0, 2, 7])
    (reindexRight M.handleWords enc8 M.realizes_insert
      (fun p => ⟨p.1.vertex, Prod.snd p.2⟩) ![2, 7])
  have hDecBranch := seqRight M.handleWords
    (liftReindexRight M.handleWords enc9 writeSumSucc_realizes
      (fun p => ((p.1.1.table.base, p.1.1.vertex), Prod.snd p.1.2)) ![0, 2, 7])
    (reindexRight M.handleWords enc9 M.realizes_decreaseKey
      (fun p => ⟨p.1.1.vertex, Prod.snd p.1.2⟩) ![2, 7])
  have hElseBranch := bindRight M.handleWords
    (liftReindexRight M.handleWords enc8 subOne_realizes
      (fun p : TargetData × ((ℕ × ℕ) × ℕ) => Prod.fst (Prod.fst p.2)) ![5])
    (branchRight M.handleWords (input := enc9) (.lt 7 8)
      hDecBranch (constRight M.handleWords enc9 unit_realizes))
  have hFull := bindRight M.handleWords (liftRight M.handleWords targetReadSum_realizes)
    (branchRight M.handleWords (input := enc8) (.eq 5 6) hInsBranch hElseBranch)
  refine (hFull.congr fun d => ?_).consequence ?_ (fun _ _ => le_rfl)
  · unfold relaxTarget
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
    congr 1 with x : 1
  · intro w d s _ hmem ⟨n, hv, K, hV, hi, hroom, hT, hlen, hd, hsum, hop⟩
    have hAddrFit : Fits w (d.2.table.base + d.2.vertex) :=
      hmem.fits_of_lt_frontier (hT.lt_frontier (hlen ▸ hv))
    refine ⟨⟨hAddrFit, hsum.of_le (by omega)⟩, ?_⟩
    change if s.mem (d.2.table.base + d.2.vertex) = 0 then _ else _
    split_ifs with hx0 hlt
    · refine ⟨⟨hAddrFit, hsum⟩, M.table_write_op hV hi hroom hv hlen hd
        (fun u => .insert u (d.2.dist + d.2.weight)) ?_⟩
      simpa only [hx0, Dictionary.Memory.decode_zero] using hop
    · rw [Dictionary.Memory.decode_of_ne_zero hx0] at hop
      exact ⟨Nat.one_le_iff_ne_zero.mpr hx0, ⟨hAddrFit, hsum⟩, M.table_write_op hV hi hroom hv
        hlen hd (fun u => .decreaseKey u (d.2.dist + d.2.weight)) (hop hlt)⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr hx0, trivial⟩

/-- Entry domain for `relaxWord` over `M`. -/
@[expose] def relaxSafe (w : ℕ) (d : M.Handle × RelaxData) (s : Memory.State) : Prop :=
  ∃ (n K V : ℕ) (hV : M.Valid w n K d.1) (hT : Dictionary.Memory.Valid d.2.table w n V)
    (hA : (⟨d.2.offsets, d.2.edges⟩ : AdjacencyList.Memory.Layout).Valid n)
    (adj : AdjacencyList.State n) (u : Fin n),
    d.2.n = n ∧ d.2.vertex = u.val ∧ (M.dijkstraFramed hV hT hA adj).inv s ∧
      (∀ v c, (v, c) ∈ adj u → Fits w (d.2.dist + c + 1)) ∧
      (spec n K V).ValidHistory ((M.dijkstraFramed hV hT hA adj).abs s)
        ((spec n K V).clientHistory ((M.dijkstraFramed hV hT hA adj).abs s)
          (relaxEdge u d.2.dist d.2.edge))

private def relaxReadEdge (a : RelaxData) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let off ← read (a.offsets.base + a.vertex)
  let t ← read (a.edges.base + 2 * (off + a.edge))
  let c ← read (a.edges.base + (2 * (off + a.edge) + 1))
  pure ((t, c), 0)

private theorem relaxReadEdge_realizes : Realizes .exact relaxReadEdge
    relaxDataWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
    (fun w a s =>
      Fits w (a.offsets.base + a.vertex) ∧
        Fits w (a.edges.base + (2 * (s.mem (a.offsets.base + a.vertex) + a.edge) + 1)))
    (fun _ _ => 0) := by
  unfold relaxReadEdge
  realize; all_goals first | exact h.1 | exact h.2 | exact h.2.of_le (by omega)

/-- Uniform native realization of `relaxWord` for any `NativeMethods`. -/
theorem relax_realizes : Realizes .exact
    (fun d : M.Handle × RelaxData =>
      relaxWord (M.insert d.1) (M.decreaseKey d.1) d.2.table
        ⟨d.2.offsets, d.2.edges⟩ d.2.n d.2.vertex d.2.dist d.2.edge)
    (appendWords M.handleWords relaxDataWords) (WordEncoding.encode (α := Unit))
    M.relaxSafe (fun _ _ => 0) := by
  let enc13 := appendWords relaxDataWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
  have hTrue := reindexRight M.handleWords enc13 M.target_realizes
    (fun p : RelaxData × ((ℕ × ℕ) × ℕ) =>
      ⟨p.1.table, Prod.fst (Prod.fst p.2), p.1.dist, Prod.snd (Prod.fst p.2)⟩) ![0, 1, 10, 8, 11]
  have hFalse := reindexRight M.handleWords enc13 M.target_realizes
    (fun p : RelaxData × ((ℕ × ℕ) × ℕ) => ⟨p.1.table, p.1.vertex, p.1.dist, Prod.snd p.2⟩)
    ![0, 1, 7, 8, 12]
  have hFull := bindRight M.handleWords (liftRight M.handleWords relaxReadEdge_realizes)
    (branchRight M.handleWords (input := enc13) (.lt 10 2) hTrue hFalse)
  refine (hFull.congr fun d => ?_).consequence ?_ (fun _ _ => le_rfl)
  · dsimp only [relaxReadEdge]
    unfold relaxWord
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
    congr 1 with off : 1
  · rintro w ⟨e, ⟨T, n, off, eds, vcur, du, idx⟩⟩ s _ hmem
      ⟨n', K, V, hV, hT, hA, adj, u, hn, hu, hf, hfit, hv⟩
    dsimp only at hn hu hT hA hf hfit hv ⊢
    subst hn hu
    have hi : idx < (adj u).length := hv.1
    obtain ⟨hoff, hlast, htgt, hwt⟩ := AdjacencyList.Memory.Inv.edge hA hf.2.1.2.1 u hi
    refine ⟨⟨hmem.fits_of_lt_frontier hoff, hmem.fits_of_lt_frontier hlast⟩, ?_⟩
    have hRes : (Memory.spec 0).clientResult s (relaxReadEdge ⟨T, n, off, eds, u.val, du, idx⟩) =
        ((((adj u)[idx]).1.val, ((adj u)[idx]).2), 0) := Prod.ext (Prod.ext htgt hwt) rfl
    rw [hRes]
    change if ((adj u)[idx]).1.val < n then _ else _
    rw [ite_eq_left ((adj u)[idx]).1.isLt]
    have hroomApart : Fits w (s.frontier + (M.framed hV).room s) := hf.2.2.2.of_le (by omega)
    refine ⟨n, ((adj u)[idx]).1.isLt, K, hV, hf.1, hroomApart,
      hf.2.1.1, hT.length_eq, hf.2.2.1.mono_right Finset.subset_union_left,
      hfit _ _ (List.getElem_mem hi), ?_⟩
    exact relax_valid_queue u ((adj u)[idx]).1 du idx ((adj u)[idx]).2
      (AdjacencyList.step_edge adj u hi) hv

/-- Entry domain for `scanWord` over `M`. -/
@[expose] def scanSafe (w : ℕ) (d : M.Handle × ScanData) (s : Memory.State) : Prop :=
  ∃ (n K V : ℕ) (hV : M.Valid w n K d.1) (hT : Dictionary.Memory.Valid d.2.table w n V)
    (hA : (⟨d.2.offsets, d.2.edges⟩ : AdjacencyList.Memory.Layout).Valid n)
    (adj : AdjacencyList.State n) (u : Fin n),
    d.2.n = n ∧ d.2.vertex = u.val ∧ (M.dijkstraFramed hV hT hA adj).inv s ∧
      (∀ v c, (v, c) ∈ adj u → Fits w (d.2.dist + c + 1)) ∧
      (spec n K V).ValidHistory ((M.dijkstraFramed hV hT hA adj).abs s)
        ((spec n K V).clientHistory ((M.dijkstraFramed hV hT hA adj).abs s)
          (scan u d.2.dist))

private def scanReadDegree (a : ScanData) : Memory.Prog (ℕ × ℕ) := do
  let x ← read (a.offsets.base + a.vertex)
  let y ← read (a.offsets.base + (a.vertex + 1))
  pure (y - x, 0)

private theorem scanReadDegree_realizes : Realizes .exact scanReadDegree
    scanDataWords (WordEncoding.encode (α := ℕ × ℕ))
    (fun w a s =>
      Fits w (a.offsets.base + a.vertex) ∧ Fits w (a.offsets.base + (a.vertex + 1)) ∧
        s.mem (a.offsets.base + a.vertex) ≤ s.mem (a.offsets.base + (a.vertex + 1)))
    (fun _ _ => 0) := by
  unfold scanReadDegree
  realize; all_goals first | exact h.1 | exact h.2.1 | exact h.2.2

/-- Uniform native realization of `scanWord` for any `NativeMethods`. -/
theorem scan_realizes : Realizes .exact
    (fun d : M.Handle × ScanData =>
      scanWord (M.insert d.1) (M.decreaseKey d.1) d.2.table
        ⟨d.2.offsets, d.2.edges⟩ d.2.n d.2.vertex d.2.dist)
    (appendWords M.handleWords scanDataWords) (WordEncoding.encode (α := Unit))
    M.scanSafe (fun _ _ => 0) := by
  let enc11 := appendWords (appendWords scanDataWords wordWords) wordWords
  have hStep := seqRight M.handleWords
    (reindexRight M.handleWords enc11 M.relax_realizes
      (fun x => ⟨x.1.1.table, x.1.1.n, x.1.1.offsets, x.1.1.edges, x.1.1.vertex, x.1.1.dist, x.2⟩)
      ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10])
    (liftReindexRight M.handleWords enc11 addOne_realizes Prod.snd ![10])
  have hFull := whileInitRight M.handleWords scanReadDegree_realizes 10 9
    (fun q : (ScanData × ℕ) × ℕ => q.1.2) hStep
    (fun x s => one_le_memoryCost_liftBind (.read (x.2.1.1.offsets.base + x.2.1.1.vertex)) _ s)
  refine (hFull.congr fun d => ?_).consequence_valid ?_
  · dsimp only [scanReadDegree]
    unfold scanWord
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
    congr 1 with x : 1
    congr 1 with y : 1
    refine congrArg (fun p => p >>= fun _ => pure ())
      (boundedWhile_congr _ _ ?_ ?_ (y - x) 0)
    · exact fun _ => Iff.rfl
    · exact fun _ => rfl
  · rintro w ⟨e, ⟨T, n, off, eds, vcur, du⟩⟩ s _ hmem hvHist
      ⟨n', K, V, hV, hT, hA, adj, u, hn, hu, hf, hfit, hv⟩
    dsimp only at hn hu hT hA hf hfit hv hvHist ⊢
    subst hn hu
    obtain ⟨hoff, hnext, hsucc⟩ := AdjacencyList.Memory.Inv.degree hA hf.2.1.2.1 u
    dsimp only at hoff hnext hsucc
    have hdegEq : s.mem (off.base + (u.val + 1)) - s.mem (off.base + u.val) = (adj u).length := by
      omega
    refine ⟨⟨hmem.fits_of_lt_frontier hoff, hmem.fits_of_lt_frontier hnext, by omega⟩, ?_⟩
    have hDegRes : (Memory.spec 0).clientResult s (scanReadDegree ⟨T, n, off, eds, u.val, du⟩) =
        ((adj u).length, 0) := Prod.ext hdegEq rfl
    rw [hDegRes]
    let D := M.dijkstraFramed hV hT hA adj
    refine whileSafe_reparam (fun (b i : ℕ) => i < b)
      (body := fun x => do
        relaxWord (M.insert e) (M.decreaseKey e) T ⟨off, eds⟩ n u.val du x.2
        pure (x.2 + 1))
      (fun _ => Iff.rfl) (fun _ => rfl) ?_
    refine Native.scan_while_safe D.toRefinement u du (adj u).length _
      (fun w idx s => M.relaxSafe w (e, ⟨T, n, off, eds, u.val, du, idx⟩) s)
      (fun idx => relaxWord_eq (M.framed hV).methods (M.insert e) (M.decreaseKey e)
        (M.insert_eq hV) (M.decreaseKey_eq hV) T ⟨off, eds⟩ u du idx)
      (fun idx s _ hinv hvalid => ⟨n, K, V, hV, hT, hA, adj, u, rfl, rfl, hinv, hfit, hvalid⟩)
      s hf ((hmem.mem_fits (off.base + (u.val + 1))).of_le (by omega))
      (scan_valid_remainingEdges u du hv) ?_
    have hv2 := hvHist.2.2
    change (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (boundedWhile _ _ (s.mem (off.base + (u.val + 1)) - s.mem (off.base + u.val))
        (s.mem (off.base + (u.val + 1)) - s.mem (off.base + u.val)) 0 >>= _)) at hv2
    rw [hdegEq] at hv2
    exact ((validHistory_bind' ..).mp hv2).1

/-- Entry domain for `loopWord` over `M`. -/
@[expose] def loopSafe (w : ℕ) (d : M.Handle × StepData) (s : Memory.State) : Prop :=
  ∃ (G : ListInstance) (hV : M.Valid w G.n (G.n * G.maxWeight) d.1)
    (hT : Dictionary.Memory.Valid d.2.table w G.n (G.n * G.maxWeight + 1)),
    d.2.n = G.n ∧ d.2.offsets = (Memory.inputGraph G.n G.m).offsets ∧
      d.2.edges = (Memory.inputGraph G.n G.m).edges ∧
      (M.dijkstraFramed hV hT (A := Memory.inputGraph G.n G.m) ⟨rfl⟩ G.adj).inv s ∧
      (∀ v k, (M.framed hV).abs s v = some k → k ≤ G.n * G.maxWeight) ∧
      Fits w (8 * (G.n + G.m + 2) * (G.maxWeight + 2)) ∧
      (spec G.n (G.n * G.maxWeight) (G.n * G.maxWeight + 1)).ValidHistory
        ((M.dijkstraFramed hV hT (A := Memory.inputGraph G.n G.m) ⟨rfl⟩ G.adj).abs s)
        ((spec G.n (G.n * G.maxWeight) (G.n * G.maxWeight + 1)).clientHistory
          ((M.dijkstraFramed hV hT (A := Memory.inputGraph G.n G.m) ⟨rfl⟩ G.adj).abs s)
          (loop d.2.rounds))

/-- The loop of both searches. Each round extracts the nearest vertex and goes on with `rest`. -/
private theorem rounds_realizes
    {rest : M.Handle × (((StepData × ℕ) × ℕ) × Option (ℕ × ℕ)) → Memory.Prog ℕ}
    {safe : ℕ → M.Handle × (((StepData × ℕ) × ℕ) × Option (ℕ × ℕ)) → Memory.State → Prop}
    (hrest : RealizesRight M.handleWords rest
      (appendWords (appendWords (appendWords stepDataWords wordWords) wordWords)
        (WordEncoding.encode (α := Option (ℕ × ℕ)))) wordWords safe)
    (step : M.Handle × StepData → Unit × ℕ → Memory.Prog ℕ)
    (hstep : ∀ d a, ((M.extractMin d.1).bind fun o => rest (d.1, (((d.2, 0), a), o))) =
      step d ((), a)) :
    Realizes .exact
      (fun d : M.Handle × StepData => (boundedWhile (fun (_ : Unit) (a : ℕ) => a ≠ 0) (step d) ()
        d.2.rounds d.2.rounds).bind fun _ => pure ())
      (appendWords M.handleWords stepDataWords) (WordEncoding.encode (α := Unit))
      (fun w d s => whileSafe (fun (_ : Unit) (a : ℕ) => a ≠ 0) (step d)
        (fun w x s => (∃ (n K : ℕ) (hV : M.Valid w n K d.1), (M.framed hV).inv s) ∧
          safe w (d.1, (((d.2, 0), x.2), (Memory.spec 0).clientResult s (M.extractMin d.1)))
            ((Memory.spec 0).clientState s (M.extractMin d.1)))
        w () d.2.rounds d.2.rounds s) (fun _ _ => 0) := by
  let enc10 := appendWords (appendWords stepDataWords wordWords) wordWords
  have hExtract := M.realizes_extractMin.reindex
    (fun x : M.Handle × ((StepData × ℕ) × ℕ) => x.1) (appendWords M.handleWords enc10)
    (Fin.castAdd 10) (fun x i => (appendWords_castAdd M.handleWords enc10 x i).symm)
  have hFull := whileInitRight M.handleWords
    (pairZero_realizes.reindex StepData.rounds stepDataWords ![7]
      (by intro _ i; fin_cases i; rfl))
    8 9 (fun q : (StepData × ℕ) × ℕ => q.1.1.rounds) (bindRight M.handleWords hExtract hrest)
    (fun x s => by rw [memoryCost_bind]; have := M.extractMin_query x.1 s; omega)
  refine (hFull.congr fun d => ?_).consequence_valid fun w d s _ _ _ h => ⟨trivial, ?_⟩
  · simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
    exact congrArg (fun p => p >>= fun _ => pure ())
      (boundedWhile_congr _ _ (fun _ => Nat.pos_iff_ne_zero) (hstep d) d.2.rounds d.2.rounds)
  · exact whileSafe_reparam (fun (_ : Unit) (a : ℕ) => a ≠ 0)
      (fun _ => Nat.pos_iff_ne_zero.symm) (fun a => (hstep d a).symm) h

/-- Uniform native realization of `loopWord` on `Memory.inputGraph` for any `NativeMethods`. -/
theorem loop_realizes : Realizes .exact
    (fun d : M.Handle × StepData =>
      loopWord (M.extractMin d.1) (M.insert d.1) (M.decreaseKey d.1) d.2.table
        ⟨d.2.offsets, d.2.edges⟩ d.2.n d.2.rounds)
    (appendWords M.handleWords stepDataWords) (WordEncoding.encode (α := Unit))
    M.loopSafe (fun _ _ => 0) := by
  let enc10 := appendWords (appendWords stepDataWords wordWords) wordWords
  let enc13 := appendWords enc10 (WordEncoding.encode (α := Option (ℕ × ℕ)))
  have hScanDec := seqRight M.handleWords
    (reindexRight M.handleWords enc13 M.scan_realizes
      (fun y => ⟨y.1.1.1.table, y.1.1.1.n, y.1.1.1.offsets, y.1.1.1.edges, enc13 y 11, enc13 y 12⟩)
      ![0, 1, 2, 3, 4, 5, 6, 11, 12])
    (liftReindexRight M.handleWords enc13 subOne_realizes (fun y => y.1.2) ![9])
  have hRest := branchRight M.handleWords (input := enc13) (.eq 10 8)
    (constRight M.handleWords enc13 zero_realizes)
    (branchRight M.handleWords (input := enc13) (.lt 11 2)
      hScanDec (constRight M.handleWords enc13 zero_realizes))
  refine (M.rounds_realizes hRest (fun d => loopStepWord (M.extractMin d.1) (M.insert d.1)
    (M.decreaseKey d.1) d.2.table ⟨d.2.offsets, d.2.edges⟩ d.2.n)
      fun d a => ?_).consequence_valid ?_
  · unfold loopStepWord
    simp only [PFunctor.FreeM.bind_eq_bind]
    congr 1 with (_ | ⟨u, du⟩) : 1
    · exact ite_eq_left rfl
    · exact ite_eq_right Nat.one_ne_zero
  · rintro w ⟨e, ⟨T, n, off, eds, a0⟩⟩ s _ _ hvHist ⟨G, hV, hT, rfl, rfl, rfl, hf, hb, hfit, hv⟩
    dsimp only at hvHist ⊢
    let D := M.dijkstraFramed hV hT (A := Memory.inputGraph G.n G.m) ⟨rfl⟩ G.adj
    have heqStep (a : ℕ) : loopStepWord (M.extractMin e) (M.insert e) (M.decreaseKey e) T
        (Memory.inputGraph G.n G.m) G.n ((), a) = link D.methods (abstractLoopStep a) :=
      (loopStepWord_eq_of_erasure (K := G.n * G.maxWeight) (V := G.n * G.maxWeight + 1)
        (M.framed hV).methods (M.extractMin e) (M.insert e) (M.decreaseKey e)
        (M.insert_eq hV) (M.decreaseKey_eq hV) (M.extractMin_eq hV)
        T (Memory.inputGraph G.n G.m) ((), a)).trans (loopStep_eq_link D.methods a)
    refine loop_while_safe D.toRefinement () loop_eq_step (fun _ a => a ≠ 0) _ _
      (fun _ => Nat.pos_iff_ne_zero.symm) heqStep
      (fun a s => loopStepWord_result_le _ _ _ T (Memory.inputGraph G.n G.m) G.n ((), a) s)
      (fun a s ha hinv hkeys hvalid => by
        refine ⟨⟨G.n, G.n * G.maxWeight, hV, hinv.1⟩, ?_⟩
        rcases abstractLoopStep_extract D.toRefinement (M.extractMin e) (M.extractMin_eq hV)
          s hinv hkeys hvalid with hnone | ⟨u, du, hsome, hdu, hinv', hscan⟩
        · dsimp only; rw [hnone]; exact ite_eq_left rfl ▸ trivial
        · dsimp only; rw [hsome]
          exact (ite_eq_left u.isLt).symm ▸
            ⟨⟨G.n, _, _, hV, hT, ⟨rfl⟩, G.adj, u, rfl, rfl, hinv', fun v c hc =>
              hfit.of_le (show du + c + 1 ≤ _ by nlinarith [G.le_maxWeight hc]), hscan⟩, ha⟩)
      a0 s hf hb hv (((validHistory_bind' ..).mp hvHist).1)

/-- Entry domain for `boundedLoopWord` over `M`: any graph in memory, any bound `K` on the keys. -/
@[expose] def boundedSafe (w : ℕ) (d : M.Handle × StepData) (s : Memory.State) : Prop :=
  ∃ (n K V : ℕ) (hV : M.Valid w n K d.1) (hT : Dictionary.Memory.Valid d.2.table w n V)
    (hA : (⟨d.2.offsets, d.2.edges⟩ : AdjacencyList.Memory.Layout).Valid n)
    (adj : AdjacencyList.State n),
    d.2.n = n ∧ (M.dijkstraFramed hV hT hA adj).inv s ∧
      (∀ v k, (M.framed hV).abs s v = some k → k ≤ K) ∧
      (∀ u v c, (v, c) ∈ adj u → Fits w (K + c + 1)) ∧
      (spec n K V).ValidHistory ((M.dijkstraFramed hV hT hA adj).abs s)
        ((spec n K V).clientHistory ((M.dijkstraFramed hV hT hA adj).abs s)
          (boundedLoop d.2.rounds))

private theorem boundWord_realizes : Realizes .exact
    (fun d : (ℕ × ℕ) × (ℕ × ℕ) => boundWord ⟨⟨d.1.1, 0⟩, ⟨d.1.2, 0⟩⟩ d.2.1 d.2.2)
    (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) wordWords
    (fun w d s => Fits w (d.1.1 + d.2.2) ∧ Fits w (d.1.2 + (2 * s.mem (d.1.1 + d.2.2) + 1)))
    (fun _ _ => 0) := by
  unfold boundWord
  realize; all_goals first | exact h.1 | exact h.2 | exact h.2.of_le (by omega)

/-- Reading the bound of a vertex gives the weight of its first edge and changes nothing. -/
private theorem client_boundWord {A : AdjacencyList.Memory.Layout} {n : ℕ} (hA : A.Valid n)
    {adj : AdjacencyList.State n} {t : Memory.State} (hg : AdjacencyList.Memory.Inv A adj t)
    (u : Fin n) (h0 : 0 < (adj u).length) :
    (Memory.spec 0).clientResult t (boundWord ⟨⟨A.offsets.base, 0⟩, ⟨A.edges.base, 0⟩⟩ n u) =
        ((adj u)[0]).2 ∧
      (Memory.spec 0).clientState t (boundWord ⟨⟨A.offsets.base, 0⟩, ⟨A.edges.base, 0⟩⟩ n u) =
        t := by
  obtain ⟨-, -, htgt, hwt⟩ := hg.edge hA u h0
  unfold boundWord
  simp only [Nat.add_zero] at htgt hwt
  simp only [client_simps, htgt, hwt, Fin.is_lt, ↓reduceIte, and_self]

/-- **Uniform native realization of the bounded search**, on a graph anywhere in memory, for any
`NativeMethods`. -/
theorem boundedLoop_realizes : Realizes .exact
    (fun d : M.Handle × StepData =>
      boundedLoopWord (M.extractMin d.1) (M.insert d.1) (M.decreaseKey d.1) d.2.table
        ⟨d.2.offsets, d.2.edges⟩ d.2.n d.2.rounds)
    (appendWords M.handleWords stepDataWords) (WordEncoding.encode (α := Unit))
    M.boundedSafe (fun _ _ => 0) := by
  let enc10 := appendWords (appendWords stepDataWords wordWords) wordWords
  let enc13 := appendWords enc10 (WordEncoding.encode (α := Option (ℕ × ℕ)))
  let enc14 := appendWords enc13 wordWords
  have hDec := liftReindexRight M.handleWords enc14 subOne_realizes (fun y => y.1.1.2) ![9]
  have hScanDec := seqRight M.handleWords
    (reindexRight M.handleWords enc14 M.scan_realizes
      (fun y => ⟨y.1.1.1.1.table, y.1.1.1.1.n, y.1.1.1.1.offsets, y.1.1.1.1.edges,
        enc14 y 11, enc14 y 12⟩) ![0, 1, 2, 3, 4, 5, 6, 11, 12]) hDec
  have hBound := liftReindexRight M.handleWords enc13 boundWord_realizes
    (fun y => ((y.1.1.1.offsets.base, y.1.1.1.edges.base), (y.1.1.1.n, enc13 y 11)))
    ![3, 5, 2, 11]
  have hRest := branchRight M.handleWords (input := enc13) (.eq 10 8)
    (constRight M.handleWords enc13 zero_realizes)
    (branchRight M.handleWords (input := enc13) (.lt 11 2)
      (bindRight M.handleWords hBound
        (branchRight M.handleWords (input := enc14) (.lt 12 13) hScanDec hDec))
      (constRight M.handleWords enc13 zero_realizes))
  refine (M.rounds_realizes hRest (fun d => boundedStepWord (M.extractMin d.1) (M.insert d.1)
    (M.decreaseKey d.1) d.2.table ⟨d.2.offsets, d.2.edges⟩ d.2.n)
      fun d a => ?_).consequence_valid ?_
  · unfold boundedStepWord
    simp only [PFunctor.FreeM.bind_eq_bind]
    congr 1 with (_ | ⟨u, du⟩) : 1
    · exact ite_eq_left rfl
    · exact ite_eq_right Nat.one_ne_zero
  · rintro w ⟨e, ⟨T, n, off, eds, a0⟩⟩ s _ _ hvHist
      ⟨n', K, V, hV, hT, hA, adj, hn, hf, hb, hfit, hv⟩
    dsimp only at hn hT hA hf hb hv hvHist ⊢
    subst hn
    let D := M.dijkstraFramed hV hT hA adj
    have heqStep (a : ℕ) : boundedStepWord (M.extractMin e) (M.insert e) (M.decreaseKey e) T
        ⟨off, eds⟩ n ((), a) = link D.methods (boundedRound a) :=
      boundedStepWord_eq (M.framed hV).methods (M.extractMin e) (M.insert e) (M.decreaseKey e)
        (M.insert_eq hV) (M.decreaseKey_eq hV) (M.extractMin_eq hV) T ⟨off, eds⟩ a
    refine loop_while_safe D.toRefinement () (fun _ => boundedLoop_eq_round) (fun _ a => a ≠ 0) _ _
      (fun _ => Nat.pos_iff_ne_zero.symm) heqStep
      (fun a s => boundedStepWord_result_le _ _ _ T ⟨off, eds⟩ n ((), a) s)
      (fun a s ha hinv hkeys hvalid => by
        refine ⟨⟨n, K, hV, hinv.1⟩, ?_⟩
        rcases extractMin_bind D.toRefinement (M.extractMin e) (M.extractMin_eq hV) _
          s hinv hkeys hvalid with hnone | ⟨u, du, hsome, hdu, hinv', hrest⟩
        · dsimp only
          rw [hnone]
          exact ite_eq_left rfl ▸ trivial
        · dsimp only
          rw [hsome]
          change if u.val < n then _ else _
          rw [ite_eq_left u.isLt]
          generalize (Memory.spec 0).clientState s (M.extractMin e) = t at hinv' hrest ⊢
          obtain ⟨h0, hscan⟩ := boundedRound_rest hrest
          have hg : AdjacencyList.Memory.Inv ⟨off, eds⟩ adj t := hinv'.2.1.2.1
          obtain ⟨hoff, hlast, -, -⟩ := hg.edge hA u h0
          have hfr : Fits w t.frontier := hinv'.2.2.2.of_le (Nat.le_add_right ..)
          have hread := client_boundWord hA hg u h0
          refine ⟨⟨hfr.of_le hoff.le, hfr.of_le hlast.le⟩, ?_⟩
          change if du < (Memory.spec 0).clientResult t
            (boundWord ⟨⟨off.base, 0⟩, ⟨eds.base, 0⟩⟩ n u.val) then _ else _
          rw [hread.1]
          split_ifs with hlt
          · refine ⟨?_, ha⟩
            change M.scanSafe w (e, ⟨T, n, off, eds, u.val, du⟩) ((Memory.spec 0).clientState t
              (boundWord ⟨⟨off.base, 0⟩, ⟨eds.base, 0⟩⟩ n u.val))
            rw [hread.2]
            exact ⟨n, K, V, hV, hT, hA, adj, u, rfl, rfl, hinv',
              fun v c hc => (hfit u v c hc).of_le (show du + c + 1 ≤ _ by omega), hscan hlt⟩
          · exact ha)
      a0 s hf hb hv (((validHistory_bind' ..).mp hvHist).1)

/-- Entry domain for `boundedSearchWord` over `M`, with the first vertex in place of the rounds. -/
@[expose] def searchSafe (w : ℕ) (d : M.Handle × StepData) (s : Memory.State) : Prop :=
  ∃ (n K V : ℕ) (hV : M.Valid w n K d.1) (hT : Dictionary.Memory.Valid d.2.table w n V)
    (hA : (⟨d.2.offsets, d.2.edges⟩ : AdjacencyList.Memory.Layout).Valid n)
    (adj : AdjacencyList.State n) (src : Fin n),
    d.2.n = n ∧ d.2.rounds = src ∧ (M.dijkstraFramed hV hT hA adj).inv s ∧
      (∀ v k, (M.framed hV).abs s v = some k → k ≤ K) ∧
      (∀ u v c, (v, c) ∈ adj u → Fits w (K + c + 1)) ∧
      (spec n K V).ValidHistory ((M.dijkstraFramed hV hT hA adj).abs s)
        ((spec n K V).clientHistory ((M.dijkstraFramed hV hT hA adj).abs s)
          (boundedDijkstra [(src, 0)]))

private theorem startDist_realizes : Realizes .exact
    (fun d : StepData => do write (d.table.base + d.rounds) 1; pure 0) stepDataWords wordWords
    (fun w d _ => Fits w (d.table.base + d.rounds) ∧ Fits w 1) (fun _ _ => 0) := by
  realize; all_goals first | exact h.1 | exact h.2

/-- **Uniform native realization of the bounded search from one vertex**, on a graph anywhere in
memory, for any `NativeMethods`. The field `rounds` holds the vertex. -/
theorem boundedSearch_realizes : Realizes .exact
    (fun d : M.Handle × StepData =>
      boundedSearchWord (M.extractMin d.1) (M.insert d.1) (M.decreaseKey d.1) d.2.table
        ⟨d.2.offsets, d.2.edges⟩ d.2.n d.2.rounds)
    (appendWords M.handleWords stepDataWords) (WordEncoding.encode (α := Unit))
    M.searchSafe (fun _ _ => 0) := by
  let enc9 := appendWords stepDataWords wordWords
  refine ((bindRight M.handleWords (liftRight M.handleWords startDist_realizes)
    (seqRight M.handleWords
      (reindexRight M.handleWords enc9 M.realizes_insert (fun p => ⟨p.1.rounds, p.2⟩) ![7, 8])
      (reindexRight M.handleWords enc9 M.boundedLoop_realizes
        (fun p => ⟨p.1.table, p.1.n, p.1.offsets, p.1.edges, p.1.n⟩)
        ![0, 1, 2, 3, 4, 5, 6, 2]))).congr fun d => ?_).consequence_valid ?_
  · unfold boundedSearchWord
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
  · rintro w ⟨e, ⟨T, n, off, eds, r⟩⟩ s _ _ -
      ⟨n', K, V, hV, hT, hA, adj, src, hn, hr, hf, hb, hfit, hv⟩
    dsimp only at hn hr hT hA hf hb hv ⊢
    subst hn hr
    let D := M.dijkstraFramed hV hT hA adj
    have hsrc := src.isLt
    have hv' : (spec n K V).ValidHistory (D.abs s) ((spec n K V).clientHistory (D.abs s)
        (setDist src 0 >>= fun _ => queue (.insert src 0) >>= fun _ => boundedLoop n)) := hv
    obtain ⟨hi, hk, hrest⟩ := start_safe D.toRefinement src (boundedLoop n)
      (M.insert e src.val 0) rfl (M.insert_eq hV src 0).symm s hf hb hv'
    have hroom : Fits w (s.frontier + (M.framed hV).room s) :=
      hf.2.2.2.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _)
    refine ⟨⟨?_, ?_⟩, M.table_write_op hV hf.1 hroom hsrc hT.length_eq
      (hf.2.2.1.mono_right Finset.subset_union_left) (fun u => .insert u 0) ?_, ?_⟩
    · have ha : T.base + src ∈ T.footprint :=
        Block.mem_footprint.mpr (Block.owns_add (hT.length_eq ▸ hsrc))
      exact hroom.of_le ((D.lt_frontier hf (Finset.mem_union_right _
        (Finset.mem_union_left _ ha))).le.trans (Nat.le_add_right ..))
    · have h0 : 0 < V := hv'.1.2
      exact hT.value_fits.of_le h0
    · exact hv'.2.1
    · exact ⟨n, K, V, hV, hT, hA, adj, rfl, hi, hk, hfit, hrest⟩

end NativeMethods

/-! ### `NativeAllocator`: shared realization of `runWord` -/

/-- Dirty-allocation extension of `NativeMethods` for `Dijkstra.Native.runWord` on the standard
graph input encoding `ListInstance.encode`. -/
structure NativeAllocator (M : NativeMethods) where
  /-- Allocate an empty priority queue of capacity `n` in dirty memory at the current frontier. -/
  alloc : ℕ → Memory.Prog M.Handle
  /-- Number of dirty cells reserved by `alloc n`. -/
  span : ℕ → ℕ
  /-- Handle value returned by `alloc n` starting from frontier `b`. -/
  allocated : ℕ → ℕ → M.Handle
  /-- Deterministic memory-oracle result and frontier advance of `alloc n`. -/
  run_alloc : ∀ n (s : Memory.State),
    (Memory.spec 0).clientResult s (alloc n) = allocated n s.frontier ∧
      (Memory.spec 0).clientState s (alloc n) = ⟨s.mem, s.frontier + span n⟩
  /-- Uniform native realization of `alloc`. -/
  realizes_alloc : Realizes .exact alloc wordWords M.handleWords
    (fun w n s => Fits w (s.frontier + span n)) (fun _ _ => 0)
  /-- Under Dijkstra's standard word-size envelope `Fits w (8 (n + m + 2) (W + 2))`, reserving the
  distance table (`G.n` cells) and heap (`span G.n` cells) fits in `w` bits. -/
  fits_alloc : ∀ (G : ListInstance) {w : ℕ},
    Fits w (8 * (G.n + G.m + 2) * (G.maxWeight + 2)) →
      Fits w ((Memory.State.init G.encode).frontier + G.n + span G.n)
  /-- Under Dijkstra's word-size envelope, the allocated handle is statically valid at capacity
  `G.n` for keys up to `G.n * G.maxWeight`, represents an empty queue in the zero tail past
  `f + G.n`, and keeps its footprint at or above `f + G.n` with zero room. -/
  init_empty : ∀ (G : ListInstance) {w : ℕ},
    Fits w (8 * (G.n + G.m + 2) * (G.maxWeight + 2)) →
    let f := (Memory.State.init G.encode).frontier
    let e := allocated G.n (f + G.n)
    let s : Memory.State := ⟨(Memory.State.init G.encode).mem, f + G.n + span G.n⟩
    ∃ (hV : M.Valid w G.n (G.n * G.maxWeight) e),
      (M.framed hV).inv s ∧
      (∀ v, (M.framed hV).abs s v = none) ∧
      (M.framed hV).room s = 0 ∧
      ∀ a ∈ (M.framed hV).footprint s, f + G.n ≤ a

namespace NativeAllocator

variable {M : NativeMethods} (A : NativeAllocator M)

private def readGraphHeader (_ : Unit) : Memory.Prog HeaderData := do
  let n ← read 1
  let src ← read 2
  let m ← read (n + 3)
  let T ← allocBlockDirty n
  pure ⟨n, src, ⟨3, n + 1⟩, ⟨n + 4, 2 * m⟩, T⟩

private theorem readGraphHeader_realizes : Realizes .exact readGraphHeader
    (WordEncoding.encode (α := Unit)) headerDataWords
    (fun w _ s => Fits w 2 ∧ Fits w (s.mem 1 + 4) ∧ Fits w (2 * s.mem (s.mem 1 + 3)))
    (fun _ _ => 0) := by
  unfold readGraphHeader Memory.allocBlockDirty
  realize; all_goals first | exact h.1 | exact h.2.1 | exact h.2.2 | exact h.2.1.of_le (by omega)

private theorem initSourceDist_realizes : Realizes .exact
    (fun h : HeaderData => do write (h.table.base + h.src) 1; pure 0)
    headerDataWords wordWords
    (fun w h _ => Fits w (h.table.base + h.src) ∧ Fits w 1)
    (fun _ _ => 0) := by
  realize; all_goals first | exact h.1 | exact h.2

/-- Uniform native realization of `runWord A.alloc M.extractMin M.insert M.decreaseKey`. -/
theorem realizes_runWord : Realizes .exact
    (fun _ : Unit => runWord A.alloc M.extractMin M.insert M.decreaseKey)
    (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := Unit))
    (fun w _ s => ∃ G : ListInstance, s = Memory.State.init G.encode ∧
      Fits w (8 * (G.n + G.m + 2) * (G.maxWeight + 2)))
    (fun _ _ => 0) := by
  let enc08 := appendWords (WordEncoding.encode (α := Unit)) headerDataWords
  let hdrWithZero := appendWords headerDataWords wordWords
  have hAllocCall := A.realizes_alloc.reindex
    (fun u : Unit × HeaderData => u.2.n) enc08 ![0] (by intro u i; fin_cases i; rfl)
  have hClientCont := seqRight M.handleWords
    (reindexRight M.handleWords hdrWithZero M.realizes_insert
      (fun p => ⟨p.1.src, p.2⟩) ![1, 8])
    (reindexRight M.handleWords hdrWithZero M.loop_realizes
      (fun p => ⟨p.1.table, p.1.n, p.1.offsets, p.1.edges, p.1.n⟩)
      ![6, 7, 0, 2, 3, 4, 5, 0])
  have hIfSrc := branchRight M.handleWords (input := headerDataWords) (.lt 1 0)
    (bindRight M.handleWords (liftRight M.handleWords initSourceDist_realizes) hClientCont)
    (constRight M.handleWords headerDataWords unit_realizes)
  have hIfSrcReindexed := hIfSrc.reindex
    (fun x : (Unit × HeaderData) × M.Handle => (x.2, x.1.2))
    (appendWords enc08 M.handleWords)
    (Fin.addCases (Fin.natAdd 8) (Fin.castAdd M.width))
    (fun x => Fin.addCases
      (fun i => by
        rw [Fin.addCases_left, appendWords_castAdd]
        exact (appendWords_natAdd enc08 M.handleWords x i).symm)
      (fun j => by
        rw [Fin.addCases_right, appendWords_natAdd, appendWords_castAdd enc08 M.handleWords x j]
        fin_cases j <;> rfl))
  have hFull := readGraphHeader_realizes.bind₀ (hAllocCall.bind₀ hIfSrcReindexed)
  refine (hFull.congr fun _ => ?_).consequence ?_ (fun _ _ => le_rfl)
  · dsimp only [readGraphHeader]
    unfold runWord clientWord Memory.allocBlockDirty
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
    congr 1 with n : 1
  · rintro w ⟨⟩ _ _ _ ⟨G, rfl, hfit⟩
    let s₀ := Memory.State.init G.encode
    let f := s₀.frontier
    refine ⟨⟨hfit.of_le (by nlinarith), hfit.of_le (show G.n + 4 ≤ _ by nlinarith),
      show Fits w (2 * (Memory.State.init G.encode).mem (G.n + 3)) from
        Memory.init_mem_edgeCount G ▸ hfit.of_le (by nlinarith)⟩, ?_⟩
    have hHdrRes : (Memory.spec 0).clientResult s₀ (readGraphHeader ()) =
        ⟨G.n, G.source.val, ⟨3, G.n + 1⟩, ⟨G.n + 4, 2 * G.m⟩, ⟨f, G.n⟩⟩ := by
      rw [← Memory.init_mem_edgeCount G]; rfl
    rw [hHdrRes, show (Memory.spec 0).clientState s₀ (readGraphHeader ()) = ⟨s₀.mem, f + G.n⟩ from
      rfl]
    refine ⟨A.fits_alloc G hfit, ?_⟩
    obtain ⟨hAllocRes, hAllocSt⟩ := A.run_alloc G.n ⟨s₀.mem, f + G.n⟩
    rw [hAllocRes, hAllocSt]
    dsimp only
    change if G.source.val < G.n then _ else _
    rw [ite_eq_left G.source.isLt]
    refine ⟨⟨show Fits w ((Memory.State.init G.encode).frontier + G.source.val) from
      Memory.frontier_init G ▸ hfit.of_le (by have := G.source.isLt; nlinarith),
      hfit.of_le (by nlinarith)⟩, ?_⟩
    obtain ⟨hV, hInvEmpty, hAbsEmpty, hRoomZero, hFpAbove⟩ := A.init_empty G hfit
    let sAlloc : Memory.State := ⟨s₀.mem, f + G.n + A.span G.n⟩
    have hT : Dictionary.Memory.Valid ⟨f, G.n⟩ w G.n (G.n * G.maxWeight + 1) :=
      ⟨rfl, hfit.of_le (by nlinarith)⟩
    let D := M.dijkstraFramed hV hT (A := Memory.inputGraph G.n G.m) ⟨rfl⟩ G.adj
    obtain ⟨hTAinv, hTAabs, hTAlt⟩ := Memory.inv_tableGraph G hT ⟨rfl⟩ (by omega)
      (A.fits_alloc G hfit)
    have hDisj : Disjoint ((M.framed hV).footprint sAlloc)
        (((Dictionary.Memory.framed (n_max := G.n) hT).prod
          (AdjacencyList.Memory.framed (L := Memory.inputGraph G.n G.m)
            G.adj ⟨rfl⟩)).footprint sAlloc) :=
      Finset.disjoint_left.mpr fun a ha hb =>
        by have := hFpAbove a ha; have := hTAlt sAlloc a hb; omega
    refine ⟨M.table_write_op hV hInvEmpty (hRoomZero ▸ A.fits_alloc G hfit) G.source.isLt rfl
      (hDisj.mono_right Finset.subset_union_left) (fun u => .insert u 0)
      ⟨hAbsEmpty _, Nat.zero_le _⟩, ?_⟩
    have hLoopSafe := initial_loop_safe_insert G le_rfl (by omega) D.toRefinement
      (M.insert (A.allocated G.n (f + G.n)) G.source.val 0) rfl (M.insert_eq hV G.source 0).symm
      sAlloc ⟨hInvEmpty, hTAinv, hDisj, hRoomZero ▸ A.fits_alloc G hfit⟩
      (Prod.ext (funext hAbsEmpty) hTAabs)
    exact ⟨G, hV, hT, rfl, rfl, rfl, hLoopSafe.1, hLoopSafe.2.1, hfit, hLoopSafe.2.2⟩

end NativeAllocator

end Cslib.Algorithms.Lean.Dijkstra.Native
