/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: submitted #1111 @3441fa81
-- `space_embed_le`, `space_tapeEmb_le` and `space_noTapes_le` are from
-- crei:crei/tidy-universal @7f7c0696 (unsubmitted).

public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes

/-!
# Specifications on the selected tapes

The additions of cslib PR #1111 and of Christian Reitwiessner's branch `crei/tidy-universal` to
`Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes`.

## Main results

* `Turing.MultiTapeTM.space_embed_le`, `Turing.MultiTapeTM.space_tapeEmb_le`,
  `Turing.MultiTapeTM.space_noTapes_le`: the space of a reindexed run.
* `Turing.MultiTapeTM.TransformsInSpace.extendTapes`: a specification, read on the tapes selected by
  `e`.
* `Turing.MultiTapeTM.TransformsInSpace.extendTapes_update`: transport a single-word update.
-/

namespace Turing.MultiTapeTM

variable {m K k k' : ℕ} {Symbol S State : Type*} {input : List Symbol}

/-- Embedding a configuration into tapes and heads that already agree with it on the range of `e`
only sets the state, the input head and the output. -/
public lemma embed_eq_of_forall_embed (e : Fin k ↪ Fin k') (cfg : Cfg k Symbol State input)
    {tapes : Fin k' → ℤ → Option Symbol} {heads : Fin k' → ℤ}
    (htapes : ∀ j, tapes (e j) = cfg.workTapes j) (hheads : ∀ j, heads (e j) = cfg.workTapePos j) :
    embed e cfg tapes heads = ⟨cfg.state, cfg.inputPos, tapes, heads, cfg.output⟩ := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> simp only [embed] <;>
    cases h : partialInv e l <;> grind

/-- **Space bound for a reindexed path.** The embedded tapes visit what the original path visits,
while each of the remaining `k' - k` tapes never moves and contributes one cell. -/
public lemma space_map_embedHom_le (tm : MultiTapeTM k Symbol State) (e : Fin k ↪ Fin k')
    (extraTapes : Fin k' → ℤ → Option Symbol) (extraPos : Fin k' → ℤ) (p : tm.RunPath input) :
    (p.map (embedHom tm e extraTapes extraPos)).space ≤ p.space + (k' - k) := by
  simpa [Finset.card_compl] using p.space_map_le _ e (fun l => {extraPos l})
    (fun c _ => embed_workTapePos_embed e c extraTapes extraPos)
    fun c _ l hl => by simp [hl]

/-- Tape `i` is the image of the only tape of a one-tape machine, and no other tape is. -/
@[simp]
public lemma partialInv_tapeEmb (i l : Fin k) :
    partialInv (tapeEmb i) l = if l = i then some 0 else none := by
  split_ifs with h
  · exact h ▸ partialInv_embed (tapeEmb i) 0
  · exact partialInv_eq_none _ (by simp [h])

/-- A one-tape configuration placed on tape `i` leaves every other tape as it was. -/
public lemma embed_tapeEmb (i : Fin k) (cfg : Cfg 1 Symbol State input)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) :
    embed (tapeEmb i) cfg tapes heads =
      ⟨cfg.state, cfg.inputPos, Function.update tapes i (cfg.workTapes 0),
        Function.update heads i (cfg.workTapePos 0), cfg.output⟩ := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> by_cases hl : l = i <;> simp [embed, hl]

/-- The one-tape view of a configuration of a machine with `k` work tapes: the tape and head of
tape `i`, with everything else as it is. -/
@[expose] public def oneTapeCfg (i : Fin k) (cfg : Cfg k Symbol State input) :
    Cfg 1 Symbol State input :=
  ⟨cfg.state, cfg.inputPos, fun _ => cfg.workTapes i, fun _ => cfg.workTapePos i, cfg.output⟩

/-- A configuration is its own one-tape view on tape `i`, placed back on tape `i`. -/
@[simp]
public lemma embed_oneTapeCfg (i : Fin k) (cfg : Cfg k Symbol State input) :
    embed (tapeEmb i) (oneTapeCfg i cfg) cfg.workTapes cfg.workTapePos = cfg :=
  embed_eq_of_forall_embed _ _ (fun _ => rfl) fun _ => rfl

/-- **Running a one-tape machine on work tape `i`.** The run is the run on the one-tape view of the
configuration, placed back on tape `i`; every other tape and head keeps its starting value. Combine
with `embed_tapeEmb` to read off the resulting configuration. -/
public lemma runFrom_tapeEmb (tm : MultiTapeTM 1 Symbol State) (i : Fin k)
    (cfg : Cfg k Symbol State input) (n : ℕ) :
    (tm.extendTapes (tapeEmb i)).runFrom cfg n =
      embed (tapeEmb i) (tm.runFrom (oneTapeCfg i cfg) n) cfg.workTapes cfg.workTapePos := by
  rw [← embedHom_apply tm, ← runFrom_map, embedHom_apply, embed_oneTapeCfg]

/-- **A one-tape specification on tape `i`.** A one-tape machine placed on tape `i` transforms the
word on that tape as it did on its own tape and leaves every other word alone; each remaining tape
costs one cell. -/
public theorem TransformsInSpace.tapeEmb {tm : MultiTapeTM 1 Symbol State}
    {P : (input : List Symbol) → (Fin 1 → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin 1 → List Symbol) → (Fin 1 → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (h : TransformsInSpace tm P Q t s) (i : Fin k) :
    TransformsInSpace (tm.extendTapes (MultiTapeTM.tapeEmb i))
      (fun input ws => P input fun _ => ws i)
      (fun input ws ws' emitted =>
        ∃ v, Q input (fun _ => ws i) v emitted ∧ ws' = Function.update ws i (v 0))
      t (s + (k - 1)) := by
  intro input ws out hP
  obtain ⟨v, emitted, hQ, p, hhead, hlast, htime, hspace⟩ := h input (fun _ => ws i) out hP
  -- the path of the placed machine is the one-tape path, placed on tape `i`
  have hplace (q : Option State) (v : Fin 1 → List Symbol) (o : List Symbol) :
      embed (MultiTapeTM.tapeEmb i) (wordsCfg input q v o) (fun l => tapeOfList (ws l))
        (fun _ => 0) = wordsCfg input q (Function.update ws i (v 0)) o := by
    rw [embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext l <;> by_cases hl : l = i <;> simp [hl, wordsCfg]
  exact ⟨Function.update ws i (v 0), emitted, ⟨v, hQ, rfl⟩,
    p.map (embedHom tm (MultiTapeTM.tapeEmb i) (fun l => tapeOfList (ws l)) fun _ => 0),
    by simp [hhead, hplace], by simp [hlast, hplace], htime,
    (space_map_embedHom_le ..).trans (Nat.add_le_add_right hspace _)⟩

/-- The view of a configuration as a configuration of a machine without work tapes. -/
@[expose] public def noTapesCfg (cfg : Cfg k Symbol State input) : Cfg 0 Symbol State input :=
  ⟨cfg.state, cfg.inputPos, nofun, nofun, cfg.output⟩

/-- A configuration without work tapes, placed in a machine with `k` of them, only contributes its
state, its input head and its output. -/
public lemma embed_noTapes (cfg : Cfg 0 Symbol State input)
    (tapes : Fin k → ℤ → Option Symbol) (heads : Fin k → ℤ) :
    embed (noTapes k) cfg tapes heads = ⟨cfg.state, cfg.inputPos, tapes, heads, cfg.output⟩ :=
  embed_eq_of_forall_embed _ cfg nofun nofun

/-- A configuration is its tapeless view, placed back on its tapes. -/
@[simp]
public lemma embed_noTapesCfg (cfg : Cfg k Symbol State input) :
    embed (noTapes k) (noTapesCfg cfg) cfg.workTapes cfg.workTapePos = cfg :=
  embed_eq_of_forall_embed _ _ nofun nofun

/-- **Running a machine without work tapes inside a machine with `k` of them.** Only the state, the
input head and the output change; every work tape and work head keeps its starting value. -/
public lemma runFrom_noTapes (tm : MultiTapeTM 0 Symbol State) (cfg : Cfg k Symbol State input)
    (n : ℕ) :
    (tm.extendTapes (noTapes k)).runFrom cfg n =
      ⟨(tm.runFrom (noTapesCfg cfg) n).state, (tm.runFrom (noTapesCfg cfg) n).inputPos,
        cfg.workTapes, cfg.workTapePos, (tm.runFrom (noTapesCfg cfg) n).output⟩ := by
  rw [← embed_noTapes, ← embedHom_apply tm, ← runFrom_map, embedHom_apply, embed_noTapesCfg]

/-! ### Specifications on the selected tapes -/

/-- Placing the words `v` on the tapes selected by `e` and the words `ws` on the others gives the
`wordsCfg` configuration of any `ws'` that agrees with `v` through `e` and with `ws` elsewhere. -/
public lemma embed_wordsCfg (e : Fin k ↪ Fin k') {q : Option State} {v : Fin k → List Symbol}
    {ws ws' : Fin k' → List Symbol} {out : List Symbol} (h : ∀ j, ws' (e j) = v j)
    (hx : ∀ l ∉ Set.range e, ws' l = ws l) :
    embed e (wordsCfg input q v out) (fun l => tapeOfList (ws l)) (fun _ => 0) =
      wordsCfg input q ws' out := by
  refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
  · rcases hl : partialInv e l with _ | j
    · simp [embed, hl, wordsCfg, hx l fun ⟨j, hj⟩ => by simp [← hj] at hl]
    · simp [embed, wordsCfg, ← partialInv_eq_some e hl, h]
  · simp only [embed]
    cases partialInv e l <;> rfl

/-- **A specification on the tapes selected by `e`.** `tm.extendTapes e` transforms the words on the
selected tapes as `tm` does and leaves every other word alone; each other tape costs one cell. -/
public theorem TransformsInSpace.extendTapes {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → (Fin k → List Symbol) → (Fin k → List Symbol) →
      List Symbol → Prop} {t s : ℕ}
    (h : TransformsInSpace tm P Q t s) (e : Fin k ↪ Fin k') :
    TransformsInSpace (tm.extendTapes e) (fun input ws => P input fun j => ws (e j))
      (fun input ws ws' emitted => Q input (fun j => ws (e j)) (fun j => ws' (e j)) emitted ∧
        ∀ l ∉ Set.range e, ws' l = ws l)
      t (s + (k' - k)) := by
  intro input ws out hP
  obtain ⟨v, emitted, hQ, p, hhead, hlast, htime, hspace⟩ := h input (fun j => ws (e j)) out hP
  -- `v` on the selected tapes, `ws` on the others
  let ws' : Fin k' → List Symbol := fun l => (partialInv e l).elim (ws l) v
  have hv : ∀ j, ws' (e j) = v j := by simp [ws']
  have hx : ∀ l ∉ Set.range e, ws' l = ws l := fun l hl => by simp [ws', partialInv_eq_none e hl]
  -- the path of the extended machine is the path of `tm`, placed on the selected tapes
  refine ⟨ws', emitted, ⟨by simpa only [hv] using hQ, hx⟩,
    p.map (embedHom tm e (fun l => tapeOfList (ws l)) (fun _ => 0)), ?_, ?_, htime,
    (space_map_embedHom_le ..).trans (Nat.add_le_add_right hspace _)⟩
  · simp only [RelSeries.head_map, hhead, embedHom_apply, extendTapes_q₀]
    exact embed_wordsCfg e (fun _ => rfl) fun _ _ => rfl
  · simp only [RelSeries.last_map, hlast, embedHom_apply]
    exact embed_wordsCfg e hv hx

-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)
-- vendored: moved from `Combinators/StreamFold` so selected-tape clients share this rule.
/-- A specification that starts with the word `w` on tape `i` and every other tape blank and writes
`out` to tape `o`, on the tapes selected by `e`. -/
public theorem TransformsInSpace.extendTapes_update {tm : MultiTapeTM m Symbol S}
    {I : List Symbol → Prop} {i o : Fin m} {w out y : List Symbol} {t s : ℕ}
    (h : TransformsInSpace tm (fun inp ws => I inp ∧ ws = Function.update (fun _ => []) i w)
      (fun _ ws ws' em => ws' = Function.update ws o out ∧ em = y) t s) (e : Fin m ↪ Fin K) :
    TransformsInSpace (tm.extendTapes e)
      (fun inp ws => I inp ∧ ws = Function.update (fun _ => []) (e i) w)
      (fun _ ws ws' em => ws' = Function.update ws (e o) out ∧ em = y) t (s + (K - m)) := by
  refine (h.extendTapes e).imp (fun _ ws ⟨hI, hws⟩ => ⟨hI, ?_⟩)
    (fun _ ws ws' _ _ ⟨⟨hv, hy⟩, hx⟩ => ⟨?_, hy⟩) le_rfl le_rfl
  · subst hws
    funext j
    by_cases hj : j = i <;> simp [e.injective.eq_iff, hj]
  · funext l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have := congrFun hv j
      by_cases hj : j = o <;> simp_all [Function.update_apply, e.injective.eq_iff]
    · rw [hx l hl, Function.update_of_ne fun h => hl ⟨o, h.symm⟩]

/-! ### Space of reindexed runs -/

-- vendored: `spaceUsed` is the space of a run path since cslib #1133 and #1122; the proofs go
-- through the paths of cslib #1117 (`space_map_embedHom_le`)
/-- **Space bound for a reindexed run.** The embedded tapes contribute the space used by `tm`, while
each of the remaining `k' - k` tapes never moves and contributes at most one cell. -/
public lemma space_embed_le (tm : MultiTapeTM k Symbol State) (e : Fin k ↪ Fin k')
    (cfg : Cfg k Symbol State input) (extraTapes : Fin k' → ℤ → Option Symbol)
    (extraPos : Fin k' → ℤ) (n : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic (tm.extendTapes e) (embed e cfg extraTapes extraPos)
        n).space ≤ (MultiTapeNTM.RunPath.ofDeterministic tm cfg n).space + (k' - k) := by
  have h := (MultiTapeNTM.RunPath.map_ofDeterministic (embedHom tm e extraTapes extraPos) cfg n)
  simp only [embedHom_apply] at h
  rw [← h]
  exact space_map_embedHom_le ..

/-- **Space bound for a one-tape machine placed on tape `i`:** the space of the one-tape run, plus
one cell for each tape the machine does not use. -/
public lemma space_tapeEmb_le {k : ℕ} (tm : MultiTapeTM 1 Symbol State) (i : Fin k)
    (cfg : Cfg k Symbol State input) (n : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic (tm.extendTapes (tapeEmb i)) cfg n).space ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm (oneTapeCfg i cfg) n).space + (k - 1) := by
  conv_lhs => rw [← embed_oneTapeCfg i cfg]
  exact space_embed_le _ _ _ _ _ _

/-- **Space bound for a machine without work tapes:** one cell for each tape it does not use. -/
public lemma space_noTapes_le {k : ℕ} (tm : MultiTapeTM 0 Symbol State)
    (cfg : Cfg k Symbol State input) (n : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic (tm.extendTapes (noTapes k)) cfg n).space ≤ k := by
  conv_lhs => rw [← embed_noTapesCfg cfg]
  simpa [MultiTapeNTM.RunPath.space] using
    space_embed_le tm (noTapes k) (noTapesCfg cfg) cfg.workTapes cfg.workTapePos n

end Turing.MultiTapeTM
