/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.SuppCases

/-!
# Frontier-bounded randomized Word-RAM execution (`ExecRandBounded`)

Use `Cslib.WordRAM.ExecRand` for an exact randomized execution on `Code B r` and
`Cslib.WordRAM.ExecRandBounded` when every load and store must stay strictly below a fixed address
frontier `L`. Both instantiate `Cslib.Program.ExecRand`. A uniform draw costs one instruction at
any frontier, including zero. Injective register renaming preserves the random queries and the
instruction count on every path through `Cslib.Program.ExecRand.map`.

## Main definitions

* `Cslib.WordRAM.evalBoundedRandOp`: primitive randomized semantics pairing frontier-checked data
  instructions with ordinary Word-RAM uniform draws.
* `Cslib.WordRAM.ExecRandBounded`: frontier-bounded exact randomized execution of a fixed-memory
  `Code B r` program, recording `Op.BoundedAccess L o x` on every data instruction.

## Main results

* `Cslib.WordRAM.ExecRandBounded.inductionOn`: eliminator splitting primitive steps into checked
  data instructions and uniform draws.
* `Cslib.WordRAM.ExecRandBounded.toExecRand`: forgets the address frontier to recover `ExecRand`.
* `Cslib.WordRAM.ExecRandBounded.mono_bound`: weakens the address frontier `L₁` to any `L₂ ≥ L₁`.
* `Cslib.WordRAM.ExecRandBounded.of_execBoundedExact`: embeds deterministic `ExecBoundedExact` as a
  point-mass randomized execution.
* `Cslib.WordRAM.ExecRandBounded.seq_of_exec_regOnly`: prepends a register-only deterministic
  execution onto an `ExecRandBounded` suffix.
* `Cslib.WordRAM.ExecRandBounded.rand_seq_det`: sequences a uniform draw with a frontier-bounded
  deterministic suffix.
* `Cslib.WordRAM.ExecRandBounded.rename`: transports `ExecRandBounded` along an injective register
  renaming.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

/-- Randomized primitive semantics at address bound `L`. Data instructions use the checked
instruction set, while draws use ordinary randomized Word-RAM evaluation. -/
def evalBoundedRandOp (w L : ℕ) : GenericOp B r → Data r → Option (ProbComp (Data r))
  | .inl o, x => ((boundedInstructionSet w L B r).eval (.inl o) x).map pure
  | .inr draw, x => evalGenericOp (B := B) w (.inr draw) x

/-- Generic randomized execution with every memory access strictly below `L`. -/
abbrev ExecRandBounded (w L : ℕ) (c : Code B r) :=
  Cslib.Program.ExecRand (I := boundedInstructionSet w L B r) (evalBoundedRandOp w L) c

namespace ExecRandBounded

section Control

variable {w L : ℕ}

@[inherit_doc Cslib.Program.ExecRand.skip] abbrev skip :=
  @Cslib.Program.ExecRand.skip (boundedInstructionSet w L B r) (evalBoundedRandOp w L)

@[inherit_doc Cslib.Program.ExecRand.seq] abbrev seq :=
  @Cslib.Program.ExecRand.seq (boundedInstructionSet w L B r) (evalBoundedRandOp w L)

variable {cond : Cond r} {pos neg body : Code B r} {x : Data r} {m m₁ : ProbComp (Data r × ℕ)}
  {m₂ : Data r → ProbComp (Data r × ℕ)}

@[inherit_doc Cslib.Program.ExecRand.branch_pos]
theorem branch_pos (hc : cond.Holds x) (h : ExecRandBounded w L pos x m) :
    ExecRandBounded w L (.branch cond pos neg) x ((fun z => (z.1, z.2 + 1)) <$> m) :=
  Cslib.Program.ExecRand.branch_pos hc h

@[inherit_doc Cslib.Program.ExecRand.branch_neg]
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecRandBounded w L neg x m) :
    ExecRandBounded w L (.branch cond pos neg) x ((fun z => (z.1, z.2 + 2)) <$> m) :=
  Cslib.Program.ExecRand.branch_neg hc h

@[inherit_doc Cslib.Program.ExecRand.loop_exit]
theorem loop_exit (hc : ¬cond.Holds x) :
    ExecRandBounded w L (.loop cond body) x (pure (x, 2)) :=
  Cslib.Program.ExecRand.loop_exit hc

@[inherit_doc Cslib.Program.ExecRand.loop_iter]
theorem loop_iter (hc : cond.Holds x) (hb : ExecRandBounded w L body x m₁)
    (hl : ∀ z ∈ m₁.support, ExecRandBounded w L (.loop cond body) z.1 (m₂ z.1)) :
    ExecRandBounded w L (.loop cond body) x (do
      let z₁ ← m₁
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + 2)) :=
  Cslib.Program.ExecRand.loop_iter hc hb hl

@[inherit_doc Cslib.Program.ExecRand.loopUntil_exit]
theorem loopUntil_exit (hc : cond.Holds x) :
    ExecRandBounded w L (.loopUntil cond body) x (pure (x, 1)) :=
  Cslib.Program.ExecRand.loopUntil_exit hc

@[inherit_doc Cslib.Program.ExecRand.loopUntil_iter]
theorem loopUntil_iter (hc : ¬cond.Holds x) (hb : ExecRandBounded w L body x m₁)
    (hl : ∀ z ∈ m₁.support, ExecRandBounded w L (.loopUntil cond body) z.1 (m₂ z.1)) :
    ExecRandBounded w L (.loopUntil cond body) x (do
      let z₁ ← m₁
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + 2)) :=
  Cslib.Program.ExecRand.loopUntil_iter hc hb hl

end Control

/-- A successful data instruction accesses memory only below the frontier and costs one step. -/
theorem op {w L : ℕ} {o : Op B r} {x y : Data r}
    (hb : o.BoundedAccess L x) (he : o.eval w x = some y) :
    ExecRandBounded w L (.op o) x (pure (y, 1)) := by
  simpa only [map_pure] using Cslib.Program.ExecRand.op (I := boundedInstructionSet w L B r)
    (evalRand := evalBoundedRandOp w L) (o := .inl o) (x := x) (m := pure y)
    (by simp [evalBoundedRandOp, hb, he])

/-- An inclusive uniform draw costs one step at any address bound. -/
theorem rand {w L : ℕ} {dst src : Fin r} {x : Data r} (hf : Fits w (x.regs src)) :
    ExecRandBounded (B := B) w L (.rand dst src) x (do
      let k ← ProbComp.unifFin (x.regs src)
      pure (x.set dst k.val, 1)) := by
  simpa only [← bind_pure_comp, bind_assoc, pure_bind] using
    Cslib.Program.ExecRand.op (I := boundedInstructionSet w L B r)
      (evalRand := evalBoundedRandOp w L)
      (o := .inr (dst, src)) (x := x)
      (m := (fun k => x.set dst k.val) <$> ProbComp.unifFin (x.regs src))
      (by simp [evalBoundedRandOp, evalGenericOp, hf])

/-- Induction on a bounded execution with separate data instruction and uniform draw cases. -/
@[elab_as_elim, induction_eliminator] theorem inductionOn {w L : ℕ}
    {motive : ∀ {c x m}, ExecRandBounded (B := B) (r := r) w L c x m → Prop}
    {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m)
    (skip : ∀ {x}, motive (ExecRandBounded.skip (x := x)))
    (op : ∀ {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x) (ho : o.eval w x = some y),
      motive (ExecRandBounded.op hb ho))
    (rand : ∀ {dst src : Fin r} {x : Data r} (hf : Fits w (x.regs src)),
      motive (ExecRandBounded.rand (dst := dst) hf))
    (seq : ∀ {c₁ c₂ : Code B r} {x : Data r} {m₁} {m₂ : Data r → ProbComp (Data r × ℕ)}
      (h₁ : ExecRandBounded w L c₁ x m₁)
      (h₂ : ∀ z ∈ m₁.support, ExecRandBounded w L c₂ z.1 (m₂ z.1)),
      motive h₁ → (∀ z hz, motive (h₂ z hz)) → motive (ExecRandBounded.seq h₁ h₂))
    (branch_pos : ∀ {c : Cond r} {pos neg : Code B r} {x m} (hc : c.Holds x)
      (h : ExecRandBounded w L pos x m), motive h →
      motive (ExecRandBounded.branch_pos (neg := neg) hc h))
    (branch_neg : ∀ {c : Cond r} {pos neg : Code B r} {x m} (hc : ¬c.Holds x)
      (h : ExecRandBounded w L neg x m), motive h →
      motive (ExecRandBounded.branch_neg (pos := pos) hc h))
    (loop_exit : ∀ {c : Cond r} {body : Code B r} {x} (hc : ¬c.Holds x),
      motive (ExecRandBounded.loop_exit (body := body) hc))
    (loop_iter : ∀ {c : Cond r} {body : Code B r} {x mb}
      {ml : Data r → ProbComp (Data r × ℕ)} (hc : c.Holds x)
      (hb : ExecRandBounded w L body x mb)
      (hl : ∀ z ∈ mb.support, ExecRandBounded w L (.loop c body) z.1 (ml z.1)),
      motive hb → (∀ z hz, motive (hl z hz)) → motive (ExecRandBounded.loop_iter hc hb hl))
    (loopUntil_exit : ∀ {c : Cond r} {body : Code B r} {x} (hc : c.Holds x),
      motive (ExecRandBounded.loopUntil_exit (body := body) hc))
    (loopUntil_iter : ∀ {c : Cond r} {body : Code B r} {x mb}
      {ml : Data r → ProbComp (Data r × ℕ)} (hc : ¬c.Holds x)
      (hb : ExecRandBounded w L body x mb)
      (hl : ∀ z ∈ mb.support, ExecRandBounded w L (.loopUntil c body) z.1 (ml z.1)),
      motive hb → (∀ z hz, motive (hl z hz)) →
      motive (ExecRandBounded.loopUntil_iter hc hb hl)) :
    motive h := by
  refine Cslib.Program.ExecRand.rec (I := boundedInstructionSet w L B r) (motive := @motive)
    (fun {_} => skip) ?_ (fun h₁ h₂ ih₁ ih₂ => seq h₁ h₂ ih₁ ih₂)
    (fun hc h ih => branch_pos hc h ih) (fun hc h ih => branch_neg hc h ih)
    (fun hc => loop_exit hc) (fun hc hb hl ihb ihl => loop_iter hc hb hl ihb ihl)
    (fun hc => loopUntil_exit hc) (fun hc hb hl ihb ihl => loopUntil_iter hc hb hl ihb ihl) h
  intro o x m he
  rcases o with o | ⟨dst, src⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp hy
    simpa only [map_pure] using op hb he
  · by_cases hf : Fits w (x.regs src)
    · simp only [evalBoundedRandOp, evalGenericOp, hf, ↓reduceIte, Option.some.injEq] at he
      subst m
      simpa only [← bind_pure_comp, bind_assoc, pure_bind] using rand (dst := dst) hf
    · simp [evalBoundedRandOp, evalGenericOp, hf] at he

/-- Forget the address bound `L` to obtain an `ExecRand` execution. -/
theorem toExecRand {w L : ℕ} {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)}
    (h : ExecRandBounded w L c x m) : ExecRand w c x m := by
  have ops (o : GenericOp B r) (a : Data r) (dist : ProbComp (Data r))
      (he : evalBoundedRandOp w L o a = some dist) : evalGenericOp w o a = some (id <$> dist) := by
    rcases o with o | draw
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
      simp [evalGenericOp, (boundedInstructionSet_eval_eq_some.mp hy).2]
    · simpa [evalBoundedRandOp] using he
  simpa using Cslib.Program.ExecRand.map (I := boundedInstructionSet w L B r)
    (J := instructionSet w B r) (op := id) (test := id) (state := id) ops (fun _ _ => Iff.rfl) h

/-- Weaken the address bound `L₁` to any `L₂ ≥ L₁`. -/
theorem mono_bound {w L₁ L₂ : ℕ} {c : Code B r} {x : Data r} {m : ProbComp (Data r × ℕ)}
    (hL : L₁ ≤ L₂) (h : ExecRandBounded w L₁ c x m) : ExecRandBounded w L₂ c x m := by
  induction h with
  | skip => exact Cslib.Program.ExecRand.skip
  | op hb ho => exact .op (hb.mono hL) ho
  | rand hf => exact .rand hf
  | seq _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.seq ih₁ ih₂
  | branch_pos hc _ ih => exact Cslib.Program.ExecRand.branch_pos hc ih
  | branch_neg hc _ ih => exact Cslib.Program.ExecRand.branch_neg hc ih
  | loop_exit hc => exact Cslib.Program.ExecRand.loop_exit hc
  | loop_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loop_iter hc ih₁ ih₂
  | loopUntil_exit hc => exact Cslib.Program.ExecRand.loopUntil_exit hc
  | loopUntil_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loopUntil_iter hc ih₁ ih₂

/-- Embed a deterministic frontier-bounded execution `ExecBoundedExact` as a point-mass
`ExecRandBounded`. -/
theorem of_execBoundedExact {w L n : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecBoundedExact w L c x y n) :
    ExecRandBounded w L c x (pure (y, n)) := by
  apply Cslib.Program.Exec.execRand h
  rintro (o | draw) x y he
  · exact congrArg (Option.map pure) he
  · contradiction

/-- Prepend a register-only deterministic `Exec` onto an `ExecRandBounded`. -/
theorem seq_of_exec_regOnly {w L n₁ : ℕ} {c₁ c₂ : Code B r} {x y : Data r}
    {m₂ : ProbComp (Data r × ℕ)} (hc₁ : IsRegOnlyCode c₁) (h₁ : Exec w c₁ x y n₁)
    (h₂ : ExecRandBounded w L c₂ y m₂) :
    ExecRandBounded w L (.seq c₁ c₂) x ((fun z => (z.1, n₁ + z.2)) <$> m₂) := by
  have hseq := ExecRandBounded.seq (of_execBoundedExact (.of_exec_regOnly hc₁ h₁))
    (m₂ := fun _ => m₂) fun z hz => by
      supp_cases hz
      exact h₂
  simpa only [pure_bind, ← bind_pure_comp] using hseq

/-- A `rand` instruction followed by a frontier-bounded deterministic `ExecBoundedExact` suffix. -/
theorem rand_seq_det {w L : ℕ} {dst src : Fin r} {a : ℕ} {c₂ : Code B r} {x : Data r}
    {f : Fin (a + 1) → Data r} {n : ℕ}
    (hs : x.regs src = a) (hfit : Fits w a)
    (h₂ : ∀ k : Fin (a + 1), ExecBoundedExact w L c₂ (x.set dst k.val) (f k) n) :
    ExecRandBounded w L (.seq (.rand dst src) c₂) x (do
      let k ← ProbComp.unifFin a
      pure (f k, 1 + n)) := by
  classical
  subst hs
  let m₂ : Data r → ProbComp (Data r × ℕ) := fun d =>
    if h : d.regs dst < x.regs src + 1 then pure (f ⟨d.regs dst, h⟩, n) else pure (d, 0)
  simpa only [m₂, bind_assoc, pure_bind, Data.set_regs, Function.update_self, Fin.is_lt,
    ↓reduceDIte] using ExecRandBounded.seq (ExecRandBounded.rand (L := L) (dst := dst) hfit)
      (m₂ := m₂) fun z hz => by
      supp_cases hz with ⟨k, rfl⟩
      simp only [m₂, Data.set_regs, Function.update_self, k.isLt, ↓reduceDIte]
      exact of_execBoundedExact (h₂ k)

/-- Rename registers in an `ExecRandBounded` execution along an injective map `f`. -/
theorem rename {r' w L : ℕ} {f : Fin r → Fin r'} (hf : f.Injective)
    {c : Code B r} {x : Data r'} {m : ProbComp (Data r × ℕ)}
    (h : ExecRandBounded w L c (x.comap f) m) :
    ExecRandBounded w L (c.rename f) x ((fun z => (z.1.extend f x, z.2)) <$> m) := by
  have ops (o : GenericOp B r) (a : Data r) (m : ProbComp (Data r))
      (he : evalBoundedRandOp w L o a = some m) :
      evalBoundedRandOp w L (GenericOp.rename f o) (a.extend f x) =
        some ((fun y => y.extend f x) <$> m) := by
    rcases o with o | draw
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hb, hy⟩ := boundedInstructionSet_eval_eq_some.mp hy
      have hb' : (o.rename f).BoundedAccess L (a.extend f x) :=
        (Op.boundedAccess_rename_iff o _).mpr (by simpa only [Data.comap_extend hf] using hb)
      have hy' : (o.rename f).eval w (a.extend f x) = some (y.extend f x) := by
        simp [Op.eval_rename hf, Data.comap_extend hf, hy, Data.extend_extend hf]
      simp only [GenericOp.rename, Sum.map_inl, evalBoundedRandOp, map_pure]
      exact congrArg (Option.map pure) (boundedInstructionSet_eval_eq_some.mpr ⟨hb', hy'⟩)
    · change evalGenericOp w (GenericOp.rename f (.inr draw : GenericOp B r)) _ = _
      change evalGenericOp w (.inr draw : GenericOp B r) a = some m at he
      rw [evalGenericOp_rename hf, Data.comap_extend hf, he]
      simp [Data.extend_extend hf]
  have tests (t : Cond r) (a : Data r) : (t.rename f).Holds (a.extend f x) ↔ t.Holds a := by
    rw [Cond.holds_rename, Data.comap_extend hf]
  simpa only [Code.rename, Data.extend_comap hf] using Cslib.Program.ExecRand.map
    (J := boundedInstructionSet w L B r') (state := fun a : Data r => a.extend f x) ops tests h

end ExecRandBounded

end Cslib.WordRAM
