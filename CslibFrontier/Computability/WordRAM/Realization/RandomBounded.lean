/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Realization.RandomCost
import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
import Mathlib.Data.Fintype.Fin

/-!
# Frontier-bounded realization of memory clients with private coins

`RealizesRandBounded` strengthens `RealizesRand` by pairing its `ExecRandLaw` conclusion with an
`ExecRandBounded` witness whose address bound is
`pathMax (p d) (fun _ s' => s'.frontier) (memoryState frontier x)`, the worst-case final frontier
across all supported coin paths of `p d` from the entry memory (rather than each individual path's
own final frontier register). Because `ExecRand.unique` identifies the computation tree of any
`ExecRandBounded` witness with that of `ExecRandLaw`, every combinator reuses the existing
`Realizes.Witness.toRand`, `RealizesRand.coinWitness`, `RealizesRand.Witness.bind`, and
`RealizesRand.Spec.iterate` law proofs directly and discharges only the frontier-access bound.
When every supported outcome preserves the entry frontier, `pathMax_le_iff` collapses the bound to
`x.regs frontier`.

## Main definitions

* `Cslib.WordRAM.Realization.RealizesRand.SpecBounded`: emitter-level frontier-bounded randomized
  realization contract strengthening `RealizesRand.Spec`.
* `Cslib.WordRAM.Realization.RealizesRandBounded`: uniform frontier-bounded realization of a
  `ProbOracleComp Memory.Op.Result` family.

## Main results

* `Cslib.WordRAM.Realization.RealizesRand.SpecBounded.toSpec`,
  `Cslib.WordRAM.Realization.RealizesRandBounded.toRealizesRand`: erase the frontier-access bound
  back to `RealizesRand.Spec` and `RealizesRand`.
* `Cslib.WordRAM.Realization.RealizesBounded.toRandBounded`: lift a deterministic
  `RealizesBounded` certificate with zero `rand` calls.
* `Cslib.WordRAM.Realization.RealizesRandBounded.coin`,
  `Cslib.WordRAM.Realization.RealizesRandBounded.bind`,
  `Cslib.WordRAM.Realization.RealizesRandBounded.iterate`: uniform coin draw, shared-bank
  sequencing, and runtime-bounded loop realization.
* `Cslib.WordRAM.Realization.RealizesRandBounded.consequence`,
  `Cslib.WordRAM.Realization.RealizesRandBounded.congr`,
  `Cslib.WordRAM.Realization.RealizesRandBounded.reindex`: domain/budget weakening, transport along
  pointwise equal clients, and input-register rewiring.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {B : Basis} {δ α β : Type} {k l m : ℕ}

/-- Frontier-bounded randomized execution contract strengthening `RealizesRand.Spec`: in addition
to `ExecRandLaw`, every native `load` and `store` accesses an address strictly below
`pathMax (p d) (fun _ s' => s'.frontier) (memoryState frontier x)`, the worst-case final frontier
across all supported coin paths of `p d` (not each path's own `y.regs frontier`). -/
@[expose] def RealizesRand.SpecBounded (B : Basis) (p : δ → ProbOracleComp Memory.Op.Result α)
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → Memory.State → Prop) (time calls : δ → Memory.State → ℕ) (n C : ℕ)
    (emit : ∀ {r : ℕ}, (frontier : Fin r) → (Fin k → Fin r) →
      (Fin (l + n + 1) → Fin r) → Code B r) : Prop :=
  ∀ {r : ℕ} (frontier : Fin r) (src : Fin k → Fin r)
    (tmp : Fin (l + n + 1) → Fin r),
    Function.Injective tmp → (∀ i j, src i ≠ tmp j) →
    (∀ j, tmp j ≠ frontier) → (∀ i, src i ≠ frontier) →
    ¬(emit frontier src tmp).ReadsWidth ∧
    ∀ (w : ℕ) (d : δ) (x : Data r), x.Bounded w → x.regs ∘ src = input d →
      safe w d (memoryState frontier x) →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid (memoryState frontier x)
        (p d) →
      ExecRandLaw w (emit frontier src tmp) x
        (fun y => ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i)
        (C * (time d (memoryState frontier x) + 1)) (calls d (memoryState frontier x))
        (fun y => (fun i : Fin l => y.regs (tmp (Fin.castAdd (n + 1) i)),
          memoryState frontier y))
        (((Memory.spec w).toRandomized.withCoins.run (p d) (memoryState frontier x)).map
          fun (a, s) => (output a, s)) ∧
      ∃ m, ExecRandBounded w
        (pathMax (p d) (fun _ s' => s'.frontier) (memoryState frontier x))
        (emit frontier src tmp) x m

/-- Uniform frontier-bounded realization of a family of memory clients with private coins,
certifying `RealizesRand` together with an `ExecRandBounded` witness strictly below the worst-case
final frontier `pathMax (p d) (fun _ s' => s'.frontier) (memoryState frontier x)` across all
supported coin paths (not each path's own `y.regs frontier`). -/
@[expose] def RealizesRandBounded (B : Basis) (p : δ → ProbOracleComp Memory.Op.Result α)
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (safe : ℕ → δ → Memory.State → Prop) (time calls : δ → Memory.State → ℕ) : Prop :=
  ∃ n C : ℕ, ∃ emit, RealizesRand.SpecBounded B p input output safe time calls n C emit

/-- Erase the frontier-access bound from `RealizesRand.SpecBounded` back to `RealizesRand.Spec`. -/
theorem RealizesRand.SpecBounded.toSpec
    {p : δ → ProbOracleComp Memory.Op.Result α} {input : δ ↪ (Fin k → ℕ)}
    {output : α ↪ (Fin l → ℕ)} {safe : ℕ → δ → Memory.State → Prop}
    {time calls : δ → Memory.State → ℕ} {n C : ℕ}
    {emit : ∀ {r : ℕ}, (frontier : Fin r) → (Fin k → Fin r) →
      (Fin (l + n + 1) → Fin r) → Code B r}
    (he : RealizesRand.SpecBounded B p input output safe time calls n C emit) :
    RealizesRand.Spec B p input output safe time calls n C emit :=
  fun frontier src tmp hi hd hf hs =>
    let ⟨hnw, hrun⟩ := he frontier src tmp hi hd hf hs
    ⟨hnw, fun w d x hx hin hsafe hv => (hrun w d x hx hin hsafe hv).1⟩

private theorem support_of_execRandLaw {r w L T R : ℕ} {γ : Type}
    {c : Code B r} {x : Data r} {P : Data r → Prop} {f : Data r → γ} {μ : PMF γ}
    {m : ProbComp (Data r × ℕ)} (hlaw : ExecRandLaw w c x P T R f μ)
    (hb : ExecRandBounded w L c x m) {z : Data r × ℕ} (hz : z ∈ m.support) : P z.1 := by
  obtain ⟨m', hm', _, hsup, _⟩ := hlaw
  obtain rfl : m = m' := hb.toExecRand.unique hm'
  exact (hsup z hz).1

private theorem pathMax_bind_le_right {w : ℕ} {p : ProbOracleComp Memory.Op.Result α}
    {q : α → ProbOracleComp Memory.Op.Result β} {s s' : Memory.State} {a : α}
    (hmem : (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support) :
    pathMax (q a) (fun _ t => t.frontier) s' ≤
      pathMax (p >>= q) (fun _ t => t.frontier) s :=
  (pathMax_le_iff (w := w)).mpr fun _ _ ht =>
    le_pathMax (w := w) (g := fun _ t => t.frontier) <| by
      rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
      exact ⟨(a, s'), hmem, ht⟩

private theorem pathMax_bind_le_left (p : ProbOracleComp Memory.Op.Result α)
    (q : α → ProbOracleComp Memory.Op.Result β) (s : Memory.State) :
    pathMax p (fun _ t => t.frontier) s ≤
      pathMax (p >>= q) (fun _ t => t.frontier) s := by
  have hfr : ∀ (r : ProbOracleComp Memory.Op.Result β) (u : Memory.State),
      u.frontier ≤ pathMax r (fun _ t => t.frontier) u := by
    intro r
    induction r with
    | pure _ => exact fun _ => le_rfl
    | liftBind o k ih =>
      intro u
      cases o with
      | inl n =>
        exact (ih (0 : Fin (n + 1)) u).trans
          (Finset.le_sup (f := fun i : Fin (n + 1) => pathMax (k i) (fun _ t => t.frontier) u)
            (Finset.mem_univ (0 : Fin (n + 1))))
      | inr o =>
        have hstep : u.frontier ≤ (Memory.step u o).1.frontier := by
          cases o <;> dsimp only [Memory.step] <;> omega
        exact hstep.trans (ih (Memory.step u o).2 (Memory.step u o).1)
  exact (pathMax_le_iff (w := 0)).mpr fun a s' hmem =>
    (hfr (q a) s').trans (pathMax_bind_le_right hmem)

/-- Lift a deterministic `RealizesBounded` certificate to `RealizesRandBounded` with zero `rand`
calls, reusing the same emitter and exchange constant. -/
theorem RealizesBounded.toRandBounded {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)}
    {output : α ↪ (Fin l → ℕ)} {safe : ℕ → δ → Memory.State → Prop}
    {work : δ → Memory.State → ℕ} (h : RealizesBounded B p input output safe work) :
    RealizesRandBounded B (fun d => OracleComp.liftRight (p d)) input output safe
      (fun d s => memoryCost (p d) s + work d s) (fun _ _ => 0) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, fun frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hlaw⟩ := (Realizes.Witness.toRand
    ⟨n, C, emit, Realizes.SpecBounded.toSpec he⟩).code_spec frontier src tmp hi hd hf hs
  obtain ⟨_, hrun⟩ := he frontier src tmp hi hd hf hs
  refine ⟨hnw, fun w d x hx hin hsafe hv => ⟨hlaw w d x hx hin hsafe hv, ?_⟩⟩
  have hv' := ((Memory.spec w).demonicValid_iff_validHistory_runClient _ (p d)).mp
    (StateTransitionSpec.toRandomized_demonicValid_iff.mp
      (RandomizedSpec.demonicValid_liftRight_iff.mp hv))
  obtain ⟨y, ⟨t, _, hy⟩, hm, -, -⟩ := hrun w d x hx hin hsafe hv'
  have hmem : ((Memory.spec w).clientResult (memoryState frontier x) (p d),
      (Memory.spec w).clientState (memoryState frontier x) (p d)) ∈
      ((Memory.spec w).toRandomized.withCoins.run (OracleComp.liftRight (p d))
        (memoryState frontier x)).support := by
    rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have hle : y.regs frontier ≤
      pathMax (OracleComp.liftRight (p d)) (fun _ s' => s'.frontier) (memoryState frontier x) :=
    (congrArg Memory.State.frontier hm).le.trans
      (le_pathMax (w := w) (g := fun _ s' => s'.frontier) hmem)
  exact ⟨pure (y, t), (ExecRandBounded.of_execBoundedExact hy).mono_bound hle⟩

namespace RealizesRandBounded

section Core

variable {p : δ → ProbOracleComp Memory.Op.Result α} {input : δ ↪ (Fin k → ℕ)}
  {output : α ↪ (Fin l → ℕ)} {safe : ℕ → δ → Memory.State → Prop}
  {time calls : δ → Memory.State → ℕ}

/-- Erase the frontier-access bound back to `RealizesRand`. -/
theorem toRealizesRand (h : RealizesRandBounded B p input output safe time calls) :
    RealizesRand B p input output safe time calls :=
  let ⟨n, C, emit, he⟩ := h
  ⟨n, C, emit, he.toSpec⟩

/-- Strengthen the visible domain and enlarge the time and `rand` budgets on it. -/
theorem consequence {safe' : ℕ → δ → Memory.State → Prop} {time' calls' : δ → Memory.State → ℕ}
    (h : RealizesRandBounded B p input output safe time calls)
    (hsafe : ∀ w d s, (∀ i, Fits w (input d i)) → Memory.WellFormed w s → safe' w d s →
      safe w d s ∧ time d s ≤ time' d s ∧ calls d s ≤ calls' d s) :
    RealizesRandBounded B p input output safe' time' calls' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, fun frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hrun⟩ := he frontier src tmp hi hd hf hs
  refine ⟨hnw, fun w d x hx hin hsafe' hv => ?_⟩
  obtain ⟨hs₀, htime, hcalls⟩ := hsafe w d _
    (fun i => congrFun hin i ▸ hx.1 (src i)) (wellFormed_memoryState hx) hsafe'
  obtain ⟨hlaw, hb⟩ := hrun w d x hx hin hs₀ hv
  exact ⟨hlaw.mono (fun _ h => h) (Nat.mul_le_mul_left C (Nat.add_le_add_right htime 1)) hcalls, hb⟩

/-- Pointwise equal clients have the same frontier-bounded certificates. -/
theorem congr {p' : δ → ProbOracleComp Memory.Op.Result α}
    (h : RealizesRandBounded B p input output safe time calls) (hp : ∀ d, p d = p' d) :
    RealizesRandBounded B p' input output safe time calls :=
  funext hp ▸ h

/-- Rewire a frontier-bounded randomized certificate's inputs by a fixed index map. -/
theorem reindex {ε : Type} (h : RealizesRandBounded B p input output safe time calls)
    (f : ε → δ) (env : ε ↪ (Fin m → ℕ)) (ix : Fin k → Fin m)
    (hw : ∀ e i, input (f e) i = env e (ix i)) :
    RealizesRandBounded B (fun e => p (f e)) env output
      (fun w e s => safe w (f e) s) (fun e s => time (f e) s) (fun e s => calls (f e) s) :=
  let ⟨n, C, emit, he⟩ := h
  ⟨n, C, fun frontier src tmp => emit frontier (src ∘ ix) tmp,
    fun frontier src tmp hi hd hf hs =>
      let ⟨hnw, hrun⟩ := he frontier (src ∘ ix) tmp hi (fun i j => hd (ix i) j) hf
        (fun i => hs (ix i))
      ⟨hnw, fun w e x hx hin hsafe hv =>
        hrun w (f e) x hx (funext fun i => (congrFun hin (ix i)).trans (hw e i).symm) hsafe hv⟩⟩

end Core

/-- Drawing uniformly from `[0, n]` for a live word `n` is one `rand` instruction accessing no
memory. -/
theorem coin (input : δ ↪ (Fin k → ℕ)) (i : Fin k) :
    RealizesRandBounded B
      (fun d => Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin (input d i)))
      input (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True)
      (fun _ _ => 1) (fun _ _ => 1) :=
  let W := RealizesRand.coinWitness (B := B) input i
  ⟨0, 1, W.code, fun frontier src tmp hi hd hf hs =>
    let ⟨hnw, hlaw⟩ := W.code_spec frontier src tmp hi hd hf hs
    ⟨hnw, fun w d x hx hin hsafe hv =>
      ⟨hlaw w d x hx hin hsafe hv, _, ExecRandBounded.rand (hx.1 (src i))⟩⟩⟩

/-- Shared-bank sequential composition of frontier-bounded randomized certificates, reusing
`RealizesRand.Witness.bind` for the law and cost bounds. -/
theorem bind {p : δ → ProbOracleComp Memory.Op.Result α}
    {q : δ × α → ProbOracleComp Memory.Op.Result β}
    {input : δ ↪ (Fin k → ℕ)} {answer : α ↪ (Fin l → ℕ)} {output : β ↪ (Fin m → ℕ)}
    {safeP : ℕ → δ → Memory.State → Prop} {safeQ : ℕ → δ × α → Memory.State → Prop}
    {timeP callsP : δ → Memory.State → ℕ} {timeQ callsQ : δ × α → Memory.State → ℕ}
    (hP : RealizesRandBounded B p input answer safeP timeP callsP)
    (hQ : RealizesRandBounded B q (appendWords input answer) output safeQ timeQ callsQ)
    (T R : δ → Memory.State → ℕ) :
    RealizesRandBounded B (fun d => p d >>= fun a => q (d, a)) input output
      (fun w d s => safeP w d s ∧ ∀ a s',
        (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (p d) s).support →
          safeQ w (d, a) s' ∧ timeQ (d, a) s' ≤ T d s ∧ callsQ (d, a) s' ≤ R d s)
      (fun d s => timeP d s + T d s + 1) (fun d s => callsP d s + R d s) := by
  obtain ⟨n₁, C₁, emitP, heP⟩ := hP
  obtain ⟨n₂, C₂, emitQ, heQ⟩ := hQ
  let W := RealizesRand.Witness.bind ⟨n₁, C₁, emitP, heP.toSpec⟩
    ⟨n₂, C₂, emitQ, heQ.toSpec⟩ T R
  refine ⟨l + max n₁ n₂, max C₁ C₂, W.code, fun {r} frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hlaw⟩ := W.code_spec frontier src tmp hi hd hf hs
  let left : Fin (m + n₂ + 1) → Fin (m + (l + max n₁ n₂) + 1) := bindSharedLeft
  let right : Fin (l + n₁ + 1) → Fin (m + (l + max n₁ n₂) + 1) := bindSharedRight
  obtain ⟨hright, hleft, hnextDisjoint, hnextFrontier⟩ := bindShared_layout hi hd hf hs
  let nextSrc : Fin (k + l) → Fin r :=
    Fin.append src (fun i => tmp (right (Fin.castAdd (n₁ + 1) i)))
  obtain ⟨_, hrunP⟩ := heP frontier src (tmp ∘ right) hright
    (fun i j => hd i (right j)) (fun j => hf (right j)) hs
  obtain ⟨_, hrunQ⟩ := heQ frontier nextSrc (tmp ∘ left) hleft hnextDisjoint
    (fun j => hf (left j)) hnextFrontier
  refine ⟨hnw, fun w d x hx hin hsafe hv => ⟨hlaw w d x hx hin hsafe hv, ?_⟩⟩
  let s := memoryState frontier x
  let D := (Memory.spec w).toRandomized.withCoins
  obtain ⟨hvP, hvQ⟩ := StateTransitionSpec.DemonicValid.of_bind
    (show D.toSpec.DemonicValid s ((p d).bind fun a => q (d, a)) from hv)
  obtain ⟨hlawP, m₁, hb₁⟩ := hrunP w d x hx hin hsafe.1 hvP
  refine ⟨_, ExecRandBounded.seq
    (hb₁.mono_bound (pathMax_bind_le_left (p d) (fun a => q (d, a)) s))
    (m₂ := codeComp w (emitQ frontier nextSrc (tmp ∘ left))) fun z hz => ?_⟩
  obtain ⟨⟨hframe, hzb⟩, hzsup⟩ :=
    support_of_execRandLaw ((hlawP.withBounded hx).withSupport) hb₁ hz
  obtain ⟨⟨a, s'⟩, hmem, hzeq⟩ := (PMF.mem_support_map_iff _ _ _).mp hzsup
  have hzout : (fun i : Fin l => z.1.regs ((tmp ∘ right) (Fin.castAdd (n₁ + 1) i))) = answer a :=
    (congrArg Prod.fst hzeq).symm
  have hzs : memoryState frontier z.1 = s' := (congrArg Prod.snd hzeq).symm
  have hinQ : z.1.regs ∘ nextSrc = appendWords input answer (d, a) :=
    bindShared_appendWords hin hframe hd hs (congrFun hzout)
  obtain ⟨hsafeQ, -, -⟩ := hsafe.2 a s' hmem
  obtain ⟨tr, hrun⟩ := D.exists_clientRun_of_mem_support hvP hmem
  obtain ⟨_, m₂, hb₂⟩ := hrunQ w (d, a) z.1 hzb hinQ (hzs ▸ hsafeQ) (hzs ▸ hvQ a s' tr hrun)
  rw [hzs] at hb₂
  rw [hb₂.toExecRand.codeComp_eq]
  exact hb₂.mono_bound (pathMax_bind_le_right hmem)

/-- Frontier-bounded realization of a runtime-bounded randomized loop, reusing
`RealizesRand.Spec.iterate` on `loopEmit` for the law and cost bounds. -/
theorem iterate {σ : Type} (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d n a, loop d (n + 1) a = body (d, a) >>= loop d n)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (T R : (δ × σ) × ℕ → Memory.State → ℕ)
    (h : RealizesRandBounded .exact body (appendWords input output) output safe time calls) :
    RealizesRandBounded .exact (fun ((d, a), fuel) => loop d fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d j a) s).support →
          safe w (d, b) s' ∧ time (d, b) s' ≤ T ((d, a), fuel) s ∧
            calls (d, b) s' ≤ R ((d, a), fuel) s)
      (fun ((d, a), fuel) s => fuel * (T ((d, a), fuel) s + 1))
      (fun ((d, a), fuel) s => fuel * R ((d, a), fuel) s) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨l + n + 3, C + l + 5, loopEmit emit, fun {r} frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hlaw⟩ := RealizesRand.Spec.iterate input output hzero hsucc T R he.toSpec
    frontier src tmp hi hd hf hs
  obtain ⟨_, hrun⟩ := loopEmit_instantiate emit he hi hd hf hs
  refine ⟨hnw, fun w ⟨⟨d₀, a₀⟩, fuel⟩ x hx hin hsafe hv =>
    ⟨hlaw w ((d₀, a₀), fuel) x hx hin hsafe hv, ?_⟩⟩
  let T₀ := T ((d₀, a₀), fuel) (memoryState frontier x)
  let R₀ := R ((d₀, a₀), fuel) (memoryState frontier x)
  let L := pathMax (loop d₀ fuel a₀) (fun _ t => t.frontier) (memoryState frontier x)
  let ctr := tmp (counterSlot l n)
  let zero := tmp (zeroSlot l n)
  let tail : Code .exact r :=
    .seq (copyBank (fun i : Fin l => tmp (bodySlot (Fin.castAdd (n + 1) i)))
        (fun i => tmp (stateSlot i)) zero)
      (.seq (.op (.const (tmp (oneSlot l n)) 1)) (.op (.exactBin .sub ctr ctr (tmp (oneSlot l n)))))
  have key : ∀ j a s y,
      RealizesRand.LoopInv input output loop safe time calls frontier src tmp w d₀ T₀ R₀ x j a s y →
      pathMax (loop d₀ j a) (fun _ t => t.frontier) s ≤ L →
      ∃ mL, ExecRandBounded w L (.loop (.lt zero ctr) (loopBody emit frontier src tmp)) y mL := by
    intro j
    induction j with
    | zero =>
      intro a s y hI _
      exact ⟨_, ExecRandBounded.loop_exit fun hc =>
        Nat.not_lt_zero _ (lt_of_lt_of_eq (Cond.holds_lt.mp hc) hI.ctr_eq)⟩
    | succ j ih =>
      intro a s y hI hL
      rw [hsucc] at hL
      obtain ⟨hsafe₀, -, -, hvB, hvL, hbody⟩ :=
        RealizesRand.loopBody_law hzero hsucc hi hd hf hs he.toSpec hI
      obtain ⟨hlawB, mB, hbB⟩ := hrun w (d₀, a) y hI.bounded
        (regs_comp_append_eq_appendWords input output hI.env_eq hI.state_eq)
        (hI.mem_eq ▸ hsafe₀) (hI.mem_eq ▸ hvB)
      rw [hI.mem_eq] at hbB
      have hbBody : ExecRandBounded w L (loopBody emit frontier src tmp) y _ :=
        ExecRandBounded.seq
          (hbB.mono_bound ((pathMax_bind_le_left (body (d₀, a)) (loop d₀ j) s).trans hL))
          (m₂ := codeComp w tail) fun u hu => by
            obtain ⟨huf, hub⟩ := support_of_execRandLaw (hlawB.withBounded hI.bounded) hbB hu
            obtain ⟨y', ⟨_, _, ht⟩, -⟩ := loopBody_tail frontier tmp hi hf w j hub hI.ctr_eq huf
            have htb := ExecRandBounded.of_execBoundedExact (L := L)
              (.of_exec_regOnly (c := tail) ⟨copyBank_isRegOnlyCode _ _ _, trivial, trivial⟩ ht)
            rwa [htb.toExecRand.codeComp_eq]
      have hcond : (Cond.lt zero ctr).Holds y := Cond.holds_lt.mpr
        (lt_of_eq_of_lt hI.zero_eq (lt_of_lt_of_eq (Nat.succ_pos j) hI.ctr_eq.symm))
      refine ⟨_, ExecRandBounded.loop_iter hcond hbBody
        (m₂ := codeComp w (.loop (.lt zero ctr) (loopBody emit frontier src tmp))) fun y' hy' => ?_⟩
      obtain ⟨b, s', hmem, hI'⟩ :=
        RealizesRand.loop_step_inv hsucc hI.good hvL (support_of_execRandLaw hbody hbBody hy')
      obtain ⟨mL, hbL⟩ := ih b s' y'.1 hI' ((pathMax_bind_le_right hmem).trans hL)
      rwa [hbL.toExecRand.codeComp_eq]
  obtain ⟨x₁, x₂, z, ⟨_, _, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩, hzb, hzm, hze, hzs, hzc, hzz, hzf⟩ :=
    loopEmit_entry input output hi hd hf hx hin
  obtain ⟨mL, hbL⟩ := key fuel a₀ _ z ⟨hzb, hzm, hze, hzs, hzc, hzz, hsafe, hv, hzf⟩ le_rfl
  exact ⟨_, ExecRandBounded.seq_of_exec_regOnly (copyBank_isRegOnlyCode _ _ _) h₁
    (ExecRandBounded.seq_of_exec_regOnly (c₁ := .op (.copy _ _)) trivial h₂
      (ExecRandBounded.seq_of_exec_regOnly (c₁ := .op (.const _ _)) trivial h₃ hbL))⟩

end RealizesRandBounded

end Cslib.WordRAM.Realization

end
