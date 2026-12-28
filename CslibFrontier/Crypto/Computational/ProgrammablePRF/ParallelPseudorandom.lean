/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Parallel
public import CslibFrontier.Crypto.Computational.ProgrammablePRF.Pseudorandom
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelEfficiency
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Pseudorandomness of the parallel construction (Figure 7)

The construction of Figure 7 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025]
(`Cslib.Crypto.ProgrammablePRF.parallel`) is pseudorandom when the one-bit scheme is: the output
is `ℓout` independent pseudorandom bits XORed with a fixed pad. No theorem of the paper states
this and no proof shows it: the proof in Appendix B.2 covers privacy only. The paper still calls
the construction a PRF (the caption of Figure 7; Corollary 5.4, "there exists a PRF"), Section 4.1
describes a PPPRF informally as a PRF with programming, and Section 6 assumes the pseudorandomness
of these PPPRFs (Claims C.1 and C.3).

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_pseudorandom`: pseudorandomness of Figure 7.

## Proof

A hybrid over the copies. Hybrid `j` answers a valid point with `j` bits of a lazily sampled
uniform function followed by the bits of `ℓout - j` fresh copies XORed with a fresh pad; hybrid `0`
is the real experiment and hybrid `ℓout` the ideal one. The reduction draws a hop index `j` below
`ℓout` by bounded rejection sampling with `λ` attempts (`parallelHopIndex`, the index of the
privacy proof; on failure it outputs `false`) and simulates hybrid `j` with its oracle as copy
`j`: against a fresh master key this is hybrid `j`, and against a uniform bit, which XORed with
the pad bit stays uniform, hybrid `j + 1`. Averaging over `j`
(`Cslib.Crypto.Game.advantage_hybrid_interval_le`) bounds the advantage by `ℓout` times the
reduction's advantage plus `2^-λ` for the failed draws. The reduction is uniform strict oracle PPT:
each call of its handler returns at most `j + ℓout` bits and adds at most one entry of `j` bits
to its cache.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Corollary 5.4; Appendix B, Figure 7.
-/

public section

namespace Cslib.Crypto

namespace ProgrammablePRF

open Probability Turing.MultiTapeTM
open scoped NNReal

variable {MasterKey ProgKey : Type}

/-! ### Caches and words -/

section Auxiliary

open BitString

/-- Association-list caches of function oracles. -/
private abbrev Cache := List (List Bool × List Bool)

/-- Merge two caches with the same keys in the same order, combining the values with `f`. -/
private def mergeCache (f : List Bool → List Bool → List Bool) : Cache → Cache → Cache
  | (k, r) :: c, (_, w) :: e => (k, f r w) :: mergeCache f c e
  | _, _ => []

/-- Two caches with the same keys miss together, their merge misses with them, and otherwise it
holds the combined value. -/
private theorem lookup_mergeCache (f : List Bool → List Bool → List Bool) (x : List Bool) :
    ∀ c e : Cache, c.map Prod.fst = e.map Prod.fst →
      (c.lookup x = none ↔ e.lookup x = none) ∧
        (c.lookup x = none → (mergeCache f c e).lookup x = none) ∧
        ∀ r w, c.lookup x = some r → e.lookup x = some w →
          (mergeCache f c e).lookup x = some (f r w)
  | [], [], _ => by simp [mergeCache]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (k, r) :: c, (k', w) :: e, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hk, hce⟩ := h
    subst hk
    have ih := lookup_mergeCache f x c e hce
    by_cases hx : x = k
    · subst hx
      simp [List.lookup, mergeCache]
    · have hx' : (x == k) = false := by simpa using hx
      simpa [List.lookup, mergeCache, hx'] using ih

/-- A word followed by a two-word XOR of width `m + 1`: the first XOR bit moves to the word. -/
private theorem append_listXor_cons {k m : ℕ} (hk : k = m + 1) (r u pad : List Bool) (b p : Bool) :
    r ++ listXor k [b :: u, p :: pad] = (r ++ [b ^^ p]) ++ listXor m [u, pad] := by
  subst hk
  simp [listXor, List.range_succ_eq_map, Function.comp_def]

/-- XOR of no bits is the empty word. -/
private theorem listXor_zero (words : List (List Bool)) : listXor 0 words = [] := by
  simp [listXor]

/-- A uniform word followed by a uniform bit, shifted by a fixed bit, is a uniform word. -/
private theorem uniformList_bind_snoc_xor {β : Type} (j : ℕ) (p : Bool) (F : List Bool → β) :
    ((uniformList j).bind fun s => (uniformList 1).bind fun w =>
      PMF.pure (F (s ++ [w.headD false ^^ p]))) = (uniformList (j + 1)).map F := by
  have hone : uniformList 1 = (PMF.uniformOfFintype Bool).map fun b => [b] := by
    rw [uniformList_succ 0, uniformList_zero]
    simp only [PMF.pure_map]
    rfl
  have hbit : (uniformList 1).map (fun w => w.headD false ^^ p) =
      PMF.uniformOfFintype Bool := by
    rw [hone, PMF.map_comp]
    cases p <;> simp only [Function.comp_def, List.headD_cons, Bool.xor_false, Bool.xor_true]
    · exact PMF.map_id _
    · exact Probability.PMF.uniformOfFintype_map_equiv (Function.Involutive.toPerm _ Bool.not_not)
  rw [uniformList_snoc j, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← hbit]
  simp [PMF.map, PMF.bind_bind, Function.comp_def]

/-- The law of a run against a stateless oracle, as a `runWith` with the unit state. -/
private theorem eval_run_eq_runWith {α : Type} (A : FunctionOracleComp Unit α)
    (O : Unit × List Bool → ProbComp (List Bool)) :
    ProbComp.eval (A.run O) =
      (ProbOracleComp.runWith (fun q => StateT.lift (ProbComp.eval (O q))) A ()).map
        Prod.fst := by
  rw [ProbOracleComp.runWith_lift, PMF.map_comp, ProbOracleComp.eval_run,
    OracleComp.evalWith_eq_interpret]
  exact (PMF.map_id _).symm

end Auxiliary

/-! ### The hybrids over the copies -/

section Hybrids

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)

/-- The oracle of hybrid `j`. On a valid point, the first `j` output bits are a lazily sampled
uniform `j`-bit function and the remaining `outLen n - j` bits are the bits of the copies with
master keys `keys` XORed with the pad `pad`; other words receive `[]`. -/
private noncomputable def hybridOracle (n j : ℕ) (keys : List MasterKey) (pad : List Bool)
    (request : Unit × List Bool) (cache : Cache) : PMF (List Bool × Cache) :=
  if P.valid n request.2 then
    (memoize (fun _ => BitString.uniformList j) request.2 cache).map fun rc =>
      (rc.1 ++ BitString.listXor (outLen n - j) [evalBits P n request.2 keys, pad], rc.2)
  else PMF.pure ([], cache)

/-- Hybrid `j`: fresh master keys for the `outLen n - j` real copies, a fresh pad for their bits,
and an empty cache for the first `j` bits. -/
private noncomputable def hybrid (adversary : OracleDistinguisher) (n j : ℕ) : Game :=
  (ProbComp.eval (OracleComp.replicate (outLen n - j) (P.gen n))).bind fun keys =>
    (BitString.uniformList (outLen n - j)).bind fun pad =>
      (ProbOracleComp.runWith (hybridOracle P outLen n j keys pad) (adversary n []) []).map
        Prod.fst

/-- Hybrid `0` is the real experiment of Figure 7: a cache of `0`-bit words carries no
information. -/
private theorem eval_prfRealGame_eq_hybrid_zero (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval ((P.parallel outLen).prfRealGame adversary n) =
      hybrid P outLen adversary n 0 := by
  simp only [prfRealGame, parallel, hybrid, Nat.sub_zero, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun keys => congrArg _ (funext fun pad => ?_))
  rw [eval_run_eq_runWith]
  symm
  refine ProbOracleComp.runWith_map_fst_of_invariant (hybridOracle P outLen n 0 keys pad) _
    (fun _ => ()) (fun c : Cache => ∀ entry ∈ c, entry.2 = []) ?_ ?_ (adversary n []) []
    (by simp)
  · intro q c hc a c' hmem
    simp only [hybridOracle] at hmem
    split_ifs at hmem with hq
    · obtain ⟨rc, hrc, hrc'⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      have hc' : c' = rc.2 := (congrArg Prod.snd hrc').symm
      rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hrc with ⟨_, hs⟩ | ⟨_, hv, hs⟩
      · rw [hc', hs]
        exact hc
      · rw [hc', hs]
        simp only [BitString.uniformList_zero, PMF.support_pure, Set.mem_singleton_iff] at hv
        intro entry he
        rcases List.mem_cons.mp he with rfl | he
        · exact hv
        · exact hc entry he
    · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact hmem.2 ▸ hc
  · intro q c hc
    simp only [hybridOracle, Nat.sub_zero, StateT.lift, rhl_inline]
    split_ifs with hq
    · cases hlook : c.lookup q.2 with
      | some v =>
        have hv : v = [] := by
          obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp hlook
          exact hc (q.2, v) (by simp)
        rw [memoize_of_some _ _ _ _ hlook, hv]
        simp [PMF.pure_map, evalBits, hq]
      | none =>
        rw [memoize_of_none _ _ _ hlook]
        simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, evalBits, hq]
    · simp [hq]

/-- The last hybrid is the ideal experiment of Figure 7: all `outLen n` bits are one lazily
sampled uniform function. -/
private theorem eval_prfIdealGameOn_eq_hybrid_last (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (P.parallel outLen).valid (P.parallel outLen).outLen
      adversary n) = hybrid P outLen adversary n (outLen n) := by
  simp only [hybrid, Nat.sub_self, OracleComp.replicate_zero, ProbComp.eval_pure, PMF.pure_bind,
    BitString.uniformList_zero]
  rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
  congr 2
  funext q c
  simp only [hybridOracle, Nat.sub_self, listXor_zero, List.append_nil, parallel,
    eval_cachedSamplerOracle,
    BitString.eval_sampleList, cachedDistOracle]
  split_ifs
  · exact (PMF.map_id _).symm
  · rfl

/-! ### The hop reduction -/

/-- The handler of hop `j`. On a valid point it reads the first `j` output bits from its own lazily
sampled uniform `j`-bit function, asks its oracle for the bit of copy `j`, computes the copies
with master keys `keys` itself, and XORs the last `outLen n - j` bits with the pad `pad`; other
words receive `[]`. -/
private noncomputable def hopHandler (n j : ℕ) (keys : List MasterKey) (pad : List Bool)
    (request : Unit × List Bool) : StateT Cache (FunctionOracleComp Unit) (List Bool) :=
    fun cache =>
  if P.valid n request.2 then do
    let rc ← ProbOracleComp.sample (cachedRandomFunctionOracle (P.valid n) j request.2 cache)
    let word ← ProbOracleComp.query request
    pure (rc.1 ++ BitString.listXor (outLen n - j)
      [word.headD false :: evalBits P n request.2 keys, pad], rc.2)
  else pure ([], cache)

/-- The caller of the hop handler: the security parameter, the hop index, the master keys of the
copies above the hop and the pad. -/
private abbrev HopCaller (MasterKey : Type) := ℕ × ℕ × List MasterKey × List Bool

/-- The adversary run against the hop handler of a caller from an empty cache, with the final
cache. -/
private noncomputable def hopSim (adversary : OracleDistinguisher) (c : HopCaller MasterKey) :
    FunctionOracleComp Unit (Bool × Cache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (hopHandler P outLen c.1 c.2.1 c.2.2.1 c.2.2.2)) (adversary c.1 [])).run []

/-- Hop `j` of the reduction: master keys for the copies above `j`, a pad for the copies from
`j` on, and the adversary run against `hopHandler` from an empty cache. -/
private noncomputable def hopRun (adversary : OracleDistinguisher) (n j : ℕ) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (OracleComp.replicate (outLen n - (j + 1)) (P.gen n))
  let pad ← ProbOracleComp.sample (BitString.sampleList (outLen n - j))
  Prod.fst <$> hopSim P outLen adversary (n, j, keys, pad)

/-- The reduction to pseudorandomness of the one-bit scheme: draw a hop index `j` below
`outLen n` (`parallelHopIndex`, bounded rejection sampling with `n` attempts; on failure it
outputs `false`) and run hop `j`. -/
private noncomputable def hopReduction (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => do
    let j ← ProbOracleComp.sample (parallelHopIndex outLen n)
    if j < outLen n then hopRun P outLen adversary n j else pure false

/-- The hop simulation run against an external oracle is one `runWith` on the joint state of the
simulation's cache and the oracle. -/
private theorem runWith_hopSim {Ext : Type} (outer : Unit × List Bool → Ext → PMF (List Bool × Ext))
    (H : Unit × List Bool → StateT Cache (FunctionOracleComp Unit) (List Bool))
    (A : FunctionOracleComp Unit Bool) (e : Ext) :
    (ProbOracleComp.runWith outer (Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) H) A).run []) e).map
        Prod.fst =
    (ProbOracleComp.runWith (fun q st => (ProbOracleComp.runWith outer ((H q).run st.1)
      st.2).map fun x => (x.1.1, x.1.2, x.2)) A ([], e)).map Prod.fst := by
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp, PMF.map_comp]
  congr 1

/-- **Real side of hop `j`.** Against the master key of a fresh copy, hop `j` is hybrid `j`. -/
private theorem eval_hopRun_real (adversary : OracleDistinguisher) {n j : ℕ}
    (hj : j < outLen n) :
    ((ProbComp.eval (P.gen n)).bind fun key => ProbComp.eval ((hopRun P outLen adversary n j).run
      fun request => pure (if P.valid n request.2 then P.eval n key request.2 else []))) =
      hybrid P outLen adversary n j := by
  have hsplit : outLen n - j = outLen n - (j + 1) + 1 := by omega
  rw [hybrid, hsplit, OracleComp.replicate_succ, ← hsplit]
  simp only [pmf_norm]
  peel_binds key
  rw [eval_run_eq_runWith]
  simp only [hopRun, hopSim, ProbOracleComp.runWith_sample_bind, PMF.map_bind,
    BitString.eval_sampleList]
  peel_binds keys pad
  rw [runWith_hopSim]
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _ Prod.fst (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) ?_ (adversary n []) ([], ()) trivial
  rintro q ⟨c, u⟩ -
  simp only [hopHandler, StateT.run]
  split_ifs with hq
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, cachedRandomFunctionOracle,
      cachedSamplerOracle, ProbComp.eval_memoize, BitString.eval_sampleList, hq, ↓reduceIte,
      StateT.lift, hybridOracle, evalBits, List.map_cons, rhl_inline]
    simp [PMF.map, Function.comp_def]
  · simp [hybridOracle, hq]

/-- On the ideal side of hop `j`, the hop's own cache and the oracle's cache keep the same keys. -/
private theorem hopIdeal_keys (hbit : ∀ n, P.outLen n = 1) {n j : ℕ} {keys : List MasterKey}
    {pad : List Bool} (q : Unit × List Bool) {c e : Cache} (hce : c.map Prod.fst = e.map Prod.fst)
    {a : List Bool} {c' e' : Cache}
    (hmem : (a, c', e') ∈ ((ProbOracleComp.runWith (fun q e => ProbComp.eval
      (cachedRandomFunctionOracle (P.valid n) (P.outLen n) q.2 e))
      ((hopHandler P outLen n j keys pad q).run c) e).map fun x => (x.1.1, x.1.2, x.2)).support) :
    c'.map Prod.fst = e'.map Prod.fst := by
  simp only [hopHandler, StateT.run] at hmem
  split_ifs at hmem with hq
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, cachedRandomFunctionOracle,
      cachedSamplerOracle, ProbComp.eval_memoize, BitString.eval_sampleList, hq, hbit,
      ↓reduceIte, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def] at hmem
    supp_cases hmem with ⟨rc, hrc, we, hwe, -, rfl, rfl⟩
    have hiff := (lookup_mergeCache (fun r _ => r) q.2 c e hce).1
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hrc with
        ⟨hc1, hs1⟩ | ⟨hc1, -, hs1⟩ <;>
      rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hwe with
        ⟨he1, hs2⟩ | ⟨he1, -, hs2⟩
    · simpa [hs1, hs2] using hce
    · exact absurd (hiff.2 he1) (by simp [hc1])
    · exact absurd (hiff.1 hc1) (by simp [he1])
    · simp [hs1, hs2, hce]
  · simp only [ProbOracleComp.runWith_pure, PMF.pure_map] at hmem
    supp_cases hmem with ⟨-, rfl, rfl⟩
    exact hce

/-- **Ideal side of hop `j`.** Against a lazily sampled uniform one-bit function, hop `j` is hybrid
`j + 1`: its own `j`-bit cache and the oracle's one-bit cache, shifted by the first pad bit, are
one lazily sampled `(j + 1)`-bit function. -/
private theorem eval_hopRun_ideal (hbit : ∀ n, P.outLen n = 1) (adversary : OracleDistinguisher)
    {n j : ℕ} (hj : j < outLen n) :
    (ProbOracleComp.runWith (fun q e => ProbComp.eval
      (cachedRandomFunctionOracle (P.valid n) (P.outLen n) q.2 e))
      (hopRun P outLen adversary n j) []).map Prod.fst = hybrid P outLen adversary n (j + 1) := by
  have hsplit : outLen n - j = outLen n - (j + 1) + 1 := by omega
  simp only [hopRun, hopSim, ProbOracleComp.runWith_sample_bind, PMF.map_bind,
    BitString.eval_sampleList, hybrid]
  peel_binds keys
  rw [hsplit, BitString.uniformList_succ, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  drop_uniform with p
  peel_binds pad
  rw [runWith_hopSim]
  refine ProbOracleComp.runWith_map_fst_of_invariant _ _
    (fun st => mergeCache (fun r w => r ++ [w.headD false ^^ p]) st.1 st.2)
    (fun st => st.1.map Prod.fst = st.2.map Prod.fst)
    ?_ ?_ (adversary n []) ([], []) rfl
  · exact fun q ⟨_, _⟩ hce _ ⟨_, _⟩ hmem => hopIdeal_keys P outLen hbit q hce hmem
  rintro q ⟨c, e⟩ hce
  simp only [hopHandler, StateT.run]
  split_ifs with hq
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, cachedRandomFunctionOracle,
      cachedSamplerOracle, ProbComp.eval_memoize, BitString.eval_sampleList, hq, hbit,
      ↓reduceIte, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, hybridOracle]
    have hkeys := lookup_mergeCache (fun r w => r ++ [w.headD false ^^ p]) q.2 c e hce
    cases hc : c.lookup q.2 with
    | some r =>
      obtain ⟨w, he⟩ : ∃ w, e.lookup q.2 = some w := by
        cases he : e.lookup q.2 with
        | none => exact absurd (hkeys.1.2 he) (by simp [hc])
        | some w => exact ⟨w, rfl⟩
      rw [memoize_of_some _ _ _ _ hc, memoize_of_some _ _ _ _ he,
        memoize_of_some _ _ _ _ (hkeys.2.2 r w hc he)]
      simp [append_listXor_cons hsplit]
    | none =>
      have he : e.lookup q.2 = none := hkeys.1.1 hc
      rw [memoize_of_none _ _ _ hc, memoize_of_none _ _ _ he, memoize_of_none _ _ _ (hkeys.2.1 hc)]
      simp only [mergeCache, append_listXor_cons hsplit, rhl_inline]
      exact uniformList_bind_snoc_xor j p fun v =>
        (v ++ BitString.listXor (outLen n - (j + 1)) [evalBits P n q.2 keys, pad],
          (q.2, v) :: mergeCache (fun r w => r ++ [w.headD false ^^ p]) c e)
  · simp [hybridOracle, hq]

/-- The real experiment of the one-bit scheme against the reduction averages hybrid `j` over the
hop index `j`. -/
private theorem eval_hopReduction_real (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (P.prfRealGame (hopReduction P outLen adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (outLen n) n)).bind fun j? =>
        j?.elim (PMF.pure false) (hybrid P outLen adversary n) := by
  simp only [prfRealGame, hopReduction, parallelHopIndex, rhl_inline]
  rhl_swap left x to_front
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simpa only [Option.getD_some, Option.elim_some, hj, ↓reduceIte] using
      eval_hopRun_real P outLen adversary hj

/-- The ideal experiment of the one-bit scheme against the reduction averages hybrid `j + 1` over
the hop index `j`. -/
private theorem eval_hopReduction_ideal (hbit : ∀ n, P.outLen n = 1)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn P.valid P.outLen (hopReduction P outLen adversary) n) =
      (ProbComp.eval (ProbComp.sampleUniformInterval (outLen n) n)).bind fun j? =>
        j?.elim (PMF.pure false) fun j => hybrid P outLen adversary n (j + 1) := by
  rw [prfIdealGameOn, ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [hopReduction, parallelHopIndex, ProbOracleComp.runWith_sample_bind, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simpa only [Option.getD_some, Option.elim_some, hj, ↓reduceIte] using
      eval_hopRun_ideal P outLen hbit adversary hj

/-- The advantage against Figure 7 is at most `outLen n` times the advantage of the hop reduction
against the one-bit scheme, plus `2^-n` for the failed draws of the hop index. -/
private theorem advantage_parallel_le_hop (hbit : ∀ n, P.outLen n = 1)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval ((P.parallel outLen).prfRealGame adversary n))
        (ProbComp.eval (prfIdealGameOn (P.parallel outLen).valid (P.parallel outLen).outLen
          adversary n)) ≤
      outLen n * Game.advantage (ProbComp.eval (P.prfRealGame (hopReduction P outLen adversary) n))
        (ProbComp.eval (prfIdealGameOn P.valid P.outLen (hopReduction P outLen adversary) n)) +
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_prfRealGame_eq_hybrid_zero, eval_prfIdealGameOn_eq_hybrid_last,
    eval_hopReduction_real, eval_hopReduction_ideal P outLen hbit]
  exact Game.advantage_hybrid_interval_le (outLen n) n (hybrid P outLen adversary n)

end Hybrids

/-! ### Efficiency of the reduction -/

section Certificates

/-- The first bit of a word is the first bit of its one-bit prefix. -/
private theorem getD_take_one (l : List Bool) : (l.take 1).getD 0 false = l.headD false := by
  cases l <;> rfl

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
  {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}

/-- Encoding of `HopCaller`: unary parameter and hop index, framed list of master keys, and the
pad. -/
private abbrev encHopCaller (encMasterKey : MasterKey ↪ List Bool) :
    HopCaller MasterKey ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd (encList encMasterKey) encBits))

/-- `hopHandler` reads only the first bit of its oracle's reply. -/
private theorem hopHandler_eq_take (n j : ℕ) (keys : List MasterKey) (pad : List Bool)
    (request : Unit × List Bool) (cache : Cache) :
    hopHandler P outLen n j keys pad request cache =
      if P.valid n request.2 then do
        let rc ← ProbOracleComp.sample
          (cachedSamplerOracle (P.valid n) (BitString.sampleList j) request.2 cache)
        let word ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), request.2)
        pure (rc.1 ++ BitString.listXor (outLen n - j)
          [word.getD 0 false :: evalBits P n request.2 keys, pad], rc.2)
      else pure ([], cache) := by
  simp only [hopHandler, cachedRandomFunctionOracle, bind_map_left, getD_take_one]

/-- The hop handler is strict oracle PPT. -/
private theorem isOraclePPTOn_hopHandler (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encHopCaller encMasterKey) (encFinEnum Unit)
        (encMemoCache encBits encBits)) (encProd encBits (encMemoCache encBits encBits))
      (fun x : HopCaller MasterKey × (Unit × List Bool) × Cache =>
        hopHandler P outLen x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) := by
  have hevalBits := computableInPolyTime_evalBits P hP
  simp only [hopHandler_eq_take]
  realize_ppt

/-- The simulation of the hop is strict oracle PPT: each handler call returns at most
`j + outLen n` bits and adds one cache entry of a request and `j` bits. -/
private theorem isOraclePPTOn_hopSim (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) {adversary : OracleDistinguisher}
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPTOn (encHopCaller encMasterKey) (encProd encBool (encMemoCache encBits encBits))
      (hopSim P outLen adversary) := by
  have hhandler := isOraclePPTOn_hopHandler P outLen hP houtLen
  apply hA.run_interpret_preprocess_open
    (prepare := fun c : HopCaller MasterKey => (c.1, ([] : List Bool)))
    (initial := fun _ => ([] : Cache))
    (resources := fun c word => 4 * word.length + 3 * c.2.1 + outLen c.1 + 3)
    (by polytime) hhandler (ComputableInPolyTime.const _)
    (fun c cache => ∀ entry ∈ cache, (encBits entry.2).length ≤ c.2.1) (fun _ => by simp)
    (by polytime)
  rintro ⟨n, j, keys, pad⟩ ⟨⟨⟩, x⟩ cache hcache result hresult
  rw [hopHandler_eq_take] at hresult
  dsimp only at hcache hresult ⊢
  split_ifs at hresult with hx
  · supp_cases hresult with ⟨rc, hrc, word, -, rfl⟩
    change rc ∈ OracleComp.support _ at hrc
    rw [ProbOracleComp.support_sample] at hrc
    simp only [cachedSamplerOracle, ite_eq_left hx, ProbComp.eval_memoize] at hrc
    obtain ⟨hreply, hcache', hgrowth⟩ := memoize_call_size_le encBits encBits
      (fun _ => ProbComp.eval (BitString.sampleList j)) x cache j hcache
      (fun value hvalue => by
        rw [BitString.eval_sampleList] at hvalue
        simpa only [encBits_apply] using (BitString.length_of_mem_support_uniformList hvalue).le)
      rc hrc
    simp only [encBits_apply] at hreply hgrowth
    refine ⟨hcache', ?_, ?_⟩
    · simp only [List.length_append, BitString.length_listXor]
      omega
    · dsimp only
      omega
  · rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    exact ⟨hcache, Nat.zero_le _, Nat.le_add_right _ _⟩

/-- The hop reduction is uniform strict oracle PPT. -/
private theorem isOraclePPT_hopReduction (hP : P.IsPPT encMasterKey encProgKey)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) {adversary : OracleDistinguisher}
    (hA : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (hopReduction P outLen adversary) := by
  have hidx := isPPTOn_parallelHopIndex outLen (input := encUnary) (param := fun n => n)
    (by fun_prop) houtLen
  have hsim := isOraclePPTOn_hopSim P outLen hP houtLen hA
  realize_ppt [hopReduction, hopRun]

end Certificates

/-- **Pseudorandomness of Figure 7**: if the one-bit scheme `P` is strict PPT and pseudorandom,
then `parallel P outLen` is pseudorandom for every number of output bits computable in polynomial
time from the unary security parameter.

Lengths and error: the valid points are those of `P` and there are `outLen n` output bits. The
advantage of an adversary is at most `outLen n` times the advantage of a reduction against `P`
plus `2^-n`, negligible since `outLen` is polynomially bounded. The paper calls Figure 7 a PRF
(its caption and Corollary 5.4) but states this property in no theorem and does not prove it. -/
theorem parallel_pseudorandom (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
    {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}
    (hP : P.IsPPT encMasterKey encProgKey) (hbit : ∀ n, P.outLen n = 1)
    (hprf : P.Pseudorandom) (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    (P.parallel outLen).Pseudorandom := by
  have houtPoly : PolynomiallyBounded outLen := houtLen.polynomiallyBounded
  intro adversary hA
  have hB := hprf (hopReduction P outLen adversary)
    (isOraclePPT_hopReduction P outLen hP houtLen hA)
  negligible using advantage_parallel_le_hop P outLen hbit adversary

end ProgrammablePRF

end Cslib.Crypto
