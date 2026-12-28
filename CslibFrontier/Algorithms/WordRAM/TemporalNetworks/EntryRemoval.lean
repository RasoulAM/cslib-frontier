/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Solve
public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Instance
import CslibFrontier.Computability.WordRAM.InputArray
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Removing redundant entries of a dispatchable network with one search for each time-point

This file gives a fixed program for the word RAM that finds a smallest dispatchable network that is
equivalent to a given one with uncertain durations, within `C (n E + n² (log n + 1) + 1)`
instructions for `n` time-points and `E` finite requirements and waits (`numEntries`). Only links
may fix distances between time-points (`ExtendedSTNU.OnlyLinksFix`). Links may have one possible
duration. The output lists the requirements and the waits that are left. The links do not change,
and the output does not repeat them.

## Main definitions

* `Instance`: a network that meets the conditions, with its code and a bound for its words.
* `Instance.output`: the network that is left.
* `numEntries`: the number of finite requirements and waits. Unlike `ExtendedSTNU.size`, it also
  counts requirements from a time-point to itself.

## Main results

* `exists_shrink_program`: the program and its running time.
* `Instance.output_spec`: what is left is irredundant and equivalent to the input, and no
  equivalent dispatchable network has fewer entries.

## The algorithm

Links with one possible duration join time-points to groups. The program first finds the earliest
time-point of every group (`STNU.roots`) and moves the nonnegative requirements there
(`ExtendedSTNU.flatten`). Then it tests every requirement and every wait once, and removes the
redundant ones, as `ExtendedSTNU.shrink` does.

A test of `shrink` computes shortest paths again. The program computes its tables once. One run of
Dijkstra's algorithm with a Fibonacci heap for each time-point gives the distances along nonnegative
entries, in time `O(E + n log n)` each. Two more tables follow from these: the longest
that a shortest path between two time-points can get, and the same for the waits. The tables do not
change when a redundant entry is removed, and with them the first steps of the paths decide a test
(`ExtendedSTNU.IsDispatchable.quickShrink_eq`).

## Relation to the source

Hunsberger and Posenato [HunsbergerPosenato2024Minimal] compute the longest shortest paths with
stand-in entries, in up to `k` rounds for `k` links (Algorithm 2, p. 294). This program uses no
stand-in entries. It finishes one time-point after the other, each time one whose negative entries
lead to finished ones only. They also remove entries in another way, with the help of the stand-in
entries (Algorithm 1, p. 294; Algorithm 3, p. 295, for the waits), and state the time `O(k n³)`.
Here bounds, times and durations are integers, where the source has real numbers. Each bound takes
one word, every instruction costs one, and the constant `C` is not given. That only links fix
distances is an assumption of this file, for the program as well as for `Instance.output_spec`; the
source does not have it.

The source assumes that least durations are strictly below the greatest ones. Here they may be
equal, and the first phase of the program is for that case. The source has a related step: it moves
edges to one representative of each set of time-points at fixed distances (p. 294). Here only links
with one possible duration form groups, and only nonnegative requirements move. Because of this
phase the output can have requirements that the input does not have.

For `m` constraints, Hunsberger and Posenato [HunsbergerPosenato2025Better] state the time
`O(m n + n² k + n² log n)` for a later algorithm, for real numbers and without the assumption on
fixed distances. That algorithm is not formalized here. There are at most `k n` waits, so with `m`
requirements the bound here is of the same form.

## References

* [HunsbergerPosenato2024Minimal]
* [HunsbergerPosenato2025Better]
-/

public section

namespace Cslib.Algorithms.WordRAM.EntryRemoval

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)

/-- A dispatchable network with numbered time-points and links and integers as bounds, that
satisfies the conditions of `Good`. -/
structure Instance where
  /-- The number of time-points. -/
  n : ℕ
  /-- The number of contingent links. -/
  m : ℕ
  /-- The network. -/
  net : ExtendedSTNU (Fin n) (Fin m) ℤ
  /-- The network is dispatchable and well-formed, and only links fix distances. -/
  good : Good net

namespace Instance
variable (I : Instance)

/-- The network without its waits, as an input of the program for dynamic controllability. -/
@[expose] def toSTNU : TemporalNetworks.Instance where
  n := I.n
  m := I.m
  net := I.net.toSTNU
  wellFormed := I.good.wellFormed.toWellFormed.weaklyWellFormed

/-- The input: the network without its waits, and then the waits row by row, with `1` for `⊤`. -/
@[expose] def encode : List ℕ := I.toSTNU.encode ++ grid fun i k => encodeDist (I.net.wait i k)

/-- The largest absolute value of a finite bound. -/
@[expose] def maxAbs : ℕ :=
  max I.toSTNU.maxAbs
    (Finset.univ.sup fun e : Fin I.n × Fin I.m => ((I.net.wait e.1 e.2).untopD 0).natAbs)

/-- A bound for all words that the program uses. It is cubic in `n` because each search takes new
cells, so the addresses get that large. -/
@[expose] def wordBound : ℕ :=
  5 * (I.n * (I.n * I.n)) + 14 * (I.n * I.n) + 3 * (I.n * I.m) + 19 * I.n + 4 * I.m +
    16 * (I.n * (I.n * I.maxAbs)) + 8 * (I.n * I.maxAbs) + 8 * I.maxAbs + 9

/-- The network that is left when the nonnegative requirements have been moved to the first
time-points of the groups and every entry has been tested once. -/
@[expose] def output : ExtendedSTNU (Fin I.n) (Fin I.m) ℤ :=
  ExtendedSTNU.shrink (List.finRange I.n) (entries I.n I.m) (flat I.net)

/-- The output is irredundant and equivalent to the input, and no equivalent dispatchable network
has fewer entries. In an `Instance` only links fix distances. -/
theorem output_spec :
    I.net.IsEquivalent I.output ∧ I.output.IsIrredundant ∧
      ∀ N : ExtendedSTNU (Fin I.n) (Fin I.m) ℤ, I.net.IsEquivalent N → N.IsDispatchable →
        I.output.size ≤ N.size := by
  obtain ⟨hD, hN, hfix⟩ := I.good
  have hr := groupRoots_isRooting hD hN
  have := hD.quickShrink_flatten hN (List.mem_finRange ·) hfix hr (es := entries I.n I.m)
    fun e _ => mem_entries e
  obtain ⟨he, hF⟩ := hD.flatten hN hr
  dsimp only at this
  rwa [hF.quickShrink_eq hN.flatten (List.mem_finRange ·) (he.onlyLinksFix hfix) (hr.isFlat hN)
    (hr.congr rfl rfl rfl rfl)] at this

theorem length_encode : I.encode.length = I.n * I.n + 4 * I.m + 2 + I.n * I.m := by
  rw [encode, List.length_append, TemporalNetworks.Instance.length_encode, length_grid]
  rfl

private theorem bd_of_natAbs_le {v : WithTop ℤ} {b : ℕ} (h : (v.untopD 0).natAbs ≤ b) :
    Bd b v := by
  rintro z rfl
  change z.natAbs ≤ b at h
  omega

private theorem netBd : NetBd I.net I.maxAbs := by
  have h₁ := le_max_left I.toSTNU.maxAbs
    (Finset.univ.sup fun e : Fin I.n × Fin I.m => ((I.net.wait e.1 e.2).untopD 0).natAbs)
  have h₂ (k : Fin I.m) : max (I.net.lower k).natAbs (I.net.upper k).natAbs ≤ I.maxAbs :=
    ((Finset.le_sup (f := fun k => max (I.net.lower k).natAbs (I.net.upper k).natAbs)
      (Finset.mem_univ k)).trans (le_max_right _ _)).trans h₁
  exact
  { req i j := bd_of_natAbs_le (((Finset.le_sup
      (f := fun e : Fin I.n × Fin I.n => ((I.net.req e.1 e.2).untopD 0).natAbs)
      (Finset.mem_univ (i, j))).trans (le_max_left _ _)).trans h₁)
    wait i k := bd_of_natAbs_le ((Finset.le_sup
      (f := fun e : Fin I.n × Fin I.m => ((I.net.wait e.1 e.2).untopD 0).natAbs)
      (Finset.mem_univ (i, k))).trans (le_max_right _ _))
    lower k := bd_of_natAbs_le ((le_max_left _ _).trans (h₂ k))
    upper k := bd_of_natAbs_le ((le_max_right _ _).trans (h₂ k)) }

/-- The input fits when `wordBound` does. -/
theorem inputFits_encode {w : ℕ} (hw : Fits w I.wordBound) : InputFits w I.encode := by
  have hm : I.m ≤ I.n := I.toSTNU.m_le_n
  have h₁ := I.toSTNU.inputFits_encode (w := w) (hw.of_le (by
    have : I.toSTNU.maxAbs ≤ I.maxAbs := le_max_left _ _
    change I.n * I.n + 11 * I.n + 2 * I.toSTNU.maxAbs + 5 ≤ _
    unfold wordBound; omega))
  have hl := I.length_encode
  rw [encode, List.length_append, length_grid] at hl
  refine InputFits.flatMap_finRange _ _ (hw.of_le (by rw [hl, wordBound]; omega)) h₁.2 fun i k => ?_
  have := (I.netBd.wait i k).encode_le
  exact hw.of_le (by unfold wordBound; dsimp only; omega)

private theorem input {w : ℕ} (hw : Fits w I.wordBound) :
    Input w I.net (Memory.State.init I.encode) := by
  have hlen := I.length_encode
  have hin := I.inputFits_encode hw
  have hf : Fits w (I.encode.length + 1) := hw.of_le (by rw [hlen, wordBound]; omega)
  have hl := TemporalNetworks.Instance.length_encode I.toSTNU
  have hl' : I.toSTNU.encode.length = I.n * I.n + 4 * I.m + 2 := hl
  -- the cells of the network without its waits
  have lo {a : ℕ} (ha : a + 1 ≤ I.n * I.n + 4 * I.m + 2) :
      (Memory.State.init I.encode).mem (a + 1) =
        (Data.init I.toSTNU.encode : Data 0).mem (a + 1) := by
    change (Data.init I.encode : Data 0).mem (a + 1) = _
    rw [Data.init_mem_succ, Data.init_mem_succ, encode, List.getD_append _ _ _ _ (by omega)]
  have lo' {a b : ℕ} (h : a = b) (ha : 0 < a) (hb : a ≤ I.n * I.n + 4 * I.m + 2) :
      (Memory.State.init I.encode).mem a = (Data.init I.toSTNU.encode : Data 0).mem b := by
    subst h
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    exact lo hb
  exact
  { fit := (Memory.wellFormed_init hin hf).mem_fits
    fr := by change I.encode.length + 1 = _; omega
    req i j := by
      have := cell_lt i.isLt j.isLt
      exact (lo' (by change _ = i.val * I.n + j.val + 3; omega) (by omega) (by omega)).trans
        (I.toSTNU.init_req i j)
    act k := by
      have := k.isLt
      exact (lo' (by change _ = I.n * I.n + 3 + k.val; omega) (by omega) (by omega)).trans
        (I.toSTNU.init_act k)
    tgt k := by
      have := k.isLt
      exact (lo' (by change _ = I.n * I.n + 3 + I.m + k.val; omega) (by omega) (by omega)).trans
        (I.toSTNU.init_tgt k)
    low k := by
      have := k.isLt
      exact (lo' (by change _ = I.n * I.n + 3 + I.m + I.m + k.val; omega) (by omega)
        (by omega)).trans (I.toSTNU.init_lower k)
    upp k := by
      have := k.isLt
      exact (lo' (by change _ = I.n * I.n + 3 + I.m + I.m + I.m + k.val; omega) (by omega)
        (by omega)).trans (I.toSTNU.init_upper k)
    wait i k := by
      refine Eq.trans ?_ (Data.init_mem_flatMap_finRange (r := 0) I.toSTNU.encode
        (fun i k => encodeDist (I.net.wait i k)) i k)
      change (Data.init I.encode : Data 0).mem _ = (Data.init I.encode : Data 0).mem _
      congr 1; omega }

end Instance

/-- **Removing redundant entries, one search for each time-point.** There is a fixed word-RAM
program, with a constant `C`, that computes the requirements and waits of `Instance.output` within
`C (n E + n² (log n + 1) + 1)` instructions for `n` time-points and `E` finite requirements and
waits, at every word width that fits `Instance.wordBound`. In an `Instance` only links fix
distances. The output words are the requirements and the waits, without the links, which stay the
same. By `Instance.output_spec` the network that is left has the fewest entries among all equivalent
dispatchable networks. -/
theorem exists_shrink_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      prog.ComputesListInTime (fun _ (I : Instance) => I.encode)
        (fun I _ => C * (I.n * numEntries I.net + I.n ^ 2 * (Nat.log 2 I.n + 1) + 1))
        (fun I w => Fits w I.wordBound) fun I => netWords I.output := by
  obtain ⟨r, C, pc, prog, hnw, frontier, _, run⟩ :=
    realizes_shrinkProg.exists_standard_basis_init_program_state_from_words 0
  refine ⟨r, 901 * C + 1, prog, hnw, fun I w hw hin => ?_⟩
  have hlen := I.length_encode
  have hI := I.input hw
  have hfr := hI.fr
  obtain ⟨hsafe, hspec⟩ := shrinkProg_triple hI (M := I.maxAbs)
    ⟨hw.of_le (by unfold Instance.wordBound; omega)⟩ (hw.of_le (by
      rw [hfr]
      unfold allPairsEnd pairsEnd wsSize Instance.wordBound
      simp only [Nat.mul_add, Nat.mul_left_comm I.n 5, Nat.mul_left_comm I.n 2, Nat.mul_one]
      omega)) I.netBd I.good
  have hlayout : ∀ j : Fin 2, I.encode.getD j.val 0 = WordEncoding.encode (I.n, I.m) j := by
    rintro ⟨_ | _ | _, h⟩
    · rfl
    · rfl
    · omega
  obtain ⟨y, t, hr, hhalt, hm, _, hcost⟩ :=
    run w (I.n, I.m) I.encode hlayout (show 2 ≤ I.encode.length by omega) (hw.of_le (by
      rw [hlen, Instance.wordBound]; omega)) hin hsafe hspec.validHistory
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init I.encode)
      (shrinkProg (I.n, I.m))).mem := congrArg Memory.State.mem hm
  refine ⟨t + 1, ⟨⟨pc, y⟩, t, _, hr, hhalt, hymem ▸ hspec.post.1, hspec.post.2, rfl⟩, ?_⟩
  have hmc := (framedTriple_iff_realization.mp hspec).2.1
  change _ ≤ (901 * C + 1) * shrinkCost I.net
  have hpos : 1 ≤ shrinkCost I.net := Nat.le_add_left _ _
  have hpoly : memoryCost (shrinkProg (I.n, I.m)) (Memory.State.init I.encode) + 0 + 1 ≤
      901 * shrinkCost I.net := by omega
  have hmul := Nat.mul_le_mul_left C hpoly
  nlinarith only [hcost, hmul, hpos]

end Cslib.Algorithms.WordRAM.EntryRemoval
