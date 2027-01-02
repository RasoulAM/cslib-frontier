/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Computability.Streaming.Distinctness
import CslibFrontier.DataStructure.CountMin.LinearHash
import CslibFrontier.DataStructure.CountMin.Program
import Mathlib.Tactic.NormNum

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Streaming and Sketching" =>
%%%
tag := "streaming-and-sketching"
%%%

A frequency sketch processes updates while keeping a table of counters. A query estimates how
much weight an item has received. Count-Min provides a useful first example: its estimate is
always at least the true frequency, and independently sampled hash rows bound the probability
of a large overestimate.

This chapter uses weighted insertions. An event `(x, c)` adds the natural number `c` to item `x`;
the stream is a `List (X × ℕ)`. The list describes the input to the correctness theorem. The
stored table contains only counters, and {name}`Cslib.DataStructure.CountMin.update` can process
one new event from the current table.

Two streams with the same counters can disagree about whether every item is distinct. See
{ref "streaming-duplicates"}[Can a sketch detect duplicates?].

```
import CslibFrontier.Computability.Streaming.Communication
import CslibFrontier.Computability.Streaming.Distinctness
import CslibFrontier.DataStructure.CountMin.LinearHash
import CslibFrontier.DataStructure.CountMin.Program
import Mathlib.Tactic.NormNum

open Cslib.DataStructure.CountMin
```

```lean -show
open Cslib.DataStructure.CountMin
```

# Updates and Queries
%%%
tag := "count-min-updates"
%%%

{name}`Cslib.DataStructure.CountMin.Table` `d w` is a vector of `d` rows, each with `w`
natural-number counters. A hash bank `h : Fin d → X → Fin w` selects one bucket per row for each
item. An update adds its weight to those buckets. {name}`Cslib.DataStructure.CountMin.run` folds
the update function over the stream,
starting from zero. A query takes the minimum of its addressed counters, so queries require
at least one row.

Here two rows hash the low and high bits of four possible items. Item `3` is absent from the
stream, and the other three items have different weights.

```lean
def exampleHash (r : Fin 2) (x : Fin 4) : Fin 2 :=
  if r = 0 then ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
  else ⟨x.val / 2, by omega⟩

def exampleStream : List (Fin 4 × ℕ) := [(0, 2), (1, 3), (2, 5)]

example : (run exampleHash exampleStream).toList.map Vector.toList =
    [[7, 3], [5, 5]] := by
  decide

example : List.ofFn (fun x : Fin 4 =>
    estimate exampleHash (run exampleHash exampleStream) x) =
      [5, 3, 5, 3] := by
  decide
```

The true frequencies are `2, 3, 5, 0`. Collisions increase the estimates for items `0` and `3`.
An absent item can therefore have a positive estimate. The deterministic guarantee is
{name}`Cslib.DataStructure.CountMin.frequency_le_estimate_run`:

```lean
example (x : Fin 4) : frequency exampleStream x ≤
    estimate exampleHash (run exampleHash exampleStream) x :=
  frequency_le_estimate_run exampleHash exampleStream x
```

# Merging Streams
%%%
tag := "count-min-merging"
%%%

Tables computed with the same hash bank merge by adding corresponding counters.
{name}`Cslib.DataStructure.CountMin.run_append` identifies this operation with processing the
concatenated streams. The equality concerns the whole table; taking minima does not make point
estimates additive.

```lean
example : merge (run exampleHash [(0, 2)])
    (run exampleHash [(1, 3), (2, 5)]) = run exampleHash exampleStream := by
  decide
```

For online processing, {name}`Cslib.DataStructure.CountMin.run_append_singleton` identifies
appending one event to the input with applying one update to the current table.

# Randomness and Accuracy
%%%
tag := "count-min-accuracy"
%%%

The random choice is a seed for each hash row. A two-universal family bounds the collision
probability of any two distinct items by the reciprocal of the number of buckets. Count-Min
needs independent row seeds as well: the guarantee samples a uniform tuple of seeds, rather
than reusing one seed across all rows.

For a stream and query fixed before sampling, let `M` be
{name}`Cslib.DataStructure.CountMin.mass` of the stream and let `f` be the queried frequency. The
theorem {name}`Cslib.DataStructure.CountMin.dens_estimate_error_le` bounds the probability that
the estimate exceeds `f + ε * M` by `(w * ε)⁻¹ ^ d`, for positive `ε`, `w`, and `d`.
{name}`Cslib.DataStructure.CountMin.dens_estimate_error_le_inv_two_pow` specializes this to
`2⁻ᵈ` when `2 ≤ w * ε`. With four buckets, three rows, and `ε = 1/2`, the bound is `1/8`.
Zero total weight is included and gives an identically zero table.

The concrete family {name}`Cslib.DataStructure.CountMin.indexedHash` hashes `n`-bit items to
`2^m` buckets using a binary matrix with `m` rows. Its collision guarantee is
{name}`Cslib.DataStructure.CountMin.isTwoUniversal_indexedHash`. Each row of the sketch needs a
separate matrix seed with `m * n` bits.

{name}`Cslib.DataStructure.CountMin.sampleSketch` is a `ProbComp` program that calls a supplied
seed sampler independently for each row, then processes the stream. Its result stores the seeds
and counter table; later queries must use the same hash family. The evaluation theorem assumes
that one call to the sampler is exactly uniform.
{name}`Cslib.DataStructure.CountMin.sampleQuery` constructs a sketch and returns one fixed query,
and {name}`Cslib.DataStructure.CountMin.sampleQuery_error_le_inv_two_pow` proves the same failure
bound for the actual program's output law.

These results formalize Count-Min's insertion-only point-query guarantee from
[Cormode and Muthukrishnan, Section 4.1, Theorem 1][count-min]. They do not cover adaptive
updates or queries, deletions, or heavy-hitter enumeration. The table has `d * w` counters,
each at most `M`, but machine time and bit-space certificates, including the hash seeds, remain
separate work. The [checked examples][examples] include concrete collisions, merging, zero
weights, and a universal-hash accuracy instance.

[count-min]: https://www.cs.ox.ac.uk/people/graham.cormode/pubs/papers/cm-full.pdf
[examples]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/CountMin.lean

# Can a sketch detect duplicates?
%%%
tag := "streaming-duplicates"
%%%

Can we tell from the counters alone whether any item occurred at least twice?
For the two rows in
{ref "count-min-updates"}[Updates and Queries], the answer is no. Give every update weight one.
One row counts the low bit, the other the high bit. Compare `0, 1, 2, 3` with `0, 3, 0, 3`.
Both rows see two zeroes and two ones in each stream. The counters remember how often each
bit was set. They forget which bits appeared together.

Both tables are `[[2, 2], [2, 2]]`. Any function of this table gives the same answer twice.
The following Lean proof rules out every possible readout. Here `Nodup` means all items
are distinct.

```lean
example :
    ¬ ∃ readout : Table 2 2 → Bool, ∀ xs : List (Fin 4),
      readout (run exampleHash (xs.map (fun x => (x, 1)))) =
        decide xs.Nodup := by
  rintro ⟨readout, correct⟩
  have same :
      run exampleHash [(0, 1), (1, 1), (2, 1), (3, 1)] =
      run exampleHash [(0, 1), (3, 1), (0, 1), (3, 1)] := by decide
  have bad : true = false :=
    (correct [0, 1, 2, 3]).symm.trans
      ((congrArg readout same).trans (correct [0, 3, 0, 3]))
  cases bad
```

This example concerns a fixed pair of hash functions. The randomized Count-Min guarantee
allows additive error for one fixed point query. Detecting whether *any* item occurs twice
asks a different question about the whole stream.

## From duplicates to set disjointness

What if we replace the sketch? Even then, an exact deterministic one-pass algorithm needs
at least `n` bits on an alphabet of `n` items if it must handle up to `2 * n` updates.
To see why, give Alice and Bob each a subset of that alphabet. Alice feeds her items
to the algorithm, once each, and sends Bob its memory.
Bob continues with his items, once each. A repeated item now means that the sets intersect.
Lean proves this equivalence in {name}`Cslib.Streaming.nodup_positions_append`.
Split each stream above after two items. The first pair of sets is disjoint.
The second pair shares both items.

In Frontier, `true` means disjoint. In the communication model Bob also announces the answer.
Thus `b` bits of memory give a protocol costing at most `b + 1` bits
({name}`Cslib.Streaming.Algorithm.ecomplexityFun_le_of_spaceLE`).
For positive `n`, deterministic disjointness costs exactly `n + 1` bits
({name}`Cslib.Communication.ecomplexity_disjointness`). Subtract the announcement and the
memory must have at least `n` bits.

Notice the two lengths. The algorithm has to answer correctly on streams of length at most
`2 * n`. Only states after at most `n` items need to fit in the message, since that is how
many items Alice can supply. {name}`Cslib.Streaming.Algorithm.SpaceLE` asks for an injective
encoding of these reachable states, so different states must get different messages.
With fewer than `n` bits, some stream must fool the algorithm.

```lean
example {σ : Type} {n b : ℕ} (A : Cslib.Streaming.Algorithm σ (Fin n) Bool)
    (hs : A.SpaceLE n b) (hb : b < n) :
    ∃ xs : List (Fin n), xs.length ≤ 2 * n ∧ A.run xs ≠ decide xs.Nodup := by
  by_contra h
  apply Nat.not_le.mpr hb
  refine A.le_of_run_eq_decide_nodup ?_ hs
  intro xs hlen
  by_contra hx
  exact h ⟨xs, hlen, hx⟩
```

## What changes with randomness?

A {name}`Cslib.Streaming.Randomized` algorithm is a distribution over deterministic
algorithms. Alice and Bob share the draw. Require failure probability at most `1 / 3`
on each input, with the same memory bound on every algorithm in the support.
The space lower bound is still linear. The explicit estimate is
`n ≤ 36864 * (b + 1) + 2 ^ 12` ({name}`Cslib.Streaming.le_of_solves_nodup_one_third`).

Now change the output. How accurately could we estimate the largest frequency
({name}`Cslib.Streaming.maxFreq`)?
[Alon, Matias and Szegedy, Proposition 3.1][ams-max] use the same split into two sets.
On a nonempty stream the largest frequency is one if the items are distinct and at least two
otherwise. With relative error *strictly below* one third, an estimate below `4 / 3` identifies
the first case ({name}`Cslib.Streaming.decide_lt_four_thirds_eq`). A maximum of two gives
more than `4 / 3` because two minus a third of two is `4 / 3`.

Frontier prefixes one fresh item so that even an empty input becomes nonempty without
changing the answer to the distinctness question. That accounts for the extra symbol,
the length limit `2 * n + 1` and the prefix limit `n + 1` in
{name}`Cslib.Streaming.le_of_solves_maxFreq_one_third`. With failure probability at most
`1 / 3` per input and relative error strictly below `1 / 3` on success, the same linear
space bound follows.

## What changes if relative error can reach one third?

Try the streams `[a, b]` and `[a, a]` for two different items. The estimate `4 / 3`
overshoots one by `1 / 3` and undershoots two by `2 / 3`. Both relative errors are
exactly one third.

Could a different cutoff recover the answer? No deterministic rule seeing only the
estimate can always tell these two cases apart. It would have to report both `true` and
`false` on the same number.

```lean
theorem shared_estimate (m : ℕ) (h : m = 1 ∨ m = 2) :
    |(4 : ℝ) / 3 - m| ≤ (m : ℝ) / 3 := by
  rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> norm_num

example : ¬ ∃ d : ℝ → Bool, ∀ (m : ℕ) (y : ℝ), m = 1 ∨ m = 2 →
    |y - m| ≤ (m : ℝ) / 3 → d y = decide (m = 1) := by
  rintro ⟨d, hd⟩
  have one := hd 1 _ (.inl rfl) (shared_estimate 1 (.inl rfl))
  have two := hd 2 _ (.inr rfl) (shared_estimate 2 (.inr rfl))
  have impossible : true = false := one.symm.trans two
  cases impossible
```

Now suppose we only want an estimate, and the maximum frequency is promised to be
one or two. Always return `4 / 3`. This uses zero bits of state at every prefix length.
The single state below is `()`, and every update leaves it unchanged.

```lean
open Cslib.Streaming in
example (α : Type) [DecidableEq α] :
    ∃ A : Algorithm Unit α ℝ, (∀ n, A.SpaceLE n 0) ∧
      ∀ s : List α, maxFreq s = 1 ∨ maxFreq s = 2 →
        |A.run s - maxFreq s| ≤ (maxFreq s : ℝ) / 3 := by
  refine ⟨⟨(), fun _ _ => (), fun _ => 4 / 3⟩, ?_, ?_⟩
  · intro n
    exact Algorithm.spaceLE_of_card_le (by simp)
  · intro s hs
    exact shared_estimate (maxFreq s) hs
```

Remove the promise and try `[a, a, a]`. Now the estimate must be at least two.
The constant algorithm fails. To bound the space needed on unrestricted streams at
this error threshold, we would need a different argument.

[ams-max]: https://theory.stanford.edu/~matias/papers/ams_stoc.pdf
